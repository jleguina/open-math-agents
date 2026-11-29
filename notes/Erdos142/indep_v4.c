/* indep.c: second exhaustive search, written separately from apbb.c (no shared code).
 *
 * Question: is there a k-AP-free S in [1,n] with |S| = t, where t = r(n-1)+1?
 * Facts used, each valid for every such S:
 *  (F1) 1 in S and n in S (otherwise S fits in a window of length n-1).
 *  (F2) c(p) := |S cap [1,p]| >= t - r(n-p), since [p+1,n] holds at most r(n-p) points.
 *  (F3) S or its mirror image n+1-S has |S cap [1,h]| >= |S cap [n+1-h,n]|, h = n/2; we search
 *       only those. Then c(h) >= ceil(t/2) for n even, c(h) >= floor(t/2) for n odd (because
 *       c(h+1) <= c(h)+1), and for p <= h, c(p) >= that - r(h-p). At the end c(h)+c(n-h) >= t.
 *  (F4) a position that completes a k-AP with k-1 chosen points is not in S; for every q > p,
 *       c(q) <= c(p) + (number of such positions not excluded in (p,q]).
 * Mechanics differ from apbb.c on purpose: membership bytes, exclusion counters with an undo log,
 * a running count of excluded future positions, and a plain scan for (F4).
 *
 * usage: indep k n t rfile [-s DEPTH PART NPARTS] [-w SCAN] [-x] [-gc]
 *   -x: in the (F4) scan, use the largest k-AP-free subset of the admissible positions within the
 *       first 20 positions instead of their number.
 *   -gc: keep exclusions in counters with an undo log (default: bit sets); same search tree.
 *   -b: (F5) bound the rest [p+1, n] by blocks of 20 positions, each by the largest k-AP-free
 *       subset of its admissible positions (bit-set path, with -x).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NMAX 300

static int k_, n_, t_;
static int rv[NMAX + 1];
static int need[NMAX + 1];   /* lower bound on c(p) */
static unsigned char mem[NMAX + 2];
static int excl[NMAX + 2];   /* number of reasons a position is excluded */
static int undo[NMAX * NMAX * 2];
static int undo_top = 0;
static int future_excl = 0;  /* excluded positions z with cur < z < n */
static int cur = 0;          /* last decided position */
static int cnt_hist[NMAX + 2];
static int half;
static int split_at = 0;
static long long part = 0, nparts = 1, seen = 0;
static int scan = 24;
static int counters = 0;
static int blocks = 0;
static long long visited = 0;

/* wmax[mask] = size of the largest k-AP-free subset of the set bits of a WX-bit mask: every mask
   is tested against the list of k-APs inside [0, WX), then a max over subsets. */
#define WX 20
static unsigned char *wmax = NULL;

static void build_wmax(void) {
    unsigned int apm[400];
    int na = 0;
    for (int a = 0; a < WX; a++)
        for (int d = 1; a + (k_ - 1) * d < WX; d++) {
            unsigned int m = 0;
            for (int j = 0; j < k_; j++) m |= 1u << (a + j * d);
            apm[na++] = m;
        }
    wmax = malloc(1u << WX);
    for (unsigned int s = 0; s < (1u << WX); s++) {
        int ok = 1;
        for (int i = 0; i < na; i++)
            if ((s & apm[i]) == apm[i]) { ok = 0; break; }
        wmax[s] = ok ? (unsigned char)__builtin_popcount(s) : 0;
    }
    for (int b = 0; b < WX; b++)
        for (unsigned int s = 0; s < (1u << WX); s++)
            if ((s >> b) & 1) {
                unsigned char v = wmax[s ^ (1u << b)];
                if (v > wmax[s]) wmax[s] = v;
            }
}
static int found = 0;

static void bump(int z) {
    if (excl[z]++ == 0 && z > cur && z < n_) future_excl++;
    undo[undo_top++] = z;
}

static void unbump_to(int mark) {
    while (undo_top > mark) {
        int z = undo[--undo_top];
        if (--excl[z] == 0 && z > cur && z < n_) future_excl--;
    }
}

/* may x join, given the chosen points below x and the point n? */
static int admissible(int x) {
    if (excl[x]) return 0;
    int d = n_ - x;
    for (int j = 1; j <= k_ - 2; j++) {
        int y = x - j * d;
        if (y < 1 || !mem[y]) return 1;
    }
    return 0;
}

/* x joins: every z = x + d with x - d, ..., x - (k-2)d chosen is excluded */
static void join(int x) {
    mem[x] = 1;
    for (int d = 1; x - (k_ - 2) * d >= 1; d++) {
        int ok = 1;
        for (int j = 1; j <= k_ - 2; j++)
            if (!mem[x - j * d]) { ok = 0; break; }
        if (ok && x + d < n_) bump(x + d);
    }
}

static int check_final(void) {
    int s[NMAX + 2], m = 0;
    for (int i = 1; i <= n_; i++) if (mem[i]) s[m++] = i;
    if (m < t_) return 0;
    for (int a = 0; a < m; a++)
        for (int b = a + 1; b < m; b++) {
            int d = s[b] - s[a], bad = 1;
            for (int j = 2; j < k_; j++) {
                int z = s[a] + j * d;
                if (z > n_ || !mem[z]) { bad = 0; break; }
            }
            if (bad) return 0;
        }
    return 1;
}

static void go(int p, int c);

static void decide_next(int p, int c) {
    /* all of 1..p decided with c chosen; apply the bounds, then go on to p+1 */
    if (c < need[p]) return;
    int fut = (n_ - 1 - p) - future_excl;     /* admissible-so-far positions in (p, n) */
    if (c + fut + 1 < t_) return;
    /* (F4) scan: q in (p, min(p+scan, n-1)]; with -x, inside the first WX positions the count of
       admissible positions is replaced by the largest k-AP-free subset of them (table wmax) */
    int lim = p + scan;
    if (lim > n_ - 1) lim = n_ - 1;
    int a = 0;
    unsigned int win = 0;
    for (int q = p + 1; q <= lim; q++) {
        if (!excl[q]) {
            a++;
            if (q - p <= WX) win |= 1u << (q - p - 1);
        }
        int bound = (wmax && q - p <= WX) ? wmax[win] : a;
        if (c + bound < need[q]) return;
    }
    /* (F3) final comparison where both counts are known */
    if (n_ % 2 == 1 && p == half + 1 && cnt_hist[half] + c < t_) return;
    if (p == split_at) {
        long long id = seen++;
        if (id % nparts != part) return;
    }
    go(p + 1, c);
}

static void go(int p, int c) {
    if (found) return;
    visited++;
    if (p == n_) {
        if (c + 1 >= t_ && check_final()) {
            found = 1;
            printf("SOLUTION");
            for (int i = 1; i <= n_; i++) if (mem[i]) printf(" %d", i);
            printf("\n");
        }
        return;
    }
    int saved_cur = cur;
    /* position p leaves the future range */
    if (excl[p] && p < n_) future_excl--;
    cur = p;
    /* take p */
    if (admissible(p)) {
        int mark = undo_top;
        join(p);
        cnt_hist[p] = c + 1;
        decide_next(p, c + 1);
        unbump_to(mark);
        mem[p] = 0;
    }
    /* skip p */
    if (!found) {
        cnt_hist[p] = c;
        decide_next(p, c);
    }
    cur = saved_cur;
    if (excl[p] && p < n_) future_excl++;
}

/* ---- bit-set path: the same search and bounds, with the exclusions kept as bit sets ----
   pos5 bit i = position i. rev has bit (RB - y) for each chosen y; qset[j][r] (2 <= j <= k-2) has
   bit (RB - y/j) for each chosen y with y % j == r. For a new point x, rev shifted by x - RB has
   bit d iff x - d is chosen, and qset[j][x % j] shifted by x/j - RB has bit d iff x - j d is
   chosen; the and over j = 1..k-2, moved up by x, is the set of new exclusions x + d. */
#define RB 319
typedef struct { unsigned long long w[5]; } pos5;
static pos5 qset[8][8];

static inline int bit5(const pos5 *s, int i) { return (int)((s->w[i >> 6] >> (i & 63)) & 1ULL); }

static pos5 shifted5(const pos5 *s, int by) { /* bits of s moved up by `by` (down if negative) */
    pos5 r = {{0, 0, 0, 0, 0}};
    if (by >= 0) {
        int q = by >> 6, b = by & 63;
        for (int i = 4; i >= q; i--) {
            unsigned long long v = s->w[i - q] << b;
            if (b && i - q - 1 >= 0) v |= s->w[i - q - 1] >> (64 - b);
            r.w[i] = v;
        }
    } else {
        int sh = -by, q = sh >> 6, b = sh & 63;
        for (int i = 0; i + q <= 4; i++) {
            unsigned long long v = s->w[i + q] >> b;
            if (b && i + q + 1 <= 4) v |= s->w[i + q + 1] << (64 - b);
            r.w[i] = v;
        }
    }
    return r;
}

static int count5(const pos5 *s, int lo, int hi) { /* set bits at positions lo..hi */
    int c = 0;
    for (int i = lo; i <= hi; ) {
        int wi = i >> 6, off = i & 63, take = 64 - off;
        if (i + take - 1 > hi) take = hi - i + 1;
        unsigned long long m = (take == 64) ? ~0ULL : (((1ULL << take) - 1) << off);
        c += __builtin_popcountll(s->w[wi] & m);
        i += take;
    }
    return c;
}

static unsigned int window5(const pos5 *s, int from, int len) { /* bits from..from+len-1, len <= 31 */
    int wi = from >> 6, off = from & 63;
    unsigned long long v = s->w[wi] >> off;
    if (off && wi + 1 < 5) v |= s->w[wi + 1] << (64 - off);
    return (unsigned int)(v & ((1ULL << len) - 1));
}

static void go3(int p, int c, pos5 X, pos5 R);

static void next3(int p, int c, const pos5 *X, const pos5 *R) {
    if (c < need[p]) return;
    int fut = (n_ - 1 - p) - count5(X, p + 1, n_ - 1);
    if (c + fut + 1 < t_) return;
    int lim = p + scan;
    if (lim > n_ - 1) lim = n_ - 1;
    int len = lim - p;
    unsigned int win = len > 0 ? (~window5(X, p + 1, len)) & ((1u << len) - 1) : 0;
    for (int q = p + 1; q <= lim; q++) {
        unsigned int part_win = win & ((1u << (q - p)) - 1);
        int bound = (wmax && q - p <= WX) ? wmax[part_win] : __builtin_popcount(part_win);
        if (c + bound < need[q]) return;
    }
    if (blocks && wmax) {
        /* (F5) the rest [p+1, n] in consecutive blocks of WX positions: each block holds at most
           the largest k-AP-free subset of its admissible positions (n is admissible) */
        int tot = 0;
        for (int s = p + 1; s <= n_; s += WX) {
            int L = n_ - s + 1 < WX ? n_ - s + 1 : WX;
            unsigned int okm = (~window5(X, s, L)) & ((1u << L) - 1);
            if (s + L - 1 == n_) okm |= 1u << (L - 1);
            tot += wmax[okm];
        }
        if (c + tot < t_) return;
    }
    if (n_ % 2 == 1 && p == half + 1 && cnt_hist[half] + c < t_) return;
    if (p == split_at) {
        long long id = seen++;
        if (id % nparts != part) return;
    }
    go3(p + 1, c, *X, *R);
}

static void go3(int p, int c, pos5 X, pos5 R) {
    if (found) return;
    visited++;
    if (p == n_) {
        if (c + 1 >= t_ && check_final()) {
            found = 1;
            printf("SOLUTION");
            for (int i = 1; i <= n_; i++) if (mem[i]) printf(" %d", i);
            printf("\n");
        }
        return;
    }
    /* p - j (n - p) chosen for j = 1..k-2 would complete a k-AP ending at n */
    int with_n = 1;
    for (int j = 1; j <= k_ - 2; j++) {
        int y = p - j * (n_ - p);
        if (y < 1 || !mem[y]) { with_n = 0; break; }
    }
    if (!bit5(&X, p) && !with_n) {
        pos5 D = shifted5(&R, p - RB);
        for (int j = 2; j <= k_ - 2; j++) {
            pos5 A = shifted5(&qset[j][p % j], p / j - RB);
            for (int i = 0; i < 5; i++) D.w[i] &= A.w[i];
        }
        D.w[0] &= ~1ULL;
        pos5 X2 = shifted5(&D, p);
        for (int i = 0; i < 5; i++) X2.w[i] |= X.w[i];
        pos5 R2 = R;
        R2.w[(RB - p) >> 6] |= 1ULL << ((RB - p) & 63);
        for (int j = 2; j <= k_ - 2; j++) {
            int b = RB - p / j;
            qset[j][p % j].w[b >> 6] |= 1ULL << (b & 63);
        }
        mem[p] = 1;
        cnt_hist[p] = c + 1;
        next3(p, c + 1, &X2, &R2);
        mem[p] = 0;
        for (int j = 2; j <= k_ - 2; j++) {
            int b = RB - p / j;
            qset[j][p % j].w[b >> 6] &= ~(1ULL << (b & 63));
        }
    }
    if (!found) {
        cnt_hist[p] = c;
        next3(p, c, &X, &R);
    }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: indep k n t rfile [-s DEPTH PART NPARTS] [-w SCAN]\n"); return 2; }
    k_ = atoi(argv[1]); n_ = atoi(argv[2]); t_ = atoi(argv[3]);
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "-s") && i + 3 < argc) {
            split_at = atoi(argv[i + 1]); part = atoll(argv[i + 2]); nparts = atoll(argv[i + 3]); i += 3;
        } else if (!strcmp(argv[i], "-w") && i + 1 < argc) {
            scan = atoi(argv[i + 1]); i++;
        } else if (!strcmp(argv[i], "-x")) {
            wmax = (unsigned char *)1; /* built after k is known */
        } else if (!strcmp(argv[i], "-b")) {
            blocks = 1; /* (F5) block bound, bit-set path, needs -x */
        } else if (!strcmp(argv[i], "-gc")) {
            counters = 1; /* exclusions kept by counters with an undo log instead of bit sets */
        }
    }
    if (k_ < 3 || n_ < 4 || n_ > NMAX) { fprintf(stderr, "bad k or n\n"); return 2; }
    for (int i = 0; i <= NMAX; i++) rv[i] = -1;
    FILE *f = fopen(argv[4], "r");
    if (!f) { perror(argv[4]); return 2; }
    int m, v;
    char buf[200];
    while (fgets(buf, sizeof buf, f))
        if (buf[0] != '#' && sscanf(buf, "%d %d", &m, &v) == 2 && m >= 0 && m <= NMAX) rv[m] = v;
    fclose(f);
    rv[0] = 0;
    for (int i = 0; i < n_; i++) if (rv[i] < 0) { fprintf(stderr, "no r(%d)\n", i); return 2; }
    if (t_ != rv[n_ - 1] + 1) { fprintf(stderr, "t must be r(n-1)+1\n"); return 2; }
    if (wmax) build_wmax();
    half = n_ / 2;
    int hneed = (n_ % 2 == 0) ? (t_ + 1) / 2 : t_ / 2;
    for (int p = 0; p <= n_; p++) {
        int b = (p < n_) ? t_ - rv[n_ - p] : t_;
        if (p >= 1 && p <= half) {
            int b2 = hneed - rv[half - p];
            if (b2 > b) b = b2;
        }
        need[p] = b;
    }
    memset(mem, 0, sizeof mem);
    memset(excl, 0, sizeof excl);
    mem[n_] = 1;
    clock_t t0 = clock();
    /* position 1 is in S */
    cur = 1;
    join(1);
    cnt_hist[1] = 1;
    pos5 X0 = {{0, 0, 0, 0, 0}}, R0 = {{0, 0, 0, 0, 0}};
    R0.w[(RB - 1) >> 6] |= 1ULL << ((RB - 1) & 63);
    for (int j = 2; j <= k_ - 2; j++) qset[j][1 % j].w[RB >> 6] |= 1ULL << (RB & 63);
    if (1 >= need[1]) {
        int go_on = 1;
        if (split_at == 1) {
            long long id = seen++;
            go_on = (id % nparts == part);
        }
        if (go_on) {
            if (!counters) go3(2, 1, X0, R0);
            else go(2, 1);
        }
    }
    printf("INDEP k=%d n=%d t=%d %s visited=%lld secs=%.2f part=%lld/%lld depth=%d seen=%lld\n", k_, n_, t_,
           found ? "FOUND" : "NONE", visited, (double)(clock() - t0) / CLOCKS_PER_SEC, part, nparts, split_at, seen);
    return 0;
}
