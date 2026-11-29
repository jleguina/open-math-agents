/* Exhaustive branch and bound: is there a k-AP-free S in [1,n] with |S| = t, where t = r(n-1)+1?
 * Such an S contains 1 and n. Positions are decided left to right; n is placed from the start.
 * Pruning: |S cap [1,p]| >= t - r(n-p) (the suffix [p+1,n] holds at most r(n-p)), the count of
 * still-allowed positions, an optional block bound over the allowed positions, and the reflection
 * x -> n+1-x broken by |S cap [1,h]| >= |S cap [n-h+1,n]|, h = n/2.
 * Shares no code with the SAT encoder.
 *
 * usage: apbb k n t rfile [-d DEPTH JOB NJOBS [-d2 DEPTH2 JOB2 NJOBS2]] [-b BLOCKDEPTH] [-a]
 *   rfile: "m r(m)" lines (b-file format), m = 0..n-1 needed.
 *   -d: split at depth DEPTH, process subtrees with index = JOB mod NJOBS.
 *   -d2: inside the selected subtrees, split again at DEPTH2 > DEPTH: a second counter numbers
 *        the depth-DEPTH2 subtrees met in the selected ones, and only index2 = JOB2 mod NJOBS2
 *        are processed. The NJOBS2 runs together cover exactly the -d run. (apbb_v5: apbb_v4
 *        plus -d2; the search itself is unchanged.)
 *   -b: use the block bound while p < BLOCKDEPTH.
 *   -a: enumerate all solutions instead of stopping at the first.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 250
#define W 4

typedef struct { uint64_t w[W]; } bs;

static int K, N, T;
static int R[MAXN + 2];
static int lo[MAXN + 2];
static int inS[MAXN + 2];
static int elems[MAXN + 2];
static int ne = 0;
static int cnt_at[MAXN + 2];
static int H;
static int split_depth = 0;
static long long job = 0, njobs = 1, split_counter = 0;
static int split2_depth = 0;
static long long job2 = 0, njobs2 = 1, split2_counter = 0;
static int block_depth = 0;
static int all_solutions = 0;
static int early_sym = 1, need_h = 0;
static int lookahead = 0, jumps[MAXN + 2], njumps = 0, next_jump[MAXN + 2];
static long long nodes = 0, solutions = 0;
static int stop = 0;
static bs allowed_mask; /* positions 1..N-1 */

static inline int tst(const bs *b, int i) { return (b->w[i >> 6] >> (i & 63)) & 1; }
static inline void setb(bs *b, int i) { b->w[i >> 6] |= 1ULL << (i & 63); }
static inline void clrb(bs *b, int i) { b->w[i >> 6] &= ~(1ULL << (i & 63)); }

/* bits of a moved up by s (down if s < 0); bits leaving [0, 64W) are dropped */
static bs shift_bs(const bs *a, int s) {
    bs r;
    memset(&r, 0, sizeof r);
    if (s >= 0) {
        int ws = s >> 6, b = s & 63;
        for (int i = W - 1; i >= ws; i--) {
            uint64_t v = a->w[i - ws] << b;
            if (b && i - ws - 1 >= 0) v |= a->w[i - ws - 1] >> (64 - b);
            r.w[i] = v;
        }
    } else {
        int t = -s, ws = t >> 6, b = t & 63;
        for (int i = 0; i + ws < W; i++) {
            uint64_t v = a->w[i + ws] >> b;
            if (b && i + ws + 1 < W) v |= a->w[i + ws + 1] << (64 - b);
            r.w[i] = v;
        }
    }
    return r;
}

/* RJ[j][rho]: bit 255 - y/j for each chosen y with y % j == rho (2 <= j <= k-2) */
static bs RJ[8][8];

static int popcount_range(const bs *b, int from, int to) { /* bits in [from,to] */
    if (from > to) return 0;
    int c = 0;
    for (int wi = from >> 6; wi <= (to >> 6); wi++) {
        uint64_t x = b->w[wi];
        int base = wi << 6;
        if (from > base) x &= ~0ULL << (from - base);
        if (to < base + 63) x &= (to - base == 63) ? ~0ULL : ((1ULL << (to - base + 1)) - 1);
        c += __builtin_popcountll(x);
    }
    return c;
}

static void print_solution(void) {
    printf("SOLUTION size=%d :", ne + 1);
    for (int i = 0; i < ne; i++) printf(" %d", elems[i]);
    printf(" %d\n", N);
    fflush(stdout);
}

/* independent final check */
static int verify(void) {
    int s[MAXN + 2];
    int m = 0;
    for (int i = 0; i < ne; i++) s[m++] = elems[i];
    s[m++] = N;
    if (m < T) return 0;
    for (int i = 1; i < m; i++) /* insertion sort: the AP scan below needs increasing order */
        for (int j = i; j > 0 && s[j - 1] > s[j]; j--) { int tmp = s[j]; s[j] = s[j - 1]; s[j - 1] = tmp; }
    for (int i = 1; i < m; i++) if (s[i] == s[i - 1] || s[i] < 1 || s[i] > N) return 0;
    char in[MAXN + 2];
    memset(in, 0, sizeof in);
    for (int i = 0; i < m; i++) in[s[i]] = 1;
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++) {
            int d = s[j] - s[i], ok = 1;
            for (int q = 2; q < K; q++) {
                int z = s[i] + q * d;
                if (z > N || !in[z]) { ok = 0; break; }
            }
            if (ok) return 0;
        }
    return 1;
}

/* Gt[mask] = largest k-AP-free subset of the bits of mask (mask over GL consecutive positions):
   every k-AP-free subset of [0,GL) is enumerated, then a subset-max transform. */
#ifndef GL
#define GL 20
#endif
static uint8_t *Gt;
static int gblocks = 0, endwin = 0, glook = 0;

static void enum_free(int pos, uint32_t set, int cnt) {
    if (pos == GL) { Gt[set] = (uint8_t)cnt; return; }
    enum_free(pos + 1, set, cnt);
    for (int d = 1; pos - (K - 1) * d >= 0; d++) {
        int all = 1;
        for (int q = 1; q < K; q++)
            if (!((set >> (pos - q * d)) & 1)) { all = 0; break; }
        if (all) return;
    }
    enum_free(pos + 1, set | (1u << pos), cnt + 1);
}

static void build_G(void) {
    Gt = calloc(1u << GL, 1);
    enum_free(0, 0, 0);
    for (int i = 0; i < GL; i++)
        for (uint32_t m = 0; m < (1u << GL); m++)
            if ((m >> i) & 1) { uint8_t v = Gt[m ^ (1u << i)]; if (v > Gt[m]) Gt[m] = v; }
}

static inline uint32_t get_bits(const bs *b, int start, int len) { /* bits start..start+len-1 */
    int wi = start >> 6, sh = start & 63;
    uint64_t v = b->w[wi] >> sh;
    if (sh && wi + 1 < W) v |= b->w[wi + 1] << (64 - sh);
    return (uint32_t)(v & ((len == 32) ? 0xffffffffULL : ((1ULL << len) - 1)));
}

/* sum over consecutive blocks of GL positions after p of the largest k-AP-free subset of the
   positions not yet excluded (N counts as allowed) */
static int gblock_bound(int p, const bs *F) {
    int tot = 0;
    for (int s = p + 1; s <= N; s += GL) {
        int len = N - s + 1;
        if (len > GL) len = GL;
        uint32_t forb = get_bits(F, s, len);
        uint32_t allowed = ~forb & ((len == 32) ? 0xffffffffu : ((1u << len) - 1));
        if (s + len - 1 == N) allowed |= 1u << (len - 1);
        tot += Gt[allowed];
    }
    return tot;
}

/* block bound on |S cap [p+1, N]| (N counted as present) from allowed positions and r-values */
static int block_bound(int p, const bs *F) {
    static int g[MAXN + 3];
    static int freec[MAXN + 3];
    int L = N - p;
    freec[0] = 0;
    for (int i = 1; i <= L; i++) {
        int pos = p + i;
        int fr = (pos == N) ? 1 : !tst(F, pos);
        freec[i] = freec[i - 1] + fr;
    }
    g[L + 1] = 0;
    for (int j = L; j >= 1; j--) {
        int best = 1 << 30;
        for (int l = j; l <= L; l++) {
            int fr = freec[l] - freec[j - 1];
            int rv = R[l - j + 1];
            int seg = fr < rv ? fr : rv;
            int v = seg + g[l + 1];
            if (v < best) best = v;
        }
        g[j] = best;
    }
    return g[1];
}

/* ---- phase 2 (-r): with the left half [1,H] fixed, decide N-1, N-2, ..., H+1 ----
   capL[g] = min over a <= H+1 of r(H-a+1+g) - |S cap [a,H]| bounds |S cap [H+1,H+g]|.
   M(q) = min over b >= q-1 of capL[b-H] - |S cap [q,b]| bounds the gap [H+1,q-1] through every window
   that meets L, the gap and the decided right part; M(q) = min(capL[q-1-H], M(q+1) - x_q). */
static int reverse_half = 0;
static int capL[MAXN + 2];
static int cL_fixed;
static bs gapF;

static int ap_through(int q) { /* a k-AP containing q whose other terms are all in S */
    for (int d = 1; (K - 1) * d < N; d++)
        for (int i = 0; i < K; i++) {
            int a = q - i * d;
            if (a < 1) break;
            if (a + (K - 1) * d > N) continue;
            int all = 1;
            for (int j = 0; j < K; j++) {
                if (j == i) continue;
                if (!inS[a + j * d]) { all = 0; break; }
            }
            if (all) return 1;
        }
    return 0;
}

static void dfs2(int q, int cR, int Mq1) {
    if (stop) return;
    nodes++;
    if (q == H) {
        int tot = cL_fixed + cR;
        int ok = tot >= T;
        if (ok && N - H != H) ok = (cnt_at[H] + cnt_at[H] + inS[H + 1] >= T);
        if (ok) {
            if (!verify()) { fprintf(stderr, "internal error: invalid solution\n"); exit(3); }
            solutions++;
            print_solution();
            if (!all_solutions) stop = 1;
        }
        return;
    }
    for (int choice = 1; choice >= 0; choice--) {
        if (choice) {
            if (q != N && tst(&gapF, q)) continue;
            if (ap_through(q)) continue;
        }
        int cR2 = cR + choice;
        int M = Mq1 - choice;
        int cap = capL[q - 1 - H];
        if (cap < M) M = cap;
        int gaplen = q - 1 - H;
        int allowed = gaplen - popcount_range(&gapF, H + 1, q - 1);
        int gapub = M < allowed ? M : allowed;
        if (cL_fixed + cR2 + gapub < T) continue;
        if (cL_fixed + cR2 > T) continue;
        if (choice) { inS[q] = 1; elems[ne++] = q; }
        dfs2(q - 1, cR2, M);
        if (choice) { inS[q] = 0; ne--; }
        if (stop) return;
    }
}

static void phase2(int cL, const bs *F) {
    cL_fixed = cL;
    gapF = *F;
    for (int g = 0; g <= N - H; g++) {
        int best = 1 << 30;
        for (int a = 1; a <= H + 1; a++) {
            int ca = cL - (a >= 2 ? cnt_at[a - 1] : 0); /* |S cap [a,H]| */
            int len = H - a + 1 + g;
            int v = (len <= N ? R[len] : 1 << 20) - ca;
            if (v < best) best = v;
        }
        capL[g] = best;
    }
    int M = capL[N - 1 - H];
    if (capL[N - H] - 1 < M) M = capL[N - H] - 1;
    dfs2(N - 1, 1, M);
}

static void dfs(int p, int cnt, bs F, bs Rv) {
    /* positions 1..p-1 decided, cnt = |S cap [1,p-1]|; decide p (2 <= p <= N-1) */
    if (stop) return;
    nodes++;
    if (p == N) {
        if (cnt + 1 >= T) {
            if (!verify()) { fprintf(stderr, "internal error: invalid solution\n"); exit(3); }
            solutions++;
            print_solution();
            if (!all_solutions) stop = 1;
        }
        return;
    }
    for (int choice = 1; choice >= 0; choice--) {
        int c2 = cnt + choice;
        bs F2 = F, R2 = Rv;
        if (choice) {
            if (tst(&F, p)) continue;
            int d = N - p, bad = 1;
            for (int j = 1; j <= K - 2; j++) {
                int y = p - j * d;
                if (y < 1 || !inS[y]) { bad = 0; break; }
            }
            if (bad) continue;
            /* the positions p + d with p - d, ..., p - (k-2)d chosen become excluded. Bit d of
               Rv (bit 255-y per chosen y) shifted by p-255 is "p - d chosen"; for j >= 2 the same
               comes from RJ[j][p % j] (bit 255 - y/j per chosen y = p mod j) shifted by p/j-255. */
            bs D = shift_bs(&Rv, p - 255);
            for (int j = 2; j <= K - 2; j++) {
                bs A = shift_bs(&RJ[j][p % j], p / j - 255);
                for (int i = 0; i < W; i++) D.w[i] &= A.w[i];
            }
            D.w[0] &= ~1ULL;
            bs Z = shift_bs(&D, p);
            for (int i = 0; i < W; i++) F2.w[i] |= Z.w[i];
            setb(&R2, 255 - p);
        }
        if (c2 < lo[p]) continue;
        int fr = popcount_range(&F2, p + 1, N - 1);
        int avail = (N - 1 - p) - fr;
        if (c2 + avail + 1 < T) continue;
        if (early_sym && p < H) {
            int frH = popcount_range(&F2, p + 1, H);
            if (c2 + (H - p - frH) < need_h) continue;
        }
        if (lookahead) {
            /* every later q with a raised lower bound: c_q <= c2 + allowed positions in [p+1,q] */
            int bad = 0, prevq = p, allowed = 0;
            int jend = next_jump[p] + lookahead;
            if (jend > njumps) jend = njumps;
            for (int ji = next_jump[p]; ji < jend; ji++) {
                int q = jumps[ji];
                allowed += (q - prevq) - popcount_range(&F2, prevq + 1, q);
                prevq = q;
                if (c2 + allowed < lo[q]) { bad = 1; break; }
            }
            if (bad) continue;
        }
        if (gblocks && c2 + gblock_bound(p, &F2) < T) continue;
        if (endwin) {
            /* |S cap [1,N-E]| <= r(N-E), so the last E positions need t - r(N-E) elements among
               the positions the prefix has not excluded */
            int bad = 0;
            for (int E = 4; E <= GL && N - E > p; E += 4) {
                uint32_t forb = get_bits(&F2, N - E + 1, E);
                uint32_t allowed = (~forb & ((1u << E) - 1)) | (1u << (E - 1));
                if (R[N - E] + Gt[allowed] < T) { bad = 1; break; }
            }
            if (bad) continue;
        }
        if (glook) {
            /* jump points q within GL of p: c_q <= c2 + largest AP-free subset of allowed (p,q] */
            int bad = 0;
            for (int ji = next_jump[p]; ji < njumps; ji++) {
                int q = jumps[ji];
                if (q - p > GL || q >= N) break;
                uint32_t forb = get_bits(&F2, p + 1, q - p);
                uint32_t allowed = ~forb & ((1u << (q - p)) - 1);
                if (c2 + Gt[allowed] < lo[q]) { bad = 1; break; }
            }
            if (bad) continue;
        }
        if (p < block_depth && c2 + block_bound(p, &F2) < T) continue;
        cnt_at[p] = c2;
        if (p == N - H && N - H != H) {
            if (cnt_at[H] + c2 < T) continue;
        } else if (p == H && N - H == H) {
            if (2 * c2 < T) continue;
        }
        if (choice) {
            inS[p] = 1; elems[ne++] = p;
            for (int j = 2; j <= K - 2; j++) setb(&RJ[j][p % j], 255 - p / j);
        }
        int go = 1;
        if (p == split_depth) {
            long long idx = split_counter++;
            go = (idx % njobs == job);
        }
        if (p == split2_depth) {
            long long idx2 = split2_counter++;
            go = (idx2 % njobs2 == job2);
        }
        if (go) {
            if (reverse_half && p == H) phase2(c2, &F2);
            else dfs(p + 1, c2, F2, R2);
        }
        if (choice) {
            inS[p] = 0; ne--;
            for (int j = 2; j <= K - 2; j++) clrb(&RJ[j][p % j], 255 - p / j);
        }
        if (stop) return;
    }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: apbb k n t rfile [-d D JOB NJOBS] [-b BD] [-a]\n"); return 2; }
    K = atoi(argv[1]); N = atoi(argv[2]); T = atoi(argv[3]);
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "-d")) { split_depth = atoi(argv[i + 1]); job = atoll(argv[i + 2]); njobs = atoll(argv[i + 3]); i += 3; }
        else if (!strcmp(argv[i], "-d2")) { split2_depth = atoi(argv[i + 1]); job2 = atoll(argv[i + 2]); njobs2 = atoll(argv[i + 3]); i += 3; }
        else if (!strcmp(argv[i], "-b")) { block_depth = atoi(argv[i + 1]); i++; }
        else if (!strcmp(argv[i], "-a")) all_solutions = 1;
        else if (!strcmp(argv[i], "-S")) early_sym = 0;
        else if (!strcmp(argv[i], "-l")) { lookahead = atoi(argv[i + 1]); i++; }
        else if (!strcmp(argv[i], "-g")) gblocks = 1;
        else if (!strcmp(argv[i], "-e")) endwin = 1;
        else if (!strcmp(argv[i], "-G")) glook = 1;
        else if (!strcmp(argv[i], "-r")) reverse_half = 1;
    }
    if (N > MAXN || N < 3 || K < 3) { fprintf(stderr, "bad n or k\n"); return 2; }
    if (split2_depth && (split_depth < 2 || split2_depth <= split_depth)) { fprintf(stderr, "-d2 needs DEPTH2 > DEPTH >= 2\n"); return 2; }
    for (int i = 0; i <= N; i++) R[i] = -1;
    FILE *f = fopen(argv[4], "r");
    if (!f) { perror("rfile"); return 2; }
    char line[256];
    while (fgets(line, sizeof line, f)) {
        int m, v;
        if (line[0] == '#') continue;
        if (sscanf(line, "%d %d", &m, &v) == 2 && m >= 0 && m < N) R[m] = v;
    }
    fclose(f);
    R[0] = 0;
    for (int m = 0; m < N; m++) if (R[m] < 0) { fprintf(stderr, "missing r(%d)\n", m); return 2; }
    if (T != R[N - 1] + 1) { fprintf(stderr, "t must be r(n-1)+1 = %d\n", R[N - 1] + 1); return 2; }
    /* R[N] is used only as a segment cap in block_bound for the full length; cap it by r(n-1)+1 */
    R[N] = R[N - 1] + 1;
    for (int p = 1; p < N; p++) lo[p] = T - R[N - p];
    H = N / 2;
    /* The reflection breaking needs |S cap [1,H]| >= need_h (n even: c_H >= t/2; n odd: c_H + c_{H+1} >= t
       with c_{H+1} <= c_H + 1). Since c_H <= c_p + r(H-p), every p <= H needs c_p >= need_h - r(H-p). */
    need_h = (N % 2 == 0) ? (T + 1) / 2 : T / 2;
    if (early_sym)
        for (int p = 1; p <= H; p++) {
            int v = need_h - R[H - p];
            if (v > lo[p]) lo[p] = v;
        }
    for (int q = 2; q < N; q++)
        if (lo[q] > lo[q - 1]) jumps[njumps++] = q;
    for (int p = 0, ji = 0; p < N; p++) {
        while (ji < njumps && jumps[ji] <= p) ji++;
        next_jump[p] = ji;
    }
    memset(&allowed_mask, 0, sizeof allowed_mask);
    if (gblocks || endwin || glook) build_G();
    clock_t c0 = clock();
    bs F, Rv;
    memset(&F, 0, sizeof F);
    memset(&Rv, 0, sizeof Rv);
    /* place 1; N is in S from the start (inS[N] is read only by the phase-2 AP test) */
    inS[1] = 1; elems[ne++] = 1; cnt_at[1] = 1;
    inS[N] = 1;
    setb(&Rv, 255 - 1);
    for (int j = 2; j <= K - 2; j++) setb(&RJ[j][1 % j], 255 - 1 / j);
    if (1 < lo[1]) { printf("RESULT k=%d n=%d t=%d NONE nodes=0 (bound at p=1)\n", K, N, T); return 0; }
    /* the AP (1, ..., n) with n-1 divisible by k-1 is excluded by the n-condition when its
       second-to-last term is tried; all other constraints are local */
    if (split_depth == 1) {
        long long idx = split_counter++;
        if (idx % njobs == job) dfs(2, 1, F, Rv);
    } else {
        dfs(2, 1, F, Rv);
    }
    double secs = (double)(clock() - c0) / CLOCKS_PER_SEC;
    printf("RESULT k=%d n=%d t=%d %s nodes=%lld solutions=%lld secs=%.2f job=%lld/%lld depth=%d subtrees=%lld",
           K, N, T, solutions ? "FOUND" : "NONE", nodes, solutions, secs, job, njobs, split_depth, split_counter);
    if (split2_depth)
        printf(" job2=%lld/%lld depth2=%d subtrees2=%lld", job2, njobs2, split2_depth, split2_counter);
    printf("\n");
    return 0;
}
