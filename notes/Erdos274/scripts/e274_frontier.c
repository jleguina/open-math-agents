/* Erdos 274 / Herzog-Schonheim: independent check of the arithmetic frontier.
 *
 *   e274_frontier <nmin> <nmax> [exists|full] [a1,a2,...]
 *
 * With "exists", stops at the first admissible set for each n and prints only "n admissible".
 * With a list of allowed indices (the subgroup indices of one group), only divisors in the list
 * are used and a line is printed even when there is no admissible set (count 0).
 *
 * For each n, enumerates sets {a_1 < ... < a_k} of divisors of n with a_i > 2, k >= 5 and
 * sum 1/a_i = 1, written as a subset sum of cofactors b_i = n / a_i equal to n (integers only),
 * such that every pair has gcd > 1, every 3- and 4-subtuple is Z-harmonic, and no 5-subtuple has
 * the Margolis-Schnabel Proposition 4.7 form (3, 3r2, 6r3, 6r4, 6r5) with r2..r5 pairwise
 * coprime and r2 odd. Prints n, the number of such sets, and their common intersection.
 * Independent of scripts/e274_fractions.py: different language, integer cofactor sums instead of
 * fractions, and separately written code for the Z-harmonic and Proposition 4.7 tests.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long long g_(long long a, long long b) { while (b) { long long t = a % b; a = b; b = t; } return a; }

static int D[256], nd, n_;
static int chosen[256], nch;
static long long count;
static int exists_mode;
static int inter[256], interset;

/* Z-harmonic: residues m_i with m_i != m_j (mod gcd(a_i, a_j)); m_i only matters modulo
   L_i = lcm_j gcd(a_i, a_j). */
static int zh_rec(const int *a, int r, int i, long long *m, const long long *L) {
    if (i == r) return 1;
    for (long long x = 0; x < L[i]; x++) {
        int ok = 1;
        for (int j = 0; j < i && ok; j++) {
            long long gg = g_(a[i], a[j]);
            if (((x - m[j]) % gg + gg) % gg == 0) ok = 0;
        }
        if (ok) { m[i] = x; if (zh_rec(a, r, i + 1, m, L)) return 1; }
        if (i == 0) break; /* translation: m_0 = 0 */
    }
    return 0;
}

static int zharm(const int *a, int r) {
    long long L[8], m[8];
    for (int i = 0; i < r; i++) {
        L[i] = 1;
        for (int j = 0; j < r; j++) if (j != i) {
            long long gg = g_(a[i], a[j]);
            if (gg == 1) return 0;
            L[i] = L[i] / g_(L[i], gg) * gg;
        }
    }
    return zh_rec(a, r, 0, m, L);
}

static int prop47(const int *s, int k) {
    int has3 = 0;
    for (int i = 0; i < k; i++) if (s[i] == 3) has3 = 1;
    if (!has3) return 0;
    for (int i = 0; i < k; i++) {
        int a2 = s[i];
        if (a2 == 3 || a2 % 3 || ((a2 / 3) % 2) == 0) continue;
        int r2 = a2 / 3;
        for (int x = 0; x < k; x++) for (int y = x + 1; y < k; y++) for (int z = y + 1; z < k; z++) {
            int A[3] = {s[x], s[y], s[z]};
            if (A[0] % 6 || A[1] % 6 || A[2] % 6) continue;
            if (A[0] == a2 || A[1] == a2 || A[2] == a2) continue;
            long long r[4] = {r2, A[0] / 6, A[1] / 6, A[2] / 6};
            int ok = 1;
            for (int p = 0; p < 4 && ok; p++) for (int q = p + 1; q < 4 && ok; q++)
                if (g_(r[p], r[q]) != 1) ok = 0;
            if (ok) return 1;
        }
    }
    return 0;
}

/* compatible: a with every chosen pair gcd > 1 and every 3-/4-subtuple containing a Z-harmonic */
static int compatible(int a) {
    for (int i = 0; i < nch; i++) if (g_(a, chosen[i]) == 1) return 0;
    for (int i = 0; i < nch; i++) for (int j = i + 1; j < nch; j++) {
        int t[3] = {chosen[i], chosen[j], a};
        if (!zharm(t, 3)) return 0;
        for (int l = j + 1; l < nch; l++) {
            int u[4] = {chosen[i], chosen[j], chosen[l], a};
            if (!zharm(u, 4)) return 0;
        }
    }
    return 1;
}

/* ascending order of a (descending cofactor b = n/a); rem = remaining cofactor sum */
static void rec(int idx, long long rem) {
    if (exists_mode && count) return;
    if (rem == 0) {
        if (nch >= 5 && !prop47(chosen, nch)) {
            count++;
            if (!interset) { for (int i = 0; i < nd; i++) inter[i] = 0; for (int i = 0; i < nch; i++) for (int j = 0; j < nd; j++) if (D[j] == chosen[i]) inter[j] = 1; interset = 1; }
            else for (int j = 0; j < nd; j++) if (inter[j]) { int in = 0; for (int i = 0; i < nch; i++) if (chosen[i] == D[j]) in = 1; if (!in) inter[j] = 0; }
        }
        return;
    }
    /* remaining candidates D[idx..] in ascending a (descending cofactors); bound by suffix sums */
    long long suffix = 0;
    for (int i = idx; i < nd; i++) suffix += n_ / D[i];
    if (suffix < rem) return;
    for (int i = idx; i < nd; i++) {
        long long b = n_ / D[i];
        if (b > rem) continue;
        long long tail = 0;
        for (int j = i; j < nd; j++) tail += n_ / D[j];
        if (tail < rem) break; /* cofactors decrease with i, so later tails are smaller */
        if (!compatible(D[i])) continue;
        chosen[nch++] = D[i];
        rec(i + 1, rem - b);
        nch--;
    }
}

int main(int argc, char **argv) {
    int nmin = atoi(argv[1]), nmax = atoi(argv[2]);
    exists_mode = argc > 3 && argv[3][0] == 'e';
    static int allowed[1 << 16];
    int restricted = argc > 4;
    if (restricted)
        for (char *p = strtok(argv[4], ","); p; p = strtok(NULL, ",")) {
            int a = atoi(p);
            if (a > 0 && a < (1 << 16)) allowed[a] = 1;
        }
    for (int n = nmin; n <= nmax; n++) {
        n_ = n; nd = 0;
        for (int d = 3; d <= n; d++) /* ascending a */
            if (n % d == 0 && (!restricted || (d < (1 << 16) && allowed[d]))) D[nd++] = d;
        nch = 0; count = 0; interset = 0;
        rec(0, n);
        if (restricted && !count) {
            printf("%d 0 common:\n", n);
            fflush(stdout);
        } else if (count && exists_mode) {
            printf("%d admissible\n", n);
            fflush(stdout);
        } else if (count) {
            printf("%d %lld common:", n, count);
            for (int j = 0; j < nd; j++) if (inter[j]) printf(" %d", D[j]);
            printf("\n");
            fflush(stdout);
        }
    }
    return 0;
}
