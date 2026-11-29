/* Erdos 274 / HSC, second route: exhaustive search for pairwise disjoint left cosets with the
 * indices of CORE = 4, 6, 8, 12, 16, 18, 24, 30, 32, from the coset-label file written by
 * e274_export.g. Appends "<id> indices <CORE indices present> depth <d>" to the results file
 * (or prints it), d the length of the longest prefix of CORE realised by pairwise disjoint
 * cosets (9 means CORE is harmonic; "na" if some CORE index has no subgroup).
 *
 *   e274_search <g<id>.txt> [results file, appended]
 *
 * Method: for L = 2, 3, ..., 9 decide whether the prefix of length L is realisable, by
 * depth-first search with forward checking (after each choice, every later level keeps only the
 * cosets disjoint from the chosen one; a branch dies when a level up to L becomes empty). The
 * first coset is taken to contain the identity (left translation), so it is one of the index-4
 * subgroups themselves; all of them are tried (no conjugation reduction). Exhaustive.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 1440
#define W ((MAXN + 63) / 64)
#define MAXC 200000

static const int CORE[9] = {4, 6, 8, 12, 16, 18, 24, 30, 32};
typedef struct { uint64_t b[W]; } set_t;

static set_t *cos[9];      /* cosets per level (level 0: index-4 subgroups) */
static int ncos[9];
static int L;              /* current prefix length */

static int disjoint(const set_t *a, const set_t *b) {
    for (int i = 0; i < W; i++) if (a->b[i] & b->b[i]) return 0;
    return 1;
}

/* cand[l] = indices (into cos[l]) still disjoint from everything chosen, for levels l < L */
static int search(int level, int **cand, int *ncand) {
    if (level == L) return 1;
    int *newc[9], newn[9];
    for (int t = 0; t < ncand[level]; t++) {
        const set_t *c = &cos[level][cand[level][t]];
        int dead = 0;
        for (int l = level + 1; l < L; l++) {
            newc[l] = malloc(sizeof(int) * (ncand[l] ? ncand[l] : 1));
            newn[l] = 0;
            for (int s = 0; s < ncand[l]; s++)
                if (disjoint(c, &cos[l][cand[l][s]])) newc[l][newn[l]++] = cand[l][s];
            if (newn[l] == 0) { dead = 1; for (int m = level + 1; m <= l; m++) free(newc[m]); break; }
        }
        if (dead) continue;
        int ok = search(level + 1, newc, newn);
        for (int l = level + 1; l < L; l++) free(newc[l]);
        if (ok) return 1;
    }
    return 0;
}

static int prefix_realisable(int len) {
    L = len;
    int *cand[9], ncand[9];
    for (int u = 0; u < ncos[0]; u++) {
        const set_t *s0 = &cos[0][u];
        int dead = 0;
        for (int l = 1; l < L; l++) {
            cand[l] = malloc(sizeof(int) * (ncos[l] ? ncos[l] : 1));
            ncand[l] = 0;
            for (int s = 0; s < ncos[l]; s++) if (disjoint(s0, &cos[l][s])) cand[l][ncand[l]++] = s;
            if (ncand[l] == 0) { dead = 1; for (int m = 1; m <= l; m++) free(cand[m]); break; }
        }
        if (dead) continue;
        int ok = (L == 1) ? 1 : search(1, cand, ncand);
        for (int l = 1; l < L; l++) free(cand[l]);
        if (ok) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror("open"); return 2; }
    int id, n, idpos, ns;
    if (fscanf(f, "group %d %d %d %d", &id, &n, &idpos, &ns) != 4 || n > MAXN) { fprintf(stderr, "bad header\n"); return 2; }
    for (int l = 0; l < 9; l++) { cos[l] = calloc(MAXC, sizeof(set_t)); ncos[l] = 0; }
    static int lab[MAXN];
    for (int s = 0; s < ns; s++) {
        int a;
        if (fscanf(f, "%d", &a) != 1) { fprintf(stderr, "bad subgroup\n"); return 2; }
        for (int j = 0; j < n; j++) if (fscanf(f, "%d", &lab[j]) != 1) { fprintf(stderr, "bad label\n"); return 2; }
        int level = -1;
        for (int l = 0; l < 9; l++) if (CORE[l] == a) level = l;
        if (level < 0) continue;
        int cnt[64] = {0};
        for (int j = 0; j < n; j++) { if (lab[j] < 0 || lab[j] >= a) { fprintf(stderr, "label range\n"); return 2; } cnt[lab[j]]++; }
        for (int k = 0; k < a; k++) if (cnt[k] != n / a) { fprintf(stderr, "coset size\n"); return 2; }
        if (level == 0) {
            set_t *t = &cos[0][ncos[0]++];
            memset(t, 0, sizeof *t);
            for (int j = 0; j < n; j++) if (lab[j] == lab[idpos]) t->b[j / 64] |= 1ULL << (j % 64);
        } else {
            for (int k = 0; k < a; k++) {
                if (ncos[level] >= MAXC) { fprintf(stderr, "too many cosets\n"); return 2; }
                set_t *t = &cos[level][ncos[level]++];
                memset(t, 0, sizeof *t);
                for (int j = 0; j < n; j++) if (lab[j] == k) t->b[j / 64] |= 1ULL << (j % 64);
            }
        }
    }
    FILE *out = argc > 2 ? fopen(argv[2], "a") : stdout;
    if (!out) { perror("results"); return 2; }
    fprintf(out, "%d indices", id);
    int all = 1;
    for (int l = 0; l < 9; l++) { if (ncos[l] > 0) fprintf(out, " %d", CORE[l]); else all = 0; }
    if (all) {
        int depth = 1;
        for (int len = 2; len <= 9; len++) { if (prefix_realisable(len)) depth = len; else break; }
        fprintf(out, " depth %d\n", depth);
    } else {
        fprintf(out, " depth na\n");
    }
    if (out != stdout) fclose(out);
    return 0;
}
