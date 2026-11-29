/* Minimal LRAT proof checker (RUP steps with hints only; RAT steps are rejected).
 *
 *   lratcheck formula.cnf proof.lrat [text]
 *
 * Binary format (default, as written by cadical --lrat): 'a' id lits 0 hints 0 | 'd' ids 0, every
 * number a little-endian base-128 varint of 2|x| + (x < 0) (ids are positive, so 2 id). Text format:
 * "id lits 0 hints 0" and "id d ids 0". Each added clause must follow by unit propagation from the
 * negation of its literals using exactly the hint clauses, in order: every hint must become unit
 * (its other literals false), and the last must become falsified. Prints "s VERIFIED UNSAT" only if
 * the empty clause is derived.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct { int64_t id; int32_t *lits; int32_t n; } clause_t;

static clause_t *tab;            /* open addressing hash on id */
static uint64_t cap = 1 << 22, used = 0;
static int8_t *val;              /* per variable: 0 unassigned, 1 true, -1 false (of the positive literal) */
static int nvars;
static int32_t *trail; static int ntrail;

static uint64_t hsh(int64_t id) { uint64_t x = (uint64_t)id * 0x9E3779B97F4A7C15ull; return x ^ (x >> 29); }

static void grow(void);
static void insert(int64_t id, int32_t *lits, int32_t n) {
    if ((used + 1) * 2 > cap) grow();
    uint64_t h = hsh(id) & (cap - 1);
    while (tab[h].id != 0) {
        if (tab[h].id == id) { fprintf(stderr, "duplicate id %lld\n", (long long)id); exit(1); }
        h = (h + 1) & (cap - 1);
    }
    tab[h].id = id; tab[h].lits = lits; tab[h].n = n; used++;
}
static clause_t *find(int64_t id) {
    uint64_t h = hsh(id) & (cap - 1);
    while (tab[h].id != 0) { if (tab[h].id == id) return &tab[h]; h = (h + 1) & (cap - 1); }
    return NULL;
}
static void grow(void) {
    clause_t *old = tab; uint64_t oc = cap;
    cap *= 2; tab = calloc(cap, sizeof(clause_t)); used = 0;
    for (uint64_t i = 0; i < oc; i++) if (old[i].id > 0) insert(old[i].id, old[i].lits, old[i].n);
    free(old);
}
static void delete_id(int64_t id) {
    clause_t *c = find(id);
    if (!c) { fprintf(stderr, "delete of unknown id %lld\n", (long long)id); exit(1); }
    free(c->lits);
    c->id = -1;   /* tombstone: keeps probe chains intact */
    c->lits = NULL; c->n = 0;
}

static int litval(int32_t l) { int v = val[abs(l)]; return l > 0 ? v : -v; }
static void assign(int32_t l) { val[abs(l)] = l > 0 ? 1 : -1; trail[ntrail++] = abs(l); }
static void undo(void) { while (ntrail) val[trail[--ntrail]] = 0; }

/* returns 1 if the RUP check with hints succeeds */
static int check_rup(int32_t *lits, int n, int64_t *hints, int nh) {
    for (int i = 0; i < n; i++) {
        int v = litval(lits[i]);
        if (v == -1) continue;           /* already false: fine */
        if (v == 1) { undo(); return 1; } /* clause contains l and -l: tautology, trivially implied */
        assign(-lits[i]);
    }
    for (int k = 0; k < nh; k++) {
        if (hints[k] < 0) { undo(); return 0; }   /* RAT not supported */
        clause_t *c = find(hints[k]);
        if (!c || c->id <= 0) { fprintf(stderr, "hint to missing clause %lld\n", (long long)hints[k]); undo(); return 0; }
        int32_t unit = 0; int nonfalse = 0;
        for (int i = 0; i < c->n; i++) {
            int v = litval(c->lits[i]);
            if (v == 1) { undo(); return 0; }     /* satisfied hint: invalid */
            if (v == 0) { nonfalse++; unit = c->lits[i]; }
        }
        if (nonfalse == 0) { undo(); return 1; }  /* conflict */
        if (nonfalse > 1) { undo(); return 0; }
        assign(unit);
    }
    undo();
    return 0;
}

static FILE *pf; static int textmode;
static int rd_byte(void) { return fgetc(pf); }
static int64_t rd_num(int *eof) {           /* returns signed value, sets eof */
    if (textmode) {
        long long x;
        if (fscanf(pf, "%lld", &x) != 1) { *eof = 1; return 0; }
        return x;
    }
    uint64_t u = 0; int shift = 0, b;
    do { b = rd_byte(); if (b == EOF) { *eof = 1; return 0; } u |= (uint64_t)(b & 0x7f) << shift; shift += 7; } while (b & 0x80);
    int64_t mag = (int64_t)(u >> 1);
    return (u & 1) ? -mag : mag;
}

int main(int argc, char **argv) {
    textmode = argc > 3 && !strcmp(argv[3], "text");
    FILE *cf = fopen(argv[1], "r");
    if (!cf) { perror("cnf"); return 1; }
    char line[1 << 16];
    int ncl = 0;
    while (fgets(line, sizeof line, cf)) {
        if (line[0] == 'c') continue;
        if (line[0] == 'p') { sscanf(line, "p cnf %d %d", &nvars, &ncl); break; }
    }
    tab = calloc(cap, sizeof(clause_t));
    val = calloc(nvars + 2, 1);
    trail = malloc(sizeof(int32_t) * (nvars + 2));
    int32_t buf[1 << 16]; int nb = 0; int64_t id = 0; int x;
    while (fscanf(cf, "%d", &x) == 1) {
        if (x == 0) { int32_t *l = malloc(sizeof(int32_t) * (nb ? nb : 1)); memcpy(l, buf, sizeof(int32_t) * nb); insert(++id, l, nb); nb = 0; }
        else buf[nb++] = x;
    }
    fclose(cf);
    if (id != ncl) { fprintf(stderr, "clause count mismatch %lld vs %d\n", (long long)id, ncl); return 1; }
    pf = fopen(argv[2], "rb");
    if (!pf) { perror("proof"); return 1; }
    long long added = 0, deleted = 0; int empty = 0;
    int64_t *hints = malloc(sizeof(int64_t) * (1 << 24));
    int32_t *lits = malloc(sizeof(int32_t) * (1 << 20));
    for (;;) {
        int eof = 0, isdel = 0; int64_t cid = 0;
        if (textmode) {
            cid = rd_num(&eof); if (eof) break;
            long pos = ftell(pf); int c;
            do c = fgetc(pf); while (c == ' ');
            if (c == 'd') isdel = 1; else fseek(pf, pos, SEEK_SET);
        } else {
            int c = rd_byte(); if (c == EOF) break;
            if (c == 'd') isdel = 1; else if (c != 'a') { fprintf(stderr, "bad step byte %d\n", c); return 1; }
            if (!isdel) { cid = rd_num(&eof); if (eof) break; }
        }
        if (isdel) {
            for (;;) { int64_t d = rd_num(&eof); if (eof) { fprintf(stderr, "eof in delete\n"); return 1; } if (d == 0) break; delete_id(d); deleted++; }
            continue;
        }
        int n = 0, nh = 0;
        for (;;) {
            int64_t l = rd_num(&eof);
            if (eof) { fprintf(stderr, "eof in clause\n"); return 1; }
            if (l == 0) break;
            if (l > nvars || -l > nvars) { fprintf(stderr, "literal %lld out of range\n", (long long)l); printf("s NOT VERIFIED\n"); return 1; }
            lits[n++] = (int32_t)l;
        }
        for (;;) { int64_t h = rd_num(&eof); if (eof) { fprintf(stderr, "eof in hints\n"); return 1; } if (h == 0) break; hints[nh++] = h; }
        if (!check_rup(lits, n, hints, nh)) { fprintf(stderr, "FAILED step %lld\n", (long long)cid); printf("s NOT VERIFIED\n"); return 1; }
        int32_t *l = malloc(sizeof(int32_t) * (n ? n : 1)); memcpy(l, lits, sizeof(int32_t) * n);
        insert(cid, l, n);
        added++;
        if (n == 0) { empty = 1; break; }
        if ((added & ((1 << 22) - 1)) == 0) { fprintf(stderr, "added %lld deleted %lld live %llu\n", added, deleted, (unsigned long long)used); }
    }
    printf("added %lld deleted %lld\n", added, deleted);
    if (empty) { printf("s VERIFIED UNSAT\n"); return 0; }
    printf("s NOT VERIFIED (no empty clause)\n");
    return 1;
}
