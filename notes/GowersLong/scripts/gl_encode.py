"""DIMACS encoding: is there a 2-increasing sequence of length L in [r] x [s] x [t]?

    python3 -I gl_encode.py r s t L out.cnf

Gowers-Long (arXiv:1609.08688): a <_2 b iff a_i < b_i for at least two coordinates i; a sequence is
2-increasing if a_k <_2 a_l whenever k < l.

Position encoding: position k holds a triple; coordinate i is order-encoded by booleans
G[k][i][v] = [x_{k,i} >= v] for v = 2..n_i. LT[k][l][i] (k < l) is equivalent to x_{k,i} < x_{l,i};
every pair k < l needs at least two of LT[k][l][0..2].

Symmetry reduction (each step maps solutions to solutions, so it loses nothing):
  * the first triple can be lowered to (1,1,1) and the last raised to (r,s,t): lowering the first
    element keeps every comparison with later elements, raising the last keeps every comparison
    with earlier ones;
  * permuting coordinates of equal side length maps solutions to solutions and fixes the first
    and last triples, so the second triple may be sorted on those coordinates;
  * reversal (k -> L-1-k, v -> n_i+1-v in every coordinate) maps solutions to solutions and swaps
    the first and last triples. For a cube we require min(x_1) + max(x_{L-2}) <= n + 1: reversal
    exchanges a = min(x_1) and b = n + 1 - max(x_{L-2}), and permutations change neither. For a
    box with a coordinate c of unique side length we require x_{1,c} + x_{L-2,c} <= n_c + 1, which
    reversal reflects and the permutations of the other coordinates leave alone.
Redundant clauses: per-coordinate transitivity of LT and its converse.
"""
import sys
from itertools import combinations


def main() -> None:
    r, s, t, L = (int(a) for a in sys.argv[1:5])
    out = sys.argv[5]
    sides = [r, s, t]
    nv = 0
    clauses = []

    def new():
        nonlocal nv
        nv += 1
        return nv

    TRUE = new()
    clauses.append([TRUE])
    FALSE = -TRUE
    G = [[[None] * (sides[i] + 2) for i in range(3)] for _ in range(L)]
    for k in range(L):
        for i in range(3):
            G[k][i][1] = TRUE
            G[k][i][sides[i] + 1] = FALSE
            for v in range(2, sides[i] + 1):
                G[k][i][v] = new()
            for v in range(2, sides[i] + 1):
                clauses.append([-G[k][i][v], G[k][i][v - 1]])

    def ge(k, i, v):
        if v <= 1:
            return TRUE
        if v > sides[i]:
            return FALSE
        return G[k][i][v]

    LT = {}
    for k, l in combinations(range(L), 2):
        for i in range(3):
            x = new()
            LT[(k, l, i)] = x
            n_i = sides[i]
            for v in range(1, n_i + 1):
                # x -> ([x_k >= v] -> [x_l >= v+1])
                clauses.append([-x, -ge(k, i, v), ge(l, i, v + 1)])
                # not x -> ([x_l >= v] -> [x_k >= v])   (x_l <= x_k)
                clauses.append([x, -ge(l, i, v), ge(k, i, v)])
        a, b, c = (LT[(k, l, i)] for i in range(3))
        clauses += [[a, b], [a, c], [b, c]]
    for k, l, m in combinations(range(L), 3):
        for i in range(3):
            clauses.append([-LT[(k, l, i)], -LT[(l, m, i)], LT[(k, m, i)]])

    # first = (1,1,1), last = (r,s,t)
    for i in range(3):
        clauses.append([-ge(0, i, 2)])
        clauses.append([ge(L - 1, i, sides[i])])

    cube = r == s == t
    if L >= 4:
        # sort equal sides of the second triple
        for i, j in ((0, 1), (1, 2)):
            if sides[i] == sides[j]:
                for v in range(2, sides[i] + 1):
                    clauses.append([-ge(1, i, v), ge(1, j, v)])
        if cube:
            n = r
            # min(x_1) = x_{1,0} after sorting; require x_{1,0} + x_{L-2,i} <= n + 1 for all i
            for i in range(3):
                for v in range(1, n + 1):
                    clauses.append([-ge(1, 0, v), -ge(L - 2, i, n + 2 - v)])
        else:
            unique = [c for c in range(3) if sides.count(sides[c]) == 1]
            c = unique[0]
            n_c = sides[c]
            for v in range(1, n_c + 1):
                clauses.append([-ge(1, c, v), -ge(L - 2, c, n_c + 2 - v)])

    with open(out, "w") as fh:
        fh.write(f"p cnf {nv} {len(clauses)}\n")
        for cl in clauses:
            fh.write(" ".join(map(str, cl)) + " 0\n")
    print(f"{out}: {nv} vars, {len(clauses)} clauses")


if __name__ == "__main__":
    main()
