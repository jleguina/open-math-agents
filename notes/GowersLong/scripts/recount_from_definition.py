"""Orchestrator's own recount for the Gowers-Long note: exact maximum length of a 2-increasing
sequence in the box [r] x [s] x [t], straight from the definition (for positions k < l the l-th
triple is strictly larger than the k-th in at least two of the three coordinates).

    python3 -I my_gl.py <max side> [<compare.tsv of the agent>]

No symmetry reduction and no encoding: depth-first search over sequences, with the set of points
that are 2-above every chosen point kept as a bitmask, and a chain-cover bound for pruning.
"""
import itertools
import sys


def box_max(r, s, t):
    pts = list(itertools.product(range(r), range(s), range(t)))
    n = len(pts)
    above = [0] * n
    for i, a in enumerate(pts):
        m = 0
        for j, b in enumerate(pts):
            if (b[0] > a[0]) + (b[1] > a[1]) + (b[2] > a[2]) >= 2:
                m |= 1 << j
        above[i] = m
    # Upper bound for what a candidate set can still add: any two triples of a 2-increasing sequence
    # differ in at least two coordinates, so their (x, y) pairs are distinct, and likewise (x, z)
    # and (y, z).
    xy = [a[0] * s + a[1] for a in pts]
    xz = [a[0] * t + a[2] for a in pts]
    yz = [a[1] * t + a[2] for a in pts]
    best = 0

    def bound(c):
        sxy, sxz, syz = set(), set(), set()
        while c:
            low = c & -c
            j = low.bit_length() - 1
            sxy.add(xy[j]); sxz.add(xz[j]); syz.add(yz[j])
            c ^= low
        return min(len(sxy), len(sxz), len(syz))

    def dfs(length, c):
        nonlocal best
        if length > best:
            best = length
        if not c or length + bound(c) <= best:
            return
        rest = c
        while rest:
            low = rest & -rest
            j = low.bit_length() - 1
            rest ^= low
            dfs(length + 1, c & above[j])
            if length + bound(c) <= best:
                return

    # the first triple: any point; candidates after it are the points 2-above it
    for i in range(n):
        dfs(1, above[i])
    return best


def main():
    top = int(sys.argv[1])
    agent = {}
    if len(sys.argv) > 2:
        for line in open(sys.argv[2]):
            p = line.rstrip("\n").split("\t")
            agent[line] = p
    rows = []
    for r in range(1, top + 1):
        for s in range(r, top + 1):
            for t in range(s, top + 1):
                m = box_max(r, s, t)
                rows.append((r, s, t, m))
                print(f"{r}\t{s}\t{t}\t{m}\t{int((r * s * t) ** 0.5 + 1e-9)}", flush=True)


main()
