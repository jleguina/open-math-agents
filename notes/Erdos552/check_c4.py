"""Orchestrator's own check of the Ramsey certificates for R(C4, K_{1,n}).

    python3 -I my_c4.py <root> <CERTS.tsv>

A graph G on N vertices that has no 4-cycle and minimum degree at least N - n shows
R(C4, K_{1,n}) >= N + 1: G has no C4, and a vertex of the complement has degree at most
N - 1 - (N - n) = n - 1, so the complement has no star K_{1,n}. For each line of the index this
reads the edge list ("u v" per line, vertices 0..N-1) and checks: vertex range, no loop, no repeated
edge, minimum degree at least N - n, and no two vertices with two common neighbors (no C4).
Written from the definitions; shares no code with the finding agent's checkers.
"""
import csv
import sys
from itertools import combinations


def check(path, n, N):
    adj = [set() for _ in range(N)]
    edges = 0
    for line in open(path):
        parts = line.split()
        if not parts:
            continue
        if len(parts) != 2:
            return f"bad line {line!r}"
        u, v = int(parts[0]), int(parts[1])
        if not (0 <= u < N and 0 <= v < N):
            return f"vertex out of range in {line!r}"
        if u == v:
            return "loop"
        if v in adj[u]:
            return f"repeated edge {u} {v}"
        adj[u].add(v)
        adj[v].add(u)
        edges += 1
    mindeg = min(len(a) for a in adj)
    if mindeg < N - n:
        return f"minimum degree {mindeg} < {N - n}"
    for u, v in combinations(range(N), 2):
        if len(adj[u] & adj[v]) >= 2:
            return f"4-cycle through {u} and {v}"
    return f"ok edges={edges} mindeg={mindeg}"


def main():
    root, index = sys.argv[1], sys.argv[2]
    bad = 0
    rows = list(csv.DictReader(open(index), delimiter="\t"))
    for r in rows:
        n, N = int(r["n"]), int(r["N"])
        assert int(r["min_degree_required"]) == N - n, (n, N, r["min_degree_required"])
        assert r["bound"].replace(" ", "").startswith(f"R(C4,K_{{1,{n}}})>={N + 1}"), r["bound"]
        res = check(f"{root}/{r['file']}", n, N)
        if not res.startswith("ok"):
            bad += 1
        print(n, N, res, "|", r["prior_art"][:40])
    print("certificates:", len(rows), "failed:", bad)


main()
