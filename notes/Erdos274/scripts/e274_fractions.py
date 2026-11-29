"""Erdos 274 / Herzog-Schonheim: arithmetic frontier above 1440.

    python3 -I e274_fractions.py <nmin> <nmax> [maxterms]

For each n, lists the index sets a_1 < ... < a_k (k >= 5) a minimal counterexample of order n
could use, by the necessary conditions of Margolis and Schnabel (arXiv 1803.03569):
  * a_i are distinct divisors of n with a_i > 2 and sum 1/a_i = 1 (Lemma 2.3 a, b, d);
  * every subtuple of size <= 4 is Z-harmonic (Theorem B; for size 2 this is gcd > 1), and the
    whole tuple is not (Davenport-Mirsky-Newman-Rado), so k >= 5;
  * no 5-subtuple (3, 3r2, 6r3, 6r4, 6r5) with r2..r5 pairwise coprime and r2 odd
    (Proposition 4.7).
A tuple (a_1..a_r) is Z-harmonic if residues m_i exist with m_i != m_j mod gcd(a_i, a_j) for all
i < j (pairwise disjoint arithmetic progressions). Prints, for each n with at least one
admissible set, the number of sets and their common intersection (the format of
scripts/e274_frontier.c, so the outputs compare line for line). With "exists" instead of
maxterms, prints each n that has an admissible set together with the first set found; with
"sets", prints every admissible set, one per line (maxterms 60).
"""
from __future__ import annotations

import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd


def divisors(n: int) -> list[int]:
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


@lru_cache(maxsize=None)
def z_harmonic(t: tuple[int, ...]) -> bool:
    r = len(t)
    g = [[gcd(t[i], t[j]) for j in range(r)] for i in range(r)]
    if any(g[i][j] == 1 for i in range(r) for j in range(i + 1, r)):
        return False
    mods = []
    for i in range(r):
        L = 1
        for j in range(r):
            if j != i:
                L = L * g[i][j] // gcd(L, g[i][j])
        mods.append(L)
    assign = [0] * r

    def place(i: int) -> bool:
        if i == r:
            return True
        start = 1 if i == 0 else mods[i]
        for m in (range(1) if i == 0 else range(mods[i])):
            if all((m - assign[j]) % g[i][j] != 0 for j in range(i)):
                assign[i] = m
                if place(i + 1):
                    return True
        return False

    return place(0)


def prop47(t: tuple[int, ...]) -> bool:
    """True if some 5-subtuple has the form (3, 3r2, 6r3, 6r4, 6r5) with r2..r5 pairwise coprime
    and r2 odd (not G-harmonic for any G: Margolis-Schnabel, Proposition 4.7)."""
    if 3 not in t:
        return False
    threes = [a for a in t if a % 3 == 0 and a != 3 and (a // 3) % 2 == 1]
    sixes = [a for a in t if a % 6 == 0]
    for a2 in threes:
        r2 = a2 // 3
        for trio in combinations([a for a in sixes if a != a2], 3):
            rs = [r2] + [a // 6 for a in trio]
            if all(gcd(x, y) == 1 for x, y in combinations(rs, 2)):
                return True
    return False


def admissible_sets(n: int, maxterms: int, allowed: set[int] | None = None) -> list[tuple[int, ...]]:
    """All admissible sets for n, or only those inside `allowed` when it is given."""
    D = [d for d in divisors(n) if d > 2 and (allowed is None or d in allowed)]
    out: list[tuple[int, ...]] = []

    def rec(start: int, chosen: list[int], total: Fraction) -> None:
        if total == 1:
            if len(chosen) >= 5 and not prop47(tuple(chosen)):
                out.append(tuple(chosen))
            return
        if len(chosen) >= maxterms:
            return
        remaining = 1 - total
        for idx in range(start, len(D)):
            a = D[idx]
            if Fraction(1, a) > remaining:
                continue
            # bound: even taking all of the next (maxterms - len) largest reciprocals cannot reach
            rest = D[idx: idx + (maxterms - len(chosen))]
            if sum(Fraction(1, b) for b in rest) < remaining:
                break
            if any(gcd(a, b) == 1 for b in chosen):
                continue
            ok = True
            for size in (2, 3):
                for sub in combinations(chosen, size):
                    if not z_harmonic(tuple(sorted(sub + (a,)))):
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            chosen.append(a)
            rec(idx + 1, chosen, total + Fraction(1, a))
            chosen.pop()

    rec(0, [], Fraction(0))
    return out


class Found(Exception):
    pass


def has_admissible_set(n: int) -> tuple[int, ...] | None:
    """First admissible set for n in the same search order, or None (no term cap)."""
    D = [d for d in divisors(n) if d > 2]
    found: list[tuple[int, ...]] = []
    suffix = [Fraction(0)] * (len(D) + 1)
    for i in range(len(D) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + Fraction(1, D[i])

    def rec(start: int, chosen: list[int], total: Fraction) -> None:
        if total == 1:
            if len(chosen) >= 5 and not prop47(tuple(chosen)):
                found.append(tuple(chosen))
                raise Found
            return
        remaining = 1 - total
        if suffix[start] < remaining:
            return
        for idx in range(start, len(D)):
            a = D[idx]
            if Fraction(1, a) > remaining:
                continue
            if suffix[idx] < remaining:
                break
            if any(gcd(a, b) == 1 for b in chosen):
                continue
            if not all(z_harmonic(tuple(sorted(sub + (a,))))
                       for size in (2, 3) for sub in combinations(chosen, size)):
                continue
            chosen.append(a)
            rec(idx + 1, chosen, total + Fraction(1, a))
            chosen.pop()

    try:
        rec(0, [], Fraction(0))
    except Found:
        return found[0]
    return None


def main() -> None:
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    mode = sys.argv[3] if len(sys.argv) > 3 else "60"
    if mode == "exists":
        for n in range(nmin, nmax + 1):
            s = has_admissible_set(n)
            if s is not None:
                print(n, s, flush=True)
        return
    if mode == "sets":
        for n in range(nmin, nmax + 1):
            for s in admissible_sets(n, 60):
                print(n, *s)
        return
    maxterms = int(mode)
    for n in range(nmin, nmax + 1):
        sets = admissible_sets(n, maxterms)
        if sets:
            common = sorted(set.intersection(*(set(s) for s in sets)))
            print(n, len(sets), "common:", *common, flush=True)


if __name__ == "__main__":
    main()
