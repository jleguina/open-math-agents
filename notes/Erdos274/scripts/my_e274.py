"""Orchestrator's own enumeration of admissible index sets for the Herzog-Schonheim order bound.

    my_e274.py <n from> <n to>

Written from the definition in attempts/kourovka/NOTES.txt (D3), sharing no code with the agent's two
programs. For each n: sets S of divisors of n, all > 2, pairwise distinct, with sum of 1/a equal to 1,
at least 5 elements, every 2-, 3- and 4-element subset Z-harmonic (integers m_i exist with
m_i != m_j mod gcd(a_i, a_j) for all pairs), and no 5-element subset {3, 3 r2, 6 r3, 6 r4, 6 r5} with
r2, ..., r5 pairwise coprime and r2 odd. Prints the count per n and the intersection of all sets.
"""
from __future__ import annotations

import sys
from functools import lru_cache
from itertools import combinations
from math import gcd


def lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


@lru_cache(maxsize=None)
def z_harmonic(tup: tuple[int, ...]) -> bool:
    """Do residues m_i exist with m_i != m_j mod gcd(a_i, a_j) for all i < j? Exhaustive backtracking."""
    k = len(tup)
    g = [[gcd(tup[i], tup[j]) for j in range(k)] for i in range(k)]
    if any(g[i][j] == 1 for i in range(k) for j in range(i + 1, k)):
        return False
    # m_i only matters modulo the lcm of its gcds with the others
    mod = []
    for i in range(k):
        m = 1
        for j in range(k):
            if j != i:
                m = lcm(m, g[i][j])
        mod.append(m)
    order = sorted(range(k), key=lambda i: mod[i])
    chosen: dict[int, int] = {}

    def place(pos: int) -> bool:
        if pos == k:
            return True
        i = order[pos]
        rng = range(1) if pos == 0 else range(mod[i])  # translate so that the first residue is 0
        for m in rng:
            if all((m - chosen[j]) % g[i][j] != 0 for j in chosen):
                chosen[i] = m
                if place(pos + 1):
                    del chosen[i]
                    return True
                del chosen[i]
        return False

    return place(0)


def has_bad_five(s: tuple[int, ...]) -> bool:
    if 3 not in s:
        return False
    odd_multiples = [a for a in s if a != 3 and a % 3 == 0 and (a // 3) % 2 == 1]
    six_multiples = [a for a in s if a % 6 == 0]
    for b in odd_multiples:
        r2 = b // 3
        for trio in combinations(six_multiples, 3):
            if b in trio:
                continue
            rs = [r2] + [a // 6 for a in trio]
            if all(gcd(rs[i], rs[j]) == 1 for i in range(4) for j in range(i + 1, 4)):
                return True
    return False


def admissible_sets(n: int) -> list[tuple[int, ...]]:
    divisors = [d for d in range(3, n + 1) if n % d == 0]
    found: list[tuple[int, ...]] = []
    cof = [n // d for d in divisors]  # decreasing; a set sums to 1 exactly when its cofactors sum to n
    suffix = [0] * (len(cof) + 1)
    for i in range(len(cof) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + cof[i]

    def extend(start: int, left: int, cur: list[int]) -> None:
        if left == 0:
            s = tuple(cur)
            if len(s) >= 5 and not has_bad_five(s):
                found.append(s)
            return
        for i in range(start, len(divisors)):
            if suffix[i] < left:
                return
            if cof[i] > left:
                continue
            a = divisors[i]
            if any(gcd(a, b) == 1 for b in cur):
                continue
            if any(not z_harmonic(tuple(sorted(sub + (a,)))) for r in (2, 3) for sub in combinations(cur, r)):
                continue
            cur.append(a)
            extend(i + 1, left - cof[i], cur)
            cur.pop()

    extend(0, n, [])
    return found


def main() -> None:
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        sets = admissible_sets(n)
        if sets:
            common = set(sets[0])
            for s in sets[1:]:
                common &= set(s)
            print(f"{n}: {len(sets)} sets, common {sorted(common)}", flush=True)
    print(f"done {lo}..{hi}")


if __name__ == "__main__":
    main()
