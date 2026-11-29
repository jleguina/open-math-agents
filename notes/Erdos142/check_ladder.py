"""Coordinator's own check of the k = 6 ladder and of the jumps above it, written without the
agent's code.

  python3 -I my_e142_ladder.py <b003005.txt> <log> [<log> ...]

The b-file gives the published R(n) = r_6(n). A ladder line is a run of the search at n with
t = R(n-1) + 1 and no splitting: it must say FOUND exactly when R(n) = R(n-1) + 1, and a FOUND
line's SOLUTION must be t distinct points of [1, n] with no 6-term progression. Together with the
split control runs at the stays above 140 this re-derives every value the n = 148 search uses.
"""
import re
import sys

R = {}
for line in open(sys.argv[1]):
    parts = line.split()
    if len(parts) == 2 and parts[0].isdigit():
        R[int(parts[0])] = int(parts[1])

seen = {}
bad = []
for path in sys.argv[2:]:
    for line in open(path, errors="replace"):
        m = re.search(r"RESULT k=6 n=(\d+) t=(\d+) (\S+) nodes=(\d+) solutions=(\d+) .*?job=(\d+)/(\d+)", line)
        if not m:
            continue
        n, t, verdict, nj = int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(7))
        if nj != 1 or n > 147:
            continue
        if t != R[n - 1] + 1:
            bad.append((n, "t is not R(n-1)+1"))
            continue
        jump = R[n] == R[n - 1] + 1
        if (verdict == "FOUND") != jump:
            bad.append((n, "verdict %s against the table" % verdict))
        if verdict == "FOUND":
            ms = re.search(r"SOLUTION size=(\d+) : ([\d ]+?) RESULT", line)
            if not ms:
                bad.append((n, "no solution printed"))
            else:
                pts = [int(x) for x in ms.group(2).split()]
                S = set(pts)
                ok = len(pts) == t == len(S) == int(ms.group(1)) and min(pts) >= 1 and max(pts) <= n
                ap = any(all(a + i * d in S for i in range(6)) for a in S for d in range(1, n))
                if not ok or ap:
                    bad.append((n, "solution fails the check"))
        seen[n] = verdict
missing = [n for n in range(3, 141) if n not in seen]
print("ladder steps read:", len(seen), " range:", min(seen), "to", max(seen))
print("missing n in 3..140:", missing)
print("jumps (FOUND):", sum(1 for v in seen.values() if v == "FOUND"), " stays (NONE):", sum(1 for v in seen.values() if v == "NONE"))
print("problems:", bad)
