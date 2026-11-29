"""Coordinator's own tally of program 2 (indep) for r_6(148), t = 96, written without the agent's code.

  python3 -I my_e142_p2.py <log> [<log> ...]

Reads every line that holds "INDEP k=6 n=148 t=96". A run part=P/NP searched the depth-20
subtrees with index = P mod NP (NP is 40 or 160). Coverage is counted on the residues mod 160.
Anything other than NONE, depth 20 and seen=135186 is reported.
"""
import re
import sys

runs = []
odd = []
for path in sys.argv[1:]:
    for line in open(path, errors="replace"):
        if "INDEP k=6 n=148 t=96" not in line:
            continue
        m = re.search(r"INDEP k=6 n=148 t=96 (\S+) visited=(\d+) .*?part=(\d+)/(\d+) depth=(\d+) seen=(\d+)", line)
        if not m:
            odd.append(("unparsed", line.strip()))
            continue
        verdict, nodes, p, np_, depth, seen = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6))
        if verdict != "NONE" or depth != 20 or seen != 135186 or np_ not in (40, 160):
            odd.append(("unexpected fields", line.strip()))
        runs.append((p, np_, nodes))

cover = [0] * 160
for p, np_, nodes in runs:
    for r in range(160):
        if r % np_ == p:
            cover[r] += 1
print("runs read:", len(runs), " total nodes:", sum(x[2] for x in runs))
print("residues mod 160 covered once:", sum(1 for c in cover if c == 1),
      " missing:", [r for r in range(160) if cover[r] == 0],
      " more than once:", [r for r in range(160) if cover[r] > 1])
print("anomalies:", len(odd))
for kind, text in odd:
    print("  ", kind, ":", text[:200])
