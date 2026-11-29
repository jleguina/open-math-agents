"""Coordinator's own tally of program 1 (apbb) for r_6(148), t = 96, written without the agent's code.

  python3 -I my_e142_p1.py <log> [<log> ...]

Reads every line that holds "RESULT k=6 n=148 t=96". The depth-20 subtrees are numbered by the
solver; a run job=J/NJ searched those with index = J mod NJ (NJ is 15 or 240), and a run that
also carries job2=J2/NJ2 searched, inside them, only the depth-30 subtrees with index2 = J2 mod
NJ2. Coverage is counted on the residues mod 240: a residue is covered by a job/15 run of its
class, by its own job/240 run, or by a full set of NJ2 sub-pieces that all report the same
subtrees2. Anything other than NONE, solutions=0 and subtrees=135186 is reported.
"""
import re
import sys

runs = []
odd = []
for path in sys.argv[1:]:
    for line in open(path, errors="replace"):
        if "RESULT k=6 n=148 t=96" not in line:
            continue
        m = re.search(r"RESULT k=6 n=148 t=96 (\S+) nodes=(\d+) solutions=(\d+) .*?job=(\d+)/(\d+) depth=(\d+) subtrees=(\d+)", line)
        if not m:
            odd.append(("unparsed", line.strip()))
            continue
        verdict, nodes, sols, j, nj, depth, sub = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6)), int(m.group(7))
        m2 = re.search(r"job2=(\d+)/(\d+) depth2=(\d+) subtrees2=(\d+)", line)
        second = tuple(int(x) for x in m2.groups()) if m2 else None
        if verdict != "NONE" or sols != 0 or depth != 20 or sub != 135186 or nj not in (15, 240):
            odd.append(("unexpected fields", line.strip()))
        runs.append((j, nj, nodes, second))

full = {}      # residue mod 240 -> list of sources
parts = {}     # residue -> {(nj2, depth2): {j2: subtrees2}}
for j, nj, nodes, second in runs:
    if second is None:
        for r in range(240):
            if r % nj == j:
                full.setdefault(r, []).append("job %d/%d" % (j, nj))
    else:
        j2, nj2, d2, s2 = second
        if nj != 240:
            odd.append(("second-level split of a job/15 run", str((j, nj, second))))
            continue
        parts.setdefault(j, {}).setdefault((nj2, d2), {})[j2] = s2

for r, splits in sorted(parts.items()):
    for (nj2, d2), got in sorted(splits.items()):
        missing = [x for x in range(nj2) if x not in got]
        counts = set(got.values())
        state = "complete" if not missing and len(counts) == 1 else "INCOMPLETE"
        print("piece %d/240 split %d ways at depth %d: %d done, missing %s, subtrees2 %s: %s"
              % (r, nj2, d2, len(got), missing, sorted(counts), state))
        if state == "complete":
            full.setdefault(r, []).append("%d sub-pieces" % nj2)

missing = [r for r in range(240) if r not in full]
print("runs read:", len(runs), " total nodes:", sum(x[2] for x in runs))
print("residues mod 240 covered:", 240 - len(missing), " missing:", missing)
print("classes mod 15 fully covered:", sorted(c for c in range(15) if all(r in full for r in range(240) if r % 15 == c)))
print("anomalies:", len(odd))
for kind, text in odd:
    print("  ", kind, ":", text[:200])
