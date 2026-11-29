"""Assemble the order-1440 table for the Herzog-Schonheim check.

    python3 -I e274_table.py <data/e274 dir> <out table.tsv>

Inputs (all in <dir>):
  phase1_{a,b,c}.txt   loose pyramidal test + LowIndexSubgroups CORE check (e274_phase1.g)
  phase1b_{a,b,c}.txt  for the loosely pyramidal ids: PyrChain and PyrTower (BFF definition) and,
                       if not pyramidal, the LowIndexSubgroups CORE check (e274_phase1b.g)
  pyronly_d.txt        PyrTower and PyrChain for the loosely non-pyramidal ids (e274_pyronly.g)
  route1_*.txt         `id depth d` from the GAP searches (e274_phase2b.g, e274_phase2c.g)
  route2_*.txt         `id indices ... depth d|na` from the C search on ConjugacyClassesSubgroups
                       exports (e274_route2.sh)
One row per SmallGroup id 1..5958. A row passes when the group is pyramidal by both tests, or
both routes agree that some CORE index is missing, or both routes agree on a depth < 9 from
exhaustive searches. Everything else is reported as open.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

CORE = [4, 6, 8, 12, 16, 18, 24, 30, 32]
N = 5958


def read_lines(d: Path, pattern: str) -> list[str]:
    out: list[str] = []
    for f in sorted(d.glob(pattern)):
        out.extend(f.read_text().splitlines())
    return out


def main() -> None:
    d = Path(sys.argv[1])
    loose: dict[int, tuple[str, str]] = {}
    for line in read_lines(d, "phase1_[abc].txt"):
        parts = line.split(maxsplit=2)
        loose[int(parts[0])] = (parts[1], parts[2] if len(parts) > 2 else "")
    bff: dict[int, tuple[str, str]] = {}
    for line in read_lines(d, "phase1b_[abc].txt"):
        parts = line.split(maxsplit=2)
        bff[int(parts[0])] = (parts[1], parts[2] if len(parts) > 2 else "")
    pyr: dict[int, tuple[bool, bool]] = {}
    for line in read_lines(d, "pyronly_d.txt"):
        m = re.match(r"(\d+) tower=(\w+) chain=(\w+)", line)
        if m:
            pyr[int(m.group(1))] = (m.group(2) == "true", m.group(3) == "true")
    r1: dict[int, str] = {}
    for line in read_lines(d, "route1_*.txt"):
        parts = line.split()
        r1[int(parts[0])] = parts[2] if parts[1] == "depth" else "9"
    r2: dict[int, tuple[list[int], str]] = {}
    for line in read_lines(d, "route2_*.txt"):
        m = re.match(r"(\d+) indices([\d ]*) depth (\S+)", line)
        if m:
            r2[int(m.group(1))] = ([int(x) for x in m.group(2).split()], m.group(3))

    header = ["id", "pyr_tower", "pyr_chain", "core_indices_route1", "core_indices_route2",
              "depth_route1", "depth_route2", "exhaustive", "status"]
    rows = ["\t".join(header)]
    summary: dict[str, int] = {}
    for i in range(1, N + 1):
        lk, lextra = loose.get(i, ("absent", ""))
        if lk == "pyramidal":
            bk, bextra = bff.get(i, ("absent", ""))
            if bk == "bff_pyramidal":
                tower = chain = "true"
                kind, extra = "pyramidal", ""
            elif bk in ("candidate", "missing"):
                tower = chain = "false"
                kind, extra = bk, bextra
            else:
                tower = chain = "?"
                kind, extra = "open", bk
        elif lk in ("candidate", "missing"):
            t, c = pyr.get(i, (None, None))
            tower = "?" if t is None else str(t).lower()
            chain = "?" if c is None else str(c).lower()
            kind, extra = (lk, lextra) if (t is False and c is False) else ("open", "pyramidal-test")
        else:
            tower = chain = "?"
            kind, extra = "open", "absent"
        if kind == "pyramidal":
            row = [str(i), tower, chain, "-", "-", "-", "-", "-", "pass:pyramidal"]
        elif kind in ("candidate", "missing"):
            ind1 = "all" if kind == "candidate" else "missing" + extra.replace(" ", "")
            ind2, dep2 = r2.get(i, (None, None))
            if ind2 is None:
                ind2s = "not-run"
            elif ind2 == CORE:
                ind2s = "all"
            else:
                ind2s = "missing[" + ",".join(str(a) for a in CORE if a not in ind2) + "]"
            dep1 = r1.get(i, "not-run")
            if kind == "missing":
                status = "pass:missing-index" if ind2s == ind1 else "open:index-check"
                row = [str(i), tower, chain, ind1, ind2s, "-", str(dep2), "-", status]
            else:
                if ind2s != "all":
                    status = "open:index-check"
                elif dep1 == "not-run" or dep2 in (None, "na"):
                    status = "open:not-run"
                elif dep1 == dep2 and int(dep1) < 9:
                    status = "pass:core-not-harmonic"
                elif dep1 == dep2:
                    status = "open:core-harmonic"
                else:
                    status = "open:depth-disagreement"
                row = [str(i), tower, chain, ind1, ind2s, dep1, str(dep2), "yes", status]
        else:
            row = [str(i), tower, chain, "-", "-", "-", "-", "-", "open:" + extra]
        summary[row[-1]] = summary.get(row[-1], 0) + 1
        rows.append("\t".join(row))
    Path(sys.argv[2]).write_text("\n".join(rows) + "\n")
    print(summary)


if __name__ == "__main__":
    main()
