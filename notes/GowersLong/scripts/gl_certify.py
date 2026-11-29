"""Certified UNSAT runs for Gowers-Long boxes: cadical with an LRAT proof, checked by lratcheck.

    python3 -I gl_certify.py <max_vol> <log.tsv> [cubes_up_to]

Boxes r <= s <= t with rst <= max_vol and L = isqrt(rst) + 1 <= rs (the cases where the pigeonhole
bound rs does not already exclude length L), plus the cubes n <= cubes_up_to at L =
floor(n^{3/2}) + 1. For each: encode (gl_encode.py), solve with cadical writing a binary LRAT
proof, check the proof with scripts/lratcheck (an independent RUP checker), log the outcome, and
delete the proof. A SAT answer is decoded and checked by gl_decode.py instead. Already logged boxes
are skipped.
"""
import math
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data" / "gl" / "cert"


def cases(max_vol, cubes):
    out = []
    for r in range(1, 40):
        for s in range(r, 200):
            if r * s * s > max_vol:
                break
            for t in range(s, 1000):
                v = r * s * t
                if v > max_vol:
                    break
                if r == s == t:
                    continue
                L = math.isqrt(v) + 1
                if L <= r * s:
                    out.append((v, r, s, t, L))
    for n in range(2, cubes + 1):
        L = math.isqrt(n ** 3) + 1
        out.append((n ** 3, n, n, n, L))
    out.sort()
    return out


def main():
    max_vol, log = int(sys.argv[1]), Path(sys.argv[2])
    cubes = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    DATA.mkdir(parents=True, exist_ok=True)
    done = set()
    if log.exists():
        for line in log.read_text().splitlines():
            done.add(tuple(line.split("\t")[:4]))
    for v, r, s, t, L in cases(max_vol, cubes):
        key = (str(r), str(s), str(t), str(L))
        if key in done:
            continue
        cnf = DATA / f"b{r}_{s}_{t}_{L}.cnf"
        prf = DATA / f"b{r}_{s}_{t}_{L}.lrat"
        subprocess.run(["python3", "-I", str(HERE / "gl_encode.py"), str(r), str(s), str(t), str(L), str(cnf)],
                       check=True, capture_output=True)
        t0 = time.time()
        res = subprocess.run(["nice", "-n", "15", "cadical", "-q", "--lrat=1", str(cnf), str(prf)],
                             capture_output=True, text=True)
        solve = time.time() - t0
        status, check, size = "UNKNOWN", "", 0
        if "s UNSATISFIABLE" in res.stdout:
            status = "UNSAT"
            size = prf.stat().st_size
            t1 = time.time()
            chk = subprocess.run(["nice", "-n", "15", str(HERE / "lratcheck"), str(cnf), str(prf)],
                                 capture_output=True, text=True)
            check = ("VERIFIED" if "s VERIFIED UNSAT" in chk.stdout else "CHECK-FAILED") + f" {time.time() - t1:.1f}s"
        elif "s SATISFIABLE" in res.stdout:
            status = "SAT"
            outp = DATA / f"b{r}_{s}_{t}_{L}.out"
            outp.write_text(res.stdout)
            chk = subprocess.run(["python3", "-I", str(HERE / "gl_decode.py"), str(r), str(s), str(t), str(L), str(outp)],
                                 capture_output=True, text=True).stdout
            check = chk.strip().splitlines()[-1]
            print("!!! SAT", r, s, t, L, check, flush=True)
        for p in (cnf, prf):
            if p.exists():
                p.unlink()
        with log.open("a") as fh:
            fh.write(f"{r}\t{s}\t{t}\t{L}\t{v}\t{status}\t{solve:.1f}s\t{size}\t{check}\n")
        print(r, s, t, L, v, status, f"{solve:.1f}s", check, flush=True)


if __name__ == "__main__":
    main()
