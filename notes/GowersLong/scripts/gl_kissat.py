"""Second-solver agreement for the certified Gowers-Long cases: kissat on the same CNFs.

    python3 -I gl_kissat.py <certified.tsv> <log.tsv>

For every case in the certified log (cadical + LRAT + lratcheck), regenerates the CNF with
gl_encode.py (deterministic) and runs kissat on it; logs kissat's answer and time, and flags any
disagreement with the certified answer. Cases already in the output log are skipped.
"""
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TMP = HERE.parent / "data" / "gl" / "kissat"


def main():
    cert, log = Path(sys.argv[1]), Path(sys.argv[2])
    TMP.mkdir(parents=True, exist_ok=True)
    done = set()
    if log.exists():
        done = {tuple(l.split("\t")[:4]) for l in log.read_text().splitlines()}
    for line in cert.read_text().splitlines():
        r, s, t, L, vol, status = line.split("\t")[:6]
        if (r, s, t, L) in done:
            continue
        cnf = TMP / f"b{r}_{s}_{t}_{L}.cnf"
        subprocess.run(["python3", "-I", str(HERE / "gl_encode.py"), r, s, t, L, str(cnf)], check=True, capture_output=True)
        t0 = time.time()
        out = subprocess.run(["nice", "-n", "15", "kissat", "-q", str(cnf)], capture_output=True, text=True).stdout
        dt = time.time() - t0
        ans = "UNSAT" if "s UNSATISFIABLE" in out else "SAT" if "s SATISFIABLE" in out else "UNKNOWN"
        cnf.unlink()
        agree = "agree" if ans == status else "DISAGREE"
        with log.open("a") as fh:
            fh.write(f"{r}\t{s}\t{t}\t{L}\t{vol}\t{status}\t{ans}\t{dt:.1f}s\t{agree}\n")
        print(r, s, t, L, status, ans, f"{dt:.1f}s", agree, flush=True)


if __name__ == "__main__":
    main()
