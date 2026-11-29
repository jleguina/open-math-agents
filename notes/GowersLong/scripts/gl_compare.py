"""Compare the two Gowers-Long encodings on small boxes: exact F(r,s,t) from each must agree.

    python3 -I gl_compare.py <max_side> <log.tsv>

For every box r <= s <= t <= max_side, computes the largest L with a 2-increasing sequence of
length L, once with gl_encode.py + cadical (symmetry-reduced position encoding, models checked by
gl_decode.py) and once with gl_indep.py + kissat (one-hot encoding, only first and last fixed,
models checked inside). Both searches go up from L = 2 until UNSAT. Logs both values per box.
"""
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def via_encode(r, s, t):
    L = 2
    with tempfile.TemporaryDirectory() as tmp:
        while True:
            cnf = Path(tmp) / "a.cnf"
            outp = Path(tmp) / "a.out"
            subprocess.run(["python3", "-I", str(HERE / "gl_encode.py"), str(r), str(s), str(t), str(L), str(cnf)],
                           check=True, capture_output=True)
            out = subprocess.run(["nice", "-n", "15", "cadical", "-q", str(cnf)], capture_output=True, text=True).stdout
            if "s SATISFIABLE" in out:
                outp.write_text(out)
                chk = subprocess.run(["python3", "-I", str(HERE / "gl_decode.py"), str(r), str(s), str(t), str(L), str(outp)],
                                     capture_output=True, text=True).stdout
                if "VALID" not in chk:
                    return f"bad-witness-at-{L}"
                L += 1
            elif "s UNSATISFIABLE" in out:
                return L - 1
            else:
                return "unknown"


def via_indep(r, s, t):
    L = 2
    while True:
        out = subprocess.run(["python3", "-I", str(HERE / "gl_indep.py"), str(r), str(s), str(t), str(L)],
                             capture_output=True, text=True).stdout
        if " SAT witness-ok" in out:
            L += 1
        elif " UNSAT" in out:
            return L - 1
        else:
            return f"problem-at-{L}"


def main():
    m, log = int(sys.argv[1]), Path(sys.argv[2])
    done = set()
    if log.exists():
        done = {tuple(l.split("\t")[:3]) for l in log.read_text().splitlines()}
    for r in range(1, m + 1):
        for s in range(r, m + 1):
            for t in range(s, m + 1):
                if (str(r), str(s), str(t)) in done:
                    continue
                a, b = via_encode(r, s, t), via_indep(r, s, t)
                flag = "agree" if a == b else "DISAGREE"
                with log.open("a") as fh:
                    fh.write(f"{r}\t{s}\t{t}\t{a}\t{b}\t{flag}\n")
                print(r, s, t, a, b, flag, flush=True)


if __name__ == "__main__":
    main()
