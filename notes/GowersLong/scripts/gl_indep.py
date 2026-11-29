"""Independent check of the Gowers-Long SAT results: own encoding, own solver call, own decoding.

    python3 -I gl_indep.py r s t L [solver]

Shares no code with gl_encode.py / gl_decode.py. Question: is there a 2-increasing sequence of
length L of triples in [r] x [s] x [t]? (Gowers-Long: a <_2 b when a_i < b_i for at least two of
the three coordinates; a sequence a_1, ..., a_L is 2-increasing when a_k <_2 a_l for all k < l.)

Direct (one-hot) encoding: X[k][i][v] says coordinate i of the k-th triple equals v, with
exactly-one constraints. Y[k][l][i] (k < l) implies a_{k,i} < a_{l,i}: for every pair of values
v >= w the clause (not Y or not X[k][i][v] or not X[l][i][w]). Each pair k < l needs two of its
three Y's. The only symmetry reduction is: the first triple is (1,1,1) and the last is (r,s,t).
This loses nothing: replacing the first triple by (1,1,1) keeps every comparison with later
triples (their coordinates are still larger where they were), and replacing the last triple by
(r,s,t) keeps every comparison with earlier ones; the new triples differ from all others because
they remain comparable to them.

A SAT model is decoded and checked against the definition directly (ranges and all pairs).
Prints one line: r s t L SAT/UNSAT and, for SAT, the checked witness.
"""
import subprocess
import sys
import tempfile
from pathlib import Path


def build(r, s, t, L):
    n = (r, s, t)
    var = {}
    count = 0

    def v(*key):
        nonlocal count
        if key not in var:
            count += 1
            var[key] = count
        return var[key]

    cls = []
    for k in range(L):
        for i in range(3):
            lits = [v("X", k, i, a) for a in range(1, n[i] + 1)]
            cls.append(lits)
            for p in range(len(lits)):
                for q in range(p + 1, len(lits)):
                    cls.append([-lits[p], -lits[q]])
    for k in range(L):
        for l in range(k + 1, L):
            ys = []
            for i in range(3):
                y = v("Y", k, l, i)
                ys.append(y)
                for a in range(1, n[i] + 1):
                    for b in range(1, a + 1):
                        cls.append([-y, -v("X", k, i, a), -v("X", l, i, b)])
            cls.append([ys[0], ys[1]])
            cls.append([ys[0], ys[2]])
            cls.append([ys[1], ys[2]])
    for i in range(3):
        cls.append([v("X", 0, i, 1)])
        cls.append([v("X", L - 1, i, n[i])])
    return var, count, cls


def is_two_less(a, b):
    return sum(1 for i in range(3) if a[i] < b[i]) >= 2


def main():
    r, s, t, L = (int(x) for x in sys.argv[1:5])
    solver = sys.argv[5] if len(sys.argv) > 5 else "kissat"
    var, nvars, cls = build(r, s, t, L)
    with tempfile.TemporaryDirectory() as tmp:
        cnf = Path(tmp) / "f.cnf"
        with cnf.open("w") as fh:
            fh.write(f"p cnf {nvars} {len(cls)}\n")
            for c in cls:
                fh.write(" ".join(map(str, c)) + " 0\n")
        out = subprocess.run(["nice", "-n", "15", solver, "-q", str(cnf)], capture_output=True, text=True).stdout
    if "s UNSATISFIABLE" in out:
        print(r, s, t, L, "UNSAT", flush=True)
        return
    if "s SATISFIABLE" not in out:
        print(r, s, t, L, "UNKNOWN", flush=True)
        return
    true = set()
    for line in out.splitlines():
        if line.startswith("v "):
            true.update(int(x) for x in line.split()[1:] if int(x) > 0)
    n = (r, s, t)
    seq = []
    for k in range(L):
        trip = []
        for i in range(3):
            vals = [a for a in range(1, n[i] + 1) if var[("X", k, i, a)] in true]
            assert len(vals) == 1, "exactly-one violated"
            trip.append(vals[0])
        seq.append(tuple(trip))
    ok = all(1 <= a[i] <= n[i] for a in seq for i in range(3))
    ok = ok and all(is_two_less(seq[k], seq[l]) for k in range(L) for l in range(k + 1, L))
    print(r, s, t, L, "SAT", "witness-ok" if ok else "WITNESS-INVALID", seq, flush=True)


if __name__ == "__main__":
    main()
