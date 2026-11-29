"""Decode a SAT model of gl_encode.py and check the sequence directly.

    python3 -I gl_decode.py r s t L solver_output.txt

Reconstructs each triple from the order variables (the variable numbering mirrors gl_encode.py:
variable 1 is TRUE, then for each position k and coordinate i the variables [x >= v], v = 2..n_i),
then checks, without using the encoding, that every coordinate is in range and that every earlier
triple is 2-less than every later one.
"""
import sys


def main() -> None:
    r, s, t, L = (int(a) for a in sys.argv[1:5])
    sides = [r, s, t]
    true_vars = set()
    for line in open(sys.argv[5]):
        if line.startswith("v "):
            for tok in line.split()[1:]:
                x = int(tok)
                if x > 0:
                    true_vars.add(x)
    var = 2
    seq = []
    for k in range(L):
        triple = []
        for i in range(3):
            value = 1
            for v in range(2, sides[i] + 1):
                if var in true_vars:
                    value = v
                var += 1
            triple.append(value)
        seq.append(tuple(triple))
    ok = all(1 <= a[i] <= sides[i] for a in seq for i in range(3))
    for k in range(L):
        for l in range(k + 1, L):
            if sum(seq[k][i] < seq[l][i] for i in range(3)) < 2:
                ok = False
                print("FAIL pair", k, l, seq[k], seq[l])
    print("sequence:", seq)
    print("VALID 2-increasing of length", L, "in", sides if ok else "INVALID")


if __name__ == "__main__":
    main()
