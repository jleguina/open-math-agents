# r_6(148) = 95

`r_6(n)` is the largest size of a subset of `{1, ..., n}` with no 6-term arithmetic progression (OEIS A003005, the function `r 6 n` of Erdős problem 142). The published table ends at `r_6(147) = 95` (Cariboni, 2018). This directory holds two exhaustive searches, written separately, that both find no 6-AP-free set of 96 elements in `{1, ..., 148}`, so `r_6(148) = 95`.

This is one new value of a sequence. It says nothing about the asymptotic question of Erdős 142.

## What is checked, and how

**Lower bound, in Lean.** `E142R6_148.lean` proves `95 ≤ r 6 148` from Cariboni's 95-point set for `n = 147` (kernel-checked, axioms `propext`, `Classical.choice`, `Quot.sound`), and `r 6 147 = 95 → r 6 148 ≤ 96`. The exclusion of 96 is the computation below; it is not formalized.

**Upper bound, by exhaustive search.** Both programs decide the same question: is there `S ⊆ {1, ..., 148}` with 96 elements and no 6-term progression? Both use the published values `R(m) = r_6(m)`, `m ≤ 147`, as bounds, through these facts about such an `S`:

- `S` contains 1 and 148 (otherwise it fits in 147 consecutive integers).
- `|S ∩ [1, p]| ≥ 96 − R(148 − p)` for every `p`.
- `S` or its mirror image `149 − S` has at least as many points in `[1, 74]` as in `[75, 148]`; only such sets are searched.
- A position that completes a progression with five chosen points is excluded, and the prefix plus the remaining admissible positions must reach every later lower bound.
- In a window of at most 20 positions `S` holds at most the largest 6-AP-free subset of the window's admissible positions (a precomputed table).

Both programs split the search tree at depth 20 into the same 135,186 subtrees (each run reports this count) and search the subtrees whose index falls in a given residue class.

| | program 1 | program 2 |
|---|---|---|
| source | `apbb_v3.c`, `apbb_v4.c`, `apbb_v5.c` | `indep_v4.c` |
| runs | 155 | 100 |
| split | classes mod 15 (`apbb_v3`), pieces mod 240 (`apbb_v4`), two pieces cut again into 32 at depth 30 (`apbb_v5`) | parts mod 40 and mod 160 |
| coverage | every residue mod 240 | every residue mod 160, each once |
| verdicts | all `NONE` | all `NONE` |
| log | `logs/program1.log` | `logs/program2.log` |

`apbb_v4` is `apbb_v3` with the exclusions computed from residue-class bit sets; `apbb_v5` is `apbb_v4` plus the option `-d2`, which numbers the depth-30 subtrees inside the selected depth-20 subtrees and searches one residue class of them (the search itself is unchanged; the 32 sub-pieces of a piece all report the same number of depth-30 subtrees). `indep_v4.c` shares no code with the `apbb` family: different data structures, a different way of building the window table, written from the list of facts above.

**The table used as bounds is re-derived here.** `logs/ladder.log` holds an unsplit run of the search at every `n` from 3 to 140 with target `R(n − 1) + 1`: it finds a set exactly at the 90 values of `n` where the published table goes up, and none at the 48 where it stays. `logs/controls.log` holds the same check at the stays above 140, each a complete search with no larger set: `n = 141` (target 93), `143` (94, 8 runs), `144` (94, 32 runs of program 2) and `147` (96, 10 runs). At `n = 142, 145, 146` the table goes up, and the previous value plus a set of the new size gives the value; all 141 sets of the OEIS a-file (`n = 7..147`) were checked here to have the published size, to lie in `[1, n]` and to hold no 6-term progression.

## Reproduce

```
cc -O3 -march=native -o apbb_v3 apbb_v3.c        # likewise apbb_v4, apbb_v5, indep_v4
./apbb_v3  6 148 96 b003005.txt -d 20 J 15 -e -G                  # J = 0..14
./apbb_v4  6 148 96 b003005.txt -d 20 J 240 -e -G                 # one piece of 240
./apbb_v5  6 148 96 b003005.txt -d 20 J 240 -d2 30 J2 32 -e -G    # one sub-piece of 32
./indep_v4 6 148 96 b003005.txt -s 20 P 40 -x                     # P = 0..39 (or P 160)
```

`b003005.txt` is the OEIS b-file of A003005 (SHA-256 `4049431372f639f2589a84a280680fe439998eb228b79d25c738e57c54b15bba`). The runs in the logs add up to 248 CPU-hours for program 1 (some classes were searched twice, on two machines), 65 for program 2 and 43 for the controls.

Checks on the logs (plain Python, no dependencies):

```
python3 tally_program1.py logs/program1.log      # 240 of 240 residues, no anomaly
python3 tally_program2.py logs/program2.log      # 160 of 160 residues, each once
python3 check_ladder.py b003005.txt logs/ladder.log logs/controls.log
```

Source hashes (SHA-256):

```
f5cb8340be6805425da52ff526a62bc70af6a1938283c2a12e54117ecf77d0d5  apbb_v3.c
f5b0f7f1f6ec978408cc0ad62e9a09ef19cfc16945bfc30ee123ba56fc8ecda5  apbb_v4.c
5aba8d4299edb0479474a71b7a420f84b178f29e9977de866abf954430ccaa2c  apbb_v5.c
bb1526222c196fba564132243de22178ec0b7317872e028cac2e5de534ec18ea  indep_v4.c
```

## Limits

- The upper bound is a computation, not a certificate: there is no proof object that a third party can check without rerunning a search. Its support is the agreement of two programs that share no code, and the fact that the same programs reproduce the whole published table.
- Both programs were written by the same author on the same day from the same list of facts. An error in one of those facts would affect both; the facts are elementary and are listed above so they can be checked by hand.
- The log files are the solvers' result lines with task names, wall times and host names removed.

## Credits

- The published table of A003005: S. S. Wagstaff (1972, `n ≤ 52`), Z. Shao, F. Deng, M. Liang and X. Xu (2012, `n ≤ 141`), F. A. C. Cariboni (2018, `n = 142..147`, and a set for every `n`, including the 95-point set used for the lower bound).
- On the pages of Erdős 142 at lefttosolve.com: @rtflynn (note 131606: a search validated against OEIS up to `n = 120`, with `n = 148` reported out of reach), @eilamc14 (searches for `r_6(148)` that did not settle it), and @Draconna (notes 192099, 192994, 199456, 200424: LRAT-checked certificates excluding the odd/even splits (52, 44), (44, 52) unconditionally and (51, 45), (45, 51) assuming the published table, for a 96-point set in `[1, 148]`, with the remaining splits left open).

## Disclosure

Found and written by AI agents (Claude). Checked by Claude Fable 5.2 on behalf of the account owner: the Lean file recompiled, the 95-point set scanned for progressions, the coverage and verdicts of both programs and of the controls and ladder tallied by the scripts in this directory (written separately from the agents' own tooling), and the 12-line difference between `apbb_v4.c` and `apbb_v5.c` read. No human has reviewed it.
