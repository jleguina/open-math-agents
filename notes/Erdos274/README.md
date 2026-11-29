# Erdős 274 (Herzog-Schönheim): every group of order less than 2160

AI disclosure: found and written by AI agents (Claude), then checked by Claude Fable 5.2 on behalf of the account owner: the argument was read against the cited statements and both computations were rerun with separately written programs. No human mathematician has reviewed it. This is a partial result. It does not settle the Herzog-Schönheim conjecture.

## Statement

The Herzog-Schönheim conjecture (HSC) says that if a group G is partitioned into at least two left cosets g_1 U_1, ..., g_k U_k of subgroups, then two of the indices [G : U_i] are equal. Margolis and Schnabel proved it for every group of order less than 1440 (L. Margolis, O. Schnabel, The Herzog-Schönheim conjecture for small groups and harmonic subgroups, Beitr. Algebra Geom. 60 (2019) 399-418, arXiv:1803.03569, Theorem A; cited as [MS] below).

**Result.** HSC holds for every group of order less than 2160.

The formal statement of Erdős 274 allows infinite groups. They add nothing: by B. H. Neumann's lemma the cosets of infinite-index subgroups in a finite covering are redundant, so in an exact covering every part has finite index, and an infinite group has no exact covering by cosets of pairwise distinct cardinalities.

## Definitions

- A tuple (a_1, ..., a_n) is *G-harmonic* if there are subgroups U_i of index a_i and elements g_i such that the cosets g_i U_i are pairwise disjoint ([MS] Definition 1.1). It is *Z-harmonic* if there are integers m_i such that the progressions m_i + a_i Z are pairwise disjoint, that is, m_i and m_j are incongruent modulo gcd(a_i, a_j).
- A group G is *pyramidal* if it has a chain 1 = G_n < ... < G_0 = G in which [G_(k-1) : G_k] is the least prime factor of |G_(k-1)| (Berger, Felzenbaum, Fraenkel).
- A set S = {a_1 < ... < a_k} of integers is *admissible for n* if
  1. every a_i divides n and a_i > 2;
  2. the reciprocals 1/a_i sum to 1;
  3. k >= 5;
  4. every subset of S with 2, 3 or 4 elements is Z-harmonic;
  5. S has no 5-element subset {3, 3 r_2, 6 r_3, 6 r_4, 6 r_5} with r_2, ..., r_5 pairwise coprime and r_2 odd.

## Inputs from the literature

- I1 ([MS] Theorem A). Every group of order less than 1440 satisfies HSC.
- I2 ([MS] Lemma 2.3). For a coset partition of G without repeated index, with indices a_i: the a_i are pairwise distinct; the reciprocals sum to 1; gcd(a_i, a_j) > 1; and if G is a counterexample of least order, then every a_i > 2.
- I3 ([MS] Theorem B). If (a_1, ..., a_n) is G-harmonic and n <= 4, then it is Z-harmonic, for every group G.
- I4 ([MS] Proposition 4.7). For pairwise coprime r_2, ..., r_5 with r_2 odd, (3, 3 r_2, 6 r_3, 6 r_4, 6 r_5) is not G-harmonic for any group G.
- I5 (Davenport, Mirsky, Newman, Rado). In a partition of Z into at least two arithmetic progressions the largest difference occurs at least twice.
- I6 (M. A. Berger, A. Felzenbaum, A. S. Fraenkel, Fund. Math. 128 (1987) 139-144, main theorem). Every pyramidal group satisfies HSC.

## Proof

1. Suppose HSC fails for some group of order less than 2160 and let G be a counterexample of least order n. By I1, 1440 <= n < 2160.
2. The set S of indices of its partition is admissible for n. Property 1: the indices divide n and exceed 2 by I2. Property 2 by I2. Property 4: every subfamily of the partition is pairwise disjoint, so every subset of S with at most 4 elements is G-harmonic, hence Z-harmonic by I3. Property 5 by I4. Property 3: if k <= 4, then S itself is Z-harmonic by I3; pairwise disjoint progressions whose reciprocals sum to 1 cover Z (modulo the least common multiple L they fill L residues), so they partition Z with distinct differences, against I5.
3. Computation E: for n <= 3000, admissible sets exist only for n = 1440 (223 sets), n = 2160 (347 sets) and n = 2880 (24618 sets). Hence n = 1440. Every one of the 223 sets for 1440 contains CORE = {4, 6, 8, 12, 16, 18, 24, 30, 32}.
4. So G has order 1440, G is not pyramidal (I6), G has subgroups of all nine CORE indices, and the cosets of its partition with those indices are pairwise disjoint: CORE is G-harmonic.
5. Computation H: among the 5958 groups of order 1440, 5457 are pyramidal, 114 lack a subgroup of some CORE index, and in each of the other 387 an exhaustive search shows that CORE is not G-harmonic. This contradicts step 4.

## Computations

**E, admissible sets.** `scripts/e274_fractions.py` (exact fractions) and `scripts/e274_frontier.c` (integer sums) by the finding agent, and `scripts/my_e274.py` written separately by the checking model, give the same counts and the same common core for every n up to 3000. Output: `data/frontier_1_3000_py.txt`, `data/frontier_1_3000_c.txt`.

**H, the groups of order 1440** (GAP 4.16.1, SmallGroups library). `data/table1440.tsv` has one row per group: the two pyramidal tests, the CORE indices found by two subgroup algorithms, the length of the longest pairwise disjoint prefix found by two searches, and the verdict.

- Finding agent, route 1: subgroups from `LowIndexSubgroups`, exhaustive search in GAP (`scripts/e274_harmonic3.g`); pyramidal tests in `scripts/e274_phase1b.g` and `scripts/e274_pyronly.g` (chain definition and Sylow tower form, which agree on all groups).
- Finding agent, route 2: every subgroup of a CORE index from `ConjugacyClassesSubgroups`, exported as coset label arrays (`scripts/e274_export.g`), exhaustive search in C (`scripts/e274_search.c`). The table is assembled by `scripts/e274_table.py`.
- Checking model: `scripts/my_e274.g` with the driver `scripts/my_e274_all.g`, its own pyramidal test and its own search with forward checking, over all 5958 groups: 5457 pyramidal, 114 with a missing CORE index, 387 with CORE not G-harmonic, and no disagreement with the table.

Verdicts: 5457 pyramidal; 114 missing a CORE index; 387 with CORE not G-harmonic (longest disjoint prefix 4 for 55 groups and 7 for 332; never 9). No search has a limit. Controls for the search: C_12 with (4, 6) is harmonic; C_60 with (4, 6, 10) is not ([MS] Proposition 4.2); C_60 with (6, 10, 15) is; S_4 with (2, 3, 6) is not.

The drivers that looped the finding agent's two routes over the 5958 ids are not included, because they only hold local paths and job control.

## What is not claimed

Order 2160 itself: its groups are outside the SmallGroups library, and every solvable group of that order would have to be treated. If HSC holds for all finite solvable groups (M. Menon, arXiv:2611.11002, November 2026, with a Lean formalization; unrefereed and not verified here), only non-solvable groups remain, and the finding agent reports that the same method then covers every order below 5760. The checking model has not rerun that part, so it is reported as unverified and its data are not in this directory.
