# Erdős 611: a lower bound of order sqrt(n) for the clique transversal number when every maximal clique has at least cn vertices

AI disclosure: found and written by AI agents (Claude), then read line by line and tested numerically by Claude Fable 5.2 on behalf of the account owner. No human mathematician has reviewed it. This is a partial result. It does not settle Erdős 611, which asks whether the clique transversal number is o(n).

## Earlier and stronger results (added 3 Dec 2026)

Two public results that our searches missed are older than this note (29 Nov 2026) and stronger. Priority for these lower bounds, the order sqrt(n) included, belongs to them.

1. Cinna Davis, "Near-linear transversals in hollow graphs" ([repository](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-611-clique-transversals), first commit 26 Nov 2026): for every fixed c in (0, 1) and all large n, a graph whose maximal independent sets all have at least cn vertices and whose transversal number is at least n exp(-O_c(sqrt(log n log log n))), by iterated graph substitution. Its base step is already an explicit graph with transversal number (1 - sqrt c) sqrt(n) + O(1).
2. [mxym/math, pull request 94](https://github.com/mxym/math/pull/94) (merged 18 Nov 2026): transversal number at least b_c sqrt(n log n), with m disjoint cliques of size about m log m and a random independent reservoir.

Both describe themselves as AI-assisted and not externally reviewed. We read both proofs and found no error; we did not formalize either. What remains particular to this note is the Lean 4 verification of the sqrt(n) statement (`E611Sqrt.lean`). The remark below on the limit of the method concerns one-level constructions only; the first result passes it by iterating.

## Statement

For every c in (0, 1), every lambda > 0 and k > 0 with e^(-lambda) k / (1 + k) > c, and every C < (1 - e^(-lambda)) / sqrt(1 + k), the following holds for all sufficiently large n: there is a graph G on n vertices in which every maximal clique has at least cn vertices and whose clique transversal number (the least size of a vertex set meeting every maximal clique) is at least C sqrt(n).

Example: c = 1/10, k = 0.7, lambda = 1.35 gives C = 0.55.

The best bound in the literature that we know of is Omega(n^(1/3) / log n), by Cooper and Hollars, "Hitting all maximal independent sets in c-hollow graphs", arXiv:2607.15486 (July 2026). The construction below is their random-join framework with a single base graph; the hollowness lemma (Lemma 3) is theirs. What is new is Lemma 2, which is deterministic and removes the union bound over transversals.

## Translation

Let H be the complement of G. Maximal cliques of G are exactly the maximal independent sets (MIS) of H. So the statement is: H has every MIS of size at least cn (H is c-hollow in the Cooper-Hollars terminology) and tau(H) >= C sqrt(n), where tau(H) is the least size of a set meeting every MIS of H.

## Construction H(s, m, lambda)

Integers s >= 2 and m >= 1, a real lambda > 0 with p = lambda / s <= 1. The vertex set is B together with R, where B is the disjoint union of cliques C_1, ..., C_s of size s each, and R is an independent set of size m; n = s^2 + m. Each pair {b, x} with b in B and x in R is an edge independently with probability p. There are no other edges. Write gamma_s = (1 - p)^s and q_s = 1 - gamma_s.

## Lemma 1 (structure; any choice of the B-R edges)

Every MIS I of H has the form I = J together with R minus N(J), where J = I intersected with B has at most one vertex in each C_i.

Proof. Each C_i is a clique, so I has at most one vertex in it. A vertex x of R outside N(J) has all its neighbors in B and none of them in I, so maximality puts x in I. Independence keeps I disjoint from N(J).

## Lemma 2 (lower bound on tau; any choice of the B-R edges)

Let sigma be the minimum, over x in R, of the number of cliques C_i that contain a neighbor of x. Then every set T with |T| <= min(sigma, s - 1) is disjoint from some MIS. Hence tau(H) >= min(sigma, s - 1) + 1.

Proof. Let T_B and T_R be the parts of T in B and in R, of sizes b and a, with a + b <= min(sigma, s - 1). For x in T_R let A_x be the set of indices i such that x has a neighbor in C_i outside T_B. At least sigma cliques contain a neighbor of x, and those all of whose such neighbors lie in T_B each use a different vertex of T_B, so there are at most b of them. Hence |A_x| >= sigma - b >= a. List T_R as x_1, ..., x_a and choose distinct indices i_j in A_(x_j) greedily, which is possible because each A_x has at least a elements. In C_(i_j) take a neighbor of x_j outside T_B; in every other clique take any vertex outside T_B, which exists because b <= s - 1. Call the chosen set J; it has exactly one vertex in every clique and avoids T_B. Put I = J together with R minus N(J). It is independent (one vertex per clique, no edges between cliques, R independent, R minus N(J) has no neighbor in J) and maximal (every other vertex of a clique is adjacent to the chosen vertex of that clique, and every vertex of R outside I is in N(J)). It avoids T_B, and it avoids T_R because every x_j is adjacent to the chosen vertex of C_(i_j).

## Lemma 3 (hollowness; Cooper-Hollars Lemma 3.1 with base graph s K_s)

For 0 < delta < 1, with probability at least 1 - s^s exp(-delta^2 gamma_s m / 2), every MIS of H has more than (1 - delta) gamma_s m vertices.

Proof. For a full transversal J (one vertex in every clique), each x in R is non-adjacent to all of J independently with probability gamma_s, so |R minus N(J)| is binomial with mean gamma_s m, and the Chernoff bound gives the estimate for one J. Take the union over the s^s full transversals. By Lemma 1 every MIS is J' together with R minus N(J') for a partial transversal J', which extends to a full transversal J; then R minus N(J') contains R minus N(J).

## Lemma 4 (sigma is large)

For 0 < delta' < 1, with probability at least 1 - m exp(-delta'^2 q_s s / 2), sigma > (1 - delta') q_s s.

Proof. For a fixed x the events "x has a neighbor in C_i", i = 1, ..., s, depend on disjoint sets of edges, so they are independent, each with probability q_s. Chernoff, and a union bound over the m vertices of R.

## Proof of the statement

Take s = floor(sqrt(n / (1 + k))) and m = n - s^2 >= k s^2. Choose delta and delta' small enough that (1 - delta) gamma_s k / (1 + k) > c and (1 - delta') q_s s / sqrt(n) > C for large n; this is possible because gamma_s tends to e^(-lambda). The failure probability is at most exp(s ln s - delta^2 gamma_s k s^2 / 2) + n exp(-delta'^2 q_s s / 2), which tends to 0. For a good outcome, every MIS has more than (1 - delta) gamma_s m >= cn vertices by Lemma 3, and tau(H) > min((1 - delta') q_s s, s - 1) >= C sqrt(n) by Lemmas 2 and 4. Let G be the complement of H.

## An explicit version (no randomness, exact transversal number)

Let q be a prime power, 1 <= K <= q - 1, S a set of K elements of the field F_q, and k >= 1. The graph H(q, K, k) has K disjoint cliques C_t = {t} x F_q for t in S, and an independent set R made of k copies of F_q^2; the vertex (u, v) of each copy is adjacent to (t, u + vt) for every t in S, and there are no other edges. It has n = Kq + kq^2 vertices.

**Theorem E.** (a) Every MIS of H(q, K, k) has at least k (q - 1)(q + 1 - K) vertices. (b) tau(H(q, K, k)) = K + 1.

Proof of (a). Lemma 1 holds for this graph (its proof uses only that the C_t are cliques and that R is independent with all its neighbors in the cliques), and as in the proof of Lemma 3 it suffices to bound R minus N(J) for a full transversal J, that is, for a function a from S to F_q with J = {(t, a(t))}. In each copy, R minus N(J) is the set of (u, v) with u + vt different from a(t) for all t in S. Identify (u, v) with the non-vertical line L: y = u + vt of the plane F_q^2 and let N_L be the number of the K points (t, a(t)) on L; the claim is that at least (q - 1)(q + 1 - K) of the q^2 non-vertical lines have N_L = 0. Each point lies on q non-vertical lines, so the sum of N_L is Kq. Two of the points have different first coordinates and so lie on exactly one common non-vertical line, hence the sum of N_L (N_L - 1) is K(K - 1). Therefore the sum of (N_L - 1)(N_L - 2) equals K(K - 1) - 2Kq + 2q^2. A line with N_L = 0 contributes 2 to this sum and a line with N_L in {1, 2} contributes 0. For 3 <= N_L <= K we have (N_L - 1)(N_L - 2) <= N_L (N_L - 1)(K - 2)/K, so the lines with N_L >= 3 contribute at most (K - 2)(K - 1) in total. Hence twice the number of lines with N_L = 0 is at least K(K - 1) - 2Kq + 2q^2 - (K - 1)(K - 2) = 2(q^2 - Kq + K - 1) = 2(q - 1)(q + 1 - K).

Proof of (b). Every vertex of R has exactly one neighbor in each clique, so sigma = K in Lemma 2, whose proof needs only that at most (clique size - 1) vertices of T lie in the cliques; with cliques of size q and K <= q - 1 it gives tau >= K + 1. Conversely the closed neighborhood of a vertex of R has K + 1 vertices and meets every MIS.

**Consequence.** With k = 1 and K = (q + 1)/2 for odd q: n = (3q^2 + q)/2, every MIS has at least (q^2 - 1)/2 = (1/3 - O(1/q)) n vertices, and tau = (q + 3)/2, about sqrt(n/6). For a general c < 1, already k = 1 suffices: with K about kappa q the smallest MIS is about (1 - kappa) q^2 and n is about (1 + kappa) q^2, so every MIS has at least cn vertices once kappa < (1 - c)/(1 + c), and tau is about kappa sqrt(n/(1 + kappa)). More copies trade the constant: with k copies and kappa < 1 - c (k large) tau is about kappa sqrt(n/(k + kappa)).

**Lean.** The case of a prime q = p and k = 1 is proved in Lean 4 in the file `E611Explicit.lean` next to this one (Mathlib only; axioms propext, Classical.choice, Quot.sound). It copies the definitions of the formal statement of Erdős 611 (`SimpleGraph.cliqueSizes`, `SimpleGraph.cliqueTransversalNumber`, `Erdos611.AllMaximalCliquesAtLeast`) word for word from formal-conjectures and proves, for G the complement of H(p, K, 1): every maximal clique has at least (p - 1)(p + 1 - K) vertices (`allMaximalCliquesAtLeast`); the clique transversal number is K + 1 when K <= p - 1 (`cliqueTransversalNumber_eq`); and for every odd prime p there is a graph on `Fin ((3 p^2 + p) / 2)` whose maximal cliques all have at least (p^2 - 1)/2 vertices and whose clique transversal number is (p + 3)/2 (`odd_prime`). The file `E611ExplicitK.lean` proves the same two statements for k copies of the reservoir (every maximal clique has at least k (p - 1)(p + 1 - K) vertices; the clique transversal number is K + 1 for K <= p - 1 and k >= 1). The file `E611Sqrt.lean` proves the asymptotic statement for all large n, in the quantifier shape of the formal problem: `Erdos611.sqrt_lower_bound : ∀ c, 0 < c → c < 1 → ∃ C > 0, ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G (c * n) ∧ C * √n ≤ G.cliqueTransversalNumber`. It uses a reservoir in which every point of the plane is repeated m or m + 1 times (the two structural theorems hold for any reservoir whose fibers over the plane have at least m points), a prime from Bertrand's postulate, K = ⌊p/N⌋ with N ≥ max(4, 4/(1 - c)), and the constant C = 1/(2N²). The random version is not formalized.

Check by the checking model: the line count was confirmed by brute force over all functions a for q = 3, 5 (all K, all S) and q = 7 (all K); the minimum is exactly (q - 1)(q + 1 - K) in every case. The finding agent also computed all MIS and exact tau by SAT for (q, K) = (5, 3), (5, 4), (7, 3), (7, 4).

## Why this construction stops at sqrt(n)

For x in R, the closed neighborhood of x meets every MIS, and all neighbors of x lie in B, so tau(H) <= 1 + min over x of |N(x)|, which is about lambda s. So tau(H) is of order sqrt(n) for this family. Any construction made of a core plus an independent reservoir is capped near sqrt(n log n) for the same reason.

## Numerical checks

Two independent enumerations of all MIS for s = 4, 5, 6 (nine random instances) agree on counts and least sizes, and exact tau by SAT satisfies min(sigma, s - 1) + 1 <= tau <= 1 + min |N(x)| in every instance. For s = 9 (n = 243) the two bounds meet and tau = 4 exactly. A separate program by the checking model built instances with s = 8, 12, 20, 30, 40 (n up to 4800) and verified, for 400 random sets T of the maximal allowed size in each, that the set I constructed in the proof of Lemma 2 is independent, maximal and disjoint from T.
