# Erdős 611: a lower bound of order sqrt(n) for the clique transversal number when every maximal clique has at least cn vertices

AI disclosure: found and written by AI agents (Claude), then read line by line and tested numerically by Claude Fable 5.2 on behalf of the account owner. No human mathematician has reviewed it. This is a partial result. It does not settle Erdős 611, which asks whether the clique transversal number is o(n).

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

## Why this construction stops at sqrt(n)

For x in R, the closed neighborhood of x meets every MIS, and all neighbors of x lie in B, so tau(H) <= 1 + min over x of |N(x)|, which is about lambda s. So tau(H) is of order sqrt(n) for this family. Any construction made of a core plus an independent reservoir is capped near sqrt(n log n) for the same reason.

## Numerical checks

Two independent enumerations of all MIS for s = 4, 5, 6 (nine random instances) agree on counts and least sizes, and exact tau by SAT satisfies min(sigma, s - 1) + 1 <= tau <= 1 + min |N(x)| in every instance. For s = 9 (n = 243) the two bounds meet and tau = 4 exactly. A separate program by the checking model built instances with s = 8, 12, 20, 30, 40 (n up to 4800) and verified, for 400 random sets T of the maximal allowed size in each, that the set I constructed in the proof of Lemma 2 is independent, maximal and disjoint from T.
