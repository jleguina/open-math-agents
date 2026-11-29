import Mathlib

/-!
# Erdős Problem 611: an explicit graph with large maximal cliques and `τ(G) = K + 1`

For a prime `p` and a set `S` of `K` residues mod `p`, let `H` be the graph on
`(S × ZMod p) ⊕ (ZMod p × ZMod p)` in which each `{t} × ZMod p` (`t ∈ S`) is a clique, different
cliques are not joined, the reservoir `ZMod p × ZMod p` is independent, and the reservoir vertex
`(u, v)` is joined to `(t, u + v t)` for every `t ∈ S`. Let `G = Hᶜ`, so that the maximal cliques of
`G` are the maximal independent sets of `H`. We prove:

* every maximal clique of `G` has at least `(p - 1)(p + 1 - K)` vertices (`le_card_of_maximal`,
  `allMaximalCliquesAtLeast`);
* if `K ≤ p - 1`, the clique transversal number of `G` is `K + 1` (`cliqueTransversalNumber_eq`);
* for an odd prime `p` and `K = (p + 1) / 2` this gives a graph on `Fin ((3 p^2 + p) / 2)` whose
  maximal cliques all have at least `(p^2 - 1) / 2` vertices and whose clique transversal number is
  `(p + 3) / 2` (`odd_prime`).

The definitions `SimpleGraph.cliqueSizes`, `SimpleGraph.IsBigMaximalClique`,
`SimpleGraph.IsCliqueTransversal` and `SimpleGraph.cliqueTransversalNumber` are copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`, and
`Erdos611.AllMaximalCliquesAtLeast` from `FormalConjectures/ErdosProblems/611.lean`, both read at
formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (the statement
`Erdos611.erdos_611.parts.i` quantifies over graphs on `Fin n` with exactly these notions). The site's
`τ` ignores maximal cliques with one vertex; here nothing is lost, because for `p ≥ 3` every maximal
clique of `G` has at least two vertices (`two_le_card_of_maximal`).

The mathematics: every maximal clique contains the reservoir vertices `(u, v)` with
`u + v t ≠ a t` for all `t ∈ S`, for a function `a` read off the clique, and counting the
non-vertical lines `y = u + v t` of the plane by the number `N` of points `(t, a t)` they contain,
with `Σ N = K p`, `Σ N (N - 1) = K (K - 1)` and the pointwise bound `K [N = 0] ≥ (N - 1)(N - K)`,
shows that at least `(p - 1)(p + 1 - K)` lines miss all points. A set `T` of at most `K` vertices
misses the maximal clique `{(t, j t)} ∪ {(u, v) : u + v t ≠ j t for all t}` for a function `j`
chosen by Hall's theorem, and the closed neighborhood of a reservoir vertex is a transversal of
size `K + 1`.
-/

namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- The set of sizes of the cliques (maximal complete subgraphs) of `G`. -/
def cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k }

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos611

/-- `AllMaximalCliquesAtLeast G k` means that every maximal clique of `G` has at least `k`
vertices. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

end Erdos611

namespace Erdos611.Explicit

open Finset

variable (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p))

/-- The vertices: `inl (t, α)` is the vertex `α` of the clique `{t} × ZMod p` of `H`, and
`inr (u, v)` is the reservoir vertex `(u, v)`. -/
abbrev Vtx : Type := (S × ZMod p) ⊕ (ZMod p × ZMod p)

/-- Adjacency in `H`. -/
def hAdj : Vtx p S → Vtx p S → Prop
  | .inl (t, a), .inl (t', a') => t = t' ∧ a ≠ a'
  | .inl (t, a), .inr (u, v) => a = u + v * (t : ZMod p)
  | .inr (u, v), .inl (t, a) => a = u + v * (t : ZMod p)
  | .inr _, .inr _ => False

/-- The graph `H`: the cliques `{t} × ZMod p`, the independent reservoir `ZMod p × ZMod p`, and the
edges from `(u, v)` to `(t, u + v t)`. -/
def H : SimpleGraph (Vtx p S) where
  Adj := hAdj p S
  symm := ⟨by
    rintro (⟨t, a⟩ | ⟨u, v⟩) (⟨t', a'⟩ | ⟨u', v'⟩) h <;> simp only [hAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (⟨t, a⟩ | ⟨u, v⟩) h <;> simp [hAdj] at h⟩

/-- The graph of the theorem: the complement of `H`. -/
def G : SimpleGraph (Vtx p S) := (H p S)ᶜ

theorem card_vtx : Fintype.card (Vtx p S) = S.card * p + p ^ 2 := by
  simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, sq]

theorem G_adj (x y : Vtx p S) : (G p S).Adj x y ↔ x ≠ y ∧ ¬ hAdj p S x y := by
  rw [G, SimpleGraph.compl_adj]; rfl

/-- Two vertices of a clique of `G` are not adjacent in `H`. -/
theorem not_hAdj_of_mem {s : Finset (Vtx p S)} (hs : (G p S).IsClique (s : Set (Vtx p S)))
    {x y : Vtx p S} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : ¬ hAdj p S x y :=
  ((G_adj p S x y).mp (hs hx hy hxy)).2

/-- A vertex outside a maximal clique of `G` is adjacent in `H` to a vertex of the clique. -/
theorem exists_hAdj_of_not_mem {s : Finset (Vtx p S)}
    (hs : Maximal (fun T : Finset (Vtx p S) => (G p S).IsClique (T : Set (Vtx p S))) s)
    {x : Vtx p S} (hx : x ∉ s) : ∃ y ∈ s, hAdj p S x y := by
  by_contra h
  push_neg at h
  have hc : (G p S).IsClique ((insert x s : Finset (Vtx p S)) : Set (Vtx p S)) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hs.1, fun b hb hxb => (G_adj p S x b).mpr ⟨hxb, h b hb⟩⟩
  exact hx (hs.2 hc (Finset.subset_insert x s) (Finset.mem_insert_self x s))

/-! ## Counting lines -/

/-- At least `(p - 1)(p + 1 - K)` of the `p^2` lines `y = u + v t` miss all the points
`(t, a t)`, `t ∈ S`. -/
theorem lines_card (a : ZMod p → ZMod p) :
    (p - 1) * (p + 1 - S.card) ≤
      (univ.filter (fun uv : ZMod p × ZMod p => ∀ t ∈ S, uv.1 + uv.2 * t ≠ a t)).card := by
  classical
  have hp := (Fact.out : p.Prime)
  have hSp : S.card ≤ p := by
    have := Finset.card_le_univ S
    rwa [ZMod.card] at this
  set Z := univ.filter (fun uv : ZMod p × ZMod p => ∀ t ∈ S, uv.1 + uv.2 * t ≠ a t) with hZdef
  rcases Nat.eq_zero_or_pos S.card with hK0 | hKpos
  · have hS : S = ∅ := Finset.card_eq_zero.mp hK0
    have hZ : Z = univ := by
      rw [hZdef]; ext uv; simp [hS]
    rw [hZ, card_univ, Fintype.card_prod, ZMod.card, hK0]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    rw [hq, Nat.add_sub_cancel, Nat.sub_zero]
    nlinarith
  set K := S.card with hK
  set N : ZMod p × ZMod p → ℕ := fun uv => (S.filter (fun t => uv.1 + uv.2 * t = a t)).card
    with hN
  -- each point lies on `p` lines
  have hcol : ∀ t : ZMod p,
      (univ.filter (fun uv : ZMod p × ZMod p => uv.1 + uv.2 * t = a t)).card = p := by
    intro t
    have : univ.filter (fun uv : ZMod p × ZMod p => uv.1 + uv.2 * t = a t) =
        univ.image (fun v : ZMod p => (a t - v * t, v)) := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨v, by rw [← h]; ring, rfl⟩
      · rintro ⟨w, hw1, rfl⟩; rw [← hw1]; ring
    rw [this, card_image_of_injective _ (fun v w h => by simpa using congrArg Prod.snd h), card_univ,
      ZMod.card]
  have hsum1 : ∑ uv : ZMod p × ZMod p, N uv = K * p := by
    simp only [hN, card_filter]
    rw [Finset.sum_comm]
    simp only [← card_filter, hcol, sum_const, smul_eq_mul, ← hK]
  -- two points with different first coordinates lie on exactly one line
  have hpair : ∀ t t' : ZMod p, t ≠ t' →
      (univ.filter (fun uv : ZMod p × ZMod p =>
        uv.1 + uv.2 * t = a t ∧ uv.1 + uv.2 * t' = a t')).card = 1 := by
    intro t t' htt'
    rw [card_eq_one]
    have hne : t - t' ≠ 0 := sub_ne_zero.mpr htt'
    refine ⟨(a t - ((a t - a t') / (t - t')) * t, (a t - a t') / (t - t')), ?_⟩
    ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hv : v = (a t - a t') / (t - t') := by
        rw [eq_div_iff hne]
        linear_combination h1 - h2
      refine ⟨?_, hv⟩
      rw [← hv]; linear_combination h1
    · rintro ⟨rfl, rfl⟩
      constructor
      · ring
      · field_simp
        ring
  have hsum2 : ∑ uv : ZMod p × ZMod p, ((S.filter (fun t => uv.1 + uv.2 * t = a t)).offDiag).card =
      S.offDiag.card := by
    have hoff : ∀ uv : ZMod p × ZMod p, (S.filter (fun t => uv.1 + uv.2 * t = a t)).offDiag =
        S.offDiag.filter (fun tt => uv.1 + uv.2 * tt.1 = a tt.1 ∧ uv.1 + uv.2 * tt.2 = a tt.2) := by
      intro uv; ext ⟨t, t'⟩; simp only [mem_offDiag, mem_filter]; tauto
    simp only [hoff, card_filter]
    rw [Finset.sum_comm, card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro tt htt
    rw [← card_filter]
    exact hpair tt.1 tt.2 (mem_offDiag.mp htt).2.2
  -- the pointwise bound `K [N = 0] ≥ (N - 1) (N - K)`
  have hNle : ∀ uv, N uv ≤ K := fun uv => card_filter_le _ _
  have hpt : ∀ uv, (((N uv * N uv - N uv : ℕ) : ℤ) - K * N uv + K) ≤
      K * (if N uv = 0 then (1 : ℤ) else 0) := by
    intro uv
    rw [Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    have h1 : (N uv : ℤ) ≤ K := by exact_mod_cast hNle uv
    split_ifs with h0
    · rw [h0]; simp
    · have h2 : (1 : ℤ) ≤ N uv := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      nlinarith
  have hZcard : (Z.card : ℤ) = ∑ uv : ZMod p × ZMod p, (if N uv = 0 then (1 : ℤ) else 0) := by
    rw [hZdef, card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro uv _
    have hiff : (∀ t ∈ S, uv.1 + uv.2 * t ≠ a t) ↔ N uv = 0 := by
      simp only [hN, card_eq_zero, filter_eq_empty_iff]
    by_cases h : N uv = 0
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hq => h (hiff.mp hq)), if_neg h]
  have hsum := Finset.sum_le_sum (fun uv (_ : uv ∈ (univ : Finset (ZMod p × ZMod p))) => hpt uv)
  rw [← Finset.mul_sum, ← hZcard] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have e1 : ∑ uv : ZMod p × ZMod p, ((N uv * N uv - N uv : ℕ) : ℤ) = K * K - K := by
    have : ∑ uv : ZMod p × ZMod p, (N uv * N uv - N uv : ℕ) = K * K - K := by
      rw [← offDiag_card]
      rw [← hsum2]
      apply Finset.sum_congr rfl
      intro uv _
      rw [offDiag_card]
    rw [← Nat.cast_sum, this, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  have e2 : ∑ uv : ZMod p × ZMod p, (N uv : ℤ) = K * p := by
    rw [← Nat.cast_sum, hsum1]; push_cast; ring
  have e3 : ∑ _uv : ZMod p × ZMod p, (K : ℤ) = K * (p * p) := by
    rw [sum_const, card_univ, Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [e1, e2, e3] at hsum
  have hKz : (0 : ℤ) < K := by exact_mod_cast hKpos
  have hfinal : ((p : ℤ) - 1) * ((p : ℤ) + 1 - K) ≤ Z.card := by
    nlinarith
  have hcast : (((p - 1) * (p + 1 - K) : ℕ) : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) + 1 - K) := by
    rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub (by omega)]
    push_cast; ring
  exact_mod_cast (hcast ▸ hfinal)

/-! ## Maximal cliques of `G` are large -/

/-- Every maximal clique of `G` contains the reservoir vertices off the lines through a transversal,
so it has at least `(p - 1)(p + 1 - K)` vertices. -/
theorem le_card_of_maximal (s : Finset (Vtx p S))
    (hs : Maximal (fun T : Finset (Vtx p S) => (G p S).IsClique (T : Set (Vtx p S))) s) :
    (p - 1) * (p + 1 - S.card) ≤ s.card := by
  classical
  let a : ZMod p → ZMod p := fun t =>
    if h : ∃ α : ZMod p, ∃ ht : t ∈ S, (Sum.inl (⟨t, ht⟩, α) : Vtx p S) ∈ s then
      Classical.choose h else 0
  have key : ∀ uv ∈ univ.filter (fun uv : ZMod p × ZMod p => ∀ t ∈ S, uv.1 + uv.2 * t ≠ a t),
      (Sum.inr uv : Vtx p S) ∈ s := by
    rintro ⟨u, v⟩ huv
    simp only [mem_filter, mem_univ, true_and] at huv
    by_contra hnot
    obtain ⟨y, hy, hadj⟩ := exists_hAdj_of_not_mem p S hs hnot
    rcases y with ⟨⟨t, ht⟩, α⟩ | ⟨u', v'⟩
    · simp only [hAdj] at hadj
      have hex : ∃ α : ZMod p, ∃ ht : t ∈ S, (Sum.inl (⟨t, ht⟩, α) : Vtx p S) ∈ s := ⟨α, ht, hy⟩
      have ha : a t = Classical.choose hex := dif_pos hex
      obtain ⟨ht', hβ⟩ := Classical.choose_spec hex
      have hαβ : α = Classical.choose hex := by
        by_contra hne
        exact not_hAdj_of_mem p S hs.1 hy hβ (by simp [hne]) ⟨rfl, hne⟩
      exact huv t ht (by rw [ha, ← hαβ, hadj])
    · simp [hAdj] at hadj
  calc (p - 1) * (p + 1 - S.card)
      ≤ (univ.filter (fun uv : ZMod p × ZMod p => ∀ t ∈ S, uv.1 + uv.2 * t ≠ a t)).card :=
        lines_card p S a
    _ = ((univ.filter (fun uv : ZMod p × ZMod p => ∀ t ∈ S, uv.1 + uv.2 * t ≠ a t)).map
          ⟨Sum.inr, Sum.inr_injective⟩).card := (card_map _).symm
    _ ≤ s.card := by
        apply card_le_card
        intro x hx
        simp only [mem_map, Function.Embedding.coeFn_mk] at hx
        obtain ⟨uv, huv, rfl⟩ := hx
        exact key uv huv

theorem allMaximalCliquesAtLeast :
    AllMaximalCliquesAtLeast (G p S) (((p - 1) * (p + 1 - S.card) : ℕ) : ℝ) := by
  rintro k ⟨s, hs, rfl⟩
  exact_mod_cast le_card_of_maximal p S s hs

/-- For `p ≥ 3` every maximal clique of `G` has at least two vertices, so the site's `τ`, which
ignores one-vertex maximal cliques, loses nothing here. -/
theorem two_le_card_of_maximal (hp3 : 3 ≤ p) (s : Finset (Vtx p S))
    (hs : Maximal (fun T : Finset (Vtx p S) => (G p S).IsClique (T : Set (Vtx p S))) s) :
    2 ≤ s.card := by
  have h := le_card_of_maximal p S s hs
  have hSp : S.card ≤ p := by
    have := Finset.card_le_univ S
    rwa [ZMod.card] at this
  have : 2 ≤ (p - 1) * (p + 1 - S.card) := by
    have h1 : 1 ≤ p + 1 - S.card := by omega
    have h2 : 2 ≤ p - 1 := by omega
    calc 2 ≤ p - 1 := h2
      _ = (p - 1) * 1 := (mul_one _).symm
      _ ≤ (p - 1) * (p + 1 - S.card) := Nat.mul_le_mul_left _ h1
  omega

/-! ## The maximal cliques `{(t, j t)} ∪ {(u, v) : u + v t ≠ j t}` -/

open Classical in
/-- The maximal clique of `G` attached to a function `j : S → ZMod p`. -/
noncomputable def I (j : S → ZMod p) : Finset (Vtx p S) :=
  univ.filter (fun x => match x with
    | .inl (t, α) => α = j t
    | .inr (u, v) => ∀ t : S, u + v * (t : ZMod p) ≠ j t)

theorem mem_I_inl (j : S → ZMod p) (t : S) (α : ZMod p) :
    (Sum.inl (t, α) : Vtx p S) ∈ I p S j ↔ α = j t := by
  simp [I]

theorem mem_I_inr (j : S → ZMod p) (u v : ZMod p) :
    (Sum.inr (u, v) : Vtx p S) ∈ I p S j ↔ ∀ t : S, u + v * (t : ZMod p) ≠ j t := by
  simp [I]

theorem I_maximal (j : S → ZMod p) :
    Maximal (fun T : Finset (Vtx p S) => (G p S).IsClique (T : Set (Vtx p S))) (I p S j) := by
  constructor
  · intro x hx y hy hxy
    rw [G_adj]
    refine ⟨hxy, ?_⟩
    simp only [Finset.mem_coe] at hx hy
    rcases x with ⟨t, α⟩ | ⟨u, v⟩ <;> rcases y with ⟨t', α'⟩ | ⟨u', v'⟩
    · rw [mem_I_inl] at hx hy
      simp only [hAdj]
      rintro ⟨rfl, hne⟩
      exact hne (hx.trans hy.symm)
    · rw [mem_I_inl] at hx
      rw [mem_I_inr] at hy
      simp only [hAdj]
      intro h
      exact hy t (by rw [← h, hx])
    · rw [mem_I_inr] at hx
      rw [mem_I_inl] at hy
      simp only [hAdj]
      intro h
      exact hx t' (by rw [← h, hy])
    · simp [hAdj]
  · intro T hT hsub y hy
    by_contra hyI
    rcases y with ⟨t, α⟩ | ⟨u, v⟩
    · rw [mem_I_inl] at hyI
      have hmem : (Sum.inl (t, j t) : Vtx p S) ∈ T := hsub ((mem_I_inl p S j t (j t)).mpr rfl)
      have hne : (Sum.inl (t, α) : Vtx p S) ≠ Sum.inl (t, j t) := by simp [hyI]
      exact not_hAdj_of_mem p S hT hy hmem hne ⟨rfl, hyI⟩
    · rw [mem_I_inr] at hyI
      push_neg at hyI
      obtain ⟨t, ht⟩ := hyI
      have hmem : (Sum.inl (t, j t) : Vtx p S) ∈ T := hsub ((mem_I_inl p S j t (j t)).mpr rfl)
      exact not_hAdj_of_mem p S hT hy hmem (by simp) ht.symm

/-! ## Lower bound for the clique transversal number -/

/-- A set of at most `K` vertices misses one of the cliques `I j` (Hall's theorem gives distinct
cliques for the reservoir vertices of `T`). -/
theorem exists_I_avoiding (hK : S.card ≤ p - 1) (T : Finset (Vtx p S)) (hT : T.card ≤ S.card) :
    ∃ j : S → ZMod p, ∀ x ∈ I p S j, x ∉ T := by
  classical
  have hp := (Fact.out : p.Prime)
  have hcard := card_toLeft_add_card_toRight (u := T)
  -- for a reservoir vertex `x` of `T`, the cliques where its neighbor is not in `T`
  let A : T.toRight → Finset S := fun x =>
    univ.filter (fun t : S => (Sum.inl (t, x.1.1 + x.1.2 * (t : ZMod p)) : Vtx p S) ∉ T)
  have hA : ∀ x, T.toRight.card ≤ (A x).card := by
    intro x
    have h1 : (univ.filter (fun t : S =>
        (Sum.inl (t, x.1.1 + x.1.2 * (t : ZMod p)) : Vtx p S) ∈ T)).card ≤ T.toLeft.card := by
      apply card_le_card_of_injOn (fun t : S => (t, x.1.1 + x.1.2 * (t : ZMod p)))
      · intro t ht
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht
        simpa using ht
      · intro t1 _ t2 _ h
        exact (Prod.mk.inj h).1
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset S))
      (fun t : S => (Sum.inl (t, x.1.1 + x.1.2 * (t : ZMod p)) : Vtx p S) ∈ T)
    rw [card_univ, Fintype.card_coe] at h2
    have h3 : (A x).card = (univ.filter (fun t : S =>
        ¬ (Sum.inl (t, x.1.1 + x.1.2 * (t : ZMod p)) : Vtx p S) ∈ T)).card := rfl
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    · calc s.card ≤ (univ : Finset T.toRight).card := card_le_univ s
        _ = T.toRight.card := by rw [card_univ, Fintype.card_coe]
        _ ≤ (A x0).card := hA x0
        _ ≤ (s.biUnion A).card := card_le_card (subset_biUnion_of_mem A hx0))
  -- every clique has a vertex outside `T`
  have hfree : ∀ t : S, ∃ α : ZMod p, (Sum.inl (t, α) : Vtx p S) ∉ T := by
    intro t
    by_contra hall
    push_neg at hall
    have hsub : univ.image (fun α : ZMod p => (t, α)) ⊆ T.toLeft := by
      intro y hy
      simp only [mem_image, mem_univ, true_and] at hy
      obtain ⟨α, rfl⟩ := hy
      simpa using hall α
    have h3 := card_le_card hsub
    rw [card_image_of_injective _ (fun α β h => (Prod.mk.inj h).2), card_univ, ZMod.card] at h3
    have := hp.two_le
    omega
  let j : S → ZMod p := fun t =>
    if h : ∃ x : T.toRight, f x = t then
      (Classical.choose h).1.1 + (Classical.choose h).1.2 * (t : ZMod p)
    else Classical.choose (hfree t)
  refine ⟨j, ?_⟩
  intro y hy hyT
  rcases y with ⟨t, α⟩ | ⟨u, v⟩
  · rw [mem_I_inl] at hy
    subst hy
    by_cases h : ∃ x : T.toRight, f x = t
    · have hjt : j t = (Classical.choose h).1.1 + (Classical.choose h).1.2 * (t : ZMod p) := dif_pos h
      have hmem := hf_mem (Classical.choose h)
      rw [Classical.choose_spec h] at hmem
      simp only [A, mem_filter, mem_univ, true_and] at hmem
      rw [hjt] at hyT
      exact hmem hyT
    · have hjt : j t = Classical.choose (hfree t) := dif_neg h
      rw [hjt] at hyT
      exact Classical.choose_spec (hfree t) hyT
  · rw [mem_I_inr] at hy
    have hx : (u, v) ∈ T.toRight := by simpa using hyT
    let x : T.toRight := ⟨(u, v), hx⟩
    have h : ∃ x' : T.toRight, f x' = f x := ⟨x, rfl⟩
    have hx' : Classical.choose h = x := hf_inj (Classical.choose_spec h)
    have hjt : j (f x) = (Classical.choose h).1.1 + (Classical.choose h).1.2 * (f x : ZMod p) :=
      dif_pos h
    rw [hx'] at hjt
    exact hy (f x) hjt.symm

/-- The clique transversal number of `G` is `K + 1`. -/
theorem cliqueTransversalNumber_eq (hK : S.card ≤ p - 1) :
    (G p S).cliqueTransversalNumber = S.card + 1 := by
  classical
  have hp := (Fact.out : p.Prime)
  -- the closed neighborhood of the reservoir vertex `(0, 0)`
  let T0 : Finset (Vtx p S) := insert (Sum.inr (0, 0)) (univ.image (fun t : S => Sum.inl (t, 0)))
  have hT0card : T0.card = S.card + 1 := by
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun t t' h => by simpa using h),
      card_univ, Fintype.card_coe]
  have hT0 : (G p S).IsCliqueTransversal T0 := by
    intro s hs
    by_cases h : (Sum.inr (0, 0) : Vtx p S) ∈ s
    · exact ⟨_, h, mem_insert_self _ _⟩
    · obtain ⟨y, hy, hadj⟩ := exists_hAdj_of_not_mem p S hs.1 h
      rcases y with ⟨t, α⟩ | ⟨u, v⟩
      · simp only [hAdj, zero_mul, add_zero] at hadj
        refine ⟨_, hy, ?_⟩
        rw [hadj]
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ t))
      · simp [hAdj] at hadj
  have hlow : ∀ T : Finset (Vtx p S), (G p S).IsCliqueTransversal T → S.card + 1 ≤ T.card := by
    intro T hT
    by_contra hlt
    push_neg at hlt
    obtain ⟨j, hj⟩ := exists_I_avoiding p S hK T (by omega)
    have hbig : (G p S).IsBigMaximalClique (I p S j) := by
      refine ⟨I_maximal p S j, ?_⟩
      have h := le_card_of_maximal p S (I p S j) (I_maximal p S j)
      have hp2 := hp.two_le
      have h1 : 2 ≤ p + 1 - S.card := by omega
      have h2 : 1 ≤ p - 1 := by omega
      calc 2 = 1 * 2 := rfl
        _ ≤ (p - 1) * (p + 1 - S.card) := Nat.mul_le_mul h2 h1
        _ ≤ (I p S j).card := h
    obtain ⟨v, hv, hvT⟩ := hT _ hbig
    exact hj v hv hvT
  apply le_antisymm
  · exact Nat.sInf_le ⟨T0, hT0, hT0card⟩
  · refine le_csInf ⟨S.card + 1, T0, hT0, hT0card⟩ ?_
    rintro k ⟨T, hT, rfl⟩
    exact hlow T hT

/-! ## Moving the graph to `Fin n` -/

section Transfer

variable {V W : Type} (Γ : SimpleGraph V) (g : W ≃ V)

theorem isClique_comap_iff (s : Finset W) :
    (Γ.comap g).IsClique (s : Set W) ↔ Γ.IsClique ((s.map g.toEmbedding : Finset V) : Set V) := by
  constructor
  · intro h x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact h hx' hy' (fun he => hxy (by rw [he]))
  · intro h x hx y hy hxy
    exact h (Finset.mem_coe.mpr (Finset.mem_map_of_mem g.toEmbedding hx))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem g.toEmbedding hy)) (fun he => hxy (g.injective he))

theorem map_map_symm (t : Finset V) : (t.map g.symm.toEmbedding).map g.toEmbedding = t := by
  rw [Finset.map_map]; ext x; simp

theorem maximal_comap_iff (s : Finset W) :
    Maximal (fun T : Finset W => (Γ.comap g).IsClique (T : Set W)) s ↔
      Maximal (fun T : Finset V => Γ.IsClique (T : Set V)) (s.map g.toEmbedding) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(isClique_comap_iff Γ g s).mp h1, fun T hT hsT => ?_⟩
    have hT' : (Γ.comap g).IsClique ((T.map g.symm.toEmbedding : Finset W) : Set W) := by
      rw [isClique_comap_iff, map_map_symm]; exact hT
    have hsub : s ≤ T.map g.symm.toEmbedding := by
      intro x hx
      have : g x ∈ T := hsT (Finset.mem_map_of_mem _ hx)
      exact Finset.mem_map.mpr ⟨g x, this, by simp⟩
    have hle := h2 hT' hsub
    intro y hy
    have : g.symm y ∈ s := hle (Finset.mem_map_of_mem _ hy)
    exact Finset.mem_map.mpr ⟨g.symm y, this, by simp⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(isClique_comap_iff Γ g s).mpr h1, fun T hT hsT => ?_⟩
    have hT' := (isClique_comap_iff Γ g T).mp hT
    exact Finset.map_subset_map.mp (h2 hT' (Finset.map_subset_map.mpr hsT))

theorem cliqueSizes_comap : (Γ.comap g).cliqueSizes = Γ.cliqueSizes := by
  ext k
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.map g.toEmbedding, (maximal_comap_iff Γ g s).mp hs, Finset.card_map _⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.map g.symm.toEmbedding, ?_, Finset.card_map _⟩
    rw [maximal_comap_iff, map_map_symm]; exact ht

theorem isCliqueTransversal_comap_iff (T : Finset W) :
    (Γ.comap g).IsCliqueTransversal T ↔ Γ.IsCliqueTransversal (T.map g.toEmbedding) := by
  constructor
  · intro hT s hs
    have hs' : (Γ.comap g).IsBigMaximalClique (s.map g.symm.toEmbedding) := by
      refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
      rw [maximal_comap_iff, map_map_symm]; exact hs.1
    obtain ⟨v, hv, hvT⟩ := hT _ hs'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨w, hw, Finset.mem_map.mpr ⟨g.symm w, hvT, by simp⟩⟩
  · intro hT s hs
    have hs' : Γ.IsBigMaximalClique (s.map g.toEmbedding) :=
      ⟨(maximal_comap_iff Γ g s).mp hs.1, by rw [Finset.card_map]; exact hs.2⟩
    obtain ⟨v, hv, hvT⟩ := hT _ hs'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w', hw', hw'eq⟩ := Finset.mem_map.mp hvT
    have : w' = w := g.injective hw'eq
    exact ⟨w, hw, this ▸ hw'⟩

theorem cliqueTransversalNumber_comap :
    (Γ.comap g).cliqueTransversalNumber = Γ.cliqueTransversalNumber := by
  unfold SimpleGraph.cliqueTransversalNumber
  congr 1
  ext k
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T.map g.toEmbedding, (isCliqueTransversal_comap_iff Γ g T).mp hT, Finset.card_map _⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map g.symm.toEmbedding, ?_, Finset.card_map _⟩
    rw [isCliqueTransversal_comap_iff, map_map_symm]; exact hT

end Transfer

/-- For an odd prime `p` and `K = (p + 1) / 2`: a graph on `(3 p^2 + p) / 2` vertices whose maximal
cliques all have at least `(p^2 - 1) / 2` vertices and whose clique transversal number is
`(p + 3) / 2`. -/
theorem odd_prime (hp2 : p ≠ 2) : ∃ Γ : SimpleGraph (Fin ((3 * p ^ 2 + p) / 2)),
    AllMaximalCliquesAtLeast Γ (((p : ℝ) ^ 2 - 1) / 2) ∧
      Γ.cliqueTransversalNumber = (p + 3) / 2 := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let S : Finset (ZMod p) := (range ((p + 1) / 2)).image (fun i : ℕ => (i : ZMod p))
  have hS : S.card = (p + 1) / 2 := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h' := (ZMod.natCast_eq_natCast_iff' i j p).mp h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  have hcard : Fintype.card (Vtx p S) = (3 * p ^ 2 + p) / 2 := by
    rw [card_vtx, hS]
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    ring
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨(G p S).comap e.symm, ?_, ?_⟩
  · intro k hk
    rw [cliqueSizes_comap] at hk
    have h := allMaximalCliquesAtLeast p S k hk
    have hval : ((((p - 1) * (p + 1 - S.card) : ℕ)) : ℝ) = ((p : ℝ) ^ 2 - 1) / 2 := by
      rw [hS, show p + 1 - (p + 1) / 2 = (p + 1) / 2 by omega]
      obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
      rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show 2 * m + 1 - 1 = 2 * m by omega]
      push_cast
      ring
    rw [hval] at h
    exact h
  · rw [cliqueTransversalNumber_comap, cliqueTransversalNumber_eq p S (by rw [hS]; omega), hS]
    omega

end Erdos611.Explicit
