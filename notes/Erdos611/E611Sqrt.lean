import Mathlib

/-!
# Erdős Problem 611: the clique transversal number can be of order `√n`

`Erdos611.erdos_611.parts.i` asks whether, for every `c > 0`, graphs on `n` vertices whose maximal
cliques all have at least `c n` vertices have clique transversal number `o(n)`. We show that `o(n)`
cannot be improved beyond order `√n`: for every `c < 1` there are such graphs on `Fin n`, for all
large `n`, with clique transversal number at least `C √n` (`Erdos611.sqrt_lower_bound`).

The graphs. For a prime `p`, a set `S` of `K` residues mod `p`, and a finite reservoir `R` with a
map `ℓ : R → ZMod p × ZMod p` (the line `y = u + v t` of each reservoir vertex), let `H` be the
graph on `(S × ZMod p) ⊕ R` in which each `{t} × ZMod p` (`t ∈ S`) is a clique, different cliques
are not joined, the reservoir is independent, and `r ∈ R` is joined to `(t, u + v t)` for every
`t ∈ S`, where `(u, v) = ℓ r`. Let `G = Hᶜ`, so that the maximal cliques of `G` are the maximal
independent sets of `H`. If every fiber of `ℓ` has at least `m ≥ 1` points, then

* every maximal clique of `G` has at least `m (p - 1)(p + 1 - K)` vertices (`le_card_of_maximal`,
  `allMaximalCliquesAtLeast`);
* if `K ≤ p - 1`, the clique transversal number of `G` is `K + 1` (`cliqueTransversalNumber_eq`).

For `Fin n` the reservoir is `m` copies of the plane and a partial copy with `r < p^2` points, so
`n = K p + m p^2 + r`; `p` is a prime between `√n / (2N)` and `√n / N` (Bertrand) and `K = ⌊p/N⌋`
for a large integer `N` depending on `c`.

The definitions `SimpleGraph.cliqueSizes`, `SimpleGraph.IsBigMaximalClique`,
`SimpleGraph.IsCliqueTransversal` and `SimpleGraph.cliqueTransversalNumber` are copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`, and
`Erdos611.AllMaximalCliquesAtLeast` from `FormalConjectures/ErdosProblems/611.lean`, both read at
formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The site's `τ` ignores maximal
cliques with one vertex; nothing is lost here, because every maximal clique of these graphs has at
least `m (p - 1)(p + 1 - K) ≥ 2` vertices.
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

namespace Erdos611.Reservoir

open Finset

variable (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (R : Type) [Fintype R] [DecidableEq R]
  (ℓ : R → ZMod p × ZMod p)

/-- The vertices: `inl (t, α)` is the vertex `α` of the clique `{t} × ZMod p` of `H`, and `inr r`
is a reservoir vertex. -/
abbrev Vtx : Type := (S × ZMod p) ⊕ R

/-- Adjacency in `H`. -/
def hAdj : Vtx p S R → Vtx p S R → Prop
  | .inl (t, a), .inl (t', a') => t = t' ∧ a ≠ a'
  | .inl (t, a), .inr r => a = (ℓ r).1 + (ℓ r).2 * (t : ZMod p)
  | .inr r, .inl (t, a) => a = (ℓ r).1 + (ℓ r).2 * (t : ZMod p)
  | .inr _, .inr _ => False

/-- The graph `H`: the cliques `{t} × ZMod p`, the independent reservoir, and the edges from `r` to
`(t, u + v t)` for `(u, v) = ℓ r`. -/
def H : SimpleGraph (Vtx p S R) where
  Adj := hAdj p S R ℓ
  symm := ⟨by
    rintro (⟨t, a⟩ | r) (⟨t', a'⟩ | r') h <;> simp only [hAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (⟨t, a⟩ | r) h <;> simp [hAdj] at h⟩

/-- The graph of the theorem: the complement of `H`. -/
def G : SimpleGraph (Vtx p S R) := (H p S R ℓ)ᶜ

omit [DecidableEq R] in
theorem card_vtx : Fintype.card (Vtx p S R) = S.card * p + Fintype.card R := by
  simp [Fintype.card_sum, Fintype.card_prod, ZMod.card]

omit [Fintype R] [DecidableEq R] in
theorem G_adj (x y : Vtx p S R) : (G p S R ℓ).Adj x y ↔ x ≠ y ∧ ¬ hAdj p S R ℓ x y := by
  rw [G, SimpleGraph.compl_adj]; rfl

omit [Fintype R] [DecidableEq R] in
/-- Two vertices of a clique of `G` are not adjacent in `H`. -/
theorem not_hAdj_of_mem {s : Finset (Vtx p S R)} (hs : (G p S R ℓ).IsClique (s : Set (Vtx p S R)))
    {x y : Vtx p S R} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : ¬ hAdj p S R ℓ x y :=
  ((G_adj p S R ℓ x y).mp (hs hx hy hxy)).2

omit [Fintype R] in
/-- A vertex outside a maximal clique of `G` is adjacent in `H` to a vertex of the clique. -/
theorem exists_hAdj_of_not_mem {s : Finset (Vtx p S R)}
    (hs : Maximal (fun T : Finset (Vtx p S R) => (G p S R ℓ).IsClique (T : Set (Vtx p S R))) s)
    {x : Vtx p S R} (hx : x ∉ s) : ∃ y ∈ s, hAdj p S R ℓ x y := by
  by_contra h
  push Not at h
  have hc : (G p S R ℓ).IsClique ((insert x s : Finset (Vtx p S R)) : Set (Vtx p S R)) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hs.1, fun b hb hxb => (G_adj p S R ℓ x b).mpr ⟨hxb, h b hb⟩⟩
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
    rw [sum_const, card_univ, Fintype.card_prod, ZMod.card]; ring
  rw [e1, e2, e3] at hsum
  have hKz : (0 : ℤ) < K := by exact_mod_cast hKpos
  have hfinal : ((p : ℤ) - 1) * ((p : ℤ) + 1 - K) ≤ Z.card := by
    nlinarith
  have hcast : (((p - 1) * (p + 1 - K) : ℕ) : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) + 1 - K) := by
    rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub (by omega)]
    push_cast; ring
  exact_mod_cast (hcast ▸ hfinal)

/-! ## Maximal cliques of `G` are large -/

/-- Every maximal clique of `G` contains the reservoir vertices whose lines miss a transversal of
the cliques `{t} × ZMod p`, so it has at least `m (p - 1)(p + 1 - K)` vertices when every fiber of
`ℓ` has at least `m` points. -/
theorem le_card_of_maximal (m : ℕ)
    (hfib : ∀ uv : ZMod p × ZMod p, m ≤ (univ.filter (fun r : R => ℓ r = uv)).card)
    (s : Finset (Vtx p S R))
    (hs : Maximal (fun T : Finset (Vtx p S R) => (G p S R ℓ).IsClique (T : Set (Vtx p S R))) s) :
    m * ((p - 1) * (p + 1 - S.card)) ≤ s.card := by
  classical
  let a : ZMod p → ZMod p := fun t =>
    if h : ∃ α : ZMod p, ∃ ht : t ∈ S, (Sum.inl (⟨t, ht⟩, α) : Vtx p S R) ∈ s then
      Classical.choose h else 0
  set Z := univ.filter (fun uv : ZMod p × ZMod p => ∀ t ∈ S, uv.1 + uv.2 * t ≠ a t) with hZ
  have key : ∀ r : R, ℓ r ∈ Z → (Sum.inr r : Vtx p S R) ∈ s := by
    intro r hr
    simp only [hZ, mem_filter, mem_univ, true_and] at hr
    by_contra hnot
    obtain ⟨y, hy, hadj⟩ := exists_hAdj_of_not_mem p S R ℓ hs hnot
    rcases y with ⟨⟨t, ht⟩, α⟩ | r'
    · simp only [hAdj] at hadj
      have hex : ∃ α : ZMod p, ∃ ht : t ∈ S, (Sum.inl (⟨t, ht⟩, α) : Vtx p S R) ∈ s := ⟨α, ht, hy⟩
      have ha : a t = Classical.choose hex := dif_pos hex
      obtain ⟨ht', hβ⟩ := Classical.choose_spec hex
      have hαβ : α = Classical.choose hex := by
        by_contra hne
        exact not_hAdj_of_mem p S R ℓ hs.1 hy hβ (by simp [hne]) ⟨rfl, hne⟩
      exact hr t ht (by rw [ha, ← hαβ, hadj])
    · simp [hAdj] at hadj
  have hfiber : ∑ uv ∈ Z, (univ.filter (fun r : R => ℓ r = uv)).card =
      (univ.filter (fun r : R => ℓ r ∈ Z)).card := by
    have hmaps := card_eq_sum_card_fiberwise (f := ℓ) (s := univ.filter (fun r : R => ℓ r ∈ Z))
      (t := Z) (by intro r hr; simpa using hr)
    rw [hmaps]
    apply sum_congr rfl
    intro uv huv
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨by rw [h]; exact huv, h⟩
    · intro h
      exact h.2
  calc m * ((p - 1) * (p + 1 - S.card))
      ≤ m * Z.card := Nat.mul_le_mul_left _ (lines_card p S a)
    _ = ∑ _uv ∈ Z, m := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ uv ∈ Z, (univ.filter (fun r : R => ℓ r = uv)).card := sum_le_sum (fun uv _ => hfib uv)
    _ = (univ.filter (fun r : R => ℓ r ∈ Z)).card := hfiber
    _ = ((univ.filter (fun r : R => ℓ r ∈ Z)).map ⟨Sum.inr, Sum.inr_injective⟩).card :=
        (card_map _).symm
    _ ≤ s.card := by
        apply card_le_card
        intro x hx
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        exact key r hr

theorem allMaximalCliquesAtLeast (m : ℕ)
    (hfib : ∀ uv : ZMod p × ZMod p, m ≤ (univ.filter (fun r : R => ℓ r = uv)).card) :
    AllMaximalCliquesAtLeast (G p S R ℓ) ((m * ((p - 1) * (p + 1 - S.card)) : ℕ) : ℝ) := by
  rintro k ⟨s, hs, rfl⟩
  exact_mod_cast le_card_of_maximal p S R ℓ m hfib s hs

/-! ## The maximal cliques `{(t, j t)} ∪ {r : ℓ r misses every (t, j t)}` -/

open Classical in
/-- The maximal clique of `G` attached to a function `j : S → ZMod p`. -/
noncomputable def I (j : S → ZMod p) : Finset (Vtx p S R) :=
  univ.filter (fun x => match x with
    | .inl (t, α) => α = j t
    | .inr r => ∀ t : S, (ℓ r).1 + (ℓ r).2 * (t : ZMod p) ≠ j t)

omit [DecidableEq R] in
theorem mem_I_inl (j : S → ZMod p) (t : S) (α : ZMod p) :
    (Sum.inl (t, α) : Vtx p S R) ∈ I p S R ℓ j ↔ α = j t := by
  simp [I]

omit [DecidableEq R] in
theorem mem_I_inr (j : S → ZMod p) (r : R) :
    (Sum.inr r : Vtx p S R) ∈ I p S R ℓ j ↔ ∀ t : S, (ℓ r).1 + (ℓ r).2 * (t : ZMod p) ≠ j t := by
  simp [I]

theorem I_maximal (j : S → ZMod p) :
    Maximal (fun T : Finset (Vtx p S R) => (G p S R ℓ).IsClique (T : Set (Vtx p S R)))
      (I p S R ℓ j) := by
  constructor
  · intro x hx y hy hxy
    rw [G_adj]
    refine ⟨hxy, ?_⟩
    simp only [Finset.mem_coe] at hx hy
    rcases x with ⟨t, α⟩ | r <;> rcases y with ⟨t', α'⟩ | r'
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
    rcases y with ⟨t, α⟩ | r
    · rw [mem_I_inl] at hyI
      have hmem : (Sum.inl (t, j t) : Vtx p S R) ∈ T :=
        hsub ((mem_I_inl p S R ℓ j t (j t)).mpr rfl)
      have hne : (Sum.inl (t, α) : Vtx p S R) ≠ Sum.inl (t, j t) := by simp [hyI]
      exact not_hAdj_of_mem p S R ℓ hT hy hmem hne ⟨rfl, hyI⟩
    · rw [mem_I_inr] at hyI
      push Not at hyI
      obtain ⟨t, ht⟩ := hyI
      have hmem : (Sum.inl (t, j t) : Vtx p S R) ∈ T :=
        hsub ((mem_I_inl p S R ℓ j t (j t)).mpr rfl)
      exact not_hAdj_of_mem p S R ℓ hT hy hmem (by simp) ht.symm

/-! ## The clique transversal number -/

/-- A set of at most `K` vertices misses one of the cliques `I j` (Hall's theorem gives distinct
cliques for the reservoir vertices of `T`). -/
theorem exists_I_avoiding (hK : S.card ≤ p - 1) (T : Finset (Vtx p S R)) (hT : T.card ≤ S.card) :
    ∃ j : S → ZMod p, ∀ x ∈ I p S R ℓ j, x ∉ T := by
  classical
  have hp := (Fact.out : p.Prime)
  have hcard := card_toLeft_add_card_toRight (u := T)
  -- for a reservoir vertex `x` of `T`, the cliques where its neighbor is not in `T`
  let A : T.toRight → Finset S := fun x =>
    univ.filter (fun t : S => (Sum.inl (t, (ℓ x.1).1 + (ℓ x.1).2 * (t : ZMod p)) : Vtx p S R) ∉ T)
  have hA : ∀ x, T.toRight.card ≤ (A x).card := by
    intro x
    have h1 : (univ.filter (fun t : S =>
        (Sum.inl (t, (ℓ x.1).1 + (ℓ x.1).2 * (t : ZMod p)) : Vtx p S R) ∈ T)).card ≤
          T.toLeft.card := by
      apply card_le_card_of_injOn (fun t : S => (t, (ℓ x.1).1 + (ℓ x.1).2 * (t : ZMod p)))
      · intro t ht
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
        simpa using ht
      · intro t1 _ t2 _ h
        exact (Prod.mk.inj h).1
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset S))
      (fun t : S => (Sum.inl (t, (ℓ x.1).1 + (ℓ x.1).2 * (t : ZMod p)) : Vtx p S R) ∈ T)
    rw [card_univ, Fintype.card_coe] at h2
    have h3 : (A x).card = (univ.filter (fun t : S =>
        ¬ (Sum.inl (t, (ℓ x.1).1 + (ℓ x.1).2 * (t : ZMod p)) : Vtx p S R) ∈ T)).card := rfl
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
  have hfree : ∀ t : S, ∃ α : ZMod p, (Sum.inl (t, α) : Vtx p S R) ∉ T := by
    intro t
    by_contra hall
    push Not at hall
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
      (ℓ (Classical.choose h).1).1 + (ℓ (Classical.choose h).1).2 * (t : ZMod p)
    else Classical.choose (hfree t)
  refine ⟨j, ?_⟩
  intro y hy hyT
  rcases y with ⟨t, α⟩ | r
  · rw [mem_I_inl] at hy
    subst hy
    by_cases h : ∃ x : T.toRight, f x = t
    · have hjt : j t =
          (ℓ (Classical.choose h).1).1 + (ℓ (Classical.choose h).1).2 * (t : ZMod p) := dif_pos h
      have hmem := hf_mem (Classical.choose h)
      rw [Classical.choose_spec h] at hmem
      simp only [A, mem_filter, mem_univ, true_and] at hmem
      rw [hjt] at hyT
      exact hmem hyT
    · have hjt : j t = Classical.choose (hfree t) := dif_neg h
      rw [hjt] at hyT
      exact Classical.choose_spec (hfree t) hyT
  · rw [mem_I_inr] at hy
    have hx : r ∈ T.toRight := by simpa using hyT
    let x : T.toRight := ⟨r, hx⟩
    have h : ∃ x' : T.toRight, f x' = f x := ⟨x, rfl⟩
    have hx' : Classical.choose h = x := hf_inj (Classical.choose_spec h)
    have hjt : j (f x) =
        (ℓ (Classical.choose h).1).1 + (ℓ (Classical.choose h).1).2 * (f x : ZMod p) := dif_pos h
    rw [hx'] at hjt
    exact hy (f x) hjt.symm

/-- The clique transversal number of `G` is `K + 1` when every fiber of `ℓ` has at least `m ≥ 1`
points. -/
theorem cliqueTransversalNumber_eq (hK : S.card ≤ p - 1) (m : ℕ) (hm : 1 ≤ m)
    (hfib : ∀ uv : ZMod p × ZMod p, m ≤ (univ.filter (fun r : R => ℓ r = uv)).card) :
    (G p S R ℓ).cliqueTransversalNumber = S.card + 1 := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨r0, -⟩ : (univ.filter (fun r : R => ℓ r = (0, 0))).Nonempty :=
    card_pos.mp (lt_of_lt_of_le hm (hfib (0, 0)))
  -- the closed neighborhood of the reservoir vertex `r0`
  let T0 : Finset (Vtx p S R) :=
    insert (Sum.inr r0) (univ.image (fun t : S => Sum.inl (t, (ℓ r0).1 + (ℓ r0).2 * (t : ZMod p))))
  have hT0card : T0.card = S.card + 1 := by
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun t t' h => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1), card_univ, Fintype.card_coe]
  have hT0 : (G p S R ℓ).IsCliqueTransversal T0 := by
    intro s hs
    by_cases h : (Sum.inr r0 : Vtx p S R) ∈ s
    · exact ⟨_, h, mem_insert_self _ _⟩
    · obtain ⟨y, hy, hadj⟩ := exists_hAdj_of_not_mem p S R ℓ hs.1 h
      rcases y with ⟨t, α⟩ | r
      · simp only [hAdj] at hadj
        refine ⟨_, hy, ?_⟩
        rw [hadj]
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ t))
      · simp [hAdj] at hadj
  have hlow : ∀ T : Finset (Vtx p S R), (G p S R ℓ).IsCliqueTransversal T →
      S.card + 1 ≤ T.card := by
    intro T hT
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := exists_I_avoiding p S R ℓ hK T (by omega)
    have hbig : (G p S R ℓ).IsBigMaximalClique (I p S R ℓ j) := by
      refine ⟨I_maximal p S R ℓ j, ?_⟩
      have h := le_card_of_maximal p S R ℓ m hfib (I p S R ℓ j) (I_maximal p S R ℓ j)
      have hp2 := hp.two_le
      have h1 : 2 ≤ p + 1 - S.card := by omega
      have h2 : 1 ≤ p - 1 := by omega
      calc 2 = 1 * (1 * 2) := rfl
        _ ≤ m * ((p - 1) * (p + 1 - S.card)) := Nat.mul_le_mul hm (Nat.mul_le_mul h2 h1)
        _ ≤ (I p S R ℓ j).card := h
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

end Erdos611.Reservoir

namespace Erdos611.Sqrt

open Finset

/-- The reservoir used on `Fin n`: `m` full copies of the plane and a partial copy `E`. -/
abbrev Res (p m : ℕ) (E : Finset (ZMod p × ZMod p)) : Type :=
  (Fin m × ZMod p × ZMod p) ⊕ {uv // uv ∈ E}

/-- The line of a reservoir vertex. -/
def resLine (p m : ℕ) (E : Finset (ZMod p × ZMod p)) : Res p m E → ZMod p × ZMod p :=
  Sum.elim (fun x => x.2) (fun e => e.1)

/-- Every line carries at least `m` reservoir vertices. -/
theorem fiber_card (p m : ℕ) [Fact p.Prime] (E : Finset (ZMod p × ZMod p))
    (uv : ZMod p × ZMod p) :
    m ≤ (univ.filter (fun r : Res p m E => resLine p m E r = uv)).card := by
  classical
  calc m = (univ : Finset (Fin m)).card := by simp
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun i : Fin m => (Sum.inl (i, uv) : Res p m E))
      · intro i _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      · intro i _ i' _ h
        simpa using h

/-- The arithmetic core: with `n = K p + m p^2 + r`, `r < p^2`, `N K ≤ p`, `m ≥ N^2 - 1` and
`p > N ≥ 4`, the bound `m (p - 1)(p + 1 - K)` is at least `(1 - 3 / N) n`. -/
theorem key_ineq {N p K m r n : ℕ} (hN : 4 ≤ N) (hpN : N < p) (hNK : N * K ≤ p)
    (hm : N ^ 2 - 1 ≤ m) (hr : r < p ^ 2) (hn : n = K * p + m * p ^ 2 + r) :
    (N - 3) * n ≤ N * (m * ((p - 1) * (p + 1 - K))) := by
  have hKp : K ≤ p := by nlinarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  zify [show 3 ≤ N by omega, show 1 ≤ p by omega, show K ≤ p + 1 by omega, hN2] at hm hn ⊢
  have hNK' : (N : ℤ) * K ≤ p := by exact_mod_cast hNK
  have hpN' : (N : ℤ) + 1 ≤ p := by exact_mod_cast hpN
  have hN' : (4 : ℤ) ≤ N := by exact_mod_cast hN
  have hr' : (r : ℤ) + 1 ≤ (p : ℤ) ^ 2 := by exact_mod_cast hr
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hA : ((N : ℤ) - 1) * p ≤ N * (p + 1 - K) := by nlinarith
  have hmp : (0 : ℤ) ≤ m * (p - 1) := mul_nonneg hm0 (by linarith)
  have hA' : (m : ℤ) * (p - 1) * ((N - 1) * p) ≤ m * (p - 1) * (N * (p + 1 - K)) :=
    mul_le_mul_of_nonneg_left hA hmp
  have hB : ((N : ℤ) - 3) * n ≤ (N - 3) * (K * p + m * p ^ 2 + p ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [hn]; linarith
  have hC : (N : ℤ) * (K * p) ≤ p ^ 2 := by nlinarith
  have f1 : ((N : ℤ) - 3) * (N + 1) ≤ N * (N ^ 2 - 1) := by nlinarith
  have f2 : (p : ℤ) ≤ 2 * p - N + 1 := by linarith
  have e2 : ((N : ℤ) - 3) * (N + 1) * p ≤ N * (N ^ 2 - 1) * (2 * p - N + 1) :=
    mul_le_mul f1 f2 hp0 (by nlinarith)
  have e1 : (N : ℤ) * (N ^ 2 - 1) * (2 * p - N + 1) ≤ N * m * (2 * p - N + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by linarith)) (by linarith)
  have hD : ((N : ℤ) - 3) * (p + N * m * p + N * p) ≤ N * m * (p - 1) * (N - 1) := by
    nlinarith [e1, e2]
  have h1 := mul_le_mul_of_nonneg_left hB (show (0 : ℤ) ≤ N by linarith)
  have h2 := mul_le_mul_of_nonneg_left hC (show (0 : ℤ) ≤ N - 3 by linarith)
  have h3 := mul_le_mul_of_nonneg_left hD hp0
  have h4 := mul_le_mul_of_nonneg_left hA' (show (0 : ℤ) ≤ N by linarith)
  have hE : (N : ℤ) * ((N - 3) * n) ≤ N * (N * (m * ((p - 1) * (p + 1 - K)))) := by
    nlinarith [h1, h2, h3, h4]
  exact le_of_mul_le_mul_left hE (by linarith)

end Erdos611.Sqrt

/-- For every `c < 1` there is `C > 0` such that for all large `n` some graph on `Fin n` has all
maximal cliques of size at least `c n` and clique transversal number at least `C √n`. -/
theorem Erdos611.sqrt_lower_bound : ∀ c : ℝ, 0 < c → c < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) ∧
        C * Real.sqrt (n : ℝ) ≤ (G.cliqueTransversalNumber : ℝ) := by
  intro c hc0 hc1
  obtain ⟨N, hN⟩ := exists_nat_ge (max 4 (4 / (1 - c)))
  have hN4r : (4 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
  have hNc : 4 / (1 - c) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hN4 : 4 ≤ N := by exact_mod_cast hN4r
  have hNpos : (0 : ℝ) < N := by linarith
  have h1c : 0 < 1 - c := by linarith
  have hcN : c * N ≤ N - 4 := by
    have := (div_le_iff₀ h1c).mp hNc
    linarith
  refine ⟨1 / (2 * (N : ℝ) ^ 2), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4 * N ^ 4, fun n hn => ?_⟩
  -- the prime `p` and the parameters `K`, `m`, `r`
  set s := Nat.sqrt n with hs_def
  have hs : 2 * N ^ 2 ≤ s := Nat.le_sqrt.mpr (by nlinarith)
  have hN0 : 0 < 2 * N := by omega
  set x := s / (2 * N) with hx_def
  have hxN : N ≤ x := (Nat.le_div_iff_mul_le hN0).mpr (by nlinarith)
  obtain ⟨p, hp, hxp, hp2x⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpN : N < p := lt_of_le_of_lt hxN hxp
  have hNp : N * p ≤ s := by
    have h1 : x * (2 * N) ≤ s := Nat.div_mul_le_self s (2 * N)
    nlinarith
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have hspn : s < p * (2 * N) := (Nat.div_lt_iff_lt_mul hN0).mp hxp
  set K := p / N with hK_def
  have hNK : N * K ≤ p := Nat.mul_div_le p N
  have hKp : K < p := Nat.div_lt_self hp.pos (by omega)
  have hpK : p < (K + 1) * N := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self K)
  have hNpn : N ^ 2 * p ^ 2 ≤ n := by nlinarith
  have hKpn : K * p ≤ n := by
    have h1 : K * p ≤ p * p := Nat.mul_le_mul_right p hKp.le
    have h2 : p * p ≤ N ^ 2 * p ^ 2 := by
      have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    omega
  have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
  obtain ⟨m, r, hn_eq, hr⟩ : ∃ m r : ℕ, n = K * p + m * p ^ 2 + r ∧ r < p ^ 2 :=
    ⟨(n - K * p) / p ^ 2, (n - K * p) % p ^ 2, by
      have h := Nat.div_add_mod (n - K * p) (p ^ 2)
      have h2 : p ^ 2 * ((n - K * p) / p ^ 2) = (n - K * p) / p ^ 2 * p ^ 2 := mul_comm _ _
      omega, Nat.mod_lt _ hp2pos⟩
  have hm : N ^ 2 - 1 ≤ m := by
    have h1 : N ^ 2 * p ^ 2 < (m + 2) * p ^ 2 := by nlinarith
    have h2 : N ^ 2 < m + 2 := Nat.lt_of_mul_lt_mul_right h1
    omega
  -- the graph
  set S : Finset (ZMod p) := (Finset.range K).image (fun i : ℕ => (i : ZMod p)) with hS_def
  have hS : S.card = K := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h' := (ZMod.natCast_eq_natCast_iff' i j p).mp h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  obtain ⟨E, -, hE⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; nlinarith)
  have hcard : Fintype.card (Erdos611.Reservoir.Vtx p S (Erdos611.Sqrt.Res p m E)) = n := by
    rw [Erdos611.Reservoir.card_vtx, hS]
    simp only [Erdos611.Sqrt.Res, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      Fintype.card_coe, hE]
    rw [hn_eq]; ring
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨(Erdos611.Reservoir.G p S (Erdos611.Sqrt.Res p m E)
    (Erdos611.Sqrt.resLine p m E)).comap e.symm, ?_, ?_⟩
  · intro k hk
    rw [Erdos611.Reservoir.cliqueSizes_comap] at hk
    have h := Erdos611.Reservoir.allMaximalCliquesAtLeast p S _ (Erdos611.Sqrt.resLine p m E) m
      (Erdos611.Sqrt.fiber_card p m E) k hk
    rw [hS] at h
    have hint := Erdos611.Sqrt.key_ineq hN4 hpN hNK hm hr hn_eq
    have hint' : ((N : ℝ) - 3) * n ≤ N * ((m * ((p - 1) * (p + 1 - K)) : ℕ) : ℝ) := by
      have h3 : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [← h3]; exact_mod_cast hint
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hcn : c * n ≤ ((m * ((p - 1) * (p + 1 - K)) : ℕ) : ℝ) := by
      have : (N : ℝ) * (c * n) ≤ N * ((m * ((p - 1) * (p + 1 - K)) : ℕ) : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hcN hn0]
      exact le_of_mul_le_mul_left this hNpos
    exact hcn.trans h
  · have hm1 : 1 ≤ m := by
      have h := Nat.pow_le_pow_left hN4 2
      norm_num at h
      omega
    rw [Erdos611.Reservoir.cliqueTransversalNumber_comap,
      Erdos611.Reservoir.cliqueTransversalNumber_eq p S _ (Erdos611.Sqrt.resLine p m E)
        (by rw [hS]; omega) m hm1 (Erdos611.Sqrt.fiber_card p m E), hS]
    have hsq : Real.sqrt n ≤ (s : ℝ) + 1 := by
      have h1 : (n : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
        have h := Nat.lt_succ_sqrt n
        have h' : n ≤ (s + 1) * (s + 1) := h.le
        exact_mod_cast (by nlinarith : n ≤ (s + 1) ^ 2)
      calc Real.sqrt n ≤ Real.sqrt (((s : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (s : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have h2 : (s : ℝ) + 1 ≤ 2 * N * p := by
      have : s + 1 ≤ p * (2 * N) := hspn
      have : (s : ℝ) + 1 ≤ (p : ℝ) * (2 * N) := by exact_mod_cast this
      linarith
    have h3 : (p : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * N := by exact_mod_cast hpK.le
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc Real.sqrt n ≤ (s : ℝ) + 1 := hsq
      _ ≤ 2 * N * p := h2
      _ ≤ 2 * N * (((K + 1 : ℕ) : ℝ) * N) := by
          apply mul_le_mul_of_nonneg_left h3; positivity
      _ = ((K + 1 : ℕ) : ℝ) * (2 * (N : ℝ) ^ 2) := by ring
