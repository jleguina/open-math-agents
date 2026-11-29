import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R11.H2.R1.H3.R1.H2.R1.H1: a 4-coloring c and a nonempty W inside V with a
-- family D of members of E inside W, each injectively colored, every point of W in at least
-- delta n / 16 of them. First a 4-coloring makes at least 3 / 32 of E rainbow: a pair (A, B) of
-- subsets of V colors x by (x in A, x in B); for a member e = {e 0, ..., e 3} and a permutation s of
-- Fin 4, the pairs coloring e k with s k are those with prescribed traces on e, 4 ^ (|V| - 4) of
-- them, disjoint for different s, so averaging gives a coloring with at least 24 / 256 of E rainbow.
-- Then peel with theta = delta n / 16: among the sets X of points whose removal, with every member
-- through them, keeps at least |E1| - theta |X| rainbow members, take one of largest size and put
-- W = V \ X; at least 3 delta n ^ 2 / 32 - delta n ^ 2 / 16 > 0 members remain, and a point of W in
-- fewer than theta of them could be added to X.

namespace OMAStepE101Rainbow

open Finset EuclideanGeometry

variable {α : Type*} [DecidableEq α]

/-- Subsets of `s` with a prescribed trace on `B ⊆ s`. -/
theorem card_trace (s B U : Finset α) (hB : B ⊆ s) (hU : U ⊆ B) :
    (s.powerset.filter (fun V => V ∩ B = U)).card = 2 ^ (s.card - B.card) := by
  have h : (s.powerset.filter (fun V => V ∩ B = U)).card = (s \ B).powerset.card := by
    refine Finset.card_nbij' (fun V => V \ B) (fun W => W ∪ U) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      exact Finset.sdiff_subset_sdiff hV.1 le_rfl
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
      refine ⟨Finset.union_subset (hW.trans Finset.sdiff_subset) (hU.trans hB), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact absurd hxB (Finset.mem_sdiff.mp (hW hx)).2
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hU hx⟩
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      show V \ B ∪ U = V
      rw [← hV.2, Finset.sdiff_union_inter]
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      show (W ∪ U) \ B = W
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact hx
        · exact absurd (hU hx) hxB
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hW hx)).2⟩
  rw [h, Finset.card_powerset, Finset.card_sdiff_of_subset hB]

/-- The color of `x` given by the pair `(A, B)`. -/
def color (A B : Finset α) (x : α) : Fin 4 :=
  if x ∈ A then (if x ∈ B then 3 else 2) else (if x ∈ B then 1 else 0)

theorem color_eq_iff (A B : Finset α) (x : α) (i : Fin 4) :
    color A B x = i ↔ ((x ∈ A ↔ (i = 2 ∨ i = 3)) ∧ (x ∈ B ↔ (i = 1 ∨ i = 3))) := by
  unfold color
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> fin_cases i <;> simp [hA, hB]

theorem mem_W_iff (W : Fin 4 → Finset α) (hW : Pairwise (fun i j => Disjoint (W i) (W j)))
    {x : α} {i : Fin 4} (hx : x ∈ W i) (j : Fin 4) : x ∈ W j ↔ i = j := by
  constructor
  · intro hj
    by_contra hne
    exact disjoint_left.mp (hW hne) hx hj
  · rintro rfl
    exact hx

theorem mem_X_iff (W : Fin 4 → Finset α) (x : α) :
    x ∈ W 0 ∪ W 1 ∪ W 2 ∪ W 3 ↔ ∃ i, x ∈ W i := by
  simp only [mem_union]
  constructor
  · rintro (((h | h) | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · rintro ⟨i, h⟩
    fin_cases i <;> simp_all

theorem good_iff (G A B : Finset α) (W : Fin 4 → Finset α)
    (hW : Pairwise (fun i j => Disjoint (W i) (W j))) (hWG : ∀ i, W i ⊆ G) :
    (∀ i, W i ⊆ G.filter (fun x => color A B x = i)) ↔
      (A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) = W 2 ∪ W 3 ∧ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) = W 1 ∪ W 3) := by
  constructor
  · intro h
    have hc : ∀ i, ∀ x ∈ W i, color A B x = i := fun i x hx => (mem_filter.mp (h i hx)).2
    constructor
    · ext x
      rw [mem_inter, mem_X_iff, mem_union]
      constructor
      · rintro ⟨hxA, j, hxj⟩
        rcases ((color_eq_iff A B x j).mp (hc j x hxj)).1.mp hxA with rfl | rfl
        · exact Or.inl hxj
        · exact Or.inr hxj
      · rintro (hx2 | hx3)
        · exact ⟨((color_eq_iff A B x 2).mp (hc 2 x hx2)).1.mpr (Or.inl rfl), 2, hx2⟩
        · exact ⟨((color_eq_iff A B x 3).mp (hc 3 x hx3)).1.mpr (Or.inr rfl), 3, hx3⟩
    · ext x
      rw [mem_inter, mem_X_iff, mem_union]
      constructor
      · rintro ⟨hxB, j, hxj⟩
        rcases ((color_eq_iff A B x j).mp (hc j x hxj)).2.mp hxB with rfl | rfl
        · exact Or.inl hxj
        · exact Or.inr hxj
      · rintro (hx1 | hx3)
        · exact ⟨((color_eq_iff A B x 1).mp (hc 1 x hx1)).2.mpr (Or.inl rfl), 1, hx1⟩
        · exact ⟨((color_eq_iff A B x 3).mp (hc 3 x hx3)).2.mpr (Or.inr rfl), 3, hx3⟩
  · rintro ⟨hA, hB⟩ i x hx
    have hxX : x ∈ W 0 ∪ W 1 ∪ W 2 ∪ W 3 := (mem_X_iff W x).mpr ⟨i, hx⟩
    refine mem_filter.mpr ⟨hWG i hx, (color_eq_iff A B x i).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · intro hxA
      have hmem : x ∈ W 2 ∪ W 3 := by
        rw [← hA]
        exact mem_inter.mpr ⟨hxA, hxX⟩
      rcases mem_union.mp hmem with h2 | h3
      · exact Or.inl ((mem_W_iff W hW hx 2).mp h2)
      · exact Or.inr ((mem_W_iff W hW hx 3).mp h3)
    · rintro (rfl | rfl)
      · have hmem : x ∈ A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hA]
          exact mem_union_left _ hx
        exact (mem_inter.mp hmem).1
      · have hmem : x ∈ A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hA]
          exact mem_union_right _ hx
        exact (mem_inter.mp hmem).1
    · intro hxB
      have hmem : x ∈ W 1 ∪ W 3 := by
        rw [← hB]
        exact mem_inter.mpr ⟨hxB, hxX⟩
      rcases mem_union.mp hmem with h1 | h3
      · exact Or.inl ((mem_W_iff W hW hx 1).mp h1)
      · exact Or.inr ((mem_W_iff W hW hx 3).mp h3)
    · rintro (rfl | rfl)
      · have hmem : x ∈ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hB]
          exact mem_union_left _ hx
        exact (mem_inter.mp hmem).1
      · have hmem : x ∈ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hB]
          exact mem_union_right _ hx
        exact (mem_inter.mp hmem).1

/-- The singleton classes given by an enumeration `e` of four points and a permutation `σ`. -/
def Wp (e : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : Finset α := {e (σ.symm i)}

/-- Each point of `T` gets its own color. -/
abbrev Rainbow (c : α → Fin 4) (T : Finset α) : Prop :=
  ∀ i, (T.filter (fun x => c x = i)).card = 1

theorem count_perm (S : Finset α) (e : Fin 4 → α) (he : Function.Injective e)
    (heS : ∀ k, e k ∈ S) (σ : Equiv.Perm (Fin 4)) :
    ((S.powerset ×ˢ S.powerset).filter (fun AB =>
      ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i))).card =
        2 ^ (S.card - 4) * 2 ^ (S.card - 4) := by
  have hW : Pairwise (fun i j => Disjoint (Wp e σ i) (Wp e σ j)) := by
    intro i j hij
    unfold Wp
    rw [disjoint_singleton]
    intro h
    exact hij (σ.symm.injective (he h))
  have hWG : ∀ i, Wp e σ i ⊆ S := fun i => singleton_subset_iff.mpr (heS _)
  have hX : Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3 = univ.image e := by
    ext x
    rw [mem_X_iff (Wp e σ), mem_image]
    constructor
    · rintro ⟨i, hi⟩
      unfold Wp at hi
      exact ⟨σ.symm i, mem_univ _, (mem_singleton.mp hi).symm⟩
    · rintro ⟨k, _, rfl⟩
      refine ⟨σ k, ?_⟩
      unfold Wp
      rw [Equiv.symm_apply_apply]
      exact mem_singleton_self _
  have hXS : Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3 ⊆ S :=
    union_subset (union_subset (union_subset (hWG 0) (hWG 1)) (hWG 2)) (hWG 3)
  have hX4 : (Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3).card = 4 := by
    rw [hX, card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have hPA : Wp e σ 2 ∪ Wp e σ 3 ⊆ Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3 := by
    intro x hx
    rw [mem_X_iff (Wp e σ)]
    rcases mem_union.mp hx with h | h
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have hPB : Wp e σ 1 ∪ Wp e σ 3 ⊆ Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3 := by
    intro x hx
    rw [mem_X_iff (Wp e σ)]
    rcases mem_union.mp hx with h | h
    · exact ⟨1, h⟩
    · exact ⟨3, h⟩
  have hfilt : (S.powerset ×ˢ S.powerset).filter (fun AB =>
      ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i)) =
      (S.powerset.filter (fun A => A ∩ (Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3) =
        Wp e σ 2 ∪ Wp e σ 3)) ×ˢ
      (S.powerset.filter (fun B => B ∩ (Wp e σ 0 ∪ Wp e σ 1 ∪ Wp e σ 2 ∪ Wp e σ 3) =
        Wp e σ 1 ∪ Wp e σ 3)) := by
    ext ⟨A, B⟩
    simp only [mem_filter, mem_product]
    rw [good_iff S A B (Wp e σ) hW hWG]
    tauto
  rw [hfilt, card_product, card_trace S _ _ hXS hPA, card_trace S _ _ hXS hPB, hX4]

theorem count_rainbow (S T : Finset α) (hTS : T ⊆ S) (hT4 : T.card = 4) :
    3 * (2 ^ S.card * 2 ^ S.card) ≤ 32 * ((S.powerset ×ˢ S.powerset).filter (fun AB =>
      Rainbow (color AB.1 AB.2) T)).card := by
  have hcT : Fintype.card T = 4 := by rw [Fintype.card_coe, hT4]
  obtain ⟨e, he, heT, hsurj⟩ : ∃ e : Fin 4 → α, Function.Injective e ∧ (∀ k, e k ∈ T) ∧
      ∀ x ∈ T, ∃ k, e k = x := by
    refine ⟨fun k => ((Fintype.equivFinOfCardEq hcT).symm k : α), ?_, ?_, ?_⟩
    · intro k l h
      exact (Fintype.equivFinOfCardEq hcT).symm.injective (Subtype.ext h)
    · intro k
      exact ((Fintype.equivFinOfCardEq hcT).symm k).2
    · intro x hx
      refine ⟨Fintype.equivFinOfCardEq hcT ⟨x, hx⟩, ?_⟩
      simp
  have heS : ∀ k, e k ∈ S := fun k => hTS (heT k)
  have hn : 4 ≤ S.card := hT4 ▸ card_le_card hTS
  have hsub : (univ : Finset (Equiv.Perm (Fin 4))).biUnion (fun σ =>
      (S.powerset ×ˢ S.powerset).filter (fun AB =>
        ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i))) ⊆
      (S.powerset ×ˢ S.powerset).filter (fun AB => Rainbow (color AB.1 AB.2) T) := by
    intro AB hAB
    obtain ⟨σ, _, hσ⟩ := mem_biUnion.mp hAB
    obtain ⟨hAB1, hgood⟩ := mem_filter.mp hσ
    have hc : ∀ k, color AB.1 AB.2 (e k) = σ k := by
      intro k
      have hmem : e k ∈ Wp e σ (σ k) := by
        unfold Wp
        rw [Equiv.symm_apply_apply]
        exact mem_singleton_self _
      exact (mem_filter.mp (hgood (σ k) hmem)).2
    refine mem_filter.mpr ⟨hAB1, fun i => card_eq_one.mpr ⟨e (σ.symm i), ?_⟩⟩
    ext x
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hxT, hxc⟩
      obtain ⟨k, rfl⟩ := hsurj x hxT
      rw [hc k] at hxc
      rw [← hxc, Equiv.symm_apply_apply]
    · rintro rfl
      exact ⟨heT _, by rw [hc, Equiv.apply_symm_apply]⟩
  have hdisj : ((univ : Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))).PairwiseDisjoint
      (fun σ => (S.powerset ×ˢ S.powerset).filter (fun AB =>
        ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i))) := by
    intro σ _ τ _ hστ
    show Disjoint _ _
    refine disjoint_left.mpr ?_
    intro AB h1 h2
    obtain ⟨_, hg1⟩ := mem_filter.mp h1
    obtain ⟨_, hg2⟩ := mem_filter.mp h2
    apply hστ
    ext k
    have hm1 : e k ∈ Wp e σ (σ k) := by
      unfold Wp
      rw [Equiv.symm_apply_apply]
      exact mem_singleton_self _
    have hm2 : e k ∈ Wp e τ (τ k) := by
      unfold Wp
      rw [Equiv.symm_apply_apply]
      exact mem_singleton_self _
    have e1 := (mem_filter.mp (hg1 (σ k) hm1)).2
    have e2 := (mem_filter.mp (hg2 (τ k) hm2)).2
    rw [← e1, ← e2]
  have hcard : ((univ : Finset (Equiv.Perm (Fin 4))).biUnion (fun σ =>
      (S.powerset ×ˢ S.powerset).filter (fun AB =>
        ∀ i, Wp e σ i ⊆ S.filter (fun x => color AB.1 AB.2 x = i)))).card =
      24 * (2 ^ (S.card - 4) * 2 ^ (S.card - 4)) := by
    rw [card_biUnion hdisj, sum_congr rfl (fun σ _ => count_perm S e he heS σ), sum_const,
      card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    rfl
  have hle := card_le_card hsub
  rw [hcard] at hle
  have h16 : 2 ^ S.card = 16 * 2 ^ (S.card - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  rw [h16]
  nlinarith

theorem rainbow {ι : Type*} (S : Finset α) (J : Finset ι) (T : ι → Finset α)
    (hT : ∀ L ∈ J, T L ⊆ S ∧ (T L).card = 4) :
    ∃ c : α → Fin 4, 3 * J.card ≤ 32 * (J.filter (fun L => Rainbow c (T L))).card := by
  have hsum : ∑ AB ∈ S.powerset ×ˢ S.powerset, 3 * J.card ≤
      ∑ AB ∈ S.powerset ×ˢ S.powerset,
        32 * (J.filter (fun L => Rainbow (color AB.1 AB.2) (T L))).card := by
    rw [sum_const, card_product, card_powerset, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc 2 ^ S.card * 2 ^ S.card * (3 * J.card) = ∑ L ∈ J, 3 * (2 ^ S.card * 2 ^ S.card) := by
          rw [sum_const, smul_eq_mul]
          ring
      _ ≤ ∑ L ∈ J, 32 * ∑ AB ∈ S.powerset ×ˢ S.powerset,
            if Rainbow (color AB.1 AB.2) (T L) then 1 else 0 := by
          apply sum_le_sum
          intro L hL
          rw [← card_filter]
          exact count_rainbow S (T L) (hT L hL).1 (hT L hL).2
  obtain ⟨AB, _, hle⟩ := exists_le_of_sum_le
    ⟨(∅, ∅), mem_product.mpr ⟨empty_mem_powerset S, empty_mem_powerset S⟩⟩ hsum
  exact ⟨color AB.1 AB.2, hle⟩

theorem rainbow_injOn (c : α → Fin 4) (F : Finset α) (h : Rainbow c F) :
    Set.InjOn c (F : Set α) := by
  intro x hx y hy hxy
  have h1 := h (c x)
  exact Finset.card_le_one.mp h1.le x (mem_filter.mpr ⟨hx, rfl⟩) y
    (mem_filter.mpr ⟨hy, hxy.symm⟩)

/-- Peeling points, where removing a point also removes every element related to it. -/
theorem peelR {T V : Type*} [DecidableEq V] (R : T → V → Prop) [∀ t v, Decidable (R t v)]
    (θ : ℝ) (hθ : 0 ≤ θ) (E : Finset T) (Y : Finset V) :
    ∃ X ⊆ Y, (E.card : ℝ) - θ * Y.card ≤ (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card ∧
      ∀ v ∈ Y \ X,
        θ ≤ (((E.filter (fun t => ∀ v ∈ X, ¬ R t v)).filter (fun t => R t v)).card : ℝ) := by
  have h0 : (∅ : Finset V) ∈ Y.powerset.filter (fun X => (E.card : ℝ) - θ * X.card ≤
      (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card) := by
    refine mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩
    have hk : E.filter (fun t => ∀ v ∈ (∅ : Finset V), ¬ R t v) = E :=
      filter_true_of_mem (fun t _ v hv => absurd hv (notMem_empty v))
    rw [hk, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXm, hmax⟩ := exists_max_image (Y.powerset.filter (fun X =>
      (E.card : ℝ) - θ * X.card ≤ (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card)) card ⟨∅, h0⟩
  obtain ⟨hXY, hXg⟩ := mem_filter.mp hXm
  rw [mem_powerset] at hXY
  refine ⟨X, hXY, ?_, ?_⟩
  · have hXc : (X.card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hXY
    have := mul_le_mul_of_nonneg_left hXc hθ
    linarith
  · intro v hv
    by_contra hlt
    push_neg at hlt
    obtain ⟨hvY, hvX⟩ := mem_sdiff.mp hv
    have hins : E.filter (fun t => ∀ w ∈ insert v X, ¬ R t w) =
        (E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => ¬ R t v) := by
      ext t
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    have hsplit := card_filter_add_card_filter_not
      (s := E.filter (fun t => ∀ w ∈ X, ¬ R t w)) (p := fun t => R t v)
    have hsplitR : (((E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => R t v)).card : ℝ) +
        ((E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => ¬ R t v)).card =
        (E.filter (fun t => ∀ w ∈ X, ¬ R t w)).card := by exact_mod_cast hsplit
    have hgood' : insert v X ∈ Y.powerset.filter (fun X => (E.card : ℝ) - θ * X.card ≤
        (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card) := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvY hXY), ?_⟩
      rw [hins, card_insert_of_notMem hvX]
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hvX] at hle
    omega

theorem main (V : Finset α) (E : Finset (Finset α)) (n : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : 0 < δ)
    (hVn : V.card ≤ n) (hE4 : ∀ F ∈ E, F ⊆ V ∧ F.card = 4) (hE : δ * (n : ℝ) ^ 2 ≤ E.card) :
    ∃ (c : α → Fin 4) (W : Finset α) (D : Finset (Finset α)),
      W.Nonempty ∧ W ⊆ V ∧ D ⊆ E ∧
      (∀ F ∈ D, F ⊆ W ∧ Set.InjOn c (F : Set α)) ∧
      ∀ x ∈ W, δ * n / 16 ≤ ((D.filter (fun F => x ∈ F)).card : ℝ) := by
  obtain ⟨c, hc⟩ := rainbow V E (fun F => F) hE4
  have hθ : 0 ≤ δ * n / 16 := by positivity
  obtain ⟨X, hXV, hcard, hdeg⟩ := peelR (fun (F : Finset α) (x : α) => x ∈ F) (δ * n / 16) hθ
    (E.filter (fun F => Rainbow c F)) V
  have hcR : (3 : ℝ) * E.card ≤ 32 * (E.filter (fun F => Rainbow c F)).card := by
    exact_mod_cast hc
  have hVn' : (V.card : ℝ) ≤ n := by exact_mod_cast hVn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : (0 : ℝ) <
      (((E.filter (fun F => Rainbow c F)).filter (fun F => ∀ x ∈ X, ¬ x ∈ F)).card : ℝ) := by
    have h1 : δ * n / 16 * V.card ≤ δ * n / 16 * n := mul_le_mul_of_nonneg_left hVn' hθ
    have h2 : δ * n / 16 * n = δ * (n : ℝ) ^ 2 / 16 := by ring
    have hpos : 0 < δ * (n : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨F0, hF0⟩ := card_pos.mp (by exact_mod_cast hD)
  obtain ⟨hF0E, hF0X⟩ := mem_filter.mp hF0
  have hsub : ∀ F ∈ (E.filter (fun F => Rainbow c F)).filter (fun F => ∀ x ∈ X, ¬ x ∈ F),
      F ⊆ V \ X := by
    intro F hF x hx
    obtain ⟨hFE, hFX⟩ := mem_filter.mp hF
    exact mem_sdiff.mpr ⟨(hE4 F (mem_filter.mp hFE).1).1 hx, fun h => hFX x h hx⟩
  refine ⟨c, V \ X, (E.filter (fun F => Rainbow c F)).filter (fun F => ∀ x ∈ X, ¬ x ∈ F), ?_,
    sdiff_subset, (filter_subset _ _).trans (filter_subset _ _), ?_, fun x hx => hdeg x hx⟩
  · have h4 := (hE4 F0 (mem_filter.mp hF0E).1).2
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < F0.card)
    exact ⟨x, hsub F0 hF0 hx⟩
  · intro F hF
    exact ⟨hsub F hF, rainbow_injOn c F (mem_filter.mp (mem_filter.mp hF).1).2⟩

end OMAStepE101Rainbow

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1.H1 := by
  intro α _ V E n δ hn hδ hVn hE4 hE
  exact OMAStepE101Rainbow.main V E n δ hn hδ hVn hE4 hE
