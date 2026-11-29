import OMAReductions.R_Erdos101_erdos_101_R14_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R14.H2.R2.H1: a 2-coloring of S splits at least 3 / 8 of the four-point
-- lines 2 + 2, and peeling then leaves at least 3 eta |S| ^ 2 / 16 of them with every remaining point
-- on at least 3 eta |S| / 16 of them. For a line with S n L = T, the subsets A of S with |A n T| = 2
-- are those whose trace on T is one of the C(4, 2) = 6 two-element subsets, 6 * 2 ^ (|S| - 4) of the
-- 2 ^ |S| subsets, so averaging gives A splitting at least 3 / 8 of the lines. Then with
-- theta = 3 eta |S| / 16, among the sets X of points whose removal (with all lines through them)
-- keeps at least |B1| - theta |X| split lines, take one of largest size: at least
-- 3 eta |S| ^ 2 / 8 - theta |S| lines remain, a point of S \ X on fewer than theta of them would let X
-- grow, and SL = A \ X, SR = (S \ A) \ X meet every remaining line in two points each.

namespace OMAStepE101HalfSplit

open Finset EuclideanGeometry
open scoped Classical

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

/-- At least 3 / 8 of the subsets of `S` meet a four-element `T ⊆ S` in two points. -/
theorem count_half (S T : Finset α) (hTS : T ⊆ S) (hT4 : T.card = 4) :
    3 * 2 ^ S.card ≤ 8 * (S.powerset.filter (fun A => (A ∩ T).card = 2)).card := by
  have hsub : (T.powersetCard 2).biUnion (fun U => S.powerset.filter (fun A => A ∩ T = U)) ⊆
      S.powerset.filter (fun A => (A ∩ T).card = 2) := by
    intro A hA
    obtain ⟨U, hU, hAU⟩ := mem_biUnion.mp hA
    obtain ⟨hAS, hAT⟩ := mem_filter.mp hAU
    refine mem_filter.mpr ⟨hAS, ?_⟩
    rw [hAT]
    exact (mem_powersetCard.mp hU).2
  have hdisj : ((T.powersetCard 2 : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint
      (fun U => S.powerset.filter (fun A => A ∩ T = U)) := by
    intro U _ U' _ hUU'
    show Disjoint _ _
    refine disjoint_left.mpr ?_
    intro A h1 h2
    exact hUU' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hcard : ((T.powersetCard 2).biUnion
      (fun U => S.powerset.filter (fun A => A ∩ T = U))).card = 6 * 2 ^ (S.card - 4) := by
    rw [card_biUnion hdisj, sum_congr rfl (fun U hU => card_trace S T U hTS
      (mem_powersetCard.mp hU).1), sum_const, card_powersetCard, hT4, smul_eq_mul]
    rfl
  have hle := card_le_card hsub
  rw [hcard] at hle
  have hn : 4 ≤ S.card := hT4 ▸ card_le_card hTS
  have h16 : 2 ^ S.card = 16 * 2 ^ (S.card - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  rw [h16]
  omega

theorem half_split {ι : Type*} (S : Finset α) (J : Finset ι) (T : ι → Finset α)
    (hT : ∀ L ∈ J, T L ⊆ S ∧ (T L).card = 4) :
    ∃ A ⊆ S, 3 * J.card ≤ 8 * (J.filter (fun L => (A ∩ T L).card = 2)).card := by
  have hsum : ∑ A ∈ S.powerset, 3 * J.card ≤
      ∑ A ∈ S.powerset, 8 * (J.filter (fun L => (A ∩ T L).card = 2)).card := by
    rw [sum_const, card_powerset, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc 2 ^ S.card * (3 * J.card) = ∑ L ∈ J, 3 * 2 ^ S.card := by
          rw [sum_const, smul_eq_mul]
          ring
      _ ≤ ∑ L ∈ J, 8 * ∑ A ∈ S.powerset, if (A ∩ T L).card = 2 then 1 else 0 := by
          apply sum_le_sum
          intro L hL
          rw [← card_filter]
          exact count_half S (T L) (hT L hL).1 (hT L hL).2
  obtain ⟨A, hA, hle⟩ := exists_le_of_sum_le ⟨∅, empty_mem_powerset S⟩ hsum
  exact ⟨A, mem_powerset.mp hA, hle⟩

/-- Peeling points, where removing a point also removes every element related to it. -/
theorem peelR {T V : Type*} [DecidableEq V] (R : T → V → Prop) (θ : ℝ) (hθ : 0 ≤ θ) (E : Finset T)
    (Y : Finset V) :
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

theorem main (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ) (hη : 0 < η)
    (hB4 : ∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4)
    (hB : η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ)) :
    ∃ (SL SR : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      SL ⊆ S ∧ SR ⊆ S ∧ Disjoint SL SR ∧ B' ⊆ B ∧
      (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) ∧
      (∀ p ∈ SL ∪ SR,
        (3 * η / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) := by
  obtain ⟨A, hAS, hA⟩ := half_split S B (fun L => S.filter (fun p => p ∈ L))
    (fun L hL => ⟨filter_subset _ _, hB4 L hL⟩)
  have hθ : 0 ≤ 3 * η / 16 * (S.card : ℝ) := by positivity
  obtain ⟨X, hXS, hcard, hdeg⟩ := peelR (fun (L : AffineSubspace ℝ ℝ²) (v : ℝ²) => v ∈ L)
    (3 * η / 16 * S.card) hθ
    (B.filter (fun L => (A ∩ S.filter (fun p => p ∈ L)).card = 2)) S
  refine ⟨A \ X, (S \ A) \ X, (B.filter (fun L => (A ∩ S.filter (fun p => p ∈ L)).card = 2)).filter
    (fun L => ∀ v ∈ X, ¬ v ∈ L), sdiff_subset.trans hAS, sdiff_subset.trans sdiff_subset, ?_,
    (filter_subset _ _).trans (filter_subset _ _), ?_, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    intro x h1 h2
    exact (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_sdiff.mp h1).1
  · have hAR : (3 : ℝ) * B.card ≤
        8 * (B.filter (fun L => (A ∩ S.filter (fun p => p ∈ L)).card = 2)).card := by
      exact_mod_cast hA
    nlinarith
  · intro L hL
    obtain ⟨hL1, hLX⟩ := mem_filter.mp hL
    obtain ⟨hLB, hL2⟩ := mem_filter.mp hL1
    have hT4 := hB4 L hLB
    have hL : (A \ X).filter (fun p => p ∈ L) = A ∩ S.filter (fun p => p ∈ L) := by
      ext x
      simp only [mem_filter, mem_sdiff, mem_inter]
      constructor
      · rintro ⟨⟨hxA, _⟩, hxL⟩
        exact ⟨hxA, hAS hxA, hxL⟩
      · rintro ⟨hxA, _, hxL⟩
        exact ⟨⟨hxA, fun hxX => hLX x hxX hxL⟩, hxL⟩
    have hR : ((S \ A) \ X).filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) \ A := by
      ext x
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨⟨hxS, hxA⟩, _⟩, hxL⟩
        exact ⟨⟨hxS, hxL⟩, hxA⟩
      · rintro ⟨⟨hxS, hxL⟩, hxA⟩
        exact ⟨⟨⟨hxS, hxA⟩, fun hxX => hLX x hxX hxL⟩, hxL⟩
    refine ⟨by rw [hL]; exact hL2, ?_⟩
    rw [hR]
    have hsd := card_sdiff_add_card_inter (S.filter (fun p => p ∈ L)) A
    rw [inter_comm] at hsd
    omega
  · intro p hp
    have hpSX : p ∈ S \ X := by
      rcases mem_union.mp hp with h | h
      · exact mem_sdiff.mpr ⟨hAS (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
    exact hdeg p hpSX

end OMAStepE101HalfSplit

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R2.H1 := by
  intro S B η hη hB4 hB
  exact OMAStepE101HalfSplit.main S B η hη hB4 hB
