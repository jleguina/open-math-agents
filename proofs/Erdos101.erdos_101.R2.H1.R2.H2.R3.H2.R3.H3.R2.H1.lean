import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R2.H1: pruning low positive degrees. For X inside
-- S let avoid X be the lines of A through no point of X, and call X good when
-- |A| - d |X| <= |avoid X|; the empty set is good. Take a good X of largest size and C = avoid X,
-- so |C| >= |A| - d |X| >= |A| - d |S|. If some p in S had 0 < deg_C p < d, then p is not in X
-- (lines of C avoid X), and avoid (X + p) consists of the lines of C missing p, so it has
-- |C| - deg_C p > |C| - d >= |A| - d (|X| + 1) elements: X + p would be a larger good set.

namespace OMAStepE101Prune

open Finset EuclideanGeometry
open scoped Classical

/-- The lines of `A` through no point of `X`. -/
noncomputable def avoid (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (X : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  A.filter (fun L => ∀ q ∈ X, q ∉ L)

theorem main (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (d : ℝ) (hd : 0 ≤ d) :
    ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ C.card ∧
      ∀ p ∈ S, 0 < (C.filter (fun L => p ∈ L)).card →
        d ≤ ((C.filter (fun L => p ∈ L)).card : ℝ) := by
  have h0 : (∅ : Finset (EuclideanSpace ℝ (Fin 2))) ∈
      S.powerset.filter (fun X => (A.card : ℝ) - d * X.card ≤ (avoid A X).card) := by
    rw [mem_filter]
    refine ⟨empty_mem_powerset S, ?_⟩
    have hA : avoid A ∅ = A := by
      unfold avoid
      exact filter_true_of_mem (fun L _ q hq => absurd hq (notMem_empty q))
    rw [hA, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXG, hmax⟩ := exists_max_image
    (S.powerset.filter (fun X => (A.card : ℝ) - d * X.card ≤ (avoid A X).card)) card ⟨∅, h0⟩
  obtain ⟨hXS, hXgood⟩ := mem_filter.mp hXG
  rw [mem_powerset] at hXS
  refine ⟨avoid A X, filter_subset _ _, ?_, ?_⟩
  · have hXS' : (X.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hXS
    have := mul_le_mul_of_nonneg_left hXS' hd
    linarith
  · intro p hp hpos
    by_contra hlt
    push_neg at hlt
    have hpX : p ∉ X := by
      intro hpX
      have hzero : (avoid A X).filter (fun L => p ∈ L) = ∅ := by
        rw [filter_eq_empty_iff]
        intro L hL hpL
        exact (mem_filter.mp hL).2 p hpX hpL
      rw [hzero, card_empty] at hpos
      exact lt_irrefl 0 hpos
    have hins : avoid A (insert p X) = (avoid A X).filter (fun L => ¬ p ∈ L) := by
      unfold avoid
      ext L
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    have hsplit := card_filter_add_card_filter_not (s := avoid A X) (fun L => p ∈ L)
    have hsplitR : (((avoid A X).filter (fun L => p ∈ L)).card : ℝ) +
        ((avoid A X).filter (fun L => ¬ p ∈ L)).card = (avoid A X).card := by
      exact_mod_cast hsplit
    have hgood' : insert p X ∈
        S.powerset.filter (fun X => (A.card : ℝ) - d * X.card ≤ (avoid A X).card) := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hp hXS, ?_⟩
      rw [hins, card_insert_of_notMem hpX]
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hpX] at hle
    omega

end OMAStepE101Prune

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2.H1 := by
  intro S A d hd
  exact OMAStepE101Prune.main S A d hd
