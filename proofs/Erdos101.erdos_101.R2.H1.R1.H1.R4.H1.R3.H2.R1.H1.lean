import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R4.H1.R3.H2.R1.H1: for an incidence relation I between D and
-- W and t >= 0 there are V inside W and E inside D with |E| >= |D| - t |W|, every point of W
-- incident to a member of E lying in V, and every point of V incident to at least t members of E.
-- Among the sets X of points of W whose removal, together with every member incident to one of
-- them, keeps at least |D| - t |X| members, take one of largest size and put V = W \ X. At least
-- |D| - t |W| members remain, a point of W incident to one of them is not in X, and a point of V
-- incident to fewer than t of them could be added to X.

namespace OMAStepE101PeelSets

open Finset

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

end OMAStepE101PeelSets

open EuclideanGeometry

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1.H1 := by
  intro W D I t ht
  obtain ⟨X, hXW, hcard, hdeg⟩ :=
    OMAStepE101PeelSets.peelR (fun (u : ℝ²) (p : ℝ²) => I u p) t ht D W
  refine ⟨W \ X, Finset.sdiff_subset, D.filter (fun u => ∀ p ∈ X, ¬ I u p),
    Finset.filter_subset _ _, hcard, ?_, fun p hp => hdeg p hp⟩
  intro u hu p hp hI
  obtain ⟨_, huX⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_sdiff.mpr ⟨hp, fun h => huX p h hI⟩
