import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R12.H2.R1.H3.R1.H2.R1.H3: if more than t |L| sets B p, p in W, lie in L,
-- then some nonempty V of them lies in a U inside L on which every element meets at least t of the
-- sets of V. Among the sets X of points of L whose removal, together with every set B p meeting
-- them, keeps at least |W| - t |X| members, take one of largest size and put U = L \ X. At least
-- |W| - t |L| > 0 members remain, each lies in U, and a point of U in fewer than t of them could be
-- added to X.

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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H3 := by
  intro α β _ L W B t ht hW hB
  obtain ⟨X, hXL, hcard, hdeg⟩ :=
    OMAStepE101PeelSets.peelR (fun (p : β) (a : α) => a ∈ B p) t ht W L
  refine ⟨L \ X, W.filter (fun p => ∀ a ∈ X, ¬ a ∈ B p), Finset.sdiff_subset,
    Finset.filter_subset _ _, ?_, ?_, fun a ha => hdeg a ha⟩
  · rw [← Finset.card_pos]
    have : (0 : ℝ) < ((W.filter (fun p => ∀ a ∈ X, ¬ a ∈ B p)).card : ℝ) := by linarith
    exact_mod_cast this
  · intro p hp a ha
    obtain ⟨hpW, hpX⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hB p hpW ha, fun h => hpX a h ha⟩
