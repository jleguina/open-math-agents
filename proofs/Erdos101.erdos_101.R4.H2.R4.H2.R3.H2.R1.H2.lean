import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R4.H2.R4.H2.R3.H2.R1.H2: a subset P of X with |X| <= 10 |P| on which the
-- first coordinate, the second coordinate and the slope w 1 / w 0 are all injective. Take such a P
-- of largest size. If w in X is not in P, then P u {w} is not injective for one of the three maps,
-- and since P is, some p in P shares that value with w. So X is covered by the sets N(p) of points
-- of X sharing a coordinate or the slope with p, for p in P. Each N(p) has at most 3 + 3 + 4 = 10
-- points by the hypotheses (equal slopes w 1 / w 0 = p 1 / p 0 mean w 1 p 0 = w 0 p 1, as the first
-- coordinates are nonzero), so |X| <= 10 |P|.

namespace OMAStepE101Indep

open Finset EuclideanGeometry
open scoped Classical

/-- The two coordinates and the slope are injective on `P`. -/
def Indep (P : Finset ℝ²) : Prop :=
  Set.InjOn (fun w : ℝ² => w 0) P ∧ Set.InjOn (fun w : ℝ² => w 1) P ∧
    Set.InjOn (fun w : ℝ² => w 1 / w 0) P

theorem conflict (P : Finset ℝ²) (hP : Indep P) (w : ℝ²) (hw : w ∉ P)
    (hP' : ¬ Indep (insert w P)) :
    ∃ p ∈ P, p 0 = w 0 ∨ p 1 = w 1 ∨ p 1 / p 0 = w 1 / w 0 := by
  have hw' : w ∉ (P : Set ℝ²) := fun h => hw (mem_coe.mp h)
  unfold Indep at hP hP'
  rw [coe_insert, Set.injOn_insert hw', Set.injOn_insert hw', Set.injOn_insert hw'] at hP'
  by_contra hcon
  push_neg at hcon
  apply hP'
  refine ⟨⟨hP.1, ?_⟩, ⟨hP.2.1, ?_⟩, ⟨hP.2.2, ?_⟩⟩
  · rintro ⟨p, hp, hpw⟩
    exact (hcon p hp).1 hpw
  · rintro ⟨p, hp, hpw⟩
    exact (hcon p hp).2.1 hpw
  · rintro ⟨p, hp, hpw⟩
    exact (hcon p hp).2.2 hpw

theorem main (T X : Finset ℝ²) (hXT : X ⊆ T)
    (hX : ∀ w ∈ X, w 0 ≠ 0 ∧ (T.filter (fun q => q 0 = w 0)).card ≤ 3 ∧
      (T.filter (fun q => q 1 = w 1)).card ≤ 3 ∧
      (T.filter (fun q => q 1 * w 0 = q 0 * w 1)).card ≤ 4) :
    ∃ P ⊆ X, X.card ≤ 10 * P.card ∧ Indep P := by
  have h0 : (∅ : Finset ℝ²) ∈ X.powerset.filter Indep := by
    refine mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩
    unfold Indep
    simp
  obtain ⟨P, hPm, hmax⟩ := exists_max_image (X.powerset.filter Indep) card ⟨∅, h0⟩
  obtain ⟨hPX, hPind⟩ := mem_filter.mp hPm
  rw [mem_powerset] at hPX
  refine ⟨P, hPX, ?_, hPind⟩
  have hcover : X ⊆ P.biUnion (fun p =>
      X.filter (fun w => w 0 = p 0 ∨ w 1 = p 1 ∨ w 1 / w 0 = p 1 / p 0)) := by
    intro w hw
    rw [mem_biUnion]
    by_cases hwP : w ∈ P
    · exact ⟨w, hwP, mem_filter.mpr ⟨hw, Or.inl rfl⟩⟩
    · have hnot : ¬ Indep (insert w P) := by
        intro hind
        have := hmax (insert w P)
          (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hPX), hind⟩)
        rw [card_insert_of_notMem hwP] at this
        omega
      obtain ⟨p, hp, hpw⟩ := conflict P hPind w hwP hnot
      refine ⟨p, hp, mem_filter.mpr ⟨hw, ?_⟩⟩
      rcases hpw with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
  have hN : ∀ p ∈ P,
      (X.filter (fun w => w 0 = p 0 ∨ w 1 = p 1 ∨ w 1 / w 0 = p 1 / p 0)).card ≤ 10 := by
    intro p hp
    obtain ⟨hp0, h1, h2, h3⟩ := hX p (hPX hp)
    have e1 : (X.filter (fun w => w 0 = p 0)).card ≤ 3 :=
      (card_le_card (fun w hw => mem_filter.mpr
        ⟨hXT (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩)).trans h1
    have e2 : (X.filter (fun w => w 1 = p 1)).card ≤ 3 :=
      (card_le_card (fun w hw => mem_filter.mpr
        ⟨hXT (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩)).trans h2
    have e3 : (X.filter (fun w => w 1 / w 0 = p 1 / p 0)).card ≤ 4 := by
      refine (card_le_card ?_).trans h3
      intro w hw
      obtain ⟨hwX, hwe⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hXT hwX, ?_⟩
      have hw0 := (hX w hwX).1
      rw [div_eq_div_iff hw0 hp0] at hwe
      linarith
    have hsplit : X.filter (fun w => w 0 = p 0 ∨ w 1 = p 1 ∨ w 1 / w 0 = p 1 / p 0) =
        X.filter (fun w => w 0 = p 0) ∪
          (X.filter (fun w => w 1 = p 1) ∪ X.filter (fun w => w 1 / w 0 = p 1 / p 0)) := by
      rw [← filter_or, ← filter_or]
    rw [hsplit]
    have u1 := card_union_le (X.filter (fun w => w 0 = p 0))
      (X.filter (fun w => w 1 = p 1) ∪ X.filter (fun w => w 1 / w 0 = p 1 / p 0))
    have u2 := card_union_le (X.filter (fun w => w 1 = p 1))
      (X.filter (fun w => w 1 / w 0 = p 1 / p 0))
    omega
  calc X.card ≤ (P.biUnion (fun p =>
        X.filter (fun w => w 0 = p 0 ∨ w 1 = p 1 ∨ w 1 / w 0 = p 1 / p 0))).card :=
        card_le_card hcover
    _ ≤ ∑ p ∈ P, (X.filter (fun w => w 0 = p 0 ∨ w 1 = p 1 ∨ w 1 / w 0 = p 1 / p 0)).card :=
        card_biUnion_le
    _ ≤ ∑ p ∈ P, 10 := sum_le_sum hN
    _ = 10 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

end OMAStepE101Indep

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1.H2 := by
  intro T X hXT hX
  obtain ⟨P, hP, hcard, hind⟩ := OMAStepE101Indep.main T X hXT hX
  exact ⟨P, hP, hcard, hind.1, hind.2.1, hind.2.2⟩
