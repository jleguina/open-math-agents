import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R5.H2.R3.H1: a greedy 3-coloring. A point x of S carries at most two
-- lines, and each line is carried by at most two points of S, so x shares a line with at most two
-- other points of S. Color S by induction: having colored S, the points of S sharing a line with a
-- new point a use at most two of the three colors, and a takes a remaining one.

namespace OMAStepE101Greedy3

open Finset

theorem greedy3 {α β : Type*} [DecidableEq α] [DecidableEq β] (E : α → Finset β) (S : Finset α)
    (h2 : ∀ x ∈ S, (E x).card ≤ 2) (hL : ∀ L, (S.filter (fun x => L ∈ E x)).card ≤ 2) :
    ∃ color : α → Fin 3, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → color x = color y →
      Disjoint (E x) (E y) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun x hx => absurd hx (notMem_empty x)⟩
  | insert a S haS ih =>
    obtain ⟨c0, hc0⟩ := ih (fun x hx => h2 x (mem_insert_of_mem hx))
      (fun L => (card_le_card (filter_subset_filter _ (subset_insert a S))).trans (hL L))
    have hNsub : S.filter (fun y => ¬ Disjoint (E a) (E y)) ⊆
        (E a).biUnion (fun L => S.filter (fun y => L ∈ E y)) := by
      intro y hy
      obtain ⟨hyS, hdis⟩ := mem_filter.mp hy
      rw [not_disjoint_iff] at hdis
      obtain ⟨L, hLa, hLy⟩ := hdis
      exact mem_biUnion.mpr ⟨L, hLa, mem_filter.mpr ⟨hyS, hLy⟩⟩
    have hone : ∀ L ∈ E a, (S.filter (fun y => L ∈ E y)).card ≤ 1 := by
      intro L hLa
      have h := hL L
      rw [filter_insert, if_pos hLa,
        card_insert_of_notMem (fun h' => haS (mem_filter.mp h').1)] at h
      omega
    have hNc : (S.filter (fun y => ¬ Disjoint (E a) (E y))).card ≤ 2 := by
      calc (S.filter (fun y => ¬ Disjoint (E a) (E y))).card ≤
            ((E a).biUnion (fun L => S.filter (fun y => L ∈ E y))).card := card_le_card hNsub
        _ ≤ ∑ L ∈ E a, (S.filter (fun y => L ∈ E y)).card := card_biUnion_le
        _ ≤ ∑ L ∈ E a, 1 := sum_le_sum hone
        _ = (E a).card := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ 2 := h2 a (mem_insert_self a S)
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ∉ (S.filter (fun y => ¬ Disjoint (E a) (E y))).image c0 := by
      by_contra hall
      push_neg at hall
      have hsub : (univ : Finset (Fin 3)) ⊆
          (S.filter (fun y => ¬ Disjoint (E a) (E y))).image c0 := fun c _ => hall c
      have h3 := card_le_card hsub
      rw [card_univ, Fintype.card_fin] at h3
      have h4 := card_image_le (s := S.filter (fun y => ¬ Disjoint (E a) (E y))) (f := c0)
      omega
    refine ⟨Function.update c0 a c, ?_⟩
    intro x hx y hy hxy hcol
    rcases mem_insert.mp hx with hxa | hxS <;> rcases mem_insert.mp hy with hya | hyS
    · exact absurd (hxa.trans hya.symm) hxy
    · have hya : y ≠ a := fun h => haS (h ▸ hyS)
      rw [hxa, Function.update_self, Function.update_of_ne hya] at hcol
      rw [hxa]
      by_contra hd
      exact hc (hcol ▸ mem_image_of_mem c0 (mem_filter.mpr ⟨hyS, hd⟩))
    · have hxa : x ≠ a := fun h => haS (h ▸ hxS)
      rw [hya, Function.update_self, Function.update_of_ne hxa] at hcol
      rw [hya]
      by_contra hd
      exact hc (hcol.symm ▸ mem_image_of_mem c0
        (mem_filter.mpr ⟨hxS, fun h => hd h.symm⟩))
    · have hxa : x ≠ a := fun h => haS (h ▸ hxS)
      have hya : y ≠ a := fun h => haS (h ▸ hyS)
      rw [Function.update_of_ne hxa, Function.update_of_ne hya] at hcol
      exact hc0 x hxS y hyS hxy hcol

end OMAStepE101Greedy3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3.H1 := by
  intro S E hE hL
  classical
  exact OMAStepE101Greedy3.greedy3 E S (fun x hx => (hE x hx).le) (by convert hL)
