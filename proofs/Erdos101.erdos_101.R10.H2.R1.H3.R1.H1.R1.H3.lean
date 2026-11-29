import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R10.H2.R1.H3.R1.H1.R1.H3: in a family of subsets B n of U with at least two
-- points each, any two of which share at most one point, at most 4 |U| members meet a set T of at
-- most four points. A member meeting T contains some x in T. For fixed x, pick in each member
-- through x a second point y != x; this map into U is injective, since two members through x and
-- the same y coincide, so at most |U| members contain x, and at most |T| |U| <= 4 |U| meet T.

namespace OMAStepE101MeetT

open Finset

theorem through (α β : Type) [DecidableEq α] [DecidableEq β] (U : Finset α) (G : Finset β)
    (B : β → Finset α) (hB : ∀ n ∈ G, B n ⊆ U ∧ 2 ≤ (B n).card)
    (hlin : ∀ n ∈ G, ∀ m ∈ G, ∀ x ∈ B n, ∀ y ∈ B n, x ≠ y → x ∈ B m → y ∈ B m → n = m)
    (x : α) : (G.filter (fun n => x ∈ B n)).card ≤ U.card := by
  have hex : ∀ n ∈ G.filter (fun n => x ∈ B n), ∃ y, y ∈ B n ∧ y ≠ x := by
    intro n hn
    have h2 := (hB n (mem_filter.mp hn).1).2
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := B n) (by omega) x
    exact ⟨y, hy, hyx⟩
  haveI : Nonempty α := ⟨x⟩
  choose! f hf using hex
  refine card_le_card_of_injOn f ?_ ?_
  · intro n hn
    have hn' := mem_coe.mp hn
    exact mem_coe.mpr ((hB n (mem_filter.mp hn').1).1 (hf n hn').1)
  · intro n hn m hm hnm
    have hn' := mem_coe.mp hn
    have hm' := mem_coe.mp hm
    obtain ⟨hnG, hxn⟩ := mem_filter.mp hn'
    obtain ⟨hmG, hxm⟩ := mem_filter.mp hm'
    have h1 := hf n hn'
    have h2 := hf m hm'
    rw [hnm] at h1
    exact hlin n hnG m hmG x hxn (f m) (by rw [← hnm]; exact (hf n hn').1)
      (Ne.symm h2.2) hxm h2.1

theorem main (α β : Type) [DecidableEq α] [DecidableEq β] (U : Finset α) (G : Finset β)
    (B : β → Finset α) (hB : ∀ n ∈ G, B n ⊆ U ∧ 2 ≤ (B n).card)
    (hlin : ∀ n ∈ G, ∀ m ∈ G, ∀ x ∈ B n, ∀ y ∈ B n, x ≠ y → x ∈ B m → y ∈ B m → n = m)
    (T : Finset α) (hT : T.card ≤ 4) :
    G.card ≤ (G.filter (fun n => Disjoint (B n) T)).card + 4 * U.card := by
  have hsplit := card_filter_add_card_filter_not (s := G) (p := fun n => Disjoint (B n) T)
  have hsub : G.filter (fun n => ¬ Disjoint (B n) T) ⊆
      T.biUnion (fun x => G.filter (fun n => x ∈ B n)) := by
    intro n hn
    obtain ⟨hnG, hnd⟩ := mem_filter.mp hn
    obtain ⟨x, hxB, hxT⟩ := not_disjoint_iff.mp hnd
    exact mem_biUnion.mpr ⟨x, hxT, mem_filter.mpr ⟨hnG, hxB⟩⟩
  have hbound : (T.biUnion (fun x => G.filter (fun n => x ∈ B n))).card ≤ T.card * U.card := by
    calc (T.biUnion (fun x => G.filter (fun n => x ∈ B n))).card
        ≤ ∑ x ∈ T, (G.filter (fun n => x ∈ B n)).card := card_biUnion_le
      _ ≤ ∑ x ∈ T, U.card := sum_le_sum (fun x _ => through α β U G B hB hlin x)
      _ = T.card * U.card := by rw [sum_const, smul_eq_mul]
  have h1 := card_le_card hsub
  have h2 : T.card * U.card ≤ 4 * U.card := Nat.mul_le_mul_right _ hT
  omega

end OMAStepE101MeetT

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H3 := by
  intro α β _ _ U G B hB hlin T hT
  exact OMAStepE101MeetT.main α β U G B hB hlin T hT
