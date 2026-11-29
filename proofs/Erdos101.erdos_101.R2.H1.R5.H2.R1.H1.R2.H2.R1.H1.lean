import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R2.H2.R1.H1: if every pairwise disjoint family P of bad
-- edges inside U (edges of at most three vertices) has 6 |P| <= |U|, then removing at most half of
-- U kills every bad edge. Take such a family P of largest size and remove the union R of its edges,
-- |R| <= 3 |P| <= |U| / 2. A bad edge inside T = U \ R is nonempty, so it is not in P, and it is
-- disjoint from every edge of P, so adding it to P would give a larger family.

namespace OMAStepE101BadEdges

open Finset

theorem main (V I : Type) [DecidableEq V] [Fintype I] [DecidableEq I] (U : Finset V)
    (edges : I → Finset V) (bad : I → Prop) [DecidablePred bad]
    (hne : ∀ i, (edges i).Nonempty) (h3 : ∀ i, (edges i).card ≤ 3)
    (hpack : ∀ P : Finset I, (∀ i ∈ P, edges i ⊆ U ∧ bad i) →
      (P : Set I).Pairwise (fun i j => Disjoint (edges i) (edges j)) → 6 * P.card ≤ U.card) :
    ∃ T ⊆ U, U.card ≤ 2 * T.card ∧ ∀ i, edges i ⊆ T → ¬ bad i := by
  classical
  have h0 : (∅ : Finset I) ∈ (univ : Finset I).powerset.filter (fun P =>
      (∀ i ∈ P, edges i ⊆ U ∧ bad i) ∧ ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (edges i) (edges j)) :=
    mem_filter.mpr ⟨empty_mem_powerset _, fun i hi => absurd hi (notMem_empty i),
      fun i hi => absurd hi (notMem_empty i)⟩
  obtain ⟨P, hPm, hmax⟩ := exists_max_image ((univ : Finset I).powerset.filter (fun P =>
      (∀ i ∈ P, edges i ⊆ U ∧ bad i) ∧ ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (edges i) (edges j)))
      card ⟨∅, h0⟩
  obtain ⟨_, hPU, hPd⟩ := mem_filter.mp hPm
  have h6 : 6 * P.card ≤ U.card := hpack P hPU (fun i hi j hj hij => hPd i hi j hj hij)
  have hR : (P.biUnion edges).card ≤ 3 * P.card := by
    calc (P.biUnion edges).card ≤ ∑ i ∈ P, (edges i).card := card_biUnion_le
      _ ≤ ∑ i ∈ P, 3 := sum_le_sum (fun i _ => h3 i)
      _ = 3 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
  refine ⟨U \ P.biUnion edges, sdiff_subset, ?_, ?_⟩
  · have hsd := card_sdiff_add_card_inter U (P.biUnion edges)
    have hint := card_le_card (inter_subset_right (s₁ := U) (s₂ := P.biUnion edges))
    omega
  · intro i hiT hbad
    have hiP : i ∉ P := by
      intro hi
      obtain ⟨x, hx⟩ := hne i
      exact (mem_sdiff.mp (hiT hx)).2 (mem_biUnion.mpr ⟨i, hi, hx⟩)
    have hgood : insert i P ∈ (univ : Finset I).powerset.filter (fun P =>
        (∀ i ∈ P, edges i ⊆ U ∧ bad i) ∧
          ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (edges i) (edges j)) := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj'
        · exact ⟨hiT.trans sdiff_subset, hbad⟩
        · exact hPU j hj'
      · have hdis : ∀ j ∈ P, Disjoint (edges i) (edges j) := by
          intro j hj
          refine disjoint_left.mpr ?_
          intro x hxi hxj
          exact (mem_sdiff.mp (hiT hxi)).2 (mem_biUnion.mpr ⟨j, hj, hxj⟩)
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha'
        · rcases mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact hdis b hb'
        · rcases mem_insert.mp hb with rfl | hb'
          · exact (hdis a ha').symm
          · exact hPd a ha' b hb' hab
    have := hmax _ hgood
    rw [card_insert_of_notMem hiP] at this
    omega

end OMAStepE101BadEdges

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2_H2_R1.H1 := by
  intro V I _ _ U edges bad hne h3 hpack
  classical
  exact OMAStepE101BadEdges.main V I U edges bad hne h3 hpack
