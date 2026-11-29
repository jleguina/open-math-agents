import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R1.H2.R2.H2.R1.H1: sets F t of at most three elements, each element
-- in at most d of them, have a pairwise disjoint subfamily M with |S| <= 3 d |M|. Take M of largest
-- size among the pairwise disjoint subfamilies. A member t outside M meets F u for some u in M, as
-- otherwise M could grow; a member u of M with F u nonempty meets itself. So every t lies in M with
-- F t empty, or lies in one of the sets {t : L in F t} for u in M and L in F u, which have at most d
-- members each. Hence |S| <= sum over u in M of ([F u empty] + |F u| d) <= 3 d |M|.

namespace OMAStepE101Matching

open Finset

theorem main {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (F : α → Finset β)
    (d : ℕ) (hd : 0 < d)
    (hF : ∀ t ∈ S, (F t).card ≤ 3) (hdeg : ∀ L, (S.filter (fun t => L ∈ F t)).card ≤ d) :
    ∃ M ⊆ S, (∀ t ∈ M, ∀ u ∈ M, t ≠ u → Disjoint (F t) (F u)) ∧
      S.card ≤ M.card * (3 * d) := by
  have h0 : (∅ : Finset α) ∈ S.powerset.filter
      (fun M => ∀ t ∈ M, ∀ u ∈ M, t ≠ u → Disjoint (F t) (F u)) :=
    mem_filter.mpr ⟨empty_mem_powerset _, fun t ht => absurd ht (notMem_empty t)⟩
  obtain ⟨M, hMm, hmax⟩ := exists_max_image (S.powerset.filter
      (fun M => ∀ t ∈ M, ∀ u ∈ M, t ≠ u → Disjoint (F t) (F u))) card ⟨∅, h0⟩
  obtain ⟨hMS, hMd⟩ := mem_filter.mp hMm
  rw [mem_powerset] at hMS
  refine ⟨M, hMS, hMd, ?_⟩
  have hcover : S ⊆ M.filter (fun u => F u = ∅) ∪
      M.biUnion (fun u => (F u).biUnion (fun L => S.filter (fun t => L ∈ F t))) := by
    intro t ht
    rw [mem_union]
    by_cases htM : t ∈ M
    · by_cases hFt : F t = ∅
      · exact Or.inl (mem_filter.mpr ⟨htM, hFt⟩)
      · obtain ⟨L, hL⟩ := nonempty_iff_ne_empty.mpr hFt
        exact Or.inr (mem_biUnion.mpr ⟨t, htM, mem_biUnion.mpr ⟨L, hL, mem_filter.mpr ⟨ht, hL⟩⟩⟩)
    · have hnot : ∃ u ∈ M, ¬ Disjoint (F t) (F u) := by
        by_contra hcon
        push_neg at hcon
        have hgood : insert t M ∈ S.powerset.filter
            (fun M => ∀ t ∈ M, ∀ u ∈ M, t ≠ u → Disjoint (F t) (F u)) := by
          refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht hMS), ?_⟩
          intro a ha b hb hab
          rcases mem_insert.mp ha with rfl | ha'
          · rcases mem_insert.mp hb with rfl | hb'
            · exact absurd rfl hab
            · exact hcon b hb'
          · rcases mem_insert.mp hb with rfl | hb'
            · exact (hcon a ha').symm
            · exact hMd a ha' b hb' hab
        have := hmax _ hgood
        rw [card_insert_of_notMem htM] at this
        omega
      obtain ⟨u, huM, hu⟩ := hnot
      obtain ⟨L, hLt, hLu⟩ := not_disjoint_iff.mp hu
      exact Or.inr (mem_biUnion.mpr ⟨u, huM, mem_biUnion.mpr ⟨L, hLu, mem_filter.mpr ⟨ht, hLt⟩⟩⟩)
  have hsecond : (M.biUnion (fun u => (F u).biUnion
      (fun L => S.filter (fun t => L ∈ F t)))).card ≤ ∑ u ∈ M, (F u).card * d := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro u _
    refine card_biUnion_le.trans ?_
    calc ∑ L ∈ F u, (S.filter (fun t => L ∈ F t)).card ≤ ∑ L ∈ F u, d := sum_le_sum (fun L _ => hdeg L)
      _ = (F u).card * d := by rw [sum_const, smul_eq_mul]
  have hfirst : (M.filter (fun u => F u = ∅)).card = ∑ u ∈ M, if F u = ∅ then 1 else 0 :=
    card_filter _ _
  have hterm : ∀ u ∈ M, (if F u = ∅ then 1 else 0) + (F u).card * d ≤ 3 * d := by
    intro u hu
    by_cases hFu : F u = ∅
    · rw [if_pos hFu, hFu, card_empty, zero_mul]
      omega
    · rw [if_neg hFu, zero_add]
      exact Nat.mul_le_mul_right d (hF u (hMS hu))
  have hsum : ∑ u ∈ M, ((if F u = ∅ then 1 else 0) + (F u).card * d) ≤ ∑ u ∈ M, 3 * d :=
    sum_le_sum hterm
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
  have hS := card_le_card hcover
  have hU := card_union_le (M.filter (fun u => F u = ∅))
    (M.biUnion (fun u => (F u).biUnion (fun L => S.filter (fun t => L ∈ F t))))
  omega

end OMAStepE101Matching

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1.H1 := by
  intro α β S F d hd hF hdeg
  classical
  exact OMAStepE101Matching.main S F d hd hF (by convert hdeg)
