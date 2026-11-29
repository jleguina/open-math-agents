import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R5.H2.R3.H2.R1.H2: a loopless set B of at most C |A| ordered pairs
-- leaves an independent subset of A of size at least |A| / (2 (4 C + 1)). With deg v the number of
-- pairs with first or second entry v, the degrees over A sum to at most 2 |B| <= 2 C |A|, so the set
-- L of vertices of degree at most 4 C has at least |A| / 2 elements. Take an independent I inside L
-- of largest size: every other vertex of L is joined to some u in I, and each u has at most
-- deg u <= 4 C such neighbours, so |L| <= (4 C + 1) |I|.

namespace OMAStepE101SparseIndep

open Finset

theorem sum_fiber_le {V : Type} [DecidableEq V] (A : Finset V) (B : Finset (V × V))
    (g : V × V → V) : ∑ v ∈ A, (B.filter (fun q => g q = v)).card ≤ B.card := by
  have hdisj : (A : Set V).PairwiseDisjoint (fun v => B.filter (fun q => g q = v)) := by
    intro v _ w _ hvw
    show Disjoint _ _
    exact disjoint_left.mpr (fun q h1 h2 => hvw ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  rw [← card_biUnion hdisj]
  exact card_le_card (biUnion_subset.mpr (fun v _ => filter_subset _ _))

/-- Out-degree plus in-degree. -/
def deg {V : Type} [DecidableEq V] (B : Finset (V × V)) (v : V) : ℕ :=
  (B.filter (fun q => q.1 = v)).card + (B.filter (fun q => q.2 = v)).card

theorem main (C : ℕ) {V : Type} [DecidableEq V] (A : Finset V) (B : Finset (V × V))
    (hB : B.card ≤ C * A.card) (hloop : ∀ q ∈ B, q.1 ≠ q.2) :
    ∃ T ⊆ A, A.card ≤ 2 * (4 * C + 1) * T.card ∧ ∀ a ∈ T, ∀ b ∈ T, (a, b) ∉ B := by
  -- low-degree vertices
  have hsum : ∑ v ∈ A, deg B v ≤ 2 * B.card := by
    unfold deg
    rw [sum_add_distrib]
    have h1 := sum_fiber_le A B (fun q => q.1)
    have h2 := sum_fiber_le A B (fun q => q.2)
    omega
  have hL : A.card ≤ 2 * (A.filter (fun v => deg B v ≤ 4 * C)).card := by
    have hsplit := card_filter_add_card_filter_not (s := A) (p := fun v => deg B v ≤ 4 * C)
    have hhigh : (4 * C + 1) * (A.filter (fun v => ¬ deg B v ≤ 4 * C)).card ≤ 2 * B.card := by
      calc (4 * C + 1) * (A.filter (fun v => ¬ deg B v ≤ 4 * C)).card
          = ∑ v ∈ A.filter (fun v => ¬ deg B v ≤ 4 * C), (4 * C + 1) := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ A.filter (fun v => ¬ deg B v ≤ 4 * C), deg B v := by
            apply sum_le_sum
            intro v hv
            have := (mem_filter.mp hv).2
            omega
        _ ≤ ∑ v ∈ A, deg B v := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ 2 * B.card := hsum
    have h4 : 2 * ((4 * C + 1) * (A.filter (fun v => ¬ deg B v ≤ 4 * C)).card) ≤
        (4 * C + 1) * A.card := by
      have : 2 * (2 * B.card) ≤ (4 * C + 1) * A.card := by nlinarith
      omega
    have h5 : 2 * (A.filter (fun v => ¬ deg B v ≤ 4 * C)).card ≤ A.card := by
      have h6 : (4 * C + 1) * (2 * (A.filter (fun v => ¬ deg B v ≤ 4 * C)).card) ≤
          (4 * C + 1) * A.card := by
        calc (4 * C + 1) * (2 * (A.filter (fun v => ¬ deg B v ≤ 4 * C)).card)
            = 2 * ((4 * C + 1) * (A.filter (fun v => ¬ deg B v ≤ 4 * C)).card) := by ring
          _ ≤ (4 * C + 1) * A.card := h4
      exact Nat.le_of_mul_le_mul_left h6 (by omega)
    omega
  set L := A.filter (fun v => deg B v ≤ 4 * C) with hLdef
  -- a largest independent subset of L
  have h0 : (∅ : Finset V) ∈ L.powerset.filter (fun T => ∀ a ∈ T, ∀ b ∈ T, (a, b) ∉ B) :=
    mem_filter.mpr ⟨empty_mem_powerset _, fun a ha => absurd ha (notMem_empty a)⟩
  obtain ⟨I, hIm, hmax⟩ := exists_max_image (L.powerset.filter
      (fun T => ∀ a ∈ T, ∀ b ∈ T, (a, b) ∉ B)) card ⟨∅, h0⟩
  obtain ⟨hIL, hIind⟩ := mem_filter.mp hIm
  rw [mem_powerset] at hIL
  have hcover : L ⊆ I ∪ I.biUnion (fun u => L.filter (fun w => (w, u) ∈ B ∨ (u, w) ∈ B)) := by
    intro w hw
    rw [mem_union]
    by_cases hwI : w ∈ I
    · exact Or.inl hwI
    · right
      have hnot : ∃ u ∈ I, (w, u) ∈ B ∨ (u, w) ∈ B := by
        by_contra hcon
        push_neg at hcon
        have hgood : insert w I ∈ L.powerset.filter (fun T => ∀ a ∈ T, ∀ b ∈ T, (a, b) ∉ B) := by
          refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hIL), ?_⟩
          intro a ha b hb
          rcases mem_insert.mp ha with rfl | ha'
          · rcases mem_insert.mp hb with rfl | hb'
            · intro hab
              exact hloop _ hab rfl
            · exact (hcon b hb').1
          · rcases mem_insert.mp hb with rfl | hb'
            · exact (hcon a ha').2
            · exact hIind a ha' b hb'
        have := hmax _ hgood
        rw [card_insert_of_notMem hwI] at this
        omega
      obtain ⟨u, hu, huw⟩ := hnot
      exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hw, huw⟩⟩
  have hnb : ∀ u ∈ I, (L.filter (fun w => (w, u) ∈ B ∨ (u, w) ∈ B)).card ≤ 4 * C := by
    intro u hu
    have huL := hIL hu
    have hdu : deg B u ≤ 4 * C := (mem_filter.mp huL).2
    have h1 : (L.filter (fun w => (w, u) ∈ B)).card ≤ (B.filter (fun q => q.2 = u)).card := by
      refine card_le_card_of_injOn (fun w => (w, u)) ?_ ?_
      · intro w hw
        exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_coe.mp hw)).2, rfl⟩)
      · intro w _ w' _ h
        exact (Prod.mk.inj h).1
    have h2 : (L.filter (fun w => (u, w) ∈ B)).card ≤ (B.filter (fun q => q.1 = u)).card := by
      refine card_le_card_of_injOn (fun w => (u, w)) ?_ ?_
      · intro w hw
        exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_coe.mp hw)).2, rfl⟩)
      · intro w _ w' _ h
        exact (Prod.mk.inj h).2
    have h3 : (L.filter (fun w => (w, u) ∈ B ∨ (u, w) ∈ B)).card ≤
        (L.filter (fun w => (w, u) ∈ B)).card + (L.filter (fun w => (u, w) ∈ B)).card := by
      rw [filter_or]
      exact card_union_le _ _
    unfold deg at hdu
    omega
  have hLI : L.card ≤ (4 * C + 1) * I.card := by
    have hc := card_le_card hcover
    have hu := card_union_le I (I.biUnion (fun u => L.filter (fun w => (w, u) ∈ B ∨ (u, w) ∈ B)))
    have hb : (I.biUnion (fun u => L.filter (fun w => (w, u) ∈ B ∨ (u, w) ∈ B))).card ≤
        I.card * (4 * C) := by
      calc (I.biUnion (fun u => L.filter (fun w => (w, u) ∈ B ∨ (u, w) ∈ B))).card
          ≤ ∑ u ∈ I, (L.filter (fun w => (w, u) ∈ B ∨ (u, w) ∈ B)).card := card_biUnion_le
        _ ≤ ∑ u ∈ I, 4 * C := sum_le_sum hnb
        _ = I.card * (4 * C) := by rw [sum_const, smul_eq_mul]
    nlinarith
  refine ⟨I, hIL.trans (filter_subset _ _), ?_, hIind⟩
  nlinarith

end OMAStepE101SparseIndep

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R3_H2_R1.H2 := by
  intro C
  refine ⟨1 / (2 * (4 * C + 1)), by positivity, ?_⟩
  intro V A B hB hloop
  classical
  obtain ⟨T, hTA, hcard, hind⟩ := OMAStepE101SparseIndep.main C A B hB hloop
  refine ⟨T, hTA, ?_, fun a ha b hb => by convert hind a ha b hb⟩
  have hc : (A.card : ℝ) ≤ 2 * (4 * C + 1) * T.card := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < 2 * (4 * C + 1) := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
  linarith
