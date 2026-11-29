import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R3.H1.R1.H3: if every q in P has at most one p in P with
-- q < p and q | p + 1, and every descending chain (each term below the previous one and dividing it
-- plus one) has at most D terms, then |P| <= D times the number of leaves (elements with no such q
-- below them). Induction on D, removing the leaves Λ: a chain in P' = P \ Λ ends at a non-leaf, which
-- has some c below it, so appending c gives a chain in P and chains in P' have at most D - 1 terms.
-- A leaf y of P' has a child c in P, which must be a leaf of P, and y -> c is injective because c has
-- only one parent; so P' has at most |Λ| leaves and |P| = |Λ| + |P'| <= |Λ| + |Λ| (D - 1).

namespace OMAStepE1052Forest

open Finset

theorem forest (D : ℕ) : ∀ P : Finset ℕ,
    (∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q < p → q < r → q ∣ p+1 → q ∣ r+1 → p = r) →
    (∀ L : List ℕ, (∀ p ∈ L, p ∈ P) →
      L.IsChain (fun p q => q < p ∧ q ∣ p+1) → L.length ≤ D) →
    P.card ≤ (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card * D := by
  induction D with
  | zero =>
    intro P _ hch
    have hP : P = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have := hch [x] (by simpa using hx) (List.isChain_singleton x)
      simp at this
    simp [hP]
  | succ D ih =>
    intro P huniq hch
    have hsplit := card_filter_add_card_filter_not (s := P)
      (p := fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)
    have hP'P : P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1) ⊆ P := filter_subset _ _
    have hchild : ∀ y ∈ P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1),
        ∃ c ∈ P, c < y ∧ c ∣ y + 1 := by
      intro y hy
      have := (mem_filter.mp hy).2
      push_neg at this
      exact this
    have huniq' : ∀ q ∈ P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1),
        ∀ p ∈ P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1),
        ∀ r ∈ P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1),
        q < p → q < r → q ∣ p+1 → q ∣ r+1 → p = r :=
      fun q hq p hp r hr => huniq q (hP'P hq) p (hP'P hp) r (hP'P hr)
    have hch' : ∀ L : List ℕ, (∀ p ∈ L, p ∈ P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1)) →
        L.IsChain (fun p q => q < p ∧ q ∣ p+1) → L.length ≤ D := by
      intro L hL hLc
      rcases eq_or_ne L [] with rfl | hne
      · simp
      · obtain ⟨c, hcP, hcy, hcd⟩ := hchild (L.getLast hne) (hL _ (List.getLast_mem hne))
        have hmem : ∀ p ∈ L ++ [c], p ∈ P := by
          intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact hP'P (hL p h)
          · rw [List.mem_singleton.mp h]
            exact hcP
        have hchain : (L ++ [c]).IsChain (fun p q => q < p ∧ q ∣ p+1) := by
          refine hLc.append (List.isChain_singleton c) ?_
          intro x hx z hz
          rw [List.getLast?_eq_getLast hne] at hx
          have hx' : L.getLast hne = x := Option.mem_some_iff.mp hx
          have hz' : c = z := Option.mem_some_iff.mp hz
          rw [← hx', ← hz']
          exact ⟨hcy, hcd⟩
        have h1 := hch (L ++ [c]) hmem hchain
        rw [List.length_append, List.length_singleton] at h1
        omega
    have hleaf : ((P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1)).filter
        (fun p => ∀ q ∈ P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1), q < p → ¬ q ∣ p+1)).card ≤
        (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card := by
      have hex : ∀ y ∈ (P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1)).filter
          (fun p => ∀ q ∈ P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1), q < p → ¬ q ∣ p+1),
          ∃ c, c ∈ P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1) ∧ c < y ∧ c ∣ y + 1 := by
        intro y hy
        obtain ⟨hyP', hyleaf⟩ := mem_filter.mp hy
        obtain ⟨c, hcP, hcy, hcd⟩ := hchild y hyP'
        refine ⟨c, mem_filter.mpr ⟨hcP, ?_⟩, hcy, hcd⟩
        by_contra hc
        exact hyleaf c (mem_filter.mpr ⟨hcP, hc⟩) hcy hcd
      choose! f hf using hex
      refine card_le_card_of_injOn f (fun y hy => mem_coe.mpr (hf y (mem_coe.mp hy)).1) ?_
      intro y1 hy1 y2 hy2 heq
      have h1 := hf y1 (mem_coe.mp hy1)
      have h2 := hf y2 (mem_coe.mp hy2)
      rw [heq] at h1
      exact huniq (f y2) (filter_subset _ _ h2.1) y1 (hP'P (filter_subset _ _ (mem_coe.mp hy1)))
        y2 (hP'P (filter_subset _ _ (mem_coe.mp hy2))) h1.2.1 h2.2.1 h1.2.2 h2.2.2
    have hrec := ih _ huniq' hch'
    calc P.card = (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card +
          (P.filter (fun p => ¬ ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card := hsplit.symm
      _ ≤ (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card +
          (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card * D :=
        Nat.add_le_add_left (hrec.trans (Nat.mul_le_mul_right D hleaf)) _
      _ = (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card * (D + 1) := by ring

end OMAStepE1052Forest

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1.H3 := by
  intro P D huniq hch
  exact OMAStepE1052Forest.forest D P huniq hch
