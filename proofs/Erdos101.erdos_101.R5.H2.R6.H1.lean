import OMAReductions.R_Erdos101_erdos_101_R5_H2_R6
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R6.H1: a greedy set on which three maps are injective. Call q a
-- neighbor of p when q shares a value of f1, f2 or f3 with p. The closed neighborhood N p of p in W
-- is the union of three fibers through p of at most three points each, so |N p| <= 7. By strong
-- induction on |W|: pick p in W, apply the induction hypothesis to W \ N p (the fiber bounds pass to
-- subsets) and add p back; no point of the smaller set shares a value with p, so the three maps stay
-- injective, and |W| <= |W \ N p| + 7 <= 7 (|W'| + 1).

namespace OMAStepE101Greedy7

open Finset

theorem greedy {α β : Type*} [DecidableEq α] [DecidableEq β] (f1 f2 f3 : α → β) (n : ℕ) :
    ∀ W : Finset α, W.card = n →
      (∀ p ∈ W, (W.filter (fun q => f1 q = f1 p)).card ≤ 3 ∧
        (W.filter (fun q => f2 q = f2 p)).card ≤ 3 ∧
        (W.filter (fun q => f3 q = f3 p)).card ≤ 3) →
      ∃ W' : Finset α, W' ⊆ W ∧ W.card ≤ 7 * W'.card ∧ Set.InjOn f1 (W' : Set α) ∧
        Set.InjOn f2 (W' : Set α) ∧ Set.InjOn f3 (W' : Set α) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hWn hfib
  rcases W.eq_empty_or_nonempty with hW | ⟨p, hp⟩
  · subst hW
    exact ⟨∅, empty_subset _, by simp, by simp, by simp, by simp⟩
  have hpN : p ∈ W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p) :=
    mem_filter.mpr ⟨hp, Or.inl rfl⟩
  have hU : W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p) =
      (W.filter (fun q => f1 q = f1 p)) ∪ ((W.filter (fun q => f2 q = f2 p)).erase p) ∪
        ((W.filter (fun q => f3 q = f3 p)).erase p) := by
    ext q
    simp only [mem_filter, mem_union, mem_erase]
    constructor
    · rintro ⟨hq, h1 | h2 | h3⟩
      · exact Or.inl (Or.inl ⟨hq, h1⟩)
      · by_cases hqp : q = p
        · subst hqp
          exact Or.inl (Or.inl ⟨hq, rfl⟩)
        · exact Or.inl (Or.inr ⟨hqp, hq, h2⟩)
      · by_cases hqp : q = p
        · subst hqp
          exact Or.inl (Or.inl ⟨hq, rfl⟩)
        · exact Or.inr ⟨hqp, hq, h3⟩
    · rintro ((⟨hq, h1⟩ | ⟨_, hq, h2⟩) | ⟨_, hq, h3⟩)
      · exact ⟨hq, Or.inl h1⟩
      · exact ⟨hq, Or.inr (Or.inl h2)⟩
      · exact ⟨hq, Or.inr (Or.inr h3)⟩
  have hNcard : (W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p)).card ≤ 7 := by
    have b1 := (hfib p hp).1
    have b2 := (hfib p hp).2.1
    have b3 := (hfib p hp).2.2
    have e2 := card_erase_of_mem (mem_filter.mpr ⟨hp, rfl⟩ :
      p ∈ W.filter (fun q => f2 q = f2 p))
    have e3 := card_erase_of_mem (mem_filter.mpr ⟨hp, rfl⟩ :
      p ∈ W.filter (fun q => f3 q = f3 p))
    have u1 := card_union_le ((W.filter (fun q => f1 q = f1 p)) ∪
      ((W.filter (fun q => f2 q = f2 p)).erase p)) ((W.filter (fun q => f3 q = f3 p)).erase p)
    have u2 := card_union_le (W.filter (fun q => f1 q = f1 p))
      ((W.filter (fun q => f2 q = f2 p)).erase p)
    rw [hU]
    omega
  have hNsub : W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p) ⊆ W := filter_subset _ _
  have hRcard := card_sdiff_of_subset hNsub
  have hNpos : 0 < (W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p)).card :=
    card_pos.mpr ⟨p, hpN⟩
  have hNle := card_le_card hNsub
  have hRlt : (W \ W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p)).card < n := by
    omega
  have hfibR : ∀ q ∈ W \ W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p),
      ((W \ W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p)).filter
          (fun r => f1 r = f1 q)).card ≤ 3 ∧
        ((W \ W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p)).filter
          (fun r => f2 r = f2 q)).card ≤ 3 ∧
        ((W \ W.filter (fun q => f1 q = f1 p ∨ f2 q = f2 p ∨ f3 q = f3 p)).filter
          (fun r => f3 r = f3 q)).card ≤ 3 := by
    intro q hq
    obtain ⟨b1, b2, b3⟩ := hfib q (sdiff_subset hq)
    exact ⟨(card_le_card (filter_subset_filter _ sdiff_subset)).trans b1,
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans b2,
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans b3⟩
  obtain ⟨R', hR'R, hR'card, i1, i2, i3⟩ := ih _ hRlt _ rfl hfibR
  have hfar : ∀ q ∈ R', f1 q ≠ f1 p ∧ f2 q ≠ f2 p ∧ f3 q ≠ f3 p := by
    intro q hq
    obtain ⟨hqW, hqN⟩ := mem_sdiff.mp (hR'R hq)
    refine ⟨fun h => hqN (mem_filter.mpr ⟨hqW, Or.inl h⟩),
      fun h => hqN (mem_filter.mpr ⟨hqW, Or.inr (Or.inl h)⟩),
      fun h => hqN (mem_filter.mpr ⟨hqW, Or.inr (Or.inr h)⟩)⟩
  have hpR' : p ∉ R' := fun h => (mem_sdiff.mp (hR'R h)).2 hpN
  have hpR'' : p ∉ (R' : Set α) := by exact_mod_cast hpR'
  refine ⟨insert p R', insert_subset hp (hR'R.trans sdiff_subset), ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hpR']
    omega
  · rw [coe_insert, Set.injOn_insert hpR'']
    refine ⟨i1, fun ⟨q, hq, hfq⟩ => (hfar q hq).1 hfq⟩
  · rw [coe_insert, Set.injOn_insert hpR'']
    refine ⟨i2, fun ⟨q, hq, hfq⟩ => (hfar q hq).2.1 hfq⟩
  · rw [coe_insert, Set.injOn_insert hpR'']
    refine ⟨i3, fun ⟨q, hq, hfq⟩ => (hfar q hq).2.2 hfq⟩

end OMAStepE101Greedy7

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R6.H1 := by
  intro W f1 f2 f3 hfib
  classical
  exact OMAStepE101Greedy7.greedy f1 f2 f3 W.card W rfl hfib
