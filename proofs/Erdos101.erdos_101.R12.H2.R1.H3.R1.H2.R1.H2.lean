import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R12.H2.R1.H3.R1.H2.R1.H2: for a nonempty family of four-element sets B p,
-- each colored injectively by c into Fin k, some strictly increasing s : Fin 4 -> Fin k is the
-- sorted color pattern of at least |Q| / k ^ 4 of the sets. The colors of B p form a four-element
-- subset of Fin k, whose increasing enumeration (orderEmbOfFin) is a strictly increasing s_p with
-- every s_p i a color of B p. The fibers of p -> s_p over the k ^ 4 maps Fin 4 -> Fin k partition Q,
-- so averaging gives a fiber W with |Q| <= k ^ 4 |W|, nonempty since Q is, and its common pattern
-- is strictly increasing.

namespace OMAStepE101SortedPattern

open Finset

theorem main (α β : Type) (k : ℕ) (c : α → Fin k) (B : β → Finset α) (Q : Finset β)
    (hQ : Q.Nonempty) (hB : ∀ p ∈ Q, (B p).card = 4 ∧ Set.InjOn c (B p : Set α)) :
    ∃ (s : Fin 4 → Fin k) (W : Finset β), StrictMono s ∧ W ⊆ Q ∧
      (Q.card : ℝ) ≤ (k : ℝ) ^ 4 * W.card ∧
      ∀ p ∈ W, ∀ i, ∃ a ∈ B p, c a = s i := by
  classical
  have hex : ∀ p ∈ Q, ∃ s : Fin 4 → Fin k, StrictMono s ∧ ∀ i, ∃ a ∈ B p, c a = s i := by
    intro p hp
    have hcard : ((B p).image c).card = 4 := by
      rw [card_image_of_injOn (hB p hp).2]
      exact (hB p hp).1
    refine ⟨((B p).image c).orderEmbOfFin hcard, (((B p).image c).orderEmbOfFin hcard).strictMono,
      fun i => ?_⟩
    obtain ⟨a, ha, hca⟩ := mem_image.mp (orderEmbOfFin_mem ((B p).image c) hcard i)
    exact ⟨a, ha, hca⟩
  obtain ⟨p0, hp0⟩ := hQ
  obtain ⟨s0, _⟩ := hex p0 hp0
  haveI : Nonempty (Fin 4 → Fin k) := ⟨s0⟩
  choose! σ hσ using hex
  have hfib : Q.card = ∑ s ∈ (univ : Finset (Fin 4 → Fin k)), (Q.filter (fun p => σ p = s)).card :=
    card_eq_sum_card_fiberwise (f := σ) (fun p _ => mem_coe.mpr (mem_univ _))
  have hsum : ∑ s ∈ (univ : Finset (Fin 4 → Fin k)), Q.card ≤
      ∑ s ∈ (univ : Finset (Fin 4 → Fin k)), k ^ 4 * (Q.filter (fun p => σ p = s)).card := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
      ← mul_sum, ← hfib]
  obtain ⟨s, _, hle⟩ := exists_le_of_sum_le univ_nonempty hsum
  have hWne : (Q.filter (fun p => σ p = s)).Nonempty := by
    rw [← card_pos]
    have : 0 < Q.card := card_pos.mpr ⟨p0, hp0⟩
    rcases Nat.eq_zero_or_pos (Q.filter (fun p => σ p = s)).card with h | h
    · rw [h, mul_zero] at hle
      omega
    · exact h
  obtain ⟨p1, hp1⟩ := hWne
  obtain ⟨hp1Q, hp1s⟩ := mem_filter.mp hp1
  refine ⟨s, Q.filter (fun p => σ p = s), ?_, filter_subset _ _, ?_, ?_⟩
  · rw [← hp1s]
    exact (hσ p1 hp1Q).1
  · exact_mod_cast hle
  · intro p hp i
    obtain ⟨hpQ, hps⟩ := mem_filter.mp hp
    rw [← hps]
    exact (hσ p hpQ).2 i

end OMAStepE101SortedPattern

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H2 := by
  intro α β k c B Q hQ hB
  exact OMAStepE101SortedPattern.main α β k c B Q hQ hB
