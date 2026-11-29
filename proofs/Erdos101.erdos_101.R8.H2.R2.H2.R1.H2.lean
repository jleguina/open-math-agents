import OMAReductions.R_Erdos101_erdos_101_R8_H2_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R8.H2.R2.H2.R1.H2: a popular pair from the Cauchy-Schwarz bound. With
-- f r = #{q in W : R q r}, double counting gives sum f r ^ 2 = sum f r + sum over ordered pairs
-- q1 /= q2 of W of c(q1, q2) = #{r : R q1 r and R q2 r}. If every such pair had
-- 2 |S| |W| ^ 2 c(q1, q2) < M ^ 2, the off-diagonal sum would satisfy 2 |S| sum c < M ^ 2, and then
-- (sum f) ^ 2 <= |S| (sum f + sum c) together with 2 |S| <= M <= sum f gives
-- 2 (sum f) ^ 2 < 2 (sum f) ^ 2, a contradiction.

namespace OMAStepE101PopularPair

open Finset

theorem pair_count {α : Type*} [DecidableEq α] (S W : Finset α) (R : α → α → Prop)
    [DecidableRel R] (M : ℕ) (hS : 2 * S.card ≤ M) (hS2 : 2 ≤ S.card)
    (hMF : M ≤ ∑ r ∈ S, (W.filter (fun q => R q r)).card)
    (hCS : (∑ r ∈ S, (W.filter (fun q => R q r)).card) ^ 2 ≤
      S.card * ∑ r ∈ S, (W.filter (fun q => R q r)).card ^ 2) :
    ∃ q1 ∈ W, ∃ q2 ∈ W, q1 ≠ q2 ∧
      M ^ 2 ≤ 2 * S.card * W.card ^ 2 * (S.filter (fun r => R q1 r ∧ R q2 r)).card := by
  have hsq : ∑ r ∈ S, (W.filter (fun q => R q r)).card ^ 2 =
      ∑ r ∈ S, (W.filter (fun q => R q r)).card +
        ∑ p ∈ W.offDiag, (S.filter (fun r => R p.1 r ∧ R p.2 r)).card := by
    have h1 : ∀ r ∈ S, (W.filter (fun q => R q r)).card ^ 2 =
        (W.filter (fun q => R q r)).card +
          (W.offDiag.filter (fun p => R p.1 r ∧ R p.2 r)).card := by
      intro r _
      have e : W.offDiag.filter (fun p => R p.1 r ∧ R p.2 r) =
          (W.filter (fun q => R q r)).offDiag := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_offDiag]
        tauto
      rw [e, offDiag_card, sq]
      have := Nat.le_mul_self (W.filter (fun q => R q r)).card
      omega
    rw [sum_congr rfl h1, sum_add_distrib]
    congr 1
    simp only [card_filter]
    exact sum_comm
  by_contra hne
  have hne' : ∀ q1 ∈ W, ∀ q2 ∈ W, q1 ≠ q2 →
      2 * S.card * W.card ^ 2 * (S.filter (fun r => R q1 r ∧ R q2 r)).card < M ^ 2 := by
    intro q1 hq1 q2 hq2 hq
    by_contra hcon
    exact hne ⟨q1, hq1, q2, hq2, hq, not_lt.mp hcon⟩
  have hM1 : 1 ≤ M := by omega
  have hW : 0 < W.card := by
    by_contra h0
    have hW0 : W = ∅ := card_eq_zero.mp (by omega)
    rw [hW0] at hMF
    simp at hMF
    omega
  have hterm : ∀ p ∈ W.offDiag, 2 * S.card * W.card ^ 2 *
      (S.filter (fun r => R p.1 r ∧ R p.2 r)).card + 1 ≤ M ^ 2 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hp
    have := hne' p.1 h1 p.2 h2 h3
    omega
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hsum
  have hoff : W.offDiag.card ≤ W.card ^ 2 := by
    rw [offDiag_card, sq]
    omega
  have h2 : 2 * S.card * (∑ p ∈ W.offDiag, (S.filter (fun r => R p.1 r ∧ R p.2 r)).card) + 1 ≤
      M ^ 2 := by
    have hw2 : 0 < W.card ^ 2 := by positivity
    have h3 : 2 * S.card * W.card ^ 2 *
        (∑ p ∈ W.offDiag, (S.filter (fun r => R p.1 r ∧ R p.2 r)).card) < W.card ^ 2 * M ^ 2 := by
      rcases Nat.eq_zero_or_pos W.offDiag.card with ho | ho
      · rw [card_eq_zero.mp ho, sum_empty, mul_zero]
        have : 0 < M ^ 2 := by positivity
        positivity
      · have := Nat.mul_le_mul_right (M ^ 2) hoff
        omega
    have h4 : 2 * S.card * (∑ p ∈ W.offDiag, (S.filter (fun r => R p.1 r ∧ R p.2 r)).card) *
        W.card ^ 2 < M ^ 2 * W.card ^ 2 := by
      calc 2 * S.card * (∑ p ∈ W.offDiag, (S.filter (fun r => R p.1 r ∧ R p.2 r)).card) *
            W.card ^ 2
          = 2 * S.card * W.card ^ 2 *
            (∑ p ∈ W.offDiag, (S.filter (fun r => R p.1 r ∧ R p.2 r)).card) := by ring
        _ < W.card ^ 2 * M ^ 2 := h3
        _ = M ^ 2 * W.card ^ 2 := by ring
    have := Nat.lt_of_mul_lt_mul_right h4
    omega
  rw [hsq] at hCS
  have h5 := Nat.mul_le_mul_right (∑ r ∈ S, (W.filter (fun q => R q r)).card) hS
  have h6 := Nat.mul_le_mul_right (∑ r ∈ S, (W.filter (fun q => R q r)).card) hMF
  have h7 := Nat.mul_le_mul hMF hMF
  nlinarith

end OMAStepE101PopularPair

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1.H2 := by
  intro Sstar U W M _ hS2 hM f hMF hCS
  exact OMAStepE101PopularPair.pair_count Sstar W
    (fun q r => q ≠ r ∧ ∃ u ∈ U, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 ∧
      r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1) M hM hS2 hMF hCS
