import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H2: if p | n - i with 2 i < p and p divides
-- C(2 q, q) for q = (n - i) / p, then p | C(2 n, n). By Kummer's theorem (Nat.factorization_choose'),
-- v_p(C(2 m, m)) counts the j in [1, b) with p ^ j <= 2 (m mod p ^ j). For n = p q + i with 2 i < p,
-- n mod p ^ (j + 1) = i + p (q mod p ^ j), so the condition at j + 1 for n is equivalent to the one
-- at j for q, and the condition at 1 fails for n; hence j -> j - 1 is a bijection between the index
-- sets and v_p(C(2 n, n)) = v_p(C(2 q, q)) >= 1.

namespace OMAStepE396Kummer

open Finset

theorem cb_fact (p m b : ℕ) (hp : p.Prime) (hb : Nat.log p (m + m) < b) :
    (Nat.centralBinom m).factorization p =
      ((Ico 1 b).filter (fun j => p ^ j ≤ m % p ^ j + m % p ^ j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.factorization_choose' hp hb

theorem mod_shift (p q i j : ℕ) (hp : 0 < p) (hi : i < p) :
    (p * q + i) % p ^ (j + 1) = i + p * (q % p ^ j) := by
  rw [pow_succ', Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div hp,
    Nat.div_eq_of_lt hi, add_zero]

theorem cond_shift (p q i j : ℕ) (hp : 0 < p) (hi : 2 * i < p) :
    p ^ (j + 1) ≤ (p * q + i) % p ^ (j + 1) + (p * q + i) % p ^ (j + 1) ↔
      p ^ j ≤ q % p ^ j + q % p ^ j := by
  rw [mod_shift p q i j hp (by omega), pow_succ']
  constructor
  · intro h
    by_contra h'
    have h2 : p * (q % p ^ j + q % p ^ j + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p (by omega)
    nlinarith
  · intro h
    have h2 : p * p ^ j ≤ p * (q % p ^ j + q % p ^ j) := Nat.mul_le_mul_left p h
    nlinarith

theorem part1 (p q i : ℕ) (hp : p.Prime) (hi : 2 * i < p) :
    (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p := by
  have hp0 := hp.pos
  have hqm : q + q ≤ (p * q + i) + (p * q + i) := by nlinarith [hp.two_le]
  obtain ⟨B, hB1, hB2⟩ : ∃ B, Nat.log p ((p * q + i) + (p * q + i)) < B + 1 ∧
      Nat.log p (q + q) < B :=
    ⟨Nat.log p ((p * q + i) + (p * q + i)) + 1, by omega,
      lt_of_le_of_lt (Nat.log_mono_right hqm) (Nat.lt_succ_self _)⟩
  rw [cb_fact p (p * q + i) (B + 1) hp hB1, cb_fact p q B hp hB2]
  refine card_nbij' (fun j => j - 1) (fun j => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_filter, mem_Ico] at hj ⊢
    obtain ⟨⟨hja, hjb⟩, hj2⟩ := hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hq := (cond_shift p q i j' hp0 hi).mp hj2
    have hj' : j' ≠ 0 := by
      rintro rfl
      rw [pow_zero, Nat.mod_one] at hq
      omega
    rw [Nat.add_sub_cancel]
    exact ⟨⟨by omega, by omega⟩, hq⟩
  · intro j hj
    simp only [mem_coe, mem_filter, mem_Ico] at hj ⊢
    obtain ⟨⟨hja, hjb⟩, hj2⟩ := hj
    exact ⟨⟨by omega, by omega⟩, (cond_shift p q i j hp0 hi).mpr hj2⟩
  · intro j hj
    simp only [mem_coe, mem_filter, mem_Ico] at hj
    show j - 1 + 1 = j
    omega
  · intro j _
    show j + 1 - 1 = j
    omega

theorem lift (p n i : ℕ) (hp : p.Prime) (hi : 2 * i < p) (hin : i ≤ n) (hdvd : p ∣ n - i)
    (hq : p ∣ ((n - i) / p).centralBinom) : p ∣ n.centralBinom := by
  obtain ⟨q, hq'⟩ := hdvd
  have hn : n = p * q + i := by omega
  have hqd : (n - i) / p = q := by
    rw [hq', Nat.mul_div_cancel_left q hp.pos]
  rw [hqd] at hq
  have h1 := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hq
  rw [hn]
  refine (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr ?_
  rw [part1 p q i hp hi]
  exact h1

end OMAStepE396Kummer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n i hp hi hin hdvd hq
  exact OMAStepE396Kummer.lift p n i hp hi hin hdvd hq
