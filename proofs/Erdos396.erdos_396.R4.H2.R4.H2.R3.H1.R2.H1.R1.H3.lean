import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R4.H2.R3.H1.R2.H1.R1.H3: if p | x + d with 0 < d and 2 d < p, and some
-- k >= 2 has p ^ k <= 2 (x mod p ^ k), then p ^ 2 | C(2 x, x). By Kummer's theorem
-- (Nat.factorization_choose'), v_p(C(2 x, x)) counts the j >= 1 with p ^ j <= 2 (x mod p ^ j). Here
-- x mod p = p - d, as p | x + d and d < p, and 2 (p - d) >= p since 2 d < p, so j = 1 counts; j = k
-- counts by assumption, so the valuation is at least 2.

namespace OMAStepE396SquareKummer

open Finset

theorem cb_fact (p m b : ℕ) (hp : p.Prime) (hb : Nat.log p (m + m) < b) :
    (Nat.centralBinom m).factorization p =
      ((Ico 1 b).filter (fun j => p ^ j ≤ m % p ^ j + m % p ^ j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.factorization_choose' hp hb

theorem main (x d p : ℕ) (hp : p.Prime) (hd : 0 < d) (hdp : 2 * d < p) (hdvd : p ∣ x + d)
    (k : ℕ) (hk : 2 ≤ k) (hkx : p ^ k ≤ 2 * (x % p ^ k)) : p ^ 2 ∣ x.centralBinom := by
  have hmod : x % p = p - d := by
    have h0 : (x + d) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < p)] at h0
    have hlt := Nat.mod_lt x hp.pos
    rcases Nat.lt_or_ge (x % p + d) p with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h0
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h0
      omega
  obtain ⟨B, hB1, hB2⟩ : ∃ B, Nat.log p (x + x) < B ∧ k < B :=
    ⟨max k (Nat.log p (x + x)) + 1, Nat.lt_succ_of_le (le_max_right _ _),
      Nat.lt_succ_of_le (le_max_left _ _)⟩
  have hsub : ({1, k} : Finset ℕ) ⊆
      (Ico 1 B).filter (fun j => p ^ j ≤ x % p ^ j + x % p ^ j) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · refine mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
      rw [pow_one, hmod]
      omega
    · rw [mem_singleton] at hj
      subst hj
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hB2⟩, by omega⟩
  have hcard := card_le_card hsub
  rw [card_pair (by omega : (1 : ℕ) ≠ k), ← cb_fact p x B hp hB1] at hcard
  exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero x)).mpr hcard

end OMAStepE396SquareKummer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1.H3 := by
  intro x d p hp hd hdp hdvd hk
  obtain ⟨k, hk2, hkx⟩ := hk
  exact OMAStepE396SquareKummer.main x d p hp hd hdp hdvd k hk2 hkx
