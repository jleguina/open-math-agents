import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R4.H2.R3.H2.R1.H2: t <= 2 ^ W 2 t for every W that vanishes at 1,
-- is additive on products of positive numbers, has W r 2 = [r = 2] and satisfies
-- W r p = [p = r] + W r (1 + p) for primes p >= 3. Strong induction on t: t = 0 and t = 1 are
-- immediate and W 2 2 = 1. For a prime t = 2 k + 1 >= 3, W 2 t = W 2 (2 (k + 1)) = 1 + W 2 (k + 1),
-- so 2 ^ W 2 t = 2 * 2 ^ W 2 (k + 1) >= 2 (k + 1) > t by the hypothesis for k + 1 < t. A composite
-- t = a b with 2 <= a < t has b < t as well, and 2 ^ W 2 t = 2 ^ W 2 a * 2 ^ W 2 b >= a b = t.

namespace OMAStepE1052Weight

theorem bound (W : ℕ → ℕ → ℕ) (h1 : ∀ r, W r 1 = 0)
    (hmul : ∀ r a b, 0 < a → 0 < b → W r (a * b) = W r a + W r b)
    (h2 : ∀ r, W r 2 = if r = 2 then 1 else 0)
    (hp : ∀ r p, Nat.Prime p → 3 ≤ p → W r p = (if p = r then 1 else 0) + W r (1 + p)) :
    ∀ t, t ≤ 2 ^ W 2 t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 2 with ht | ht
    · interval_cases t
      · exact Nat.zero_le _
      · simp [h1]
    · by_cases hpr : t.Prime
      · rcases hpr.eq_two_or_odd' with rfl | hodd
        · rw [h2, if_pos rfl]
          norm_num
        · obtain ⟨k, hk⟩ := hodd
          have h3 : 3 ≤ t := by omega
          have hW : W 2 t = 1 + W 2 (k + 1) := by
            rw [hp 2 t hpr h3, if_neg (by omega), zero_add, show 1 + t = 2 * (k + 1) by omega,
              hmul 2 2 (k + 1) (by norm_num) (by omega), h2, if_pos rfl]
          have hk1 := ih (k + 1) (by omega)
          rw [hW, pow_add, pow_one]
          omega
      · obtain ⟨a, ⟨b, hb⟩, ha2, hat⟩ := Nat.exists_dvd_of_not_prime2 ht hpr
        subst hb
        have hb0 : 0 < b := by
          rcases Nat.eq_zero_or_pos b with h | h
          · rw [h, mul_zero] at ht
            omega
          · exact h
        have hbt : b < a * b := by nlinarith
        rw [hmul 2 a b (by omega) hb0, pow_add]
        exact Nat.mul_le_mul (ih a hat) (ih b hbt)

end OMAStepE1052Weight

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1.H2 := by
  intro W h1 hmul h2 hp
  exact OMAStepE1052Weight.bound W h1 hmul h2 hp
