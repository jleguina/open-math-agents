import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2.H2.R1.H2: for a unitary perfect n with 3 | n, write
-- n = 3 ^ e m with 3 not dividing m and s for the product of 1 + p ^ v_p(m) over the primes of m;
-- then s < 2 m and s = 3 ^ e (2 m - s). First the product formula for the unitary divisor sum: the
-- proper unitary divisors together with n are the unitary divisors d (d | n, gcd(d, n / d) = 1), and
-- S -> u(S), the product of the p ^ v_p(n) over p in S, is a bijection from the subsets of the prime
-- factors onto them (inverse d -> primeFactors d), so their sum is the product of 1 + p ^ v_p(n),
-- which equals 2 n. The prime factors of n are 3 and those of m, with v_p(n) = v_p(m) for p in m, so
-- (1 + 3 ^ e) s = 2 n = 3 ^ e (2 m), that is s + 3 ^ e s = 3 ^ e (2 m), which gives s < 2 m (as
-- m > 0) and s = 3 ^ e (2 m - s).

namespace OMAStepE1052Unique

open Finset

/-- The unitary divisor of `n` attached to a set of its prime factors. -/
def ud (n : ℕ) (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

theorem ud_ne_zero (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) : ud n S ≠ 0 :=
  prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero)

theorem ud_factorization (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (ud n S).factorization q = if q ∈ S then n.factorization q else 0 := by
  unfold ud
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finset_sum_apply]
  have h : ∀ p ∈ S, (p ^ n.factorization p).factorization q =
      if p = q then n.factorization p else 0 := by
    intro p hp
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply]
  rw [sum_congr rfl h, sum_ite_eq']

theorem ud_primeFactors (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (ud n S).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, ud_factorization n S hS q]
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    have hq : q ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact hS h
    exact Finsupp.mem_support_iff.mp hq
  · exact ⟨fun h0 => absurd rfl h0, fun hq => absurd hq h⟩

theorem ud_dvd (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) : ud n S ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (ud_ne_zero n S hS) hn, Finsupp.le_def]
  intro q
  rw [ud_factorization n S hS q]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem ud_coprime (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (ud n S).Coprime (n / ud n S) := by
  have hd := ud_dvd n hn S hS
  have h0 := ud_ne_zero n S hS
  have hm0 : n / ud n S ≠ 0 := by
    intro h
    have := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at this
    exact hn this.symm
  apply Nat.coprime_of_dvd
  intro k hk hk1 hk2
  have hkS : k ∈ S := by
    rw [← ud_primeFactors n S hS]
    exact Nat.mem_primeFactors.mpr ⟨hk, hk1, h0⟩
  have h1 := (Nat.Prime.dvd_iff_one_le_factorization hk hm0).mp hk2
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, ud_factorization n S hS k, if_pos hkS,
    Nat.sub_self] at h1
  omega

theorem ud_of_unitary (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hcop : d.Coprime (n / d)) :
    ud n d.primeFactors = d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn (zero_dvd_iff.mp hd)
  have hm0 : n / d ≠ 0 := by
    intro h
    have := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at this
    exact hn this.symm
  have hfac : n.factorization = d.factorization + (n / d).factorization := by
    rw [← Nat.factorization_mul hd0 hm0, Nat.mul_div_cancel' hd]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  unfold ud
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hnd : ¬ p ∣ n / d := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp', hpd, h⟩) hcop
  rw [hfac, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

theorem main (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hins : (Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    unfold Erdos1052.properUnitaryDivisors
    ext d
    simp only [mem_filter, mem_Icc, mem_insert, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Nat.lt_or_ge d n with h | h
      · exact Or.inr ⟨⟨h1, h⟩, h3⟩
      · exact Or.inl (le_antisymm h2 h)
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · refine ⟨⟨hn, le_rfl⟩, dvd_refl _, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right _
      · exact ⟨⟨h1, h2.le⟩, h3⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    unfold Erdos1052.properUnitaryDivisors
    simp
  have hU : (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n =
      ∑ d ∈ (Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    rw [hins, sum_insert hnot, add_comm]
  rw [hU, prod_one_add]
  symm
  refine sum_nbij' (fun S => ud n S) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := mem_powerset.mp hS
    have hd := ud_dvd n hn0 S hS'
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ud_ne_zero n S hS'),
      Nat.le_of_dvd hn hd⟩, hd, ud_coprime n hn0 S hS'⟩
  · intro d hd
    obtain ⟨_, hdn, _⟩ := mem_filter.mp hd
    exact mem_powerset.mpr (Nat.primeFactors_mono hdn hn0)
  · intro S hS
    exact ud_primeFactors n S (mem_powerset.mp hS)
  · intro d hd
    obtain ⟨_, hdn, hcop⟩ := mem_filter.mp hd
    exact ud_of_unitary n d hn0 hdn hcop
  · intro S _
    rfl

theorem split3 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∣ n) :
    ¬ 3 ∣ n / 3 ^ n.factorization 3 ∧
    (∏ p ∈ (n / 3 ^ n.factorization 3).primeFactors,
      (1 + p ^ (n / 3 ^ n.factorization 3).factorization p)) < 2 * (n / 3 ^ n.factorization 3) ∧
    (∏ p ∈ (n / 3 ^ n.factorization 3).primeFactors,
      (1 + p ^ (n / 3 ^ n.factorization 3).factorization p)) =
      3 ^ n.factorization 3 * (2 * (n / 3 ^ n.factorization 3) -
        ∏ p ∈ (n / 3 ^ n.factorization 3).primeFactors,
          (1 + p ^ (n / 3 ^ n.factorization 3).factorization p)) := by
  obtain ⟨hsum, hpos⟩ := hn
  have h := main n hpos
  rw [hsum] at h
  have hn0 : n ≠ 0 := hpos.ne'
  have hnm : 3 ^ n.factorization 3 * (n / 3 ^ n.factorization 3) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 3
  set e := n.factorization 3 with he
  set m := n / 3 ^ e with hm
  set s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) with hs
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnm
    exact hn0 hnm.symm
  have h3m : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn0
  have he0 : e ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hn0).mp h3
    omega
  have h3notin : 3 ∉ m.primeFactors := fun h => h3m (Nat.dvd_of_mem_primeFactors h)
  have hpf : n.primeFactors = insert 3 m.primeFactors := by
    rw [← hnm, Nat.primeFactors_mul (pow_ne_zero _ (by norm_num)) hm0,
      Nat.primeFactors_prime_pow he0 Nat.prime_three]
    rfl
  have hfac : ∀ p ∈ m.primeFactors, n.factorization p = m.factorization p := by
    intro p hp
    have hp3 : p ≠ 3 := fun h => h3notin (h ▸ hp)
    rw [← hnm, Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hm0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_apply, if_neg (Ne.symm hp3),
      zero_add]
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = (1 + 3 ^ e) * s := by
    rw [hpf, prod_insert h3notin, hs]
    congr 1
    exact prod_congr rfl (fun p hp => by rw [hfac p hp])
  have key : s + 3 ^ e * s = 3 ^ e * (2 * m) := by
    calc s + 3 ^ e * s = (1 + 3 ^ e) * s := by ring
      _ = n + n := by rw [← hprod, h]
      _ = 3 ^ e * m + 3 ^ e * m := by rw [hnm]
      _ = 3 ^ e * (2 * m) := by ring
  have hlt : s < 2 * m := by
    by_contra hge
    push_neg at hge
    have := Nat.mul_le_mul_left (3 ^ e) hge
    omega
  refine ⟨h3m, hlt, ?_⟩
  rw [mul_tsub]
  omega

end OMAStepE1052Unique

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1.H2 := by
  intro n hn h3
  exact OMAStepE1052Unique.split3 n hn h3
