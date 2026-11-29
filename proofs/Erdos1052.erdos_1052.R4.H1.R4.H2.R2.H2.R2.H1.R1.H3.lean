import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2.H1.R1.H3: a list of positive numbers satisfying P
-- has length at most (number of breaks + 1) A, where a break is a consecutive pair (x, y) with
-- x + 1 != 2 y and A bounds every run 1 + 2 ^ i b (i < k) inside P. A maximal run without breaks
-- x_0, ..., x_(m-1) has x_j - 1 = 2 (x_(j+1) - 1), so with b = x_(m-1) - 1 its entries are
-- 1 + 2 ^ i b for i < m, all in P, hence m <= A. Induction on the list: the length is at most
-- breaks * A plus the length of the initial run, and the initial run has length at most A.

namespace OMAStepE1052Runs

/-- Length of the initial run of `l`, where consecutive entries satisfy `x + 1 = 2 * y`. -/
def run : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | x :: y :: rest => if x + 1 = 2 * y then run (y :: rest) + 1 else 1

/-- Number of consecutive pairs `(x, y)` with `x + 1 ≠ 2 * y`. -/
def breaks (l : List ℕ) : ℕ := ((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length

theorem breaks_cons_cons (x y : ℕ) (rest : List ℕ) :
    breaks (x :: y :: rest) = (if x + 1 = 2 * y then 0 else 1) + breaks (y :: rest) := by
  unfold breaks
  rw [List.tail_cons, List.tail_cons, List.zip_cons_cons, List.filter_cons]
  by_cases h : x + 1 = 2 * y
  · simp [h]
  · simp [h, Nat.add_comm]

theorem breaks_single (x : ℕ) : breaks [x] = 0 := by
  simp [breaks]

theorem run_pos (x : ℕ) : ∀ rest : List ℕ, 1 ≤ run (x :: rest)
  | [] => by simp [run]
  | y :: rest => by
      simp only [run]
      split_ifs <;> omega

theorem run_spec (P : ℕ → Prop) : ∀ (x : ℕ) (rest : List ℕ), (∀ p ∈ x :: rest, 0 < p ∧ P p) →
    ∃ b, x = 1 + 2 ^ (run (x :: rest) - 1) * b ∧ ∀ i < run (x :: rest), P (1 + 2 ^ i * b)
  | x, [], h => by
      have hx := h x (List.mem_cons_self)
      refine ⟨x - 1, ?_, ?_⟩
      · simp only [run]
        rw [Nat.sub_self, pow_zero, one_mul]
        omega
      · intro i hi
        simp only [run] at hi
        have hi0 : i = 0 := by omega
        rw [hi0, pow_zero, one_mul, show 1 + (x - 1) = x by omega]
        exact hx.2
  | x, y :: rest, h => by
      have hx := h x (List.mem_cons_self)
      by_cases hxy : x + 1 = 2 * y
      · obtain ⟨b, hb1, hb2⟩ := run_spec P y rest (fun p hp => h p (List.mem_cons_of_mem x hp))
        have hr : run (x :: y :: rest) = run (y :: rest) + 1 := by
          simp only [run]
          rw [if_pos hxy]
        obtain ⟨r, hr'⟩ : ∃ r, run (y :: rest) = r + 1 :=
          ⟨run (y :: rest) - 1, by have := run_pos y rest; omega⟩
        rw [hr', Nat.add_sub_cancel] at hb1
        have hxb : x = 1 + 2 ^ (r + 1) * b := by
          rw [pow_succ, mul_comm (2 ^ r) 2, mul_assoc]
          omega
        refine ⟨b, ?_, ?_⟩
        · rw [hr, hr', Nat.add_sub_cancel]
          exact hxb
        · intro i hi
          rw [hr, hr'] at hi
          rcases Nat.lt_or_ge i (r + 1) with h1 | h1
          · exact hb2 i (by omega)
          · have hi' : i = r + 1 := by omega
            rw [hi', ← hxb]
            exact hx.2
      · have hr : run (x :: y :: rest) = 1 := by
          simp only [run]
          rw [if_neg hxy]
        refine ⟨x - 1, ?_, ?_⟩
        · rw [hr, Nat.sub_self, pow_zero, one_mul]
          omega
        · intro i hi
          rw [hr] at hi
          have hi0 : i = 0 := by omega
          rw [hi0, pow_zero, one_mul, show 1 + (x - 1) = x by omega]
          exact hx.2

theorem run_le (P : ℕ → Prop) (A : ℕ) (hA : ∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A)
    (x : ℕ) (rest : List ℕ) (h : ∀ p ∈ x :: rest, 0 < p ∧ P p) : run (x :: rest) ≤ A := by
  obtain ⟨b, _, hb⟩ := run_spec P x rest h
  exact hA b _ hb

theorem len_bound (P : ℕ → Prop) (A : ℕ) (hA : ∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A) :
    ∀ (x : ℕ) (rest : List ℕ), (∀ p ∈ x :: rest, 0 < p ∧ P p) →
      (x :: rest).length ≤ breaks (x :: rest) * A + run (x :: rest)
  | x, [], _ => by simp [breaks, run]
  | x, y :: rest, h => by
      have h' : ∀ p ∈ y :: rest, 0 < p ∧ P p := fun p hp => h p (List.mem_cons_of_mem x hp)
      have ih := len_bound P A hA y rest h'
      have hrun := run_le P A hA y rest h'
      rw [breaks_cons_cons, List.length_cons]
      by_cases hxy : x + 1 = 2 * y
      · have hr : run (x :: y :: rest) = run (y :: rest) + 1 := by
          simp only [run]
          rw [if_pos hxy]
        rw [if_pos hxy, hr, zero_add]
        omega
      · have hr : run (x :: y :: rest) = 1 := by
          simp only [run]
          rw [if_neg hxy]
        rw [if_neg hxy, hr, add_mul, one_mul]
        omega

theorem main (P : ℕ → Prop) (A : ℕ) (hA : ∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A)
    (l : List ℕ) (hl : ∀ p ∈ l, 0 < p ∧ P p) : l.length ≤ (breaks l + 1) * A := by
  cases l with
  | nil => simp
  | cons x rest =>
      have h1 := len_bound P A hA x rest hl
      have h2 := run_le P A hA x rest hl
      rw [add_mul, one_mul]
      omega

end OMAStepE1052Runs

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1.H3 := by
  intro P A hA l hl
  exact OMAStepE1052Runs.main P A hA l hl
