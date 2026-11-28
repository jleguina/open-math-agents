import OMAStatements.S_oeis_a206912

namespace OMA.S_oeis_a206912

lemma log_le_H (j : ℕ) : Real.log ((j : ℝ) + 1) ≤ (harmonic j : ℝ) := by
  have := log_add_one_le_harmonic j
  push_cast at this
  exact this

lemma H_succ (j : ℕ) : (harmonic (j + 1) : ℝ) = harmonic j + 1 / ((j : ℝ) + 1) := by
  rw [harmonic_succ]
  push_cast
  ring

lemma H_le_add (i d : ℕ) : (harmonic i : ℝ) ≤ harmonic (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, H_succ]
    have : (0 : ℝ) < 1 / (((i + d : ℕ) : ℝ) + 1) := by positivity
    linarith

lemma H_gap {i j : ℕ} (h : i < j) : (harmonic i : ℝ) + 1 / ((i : ℝ) + 1) ≤ harmonic j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have := H_le_add (i + 1) d
  rw [H_succ] at this
  rwa [show i + 1 + d = i + d + 1 by ring] at this

lemma log_step (n : ℕ) :
    Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [← Real.log_div h2.ne' h1.ne']
  have hne : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq h1.ne']
    linarith
  have := Real.log_lt_sub_one_of_pos (div_pos h2 h1) hne
  have e : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
    rw [div_sub_one h1.ne']
    congr 1
    ring
  linarith

theorem conjecture : ∀ n : ℕ, 1 ≤ n → a (n + 1) = a n + 1 ∨ a (n + 1) = a n + 2 := by
  intro n _
  set A := {j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log ((n : ℝ) + 1)} with hA
  set B := {j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log ((n : ℝ) + 2)} with hB
  have ha : a n = n + A.ncard := rfl
  have ha1 : a (n + 1) = n + 1 + B.ncard := by
    have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
      push_cast
      ring
    unfold a
    rw [e]
  have hlog : Real.log ((n : ℝ) + 1) < Real.log ((n : ℝ) + 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hsub : A ⊆ B := fun j ⟨h1, h2⟩ => ⟨h1, lt_trans h2 hlog⟩
  have hBfin : B.Finite := by
    apply (Finset.finite_toSet (Finset.Icc 1 (n + 1))).subset
    rintro j ⟨h1, h2⟩
    have hlt : Real.log ((j : ℝ) + 1) < Real.log ((n : ℝ) + 2) := lt_of_le_of_lt (log_le_H j) h2
    rw [Real.log_lt_log_iff (by positivity) (by positivity)] at hlt
    have hj : j < n + 1 := by exact_mod_cast (by linarith : (j : ℝ) < n + 1)
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
  have key : ∀ i j, i ∈ B \ A → j ∈ B \ A → i < j → False := by
    rintro i j ⟨⟨hi1, _⟩, hiA⟩ ⟨⟨_, hjB⟩, _⟩ hij
    have hiA' : Real.log ((n : ℝ) + 1) ≤ harmonic i := by
      by_contra hc
      exact hiA ⟨hi1, lt_of_not_ge hc⟩
    have hgap := H_gap hij
    have hstep := log_step n
    have h1 : 1 / ((i : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by linarith
    have h2 : n < i := by
      by_contra hc
      have hin : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1)
        (by linarith : (i : ℝ) + 1 ≤ (n : ℝ) + 1)
      linarith
    have hj : (n : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : n + 2 ≤ j)
    have hHj := log_le_H j
    have : Real.log ((n : ℝ) + 2) < Real.log ((j : ℝ) + 1) :=
      Real.log_lt_log (by positivity) (by linarith)
    linarith
  have hdiff : (B \ A).ncard ≤ 1 := by
    rw [Set.ncard_le_one (hBfin.subset Set.sdiff_subset)]
    intro x hx y hy
    rcases lt_trichotomy x y with h | h | h
    · exact (key x y hx hy h).elim
    · exact h
    · exact (key y x hy hx h).elim
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub hBfin
  rw [ha1, ha]
  omega

end OMA.S_oeis_a206912

theorem OMA.solution : type_of% @OMA.S_oeis_a206912.main :=
  OMA.S_oeis_a206912.conjecture
