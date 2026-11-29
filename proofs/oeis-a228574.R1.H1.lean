import OMAReductions.R_oeis_a228574_R1
import Mathlib

-- Step oeis-a228574.R1.H1: a(2n - 1) = 0 for n > 0. The matrix has size m = 4n - 2, and its entry (i, j)
-- (indices from 1) is nonzero only if i + j ≡ 1 (mod 4). So the n rows i ≡ 1 (mod 4) vanish outside the
-- n - 1 columns j ≡ 0 (mod 4). In every term of the permutation expansion one of these n rows is sent to
-- a column outside those n - 1, so every term is zero.

namespace OMAa228574H1

/-- If the rows in `S` vanish outside the columns in `T` and `T` has fewer elements than `S`, every
term of the permutation expansion has a zero factor, so the determinant is zero. -/
theorem det_eq_zero_of_rows {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (S T : Finset (Fin m))
    (hST : T.card < S.card) (hz : ∀ i ∈ S, ∀ j, j ∉ T → M i j = 0) : M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi, hσ⟩ : ∃ i ∈ S, σ.symm i ∉ T := by
    by_contra h
    push Not at h
    have := Finset.card_le_card_of_injOn (fun i => σ.symm i) (fun i hi => h i hi)
      (fun a _ b _ hab => σ.symm.injective hab)
    omega
  have h0 : ∏ k, M (σ k) k = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
    rw [Equiv.apply_symm_apply]
    exact hz i hi _ hσ
  rw [h0, smul_zero]

/-- The rows `4 k` (0-based), that is the rows `i ≡ 1 (mod 4)` of the OEIS matrix. -/
def fS (n : ℕ) : Fin n ↪ Fin (2 * (2 * n - 1)) :=
  ⟨fun k => ⟨4 * k.val, by have := k.isLt; omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)⟩

/-- The columns `4 k + 3` (0-based), that is the columns `j ≡ 0 (mod 4)` of the OEIS matrix. -/
def fT (n : ℕ) : Fin (n - 1) ↪ Fin (2 * (2 * n - 1)) :=
  ⟨fun k => ⟨4 * k.val + 3, by have := k.isLt; omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)⟩

theorem fS_val (n : ℕ) (k : Fin n) : (fS n k).val = 4 * k.val := rfl

theorem fT_val (n : ℕ) (k : Fin (n - 1)) : (fT n k).val = 4 * k.val + 3 := rfl

end OMAa228574H1

open OMAa228574H1 in
theorem OMA.solution : OMA.R_oeis_a228574_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a228574.a
  apply det_eq_zero_of_rows _ (Finset.univ.map (fS n)) (Finset.univ.map (fT n))
  · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  · intro i hi j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
    rw [Matrix.of_apply, if_neg]
    rintro ⟨-, h4⟩
    rw [fS_val] at h4
    apply hj
    have hj' := j.isLt
    exact Finset.mem_map.2 ⟨⟨j.val / 4, by omega⟩, Finset.mem_univ _,
      Fin.ext (by simp only [fT_val]; omega)⟩
