import OMAReductions.R_arxiv_2611_17855_R1_H1_R1
import Mathlib

/-!
# Step arxiv-2611.17855.R1.H1.R1.H1: the determinant obstructions for regular antipodal planes

A formalization of the determinant conditions of S. Adriaensen, J. Bamberg and J. Williford, On
configurations that are nearly generalised polygons (arXiv:2611.17855), Section 2.1: Corollary 2.3
(`s + 1` is a square for `s ≡ 0, 3 (mod 4)`) and the determinant computation that follows it
(`s - 1` is a square for `s ≡ 1, 2 (mod 4)`, the Bruck-Ryser-Chowla condition for the biplane).

With `v = (s^2 + s + 2) / 2`, the matrix `W` of the statement has `W Wᵀ = (s + 1) I`, so
`det(W)^2 = (s + 1)^v`; its absolute matrix `B` has `B Bᵀ = (s - 1) I + 2 J`, and the matrix
determinant lemma gives `det(B)^2 = (s - 1)^(v - 1) (s - 1 + 2 v) = (s - 1)^(v - 1) (s + 1)^2`. An
integer square equal to an odd power of `a > 0` times a nonzero square makes `a` a square
(`isSquare_of_sq_eq`); `v` is odd exactly when `s ≡ 0, 3 (mod 4)` (`v_parity`).
-/

namespace OMA.Payne

open Matrix

/-- If `x^2 = a^n c^2` with `n` odd, `a > 0` and `c ≠ 0`, then `a` is a square. -/
theorem isSquare_of_sq_eq {a x c : ℤ} {n : ℕ} (hn : Odd n) (ha : 0 < a) (hc : c ≠ 0)
    (h : x ^ 2 = a ^ n * c ^ 2) : IsSquare a := by
  obtain ⟨t, rfl⟩ := hn
  have he : a ^ t * c ≠ 0 := mul_ne_zero (pow_ne_zero _ ha.ne') hc
  have h2 : x ^ 2 = a * (a ^ t * c) ^ 2 := by rw [h]; ring
  have hd : (a ^ t * c) ^ 2 ∣ x ^ 2 := ⟨a, by rw [h2]; ring⟩
  obtain ⟨d, hd⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hd
  refine ⟨d, ?_⟩
  rw [hd] at h2
  have h3 : (a ^ t * c) ^ 2 * (d * d) = (a ^ t * c) ^ 2 * a := by linear_combination h2
  exact (mul_left_cancel₀ (pow_ne_zero 2 he) h3).symm

theorem natSquare {m : ℕ} (h : IsSquare (m : ℤ)) : IsSquare m := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r.natAbs, ?_⟩
  have : ((r.natAbs * r.natAbs : ℕ) : ℤ) = r * r := Int.natAbs_mul_self
  exact_mod_cast hr.trans this.symm

/-- `det (a I + b J) = a^(v - 1) (a + v b)` for `a ≠ 0` and `v ≥ 1`. -/
theorem det_aI_bJ (v : ℕ) (hv : 1 ≤ v) (a b : ℤ) (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin v) (Fin v) ℤ) + b • Matrix.of (fun _ _ => (1 : ℤ))).det =
      a ^ (v - 1) * (a + v * b) := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have key : (Int.castRingHom ℚ).mapMatrix
      (a • (1 : Matrix (Fin v) (Fin v) ℤ) + b • Matrix.of (fun _ _ => (1 : ℤ))) =
      (a : ℚ) • (1 + replicateCol Unit (fun _ : Fin v => (b : ℚ) / a) *
        replicateRow Unit (fun _ : Fin v => (1 : ℚ))) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, mul_one]
    split_ifs <;> simp <;> field_simp
  have h1 := RingHom.map_det (Int.castRingHom ℚ)
    (a • (1 : Matrix (Fin v) (Fin v) ℤ) + b • Matrix.of (fun _ _ => (1 : ℤ)))
  rw [key, det_smul, det_one_add_replicateCol_mul_replicateRow] at h1
  have hdot : (fun _ : Fin v => (1 : ℚ)) ⬝ᵥ (fun _ : Fin v => (b : ℚ) / a) = v * ((b : ℚ) / a) := by
    rw [dotProduct]
    simp
  rw [hdot, Fintype.card_fin, eq_intCast] at h1
  have h2 : ((a ^ (v - 1) * (a + v * b) : ℤ) : ℚ) = (a : ℚ) ^ v * (1 + v * ((b : ℚ) / a)) := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    push_cast
    field_simp
    ring
  exact_mod_cast h1.trans h2.symm

theorem v_parity (s : ℕ) :
    ((s % 4 = 0 ∨ s % 4 = 3) → (s ^ 2 + s + 2) / 2 % 2 = 1) ∧
    ((s % 4 = 1 ∨ s % 4 = 2) → (s ^ 2 + s + 2) / 2 % 2 = 0) := by
  have h : (s ^ 2 + s + 2) % 4 = ((s % 4) ^ 2 + s % 4 + 2) % 4 := by
    simp [Nat.add_mod, Nat.pow_mod]
  have hs : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  constructor
  · rintro (h0 | h0) <;> rw [h0] at h <;> norm_num at h <;> omega
  · rintro (h0 | h0) <;> rw [h0] at h <;> norm_num at h <;> omega

end OMA.Payne

open OMA.Payne Matrix in
theorem OMA.solution : OMA.R_arxiv_2611_17855_R1_H1_R1.H1 := by
  intro s hs hP
  unfold OMA.S_arxiv_2611_17855.HasAntipodalPlane at hP
  generalize hn : OMA.S_arxiv_2611_17855.antipodalPairCount s = n at hP
  obtain ⟨W, hent, horth, hbal⟩ := hP
  have hn2 : 2 * n = s ^ 2 + s + 2 := by
    rw [← hn, OMA.S_arxiv_2611_17855.antipodalPairCount]
    have : 2 ∣ s ^ 2 + s + 2 := by
      have : Even (s * (s + 1)) := Nat.even_mul_succ_self s
      obtain ⟨t, ht⟩ := this
      exact ⟨t + 1, by nlinarith⟩
    omega
  have hn1 : 1 ≤ n := by nlinarith
  -- the weighing matrix
  have hWW : W * Wᵀ = ((s : ℤ) + 1) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [horth i j]
    split_ifs <;> simp
  have hdetW : W.det ^ 2 = ((s : ℤ) + 1) ^ n := by
    have := congrArg Matrix.det hWW
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at this
    rw [sq]
    exact this
  -- the biplane incidence matrix
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => W i k ^ 2
  have hBB : B * Bᵀ = ((s : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ) +
      (2 : ℤ) • Matrix.of (fun _ _ => (1 : ℤ)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [B, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [hbal i j]
    split_ifs <;> ring
  have hdetB : B.det ^ 2 = ((s : ℤ) - 1) ^ (n - 1) * ((s : ℤ) + 1) ^ 2 := by
    have := congrArg Matrix.det hBB
    have hs1 : (s : ℤ) - 1 ≠ 0 := by
      have h4' : (4 : ℤ) ≤ s := by exact_mod_cast hs
      omega
    rw [Matrix.det_mul, Matrix.det_transpose, det_aI_bJ n hn1 ((s : ℤ) - 1) 2 hs1] at this
    rw [sq, this]
    congr 1
    have h2n : (2 * n : ℤ) = (s : ℤ) ^ 2 + s + 2 := by exact_mod_cast hn2
    linear_combination h2n
  obtain ⟨hodd, heven⟩ := v_parity s
  have hnv : n = (s ^ 2 + s + 2) / 2 := by omega
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · have hno : Odd n := Nat.odd_iff.mpr (by rw [hnv]; exact hodd h4)
    refine natSquare ?_
    push_cast
    exact isSquare_of_sq_eq hno (by positivity) one_ne_zero (by rw [hdetW]; ring)
  · have hne : Even n := Nat.even_iff.mpr (by rw [hnv]; exact heven h4)
    have hno : Odd (n - 1) := by
      obtain ⟨t, ht⟩ := hne
      exact ⟨t - 1, by omega⟩
    refine natSquare ?_
    have hc : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    rw [hc]
    have hpos : (0 : ℤ) < (s : ℤ) - 1 := by
      have h4' : (4 : ℤ) ≤ s := by exact_mod_cast hs
      omega
    exact isSquare_of_sq_eq hno hpos (by positivity) hdetB
