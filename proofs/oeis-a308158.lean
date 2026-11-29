import OMAStatements.S_oeis_a308158

namespace OMA.S_oeis_a308158

open PowerSeries


/-- Controls: a(0) = 0 and the entry's terms a(1..24). -/
theorem controls : (List.range 25).map a = [0, 0, 0, 1, 0, 1, 2, 3, 2, 4, 5, 7, 6, 8, 10, 13, 11,
    14, 17, 20, 18, 22, 25, 29, 27] := by
  decide

theorem sign_div (x y : ℕ) (hy : 0 < y) :
    Int.sign (((x / y : ℕ)) : ℤ) = if y ≤ x then 1 else 0 := by
  split_ifs with h
  · exact Int.sign_eq_one_of_pos (by exact_mod_cast Nat.div_pos h hy)
  · rw [Nat.div_eq_of_lt (by omega)]; rfl

/-- The triangles k <= i <= c = n - k - i with k + i > c, as pairs (k, i). -/
def tri (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (n / 3)) ×ˢ (Finset.range (n + 1))).filter
    (fun x => x.1 ≤ x.2 ∧ x.2 ≤ (n - x.1) / 2 ∧ n - x.2 - x.1 < x.2 + x.1)

/-- The weight k ([i=k] + [i=c] - [k=c]) of a triangle. -/
def wE (n : ℕ) (x : ℕ × ℕ) : ℤ :=
  ((if x.2 = x.1 then 1 else 0) + (if x.2 = n - x.2 - x.1 then 1 else 0) -
    (if x.1 = n - x.2 - x.1 then 1 else 0)) * (x.1 : ℤ)

theorem a_tri (n : ℕ) : a n = ∑ x ∈ tri n, wE n x := by
  unfold a tri
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hI : Finset.Icc k ((n - k) / 2) =
      (Finset.range (n + 1)).filter (fun i => k ≤ i ∧ i ≤ (n - k) / 2) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [hI, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  unfold wE
  by_cases h1 : k ≤ i ∧ i ≤ (n - k) / 2
  · rw [if_pos h1, sign_div _ _ (by omega)]
    by_cases h2 : n - i - k < i + k
    · rw [if_pos (show n - i - k + 1 ≤ i + k by omega),
        if_pos (show k ≤ i ∧ i ≤ (n - k) / 2 ∧ n - i - k < i + k from ⟨h1.1, h1.2, h2⟩)]
      ring
    · rw [if_neg (show ¬(n - i - k + 1 ≤ i + k) by omega),
        if_neg (show ¬(k ≤ i ∧ i ≤ (n - k) / 2 ∧ n - i - k < i + k) by omega)]
      ring
  · rw [if_neg h1, if_neg (show ¬(k ≤ i ∧ i ≤ (n - k) / 2 ∧ n - i - k < i + k) by tauto)]

/-- Indicator of the multiples of r. -/
def d0 (r u : ℕ) : ℤ := if u % r = 0 then 1 else 0

/-- u / r on the multiples of r, 0 elsewhere. -/
def d1 (r u : ℕ) : ℤ := if u % r = 0 then ((u / r : ℕ) : ℤ) else 0

/-- Indicator of 0 (the coefficients of the series 1). -/
def i0 (u : ℕ) : ℤ := if u = 0 then 1 else 0

theorem g0 (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4) : mk (d0 r) * (1 - X ^ r) = 1 := by
  ext u
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_one]
  rcases hr with rfl | rfl | rfl <;> (unfold d0; split_ifs <;> omega)

theorem g1 (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4) : mk (d1 r) * (1 - X ^ r) ^ 2 = X ^ r := by
  have h2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat C 2
  have e : mk (d1 r) * (1 - X ^ r) ^ 2 =
      mk (d1 r) - C 2 * (mk (d1 r) * X ^ r) + mk (d1 r) * X ^ (2 * r) := by
    rw [h2]; ring
  rw [e]
  ext u
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases hr with rfl | rfl | rfl <;> (unfold d1; split_ifs <;> omega)

theorem gi : mk i0 = 1 := by
  ext u
  rw [coeff_mk, coeff_one]
  rfl

theorem coeff_triple (f g h : ℕ → ℤ) (m : ℕ) :
    coeff m (mk f * mk g * mk h) = ∑ s ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (s + 1),
      f u * g (s - u) * h (m - s) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f * mk g) * coeff j (mk h)) m]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f) * coeff j (mk g)) s, Finset.sum_mul]
  simp only [coeff_mk]

/-- The weight (1 + a + b) ([p = 0] + [b = 0] - [p = b = 0]) over the triples (a, b, p), with
x^(3a + 4b + 2p). -/
noncomputable def P : PowerSeries ℤ :=
  mk (d0 3) * mk (d0 4) * mk i0 + mk (d1 3) * mk (d0 4) * mk i0 + mk (d0 3) * mk (d1 4) * mk i0 +
    mk (d0 3) * mk i0 * mk (d0 2) + mk (d1 3) * mk i0 * mk (d0 2) -
    mk (d0 3) * mk i0 * mk i0 - mk (d1 3) * mk i0 * mk i0

/-- The triples, as pairs (s, u) = (3a + 4b, 3a) with 3a + 4b + 2p = m. -/
def prodSet (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    (fun y => y.2 ≤ y.1 ∧ y.2 % 3 = 0 ∧ (y.1 - y.2) % 4 = 0 ∧ (m - y.1) % 2 = 0)

/-- The weight on the pairs (s, u): (1 + a + b) [p = 0] + (1 + a) [b = 0] - (1 + a) [p = b = 0]. -/
def wP (m : ℕ) (y : ℕ × ℕ) : ℤ :=
  (if y.1 = m then 1 + ((y.2 / 3 : ℕ) : ℤ) + (((y.1 - y.2) / 4 : ℕ) : ℤ) else 0) +
    (if y.1 = y.2 then 1 + ((y.2 / 3 : ℕ) : ℤ) else 0) -
    (if y.1 = m ∧ y.1 = y.2 then 1 + ((y.2 / 3 : ℕ) : ℤ) else 0)

theorem coeff_P (m : ℕ) : coeff m P = ∑ y ∈ prodSet m, wP m y := by
  have hT : coeff m P = ∑ s ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (s + 1),
      (if u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0 then wP m (s, u) else 0) := by
    unfold P
    simp only [map_add, map_sub, coeff_triple, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s hs => Finset.sum_congr rfl (fun u hu => ?_))
    simp only [Finset.mem_range] at hs hu
    unfold d0 d1 i0 wP
    dsimp only
    split_ifs <;> omega
  rw [hT, prodSet, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  dsimp only
  simp only [Finset.mem_range] at hs
  have e1 : ∑ u ∈ Finset.range (s + 1),
      (if u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0 then wP m (s, u) else 0) =
      ∑ u ∈ Finset.range (s + 1),
      (if u ≤ s ∧ u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0 then wP m (s, u) else 0) :=
    Finset.sum_congr rfl (fun u hu => by
      simp only [Finset.mem_range] at hu
      simp only [show u ≤ s by omega, true_and])
  rw [e1]
  exact Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    (fun u _ hu' => by
      simp only [Finset.mem_range] at hu'
      rw [if_neg (show ¬(u ≤ s ∧ u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0) by omega)])

/-- The two weights agree under the bijection. -/
theorem w_eq (n k i : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ i) (h3 : i ≤ (n - k) / 2) (h4 : n - i - k < i + k) :
    wE n (k, i) = wP (n - 3) (n - 3 - 2 * (i - k), 3 * (k - 1 - (n - k - 2 * i))) := by
  unfold wE wP
  dsimp only
  have v1 : ((3 * (k - 1 - (n - k - 2 * i)) / 3 : ℕ) : ℤ) +
      (((n - 3 - 2 * (i - k) - 3 * (k - 1 - (n - k - 2 * i))) / 4 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    omega
  have v2 : i = n - i - k → ((3 * (k - 1 - (n - k - 2 * i)) / 3 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    intro h; omega
  simp only [show (n - 3 - 2 * (i - k) = n - 3) ↔ i = k by omega,
    show (n - 3 - 2 * (i - k) = 3 * (k - 1 - (n - k - 2 * i))) ↔ i = n - i - k by omega,
    show (k = n - i - k) ↔ (i = k ∧ i = n - i - k) by omega]
  by_cases hp : i = k <;> by_cases hb : i = n - i - k
  · simp only [if_pos hp, if_pos hb, if_pos (And.intro hp hb)]; linarith
  · simp only [if_pos hp, if_neg hb, if_neg (fun h : i = k ∧ i = n - i - k => hb h.2)]; linarith
  · simp only [if_neg hp, if_pos hb, if_neg (fun h : i = k ∧ i = n - i - k => hp h.1)]
    have := v2 hb; linarith
  · simp only [if_neg hp, if_neg hb, if_neg (fun h : i = k ∧ i = n - i - k => hp h.1)]; ring

theorem tri_prod (n : ℕ) (hn : 3 ≤ n) :
    ∑ x ∈ tri n, wE n x = ∑ y ∈ prodSet (n - 3), wP (n - 3) y := by
  apply Finset.sum_nbij' (fun x => (n - 3 - 2 * (x.2 - x.1), 3 * (x.1 - 1 - (n - x.1 - 2 * x.2))))
    (fun y => (1 + y.2 / 3 + (y.1 - y.2) / 4, 1 + y.2 / 3 + (y.1 - y.2) / 4 + (n - 3 - y.1) / 2))
  · intro x hx
    simp only [tri, prodSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hx ⊢
    omega
  · intro y hy
    simp only [tri, prodSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hy ⊢
    omega
  · intro x hx
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    ext <;> simp only <;> omega
  · intro y hy
    simp only [prodSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    ext <;> simp only <;> omega
  · intro x hx
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    exact w_eq n x.1 x.2 (by omega) (by omega) (by omega) (by omega)

theorem a_coeff (n : ℕ) : a n = if 3 ≤ n then coeff (n - 3) P else 0 := by
  split_ifs with h
  · rw [a_tri, tri_prod n h, coeff_P]
  · rw [a_tri]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    omega

theorem hA : mk a = X ^ 3 * P := by
  ext n
  rw [coeff_mk, a_coeff, coeff_X_pow_mul']

theorem hP : P * ((1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 2 * (1 - X ^ 2)) =
    (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 2) + X ^ 3 * ((1 - X ^ 4) * (1 - X ^ 2)) +
      X ^ 4 * ((1 - X ^ 3) * (1 - X ^ 2)) + (1 - X ^ 3) * (1 - X ^ 4) ^ 2 + X ^ 3 * (1 - X ^ 4) ^ 2 -
      (1 - X ^ 3) * (1 - X ^ 4) ^ 2 * (1 - X ^ 2) - X ^ 3 * ((1 - X ^ 4) ^ 2 * (1 - X ^ 2)) := by
  have e : P * ((1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 2 * (1 - X ^ 2)) =
      (mk (d0 3) * (1 - X ^ 3)) * (mk (d0 4) * (1 - X ^ 4)) * mk i0 *
        ((1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 2)) +
      (mk (d1 3) * (1 - X ^ 3) ^ 2) * (mk (d0 4) * (1 - X ^ 4)) * mk i0 *
        ((1 - X ^ 4) * (1 - X ^ 2)) +
      (mk (d0 3) * (1 - X ^ 3)) * (mk (d1 4) * (1 - X ^ 4) ^ 2) * mk i0 *
        ((1 - X ^ 3) * (1 - X ^ 2)) +
      (mk (d0 3) * (1 - X ^ 3)) * mk i0 * (mk (d0 2) * (1 - X ^ 2)) *
        ((1 - X ^ 3) * (1 - X ^ 4) ^ 2) +
      (mk (d1 3) * (1 - X ^ 3) ^ 2) * mk i0 * (mk (d0 2) * (1 - X ^ 2)) * (1 - X ^ 4) ^ 2 -
      (mk (d0 3) * (1 - X ^ 3)) * mk i0 * mk i0 * ((1 - X ^ 3) * (1 - X ^ 4) ^ 2 * (1 - X ^ 2)) -
      (mk (d1 3) * (1 - X ^ 3) ^ 2) * mk i0 * mk i0 * ((1 - X ^ 4) ^ 2 * (1 - X ^ 2)) := by
    unfold P; ring
  rw [e, g0 3 (by norm_num), g0 4 (by norm_num), g0 2 (by norm_num), g1 3 (by norm_num),
    g1 4 (by norm_num), gi]
  ring

/-- Barker's g.f. with the denominator cleared. -/
theorem gf : mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2)) =
    X ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) := by
  have hE : ((1 - X) ^ 2 * (1 + X) * (1 + X + X ^ 2) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg (fun p : PowerSeries ℤ => constantCoeff p) h
    simp at this
  apply mul_right_cancel₀ hE
  rw [hA]
  calc X ^ 3 * P * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2)) *
        ((1 - X) ^ 2 * (1 + X) * (1 + X + X ^ 2)) =
      X ^ 3 * (P * ((1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 2 * (1 - X ^ 2))) := by ring
    _ = X ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) *
        ((1 - X) ^ 2 * (1 + X) * (1 + X + X ^ 2)) := by rw [hP]; ring

/-- Barker's recurrence, the coefficient of x^n of the g.f. identity for n > 11. -/
theorem recurrence (n : ℕ) (hn : 11 < n) :
    a n = a (n - 3) + 2 * a (n - 4) - 2 * a (n - 7) - a (n - 8) + a (n - 11) := by
  set A : PowerSeries ℤ := mk a with hAdef
  have c2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat C 2
  have hD : A * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2)) =
      A - A * X ^ 3 - C 2 * (A * X ^ 4) + C 2 * (A * X ^ 7) + A * X ^ 8 - A * X ^ 11 := by
    rw [c2]; ring
  have hN : (X ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) : PowerSeries ℤ) =
      X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 := by ring
  have h := congrArg (coeff n) ((hD.symm.trans gf).trans hN)
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hAdef, coeff_mk, coeff_X_pow] at h
  simp only [show 3 ≤ n by omega, show 4 ≤ n by omega, show 7 ≤ n by omega, show 8 ≤ n by omega,
    show 11 ≤ n by omega, if_true, show n ≠ 3 by omega, show n ≠ 5 by omega,
    show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, if_false] at h
  linear_combination h

/-- Both of Barker's conjectures. -/
theorem conjecture :
    mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2)) =
      X ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) ∧
    (∀ n : ℕ, 11 < n → a n = a (n - 3) + 2 * a (n - 4) - 2 * a (n - 7) - a (n - 8) + a (n - 11)) :=
  ⟨gf, recurrence⟩

end OMA.S_oeis_a308158

theorem OMA.solution : type_of% @OMA.S_oeis_a308158.main :=
  OMA.S_oeis_a308158.conjecture
