import OMAStatements.S_oeis_a285681

namespace OMA.S_oeis_a285681










/-! ### The Fibonacci word -/

lemma sig_append (x y : List ℕ) : sig (x ++ y) = sig x ++ sig y := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    rcases c with _ | c
    · show 0 :: 1 :: sig (x ++ y) = 0 :: 1 :: sig x ++ sig y
      rw [ih]
      rfl
    · show 0 :: sig (x ++ y) = 0 :: sig x ++ sig y
      rw [ih]
      rfl

lemma sig_length (x : List ℕ) : x.length ≤ (sig x).length := by
  induction x with
  | nil => exact le_rfl
  | cons c x ih =>
    rcases c with _ | c
    · show (0 :: x).length ≤ (0 :: 1 :: sig x).length
      simp only [List.length_cons]
      omega
    · show ((c + 1) :: x).length ≤ (0 :: sig x).length
      simp only [List.length_cons]
      omega

lemma sig_le (x : List ℕ) : ∀ y ∈ sig x, y ≤ 1 := by
  induction x with
  | nil => intro y hy; exact absurd hy List.not_mem_nil
  | cons c x ih =>
    intro y hy
    rcases c with _ | c
    · change y ∈ 0 :: 1 :: sig x at hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · norm_num
      · norm_num
      · exact ih y hy
    · change y ∈ 0 :: sig x at hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · norm_num
      · exact ih y hy

lemma sig_getD_zero (x : List ℕ) : (sig x).getD 0 0 = 0 := by
  rcases x with _ | ⟨c, x⟩
  · rfl
  · rcases c with _ | c <;> rfl

lemma fib_head (n : ℕ) : ∃ r, fib n = 0 :: r := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨1 :: sig r, by rw [show fib (n + 1) = sig (fib n) from rfl, hr]; rfl⟩

lemma fib_length (n : ℕ) : n + 1 ≤ (fib n).length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨r, hr⟩ := fib_head n
    have h1 : fib (n + 1) = 0 :: 1 :: sig r := by
      rw [show fib (n + 1) = sig (fib n) from rfl, hr]
      rfl
    have h2 := sig_length r
    rw [hr] at ih
    rw [h1]
    simp only [List.length_cons] at ih ⊢
    omega

lemma fib_prefix_succ (n : ℕ) : fib n <+: fib (n + 1) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨sig s, ?_⟩
    show sig (fib n) ++ sig s = sig (fib (n + 1))
    rw [← hs, sig_append]

/-- Each iterate is a prefix of the later ones. -/
lemma fib_prefix {m n : ℕ} (h : m ≤ n) : fib m <+: fib n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (fib_prefix_succ n)

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma fw_eq (n i : ℕ) (hi : i < (fib n).length) : fw i = (fib n).getD i 0 := by
  unfold fw
  rcases le_total (i + 1) n with h | h
  · exact getD_prefix (fib_prefix h) (by have := fib_length (i + 1); omega)
  · exact (getD_prefix (fib_prefix h) hi).symm

lemma fw_le (i : ℕ) : fw i ≤ 1 := by
  unfold fw
  rcases lt_or_ge i (fib (i + 1)).length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact sig_le _ _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    norm_num

/-! ### Factors that the Fibonacci word avoids -/

/-- In an image of sig, every nonzero letter is followed by 0. -/
lemma sig_P11 (x : List ℕ) : ∀ i, (sig x).getD i 0 ≠ 0 → (sig x).getD (i + 1) 0 = 0 := by
  induction x with
  | nil =>
    intro i h
    exact absurd (List.getD_nil) h
  | cons c x ih =>
    intro i h
    rcases c with _ | c
    · change (0 :: 1 :: sig x).getD i 0 ≠ 0 at h
      change (0 :: 1 :: sig x).getD (i + 1) 0 = 0
      rcases i with _ | _ | j
      · simp at h
      · exact sig_getD_zero x
      · exact ih j h
    · change (0 :: sig x).getD i 0 ≠ 0 at h
      change (0 :: sig x).getD (i + 1) 0 = 0
      rcases i with _ | j
      · simp at h
      · exact ih j h

/-- If x has no two nonzero letters in a row, sig x has no three letters 0 in a row. -/
lemma sig_P000 (x : List ℕ) (hx : ∀ i, x.getD i 0 ≠ 0 → x.getD (i + 1) 0 = 0) :
    ∀ i, i + 2 < (sig x).length → (sig x).getD i 0 = 0 → (sig x).getD (i + 1) 0 = 0 →
      (sig x).getD (i + 2) 0 ≠ 0 := by
  induction x with
  | nil =>
    intro i hi
    exact absurd hi (by simp [sig])
  | cons c x ih =>
    have hx' : ∀ i, x.getD i 0 ≠ 0 → x.getD (i + 1) 0 = 0 := fun i h => hx (i + 1) h
    intro i hi h0 h1
    rcases c with _ | c
    · change i + 2 < (0 :: 1 :: sig x).length at hi
      change (0 :: 1 :: sig x).getD i 0 = 0 at h0
      change (0 :: 1 :: sig x).getD (i + 1) 0 = 0 at h1
      change (0 :: 1 :: sig x).getD (i + 2) 0 ≠ 0
      rcases i with _ | _ | j
      · simp at h1
      · simp at h0
      · simp only [List.length_cons] at hi
        exact ih hx' j (by omega) h0 h1
    · change i + 2 < (0 :: sig x).length at hi
      change (0 :: sig x).getD i 0 = 0 at h0
      change (0 :: sig x).getD (i + 1) 0 = 0 at h1
      change (0 :: sig x).getD (i + 2) 0 ≠ 0
      rcases i with _ | j
      · rcases x with _ | ⟨d, y⟩
        · simp [sig] at hi
        · rcases d with _ | d
          · change (0 :: 0 :: 1 :: sig y).getD 2 0 ≠ 0
            simp
          · exfalso
            have h2 := hx 0 (by simp)
            simp at h2
      · simp only [List.length_cons] at hi
        exact ih hx' j (by omega) h0 h1

/-- If x has no three letters 0 in a row, sig x has no factor 10101. -/
lemma sig_P10101 (x : List ℕ)
    (hx : ∀ i, i + 2 < x.length → x.getD i 0 = 0 → x.getD (i + 1) 0 = 0 →
      x.getD (i + 2) 0 ≠ 0) :
    ∀ i, ¬ ((sig x).getD i 0 = 1 ∧ (sig x).getD (i + 1) 0 = 0 ∧ (sig x).getD (i + 2) 0 = 1 ∧
      (sig x).getD (i + 3) 0 = 0 ∧ (sig x).getD (i + 4) 0 = 1) := by
  induction x with
  | nil =>
    intro i h
    simp [sig] at h
  | cons c x ih =>
    have hx' : ∀ i, i + 2 < x.length → x.getD i 0 = 0 → x.getD (i + 1) 0 = 0 →
        x.getD (i + 2) 0 ≠ 0 :=
      fun i hi h0 h1 => hx (i + 1) (by simp only [List.length_cons]; omega) h0 h1
    intro i h
    rcases c with _ | c
    · change (0 :: 1 :: sig x).getD i 0 = 1 ∧ (0 :: 1 :: sig x).getD (i + 1) 0 = 0 ∧
        (0 :: 1 :: sig x).getD (i + 2) 0 = 1 ∧ (0 :: 1 :: sig x).getD (i + 3) 0 = 0 ∧
        (0 :: 1 :: sig x).getD (i + 4) 0 = 1 at h
      rcases i with _ | _ | j
      · simp at h
      · rcases x with _ | ⟨d, y⟩
        · simp [sig] at h
        · rcases d with _ | d
          · rcases y with _ | ⟨e, z⟩
            · simp [sig] at h
            · rcases e with _ | e
              · exact hx 0 (by simp) rfl rfl rfl
              · change (0 :: 1 :: 0 :: 1 :: 0 :: sig z).getD 1 0 = 1 ∧
                  (0 :: 1 :: 0 :: 1 :: 0 :: sig z).getD 2 0 = 0 ∧
                  (0 :: 1 :: 0 :: 1 :: 0 :: sig z).getD 3 0 = 1 ∧
                  (0 :: 1 :: 0 :: 1 :: 0 :: sig z).getD 4 0 = 0 ∧
                  (0 :: 1 :: 0 :: 1 :: 0 :: sig z).getD 5 0 = 1 at h
                have h5 : (0 :: 1 :: 0 :: 1 :: 0 :: sig z).getD 5 0 = 0 := sig_getD_zero z
                omega
          · change (0 :: 1 :: 0 :: sig y).getD 1 0 = 1 ∧ (0 :: 1 :: 0 :: sig y).getD 2 0 = 0 ∧
              (0 :: 1 :: 0 :: sig y).getD 3 0 = 1 ∧ (0 :: 1 :: 0 :: sig y).getD 4 0 = 0 ∧
              (0 :: 1 :: 0 :: sig y).getD 5 0 = 1 at h
            have h3 : (0 :: 1 :: 0 :: sig y).getD 3 0 = 0 := sig_getD_zero y
            omega
      · exact ih hx' j h
    · change (0 :: sig x).getD i 0 = 1 ∧ (0 :: sig x).getD (i + 1) 0 = 0 ∧
        (0 :: sig x).getD (i + 2) 0 = 1 ∧ (0 :: sig x).getD (i + 3) 0 = 0 ∧
        (0 :: sig x).getD (i + 4) 0 = 1 at h
      rcases i with _ | j
      · simp at h
      · exact ih hx' j h

lemma fw_11 (p : ℕ) (h : fw p ≠ 0) : fw (p + 1) = 0 := by
  have hl := fib_length (p + 2)
  rw [fw_eq (p + 2) p (by omega)] at h
  rw [fw_eq (p + 2) (p + 1) (by omega)]
  exact sig_P11 (fib (p + 1)) p h

lemma fw_10101 (p : ℕ) :
    ¬ (fw p = 1 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 1 ∧ fw (p + 3) = 0 ∧ fw (p + 4) = 1) := by
  have hl := fib_length (p + 5)
  have h11 := sig_P11 (fib (p + 2))
  have h000 := sig_P000 (fib (p + 3)) h11
  have h := sig_P10101 (fib (p + 4)) h000 p
  rw [fw_eq (p + 5) p (by omega), fw_eq (p + 5) (p + 1) (by omega),
    fw_eq (p + 5) (p + 2) (by omega), fw_eq (p + 5) (p + 3) (by omega),
    fw_eq (p + 5) (p + 4) (by omega)]
  exact h

/-! ### The transform -/

lemma pos_succ (k : ℕ) : pos (k + 1) =
    if fw (pos k) = 1 ∧ fw (pos k + 1) = 0 ∧ fw (pos k + 2) = 1 ∧ fw (pos k + 3) = 0
      then pos k + 4 else pos k + 1 := rfl

/-- Every nonzero letter of the transform is followed by 0. -/
lemma w_next (k : ℕ) (h : w k ≠ 0) : w (k + 1) = 0 := by
  by_cases hm : fw (pos k) = 1 ∧ fw (pos k + 1) = 0 ∧ fw (pos k + 2) = 1 ∧ fw (pos k + 3) = 0
  · have hp : pos (k + 1) = pos k + 4 := by rw [pos_succ, if_pos hm]
    have h4 : fw (pos k + 4) = 0 := by
      have h1 := fw_10101 (pos k)
      have h2 := fw_le (pos k + 4)
      omega
    unfold w
    rw [hp, if_neg (show ¬ (fw (pos k + 4) = 1 ∧ fw (pos k + 4 + 1) = 0 ∧
      fw (pos k + 4 + 2) = 1 ∧ fw (pos k + 4 + 3) = 0) by omega), h4]
  · have hp : pos (k + 1) = pos k + 1 := by rw [pos_succ, if_neg hm]
    have hwk : w k = fw (pos k) := by unfold w; rw [if_neg hm]
    have h1 : fw (pos k + 1) = 0 := fw_11 _ (by rw [← hwk]; exact h)
    unfold w
    rw [hp, if_neg (show ¬ (fw (pos k + 1) = 1 ∧ fw (pos k + 1 + 1) = 0 ∧
      fw (pos k + 1 + 2) = 1 ∧ fw (pos k + 1 + 3) = 0) by omega), h1]

lemma zeros_infinite : (setOf (fun k => w k = 0)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  by_cases h : w (B + 1) = 0
  · exact ⟨B + 1, h, by omega⟩
  · exact ⟨B + 1 + 1, w_next (B + 1) h, by omega⟩

lemma next_lt (k1 : ℕ) (hp1 : w k1 = 0) {m : ℕ}
    (hc1 : Nat.count (fun k => w k = 0) k1 = m) :
    Nat.nth (fun k => w k = 0) (m + 1) < k1 + 3 := by
  apply Nat.nth_lt_of_lt_count
  have e1 : Nat.count (fun k => w k = 0) (k1 + 1) = m + 1 := by
    rw [Nat.count_succ, hc1, if_pos hp1]
  by_cases h : w (k1 + 1) = 0
  · have e2 : Nat.count (fun k => w k = 0) (k1 + 1 + 1) = m + 1 + 1 := by
      rw [Nat.count_succ, e1, if_pos h]
    have e3 := Nat.count_monotone (fun k => w k = 0) (show k1 + 1 + 1 ≤ k1 + 3 by omega)
    omega
  · have h2 : w (k1 + 1 + 1) = 0 := w_next (k1 + 1) h
    have e2 : Nat.count (fun k => w k = 0) (k1 + 1 + 1 + 1) =
        Nat.count (fun k => w k = 0) (k1 + 1 + 1) + 1 := by
      rw [Nat.count_succ, if_pos h2]
    have e3 := Nat.count_monotone (fun k => w k = 0) (show k1 + 1 ≤ k1 + 1 + 1 by omega)
    have e4 : k1 + 1 + 1 + 1 = k1 + 3 := by ring
    rw [e4] at e2
    omega

lemma gaps : ∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 := by
  intro n hn
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set p := fun k => w k = 0 with hpdef
  have hinf := zeros_infinite
  set k1 := Nat.nth p m with hk1
  set k2 := Nat.nth p (m + 1) with hk2def
  have hp1 : p k1 := Nat.nth_mem_of_infinite hinf m
  have hc1 : Nat.count p k1 = m := Nat.count_nth_of_infinite hinf m
  have hlt : k1 < k2 := Nat.nth_strictMono hinf (by omega)
  have ha1 : a (m + 2 - 1) = k1 + 1 := by
    show Nat.nth p (m + 2 - 1 - 1) + 1 = k1 + 1
    rw [show m + 2 - 1 - 1 = m by omega]
  have ha2 : a (m + 2) = k2 + 1 := by
    show Nat.nth p (m + 2 - 1) + 1 = k2 + 1
    rw [show m + 2 - 1 = m + 1 by omega]
  have hk2lt : k2 < k1 + 3 := next_lt k1 hp1 (m := m) hc1
  rw [ha1, ha2]
  omega

lemma slopes : 1 / t + 1 / u + 1 / v = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have ht : (15 + Real.sqrt 5) ≠ 0 := by positivity
  have hu : (4 + Real.sqrt 5) ≠ 0 := by positivity
  have hv : (1 + 3 * Real.sqrt 5) ≠ 0 := by positivity
  unfold t u v
  field_simp
  nlinarith [h5, hs]

/-- Kimberling: 1/t + 1/u + 1/v = 1 for the slopes, and a(n) - a(n-1) is in {1, 2} for n >= 2. -/
theorem conjecture : 1 / t + 1 / u + 1 / v = 1 ∧
    ∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 :=
  ⟨slopes, gaps⟩

end OMA.S_oeis_a285681

theorem OMA.solution : type_of% @OMA.S_oeis_a285681.main :=
  OMA.S_oeis_a285681.conjecture
