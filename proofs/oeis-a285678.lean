import OMAStatements.S_oeis_a285678

namespace OMA.S_oeis_a285678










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

lemma fw_11 (p : ℕ) (h : fw p ≠ 0) : fw (p + 1) = 0 := by
  have hl := fib_length (p + 2)
  rw [fw_eq (p + 2) p (by omega)] at h
  rw [fw_eq (p + 2) (p + 1) (by omega)]
  exact sig_P11 (fib (p + 1)) p h

lemma fw_000 (p : ℕ) : ¬ (fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 0) := by
  have hl := fib_length (p + 4)
  have h000 := sig_P000 (fib (p + 3)) (sig_P11 (fib (p + 2))) p (by
    change p + 2 < (fib (p + 4)).length
    omega)
  rw [fw_eq (p + 4) p (by omega), fw_eq (p + 4) (p + 1) (by omega),
    fw_eq (p + 4) (p + 2) (by omega)]
  rintro ⟨h0, h1, h2⟩
  exact h000 h0 h1 h2

/-! ### Factors of the Fibonacci word -/

/-- The factor fw[p, p+L). -/
def fac (p L : ℕ) : List ℕ := (List.range L).map (fun i => fw (p + i))

lemma fac_succ (p L : ℕ) : fac p (L + 1) = fac p L ++ [fw (p + L)] := by
  simp [fac, List.range_succ]

lemma fac_take (p L m : ℕ) (h : m ≤ L) : (fac p L).take m = fac p m := by
  apply List.ext_getElem
  · simp [fac, h]
  · intro j h1 h2
    simp [fac]

lemma fac_drop (p L m : ℕ) : (fac p L).drop m = fac (p + m) (L - m) := by
  apply List.ext_getElem
  · simp [fac]
  · intro j h1 h2
    simp [fac]
    ring_nf

lemma fac_eq_take (K p L : ℕ) (h : p + L ≤ (fib K).length) :
    fac p L = ((fib K).drop p).take L := by
  apply List.ext_getElem
  · simp only [fac, List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro j h1 h2
    have hj : j < L := by simpa [fac] using h1
    simp only [fac, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [fw_eq K (p + j) (by omega), List.getD_eq_getElem _ _ (by omega)]

lemma sig_len_cons (c : ℕ) (l : List ℕ) :
    (sig (c :: l)).length = (if c = 0 then 2 else 1) + (sig l).length := by
  rcases c with _ | c
  · rw [if_pos rfl]
    show (0 :: 1 :: sig l).length = 2 + (sig l).length
    simp only [List.length_cons]
    omega
  · rw [if_neg (Nat.succ_ne_zero c)]
    show (0 :: sig l).length = 1 + (sig l).length
    simp only [List.length_cons]
    omega

/-- The image of a factor of length m has at least (3m - 1)/2 letters. -/
lemma sig_fac_length (q m : ℕ) : 3 * m ≤ 2 * (sig (fac q m)).length + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp [fac, sig]
    · show 3 * 1 ≤ 2 * (sig (fac q 1)).length + 1
      have h1 := sig_length (fac q 1)
      have h2 : (fac q 1).length = 1 := by simp [fac]
      omega
    · have h := ih m (by omega)
      have e : fac q (m + 1 + 1) = fac q m ++ [fw (q + m), fw (q + (m + 1))] := by
        rw [fac_succ, fac_succ, List.append_assoc]
        rfl
      have h11 : fw (q + m) ≠ 0 → fw (q + (m + 1)) = 0 := fw_11 (q + m)
      have hb : 3 ≤ (sig [fw (q + m), fw (q + (m + 1))]).length := by
        rw [sig_len_cons, sig_len_cons]
        simp only [sig, List.length_nil]
        split_ifs <;> omega
      rw [e, sig_append, List.length_append]
      omega

/-- Every position of sig x is the first or the second letter of the image of a letter of x. -/
lemma sig_drop (x : List ℕ) :
    ∀ p, ∃ q r, r ≤ 1 ∧ q ≤ p ∧ (sig x).drop p = (sig (x.drop q)).drop r := by
  induction x with
  | nil =>
    intro p
    exact ⟨0, 0, by omega, by omega, by simp [sig]⟩
  | cons c x ih =>
    intro p
    rcases c with _ | c
    · rcases p with _ | _ | p
      · exact ⟨0, 0, by omega, le_rfl, rfl⟩
      · exact ⟨0, 1, le_rfl, by omega, rfl⟩
      · obtain ⟨q, r, hr, hq, h⟩ := ih p
        exact ⟨q + 1, r, hr, by omega, h⟩
    · rcases p with _ | p
      · exact ⟨0, 0, by omega, le_rfl, rfl⟩
      · obtain ⟨q, r, hr, hq, h⟩ := ih p
        exact ⟨q + 1, r, hr, by omega, h⟩

/-- The five factors of length 4 of the Fibonacci word. -/
def F4 : List (List ℕ) := [[0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 0, 1], [1, 0, 0, 1], [1, 0, 1, 0]]

lemma fac_four (p : ℕ) : fac p 4 ∈ F4 := by
  have e : fac p 4 = [fw p, fw (p + 1), fw (p + 2), fw (p + 3)] := by
    simp [fac, List.range_succ]
  have h0 := fw_le p
  have h1 := fw_le (p + 1)
  have h2 := fw_le (p + 2)
  have h3 := fw_le (p + 3)
  have a1 : fw p ≠ 0 → fw (p + 1) = 0 := fw_11 p
  have a2 : fw (p + 1) ≠ 0 → fw (p + 2) = 0 := fw_11 (p + 1)
  have a3 : fw (p + 2) ≠ 0 → fw (p + 3) = 0 := fw_11 (p + 2)
  have b1 : ¬ (fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 0) := fw_000 p
  have b2 : ¬ (fw (p + 1) = 0 ∧ fw (p + 2) = 0 ∧ fw (p + 3) = 0) := fw_000 (p + 1)
  rw [e]
  rcases (show fw p = 0 ∨ fw p = 1 by omega) with c0 | c0 <;>
  rcases (show fw (p + 1) = 0 ∨ fw (p + 1) = 1 by omega) with c1 | c1 <;>
  rcases (show fw (p + 2) = 0 ∨ fw (p + 2) = 1 by omega) with c2 | c2 <;>
  rcases (show fw (p + 3) = 0 ∨ fw (p + 3) = 1 by omega) with c3 | c3 <;>
  rw [c0, c1, c2, c3] <;>
  first
  | decide
  | (exfalso; omega)

/-- With n steps of fuel, a list containing every factor of length L of fw, built from the
factors of length 4 through the morphism. -/
def factsAux : ℕ → ℕ → List (List ℕ)
  | 0, L => F4.map (List.take L)
  | n + 1, L => if L ≤ 4 then F4.map (List.take L) else
      (factsAux n ((2 * L + 4) / 3)).flatMap fun g => [(sig g).take L, ((sig g).drop 1).take L]

/-- A list containing every factor of length L of fw. -/
def facts (L : ℕ) : List (List ℕ) := factsAux L L

lemma fac_mem_aux : ∀ n L, L ≤ n → ∀ p, fac p L ∈ factsAux n L := by
  intro n
  induction n with
  | zero =>
    intro L hL p
    rw [factsAux, List.mem_map]
    exact ⟨fac p 4, fac_four p, fac_take p 4 L (by omega)⟩
  | succ n ih =>
    intro L hLn p
    rw [factsAux]
    split_ifs with hL
    · rw [List.mem_map]
      exact ⟨fac p 4, fac_four p, fac_take p 4 L hL⟩
    · have hmL : (2 * L + 4) / 3 ≤ n := by omega
      set m := (2 * L + 4) / 3 with hm
      set K := p + L + m + 2 with hK
      have hl1 := fib_length K
      have hl2 := fib_length (K + 1)
      obtain ⟨q, r, hr, hq, hd⟩ := sig_drop (fib K) p
      have hsig := sig_fac_length q m
      have hfq : fac q m = ((fib K).drop q).take m := fac_eq_take K q m (by omega)
      have hsplit : (fib K).drop q = fac q m ++ ((fib K).drop q).drop m := by
        rw [hfq, List.take_append_drop]
      have key : fac p L = ((sig (fac q m)).drop r).take L := by
        rw [fac_eq_take (K + 1) p L (by omega)]
        change ((sig (fib K)).drop p).take L = _
        rw [hd, hsplit, sig_append, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
      rw [List.mem_flatMap]
      refine ⟨fac q m, ih m hmL q, ?_⟩
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · rw [key]
        simp
      · rw [key]
        simp

lemma fac_mem (L p : ℕ) : fac p L ∈ facts L := fac_mem_aux L L le_rfl p

/-! ### The transform on finite windows -/

lemma pos_succ (k : ℕ) : pos (k + 1) =
    if fw (pos k) = 0 ∧ fw (pos k + 1) = 0 ∧ fw (pos k + 2) = 1 ∧ fw (pos k + 3) = 0
      then pos k + 4 else pos k + 1 := rfl

/-- The scan on a finite word, producing r output letters. -/
def run : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | r + 1, l => if l.take 4 = [0, 0, 1, 0] then 2 :: run r (l.drop 4)
      else l.headD 0 :: run r l.tail

lemma match_iff (p : ℕ) :
    (fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 1 ∧ fw (p + 3) = 0) ↔
      fac p 4 = [0, 0, 1, 0] := by
  simp [fac, List.range_succ]

lemma run_eq : ∀ r k L, 4 * r ≤ L →
    run r (fac (pos k) L) = (List.range r).map (fun j => w (k + j)) := by
  intro r
  induction r with
  | zero => intro k L _; rfl
  | succ r ih =>
    intro k L hL
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, run]
    have htake : (fac (pos k) L).take 4 = fac (pos k) 4 := fac_take _ _ _ (by omega)
    rw [htake]
    by_cases hm : fw (pos k) = 0 ∧ fw (pos k + 1) = 0 ∧ fw (pos k + 2) = 1 ∧ fw (pos k + 3) = 0
    · rw [if_pos ((match_iff _).mp hm)]
      have hw : w k = 2 := by unfold w; rw [if_pos hm]
      have hp : pos (k + 1) = pos k + 4 := by rw [pos_succ, if_pos hm]
      rw [add_zero, hw, fac_drop, ← hp, ih (k + 1) (L - 4) (by omega)]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 1
      ring
    · rw [if_neg (fun h => hm ((match_iff _).mpr h))]
      have hw : w k = fw (pos k) := by unfold w; rw [if_neg hm]
      have hp : pos (k + 1) = pos k + 1 := by rw [pos_succ, if_neg hm]
      have hhead : (fac (pos k) L).headD 0 = fw (pos k) := by
        obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        simp [fac, List.range_succ_eq_map]
      have htail : (fac (pos k) L).tail = fac (pos k + 1) (L - 1) := by
        rw [← List.drop_one, fac_drop]
      rw [add_zero, hw, hhead, htail, ← hp, ih (k + 1) (L - 1) (by omega)]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 1
      ring

/-! ### The windows at scan positions -/

/-- The windows of length 24 that occur at scan positions (computed by
scripts/scan_states_0010.py; the lemmas below only use that the list is closed under a step). -/
def S : List (List ℕ) :=
  [[0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1],
   [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1],
   [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0],
   [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0],
   [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0],
   [0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0],
   [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0],
   [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0],
   [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0],
   [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
   [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
   [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0],
   [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1],
   [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1],
   [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1]]

/-- One scan step on a window of length 28. -/
def next (g : List ℕ) : List ℕ :=
  if g.take 4 = [0, 0, 1, 0] then (g.drop 4).take 24 else (g.drop 1).take 24

lemma S_closed : ∀ g ∈ facts 28, g.take 24 ∈ S → next g ∈ S := by
  decide +kernel

lemma S_first : fac 0 24 ∈ S := by
  rw [fac_eq_take 9 0 24 (by decide)]
  decide

lemma window_mem (k : ℕ) : fac (pos k) 24 ∈ S := by
  induction k with
  | zero => exact S_first
  | succ k ih =>
    have ht : (fac (pos k) 28).take 24 = fac (pos k) 24 := fac_take _ _ _ (by norm_num)
    have h := S_closed _ (fac_mem 28 (pos k)) (by rw [ht]; exact ih)
    have h4 : (fac (pos k) 28).take 4 = fac (pos k) 4 := fac_take _ _ _ (by norm_num)
    unfold next at h
    rw [h4] at h
    by_cases hm : fw (pos k) = 0 ∧ fw (pos k + 1) = 0 ∧ fw (pos k + 2) = 1 ∧ fw (pos k + 3) = 0
    · rw [if_pos ((match_iff _).mp hm), fac_drop, fac_take _ _ _ (by norm_num)] at h
      rw [show pos (k + 1) = pos k + 4 by rw [pos_succ, if_pos hm]]
      exact h
    · rw [if_neg (fun h' => hm ((match_iff _).mpr h')), fac_drop,
        fac_take _ _ _ (by norm_num)] at h
      rw [show pos (k + 1) = pos k + 1 by rw [pos_succ, if_neg hm]]
      exact h

lemma gap_check : ∀ f ∈ S, (run 6 f).getD 0 9 = 0 → (run 6 f).getD 1 9 ≠ 0 ∧
    ((run 6 f).getD 2 9 = 0 ∨ (run 6 f).getD 3 9 = 0 ∨ (run 6 f).getD 4 9 = 0 ∨
      (run 6 f).getD 5 9 = 0) := by
  decide

lemma gap (k : ℕ) (hk : w k = 0) : w (k + 1) ≠ 0 ∧ ∃ d, 2 ≤ d ∧ d ≤ 5 ∧ w (k + d) = 0 := by
  have h := gap_check _ (window_mem k)
  rw [run_eq 6 k 24 (by norm_num)] at h
  simp at h
  obtain ⟨h1, h2⟩ := h hk
  refine ⟨h1, ?_⟩
  rcases h2 with h | h | h | h
  · exact ⟨2, by norm_num, by norm_num, h⟩
  · exact ⟨3, by norm_num, by norm_num, h⟩
  · exact ⟨4, by norm_num, by norm_num, h⟩
  · exact ⟨5, by norm_num, by norm_num, h⟩

/-! ### The positions of 0 -/

lemma first_zero : w 0 = 0 := by decide

lemma zeros_infinite : (setOf (fun k => w k = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hall : ∀ m, ∃ k, m ≤ k ∧ w k = 0 := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl, first_zero⟩
    | succ m ih =>
      obtain ⟨k, hk1, hk2⟩ := ih
      obtain ⟨-, d, hd1, -, hd⟩ := gap k hk2
      exact ⟨k + d, by omega, hd⟩
  obtain ⟨k, hk1, hk2⟩ := hall (B + 1)
  have := hB hk2
  omega

lemma next_lt (k1 : ℕ) (hp1 : w k1 = 0) {m : ℕ}
    (hc1 : Nat.count (fun k => w k = 0) k1 = m) :
    Nat.nth (fun k => w k = 0) (m + 1) < k1 + 6 := by
  obtain ⟨-, d, hd1, hd2, hpd⟩ := gap k1 hp1
  apply Nat.nth_lt_of_lt_count
  have e1 : Nat.count (fun k => w k = 0) (k1 + 1) = m + 1 := by
    rw [Nat.count_succ, hc1, if_pos hp1]
  have e2 : Nat.count (fun k => w k = 0) (k1 + d + 1) =
      Nat.count (fun k => w k = 0) (k1 + d) + 1 := by
    rw [Nat.count_succ, if_pos hpd]
  have e3 := Nat.count_monotone (fun k => w k = 0) (show k1 + 1 ≤ k1 + d by omega)
  have e4 := Nat.count_monotone (fun k => w k = 0) (show k1 + d + 1 ≤ k1 + 6 by omega)
  omega

lemma gaps : ∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3 ∨
    a n - a (n - 1) = 4 ∨ a n - a (n - 1) = 5 := by
  intro n hn
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set p := fun k => w k = 0 with hpdef
  have hinf := zeros_infinite
  set k1 := Nat.nth p m with hk1
  set k2 := Nat.nth p (m + 1) with hk2def
  have hp1 : p k1 := Nat.nth_mem_of_infinite hinf m
  have hp2 : p k2 := Nat.nth_mem_of_infinite hinf (m + 1)
  have hc1 : Nat.count p k1 = m := Nat.count_nth_of_infinite hinf m
  have hlt : k1 < k2 := Nat.nth_strictMono hinf (by omega)
  have hne : k2 ≠ k1 + 1 := by
    intro h
    have h1 := (gap k1 hp1).1
    rw [← h] at h1
    exact h1 hp2
  have ha1 : a (m + 2 - 1) = k1 + 1 := by
    show Nat.nth p (m + 2 - 1 - 1) + 1 = k1 + 1
    rw [show m + 2 - 1 - 1 = m by omega]
  have ha2 : a (m + 2) = k2 + 1 := by
    show Nat.nth p (m + 2 - 1) + 1 = k2 + 1
    rw [show m + 2 - 1 = m + 1 by omega]
  have hk2lt : k2 < k1 + 6 := next_lt k1 hp1 (m := m) hc1
  rw [ha1, ha2]
  omega

lemma slopes : 1 / t + 1 / u + 1 / v = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h7 : Real.sqrt 5 < 7 := by nlinarith
  have ht : (4 + Real.sqrt 5) ≠ 0 := by positivity
  have hu : (7 - Real.sqrt 5) ≠ 0 := by linarith
  have hv : (1 + 3 * Real.sqrt 5) ≠ 0 := by positivity
  unfold t u v
  field_simp
  nlinarith [h5, hs]

/-- Kimberling: 1/t + 1/u + 1/v = 1 for the slopes, and a(n) - a(n-1) is in {2, 3, 4, 5} for
n >= 2. -/
theorem conjecture : 1 / t + 1 / u + 1 / v = 1 ∧
    ∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3 ∨
      a n - a (n - 1) = 4 ∨ a n - a (n - 1) = 5 :=
  ⟨slopes, gaps⟩

end OMA.S_oeis_a285678

theorem OMA.solution : type_of% @OMA.S_oeis_a285678.main :=
  OMA.S_oeis_a285678.conjecture
