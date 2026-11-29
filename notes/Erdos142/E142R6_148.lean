import FormalConjectures.ErdosProblems.«142»

/-!
Bounds on `Erdos142.r 6 148`, checked in the kernel.

`lower`: Cariboni's 6-AP-free set of 95 points in `[1, 147]` (OEIS A003005 a-file, n = 147) lies
in `[1, 148]`, so `95 ≤ r 6 148`. `upper_of_published`: deleting the point 148 from a set in
`[1, 148]` loses at most one point, so the published `r 6 147 = 95` gives `r 6 148 ≤ 96`.
Ruling out 96 is the exhaustive computation; it is not part of this file.
-/

open Finset

namespace E142R148

open Erdos142

theorem apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let T : Finset ℕ := (Finset.range k).image (fun i => a + i * d)
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hcard : T.card = k := by
      simp [T, Finset.card_image_of_injective _ hinj]
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem bdd (k N : ℕ) :
    BddAbove {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem free_empty (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  have : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
  subst this
  by_contra h
  exact Set.not_isAPOfLength_empty (lt_of_lt_of_le zero_lt_one (not_le.mp h).le) hap

theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

theorem exists_r (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  have hne : ({x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} : Set ℕ).Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, free_empty k, rfl⟩
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem hne (bdd k N)
  exact ⟨S, hS, hf, he⟩

theorem free_mono {k : ℕ} {S T : Set ℕ} (h : S ⊆ T) (hT : T.IsAPOfLengthFree k) :
    S.IsAPOfLengthFree k :=
  fun t ht hap => hT t (ht.trans h) hap

theorem r_succ_le (k N : ℕ) : r k (N + 1) ≤ r k N + 1 := by
  obtain ⟨S, hS, hf, he⟩ := exists_r k (N + 1)
  rw [← he]
  have h1 : (S.erase (N + 1)) ⊆ Finset.Icc 1 N := by
    intro x hx
    have hxS := Finset.mem_of_mem_erase hx
    have hne := Finset.ne_of_mem_erase hx
    have := hS hxS
    simp only [Finset.mem_Icc] at this ⊢
    omega
  have h2 : ((S.erase (N + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k :=
    free_mono (by simp) hf
  have := card_le_r h1 h2
  have h3 := Finset.pred_card_le_card_erase (s := S) (a := N + 1)
  omega

/-- The bitmask of a list of naturals. -/
def maskOf (L : List ℕ) : ℕ := L.foldr (fun x acc => acc ||| (1 <<< x)) 0

theorem testBit_maskOf (L : List ℕ) (x : ℕ) : (maskOf L).testBit x = true ↔ x ∈ L := by
  induction L with
  | nil => simp [maskOf]
  | cons a L ih =>
    simp only [maskOf, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

/-- Witness check: positive points, no repetition, and for every pair `a < b` of points some
`a + (j + 2)(b - a)`, `j < k - 2`, is missing (membership read from the bitmask). -/
def witOK (k : ℕ) (L : List ℕ) : Bool :=
  L.Nodup && L.all (fun a => 1 ≤ a) &&
    L.all fun a => L.all fun b =>
      !(decide (a < b) && (List.range (k - 2)).all fun j => (maskOf L).testBit (a + (j + 2) * (b - a)))

theorem free_of_witOK {k : ℕ} (hk : 1 < k) {L : List ℕ} (h : witOK k L = true) :
    ((L.toFinset : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  simp only [witOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, -⟩, hfree⟩ := h
  rw [apFree_iff hk]
  rintro ⟨a, d, hd, hterms⟩
  have ha : a ∈ L := by simpa using hterms 0 (by omega)
  have hb : a + d ∈ L := by simpa using hterms 1 hk
  have hpair := hfree a ha (a + d) hb
  have hlt : a < a + d := by omega
  have hall : ((List.range (k - 2)).all fun j =>
      (maskOf L).testBit (a + (j + 2) * (a + d - a))) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    have : a + d - a = d := by omega
    rw [this, testBit_maskOf]
    have := hterms (j + 2) (by omega)
    simpa using this
  rw [hall] at hpair
  simp [hlt] at hpair

/-- Cariboni's set for n = 147 (OEIS A003005 a-file, May 20 2018): 95 points in `[1, 147]`. -/
def wit : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 33, 34, 35, 37,
   38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 57, 58, 59, 60, 63, 64, 65, 68, 69, 70, 72, 73,
   74, 75, 77, 82, 84, 87, 88, 89, 90, 93, 94, 95, 97, 98, 99, 100, 102, 103, 105, 107, 108, 109,
   110, 112, 114, 119, 123, 124, 125, 127, 128, 130, 131, 132, 133, 135, 136, 137, 138, 140, 141,
   142, 143, 145, 146, 147]

theorem lower : 95 ≤ r 6 148 := by
  have hok : witOK 6 wit = true := by decide +kernel
  have hnd : wit.Nodup := by decide +kernel
  have hrange : wit.all (fun x => decide (1 ≤ x ∧ x ≤ 148)) = true := by decide +kernel
  have hlen : wit.length = 95 := by decide +kernel
  have hcard : wit.toFinset.card = 95 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  rw [← hcard]
  apply card_le_r _ (free_of_witOK (by norm_num) hok)
  intro x hx
  have := List.all_eq_true.mp hrange x (List.mem_toFinset.mp hx)
  simpa using this

theorem upper_of_published (h : r 6 147 = 95) : r 6 148 ≤ 96 := by
  have h1 : r 6 148 ≤ r 6 147 + 1 := r_succ_le 6 147
  omega

/-- Everything the kernel checks here, in one statement. -/
theorem summary : 95 ≤ r 6 148 ∧ (r 6 147 = 95 → r 6 148 ≤ 96) :=
  ⟨lower, upper_of_published⟩

end E142R148
