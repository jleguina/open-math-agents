import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Seven lonely runners: the prime sieve for p in {13, 31, 59, 89, 101}

Step H3 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H2.R1: for each prime `p` of the group and every `x : Fin 6 → ℕ` with no
`x i` divisible by `p` and one or two `x i` divisible by 7, some `s` has `s * x i % (7 * p)` in
`[p, 6p]` for all `i`, so `s / (7p)` is a lonely time.

Proof. Scaling by a unit mod `7p`, folding signs and sorting reduce `x` to residues
`(1, a1, ..., a5)` mod `p` with `1 ≤ a1 ≤ ... ≤ a5 ≤ p / 2` (`solve_of_sorted`). For each such tuple
the kernel (`mainCheck`, by `decide +kernel`) either finds `s ≤ p / 2` putting all six residues in
`[p/7, 6p/7]` mod `p`, so that `7s` works mod `7p` (bitmask rows, vectorized over `a5` with guard
bits), or checks a certificate covering every lift: with `s = 7α + pβ`, a runner `x ≡ t (mod p)`,
`x ≡ c (mod 7)` is lonely when `(⌊7 (α t mod p) / p⌋ + β c) mod 7 ∈ [1, 5]` (`key_mod`), and the
certificate lists pairs `(α, β)` whose boxes cover all residue vectors `c` mod 7 (`coverOK`, with
`c = 1` on the first slot not divisible by 7 after scaling).
The sieve is that of Rosenfeld (arXiv:2509.14111) with the setup of Trakulthongchai
(arXiv:2511.22427); the seven-runner case itself is a theorem of Barajas and Serra (2008).
-/
namespace LR7

/-! ## Kernel helpers -/

/-- `force x f = f x`, but the kernel evaluates `x` once before continuing. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- Run `f lo`, `f (lo + 1)`, ..., `f (lo + n - 1)` on a state, stopping at the first `none`. -/
def forUp {σ : Type} (f : ℕ → σ → Option σ) : ℕ → ℕ → σ → Option σ :=
  Nat.rec (motive := fun _ => ℕ → σ → Option σ) (fun _ s => some s)
    (fun _ ih lo s => match f lo s with
      | none => none
      | some s' => ih (lo + 1) s')

theorem forUp_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ n lo s s', forUp f n lo s = some s' → ∀ a, lo ≤ a → a < lo + n → P a := by
  intro n
  induction n with
  | zero => intro lo s s' _ a h1 h2; omega
  | succ n ih =>
    intro lo s s' h a h1 h2
    have e : forUp f (n + 1) lo s = (match f lo s with
      | none => none
      | some s'' => forUp f n (lo + 1) s'') := rfl
    rw [e] at h
    rcases hfl : f lo s with _ | s1
    · rw [hfl] at h; exact absurd h (by simp)
    · rw [hfl] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact hf _ _ _ hfl
      · exact ih (lo + 1) s1 s' h a h3 (by omega)

/-! ## Slot sums -/

/-- `slots B f n = ∑_{a < n} f a * 2^(B * a)`: the values `f a` side by side in slots of `B` bits. -/
def slots (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => slots B f n + f n * 2 ^ (B * n)

theorem slots_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) :
    slots B f n < 2 ^ (B * n) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slots, h3]
    calc slots B f n + f n * 2 ^ (B * n) < 2 ^ (B * n) + f n * 2 ^ (B * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (B * n) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slots {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {a r : ℕ}
    (ha : a < n) (hr : r < B) : (slots B f n).testBit (B * a + r) = (f a).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slots_lt (fun a' (ha' : a' < n) => hf a' (by omega))
    rw [slots, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge a n with h | h
    · have h4 : B * (a + 1) ≤ B * n := Nat.mul_le_mul_left B h
      have : B * a + r < B * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a' ha' => hf a' (by omega)) h]
    · have hn : a = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slots_of_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : i < B * n) : (slots B f n).testBit i = (f (i / B)).testBit (i % B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hi
    · exact h
  have := testBit_slots hf (a := i / B) (r := i % B)
    ((Nat.div_lt_iff_lt_mul hB).mpr (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hB)
  rwa [Nat.div_add_mod] at this

theorem testBit_slots_ge {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : B * n ≤ i) : (slots B f n).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slots_lt hf) (Nat.pow_le_pow_right (by norm_num) hi))

theorem slots_mul (m B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    m * slots B f n = slots B (fun a => m * f a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, Nat.mul_add, ih, Nat.mul_assoc]

theorem slots_add (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slots B f n + slots B g n = slots B (fun a => f a + g a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, slots, ← ih]; ring

/-! ## Rows: the level `p` test -/

/-- `s * a mod p` lies in `[p/7, 6p/7]`. -/
def good (p a s : ℕ) : Bool := Nat.ble p (7 * (s * a % p)) && Nat.ble (7 * (s * a % p)) (6 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 7 * (s * a % p) ∧ 7 * (s * a % p) ≤ 6 * p := by
  simp [good, Nat.ble_eq]

/-- Bit `s < W` is set iff `good p a s`. -/
def row (p W a : ℕ) : ℕ := slots 1 (fun s => bif good p a s then 1 else 0) W

theorem row_lt (p W a : ℕ) : row p W a < 2 ^ W := by
  have := slots_lt (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp)
  rw [Nat.one_mul] at this
  exact this

theorem testBit_row {p W a s : ℕ} (hs : s < W) : (row p W a).testBit s = good p a s := by
  have := testBit_slots (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp) hs Nat.zero_lt_one
  simp only [Nat.one_mul, Nat.add_zero] at this
  rw [row, this]
  cases good p a s <;> simp

/-- The rows `0..h` of `p` (with `h = p / 2`, row width `W = h + 1`) in slots of `W + 1` bits. -/
def TB (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (row p (p / 2 + 1)) (p / 2 + 1)
def RR (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 1) (p / 2 + 1)
def OO (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1) - 1) (p / 2 + 1)
def GG (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1)) (p / 2 + 1)

theorem pow_lt_pow_succ' (W : ℕ) : 2 ^ W < 2 ^ (W + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem slotAt_eq (W n : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W) (a : ℕ) (ha : a < n) :
    (slots (W + 1) rows n >>> ((W + 1) * a)) &&& (2 ^ W - 1) = rows a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hb : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => lt_trans (hrow a') (pow_lt_pow_succ' _)
  rcases Nat.lt_or_ge i W with hi | hi
  · rw [testBit_slots hb ha (by omega)]
    simp [hi]
  · simp only [show ¬ (i < W) from by omega, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow a)
      (Nat.pow_le_pow_right (by norm_num) hi))).symm

theorem rowAt_eq (p a : ℕ) (ha : a ≤ p / 2) :
    (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
  slotAt_eq _ _ _ (fun a => row_lt _ _ _) a (by omega)

/-- Guard bit `W` of slot `a` is set iff the slot `m &&& row a` is zero. -/
def zeroBits (T R O G m : ℕ) : ℕ := ((((m * R) &&& T) + O) &&& G) ^^^ G

theorem guard_bit (v W : ℕ) (hv : v < 2 ^ W) : (v + (2 ^ W - 1)).testBit W = decide (v ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · have : (v + (2 ^ W - 1)) / 2 ^ W = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [this]
    simp [Nat.pos_iff_ne_zero.mp h]

theorem testBit_zeroBits_gen (W n m : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W)
    (hm : m < 2 ^ W) (a : ℕ) (ha : a < n) :
    (zeroBits (slots (W + 1) rows n) (slots (W + 1) (fun _ => 1) n)
      (slots (W + 1) (fun _ => 2 ^ W - 1) n) (slots (W + 1) (fun _ => 2 ^ W) n) m).testBit
        ((W + 1) * a + W) = decide (m &&& rows a = 0) := by
  have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
  have hand : ∀ a', m &&& rows a' < 2 ^ W := fun a' => Nat.and_lt_two_pow _ (hrow a')
  have b1 : ∀ a' < n, m < 2 ^ (W + 1) := fun _ _ => by omega
  have b2 : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => by have := hrow a'; omega
  have b3 : ∀ a' < n, (m &&& rows a') < 2 ^ (W + 1) := fun a' _ => by have := hand a'; omega
  have hU : (m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n =
      slots (W + 1) (fun a' => m &&& rows a') n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, slots_mul]
    simp only [Nat.mul_one]
    rcases Nat.lt_or_ge i ((W + 1) * n) with hi | hi
    · rw [testBit_slots_of_lt b1 hi, testBit_slots_of_lt b2 hi, testBit_slots_of_lt b3 hi,
        Nat.testBit_and]
    · rw [testBit_slots_ge b1 hi, testBit_slots_ge b2 hi, testBit_slots_ge b3 hi]
      rfl
  have hY : ((m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n) +
      slots (W + 1) (fun _ => 2 ^ W - 1) n =
      slots (W + 1) (fun a' => (m &&& rows a') + (2 ^ W - 1)) n := by
    rw [hU, slots_add]
  have hb : ∀ a' < n, (m &&& rows a') + (2 ^ W - 1) < 2 ^ (W + 1) := by
    intro a' _
    have := hand a'
    omega
  have hg : ∀ a' < n, 2 ^ W < 2 ^ (W + 1) := fun _ _ => pow_lt_pow_succ' _
  rw [zeroBits, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a normalized tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one or two entries divisible by 7 has a lonely
time `s / (7p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 6 → ℕ, (∀ i : Fin 6, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ y i)).card →
    (Finset.univ.filter (fun i => 7 ∣ y i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (7 * p) ∧ s * y i % (7 * p) ≤ 6 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 6, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _
  refine ⟨7 * s, fun i => ?_⟩
  have h1 : 7 * s * y i % (7 * p) = 7 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts to level `7p` -/

/-- `1 ≤ v ≤ 5`. -/
def okv (v : ℕ) : Bool := Nat.ble 1 v && Nat.ble v 5

theorem okv_iff {v : ℕ} : okv v = true ↔ 1 ≤ v ∧ v ≤ 5 := by simp [okv, Nat.ble_eq]

/-- The time `(7α + pβ) / (7p)` is lonely for a runner `y` with `y ≡ t (mod p)` and `y ≡ c (mod 7)`
when `(⌊7 (α t mod p) / p⌋ + β c) mod 7 ∈ [1, 5]`. -/
theorem key_mod (p α β y t c : ℕ) (hp : 0 < p) (hyt : y % p = t % p) (hyc : y % 7 = c % 7)
    (h : okv ((7 * (α * t % p) / p + β * c) % 7) = true) :
    p ≤ (7 * α + p * β) * y % (7 * p) ∧ (7 * α + p * β) * y % (7 * p) ≤ 6 * p := by
  obtain ⟨h1, h2⟩ := okv_iff.mp h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = α * t % p := ⟨_, rfl⟩
  have hρ : α * y % p = ρ := by rw [hρdef, Nat.mul_mod, hyt, ← Nat.mul_mod]
  obtain ⟨j, hj⟩ : ∃ j, j = 7 * ρ / p := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 7 * ρ % p := ⟨_, rfl⟩
  have h7ρ : 7 * ρ = p * j + f := by rw [hj, hf]; exact (Nat.div_add_mod _ _).symm
  have hfp : f < p := by rw [hf]; exact Nat.mod_lt _ hp
  obtain ⟨m, hm⟩ : ∃ m, m = β * c % 7 := ⟨_, rfl⟩
  have hβ : β * y % 7 = m := by rw [hm, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hjm : (j + β * c) % 7 = (j + m) % 7 := by
    rw [hm]; generalize β * c = X; omega
  rw [← hρdef, ← hj, hjm] at h1 h2
  obtain ⟨r, hr⟩ : ∃ r, r = (j + m) % 7 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (j + m) / 7 := ⟨_, rfl⟩
  have hjmq : j + m = 7 * q + r := by rw [hq, hr]; exact (Nat.div_add_mod _ _).symm
  rw [← hr] at h1 h2
  have hA : α * y = p * (α * y / p) + ρ := by rw [← hρ]; exact (Nat.div_add_mod _ _).symm
  have hB : β * y = 7 * (β * y / 7) + m := by rw [← hβ]; exact (Nat.div_add_mod _ _).symm
  have E : (7 * α + p * β) * y = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by
    calc (7 * α + p * β) * y = 7 * (α * y) + p * (β * y) := by ring
      _ = 7 * (p * (α * y / p) + ρ) + p * (7 * (β * y / 7) + m) := by rw [← hA, ← hB]
      _ = 7 * p * (α * y / p) + 7 * ρ + 7 * p * (β * y / 7) + p * m := by ring
      _ = 7 * p * (α * y / p) + (p * j + f) + 7 * p * (β * y / 7) + p * m := by rw [h7ρ]
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (j + m) + f := by ring
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (7 * q + r) + f := by rw [hjmq]
      _ = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by ring
  have hr5 : p * r ≤ p * 5 := Nat.mul_le_mul_left p h2
  have hr1 : p * 1 ≤ p * r := Nat.mul_le_mul_left p h1
  have hlt : p * r + f < 7 * p := by omega
  rw [E, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- Masks `zm < 64` with one or two bits set. -/
def VMV : ℕ := 282673290876798

def zeroSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => zm.testBit i)
def freeSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => !zm.testBit i)

theorem mem_zeroSlots {zm i : ℕ} : i ∈ zeroSlots zm ↔ i < 6 ∧ zm.testBit i = true := by
  simp only [zeroSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem mem_freeSlots {zm i : ℕ} : i ∈ freeSlots zm ↔ i < 6 ∧ zm.testBit i = false := by
  simp only [freeSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    Bool.not_eq_true']
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem valid_of_card : ∀ zm < 64,
    1 ≤ (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card →
    (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card ≤ 2 → VMV.testBit zm = true := by
  decide +kernel

theorem free_len : ∀ zm < 64, VMV.testBit zm = true →
    1 ≤ (freeSlots zm).length ∧ (freeSlots zm).length ≤ 5 := by
  decide +kernel

/-- `⌊7 (α t_i mod p) / p⌋`, the seventh of the circle where runner `i` sits at time `α / p`. -/
def jv (p : ℕ) (t : List ℕ) (α i : ℕ) : ℕ := 7 * (α * t.getD i 0 % p) / p

theorem jv_lt {p : ℕ} (hp : 0 < p) (t : List ℕ) (α i : ℕ) : jv p t α i < 7 := by
  rw [jv, Nat.div_lt_iff_lt_mul hp]
  have := Nat.mod_lt (α * t.getD i 0) hp
  omega

/-- Bit `c` (`c < 6`) is set iff `okv ((j + β (c + 1)) mod 7)`. -/
def amk (j β : ℕ) : ℕ := slots 1 (fun c => bif okv ((j + β * (c + 1)) % 7) then 1 else 0) 6
def AT : ℕ := slots 6 (fun k => amk (k / 7) (k % 7)) 49
def amask (j β : ℕ) : ℕ := (AT >>> (6 * (7 * j + β))) &&& 63

theorem amask_spec : ∀ j < 7, ∀ β < 7, ∀ c < 6,
    (amask j β).testBit c = okv ((j + β * (c + 1)) % 7) := by
  decide +kernel

theorem amask_lt : ∀ j < 7, ∀ β < 7, amask j β < 64 := by
  decide +kernel

/-- The six bits of `A` spread to positions `0, B, ..., 5B`. -/
def spread (A B : ℕ) : ℕ := slots B (fun a => bif A.testBit a then 1 else 0) 6

/-- `spread A st` for `st ∈ {1, 7, 49, 343}`, by one multiplication. -/
def spr (A st : ℕ) : ℕ :=
  bif Nat.beq st 1 then A else (A * slots (st - 1) (fun _ => 1) 6) &&& slots st (fun _ => 1) 6

theorem spr_eq : ∀ A < 64, ∀ k < 4, spr A (7 ^ k) = spread A (7 ^ k) := by
  decide +kernel

def goSp : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc => force (7 * st) fun st' => force A fun A' => goSp As st' (acc * spr A' st)

/-- The box `∏ₖ A_k` of the grid `[0, 6)^n` (base 7 digits), as a bitmask. -/
def prodSp (l : List ℕ) : ℕ := goSp l 1 1

def idx : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 7 * idx ds

def allb : List ℕ → List ℕ → Bool
  | A :: As, d :: ds => A.testBit d && allb As ds
  | _, _ => true

theorem goSp_spec : ∀ (l ds : List ℕ) (k st acc r : ℕ), l.length = ds.length →
    (∀ d ∈ ds, d < 6) → (∀ A ∈ l, A < 64) → st = 7 ^ k → k + l.length ≤ 4 → acc < 2 ^ st →
    r < st → (goSp l st acc).testBit (r + st * idx ds) = (acc.testBit r && allb l ds) := by
  intro l
  induction l with
  | nil =>
    intro ds k st acc r hl _ _ _ _ _ _
    cases ds with
    | nil => simp [goSp, idx, allb]
    | cons d ds => simp at hl
  | cons A As ih =>
    intro ds k st acc r hl hds hA hst hk hacc hr
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.length_cons] at hk
      have hd : d < 6 := hds d (by simp)
      have hA0 : A < 64 := hA A (by simp)
      have hsp : spr A st = spread A st := by rw [hst]; exact spr_eq A hA0 k (by omega)
      have hb : ∀ a < 6, acc * (bif A.testBit a then 1 else 0) < 2 ^ st := by
        intro a _
        cases A.testBit a <;> simp [hacc]
      have hacc' : acc * spr A st < 2 ^ (7 * st) := by
        rw [hsp, spread, slots_mul]
        exact lt_of_lt_of_le (slots_lt hb) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hidx : r + st * idx (d :: ds) = (r + st * d) + 7 * st * idx ds := by
        simp only [idx]; ring
      have hr' : r + st * d < 7 * st := by
        have : st * d ≤ st * 5 := Nat.mul_le_mul_left st (by omega)
        omega
      rw [goSp, force_eq, force_eq, hidx,
        ih ds (k + 1) (7 * st) (acc * spr A st) (r + st * d) hl
          (fun d' hd' => hds d' (by simp [hd'])) (fun A' hA' => hA A' (by simp [hA']))
          (by rw [hst, Nat.pow_succ, Nat.mul_comm]) (by omega) hacc' hr']
      rw [hsp, spread, slots_mul, Nat.add_comm r, testBit_slots hb hd hr]
      simp only [allb]
      cases A.testBit d <;> simp

theorem allb_63 : ∀ (ds : List ℕ) (l : List ℕ), l.length = ds.length → (∀ A ∈ l, A = 63) →
    (∀ d ∈ ds, d < 6) → allb l ds = true := by
  intro ds
  induction ds with
  | nil => intro l _ _ _; cases l <;> simp [allb]
  | cons d ds ih =>
    intro l hl hA hd
    cases l with
    | nil => simp at hl
    | cons A As =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have h63 : A = 63 := hA A (by simp)
      have hd0 : d < 6 := hd d (by simp)
      simp only [allb, h63, ih As hl (fun A' h => hA A' (by simp [h])) (fun d' h => hd d' (by simp [h])),
        Bool.and_true]
      interval_cases d <;> decide

theorem allb_map (fl : List ℕ) (g h : ℕ → ℕ) (hab : allb (fl.map g) (fl.map h) = true) :
    ∀ i ∈ fl, (g i).testBit (h i) = true := by
  induction fl with
  | nil => simp
  | cons a fl ih =>
    simp only [List.map_cons, allb, Bool.and_eq_true] at hab
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hab.1
    · exact ih hab.2 i hi

/-- The box of `(α, β)`: zero slots and the first free slot (`c = 1`) are conditions, the other free
slots are the coordinates. -/
def boxV (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (α β : ℕ) : ℕ :=
  bif zl.all (fun i => okv (jv p t α i)) && okv ((jv p t α i0 + β) % 7) then
    prodSp (fl.map (fun i => force (jv p t α i) fun j => amask j β)) else 0

/-- The boxes `(α, β)` for the `β < 7` marked in `mask`. -/
def orBeta (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (α mask : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 5, 6].foldl
    (fun acc β => acc ||| (bif mask.testBit β then boxV p t zl i0 fl α β else 0)) 0

/-- Each entry `d` of `as` stands for the value `α = d % 64` with the `β` marked in `d / 64`. -/
def orAll (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (as : List ℕ) : ℕ :=
  as.foldl (fun acc d => acc ||| orBeta p t zl i0 fl (d % 64) (d / 64)) 0

/-- The boxes listed in `as` cover the normalized grid of the zero mask `zm`. -/
def coverOK (p : ℕ) (t : List ℕ) (zm : ℕ) (as : List ℕ) : Bool :=
  match freeSlots zm with
  | [] => false
  | i0 :: fl => Nat.beq (orAll p t (zeroSlots zm) i0 fl as) (prodSp (fl.map (fun _ => 63)))

theorem testBit_foldl_or {β : Type} (l : List β) (f : β → ℕ) (init i : ℕ)
    (h : (l.foldl (fun acc x => acc ||| f x) init).testBit i = true) :
    init.testBit i = true ∨ ∃ x ∈ l, (f x).testBit i = true := by
  induction l generalizing init with
  | nil => left; simpa using h
  | cons a l ih =>
    rcases ih (init ||| f a) h with h1 | ⟨x, hx, h2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · left; exact h1
      · right; exact ⟨a, by simp, h1⟩
    · right; exact ⟨x, by simp [hx], h2⟩

theorem coverOK_sound {p : ℕ} (hp : 0 < p) {t : List ℕ} {zm : ℕ} {as : List ℕ} {i0 : ℕ}
    {fl : List ℕ} (hfs : freeSlots zm = i0 :: fl) (hlen : fl.length ≤ 4)
    (hc : coverOK p t zm as = true) (c : ℕ → ℕ)
    (hcz : ∀ i < 6, zm.testBit i = true → c i = 0)
    (hcf : ∀ i < 6, zm.testBit i = false → 1 ≤ c i ∧ c i ≤ 6) (hc0 : c i0 = 1) :
    ∃ α β, β < 7 ∧ ∀ i < 6, okv ((jv p t α i + β * c i) % 7) = true := by
  rw [coverOK, hfs] at hc
  have heq := Nat.eq_of_beq_eq_true hc
  have hfl : ∀ i ∈ fl, i < 6 ∧ zm.testBit i = false := fun i hi =>
    mem_freeSlots.mp (by rw [hfs]; exact List.mem_cons_of_mem _ hi)
  have hds : ∀ d ∈ fl.map (fun i => c i - 1), d < 6 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have := hcf i (hfl i hi).1 (hfl i hi).2
    omega
  have hfull : (prodSp (fl.map (fun _ => 63))).testBit (idx (fl.map (fun i => c i - 1))) = true := by
    have := goSp_spec (fl.map (fun _ => 63)) (fl.map (fun i => c i - 1)) 0 1 1 0 (by simp) hds
      (fun A hA => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA; norm_num) (by norm_num)
      (by simp; omega) (by norm_num) (by norm_num)
    rw [Nat.zero_add, Nat.one_mul] at this
    rw [prodSp, this, allb_63 _ _ (by simp) (fun A hA => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA; rfl)
      hds]
    rfl
  rw [← heq] at hfull
  rcases testBit_foldl_or _ _ _ _ hfull with h0 | ⟨d, -, hαb⟩
  · simp at h0
  rcases testBit_foldl_or _ _ _ _ hαb with h0 | ⟨β, hβ, hbox'⟩
  · simp at h0
  have hβ7 : β < 7 := by simp at hβ; omega
  set α := d % 64
  have hbox : (boxV p t (zeroSlots zm) i0 fl α β).testBit (idx (fl.map (fun i => c i - 1))) = true := by
    cases hm : (d / 64).testBit β
    · rw [hm, cond_false] at hbox'; simp at hbox'
    · rw [hm, cond_true] at hbox'; exact hbox'
  refine ⟨α, β, hβ7, ?_⟩
  unfold boxV at hbox
  cases hcond : ((zeroSlots zm).all (fun i => okv (jv p t α i)) && okv ((jv p t α i0 + β) % 7))
  · rw [hcond] at hbox; simp at hbox
  rw [hcond, cond_true] at hbox
  simp only [force_eq] at hbox
  rw [Bool.and_eq_true, List.all_eq_true] at hcond
  have hspec := goSp_spec (fl.map (fun i => amask (jv p t α i) β)) (fl.map (fun i => c i - 1))
    0 1 1 0 (by simp) hds
    (fun A hA => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      exact amask_lt _ (jv_lt hp t α i) _ hβ7)
    (by norm_num) (by simp; omega) (by norm_num) (by norm_num)
  rw [Nat.zero_add, Nat.one_mul] at hspec
  rw [prodSp, hspec] at hbox
  simp only [Nat.testBit_one_zero, Bool.true_and] at hbox
  have hall := allb_map fl _ _ hbox
  intro i hi
  cases hz : zm.testBit i
  · have hmem : i ∈ freeSlots zm := mem_freeSlots.mpr ⟨hi, hz⟩
    rw [hfs] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hc0, Nat.mul_one]; exact hcond.2
    · have h1 := hall i hmem
      have hci := hcf i hi hz
      rw [amask_spec _ (jv_lt hp t α i) _ hβ7 _ (by omega)] at h1
      rwa [show c i - 1 + 1 = c i by omega] at h1
  · rw [hcz i hi hz, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (jv_lt hp t α i)]
    exact hcond.1 i (mem_zeroSlots.mpr ⟨hi, hz⟩)

/-- Read 13-bit digits until a zero digit. -/
def readA : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n => bif Nat.beq (n % 8192) 0 then ([], n / 8192) else
      (n % 8192 :: (readA k (n / 8192)).1, (readA k (n / 8192)).2)

def zmStep (p : ℕ) (t : List ℕ) (zm n : ℕ) : Option ℕ :=
  bif VMV.testBit zm then
    (bif coverOK p t zm (readA 10 n).1 then some (readA 10 n).2 else none)
  else some n

/-- Every zero mask with one or two bits has a cover, read from the certificate `c`. -/
def liftOK (p : ℕ) (t : List ℕ) (c : ℕ) : Bool := (forUp (zmStep p t) 64 0 c).isSome

theorem liftOK_sound {p : ℕ} {t : List ℕ} {c : ℕ} (h : liftOK p t c = true) :
    ∀ zm < 64, VMV.testBit zm = true → ∃ as, coverOK p t zm as = true := by
  rw [liftOK, Option.isSome_iff_exists] at h
  obtain ⟨c', hc'⟩ := h
  intro zm hzm hv
  refine forUp_sound (P := fun zm => VMV.testBit zm = true → ∃ as, coverOK p t zm as = true)
    ?_ 64 0 c c' hc' zm (Nat.zero_le _) (by omega) hv
  intro a s s' hs ha
  rw [zmStep, ha, cond_true] at hs
  cases hcov : coverOK p t a (readA 10 s).1
  · rw [hcov] at hs; simp at hs
  · exact ⟨_, hcov⟩

def inv7 (c : ℕ) : ℕ := c ^ 5 % 7

theorem inv7_spec : ∀ c < 7, 1 ≤ c → inv7 c * c % 7 = 1 := by decide +kernel
theorem mul7_ne : ∀ a < 7, ∀ b < 7, 1 ≤ a → 1 ≤ b → 1 ≤ a * b % 7 := by decide +kernel

theorem Q_of_lift {p : ℕ} (hp : 0 < p) {t : List ℕ} {c : ℕ} (hl : liftOK p t c = true) : Q p t := by
  intro y hy hlo hhi
  -- the mask of the slots divisible by 7
  let zf : ℕ → ℕ := fun i => if h : i < 6 then (if 7 ∣ y ⟨i, h⟩ then 1 else 0) else 0
  have hzf : ∀ a < 6, zf a < 2 ^ 1 := by
    intro a ha; simp only [zf, ha, dite_true]; split <;> norm_num
  obtain ⟨zm, hzm⟩ : ∃ zm, zm = slots 1 zf 6 := ⟨_, rfl⟩
  have hzm64 : zm < 64 := by rw [hzm]; simpa using slots_lt hzf
  have hbit : ∀ i : Fin 6, zm.testBit i = decide (7 ∣ y i) := by
    intro i
    have := testBit_slots hzf (a := i) (r := 0) i.isLt Nat.zero_lt_one
    rw [Nat.one_mul, Nat.add_zero] at this
    rw [hzm, this]
    simp only [zf, i.isLt, dite_true, Fin.eta]
    split <;> simp [*]
  have hcard : (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card =
      (Finset.univ.filter (fun i => 7 ∣ y i)).card := by
    congr 1; ext i; simp [hbit i]
  have hv : VMV.testBit zm = true := valid_of_card zm hzm64 (by omega) (by omega)
  obtain ⟨as, has⟩ := liftOK_sound hl zm hzm64 hv
  obtain ⟨hf1, hf5⟩ := free_len zm hzm64 hv
  obtain ⟨i0, fl, hfs⟩ : ∃ i0 fl, freeSlots zm = i0 :: fl := by
    cases h : freeSlots zm with
    | nil => rw [h] at hf1; simp at hf1
    | cons i0 fl => exact ⟨i0, fl, rfl⟩
  have hlen : fl.length ≤ 4 := by rw [hfs] at hf5; simp at hf5; omega
  obtain ⟨hi06, hi0z⟩ := mem_freeSlots.mp (by rw [hfs]; exact List.mem_cons_self)
  -- residues mod 7
  let cr : ℕ → ℕ := fun i => if h : i < 6 then y ⟨i, h⟩ % 7 else 0
  have hcr0 : ∀ i < 6, zm.testBit i = true → cr i = 0 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : 7 ∣ y ⟨i, hi⟩ := of_decide_eq_true h1.symm
    simp only [cr, hi, dite_true]
    exact Nat.mod_eq_zero_of_dvd h7
  have hcr1 : ∀ i < 6, zm.testBit i = false → 1 ≤ cr i ∧ cr i ≤ 6 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : ¬ 7 ∣ y ⟨i, hi⟩ := of_decide_eq_false h1.symm
    simp only [cr, hi, dite_true]
    have h2 := Nat.mod_lt (y ⟨i, hi⟩) (show 0 < 7 by norm_num)
    have h3 : y ⟨i, hi⟩ % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨hc01, hc06⟩ := hcr1 i0 hi06 hi0z
  obtain ⟨d, hd⟩ : ∃ d, d = inv7 (cr i0) := ⟨_, rfl⟩
  have hd7 : d < 7 := by rw [hd]; exact Nat.mod_lt _ (by norm_num)
  have hdc : d * cr i0 % 7 = 1 := by rw [hd]; exact inv7_spec _ (by omega) hc01
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, Nat.zero_mul] at hdc; simp at hdc
    · exact h
  let c' : ℕ → ℕ := fun i => d * cr i % 7
  have hc'z : ∀ i < 6, zm.testBit i = true → c' i = 0 := by
    intro i hi hz; simp only [c', hcr0 i hi hz, Nat.mul_zero, Nat.zero_mod]
  have hc'f : ∀ i < 6, zm.testBit i = false → 1 ≤ c' i ∧ c' i ≤ 6 := by
    intro i hi hz
    obtain ⟨h1, h2⟩ := hcr1 i hi hz
    have h3 := Nat.mod_lt (d * cr i) (show 0 < 7 by norm_num)
    exact ⟨mul7_ne d hd7 (cr i) (by omega) hd1 h1, by show d * cr i % 7 ≤ 6; omega⟩
  have hc'0 : c' i0 = 1 := hdc
  obtain ⟨α, β, hβ7, hall⟩ := coverOK_sound hp hfs hlen has c' hc'z hc'f hc'0
  refine ⟨7 * α + p * (β * d % 7), fun i => ?_⟩
  have hi := hall i i.isLt
  have hcong : (jv p t α i + (β * d % 7) * cr i) % 7 = (jv p t α i + β * c' i) % 7 := by
    have e1 : (β * d % 7) * cr i ≡ β * d * cr i [MOD 7] := Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
    have e2 : β * (d * cr i % 7) ≡ β * (d * cr i) [MOD 7] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
    have e3 : (β * d % 7) * cr i ≡ β * (d * cr i % 7) [MOD 7] := by
      refine e1.trans ?_
      rw [Nat.mul_assoc]
      exact e2.symm
    exact Nat.ModEq.add_left _ e3
  rw [← hcong] at hi
  have hcri : cr i = y i % 7 := by simp [cr, i.isLt]
  apply key_mod p α (β * d % 7) (y i) (t.getD i 0) (cr i) hp
  · rw [← hy i, Nat.mod_mod]
  · rw [hcri, Nat.mod_mod]
  · exact hi

/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftOK p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a5)`, `lo ≤ a1 < lo + n`, `a5 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  force (p / 2) fun h =>
  force (TB p) fun T => force (RR p) fun R => force (OO p) fun O => force (GG p) fun G =>
  force (2 ^ (h + 1) - 1) fun M =>
  force ((T >>> ((h + 1 + 1) * 1)) &&& M) fun m0 =>
  forUp (fun a1 s =>
    force (m0 &&& ((T >>> ((h + 1 + 1) * a1)) &&& M)) fun m1 =>
    forUp (fun a2 s =>
      force (m1 &&& ((T >>> ((h + 1 + 1) * a2)) &&& M)) fun m2 =>
      forUp (fun a3 s =>
        force (m2 &&& ((T >>> ((h + 1 + 1) * a3)) &&& M)) fun m3 =>
        forUp (fun a4 s =>
          force (m3 &&& ((T >>> ((h + 1 + 1) * a4)) &&& M)) fun m4 =>
          force (zeroBits T R O G m4 >>> ((h + 1 + 1) * a4)) fun K =>
          bif Nat.beq K 0 then some s else
          forUp (fun a5 s =>
            bif K.testBit ((h + 1 + 1) * (a5 - a4) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5] s
            else some s) (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a5)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (hp : 0 < p)
    (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
      a5 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5] := by
  simp only [mainCheck, force_eq] at h
  have hra : ∀ a ≤ p / 2,
      (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 hlo hhi h1 h12 h23 h34 h45 h5
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5]) ?_ n lo cs cs' h a1 hlo hhi h1
      a2 a3 a4 a5 h12 h23 h34 h45 h5
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 g12 g23 g34 g45 g5
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ p / 2 →
      Q p [1, b1, c2, c3, c4, c5]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega) b3 b4 b5 g23 g34 g45 g5
  intro c2 s2 s2' hs2 c3 c4 c5 k23 k34 k45 k5
  refine forUp_sound (P := fun d3 => ∀ d4 d5, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 k34 k45 k5
  intro d3 s3 s3' hs3 d4 d5 l34 l45 l5
  refine forUp_sound (P := fun e4 => ∀ e5, e4 ≤ e5 → e5 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 l45 l5
  intro e4 s4 s4' hs4 e5 m45 m5
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h] at hs4
  set m4 := row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) b1 &&& row p (p / 2 + 1) c2 &&&
    row p (p / 2 + 1) d3 &&& row p (p / 2 + 1) e4 with hm4
  have hm4lt : m4 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = decide (m4 &&& row p (p / 2 + 1) a5 = 0) := by
    intro a5 ha5 ha5'
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m4 a5 hm4lt ha5']
    congr 1
    have : (p / 2 + 1 + 1) * a5 = (p / 2 + 1 + 1) * e4 + (p / 2 + 1 + 1) * (a5 - e4) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha5]
    omega
  have hgood : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = false → Q p [1, b1, c2, d3, e4, a5] := by
    intro a5 ha5 ha5' hf
    rw [hK a5 ha5 ha5'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)) 0
  · rw [hk0, cond_false] at hs4
    refine forUp_sound (P := fun f5 => e4 ≤ f5 → f5 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5]) ?_ _ e4
      s4 s4' hs4 e5 m45 (by omega) m45 m5
    intro f5 s5 s5' hs5 hf5 hf5'
    cases hbit : (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (f5 - e4) + (p / 2 + 1))
    · exact hgood f5 hf5 hf5' hbit
    · rw [hbit, cond_true] at hs5
      unfold liftStep at hs5
      split at hs5
      · simp at hs5
      · rename_i c cs
        cases hl : liftOK p [1, b1, c2, d3, e4, f5] c
        · rw [hl] at hs5; simp at hs5
        · exact Q_of_lift hp hl
  · have hk : zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4) = 0 :=
      Nat.eq_of_beq_eq_true hk0
    exact hgood e5 m45 m5 (by rw [hk]; simp)

/-! ## Normalization: scale by a unit, fold signs, sort -/

theorem neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
    (N - 1) * w % p = p - w % p := by
  have hsum : ((N - 1) * w + w) % p = 0 := by
    have : (N - 1) * w + w = N * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
    rw [this]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hN w)
  have h1 := Nat.mod_lt ((N - 1) * w) hp
  have h2 := Nat.mod_lt w hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk0 | hk0
      · have : k = 0 := by omega
        rw [this, Nat.mul_zero] at hk
        omega
      · omega
    · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
      omega
  rw [hk1, Nat.mul_one] at hk
  omega

theorem solve_of_sorted (p : ℕ) (hP : p.Prime) (hp7 : 7 < p)
    (hQ : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 → a5 ≤ p / 2 →
      Q p [1, a1, a2, a3, a4, a5]) :
    ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) → 1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
      (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
      ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p := by
  intro x hx hlo hhi
  have hp0 : 0 < p := by omega
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hx 0)).symm hP.one_lt
  have hco : Nat.Coprime p 7 := (Nat.coprime_primes hP (by norm_num)).mpr (by omega)
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu7 : u % 7 = 1 := hu2
  have hb0 : u * x 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]; exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * x 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * x i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
  let f : Fin 6 → ℕ := fun i => if u * x i % p ≤ p / 2 then u * x i % p else p - u * x i % p
  have hf : ∀ i, 1 ≤ f i ∧ f i ≤ p / 2 := by
    intro i
    have h1 := hbne i
    have h2 := Nat.mod_lt (u * x i) hp0
    simp only [f]
    split <;> omega
  have hf0 : f 0 = 1 := by
    simp only [f, hb0]
    split <;> omega
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hm : ∀ i j : Fin 6, i ≤ j → f (Tuple.sort f i) ≤ f (Tuple.sort f j) := fun i j h => hmono h
  have hg0 : f (Tuple.sort f 0) = 1 := by
    have h1 := hm 0 ((Tuple.sort f).symm 0) (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hf0] at h1
    have := (hf (Tuple.sort f 0)).1
    omega
  have hQt := hQ (f (Tuple.sort f 1)) (f (Tuple.sort f 2)) (f (Tuple.sort f 3))
    (f (Tuple.sort f 4)) (f (Tuple.sort f 5))
    (by have := hm 0 1 (by decide); omega) (hm 1 2 (by decide)) (hm 2 3 (by decide))
    (hm 3 4 (by decide)) (hm 4 5 (by decide)) (hf _).2
  have hget : ∀ i : Fin 6, [1, f (Tuple.sort f 1), f (Tuple.sort f 2), f (Tuple.sort f 3),
      f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 = f (Tuple.sort f i) := by
    intro i
    fin_cases i
    · simp [hg0]
    all_goals rfl
  let e : Fin 6 → ℕ := fun i => if u * x (Tuple.sort f i) % p ≤ p / 2 then 1 else 7 * p - 1
  let y : Fin 6 → ℕ := fun i => e i * (u * x (Tuple.sort f i)) % (7 * p)
  have hy : ∀ i : Fin 6, y i % p = [1, f (Tuple.sort f 1), f (Tuple.sort f 2),
      f (Tuple.sort f 3), f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 := by
    intro i
    rw [hget i]
    simp only [y, e, f]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 7 rfl)]
    by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
    · rw [if_pos hc, if_pos hc, Nat.one_mul]
    · rw [if_neg hc, if_neg hc]
      exact neg_mod (7 * p) p _ hp0 (Dvd.intro_left 7 rfl) (by omega) (hbne _)
  have h7y : ∀ i : Fin 6, 7 ∣ y i ↔ 7 ∣ x (Tuple.sort f i) := by
    intro i
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have he : e i % 7 = 1 ∨ e i % 7 = 6 := by
      simp only [e]
      split
      · left; rfl
      · right; omega
    simp only [y]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), Nat.mul_mod, Nat.mul_mod u, hu7, Nat.one_mul,
      Nat.mod_mod]
    have hr := Nat.mod_lt (x (Tuple.sort f i)) (show 0 < 7 by norm_num)
    generalize x (Tuple.sort f i) % 7 = r at hr ⊢
    rcases he with he | he <;> rw [he] <;> interval_cases r <;> simp
  have hcard : (Finset.univ.filter (fun i => 7 ∣ y i)).card =
      (Finset.univ.filter (fun i => 7 ∣ x i)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Tuple.sort f) (fun i => h7y i))
  obtain ⟨s, hs⟩ := hQt y hy (by omega) (by omega)
  refine ⟨s * u, fun j => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, Tuple.sort f i = j := ⟨(Tuple.sort f).symm j, Equiv.apply_symm_apply _ _⟩
  have hsi := hs i
  simp only [y, e] at hsi
  have hmul : s * (u * x (Tuple.sort f i)) = s * u * x (Tuple.sort f i) := by ring
  by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
  · rw [if_pos hc, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
    exact hsi
  · rw [if_neg hc, Nat.mul_mod_mod] at hsi
    have hre : s * ((7 * p - 1) * (u * x (Tuple.sort f i))) =
        (7 * p - 1) * (s * u * x (Tuple.sort f i)) := by ring
    rw [hre] at hsi
    by_cases hz : s * u * x (Tuple.sort f i) % (7 * p) = 0
    · exfalso
      have : (7 * p - 1) * (s * u * x (Tuple.sort f i)) % (7 * p) = 0 := by
        rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
      omega
    · rw [neg_mod (7 * p) (7 * p) _ (by omega) (dvd_refl _) (by omega) hz] at hsi
      have := Nat.mod_lt (s * u * x (Tuple.sort f i)) (show 0 < 7 * p by omega)
      omega

-- p = 13, a1 in [1, 6]: 126 prefixes, 1 bad tuples
theorem c13_0 : mainCheck 13 1 6
    [0x00810c21e0c000b819c280017033850001006708083000181b3060007c0ce1320c7830000c10f040007409e080001831409e080019839c10000f027839421e08000b814031e08000e819c280020094059c100003039869424814f040007c0ce14000406d02e60c000b81cc34e14f04000841e608000f019c2c610f06000f037817307382] = some [] := by
  decide +kernel

theorem sorted13 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 13 / 2 → Q 13 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 6 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c13_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol13 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 13 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 13 ≤ s * x i % (7 * 13) ∧ s * x i % (7 * 13) ≤ 6 * 13 :=
  solve_of_sorted 13 (by norm_num) (by norm_num) sorted13

-- p = 31, a1 in [1, 1]: 680 prefixes, 10 bad tuples
theorem c31_0 : mainCheck 31 1 1
    [0x0f020007c10001e08f83000161cf0c0002c39e18000f847c08001f040000c23e0c0003859c5000070b38a0002e09f020002423e0c0003851c6800070a38d0002811b06f82000181a71a0003034e34000d843033e0e71a0001c2f22800188e1c34e36714000c470e1a71b38a,
    0x7c08001f020002423e0c0005872c28000b0e5850002e10f10f810003e040002847c1800131d38c000263a7180001c0e43df040005c22e0c00120b3c400024167880001e05f040009c6800271a0002c2340ce0b38d000783400128a382c43271a0009451c1621938d,
    0x1e04000d837c10001b06f820004e367120009c6ce24000a04681be04000f833c10001f067820004624f0a0008c49e14000f837c08000b065820000a16718000142ce3000138a7814e300007870001e1c0007049c61e1c001c8700016207187870001620718787,
    0x7c08001f020007c200007107860000e20f0c0003413e11f020007c08000b065820000614b0e0000c2961c000c033c2be04000f840001820f0a0003041e14000f037823e0400138c0004e30000d837c24e3000078c0004e3470f38c0004e3470f38c,
    0x0f810003e040007830004624f0c0008c49e18000f017c18001f020003c20a080004853c4000090a7880001a14708b827c08000f082820001c14f100003829e20000f023c43e040004853c3000090a7860003e11f06000a42f818000205c071e20f0c000102e038f10786,
    0x181be040003037c08000606f810001e140007850002c0dd027850003e08000f82000663cf0c000cc79e180007827c20001f040009061e2000120c3c40001e02e837c10000f0e7860001e1cf0c0007c0be10001f050004e2cf0c7850004e2cf0c785,
    0x0c13e040001827c08000f060009c5ce2400138b9c48002712f830001209f020003413e0400138a0004e280007073c13c127140003413e040005063c28000a0c7850003e05f087850000e34f100001c69e20000287280be0c001f0a000161cf0b38a000161cf0b38a,
    0x1f060002413e04000f830000c227140001844e28000f014c13e0c0004827c08001f06000343c6300006878c60001e029827c18001308f810001e140007850003e09e027850000e1a7180001c34e30000e82780be0c001f050001a227147850001a22714785,
    0x0c0df02000241be04000b837c08000e0e7850001c1cf0a0000c4be067167850003e10000f840001218f0a0002431e14000e837c0be100007820000a1a7160001434e2c000b847c100006187860000c30f0c0002c1b805f040000c37c1400028c3434e2cf0a0001461a1a716785,
    0x0f080003c10a040007821408000b105850001620b0a0005c0aa09f080003c10a040007821408000b0c5850001618b0a0007c13e100007830000e1731c0001c2e638000a027c0be0c000606cc70000c0d98e0003e09f060001829e3800138c9c5c23f31c0009c64e2e11f98e] = some [] := by
  decide +kernel

-- p = 31, a1 in [2, 2]: 560 prefixes, 75 bad tuples
theorem c31_1 : mainCheck 31 2 1
    [0x1e04000f820003a0cf0c0007419e1800170e9c30000b08c827c08001f04000541ce28000a839c5000161f3850002e09f02000441ce340008839c68001e1d385000281311ef820000a0e71a0001c2f228000b830834e367140001c2f228000b830834e367140001c37c3f111e0d,
    0x7c08001f020006c21e18000d843c30001e1d385000101731cf810003e04000e833c30001d067860005c3a70c000cc7be080003033c40000606788000783a70a0003c0be0800138d0007834000f039c54e34001e0d0003c0e71538d000522be1fe0d,
    0x0781000060df040000c1be080003031c4800200dc890004e25f02000781be08000f037c10002714000e450002314f81000060df04000141ce34001186f068000206e828c7ce340002839c6800230de0d000040dd0518f9c68003e140000860e0e61738a000322cc1bc8a,
    0x0f020000c1be080001837c100009107870000a1b30e0002c40e1df020000c1be0800198f000360e714000f87800131ef810001e11f040002c1ce2c001185e45800261b0897414e2c0004853c38003e1e0004c23e08a0b98f000182f30a0001469a147167870004e1a70bf0f,
    0x3c08000306f82000060df040002441e1c000286cc38000b103877c08000906f82000120df04000242be10001285e448000f04f810000a0df040001818e24000385e448001f04e843830e340002837c2000060d9870000230b104822429e1c001d09cc280004067051c68e24b0e000f06ce1620dc89,
    0x0781000060df040000c1be080003893c3800050d9870004424f0ef810003c0df040003011e20000b033c4000030b9880003a0cc0af81000060df04000141ce34000385e450001506f821834e340004843c3800070b9870004e31f047870004217c100002828e34f105870007c3f311987,
    0x3c08000306f82000060df040002c1ce2400150f9c30000b103867c0800120598e0000c0b31c0008c49e14000f0e9c2800331ef81000060df04000141ce3000170e9c28000706f82c474e30000787000661c000e04cc79e1c001c8700016207187870003c3b311987,
    0x1e040005047c10000308f820001215f08000507ce140007827c08000306f82000060df040003433e0c000f0fcc38000710a027c08001406d820004e24001c89000240c50c9829c48000708f83000183f30e0006013e0c10b98f0007c24000185144081c61b389000743ba1fc89,
    0x1e040001837c10000306f82000120e71200088372240012895013e040005857c10000c04788000161cf100000c2e6200007084813e040001037c10000308f8300048179120007c12e0c70b38a0000e11f06000842e6200004857810c0cf10000843f82000128a3c23e0e712000cc3c22e50d988,
    0x1f020007c08000c047860000a0cf0c000483ce1800138c6013e04000f81000060df040003044e28000385e450001308f827c08000306f8200018227140001c2f2280009847c13e0400138d00078340008839c64e3400078d000220e71938d0004e1b111e0d,
    0x3e04000f810001815f040002c1ce2c001185e45800271338b7c08001f02000181be08000c839c6000050de0c0001e11f04f81000663c0013896c20003e1e0005c24e2df020002c31610001f0f000463a71998f000121cb180002833a1271938b0003c3be1fe0c,
    0x3e04000f81000120b31e0002c1ce2c000286e45800271338b7c08001f020000c1be080002839c6800230de0d0002611f04f81000020df040009c500039140002013e067140000c69e140013061c28001f0488f1469e14001f0a0004634f1138a000322e70bc8a,
    0x0f810003e04000683cc78000b0738b00046179160009c4ce2df020007c08001f040001419e180014099c300005127867c08001f040003c1be10001285e450001e08d027c08000306f84000461670c000c87663df040004c2f2180002839053610f0c000882a43f915386,
    0x1f020007c08000506f820000c0c7120001c2f2240002859c5ce255020007c08000606f82000320e718000587e6200004086c14231f020007c20001f08000507ce14000e027c23e04000f840000e17c180007c14e31f08000f04f218000183906ce25f08000845e61e70bc89,
    0x1f020007c08000506f820000c0c7120008037224000f849c4ba04000f81000060df040002c34e28001086e450001e0590e7c08000306f820000c0df080008044e14000f84382be0400138d0007834000f823c34e3400078d0001e1df0738d0004c15115e0d,
    0x7c08001f02000441ce340003031c4800070bc89000100f31f3897c08001f020007c10000506786000522a70c0009451e19f020007c10001f08000182f2240006036c23e04000f840000817c1a0002442e11f04000d84f2180005050c1ce25f08000982f836813386,
    0x3e04000f810000c0df04000641ce3000070ef878000f08f827c08001f020000c1be080002839c6800070bc8a0003c0b21cf81000140df040002c19610000185cc40000a047887c08000a06f8400044173100003433e08f10000c42f820000c038864e367140009c2d037c19988,
    0x1f020007c08000606f82000160cb08000587e6200007847c13e04000f81000060df040000c19e1c001205cc380027147877c08000a06f82000160cb08000507ce140011893c2be0400138c0007830000702cc74e3000078c0004e3470f38c0007c3de1de0c,
    0x3e04000f810002a0df040002823e0c000306cc38001e0580e7c08001f020002c23e080006069c6800230de0d0002611f04f81000040df040009c500039140005c0ba0a7140001423e0c000385cc3800331ef823c38003e14000741ce36714000404c81b30fc8a,
    0x7c08001f02000541be080005047c180038131860002a08f0cf810003e040005847c1000070f38d0000e179140004c23e09f02000081be080001847c1800240bc8900042293041897c08000508f83000183230c000542320cb10d82000542b90c0006823e0e712000706e22ac19186,
    0x0f810003e04000a037c10000506786000222e70c0009c4ce2df020007c08000b08f820000e1e71a0001c2f2280009847c13e04000c037c10000908f830000e179140004021a22714f810002c11f06000102f834000c822c40638f0c000a057218000304541cc34f0c0001c29c3b917186,
    0x7c08001f020000c1be08000e833c30003c1f3860002611f04f810003e040001837c10001d06786000783e70c0004c23e09f02000501161400138a0007228000f811414e2800138d0007834000e822444e34001f0a000120e71a38a0000a15c1bc8a,
    0x0f810003e040001837c1000050738d000421b9140004c23e09f020007c08000306f82000060cf0e0001c3661c000c843c3be040005823c28000d10785000022270a000301bc08e0af81000220cf0e0008834e140003021c61e1cf0a000643a6140006039c68c1a7180008033833915385,
    0x0f810003e04000d843c30000b0d38a0000e179140001c23e0c318f810003e04000f82000140e712000803f224001389143be04000f820003c0e712000142f22400138a7c0800271a000f068001508e829c68000f1a0002024624f0d38d000722bc19e0d,
    0x1f020007c0800110738d0000a0e71a0001c2f2280001097418e35f020007c08001f040001419e180014099c300005127867c08001f04000302be10000185cc40000f0af827c08000c06f840000e173100007c21619f04000842f8200000833844e28f0c000a04c616311386,
    0x0f810003e040003851c38000306787000481730e0009c51e1df020007c08001f040001419e180014099c300005127867c08001f04000741be10001f0e9c28000f0af827c08001206786000441c70c0001c63e11f040004c2f2180004031c69c1cf0c000902ec3fc19386,
    0x3e04000f810000e0cf0a0002c39e140001079c28000c0f98e7c08001f020007c10001f0800084352240006036c23e04000f82000160cb0e000787661c0001066c1be08f020007c2000050d3850001615c08f82000121f30a0009c49e15b08000c06221f913385,
    0x3e04000f810003e0c000f830005c3a70c0007c10619f060007c08000d0ef820004e28001c8a0002e05d0538a0001611f040001820e24001205e44800060c6086c10625f020007c18001e1d3860001a214087827c18003e14000042be0c70f38a0007c3e70bc8a,
    0x1f020007c08000206f820000611f06000883722400108a4c10625f020007c08000206f820000611f060004c3f224000e829c4be040005823c2800010e785000022270a0001023c08f0af81000160cf0a0003064e14000182541ce30f0a000443e614000204681ce24f0a000306e623915c89,
    0x1f020007c08001806f820001211f0600080472280008042c34e29f020007c0800331c0002423e0c001f0e0003c09b0398e0001608f0a0000439e140000889c28000408f023c2be04000b047c18003e1c0004811418f0b98e000221f30a0009868c0e71738a0006423e1d385,
    0x1f020007c08000f06785000021cf0a0004450e1400130a3c2be04000f810003e080001867c200009159880001c21704f810003e08000e837c20001e1d9870000419b06f823c08000d06f84000222270a0003c36639f04000c046614000e049c48c28f0a0008c36837311385,
    0x1f020007c0800090798e000260e712000182f22400028b9c53e04000f810000a0df08000741be10001f0e9c28000a0a4877c23e04000782000120df080008437224000f817c10001c06f84000783a70a0003c18c21f04000304e614000a833c21e16712000b87401a70bc89,
    0x1f020007c08000b0cf820001e18f0e000f878000c064027c0e63c000f810000a0df04000141be10000306cc38001f067877c08000506f820002410f0a000f878001908f81cc78000306f840000a1a70a0001414e2e11a785000281b90a0007c20e0e71338d0007c3fc1b385,
    0x0f810003e040007847c1000090a7870007c3c00130d5c0e63c000f810002a0df040002c19e180009079c30001f046867c08001506d820001a15f06000f878001a08f827c08001a08f830000a1670c0000414625f0738c000741f90a0003021a20f067860004e17e1fe0c,
    0x7c08001f020004421e0cf0a0002429e1c001f0f000180c908f81cc78001f020007c10000b06787000421b30e0009c6be09d020007c10000d0738b0007c3c0000837c1663c0002859c5800050bc8b0004a2e71af820003c1d90a0001834c367167870004223e1f987,
    0x1f020007c08001b087860001210f0e0001c2e61c0005862c43e04000f810003e080005833c3800210d987000663dc04b810003e080003093c4000070b9880001c11f04f810004e34001e0d0002a11d0538d00072340002835420a2271a000605a83060be0d,
    0x1f020007c080014087820002410f0a000f878001908f81cc78001f02000541b6080002867c18003e1e000303be09f02000501b6080003847c1800220dc890003e09406f810000c11f06000a448e14000c834c24e24f0a000a83f214000e834824e24f0a0000437c3d813185,
    0x0f810003e04000a836c1000050cf830007c3c000d047c13e04000f810000c08f0a0002c39e14001f0f0000a08f0af81000040df040001c23e0c000386cc4000070e7887c08000608f83000302a70a0007414a259067850000e2390a0000c68e0cb10585000261fe1fc8a,
    0x7c08001f020001423e0c0006857c18003e1e0001429e11006f810003e04000f820002e12716000f878000808f82cc78001f040006c18e24000286e448001008f827c08001b063890000a1b912000581c432616f82000062cf120003c41e15d062890006623e1fc89,
    0x3e04000f810003e0c000f83000441e70c0003c3380cf020007c08000b08f820000a10f10000842e6200003873c43e040005847c10000e0a7880004c17310000141663df020007c18002a1d3850003a11f04f830005217c0c0001c34c2df06000c45fc3860b988,
    0x0f810003e040007847c18000708f8300042173100001c39e21f020007c08001f040006c18e24000286e448001008f827c08001f040000c51e20000385cc40000e08f827c08000c0af8300040179120000863e0df040004428e24000185501cc24f10000c83f43e50bc89,
    0x0302586000140df02000281be040002053c3000270a9870001e1df025860003e08000f820000a0cf0c000883ce180011891008e1df040007c10001b063890007c3b9120006c0a012316f82000360c712000f877224000d81402462df040003c6800051138d000222a10de0d,
    0x6013e04000c027c08001804f810000634f0a0001434e14000701945ba0a71a0006013e0400198f0001a1e318000f87800231d38ccc78001f080007c2000230de0c0003e0a718f840003e10001f0f0001a0df0998f000241bc0a0003c31e15f080003078a1bc1b385,
    0x0381cc78001804f810003009f020000c1be1000160f9c3000160738b7c13e040004827c08000904f810001c1a714000e87ce1800190e2013a0731e0005c12e0400138d0007834000f823c34e340007850004e140005819451e14001e050003c0c71a785000661f915385,
    0x0381cc7800110738d0001604f0a0000c69e140010899c280027161019469e14000f820003e080005873c3000310f386000643b31ef820003e08000f84000183670c000180ae11f040007c20002a1f3850001e15d087820000c1bc0a0003439618f080003078a1bc1b385,
    0x3009f020006013e0400198f0001e20508000f878000f0598ecc78000304f810000609f02000182be0c0002859c30000f06d827c08000f042810004e30001e0c0003c11f0738c0002411f06000f878001204601487663c001f0c0000621f0738c0001c3f20fe0c,
    0x0a037c08000c08f81000663c0005862c20003e1e0008c74e3331e0007c10001f04000142ce2c000285e45800251738d7c10001f040001433e10001186f060000106b019c6be080005039c58003e1e000540820d30598f0001a37c0a0006020e1a71b28b000722a70bf0f,
    0x0381cc78000304f810000609f020006823e0c0008879c30000f06d827c08000904f810001209f020000c69e140009879c28001a0408f740ce340006827c08000508f83000183230c000101ae11f027860000c11f060006054e14000f814c11a0cf0a00050378140001045c1ce34f0a0004c3e02230d385,
    0x070398f000140df02000281be040003057c1800070be0c0003e0e712f810003e08000f820000e15708000b87ce1400190ecc7be08000f820001e180013860003e0870e7860000611f06000e87c614000c83740be08001f060001e20f08786000661dc19386,
    0x0e0731e000281be040005037c080017067850004c1870a0009c5623cf0a0007c10001f04000143ce2c000987e45800231398f7c10001f040009c68003c1a0005423a0a71a0002c1ce280011089c28001d0238b7c10001f1a0003c4021a71a000883c42260ba0d,
    0x0e0731e000241be040004837c0800050b38b0000a17916000342a60631b28b000020df02000041be040001837c2000230b3860003604b0898f2c30000f04000641be1000140d9c30000c0238d7c100027122840004e16916000c87aa0df04000d833814000f83343b2127160001c2d22f01b386,
    0x0c027c08000304f810001e085020001423e0c001c8b9c30000506d827409e180004827c08001704b810004e34001e0d0003e0a51538d0001a09f020006819e1800060e9c30000b107810c71618000d844c180011113850002a08e067847c08001f1a0002828411d0738d000702a70be0d,
    0x3423e040005037c08000a06f810000c0df080004c3ce140007037c21c04f0a0007c10001f04000641be10000987e4480027168847c10001f040007419e18001988cc38001f0338b7c10000308785000442270a0009848e05f040003c6800271338d000661e00be0d,
    0x0c08f81000140df02000281be040005037c2000220b988000160ce087819c60001f040007c1000050cf84000461bc18000300882d608f820003e0800138d0007834000102441be0671a000501be10001105cc400007165887c10001f1a0001c5c63271a000f06241c50be0d,
    0x281be040004847c08000a0398e0000a11f060001c2e61c0003818856438f0e0007c10001f040001831e0c000286cc38001d06f817c10001f040009c68003c1a0005423a0a71a0004423e0c000385e45000170398e7c10001f1a0003c3463271a0002074e1710fe0d,
    0x01827c08000304f810003e0c000f830004e18000e839c61e180004827c08000d04f810000e1471a000c03f8300008825c0ce367180003413e04000b849c6800040be0d0000c0b31e681cc70001f06000a874e14000e847c13e0c001f060002e1271af83000622fc1d386,
    0x281be040004847c0800031cf810000a11f0600030646180002035c23e04f0c0007c10001f040003823e0c0018099c30001d06f817c10001f040009c68003c1a0005423a0a71a000302be0c001005e448001b02f037c10001f1a0003c18e2671a000f07503240de0d,
    0x140df020002423e04000481cc70001608f830003c3870a0002c0961431c5860003e08000f820000a11f06000a05ce180003837c0be08000f820004e34001e0d0002a11d0538d0003011f06000844f22c000f013c1be08000f8d0004c2e31938d000703fc1de0d,
    0x0a06f81000140df020003009e14000a032c4000220d385000200cf024863c40001f040007c10001d06786000183b30e0006c0a012316f820003e08000e833c30000c1d987000360500918b7c10001406588000042270a0004c23c05f040003c6800071138d000201d211e0d,
    0x140df02000281be040005813c28001106787000441a70a0007c0940cb0e7850003e08000f820004e34001e0d0002a11d0538d0003e080005843c380029139870004024f0ef820002c0cf0a000a04ce14000d847c0be08000f8d0001e1a21938d0005c3a30de0d,
    0x0a06f81000120df020001823e04000e833c3000330f2850002c0e7147887c08000906f810000c11f020007419e18001987942800160738a3c43e040007820000a0c7120000c332240005018c4be080008831c4800200bc890001e11f040003c6800051138d000022b813e0d,
    0x140df02000241be0400018a7c0800271a000f068001706b819c68000106f810002811f02000301be10000385cc4000130820a7c09e18000782000320df080004c3ce1800188f4c23e080002837c2000070b9880001e11f040007c68000f08583342ce34000807887922a50be0d,
    0x070398f000140df02000281be040007850004e140001037c08c24f0a0007c10001f040007c20003a1fc890001c21f08f820003e080005832c38001e1d987000120f31ef820003e1000150e9c30000f06b817c10003e0a0002c43810f0a000287a22270d385,
    0x01827c08000304f810003e0c000f830005c3a70c0004c7e639b060002413e040006827c08002714000e450000b027859c50000d04f810000c10f0a0004c44e140003822c43e04f0a0007c18001e1d3860001e216049817c18003e140001039a10f0af830000e15e1fc8a,
    0x0c13e040004827c08000d04f810000c11f060004447228000106741ba09f020002413e040006827c08000608f83000601fc18000343663f31c000240e6380007850004e140002827c09e140007873c1800230de0c0000605504b839c60003e0a0003444e28f0a000e07221e819385,
    0x0a06f81000120df02000303be04000f831c2800220f3850000625f0218f3c28000106f810000c10f02000341be10000e0e9c28001f06f847c08000f040003c33e10000c8ae458000e0c6837c10001c06f84000143bc1a0002c1b805f040000c37c140007039c63a10f0a000e45ac3d813385,
    0x0f840001e085020003c10a04000f840006c3e70a0002c3e63df080003c10a040007821408001f08000f87c614000a81144be09f080007c18001f06000f870000f02f027c18001f06000f87000331f98e000321790e0003c32e11f060001437035117f0e,
    0x1e085020005c12e040006827c08001b089830000223c1a0005411c0cf08f810002e09702000cc70001908f830007c38000f04847e6380002827c08000f0a0009c28001f045873c28000a10f830007c380005814c7e638000f850004e2a71a785000722ba1d385,
    0x2312f8100066380005813c30000f06000f87000131cf830001a09f020003413e04000c849c5000250bc8a0001e2060a9829c50000d04f810001612714000f870000b0398fcc70001208786000322e70c0001021e08f107860002617c0c0003820e29f060008440a15e1d386,
    0x0f83000140731c0002c33e04000f830004a179140001c3ce29f060007c10001f040007c18002e1d3860003604e06f820003e080003849c5000070bc8a0002e0731cf820000c10712000802f224000f81402442df04000802f224000f048c51015f06000b07e61d915c89,
    0xcc700015067810000c15f02000382be0c001f0e000663cf0798e000280cf020001821e04000a047c18003e1c0007c09c1f31c0003c10000308f83000722f9140007c0be080005852c20003c1b3850000614e02f82000181f30a0002430e11f067870007c3fe1d987,
    0x3e0c0006827c08000d04f810003e0c00088a9c30001d08f827c18000d04f810006638000f830007c380007829c5be0c0005813c2800050e785000183270a0001412a067187850001a20f0a000f870002716785cc7000140dc850000e30e0cf83000722fe1d385,
    0x1619f020004c0ce300005813c28000b06785000183270a00014198067187850003e08000f820000619f060002457224000d81781be08000f820002c11f06000cc3f224000a819c4be0800018d3c2800310f3850003611f02f82000601b90a0009c48e34f0a0004c3c61a813385,
    0x141be0400198e0001604f0a0005823e0c001f0e000080cd02685cc70001f040007c10001808f83000441b9160007809e0df040007c10001c08f830007c38000f013c1be0800018d3c2800310f3850003611f02f82000242fc0a000383c6267167850004e1bc1de0d,
    0x2c09e1400018a7c08000c0ef810000634f0a000c43ce14000881845422651a6850002811f020001821e040006837c200011113850000e1d01ee84040e6380007820000a0df08000a0566200007847c10001c06f84000483fe1c0002c1b805f040000c37c14000a833421e20f0a000483c61bc1b385] = some [] := by
  decide +kernel

-- p = 31, a1 in [3, 3]: 455 prefixes, 79 bad tuples
theorem c31_2 : mainCheck 31 3 1
    [0x3c080002053890004e34f0c0009c69e18000b09e4300007083867c08000505389000463cf0a0008c79e1400170acc28000f06f810002c0a7180005814e30001709cc28001f0738a9c48000f0e000e438000b1038c3c3800390e0002c40e30f0e000c036617e13c87,
    0x1f020007c08001d04f840003a09f08000f04f218000c049c53e04000f81000060cf0e0000c19e1c001709cc2800140518b7c08000b06584000160cb08000b84e6140008029c5be0400138c0001e3000138d1c3ce3000078c0004e3470f38c0003c2f90c78c,
    0x0f020005c14e24000b829c48001404588000401bc100004c78c11f020008c49e140011893c280004047880001027c100003c1be04000b029c60000a0938c00064147180001c2ba11b0738c0001412718000c828e30000385742360e718000783800101c7870004017c11c87,
    0x7c08001f020004411e180005023c30001411c860001810f0cf810003e04000b839c48000f06785000742730a0007421e15f020005c1ce240007833c28003a139850003a10f0af810004e3000078c0000c0a61b38c0003c1c00018c3c3800390dc87,
    0x1f020007c0800090d38b000120b31e000305e61400030d2024e2df020007c08001a04f830001e1c001c870000208c10a813c38002714000301663c001f0a0002c0a716f810000a09f06000f850000b0438d6024e28001f070004e30f0a7870005c2a30bc87,
    0x0f810003e04000a829c50000a04787000421731e0003c41e1df020007c08001a04f830003409f06000443f2180002885021e1df020009c58000c0598f0003e2c000b037c0ce2c000d047c18001f160009450a0890d38b000501fc0c0003041a15d06787000263df17c86,
    0x0f810003e040005839c5800090598f000262f90c000986a00e716f810003e04000b029c60000f0e000e4380009109821c63e04000e831c28001104785000242730a000342e63dd020007811e14000c86cc2800150438d9864e28001f070004630b0a7870004214f19c87,
    0x3e04000f81000160a7120001413e10001d09cc28000718c029c4be04000f810003409f060003c3800390e00004118215027870001610b060001413e10000f09cc28000104e849c53e040002827c18001613985000140df04e849c50003e0e000cc79c20f0e000284f02180dc87,
    0x1f020007c08000b053890000a09f08000e84e614000c029c4881df020007c08001a04f830003409f06000443f218000a02c070e2df020001814e240002827c20001217985000643a712f810000a11f06000d84f218000a027c18c36712000883f8180004023441e1cf0c0004c29e35a17c86,
    0x0f810003e040005829c48000504f840002c2790c0002414e2621af810003e04000b029c60000f0e000e4380009109821c63e040005841c28000506f84000242730a0009c5ce29f020003414e3400060acc28001504c049c6ce24001f070004c363187870004214f19c87,
    0x7c08001f020007413e100002827c20003815e080000e19f08f810003e04000b839c48000f0e000e438001d0380e3c38000b065840000a15f080008c2f820000f84241be0400138c0001e300005828459e16718000f838001f0938c000063fc11c87,
    0x3e04000f810003409f060003c3800390e0004c10225d027870003e040002829c680005087880004217c100001c34e35f020009c50000708f830007c280004032c28e21f020002813e0c001f0a0003a0e71b38a0007c1c0000845c11a20f0e0008878c3780dc87,
    0x3e04000f810003409f060006813e0c001a0ae4300008106840433e09f020007c0800160538c0001412718000c828e300003059c63e040009047c18000c0af830005c2b30a0004011e1731cd810001409f06000b857218000384241ce32714000783800101c787000242790dc87,
    0x1f020007c08001a04f830003409f06000884f2180001086c11619f020007c08001d0538d0001e1c001c870003a0701c7870000611f060002c23e0c001f09cc28000508f832c43e0400138c0001e30000504741ce30001f070001e12718787000582390dc87,
    0x1f020007c08001a04f830003409f06000443f2180009028c48e2df020007c0800050538d0001208f0e000842f82000030d3c3be040009027c18001204f830002c2b30a0001010612714f810001209f06000a0572180008025c1cc34f0c000883f8180007832014a34f0e000082f82190fc86,
    0x7c08001f020006813e0c000d027c18002213c86000240a31238b7c08001f020005814e30000787000721c0003059c63e040009027c18001204f83000282271c0003c44e2cb020002413e0c001085e43000010998e4c1ce2c001f070001a19f06787000322f90dc87,
    0x7c08001f020001414e340002843c4000290de080000e1a71af810003e04000b029c60000f0e000e4380001120861c63e040006023c28000908785000602330a0009c59c21f020001c14e34000909cc28000c0538d1834e30001f070001820f0a7870002214e19c87,
    0x7c08001f020005c1ce24000d833c4000061bc860002a11e0418b7c08001f020005c1ce24000d833c4000061bc860002a11e0418b7c08000a047850000208f0a000304e614000c021c48a15f020009c60000f180002823a0e7180007838000318787000201930bc87,
    0x3e04000f810000a0e7180003c3800390e000182ce31f020007c08000308f820001611f04000884f21800128d9453e040002829c48000f0a7820007827c100009c5c629f02000281be08001309e430001006f02945ce24001f070004e3311c787000063de13c87,
    0x3e04000f810000a0e7180003c3800390e000182ce31f020007c08000306f82000060df040007047218000802302360df020003c1be08000c047c10000a13e080003a0d708f81000060df040004c2f218000d847c11e18001f070001e20e0a787000263f90dc87,
    0x7c08001f020007c20001f08000784c6140005853c23e04000f810000c0a7120002c2960c00090bcc2800321d3897c08000604f830000c09f06000645f218000e82681be04000f84000182730a0001428a0a716f840002a2390a0007c1ca31f08000cc29e2f80de08,
    0x7c08001f02000142be100002827c20002e159850000209d0938a7c08001f020009c48000504f840007c24000402042b2064193890003e0c000f83000182390e0001858620e0ef810003e0c001f090002e087085039c48000b11f070001610b0e5830003823e13c87,
    0x1f020007c080027120001413e10001f090001008c0ef819c48001f020006010e2c0002827c20001217985000623f31cf810003e0c000f83000221f90c0007819e18f020007c18003e120001869e1a712000883f8180000827c2141df06000843c215e13c86,
    0x1f020007c080027120001413e10001f090004a299024039c48001f020002c20e140004843c2800110f9850004e2e714f810001e185060001819e1c001406e4380006043079c61e040001827c18003e120002023608b07389000541f90a0003810611e06785000721be13c87,
    0x3e04000f810000c0a7120001413e10000f0be430000206d823c33e04000f81000161070a0002421e14000887cc28000b108829c53e040009027c18001204f83000202b90e000501160cf0e5810001409f06000304e614000d029063e0f31c000d03f214000a043c1360cf0e000a040a31317985,
    0x0f810003e040003093c28000606785000221f30a0009c5ce29f020007c08001f080007c20003c13c86000080d1045847c08000f06f82000120cf0e000304721c000f832c3be04000f84000182730a0009c49e15b080002c472140000833011615f080005859c2790e985,
    0x3e04000f810000c09f060001813e0c000c8be430001d04d037c08001f02000182be10000788000782000108c7409e200009027c18001204f830002c2b30a0009c5482ca0cf810000a09f0800058566140005023430e24a08f830003e20000f820419218f100003852416c13e08,
    0x3e04000f810003e0c000f830002c2790e0000424e25c06f810003e0400138a0001614f0e000f850001c085852c43e040003829c480005087880001427c100009849e21b020007c18003e140002820615f0738a0005c1f90a0009469e21f06000082b01be15c87,
    0x3e04000f810003e0c000f83000221f90c0007819e18f020007c080007053890000a10f10000843f8200013093c436040009029c500016047880002c2b30a0001010612714f810003e0c000b09cc28000b0d38b7c1800290be060004c30f0cf830007c2871dc86,
    0x7c08001f020000c23e0c0003847c18000a13e080004c24f10d810003e040001847c18000b08f83000501b90e0003424e31f020003011e140004843c2800110f9850004e2ce10f81000160cf0a000484e6140005033014e24f0a000383f2140000836c11620f0a000684a218f19985,
    0x7c08001f020000c23e0c0005847c1800280dc870001a12718f810003e04001389000140df04000f848001906d819c4800090af820001e14f040008c2f21c0006870c5a009f020000c1b608001f090001e0dd0538900070173180001c33c0c7187870001635717f09,
    0x0f810003e040009027c18001204f830006c2b90c0001010612714f810003e040009027c18001204f83000182f90e000501160cf0e5810001808f0a0002421e14000887cc28000e0a388043be04000383cc70001215985000220871b30b9c5000140dc850003e0f31c7870003a2fe15985,
    0x1f020007c08000908f830003211f06000802f21c0006853c39e04000f810004e2c0005837c10001f160009c4be067160001414e240007853c1000230bc87000121060a6877c08000b065820003e2c000a03442463a716000783f2140006828461e0f31c000d048829f17c87,
    0x7c08001f020000849e140005073c2800110f985000020e5167057c08001f020006023e0800078800078200007063c09e200007837c10001808f820000c2790e0007c1961df020006023e08000b09cc28002712a837411e14000f880000a10f0e7880006828b19e08,
    0x3e04000f81000260e7120006819e1c001185e438001e067877c08001f02000741be100007037c20000c11c870003e0cb0ef810003e08000f820001427c10000381ce25f040007c10000c13985000160e712f820000c1f90a0006421e21f040005040614e13c87,
    0x0604b0c0002c23e040005847c08000604386000082390c0003c19811f027860001209f020002413e04000787000721c000e012431e1c000b047c08001d04f84000182b30a0002c19615d08f810003a09f0800030566140005832c2ba11f020007c3800060f38c000202900a78c,
    0x050338b00016067180005c23a040007827c2000301078c0003c049093099c58000304f810004e280002827c18003e14000501b608b0f38a0001609f020005813e0c001086e43800040cf813c1ce300009847c18003e140007c19e16714000283f8140005821c2ba0cf0e000685e614c18f0a,
    0x0e25f020002c0ce30000b847408000f04f84000121cb180002813a0550938c0000609f020009c58000b067860003e2c00038a780ce2c0005827c08000504f83000321f90c0007c1ce30f0c0003023e0c000f8b000140de0338b0000a1fe0c0001c12a1070738c0002c25e14f8b,
    0x140ce2c0005847c08001708e810001e09f08000d04663c0001837c0b6127160002413e040004827c08000306787000321b30a000541b604b0e7850002c11f020009c60000f180009c68e1e718000501be10000a08cc2800120598f3c28003e18000702423cd0f18c0007c2b10a78c,
    0x0a067160000c13e040001827c08000504f83000321b90e0001c1c8267167870001209f020002413e040005829c6800190d985000320540538d9c58000b06f810001409f06000603721c0003835823a04f0e0000c13e0c000f0a0001c0da0338a000141fc0a0003c1120cb0e785000101cf1bf0a,
    0x140ce2c000c837c08002714000142be0c001f0a000402df066879c50000a04f810001409f020003423e08000985e4300007022023c21e180003023c08000d08f82000601f90c0009c4b60df02000741be08001f0a0003005f0538a0001c1bc0a0001c2161dc047860006425717f0a,
    0x0a847c08000304f810004e2c000d047c18001f160003c23e067160002413e0400138a000160a71a000f85000231a7889c50000e06f810001209f060001c6b21800120d5419e04f0c0002413e0c001f0a0002a0871638a000241bc0a0000c13e0cd0e785000262fe15c86,
    0x03897c08001b069810004e2c0002877c18001f160001c53c067160002813e040005027c08000d08f82000142bc100001c49c05f0538a0000c08f020003c3000390c0007c19e04f0c0002c1be08000f8b0001c0671538b0007c1800118f2813210f0c000042c823e15c86,
    0x02819c58000904f810004e280005829c68003e140008c69e227140002413e040004827c080003067870001e2f90c000905bc063187870000c09f020004419e1c0018863c6000030338d0834e3000078500066140005887c09e14001e050001a20f0e7850006821f17985,
    0x050338b0001a0df02000641be040001833c3800300f9850002a0db025873c28000a04f810001409f020003423e08001a08e430001306b017c14e28000a023c08000306f82000021f90c000781080df02786000060df04000304e614000d834012e11f02000183781400138c3c1be08f0c000843d02990d985,
    0x010338900016067180007c20001f08000f04f218000b018c4863df080000c13e040005827c08000504f830002c2730a0001013e0cc027870001609f020005813e0c001086e438000806f819c64628000f840005c2b30a0007c18e29f08000283f814000282302ce35f080005857218b19c87,
    0x010338900016067180007c20001f08000d84f21c000b018c4863df080000c13e040005827c080005067860006c2790c000042be0df033890001609f020001413e0c000c87e430001f0738c3c30001f08000304e6140002822c0960df08000f037814000f82304360df08000442b424b1bc86,
    0x02067120003433e04000f840003e10001e09e4300016031890c7be100004827c08001906f81000120cf0e000c03e6140003869c49e1c00130a7c080027180003c6000331c7079c60001f08000e0466140003857c0be10001f0c0003e1070d38c0000a3790e78c,
    0x3433e040006867c08001f080007c2000290c6080000819f02f840001209f02000142be040009823c3800110bc870001008f0c7813c3800050af810002608f0e000442f21c0004023c31e04f0e0007c2000110be080002639602f840003c30000f849c6000331e78c,
    0x2c0ce300001827c08000b04f810002c09f06000843721c0002067c09e0e7180002413e040008847c08000504f840006217c100004812c0671b38c0004e280005027c18003e14000741ce367140001413e10001f0a0003e10e0738a0000e1fc0a000342aa117047880004e38e1bf0a,
    0x05847c08000304f810001609f020005813e0c001d0af040001f02b02681ce280004827c08001608f810004e3000078c0001009d02c849c60000b06f810001e1c001c8700016197067870001e10f06000b8566140007846c1be04000f870003e08318787000721a61dc87,
    0x05847c08000304f810001609f020005813e0c000608e430001f073893c30000904f810002c11f020007413e10000885e4380023141847c09e1c0005837c08000a04f83000401790c0007c1ce2a7120002c2be0c00188ff8480017047846c1be04000f0c0003809d0738c0005424b1a78c,
    0x05819c60000304f810001609f020001413e0c000c87e430001f0738c3c30000904f810002211f020001413e10001885f04000120318c9c6c6280007037c08000904f83000502b90c000906aa0cf027860000a09f080005856614000582680b60cf1000058378140007024820830f0c000cc2ac2cb1ac86,
    0x1611f020000c13e040005827c08000504f83000163790c000140c825f067860001209f020005823e0400138c0001e3000138d1c3ce300007037c08000904f83000421790c0007c1ce28f0e000241663800090bcc28001004f047c0ce2c001f0c0003e0ca0f38c000321e21c78c,
    0x05847c08000904f810002211f020001413e10001c06f040001f045837c0ce340004827c08001608f810004e3000078c0006638e0f38c0001404f0a0004419e1c000c874c2800160330a1c69e1c000c837c200014119850000409d027083c28003e180007820c0c11138c0006820b1a78c,
    0x2c23e040004827c08001608f810003a09f08000d056c240001037c10e19508b810001209f020005823e04000e827c20003415b09000040df043865422e040008811c28000f0e000e43800190390e3c38000304585000182330a0007019409e027850003e1c0003079c6000071c78c,
    0x05847c08000d06f810002c11f020009c60000f18000cc71c1e7180002813e040001827c08000c06f82000142be12000140ae0950938b0002808f02000281be08000885e43800040738a5c0ce2c0003037c10000c13985000140d808f819c58003e180004023608e0f38c000043be1278c,
    0x0c29f02000341be040002857c080027180003c6000271a3879c60000a04f810003e10000f84000082390c0007813e05f080005011e040001837c1000130bc860003c08406f813c30001f080008c2f820000f83740be10001f0c000140df0938c0001a37c1078c,
    0x0c06712000641be04000c837c08000f0a000cc2800010728bcc79e140005027c08001f080007c20003c13c860003e06512f840002808f020000c1be0800130ae430001f06f819c50001f080002c6fc2400138d7c0be10001f050001621c08785000663e10f985,
    0x0304f810000609f020007c18001f06000e84f21c000482400ce2df060002413e040007827c080015087850003c28000a029c6ce280001019c48000608785000221b30a0001061e047167850003e0c000f09e43000241a5862c23e0c000187f82800301e7857c18000f17f0a,
    0x0304f810004e280005837c08000304f830007c280001889c4ce280004827c08000b06f810000609f060006c5f2180006075c11c067120001813e0400078500066140005887c09e140002827c18003613c860002011f06d019c48003e0a0000410c0e518785000321be15985,
    0x4e2c00138a0001c0df020002413e0c001f0a0002a0871638a0001209f02000381be040004827c18001f16000040ba1211d38b0000c09f020003c2800330a0002c43e04f0a0001c1e6380018869c70000d08f839863e04001f050003c0e71a7850000219f17985,
    0x138a000320df02000341be04000785000661400120c7c09e140005027c08001404781000060df04000f850001d0430b9c50001404781000060df040003c5f21c000d834012e11f020006023e08000486f040001704386986be04001f050004e31f08785000321be15985,
    0x320df020009c58001a06f810003e0c70a0007c5800070238a9c58000306f81000140df02000341be10000487cc28001206f815421e14000f820003e08000f8b0003011d0538b0003e08001f09e430000b073897c1000030df050003e0de08f82000643df17985,
    0x3e100005827c08000b04f810003e1000170acc28000b0f38a7c200027120002c13e04000f840007c240004025c09e15f080007c18001f06000f8480012046019c53e0c000f830003c2b90c0007010a1ce02f8300030159180005011a15708f830000e33e15f09,
    0x3e100005827c08000b04f810003e1000170acc28000b0f38a7c20000b04f810001609f020007c20000c139850003c0651af840003e0c000f830003c2730a000382e639f060007c18001e15c860003c04d0ef830000c14f1c0003c32e11f06000043721de1538e,
    0x120c7c08000d06f81000160cb02000342be0c00170acc2800070720b5c0ce280001827c08000304f810001e10001985f04000060af817c20000604781000280df04000f84e218000d834c13e040002837c1000180de080001a1df06f810002417c100001c2b60df08000d85721b80fe08,
    0x3e100013890001609f020007c20003e120004012604b06f84000220470a0002c39604000f84000701f30a0001c2be05f080002c1be040001827c18003e12000500ae08a073890004e3000078c0004e29d0338c00072300007060c11e15f08000407b42780e78c,
    0x7c20000b04f810001609f020007c20003215f090003c0651af84000220470a0002c39604000f84000701f30a0001c2be05f08000381be040005027c1800110f9850003604e04683cc7000060538c0000c2cf180000412e04e1138b0000619f0a000302e639f080003057219e17985,
    0x2a0df02000641be040005872c08001406785000701f30a0001866639a027850000609f020000c13e040007840003827c100003c09819f080005011e040005037c1000090f985000340cc0ea827c0800010cf82000121bc100007c0b80a3187880001814c100001411e15f080000c5f822e12985,
    0x1609f020002c13e04000f830003e0c000c863c60001c04287380be0c0008847c080027140001413e10001f0a0003e101024879c500002033890000a09f08000a433820000086780ce327120007c18003e140002409a0c70f38a000283270a0003030a15f08f830004e3b90ff0a,
    0x2c13e040005827c08001f060007c18001917c860003c04d0ef830002211f020009c50000504f840007c28000f848c4ce280004819c58000504f840004827c100002c13e046087880003e0c001f0a0003a0da0338a0002c2270a0003436439f060004028e3be14e08,
    0x0b065810001a15f020009c50002718a830007c280000877c0940e7140007c200006047810003e10000e8be4300009067817c200014047810003e10001e080003a12512788000160cb04000f850000302b82641ce28000f880002e08f0cf840005c2b01fe08,
    0x0b04f810002211f020002c1be040002827c2000290ce080000408f02f839c48001608f81000160df020009c60000f18000380ce267180002809e14000e043c2800110f9850000409d027083c28000b06785000221f30a0004411e047127850003e300008827c2063a7180000829635c1078c,
    0x160cb020005823e040005837c080027180003c60002714e819c60000304f810004e24000b837c10003e120007c14c2e7120005011e040005047c10001e179850000215a08f819c58000306d820007c240007837414e24000f8c0001e21d0738c0001634e1278c,
    0x05827c08001108f810001c0df020001413e10001409f850000b04d016c19e20000b047c08000e06f810000c0a718000984be2c0008027823e067160002809e14000e043c2800110f9850000409d027083c2800070798e000221f30a0007808c0c61738a000061a70a0002c1380df0938c0007429f17985,
    0x05832c08001608f810001c0df020002c1ce30000e083c60000a0ab047c1be040001827c08002716000301be08000f8b0003e0ca0338b0002808f020002823e08000609cc28000f08585680ce240005832c10001f160001009e1701d38b0003a3330c000341301190738c0001635e12f8b,
    0x12897c08000b0e5810001404f0a0001439e14000887cc28000206f819851e14000f840002808f020007c20003c100003c1b610f100005011e04000f840003c2cf180007c1ba05f080004819e14000b09cc28002712a837411e14000f880001208f087880004e38f19e08,
    0x02857c08000a06f81000340df02000601ce30000609cc2800020738a5c0ce2c000f84000140df020007c2000230be080003e0dd02f840003e08000f82000221bc100005c19e21f040007c10000c13985000160e712f820002e3270a000681ce31f040008c2a82cf19e08] = some [] := by
  decide +kernel

-- p = 31, a1 in [4, 4]: 364 prefixes, 56 bad tuples
theorem c31_3 : mainCheck 31 4 1
    [0x7c08001f020007c18001f06000b83f8180005832c31604000f810003a0a7120007414e24000f8800012156027880003c0b31c0007816638000f880002809b027880003e0c001485f03000070d30b7c1800290be060000e1a616f830007c1f90af88,
    0x1c0e63c000b845c08001508b810001e09f080005037214000f843834a2731e0003c38000304f810000a09f06000f8380003044012036038f0e0002c13e040002827c18003e0e000740982060c787000140cf0a000084f214000c01944cc28f0a00030378140004863020e36714000a07703760fc85,
    0x09813c38001708b810002a117020003c13e10000a07e428001a08381844842331e0000c13e040001827c08000b06786000501fc0c000240902170780e3c38000b04f810000a11f06000883f8180004023441e1cf0c0003c13e10000888e4280007113897c23604000809f8300024120828870e36716000704301a717c85,
    0x0381cc78001708b810002a117020003c13e10000108e468001f08706944e63c0007870001209f020001454e30001f07000020cf0318c3c38001906f810001a0a71a000f83800130328d3c38000f0a000e428001406f025821e14001e050003c12612785000781960fc85,
    0x1c0e63c0007870000609f020003c14e28001f070001604b0a7870000609f020000c13e040005843c3000310a98c0000e04e0998f3c30001f060007c18003e0e0006c1360cf0e0007c1800290b38a000260860998f7c18002213c8a0000e2a712f830003216315f07,
    0x070398f0001e1c0006837c0800050af830007c1c0005812c29e1c0005027c08000a04f81000160a716000442ce2c0008047c11c1731e0001811e040003837c10003e0e000681100de02787000180a714000642ce28000782082be067140004837228000e84944b60a71a0000847217c1ff07,
    0x13027870000609f020000c13e04000d829c60003a0fc850002e1070af81cc78000304f810000609f020006424e2c000608f838000e08388cc79e1c000f830003e0c001e060003c09b067860003e0c000c859c58001e0398f7c18003e0c0007020229f067860003016717e06,
    0x0381cc78000304f810000609f020001413e0c000788f878000702704cc79e180007870001209f020007811e14001f070004e2cf0a787000160df020009c60003e0e0006c0c630f0e0000c13e0c00150fe4280011048816c1e63c001f0c0004624f0738c0005819e0f98c,
    0x2604f0e0006c1a604000c837c08001a08f83000501fc0c0003041a15d067870001409f020002813e040008029c68001e0ec850002011f04705cc78000604781000260df04000883f8180007812c41408f0c0009c58002716000084ac0731f38b000782c0013892431012716000603321681d38b,
    0x1c0e63c000787000320df020004c19e14001f070004630b0a7870001409f020002813e040005829c58000b1138b000020de05389cc78001404781000140df04000f83800271988e3c38000906f82000422b90a0002c0ac0831e785000302fc0a0005c13012716385000783de0fc85,
    0x0b845c08000f0e0002c13e040007827c20003e0e000cc79c20f0e0000c13e040005827c080009047860001227c0c0005c10215f08f810003e0c000f830007c1c000782400940cf0e0007c18000e11e0e0003e05f08f830003c19c0a0001413e1080af830007036715f07,
    0x0b845c08000f0e000341be040005842c18003e0e000cc79c20f0e0002813e040001827c0800271a000e4680015033899c680006047810000e0df04000f838001a044037809e1c000b037c1000300a5890001410b06f827c08001f1a0008c4ba0a71a0000846014f13f07,
    0x1708b810000609f020002c13e040002847c1800220fe0600012065127871c30000904f810000611f020009c6800391a000984ba0671a000381be040004827c1800220fe060000e08c067871c30000a04f830000a2390a00078096103067850003e34000a822828a0e71a000203b217c0dc8d,
    0x1e1c000c847c08000b06f810000a11f06000f838001406b012441e1c0005027c080006047810000e0df04000f838001a044037809e1c000a023c0800271a000e468000108c825c0ce340001836c1000190b38a000180a714a033c40001f1a0003c3463271a0002043c1f80dc8d,
    0x0c837c08000f08f81000160df020001423e0c000f070002038f0e0002813e040003023c08000706f82000381b91a0001421219f04f810002808f020000c23e08001a06cc60001b08f828c5be040001836c1000190be0e0003604904f83cc7000280df0c0003e0e31398e000601890bf07,
    0x01827c08000304f810003e0c000f830007818000f026c19e180004827c08000502788000180a71a000983f214000f813c41e1c0007827c0800130538d0007c1d10a0000c23e0471a7870003e0c000308e4280004041813843e0c001f060002e1271af830004e2fe0fe06,
    0x6c1a604000c847c08000e06f810002c11f06000883f8180006846c18c28f0e0002813e040003023c08001306f82000441fc0c0007c09c0ca047860002808f020009c6800391a0007c0941e71a0002c196080004893c40000202f03382ce2c000f8d0004c2e31938d0000e2e80dc8d,
    0x341be040007870001604f0a0001c19e14001f070001604b0a7870001409f020005011e0400138d000723400030a7c0ce34000a023c08000a06f820007c1c00138cc471e1c0008837c10000911c850000a05f047881c28001f1a000401ba0a21938d0001223e0fc85,
    0x06073c2800331e0007c20001f08000f87800020af84084663c0001827c08000b04f810000a08716000a0372140003014414e2cf0a0002c13e0400138a3418003e1e000581980411798f0003e100005077c40001f0728c7c2000060df050004e36712f840007c3e717485,
    0x5422e040001827c08000b04f810000810f0a000103f21400090e3838a28f0a0000c13e040005827c08000f04f84000543f90a0002c0ae10f1198f0003e0c000f83000441e7140006c11e1df060007c18000b11f070003804f0e783000181be0a000382bc11f06000c03681fe1fc85,
    0x1508b810000609f020002c13e040007827c20002a1fc850001605708788cc78000304f810001609f020003c13e10000888e428000a107877c23604000f830003e0c00038bf0300008046869c59e0c000f83000441fc0c0004413805b08f830001414f0c0003c21e19f06000e03022c513c85,
    0x1508b810000609f020002c13e040007827c2000121e7890003a0ce08f81cc78000904f810000611f020003c2800390a0005009020e0e785000160df020000c13e0c000f0730300011048816c1e63c0001827c1800340fa060000808d08f813c38003e0a0007c23e0cf0a000145b019319c85,
    0x5422e040001827c08000b04f810001e09f080004c44e2c0013893833e10f020002413e040001847c08000f0a000e4280014024083839e140007037c08000904f830003c1ec0c0007c1e638b0e0002813e0c001c07f030000d02a826c19e1c001f050003c0c71a7850003e2391bc85,
    0x0381cc78001906f81000320df020003c2800390a000480e438e0e7850001409f020007c20001f080007c43818000381cc7ae10000a023c08000306f820002e23c0c000741ba08e0cf810003e100006087838000f025877c20003e0a0002033e094087850006c1ce13c85,
    0x198f000320df020002c196040006047c18003e1e0000823e0cd0398f0001409f020000c13e04000a043c10003e1e0007c11a1331e0001811e0400138b0004e2c000d83382ce2c0006037c10000611e060001819d087837c08001f160005418a18d0538b000741d71138b,
    0x0c13e040001827c08001f060007c18000617f070003608f0ef830001209f020000c09e1c00138a0004e28000e043c2ce280002813c400006087850000e2390a0001c09618f105850003e0c000d08f83800251a7887c18003e140003022008f0af83000741f90b38a,
    0x060af810001211f020007c18001f06000883ce280007846c0961db060002813e040003023c08000c0538a000381f90a0005c11c067141870000c08f020003014e2400018b3c48000e10d046813e04000f830005818f120004813e06218f830000a1bc120001431c16714f830004e28716789,
    0x01827c08000304f810003e0c000f830000e2fc0c0002011a1a7167830001209f020001409e200003043c28000711c85000021cf027882c28000f04f810000628f0a000d03f2140008027c0e63cb0a0007c1800220fe060004c30f0cf830003014f0c0001464e29f06000c46a018711c85,
    0x0908f810001211f020007c18001f06000f07f214000901303643df060002813e040003023c08000c053890003014f120003843411a04f810000c08f020009c58002716000cc79a1e7160007c1800220fe060003e04b045077c18001f16000343360e716000846d43dc0d38b,
    0x01827c08000904f81000160df020000c13e0c000788303000100638a7809e200004827c08000b06f810000609f060007839818000882440b60f31e0000c09e1c00078500072140005872c41e140002827c1800340fa060003c0d9049013c40003e0a0001c5ce28f0a0003838e24119c85,
    0x0d06f810000611f020002c1be040003047c18002a0fc850000610b02f83cc78000a04f810000c08f020003014e2400018b3c48000d065847013e04000a023c08000908f820002c1f90a0002c0ac0831e785000060db04000d0366300005012c1be08f0e0003c37c140004827c1ca3090a000d034628e13c85,
    0x1906f810000611f02000381be04000c847c1800140dc850003e0f31c5870001409f020001811e0400138b0004e2c000109580e63e7160005011e040004847c1000160fc85000160560418f3c28000b06582000641fc0c0004023e04f0798e0003e2c000782146c43a716000805281f90b38b,
    0x641be040001097c08001a06f810003e0c70a000583f214000a037c0863cf0a0000c1be040005037c08000d06f84000362390a000701ba054087850003e08000f820000e23c0c000542663df040007c10000a0fe060003210f10f82000061be0a0007c1bc11f04000b03081e517c85,
    0x3e100005827c08000b04f810003e10000608f8380012042059c63e100005827c08000b04f810003e10000a88e42800261338c7c20001f060007c1800340fe060001608f0ef830003e0c000308f838001f022877c1800060a78e0001e19708f830003e22715f07,
    0x3e100005827c08000b04f810003e10000a0ff030001f0728c7c200014027850001e20000f840003e20000f812c29e200007037c08000a04f83000681f90a000700c82db06785000422df060007c4000331cf813c4000060cf850004a31f06f840004e29f11c85,
    0x1609f020002c13e040006886c08000f04f840001623e0e0004c21e163127870001609f020000409e1c0007827c20001211f070000210b0398e3c38000b027860002408f0c0001c478180007823021e04f0c0003c18001c0fe060002604a0ef83000261670c0004013611f06000a42f01cf13e06,
    0x1c11b020002c21604000f830003e0c000588f838001c027873c18000304f810000c08f020005021e08000e07e428001f0238b9c680006047810004e240007890003605f053890003e0c001e07f030001204f818863e0c000f890000e2cf07389000701791a789,
    0x1609f020002c13e04000f830003e0c001c8d9c50001f02f847c18000308f810001e1c000b041c28003e0e0008861e14f0e0003c13e04000e827c20001511c850003a0860cf847c08001f06000f838000b025833c38000f1c0007423a0f31c000803481e90be0e,
    0x1609f020002c13e04000f830003e0c001107f030001104e016c23e0c0001847c080005027880000a09f08000384721400138c7c24e240007827c08000504f84000681f90a0000c23e045107850003e0c001107f03000070d30b7c1800130b186000320a71af830001e25711c85,
    0x1609f020000c23e040007037c08000a04f830000e29f100007c08619c067880000611f02000381be040005027c1800380fe060001a05504d833c380003027870001e14001c850000610f0e7850000e0f31c000e03f818000f83cc71e1c000f850004e2a71a7850007035e11c85,
    0x0b04f810001609f020007c18001f06000044f8180005819c63e0c0007880001e09f020001413e10000f880004a2a7127880001e09f020001413e10000f880006639f027880003e0c001485f03000070d30b7c180024139860001e12718f830007235f11e06,
    0x2c196040007880001c0df020008463e10000f880006639f027880000609f020001811e040006037c1000340d38b0001819d087837c080014047810000611f040007c40001b04e813c40000b06582000581a7160002c1ae0a41b38b0000e17c160002833610706f820002c3f318f88,
    0x198f3c080001027870001611f020003c18001c0fe060002604a0ef830000604f0e0001409e20000c849c50002e0fc8500006093027883c38000f04f81000200a714000e03f21400138acc71e1c0009043c3000290be06000020661a7883c3000130be060001c10714f830007c1f91b38a,
    0x1f060000c09e1c0002813c40001f06000b83f2140005888c53e0c0003023c080006047810003e0c0016063c48001204f818863e0c000a023c0800070ae82000501f90a0009853404f106870001611f040004428e240001011c14c24f10000802f2240004057023e09f060009031822714789,
    0x1f060003c38000c0338c0003e0c001f070000c14f067870000c08f020001811e04000f830005818f120002811e19b02f830002808f020002423e08001f070003c0531e3023c38000308f8200070173180007421a21704f8100044179120006014e25f060002c47014b13f07,
    0x7c18000f0e0003423e04000f830007c1c0005812c19e1c0003023c080006047810003e0c0012069c58000c04f018c53e0c000a023c08000908f820007c1c0000812c14e30f0e0000c23e080008859c58000d086887c13e04000f8e0001215f0798e0001216717f07,
    0x0f0e000141be0400030b7c08000e0af830007c1c000f817819e1c0002837c08000508f810002811f06000f838001308f833c38001f040007c10001711e060004c2871af820003e08000f88c4280019087887c1000151d9850000e2f31cf82000703990bf07,
    0x0e023890001611f020002c23e0400078300078180005867c180005027880000a04f100004410e240008851c480007040849c49e200007827c0800271b38a0000c2390a000945be0671a7880004e36714000184721400128b7c0ce34f10000f830002718f830003221319e06,
    0x1611f020002c23e04000181cc70000f06000f030000b0cf830000a04f100003c13e040005849c48000611c850002c067122073c40000f04f8100016127120001847214000b019c4881cf100004414e2c000c051c5800110588e1409e20001f060001208516f83000382241de06,
    0x1f060003c13e040007827c08001f06000883f818000386985be0c0007827c08000f04f810003e0c001107f03000070d30b7c18000f100005011614000f88000280490a788000200a7140007c4000271af813c4000140dc850001e14a0cf83000541de11c85,
    0x3e0c0002813c40000f04f810003e0c000a08f03000070d30b7c18000c0338c000160470e0007c1800100fe060003810f0ef830001604f0a0001c49e14000707e428000804e012c4161400038bcc7000220fc850000604d107873c2800140dc850000e30e0cf830007c1f91be06,
    0x0f830000a04f10000243be04000f830005217c0c0009861e19f060001811e040003023c08001f06000883f818000f812c1141df060005011e040005847c1000110a38900004047053093c40000b08f820004c1df10000c87be064167880003c2790a0006823e09f06000c83ce2f91b606,
    0x7c18000b0af81000121df020007c18003a0f38a0004c2470b20b7c180006047810000c08f020007c18003c0c0007c0be0c0007880001e105040007c40000f0ef813c40000f082820003e20000f813829e20001f060001c11f04f830003a20319e06,
    0x05837c08000b06f810001604f0a0002c19e14000707e428001006e012c416140003023c08001404781000060db040008031e240001011c14c24f100005011e040001836c1000340d98c0001404b06f823c3800031a7850001c1f90a000140be08f10385000601b90a0009c48e34f0a0009031c2391bc85,
    0x07037c08000e06f810001604f0a0001c1e638000a06e428001f0798e3c380006047810002808f020002c19608000b887030000b06b82906ce2c000a023c08000b06582000641fc0c0004023e04f0798e0000634f0a000383f2140002817c11e2070a000485f8140010896014e2cf0a000203741e716c85,
    0x0b02785000340df02000681be0400018d3c28000e0fc850004639d0318f3c28000f10000281be040006837c20001f100001421e1cf100007c10001f040007c40001f043833c40001f04000283f818000c842018e1df040000c37c140010098c69e15f040007c4601901bc85] = some [] := by
  decide +kernel

-- p = 31, a1 in [5, 5]: 286 prefixes, 35 bad tuples
theorem c31_4 : mainCheck 31 5 1
    [0x031a7850001e0b31e0007c20001f080004837814000e823c33e100009017c18001202f83000140cf0a00030378140003013830e36714000180be0c0004817c18000310f870001009f02f033c38001f080005033e1c0002823c34235f08000c047c140002034809e15f080007061818915e05,
    0x0c69e14000782cc78001f080007c20000a0fe050000420c0e981302be100005833c300005067860000a08716000243fc18000781c874e36716000600be0c0007885c1800050ff060003409d023839c60001f080009847418000f81304260df080000c47c140005011414e25f08000f031639419e05,
    0x071338d0001e0b31e0007c20001f080003033e34000e823c33e100003813c380014027870001e14001e050000e0d5027073c28002718000240e63c001f0c000162160708f9c60001f08000f860001f083869c60003e0a0001c09a0ce087850003e1c815e05,
    0x1c0be100009017c18001202f830002a05f060002833e1c000b81601360cf0e0002c11e2000138d0001e14001e05000160920818d3c28001302f830004e28001c8a0002e0cf0f38a0001605f060007c68001d04f849c68003e0a0006c1ce28f0a0009033034915a05,
    0x0c69e140009017c18001202f83000140cf0a000403f814000b839850e34b0e0009063e08000f840003e10000306f028001c047867c20000b047870000605f06000b0372280007019451e1cf0c0007c2000140ff060002e0871af840000c2be0a0002c42e09f08000f834c2041be05,
    0x0702f84000160cf0c0001423e0c0007827c2000090ff060002e0cb0f98e9c5800150338a0004e3400078500078140005824820634f0a000780ae0c0009017c1800090ff06000080dc027873c30001202f830003e34000786541ce34001f050003c04f08785000782cb1be05,
    0x018d3c2800050ef830004825b06000081ce2c00160bb028000f0390e9c6ce2c0003877c10001f080007c20000611e050003a082103857c20000f0c000140be0c001f06000643a7167860003e10001f060001205f087860000423e0a0004c11e0df08000f834e22416e05,
    0x0702f840002a067140009c68001302f840003e340003031c14e2a71a0001c09e1c000a013c38001206f840003c19f0e000302360df047870000c04f0e000640ce28000507e4500007067089c5161c0005813c20001f1a0006409e1a71a00078280015085883c28000f1be05,
    0x1c4ce340003813c380014027870001e14001e050000e0d5027073c28001106f820003e10000f840002027e0c0007011e19f080000c1be080001837c1000030ff060000a04f06f829c60001f08000283fc18000f823c33e10001f050001621c087850003e37c0de05,
    0x04817c2000090a7870001205f08000240e63c000507f028000c02f02782663c0007013c300027180000c0be10001f0c0003a1331f38c0003e0c000f83000141fc0a0001c54e25f060007c18003e180005013c04a0738c0005c17e140007c0a209f06000383463d00ff0c,
    0x04817c20001202f830000c05f06000240be0c000507f028000b0a7817c19e1c0008819c580006087820002810f04000346f8140004811c2be1331e000300be0c0003011c50000b0fa050000a06712f829c68000502f82000501be180005011218d02d839c6000280bf0a0001a04608285481663c000406d02b834b0fc8a,
    0x1205f080009c54e2400138c0000605f08000f860001d0998f9c6000150338b0002805f080000c0be10000587f05800080af827c2663c000f830003e0c001f060003a04a045833c30001f06000f830000202f839c6000280af8b0004e2a716f830001e1e71ff06,
    0x1205f08000480be0c0003017c18000902f830004423e0c0003c186121127860000e04f0e0003c0be100000817c2000190fe050003411a043873c28001302f830001605f0600018378140001817c19a1cf0a0003c43e0c000f0c0003809d0738c000383fe0a000cc78e2c706785000281471ff0c,
    0x04817c20000b067860003005f060003023e0c000287f830001c02a84181ce300009819c680006087820002810f04000346f8140004811c2be1331e000180be0c00138b000782c000b013c34e2c0002817c10000711f060003e0e7187860003e2c000f81081960a7160008047c1b40be0b,
    0x0902f840000e04f0e0009c60000102f840007c30000b04200e63e718000440ce2c0006037c10001806f820000c19f1a0007c0bc0cd0998f000140df04000241be08000487f028001f042069c59e140002817c10003e180002c09408f0f38c000662120a0003423805e0598f000181be19e0b,
    0x2810f0e0003809e18000f830003e0c000607f8300019033897c1800150238d0001a08f0e0009c500039140004c74e367140002409e180001813c2800140de050001e2271a7860003e0c000587f8300006081019c4be0c001f0a000603cf0af83000261f40bc8a,
    0x1214f0e000380ce30000f830003e0c000507f0280007153897c18000d08f820001a05f080002814e28000287e4500012046049c51e1c0007860001205f08000f830000f107843c30001f06000f830001e083873c30000a0bf0a0004e24714f830003815f0ff06,
    0x09017c180006027850002605f060009c500039140005c19e1e714000440ce2c0006017c1800050338b0004c19f0e000540aa0d9047870004e340005882c10001f1a0004011e2271a0003c0be08000f8d0001e1a31938d0007c28000e825418406714000083b23740bc8a,
    0x1202f830002206716000300be0c0003011c50000b0fa050001415d0338d9c5800070ab840001a05f080000c0be0c001606e4500012065875c21e18000f820003e08001b06702800031ae841c5be08000f82000381fe0c0003009e1df04000302fc28000601782180df04000302bc18c1bc8a,
    0x07019c6000150338b0003e0c000f830007c1800190f7c19e18000a811c6800050338d0000604f0a000343f8140000819c68622714000340ce340001019c50001115e05000181e714b813c28001f06000f830001b0338d7c18000111f050003c06714f830003433e0de05,
    0x0e0338c0002a067160007c18001f06000b02f82c000187380ce31f060003423e080005029c60000902f840003c31c0a0003841a1331f38c0003a05f04000240be10000388f058000902784cc7ce2c000f830003c180007833c3000340a78b0003e05304f83000301f313f06,
    0x2405f060005408e340009817c18000b02f830000c23e0c000501aa0671a7860000e04f0e0009c60000b02f830007c300011893c1ce300003013c38000f0a000f028000d107873c28000a02f830007c30000e833c34e30001f050001a227147850006427c19e05,
    0x09017c180007027870004e300005817c18003e180008c49e0e7180003423e080007860000605f06000f830000f107843c30000308f820001211f04000143f814000f82240961cf0a0003c0be08001f060004e24f0e7860006223e0a0007808a11f06f820000a23e0de05,
    0x6823e0c0003013c28001e02b830002405f060004837814000e047819a1cf0a0003c23e080003017c18002716000f0580016027869c5800271a0002c41608000f8d0002008f1138d0001e05f040007c680010063817414e34000f8b0002c05f0538b000161cb1be0b,
    0x050ef83000260671a000180be0c00138b000782c000f819c54e2c0003855c20000f0c000140be0c001f06000060431ed843c30001f040007c10000d1be050001a1c11f38d7c10001f04000f830001f0820c3c30001f160007c0aa0a7160000439c3aa0de0b,
    0x2a067140001c09e1c0003013c38000f0a000f028000d107873c2800110338b0004e340004837c10001f1a0004011e2271a000281be080004837c1000260cf870001e0490538b3c38000702b820003e340005885c14e34001f050001e067167850004e21f0fe05,
    0x1c09e1c0008819c5800071a7870002e04f0a000243f814000787945c23070a0000c1be100005813c30000302f840000c1bc0a000740863cf087860003e08000f820000a23e0c000701c236516f820003e08000107f83000110338c7c10001217f050003e0de08f820004621f1bf06,
    0x1f080004811e1c0009019c60001f08000283f814000282302ce35f080002409e180006813c30001f08000f037814000f81946b610000f830003e0c000f067028001c025051c33e0c000f830000a1fe0c0007c0ce31f060001829e38000302242ae11f060003c6fc19c0ee05,
    0x0f840002405f06000180be0c000f84000141fc0a000581a604c0af840004e340002867c10001f080007c68000312f849c68000c02f830000a05f040007c68000f02a829c68000502f82000501be18000740c82df0738c0001627c100006c0b60df080004831815e1b989,
    0x1f080001419e18000c017c18001f08000505fc1800130b7c1be1000138d0001208f100007c20001f1a0007c21e1631a000780ae0c0009017c18001f1a000541141450738d0002c0cf100005034e200006814874e30f0c000282f820000105487bc0df08000f83082c914f8d,
    0x0c05f06000140be100009817c18001902b840000e1fc0a0007c23405a067880000c10f04000300be0c0002817c1000280df0c0003a06416f839c6000271a000140be08000f8d0001805f046059c68000f02f820003e3400030b0c11a1a71a0001c2f228000f82381a404f10000f02983900cf8d,
    0x0602f830004e300007870000605f080007c3800170638c3c380006087820001805f06000140be08000a067c68000f02f839453e080003857c10000502f820007c30000f826c24e300007817c10001f0e0007c18e34f0e0001c2f238000d810c7be11f040001028627e18f87,
    0x9c60001402f840003e0c000f830007c180001017c1ce300002817c2000050338d0000a09f08000f860001708b011c4ce300006819c68000504f8400038167100004c0be1121e7880003e0c001f06000360671af83000302270a000080921331cf830004817a19f06,
    0x0c017c18000502f840003c057060002c21e20000b06f028000802e049461e180003043c10000602f830000a05f040000c4fc18000f839c61e1800138d0000a05f040007c68000c02f82302ce340007817c10001f1a000140c02dd0538d0003e2050a0007413e10f10000f02e818914f8d,
    0x0502f840004e300003013c38000502f840007c300002037c22806718000301be0800138d0000a05f040007c68001306f829c68000a06f820000a05f04000f860000b025023c3ce300003815c10001f1a000141280671538d000182270a0005423c0d402788000361df1a70c] = some [] := by
  decide +kernel

-- p = 31, a1 in [6, 6]: 220 prefixes, 52 bad tuples
theorem c31_5 : mainCheck 31 6 1
    [0x050338a0002206714000341e638000683cc70001e0a000280b80cf0a000440ce28000f840003e10000b8b3430001a06f827c20000306f82000060df040007879e18000081846360b31e0007c200006187860001821b06d817c200006187860001821b06d817c20003e1ff05,
    0x140ce2c0008019c58001f060007c18001d167860002808d022067c18000f0a0002c11e200005823c40003e0a0002814e367140002c216040005842c08003e0a0003444824f0a0007c180038133870000805f0430c7c180038133870000805f0430c7c18003c0bf0a,
    0x100338b0004e280005817c18000b02f830007c2800118b641ce28000481cc78000b02f830001605f060007c59e18000704700a60f31e0002423e040004847c08001e0a0001c59e140005017c1800070d38c0003e05f062889c6000070d38c0003e05f062889c60003a15f05,
    0x3c280027160001c0ce240003819c48003e0a0001c08e2cf0a000440ce280001817c20000302f840007c14000a04c479e14000f820003e08000f8b0002a0d50538b0003e080006093c30001f06f047c10000c127860003e0de08f820001e19e17f05,
    0x05033890001a0f31c000341e6380002819c48001e0a0001418634f0a000301be080006037c10000f0800030318240007887c20000306f820000a05f040001861e180002019c5961df04000140be0800030c3c3000040338b2c3be08000b89e4380013023097c2000331bf05,
    0x3e100001073c2800090398f0003e10000107f8280006027051c53a100004823c2800050398f0003e10000305f048000302385904be10000f830003e0c000606f828000d02082342be0c000f830005c28f0c0007c0a209f060001c372300001026c0be11f060000434e32e1fe09,
    0x7c2000020e785000120731e0007c2000020ff050000c04e0a38a742000050438b0002a067160007c2000060df050004e36712f840003e0c000f830000c1be0a0000c2e639f060007c18003414786000263a714f830000618b1c0003c32e11f06000143383fe15f05,
    0x1e04f0a0002819e140004817c18000902f83000041fe0a000905ae067147850001208f0a0002c11e2000078400014173100003c43e100001817c18000502f820000e1fe0a0009c59c087147850000a05f040000c36620000c01185ba0f01c7880004c1bc100004c0960df08000487dc2b31b988,
    0x7c200015033890001205f060007c2000090de09000180c9033897c20000f0a000240e63c000f840007c140000824071621e087850001605f060002c0be0c001f050000e04f067850004e3000138c0002c0d11f38c000723000018d0c0ba0df080004059e1bc13f05,
    0x1f080001410e2c0007885c18001f080006459e1800138d9c4be10000785000120731e0007c20003e0a0002414225e087850002405f06000480be0c001f050001c1df067850000a067180007c58e1800028c5c1e63e7160000c36230000b82041e639b080008438e32311f05,
    0x120f31e0003c2800090398f0002a06718000f828000506f811058a28f0a000301be080002837c10000f080002c366200007887c20000306f820000a05f04000f82800090c7823c28000502f820000a1b3100004c1402e7187880000e1bc100002c1b605f080003c3061d211f05,
    0x0704b840001e09f080007c18001f06000903f8240006814414e25f060003c28002714000140be10001f050004e343107850001608f10000280be10001f0500038067127850003e0c001f0a0004e2d70738a0003c2670c0003c1080470ef830001c2fe15f05,
    0x0839e140002093c28001f060007c1800020ff050004a30d0af830003e100005029c50001f080001c3fc140005885c13e10000e817c10001f080003829e18000a023c33e10000f830000c1cf0c0003c0ac08214f83000482270c0003813c11f06000282fc2bc12386,
    0x160338a0001e140005817c18000b02f830007c14000e838c61e14000f840000605f060007c20003e146860001621704f840000c19f040007c20003e0a0002c43810f0a0003c0be08000286e470001906f829c5000220dc87000663a31af840004e1e319f05,
    0x07827c20001302f840001605f060002c0be0c000586f048000f04f849c5000311cf840001605f060002c0be0c000387f04800030cf839464e24000c819c50000b027840003c14000a842c41e140005017c18001e147860000c1d5067819c50001f133860004e35f093890002824c0df05,
    0x2a067120003c28000b02f830001605f06000f8280007027833c28001f080000c0be0c000f840004620f0c0005011e19f080003c43e08000f840007c140005887021e140007817c1000020e7860003e04810f837c1000200f3860001619f04f840004e1dc13f05,
    0x1e09f080004c0be100009017c18001202f830007c28f0c000040a20a012f849c50002612f840002405f06000480be0c00058b3c300010027827c1e638000c819c50000b027840003c14000a842c41e14000481cc70001e147860000e0c60e30b9c50000a1b3860003204f0cf83cc70003615f05,
    0x020738b0001e140009017c18001202f830007c140007077c19e14000f840000a05f060007c200003107860002608f06f840001e21f040007c20003e0a0002c43810f0a0003c0be080001073c30001b02f837c1000080f386000180df04f840004e1e719f05,
    0x580ce28000683cc7000190338a000160671a00078280017067073c28001f080000c1be08000f8400028273100007c14435f080000c1be08000f840000c30f0c0007c14e25f080000c11e20000486cc400018027863c11e20000386f0400025126887c2000331bf05,
    0x0f06e810001e0dd020003009e1c0008813c38001e0a000780a00cf0a0007c20000306f820003e1000088d3c30000c10d836c0be100001837c10001f080004469e180006086c1b605f080002409e1c00030c8c38001d0518e9c6000030d88c000100d50298e7c20003c1ff05,
    0x3c28001103389000260e7160004c1ce24001f050002e067167850003e100005037c08001f08000f828000b10e043c28001f040007c10000c0c6090004e2df040007c100013173870000e1c5027067c10001f133860004632512f820003e2cc1ff05,
    0x3c2800311f389000140df02000281be04001f05000220c3165873c2800311f389000140df02000281be04001f05000220c3165873c28001f040007c100003107860001e09f080007c1000020e7860003c0631ef82000401e70c0003808c09f080009054a1c70d705,
    0x0481cc78000302f840003e0c000f83000441c7180007c0a209f060000c0be1000138a0003205708000f8500016087859c500003027850000a09f08000282e6200009011424e30f100007c18003e140002838404f0af830000e3330c0006011810e10f830007417e15988,
    0x240e63c0001817c20001f060007c18002e0bf0a0000e1df021047c180014087820000c04714000140be08001405f85000050e2854c1663c0001819c48000502f82000061bc120001c0a60a51938b0003e0c000286f048000b022069c5360c00038ccc300010046067c21405f060003c30c1fc15e09,
    0x0481cc78000302f840003e0c000f830005017e140006c24e29f060005021e080003011c50000502f820005017e140001438a1530598f0004e2c0002817c10001f160004c0e03d10538b0003e0c000f8b0001609b0738b0000e2591c000640920b11cf830006c1761ef8b,
    0x0902f8300022067160001808e280005017c1800280bf0a0004230f0b98f9c50001f080000c0be0c000f84000061b3100006c0be0df080007c10001f04000482e6200011897423e08000f820001817e14000945ce29f040003046618000c01141ae11f04000d82bc2f01bf0a,
    0x1205f060000c0be100005817c18000504f84000141b3100006424e36714000040be100005817c180027180009c60001308f839c60000f0a000140be10001f050000810f107850001405f06000f82800071738a3c28001f180007c21a0421d38c0007416e1538c,
    0x240be0c0000817c20000b02f830004e3000138c0002611f0738c0002810f040000c0ce240002817c1000030de090002a0930398f9c580006047850000a05f04000cc42414000684700bc0b31e0003c0be08000786f828001702d032811e14000f8c0001e21d0738c0003e2f11d38c,
    0x0c08f830000205f08000480be0c0002819c6000060ff050002205306784cc780014087820004e2c0002817c10001f160007c0840cb0538b0000c08f0a000140be080019884828001304a84cc786300007817c10001f160003c10a3621d38b0003a3330c000140be0980738c0005c3e718f8b,
    0x04813c2800110338b0002e04f0a000601ce3000190af82800190798f9460e14000f840000604f0a0007c2000120b9880001814d10f840003e08000f8200060273100008c4ba11f040007c1000030df050000c18d025857c10001d19986000340e718f820003e2e41ff05,
    0x0a027870002a06716000540ce2c0007830000a1a70e0009c4be0c0007811c28000f023850001808f0e00078500018085879c500003027850001610f0c0008c47c14000f820c0c630f0a0002c21e18001188f828001f041818c61e14000d87f03000111c2875c18000f17f0a,
    0x540ce2c000a819c58000a033890001e0c000c091c30002712f830004e280001813c28001d087880007c280005873c2ce280001813c28001d087880007c280005873c2ce280004813c30000c0a7860002009f033893c2800100fe060001a20202f83000061fe0bf0a,
    0x340e63c0004819c5800190438b0001e0c00018b3c3000331cf830004e280001813c28001d087880007c280005873c2ce280004819c5800120598e0007c28000707985ce280009043c3000180a7860003804d0d38b3428002411e060001c20904f83000323b80bf0a,
    0x7c18000d0398f0001610b020007c18003813387000643a716f830001a0731e0002c21604000f83000702670e000c874e2df060003c28000a027880007c1400138d9c500003045880007c140005812c41e140016069c40000e1138d7c18003c0bf0a,
    0x7c180027140002c21604000f830007c2800138b5c1ce280006813c38000f0338c0003e0c0003069c3800061338c7c18000f0a0000c09e1c001f050001604f0e7850001e06718000f828000a04586c079e14001c895c38001d0538c7c18002719f05,
    0x0f830004e280001813c28001f06000f85000301e7857c1800050338b00006067120007c1800050de090003e0870ef830001620b040003c0be08001f0a0002011d0538b9c50000f02f820000623e0a000440ae0a7173890007819912000080bc11e04f830000e1fe15e09,
    0x3e0c00138a0000604f0a0007c18003e14000c079e15f06000740be080004817c20001f060001839e180006817813e0c000b845c10000f02f820007c2800018e7824e280007817c10000c0a7860002c048087863c28002111e060001a04f10f83000342de0bf0a,
    0x1f060001808e280001819c48001f06000185782400098f9c53e0c0005849c50000902f840003e0c000f053c30001b0330c1c53e0c000f820003e08000605f850000308c019c53e08000f820005814f0c0001061e16716f820000623c0c0004c23e0df040007028e2fc12686,
    0x05817c1800060238a0002e04f0a0004819e1c0011059c38000a0238b1c51e1c0001817c18000302f840000a05f060003033c14000f831c222387140007c10001f04000f857824000601782180df040007c1000030df050001621f08f82000141fc0c0002846639f04000143302fe0b387,
    0x7c1800190338a00032067140007c180022107860002406712f830001a0731e000340e63c000f830004e30000581781c630000785000320671a000f828000d1138a3c2800190338d0007c140006889c51e14001f0c0003209d0738c000741411138c,
    0x1f06000640ce280001019c50001f060004841e18000f019c53e0c0007819c60000a0398e0003e0c0001073c30001a0998f7c18000f0a0003c0ce30001f050001a22714785000120731c000f82800311d38b3c280039115060000e30e0cf83000362cf0df05,
    0x1605f060002c0be0c00138a0000608b10000f85000140718d9c50000b02f830001211f02000280be0c0003869c6000090398f3c1ce300004847c08000a02f830000e1a718000240e63cf0738c0001404f1000078280004047813c2800180c38d0002004712e839c68003a15f05,
    0x2c0be0c0005817c1800190338a0001405f060007851e1800118d7c190067140002c0be0c000c819c50000a02f830003c28f0c0008c6be0c80338a0001804f0e0009c600027180003c1c62e7180004409e1c000f050006638f0a000f8600019066878c60002319f05,
    0x1605f060002c0be0c0007850001405f06000f828000d1138a3c280003033890001620b040003c0be08000086f048001b0338a9c48000908f820001e05f040007859e180002016413e0e7180002c44e34001f050001e06716785000481be120002432e0d1053890000c2bc13f05,
    0x05817c18000b02f830001e140005017c18003e0a0001c5ce28f0a0000c0be0c000b845c10000f02f820004220f0c0007c09e11b06b820001211f040003c0be080001073c30001e022847c1be080006017c20003e0a000085be10f0a000283fc180005015c14e30f0c000083a828f0df05,
    0x05817c180003033890002e04f0a000441ce24000305f04800190730a9c496140001817c18000302f840000a05f060002829e18000c810823e0e7180007c10001f040008841e18000203c87ce2df040007c1000010ff050001621f08f82000041fe0c000181ce25f04000804781670e786,
    0x2405f06000480be0c000785000120731c000f828000c0e383c871e1400138b0001620b040003c0be08000f8b0002c05f0538b0001211f040003c0be08000f8b000101150710e9c58000b1138d0007c140005843440e08f0a0006033234000981844bc1180538d0002421f17f05,
    0x480be0c00138b0002e04f0a0000c0be0c000f8b000043550710e9c58000502f830000605f08000600ae0c0011051c3000110310c6c23e0c000f820003e08000f8b0003e0550538b0003e08000087f828000b10f847c1000100ef860002a11b06f82000162fe0a786,
    0x0f0a0001808e280009839c5800071338d0007c140007819c59e140005017c20000302f840001805f08000f828002718f843c28001f040007c10000c0d9880004c28b10f820003e0800098b9c38001f06f047c10000a1b3860004e34f10b820007238f0df05,
    0x0f0a0004c1ce2c0009839c5800090398e0007c1400108c9c59e140001817c20000302f840001204f0e000f8280013025873c28001f040007c10001f17e090003e0de08f820003e08000f8bf048001f06f047c10003c0f9860002e0470eb820000a1a30ff05,
    0x5c09e14000b813c280027160000c0ce24000f8b0002e04e0b38b0000605f080005c0be100002817c2000030df05000200df02c843c28001702f840000a05f080000c37c140008037c0b210f0a0003c10001f160001c5be08001106f04800271af820006621a0af8b,
    0x17027850000604f0a000540ce2c0003038c49a1c000087f82800080f1893c0c62cf0a0000c09e14000a819c58000607189343800010ff05000101e3127818c59e14000f840003e100005051c300001027887c20000f040004041e18000b847c10000a0f9860001e21f04000f828833010786] = some [] := by
  decide +kernel

-- p = 31, a1 in [7, 15]: 495 prefixes, 23 bad tuples
theorem c31_6 : mainCheck 31 7 9
    [0x3c20001c023850003e0a7140007c14e280008077c28000e0eb817c200005033890000c30f0c0001861e180001867c28002718f840003e0c000f83000601df0a000540a808f0a7830003e0c0001862c70001f0398e7c1800030c58e0003e0731cf830007231f12f85,
    0x3c200006147850000c28f0a0005009620000485f04000030e30a7c20000b0c5850001618b0a000140ce30000505e460002718f840003e0c000f830000c14f1c0007c0e639f060007c1800060a78e0003e0731cf830003c21c0e0000c0e439f060002c2a62451dc8c,
    0x7c20001f080003009e1c000c811c3800110bc870000e1e514f840003e100007029c5800150338c0001617c100007411e19f080003814e2c000a819c60000b0be080003a08f0cf840001e0c00078e0001e1df06000e470000f0cf83000162b00e78e,
    0x3e10000f84000060a7120002c44e30000c05646000090218f1c38621f080007c20000c0398e000240731c0001829e3800110bcc73e100006813c30000c02786000161670c0004c0aa08e0cf840001e0c0009859c300013045877c1800340f9860001e19f060002c70a3df13386,
    0x1f080007c20001f060007c1800180ac8c0000604310b847c18001f08000140be080002817c10000b0bf0d000140621538d7c20002712000140be08000f89000162271af840003e0c000f890000e2cf073890000e3330c000c874e2df06000305461b918f89,
    0x3e10000f840000628f0e000540ce30000c85e438000a0518f9c6be10000f840000628f0e000540ce30000c85e438000a0518f9c6be100005013c30001102386000041670c0003c11e19f080003c18000f1c0002009e1df06000e470000f0cf83000323030c78e,
    0x3e10000f840003e0c000f830000618b1c0003c32e11f060007c20000d047850000608f10000c03be140003891853e100007813c280016027880000c19f0a0009c6c625f080007c1800060cf850003408f0af830003e2330c0003436439f060000449614f15e08,
    0x1f080007c20001f060007c180015133860001e19708f830003e10000e811c2800100338c0000a1790e0001010e04e0ef840002c04f0a000140ce300001867c28001f0320c1013e10000f830001e380001813c3be0c001c8e0001a0cd0d98e000361591878e,
    0x7c20001f080007c18001f060001829e380007865c23e0c000f840000a05f04000140be08000585f868000a0310a9c6be100002817c10000502f820000615f12000945b809f080007c1800030af890004c2531cf83000601bc160008874e2df060005c49c2a30c78e,
    0x1851e1400128b3c28001f060007c1800060a78e0003e0731cf830001e100002817c10000502f820002417c100005c08e1df08000140be080002817c1000020b3860003e09f080007c180009133860003a04f0cf83000281f30c0007c10c2df06000a439a3ac11386,
    0x0902f830004c2e312000180ce340005017c18000b0bf0d0002e0e31738a9c68000f080000c0be0c0004817c1800120be080002604b06f840003e08000f820001a17c100007c13e10000f820001617e1a000283ce2df040003046618000e830440e29f04000302e834f15e08,
    0x7c20001f08000480be0c000b033c4000240de080004c34404f837c20001f08000480be0c0002819c6000030d88c000463d31cf840001e140008823c40001f0a0005c24830f0a000240e638000f850004e2a71a7850002e2130c0005c13e0cb0f38c0006033410f85,
    0x1605f080002c0be100006013c30000f06000d03e6180007867c18001902b840000a09f08000143ce28001285e450000f087072c29e200002827c2000020338a0002c2270a000400aa0990918f3c4000090a7860000e2330c00070118206187860002617c0c000183c629f06000882a223915986,
    0x0f830003205708000182be10000f830004a179140003030a15f08f830000a05f04000140be08000f830000e3330c0006c24e2df06000140be080007817c1000070bc8a0001a14b0e7823c40000f02f8200002167120005c23e08f10000802f224000c01045be09f06000c834e15911c8a,
    0x7c18000302f840004e30000f830003e300005887c1ce300002817c10000502f820003e0c0007889c48001b0938b7c18000502f820001e05f040008c2f81c0003823c41e14f0e0003c0be08000f8c0000e053043869c6000220bc89000300a712f830004e15f19389,
    0x3e0c000c815c20000b087880003e0c000b089c28000d0d90e7c18000502f820000a05f040007c1800300de0b000443a716f830000a05f040003c0be08000385e450000d0a5873c11e200007817c10001f102850003a09f087880001818c1a0006410e29f06000a039e2271ae0b,
    0x0f830000605f08000140ce30000f830007238000f836c266380002817c10000502f820003e0c001806f05800071b38b7c18000502f820001e05f040005064e140003823c41e14f0e0003c0be08000886f058000902e047c14e30000f8e0002404f0798e0004614f19c8e,
    0x140e714000280be0c0006858c68000e0ad830000e17914000280b00e71b38a0003e10000f840000a05f060007c40001d0938a3c40001f040007c1000381d9860003004506b847c10001f040007c4000020af823c40003a159850001805f06f820004a37914f88,
    0x08019c60000a02f830001a16718000382be0c000a0c9c28001a0298f7c19e1c000f840003e100002817c1800050be070001a2070ee840003e08000f82000182330c0009c53e11f040007c100017193850004e2e718f82000181f30a0001c5e639f040008c2ae3110dc8e,
    0x1f060001413e100002827c20001f060001c46618000f825021221f060009c60000a0398e0003e0c000f8c0000619f0738c0000a05f080000c09e14000f8c000101d5082889c6000090398e000681e70a0001811a0731ef84000281b90a0000c39c14b0cf830002e3330d385,
    0x06847c18002718000140be100001813c28001f180007c21a0421d38c0000a05f04000140be080007817c10000c113890002e11f047880000a05f040003c0be08000f8c0002a04504f839c6000031a785000381e70a0003808e10f10685000601b90a0009c48e34f0a0006038832713385,
    0x05843c4000050338c0000a05f08000240e6380001869c28000a0e7037c24e300002817c10000502f820001e05f04000184782c000e827c21e200002817c10000f02f82000221bc16000140be0980738c0000634f0a000703ce140007011c21e20d0a000485f8140010896014e2cf0a000244383311d385,
    0x1a04f0a0008c4ce34000c039c6000031a785000381e70a000340ce2e5187850003e10000f840002404f0a0007c40001406f843c40001f040007c10001f10000081be08f100007c10001d19986000340e718f82000061be0a0007408e15f04000784661831b285] = some [] := by
  decide +kernel

theorem sorted31 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 31 / 2 → Q 31 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 15 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c31_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol31 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 31 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 31 ≤ s * x i % (7 * 31) ∧ s * x i % (7 * 31) ≤ 6 * 31 :=
  solve_of_sorted 31 (by norm_num) (by norm_num) sorted31

-- p = 59, a1 in [1, 2]: 8555 prefixes, 26 bad tuples
theorem c59_0 : mainCheck 59 1 2
    [0x07820003611f060006c23e0c00078f3c6800121f98d000164071af820000619f06000cce800130b3930007c7400099d7c10000b08f830002c14f16000184ce2c000e03c8d0c54f160004829e34001f1d0000e18f1b99d0004227316000082ce6272c78d0004642e3b38b,
    0x3c08001f060007c1800020b3920000e2792400098aaa0df020003c10001f080002c2ce5800038af0b0001c04f810003e0c000f860004a279240005c23e08000f860004e300006043019e30001c8c0000c15f0c78c000663bc3138c,
    0x1e040005877c18000b0af830004e58001e16000100cf16f810003e10000f840003415f0c0009c54e300004855823e04000f84000121df0c000f8d4e24000f82000141df0c0008848e300001033c5be10000f960003e1870b3960006036717e16,
    0x1f020007c08000b0af840000c147240001c4f248000987347c649f020007c08001d0e7840004e50001c940002671d033940003e18000f860000c279220000463e19f020007c30000e3538b0003e0c000f940004e4d70d3940004e2e639c94,
    0x3e04000f81000160cf120002c2be1c00098d9c4800150b3967c08001f020007c20001d0ef86000062b320000742be11f020007c20000b10f860006c6a314000988be11f02000702be180008909c48000c0eb837c200011159890003e20f18f870007c6b31f990,
    0x0f810003e040005033c78000c0b391000422731e0001cb1e3df020007c0800140c783000121df0c000f8d4e2400078c44d3e04000784000121df0c0008857244000f817c20000f0af880000a2731e0003c38c39f080000c4f83c000e057c3065a322000b8d0e2631598f,
    0x7c10001f040002c23e0c0009053c68003e3a00084abe0b33a0007c10001b08f830000a15f100008c62640000684c8e3e08000b847c1800160af880007c74000f047c166740001867c40000517389000360e52aa849cc8001417c890003e2072078d0006237e3b38b,
    0x3e08000f820001611f060004829e3400038acc68001f020007c10000908f830001415f0c000486ce30000c049cc3a08000f047c18000b0a5860003c74000903301667400078b0004e2c00068a7c19e2c001e0b0003c1e73078b0000427e3b38b,
    0x3c08001f040002821e2c0007853c58001e3a0007c23e04000f820003e0c0001853c48003e380005c13e04000f830003e18001f1c0001e31a0cf830003e1800010a9c48000a08b867c18001015c890002e1cf18f86000304c613f1d,
    0x360df040006c1be08000c047c10000b167890000a2e71200094ab20c705399000360df04000cce800160c78b0007c7400060784b6674000f880003e2000198d30b00009053977c40001f10000f8e8001e0ce88cce8001a17e090004648f16e880007c76c2d38b,
    0x1e040004847c10001708b820004e64001e19000020a732f810003e0c000f830002821f0e000804f244000a02641be04000f830004e60001e1800010097073980000c19f0a000144ce280006867c13e0c000f9800022166333980000c2792be18,
    0x0781000280df040000c1be080013990007864000f837c08000c0ef8200066680001867c38003e340004814069f020007c28001f0a0001454e300005823c63e14000f850007c68000a857416668000f990000c2950b3990004e31a35e19,
    0x1e040002839cb0001f067820001425f10000804f24400058d5813e040006077c100033340000c33e1c001f1a000240a034f810003e14000f850004e300009027c29e30000f850007c680007045c2e668000f8c0000e1df0a78c0004a2be3538c,
    0x3e04000f810003e0c00139800078600002015c1ce60000f810003e0800139900078640004825c0ce64000f820003e1c000189f0b8000506b827c08001f0e000e8dce24000b837439608000f98000361c70b399000442bc33e18,
    0x3e04000f810003e0c00078d00066340007015019e34000f810003e080006059cc8002413a190003e05f080007c10001d10f87000402fc32000141ae09f020000443e14001d1a9c48000f04f840003e3400030d9cb8000215e17,
    0x3e04000f810003e14000f850004e300007053c09e30000f810003e080003891cc8003e360005c1be09f020007c10001f0e000104f8640006877411e04000f850007c6c0003065c2be08000f8c0002421f0a78c000324763738c,
    0x1f020007c08001f060007c3800211d9900000e11f06f810003e04000f820000c19f100008c54e24000c045c13e04000f820003a19f0a000145ce240007847813e04000f870007c725140006423e0df040008883e24000f866c2be1c001f1a,
    0x666c000f830003e0c0007860007c6c000f837c30001f040007c10000b0e5850007c6c0000817c2666c000f82000141cf1e0000c6663c000a815c1be080013950007254000a815c1be080007950000c1632af86000082fe37c95,
    0x3e1800199d0000c0df020007c30003e3a0003c50e6333a0007c20001f080007c30003e3600078118133360007c200007193920007c740007827c266740007850007c6c00099b7c28001313c8a0000c25e0cf850007861e3718a,
    0x0c0df020007c20001f080000c3be1800191d9c48000f06f827c20000904f810001209f020003c500027140003809e08f140007c2000060ef860003c6c0001037c1666c0001873c7800211398f0001808f1ef840007c28000f850004827e3738a,
    0x3e140006837c08001706e810003e14000f1b00066773360007c10001f040007c28002013e170002a05f0af820003e0800030b7c300022159900003c0c82030c7c100007123970005c7331c0007c20003621c890000e1e72ef850006246117f1b,
    0x1e10000f830003e0c000f8800006367120000cd0e05f080005c12e04000b825c0800120c78900006367120001c48205f080007c18000f0a00078d8000c0b99b0003e2000130ae488000b027887c18002e1bf09000081e622f850000c30923f1b,
    0x7c1800030cf810003e0c0007850003c6c000605ccd8001f040007c10000b0f39300044279260007c0be10000f820001218f1e0001c4e63c000f817c2000110c78f0000e2f31e0004c1ce4df04000286f8440013927c28003c2df1b,
    0x7c20001f080002c09e280007870007c6800078e7c38001f08000cce0001c10f860007c70000f023c33e100003067c08001810f860007c6800098138266680007057c30003e380007c18001313c8a0001e39f0e000944c633e34616,
    0x0e847c08001d08f810001604f120003c2be1c00028a9c480013046849c9e668000e847c08003338000142be1c001f1c0001a1f33599c0001e15f02000142be1c00128ae4a000170e70d340ce500007860007c7000099c7c30000119e090003814b0ef860005c73825c94,
    0x3e1400199b0003e1c000f850007c6c000f845c3ba14000b837c080033340007c28003e34000400be173340003c1000030c7890007c6c00078a0c1be08000f870007c6800199a7c10000515c89000162df0ef850007859e35389] = some [] := by
  decide +kernel

-- p = 59, a1 in [3, 3]: 3654 prefixes, 35 bad tuples
theorem c59_1 : mainCheck 59 3 1
    [0x1f040007c10000d0678b0001610f16000844e62c000f810003e08000d047c30000f1a000e468001d0581a3c68002726000141be1c001f130001a11d053940000a0df0c000f898001708306643ce4c001f0d000667550c78d000262be27c8d,
    0x0f820003e080003839c88001206f88000642791a0007c08001f040009cb000030cf850003e58000a879cb0000c06f850001e40001e10000080cd1cf823c80000506f860003e58000f033c5ce58000f900003614b167900002628f33e10,
    0x7c10001f040001c1ce480009037c40003213c8d0003e04000f820004e580007833c68001f2c0003418261f053960004e440003037c40003e220000c1be0a7220003c23e20001f11000161272d391000482fc180002c1ba11f1078c0002237e23c8c,
    0x3c08001b0cf85000181df0a0000c33e1400080cf080000f06f810001e080004839cc0000f1a000e468001c04f81000280df0a0001423e18001189f080002726f820001e2c00198b0000a1e72c000f058000f207893c68000f30f96,
    0x0f020007c1000140af840003615f08000885f2380007827c08001f04000783be0c0003077c18002115e100002e09f020001823e0c0003047c18000c1fc8e0003e0c80cf820004e5c0007970002c0e7293970003c340001973c68000529c8d,
    0x1e04000f820000a1df08000143be1000110be470000f04f810003e080005867c400017067880000e5b3160005c13e04000f850003e14001f120000a0de053920003e14001f12000221dd0b3970003c34000d853c68003625c8d,
    0x3c08000b08f830003415f060003c6800391a0001041e35f020003c100012093920003a12732000e896624000e027c08001f0e0007c38003c200003c1be08000f870001e5c0003883c3ce5c001f0d0002a0c70e790000622bc21c8d,
    0x07810000a0df0a000141be1400078d00072340002911c6be040007820000a127320002c23e1c001089f080001c04f810004e480001867c28003e240003c23e080013970007c480002859cb8e48001f0d0001a3072e78d0002027e25c8d,
    0x1e040002847c28001408f850000a0df0a0008457230000207782be040007820001a0cf160003c6800391a0007013e040006867c28000f1e000f07800060e6857c10000d0678b0001e58000e048c8ce58001f0d0001814f1e78d0001e67012f96,
    0x0f020007c10002722000301be20001f110001611904f810003e080006037c28000f20000f080000b0ad827c08001f0c0007c3000111598b000080dd0a78b7c10001f0c000f8880002271167c34e44000f900001614d0c7900002427e23e10,
    0x3c08001f040009c90000c06f880007c480005846413e04000f82000160df0a000181be20000989f080001704f810003411f0c000281be1400118ae4600007073947c10000b06f850003c440013929c88002912e0c0002421d06f867c28003e25f11,
    0x1f020007c08001408f830002811f060004c5f234000c889ca3e04000f810004e48000684cce8003e240003c33e08000f870003e1c001e100003a05f040007c38003e24000341b61e72e0007c80001f0f3970002624d2fe10,
    0x1f020007c08000e06f850000e11f0a000885f234000f06742be04000f810001a0df0e0005c1be1c00080bf080000f0cf820001620b0e0007439e14000189e468000f02f820004e5c000f120000c5e724000ccb8001a10e859cb800072ff12,
    0x3e04000f810002411f0c0004823e18001109e468000c0e60d90a3e04000f81000181df0a0003c80003c200004413e04f200009c98000608f860007c4c0005067c13e040007830007c4c000299949be0c000f900000810720f830004627e27e10,
    0x3e04000f810003e0c000f830007c4c000782541be04000f810000c12724000cce00027380002c33e09f020007c28001f0a0008c57234000382402be04000f830007c4c0006047c28e0c001f1c000362150799c0000626e2739c,
    0x1f020007c08001a0ef85000160df0a0004857840000e059c8be04000f810004e5800078f000783c000d047c09e3c0007037c38001e06b8700022373120007c10000b06f850003e58000b851c54e58000f8f0002c0db0e78f0006031f2de0f,
    0x1f020007c0800272c0003029e34000f960001824f18f810003e040013910001615f08000f888002728f810001e0df080003c1be10001189e468001f04000581be10001f11000080e72d3910001e3c00011d3c78000f2de0f,
    0x3e04000f810001c0df0e000781ae1c00088dcc480024267897c08001f02000281be1c000790000784000078c2c09e40000d867c20001b0cf84000262bc1e0001ca082cf1af810001e0df0c0004456624000f883c63e1c000f900002810b1a7900001a59c1fe10,
    0x07810000a0df0a0007c40001f100007cb0001e10f810003e08000f820003e1c000f96000181070ef810003e080004847c28003e240003c4be0a7240007c38003e240002443e1d70400078b8001406a879cb8002e24797,
    0x1f020007c08001f0a0007c28003e260004823e067260007c08001f040009cc8000f32000244be067320007c10001f0e0006897230000e875c11e04000f850007c4c0009837c14e4c000f99000142df0ef85000784f41e799,
    0x1f020007c08000f0af830001211f060007cb0001a08f019cb0001f020007c1000090af840007c4800048b7c0ce48000f820000e15f060004849e5c0002835c13e040007870007c480003037813e1c000317f048000f16f870001e62e2498b,
    0x7c08001f02000182be180002837c30000f28000343b0067280007c08001f040003c1be18000f130000c567260007c10001f080007ca8001504d047c08001f080004464e6c000c035c23e08001a09f0d8001f107867c20003e23f13,
    0x3e04000f810003e1c000f870007c4c000a059ca3e04000f810001a19f0a0003823e14001f130002812728f810001e080007890006624000f817c10001f0e000f897230000987081be08001f090003619f0e7890000229f2b989,
    0x7c08001f02000381be14000f880003a5b3160006833c21f020007c08001f040007c38003e228890003a0de0ef810003e08000f870003e5b3140003823e09f02000281be14000f12000020df053920001e5c000e859cb8000e24797,
    0x1f020007c08001f0c0007c3000122798a0001e15c0cf810003e04000f820000c1df0a00078ac628000f857c3be04000f82000161cb06000307e6240008047c13e04000f86000442b312000681ae19f040001c51e24000b057c1be18000f96,
    0x0f810003e040013940003e20000f940001411f10f810003e04000f820001e3c001e0f0002e0432c78f0003e08000f880003e58000a845c0ce580013980003e500002837c14e50000f8f0000615f113980004c49f29e0f,
    0x0f810003e040007067c10001f0e0007cb0000318f877c08001f020007429e08000f870000e533140003c3be20b020009c98001f10000f89800090af819cb0000f06000f898000408f827c18002316790000301030ef830002e5a215f13,
    0x3e04000f810003e0c000f830007c4c0001877c1be04000f810001611f040001c23e18000f960001e18e033960003e14000f850005c4b314000780be20000f830007c4c0006047c28e0c000589f0e0001f0af880007848314f96,
    0x4024e54001391000140df020003c30003e220002442615f0c0007c10001f040002423e14000f960000621f053960003e080002847c18003e22000500ce627220000c2b60c000f960001e055053960003c2c0009863c58000c2398b,
    0x9c880027240007c38001f0e000f888001b02e079c9000030af810002a0cf020009cc0003e22000302cc627220003c10000508f860007c480005051c93e08000f8700024293120007c0be08000f980000625f0f3980004627a22798,
    0x070cf810003009f020006013e040007837c3000331398a0003405e053969ca000272a0009c98000506f860007c4c000d011ca8e4c000b825c08001806f840003e54000e014cdce540009037c20003e26000741be06726000285f238000f850007c4e73708e,
    0x1f0a0009ca0001710e810003e14000f940003a167280006013e040013920003e14001f120000608f1ef850003a1df020002c1be1c000f940002221704c019ca0000f08000f890000202f077c20000a1fe09000160d90af840005234d31f12,
    0x3e140013940003e10000f840003e50000e84640ce50000f820003e08000f85000242b3120000c0be15f040007c100027300007ca0001702a829ca0001f080000c5e62400078d3c73e10001f18000060df0ae840003653212798,
    0x0c027c08000904f810002e097020005823e0c000f94e468000b1ef837c10000904f810002e097020002833e1000198ae470001b0591c5021e380003819ca8000b0e5830003c4c0013949c98000b0cf83000303791c0007c21e41f02000d0c7824000f850001a5d313f13,
    0x7c28000906f810003e1c000f850007c4c000b866c2ce4c0004837c080006087810003e14001f130003a18f0b3930001e080008833c780003159890003818f02f820003e1c00108bcc4800130e1037c10002831e090000a21f0ef850004c69919f13] = some [] := by
  decide +kernel

-- p = 59, a1 in [4, 4]: 3276 prefixes, 64 bad tuples
theorem c59_2 : mainCheck 59 4 1
    [0x0b023c58001710b820002a21704000581be20000a0be448001f020003c68000306f820000a0df0c000f86800333aa863c68000306f820000a0df0c000f868000f208843c68000f06f8700032439120007c3ae08524789000602fc120005c38e5dd093990001e43e1be0b,
    0x130478d0002e217040005442e08000b037c40002819c890003e040004847c10000306f820001e2c001e0b000181073058d3c58000f20000141be18000f900003a14710790000180df0a0007c800006147893c80003e160003c1ca58f16000204b840115e0b,
    0x0b067c10001710b820002a21704000581be2000008af058001f020003c68000906f82000340df0a000f868001404f853c68000906f82000340df08000f8680014105903c68000f12000e448000a08e829091e24001e090004e5f2367890003c3be1bc89,
    0x130478d0000808f1a0000c31e240005033c58001417c890003e040005037c10000a06f82000240e7300002457260000a02c8e3610f1a0007c40001f100007c80001404f883c80001f100007c80000b1399d7c40000e17e090002810f18f880004c75d21e0b,
    0x130478d0000808f1a0000c31e240001993c48002819c890003e04000d833c10001c067820001e2c001e0b000043673078b0003e20000f880003e400002037c41e40000f880003e400013931813e20001f0b000160db1078b0001843913e0b,
    0x4c11e34000b885c10001510b820002c0df10000505f224000f810001a08f1a0006823e140005047c28003417c8a000320820b99d9cb0001510b820001e11f10000486f830000f88582ce580002837c28001815c890004c50f2078a000582bc120009c8cc58f16000048702e729c8a,
    0x0a0878d000240df10000781ae20000b037c40000115e0b0003e04000f820003e080005842c3800261bc8a0003a1570ef820003e080013990003e4000070290c9e40000789000722400050e3c81e24001e090001e14732789000122b933c89,
    0x1e0400078d000060df040004423e1c001f0d000241091af810000611f04000cce8000f16000f05800133af810003e18000f860007c34000d827c3be18000f860007c740008027c3e674001f0b0004e5ce0c78b0002027e3be0b,
    0x0f02000281be0800199d0001e2c001e0b0001e09f020003411e340005067c28000c0cf8500022279140004031e15f020003c7800272c0007c78001f041963c78000506f850003e3c0000876c29e3c001f0b0001e1e62c78b000383131fe0b,
    0x07810001e34000a885c10000f08f880007c3400199d7c080005053960001008f1e0003419e2c001089f058000f1ef810003e14000f850007c34000c027829e34000f850007228000f023429e28001e0a000060cf16f85000682ea1bc8a,
    0x0f020003c68000306f82000380df0e000f86800100868d7c08000908f820001e400001837c40001f200006419215f020007c30001f0c000f868000f0ee863c68001f0c0007c80001e0ee861c80001f336090001e15b10f86000443be1be0b,
    0x1e0400078d0001611f040001423e18001f0d0002010d1af810002e0cf040000c1be080002857c18000c167910002c20320f810003e1c000f870007c340013967c38001f0e000f87000121199c7c38000c139910002e16730f87000582ee1df0d,
    0x0f020002423e080007900000a0df0c0007c8000180668d7c08000b06f82000060df040009cc80039320006c18a35f020007c28001f0a000b05f2280008033416675f0a0007c28001f200007c29e40000f990002e10f14f850001e45f21e0b,
    0x0f020003411e34000a885c10000f08f880007c351140003c7be04000787541000070ef82000280df0e000787322400050d5813e04000f850003e14001e0c0002e11f0a78c0003e1400060fe44800190670f0c13e14000f8c000200df0a78c0007224f23e0c,
    0x0f020003c19e340003037c40001510d85000482fc180004819e35f020007c10001f040009cc800393200094ba809f020007c10000a0878c0003e3c000e055c11e3c0013910003e3c0001837c14e44001991000300e7323910004228e1e791,
    0x0f810003e040003043c10001d0af840003c3400081a3c68001f020007c38001f0e00068e7228000f02c0e3e04000a036c10001408f83000502732e0007c10a5df020007c38001e1c0003c39e38001b177048002626b847c38002c1df0d,
    0x0f810003e040002837c10000506f860003c3b9120007c1b611f020007c08000306f820000c19f0a00070772280002037413015f020007c40001f10000844f2640003847c43e04000f88000143b9120007426471f100005cce644000b847c33e20001f0d,
    0x0f810003e04000f870003e1c001f0d0003c09d0278e0003e04000f860003e18001f0d0003011f0cf810003e0c000f8300072600003827419e04000f830007c380005873c19e38000f98000062df0ef830004c34e1dc98,
    0x1f020007c08000f1c0001423e0c001f0d000060df0278e0003e04000f820003411f0c000f868000616f813c68001f040005023e0c001409ccb8000506b827c08000f0e000f8700011063907c3800362ee090001e0d20cf87000124bc19f0d,
    0x1f020007c08001f0c0007c30003e1a000481be19f020007c08000308f820002a1df0a000f868000f0ad813c68000f1e0003c60003c180007c09e3c000f860003e3c000f865019e3c000f8c0003e1e22878c0005225f1fe0c,
    0x0f810003e040006857c18000d0af830003c3400081a3c68001f020007c10001f08000f0772240004057c23e04000f82000161df060002c7f8300002835c13e04000f84000783b9120003843e11f0400078b800242ce049cb8000c1b997,
    0x7c08001f020000c1be080008839cb0003e1a0001c23c04f1a0007c08000f1c000743be10001f0d0000809f0278d0001e1dd040003c60003c180004c13e04f180003c28003e1c0000c11639f0a0007c60003336f850005228e1de0c,
    0x0f810003e04000f870003e1c001f0d0002005f0e7900003e040008047c18001c08f830007c34000f857823e040007820004e64001c990003e05f040007c38001f20000181941df0400078b8001f0f3970001443913997,
    0x1f020007c08000f1e0004824e58000f8f0003e04f1e0007c08001806f820001c0e72a000f86a2240008041c12e19f020007c28001f0a000f86a2280006877413e04000f850003e3c000d023c29e3c00078c000121170a78c000602471fe0c,
    0x0f810003e04000f850003e14001e0c0002415b0278c0003e04000f820001812732000606f2240004893c6be04000f820003e1c00150de448000f0ea823c08001f0a00018772240008067c2be08000f8c0002421f0a78c0005229f21e0c,
    0x0618f12000cce800150eb820000615f0e000f8e8001f02000281be08000790000140df080007c80000c187893c80000a06f82000140df08000f8e800090688434766740007880003e400013967c40000617f09000060e626f88000364163bc89,
    0x3c0800333a0000c1be080005837c40003e3a0004cebe040001837c10000f20000301be14000f900002208b20f810003e18000f86000782c00058e7c2e674000f860003e400007862c11e40000f8b0001610f0c78b0000655f21e0b,
    0x1e0400199d000060df040002c1be20001f1d0002675f020006823e14000a885c10000506f85000302b9120003c53e040001837c10000906f850007c740007027c2e6740013910001e440001837c14e44001e11000381de11391000582fe3a791,
    0x0f810003e04000b077c10000b10f870007c740006815c3e674000f810002a0df040009c980027260004423e06726000541be080005047c18003e3a0001811e0733a0003c3000241de0c0000671f0c000f898001f06f860007877813393,
    0x7c08001f02000501be1000078b000782c00060bcce8001f020007c10000606389000202b9120003c51e41f020007c10001f0e00040572240002822c3be04000f870001e48000f074823e08000f8b000301cd0d392000222763a792,
    0x0f810003e04000b837c3800030af870007c74000b843c83e04000f810000a11f0c0003c58003c160007408e60f160003c10000f12000e448001f02f820001e0df0c000587fc340005037833e08001f09000341cf16789000722b817c89,
    0x7c08001f02000041be080001837c40003e3a000201be0733a0007c08000f1e0009ca0001f1e0005413c04f1e0005442e080007837c40003c39c890001a1df04f810001e14000f8f0000408e1af850001e28000e053c50000629c8a,
    0x1f020007c08000a06f87000160df0e000f8e8000710f81cce8001f020007c10000d0739300042267260002814e51f020007c100013073930003e3c000a821c5be040007840003e3c000f827c20000612f940000a1d206f84000665be3af8f,
    0x7c08001f020002c1be14000c835c28000521c8a0003e15336f810003e0400078f0001c11f0a0007c78001408f813c78000f040003c480039120007c0be080005837c28001f1e0003c7be08001f090001214e147890003e3f32cc8a,
    0x1f020007c0800160ef820000e0df10000986f224000d88cce3e04000f810001815f04000141be14000f90000141df027900001815f04000141be14000f900003e217027900001e1800088af05800010878e7c30000f12f910001410b16f860006c37e1cf90,
    0x3e04000f810003e18000f860003e400006865c09e40000f8100066740006849c88003e3a0004c44e49f020007c28001f0a0007c80000c06f857c08001f0a000f8e8000406f85cce800031278a000380df0cf850007075e21e0b,
    0x1f020007c08000306f820004e44000791000062df033910003e040001837c10000506f8600026439120004c23e09f020007c28001f0a000307f224000e82782be04000f8500078300005877c29e3000138c000361970a78c0003224723e0c,
    0x3e04000f81000140df0a0002c1be140014897060001206f857c08001f020007c1000150c7840003224f240006c21a39f020007c10000e06f840003e3c0013947c08000306f850003e3c0004857c11e3c00079100016309093910005024f1e791,
    0x1f020007c08000b0cf850003e200007900001e20f200007c08001f040003c1be1800088a9ca8001d0cf827c08001f040007c200030125910003e08f08f810003e10001f1ce450000714b847c10000312f91000161a72af840007024b22f90,
    0x7c08001f020007c28001f0a0007c80001e067087c08001f020007c10001f100007c80000e045813c80001f040009c88001f1e0009ca3e04000f850003e3c000f056011e3c000f910003e11410f85000682c31e791,
    0x7c08001f020003029e340006037c4000141bc890003814b12f810003e040005857c200027220003c88002728f810001e080003835c2000161bc890003e05f04000581be1000078f0002608f1e0007c880026333969c8800363af8f,
    0x3c3ba04000e857c08001d0af810001e1800088af058000f02f860001e3400199d000120df0e000f868000502f87cce8001804f810000e15d08000f868000a025903c6800070ae840007c740007826c2e674001289e488002722f860007228f21f0d,
    0x3c3ba04000e857c08001d0af810002c11f0e000445782c000f873c81e380001827c08000304f810001a1e726000f0772240001822c19e38f180000c13e040008857c18001c1bc8a0003004804f879cb000110af830002027c160006813e0672c000104f22c000f860007c38c1be0b,
    0x130278e0003a15f02000742be04000786000222bc160003c0be18000f820003e08000f870002c3b9120001c0e675f0e0007c10001f0e0007c80000512f872c10001e08f850003e400006017c11e40000f9b0003612524f860000225f21e1b,
    0x1f0c0003c6800333a0007c30003e1a000140be1f33a0002413e040004827c08001f0c0001c7f830000e812c73e18000b825c08000906f870007c34000f852441e340013910001e44000502ccece44001c910003e189093910003027e3bf0d,
    0x070399d0003e1c0001827c08001f0e000f870001f0f3913c70000304f810000609f020003c300028133930002409702f860003e0c000f830007c380000833c69e38000f830007c700007043c63e0c00080af060001f06f86000702fa39f0e,
    0x742be040005037c08000a06f810001e18000f0e244800060ef017c30001f040007c1000070ab84000443be1a000989cc5df040007c10000508f830003e3c000f814c11e3c0013950003e3c0005827821e3c000795000181232af86000622991f395,
    0x0f860006674000f850003e14001f1d000080df0b99d0003e08000f820003e18001e0b000240d60cf820003e080013980003e3c0002819cc1e3c000f850003e3c0003017c11e3c001f0b000341990a78b0002a3f931e0b,
    0x3a15f020000c13e040007900001411f0a0007c80000f0450b3c80000304f810000609f020003c30001013e0b0001e05f0c0007c18001f06000444f830000884ccebe0c000f830003e40000e831439e40000989e450001f06f860007831f21c8a,
    0x66740004827c08001704b810004e44000791000140b33b3910001209f020005c12e040002837c30003e3a0004c1be0b33a0007c28001f0a000f060000b0ef853c60001f0a000786f224000b881c23e14000f8c000160de0b3910005027e3be0c,
    0x7c30000904f810001a09f020007c3000161fc890000a08f1ef860001209f02000cce0001f0c000f8e0001204f06cce0001f0a0007c28001e1fc8a0002408f02f850003e14001f1c0002604f1d99c0001e300007863c60003839e0c,
    0x140df02000281be04000f850003e14001e0c0001639f0a78c0003e08000f820000a0df0c000287f224000301ccdbe08000f820003e1c000f0ee448000d10f877c10001f0a00018772240000877c2ae08000f8c0003a1530e78c0001c37e1de0c,
    0x05037c08000906f810000a15f020000c1be1400080cf058001f027869cc0000906f810000c10f020009c88000f220003c73a127220003c10000b06f840002227c160002c5be08000b037c20000f1e0004c11e3c001f11000260e72d3910004832914f8f,
    0x0f200007c30001f060007c18001f200007c0a80cf200007c10001f040003c2be10000f900002c05e047900003e08000f860003e3c0001897c33e08000f830003e3c000c017c1be08001f150004e45f0cf830003e3d621c8a,
    0x7c28000f1a0001833e04000f850007c340000897c09e34000f840000c19f020007c200031149970002421e0af840001e08000f840007c3400070d7c10000c073910001e3c0009823c78001919f090001631f0af840000a4581af8f,
    0x0b825c08000f1a0001413e040007880007c340004824c0be20000b825c0800050278f0001619f060006c7f2240007897c23e040005813c5000060ef840007c34000b811421e34000785000282f9140003c13e140001899c50001f10f850002643e1bc8a,
    0x7c40000306f810001e34000f880007c34000b880c2e670000f840000a15f020007c20003e38000242be133380003c10001f080007c7800061ef82000040e72e000f86800040268d7c10002513e170003e16522f840004e57a39f0d,
    0x0206f810000615f020005833e04000c067c180031127920002e15906e077c08001f040007c10001f080006449e48000e035823e08000f820003e1000048a2c8800262d0917c10001a0ae830005027c180007809e0df040008c49e30000b831cb3e10000f8f,
    0x140df020000c1be040002857c0800272c000ccb000070268344d4e58000f840000a15f020007c200009145910001c0e722f840001e08000f840000c379120001cc3e080006039c88001e1bc890000e29502f820007c5800048b7824e58000f8f,
    0x0b067c08001406d810000a15f02000682ba0c001a0ce448000b1cf863c48001406d810000c10f020003423e0c000c8af060000608d8698cce440007820001811f06000305f224000f817c1000130af840003c379140001c52a05f040000c53e2400038b7c19e30000f8f,
    0x0e887c08001d10f810000604f1c0003c28000815e0c0001804b0cf850003e08000f82000666c000f900003205d047900003e08000f870003e40000a87540be08000f870005227c180005c08e1df040007cd8001336f85000682df21e0c,
    0x7c28000f1a0001833e04000f850007c34000106080e668f1a0005023e040003043c08001f0a00090672280000871c63e05f0a0003c10001e06b840007c340007847c10001606f840001e3c0009823c78002e159890003c1272cf850001033914f8f,
    0x1f0a0001821e04000f870003e14000a0ef060000c0cf877c28000f1e0001821e04000f850003e3c0007851c59e3c0007820000618f120007c78000f1ef820003e1c00140be448000106b877c10000515c89000162df0ef850007471f1fc89,
    0x182be040002857c0800110ef81000160df0a000606f2240005812829640f1a0001821e040009877c08001606f8400036439140004c0be1e72e0007423e04000b037c20000f1e00008e9e3c0007837c38000e1bc890003e0800028ae44800272ce879c88003c1cf8f] = some [] := by
  decide +kernel

-- p = 59, a1 in [5, 5]: 2925 prefixes, 58 bad tuples
theorem c59_3 : mainCheck 59 5 1
    [0x07823c58000c0478b0000e09f0e0001c13e1c000d0bf048001f020004c14e600006067c20000a06f840001c2fc12000109360a7307890001819f08000281be10000d0bf050001f073989cb8000f100001c64e40000f847c4000221ff09000464c704f880003e30f1ff0b,
    0x0f020002c33e0c0005867c18000904f870001c2fc12000484300df020002823e140003827c40001904f85000242fc1200018b3c15f02000682be0c00078a000782800018f9ca9e2800139100066440006073c64e44000f8a0002a0a72278a000142f323e0a,
    0x0f020003c580027320001813e0c001f0b0000819a06f810001411f0a0001c13e20000c827c28002c15e090001e29f02000682be0c0013940007c2c000f853451e2c0013910006644000e821ccce44001e1100016167293910003237e17c94,
    0x3c08000c0478b0000e09f100003c11e2400160af048000f14f810001e08f160002413e1c0004827c38003127e09000361df020007c28001f0a0007c60000f161027c28001f0a0007c60001006f853c60000415f090002a22728f850002e33323e09,
    0x1f020007c0800272c000442be10000f0b0002009e0278b0003e040006057c18000f14000f050000e20f813c50001f0e0007c3800341399d000320970ef810003e1c001f160003a0940ae037c38001f140000813c1c23678a0001027e17e0a,
    0x0f810003e040013960002215f08000f8b0000312584780ce58000f810003e18000f860001827c140007440e51f020003813e1c0003027c18001f33a090003210706f810003e18001f160004e49f0c000184be28000e827c1be18001f0b,
    0x1f020007c08001f080007c20003e160006c23e04000f810004e600006827c18001f300006813e067300007c38001f0e000f858001904b877c08001f080007cc0000d04e849cc000201cf8a0000a0970ef840007827c2bf0b,
    0x1f020007c08001f080007c2000342da090003611f020007c08000d04f880004e50001c940003c0d60cf810001809f0c0001813e0c000f0b0000a0870278b0003e10001a167c600006053185c1be10000f940003e2090ef840006026929f0b,
    0x7c08001f020007c38001f0e000c04f828000c825c3be04000f810000415f08000182be10000f0b0000610f0278b0003e0c000f830003e600008857c1be04000f830003e60000f8414bce6000198f4c50001708e077c18001f31f0b,
    0x1f020007c08000908f830003215f06000f858001306d813c58001f020002823e080005047c10003e160001413e04f16000501b6080005037c10001415e090002e16732f810001e1c00098ccc900019043177c38000915f090002c0dd04f870001e3733bf0b,
    0x1f020007c08000c04f860001c09f0e0007cce824000f847833e04000f810000415f08000182be10001409e498001b112137c08001f060007c18001419c93000404c40af837c08001f06000606be6400109c342cc61f06000904be50000d86ccd3e0c001f0b,
    0x3e04000f810003019f060002c2160c000f0b000200ce0278b0003e04000f870003e1c001a0af048002524f077c080027320002c1be08000f990001e35b033990003e1c000f990002e085308837c38001615f090006675308f870000865c13f0b,
    0x3e04000f810003e1c000f870000633c14000701ac1df020007c080027300001419e28001f0b0003e15f0278b0003e08000f820007824000f014811e2c000f820003e600005057c3be08001f09000040df0ef820001636e17e09,
    0x3e04000f810004e64000e877c18001f320009c936067320007c08001208f830001a19f060007858000e087813c58001f040007c10003c120006c42608f120007c10001f32000141ba0a732000f848000c20f823c48001f33f0b,
    0x3e04000f810003e14000f85000682fc120001c5bc15f020007c08001f100007c40003417e090001c11e10f810001e300003067c10001f1800018a1e2df020007c28001f18000201be21f0a0003c50000f0a78a000123ca19e0a,
    0x1f020007c08001f0a0007c28001f180007c2922df020007c080006053990001a08f1200050578240012163c53e04000f870003e1c00070bf048001e0ea027c08001f0a0007c60001210f853c6000011df090001c41f0ef850004645f19e09,
    0x1f020007c08001f0e0007c38000e17e090000c0df0ef810003e04000a032c60002726000e498000e0678b7c08001f040007c10003e2e0005c0a20a7320007c10003e2e0001c73c0a72e000f898001208e829ca8003c2bc93,
    0x3c08001204f860000c09f0c0007c40002416f8d0003e21f02000142be0c0002857c18001f10000304e644000f887c08000508f830003409f060007c6f824000182341be1a7220003c38000f1c0002c73e1c001c8e0000e11310f870007c58f1e78e,
    0x1e04000a821c8800272c0007c40003e2c0003c7be04000602ccd0001f0e0007c3800341278e0003e21f020007c28001f0a0007c60001006f853c60001f0a0007c60000b08b879cb0000913e0f0001209f10f87000163b42cf8c,
    0x1f020007c08001904f850003809f0a0007cc8000508f019cc8001f020007c38001f0e0007c6f8240003095c3be040013980000a09f0a0007cc0001c04e819cc8001f0e0007cc0001f0e60b9cc000011278a0003a08f14f870002c61f33e0a,
    0x3e04000f810002609f0c0002c13e18000f990000a11e033990003e04000f870003e1c00079a0002009f0399a0003e14000f850003e640005047c2be04000f85000724c000b037c2ce4c0007930003c1520999a0003e64619c93,
    0x3e04000f810001809f0c000ccd0000f3400078118073340007c08000c0af830003409f060007c6f8240005833c73e040004847c18000d04f830003c2fc140007043a0df020003c38003417a0a0001e2df0e0007cd0001334f870003663c1479a,
    0x0f810003e040001063c58002722000cc880021306819c88001f020002413e1c0002837c30000a179920002c1f134f810003e14000f850001e67c120007813c15f020007c28000f180001cb9e30000f910003a166253910000827222f8c,
    0x0f810003e04000f850003e14000f99000062df0af810003e040009847c18001a04f83000582dc12000641ce55f020009cc0000304f870003e60000e02740ce64000f8500078280008867c2ce6000078a0001609f0cf850002c65f31e0a,
    0x7c08001f020007c28001f0a000904ce400005877c2be04000f810003e18000f860007c2c0005843c09e2c0006027c18001404f880001e640013919cc8001f0a000f858000406f865c28000d1278a0000c1df0cf85000182b816f99,
    0x1f020007c08001e04b860002409f0c0007cc8001804f819cc8001f020002411e2c0002837c30001f19e090001623334f81000380c7180000c13e1c000f99000060de033990001e14000b0bf05000130cb037c28000d2678a0001e41f0a000d05a825933390,
    0x1f020007c08001f0a0007c28001f320005423c0a7320007c080027300000c13e1c000f980003809d033990002209f060001413e1000048cf0480013107847c08001f0a0007cc0001f0a3839cc0001113c8e0002e10e1cf850001a31f32e98,
    0x7c08001f02000381be100002827c20001f320005423c0a7320007c08001c0638c0000609f0e0007cc8000306f019cc8000504f870000a0df080002477824000e828cd3e040007850001e31c140009cc3e14000709e470000b12f850001835f33992,
    0x7c08001f02000642be10000f880003e64000b853c43e04000f810002409f060001413e14000f990003809d033990001211f060007c40001619e090003a0ce10f810002611f060003cc0000d04a839cc000011278a0004e47334f880000e65812f98,
    0x1f020007c080027300007c40001f30000700b6227300007c08001f0a0007c28001f320000c3bc15f020003c60001f100007c60000b16f887c08001f0a0007c60001604f053c60000713394000120df10f850005825f30f8c,
    0x0f810003e040007847c38000304f870003e64000e02740ce64000f810003e14000f850003e64000784682be04000f830003e0c00028cf85800160eb887c18001f060003cc0001004a839cc0001213f100003615710d830003026720f98,
    0x3e04000f810004e600001827c38001f300007013a067320007c08001f0a0007c28001f320007013a067320005c38e0c0013910006644000b883c0ce44000f850007828000e02542ce6000078a0001c11f0a78a0004e41733e0a,
    0x0f810003e040013980001615f060007cc0001f028859cc0001f020002423e08000c867c10000f320002012e067320007c38001f0e00048678240005892c3be04000f870003e600003875c1ce600004893c50001b0a6897c38002720f99,
    0x3e04000f810004e60000f880003e60000f035c43e04000f810001810f180000c13e1c000f990002211f033990001608b160007c40001719e09000162cb10f810001e14001c93000424df0a0003c98001e10f850007025e31c93,
    0x3e04000f81000240a72c000501be20000f990003809d033990003e04000a829cc0000304f870003e64000183780ce6400078c0000e09f100007c60001c0ef013c60000f0a0007c6000120438c7c2800181e38a0001c18704f85000602df32f8c,
    0x3e04000f810003e14000f850003e33c140002823e15f020007c08000c06f82000180df040003cc8000804b819cc8001f0e0007c38002120e090003e1d104f810003e1400058cf050001b04a877c2800301c7930002a0dd0ef85000602cd18f99,
    0x3e04000f810000c08f1a0007c400033220001033a067220007c0800150478d0003e20000f990001624f10f810003e14000f850003e300003057409e30000f850003e300005877c29e30000f910000c11e10f850002c33c13991,
    0x1f020007c0800272c0005041e10001f160000a21f033960003e04000f870003e1c00079a0002209f0399a0003e14000f850003e300003057409e30000f850003e30000c837c3ce58000f9a000361db0b99a000163be2cf8c,
    0x7c08001f020001423e0c00078e0001e380005837c09e38000f810000611f040002c23e08001f170001e35336f81000280db04000281be08001f170002008f033970000e0df04000e04ce6c000a864ce2e0e732000f870001f0e000704a82b42e78e,
    0x0f810003e04000f850003e14000f8c0000c0de0278c0003e040003029cc8000710f820007c58000c811cbce580009837c10000f0e000f8b8001004f817c38001f0a0007c60000d0a5893c6000121ef0e000120990af870004827e2ff16,
    0x0b857408000a06f810004e600006057c18001f30000740a6167300002813e040013990001619f040007cc8000c08f819cc80006047810001e1c001b177048000b1af870001614b040007cc0001c04e819cc800071d98a0003c14604f870006825f32f98,
    0x2e19702000281be04000c037c08001308f83000682f4140009cb3e18f160002813e040001827c08000608782000142fc120007c11a3272e0001811e040003837c1000362ee090001e0df0278e0002e0df04000d04e6480003897c0ce48000f9b9c48001f0e000304dc5cf3478e,
    0x4e6000078c0003e14000f850003e300002017c29e300013970004e640007067c10003e2e0005c34e6672e0007c38001f0e0007c60001f0e3019cb8001f0a0007cc8001f02b877c280032127930001409f0ee850003025730f8c,
    0x140df02000281be04000f850003e1400078c0002c0430a78c0004e5c000a023c08000a06f820007c5c0007829cc4e5c000f870003e1c001f170003e1c6033970003e14000799f048001b02a877c280016239890002a1970ef850003c2d812f8c,
    0x5c23a040001827c08000b04f810001e09f0800078b00022373960000609f020002c13e040007827c20001e1600008d1e2c000f830003e0c000f990006671f0c0007c18001f320007c0a20a73200024496700013927c30000e2df0b,
    0x3e140013980001609f020007c28001f300005c29c067300000c13e0400078d0003e14000f8d0002a05b08f850003e0c000f8300078280005872c19e28000f830003e340011976019e34000f8a0000209f0e7850003025f1be0a,
    0x0e847c08001f0a000281be04000f850001435f180002c21e31f0a0002813e040001827c080014087820001e64000c815414e64000f870003e1400058cf050001f02b877c28001f0e0004867824000f813c6161c000e13f048000306f877c2800342af99,
    0x5c23a04001398000300df020004c23e0c000f980004459d073980004e640001827c080014087820003e64000f811824e640003023c08000b0a5820003e60000e02740ce6400078700068273240003c5be1c00050ae490000f14f870006025f31992,
    0x4e600008857c08001f060007c18003c140003459e0cf140009cc80006047810001614b040007cc0001c04e819cc800272e0002c29608001f1700026067333970003e0c001f170001635f0e0007c50000706f87000302fe2fe0a,
    0x27300007c2800030399c0003e14001e0a0001e04b0a78a0004e64000f870003e1c000f980003809d033990004e5c000f850007c5c000b81742ce5c000f870007c5c000e035c3ce5c000f8a000140db0ef85000385cb1fe0a,
    0x4e60000f850003a047180007c28001f300007c290067300009cc80006047810001808f140007cc0001c04e819cc80014047810003e14000f990003e04618f850001e1c000b0cf048000706f017c38001415e09000260870af870006025f32e98,
    0x140df020009cc8001f0e0007c38001f32000442ba067320006023e04000a833c08001d0af830001e60000983380ce60000f820003e08000f9900030055053990003e0800040bf048001110f877c10000c14609000380cf0e5820002025c32f98,
    0x3c1be04000f850000604f160007c28001e1660a0003804f18f850001409f020001811e040005867c10000f320005414e64000f870003e1400078c7048001f02b877c28001f0e000385f824000606cce3e1c001d13f0480007073947c38000f1cf99,
    0x05037c08000a06f810001e300007850003e300005011c63e140013990002808f02000241be08000f990003809d033990003e1c000f870003e640007822c3ce64000f870003e300007017839e3000018f7c50000f1ef85000023df19e0a,
    0x3e140004837c08001f0e0007c28000f18e090003e0570ef85000120df020001823e04000f85000724c0007847c2ce4c000f820003e08001f170004e5e7320007c10003e2e000144ba0a72e000f898000b04b859c98001733c93,
    0x0a06f81000140df020007c28001f0a0007c60001b025853c600027320005011e040004837c10001f320001843e0a7320007c38001f0e0007cc8001f0e3889cc8001f0a0007c60000302f853c60000314f890002e09f0ef850003829732e8c,
    0x0f840004e60000f870003e10000f980001a09d093980001e300013960003e10000f8c0003e1590cf840003e0c000f830003e30000783c0e1e30000f830007c58000c81743ce58000f9c0000619d08f83000782871939c,
    0x9cb0000a06f810003e14000f850003e30000a863c5be140001827c080014047810000c0df04000f8b000272319b9cb00014047810001e1c000f0b3048000c0470b7c38001f0a0007c60000302f853c60001235989000280cd0af87000382fa2cf8c] = some [] := by
  decide +kernel

-- p = 59, a1 in [6, 6]: 2600 prefixes, 65 bad tuples
theorem c59_4 : mainCheck 59 6 1
    [0x3c080012067890003e1c000f87000062fe12000247ac1df02000281be100005037c20000f10000185fc240007827c080027280001413e10000f940001e1120668b9ca0001f0e0007ca00002309023c73e1c00090de470000f20f88000782763af94,
    0x3c08000f120003413e140003835c38003e120003c13e040008823c80001104f870001e2000028be480000f04f810003e10000f840007c240013957c20001f080001854e38000b868cbbe1000090de470001f08f880003077c25f09,
    0x0f020003c4800333a0000c1be1c001f090001e09f020004411e400008827c38000704f870000a2f9200003c13e04000f840003e10001f090004e55f080007c20003e3a0002c2962df080007884e30000f88000242be3bf09,
    0x3c0800050af840000a15f080003c40000617f090001e09f02000241e668000f870003e1c00098ad848000d128027c080027280003c800039200004c1ca50f200007c38001f280007c21e0df0e000f880001e0ef880001e29529c90,
    0x3c08000a06f84000140df080001c13e1c00030bf848000f04f810002e08f0a0005c11e140008039c90001515f090001e0df020002c196100001867c28001815f090001e2df0a7900000c19f0a000305be28000e82743ba167280007494e30000f880007877e13e1c,
    0x0781000140df08000281be1000078800012339200005c43e040007890001e1cf04000281be08001f090001825004f81000260df040004c1be08001f090002e08f20789000260df040001453e2c000f849cc4e58000f109c60000f1ef88000282be3bf09,
    0x3e04000f810003e14000f85000162bc240008c93e11f0a0007c080027260009cc8003e260004813e067320005c13e0c0002827c20001e120001410e04f120007c28003e260009ca1c16726000f8c8001f085039cc8003233f09,
    0x1f020007c08001704f850003e20001f090003a053107890003e040006027c28002724000f84800080e7813c48000b06f870003e2000068a7c58000f1468b7c08000f080003453e2c0005034c2be10000f92000040b134f84000222be13e12,
    0x7c08001f020007c20001f08000f84800272af840003e04000f850003e14001f0900038097027890004e50000f880003e500005037c0ce50000f840003e50000d867c2be1000079b0003809f0af840002e29921f09,
    0x3e04000f810003e10000f84000262b9200009cabe10000f810000a0df04000141be08000f090002009f02789000260df040007c40000614f8b0002619f10f810003e1000030a7c580017053947c2000091d98d0003a0cf20f840000639f17f09,
    0x1f020007c08000b085830000a09f08000f848000f0e9813c48001f020007c28001f0a000f848001c04b813c48000f140009c88001f140005c116067220007c28001f140004c23e0cf140007c88001504b859c88003e13e11,
    0x1f020007c0800090af840000a09f080000457c4c0007851ccae04000f810001215f080009c90003c240005413a067240007c18001f060002451e30000f039ccbe04000f83000062cf180001011a1130af830003e480003175c1ce48001f09,
    0x3e04000f810002c15f060001c23e0c00098af090000f0a3995c08001f020002823e080001847c1000071538d0003a11334f81000140df04000281be08001c907c58000e213937c08001606f820000a31f160007c33e11f040004476634000f867c14e48001f09,
    0x1f020007c08001f0a0007c28000f15e120002e1170ab810003e040002837c10000506f820003c240008027c09e240003873c10003334000e4d0000b112937c08001f0a0001c54e3400058e3c6be14000f9a0003e1030b99a0002c2c419f09,
    0x1f020007c08001f060007c18000e17f09000103471c3877c08001f020004024e540013910007844000b822c0ce440013940001811f0a0007ca0000a0a1843c81e04000f830001e280004867419e28000f910002a19d07391000042fe12f8a,
    0x7c08001f020004c23e0c000f88000342fe12000344be21b020007c08001208f830004e44001e110002e08b033910003e14000f850001c33a1200018b1e25f0a0007c28000f140003c29e28000f910001a21e0ef850001826422f8a,
    0x3e04000f810003e1c000f87000122b9200000c23e1df020007c08000e08f850006668001c9a0001622526f810003e08000f820003c240007813c48001f040005853e2c0009837c3be08000f9a0001e21f0599a0004e39415f09,
    0x1f020007c08000506f850003e20001f1d000100df0399d0003e040001847c10001f0e000f8e8001204f077c0800070ae820003e1c00018af848001f10f810004e48001e120002e11f0d3920006648000e859cb8000515397,
    0x3e04000f810001208f120003c40000b15f090004e50102f880003e040001023c48001f0e00078e8002124601cce800180678b0003e1c000b0a7c58000506f877c08000f08000085fc240009850c5be10000b8f6460001c10f84000222b613f1d,
    0x1f020007c08001f080007c20003e3a0001c3be11f020007c08000706b850001c19f0a000f8e8000806f81cce8001306f850000c19f0a000305be280008824ce3e04000f840001c2be120001c48c51f08000e067834000f880003e2b423f1d,
    0x1f020007c080027280001813e0c000f940002e09f033940003e04000a057c20000f10000684be28000e817c40001204f830002409f06000b04be280011917c33e0400199c0003e50000209cce4e50001e1c0003c0b338688000663c729e1c,
    0x7c08001f020004c1be140007880003425f14000740be20000f810003e10000f84000242731e000201b611f020003c2be080013970004e5c000882ccebe04000f840001425f140007819e29f080007cb8001f08f880005c26e27397,
    0x13940003e1c000381cce8001f0e0007ca0001d0ec019ca00027260000c13e040006037c10003e26000200ce527260000c13e04000f870007c4c000b81543ce4c000784000242731e0003c0be10000a0c9c78001f04f840002825f2998f,
    0x06867c08000d06f810002c11f020001c33e100007940003a227280007c38000304f810003e1c00170964800005027907c380014047810003e1c000b0a7848000b1258a2c38000606f820002c29e120007809e10f140003cd8000a06f82ccd8001329e1b,
    0x320df020009ca0000f140001423e0c000f8a000064db0678a0001409f020001811e04000787000242671c0001c13e05f0e0005011e0400199b0003e50000f814cdce500001836c10001f140004c09e24f140007cd800050999b3c3800272ef8a,
    0x542ae04000d834c08001b069810001e1800030e7c50001f06f860001409f020002813e04000e057c10000915f090003e14f147890000c08f020004c1be0800048cf848001d027037014e600009837c10001a15f090003e0652c78a0000e33e220003c63e18000f8b,
    0x6843e04000f860004e50000f860003e500005847c1be180005027c08000304f810004e600019980003a05d053980000c08f020007c30000f160001c31e2c0006037c10001f280005c12e127280007cc0001d0c9029cc0001330f8b,
    0x0c837c0800140cf810003e1c000f87000162bc220005026675f0e0003c58000506f810004e60000f8b00016067233980003e08000f820007c240006057c11e24000f820007c240001037c3be08000f98000140df0ef82000202be13998,
    0x0304f810003e18000f830003e0c000f8b0001c0560cf830001209f020003c50000704b850003e28000b8794b9e28000e857c08001f0c0007c58001f0c78b0003e0c000f8a0000a06728000f888000704f839c88001d14f94,
    0x1f0c0006423e04000f830003e0c000e0af088000a0ab867c18000a04f810000c08f020007c30001615f090000a04f12f860002808f020009cc0003330000382be0a7300007c18000d15f090003e04b20f830003e60000182682be0c000f8b,
    0x1f0c000183be040002837c08001f0c0002c6784400068e9cbbe180005057c08000506f810003e1800078b0000e18f160007c10001f04000f848000c0af823c48001f04000f848000c20f823c48000519f11000240de0cf820000632c12f8b,
    0x1a0df02000581be04000f870003e1c00130e3c600027232927c38000f16000681be040001837c28001f160001053e04f160007c10001f04000f84800180cf823c48001f04000f848000702f873c4800031af8c0001c31e0ef820003029f17f09,
    0x3c5000272a0001c3be040005027c28001f140004c0ca54f140003c580027280001413e14000f8a000261cf1678a0001611f020003c30001f160003c4be180007830003e5000048814a3e0c000f103c60001c0cf830003a2d528f8a,
    0x272a0003c58001f060007c18001f16000741be18000f850001620b020007c28001f140001813e14f140002c0ce50000f850003e280002853859e28000f830000633e120007c08c09f060002c61e700013927c30001f2af8a,
    0x320df020009ca0000d06f810001e14000f94000062df06f850001409f020007c40001f10000c04fc74000b04ccebe20000a023c08000306f820003e50000e84540ce50000f880002424f180003c33e11f10000246e630000304341be14000f8a,
    0x3c48000f0ae810003e20000f880007c240003015c41e24000d057c0800333a000581be14001f090001c1de02789000221df02000241be1400068a7c580002025907c29e2c000f880007c74000c815c40a5b33a000f86a230000f840001c2fa3bf09,
    0x1e15d020003c2ba04000f880001e10000b143c60001710f840000609f020000c13e0400078d0003c2400078d3c48000304f81000060df0a0001853e2c000f858cc1e2c000f880001c31b16000581ce55f10000f868000b1a9037c2000211af09,
    0x0f0ae810003415f02000443be040007840000a2be120003c0be100005827c080027280001c13e0c000f940002415c023839ca0000f160001c13e0c000f8b0000c08f1278b0003019f060007c58001a0d3943c5800241af8e000061c404f840004a37e12f8b,
    0x07857408001a0af81000221df02000241be1400028af848001e021886c29e2c0001827c08000304f81000060df0a0002c67c24000f859cace4c0001827c0800060eb82000122fe120004412e1472a78f0003019f0e0004c5663c000c017441a0b33a0006464e3c000f840007c24f2d98f,
    0x1f08000641be040013940003e10000f9400032195093940001e240001827c08001f08000f848000b0858a3c48000f16000281be08001f090003404f16789000180df040007c580017051943c58001f1dc8c000380dd10f840003229f17f09,
    0x1e15d020003c48000a06f81000060df0a000f8480017107013c48000c0af81000140df020003c2000162878c000064df080007c10001f04000f848000b0cf823c48001f04000445663c0007019ca3e0800170de460001f04f84000362ec37f09,
    0x320df020003c48000f160002c2960c001f090003404f167890003e10000f860003e1000138e0003805f0c78e0003e08000f820007c240001047c11e24000f820003e2c000a022c31e2c000f8e000220d708f820003e29717f09,
    0x272a0004823e04000f870003e1c000f950002e15f0f3950002411f02000681be04000e037c20001f2a0001c1be2272a0007c10001f040007848001008f823c48001f040005853e2c0009837c3be08000d8df06000110af877c10001d2bf09,
    0x7c20000b04f810003e1c000f840005025f140001412e1df080002c13e0400078b0003e10000f8b0003e1071078b0003e0c000f830001e500002031c0ce50000f830003e2c0002817c3ba0c00128de4d000020cf847c18001f14f94,
    0x0f840004e5000078b0003e10000f8b0003c11b0678b0003e200006857c08001f08000304be28000e81543be100007037c08001f100007ca00007107819ca0000304f850003e2c00068d7c29e2c000f9c000221570999c0000a39f28f8b,
    0x0b065810002411f020007c38001f0e0008073e28000f835423e1c0009047c08000506f810004e600019980001e11e073980003e08000f820007c240006814c11e24000f820007c240001037c3be08000f980006671108f82000202b613998,
    0x05827c08001f10000381be04000f880007870000d823446670000b047c08000e06f81000220f3360003ca00011043819ca0001f0a0007c28001f14000780b221f0a0007c28001f140003c59a14f140007ce0001e08f08cce0001f14f94,
    0x4e50000f880001c0df020007c40001f280001c41e067280000c13e0400078b000180df040007c580017051943c580014047810003e20000b0af84800110478a7c40000b065820003e2c000f857819e2c000f9c0003609f1199c0000e29f17e1c,
    0x4e500009047c08000506f810002615f060007ca000150d99b9ca0001208f810001e2c000b865c18001f16000501ce50f160007c10001f04000f848000d029823c48001f04000f848000d02f823c58000518f980002c15f0ef820001829f29f09,
    0x3e0c0005019c880027280007c18000f14000142bc04f140001811e040003023c08001f060001c6fc240003837c380014047810001211f04000084f844000b815c14e440004847c10001f280003c48e5e728000c0632400003837c38001728f8a,
    0x7c18001f0e0001823e04000f830001630b14000680be1cf060001823e040003047c08001f060001c5be280007857c0be0c000f820003e08000e957c50000b10f877c10001f0400078480014025823c48002e3198c000160cb0ef82000184da15f09,
    0x0f830003e1c0003047c08001f060007ca80019068819ca8000608f810000c11f020007c18001f2a0002c0ce6272a0007c10001f04000186be280005887c3be08000f820003c240009860811e24001f18000360cb0ef82000342942bf09,
    0x160df020002c1be04000f850003e1400078a0001e14f140007c380014047810003e1c00018df8480014053957c380014047810003e1c000109f088000f12b837c38001f0a000245fc240005023c4be14001f114c60001310f877c28003c24f8a,
    0x0f140007c38000608f810003e1c000f8a0000610f0e78a0000a0df020001823e04000a047c18001f140003821e2cf140007c10001f04000f848000206f877c10001f04000f848000b0a5823c48002e2398c000261c606f820003c2b31ef09,
    0x4e540002837c08000608f810001e1c000f950001c04506f870000a0df020001823e04000a047c18001f2a0003c5983a72a0007c10001f04000f848001d02d023c48001f04000f848000f0a9823c48001e1d98c000040df04f870003c55015f09,
    0x0f870000a0df020003c48001f0e000f848000f06e873c48000f140004423e04000f870003e28000f014c23e1c0008847c08000308f830003e28000d8494c1e280007820007c24000f867c10001d1d98c000321d008f820001a2de15f09,
    0x070ef810000e1df020007c30000f060002ca962c000b867c18000f14000742be040005027c28001f140006c09424f14000742be040002827c28001f14000140ce50000f86000162fe120008c91e25f0c000b06f2300007867c18000f14f94,
    0x3e0c0003047c08000608f810003e0c00199900036073393990000c11f020003c58001f060007c58001202f063c58001f040007c10001e120005009608f120007c10001f16000340be08f160007cc8001a06f067c10003233f09,
    0x3e0c0003047c08000608f810003e0c00090af0900019023101ca3e0c0003047c08000f160007c18001f160005c3320c7160007c10001f040007848000c201823c48001f040007c58000d02f823c58000618f920001a35f0cf830002429317f09,
    0x7c1800030399c0003e20000f830003e2c0005017c19e2c00139400018067260007c18001f16000680be0cf160003c50001204f860003e280013912c69e280007850003e28000e087c28000b19c9b0002408f06f850001824f16f8a,
    0x4e500002837c08000608f810003811f060007ca00027325819ca0000f160001823e04000e047c18001f160007019e3cf160007c10001f04000f848000d02f823c58001f04000f848000b0a5823c4800162278c0002211706f820000651517f09,
    0x1c0df02000141be04000f870003e1c000c8a9c70000e18f857c38000f160001823e04000e047c18001f160007c19e18f160007c10001f04000f848000d02f823c58001f04000f848000702f873c48003e1c78c000300df0ef82000604df17f09,
    0x0a0df020003c58000f12000583be0c001f090002e04f167890003e180008847c08001f0c0001863e28000d017c23e180008847c08001f0c0007c58000506d863c58000f04000f8480010087897c10001e1dc8d0001a0d10cf820003629517f09,
    0x3e14000d037c08001f0e0007c2800121478c000240570ef85000340df02000681be04000f850001a2df140005808e31f0a0007c10001f04000f848000e16f823c48001f04000f848000702f873c4800071b70c000040dd0af820003654f19f09,
    0x1f0e000681be040007890003e1c001f090000e05f0e7890004e4c0008847c08001f0e000f8980015083159c98001108f810002c0df08000f89800170230b9c98000f04000f8480004026897c10000219e17000061c606f820003e55117f09] = some [] := by
  decide +kernel

-- p = 59, a1 in [7, 8]: 4324 prefixes, 40 bad tuples
theorem c59_5 : mainCheck 59 7 2
    [0x1f020007c08001f0c0007c30000512f920003a1070cf810003e04000d027c18000f0e000e47000060af817c380027220006813e0c000f910000808b1e7819c88001f0c0007c88000b04f869c88003e1c0004831c0df0e0001c49648729c8e,
    0x7c08001f020007c30001f0c0004c4be68000f8788b3e18000f810000a09f080007c3800121bc8e0002005b0ef880001e400002827c20003e20000700be20000f860007c400001826c31e40001c9b0000609f0ef860002626329f10,
    0x0f810003e04000f830003e0c001f100002410f02f880003e0400199a0001e1c000f9a0002669f0e0007c28001f0a0000c5f238000f817c40001f06000f880000404f857c18001117c930000608306f870003e25f35c8e,
    0x3e04000f810003e14000f8500018467180001c43e1df020007c080013047890001e3c001e0f0003e045133960006668000f870003e68000f812c3e668000f850003e680004026c2e668000f8f0001414b0e78f0000a2b12de0f,
    0x7c300033340009c90001f0c0007c9000190af869c90000304f810004e44000f860003e44000b817c34e440005827c08000f0e0007cd0001334f870002c09f060007c880019063929c8800321488b000180950cf870000c51f35e18,
    0x1f0c0007c38000304f810003e18000489f0c0001d0e6837c30000904f810001209f020007c30000b1338c0003e07336f86000160df020007c3800101a78a0000e4cf06f870001409f060003c880023246019c8800191798a0002211f0ef860000a50714f91,
    0x1f0c0007c380027220007c30001f220007439a0df0c000ccd0000a04f810003e18000f9a0002415f0d99a0000c08f020007c38001f340004843e0df0e0009cc0001f22000280ce62722000e4c0001d0d3980004a30723e18,
    0x3e180004827c080027220007c30001f220001c5be1a7220007c38000904f810003e18000f9a0001a0570ef860003e14000f850003e68000a821c3be14000f850004e300005895c29e30001e0c000240df0cf85000422dd2338c,
    0x7c38001f0c0002c13e04000f860000627c1e000301be1df0c0007c40001f100007c38000f340003046668000f880003e1800030a7c4800070278d7c40000504f840001e48000984440ce48000f0dcc50001404f877c30003c2ef92,
    0x9c90002722000641be040003027c30001f220003c3464a7220002413e04000c837c08000604f860003e48000e868cece48000e887c08000f180009c600005053913c60000f0a0000c53e24000604680be14000f8c0000e08918f850002e2731b38c,
    0x3e200004827c08001f100001813e180007910002418d033910001209f020007c40000604f860004235f120006c1ce65f100007c28001f0a0009c60001b0cb853c60001f0a0002c51624000f08400be14000f8c0002611f06f850002825f2338c,
    0x01827c080027220002c1be040005027c18001f220007c1aa127220002413e04000f870003e1c000f9a0002408c2199a0003e14000f850004e30000d865c29e30000f850003e68000e014c2e668000f8c0002c11f0a78c0001225f2338c,
    0x0f880004e44000f880001218f140007c88001b02f889c90000904f810003e20000a073c30001f24000584241b3340001813e0400078c0004e300002829c89e300007850003e68000d015043e14000f8c0000e1c918f850003a4982338c,
    0x2722000341be04000f850003e1400138c000361970a78c0001409f020005011e040005037c10001f220002833e0a722000ccd0000a06f820003e680006904c0e668000f850003e680008814c2e668000f8c000380df0a78c0003e2471538c,
    0x0b0cf810000604f12000040ce64000785000062df120000c33605f0a0007c40001f100006012e18001f100003621b027900003e10000f840007c40000b815421e40000f840004e31f120003413c21f080007cd8000f14f850003864613f10,
    0x03087c08001508b810002a117020003c2800382078a0001e41f0a0007c300027320007c30003e320005c08a1a7320003c48001f0c0007c480014066863c48000f04f840003e24000f84281ce6400060acc98003336f85000062be32b89,
    0x2c33e04000a845c08001508b810000609f0c0000c5be24000988440e66cf140002413e040004827c08001e04b860001a4cf140007c36670f14000641be04000c037c20002716f8900008056091958c90001206f840001c2791c0006c13c13334000285f238000f850003e25f25995,
    0x0b0cf810001e400001827c08000f140003c500027325903c50000904f810001209f020003c280022163930000c19e02f850003e1c000f870007c400007027c39e40000f870003e680001817c3e668001f0a000260c904f850004e31e3478a,
    0x2c33e04000f880003e2000078a0001e28000e814013620f140002413e040004827c08001e04b86000442c7260006814e65d0c7900003e200004847c30001f340007c0be233340006023e1c000f9a0003604f1199a0007c28000f850003e25d3478a,
    0x2c0df02000341be04000c837c08000f0a0002c4fc64000907780be14000f860001409f020007c30003e200002813e18f200003c40001f0c000f880000d0ef017c40000306f820003a48718000340c049f100007850001c0a78a0004a2f03278a,
    0x17103810003e205020007c20001f080007c9000170d3997c20000904f81000320df020003c28000e13c8e0001625f0a0007c38001f0e0007cd0001102f07ccd0001f080007c90000906f849c90001315e0e0001a0d90ef850001c25e34f92,
    0x1508b81000320df02000641be04000785000162b91c0003819621f0a0002813e040007890002810f040007c48000f1a7903c48003334000241be08000f9a0002e21f0399a000120df040007c48000e0399a3448000b16c8d000081e526f850001229f34f89,
    0x3e140013990003e1c000f850007c64000c817c3be140003067c080033340007c28001f340006c2ac073340007c10001f040007c48000d06f823c48001f040007c48000f10f82ccd0000315f180001c0d60ef820002637c32f89,
    0x0f840003e200005827c08001f08000f880000802f843c80001f10000282be04000f840002626718000140ae21f080002c1be040002827c28003e200003c69e20f200003c38000f34000303e66800090ccc50000f1cf870002475e20f9a,
    0x0f840001e200013920003e10000f920003e11f100001c33e04000f870003e100009899c60000f04f877c20001f0a0007c280027380006012c15f100007c28001f24000280b6173340007ce0000d08e05cce0001f24f9a,
    0x2c13e04000f880003e0c000f830007c40000a816c43e0c000f844408000f04f810001e1c00079a000181f3340007c28001f0a000a47462c000d017843e14000f830007c400004017c2be0c001f0be450000326f87000505ce20f9a,
    0x0f870003e1c0008857c0800030478b00070373160009891e39f0e0007c38000304f810001626726000244f23000199a701a421f0e0009cb0000304f850007c580003833c73e1c0001827c28003e2c0000c2be0672c000104f22c000f860005c77e2d98b,
    0x1f0c0003c70001906f810003e18001f0e000340410a3063c70000a04f810004e5c000f860003e5c0008857c13e180003023c08000706f820007c38000f870000e0df040007cb80019043929cb8002413c91000160a324f860001e25f2fd0e,
    0x1f0e0007c38000304f810000609f0a0007479e24000f853c7be1c000f870000609f020002421e2c001f0e0000a05f0e78e0003e0c000f830007c38000e017c19e38000f830000e273160001c13615f06000445722c000f860000c27c2bf0e,
    0x1e1c0001827c08001310f810000608f1a000244f8340005047c0be1c00078e0002c21f020009ca0003e1c0003481a05f0e0003443e040007860007c380004013c7be18000783000343cf120007420e15f060007ca0001c0cf83000622fe1dc94,
    0x1f0e0007c38001f060007c18001117c940003a1672ef830003e1c000f880003a15f04000244f2300004017c43e1c000f88000140a7280007870000f0e78e0003e0c00060fe460001e02f830000627c180007c30003c39f0e,
    0x442be04000f870003e1c0003825c28001f2e000240be1e72e0000c13e040013960001e18001f16000040632cf860003e0c000f830003e5c001219ccebe0c000f830007c58000e022c3be0c000989e450001f06f860001c25f2ef16,
    0x641be040007847c08000b06f810000a11f060001874e280007887c19e380005027c080006047810000e0df040003cb80005153970002808f020000c23e0800170e3c48001f0cf013c70000306d820006c38f120007c38000915c900001011f06a823c80003c1af97,
    0x2c2be040005857c08000f100002414e50000489e4a0002722f880003e1c000f870002c0df0a0007c7800272d99d0003e1c0004837c28001f1e0007813c15f0e0003c2000062c7890003821f0800054a782400078c7c20003e2df1d,
    0x3e10000c837c08000b065810003e100005893cc0001f025833c2000170eb810002619f020007c20000313e0d0001e0431cf840003e14000f850000e5cf12000380e675f0a0007c2800192f38a000122df0ef850001225f1a0007812415f080000c59e25f2e798,
    0x0c837c08000308f810001c0df020001c22e0c0003973c48001f100000c23e040007037c08000b0cf83000163cf120003c23e1cf1e0002c09e280005097c20000913e0d000320b33b3960001e1400018b9c50002724f85000062671400098cb60df0a000384ae3f235e0d,
    0x0788000140df02000681be040002897c28000513e0d0002e0c61af880003e100013970003e10000f970003e11f100007c10001f040007c78000606f823c78001f040007c780011033973c7800221338d0002c13238f820001624f2ef8f,
    0x7c38001f0e0007c30001f0c0002c4f25000030d480b61df0c0007c38001f100001423e140003093c80001d109817c38001f100006412e1400038acc5800160a7887c38001f0c000304e62c000c017443e180012099c58001f06000e064c29b2f98b,
    0x3e180002813c7800090ef810001e0c000609cc58000f02f83000161cb020005c39e04000f860006438f120005c11e05f0c0007c28001f0a0001479e24000f857c40001f0a000e06e62c000f857c40001213e0b0003a14204f830003c3f32598b,
    0x3e14000d037c08000f0e0007c28001a1dc8c0001e1180af870001e3c000d037c08001f0a0007c78001c071963c78001f040007c10001f1e0003c11c24f1e0007c10001e1d98b000100cf04f870000a2b912000081ba15f040009456231d1e789] = some [] := by
  decide +kernel

-- p = 59, a1 in [9, 9]: 1771 prefixes, 31 bad tuples
theorem c59_6 : mainCheck 59 9 1
    [0x07827c38000f04f870003e14000f85000222f3140003c7ca51f0a000383be0c0005817c3800020678b00008279160007c30002726000480be0c001f130001e3333b3930003e14001f130003021f0b39300026279140002852211102f85000462672df13,
    0x090599b0003e1c000f870001e2c001c8b000121df0878b0000a067260000c13e140001827c280036273890003e18000f870000c05f060001c4f830000704c8d3e1c0013960004e580001827c3ce58001f0b0003e04b0878b000022672dc8b,
    0x1e09f0e000140ce4c0001827c28000304f85000402b9160003c74e4cf160004813e1c0001827c28000304f8500018379160009cbce6272a0007c18001f06000f060000f10e833c60001f060001cb462400070f7c3be0c000f8c0001611d0678c000642a713e0c,
    0x0f04f870000a067260002c0be1c0001033c58000413c8b0003e180007817c38001f0a0007c28001f360003428c2b3360004c0be0c00078c0007830000d819c89e30000f850004e580001817c2e66c000f8c000060970b3960006228d37396,
    0x1608f870000a06726000442be0c0008857c1800122798a0003e18000901ccd0001c0af820001e2c001c8b0001a14b1a78b0001805f06000300be0c00040c9c48001010e829cc1e240013960004e58000f821c1ce58001f0b0003815b0678b000022672dc8b,
    0x221df0a000383be0c0008857c1800110af8300008279160007c3000060ef820001a11f040003423e08000e0de458001e093959c88002726000300be0c001f130003e0c52f3930001805f06000f89800140ef839c980016179890003e0e72b391000462672df13,
    0x0f04f870002409f0e0000c13e140001827c28002313e120004a5a7313950000e1170e0003823e1c00078b000722c00058a7c39e2c000f830003e0c00078e9c4800262238e7c18001f060006c74e240003873c71e0c001f0b0001620b0678b0002a51c19c8b,
    0x0b047c3800110ef83000261df06000140ce4400190ac488001f0c000480e668000e057c10001c0af820004c367120000853c15b0599a0000c05f06000180be0c000b0d9c48000f0799a9ca0000602f830000e2672c0004ce361cf1a0007858000d02d043c58002221c8b,
    0x3e18000f860003e10000f840007034712000780aa1df0c0007c30001104f870004e44001c910001805f0d3910004e5000078c0007830000b814c3666c000f840003e50000d046c44e50000f8c0001c05d1078c0006640b29e0c,
    0x1f0c0007c30000602f830000c05f06000c85222c0008887c23e18000f860000c10f040009c90003c24000180981160d3920001805f06000300be0c000d8e8c48001f073987c30000502f820003e6e7120007c38001f240009cace5e724000e86c225437e12,
    0x3e18000f860002605f060009c880039220007408e29f0c0007c30000f0e000300be0c000d8e8c48000f04c837c380033360000c23e08000f9b0000e4d30d99b0001e05f040007cd800050999b3c38003e2200084c3e0e722000b061c6a013c91,
    0x1f0c0007c30000f0e000300be0c00078e8c500005067067c38001f0c000300be0c0013980007260000e869cc0001f040007c100011163890000c25f0cd820003e0800088e9c48001402d827c38001f30000641ce45f04000885146a313c98,
    0x3e1c0002819c98001f0e0004c0ce5c000394cc50001d1191a7c380011033920003e1c0008019c90001e1a98a0002a06724e870001a04f120003c60003c180007c30000f060004c54e24000a014c3be0c000f8c0001404f18f83000786a113e0c,
    0x3e1c0007860003e0c000f83000442bc180007c1be18000a857c10001f0e0009cb800332e00098a3a1e72e0009c9800120278c0007c4c0003823c0be18000f830007c4c0009017c3be0c001f17000100a722f830007833823997,
    0x02819c98000916f870003e0c000f8300070487120009c98e5df06000583be08000c815c38001d02f820000e3b314000581666a22678e0003a1df04000140ce48000f8e4c50001f1060f042be1c000f83000223a7120003839c39f060003c60000f0678c0006428e1de0c,
    0x0e0ef830000a35f0e0009c98000c02f830007c4c0013166c1ce4c0005087c38001902b870001e30001e0c0003e18000f820003e0800188a4cb8000f1650e9cbbe08000f820007c4c000f822c1ce4c000f8c0003c0843078c0001654e27e0c,
    0x3e18000f860003e14000f8500078300009037c33e14000f86000666c0005037c10001f360003c5261b3360003c38000a06f820002e3a7120006819a41f0e0007c28001f36000ccdbe1c000f8c0001624b0a78c0004825f37e0c,
    0x1c0be100007860000a11f060009ca8000f2a0007c1be18000f850003e20000f850007c340009815c41e34000f015c18001f0a000e05e628000302782be18000f880007c340005875c41e34001f150000804f10f850007c35020795,
    0x3e20000902cce8001902f860001e10000b9b9c48001710f840001e340013940003e20001f0d000180df1078d0001e1c0004817c18003e1a0002c6be1c0003813c80001f280003c73e1c000489f080000f10f840000a26e35d0d,
    0x02837c30001f0e0007c38000f080007ca06240004893c3be1000078d0001604b0c0003c40003e1a0003c83e20000f870000a05f0a000f868000402f873c68000502f850007c68000c827c3e6680002893c90001c10f84000222ba35f0d,
    0x1f08000241be1c0005812c30001f0800078de6280007847c4000150c782000180df040007c200039173890000e50712f8400066680002817c10001e1a00040d1e340002817c10003e340005c1ce53334000845be240013987c40003a35f0d,
    0x04827c18000f1a000780ae0c0007880007c340007907c40000c04f86000666c0009017c18001f360007c3ae0f336000280be180005813c20003e1a0000c26668f1a0003c28001f360003c53e140001899c50001f10f850002643e1b98a,
    0x120df0e0003c1be1c00199a000240df0a000786800022878d0003e10000f860003e10000910cc50000f08f880003e08000f82000122e712000441be11f040007c10003e34000141be0b3340004c4ce28000f827c40003a35f0d,
    0x0f840000c05f06000180be0c000f84000183b3140002052421f0cf84000666c0002867c10001f080007cd8001c0a7907c20000c02f830000a05f040007cd8001d04f86ccd8000502f820001e3a7120007c38002513c920001e30f20f840002e39f37c98,
    0x1205f08000ccd0000c0278a0002408f14000f8d0001f0e0007c30001f0c0002c0be10000d8e9c48001110f847c30001f0c0002c0be10001f1a0001a05f0d99a0001e0c000a0ccc5000272ef830002627914000287ba11f0600034a0a24b2bf1a,
    0x0902f840003e18000f830003e0c000b8ecc50001d0999a7c180006087820001607336000140be08000b9b6458001f0e0007c30000502f82000122e7120003446669f0c0007c1800111d3890000421f0cf83000222b3120003424c65f06000b89e028b39389,
    0x0902f840003e18000f830003e0c00090d3ca800071658f7c180006087820001607336000140be08000b9b6458001f0e0007c30002724000f090000e04b869c90001f060008454e240001815c33e0c001f120002c11d073920005c36713e12,
    0x180be0c0005857c20001302f830000605f08000645e628000f857419e380003043c10000c02f830000a05f040003c74e24000f87000666c0002817c10001f360001434e4b3360003c0be08000f9b0003818b1599b0006025922000100ae08b1878a0005c69e37c91,
    0x180be0c00199a0001e380001817c20001f1c0007c18668f1c0001821e080006017c18000502f820003e6e7120005c33c0f3360005c2ba080002817c10003e340003464e4b3340003c0be08000f8e0003c0672678e000184b914000340ba09f0b3950004a77e34f8e,
    0x0602f830000c06724000300be0c0005017c18001f373890003e1c000f840003e18000f840003e38000c887c33e10000f820003e08001089cc8000110ab847c10001f040007c70000710f867c10002113c8a0001e21e08f82000702df1d98a,
    0x3c3800090478f0001204f1a0002c0be10001f1a0001e35f0e0004409e2c0013940001605f080007ca0000f1af870001e18000c043c78001819c8b0003609f0c0003c18001f280007033e0c000f0bcc48000f12f830004e59f29c8b] = some [] := by
  decide +kernel

-- p = 59, a1 in [10, 11]: 2870 prefixes, 54 bad tuples
theorem c59_7 : mainCheck 59 10 2
    [0x1f0c0007c30000702f840000604f08000b85e624000395ccdbe18000f86000120733a0003c500039140002c63818f140009c90001302f840003e48000786c8dce480009817c20001f240003039a0613b3920007c28000f850000c51725c8a,
    0x7c30001f0c0001c0be100001813c20001313c8a0004677336d860003e180002817c38000703393000302f9140009ca4a55f0c000180be1c000c037c20001e19989000161272af86000240df080007c66624000503780ae1e72e0008c6f238000f850003e30f27c8a,
    0x1f0c0007c3000333a000640be20001f1d0004e62722f860003e180002817c38000f0a000605f2280007023433e140001827c3800272a000cca8000b08b077c30001206f840007c7400139398ce674001f150003c09c0ef850004239e31995,
    0x1f0a0007c30001202f830003e14001c8a0002611f0cf850003e18000a813c78001f0a000f858001f02f053c58000c02f830001805f06000f858001a04e817c30000d02f870001e600005019c8ce60001f0a0002205f0a78a000402632af98,
    0x0f850001e18000d047c18001f0a0004c6722800078c7c300011033960004e60000f850003e6000058a9cb3e140003017c18000602f830003c2c0009863c5800050478f0003e60000f0294a4e6000028df85000060678a7c28003c2df0b,
    0x3e18000f860000a05f0e0003c28000519c8a000180cd0cf850003e180013980002404f14000f858001511398000140df04000281be08001f0b0003a0570c78b000120df040007cc0000e02f829cc0003615c890001c1da04f850000e3331ff0b,
    0x3e18000f860004e44000c037c20003e22000200be1a7220007c30000304f870004e54001995000161160ef860001e300007850003e30000f867c28001602f870003e30000f029c89e30001f150001c0d208f850004625f19995,
    0x0611f0a000140ce44000f830003e0c000f11e450001f0c000702be08000b013c4800272c000f0b0001f0a58a9cb00013033910001815f040007858000d02d043c58001f06000146e6240000885808e65f060007cb000180af839cb000271df0b,
    0x3c30001f0a0007c18001f06000f88f228000f837c3000110339600026067220002414e5800038cf888000f18f860004e60000f850003e600006881cb3e14000f830003e600009012871609f06000c8872380009017c2be0c001f0b,
    0x07860003e14000f015c18001f0a00054672280001842c2be180008819cb0000602f830000c05f06000785800130c78b0000611f040007c280012199890000e29f04f850001e05f040005866624000f887c19e38000a0af8a8001402f837c28003c39f0b,
    0x3c3000120ef850000c05f06000180be0c000f0b0002618f160001c2ae100013910000c05f06000f888001608c817c30001f040007c1000211398f000221c5093987c10001f04000f88800010281a9ccce44000489f07800070af837c10003c2df0b,
    0x240be100009017c18000602f830001205f060001067228000c81543be20f060000c0be140003043c10001408782000422731e0007c23e2333a000300be0c0002817c2800111fc8a0001815f0678f0000a05f04000988fc2c000f830809630f160005c7be28000f857c1e670000f98,
    0x1205f080007c28000f180007c28001f18000540be14f180005409e3c0006037c10001806f820001e60000e849cc0000a06f820003e1400018df858000d0cf027c28000502f820003e30000e067c11e30000f8ff048001c0e78f7c28001f18f98,
    0x7039e18000f850003e0c000f830000e4f9140007c2a219f060005409e3c0005029c88000d02f87000223f9140008cb3e1dd0c78f0001e2c000f850007c2c0003817c29e2c000f830007c2c00070e300b20cf160007853824000e827c2960c000f98,
    0x09017c18001208f860003e1c000f870001a4b914000382be0df0e0000c0be140006017c18000502f850001e60000e869cc0001f040007c100006179890003e14712f820003e08001c0bcc48001c02f876c10000c14609000380cf0e5820005047212f98,
    0x6823e0c0004847c30001e02b830001e14000793000424df0a0005409e3c00078b000160cb04000f8580005113980000611f040002423e08001c0acc78000608f82c4d1e3c0001817c18003e160005c41408f16000f898002126f850001235d30793,
    0x1f0a0003c1be18000f870003e1400030e7c60001406f877c28002730000240be18000f850003e600009815c2ce60000f820003e08000f980001e11f053980003e0800140bcc48001f0e7895c10000b33e090001c0d60ef820006229f31989,
    0x9cb8000102f850003605f0e0003c13e10001f170000e14f1b3970004e48000a017c38000f04f840003e48000a819cb8e480007860001e240019890001631f0c0003c18001f180007033e0c001f090002009b08f83000122be2f989,
    0x01817c28001f0c0007c18001f060006056624000e815c31e0c000f840002205f0e0007c20001e2e0009c94e5c000f860003e1000090bcc48001602f067c20001f06000a88f2280004029c8be0c001c09ccc8001402f843c18003013f17,
    0x0a0df0c000141be1800078c0001e14000f8c000340c918f850004e480005037c100033360007c90000b04789ccd8001f0e0007c38001f24000100be1e72e0007c38001f18000380be1cf18000f8d8001336f850003c5db19989,
    0x1f080009c880005033980003e10001f110004e59f10f840000c09f0c000140ce60000f84000662732a0007c3321df080007c28001f0a000f888001404f059c88001f0a0003c6000120ae013c60000c13e140002a0df10f850004229a22f8c,
    0x2405f060009c88001302f830001605f06000f888000d0868a9c88000604f860003e1c000f870004c2c71a000300ae19f0e0007c28001f0a0007c60001404f059c88001f0a0007c60001f0a9873c6000111b38a0003005f0ef850003445719c8a,
    0x1f100009c88001e02b830003e20001f110002209f113910000c09f0c000780ae0c000f880004624f260006409e2df100003c60001602f870003e30000f029c89e300007850003e300000813c63e14000489cc98001d10f850001a37c22f8c,
    0x4e440002837c30001f0a0007c28001f180002c1bc167220001821e080005037c10000502f820007c44000e863c4ce44000f870003e1c00108ecc480003113977c38001f0a0007c60000e02f873c60000314f890002e09f0ef850000a33e23989,
    0x4e440009837c38001f0a0007c28003e220002c1bc167220007c20001f0c0007c20003e22000500be09f0c0007c30001f08000cc4e654000a017c13e18000f850001e300007863c60000a1338a0001005f10f850002226222f8c,
    0x0902f840003e18000f830003e0c000f8c0002605e0ef830000c10f040002814e440002817c10000f300000442a0a7300007c30000502f820003e300007821823e18000f83000222b3120006412e19f060007ce0000d12e83cce0003616f98,
    0x03017c1800140af860001805f06000280be0c0007980003a1a7300007c200027220007c20003e220001c0be127220007c10001f040007c666240008855c23e08000f820007c440000837c14e4400098af078003238a847c10001f18f98,
    0x9cc00006033970002404f1e0002409e3c000f980001e14f173980003e18000f860003e20000f8c0000621b0d3980003e180007840003e30000b887c20000f04000305e624000391302be08000189f078001c08f820002425730f8c,
    0x0602f830001615f080004c0be0c00199a0004e68000f84682e6680013920004e5c0002817c10001f240005408e5e7240005c2ba080002817c10001f240006434e5a7240003c0be08001f170000a1970b3970003e68000f870007c76016f92,
    0x7c38001f0c0007c30000f060005cc66240007077c18002722000280be14000f8700072280004829c89e28000f860000a05f0a0007c60001d0c1819c88000502f850003e300003819cb3e18001f0a0003008314f830007445119c8a,
    0x3e180004817c28001f0c0003c18003e220003c53405f06000740be08000f860002c05f0e000f888001f04e069c88000b08f820001e05f040003cc00011083829cc0000f02f820003c2c000d824029e2c000d8ee4480013025857c18001f31f0b,
    0x0f830001804f140007c30001f06000905f2280007861c8be0c000f870003e18000f830003c5d3120001833e1df060007c28001f0a000d05f22800058d7c3be14000f850001e300007863c60001c1319c000220570ef850000837914f8c,
    0x1302f830002605f060007c28001f0a0007c60001608f853c6000272e0000c23e080007817c10003e2e0007c14e5272e0000c23e080007870007c5c0011977c38001f0a0007c60000b125853c6000181af8a0002608d0af870004225e2ef8c,
    0x4c0be0c0013970000a05f0c0003c38003e2e0008cbbe1c0006017c18000302f85000666800139a0003c19f0799a0003e08000f820007c5c000e839c94e5c000f82000502f3120009cc162df04000f8d0001334f870006c5f11339a,
    0x0c21f0c0001443e1800078c0001e14000f8c0000838b18f850004e480005037c10001802b880003e480009013831c0a7240007c38001f0e0007c90001f04c879cb8001f0e0007c60000e02f873c60002e15989000240530ef850007c5cf25c8a,
    0x3e140002817c30001f0e0007c28001f18000380be1cf18000240be180004817c30001f0a0007c60001c06f853c60001f040007c100009159890001628f1ef820003e0800140bcc48001f0e7895c10000515c890001804d0af820001a37e16f8c,
    0x01827c30000304f860003e10000f84000502b9120000833a0821af840003c0970c0001813e180005833c38000a17c8e0003e140013950000e06726000f8a80016033999ca8001f08000f8a8001f1099b7c2000111be090001c3db10f84000603be2bc89,
    0x0304f860001e280009017c18001502f830007c280007899cc1e28000f025c3000060cf840000621f080004c5e64c000f850003e1c000f870007c28000f86343ce54000f8700072380002827c39e38001e0e000161db0678e000042fe2bc8e,
    0x01813c20001f0c0007c30000f04f84000542b9120003c1ce65f0c0001c0ce4c0005887c20000310f84000182b3260007c28001f0c000480be0c00090bf8500015073957c30000f1c000e47000070cf833c70003c1c0007c1c644f1c0006851024639c8e,
    0x01827c30001204f860002605f080004c0be10000c898c68001806f827c42e18000f025c30003336000481be10000f9b0003e1a33b99b0000a21f0c000480be20000f0a0002a18b1878a0001604f080007cd8000e10684ccd8000c1fe090001a31102e843c68001f37f0a,
    0x0c13e1800078a000666c0009037c20003e14000306e66cf140007812e18000c037c20001206f84000142f91c0007443e1a726000180be1c0003017c38003e140000c34e58f14000780ae1c000f9b0001618f0999b0007027318000500be1cf1e78c0000e2df37f0a,
    0x0f06f860000a0df0c000141be180005833c38000a17c8e0003e140008837c10001f080007c20001c15e0f0001c19704f840004e54001393000664c0003831cace4c000f840007c54000b827424e54001f130002e1091d393000502672f993,
    0x01827c30000f140007c40001f10000f850002730f880003c0970c0009ca8001206f840007c540008825c24e5400030c3c30000602f870007c28000f850003e20001f150001e31f08f88000023391a0003c3ba11f10000285f02742bf0a,
    0x140ce54000785000240cf1a0000c39e34001089e4c8000f1ef850003e18000f840003e10000f15e44800150d3957c20001f0c0000c1be08000f0a0003814f140007c2000182b38d0003e09f1000014cf824000f827c4000272ff0a,
    0x0f06f860001e14001395000240df08000f8a8001b0c5047c28000e0cf820002810f040009cc8003932000480e66c2053990003e1c000f870000e33e140007033609f0a0007c38003e2a0005c12e1272a0007cc800130799d7c38002e2bc99,
    0x0f850003e14000f870003e1c000f0a0001e14f140007c28001f0c0009cc0003e2a0009c896167300007c3000091078f0000633c1e0007821e41f0a0003c18003e2a000341021df06000f8c000070ef830002457913f0a,
    0x02819ca8001f0c0007c18001f0600060b7224000d815c33e0c0007850003205f0e000640be1c000f0a0003814f140007c30000d05399000502732600048d3c19f0a0007c18000f380006c0be19f06000e4e0000102783cce0003c29f0a,
    0x340be1c000f860003e0c000f830007c540003845c33e0c0007850003205f0e000640be1c000f0a0003814f140007c30000b045880002227c1e000204be19f0a0007c18003e2a0004c0bc0e72a000f8c000010ef839cc0003c1ff0a,
    0x0f850003e140004813c80000c0e78f0007c2800040f7c29e28000f850003405f0e0009ca0003e14000040be167280003c3000030478f000162fc1e0003c63e180007830005039f160007033e0c000f940001620328f830006c2b027e14,
    0x0e06726000440ce50000f830003e0c001c990001e0df0c0003c28000602f880001608b10000f850000b14f850000a09f10000700be20001f0a0000e29f0a0007c18000f380009c93e18000f990000e08d0799c000182fe1479c,
    0x050339500022067280007c18001f060002c5f83c0007837c30000f0a000180be200005822c40003e140002c53e140002827c40001c02f880007c2800038a7c28001f060007083e2c0013927c3000171f98c0002620f1ef830001e47c1ff0a,
    0x1f0a0007c280017027860000c05f0e0007cd800120cf05ccd8001f0a000301be080008819cb8001f360005c0ce5df0a000301be080005017c38001517c890003e0df04f850002e21d0e0001853e580004817c3161cf20000984ce3c000f840006829f16f9b,
    0x090278a0003e18000f830003e0c00050a6448001202b867c18001f0a0007c28001f0e0003854e340000943c6be14000f850001604b0800078a80010103849ca8001f06000385fc280003813c2be0c000689f060000c18f877c18003035f15,
    0x2c2be100005857c20000f140003c38003e14000280ac11f0e0007c30001f0c0002c0be10000f960003021f0d3960003e180005817c20001f2c0004413e1a72c0003c18003e140003853e0c000e9acc4800170e783000182cf39f0a] = some [] := by
  decide +kernel

-- p = 59, a1 in [12, 29]: 5985 prefixes, 59 bad tuples
theorem c59_8 : mainCheck 59 12 18
    [0x1f0a0007c28001f100007c40001215e090000c0c404f887c28001f0a000cce8001902f870007c7400078e9493e140009817c38000602f870000c29f1e0002c11e3df0a0007c40003e3a0009cb362333a000085fc24000f840003a29f1ff1d,
    0x1f0a0007c28001f100003c20000c2998c000340c70af840003e140005077c10000f12000f04800032ae853c48002730000240e66c001f180001e0cf0b3980003e20001f18000280870278f7c40003e120001071625f080000853860323e09,
    0x1f0a0007c28000b02f880001e1000050ff048001210d857c20001f0a0009cc0000902f830007c60000489cce3e14000f870003e1c000a8af04800170cd877c28001f0e000f8c000072878a6c38001612f8e0002e1c404f84000666d329f18,
    0x1f0a0007c28001302f870000c05f0e00050c782400078b9ca3e14000f85000300df04000440ce5c000794cc60000d1b3977c28000f1e000280be1c000f8f0002004a04e053c7800180cf870003e3c000b8184b281cf1e000a04fc48000f840006c77318f8f,
    0x1f080007c28000902f830003e1000018c7c50000a0ef857c20001f0a0001843e08000f84000122fc120005c33e15f08000340be1c0002817c10001415e09000361df06f850000a05f0400078c0000a027839cc0001e1bf090003e19336f840002a3c413f18,
    0x7c28001f0a0009cc0000302f880007c600007833c2ce60000f85000240df100003c20000f2998c0000e04d0af840003e08000f820003e3c000d017c11e3c000f820003e3c0002839ca3e08000c8cf848001f04f840000443e30f8f,
    0x3e14000f850003e1c000f8700032379240007c3a271f0a0007c2800170cf820001e1000048be4900023289817c20000f140003c70001f140002c40e38f140007c38001f14000180be1cf140007c70001f0ef840001855f15e0e,
    0x3e14000f850004e60000b817c38003e300006c3be0df0a0007c20000f140007c20001f14000180be10f140007c10001f040000c5f824000e855c21e08000f820003e280009029cc1e28000f8e000140df0478e000062fe30f8a,
    0x4c0be100005067c20001202f83000666c00199b0002808b12f83ccd8000a0cf840004e4c0009017c18003e260005c23a22726000180be1c000f015c3800381398c0002805f0e78f3c6000110ef830007c4c000e867c1ce4c001f1b0003e1e62599b0007036e2799b,
    0x7c20001f0a0007c28001f08000f8e8001206f04cce8002732000601be08000f840003e64000f844844e64000f850000a05f040007cc8001f02e059cc8000f0e0005057c4c00199a7c38002c18f890002409308f870006233e3af99,
    0x0f850004e64000f850003e1c000f99000060df0ef850000c04f1a0007c28001402f84000162d91a0005c09e35f0a0007c10001f04000f048000406f829cc8001f040000c57c60000703583be08000f890000805e0ef82000162be3af99,
    0x0902f830003e14000f850003e20000f8a0003e1c606f850002810f04000340be1c0002817c10001e300007424e60000f850003e2000068be468001504f887c28000f02f820003e28000d021c29e28000f9c0003e08d0999c0004825615f18,
    0x240be0c0002817c40001f0e0007c38002218f8a0001c15f06f870001a15f08000140be140005017c18001e300007424e60000f820003e0800040bf048001f1060f7c10001f040003051824000e033c3960800151b9c480033388847c10003c13f18,
    0x07017c380027300009c98000f06000f8980004023937c18000f14000500be1800199c0003e28000f0178366700007850003e20000f8a0002c10d10f850003e20001f130003e21f0a0007ce0001338f83000184fe30b8a,
    0x1f060007c380027320007c18001f320001483e1cf060009cc0000d033960003e0c001f180003019f073980003e08000f820007c600005852c39608000f820007824000d820cc9e24001c89000301cf067890007c60621e09,
    0x3e0c000f870001605f0a0007c18000a15c920003c14b0ef830000a05f0a0003c78001f060007c78001f073980003e08000f820001664b140002c2961cb040007c10003c120006c2163cf12000e448001b065877c1000071ff18,
    0x3e14000f870003e14000f870003e280004017c3be140013980003e14000a047c18001f14000400be14f140007c10001f04000f8c0001c067872c10001f040007c78000e04e053c78001623c89000261c606f82000263ee30d8a,
    0x0f850002404f140007c28000f0e000c863e28000601742be1c0013980003e14000a047c18003e300007019639f0a0007c10001f04000f8c0000b046899cc0001f040002ccf8240001937c2be0800030be44800272af870001c67c31e09,
    0x3e1c0013980001205f0a0007c38003e30000085be15f0e0003c50000102f850003e1c000f8a000120db0e78a0000a05f0a0000c23e0c000f8a000320e73078a0001e0800008bf048000a1ea847c10000b1dc89000161c402f820007237e3058a,
    0x1e09f0e000680be1c000f860001e0c001f18f04800170cf830003e14000f850001205f0e0007c50000802f853c50001f0a0005013e1c000f8a0000a067280007c30001f1e000500ba19f0a000b06f2300007867c18000f14f94,
    0x3e0c0005817c280027320007c18001f320002823e19f060003c78000902f850003e0c000f8f0001c0d40c78f0003e08000f820007824000d842c79e24000f820003e640009015c14e64000f890002e0910c7890000a67631e09,
    0x1f0a0009cc8001f0a0007c38001f32000500ce51f0e0003019e3c000f850000605f060004461e2c000c863c5be14000f820003e08000f9900024057053990003e08001418f048000512f873c100038163890001a05f0ee820007c4db33e0e,
    0x1e140008843c50001f0e0007c3800051598c000320510ef850001e3c000c819cc000110278c0003e3c00038c580be14000f820003e08000f8f000080df0478f0003e08001418f048000e06b077c10002217c890001e34b1cf820003e3cf15e09,
    0x0f850003e140004813c48001f0e000a0c7824000c817c3be14000f850004e64000f870007c4c0008817c2ce4c00078f0000a05f080007c78000c073933c78000f040007c7800110638f7c1000122be090000e1c402f820002e65c26f8f,
    0x7c20001f080007c18001f060007cbf23000030814a0e11f060007c20000502f820000a05f04000786800103478d0000a05f04000140be08000f0900026183087890003e0c00050af0b00024269019cbbe0c00120a3cb000272d1997c18003a1bf09,
    0x7c20001f080007c28001f0e0003477230000c037c2be10000f840000a05f04000140be08001f090000405e0878d0003e140002817c10003e120003013e15f080007c38003c34000141be173340003cd0000b067827c38000e13f0d,
    0x7c20001f08000480be0c0007880007c34000f847c40001f08000ccd8001202f830007c6c0002029c88605f080001c11e280006813c50003e1a0005c21824f1a000780ba0c001f1b0003e14001a0c9c50000f20f880007c2761a78a,
    0x1f080007c200033360007c40003e360002831e35f080007c20001202f830003e2000050df848000302b887c20001e02b870002c05f0e0001057c2400078e1c89e100008877c18003e360007c28002615e0c000082cf18f880003437e36e11,
    0x1e10000b027c28001f0e0007c3800131c78a0002e1c404f840001605f0a0004011e240009017c300007177090003005e0af840003e0c000f830001e7000060d7c33e0c000f830001a2ba12000600be1df060007ce000333b99c0006427c2c79c,
    0x1c43a140004817c18001f0e0007c38001612f8e0001e1970af870003019f0a0005c09e3c0007817c4000261338f0003e100002817c10000502f820001c25f1c0007c19a14f1c0007c38002612f8e0003c08b1ef87000442bc1e0007414e61f0e000184be3ba2438b,
    0x03887428000902f830003e1c000f870003c34f140003c32e15f0e0006033e14000b813c78000f02f880004c2671e0007c2000272e000140be08000f97000260530630d9cb8001f0e0007cb8001e06f879cb8002215e0f0002e22728f870001e2bc34f97,
    0x0602f870003e14000f850003e20001f12000020df0b3920002207336000280be1c000c067c3800261338f0003e10000f850003e20000f97000040df0b3970000a05f04000f8900019043971c90001d19e0f000261b338f880001c29f2ff12,
    0x0602f870003e14000f850001e0df0e000f8d800100cf85ccd80011033970001405f0e0006033e1c001409f890001f080007c28000502f820007c6c0007039cbbe1400078f0004e3c0007050c11e3c001e0f0002e0672c78f0006032e3738f,
    0x120df0a0000c1be140005017c3800140e78f0004c2671e0007c3be173360007c40000306f850003e20001a09e460001b0aa867c40001f040007c10000e12f8e0000e0df10f820003e080013097c70001f0e78f7c10000a19e0f0004a65f10f820003e3a531990,
    0x0f840003e100007823c50000f0e0004869e280005014423e1c000f840000a05f0a000580be1800038bb848001b0cd857c20000502f850002c05f0c000c467c24000281ccd3e100007830005424f140003c6be0c00190be45000170e7830003c24f2e79c,
    0x1f100007c40001f0e0007c38001812c980001e39710f870003e20000a813c78000d0278f000162731e0007c20002722000140be08000f910001441d113950003e1c000f910001a1df05391000442bc1e000382be09f0e000209442b930f91,
    0x0f080007c40000902f830000e04f200006c6f22c0007887c20001f100001c13e140003827c28000f13e0c0002e21f080002c0be0c0002827c28001413e0c0003e14206f880001e1c00079a0004e55f0e000e4d0000f1cf870004c5741879a,
    0x3c20000f100005408e34000e819c90000a12f8d0003821f080003409e30000f870003e1c000789f0600003023877c20001f0a0007c280039380003c63e20000f850001e680008027c2e668001c9a0001809e0b99c0000e4a93879a,
    0x03817c38000d0b3910002a04f1e0000c2be1c000589cc780004033925c3e6740007880001604b0e000340be18000909f08000130a7837c40001f040007c10000d13e0c0003e09f100007c1000211598f0003c14f1ef820000639f18000743ca61f040009c55c6681798f,
    0x3e10000f840003e14000f850007270000e847c40001f080003c68000502f820003e340013987c40000502f820000a05f04000245be240005899cabe10000f850003e34000901782e668001c9a0001808f0b99a0001624f1a79a,
    0x3e10000f840003e0c000f830000225f1a0006813621f060007c2000190478d0001e1c00079a0004e55f0e0007c28001f0a000444e64c0005055843e10000f830003e367140003c42615f060007cd0000326f870001a5b91679a,
    0x7c18000502f840001e20000f830000237938000046b20df100009c88000b027840003e0c000f91000161d336f830001604f080003c500027140006424644f140003c28000f12f8d0003e21f0a000f850001e06f850000625f2338a,
    0x05817c18000d033970002805f080003c3800362b38a0000c04f08f870001e34000a017c200033340007c68001f0a1943c68001f040007c10001f120005c43e08f120007c10001f12000482ba08f12000f8d0001334f870000e2971af89,
    0x7c18000a02f840001e20000f830003825f1a0006c1320df100009c88000b027840003e0c000f91000043d802f867c18000b027840002409f0c0007c88001b0878a9c88000f0a0000c4ce28000f887c28000a1798a0001e29f0a00018ece6df23c8b,
    0x3c40001202f830001604f08000780ba0c0001899c50000f20f880002405f060002c09e100008877c18000512f8d0003e11f10000580be1c0008877c18001017e0c0002405f066849c9800030278c00006267140007c21e34f180008c67828000f85000783393938a,
    0x2405f06000480be0c0008873c68000f0a0003c4be340013196c1be14000f840003e10000c015c18000912f8d0003e20000f840003005706000405f830000481783300df080003c500027140004c13e10f14000f050001f02f850003e3631d38a,
    0x7c40001f10000240ce440007850004c2bc180007443e14000f880000a05f04000ccd80027360007c426073360007c38001f0e000a45ae240003897423e20000f870000629f120009cc9625f0e0007cd8001336f85000745571339b,
    0x3e14000a017c20001f0e0007c28000315e0c0000611f0ef850002805f08000500be10000f85000422bc180006833c11f0a0007c10001f040007c48001e06d887c10001f040007c48000402f077c10000715f0c0001804d0af820000e28f34f89,
    0x0f840003e100006027c40000f0e000e05e62800078e7c38001f08000cce0001602f860003e70000a886c33e10000f015c30001602f8600032327120007c46469f080003c18001f380003c33e0c000989e45000170e7830003e4173998a,
    0x1f080007c20001f060007c18001f193890000405d08f830003e10000f880003e1c00028dcc50001c04b877c20001f10000300ce4800038d7c6000110cb887c20001f060003ce000150a381cce000321388a0003e1e72ce830004c26014f9c,
    0x3e1c0001857c400027300007c38001f3000078466727300003c20000a02f830003e1c00098a9c88000f0cb077c20001f040007c10003c1e0007c13e10000f820003e60000505cce3e08000f8f0000605b0ef820003a6312de0f,
    0x26067300000c2be1c000a819cc0000f1e000f078000f033963c78001f100007c40000f0af860000627c16000241ce59f100007c40000f0af860000639f180007c20000f040006c64e240003835c43e08000f8f0002c1c40af820006628f19e0f,
    0x1e1c0005817c20000b02f840003c05d0c0004c4f22800078e7c38001902b840003205708000280be2000140be45000272af870000a09f080007843e14001d0bcc48001f08f889c98000b0a7900007c2f312000742666a726000a44f240000f830007c2e721c8a,
    0x3c38000b02f840001605f080003c18001d359890002e1cf060000c0be100001817c20000f14000e45000061a58a7c3800272c000140be14001f16000180662599c9cb0000502f850007c58000a81ccd4e58001f0a0001e19f06000805e426629c8a,
    0x02853c50000b02f840001605f080003c18003217c8a000143dd08f830000a05f04000140be080009013c50002225c8a0003e1c0002817c10000b02f86000242f3120003443811d047890001605f0c000485e62400078d9ccce48000b0ae448001b02f830006256721989,
    0x3e0c0001817c200033340007c18001f34000386be0f334000140be080002817c10001f06000e8966240006889893e0c0002817c10000f02f820001848f18000340ba09f0b3950001e05f040007cd0001f05316ccd0003615c890001e40a1cf830000e5df35c8a,
    0x1f0e0007c38001f0c0007c30003c25c8a0001c35f0ef860003e1c0002827c20000c12f850002c4b312000384e669f0e0003c58000702b850007c2c000f847839e2c000f860007c2c000782304aa18f160001453e50000f830003e6921bf0b,
    0x1f0c0001413e1000078b0001e0c001f0b0003004316f830004e480002827c20001f0c000f89000040591a347be18000f850003e14001f12000360980ec089c90001f0a000f858000b14e053c58000c12f980003a14204f83000222be25f0b,
    0x3e140005817c20000f0e0007c2800301478c0001a04d0af870001e3c00199a0003e14000f8f0000c0df0a78f0003e08000f820003e3c0001037c11e3c000f820003e6800099a7c38000515c890001804d0af82000582df35989] = some [] := by
  decide +kernel

theorem sorted59 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 59 / 2 → Q 59 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 29 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_7 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c59_8 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol59 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 59 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 59 ≤ s * x i % (7 * 59) ∧ s * x i % (7 * 59) ≤ 6 * 59 :=
  solve_of_sorted 59 (by norm_num) (by norm_num) sorted59

-- p = 89, a1 in [1, 4]: 54955 prefixes, 19 bad tuples
theorem c89_0 : mainCheck 89 1 4
    [0x1e0c000f840003619f0a0001451e50000291cca0000b2e3947c18001f08000cd5800190f39c0007cac0009ab7c18000b0cf850002c1cf20000186ce4000078f9cfbe100009073ca0003e560001839618b219ab00042373200005039620b2e7940000e37a57390,
    0x3e04000f810001217350000303ce6c00030de4d800021b3a07c18001f020005051e140004897c50003e5138d0000c81c06c0c7c08000f0c0007c4000071de210003e05f0c0007c40003c5138d0003a24a28f86000186f31a0002c4ce6df100008884c3a71bc9b,
    0x3c10001b08f830003611f06000103ce940011909c68000b0a3a37c10001b08f8300066ac0002877c50003e560004d63e08000f8b0003e2c001191f11000074b3a27c58001f16000f958001e10e8bcd58002221e0d0001648720f8b0007883658f2b,
    0x3e100004827c08001f080007c4800261c38d0001e18f04f840003e28000f840003e2400038eccb0001906b867c20000d039a70003e28001e250001a207059aa0001620f2c000148ce340006027c0be10001f250003a24e153a5000249e71bf2a,
    0x7c380033520004c2be04000f870007ca40012a07c0be1c000e847c080033500007c38003e500007009e1f3500003c30001816f890007ca4000f817c30001b18f890007ca0000f817c3000073fe0d0002e2a73ef8700054afe5238d,
    0x3a11f020007423e04000f8c0003e3000028d9c78001d10f847c60001d08f8100066a00009879ce8003e500000c0e6a7350000342be04000c889ce800251bc9d0001234b2a7967c20000f12000f940001350f8900016379240001443e1df120009c74c35853f28,
    0x0f020007c1800030cf84000361df0c0008877254000d827c08001f060006053e140009083cc8001321e190003609f02000282be10000a062cc800221dc950002631b14f830004e880007a20001a11d0d3a20003c500011a23ca000113dc94,
    0x1e040007830001615f080003ca00039280005c1be040003057c580006083a30000a1df16000846f860000f820004e68000f893c30003e340007c4be0c0013a50007c680004049d2ce68001f140004e950507940007047435c94,
    0x0f020007c1800130af840000c31f0a000847724c0003191c9be04000f83000161274a0002c33e2c00098de4a0001f040009cd000050cf850007c68000c077c1ce700013a30007c680003841d18e68001ca30000e1cf273a30002643e35c93,
    0x1e04000f830002819f0e0006833e2400108ecc80000c288057c08001f060007c20000d0c79400044379220003019e51f020007c20001d12f870003e80000d847418e800013a20003e80000b859d34e800019a20003c31f133a20001859f41c94,
    0x1f020007c08000b0cf8500066a80013aa000260d7039aa0003e04000f840001018f28000c87f250000b847c10001f080005043e14000aa0cc78000f02f820001e3400198d0003015f093a2000723400018d3ca8000655c95,
    0x0f810003e04000f860003e18000b1dcc6800043a1827431e04000f810000621f080003cb0003c2c0004413e04f320009ce000130ef890007c70000e84684be08000f860007c700007869d34e70001f160002215f0c796000747131be16,
    0x0f810003e04000f093438000b0af87000124bc2c0003cc180df020007c08001f08000744be1c000fa00002411f033a00003e10000f055c5800192998d0000e29f08f830001615f0e0007d0000170ee049d00000e2bc8d0003a2c7327980007061f41e17,
    0x7c08001f020009d00001d12f870003e8000060c6c0ce80000f810002e21f0c0003cb8003c2e0007831a0cf2e0003c2000060af88000463792a0007c0be10000b057c30001f400003c43e10000f970002a29f127970003a81321e17,
    0x7c08001f02000382be2c000f055c5800112b98d0001e64f06f810003e040006057c40000f2c000f0b0000614e8b7c18000f080006c43e1800110ee4a0001f02f840001e15f1000048766340006071c9be10001f160001a54e1a7960002e80e49e16,
    0x0f810003e040000837c10001f100007cf0000104e819cf0001f02000041be08000f870003e78000082740ce78000c047c10001f0e000e8d66340003027c3be040007850001e880010a27c280039440003c3be14001f1d,
    0x1e10000f830003e0c000a067c38000f3e0006024e7c000f850002e097020007c2800131b98f0003e31f080007c18001f0a000cc6f244000f014c13e0c000f8a000063b31e0003833e29f060002c778440001875453e14001f1b,
    0x1e08000b8b5c18001516b830001211f16000a09723400070f912be080005857c1800030af830001e40001e100001e11f040003cc0001a08f870003e600005033c89e600002847c40001f3000084d9e34f30000f880001b08d8b3c80001f33e10,
    0x0f810003e04000f830000615f0c0007cc0001a0cb837c08001f020007c18000c0af840007c540005047c1be0400048b7c20000f1a000e468001f040005c31e10001f150002211f067950007c3400078d3c7800391bc8f] = some [] := by
  decide +kernel

-- p = 89, a1 in [5, 10]: 57365 prefixes, 14 bad tuples
theorem c89_1 : mainCheck 89 5 6
    [0x07810000611f040000c23e08000f8b0000c43e22000645be040013a50004e88000f8b0007c88000c8b7c08001f0c0007c30001f240007412c18f240007c30001f240007412c18f24000306f85c000f8c000783574bf22,
    0x27460006013e040001897c2800030cf850007c8c000d053c14e8c000c027c08000912f850000619f0a0003c900010027920003e1c000f870007447c1c0003012e05f0e0003c20001f27e0e0001e21f08000246f258000d867c20003622f92,
    0x07059ab0002608f1a0007c50001f140004c87c34000f810000611f040000c23e0800078c0006c3be1a0002011e5df180009ce8000506f860007c7400139f3cc4e74000f8a0007c74000f877c13e28001013e4a8001f18f8b0007435b3df1d,
    0x3e1c0006067c08000c0cf810001e0c00030ff87000170ef830001a09f020003413e04000f870000c3fe1c0007843e1c0007900001a11f0a0007c80000f0a5823c80000d08f850003c340001047809e34001311e4d000160919a7c18001f21f0d,
    0x100339e0001204f1c0007c48000f06000048fc38000d867c18000f1a0003413e040002847c40003e1a0007409e48f1a0003413e04000e047c28003e1a000440ce74000f890001247e1c0005c2b411f12000309f248000d867c18003e1bf1d,
    0x1f0a0009ce000060cf810003e14001f1c0000e9673cf850000c10f020001821e04000f850002438f220003021e51f140003c10001606f840003c340009823c68001606f840003c3b32c000343360df0400014972440006847c53e14000f8f,
    0x3e2c0009037c48000f1a0007c58003e1a00030ab62cf1e0009ce800110cf810003e2c001f1d000360432cf8b0003e10000f840007c74000e849cf8001f08000f86800150ef843c78001736c910004c89f16f840003e7c11ff0d,
    0x0f810003e040007980001608b14000f8c0001b024943cc0001f020006018e6c000797000785c0007956809e5c000f840003e1000068d3c80000116f887c08001f08000f8c0000c04f041cd9e60000f970001c40d04f88000166be31e17,
    0x1f080002c13e040007990003e10001f190000e05f10f840003e14000e077c08001f080001474e480002817c4ae14000e867c08001f0a000247f858000f8a7c0be140001827c18003e320008ce902a74c0001497240000a8a7c2be10000f8d,
    0x3e0c0003047c08000608f810003e0c001f201c70001712c017c18000608f810000c11f020007c1800091c798000467a746f830003e08000f820003c5800082c3cb0001f04000147ce6c0013a59d03e0800028ee4c0001b10f820001c36437f16,
    0x1f020007c08000604f850000c09f0a00078980013147930003e040003027c28000604f850001e7f31e0007c48001f060007c1800061be120003230f24f810003e0c000f1d9c68001b16f867c18001e2498d0003e3244cf86000404331ff13,
    0x2e11d020007c48001f12000341be14000f959c70000c065947c48001606f81000140df020009ce0003c380000c09a5734e0007c10001f040003cb000243ef897c10001f04000906f8480007143c93e08001f160002615f0539c0000e35825f27,
    0x0f020007c48000904f860001e1c000a11e47000170e7810003e240003023c78000d04f8c000584391e0007c400027360001413e10000f9b0001c4cf20f890000a09f080007cd80017143a39cd800291be0e0000219e04f870003e4f31bf23,
    0x0a06734000641be04000c837c08000f0a000e478001d0660b7c28001f100007c40001616f820000cb3c200003023e09f100007c40000306f820003e4800078c3c23e200007940003e480003037c63e20001f0f000120d204f850003248e29c8f] = some [] := by
  decide +kernel

-- p = 89, a1 in [11, 25]: 58730 prefixes, 45 bad tuples
theorem c89_2 : mainCheck 89 11 15
    [0x3e04000f810003e18000f86000503f91a000341aa19f020007c08000504f840001e38001e0e0000e49f0278e0001e640002827c20001f320007c09620f320007c30001f320007c6382df0c000f87000033ce863c70001f33e0e,
    0x0f810003e040004827c30000904f86000604391a0007c0be20000f8100066a40003027c30001f520007c38001f0a0007c2800393a0007c0be20000f850001e880006067c2e6a4001f1d0002e0c60b39d0001ca791bc9d,
    0x7c08001f020007c20001f08000c07783c0007995c63e04000f810000c19f0a0001833e1400140ee4e8000f0b31d7c08000604f890000c0873a000646f2740013a26c1be04000f840003c400007843c8000171fe0d0003e2df18f84000083b91bf10,
    0x0c837c08000f08f81000160df020001423e0c00030ff068001f079aa3ca0000f1c0003cb8000706f820007c38000d012cb9e38000a023c08002744000f870000f023a23c70000306d820003e5c000f857411e5c001f220004c916193a20001e5fe1d9a9,
    0x341be040006837c08001f0a0007c2800141b993000300673af850001409f020005011e040013a200072880019abcd4ce88000a023c08000a06f820003c380007163c09e38000f850000e4332600038c1e5df0a000f910001b0aa069d10003253f0e,
    0x2e1c7020005c38e040001813cb8000f080003d37834000f880003e240005827c08001f120007cf0000724e099cf0000f1e0007c48001f1e000781a619f120003c60001f1e0009d23e3000030df080001718f84000303973cf8f,
    0x170e3810002e1c7020007c60000f080005873e78000f880004e980009867c08001704f890003e9800078d2c0ce9800078f0001209f0a0007c78001b1470d3c78001f180007c78001e0a50c3cb800141be10000122c91af840004439f4cf8f,
    0x0f84000160cb020002c19604000f840001c3fa1c0007c0b60df180004c33e040005857c08001f080003c80000f18e013c80000e06f81000280a7480007871834000f8b7c3e6b00019a70001e9c000b827c3e69c001f100001a09f099a70000a44d4e790,
    0x0c0a7c08001f0e0007c28001f0a0001c91e40000f813c63e14000f840004e94000f840007c94000f880003e1c000f840001439f2e0007c38831f080007c28001e3a000542ce74000211f880000a0cf857c20003e4bf1d,
    0x3e0c0003857c0800070af810003e0c000a0df0a800130939e7c180006047810001e5c000f830003e5c000f833cb80014047810001211f040007870000a0c7813c70000908f820003e5c0006997c61e5c000515f068001f1321a7c18003c39f0e,
    0x0f880003e2000070a7c08000c047910007c7400040a7c44e94000f880001c29f02000cd50003e4a0002413e233540003c38001f18000f8e8001b10f870003e3000120e9c88001f18f870003ea8000f850005c7681dcaa,
    0x3e1c000f870000e05f160000c11e44000190f868001e087977c38001f0e000784be0c00078c000123f9240003cc3e3000139c0000609f0a0007ce0001d0f39c0000609f0a0007ce0000b04f059ce000041fc91000220734ef8c0000a43e1af9c,
    0x0f870003e1c0001827c28001f1800030abc340001885c63e1c000f870002805f160005009e44000c0ef86800060a7917c38001f060007c1800061df0d0000229f0e7830003e0c0001907c70001f1278e5c1800392fc910000c41f18f890003e3bc43991,
    0x3e1c000f870001214f2a0007c60003e1a0007859e65f0e0007c38000c0878e0000604f26000f86800131739a7c38001f120007c48003a36e8e0002615312f870001e0c00038f7c7000120531d7c1800112199d0003204720f830002647c27f0d,
    0x7c38001f0e0007c18001f06000307fc340001057c39e0c000f870001805f100003c60000a1bc920003e09f180003c70000e02f8a0003e38000f823899e38000f830003e38000f823c49e3800028ff0c0001f04f8c0007c6e028f8e,
    0x0b0af840001419f080009d10000b02f840007c88000f870003e2c0004817c30001f16000686f84c0008861cb3e2c000f820003e0800130d7c70001106f8b7c10001f04000f9100009227927c10000c1fe120003010f2cf820000cac72df29,
    0x3e1910a000440be2c0004817c30000d02f850003ca4000f870003e100001817c28001f08000f09800034cf843c98001f040007c1000061df0d0001025708f820003e08000f220000e367440007c98001d04e043c98002e53f22,
    0x241669c00078c0000609f0a0000c13e1400018df0c00012023a07c60000708b870001211f0e0003c88003922000743b610f220007c18001f06000246f860000f837c60001f060003c6be68000f893c72e0c001f110003611b127910002c35f35c91,
    0x0a0673e000248be1c000f830003e0c00038d9c7800273821a3c3be24000b077c10001902b870001a05f1400048fe64000192acd39835f10000743be080007980007860000d816c41e60000f830000e37e3e0000413e1df120003c90000f067920002440f1de12,
    0x1f06000240be140004817c28001f0600078ff8480013a27c3800130339f0001205f160007c18002e3e38f0003e0df0e000cd38000f02f820003e9c000b88742e69c0007817c10000f1a00080d1e34000a299c78001f164057c18003c30f8d,
    0x1f060007c60000502f870003e0c00068ecce8001718f860003e300004817c38001f060001874e3c0007837c30000f1a0003c0be08000f8d0000205f1878d0004e94000f8d0000c96734000cd28001f042839d28000f1af9a,
    0x0a02f860001405f0c0003c60000f0a000f898000f06f850001e640005037c10000f02f890007c640006828d01e640005037c10000f02f890007c64000e0acd39e640001a23c70003e260007c3800051fc8e0001e3c522f850001e87c2678e,
    0x1e12f830001229f0a000180be0c0003017c18001e22000240b628f220003443e1400139d0000e1470600078b8001f0c0007c10001f04000246e684000f889503e10000f820007c74000d835863e08000b219c6800140af847c10003a2ff11,
    0x3e100009017c28001202f850003e1000068dcca800273cf84000180df04000301be08000f840000a3b92c0000819e19f160009ce8000502f820007c74000588cd4ce740002817c10000f240003ca9e4800100de4a8001f04f8b0006058e1af92,
    0x1f0a0007c28000902796000281df14000f88000070af0b3c80001f0a0005c39e440002817c50003e20000743ce81f0a0007c48001f120004c7723c000f874c53e140007830003a4671a0007c3000131b99d000428031cf830007883c2bd10,
    0x7c20000d06f850001a0df0a0007c2000125998e0003e1410ef840000a19f0a0009ce0001f080007ce0001f08b059ce0001f040007c10001e2c00094d1e58000f820003e700009037c1669c00110df090001a02f843c10003935f16,
    0x1802f830002e15d08000180be0c0001817c1800122198e0000c05e12f839d00002738000180be0c0001817c18001f380007c0bc1e7380007c10001f04000f8b0000112f82cd38001f04000f8b000030a9823cb000011bc9b0002413356f820003c41739f16,
    0x1404f20000443be140005847c28000f06000748ce34000f860003e2c000f8b0003205f18000f8b0001102f8b3cb0001f160009ce8003e2c0003089e2e73a0003c48000c2398e0004e6df120007ce8001712f83000607fe2c79d,
    0x3e280005843c30000f220007c50001f220006c23628f220009ce0000b087860003e28000f9c0003a2a7420007c38001f0e0007ce0000f02f8c9d08001f0e0007c88000502f873c88002e1f98e0004c6df14f870004e35f44f91,
    0x1e280005017c58001f120007c48002e1f98d0001e51f140002c0be2c0005833c38000b0678700014439260003438639f140009cf8001206f840007c7c0008825c24e7c000f890007c7c000e899d20003c1de180000e52744f890007c7cd57c98,
    0x1e09f160004813e2c0009817c48001302f890000634b4c00018166a2634f8b0003c097160009d28000604f890003e94000881644c67a74a0002c21e2c0007940003c3c000a8b2c89e3c0005813c48001f4a0004413e2674a0007ca0000f125973ca0001f4bf0f,
    0x3e2c0002819cf8001f0e0007c38001f2bc8e0001c59f16f870001e14000f8b0000205f08000787800180a78f0001605f060002c0be0c00088dcd10001f140007c38003c520005823e2df0e0009d48000f08687cd48002759f0f,
    0x050339f0000c11f160007c18001f060001487238000e815433e0c0007850003205f0e000640be1c001f0f0003e28000a017c30001402f860007c3c000e061d23e14000f830001e9800078b7c33e0c001ca60000204f079a90002c4341e7a6,
    0x16033a4000220673c0007c18001f06000b923e40000f887c58000f0a000640ce90000781cd38003e1e0006c53e140001843c800003087940007c3c000d8a7c28001f06000788663400139c7c58000d29c8d0002a22242f830001440b4df0f,
    0x4c0be2400078a0002405f100009d2800334a0004d53e280005833c3800273a000600be1c001f1d0003c24d2b39d0000c05f0e000780ae1c001c0ecc880017068017c50000706f870007c74000b047c44e74001f250001a4b2553a500018673239a5,
    0x0f850003e14000f830003e0c00180df0d8001f145987c28001f0a000243be0800079200078480007197c29e4800078e0000a05f04000f870000a20d853cb8001f06000f87000170cc831c70001f240003009c08e067920000e3fe1de12,
    0x7c48001f12000480be2000078d00078340006977c49e34000f890004e940005813c20003e4a000240be273540003c50000d0278f0003838f1e0003ca3e280001813ca0003e4a0009ce3e28001f0d0001648f2c78d0003c94f1fe0d,
    0x0f890003e24000f8a0001604f08000f928000902f89cd50001f12000600be1c0005813c2000221de0d000382e73af890003e28000b017c38000927c910003819e14f890000e0df0e000f928000e0278a9d2800071ff0d0003e2cf2939d000725b64be0d,
    0x0602f8a0002c0df0a0007c60000f08000906ce40000d887c20000f12000601be08000d0b7c10001f4c0003c93e24000c037c10001a16f820003e9800139f7c48001f18000d074e400007822cbbe3000060dcd40001b10f840003a4df4d61b,
    0x1f08000500be240006027c48001f080009c80000b20f880003e28000f8a0003e1000090e3c78001404f8a7c20000f0a0000c09e50001f250001e29f0a000240e69c001f250002e29f0a000f880000f08f880000c3ee55390,
    0x7c18001902b890001a09f120007c1800091dc900003e0df100002c09e100005813c20001f06000d0b1e380013a67c5a20c0007850002c19f14000f868001f12f850002c19f14000f8680016023107c2800121de100001428b02f8800032ad925f0d,
    0x1e100003827c18000704f830003e300010935c88000304d897c20001704f890000a05f0a0007c60003c200004012615f08000cd500014053a40007ca80006869d166a80019a70001e9c000681782e69c001f100002205f199a70003e6841a7a7,
    0x120df12000281be24000c013cb80011027970002637e320007c48680b06799000120df120000c1be2400078c00078400009832c2be30000f820003e08000192f0a000110ea013ccbe18000f820000e37e320003809e65f0c000f880001f04f8c000643cf47e10,
    0x241be240005017c48001f0e0007c38000a1bf150000e24f2af870001e20000c011cd0000d02f860000e6b31e000641cc69f100003cc8000d02f860007c640007907c40001f0e000f8c8001702f873cc8002821f200001a4e74af870007042759f19,
    0x7c20001f080007c18001f06000887724c0005913c63e0c000f84000280a748000cd3800394e000640be1334e000640ce800003017c28001e200003c21e40000f830001860f22000745ce91f060007d38001f0ef83cd38003937f10] = some [] := by
  decide +kernel

-- p = 89, a1 in [26, 44]: 7315 prefixes, 0 bad tuples
theorem c89_3 : mainCheck 89 26 19
    [] = some [] := by
  decide +kernel

theorem sorted89 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 89 / 2 → Q 89 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 44 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 26 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c89_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol89 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 89 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 89 ≤ s * x i % (7 * 89) ∧ s * x i % (7 * 89) ≤ 6 * 89 :=
  solve_of_sorted 89 (by norm_num) (by norm_num) sorted89

-- p = 101, a1 in [1, 2]: 42925 prefixes, 9 bad tuples
theorem c101_0 : mainCheck 101 1 2
    [0x0f060007c20001b0cf850000a2cf2c00014a665800059a1cb3e0c000f8400066c4000c889d00003e620004d8be0c0005867c280016107920000c3e7240003c8ce8df080001449e48001f310000c20b0c593cd8800331f9920000620b345963c90003e63392,
    0x7c08001f02000343be140003087c6000071fc9e0003829f18f840003e0400050d7c28002740000e500001f088819d00001f120007c4800061fc9d0003e25f020007c48001e5d3910003e18001f200001a21e133a00005cbe623ca0,
    0x1f020007c08000a0a799000262e73a000847e6640013a47c18001f020005051e1400048b7c5000251fca40000c99c06c0c7c08000f0c0007c40000721e250003e05f0c0007c4000051f9990003a24a2cf86000063fc320002c5ce75f10000987c443c4b999,
    0x7c08001f020007c30001f140008c84e50000f827c08001f020007c30000c10f8b000424272a0007c13e04000f870001221f18000047ce480008073c13e04000f8a0003cc0000f850001eac0011209d58000661e2b,
    0x0f810003e04000f860001e2800138f9ca0001d16f8a0003e04000f860003e2c0012959c98001f049847c08001f0e0001863e2400028f9c98001f04f077c08002756000f158001f0a0003d580009187897c50003661e2b,
    0x3c30000904f810003e28000f8a0000e3f32c0006011c5df0c0007c38001f0e0007c580026203910003e2df0c0007c38001f180001494e44000301cd73e1c000f8a00078ac000481303e6c0001cab0002421f18f8a000645a01ff30,
    0x7c20001f0c0007c20001f140001c7e6580003823c33e10000f860003e1000068b7c48000727391000140df0ef840003e1c000f8a00078ac0009887c34eac000a087c480005253910003c1d302f840003eac0009897464eac001f30,
    0x0f870003e1c0009857c08001f14000f960000f34f8d0003e1c0019ae0003e28001f2e0001c24e0af870001e18000c0b7c48003e580007c0be18000d8c7c48003e5c0007c0be18001914cc78000f34f8d0000e3fe5cf2c,
    0x1d08f810003a11f020007c60001f180001484e3c000e887c23e30000e847c0800335c0001443e34001f2e00066bf35c000342be040002887c68002521ca00002e14f2cf0d2c08000f12000f97000135cf89000024bc1e0006453c21f120004164c4765d38f] = some [] := by
  decide +kernel

-- p = 101, a1 in [3, 5]: 55320 prefixes, 41 bad tuples
theorem c101_1 : mainCheck 101 3 3
    [0x0f830003e0c0006043c90000512792000663f3240007c10001f060000c33e1000079600072580000947818a2cf2c0009d0800050af8b0007c84000e839d1000050af8a0007c84000e897c24e8c001f1600042a4f24796000623dd47c97,
    0x7c18001f06000242ceac0009057c7000321fc960003e04000f830003e100003057c48001f4c000306027de073a60003e10000f8d0007c74000d887c6ae0c000f8d0007c74000b849554e74001caa0001e30f38f8d0007c77227c97,
    0x028b3cb0001a10f8d000021273c000482be3400190fe4b0001f020003c18000b0af840001e5c001c970001c45812f830004e74000a057c30003e3a0007c4be0c0013ab0007c740004049d5ce74001f1700018165567970002643e3bc96,
    0x1f060007c1800010939e0003019f1a000c87f258000f810003e0c0009857c20001e0e68500042473260007c6164df060009ce800140cf850007c74000f032c24e740013ab0007c740005049d5ce74001cab0003e21f1b3ab000644be3bc97,
    0x7c18001f060001c2ce740009057c68003221c960003e04000f830003e10000797000725c0001917c1ce98000f840002615f1a000cc8663c0002997c23e0c0013aa0003e980011aa1024e98001f170002e364547970003e9912b98f,
    0x07810003e0c0002857c4000190af8c00044439280003c1be04000f830004e98000797000725c000f820001e100005077c40001f48000182be0df080009d40001f480008523e10001f17000081675079700020457487a8,
    0x07810001e0c000f08342800061af85000264392c0005c1be04000f840003e10000797000725c000f820003e10000a067c2800111fe190004e85f060003ca800392a0006033e12750000f0a8001a1a3a83cb8000f51c95,
    0x3c08001f060005033e1c000a067c3800212d9920003c0c63af810003e0c000f840001e5c001c970001c5d0087810003e100007990007864000b857c21e0c0005057c48001f480004c5981274c000f8b8000b0e5963cb8001f48fa6,
    0x07810001e0c0013a20002815f0c0007d10000f0cf810001e08000f840003215f100008c7f25c000e027c08001f08000282be2c00110fe4b8001708f820001e44001991000361141279100072440001913cc8003023e19,
    0x0f810003e04000f840002421f0c0000c7f86c0007817c18001f020007c200033600009d80000e049847c0800150c7850002a18f0a000e8f663c000f817c18000f180003d20001e08f8c0003c60000e0c3cc0000661c98,
    0x1f020007c08000b0af840001c15f12000887f258000c88606ce8db020007c08001114f840001e64001e190003c051043990004e7c0003077c48003e3e000604ce9673e0003c30003e3e0001443e11f0c000f8c8000f18f86000663de45e1c,
    0x1f020007c08001f0c0007c30003e3e0006031e0673e0007c0800060a78400066c40019b1000165df08f820003e2c000f8b000444392c0007c58a09f020007c30003e3e0005c24e88001f310001614b18f8b0002641e3df1f,
    0x0f810003e040013a40000e25f0e0007d20001206f819d30001f020009ce8000f36000f0d8001e0c6833cd8000f08000182be2000118fe4b8001f02f840002c15f0c000f8e8000f10f840003c640008323cc8000f4de19,
    0x07810000c0df04000281be080002857c50003e420003c13e040013a3000140df040000c2be24001f210001e09f020003c20000f180007d18000f30f840001e200019900003821f080009c80000b20f88000423fe43990,
    0x0f850003009f020003c20001f0a000489663c000f8c7c20001f060007c18001f0a00084966440012267c2b60c000f830003e28001093cc78001a149827c1800140cf870002243322000680a60df080006943c3c0004865c53e14001f1f,
    0x3c21e58000c847c68000608f8d0000e11f1a000509f240000f810003e0c000f830001e48001c920003a0e2627920003e0c0013ab00072ac000e07781ceac00078f000723c000f031d11e3c001e0f0003e1835678f0001247957c8f,
    0x07820001e580004867c18000a0cf880007c58000f810002e14f060000c2be0c0004897c28002021c920003e18c12f820002a15b06000283be14001f160001c21b0e7960001e3c001c8f000183f364000f078000f092a43c78001e65c8f,
    0x3c08000a0af830001415f060003c98003c260006c13e04000b843c180017087830003021f08000447f2440003827c08001f1a0007c68003e320005821e5df1a0007c68003e320004c19213364000f898000408f0d3c98001f35f32,
    0x1e080019b20000615f060003c2be2c001f3200026c9f040000c2be0c00079b0001615f1a0007cd8000f08f820003e24000f89000784c00030acd8be24000f890003e6c000c8b7849e6c000f930001019f127930003673021e13,
    0x0f810003e04000a057c18000f1e000e478000806f813c78001f02000502b60c0013a30004e8c0007859d4be04000f840003e10001810e488001f040007c20001e32000482380cf32000f878000d093a43c78003e2ff19,
    0x7c08001f02000242be0c0004877c48003e620005c48e433620007c08000f320001c4be18001f190003e0df040000c2be0c000c057c30003e620005c61c0df040003c20003e320006c43e1000060ff900000710f84000203fe63f19,
    0x0781000360df040003cd0001f120007cd000060e5867c08001f140000c1be08000f8900072a4000f897c08001306f820003e2800079f0003c0db1539f0000611f0a00078c80002347990003e7c00050c7c53e24001f32,
    0x0f810003e04000f8c0003e30001f190000408b027990003e04000a876c10000308f870007c640003973cd0000f060003c4800181fc910003c05f060003c30001e2ee130003819f060006c8f83c000b8c7c30003e2ef9a,
    0x480e6c0000f8d0001e5c000f8d0007c5c0008017c69e5c0001827c08000304f810001e1800048fe490000718f860001e0c000f8d0003e680009ae7c18000908f890007c5c0003922413e0c000810f090001b18f86000506334bf17,
    0x6873e04000c027c08001804f810002615f0800078c000020a7980003e0c000f830003e18000411e478001f024827c18001f060007c30003e620003c93e30000f890007cc4000a813c4be0c000c90cc7800060898a7c60000f3bf18,
    0x6873e04000f830003e0c000f850001e7400088728d160e73a0007c10001f040007c48001e2fc8f0000e31f12f820003e08000f8b0007c589200003809e0df040007c28003a2dc8f0000e04f06f820007c74000f87785be24001f18,
    0x03037c08000606f810002a397020003c50000921c8f0002439602f8a0001e58000c027c0800110cf840007c5800090124d1e58000f890003e24001f16000185b3600007c48002a31c8f0000a62746f890001c47c1e0007c28001e35f30,
    0x070a7c080033620007c30001f0c000f988001f060007c10001f040003c68001f340007823e34000f82000281df080007cd0001e183843cd0001f0c0007ce0000e0c682cd78001421c8f0001410f0cf8d0002a69e39c8f,
    0x1e04000f820004e980003047c38001e260002c23209f020007c10000606f8a0004e90000f120003c04f240007c30001f0c000c07f844000f86386be08000f860007c98000c084054ea5f0c0007d200013593a07c30003e27f12,
    0x0f810003e04000f860003e1800180ff088000f0c7027c08001f02000441be100013a00003c4c0001b23c98000f2e000441be10000f12000065cf240007c30001f2e0006023e18f2e000f900001e06f8ccd90003e27f12,
    0x0f810003e04000f8a0003e28001a12f078000f24f0a7c08001f020002c3961800079100078440006022c09e440013a70002615f0c000f93800150af829d50000f0600078a0001f14f830003e44000f8a7c18001b55f14,
    0x3e04000f810004ea00004857c48003e50000303a628740f810003e040003087c38002744000e51000181ca819d10001f0c0007c30003825e100004e9e552f810001e0c000f14000260cf280003c88001e067910000c4b421e11,
    0x1f020007c08001f160007c58001825e0f000200df167810003e040009057c30002742000e50800063ea819d18001f080007c20001f520005c0a2127520007c20001f520009cfbe2c001f21000120df1af840006840b53e23,
    0x3e04000f810003411f0c0007c68001f560007c13e04000f810003411f0c0007c68001f540007c13e04000f850003e14000faa0002639f0a3820003e14000f130003615f0e000687fc700009857c38001f55f13,
    0x0781000300df12000141be1c0007900007840000c032483e04000f820003e080007837c30003e4e0007c4be04000f820003e10000fa900010097093a90003e10001f27000180df0cf820007c40000f8800010afe4fe10,
    0x0f810003e04000a047c18000908f830001e540003a63ca8001f020007c10000d08f860003ea40019b07813e04000f820000e21f060002cbe83c0003055c13e040003063c18001f520006023a0a752000147be94000f87000704172ef95,
    0x1f0e0000c13e04000f830003e0c000f133080001506f8d0004e980006827c08001f0e000f930001f0428c7c38000f2e0007822e14000f97000260a54c7970003e0c000f140001c0df1400030d6640000b8d7c5000313df14,
    0x0a895c08000a06f81000140df020003c28003c1e0001c7be14000f820003e08000f8e000304fe240007c23c39f040007c10001f1800078a0000f2c7940003e30000f960002c0cf10f820007c3c000f8a0006840e29e0f,
    0x0c027c08000304f810001e085020001c2ba10000f280002219f053a80000609f020003c10a040013a40007890000d829d3ce90000f830003e0c000f97f078001e06f8a0003e0c000517f080000602b0d7418001f48000781be28001f14,
    0x0f8a0001209f020007c18001f06000f8a0000102f833ca0000904f810003e1c000f870007c500005018cf3e280007950001e14000f950000c0472af850003e0c000f950001c04f1af830005c3fe3c0007c6be14001f28,
    0x07897408001f1a0000c1be04000f8d0002453c220006409e71f1a000041be040000837c08000f10000189fc50000a890c0be200007820003e34000fa90000ca5f04000141be18000fa90000ca5f04000e8cf840000f840005841f566a9] = some [] := by
  decide +kernel

-- p = 101, a1 in [6, 9]: 58829 prefixes, 23 bad tuples
theorem c101_2 : mainCheck 101 6 4
    [0x0f020007c10002740000443be18000f100001211904f810003e080003037c4000273c000787800130278f0003e14000f850003045f480006834eadf040007c28003e400007c2ba1a7400007cf0000706f877c28003e21f0f,
    0x0f020007c60000306f820003e300001927c88003162f81000160df040003c78001f1c000f878000c039b20004e8c000f8c0003e8c0007917c14e8c0001847c28003e1e000187ce90001718e4a0001408f8e7c60003e1efa4,
    0x3c08000908f820001211f040003c50000f2a0006453e040013a30001e4c000e087c18001f260001d1be04000f860003e18001f100001e09b0c7900003e18001f100004e80f20000f8a8001f12f8a000064672c795,
    0x7c08001f020007c28001f0a000749fc3c0006057853e04000f810003e08000f8a0002443e1e00078506adf020007c10001f180005099e54000d877413e04000f850004843e1e0003033e15f0400028af850000f835853e14001f21,
    0x0f020002c23e080005847c10000f0e000f87800170ef810003a0d504000741aa08000f880007c3c000a887c08001f0c0007c30001f440005c13e1a7440007c30001f440003cabe38000895e4a0001910f870003443e41f0f,
    0x07810001e400001837c10001f0e000f880001b10f81000060df040009d20001f0e0007878000f10f810003e14000f850007c400000837c29e40000f850003e900007157c2ce90001414c4a8000c0690a7c40003c3bf0f,
    0x7c08001f02000444be140001837c28001e200008101e40000f810003e08000f86000183f9360003433e09d020007c10001f08000288fc3c000f8c7c40001f08000188be90000e857c23e08000318e4a000100679b7c40001641f10,
    0x1f020007c08001408f830001e54000795000160df027950003e04000f820001a11f0c0005087c3c0013a96813e04000f820000e21f060008887c3c0001057c13e040003063c18001b22d10000360ce14f820007c54000f870003c81e20795,
    0x1d0af81000140df020007c58000f0c000f180001360f860003e08000f820000e157080007d2000070a7829d20001f040001423e0c0007910000e64f220007c58001421f0f000320df14f8b0001ea8000e069d50000c239aa,
    0x3c4ba040019b20003e30000f8c0007c400004173093e333640009d10003362000242be1c000fa20000e09e179b10001e3c000b057c38003e1e000384be04f1e0007c60003e1e0005853e30f1e00050f7850000f840003689c21f0f,
    0x0f830003e280006057c08001f060003c8800071e7910003e08000f820003e0c000fa3000320d5033a30003e08000f870005442a1e0004c23e39f040007c48001e400005c4ce80000b95f0a0001d08b867c18003e40f91,
    0x1f16000444be0400078f0003e2c001f0f0003229f1678f0004e840008867c08001f16000f90800030cf897c6800110cf810001e0df10000f90800020a793c564e840007840007c3c0007887c20000328f9f000122c60af840000245f47f0f,
    0x0f8e0003e34000f8d0003c0d7120005083e78000b877873e340004827c08001f1c000481be2400078f0002409d0278f0003e34000c067c40001f58000480bc373580006033e20000fac0002419f1cf8d000227e7220007c28003e36f8f,
    0x0f810003e040003037c70000b0458a0003c600008303cc0001f020000c13e34000797000785c000e8a994ce8c000f840003e1000050f3c80001f1cf810003e1000018f3c8000130488d9d3b610000f97000360b15e7970001a4061ff18,
    0x07980003e180005827c08001f0c000f8c0001f180007c58001f100007c40003e30000640be39b100007c18001f0600064d8e3c0005816c5be0c000f830003cc4000f8ecd8800321f8900003209b12f830006c6081ff31,
    0xcd90000304f810001e340001827c30003e640009d53e34000f850000611f020007c2800273c0007c53e14000e867c08001f0a000f118001f047859d18000304f830001e98000c0d9d30003e3c0007c53e14001f19,
    0x7c60001f1a0007c48001f120007cd9e3c000c08400be357120007c58001f160002421e70001f1900016057167990003e2c0001823c88003e320006474e81f160007c48001f4e0007013e2df12000907ce44000f830005c6574f391,
    0x0f8b0003e2c000f8a0003e28001f250000608e1af8b0003e2c000d077c08003360000f8c0000a02f0dcd80000f18000443be0c001f180003e11f180007c5000072278f0002009b14f8c0003ec0000f85000424fe31c94,
    0x3e04000f810001e5c0009047c18001f2e000644ae2e7420007c08001f180004823e0c000991e4e8001f16f0c2c08001f0a0007c2800132338f0002e2ce1ef810003e14000f970001814f187970003c500007853ca0000251e14,
    0x1f0c000cd60000f300007c30001f300007413e1b3580005c3ae040007970003e18000f970000e4d3027970003e10000f840007cb000098414466b0000f840003e5c000a023cc1e5c000c91cc800005047907c40001f47390,
    0x7859a040005037c08000a06f810001e1400138f0002205158f850001409f020007c70001f1c0007cc0000d12b817c70000f180003ca0003c28000100e4b9f180007c70003e2c0003cb3e30001f0f0002c38204f850000e43c2938f,
    0x0f840004e880005827c08001f080007d10001b0e5819d10001f10000342be04000f840003c5800129e3cb0001f060007c18001f44000680e6c5f100007c180012599910001e71f1c000147f264000f877c7000393df16,
    0x7c200027440007c70001f08000f8b000140af8e7c20000304f810000609f020007c20003e2c0004c08a29f0e0001811e040006037c10001f44000640ac2335a0007c70000f320007853e09f1c000e4c8001308f870000c3dd5a799] = some [] := by
  decide +kernel

-- p = 101, a1 in [10, 14]: 53500 prefixes, 22 bad tuples
theorem c101_3 : mainCheck 101 10 5
    [0x3c0800160539d0004ea4000f8800078480009897c08000f140006413e14000f880005c4f31e0003c1be04000f8c0003e30001caf00062bdf140007c600039220005413e15f18000f088000508f883c90000f55c91,
    0x1f020007c08000504f840000a09f080007890000904e813c90001f020001413e10000791000784400192d7c09e44000f830003e0c001a1bd08000151cf8a7c40001f06000b0df23c0000982453e11f060007c88001804f833cd0003649f12,
    0x1f020007c08001f060007c18003e240003c09620f240007c08000b08f820004e84001f120003c31f02000cd70000b08f820003eb8000f810c466b8000f830003eb8000f8c3853e18001f210003e192053a10005c9391fca1,
    0x7c08001f020007c50000f2a0009ca800191ab813ce0001f020007c48000b08f820003e94000302640ce94000f89000140df040007ce0000806f897c08000706f82000169bc220003c1ac19f14000f8a8001f0e000b08423ca4b395,
    0x1f0a0003cd8000304f810003e14001f1b000161525e79b0000609f020009d20001f0a000f920001908f819d20001f060007c18003e360002c13e0cf360007c18000f28000cd7e6b8001e140001e1430ef83000423de48794,
    0x0781000220a7400002c11638000f87000124bc300003c13e040009037c480027560007c38003c1e0003c13e04000f840003e10000f100001e10f200007c20001f560003011e13364000f878001f189873c7800393ff10,
    0x7c08001f020007c48000704f870001249f22000386ce75f020007c08001f120001c13e1c000fab0004eaf3640007c60001f18000f880000c04f8c7c08000f08000f8800010049897c20002026f8f0002008f1ef8400014b341ff32,
    0x1f0c0007c60000e06f810003e18001110e578000406b8c7c30000a04f810001e64000f860007c640005817c31e64000a023c08001f18000089783c0001a93c93e300005832c10003e320007853604f320000c9e63c000a844d63e18000f91,
    0x0f890003c157020007c48000504f860007ca80008827c4cea80013ab0003e240003827c28003e54000203ce8a7540007c60001f180007880001e026853c80000f08000f990001f1000028af83c00078c7c20001d57f10,
    0x7c48001f120007c60001f18000f880001e073aa7c48001f12000745be040004857c38001f440004453e26744000745be04000b057c38001f4400070096267440007c60003e200005c0aa1df18000e0a663c000f8400030c9f45e0f,
    0x0f890003e240007900001e10001f100003e20000f890002815b020002413e28000f910002c04e133aa0001415f020001c13e14000f910004ea8f220003c60003e200009cfbe30001993cc78001718f840001e45c55f10,
    0x0f810003e040002827c20000504f840002643e1e0003419a21f020007c08001f0a0007c2800321f9930001e05f0e0004813e0c0009027c1800101fc950001e21f0e0007c28000b219930003408f06f850003c70000f8e000284361fc9c,
    0x0f810003e0400139f0000a09f08000f8f8000722b057c08001f020001413e140007960007858000d817c40001f060007c18000221f0f0001e05f100007c18003e3e0003c5ae1674e0007cb0001b16f8e000703ee3fe16,
    0x1f020007c08001f0a0007c28000923f0f0004eadf180007c080013047900004e74001e1d000140df0339d00066bc000f8e0003ebc0002043ce3e04000f850003ebc0001849cfbe14000f9d0000c1171cf85000464b157e1d,
    0x3e180019af0004e80000f860003e800001827c34e800001827c0800273e0007c30003e3e0001809e69f1a0002c13e0400078e0003ebc0009af7c70001604f830007c7c0008019d34e800007958c88000f38f8e0007498e51f1f,
    0x0f0e0007c70001f180003c3000151f5150001e1df0c0007c70000304f810001e34001c9a0003e35f0e0009ce8000314f830003e74000f8b7c1be38000f8c0003e74000b817c64e74001f1a0003e29a18f86000345735fc9a,
    0x5c22e040007950001e700005842c18003e2a0003cd9214f2a0002813e04000f890003e24000fa50000805f133a90000c08f020001c1be08001f150003e1c000f890007c700002817c4ce94000fa90003011d133a90001c3df4b915,
    0x0f860001e1c0001827c08001f0c0007d28000f36f870000609f020009ce8001f0c0007ce8000304f869d20001f060007c18001f4a0007c6be1c000f830003e7400098e7c1ce74000990e488001b06f8d0000a3df4a797,
    0x273a0000c13e040001877c08000f0c0009c88001f12f860003e20000f880001c09f120007ce8001f12b017c40001f100007c5800191ef960002a2df1c0003c1800121fe140001e05f06000f888001c0cf830001c77829391,
    0x1d0ef810003a1df020007c48001f12000e8a8e3c000396cd63a24000f8e0003e38000c047c58003e380002c0ae38f380007c70001e08b8b0007c7000098a9d03e38000f890000a3e722000600ba39f120000c84e44000f830004c6274ff1c,
    0x1f060007c600027560007c18003e56000340be31d060001811e040003023c08001f06000307e648000f837c48000f0e0007c60001e480007863e1c0001847c10000f3a0006c2c8adf0e00094838440007837c48003e48f9d,
    0x1f0a000681be0400078e0003e1400058fe498000f08c057c7000273a000681be04000f850003e740004923c9be14000f820003e08000f9d0000805f0539d0003e0800048ff8a8000f38f8e0000a479200001d18e31f04000307f24c93a690] = some [] := by
  decide +kernel

-- p = 101, a1 in [15, 24]: 58500 prefixes, 33 bad tuples
theorem c101_4 : mainCheck 101 15 10
    [0x7c38001f0e000140be38000f8c0000643c26000180ca85f1a0007c38000902f8e0004e80001f1a0003e1df1a0007c48001f12000f8d0001a0e5893cd0000f06000f0a4e400004015c73e0c000fa00002204640f830003c87e5ff1a,
    0x0f870003e1c000f830003e0c000e957098001212f8d3c18001f0e0007c70000f18000247f248000f827c60001f1c000380be28001f140001e34f340007c18003e280003c51e24f28000147f860000f827c60000f63f1a,
    0x0e05f160007c68001f1a0000c13e14000fa90002409e1b9af0002409f0e0009d10000f180007d10000f30f8c0003e0c000f830003ea4000e89c17cea4000f830003e88000303746ce88001911cc78001f06f8c0001c55e51c92,
    0x180be0c0003897c30000c02f830001405f060007d4ce40000f870003e100007950003e10000f950001c16748f840003e08000f8200072640008855c23e08000f820003e540001837c11e54001f190002615f08f82000123fe51c99,
    0x446be140002819cf800110af830002215f06000107f244000f860003e1c000f870003e2c000fad0001e15f0f9ad0003e1c000f8900078480007906c4be1c000f890003eb4000182783e6b4000f920001645d04f8900032b5923e12,
    0x1d1af870001245f0e0007c18001f060001c9ce3c000a879911c35f12000583be08000e877c10000d02f8a0000e6b3200002453e1c70939f0003a1df040003cc0003c300006c0b620f300007c1800113538f0003e1df120003c90000f067920006440e29e12,
    0x078c0000e1170e0009cf8001302f890007c7c000f860003c0970e0001813e1c000c017c4800071fe120001215c10f8c0003e2c000f8b00024439220002c6be38d160003c18003e3e000785be0c000911cc78001e16f830000c3f955f1f,
    0x0c897c3800140e7990004e7c0006017c48003e3e0003c3e2b273e0003053e1c0003075c18000f24000f090001f180007c10001f040008c87860000b053cc3e20000f820007c7c0003827444e94000f920003e08f240001c7864343fe12,
    0x1f1a0007c60001f180002c0be28000f930002e05e187930000c05f0e0007c68000b02f850003e4c0004827c69e4c000f8c0001e240006129c78001b04f890001e0c000fa00003e180003277c78001712f830000e51e40f93,
    0x7c60001f1a0007c48001f120007d00000e10f8d4c48001f1a0007c60001808f8b0007c64000c046c69e640002827c38000702b8b0007c640001817c69e64000f89000504b9220003cd3431f12000907ce44000f830002641e41f19,
    0x0f8d0003e34000f890001e0c000fa00003e18000f870003e1c0001813cc0001f260007c3be30000f870002c11f0a0007c98000408b873c98001f120005097244000d021c2be3000160f9c88000f12f830003e8231ef93,
    0x0f0c0007c60001f140003c28002e2398f000203550cf850003e300001887c18000f16000e4b0001716f860004e780005823c18001f3c0004d68e85f180007c50001f3c0003c51c4273c000f8b0001f16f850003ec262fc96,
    0x7c30001f0c000180be240007850003c4731e0006c53e14000f860003e30000c817c40001f48000200ae1a7480007c60001902f880003e6000139dcd80000602f8e0003e60000f842443e30000a10f078000714f85000084e31efb0,
    0x0f850001e180005817c60001f0a0007d50001360f860000a11f100009cf0001f0a0007cf0000404f859cf0001f060007c18001f540007c1be18000f830003e780003829d1be0c0014137c80001f06f8b000663df60f29,
    0x2405f060007c28001f1a0007c28001f480007c53e140006847c10000f0c0003cc8000f320007c13e18000f880003e1400079f0003e29f0a0007c40001e24c900003e21f0c000f8c800071ab827c4000392df23,
    0x7c6000273c0007c60000702f870003e78000b0b7464e78000f860003e180005037c48003e3a0003c32c3273a0007c30000602f8d0007c740004019cf4e740001857c38003e52000180e6b5f0c00048ce63c000f840006241f3df1d,
    0x3e14000f850003e1c000f870003eb40003015c3be14000f850000621f08000180be20000f1600020b0f2c0007c10001f04000248f8400001835833e08000f820003eb40013a2044be08000b90f078000c02d877c10001f5bf16,
    0x0f860003e180009033c78000f14000f8b0000f28f8a0003e18000e811cb8002756000e558001516b869d58000f18000180be1c000f910003e19f180003c19e50000f910001e61f180007d58002740f8a00064abe2c88f,
    0x07827c58000304f860003e24000f890002843926000401be2df120007812e18000f025c30000f1e000f078001f140003cd8001206f840003e6c0005013ca1e6c000f890003e6c0003157071e6c001f0f0000a04310b893c78001f37e0f,
    0x1c0be240009077c30000612f860002605f1200058ace48000f850003e2c000f8b0001e3c001e0f0002c09d173ab0003e2c000f8d0007c680007877c6be2c000f8d0007c68000c017c6ae2c001f0f000340cf1a78f0003a83c35e0f,
    0x0702f890002409f0c0009d58001302f890003eac0004863c1447a7560007812e18000f025c30000604f890001a43e540007459654d127960001610f0c0003ca0003c280003c31658f280002c09e24000fab0003e2e75600078780015125923c78000f57e0f,
    0x0f840003e28000f8a0003e10000f900000409f087900002405f0e000480be1c000f840003e400007847c60000f0a0002409e500007b00001e29f0a0003c08e4c0007ab0002e29f0a000148f23c000f847c60001e20fab,
    0x180be380009817c48001f100007c40001f48000705be227480003c78001f180007c60003e1e0006019609b1878f0002405f1a0002c09e24001f0f0003e14000f880007c50000e013c63e200007ac0003005f18f880001e69f49f0f,
    0x1302f8e0002605f120007c68001f1a000148784c0013a49cfbe3400078f0001605f060002c0be0c001f0f0003c19e0678f0002405f10000480be20001f0f0003e14000f8d00072b00008813c6e6b00007ac0002410f2cf8d0000843e1fcac,
    0x4c0be2400078f0002405f1a0002c09e24001f0f0003e14000f8e0003e20000f880001a433240007872609f100007c60001f18000f878001106f8c3c78001f10000f8a0000802f8c7c40002323e120003005f1cf88000264bc31f0f,
    0x3c280013033a40003804f22000500be24000f0f0003014f1e0007c70001f180007c60003e280007c50001f040007c10000c206130000e0dd1cf820003e08001f140003e11f040005096644000f847c1000274bf0f,
    0x0f840003e10000f830003e0c0004913c78000f18f857c18001f08000140be080002817c1000124b9900004e8e550f840001e6c0002817c10003e360000428e09f0879b0003e0c001f1b0003e0cf3600030ac63c0009818d23e30001f12,
    0x07827c200027400003c48000510f8d0007c80000693480be24000f8e0003e380002877c58001f38000240be38f380007c70000702b8b0003e700000819d1be380007827c5800091fc910003e11f12000907ce44000f830001a3fe40f9c,
    0x0f880002405f060003c90001f10000f890000e32b8d3cb80027400002c09e10000f880007c80000f8b7c40000b027890003209f16000f9000012027893c1ce8000078a0007c480007112423e28000a10e478000f28f8a0002873e2478f,
    0x7c48001f120007c60001f18000887f2400005037463624000f89000140df0a0007833e08000711e4c8000f1739d7c4800273e0007833e08000f9f0000209f133a70003e30000f9f0003a3274600048ce63c000f880003047e4fc90,
    0x06977c68000702f870000e05f0e0001411e4c001193f080001f080007c48001f120003c60000723e10000340d312f8c0003e24000c067c18001f3c0004433e2673c0003c7800331e0007c68608f1e000e478002748f8c0005841c3d98f,
    0x1f180001c0be1c0003817c38001f180008c9f840000f840002e09f12000140be14000f8c0000e47c200001d31e65f180009cf0000502f850003e780011a0cd8ce7800078f000663c0007017c49e3c001c8f0002205f1878f0005840d3d98f,
    0x0906f89000140df120006419e640008813cd800123398f0002e0cc2af899ce8000906f89000060df120003c60003c200004c19615f180007c10001f0400088af8500008875009e65f0c0007c10000723f190004e75f0c000f880001f04f8c000643cf4fe10] = some [] := by
  decide +kernel

-- p = 101, a1 in [25, 50]: 23751 prefixes, 4 bad tuples
theorem c101_5 : mainCheck 101 25 26
    [0x3e1c000a017c600027480007c38003e48000584be39f0e0003c40000d02f860003e1c000910ccb0000f20f880003e08000f820001c4391e0007c13e20000f820001e64000f861c2ce90001c990000e08a16799000623ee48799,
    0x0f080007c40001f1c0003c38001321f0f0002e1cf080007c40000312f820001e2c001c960001e05f080009cf8000502f820007c7c000d8a644be20000f8e0007c7c00058c7c13e38001f160003405316f87000587ce1fc96,
    0x0f10000540ce78000f850003e140006947c80001f18f880001e100002817c10001f16000f898001c10f840001e5c0002817c10001e1e0003c21e3c000f850007c5c0007813cc9e5c000f9e5090001f16a823c28002a27f0f,
    0x7c60001f18000140be200007890007c7c000f8c7c48001f080007c20000702f860007c3c000e017c43e10000f840003e34001f0f0001415f1af840001e08000faf0000c2df04000b896644000d897c10001f57f0f] = some [] := by
  decide +kernel

theorem sorted101 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 101 / 2 → Q 101 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 50 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 15 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 25 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c101_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol101 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 101 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 101 ≤ s * x i % (7 * 101) ∧ s * x i % (7 * 101) ≤ 6 * 101 :=
  solve_of_sorted 101 (by norm_num) (by norm_num) sorted101

end LR7

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol13, LR7.sol31, LR7.sol59, LR7.sol89, LR7.sol101]
