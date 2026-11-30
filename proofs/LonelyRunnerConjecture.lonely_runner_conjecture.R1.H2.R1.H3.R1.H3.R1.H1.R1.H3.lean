import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# Eight lonely runners: the prime sieve on 113 (a1 4..14)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
range above and every lift `y` of `a` with one to five even entries and an entry divisible by 8,
some `s` has `s * y i % (8 * p)` in `[p, 7p]` for all `i`, so `s / (8p)` is a lonely time.

Proof. For each tuple the kernel (`mainCheck`, `mainCheck2`, by `decide +kernel`) either finds
`s ≤ p / 2` putting the seven residues in `[p/8, 7p/8]` mod `p`, so that `8s` works mod `8p`
(bitmask rows, vectorized over `a 6` with guard bits), or checks a certificate for every lift: with
`s = Lα + pβ` at level `L ∈ {2, 4, 8}`, the boxes `(α, β)` cover the lifts mod `L` (`liftCheck`;
what level 2 leaves goes to level 4, what level 4 leaves goes to level 8; `okL_sound`).
The sieve is that of Rosenfeld (arXiv:2509.14111), whose theorem the eight-runner case is, with the
setup of Trakulthongchai (arXiv:2511.22427).
-/

namespace LR8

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

/-- Run `f` over the entries of a list on a state, stopping at the first `none`. -/
def forL {σ : Type} (f : ℕ → σ → Option σ) : List ℕ → σ → Option σ :=
  List.rec (motive := fun _ => σ → Option σ) (fun s => some s)
    (fun d _ ih s => match f d s with
      | none => none
      | some s' => ih s')

theorem forL_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ l s s', forL f l s = some s' → ∀ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro s s' _ a ha; simp at ha
  | cons d l ih =>
    intro s s' h a ha
    have e : forL f (d :: l) s = (match f d s with
      | none => none
      | some s'' => forL f l s'') := rfl
    rw [e] at h
    rcases hfd : f d s with _ | s1
    · rw [hfd] at h; exact absurd h (by simp)
    · rw [hfd] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf _ _ _ hfd
      · exact ih s1 s' h a ha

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

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def good (p a s : ℕ) : Bool := Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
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
def zeroBits (T R O G m : ℕ) : ℕ := Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul m R) T) O) G) G

theorem zeroBits_eq (T R O G m : ℕ) : zeroBits T R O G m = ((((m * R) &&& T) + O) &&& G) ^^^ G := rfl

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
  rw [zeroBits_eq, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a sorted residue tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one to five even entries and an entry divisible
by 8 has a lonely time `s / (8p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 7 → ℕ, (∀ i : Fin 7, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 7, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _ _
  refine ⟨8 * s, fun i => ?_⟩
  have h1 : 8 * s * y i % (8 * p) = 8 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts: levels `2p`, `4p`, `8p` -/

/-- At level `L`, for `y ≡ t (mod p)` and `y ≡ c (mod L)`, the residue of `(Lα + pβ) y` mod `Lp`
lies in `[Lp/8, 7Lp/8]`. -/
def okL (p L α β t c : ℕ) : Bool :=
  Nat.ble (L * p) (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) &&
    Nat.ble (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) (7 * (L * p))

theorem okL_sound (p L K α β y t c : ℕ) (hL : 0 < L) (hLK : L * K = 8)
    (hyt : y % p = t % p) (hyc : y % L = c % L) (h : okL p L α β t c = true) :
    p ≤ K * (L * α + p * β) * y % (8 * p) ∧ K * (L * α + p * β) * y % (8 * p) ≤ 7 * p := by
  simp only [okL, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * t % p) + p * (β * c % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * t % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyt, ← Nat.mul_mod]
  have e2 : p * β * y % (L * p) = p * (β * c % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod, e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  rw [hfin]
  constructor
  · have : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left this hL
  · have : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]; exact h2
    exact Nat.le_of_mul_le_mul_left this hL

/-- The lift bits `b ∈ {0, 1}` (lift `c = u + (L/2) b`) allowed in one slot by the box `(α, β)`. -/
def allow (p L α β t u : ℕ) : ℕ :=
  (bif okL p L α β t u then 1 else 0) + (bif okL p L α β t (u + L / 2) then 2 else 0)

theorem testBit_allow (p L α β t u b : ℕ) (hb : b < 2) :
    (allow p L α β t u).testBit b = okL p L α β t (u + L / 2 * b) := by
  interval_cases b <;> cases h0 : okL p L α β t u <;> cases h1 : okL p L α β t (u + L / 2) <;>
    simp [allow, h0, h1] <;> decide

/-- The box `∏ₖ A_k` over `{0,1}^n` (bit `b` of slot `k` at stride `2^k`), times `acc`. -/
def goB : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc =>
    goB As (2 * st) ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0))

def boxB (As : List ℕ) : ℕ := goB As 1 1

def idxB : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * idxB bs

def allB : List ℕ → List ℕ → Bool
  | A :: As, b :: bs => A.testBit b && allB As bs
  | _, _ => true

theorem step_lt (A acc st : ℕ) (hacc : acc < 2 ^ st) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)) <
      2 ^ (2 * st) := by
  have h1 : (bif A.testBit 0 then acc else 0) < 2 ^ (2 * st) := by
    cases A.testBit 0
    · simp
    · exact lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (bif A.testBit 1 then acc <<< st else 0) < 2 ^ (2 * st) := by
    cases A.testBit 1
    · simp
    · rw [Nat.shiftLeft_eq, show 2 * st = st + st by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos st)
  exact Nat.or_lt_two_pow h1 h2

theorem step_bit (A acc st r b : ℕ) (hacc : acc < 2 ^ st) (hr : r < st) (hb : b < 2) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)).testBit
      (r + st * b) = (A.testBit b && acc.testBit r) := by
  rw [Nat.testBit_or]
  interval_cases b
  · have : (bif A.testBit 1 then acc <<< st else 0).testBit r = false := by
      cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft, show ¬ st ≤ r from by omega]
    rw [Nat.mul_zero, Nat.add_zero, this, Bool.or_false]
    cases A.testBit 0 <;> simp
  · have : (bif A.testBit 0 then acc else 0).testBit (r + st) = false := by
      cases A.testBit 0
      · simp
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hacc
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.mul_one, this, Bool.false_or]
    cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft]

theorem goB_spec : ∀ (As bs : List ℕ) (st acc r : ℕ), As.length = bs.length →
    (∀ b ∈ bs, b < 2) → acc < 2 ^ st → r < st →
    (goB As st acc).testBit (r + st * idxB bs) = (acc.testBit r && allB As bs) := by
  intro As
  induction As with
  | nil =>
    intro bs st acc r hl _ _ _
    cases bs with
    | nil => simp [goB, idxB, allB]
    | cons b bs => simp at hl
  | cons A As ih =>
    intro bs st acc r hl hbs hacc hr
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hb : b < 2 := hbs b (by simp)
      have hidx : r + st * idxB (b :: bs) = (r + st * b) + 2 * st * idxB bs := by
        simp only [idxB]; ring
      have hr' : r + st * b < 2 * st := by
        have : st * b ≤ st * 1 := Nat.mul_le_mul_left st (by omega)
        omega
      rw [goB, hidx, ih bs (2 * st) _ (r + st * b) hl (fun b' hb' => hbs b' (by simp [hb']))
        (step_lt A acc st hacc) hr', step_bit A acc st r b hacc hr hb]
      simp only [allB]
      cases A.testBit b <;> cases acc.testBit r <;> simp

theorem testBit_boxB (As bs : List ℕ) (hl : As.length = bs.length) (hbs : ∀ b ∈ bs, b < 2) :
    (boxB As).testBit (idxB bs) = allB As bs := by
  have := goB_spec As bs 1 1 0 hl hbs (by norm_num) (by norm_num)
  rw [Nat.zero_add, Nat.one_mul] at this
  rw [boxB, this]
  simp

theorem allB_range (A b : ℕ → ℕ) (h : allB ((List.range 7).map A) ((List.range 7).map b) = true) :
    ∀ i < 7, (A i).testBit (b i) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, allB, Bool.and_eq_true] at h
  intro i hi
  interval_cases i <;> simp_all

theorem idxB_range_lt (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) : idxB ((List.range 7).map b) < 128 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, idxB]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  omega

theorem idxB_range_bit (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) :
    (idxB ((List.range 7).map b) >>> i) % 2 = b i := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, idxB, Nat.shiftRight_eq_div_pow]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  interval_cases i <;> simp <;> omega

/-- The boxes listed in `ds`; entry `d` stands for `α = (d - 1) % 128`, `β = (d - 1) / 128`. -/
def masks (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (List.range 7).map (fun i => allow p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i))

def orB (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => boxB (masks p L t u d) ||| ih) ds

theorem testBit_orB {p L : ℕ} {t : List ℕ} {u : ℕ → ℕ} {g : ℕ} :
    ∀ ds : List ℕ, (orB p L t u ds).testBit g = true →
      ∃ d, (boxB (masks p L t u d)).testBit g = true := by
  intro ds
  induction ds with
  | nil => intro h; simp [orB] at h
  | cons d ds ih =>
    intro h
    have h' : (boxB (masks p L t u d) ||| orB p L t u ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨d, h'⟩
    · exact ih h'

/-- A box containing the lift bits `b` makes its time lonely for those lifts in every slot. -/
theorem box_ok {p L : ℕ} {t : List ℕ} {u b : ℕ → ℕ} {d : ℕ} (hb : ∀ i < 7, b i < 2)
    (h : (boxB (masks p L t u d)).testBit (idxB ((List.range 7).map b)) = true) :
    ∀ i < 7, okL p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i + L / 2 * b i) = true := by
  rw [masks, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)] at h
  intro i hi
  rw [← testBit_allow _ _ _ _ _ _ _ (hb i hi)]
  exact allB_range _ _ h i hi

def maskOf (ds : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => (1 <<< (d - 1)) ||| ih) ds

theorem mem_of_maskOf {g : ℕ} : ∀ ds : List ℕ, (maskOf ds).testBit g = true → ∃ d ∈ ds, d - 1 = g := by
  intro ds
  induction ds with
  | nil => intro h; simp [maskOf] at h
  | cons d ds ih =>
    intro h
    have h' : ((1 <<< (d - 1)) ||| maskOf ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · refine ⟨d, by simp, ?_⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h'
      exact of_decide_eq_true h'
    · obtain ⟨d', hd', he⟩ := ih h'
      exact ⟨d', by simp [hd'], he⟩

/-- The lift bits with some slot `u + (L/2) b = 0` (`u i = 0` and `b i = 0`). -/
def zmask (u : ℕ → ℕ) : ℕ :=
  (2 ^ 128 - 1) ^^^ boxB ((List.range 7).map (fun i => bif Nat.beq (u i) 0 then 2 else 3))

theorem testBit_zmask {u b : ℕ → ℕ} (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) (hu : u i = 0)
    (hbi : b i = 0) : (zmask u).testBit (idxB ((List.range 7).map b)) = true := by
  have hlt := idxB_range_lt b hb
  rw [zmask, Nat.testBit_xor, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)]
  have h1 : (2 ^ 128 - 1).testBit (idxB ((List.range 7).map b)) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hlt
  have h2 : allB ((List.range 7).map (fun i => bif Nat.beq (u i) 0 then 2 else 3))
      ((List.range 7).map b) = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have := allB_range _ _ hc i hi
    rw [hu, hbi] at this
    simp at this
  rw [h1, h2]
  rfl

/-- Parity vectors (bit `i` = parity of slot `i`) with one to five even entries. -/
def T2 : ℕ := 170141183460469231713240559637879521000

theorem testBit_T2 : ∀ g < 128,
    1 ≤ (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card →
    (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card ≤ 5 → T2.testBit g = true := by
  decide +kernel

/-- Read 12-bit digits until a zero digit. -/
def readL : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n => bif Nat.beq (n % 4096) 0 then ([], n / 4096) else
      (n % 4096 :: (readL k (n / 4096)).1, (readL k (n / 4096)).2)

/-- Level `8p` for the class `v` mod 4: the boxes cover every lift with a slot `≡ 0 (mod 8)`. -/
def check8 (p : ℕ) (t : List ℕ) (v : ℕ → ℕ) (n : ℕ) : Option ℕ :=
  bif Nat.beq (zmask v &&& orB p 8 t v (readL 128 n).1) (zmask v) then some (readL 128 n).2
  else none

/-- Level `4p` for the parity class `g`; the classes left go to level `8p`. -/
def check4 (p : ℕ) (t : List ℕ) (g n : ℕ) : Option ℕ :=
  let u : ℕ → ℕ := fun i => (g >>> i) % 2
  let b4 := readL 128 n
  let U := zmask u ^^^ (zmask u &&& orB p 4 t u b4.1)
  let vs := readL 130 b4.2
  bif Nat.beq (maskOf vs.1) U then
    forL (fun d m => check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) m) vs.1 vs.2
  else none

/-- Level `2p`; the parity classes left go to level `4p`. -/
def liftCheck (p : ℕ) (t : List ℕ) (n : ℕ) : Bool :=
  let b2 := readL 128 n
  let U := T2 ^^^ (T2 &&& orB p 2 t (fun _ => 0) b2.1)
  let us := readL 130 b2.2
  Nat.beq (maskOf us.1) U && (forL (fun d m => check4 p t (d - 1) m) us.1 us.2).isSome

theorem uncovered {T O g : ℕ} (hT : T.testBit g = true) (hO : O.testBit g = false) :
    (T ^^^ (T &&& O)).testBit g = true := by
  rw [Nat.testBit_xor, Nat.testBit_and, hT, hO]; rfl

theorem Q_of_lift {p : ℕ} {t : List ℕ} {n : ℕ} (hl : liftCheck p t n = true) :
    Q p t := by
  intro y hy h2lo h2hi h8
  let yf : ℕ → ℕ := fun i => if h : i < 7 then y ⟨i, h⟩ else 0
  have hyf : ∀ i : Fin 7, yf i = y i := fun i => by simp [yf, i.isLt]
  -- a lonely time from a box at level L
  have fin : ∀ (L K α β : ℕ), 0 < L → L * K = 8 →
      (∀ i < 7, okL p L α β (t.getD i 0) (yf i % L) = true) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
    intro L K α β hL hLK hok
    refine ⟨K * (L * α + p * β), fun i => ?_⟩
    have := hok i i.isLt
    rw [hyf i] at this
    exact okL_sound p L K α β (y i) (t.getD i 0) (y i % L) hL hLK
      (by rw [← hy i, Nat.mod_mod]) (by rw [Nat.mod_mod]) this
  simp only [liftCheck, Bool.and_eq_true] at hl
  obtain ⟨hU2, hfor2⟩ := hl
  have hU2' := Nat.eq_of_beq_eq_true hU2
  rw [Option.isSome_iff_exists] at hfor2
  obtain ⟨n', hn'⟩ := hfor2
  -- level 2
  let b2 : ℕ → ℕ := fun i => yf i % 2
  have hb2 : ∀ i < 7, b2 i < 2 := fun i _ => Nat.mod_lt _ (by norm_num)
  set g2 := idxB ((List.range 7).map b2) with hg2
  have hbit2 : ∀ i < 7, (g2 >>> i) % 2 = yf i % 2 := fun i hi => idxB_range_bit b2 hb2 i hi
  have hT2 : T2.testBit g2 = true := by
    have hcard : (Finset.univ.filter (fun i : Fin 7 => g2.testBit i = false)).card =
        (Finset.univ.filter (fun i => 2 ∣ y i)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      have := hbit2 i i.isLt
      rw [Nat.shiftRight_eq_div_pow, hyf i] at this
      rw [this, Nat.dvd_iff_mod_eq_zero]
      have := Nat.mod_lt (y i) (show 0 < 2 by norm_num)
      omega
    exact testBit_T2 g2 (idxB_range_lt b2 hb2) (by omega) (by omega)
  by_cases hc2 : (orB p 2 t (fun _ => 0) (readL 128 n).1).testBit g2 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc2
    have := box_ok hb2 hd
    exact fin 2 4 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num)
      (fun i hi => by simpa [b2] using this i hi)
  rw [Bool.not_eq_true] at hc2
  have hin2 := uncovered hT2 hc2
  rw [← hU2'] at hin2
  obtain ⟨du, hdu, hdu'⟩ := mem_of_maskOf _ hin2
  -- level 4 for the parity class g2
  have h4 := forL_sound (P := fun d => ∃ m m', check4 p t (d - 1) m = some m') (fun a s s' hs => ⟨s, s', hs⟩)
    _ _ _ hn' du hdu
  obtain ⟨m, m', hm⟩ := h4
  rw [hdu'] at hm
  simp only [check4] at hm
  set u : ℕ → ℕ := fun i => (g2 >>> i) % 2 with hu
  have hu' : ∀ i < 7, u i = yf i % 2 := fun i hi => hbit2 i hi
  let b4 : ℕ → ℕ := fun i => (yf i % 4) / 2
  have hb4 : ∀ i < 7, b4 i < 2 := fun i _ => by simp only [b4]; omega
  set g4 := idxB ((List.range 7).map b4) with hg4
  obtain ⟨j8, hj8⟩ := h8
  have h8j : yf j8 % 8 = 0 := by rw [hyf j8]; exact Nat.mod_eq_zero_of_dvd hj8
  have hT4 : (zmask u).testBit g4 = true :=
    testBit_zmask hb4 j8 j8.isLt (by rw [hu' j8 j8.isLt]; omega) (by simp only [b4]; omega)
  cases hcb : Nat.beq (maskOf (readL 130 (readL 128 m).2).1)
      (zmask u ^^^ (zmask u &&& orB p 4 t u (readL 128 m).1))
  · rw [hcb, cond_false] at hm; simp at hm
  rw [hcb, cond_true] at hm
  have hU4' := Nat.eq_of_beq_eq_true hcb
  by_cases hc4 : (orB p 4 t u (readL 128 m).1).testBit g4 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc4
    have := box_ok hb4 hd
    refine fin 4 2 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
    have e : u i + 4 / 2 * b4 i = yf i % 4 := by rw [hu' i hi]; simp only [b4]; omega
    rw [← e]; exact this i hi
  rw [Bool.not_eq_true] at hc4
  have hin4 := uncovered hT4 hc4
  rw [← hU4'] at hin4
  obtain ⟨dv, hdv, hdv'⟩ := mem_of_maskOf _ hin4
  -- level 8 for the class v = u + 2 b4
  have h8' := forL_sound (P := fun d => ∃ k k',
      check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) k = some k')
    (fun a s s' hs => ⟨s, s', hs⟩) _ _ _ hm dv hdv
  obtain ⟨k, k', hk⟩ := h8'
  rw [hdv'] at hk
  have hbit4 : ∀ i < 7, (g4 >>> i) % 2 = b4 i := fun i hi => idxB_range_bit b4 hb4 i hi
  set v : ℕ → ℕ := fun i => u i + 2 * ((g4 >>> i) % 2) with hv
  have hv' : ∀ i < 7, v i = yf i % 4 := fun i hi => by
    simp only [hv, hbit4 i hi, hu' i hi, b4]; omega
  let b8 : ℕ → ℕ := fun i => (yf i % 8) / 4
  have hb8 : ∀ i < 7, b8 i < 2 := fun i _ => by simp only [b8]; omega
  have hT8 : (zmask v).testBit (idxB ((List.range 7).map b8)) = true :=
    testBit_zmask hb8 j8 j8.isLt (by rw [hv' j8 j8.isLt]; omega) (by simp only [b8]; omega)
  simp only [check8] at hk
  cases hcb8 : Nat.beq (zmask v &&& orB p 8 t v (readL 128 k).1) (zmask v)
  · rw [hcb8, cond_false] at hk; simp at hk
  have hsub := Nat.eq_of_beq_eq_true hcb8
  have hc8 : (orB p 8 t v (readL 128 k).1).testBit (idxB ((List.range 7).map b8)) = true := by
    have := congrArg (fun z => z.testBit (idxB ((List.range 7).map b8))) hsub
    simp only [Nat.testBit_and, hT8, Bool.true_and] at this
    exact this
  obtain ⟨d, hd⟩ := testBit_orB _ hc8
  have := box_ok hb8 hd
  refine fin 8 1 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
  have e : v i + 8 / 2 * b8 i = yf i % 8 := by rw [hv' i hi]; simp only [b8]; omega
  rw [← e]; exact this i hi

/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftCheck p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a6)`, `lo ≤ a1 < lo + n`, `a6 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m0 := Nat.land (Nat.shiftRight T (Nat.mul B 1)) M
  forUp (fun a1 s =>
    let m1 := Nat.land m0 (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
    forUp (fun a2 s =>
      let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
      forUp (fun a3 s =>
        let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
        forUp (fun a4 s =>
          let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
          forUp (fun a5 s =>
            let K := Nat.shiftRight
              (zeroBits T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
              (Nat.mul B a5)
            bif Nat.beq K 0 then some s else
            forUp (fun a6 s =>
              bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
                liftStep p [1, a1, a2, a3, a4, a5, a6] s
              else some s) (h + 1 - a5) a5 s)
          (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 a6 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 &&&
      row p (p / 2 + 1) a6 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5, a6] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a6)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5 a6, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mainCheck] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5 b6, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ b6 → b6 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5, b6]) ?_ n lo cs cs' h a1 hlo hhi
      h1 a2 a3 a4 a5 a6 h12 h23 h34 h45 h56 h6
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 b6 g12 g23 g34 g45 g56 g6
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ c6 →
      c6 ≤ p / 2 → Q p [1, b1, c2, c3, c4, c5, c6]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega)
      b3 b4 b5 b6 g23 g34 g45 g56 g6
  intro c2 s2 s2' hs2 c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) b1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := Nat.shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, b1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, b1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- `mainCheck` for one value `a1` and `lo2 ≤ a2 < lo2 + n2` (`a1 ≤ lo2`). -/
def mainCheck2 (p a1 lo2 n2 : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m1 := Nat.land (Nat.land (Nat.shiftRight T (Nat.mul B 1)) M)
    (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
  forUp (fun a2 s =>
    let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
    forUp (fun a3 s =>
      let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
      forUp (fun a4 s =>
        let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
        forUp (fun a5 s =>
          let K := Nat.shiftRight
            (zeroBits T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
            (Nat.mul B a5)
          bif Nat.beq K 0 then some s else
          forUp (fun a6 s =>
            bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5, a6] s
            else some s) (h + 1 - a5) a5 s)
        (h + 1 - a4) a4 s)
      (h + 1 - a3) a3 s)
    (h + 1 - a2) a2 s)
  n2 lo2 cs

theorem mainCheck2_sound {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mainCheck2 p a1 lo2 n2 cs = some cs') :
    ∀ a2 a3 a4 a5 a6, lo2 ≤ a2 → a2 < lo2 + n2 → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mainCheck2] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun c2 => a1 ≤ c2 → ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 →
      c5 ≤ c6 → c6 ≤ p / 2 → Q p [1, a1, c2, c3, c4, c5, c6]) ?_ n2 lo2 cs cs' h a2 hlo hhi h12
      a3 a4 a5 a6 h23 h34 h45 h56 h6
  intro c2 s2 s2' hs2 h12' c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, a1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have ha1h : a1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra a1 ha1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) a1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := Nat.shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, a1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, a1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, a1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- The leaf statement for the sorted tuples with `a 1 = a1` and `lo2 ≤ a 2 < lo2 + n2`. -/
theorem leaf2 {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mainCheck2 p a1 lo2 n2 cs = some cs') :
    ∀ a : Fin 7 → ℕ, a 1 = a1 → lo2 ≤ a 2 → a 2 < lo2 + n2 → a 0 = 1 → Monotone a →
      a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a ha1 hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mainCheck2_sound h (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (by rw [← ha1]; exact m 1 2 (by decide))
    (m 2 3 (by decide)) (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  · simp [ha1]
  all_goals rfl

/-- The leaf statement for the sorted tuples with `lo ≤ a 1 < lo + n`. -/
theorem leaf {p lo n : ℕ} {cs cs' : List ℕ} (h : mainCheck p lo n cs = some cs') :
    ∀ a : Fin 7 → ℕ, lo ≤ a 1 → a 1 < lo + n → a 0 = 1 → Monotone a → a 6 ≤ p / 2 →
      ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mainCheck_sound h (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (m 1 2 (by decide)) (m 2 3 (by decide))
    (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  all_goals rfl

-- p = 113, a1 = 4, a2 in [4, 11], 66 certified tuples
theorem c0 : mainCheck2 113 4 4 8
    [0x1a10a108a0000560000850aa0b608e0970b2084094,
    0x18f18600008f08600004e03900019009018808818d08d18508508a00007600009809708c0b20aa08709d094,
    0x1a10a118808818d08d18608608208a0000360000890910b408d09709c094,
    0x0aa0a308e09d097094,
    0x1a10a108b00007600009809708c0b30aa08509d094,
    0x1a10a108b0000360000ab0860980b208d09709c094,
    0x0ab09d0a70880a3097,
    0x0ab09c0890a70a2097,
    0x1a10a108a0000760000aa09708c0a709c0940990b3086,
    0x0860b60aa09e0880940a2097,
    0x0aa09c0a70880a2097,
    0x1a10a108a0000360000aa0850ac0880a209709e094,
    0x0aa0b208d09c097094,
    0x0910a40ae09c094087,
    0x09009c0a4097094085,
    0x09009c0940a4097085,
    0x09109f08a0a60a1097,
    0x09109f0a60880a1099,
    0x09c0940a60a4097085,
    0x09008d09f0a6096094,
    0x0900b70a408b0a7098,
    0x09f0a30a20a1098094,
    0x09008f09f098094093,
    0x09008b0a20a809d097,
    0x09309209c0a70a6088,
    0x0880850a109708e0ac08d0b6084094,
    0x0aa09a0990a1094085,
    0x0a809a0990a20b5086,
    0x0900aa0a108709d08e0980b2084094,
    0x0aa0840980b108e09c097094,
    0x0b30a109808e09d0940a208a0ac0b6095085,
    0x0ab09c0980b208f084094,
    0x0a10ac08e09d0a7097,
    0x0aa0b009e0990850a1094,
    0x0a10ac08e09c097094,
    0x0910960a60b508e09e093097,
    0x0a10ac08e09c0a7097,
    0x0a10ac08f09c0a7097,
    0x0a10ac08e09e0a7097,
    0x0a10ac08e09c097094,
    0x0990a10ac08708d09f094,
    0x0980950850a40a2097,
    0x09009d0950a4097087,
    0x0910a00b20a6086097,
    0x09a0b00880990940a1,
    0x0930a3099087097098,
    0x0970a30950870a2098,
    0x0920910a0097098086,
    0x08f09a0a30990970a1,
    0x0a509009c097085096,
    0x0910a40a508f09d096,
    0x09009d0870a40a5096,
    0x0930960a5094097095086,
    0x09309d087096097094,
    0x0960a209c095094086,
    0x0970930a509e085094,
    0x09208d09c097096094,
    0x09a0980890930a5097,
    0x0940a80a308e09c095,
    0x08c0a909309209b098,
    0x08b09809209009d096,
    0x0b208509809409f0a50aa084,
    0x09c08c0820980970870b20940850a5,
    0x09f0960a1099085094,
    0x09a0a10980b00890a5,
    0x0950a60890960940a3097] = some [] := by
  decide +kernel

-- p = 113, a1 = 4, a2 in [12, 35], 55 certified tuples
theorem c1 : mainCheck2 113 4 12 24
    [0x1870870890b50b000000a00009b0830a50a2098094,
    0x08509609109c098094,
    0x0850a209009c098094,
    0x0990970950a909c094098087,
    0x0a30990870970980a7,
    0x08e0a70920a409109c,
    0x08e09a099098096094,
    0x0950910ad0aa09f087,
    0x09b0990980850930a4,
    0x09f0880980930a50a1,
    0x08d09509209009f0a3,
    0x0b3085098099096095,
    0x0900a80a409a086095,
    0x1920920000570000990960920930970950940a608b086,
    0x09309009f0870960a4095,
    0x09e0a50a4099095087,
    0x0980960a5099087095,
    0x0aa0950a109b098096,
    0x08c09c09509209d099086098,
    0x19e09e00002c0000a60930b108e0860a70a40b409608b,
    0x0940990980930850a4,
    0x0820a40a30980950a2,
    0x0820930970a7095098,
    0x097094085093095096,
    0x0a20960a108a099094,
    0x1a80a800006f0000960b509509a09108608b094,
    0x097096093086095094,
    0x0940a60850950a3093,
    0x0940850900a109c093,
    0x09c09309408b0a1096,
    0x0a40980af093085095097,
    0x0940a70a908f09d096,
    0x0920960a909008f09d,
    0x18c08c0000540000930b60910880a70a10a6,
    0x0880930a409b097099,
    0x0870a209109e097093,
    0x09a09309408b0a1096,
    0x19c09c19b09b1940941930931900900850a500003d0000b20930a109409a0860a6,
    0x0940af0860a4093099,
    0x09309408609608a0a30b50880a6,
    0x0b709209909009a0880a4,
    0x0860940990a90a109d,
    0x0a80a30a109909009d,
    0x0920840b908b09509009d0a3,
    0x0920890960910a209d,
    0x0910a40ac09008f09d,
    0x09c0b40b30b108b0a1,
    0x0a909d08f09a0950930940a10a3,
    0x08b0950930920a309d,
    0x0a809f0930940a1096,
    0x09509209008f09d096,
    0x09e0a309809908a096,
    0x0860920930a209109d,
    0x097094099085098093,
    0x19c09c19209219709718808818708718608600005e0000b908d0850a30a50b00820a1] = some [] := by
  decide +kernel

-- p = 113, a1 = 4, a2 in [36, 56], 4 certified tuples
theorem c2 : mainCheck2 113 4 36 21
    [0x38318328f08f18b00028308338f18f08b00004e01900018508518c08c08719c09c1990991860860000560000b90a90a20850a30980930b3082,
    0x0b90a6089097098093,
    0x09a0850a3098093099,
    0x0930b108808b0a70a30a6] = some [] := by
  decide +kernel

-- p = 113, a1 = 5, a2 in [5, 13], 69 certified tuples
theorem c3 : mainCheck2 113 5 5 9
    [0x09d08609b098094091,
    0x0910900970870a20aa0a609e0850b5084,
    0x0a309709d0b5094085,
    0x09109f08409d09c094,
    0x09909b09d094088091,
    0x09d08609b098094091,
    0x0a70ab0940a309d0a6085097,
    0x0ad09209f0a90910b5086,
    0x09d0a60a4098091085,
    0x0a70b50ad0ab091085,
    0x09b0b208508409e0a6097,
    0x0940a20ad0b60b5086,
    0x0940a209108d0a1099,
    0x0a10b00a60a0090086,
    0x08409009f09809c094,
    0x18508508c00003e0000b608809409709a0b809d0a00aa086,
    0x0a008809b0930900b509808d,
    0x09f08d09909e09c094,
    0x0a008409e09809c094,
    0x09109b0930900a009d0940aa086,
    0x0910a208d09a0900aa,
    0x0a008908809b0930900b409808d,
    0x0a209e09a0900940860aa,
    0x0a008409d09809c094,
    0x0910aa08409d09c094,
    0x09c0b10a70900860aa,
    0x0920970b60870900a20910860aa,
    0x09809c09e08909d093,
    0x0b80b10ad08e08f00000400009c09e0940910a0,
    0x09e0920910aa0a0090084,
    0x0930a20910a1099088,
    0x09809b0940a0085091,
    0x09b09009208709e0a80b4086,
    0x09908509e09f09c094,
    0x0930a108d09a0ab0aa,
    0x09b0a00930850ab091,
    0x0990920aa0a0091088,
    0x09909d0a70b30a0085,
    0x0940870a30910a1099,
    0x19209209309f09c0000450000940aa0990a10970870b3085,
    0x0b509e0a40a6097091084,
    0x0990920b30a0090084,
    0x09d0920aa0a0091086,
    0x0ac08609109b0a9090,
    0x09c0b60a9098091085,
    0x09408609b09709d092,
    0x09c09f09b08c097092,
    0x0b008a09909a0000070000b409408709f09c,
    0x0920b50a409508509d09f,
    0x09c09f08c09509b092,
    0x09b0900a509509d085,
    0x09f08f09609c09e094,
    0x08509f09b0a1098094,
    0x0950900920910a7086,
    0x09808409b093091092,
    0x09809b093091092086,
    0x08b09b0910a20980aa,
    0x0980ab0aa08509409f,
    0x0a20960a609f089094,
    0x0910a009c094084093,
    0x0850940a009609f091,
    0x0930b209c0870a9091,
    0x1830830b00980a500000b0000a209a0ab0930890aa,
    0x0940970920b20aa087,
    0x0920990930aa09f088,
    0x0990920aa0a60a8084,
    0x0940a00850930ab091,
    0x0a009d08d09b098091,
    0x08e0a30a109e098094] = some [] := by
  decide +kernel

-- p = 113, a1 = 5, a2 in [14, 56], 65 certified tuples
theorem c4 : mainCheck2 113 5 14 43
    [0x0990ab0a809b08409f,
    0x0960a90930a8084090,
    0x0b8091095094092085089093,
    0x1980981900901970971910911920921830830990000770000a109109d0940a009c090085089093,
    0x0a90940a709f09b088,
    0x0900a20af0930a0088,
    0x0850920a30950a909008809f,
    0x0900860a0095093091,
    0x0850b80a90a009509109008809f,
    0x0920850a60a00a1098090088093,
    0x0940860a009d095091,
    0x0860a90a309b0a0096091093,
    0x0940a309d095085091,
    0x0940900a0093085091,
    0x0860920b80960910940880ab,
    0x0860940900a009f091,
    0x0a60860a909409b090,
    0x0a909209409f08709a0b3086,
    0x09c0a10910a40950870a9,
    0x0ad08509f0920a90a8,
    0x08209209409e093090,
    0x0950aa08409009e0a8,
    0x09e0a30950890a9091,
    0x09d0910a90870a6094,
    0x0930920ab0870a909f,
    0x0a209508209d09f09308809109c,
    0x0930b30aa09409208709d09f,
    0x0930b309c08e0950a9,
    0x0940920930850ab091,
    0x0930ab09d09209b0950a4085,
    0x0940920850930ab091,
    0x0900aa0950870a909f,
    0x0b509309009c08509d091,
    0x08209309e0aa0a909f,
    0x09b0960ab089094093,
    0x09c0ab08c09509b092,
    0x0a008c09c0a9098093,
    0x0940930910a70a209609b085,
    0x09408509309f0ab0a8,
    0x0a60a409d09a091088090094093084,
    0x0a60850920b309b0a3082090,
    0x09d09309e0a10ad085,
    0x0900850940a0092091,
    0x0a009509109c092090,
    0x0a309f09609c094093,
    0x09e08f09509209c090,
    0x0a60890a909109e090,
    0x0a60a909408509e093,
    0x09008509f0a0092091,
    0x0a109d08d09509b093,
    0x09b09c0a008b098093,
    0x09308909b09209f094,
    0x09909109e087092094,
    0x0930b509709209e087,
    0x0920a3098089094093,
    0x0890ae0910a109509f084093,
    0x0a109a0980890960a409509409c084093,
    0x09f0890910a1098093,
    0x09b0a1098089094093,
    0x09b09c08f098094093,
    0x09f08f0a00a109e098,
    0x0840a60a40930a3098,
    0x0950aa09e0a60a8086,
    0x09609b09309109c084,
    0x0a909208609409e090] = some [] := by
  decide +kernel

-- p = 113, a1 = 6, a2 in [6, 14], 100 certified tuples
theorem c5 : mainCheck2 113 6 6 9
    [0x09409a0a20b7098091085,
    0x09d09b0a90a2098091085,
    0x0a90a209709e09209a086,
    0x09d08609a0980a1094,
    0x08b0870b70900a60aa0a20b6084,
    0x0870a80ae0950900990a20a109a086,
    0x0aa08509a0980990a2,
    0x0a109409708f0a40ac085,
    0x1880880b300006e0000a908408209809709008f0a209a0ac0a4085,
    0x0970af0950aa0a00a1085,
    0x0a409c08c0840aa0910af085094,
    0x0840a40a309a09709e098090094,
    0x0950980ac0a208f097,
    0x0970960ad0aa088091,
    0x0910880940b709a09d0b80a10a408e,
    0x09c09e09709d09409109a086,
    0x09809908b09e0a60a2,
    0x08809a09009e09d094,
    0x09009708509c09e094,
    0x09a0950b4099088091,
    0x0970a509e08b0a70910990900b5085,
    0x09709c099094088091,
    0x19b09b0a800007700009208408309a09e0980940a609d091099090,
    0x09408808209e08b0a60970900aa0910b508e,
    0x0980ad0a7099088091,
    0x0af09009e08b09109d094,
    0x09809e0b80b5088091,
    0x09009e08f09d0950a4,
    0x09009e0a50ad08f0870a4,
    0x09809e0b80b508808e091,
    0x0950b6097086098091,
    0x1a90a900003f0000a009009f0980940ac087084,
    0x09009f0950ac08f097,
    0x09e0af09d0ac095085,
    0x09b0a90a20a40ac086085,
    0x0950ac09808f0ad0a20970a4085,
    0x0970a40ae0af0a7087,
    0x0b409709008f0a50a10a309a09e0960a408d,
    0x0a70950840970b609808d091,
    0x0980950a40a208f097,
    0x09b0950900ac097087,
    0x09909608f0b50870a20ad0a4085,
    0x0900ad09e0950850a4,
    0x09009f09d09508d0a4,
    0x08609c0b509608e0a2097,
    0x09009f09d0950850a4,
    0x09508f08e0a50a209f08d0ac086097,
    0x0900920990a109a085,
    0x0920860a20a109a090,
    0x09c09a09b0b509309809908b083,
    0x0860a2097098093090,
    0x0930a109809a099086,
    0x09509009a099086091,
    0x09b09009909209a086,
    0x09c08d09a09b093091,
    0x0a20a108909a093090,
    0x0970860ae09d0910850a80a1,
    0x090099091085098093,
    0x09108608d0ac0a30850a20b6083098,
    0x0a108a09e09309a098,
    0x09a0850900a30a2091,
    0x0980920850a2097090,
    0x09b0a80910a0097084,
    0x0900a309f09c08d0b1089094,
    0x0b00980940b70840aa09a,
    0x09f09d09b0a6088098,
    0x0920900ab0880a30a0,
    0x08609a09e09b0a90a3,
    0x09109a09809b095085,
    0x0920980900ab09a085,
    0x09409a0ac0a30a0085,
    0x09a09e0a90a0097085,
    0x08409f09a0a009b095,
    0x0980950840900ab09a,
    0x0a209b09a08a095090,
    0x08409d0920910a30a0,
    0x09b0960a108f09a098,
    0x09b09c0a50a308f09a,
    0x0a009a0910900ab099097095084,
    0x09d0880990ab0a7090,
    0x09a09d0920910860a3,
    0x0990920a309708f098,
    0x0920a309e0a209c093097,
    0x09b08b09d0a1094090,
    0x09c0a60990ab098087,
    0x09909708e09b094091,
    0x0900aa0950870a2091,
    0x0930a2099084090091,
    0x0ac0a60880860a3083091098090,
    0x08409909f0a30aa094,
    0x0ab09808a0890870b70990860a40b4083,
    0x0940a00900aa0b40a409a086,
    0x0930a00b408609a0a4,
    0x18608600005600008a0b209d0870a80900a4,
    0x09a09b08b0930900a4,
    0x09b0a008c0930a4098,
    0x0990940a309708f098,
    0x0920980970900ac08f087,
    0x0950900a40a208f097,
    0x0ac09308e0960980920900a409c088097] = some [] := by
  decide +kernel

-- p = 113, a1 = 6, a2 in [15, 56], 119 certified tuples
theorem c6 : mainCheck2 113 6 15 42
    [0x0990ac09b0b80b5086,
    0x09a0990ab0890a20b5082,
    0x0850ab0aa0890a20b50860b4083,
    0x0850ab09c0950a2098,
    0x0930830850890820b40990a20a1090,
    0x09a0930a4097099086,
    0x09309008709a0a4099,
    0x0b10950870980ac0aa0a209a0970860b5082,
    0x0990920ac0980a2086,
    0x0930ac0890820aa0910a2,
    0x09c08a0930a109a0a4,
    0x0b209b09a0900980950860aa,
    0x0820a30a209a09009808e0aa,
    0x0ab09c0890950a2098,
    0x0930ac0aa0870a2091,
    0x0af09309b0a80ad0a2097091086,
    0x09b09908c0930a4091,
    0x09a0ac09c09508e0a2,
    0x09b0990930850a4098,
    0x09308509a0a20830990a4091,
    0x0930970aa08e0a2091,
    0x1ac0ac00005e00009c0ae0950850a40a00900870a9098,
    0x09a0900a30870a2091,
    0x0a909308d0910900860aa0b4082098,
    0x0980b50aa0950a2091090084,
    0x0900a309f0860aa095,
    0x08409b09d0940a0090,
    0x09108409c0a80a009a,
    0x09c0aa0960b4084088090,
    0x0910a10a40a30aa09409a090,
    0x0a109f0920ac08f098,
    0x08409909c09009a093,
    0x0910a109f099095086,
    0x0820aa09a0a20ab099,
    0x0a109e0970ab08509209a098,
    0x0940b40b609a097085,
    0x09809b08a0a60a1099,
    0x09c09e0a608e0a3097,
    0x1a90a90000370000a609f09c09b09609909a097098087084,
    0x0a90b3084099091097,
    0x0a109e0a408c09209a098,
    0x09c0a209e08b0a6097,
    0x1af0af18c08c19609619409409300003f00009909809709b0950900840870a3,
    0x09f0840aa09709d09509008709a,
    0x09f09d08b0a60a3098,
    0x09d094091097098086,
    0x0aa0a009009f09209808f08609a,
    0x09b09609f0a20920aa08f08609a,
    0x09009f09409a08f098,
    0x0aa09f09508f09e0a40a209809208609a,
    0x0a109609909a097098,
    0x0880910a309b096099,
    0x0a30990910850a6097098,
    0x0960a209008409909a,
    0x09e0af09b0920a3085,
    0x0a608509509b08209a0a3090,
    0x09a0930a4097099088,
    0x0900850aa0a00a3091,
    0x19109100003d0000a50a30840910980930aa09709a085,
    0x09808909c09a093090,
    0x0900910ad09a0a4097095088,
    0x09c09809a08d09b093,
    0x0ac0850a309a098090,
    0x0a60a30ab0ad088098,
    0x09e0ae09809308e0aa,
    0x09a09d0930840aa097,
    0x1b30b300003e00009a0930a00990ac0840a5097,
    0x09c0840a30a20a00920950b308e,
    0x09b0a10a30a209109809308a,
    0x0b708409809509b0920860aa,
    0x08c0910ab0a30aa093,
    0x08c0930ab0a30a0091,
    0x08809c0960a30a2097,
    0x0a50a10870a309709a,
    0x0a00950ad0ab09009a097091084,
    0x0970a10ae08b09e093,
    0x0930b10990920a308609a,
    0x0a909c0b008609309108d0b4082098,
    0x1a30a319809819109119009008500007d0000a609d0a40970b509a0a8084,
    0x09b0930a4097099088,
    0x09b0930a4097099086,
    0x09a0930a4097099084,
    0x09009a0a4097099084,
    0x0930a00ab0ad0a2097091086,
    0x0870a10aa0a60a20a4,
    0x09d09009e0a60880a4,
    0x0910a109f099095088,
    0x09c0970ad0ab095086,
    0x09a0ac0950a1099088,
    0x09909f0a008609109e093,
    0x09b09908c09f09d093,
    0x0950ab08f0910a1099,
    0x09908f09f09709b093,
    0x09a08409909f0aa093,
    0x0920900a40a208609a,
    0x0a90a30860970a1090,
    0x09809a0860a40a20b5095097084,
    0x09b09909c095097084,
    0x09909e0920ad0860870a3,
    0x09d0920a30a0091086,
    0x0ad08b0a50a0090091,
    0x0930ab0a30880a0091,
    0x0990960910a208709a,
    0x0a10a20840ac09b0a3085095,
    0x08d09c09d0960a2091,
    0x0920a20ad0b7085098,
    0x0940970990850a4091,
    0x19c09c19209219709718f08f18808818608608400005e0000a908d08508c0910990b40820a1,
    0x1a00a000005600009a0860ac0a20850a30980900b3082,
    0x1a00a000006e0000ae0990900970860b909b082,
    0x08d0b90910900890aa0b4083098,
    0x0a90850a30910a1090,
    0x0a30a9086097098090,
    0x0920ac08e08f091098090,
    0x09e0af0b90a40a3085,
    0x0980990920a30a0086,
    0x0980ab09d0920a3086,
    0x0840990a309f0aa095,
    0x0980b209a0b10b8086085] = some [] := by
  decide +kernel

-- p = 113, a1 = 7, a2 in [7, 17], 44 certified tuples
theorem c7 : mainCheck2 113 7 7 11
    [0x09c09a09709d0920b50a208a,
    0x09409309108a0ac0a50a7085,
    0x0a10a40ac0940b608f087,
    0x0860aa0820a40ac0a5094098092,
    0x0930a50960ac08c0a7,
    0x0930ac0980920af094085,
    0x09809709309e09f09c0a5084,
    0x0860910a509609d094,
    0x09809908508a0910940b7086,
    0x09909209c0b508a08309d,
    0x09909808a09209d09c,
    0x09d09709809e089091,
    0x0a20b70a508509409f,
    0x18408400005e0000ad09d09b0a70940850920a3095,
    0x09608d09809c093097,
    0x0b608a08809909e09c092,
    0x09609c099094088091,
    0x09b0980880900a5094,
    0x08308609709609b0920ae094084,
    0x09809509b09208c097,
    0x09808e09509b097092,
    0x0a20a509e08709f097,
    0x09509709a0a5089091,
    0x09208609009709908309e0a4,
    0x0a509309f0b40850a60ad096087,
    0x0ad08509f0a5096095,
    0x1920920900aa0a800000b00009d09508c0a609e0a4,
    0x09509909e09a092087,
    0x0890950a809a0a109e,
    0x09a0930a4097095086,
    0x0930960a408409f095,
    0x0a60ae09609808209f095,
    0x09109e09408709f09c,
    0x0950920970a608d09c,
    0x08c0a609c0b70970860b1082,
    0x0960b709409c08e09f091,
    0x0850ad09c0a90ae0970860a2,
    0x09709c0870a90930a609509d085,
    0x09709c09b0a709509308e09d0a6,
    0x0950b10960ab082097094,
    0x09208808509c09e0b5082094,
    0x08d0990a109e09c097,
    0x0870960a409d090097,
    0x09609a09208d09d095] = some [] := by
  decide +kernel

-- p = 113, a1 = 7, a2 in [18, 56], 49 certified tuples
theorem c8 : mainCheck2 113 7 18 39
    [0x0900860940950a90960a50b5082,
    0x08c0a70a209609c09f,
    0x0a509b0950af0a0091089,
    0x09308409709409f096,
    0x0910890b40af0a809309608f0a5,
    0x0820a50ad0a4087095096,
    0x0b00a20a40a609a08b09d0b5082,
    0x0960a50940a609809208509509d082,
    0x0a609a08b0a009509d,
    0x0a50920890ad08509809d0a609f090,
    0x0890a60a009d09c09f,
    0x0990970940910b508f08c,
    0x0930ac08e0af09d085095097,
    0x19f09f00003d0000ae0b8097095098089091,
    0x09109d0980ac0a109e094086,
    0x0920900980ae0a608509e0960ad082,
    0x09a09d09c09409908e0850b3082,
    0x08609c0960aa099091,
    0x0a809708808509a0980930a5,
    0x09909409c09a088092,
    0x08b09509009f09b0a30980910a5,
    0x0920a409f084097095,
    0x0940840a20a009e0a609a082,
    0x09e0a909809308e0a5,
    0x0990930ac0a508c094,
    0x09109409e08c09f097,
    0x09108709c09e09409f,
    0x0930a509e08509f097,
    0x09109409e08c09f09c,
    0x0a40980930840a5097,
    0x0af0ae08509d09e084095097,
    0x0930a409d0840a509c,
    0x0940b409a09308c095097,
    0x09109709408709e09f,
    0x09509709a0890a109e,
    0x08b0940b409608f09b091,
    0x09608b09e0a60a50890a8091,
    0x08909509709a09e091,
    0x0970a70ae0a9089091,
    0x08b09509b0980a109e,
    0x0950b909a0a10910b6090089,
    0x0890a30980970b409309608f09e,
    0x0900970a508d0a7096,
    0x0930a409f097095084,
    0x0920ac09f097095086,
    0x1b60b61820821930931920920910a000005b00009009f09a09308e0950a4,
    0x08609b09509c09a092,
    0x08709609e09809309508e0a4,
    0x0970980b208b08309d09c] = some [] := by
  decide +kernel

-- p = 113, a1 = 8, a2 in [8, 19], 48 certified tuples
theorem c9 : mainCheck2 113 8 8 12
    [0x09909609e084098092,
    0x1990990820b309500000700009309a0b509208b0a9,
    0x0a60a409709d092091,
    0x09108b09809309a092,
    0x09108a0a409c0a2092,
    0x09109209908509409a,
    0x09509d093083098092,
    0x09c09109509d09309409208f088,
    0x09f0a209408d099093,
    0x0a9092094098093083,
    0x0a609f09c08d0a0092091,
    0x09f0950930a90980af08c09a0a1,
    0x0850980a009f099092,
    0x09509e0840b00a70860a1,
    0x08409b0930a0097090,
    0x09c0980930af08308b094,
    0x0840a80930a0092094,
    0x0ac0a9094098093083,
    0x09f09209408b09b093,
    0x0ad0980920a90830a8,
    0x0910a10b709209e096086,
    0x09b08c09a0930a70a1,
    0x0860a10a409509d092,
    0x09209a0930910980870820a9,
    0x0910830a10920a80a9,
    0x0970a109d0920b708f087,
    0x0890a509d0920860a10b709608f,
    0x0930b608309a0a8099,
    0x0940980a909a099086,
    0x08209a0a209209b0a7,
    0x08209a09b093098092,
    0x0940830930990920a2,
    0x0820920930980a90a1,
    0x0a50a8084097095090,
    0x0920a90a109a093083,
    0x09c09109a099092085,
    0x09509c09908609b092,
    0x09c09b083093099092,
    0x092085091094093098099,
    0x0a509508809d09b092,
    0x09709c09a099086091,
    0x0a50ac0a909a086091,
    0x0960a10a409708809d,
    0x1a10a10000770000950940b909909108808f09a,
    0x0a409509d08609b092,
    0x0990ac0a0092086091,
    0x0a6095090099092091,
    0x097090084099092091] = some [] := by
  decide +kernel

-- p = 113, a1 = 8, a2 in [20, 56], 33 certified tuples
theorem c10 : mainCheck2 113 8 20 37
    [0x0900920830a20a1093,
    0x0ac09b0920b0093083,
    0x0950840970a109c093,
    0x0ac0a90910a1093083,
    0x0a00a308b0b809a0a808a0b7088,
    0x09f0950930a90980af08509a0a1,
    0x08b0980a00a909609d,
    0x0940850a70960a909d,
    0x0940950b10b809a084,
    0x0830910960920a209e,
    0x09009208d09b0940a1,
    0x09f0940a9084099092,
    0x0910820980af0a9092084099,
    0x09709009209b099084,
    0x0930a10840a809409a,
    0x09c09408b09a093091,
    0x0970a50880a4090092,
    0x09f0980a90a7099086,
    0x0910a60a50840b908609b092,
    0x09509c099092086091,
    0x08709009a093099091,
    0x0a509a09b09c094099092091086,
    0x0940a909c09a09b086,
    0x09408d0930990a90830ae082098,
    0x0960860b909408d0ae082098,
    0x0a009609d0950b90920830a9,
    0x19909919209218c08c18b08b18608608400005e0000ae0850830a90a80b008209b,
    0x0980a90990b70b6083,
    0x0a9092091098093083,
    0x0a9092091098093083,
    0x0a908d0860910990ae08309b,
    0x0960b90860b70910930830a1,
    0x0980a80a00ae091092086] = some [] := by
  decide +kernel

-- p = 113, a1 = 9, a2 in [9, 22], 39 certified tuples
theorem c11 : mainCheck2 113 9 9 14
    [0x09a0920980b00830a5,
    0x0860820b40a80000070000b00aa083096090,
    0x0970830a109a0aa090,
    0x3831833b01b01a30002830832b00b00a300004f0190001910911ad0ad0931820821950951920920000570000980920950970910b00900aa085083,
    0x09309d09a091097083,
    0x1ae0ae19409419309318208219509500006f0000aa09b0a0092098097091083085090,
    0x09408308508b09a0960b1089092,
    0x09108309309b096092,
    0x09b09d0910830a2096,
    0x09a0a90830920a4091,
    0x08409d0a509c09a097,
    0x0a20ae0860a80a409d,
    0x0830970930a70a509e,
    0x09208b0a3097098090,
    0x0b30980920a9083096,
    0x0b409108b0a909e096,
    0x0b409209c08a096090,
    0x09408609b09709d092,
    0x09409b09d084090092,
    0x0990aa0840900960a4,
    0x0940990920840ab0a9,
    0x1b70b700007a00009e09908608a0910a20900b108d,
    0x09a0840900980aa0a9,
    0x09a0b00920850a4091,
    0x19d09d0940950930000430000820910980830a40a30a2,
    0x08209809d09c090097,
    0x08309709309609e09a,
    0x08209d0a50a90a409e,
    0x09a0830a40a309609e,
    0x0830970a00960ab09a,
    0x0830970a009a09609e,
    0x08708300018718300007d01200019709718708718408418308308500006e0000b608709809709309009a096,
    0x09a0850b10a50830a2096,
    0x09a0af09c08a0ab092,
    0x08509609f09409a092,
    0x0940b60b208308b0b5082092,
    0x0a60b50b00a3090083,
    0x0880990a409c092097,
    0x08609f0a909a09c092] = some [] := by
  decide +kernel

-- p = 113, a1 = 9, a2 in [23, 56], 9 certified tuples
theorem c12 : mainCheck2 113 9 23 34
    [0x0ae08a08808d00000600009e0950930a6097,
    0x09909e0b10970a5084,
    0x18b08b08a0830af00000a00009b0820a9091098096,
    0x0910880a6098090096,
    0x08a0940930a509c09a098096,
    0x1a50a500007d00009e0970950b109f0920a60a8084,
    0x0950920ae0a60a4084,
    0x0830a10aa0a609e0a4,
    0x08309309109c09409a] = some [] := by
  decide +kernel

-- p = 113, a1 = 10, a2 in [10, 22], 93 certified tuples
theorem c13 : mainCheck2 113 10 10 13
    [0x0980960a108509409a,
    0x09f0980a70920970aa0a5083,
    0x0940840a709b090095,
    0x0990a709b090095083,
    0x083091092094096093098,
    0x0930840a909c0990970a0090,
    0x09609c093098089094,
    0x0910a309b090095083,
    0x0900a908e09309e0a3,
    0x19209219109109809300000019209219109109809300000b0070000940b20830a509a,
    0x09209809f09409a0830a5,
    0x09809b0ab08f09409f,
    0x0920990b00830a509a,
    0x09c0980830aa09409f,
    0x0a20830960a109409a,
    0x0b00980940b20830a509f,
    0x09809b09209708509409a,
    0x09109c09908509409f,
    0x0920980b00830a509a,
    0x09109209908509409a,
    0x0a20a60a10940b208508a0a5,
    0x0a80920b009809409a0890a5,
    0x1950950af09e09300000700009809c0970940840a509a,
    0x09608709209909409f,
    0x0980960a108f09409a,
    0x0920990b00840aa09f,
    0x0920980840aa09409a,
    0x0980a70b70840a509f,
    0x0b009109908309c0970a508f09409a,
    0x0980960a108f09409a,
    0x09a0a20920970b00840a5,
    0x0980960a10b008508a09a,
    0x0a40b60870a60a00ab09409908a,
    0x09f09a0980a10b00830840a5,
    0x0980a70b20830840a509a,
    0x1880880af09909300000700009809409f09a0a60a1096083,
    0x09109c09908509409a,
    0x09f0920980b00830aa,
    0x0920990b00830aa09a,
    0x09808309b0a109409a,
    0x09a0a70a60940990a40920a0083,
    0x0b00990940b20830aa09a,
    0x09809409c0b60930970830a5,
    0x0850ab0b00990940830a509a,
    0x09a0920980b00830a5,
    0x0920a509908509409a,
    0x0a90a20a709c097096083,
    0x0980a70b20830a509f,
    0x0920a30aa08509409a,
    0x09c0980b00840aa09f,
    0x0920990b00840a509a,
    0x0990960a108509409f,
    0x0980a70b70890aa09a,
    0x0980a70b70890a509f,
    0x09109209908f09409a,
    0x0990a10b00840830a509f,
    0x0aa09a0990a8097095084,
    0x0b80950840970a009f09a,
    0x09409f0a609608e09b,
    0x18408400005c0000ae0880980900940910a3095,
    0x08409c09d0920a30a0,
    0x0ad09f0a5083096095,
    0x0940ab09b08409f095,
    0x1b80b808500007a0000b70a80960a50950920a3090,
    0x09d0a30a608309b095,
    0x0880b009b09409508e0910a3,
    0x0ae0a90a00a80a309408309f,
    0x0820a50b109a083095096,
    0x0960a50a008309b09a,
    0x0a309b0a609408509a,
    0x09609c0ae09f094085,
    0x09a09309808309b0a6,
    0x09509608f0a009009f,
    0x0a60920a30b80b0090083,
    0x19409419009018e08e18608618208218408400005c0000960920950a309108e0900b00a5085,
    0x08209609509009b09a,
    0x0880940920910a30a0,
    0x1840840000580000ad08509809b09f0910a3095,
    0x09208f0aa0a309609b,
    0x18e08e18908918608618408418208208c0000580000920820ae08509f0910a3095,
    0x0850940920910a30a0,
    0x08209609b09a095090,
    0x0990ab08a0aa0a709a,
    0x18e08e1890891840841970971820821860860000580000ad0920980900940910a30ab,
    0x0850940910920a3095,
    0x08409d0920910a3095,
    0x18e08e1890891880881860861840840000300000ad0aa09b0980910920a30ab,
    0x08409d0920910a30a0,
    0x0a30840960a109409a,
    0x0940930a30a508509a,
    0x0980960a109f08f094,
    0x09a0830930980960a1,
    0x0990b10a708e09b0a6] = some [] := by
  decide +kernel

-- p = 113, a1 = 10, a2 in [23, 56], 13 certified tuples
theorem c14 : mainCheck2 113 10 23 34
    [0x0860940ab0a009909609b090,
    0x09708f0a00a709a096,
    0x0950a609a0a8097099086082,
    0x08208a0ae09b09f0950910a3086,
    0x08308509508d0a10a709e0b9084,
    0x08609209309e097090,
    0x0960910a6083093098,
    0x09d0870a20ab0960a7090,
    0x19f09f00005e0000ac0830850a60a50b008209b,
    0x18e08e0000560000ac0a70850b908309b09a0900b1082,
    0x0980ac09f0b70b6083,
    0x0ac0a60a50b009b083,
    0x09d0950920910870a3] = some [] := by
  decide +kernel

-- p = 113, a1 = 11, a2 in [11, 30], 40 certified tuples
theorem c15 : mainCheck2 113 11 11 20
    [0x0920ad0a50910870aa,
    0x0900870b80aa089098094,
    0x0990af0a509b0870aa,
    0x0960970a809808f094,
    0x0910ab0b209d0920a80a0087,
    0x0920a80a50910870a0,
    0x0920b20870950a2098,
    0x08509f09409e099092,
    0x0a209e09a090087095,
    0x0890940a50900aa09e,
    0x09809a09008709509e,
    0x0850900a009409e092,
    0x0a40860960920a3093,
    0x09f09908f094098093,
    0x092094090098096099093,
    0x0ad09b0ae0980950b10830a8,
    0x08309309009a099095,
    0x1a00a009100004f00009909309009608f0a809e,
    0x0930b608309e0a8099,
    0x08309709d0a609409a088095,
    0x0930ac09c09508e0a2,
    0x09008d09c098091095,
    0x1ac0ac00005e0000920830a20930b208e0a9098,
    0x0a909c0ad0b1098083,
    0x09209c09e0b2094083,
    0x09109409808f0930a2096099,
    0x0890a60a00940a3097,
    0x09f0920af0940950890a3,
    0x09409e0ac0a3093083,
    0x08f09b0ac09508909e092,
    0x09109608f0930ad09c08e092,
    0x09009f0b609e08d099,
    0x0900b408908409d09c097,
    0x0920940890b809e08409c,
    0x0a50a20950a3097084,
    0x09b09d0a60aa089093,
    0x09b09609d0ad0890a3,
    0x0960940ac097093084,
    0x0a90a3089094098093,
    0x0900830a40a109e098] = some [] := by
  decide +kernel

-- p = 113, a1 = 11, a2 in [31, 56], 0 certified tuples
theorem c16 : mainCheck2 113 11 31 26
    [] = some [] := by
  decide +kernel

-- p = 113, a1 = 12, a2 in [12, 31], 92 certified tuples
theorem c17 : mainCheck2 113 12 12 20
    [0x09f0a90860a30a6091,
    0x0830aa0ae0950a908c0a4091,
    0x0920900950ae091083,
    0x0a508e09d097092091,
    0x09209d0ae0980970930840a5,
    0x0920910a509009d087,
    0x08809d0860900a70b7097084092,
    0x0880a50900a70aa097087092,
    0x0880980900b10940a50970840a4,
    0x09b0a009308c0a409f,
    0x09609909409f09c088,
    0x09a0980930a0097088,
    0x0ad09f0920a9083096,
    0x0940970920ad0a5087,
    0x0930970ad08608209a0a4,
    0x09309f0ad0840880960a4,
    0x0850930940960910a20820aa,
    0x0a90ae0a00a108209a0a4,
    0x09309708d0aa09f0a9,
    0x09308409709f0aa0a9,
    0x0a509c0950890a909f,
    0x09409709c0ad0aa087,
    0x0930a90a0096091087,
    0x09209a0960a9091087,
    0x0930a50aa0870a9091,
    0x0ad0a20a80a6097091086082,
    0x09b09909308c0a4091,
    0x09a0ac09c08e0950a9,
    0x09b0990980850930a4,
    0x0950ae0830920a4091,
    0x09d0a20870930b20830920a4091,
    0x0900aa0950870a909f,
    0x09a0b70a008c0a4091,
    0x09808e0aa09c0950a9,
    0x0a20aa09e08c09a097,
    0x0820a509a0a809f096,
    0x09909509b09108c097,
    0x09809509b09208c097,
    0x0950960a009f08c097,
    0x0a60a509b0920ad083,
    0x09b08809f0a0092091,
    0x09409709c0ad0850820a5,
    0x09109908509e09f09c,
    0x0910a109909e0a4088,
    0x0930a50960aa0a4088,
    0x09809e0a4091096088,
    0x0a609b09a0a9096083,
    0x0a108f0a60a00a9096,
    0x0940970920ad0850820a5,
    0x08309c0970980940870a80a0,
    0x0900930ad09a0a8088,
    0x09309609b09a08d092,
    0x0900a209809d08d092,
    0x0a30a90980930890a5,
    0x0920a80890a209d09b,
    0x09409709c0b208f0820a5,
    0x0940970920b70aa087,
    0x0ae0980940a90970920b709609b085082,
    0x09d0970920b20a0091087,
    0x09709809a0a909408508a0a5,
    0x0940970920ad0a5087,
    0x0940970920ad0aa087,
    0x1940940930000730000a60a109409a0920970a20820ad0870a5,
    0x0980a00a109908f094,
    0x0990ae0980940890a90a5,
    0x0990930aa08c09f097,
    0x09108809909e09a097,
    0x0980a50930aa09708709c09a,
    0x0980890a509e09a097,
    0x0a40980930840a5097,
    0x0980aa09e08709f097,
    0x09509e09300004300009809d0aa08709a097,
    0x09109709909e0a4088,
    0x0980b009a08709f0a60a1091,
    0x08409a0980960940a0,
    0x0b909a0a00a209d0960910a5087,
    0x09309c0a40870a5091,
    0x0990930b809f08c097,
    0x0a509c0b30ae09a097091084,
    0x08609c09809a093091,
    0x0950970a009608d091,
    0x0a10aa0a609a0a8084,
    0x09b0970990a60a4088,
    0x0990970950920ae0860820a4,
    0x0930a50aa09a0a4084,
    0x0990900a609a0a4084,
    0x09c0ad09f0920aa097091088,
    0x0830a10aa0a20a60a4,
    0x0900b90aa09808c0a709b,
    0x0b90a20990830a809f0920b7095097084,
    0x09b09909c095097084,
    0x09508909a0a00a9096] = some [] := by
  decide +kernel

-- p = 113, a1 = 12, a2 in [32, 56], 7 certified tuples
theorem c18 : mainCheck2 113 12 32 25
    [0x0820910970a50aa0a4,
    0x0a209109b0ae0870b8096095085,
    0x19c09c00005e0000830a908c0910960b708209b,
    0x0b90980950880a4092097,
    0x09b0a909c0b70b3083,
    0x0910960b40b909b083,
    0x0aa0960870850a90830920ae09109b084] = some [] := by
  decide +kernel

-- p = 113, a1 = 13, a2 in [13, 45], 79 certified tuples
theorem c19 : mainCheck2 113 13 13 33
    [0x09d0950aa0a7090094083,
    0x0990930a70b3098094087,
    0x0a70950a10b3098094083,
    0x0930900b30950990b4088084,
    0x0900ab09709b098083,
    0x0a90ac094098090083,
    0x0a108509f09a09d095,
    0x09a0990a109d095083,
    0x0a609409108709209d095,
    0x09b09809108209d09208e0950b4083,
    0x08309d0b3098096082099095,
    0x0a60930a80a40900b3086082095,
    0x09309009e0b4084088095,
    0x09209d0a6083098095,
    0x0850990930ab091095,
    0x09209d0a7083090091095,
    0x0a709f08509a09d095,
    0x0950940b809308c0ab,
    0x0990980a909a08c09d,
    0x0900a2095098091083,
    0x09608e09b095098091,
    0x09e0ae0830980aa0a6,
    0x09509409908c0ab0a6,
    0x0a50aa0950870a2091,
    0x0970b40a309508e09c0a6,
    0x09309e0910830a2095,
    0x08d09409f0a209609b,
    0x0900aa0870950a2098,
    0x0980990b109708e09b,
    0x08309209d098095091,
    0x0b308b0b80b400000a0000a609309d095091,
    0x09509409908c0ab091,
    0x0920b70ab09508c09d0a6,
    0x0900830aa0950a2091,
    0x09e0aa0870950a2091,
    0x0aa0a20a408509b09509908709d091,
    0x0820900aa0980950a2,
    0x0a009608d09b098091,
    0x0860a809b090095091,
    0x0a70a309809709c0950910a2,
    0x08d09909209d09f09609109b0a6,
    0x0910950a90930920b3083,
    0x0880a30a2098095091,
    0x0960940a90a208e09b,
    0x09708d09b095098091,
    0x0840950960930a109d,
    0x0850950a20a009a09908809e,
    0x0820950910940a5099,
    0x0930b80830af09808c0950a6,
    0x0850980a60a009f092,
    0x0a509708e09209109d,
    0x0a60ae0b80b3090083,
    0x08d0b90a90000070000a60ae09109e090083,
    0x18708700005600008e0ae0a80830980930a5,
    0x0990a60a80ad0850820a5,
    0x09f09709208809d0a5,
    0x0ae09e09c09808d092094097093090,
    0x0970a809b08309d095,
    0x0930b80900ab095088,
    0x09e0a909808e0930a5,
    0x09f09d0930840aa0a1,
    0x0930ae0980840aa0a1,
    0x09e09a09f09c09d0970930840a5,
    0x09f08309d0930aa0a6,
    0x0a90980930840a50a1,
    0x0af0ae08709d09e0840950a1,
    0x0930ae09d0a60840a5,
    0x0b109208e091097094095093,
    0x09208409909509e094,
    0x1aa0aa09600002f0000a509f09309508809909e,
    0x09409109f08509e092,
    0x0970900a609209d084,
    0x0920950940900a10aa084,
    0x09e0900af0a70a60aa0a3095084,
    0x0970af0aa0a3095084,
    0x0970940930a40900af095084,
    0x0940930b80900ab095088,
    0x1900900a500003d0000930910b309d09409a0840a6,
    0x0ac0880a6094098090] = some [] := by
  decide +kernel

-- p = 113, a1 = 13, a2 in [46, 56], 0 certified tuples
theorem c20 : mainCheck2 113 13 46 11
    [] = some [] := by
  decide +kernel

-- p = 113, a1 in [14, 14], 75 certified tuples
theorem c21 : mainCheck 113 14 1
    [0x0930ae0a809d0b1086082,
    0x0950b40860a80b109d082,
    0x0820b50880940a709b0950b1087,
    0x09408c09b0a70a50a9,
    0x09209b0900b40830a8,
    0x09b09309d0970a90ac08c088,
    0x0a709d0b10b30930880ac09f08c,
    0x1840840b50000500000890870850a50b30880820a709b0b7095092,
    0x0940880ad08409709d0b10a4087,
    0x0a109b0ab0a308c0a7,
    0x0980b10b00a80ac087,
    0x0940950aa09309f09008c,
    0x09d0960b2094084090,
    0x0950b30860830a809e0a1,
    0x09209309f0950990840880a4,
    0x0830aa0a509f09e0a10a4,
    0x0940a30a108409b09f,
    0x0aa09009f0b30860820950990a4,
    0x0a30ad0930990a4084090,
    0x0950960b20a8084090,
    0x18408400002e0000a409b0850840a80900ac09e0a9087,
    0x09b09d0830a90a80980a4,
    0x0960830a40a509d0a1,
    0x0a00ac08309c0b1098095082,
    0x0a609f0830980b1095082,
    0x0b00870a60b309a08f094,
    0x08c09309c0b70970860b1082,
    0x0920930a008c09009f,
    0x0820940a70980930a4,
    0x0940a008c0930a409f,
    0x0a909c0b40b0098083,
    0x08209009f09409b0a3,
    0x08c09d0910a309b09c,
    0x09b0900ab097094083,
    0x09209c0a40b8094083,
    0x0970af0a709608209c09f,
    0x08d0930a509909c09b,
    0x09408f09309f0ab0a8,
    0x0970a60820960b1083098,
    0x09209308309809b097,
    0x0950a60ac0a9097088,
    0x0860930980a60a0091,
    0x0ac0a009b0a3090083,
    0x09c0a008b098093090,
    0x0940ac0a3098090083,
    0x09a0930b40b7088098,
    0x0990900880a409c094,
    0x09009709f0ab0a90a4,
    0x09c08409609b0ac0900980a9085,
    0x09b09009808c094093,
    0x0820a009b0b80a708409c,
    0x0950910930b308b08f0a8,
    0x09508d0a109b093098,
    0x0a908b0a3094098093,
    0x0a309009c083097093,
    0x0940a30a109f08409b,
    0x0a309109309f0a809b,
    0x0a90880a309709b090,
    0x09b09908b09c0a0097,
    0x19c09c00005e0000a90830850a30a80b008209b,
    0x09108b0980830a00a809b0b0082,
    0x0a40a309709308309b,
    0x0970af09509209c0aa08d,
    0x0980ac09c0b70b3083,
    0x0970880950930a3099,
    0x0a90a309709b093083,
    0x0920ac097098093083,
    0x0a90a309709b090083,
    0x0a30860a9097098090,
    0x0860820ac092083094098090,
    0x0950ac0a90a3093083,
    0x0900b40a309308b0b909b083,
    0x08209009f0940a4093,
    0x09908c094090098093,
    0x09d0970910ab098083] = some [] := by
  decide +kernel

end LR8

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 12 with hd | hd
      · exact LR8.leaf2 LR8.c0 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 36 with hd | hd
      · exact LR8.leaf2 LR8.c1 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c2 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 15 with hd | hd
      · exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · have ha1 : a 1 = 7 := by omega
      rcases Nat.lt_or_ge (a 2) 18 with hd | hd
      · exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 9 with hc | hc
    · have ha1 : a 1 = 8 := by omega
      rcases Nat.lt_or_ge (a 2) 20 with hd | hd
      · exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · have ha1 : a 1 = 9 := by omega
      rcases Nat.lt_or_ge (a 2) 23 with hd | hd
      · exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · have ha1 : a 1 = 10 := by omega
      rcases Nat.lt_or_ge (a 2) 23 with hd | hd
      · exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c14 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · have ha1 : a 1 = 11 := by omega
      rcases Nat.lt_or_ge (a 2) 31 with hd | hd
      · exact LR8.leaf2 LR8.c15 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c16 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · have ha1 : a 1 = 12 := by omega
      rcases Nat.lt_or_ge (a 2) 32 with hd | hd
      · exact LR8.leaf2 LR8.c17 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c18 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · have ha1 : a 1 = 13 := by omega
      rcases Nat.lt_or_ge (a 2) 46 with hd | hd
      · exact LR8.leaf2 LR8.c19 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c20 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
