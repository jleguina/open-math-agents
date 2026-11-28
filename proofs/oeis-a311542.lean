import OMAStatements.S_oeis_a311542

namespace OMA.S_oeis_a311542






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 10

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 590701172872
  | 1 => 590987429751
  | 2 => 449575556676
  | 3 => 522572105301
  | 4 => 517990881126
  | 5 => 444691294326
  | 6 => 517704620151
  | 7 => 668868244822
  | 8 => 595871692101
  | 9 => 522858366276
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 10) : ℤ := tget 371694741605 4 8 i.val

def Bc (i : Fin 10) : ℤ := tget 737873908805 4 8 i.val

def Cc (s : Fin 10) (i : Fin 10) : ℤ := tget (CcT s.val) 4 8 i.val

/-- The potential t at v. -/
def pot (v : V) (i : Fin 10) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 10) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩

/-- The level of class s beyond which the far argument runs (the near box of class s covers the rest). -/
def R0N (s : Fin 10) : ℕ := tgetN 871001397675 4 s.val

def R0c (s : Fin 10) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
here all of them. -/
def repB (s : Fin 10) (t : Fin 10) : Bool := decide (tgetN 1267650600228229401496703205375 1 (s.val * 10 + t.val) = 1)

def repC (s : Fin 10) : Bool := decide (tgetN 1023 1 s.val = 1)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 10 × Fin 10 × ℤ × ℤ) (j : Fin 10) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 10 × Fin 10 × ℤ × ℤ) (j : Fin 10) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 10) (a1 b1 a2 b2 a3 b3 i0 : Fin 10) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- The neighbor slots of potential t: slots 0 and 1 on the side of the previous potentials and
slots 2 and 3 on the side of the next ones, nearest first; unused slots hold t itself. -/
def nb (t : Fin 10) (k : Fin 4) : Fin 10 :=
  ⟨(tget 825496364750223879328017494777994392052920484105 4 0 (t.val * 4 + k.val)).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 10) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 10) : Bool := decide (tget 883 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 10) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 10 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 10) (f : ℕ) : ℤ := tget 2592948070776861252424639715251981898233631487509193447781598679481975888629204697720892969043618004449931710645859314922308668686754550300107815525161714854333396193957842025449520125762367886413295409619771315282805442053180237362371162353472042457500929924057633408811366397548811718245572541041393095496602362024328013293735114296756262628769259324291932992703086747995214552647416383873336310565091198791597617041334387288467715967832805482958160481861881377352620821257201849448492082502974600791167960029679603947403307582951291313938449236760160107591123552503022452423895387555399033619403191340057530991900514656873133289263581391198567365377648237766562149393459755372525992012181841451983890482503243724235458834102652441591131274312906668730424402443840100281724360163303099055157404810935348966307631648581492686088811602080198322825407974214305315937101293844613186327882257948721474964826477848213540363974940686767250359338648681042367853057902063478091139933522654795062089821633630961149214973978774159246417168169735366216921776545016494349503456464331265278085152 6 32 ((t.val * 10 + j.val) * 6 + f)

def fk1 (t j : Fin 10) : Fin 10 := ⟨(fd t j 0).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

def fk2 (t j : Fin 10) : Fin 10 := ⟨(fd t j 1).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

/-- The x and y parts of the far certificate of (t, j) cancel. -/
def farXY (t j : Fin 10) : Bool :=
  decide (0 ≤ fd t j 2 ∧ 0 ≤ fd t j 3 ∧ 0 ≤ fd t j 5 ∧ 0 ≤ fd t j 4 ∧
    fd t j 2 * (Ac (fk1 t j) - Ac t) + fd t j 3 * (Ac (fk2 t j) - Ac t) + fd t j 5 * (Ac t - Ac j) -
      fd t j 4 * Ac t = 0 ∧
    fd t j 2 * (Bc (fk1 t j) - Bc t) + fd t j 3 * (Bc (fk2 t j) - Bc t) + fd t j 5 * (Bc t - Bc j) -
      fd t j 4 * Bc t = 0)

/-- The constants of the far certificate of (t, j) at class s add up to a positive number. -/
def farC (s : Fin 10) (t j : Fin 10) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 10) : Bool :=
  (List.finRange 10).all fun j => !nonadj t j || (farXY t j && (List.finRange 10).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 10) (t j : Fin 10) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) t) (hF : R0c s < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) t + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 t j) t (fk2 t j) t t j t 0 0 1 (R0c s + 1) (fd t j 2) (fd t j 3) (fd t j 5) (fd t j 4)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

/-- Certificates of the side facts, the same for every class: for a facet t, entry i of t, for the
slots (0, 2), (0, 3), (1, 2), (1, 3), has fields k, mk, mL, mR, m0 for the facts pot k ≤ pot t,
pot t ≤ pot (left slot) + 1, pot t ≤ pot (right slot) + 1 and R0c s + 1 ≤ pot t. -/
def sd (t : Fin 10) (i f : ℕ) : ℤ := tget 5530367004832347462959658987798175515821050800370152204369670282307195047954626272729848600574467003280952563862602813461482637935477376897015836867872996951985942417457313937090878127617941464635847244518811317633303885920201096626690400334508537210581891511056522368119834163841370490658398626896400 5 16 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 10) (i : ℕ) : Fin 10 := ⟨(sd t i 0).toNat % 10, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 10) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 10) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 10).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 10).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 10) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 10 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 224486627706202169740250373910847275581923948298240 4 p

def tgtv (p : ℕ) : ℕ := tgetN 197777491903022090138623668291703714542891969836625 4 p

def tgtF (p : ℕ) : Fin 10 := ⟨tgtv p % 10, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 201005191853901903088696731822502332504586854107256 4 8 p

def dyv (p : ℕ) : ℤ := tget 199635034156358157014005672371122461911296489584776 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 10) : ℕ := tgetN 32237005448223542270014292803038373697087633288596345850707151080118141645480035694881784069580284500109709535752347528154228461448798332124622523952826731635149734698870880812256627719850892284041830576713502971671798687354762695979813334785117134524845033558514436885464742474242687492154291593891142968815154122754102507160441888174641605627649291904735739669723069490830871643095922958807301206623752394221056508041975059089347271540560911046670115368337678688993019736047658917219111264531699245545335 4 (p * 10 + j.val)

def dlv (p : ℕ) (j : Fin 10) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 10 × Fin 10 × ℤ × ℤ) → ℕ → Bool
  | [], _ => true
  | e :: l, p => decide (srcv p = e.1.val ∧ tgtv p = e.2.1.val ∧ dxv p = e.2.2.1 ∧ dyv p = e.2.2.2 ∧
        (e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1)) &&
      ((List.finRange 10).all fun j => decide (dlv p j = dl e j ∧ dl e j ≤ 1 ∧ -dl e j ≤ 1)) && dlOKl l (p + 1)

/-- The edge tables agree with E. -/
def dlOK : Bool := dlOKl E 0

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

/-- The pattern (c0, c1, c2, c3) of slack classes of the slots of t can occur beyond R0c: unused
slots have class 0, and a facet has no slot on each side of class at most 1. -/
def padOK (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  (real t 0 || decide (c0 = 0)) && (real t 1 || decide (c1 = 0)) && (real t 2 || decide (c2 = 0)) &&
    (real t 3 || decide (c3 = 0))

def closeL (t : Fin 10) (c0 c1 : ℕ) : Bool := (real t 0 && decide (c0 ≤ 1)) || (real t 1 && decide (c1 ≤ 1))

def closeR (t : Fin 10) (c2 c3 : ℕ) : Bool := (real t 2 && decide (c2 ≤ 1)) || (real t 3 && decide (c3 ≤ 1))

def adm (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  padOK t c0 c1 c2 c3 && (!facetB t || !closeL t c0 c1 || !closeR t c2 c3)

/-- Descent rules beyond F = R0c s, one word of 32 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (6), k1, k2, k3 (2 each), m1, m2, m3
(5 each, stored as value + 16), l0 (3). -/
def ruleT (s : ℕ) : ℕ :=
  match s with
  | 0 => 113022903001458615098184158634437542476825008271811116919538716321129469761098298255794259867631628882340148940356824962682845894083278535967821577149632843104582207738214870363786891475007986604175568204626180209493610278016221556373366238993917880907109588369518338475109441825333880070852166172565303091939771531801237500879628681973024232071955153161744810523597918661823782079619054065857319505666502515512359359816391763338235697454334601005402700411300131063970530795384279633149121778125630405784541152949823086308781868712694076677436316638236213728009301378570423763393150403292829057024
  | 1 => 113022909527826018460240398815459532220987091127640121235573948880729118478635067304617917008215452617619374899863895873494521145654872247328741602015543245360065541725479489920723527194802768805035686135464602440759936673053516795221841121145890225832261725330188104581740399331622978418857652215895280429367816518497322169164939975591891626226773803278465807214973571008742034963403589537043293204892760991092907053329554170176953425506021047550809369225125714712539135542607318130843518439254724367284030510244094970045050221014157310593685268643675457303351427198168172491320923031322440761368
  | 2 => 113022912791009720141268518905970527096285880693594127812725746691058649075566636799312240688587736469658916926755575730510162743227057143670559220905269971807075101000635242162695560814081671935732591605621265253932877708124999599535115653930416553038363938319520732112451690701476868296879937211038554793274031316859187420136373958242486060195156009346732110016482269392732936740928223455341801947690940231662850918785785470104149656607216333222804115347540766680935225922402087955779944323711538832755927013018230472761252389130845443042534581113162467453686509984135185887316719363520028999720
  | 3 => 113022919317377123503324759086992516837230215411383627709626797720128591554940220877853402719091188220543942777865943625849437519643783971344883512606642097328968149172538706221864047999175987873985471622713936924804137629917017864860860947856324672851144571219954253441217487050467268159599756544552581130701847112805610975093428084747943098439018227022521863324461651652822374761525651223051468670750148268864503922244018634863112668539443066438156526442872698419957716779443417141512811304597002874524959588996959606557016745834939688523019119359061665085719312923208796070851264347119099838512
  | 4 => 113022929106928228546409119358525501456691087785218463526210016914558557147594092552145608814024366187351773449071012046894114483826897459439313890992922969202689561519169309923055517685995450529470211654649233370358960685559000854949264292256195839355227586480720357115405085141966027010155368238622513965662483810308180356186405319550683775898274997501909156890651955954044086626210389440175713497378117232018646773506933097901512077714277287847160155587460400042253736399926889924926982373147813190558851949777483681824761518796744278238051447233808204481401034505159384889195516381270649339972
  | 5 => 113022932370111930227437239714382810657413195087253568810159088448218376874400492313523074116545732577055420370148992188396050972083574403371306835458107398154915755971204537096212455060948053589300447235713456607807708236512837194632401868530142700014688067678348622902641710102486185145234801875267678092271539724606409447483702093890899653970359491988604958305088563150971023704711213711327435394843854516050695825195140989527745886233451314935406983635740792335412620515179230117850433861092916018838919777712370910408869935705264151290577479713658627051678736220510869464442413519265885061200
  | 6 => 113022943791254886111035659765824978377838026120742393894758919818627274245703104810942116996280527227849633534129621620599324957984542124410476415792155978665547061324024460008979782785427979027122478482753119884053453976055549014898816610013114900673963087389162176669739148383406450868982472631130126095579518922479062054752720926967535760779165221116930094749571870838937637956842692941710611934186290027939781052607048774488346915151776163535661193925220226405208778054788103279186262711435235422995369546680183670070753558386421692951765404166620907936031373707160939685446780918059566891112
  | 7 => 113022950317622289473091899946846968122000108976571398209677771931455585879563699103225567831999312187197506046311444725661879363919526601051035929839510729227812395308947922365023064462464159922158851364918114622479681379101660119907428720246949882281376755444360191431235367665545630867352232116182404901370826615192150980515198207525246291838847350786985984257897726018224707383191761804119896435454963012440116650157180245363213370621139050910661304120625630033563836766683902513105519171099743462907901610112572615029252479900971418744042117716034227590777983477593113136984780947244791890036
  | 8 => 113022953580805991154120020037357962994081150418870352891792912010676511438492079339673934741682771671367030104733167796129822237979167951173719652650785993030118722826053814397787380699821044031245096751194090603066600258009042531392176043715013730271070634789844651207308051243874180474637464316932200105910970104062453312436533417768883289776564417274108117779542685738964994319282356332360313380702021879065375735140462913578400735928685197700988351220888890369700190866156451132015672753949653416786573220478407941441299844499568430000926187484048543652574197795992068435709036848584585379976
  | 9 => 113022960107173394516176260218379952738243233274699357207828144570276160156028848388497591882266595406648547639736815261396500297055557198224314434129185249875326917485509794071764658156021059093189497396259867390307124837888932709054470375907880578871731534792632460924452874120367596691372090164009334117117132737048175735946656761723058225261258684054360688122308697477954477100102496195122334953622387688867339946889034097548832680756257530056897003820901548310011793077255123188044698893191165398304973031953843130858617923620465125391414863703020484807488404892361699574383758444713000304796
  | _ => 0

def rword (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN (ruleT s.val) 32 (Nat.add (tgetN 1041649177077784896 6 t.val) (tgetN 322575460059966508561762482396552517479486814299071266810360780372062002754845725830683566077757840618541699184625997433937528987735677533277846556966820356782812556689267581252571364836972904518326479089365985338373831476350879045137068195166400031178475053703439978002433818620207972152001640796560702954306937319530489646709462017514316794459114356270688558025021492065677442612878741441259955900264487840270392651978639645513754641030796226384783451754174317132848270958382329563155243773735229127391423896992569283661872269680434935999982894661469812480817383309998566559741061732600490355396555928640008155432855816650522270373407821380818966453445149467884358226486288296998446621156964641064004935298857346659860710214414265984432812829363479363822537015782048546132624101487897098154574200135819083303091481516923224068395058627120920748378796009204221362111705525817221119737011792730220658688 4
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 6

def rsl (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 8 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 14 (Nat.mul 5 i)) 5) 16

def rl0 (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 29 3)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 10) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 10) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 10) (t : Fin 10) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 42 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
    decide (0 ≤ rl0 s t c0 c1 c2 c3 ∧
      (rm s t c0 c1 c2 c3 0 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1) ∧ (rm s t c0 c1 c2 c3 1 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) ≤ 1) ∧
      (rm s t c0 c1 c2 c3 2 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) ≤ 1) ∧
      rm s t c0 c1 c2 c3 0 * dA t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dA t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dA t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Ac t = 0 ∧
      rm s t c0 c1 c2 c3 0 * dB t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dB t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dB t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Bc t = 0 ∧
      0 < rm s t c0 c1 c2 c3 0 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0)) +
        rm s t c0 c1 c2 c3 1 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 1)) +
        rm s t c0 c1 c2 c3 2 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 2)) + rl0 s t c0 c1 c2 c3 * (R0c s + 1 - Cc s t))

/-- Kind 2: the line of slot k1 has no lattice points. -/
def ok2 (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 10) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 10).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

/-- The side certificates and the edge tables. The kernel decisions are definitions, which the
elaborator checks one after another, and the large ones come in pieces (one per potential or class):
as theorems they run in parallel and their memory adds up. -/
def tables_ok_dec : PLift (sidesOK = true ∧ dlOK = true) := ⟨by
  decide +kernel⟩

theorem tables_ok : sidesOK = true ∧ dlOK = true := tables_ok_dec.down

def farsOK0_dec : PLift (farsOK 0 = true) := ⟨by
  decide +kernel⟩

def farsOK1_dec : PLift (farsOK 1 = true) := ⟨by
  decide +kernel⟩

def farsOK2_dec : PLift (farsOK 2 = true) := ⟨by
  decide +kernel⟩

def farsOK3_dec : PLift (farsOK 3 = true) := ⟨by
  decide +kernel⟩

def farsOK4_dec : PLift (farsOK 4 = true) := ⟨by
  decide +kernel⟩

def farsOK5_dec : PLift (farsOK 5 = true) := ⟨by
  decide +kernel⟩

def farsOK6_dec : PLift (farsOK 6 = true) := ⟨by
  decide +kernel⟩

def farsOK7_dec : PLift (farsOK 7 = true) := ⟨by
  decide +kernel⟩

def farsOK8_dec : PLift (farsOK 8 = true) := ⟨by
  decide +kernel⟩

def farsOK9_dec : PLift (farsOK 9 = true) := ⟨by
  decide +kernel⟩

theorem farsOK_all (k : Fin 10) : farsOK k = true := by
  fin_cases k
  exacts [farsOK0_dec.down, farsOK1_dec.down, farsOK2_dec.down, farsOK3_dec.down, farsOK4_dec.down, farsOK5_dec.down, farsOK6_dec.down, farsOK7_dec.down, farsOK8_dec.down, farsOK9_dec.down]

def rulesOK0_dec : PLift (rulesOK 0 = true) := ⟨by
  decide +kernel⟩

def rulesOK1_dec : PLift (rulesOK 1 = true) := ⟨by
  decide +kernel⟩

def rulesOK2_dec : PLift (rulesOK 2 = true) := ⟨by
  decide +kernel⟩

def rulesOK3_dec : PLift (rulesOK 3 = true) := ⟨by
  decide +kernel⟩

def rulesOK4_dec : PLift (rulesOK 4 = true) := ⟨by
  decide +kernel⟩

def rulesOK5_dec : PLift (rulesOK 5 = true) := ⟨by
  decide +kernel⟩

def rulesOK6_dec : PLift (rulesOK 6 = true) := ⟨by
  decide +kernel⟩

def rulesOK7_dec : PLift (rulesOK 7 = true) := ⟨by
  decide +kernel⟩

def rulesOK8_dec : PLift (rulesOK 8 = true) := ⟨by
  decide +kernel⟩

def rulesOK9_dec : PLift (rulesOK 9 = true) := ⟨by
  decide +kernel⟩

theorem rulesOK_all (k : Fin 10) : rulesOK k = true := by
  fin_cases k
  exacts [rulesOK0_dec.down, rulesOK1_dec.down, rulesOK2_dec.down, rulesOK3_dec.down, rulesOK4_dec.down, rulesOK5_dec.down, rulesOK6_dec.down, rulesOK7_dec.down, rulesOK8_dec.down, rulesOK9_dec.down]

theorem far_ok (s : Fin 10) (t j : Fin 10) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
    farXY t j = true ∧ farC s t j = true := by
  have h := farsOK_all t
  unfold farsOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have hn : nonadj t j = true := by simp [nonadj, hjt, hjn]
  have h' := h j
  rw [hn] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h'
  have h2 := h'.2 s
  rw [hrep] at h2
  exact ⟨h'.1, by simpa using h2⟩

theorem side_ok (s : Fin 10) (t : Fin 10) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
    (hi : (kl = 0 ∧ kr = 2 ∧ i = 0) ∨ (kl = 0 ∧ kr = 3 ∧ i = 1) ∨ (kl = 1 ∧ kr = 2 ∧ i = 2) ∨
      (kl = 1 ∧ kr = 3 ∧ i = 3))
    (hl : real t kl = true) (hr : real t kr = true) : sideXY t kl kr i = true ∧ sideC s t kl kr i = true := by
  have h := tables_ok.1
  unfold sidesOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have h' := h t
  rw [hsp] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  have key : sideOK t kl kr i = true := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h'.1.1.1
    · exact h'.1.1.2
    · exact h'.1.2
    · exact h'.2
  unfold sideOK at key
  rw [hl, hr] at key
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at key
  have h2 := key.2 s
  rw [hrep] at h2
  exact ⟨key.1, by simpa using h2⟩

theorem rule_ok (s : Fin 10) (t : Fin 10) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
    (ha : adm t c0 c1 c2 c3 = true) : ruleOK s t c0 c1 c2 c3 = true := by
  have h := rulesOK_all t
  unfold rulesOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h c0 h0 c1 h1 c2 h2 c3 h3
  rw [ha] at h'
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, forall_const] at h'
  have h4 := h' s
  rw [hrep] at h4
  simpa using h4

theorem dlOKl_spec : ∀ (l : List (Fin 10 × Fin 10 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
    ∀ i (hi : i < l.length), (srcv (p + i) = l[i].1.val ∧ tgtv (p + i) = l[i].2.1.val ∧ dxv (p + i) = l[i].2.2.1 ∧
      dyv (p + i) = l[i].2.2.2 ∧ (l[i].2.2.1 ≠ 0 ∨ l[i].2.2.2 ≠ 0 ∨ l[i].1 ≠ l[i].2.1)) ∧
      ∀ j, dlv (p + i) j = dl l[i] j ∧ dl l[i] j ≤ 1 ∧ -dl l[i] j ≤ 1
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: l, p, h, i, hi => by
    simp only [dlOKl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      have h4 := dlOKl_spec l (p + 1) h3 i (by simpa using hi)
      rw [show p + (i + 1) = p + 1 + i by omega]
      exact h4

theorem E_len : E.length = 42 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 42) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
    e.2.2.1 = dxv p ∧ e.2.2.2 = dyv p ∧ ∀ j, dlv p j = dl e j := by
  have hp' : p < E.length := E_len ▸ hp
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h5⟩ := dlOKl_spec E 0 tables_ok.2 p hp'
  simp only [Nat.zero_add] at h1 h2 h3 h4 h5
  exact ⟨E[p], List.getElem_mem hp', h1.symm, h2.symm, h3.symm, h4.symm, fun j => (h5 j).1⟩

theorem E_step : ∀ e ∈ E, ∀ j : Fin 10, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  intro e he j
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ((dlOKl_spec E 0 tables_ok.2 i hi).2 j).2

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (dlOKl_spec E 0 tables_ok.2 i hi).1.2.2.2.2

theorem adj_of_mem (e : Fin 10 × Fin 10 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).1
    have hu := le_F (x, y, e.1) j
    rw [shift x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).2
    have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu
    omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

/-- Slot facts m * c ≤ m * slack for three slots and the bound R0c s + 1 ≤ pot t, with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas_slot (x y : ℤ) (s : Fin 10) (t : Fin 10) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
    (hl0 : 0 ≤ l0)
    (ha : m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t = 0)
    (hb : m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t = 0)
    (hc : 0 < m1 * (c1 - dC s t k1) + m2 * (c2 - dC s t k2) + m3 * (c3 - dC s t k3) + l0 * (R0c s + 1 - Cc s t))
    (h1 : m1 * c1 ≤ m1 * (pot (x, y, s) t - pot (x, y, s) (nb t k1)))
    (h2 : m2 * c2 ≤ m2 * (pot (x, y, s) t - pot (x, y, s) (nb t k2)))
    (h3 : m3 * c3 ≤ m3 * (pot (x, y, s) t - pot (x, y, s) (nb t k3)))
    (hF : R0c s < pot (x, y, s) t) : False := by
  have e0 := mul_le_mul_of_nonneg_left (show R0c s + 1 ≤ pot (x, y, s) t by omega) hl0
  have ha' : (m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t) * x = 0 := by rw [ha, zero_mul]
  have hb' : (m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t) * y = 0 := by rw [hb, zero_mul]
  simp only [pot, dA, dB, dC] at h1 h2 h3 e0 ha' hb' hc
  linarith

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = R0c s every vertex of class s has a neighbor where F is one less. -/
theorem far_step (s : Fin 10) (t : Fin 10) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) (hrep : repB s t = true) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p : ∀ k, 0 ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    have := le_F (x, y, s) (nb t k)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℕ, ∀ k, c k = (scl (pot (x, y, s) t - pot (x, y, s) (nb t k))).val :=
    ⟨_, fun _ => rfl⟩
  have c3 : ∀ k, c k < 3 := fun k => by
    rw [hc k]
    exact (scl _).isLt
  have q : ∀ k, (c k : ℤ) ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    rw [hc k]
    exact scl_le _ (p k)
  have e : ∀ k, c k ≤ 1 → pot (x, y, s) t - pot (x, y, s) (nb t k) = c k := fun k hk => by
    rw [hc k] at hk ⊢
    exact scl_eq _ (p k) hk
  have hs : ∀ (m : ℤ) k, (m < 0 → c k ≤ 1) →
      m * (c k : ℤ) ≤ m * (pot (x, y, s) t - pot (x, y, s) (nb t k)) := fun m k hk => by
    by_cases hm : m < 0
    · exact le_of_eq (by rw [e k (hk hm)])
    · exact mul_le_mul_of_nonneg_left (q k) (by omega)
  have hcv : ∀ k, cv (c 0) (c 1) (c 2) (c 3) k = c k := by
    intro k
    fin_cases k <;> rfl
  have hpad : padOK t (c 0) (c 1) (c 2) (c 3) = true := by
    have hk : ∀ k, real t k = true ∨ c k = 0 := fun k => by
      by_cases hr : real t k = true
      · exact Or.inl hr
      right
      simp only [real, decide_eq_true_eq, not_not] at hr
      rw [hc k, hr, sub_self]
      rfl
    simp only [padOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩
  have hadm : adm t (c 0) (c 1) (c 2) (c 3) = true := by
    unfold adm
    rw [hpad, Bool.true_and]
    cases hsp : facetB t
    · rfl
    cases hl : closeL t (c 0) (c 1)
    · rfl
    cases hr : closeR t (c 2) (c 3)
    · rfl
    exfalso
    simp only [closeL, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [closeR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hl with ⟨hl, hl1⟩ | ⟨hl, hl1⟩ <;> rcases hr with ⟨hr, hr1⟩ | ⟨hr, hr1⟩
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 2 0 hrep hsp (Or.inl ⟨rfl, rfl, rfl⟩) hl hr
      exact side s t 0 2 0 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 3 1 hrep hsp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hl hr
      exact side s t 0 3 1 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 3 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 2 2 hrep hsp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 2 2 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 3 3 hrep hsp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 3 3 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 3 hr1; omega) h hF
  have hv := rule_ok s t (c 0) (c 1) (c 2) (c 3) hrep (c3 0) (c3 1) (c3 2) (c3 3) hadm
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2
  · -- an edge that descends
    simp only [ok0, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, and_assoc] at hv
    obtain ⟨hlen, hsrc, hdiN, hd0, hd1, hd2, hd3⟩ := hv
    have hdi : dlv (re s t (c 0) (c 1) (c 2) (c 3)) t ≤ -1 := by
      unfold dlv
      omega
    have hd' : ∀ k, dlvN (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) + 1 ≤ c k + 8 := by
      intro k
      fin_cases k
      exacts [hd0, hd1, hd2, hd3]
    have hdk : ∀ k, dlv (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) ≤ (c k : ℤ) - 1 := fun k => by
      have := hd' k
      unfold dlv
      omega
    obtain ⟨e, hmem, hs1, -, -, -, hdl⟩ := edge_of _ hlen
    rw [hdl] at hdi
    simp only [hdl] at hdk
    have hs' : e.1 = s := Fin.ext (hs1.trans hsrc)
    have ha := adj_of_mem e hmem x y
    rw [hs'] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j
    rw [hs'] at hsh
    rw [hsh]
    have hst := (E_step e hmem j).1
    have hj := le_F (x, y, s) j
    by_cases hjt : j = t
    · subst hjt
      omega
    by_cases hjn : ∃ k, j = nb t k
    · obtain ⟨k, rfl⟩ := hjn
      have := hdk k
      have := q k
      omega
    push Not at hjn
    have hf := far_ok s t j hrep hjt hjn
    have := far s t j hf.1 hf.2 x y h hF
    omega
  · -- a Farkas certificate over the slot facts and the bound
    simp only [ok1, decide_eq_true_eq, hcv] at hv
    obtain ⟨hl0, hn1, hn2, hn3, ha, hb, hcc⟩ := hv
    exact (farkas_slot x y s t _ _ _ _ _ _ _ _ _ _ hl0 ha hb hcc (hs _ _ hn1) (hs _ _ hn2) (hs _ _ hn3)
      (h ▸ hF)).elim
  · -- a line without lattice points
    simp only [ok2, decide_eq_true_eq, hcv] at hv
    obtain ⟨hc1, ha, hb, hcc⟩ := hv
    have e1 := e _ hc1
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hcc (by simp only [dA, dB, dC]; linear_combination e1)).elim

theorem far_step' (v : V) (t : Fin 10) (h : F v = pot v t) (hF : R0c v.2.2 < F v) (hrep : repB v.2.2 t = true) :
    ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  exact far_step s t x y h hF hrep

def rep_all_dec : PLift ((∀ s t, repB s t = true) ∧ ∀ s, repC s = true) := ⟨by
  decide +kernel⟩

theorem rep_all : (∀ s t, repB s t = true) ∧ ∀ s, repC s = true := rep_all_dec.down

theorem far_desc (v : V) (hF : R0c v.2.2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨t, ht⟩ := exists_F (x, y, s)
  exact far_step s t x y ht hF (rep_all.1 s t)

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 10) (a1 a2 a3 : Fin 10) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

/-- The near box of class s: the cells |x| ≤ BXn s, |y| ≤ BYn s hold its vertices with F ≤ R0c s. -/
def BXn (s : Fin 10) : ℕ := tgetN 596784859 3 s.val

def BYn (s : Fin 10) : ℕ := tgetN 459875474 3 s.val

theorem nb_c0 : ∀ s : Fin 10, 0 < 2 * (Cc s 0 - (R0c s)) + 3 * (Cc s 9 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 15 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 10, 0 < 2 * (Cc s 0 - (3)) + 3 * (Cc s 9 - (3)) + 0 * (Cc s 0 - (3)) + 15 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 10, 0 < 3 * (Cc s 4 - (R0c s)) + 2 * (Cc s 5 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 15 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 10, 0 < 4 * (Cc s 4 - (3)) + 2 * (Cc s 7 - (3)) + 0 * (Cc s 0 - (3)) + 12 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 10, 0 < 1 * (Cc s 2 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 4 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 10, 0 < 1 * (Cc s 2 - (3)) + 0 * (Cc s 0 - (3)) + 0 * (Cc s 0 - (3)) + 4 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 10, 0 < 1 * (Cc s 7 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 4 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 10, 0 < 1 * (Cc s 7 - (3)) + 0 * (Cc s 0 - (3)) + 0 * (Cc s 0 - (3)) + 4 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 10, 0 < 3 * (Cc s 4 - (-1)) + 3 * (Cc s 9 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 10) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 9 0 (R0c s) 2 3 0 (1) (0) ((BXn s : ℤ) + 1) 15 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 5 0 (R0c s) 3 2 0 (-1) (0) ((BXn s : ℤ) + 1) 15 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 0 0 (R0c s) 1 0 0 (0) (1) ((BYn s : ℤ) + 1) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 7 0 0 (R0c s) 1 0 0 (0) (-1) ((BYn s : ℤ) + 1) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 3 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 10) (hF : F (x, y, s) ≤ 3) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 9 0 (3) 2 3 0 (1) (0) (2) 15 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 7 0 (3) 4 2 0 (-1) (0) (2) 12 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 0 0 (3) 1 0 0 (0) (1) (2) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 7 0 0 (3) 1 0 0 (0) (-1) (2) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 4 9 0 (-1) 3 3 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 0), 0),
    ((0, (-1), 7), 1)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 0 ∧ (-1) ≤ y ∧ y ≤ 0)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 10) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
  unfold fv
  rw [if_neg h]

theorem fv_of (v : V) (h : ∀ o ∈ O, o.1 ≠ v) : fv v = F v := by
  have hn : O.find? (fun o => decide (o.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro o ho
    simpa using h o ho
  unfold fv
  split_ifs
  · simp [hn]
  · rfl

/-- The vertex o of O has F and fv below 3 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 3 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 3) && E.all fun e =>
    (!decide (e.1 = o.1.2.2) || decide (fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1)) &&
    (!decide (e.2.1 = o.1.2.2) || decide (fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1))

/-- The check of entry k of O, one definition per entry. -/
def Ook (k : ℕ) : Bool := OokB (O.getD k ((0, 0, 0), 0))

def Ook0_dec : PLift (Ook 0 = true) := ⟨by
  decide +kernel⟩

def Ook1_dec : PLift (Ook 1 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 2) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down]

theorem O_len : O.length = 2 := by
  decide +kernel

/-- The vertices of O have F and fv below 3 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 3 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 3 ∧ ∀ e ∈ E,
    (e.1 = o.1.2.2 → fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1) ∧
    (e.2.1 = o.1.2.2 → fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1) := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have h := Ook_all ⟨i, O_len ▸ hi⟩
  change Ook i = true at h
  unfold Ook OokB at h
  rw [List.getD_eq_getElem _ _ hi] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.all_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun e he => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · exact (h4 e he).1.resolve_left (not_not.2 hc)
  · exact (h4 e he).2.resolve_left (not_not.2 hc)

theorem adj_cases (u w : V) (h : G.Adj u w) : ∃ e ∈ E,
    (e.1 = u.2.2 ∧ w = (u.1 + e.2.2.1, u.2.1 + e.2.2.2, e.2.1)) ∨
    (e.2.1 = u.2.2 ∧ w = (u.1 - e.2.2.1, u.2.1 - e.2.2.2, e.1)) := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨x, y, s⟩ := u
  obtain ⟨x', y', s'⟩ := w
  obtain ⟨-, ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩⟩ := h
  · simp only at h1 h2 h3 h4
    exact ⟨e, he, Or.inl ⟨h1.symm, by rw [h2, h3, h4]⟩⟩
  · simp only at h1 h2 h3 h4
    refine ⟨e, he, Or.inr ⟨h2.symm, ?_⟩⟩
    rw [h1, h3, h4]
    simp

theorem lip_fv (u w : V) (h : G.Adj u w) : fv w ≤ fv u + 1 := by
  by_cases hu : ∃ o ∈ O, o.1 = u
  · obtain ⟨o, ho, rfl⟩ := hu
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := adj_cases o.1 w h
    · exact ((hO e he).1 h1).1
    · exact ((hO e he).2 h1).1
  by_cases hw : ∃ o ∈ O, o.1 = w
  · obtain ⟨o, ho, rfl⟩ := hw
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := adj_cases o.1 u h.symm
    · rw [h2]
      exact ((hO e he).1 h1).2
    · rw [h2]
      exact ((hO e he).2 h1).2
  push Not at hu hw
  rw [fv_of u hu, fv_of w hw]
  exact lip u w h

theorem fv_nonneg (v : V) : 0 ≤ fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (O_ok o ho).2.1
  push Not at hv
  rw [fv_of v hv]
  exact F_nonneg v

def R0c_ge_dec : PLift (∀ s, 3 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 3 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 10) : ℕ := tgetN 635904 3 i.val

def amN (i : Fin 10) : ℕ := tgetN 436207635 3 i.val

def bpN (i : Fin 10) : ℕ := tgetN 328302592 3 i.val

def bmN (i : Fin 10) : ℕ := tgetN 10019 3 i.val

def kpN (s : Fin 10) (i : Fin 10) : ℕ := tgetN 511467282607372818497999238158084426633725874118269681541616933070605351791514689337387834389947209582001145831705967345766497568517607824935650107855 5 (Nat.add (Nat.mul s.val 10) i.val)

def kmN (s : Fin 10) (i : Fin 10) : ℕ := tgetN 950685231126264026886570703405556696942161722064598017232122136123534284206880343433243957526956672507347396152394320952660545649909159482442645504 5 (Nat.add (Nat.mul s.val 10) i.val)

def pqOK : Bool :=
  (List.finRange 10).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 10).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 10) (a b : ℕ) (i : Fin 10) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 10) (a b : ℕ) (i : Fin 10) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 10) (a b : ℕ) (i : Fin 10) :
    (potP s a b i : ℤ) - potQ s a b i = pot ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) i := by
  have h := pq_ok
  unfold pqOK at h
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, forall_const] at h
  obtain ⟨⟨hA, hB⟩, hK⟩ := h i
  have hK' := hK s
  simp only [potP, potQ, pot, Nat.add_eq, Nat.mul_eq]
  push_cast
  linear_combination (a : ℤ) * hA + (b : ℤ) * hB + hK'

/-- The larger of the differences p.1 - p.2 and q.1 - q.2, as a pair. -/
def pmax (p q : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)) q p

theorem pmax_val (p q : ℕ × ℕ) :
    ((pmax p q).1 : ℤ) - (pmax p q).2 = max ((p.1 : ℤ) - p.2) ((q.1 : ℤ) - q.2) := by
  unfold pmax
  cases h : Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)
  · have h' : ¬ Nat.add p.1 q.2 ≤ Nat.add q.1 p.2 := fun hc =>
      absurd (Nat.ble_eq_true_of_le hc) (by rw [h]; decide)
    simp only [cond_false, Nat.add_eq] at h' ⊢
    omega
  · have h' := Nat.le_of_ble_eq_true h
    simp only [cond_true, Nat.add_eq] at h' ⊢
    omega

/-- F at the cell (a, b) of the near box of class s, and at the end of the edge at position p from
there, as pairs. -/
def FP (s : Fin 10) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)

def FPn (s : Fin 10) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)

theorem FP_val (s : Fin 10) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 10) (a b p : ℕ) (hp : p < 42) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 10
    rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
  have key : ∀ i, ((Nat.add (potP s a b i) (dlvN p i) : ℕ) : ℤ) - (Nat.add (potQ s a b i) 8 : ℕ) =
      pot ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) i := by
    intro i
    have hsh := shift ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) e i
    rw [hs', ht', h3, h4] at hsh
    rw [hsh, ← potPQ_val, ← h5 i]
    simp only [dlv, Nat.add_eq]
    push_cast
    ring
  simp only [FPn, F, pmax_val, key]

/-- fv at the cell (a, b) of the near box of class s, and at the end of the edge at position p from
there: by the pairs off the cells of O. -/
def fvN (s : Fin 10) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 10) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 10) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 10) (a b p : ℕ) (hp : p < 42) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 6375181830083889863777587207808219242505801682109734592512
  | 1 => 25108408461972282795618359471249768844978548322523783651328
  | 2 => 49778261856657362779366663138276173447808
  | 3 => 77276903675698694333057693192782288422571501208320
  | 4 => 94997612090190009944986351121309581968522464535616
  | 5 => 148279715647644233582868908254601408745093207986723415412299538710528
  | 6 => 161759689797575355318433597481143171745990312417902323433821838618624
  | 7 => 254150793591072448136134646434391165650571526791082855892687675175613228945566044567013498552320
  | 8 => 15330310298402499746602830969847755521192912084060350166242119312089088
  | 9 => 5084441797004142631534411713355690165512694129321505037416434870946235860871568121283005018112
  | _ => 0

def nearE (s : Fin 10) (a b : ℕ) : ℕ := tgetN (nearT s.val) 6 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 10) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 0) ||
      (Nat.blt (nearE s a b) 42 && Nat.beq (srcv (nearE s a b)) s.val &&
        decide (fvNn s a b (nearE s a b) + 1 = fvN s a b))

def nearOK0_dec : PLift (nearOK 0 = true) := ⟨by
  decide +kernel⟩

def nearOK1_dec : PLift (nearOK 1 = true) := ⟨by
  decide +kernel⟩

def nearOK2_dec : PLift (nearOK 2 = true) := ⟨by
  decide +kernel⟩

def nearOK3_dec : PLift (nearOK 3 = true) := ⟨by
  decide +kernel⟩

def nearOK4_dec : PLift (nearOK 4 = true) := ⟨by
  decide +kernel⟩

def nearOK5_dec : PLift (nearOK 5 = true) := ⟨by
  decide +kernel⟩

def nearOK6_dec : PLift (nearOK 6 = true) := ⟨by
  decide +kernel⟩

def nearOK7_dec : PLift (nearOK 7 = true) := ⟨by
  decide +kernel⟩

def nearOK8_dec : PLift (nearOK 8 = true) := ⟨by
  decide +kernel⟩

def nearOK9_dec : PLift (nearOK 9 = true) := ⟨by
  decide +kernel⟩

theorem nearOK_all (k : Fin 10) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down, nearOK8_dec.down, nearOK9_dec.down]

/-- Every vertex of a checked class s with F at most R0c s, other than v0, has a neighbor where fv is
one less. -/
theorem near_desc_rep (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) (hrep : repC v.2.2 = true) :
    ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  obtain ⟨x, y, s⟩ := v
  change F (x, y, s) ≤ R0c s at hF
  change repC s = true at hrep
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h1 := nearOK_all s
  unfold nearOK at h1
  rw [hrep] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h' := h1 (x + BXn s).toNat (by omega) (y + BYn s).toNat (by omega)
  have ex : (((x + BXn s).toNat : ℕ) : ℤ) - BXn s = x := by omega
  have ey : (((y + BYn s).toNat : ℕ) : ℤ) - BYn s = y := by omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.beq_eq, Nat.add_eq] at h'
  rcases h' with (h2 | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨hlt, hs⟩, hfe⟩
  · have hv' := FP_val s (x + BXn s).toNat (y + BYn s).toNat
    rw [ex, ey] at hv'
    have hr : R0c s = (R0N s : ℤ) := rfl
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 0 := Fin.ext h4
    rw [hx0, hy0, hs0]
    rfl
  · rw [fvNn_eq _ _ _ _ hlt hs, fvN_eq, ex, ey] at hfe
    obtain ⟨e, hmem, h1, h2, h3, h4, -⟩ := edge_of _ hlt
    have ha := adj_of_mem e hmem x y
    have hs' : e.1 = s := Fin.ext (h1.trans hs)
    have ht' : e.2.1 = tgtF (nearE s (x + BXn s).toNat (y + BYn s).toNat) := Fin.ext (by
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 10
      rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
    rw [hs', ht', h3, h4] at ha
    exact ⟨_, ha, hfe⟩

theorem near_desc (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v :=
  near_desc_rep v hF hv (rep_all.2 v.2.2)

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  by_cases hF : F v ≤ R0c v.2.2
  · exact near_desc v hF hv
  have hge := R0c_ge v.2.2
  have hvO : ∀ o ∈ O, o.1 ≠ v := fun o ho he => by
    have := (O_ok o ho).1
    rw [he] at this
    omega
  obtain ⟨w, hw, he⟩ := far_desc v (by omega)
  have hwO : ∀ o ∈ O, o.1 ≠ w := fun o ho hw' => by
    have := (O_ok o ho).1
    rw [hw'] at this
    omega
  exact ⟨w, hw, by rw [fv_of v hvO, fv_of w hwO]; exact he⟩

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is fv: the value listed in O, and the largest potential off O. -/
theorem dist_eq (v : V) : G.dist v0 v = (fv v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (fv v).toNat)
  · show (fv v0).toNat = 0
    decide +kernel
  · intro u w h
    have := lip_fv u w h
    have := fv_nonneg w
    have := fv_nonneg u
    show (fv w).toNat ≤ (fv u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := fv_nonneg w
    show (fv w).toNat + 1 = (fv v).toNat
    omega

/-- Off the list O the graph distance from v0 is the largest potential. -/
theorem dist_eq_F (v : V) (hv : ∀ o ∈ O, o.1 ≠ v) : G.dist v0 v = (F v).toNat := by
  rw [dist_eq v, fv_of v hv]

/-- From n = 3 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 3 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
  unfold a
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [dist_eq v]
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    obtain ⟨h1, h2, h3, -⟩ := O_ok o ho
    omega
  push Not at hv
  rw [fv_of v hv]

/-- The cells |x| ≤ 1, |y| ≤ 1 of class s. -/
def boxS (s : Fin 10) : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 10) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 3) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 3 := by
    by_cases hv : ∃ o ∈ O, o.1 = (x, y, s)
    · obtain ⟨o, ho, he⟩ := hv
      have := (O_ok o ho).1
      rw [he] at this
      omega
    push Not at hv
    rw [fv_of _ hv] at h
    have := F_nonneg (x, y, s)
    omega
  obtain ⟨h1, h2, h3, h4⟩ := small_box x y s hb
  rw [boxS, Finset.mem_map]
  refine ⟨((x + 1).toNat, (y + 1).toNat), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · show ((((x + 1).toNat : ℕ) : ℤ) - 1, (((y + 1).toNat : ℕ) : ℤ) - 1, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

/-- Up to n = 3, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 3) : a n = ∑ s : Fin 10, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint
      fun s => (boxS s).filter fun v => (fv v).toNat = n := by
    intro s _ t _ hst
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hst ((boxS_cls s v (Finset.mem_filter.1 hv).1).symm.trans (boxS_cls t v (Finset.mem_filter.1 hv').1))
  rw [← Finset.card_biUnion hd]
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, dist_eq v]
  constructor
  · intro h
    exact ⟨v.2.2, Finset.mem_univ _, Finset.mem_filter.2 ⟨mem_boxS v (by omega), h⟩⟩
  · rintro ⟨s, -, hs⟩
    exact (Finset.mem_filter.1 hs).2

/-- The number of vertices of class s at distance n, for n < 3. -/
def smallT (s : Fin 10) (n : ℕ) : ℕ := tgetN 292752964366500097 2 (Nat.add (Nat.mul s.val 3) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 10) : Bool :=
  (List.range 3).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

def smallOK0_dec : PLift (smallOK 0 = true) := ⟨by
  decide +kernel⟩

def smallOK1_dec : PLift (smallOK 1 = true) := ⟨by
  decide +kernel⟩

def smallOK2_dec : PLift (smallOK 2 = true) := ⟨by
  decide +kernel⟩

def smallOK3_dec : PLift (smallOK 3 = true) := ⟨by
  decide +kernel⟩

def smallOK4_dec : PLift (smallOK 4 = true) := ⟨by
  decide +kernel⟩

def smallOK5_dec : PLift (smallOK 5 = true) := ⟨by
  decide +kernel⟩

def smallOK6_dec : PLift (smallOK 6 = true) := ⟨by
  decide +kernel⟩

def smallOK7_dec : PLift (smallOK 7 = true) := ⟨by
  decide +kernel⟩

def smallOK8_dec : PLift (smallOK 8 = true) := ⟨by
  decide +kernel⟩

def smallOK9_dec : PLift (smallOK 9 = true) := ⟨by
  decide +kernel⟩

theorem smallOK_all (k : Fin 10) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down, smallOK8_dec.down, smallOK9_dec.down]

/-- The coordination sequence below n = 3. -/
theorem small_vals : (List.range 3).map a = [1, 4, 8] := by
  have hc : ∀ n ∈ List.range 3, a n = ∑ s : Fin 10, smallT s n := by
    intro n hn
    rw [List.mem_range] at hn
    rw [a_small n (by omega)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have h := smallOK_all s
    unfold smallOK at h
    rw [List.all_eq_true] at h
    exact of_decide_eq_true (h n (List.mem_range.2 hn))
  rw [List.map_congr_left hc]
  decide +kernel


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 6 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 120 moves every quotient by an integer (`inner_shift`,
`S_shift`). The kernel checks run over natural numbers in loops by the recursor of ℕ (`allR`,
`sumR`, `maxR`), on tables packed into natural numbers (`ctabN`). The section lives in the namespace
`Count`; `gf`, `recur`, `controls`, `a_step` and `a_closed` are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T. -/
def ctabN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- f 0 && ... && f (n - 1), by the recursor of ℕ: the kernel's cheapest loop. -/
noncomputable def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (f n && allR n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h2 k h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- f 0 + ... + f (n - 1), by the recursor of ℕ. -/
noncomputable def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add (f k) acc) n

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (f n) (sumR n f) = _
    rw [Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

/-- The largest of f 0, ..., f (n - 1), and 0 for n = 0, by the recursor of ℕ. -/
noncomputable def maxR (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (Nat.ble (f k) acc) acc (f k)) n

theorem maxR_succ (n : ℕ) (f : ℕ → ℕ) : maxR (n + 1) f = max (f n) (maxR n f) := by
  show cond (Nat.ble (f n) (maxR n f)) (maxR n f) (f n) = _
  cases hb : Nat.ble (f n) (maxR n f)
  · have h : ¬ f n ≤ maxR n f := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    exact (max_eq_left (not_le.mp h).le).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm

theorem maxR_le (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ k, k < n → f k ≤ c) : maxR n f ≤ c := by
  induction n with
  | zero => exact Nat.zero_le c
  | succ n ih =>
    rw [maxR_succ]
    exact max_le (h n (Nat.lt_succ_self n)) (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

theorem le_maxR (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) : f k ≤ maxR n f := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [maxR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

/-- f a && ... && f (a + w - 1): one piece of a kernel check. -/
noncomputable def allI (a w : ℕ) (f : ℕ → Bool) : Bool := allR w fun t => f (Nat.add a t)

theorem allI_get (a w : ℕ) (f : ℕ → Bool) (h : allI a w f = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + w) : f k = true := by
  have := (allR_iff _ _).1 h (k - a) (by omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' h1] at this

/-- The potential tables of the distance part as natural numbers. -/
def AW (i : ℕ) : ℕ := tgetN 371694741605 4 i

def BW (i : ℕ) : ℕ := tgetN 737873908805 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 10) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 10) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 10) (i : Fin 10) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 160011027 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 10) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 24275666 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 3

def Ap (i : Fin 10) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 781586570 3 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 3

def Bp (i : Fin 10) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 680977 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 10) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 594117201 3 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 2

def be (i : Fin 10) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 10) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 10) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 10) (i : Fin 10) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 10) (i j : Fin 10) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 10) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 10) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 10) (i : Fin 10) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem F_attained (v : V) : ∃ k : Fin 10, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 10 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 10) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact fi_spec v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem piece_iff (v : V) (i : Fin 10) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := le_F v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-- The previous and the next facet around the growth polygon, and [i - 1 < i], [i + 1 < i]. -/
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 9) 10

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 10

def ehV (k : ℕ) : ℕ := ctabN 1022 1 k

def ekV (k : ℕ) : ℕ := ctabN 512 1 k

def fin_prevK : PLift (∀ i : Fin 10, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 10, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 10, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 10, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (6 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 1249001420523176296163757581377114795088379563448793004429473365045300315883987945333273436622780413479823720741918953325830232028677831543939399680 5 k

def cf2V (k : ℕ) : ℕ := ctabN 166164084819078805325480252804391927811768781261642933009977373763167675065449252736677206537584862875770707506688 4 k

def cf3V (k : ℕ) : ℕ := ctabN 3351799879815996921379977954120672318881590827681856217786948314051131779397440225680355549272064255324302091109163776 4 k

def cf0V (k : ℕ) : ℕ := ctabN 751267320547124579000836902367488560373581704382114199733513671790311061619159461679949047487499150606249387977298176 4 k

def cf1 (i j : Fin 10) : ℤ := (cf1V (j.val + 10 * i.val) : ℤ)

def cf2 (i j : Fin 10) : ℤ := (cf2V (j.val + 10 * i.val) : ℤ)

def cf3 (i j : Fin 10) : ℤ := (cf3V (j.val + 10 * i.val) : ℤ)

def cf0 (i j : Fin 10) : ℤ := (cf0V (j.val + 10 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 10) (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (6 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 14))

def certGK : PLift ((allR 10 fun i => allR 10 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 10 fun i => allR 10 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 10 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 10) : certS s = true := by
  exact allI_get _ _ _ certCK0.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    nearB i.val j.val = false := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
  have n2 : j.val ≠ nextF i.val := fun h => e3 (Fin.ext (h.trans b1.symm))
  have n3 : j.val ≠ prevF i.val := fun h => e1 (Fin.ext (h.trans a1.symm))
  rw [nearB, beq_ff _ _ n1, beq_ff _ _ n2, beq_ff _ _ n3]
  rfl

/-- The gradient parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certG_ok (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 certGK.down i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certGN, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
  obtain ⟨hA, hB⟩ := hk
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  push_cast at cA cB
  simp only [certG, cf1, cf2, cf3, cf0, A_W, B_W, a1, b1]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB⟩

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certC_ok (s : Fin 10) (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 (cert_ok s.val s.isLt) i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certCN, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at ck
  simp only [certC, cf1, cf2, cf3, cf0, a2, b2, C_W, a1, b1]
  ring_nf at ck ⊢
  linarith

theorem farkas4 (v : V) (h i k j : Fin 10) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def lev (s : Fin 10) (i : Fin 10) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 10) (i : Fin 10) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 10) (i j : Fin 10) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 10) (i : Fin 10) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 10) (i : Fin 10) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 10) (i j : Fin 10) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 10) (i : Fin 10) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 10) (i : Fin 10) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 10) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 10) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 10) (i : Fin 10) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 6 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 10) (i : Fin 10) (n u : ℤ) (hn : 6 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := pot_par_self s i n u hd
  have hh := (pot_le_iff s i (i - 1) n u).2 ((le_hi_iff s i n u).1 h2)
  have hk := (pot_le_iff s i (i + 1) n u).2 ((lo_le_iff s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := certG_ok i j e1 e2 e3
  have cc := certC_ok s i j e1 e2 e3
  simp only [certC] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 6 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-4, 4]: a natural-number check. -/
def cbK : PLift ((allR 10 fun s => allR 10 fun i => Nat.ble (CW s i) 12 && Nat.ble 8 (Nat.add (CW s i) 4)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 10) (j : Fin 10) : -4 ≤ Cc s j ∧ Cc s j ≤ 4 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (3 * Ac 4 + 2 * Ac 5 = 15 ∧ 3 * Bc 4 + 2 * Bc 5 = 0 ∧
    2 * Ac 0 + 3 * Ac 9 = (-15) ∧ 2 * Bc 0 + 3 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 4 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-4)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 3 * Ac 4 + 2 * Ac 5 = 15 ∧ 3 * Bc 4 + 2 * Bc 5 = 0 ∧
    2 * Ac 0 + 3 * Ac 9 = (-15) ∧ 2 * Bc 0 + 3 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 4 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-4) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 10) :
    15 * x ≤ 5 * F (x, y, s) + 20 ∧
    15 * (-x) ≤ 5 * F (x, y, s) + 20 ∧
    4 * y ≤ 1 * F (x, y, s) + 4 ∧
    4 * (-y) ≤ 1 * F (x, y, s) + 4 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 3 * pot (x, y, s) 4 + 2 * pot (x, y, s) 5 =
      15 * x + 3 * Cc s 4 + 2 * Cc s 5 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 4
  have r0 := le_F (x, y, s) 5
  have k0 := Cbound s 4
  have l0 := Cbound s 5
  have e1 : 2 * pot (x, y, s) 0 + 3 * pot (x, y, s) 9 =
      15 * (-x) + 2 * Cc s 0 + 3 * Cc s 9 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 9
  have k1 := Cbound s 0
  have l1 := Cbound s 9
  have e2 : 1 * pot (x, y, s) 7 + 0 * pot (x, y, s) 7 =
      4 * y + 1 * Cc s 7 + 0 * Cc s 7 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 7
  have r2 := le_F (x, y, s) 7
  have k2 := Cbound s 7
  have l2 := Cbound s 7
  have e3 : 1 * pot (x, y, s) 2 + 0 * pot (x, y, s) 2 =
      4 * (-y) + 1 * Cc s 2 + 0 * Cc s 2 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 2
  have r3 := le_F (x, y, s) 2
  have k3 := Cbound s 2
  have l3 := Cbound s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 10) (i : Fin 10) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 10) (i : Fin 10) (n : ℤ) (hn : 6 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']
        exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv
    apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def inner (s : Fin 10) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 10) (i : Fin 10) (n : ℤ) (hn : 6 ≤ n) :
    (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]
  split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 10 × Fin 10, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

/-- The closed form of the sphere size: the sum of the piece lengths. -/
def S (n : ℤ) : ℤ := ∑ p : Fin 10 × Fin 10, inner p.1 p.2 n

/-! Shifting n by 120 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 1115468709495371701800 7 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 10) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 1986319982437472880 7 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 72

def mh (i : Fin 10) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 927257043257738713344 7 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 20

def mk (i : Fin 10) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 10, (120 : ℤ) = gc i * Lq i ∧ 120 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 120 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 10, (120 : ℤ) = gc i * Lq i ∧ 120 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 120 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 10) (i : Fin 10) (n : ℤ) :
    inner s i (n + 120) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 120 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 120 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 120) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 120) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 120) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

/-- The growth of S over one period. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 10 × Fin 10, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 120) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 120 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 120 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 6 + r with r < 120: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 163845 3 k

def uhMV (k : ℕ) : ℕ := ctabN 988100 2 k

def ukPV (k : ℕ) : ℕ := ctabN 696087355680 4 k

def ukMV (k : ℕ) : ℕ := ctabN 33 1 k

def dhV (k : ℕ) : ℕ := ctabN 378549928501 4 k

def dkV (k : ℕ) : ℕ := ctabN 1052874068546 4 k

def mhkV (k : ℕ) : ℕ := ctabN 285300324678996 5 k

def uh (i : Fin 10) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 10) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 10) : ℤ := dhV i.val

def dk (i : Fin 10) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 78489895975716408787384355066400607240842395170262186229792 2 (Nat.add i (Nat.mul 10 s))

def QQ (s i : ℕ) : ℕ := ctabN 1180209120287120148599697931237633925474029397866282884051827850168547074833417010968067674077246442402101249768849559858 4 (Nat.add i (Nat.mul 10 s))

def AH (s i : ℕ) : ℕ := ctabN 221956426183852733005680095772474508951245838704629724877642017466532113051831119598944063748531842948699260440324084010 4 (Nat.add i (Nat.mul 10 s))

def AK (s i : ℕ) : ℕ := ctabN 2962684158520152447121340774418931899642799226799983866580997295139659804929666534776735663411730453576694085448409090634492722723603324591225316894806725886362797233617165195293385494121582284897616660837434112 7 (Nat.add i (Nat.mul 10 s))

def WH (s i : ℕ) : ℕ := ctabN 3179713977498854497563686531684214982832277191042070441053573682828336155103071406162959324937073136116729562598377451574462290880854628800808569538560195113547400212356579684065492106869048096960381297616767744 7 (Nat.add i (Nat.mul 10 s))

def WK (s i : ℕ) : ℕ := ctabN 1951095885040719416997269321025348665877099157684968493601471940997057893539444758614222240777844429124120189487523020412411732347900911402614805 5 (Nat.add i (Nat.mul 10 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 10 fun s => allR 10 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 14 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 10) (i : Fin 10) :
    PP s.val i.val < gcV i.val ∧
    (6 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0)) + dk i * WK s.val i.val -
      (ukMV i.val : ℤ) * LqV i.val := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 pieceOK_eq s.val s.isLt) i.val i.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have c2 := congrArg (Nat.cast : ℕ → ℤ) h2
  have c3 := congrArg (Nat.cast : ℕ → ℤ) h3
  have c4 := congrArg (Nat.cast : ℕ → ℤ) h4
  push_cast at c2 c3 c4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [C_W, show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
    linear_combination c2
  · rw [a2, C_W, C_W, a1, show uh i = (uhPV i.val : ℤ) - uhMV i.val from rfl,
      show dh i = ((dhV i.val : ℕ) : ℤ) from rfl]
    linear_combination c3
  · rw [b2, C_W, C_W, b1, show uk i = (ukPV i.val : ℤ) - ukMV i.val from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl]
    linear_combination c4

/-- Piece (s, i) at n = 6 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 6 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 10) (i : Fin 10) (r : ℕ) :
    ((6 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (6 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 10) (i : Fin 10) (r : ℕ) (hr : r < 120) :
    inner s i ((6 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (120 : ℤ) = gc i * Lq i := (shift_ok i).1
  rw [inner, innerZ]
  by_cases hd : divN s.val i.val r = true
  · rw [if_pos ((div_nat s i r).2 hd), if_pos hd]
    have hg0 : 0 < gcV i.val := by
      have := (prim i).2.2.1
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl] at this
      exact_mod_cast this
    have hd' : (PP s.val i.val + r) % gcV i.val = 0 := by
      simpa only [divN, Nat.beq_eq, Nat.add_eq, nmod] using hd
    have hτ : tauN s.val i.val r ≤ LqV i.val := by
      have h2 : 120 = gcV i.val * LqV i.val := by
        rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, show Lq i = ((LqV i.val : ℕ) : ℤ) from rfl] at hL
        exact_mod_cast hL
      simp only [tauN, Nat.add_eq, ndiv]
      apply Nat.lt_succ_iff.1
      rw [Nat.div_lt_iff_lt_mul hg0, Nat.succ_eq_add_one]
      nlinarith
    have hτg : ((PP s.val i.val : ℕ) : ℤ) + r = gc i * (tauN s.val i.val r : ℤ) := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd')
      simp only [tauN, Nat.add_eq, ndiv]
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
      exact_mod_cast this.symm
    have hl : lev s i ((6 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (6 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((6 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((6 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
        (numK s.val i.val r : ℤ) := by
      simp only [numK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hkb]
      simp only [uk, dk] at hAk ⊢
      linear_combination hQ + hτg - hAk
    have dh0 : 0 < dhV i.val := by
      have : (0 : ℤ) < dhV i.val := by rw [show ((dhV i.val : ℕ) : ℤ) = dh i from rfl, f2]; exact o1
      exact_mod_cast this
    have dk0 : 0 < dkV i.val := by
      have : (0 : ℤ) < dkV i.val := by rw [show ((dkV i.val : ℕ) : ℤ) = dk i from rfl, f4]; linarith
      exact_mod_cast this
    rw [hi, lo, ← f2, ← f4, show dh i = ((dhV i.val : ℕ) : ℤ) from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl, ediv_shift _ _ _ _ dh0 kh, ediv_shift _ _ _ _ dk0 kk]
    simp only [lenN, wN, Nat.add_eq, ndiv]
    push_cast
    ring
  · rw [if_neg (fun h => hd ((div_nat s i r).1 h)), if_neg hd]

def dtabV (k : ℕ) : ℕ := ctabN 8752552745959519952914069103114562773334466242336284629946857280006669767771109340651711543868261662740158377568900717528393141124989829895341617694237140905011834185397016096751273029635402970496291996460539886918308692579372239264403551598992325118230093215045266672334945566160098673243246630162332383260771745481148031096308627068662526733438854229430671875 10 k

def tblV (k : ℕ) : ℕ := ctabN 8903969126050388928278912730983937019248527632425595972885205387427463848105812189343592835860624929140496898103197507808293709584475653991104177804104289497572334136124147062635851446517805714096144418492553639021243175516513470232893604351881160351094425407276456096013949344177611808329026703397835484099817044482350777998760121206887317842312001239861183500 10 k

def initV (k : ℕ) : ℕ := ctabN 2113 4 k

/-- The step of the closed form at residue t mod 120. -/
def dv (t : ℕ) : ℕ := dtabV (t % 120)

/-- The sequence in closed form: b(n + 120) = b(n) + dv (n - 3) for n ≥ 3. -/
def b (n : ℕ) : ℕ :=
  if n < 3 then initV n else dv (n - 3) * ((n - 3) / 120) + tblV ((n - 3) % 120)

theorem b_step (n : ℕ) (hn : 3 ≤ n) : b (n + 120) = b n + dv (n - 3) := by
  rw [b, b, if_neg (show ¬ (n + 120 < 3) by omega), if_neg (show ¬ (n < 3) by omega),
    show n + 120 - 3 = n - 3 + 120 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 120)]
  ring

theorem b_shift (n : ℕ) (hn : 3 ≤ n) : b (n + 120) = b n + 1 * dv (n - 3) := by
  rw [b, b, if_neg (show ¬ (n + 120 < 3) by omega), if_neg (show ¬ (n < 3) by omega),
    show n + 120 - 3 = n - 3 + 120 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 120)]
  ring

/-- b on the residue class of 3 + j mod 120. -/
theorem b_res (k j : ℕ) (hj : j < 120) : b (120 * k + (3 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (120 * k + (3 + j) < 3) by omega),
    show 120 * k + (3 + j) - 3 = j + 120 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 120), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 6 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 120 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 10 fun s => allR 10 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 10 fun s => sumR 10 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 6 r)) &&
    Nat.beq (sumR 10 fun s => sumR 10 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 3 r)))

/-! The window n = 6, ..., 125, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 15 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 30 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 45 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 60 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 75 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 90 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 105 15 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 120) :
    (∀ s, s < 10 → ∀ i, i < 10 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 10 fun s => sumR 10 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (6 + r) ∧
    (sumR 10 fun s => sumR 10 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (3 + r) := by
  have h : periodR r = true := by
    rcases (show r < 15 ∨ (15 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 45) ∨ (45 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 75) ∨ (75 ≤ r ∧ r < 90) ∨ (90 ≤ r ∧ r < 105) ∨ 105 ≤ r by omega) with h | h | h | h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK5.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK6.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK7.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 10) (hi : i < 10) (hr : r < 120) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 10 fun s => sumR 10 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 10 × Fin 10, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 10 fun i => f s i : ℕ) : ℤ)) 10]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 10]

theorem S_window (r : ℕ) (hr : r < 120) : S ((6 : ℤ) + r) = b (6 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 120) : Gs ((6 : ℤ) + r) = ((1 * dv (3 + r) : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.2
  rw [sumR2] at h
  rw [← h, Gs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rcases Bool.eq_false_or_eq_true (divN q.1.val q.2.val r) with hd | hd
  · rw [if_pos ((div_nat q.1 q.2 r).2 hd), hd, cond_true, (tab_facet q.2).2.2.2.2]
  · rw [if_neg (fun h' => by
      have := (div_nat q.1 q.2 r).1 h'
      rw [hd] at this
      exact Bool.noConfusion this), hd]
    rfl

/-- Every piece length is nonnegative from n = 6 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 10) (i : Fin 10) (n : ℤ) (hn : 6 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 6 + t := ⟨(n - 6).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 120
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 120) (by omega) (by omega)
      have e : (6 : ℤ) + t = (6 + (t - 120 : ℕ)) + 120 := by
        push_cast [Nat.cast_sub (by omega : 120 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 6 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 120 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 6 ≤ n) : (1 : ℤ) * (dv (n - 3) : ℤ) = Gs n := by
  have hr : (n - 6) % 120 < 120 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((6 : ℤ) + (((n - 6) % 120 : ℕ) : ℤ)) + 120 * (((n - 6) / 120 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 3) = dv (3 + (n - 6) % 120) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 6 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 126
    · obtain ⟨r, rfl⟩ : ∃ r, n = 6 + r := ⟨n - 6, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 120) (by omega) (by omega)
      have h2 := S_shift ((n - 120 : ℕ) : ℤ)
      have h3 := b_shift (n - 120) (by omega)
      have h4 := grow (n - 120) (by omega)
      rw [show n - 120 + 120 = n by omega] at h3
      rw [show ((n - 120 : ℕ) : ℤ) + 120 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 5 lie in the box -3 ≤ x ≤ 3, -2 ≤ y ≤ 2 (`small_box`). In natural-number
coordinates a = x + 3, b = y + 2 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 10) (h : F (x, y, s) ≤ 5) :
    -3 ≤ x ∧ x ≤ 3 ∧ -2 ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 3, (b : ℤ) - 2, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 40) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 3) (Nat.mul (BW i) 2)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 10) (i : Fin 10) :
    pot ((a : ℤ) - 3, (b : ℤ) - 2, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 10 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 10) : F ((a : ℤ) - 3, (b : ℤ) - 2, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 3, (b : ℤ) - 2, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 3, (b : ℤ) - 2, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 10 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 10 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 3, (b : ℤ) - 2, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 3, (b : ℤ) - 2, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 3, (b : ℤ) - 2, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 7 fun a => sumR 5 fun b => sumR 10 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 3 .. 5, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 3 3 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 6) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 10) : V := ((q.1 : ℤ) - 3, (q.2.1 : ℤ) - 2, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 5) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 7 ×ˢ (Finset.range 5 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 10 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 3).toNat, (y + 2).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 3).toNat (y + 2).toNat s
        rw [show (((x + 3).toNat : ℕ) : ℤ) - 3 = x by omega,
          show (((y + 2).toNat : ℕ) : ℤ) - 2 = y by omega, h] at e
        exact_mod_cast e.symm
      · simp only [ib, Prod.mk.injEq]
        exact ⟨by omega, by omega, by trivial⟩
    · rintro ⟨a, b, s', ⟨-, hF⟩, he⟩
      rw [← he, ib, F_FN, hF]
  rw [cnt, hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ ib_inj, Finset.card_filter,
    Finset.sum_product, cntB, sumR_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, sumR_eq]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 10]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 3 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 3. The terms from 3 to 5 are counted in the box, those from 6 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 120, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 3 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 6 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 3).map b = [1, 4, 8]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 3) : a n = b n := by
  have h : (List.range 3).map a = (List.range 3).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 3 ∨ (3 ≤ n ∧ n < 6) ∨ 6 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-- The step a(n + 120) = a(n) + dv (n - 3) for n ≥ 3. -/
theorem a_step (n : ℕ) (hn : 3 ≤ n) : a (n + 120) = a n + dv (n - 3) := by
  rw [a_eq_b, a_eq_b]
  exact b_step n hn

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 515 ∧ tblV 0 = 12 ∧ dv 1 = 550 ∧ tblV 1 = 17 ∧ dv 2 = 535 ∧ tblV 2 = 23 ∧ dv 3 = 500 ∧ tblV 3 = 26 ∧ dv 4 = 535 ∧ tblV 4 = 29 ∧ dv 5 = 550 ∧ tblV 5 = 36 ∧ dv 6 = 515 ∧ tblV 6 = 39 ∧ dv 7 = 520 ∧ tblV 7 = 43) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 535 ∧ tblV 8 = 50 ∧ dv 9 = 530 ∧ tblV 9 = 52 ∧ dv 10 = 535 ∧ tblV 10 = 57 ∧ dv 11 = 520 ∧ tblV 11 = 61 ∧ dv 12 = 515 ∧ tblV 12 = 63 ∧ dv 13 = 550 ∧ tblV 13 = 73 ∧ dv 14 = 535 ∧ tblV 14 = 77 ∧ dv 15 = 500 ∧ tblV 15 = 75) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 535 ∧ tblV 16 = 83 ∧ dv 17 = 550 ∧ tblV 17 = 91 ∧ dv 18 = 515 ∧ tblV 18 = 91 ∧ dv 19 = 520 ∧ tblV 19 = 95 ∧ dv 20 = 535 ∧ tblV 20 = 102 ∧ dv 21 = 530 ∧ tblV 21 = 105 ∧ dv 22 = 535 ∧ tblV 22 = 111 ∧ dv 23 = 520 ∧ tblV 23 = 114) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 515 ∧ tblV 24 = 115 ∧ dv 25 = 550 ∧ tblV 25 = 127 ∧ dv 26 = 535 ∧ tblV 26 = 130 ∧ dv 27 = 500 ∧ tblV 27 = 125 ∧ dv 28 = 535 ∧ tblV 28 = 137 ∧ dv 29 = 550 ∧ tblV 29 = 146 ∧ dv 30 = 515 ∧ tblV 30 = 142 ∧ dv 31 = 520 ∧ tblV 31 = 147) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 535 ∧ tblV 32 = 156 ∧ dv 33 = 530 ∧ tblV 33 = 159 ∧ dv 34 = 535 ∧ tblV 34 = 164 ∧ dv 35 = 520 ∧ tblV 35 = 165 ∧ dv 36 = 515 ∧ tblV 36 = 166 ∧ dv 37 = 550 ∧ tblV 37 = 182 ∧ dv 38 = 535 ∧ tblV 38 = 185 ∧ dv 39 = 500 ∧ tblV 39 = 175) :=
  ⟨by decide +kernel⟩

def closedK5 : PLift (dv 40 = 535 ∧ tblV 40 = 190 ∧ dv 41 = 550 ∧ tblV 41 = 201 ∧ dv 42 = 515 ∧ tblV 42 = 193 ∧ dv 43 = 520 ∧ tblV 43 = 200 ∧ dv 44 = 535 ∧ tblV 44 = 209 ∧ dv 45 = 530 ∧ tblV 45 = 211 ∧ dv 46 = 535 ∧ tblV 46 = 218 ∧ dv 47 = 520 ∧ tblV 47 = 217) :=
  ⟨by decide +kernel⟩

def closedK6 : PLift (dv 48 = 515 ∧ tblV 48 = 219 ∧ dv 49 = 550 ∧ tblV 49 = 237 ∧ dv 50 = 535 ∧ tblV 50 = 237 ∧ dv 51 = 500 ∧ tblV 51 = 225 ∧ dv 52 = 535 ∧ tblV 52 = 243 ∧ dv 53 = 550 ∧ tblV 53 = 257 ∧ dv 54 = 515 ∧ tblV 54 = 245 ∧ dv 55 = 520 ∧ tblV 55 = 251) :=
  ⟨by decide +kernel⟩

def closedK7 : PLift (dv 56 = 535 ∧ tblV 56 = 263 ∧ dv 57 = 530 ∧ tblV 57 = 264 ∧ dv 58 = 535 ∧ tblV 58 = 272 ∧ dv 59 = 520 ∧ tblV 59 = 269 ∧ dv 60 = 515 ∧ tblV 60 = 269 ∧ dv 61 = 550 ∧ tblV 61 = 292 ∧ dv 62 = 535 ∧ tblV 62 = 291 ∧ dv 63 = 500 ∧ tblV 63 = 276) :=
  ⟨by decide +kernel⟩

def closedK8 : PLift (dv 64 = 535 ∧ tblV 64 = 297 ∧ dv 65 = 550 ∧ tblV 65 = 311 ∧ dv 66 = 515 ∧ tblV 66 = 296 ∧ dv 67 = 520 ∧ tblV 67 = 303 ∧ dv 68 = 535 ∧ tblV 68 = 317 ∧ dv 69 = 530 ∧ tblV 69 = 317 ∧ dv 70 = 535 ∧ tblV 70 = 325 ∧ dv 71 = 520 ∧ tblV 71 = 321) :=
  ⟨by decide +kernel⟩

def closedK9 : PLift (dv 72 = 515 ∧ tblV 72 = 321 ∧ dv 73 = 550 ∧ tblV 73 = 348 ∧ dv 74 = 535 ∧ tblV 74 = 344 ∧ dv 75 = 500 ∧ tblV 75 = 325 ∧ dv 76 = 535 ∧ tblV 76 = 350 ∧ dv 77 = 550 ∧ tblV 77 = 366 ∧ dv 78 = 515 ∧ tblV 78 = 349 ∧ dv 79 = 520 ∧ tblV 79 = 355) :=
  ⟨by decide +kernel⟩

def closedK10 : PLift (dv 80 = 535 ∧ tblV 80 = 370 ∧ dv 81 = 530 ∧ tblV 81 = 370 ∧ dv 82 = 535 ∧ tblV 82 = 378 ∧ dv 83 = 520 ∧ tblV 83 = 374 ∧ dv 84 = 515 ∧ tblV 84 = 372 ∧ dv 85 = 550 ∧ tblV 85 = 402 ∧ dv 86 = 535 ∧ tblV 86 = 398 ∧ dv 87 = 500 ∧ tblV 87 = 375) :=
  ⟨by decide +kernel⟩

def closedK11 : PLift (dv 88 = 535 ∧ tblV 88 = 405 ∧ dv 89 = 550 ∧ tblV 89 = 421 ∧ dv 90 = 515 ∧ tblV 90 = 399 ∧ dv 91 = 520 ∧ tblV 91 = 407 ∧ dv 92 = 535 ∧ tblV 92 = 423 ∧ dv 93 = 530 ∧ tblV 93 = 424 ∧ dv 94 = 535 ∧ tblV 94 = 432 ∧ dv 95 = 520 ∧ tblV 95 = 425) :=
  ⟨by decide +kernel⟩

def closedK12 : PLift (dv 96 = 515 ∧ tblV 96 = 424 ∧ dv 97 = 550 ∧ tblV 97 = 457 ∧ dv 98 = 535 ∧ tblV 98 = 452 ∧ dv 99 = 500 ∧ tblV 99 = 425 ∧ dv 100 = 535 ∧ tblV 100 = 457 ∧ dv 101 = 550 ∧ tblV 101 = 476 ∧ dv 102 = 515 ∧ tblV 102 = 451 ∧ dv 103 = 520 ∧ tblV 103 = 460) :=
  ⟨by decide +kernel⟩

def closedK13 : PLift (dv 104 = 535 ∧ tblV 104 = 477 ∧ dv 105 = 530 ∧ tblV 105 = 476 ∧ dv 106 = 535 ∧ tblV 106 = 485 ∧ dv 107 = 520 ∧ tblV 107 = 477 ∧ dv 108 = 515 ∧ tblV 108 = 476 ∧ dv 109 = 550 ∧ tblV 109 = 512 ∧ dv 110 = 535 ∧ tblV 110 = 505 ∧ dv 111 = 500 ∧ tblV 111 = 475) :=
  ⟨by decide +kernel⟩

def closedK14 : PLift (dv 112 = 535 ∧ tblV 112 = 511 ∧ dv 113 = 550 ∧ tblV 113 = 532 ∧ dv 114 = 515 ∧ tblV 114 = 502 ∧ dv 115 = 520 ∧ tblV 115 = 511 ∧ dv 116 = 535 ∧ tblV 116 = 530 ∧ dv 117 = 530 ∧ tblV 117 = 529 ∧ dv 118 = 535 ∧ tblV 118 = 540 ∧ dv 119 = 520 ∧ tblV 119 = 529) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (120 * k + 3) = 515 * k + 12 ∧
    a (120 * k + 4) = 550 * k + 17 ∧
    a (120 * k + 5) = 535 * k + 23 ∧
    a (120 * k + 6) = 500 * k + 26 ∧
    a (120 * k + 7) = 535 * k + 29 ∧
    a (120 * k + 8) = 550 * k + 36 ∧
    a (120 * k + 9) = 515 * k + 39 ∧
    a (120 * k + 10) = 520 * k + 43 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 3 = 120 * k + (3 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 120 * k + 4 = 120 * k + (3 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 120 * k + 5 = 120 * k + (3 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 120 * k + 6 = 120 * k + (3 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 120 * k + 7 = 120 * k + (3 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 120 * k + 8 = 120 * k + (3 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 120 * k + 9 = 120 * k + (3 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 120 * k + 10 = 120 * k + (3 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (120 * k + 11) = 535 * k + 50 ∧
    a (120 * k + 12) = 530 * k + 52 ∧
    a (120 * k + 13) = 535 * k + 57 ∧
    a (120 * k + 14) = 520 * k + 61 ∧
    a (120 * k + 15) = 515 * k + 63 ∧
    a (120 * k + 16) = 550 * k + 73 ∧
    a (120 * k + 17) = 535 * k + 77 ∧
    a (120 * k + 18) = 500 * k + 75 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 11 = 120 * k + (3 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 120 * k + 12 = 120 * k + (3 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 120 * k + 13 = 120 * k + (3 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 120 * k + 14 = 120 * k + (3 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 120 * k + 15 = 120 * k + (3 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 120 * k + 16 = 120 * k + (3 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 120 * k + 17 = 120 * k + (3 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 120 * k + 18 = 120 * k + (3 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (120 * k + 19) = 535 * k + 83 ∧
    a (120 * k + 20) = 550 * k + 91 ∧
    a (120 * k + 21) = 515 * k + 91 ∧
    a (120 * k + 22) = 520 * k + 95 ∧
    a (120 * k + 23) = 535 * k + 102 ∧
    a (120 * k + 24) = 530 * k + 105 ∧
    a (120 * k + 25) = 535 * k + 111 ∧
    a (120 * k + 26) = 520 * k + 114 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 19 = 120 * k + (3 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 120 * k + 20 = 120 * k + (3 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 120 * k + 21 = 120 * k + (3 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 120 * k + 22 = 120 * k + (3 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 120 * k + 23 = 120 * k + (3 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 120 * k + 24 = 120 * k + (3 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 120 * k + 25 = 120 * k + (3 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 120 * k + 26 = 120 * k + (3 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (120 * k + 27) = 515 * k + 115 ∧
    a (120 * k + 28) = 550 * k + 127 ∧
    a (120 * k + 29) = 535 * k + 130 ∧
    a (120 * k + 30) = 500 * k + 125 ∧
    a (120 * k + 31) = 535 * k + 137 ∧
    a (120 * k + 32) = 550 * k + 146 ∧
    a (120 * k + 33) = 515 * k + 142 ∧
    a (120 * k + 34) = 520 * k + 147 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 27 = 120 * k + (3 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 120 * k + 28 = 120 * k + (3 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 120 * k + 29 = 120 * k + (3 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 120 * k + 30 = 120 * k + (3 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 120 * k + 31 = 120 * k + (3 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 120 * k + 32 = 120 * k + (3 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 120 * k + 33 = 120 * k + (3 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 120 * k + 34 = 120 * k + (3 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (120 * k + 35) = 535 * k + 156 ∧
    a (120 * k + 36) = 530 * k + 159 ∧
    a (120 * k + 37) = 535 * k + 164 ∧
    a (120 * k + 38) = 520 * k + 165 ∧
    a (120 * k + 39) = 515 * k + 166 ∧
    a (120 * k + 40) = 550 * k + 182 ∧
    a (120 * k + 41) = 535 * k + 185 ∧
    a (120 * k + 42) = 500 * k + 175 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 35 = 120 * k + (3 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 120 * k + 36 = 120 * k + (3 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 120 * k + 37 = 120 * k + (3 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 120 * k + 38 = 120 * k + (3 + 35) from rfl, b_res k 35 (by decide), c70, c71]
  · rw [show 120 * k + 39 = 120 * k + (3 + 36) from rfl, b_res k 36 (by decide), c72, c73]
  · rw [show 120 * k + 40 = 120 * k + (3 + 37) from rfl, b_res k 37 (by decide), c74, c75]
  · rw [show 120 * k + 41 = 120 * k + (3 + 38) from rfl, b_res k 38 (by decide), c76, c77]
  · rw [show 120 * k + 42 = 120 * k + (3 + 39) from rfl, b_res k 39 (by decide), c78, c79]

theorem a_closed5 (k : ℕ) :
    a (120 * k + 43) = 535 * k + 190 ∧
    a (120 * k + 44) = 550 * k + 201 ∧
    a (120 * k + 45) = 515 * k + 193 ∧
    a (120 * k + 46) = 520 * k + 200 ∧
    a (120 * k + 47) = 535 * k + 209 ∧
    a (120 * k + 48) = 530 * k + 211 ∧
    a (120 * k + 49) = 535 * k + 218 ∧
    a (120 * k + 50) = 520 * k + 217 := by
  obtain ⟨c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95⟩ := closedK5.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 43 = 120 * k + (3 + 40) from rfl, b_res k 40 (by decide), c80, c81]
  · rw [show 120 * k + 44 = 120 * k + (3 + 41) from rfl, b_res k 41 (by decide), c82, c83]
  · rw [show 120 * k + 45 = 120 * k + (3 + 42) from rfl, b_res k 42 (by decide), c84, c85]
  · rw [show 120 * k + 46 = 120 * k + (3 + 43) from rfl, b_res k 43 (by decide), c86, c87]
  · rw [show 120 * k + 47 = 120 * k + (3 + 44) from rfl, b_res k 44 (by decide), c88, c89]
  · rw [show 120 * k + 48 = 120 * k + (3 + 45) from rfl, b_res k 45 (by decide), c90, c91]
  · rw [show 120 * k + 49 = 120 * k + (3 + 46) from rfl, b_res k 46 (by decide), c92, c93]
  · rw [show 120 * k + 50 = 120 * k + (3 + 47) from rfl, b_res k 47 (by decide), c94, c95]

theorem a_closed6 (k : ℕ) :
    a (120 * k + 51) = 515 * k + 219 ∧
    a (120 * k + 52) = 550 * k + 237 ∧
    a (120 * k + 53) = 535 * k + 237 ∧
    a (120 * k + 54) = 500 * k + 225 ∧
    a (120 * k + 55) = 535 * k + 243 ∧
    a (120 * k + 56) = 550 * k + 257 ∧
    a (120 * k + 57) = 515 * k + 245 ∧
    a (120 * k + 58) = 520 * k + 251 := by
  obtain ⟨c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111⟩ := closedK6.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 51 = 120 * k + (3 + 48) from rfl, b_res k 48 (by decide), c96, c97]
  · rw [show 120 * k + 52 = 120 * k + (3 + 49) from rfl, b_res k 49 (by decide), c98, c99]
  · rw [show 120 * k + 53 = 120 * k + (3 + 50) from rfl, b_res k 50 (by decide), c100, c101]
  · rw [show 120 * k + 54 = 120 * k + (3 + 51) from rfl, b_res k 51 (by decide), c102, c103]
  · rw [show 120 * k + 55 = 120 * k + (3 + 52) from rfl, b_res k 52 (by decide), c104, c105]
  · rw [show 120 * k + 56 = 120 * k + (3 + 53) from rfl, b_res k 53 (by decide), c106, c107]
  · rw [show 120 * k + 57 = 120 * k + (3 + 54) from rfl, b_res k 54 (by decide), c108, c109]
  · rw [show 120 * k + 58 = 120 * k + (3 + 55) from rfl, b_res k 55 (by decide), c110, c111]

theorem a_closed7 (k : ℕ) :
    a (120 * k + 59) = 535 * k + 263 ∧
    a (120 * k + 60) = 530 * k + 264 ∧
    a (120 * k + 61) = 535 * k + 272 ∧
    a (120 * k + 62) = 520 * k + 269 ∧
    a (120 * k + 63) = 515 * k + 269 ∧
    a (120 * k + 64) = 550 * k + 292 ∧
    a (120 * k + 65) = 535 * k + 291 ∧
    a (120 * k + 66) = 500 * k + 276 := by
  obtain ⟨c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127⟩ := closedK7.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 59 = 120 * k + (3 + 56) from rfl, b_res k 56 (by decide), c112, c113]
  · rw [show 120 * k + 60 = 120 * k + (3 + 57) from rfl, b_res k 57 (by decide), c114, c115]
  · rw [show 120 * k + 61 = 120 * k + (3 + 58) from rfl, b_res k 58 (by decide), c116, c117]
  · rw [show 120 * k + 62 = 120 * k + (3 + 59) from rfl, b_res k 59 (by decide), c118, c119]
  · rw [show 120 * k + 63 = 120 * k + (3 + 60) from rfl, b_res k 60 (by decide), c120, c121]
  · rw [show 120 * k + 64 = 120 * k + (3 + 61) from rfl, b_res k 61 (by decide), c122, c123]
  · rw [show 120 * k + 65 = 120 * k + (3 + 62) from rfl, b_res k 62 (by decide), c124, c125]
  · rw [show 120 * k + 66 = 120 * k + (3 + 63) from rfl, b_res k 63 (by decide), c126, c127]

theorem a_closed8 (k : ℕ) :
    a (120 * k + 67) = 535 * k + 297 ∧
    a (120 * k + 68) = 550 * k + 311 ∧
    a (120 * k + 69) = 515 * k + 296 ∧
    a (120 * k + 70) = 520 * k + 303 ∧
    a (120 * k + 71) = 535 * k + 317 ∧
    a (120 * k + 72) = 530 * k + 317 ∧
    a (120 * k + 73) = 535 * k + 325 ∧
    a (120 * k + 74) = 520 * k + 321 := by
  obtain ⟨c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143⟩ := closedK8.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 67 = 120 * k + (3 + 64) from rfl, b_res k 64 (by decide), c128, c129]
  · rw [show 120 * k + 68 = 120 * k + (3 + 65) from rfl, b_res k 65 (by decide), c130, c131]
  · rw [show 120 * k + 69 = 120 * k + (3 + 66) from rfl, b_res k 66 (by decide), c132, c133]
  · rw [show 120 * k + 70 = 120 * k + (3 + 67) from rfl, b_res k 67 (by decide), c134, c135]
  · rw [show 120 * k + 71 = 120 * k + (3 + 68) from rfl, b_res k 68 (by decide), c136, c137]
  · rw [show 120 * k + 72 = 120 * k + (3 + 69) from rfl, b_res k 69 (by decide), c138, c139]
  · rw [show 120 * k + 73 = 120 * k + (3 + 70) from rfl, b_res k 70 (by decide), c140, c141]
  · rw [show 120 * k + 74 = 120 * k + (3 + 71) from rfl, b_res k 71 (by decide), c142, c143]

theorem a_closed9 (k : ℕ) :
    a (120 * k + 75) = 515 * k + 321 ∧
    a (120 * k + 76) = 550 * k + 348 ∧
    a (120 * k + 77) = 535 * k + 344 ∧
    a (120 * k + 78) = 500 * k + 325 ∧
    a (120 * k + 79) = 535 * k + 350 ∧
    a (120 * k + 80) = 550 * k + 366 ∧
    a (120 * k + 81) = 515 * k + 349 ∧
    a (120 * k + 82) = 520 * k + 355 := by
  obtain ⟨c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159⟩ := closedK9.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 75 = 120 * k + (3 + 72) from rfl, b_res k 72 (by decide), c144, c145]
  · rw [show 120 * k + 76 = 120 * k + (3 + 73) from rfl, b_res k 73 (by decide), c146, c147]
  · rw [show 120 * k + 77 = 120 * k + (3 + 74) from rfl, b_res k 74 (by decide), c148, c149]
  · rw [show 120 * k + 78 = 120 * k + (3 + 75) from rfl, b_res k 75 (by decide), c150, c151]
  · rw [show 120 * k + 79 = 120 * k + (3 + 76) from rfl, b_res k 76 (by decide), c152, c153]
  · rw [show 120 * k + 80 = 120 * k + (3 + 77) from rfl, b_res k 77 (by decide), c154, c155]
  · rw [show 120 * k + 81 = 120 * k + (3 + 78) from rfl, b_res k 78 (by decide), c156, c157]
  · rw [show 120 * k + 82 = 120 * k + (3 + 79) from rfl, b_res k 79 (by decide), c158, c159]

theorem a_closed10 (k : ℕ) :
    a (120 * k + 83) = 535 * k + 370 ∧
    a (120 * k + 84) = 530 * k + 370 ∧
    a (120 * k + 85) = 535 * k + 378 ∧
    a (120 * k + 86) = 520 * k + 374 ∧
    a (120 * k + 87) = 515 * k + 372 ∧
    a (120 * k + 88) = 550 * k + 402 ∧
    a (120 * k + 89) = 535 * k + 398 ∧
    a (120 * k + 90) = 500 * k + 375 := by
  obtain ⟨c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175⟩ := closedK10.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 83 = 120 * k + (3 + 80) from rfl, b_res k 80 (by decide), c160, c161]
  · rw [show 120 * k + 84 = 120 * k + (3 + 81) from rfl, b_res k 81 (by decide), c162, c163]
  · rw [show 120 * k + 85 = 120 * k + (3 + 82) from rfl, b_res k 82 (by decide), c164, c165]
  · rw [show 120 * k + 86 = 120 * k + (3 + 83) from rfl, b_res k 83 (by decide), c166, c167]
  · rw [show 120 * k + 87 = 120 * k + (3 + 84) from rfl, b_res k 84 (by decide), c168, c169]
  · rw [show 120 * k + 88 = 120 * k + (3 + 85) from rfl, b_res k 85 (by decide), c170, c171]
  · rw [show 120 * k + 89 = 120 * k + (3 + 86) from rfl, b_res k 86 (by decide), c172, c173]
  · rw [show 120 * k + 90 = 120 * k + (3 + 87) from rfl, b_res k 87 (by decide), c174, c175]

theorem a_closed11 (k : ℕ) :
    a (120 * k + 91) = 535 * k + 405 ∧
    a (120 * k + 92) = 550 * k + 421 ∧
    a (120 * k + 93) = 515 * k + 399 ∧
    a (120 * k + 94) = 520 * k + 407 ∧
    a (120 * k + 95) = 535 * k + 423 ∧
    a (120 * k + 96) = 530 * k + 424 ∧
    a (120 * k + 97) = 535 * k + 432 ∧
    a (120 * k + 98) = 520 * k + 425 := by
  obtain ⟨c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191⟩ := closedK11.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 91 = 120 * k + (3 + 88) from rfl, b_res k 88 (by decide), c176, c177]
  · rw [show 120 * k + 92 = 120 * k + (3 + 89) from rfl, b_res k 89 (by decide), c178, c179]
  · rw [show 120 * k + 93 = 120 * k + (3 + 90) from rfl, b_res k 90 (by decide), c180, c181]
  · rw [show 120 * k + 94 = 120 * k + (3 + 91) from rfl, b_res k 91 (by decide), c182, c183]
  · rw [show 120 * k + 95 = 120 * k + (3 + 92) from rfl, b_res k 92 (by decide), c184, c185]
  · rw [show 120 * k + 96 = 120 * k + (3 + 93) from rfl, b_res k 93 (by decide), c186, c187]
  · rw [show 120 * k + 97 = 120 * k + (3 + 94) from rfl, b_res k 94 (by decide), c188, c189]
  · rw [show 120 * k + 98 = 120 * k + (3 + 95) from rfl, b_res k 95 (by decide), c190, c191]

theorem a_closed12 (k : ℕ) :
    a (120 * k + 99) = 515 * k + 424 ∧
    a (120 * k + 100) = 550 * k + 457 ∧
    a (120 * k + 101) = 535 * k + 452 ∧
    a (120 * k + 102) = 500 * k + 425 ∧
    a (120 * k + 103) = 535 * k + 457 ∧
    a (120 * k + 104) = 550 * k + 476 ∧
    a (120 * k + 105) = 515 * k + 451 ∧
    a (120 * k + 106) = 520 * k + 460 := by
  obtain ⟨c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207⟩ := closedK12.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 99 = 120 * k + (3 + 96) from rfl, b_res k 96 (by decide), c192, c193]
  · rw [show 120 * k + 100 = 120 * k + (3 + 97) from rfl, b_res k 97 (by decide), c194, c195]
  · rw [show 120 * k + 101 = 120 * k + (3 + 98) from rfl, b_res k 98 (by decide), c196, c197]
  · rw [show 120 * k + 102 = 120 * k + (3 + 99) from rfl, b_res k 99 (by decide), c198, c199]
  · rw [show 120 * k + 103 = 120 * k + (3 + 100) from rfl, b_res k 100 (by decide), c200, c201]
  · rw [show 120 * k + 104 = 120 * k + (3 + 101) from rfl, b_res k 101 (by decide), c202, c203]
  · rw [show 120 * k + 105 = 120 * k + (3 + 102) from rfl, b_res k 102 (by decide), c204, c205]
  · rw [show 120 * k + 106 = 120 * k + (3 + 103) from rfl, b_res k 103 (by decide), c206, c207]

theorem a_closed13 (k : ℕ) :
    a (120 * k + 107) = 535 * k + 477 ∧
    a (120 * k + 108) = 530 * k + 476 ∧
    a (120 * k + 109) = 535 * k + 485 ∧
    a (120 * k + 110) = 520 * k + 477 ∧
    a (120 * k + 111) = 515 * k + 476 ∧
    a (120 * k + 112) = 550 * k + 512 ∧
    a (120 * k + 113) = 535 * k + 505 ∧
    a (120 * k + 114) = 500 * k + 475 := by
  obtain ⟨c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223⟩ := closedK13.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 107 = 120 * k + (3 + 104) from rfl, b_res k 104 (by decide), c208, c209]
  · rw [show 120 * k + 108 = 120 * k + (3 + 105) from rfl, b_res k 105 (by decide), c210, c211]
  · rw [show 120 * k + 109 = 120 * k + (3 + 106) from rfl, b_res k 106 (by decide), c212, c213]
  · rw [show 120 * k + 110 = 120 * k + (3 + 107) from rfl, b_res k 107 (by decide), c214, c215]
  · rw [show 120 * k + 111 = 120 * k + (3 + 108) from rfl, b_res k 108 (by decide), c216, c217]
  · rw [show 120 * k + 112 = 120 * k + (3 + 109) from rfl, b_res k 109 (by decide), c218, c219]
  · rw [show 120 * k + 113 = 120 * k + (3 + 110) from rfl, b_res k 110 (by decide), c220, c221]
  · rw [show 120 * k + 114 = 120 * k + (3 + 111) from rfl, b_res k 111 (by decide), c222, c223]

theorem a_closed14 (k : ℕ) :
    a (120 * k + 115) = 535 * k + 511 ∧
    a (120 * k + 116) = 550 * k + 532 ∧
    a (120 * k + 117) = 515 * k + 502 ∧
    a (120 * k + 118) = 520 * k + 511 ∧
    a (120 * k + 119) = 535 * k + 530 ∧
    a (120 * k + 120) = 530 * k + 529 ∧
    a (120 * k + 121) = 535 * k + 540 ∧
    a (120 * k + 122) = 520 * k + 529 := by
  obtain ⟨c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239⟩ := closedK14.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 120 * k + 115 = 120 * k + (3 + 112) from rfl, b_res k 112 (by decide), c224, c225]
  · rw [show 120 * k + 116 = 120 * k + (3 + 113) from rfl, b_res k 113 (by decide), c226, c227]
  · rw [show 120 * k + 117 = 120 * k + (3 + 114) from rfl, b_res k 114 (by decide), c228, c229]
  · rw [show 120 * k + 118 = 120 * k + (3 + 115) from rfl, b_res k 115 (by decide), c230, c231]
  · rw [show 120 * k + 119 = 120 * k + (3 + 116) from rfl, b_res k 116 (by decide), c232, c233]
  · rw [show 120 * k + 120 = 120 * k + (3 + 117) from rfl, b_res k 117 (by decide), c234, c235]
  · rw [show 120 * k + 121 = 120 * k + (3 + 118) from rfl, b_res k 118 (by decide), c236, c237]
  · rw [show 120 * k + 122 = 120 * k + (3 + 119) from rfl, b_res k 119 (by decide), c238, c239]


def controlsK : PLift ((List.range 50).map b = [1, 4, 8, 12, 17, 23, 26, 29, 36, 39, 43, 50, 52, 57, 61, 63, 73, 77, 75, 83, 91, 91, 95, 102, 105, 111, 114, 115, 127, 130, 125, 137, 146, 142, 147, 156, 159, 164, 165, 166, 182, 185, 175, 190, 201, 193, 200, 209, 211, 218]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 12, 17, 23, 26, 29, 36, 39, 43, 50, 52, 57, 61, 63, 73, 77, 75, 83, 91, 91, 95, 102, 105, 111, 114, 115, 127, 130, 125, 137, 146, 142, 147, 156, 159, 164, 165, 166, 182, 185, 175, 190, 201, 193, 200, 209, 211, 218] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 120 → dv (t + 20) + 3 * dv (t + 18) + 5 * dv (t + 16) + 6 * dv (t + 14) + 6 * dv (t + 12) + 6 * dv (t + 10) + 6 * dv (t + 8) + 6 * dv (t + 6) + 5 * dv (t + 4) + 3 * dv (t + 2) + dv (t + 0) = dv (t + 17) + 4 * dv (t + 15) + 8 * dv (t + 13) + 11 * dv (t + 11) + 11 * dv (t + 9) + 8 * dv (t + 7) + 4 * dv (t + 5) + dv (t + 3)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 120 → dv (t + 20) + 3 * dv (t + 18) + 5 * dv (t + 16) + 6 * dv (t + 14) + 6 * dv (t + 12) + 6 * dv (t + 10) + 6 * dv (t + 8) + 6 * dv (t + 6) + 5 * dv (t + 4) + 3 * dv (t + 2) + dv (t + 0) = dv (t + 17) + 4 * dv (t + 15) + 8 * dv (t + 13) + 11 * dv (t + 11) + 11 * dv (t + 9) + 8 * dv (t + 7) + 4 * dv (t + 5) + dv (t + 3) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 20) : ℤ) = -3 * (dv (t + 18) : ℤ) + (dv (t + 17) : ℤ) - 5 * (dv (t + 16) : ℤ) + 4 * (dv (t + 15) : ℤ) - 6 * (dv (t + 14) : ℤ) + 8 * (dv (t + 13) : ℤ) - 6 * (dv (t + 12) : ℤ) + 11 * (dv (t + 11) : ℤ) - 6 * (dv (t + 10) : ℤ) + 11 * (dv (t + 9) : ℤ) - 6 * (dv (t + 8) : ℤ) + 8 * (dv (t + 7) : ℤ) - 6 * (dv (t + 6) : ℤ) + 4 * (dv (t + 5) : ℤ) - 5 * (dv (t + 4) : ℤ) + (dv (t + 3) : ℤ) - 3 * (dv (t + 2) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 120 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16, e 17, e 18, e 20]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 120) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 120 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 120 → b (q + 23) + 3 * b (q + 21) + 5 * b (q + 19) + 6 * b (q + 17) + 6 * b (q + 15) + 6 * b (q + 13) + 6 * b (q + 11) + 6 * b (q + 9) + 5 * b (q + 7) + 3 * b (q + 5) + b (q + 3) = b (q + 20) + 4 * b (q + 18) + 8 * b (q + 16) + 11 * b (q + 14) + 11 * b (q + 12) + 8 * b (q + 10) + 4 * b (q + 8) + b (q + 6)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 120 → b (q + 23) + 3 * b (q + 21) + 5 * b (q + 19) + 6 * b (q + 17) + 6 * b (q + 15) + 6 * b (q + 13) + 6 * b (q + 11) + 6 * b (q + 9) + 5 * b (q + 7) + 3 * b (q + 5) + b (q + 3) = b (q + 20) + 4 * b (q + 18) + 8 * b (q + 16) + 11 * b (q + 14) + 11 * b (q + 12) + 8 * b (q + 10) + 4 * b (q + 8) + b (q + 6) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 23) : ℤ) = -3 * b (q + 21) + b (q + 20) - 5 * b (q + 19) + 4 * b (q + 18) - 6 * b (q + 17) + 8 * b (q + 16) - 6 * b (q + 15) + 11 * b (q + 14) - 6 * b (q + 13) + 11 * b (q + 12) - 6 * b (q + 11) + 8 * b (q + 10) - 6 * b (q + 9) + 4 * b (q + 8) - 5 * b (q + 7) + b (q + 6) - 3 * b (q + 5) - b (q + 3) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 120 ∨ 120 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 120 := ⟨q - 120, by omega⟩
      have h0 : (b (v + 23) : ℤ) = -3 * b (v + 21) + b (v + 20) - 5 * b (v + 19) + 4 * b (v + 18) - 6 * b (v + 17) + 8 * b (v + 16) - 6 * b (v + 15) + 11 * b (v + 14) - 6 * b (v + 13) + 11 * b (v + 12) - 6 * b (v + 11) + 8 * b (v + 10) - 6 * b (v + 9) + 4 * b (v + 8) - 5 * b (v + 7) + b (v + 6) - 3 * b (v + 5) - b (v + 3) := ih (v + 0) (by omega)
      have hd := drec v
      have s3 : (b (v + 123) : ℤ) = b (v + 3) + dv (v + 0) := by
        have h := b_step (v + 3) (le_trans (by decide : 3 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 120 = v + 123 from Nat.add_assoc _ _ _,
          show v + 3 - 3 = v + 0 from Nat.add_sub_assoc (by decide : 3 ≤ 3) v] at h
        exact_mod_cast h
      have s5 : (b (v + 125) : ℤ) = b (v + 5) + dv (v + 2) := by
        have h := b_step (v + 5) (le_trans (by decide : 3 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 120 = v + 125 from Nat.add_assoc _ _ _,
          show v + 5 - 3 = v + 2 from Nat.add_sub_assoc (by decide : 3 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 126) : ℤ) = b (v + 6) + dv (v + 3) := by
        have h := b_step (v + 6) (le_trans (by decide : 3 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 120 = v + 126 from Nat.add_assoc _ _ _,
          show v + 6 - 3 = v + 3 from Nat.add_sub_assoc (by decide : 3 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 127) : ℤ) = b (v + 7) + dv (v + 4) := by
        have h := b_step (v + 7) (le_trans (by decide : 3 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 120 = v + 127 from Nat.add_assoc _ _ _,
          show v + 7 - 3 = v + 4 from Nat.add_sub_assoc (by decide : 3 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 128) : ℤ) = b (v + 8) + dv (v + 5) := by
        have h := b_step (v + 8) (le_trans (by decide : 3 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 120 = v + 128 from Nat.add_assoc _ _ _,
          show v + 8 - 3 = v + 5 from Nat.add_sub_assoc (by decide : 3 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 129) : ℤ) = b (v + 9) + dv (v + 6) := by
        have h := b_step (v + 9) (le_trans (by decide : 3 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 120 = v + 129 from Nat.add_assoc _ _ _,
          show v + 9 - 3 = v + 6 from Nat.add_sub_assoc (by decide : 3 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 130) : ℤ) = b (v + 10) + dv (v + 7) := by
        have h := b_step (v + 10) (le_trans (by decide : 3 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 120 = v + 130 from Nat.add_assoc _ _ _,
          show v + 10 - 3 = v + 7 from Nat.add_sub_assoc (by decide : 3 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 131) : ℤ) = b (v + 11) + dv (v + 8) := by
        have h := b_step (v + 11) (le_trans (by decide : 3 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 120 = v + 131 from Nat.add_assoc _ _ _,
          show v + 11 - 3 = v + 8 from Nat.add_sub_assoc (by decide : 3 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 132) : ℤ) = b (v + 12) + dv (v + 9) := by
        have h := b_step (v + 12) (le_trans (by decide : 3 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 120 = v + 132 from Nat.add_assoc _ _ _,
          show v + 12 - 3 = v + 9 from Nat.add_sub_assoc (by decide : 3 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 133) : ℤ) = b (v + 13) + dv (v + 10) := by
        have h := b_step (v + 13) (le_trans (by decide : 3 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 120 = v + 133 from Nat.add_assoc _ _ _,
          show v + 13 - 3 = v + 10 from Nat.add_sub_assoc (by decide : 3 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 134) : ℤ) = b (v + 14) + dv (v + 11) := by
        have h := b_step (v + 14) (le_trans (by decide : 3 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 120 = v + 134 from Nat.add_assoc _ _ _,
          show v + 14 - 3 = v + 11 from Nat.add_sub_assoc (by decide : 3 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 135) : ℤ) = b (v + 15) + dv (v + 12) := by
        have h := b_step (v + 15) (le_trans (by decide : 3 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 120 = v + 135 from Nat.add_assoc _ _ _,
          show v + 15 - 3 = v + 12 from Nat.add_sub_assoc (by decide : 3 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 136) : ℤ) = b (v + 16) + dv (v + 13) := by
        have h := b_step (v + 16) (le_trans (by decide : 3 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 120 = v + 136 from Nat.add_assoc _ _ _,
          show v + 16 - 3 = v + 13 from Nat.add_sub_assoc (by decide : 3 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 137) : ℤ) = b (v + 17) + dv (v + 14) := by
        have h := b_step (v + 17) (le_trans (by decide : 3 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 120 = v + 137 from Nat.add_assoc _ _ _,
          show v + 17 - 3 = v + 14 from Nat.add_sub_assoc (by decide : 3 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 138) : ℤ) = b (v + 18) + dv (v + 15) := by
        have h := b_step (v + 18) (le_trans (by decide : 3 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 120 = v + 138 from Nat.add_assoc _ _ _,
          show v + 18 - 3 = v + 15 from Nat.add_sub_assoc (by decide : 3 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 139) : ℤ) = b (v + 19) + dv (v + 16) := by
        have h := b_step (v + 19) (le_trans (by decide : 3 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 120 = v + 139 from Nat.add_assoc _ _ _,
          show v + 19 - 3 = v + 16 from Nat.add_sub_assoc (by decide : 3 ≤ 19) v] at h
        exact_mod_cast h
      have s20 : (b (v + 140) : ℤ) = b (v + 20) + dv (v + 17) := by
        have h := b_step (v + 20) (le_trans (by decide : 3 ≤ 20) (Nat.le_add_left _ v))
        rw [show v + 20 + 120 = v + 140 from Nat.add_assoc _ _ _,
          show v + 20 - 3 = v + 17 from Nat.add_sub_assoc (by decide : 3 ≤ 20) v] at h
        exact_mod_cast h
      have s21 : (b (v + 141) : ℤ) = b (v + 21) + dv (v + 18) := by
        have h := b_step (v + 21) (le_trans (by decide : 3 ≤ 21) (Nat.le_add_left _ v))
        rw [show v + 21 + 120 = v + 141 from Nat.add_assoc _ _ _,
          show v + 21 - 3 = v + 18 from Nat.add_sub_assoc (by decide : 3 ≤ 21) v] at h
        exact_mod_cast h
      have s23 : (b (v + 143) : ℤ) = b (v + 23) + dv (v + 20) := by
        have h := b_step (v + 23) (le_trans (by decide : 3 ≤ 23) (Nat.le_add_left _ v))
        rw [show v + 23 + 120 = v + 143 from Nat.add_assoc _ _ _,
          show v + 23 - 3 = v + 20 from Nat.add_sub_assoc (by decide : 3 ≤ 23) v] at h
        exact_mod_cast h
      show (b (v + 143) : ℤ) = -3 * b (v + 141) + b (v + 140) - 5 * b (v + 139) + 4 * b (v + 138) - 6 * b (v + 137) + 8 * b (v + 136) - 6 * b (v + 135) + 11 * b (v + 134) - 6 * b (v + 133) + 11 * b (v + 132) - 6 * b (v + 131) + 8 * b (v + 130) - 6 * b (v + 129) + 4 * b (v + 128) - 5 * b (v + 127) + b (v + 126) - 3 * b (v + 125) - b (v + 123)
      linear_combination s23 - (-3) * s21 - (1) * s20 - (-5) * s19 - (4) * s18 - (-6) * s17 - (8) * s16 - (-6) * s15 - (11) * s14 - (-6) * s13 - (11) * s12 - (-6) * s11 - (8) * s10 - (-6) * s9 - (4) * s8 - (-5) * s7 - (1) * s6 - (-3) * s5 - (-1) * s3 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 22 < n → (a n : ℤ) = -3 * a (n - 2) + a (n - 3) - 5 * a (n - 4) + 4 * a (n - 5) - 6 * a (n - 6) + 8 * a (n - 7) - 6 * a (n - 8) + 11 * a (n - 9) - 6 * a (n - 10) + 11 * a (n - 11) - 6 * a (n - 12) + 8 * a (n - 13) - 6 * a (n - 14) + 4 * a (n - 15) - 5 * a (n - 16) + a (n - 17) - 3 * a (n - 18) - a (n - 20) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 23 := ⟨n - 23, by omega⟩
  rw [show q + 23 - 2 = q + 21 from Nat.add_sub_assoc (by decide : 2 ≤ 23) q, show q + 23 - 3 = q + 20 from Nat.add_sub_assoc (by decide : 3 ≤ 23) q, show q + 23 - 4 = q + 19 from Nat.add_sub_assoc (by decide : 4 ≤ 23) q, show q + 23 - 5 = q + 18 from Nat.add_sub_assoc (by decide : 5 ≤ 23) q, show q + 23 - 6 = q + 17 from Nat.add_sub_assoc (by decide : 6 ≤ 23) q, show q + 23 - 7 = q + 16 from Nat.add_sub_assoc (by decide : 7 ≤ 23) q, show q + 23 - 8 = q + 15 from Nat.add_sub_assoc (by decide : 8 ≤ 23) q, show q + 23 - 9 = q + 14 from Nat.add_sub_assoc (by decide : 9 ≤ 23) q, show q + 23 - 10 = q + 13 from Nat.add_sub_assoc (by decide : 10 ≤ 23) q, show q + 23 - 11 = q + 12 from Nat.add_sub_assoc (by decide : 11 ≤ 23) q, show q + 23 - 12 = q + 11 from Nat.add_sub_assoc (by decide : 12 ≤ 23) q, show q + 23 - 13 = q + 10 from Nat.add_sub_assoc (by decide : 13 ≤ 23) q, show q + 23 - 14 = q + 9 from Nat.add_sub_assoc (by decide : 14 ≤ 23) q, show q + 23 - 15 = q + 8 from Nat.add_sub_assoc (by decide : 15 ≤ 23) q, show q + 23 - 16 = q + 7 from Nat.add_sub_assoc (by decide : 16 ≤ 23) q, show q + 23 - 17 = q + 6 from Nat.add_sub_assoc (by decide : 17 ≤ 23) q, show q + 23 - 18 = q + 5 from Nat.add_sub_assoc (by decide : 18 ≤ 23) q, show q + 23 - 20 = q + 3 from Nat.add_sub_assoc (by decide : 20 ≤ 23) q]
  simp only [a_eq_b]
  exact b_recur q

/-- b (n - k) for k ≤ n, and [n = j]: the shapes of the coefficients of the g.f. -/
def bk (n k : ℕ) : ℕ := cond (Nat.ble k n) (b (Nat.sub n k)) 0

def ind (n j : ℕ) : ℕ := cond (Nat.beq n j) 1 0

theorem cast_bk (n k : ℕ) : ((bk n k : ℕ) : ℚ) = if k ≤ n then ((b (n - k) : ℕ) : ℚ) else 0 := by
  rw [bk]
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [if_neg h]
    cases hb : Nat.ble k n
    · simp
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem cast_ind (n j : ℕ) : ((ind n j : ℕ) : ℚ) = if n = j then 1 else 0 := by
  rw [ind]
  by_cases h : n = j
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    simp
  · rw [if_neg h, beq_ff _ _ h]
    simp

/-- The coefficients of A * DEN and NUM agree below 23, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 3 (bk n 2))) (Nat.mul 5 (bk n 4))) (Nat.mul 6 (bk n 6))) (Nat.mul 6 (bk n 8))) (Nat.mul 6 (bk n 10))) (Nat.mul 6 (bk n 12))) (Nat.mul 6 (bk n 14))) (Nat.mul 5 (bk n 16))) (Nat.mul 3 (bk n 18))) (bk n 20)) (ind n 20)) (ind n 21)) (ind n 22)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 3) (Nat.mul 4 (bk n 5))) (Nat.mul 8 (bk n 7))) (Nat.mul 11 (bk n 9))) (Nat.mul 11 (bk n 11))) (Nat.mul 8 (bk n 13))) (Nat.mul 4 (bk n 15))) (bk n 17)) (ind n 0)) (Nat.mul 4 (ind n 1))) (Nat.mul 11 (ind n 2))) (Nat.mul 23 (ind n 3))) (Nat.mul 42 (ind n 4))) (Nat.mul 67 (ind n 5))) (Nat.mul 95 (ind n 6))) (Nat.mul 125 (ind n 7))) (Nat.mul 150 (ind n 8))) (Nat.mul 168 (ind n 9))) (Nat.mul 176 (ind n 10))) (Nat.mul 171 (ind n 11))) (Nat.mul 158 (ind n 12))) (Nat.mul 132 (ind n 13))) (Nat.mul 105 (ind n 14))) (Nat.mul 73 (ind n 15))) (Nat.mul 48 (ind n 16))) (Nat.mul 25 (ind n 17))) (Nat.mul 11 (ind n 18))) (Nat.mul 3 (ind n 19))

def gfK : PLift ((allR 23 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 23, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 23) :
    1 * (b (n) : ℚ) + 3 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 1 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 5 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 4 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 6 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 8 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 6 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 11 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 6 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 11 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 6 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) - 8 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 6 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) - 4 * (if 15 ≤ n then (b (n - 15) : ℚ) else 0) + 5 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) - 1 * (if 17 ≤ n then (b (n - 17) : ℚ) else 0) + 3 * (if 18 ≤ n then (b (n - 18) : ℚ) else 0) + 1 * (if 20 ≤ n then (b (n - 20) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 4 + (if n = 2 then (1 : ℚ) else 0) * 11 + (if n = 3 then (1 : ℚ) else 0) * 23 + (if n = 4 then (1 : ℚ) else 0) * 42 + (if n = 5 then (1 : ℚ) else 0) * 67 + (if n = 6 then (1 : ℚ) else 0) * 95 + (if n = 7 then (1 : ℚ) else 0) * 125 + (if n = 8 then (1 : ℚ) else 0) * 150 + (if n = 9 then (1 : ℚ) else 0) * 168 + (if n = 10 then (1 : ℚ) else 0) * 176 + (if n = 11 then (1 : ℚ) else 0) * 171 + (if n = 12 then (1 : ℚ) else 0) * 158 + (if n = 13 then (1 : ℚ) else 0) * 132 + (if n = 14 then (1 : ℚ) else 0) * 105 + (if n = 15 then (1 : ℚ) else 0) * 73 + (if n = 16 then (1 : ℚ) else 0) * 48 + (if n = 17 then (1 : ℚ) else 0) * 25 + (if n = 18 then (1 : ℚ) else 0) * 11 + (if n = 19 then (1 : ℚ) else 0) * 3 - (if n = 20 then (1 : ℚ) else 0) * 1 - (if n = 21 then (1 : ℚ) else 0) * 1 - (if n = 22 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 23 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 23) : ℚ) + 3 * (if 2 ≤ q + 23 then (b (q + 23 - 2) : ℚ) else 0) - 1 * (if 3 ≤ q + 23 then (b (q + 23 - 3) : ℚ) else 0) + 5 * (if 4 ≤ q + 23 then (b (q + 23 - 4) : ℚ) else 0) - 4 * (if 5 ≤ q + 23 then (b (q + 23 - 5) : ℚ) else 0) + 6 * (if 6 ≤ q + 23 then (b (q + 23 - 6) : ℚ) else 0) - 8 * (if 7 ≤ q + 23 then (b (q + 23 - 7) : ℚ) else 0) + 6 * (if 8 ≤ q + 23 then (b (q + 23 - 8) : ℚ) else 0) - 11 * (if 9 ≤ q + 23 then (b (q + 23 - 9) : ℚ) else 0) + 6 * (if 10 ≤ q + 23 then (b (q + 23 - 10) : ℚ) else 0) - 11 * (if 11 ≤ q + 23 then (b (q + 23 - 11) : ℚ) else 0) + 6 * (if 12 ≤ q + 23 then (b (q + 23 - 12) : ℚ) else 0) - 8 * (if 13 ≤ q + 23 then (b (q + 23 - 13) : ℚ) else 0) + 6 * (if 14 ≤ q + 23 then (b (q + 23 - 14) : ℚ) else 0) - 4 * (if 15 ≤ q + 23 then (b (q + 23 - 15) : ℚ) else 0) + 5 * (if 16 ≤ q + 23 then (b (q + 23 - 16) : ℚ) else 0) - 1 * (if 17 ≤ q + 23 then (b (q + 23 - 17) : ℚ) else 0) + 3 * (if 18 ≤ q + 23 then (b (q + 23 - 18) : ℚ) else 0) + 1 * (if 20 ≤ q + 23 then (b (q + 23 - 20) : ℚ) else 0) =
      (if q + 23 = 0 then (1 : ℚ) else 0) * 1 + (if q + 23 = 1 then (1 : ℚ) else 0) * 4 + (if q + 23 = 2 then (1 : ℚ) else 0) * 11 + (if q + 23 = 3 then (1 : ℚ) else 0) * 23 + (if q + 23 = 4 then (1 : ℚ) else 0) * 42 + (if q + 23 = 5 then (1 : ℚ) else 0) * 67 + (if q + 23 = 6 then (1 : ℚ) else 0) * 95 + (if q + 23 = 7 then (1 : ℚ) else 0) * 125 + (if q + 23 = 8 then (1 : ℚ) else 0) * 150 + (if q + 23 = 9 then (1 : ℚ) else 0) * 168 + (if q + 23 = 10 then (1 : ℚ) else 0) * 176 + (if q + 23 = 11 then (1 : ℚ) else 0) * 171 + (if q + 23 = 12 then (1 : ℚ) else 0) * 158 + (if q + 23 = 13 then (1 : ℚ) else 0) * 132 + (if q + 23 = 14 then (1 : ℚ) else 0) * 105 + (if q + 23 = 15 then (1 : ℚ) else 0) * 73 + (if q + 23 = 16 then (1 : ℚ) else 0) * 48 + (if q + 23 = 17 then (1 : ℚ) else 0) * 25 + (if q + 23 = 18 then (1 : ℚ) else 0) * 11 + (if q + 23 = 19 then (1 : ℚ) else 0) * 3 - (if q + 23 = 20 then (1 : ℚ) else 0) * 1 - (if q + 23 = 21 then (1 : ℚ) else 0) * 1 - (if q + 23 = 22 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 23) : ℤ) = -3 * b (q + 21) + b (q + 20) - 5 * b (q + 19) + 4 * b (q + 18) - 6 * b (q + 17) + 8 * b (q + 16) - 6 * b (q + 15) + 11 * b (q + 14) - 6 * b (q + 13) + 11 * b (q + 12) - 6 * b (q + 11) + 8 * b (q + 10) - 6 * b (q + 9) + 4 * b (q + 8) - 5 * b (q + 7) + b (q + 6) - 3 * b (q + 5) - b (q + 3) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 23 - 2 = q + 21 from Nat.add_sub_assoc (by decide : 2 ≤ 23) q, show q + 23 - 3 = q + 20 from Nat.add_sub_assoc (by decide : 3 ≤ 23) q, show q + 23 - 4 = q + 19 from Nat.add_sub_assoc (by decide : 4 ≤ 23) q, show q + 23 - 5 = q + 18 from Nat.add_sub_assoc (by decide : 5 ≤ 23) q, show q + 23 - 6 = q + 17 from Nat.add_sub_assoc (by decide : 6 ≤ 23) q, show q + 23 - 7 = q + 16 from Nat.add_sub_assoc (by decide : 7 ≤ 23) q, show q + 23 - 8 = q + 15 from Nat.add_sub_assoc (by decide : 8 ≤ 23) q, show q + 23 - 9 = q + 14 from Nat.add_sub_assoc (by decide : 9 ≤ 23) q, show q + 23 - 10 = q + 13 from Nat.add_sub_assoc (by decide : 10 ≤ 23) q, show q + 23 - 11 = q + 12 from Nat.add_sub_assoc (by decide : 11 ≤ 23) q, show q + 23 - 12 = q + 11 from Nat.add_sub_assoc (by decide : 12 ≤ 23) q, show q + 23 - 13 = q + 10 from Nat.add_sub_assoc (by decide : 13 ≤ 23) q, show q + 23 - 14 = q + 9 from Nat.add_sub_assoc (by decide : 14 ≤ 23) q, show q + 23 - 15 = q + 8 from Nat.add_sub_assoc (by decide : 15 ≤ 23) q, show q + 23 - 16 = q + 7 from Nat.add_sub_assoc (by decide : 16 ≤ 23) q, show q + 23 - 17 = q + 6 from Nat.add_sub_assoc (by decide : 17 ≤ 23) q, show q + 23 - 18 = q + 5 from Nat.add_sub_assoc (by decide : 18 ≤ 23) q, show q + 23 - 20 = q + 3 from Nat.add_sub_assoc (by decide : 20 ≤ 23) q, show 2 ≤ q + 23 from le_trans (by decide : 2 ≤ 23) (Nat.le_add_left 23 q), show 3 ≤ q + 23 from le_trans (by decide : 3 ≤ 23) (Nat.le_add_left 23 q), show 4 ≤ q + 23 from le_trans (by decide : 4 ≤ 23) (Nat.le_add_left 23 q), show 5 ≤ q + 23 from le_trans (by decide : 5 ≤ 23) (Nat.le_add_left 23 q), show 6 ≤ q + 23 from le_trans (by decide : 6 ≤ 23) (Nat.le_add_left 23 q), show 7 ≤ q + 23 from le_trans (by decide : 7 ≤ 23) (Nat.le_add_left 23 q), show 8 ≤ q + 23 from le_trans (by decide : 8 ≤ 23) (Nat.le_add_left 23 q), show 9 ≤ q + 23 from le_trans (by decide : 9 ≤ 23) (Nat.le_add_left 23 q), show 10 ≤ q + 23 from le_trans (by decide : 10 ≤ 23) (Nat.le_add_left 23 q), show 11 ≤ q + 23 from le_trans (by decide : 11 ≤ 23) (Nat.le_add_left 23 q), show 12 ≤ q + 23 from le_trans (by decide : 12 ≤ 23) (Nat.le_add_left 23 q), show 13 ≤ q + 23 from le_trans (by decide : 13 ≤ 23) (Nat.le_add_left 23 q), show 14 ≤ q + 23 from le_trans (by decide : 14 ≤ 23) (Nat.le_add_left 23 q), show 15 ≤ q + 23 from le_trans (by decide : 15 ≤ 23) (Nat.le_add_left 23 q), show 16 ≤ q + 23 from le_trans (by decide : 16 ≤ 23) (Nat.le_add_left 23 q), show 17 ≤ q + 23 from le_trans (by decide : 17 ≤ 23) (Nat.le_add_left 23 q), show 18 ≤ q + 23 from le_trans (by decide : 18 ≤ 23) (Nat.le_add_left 23 q), show 20 ≤ q + 23 from le_trans (by decide : 20 ≤ 23) (Nat.le_add_left 23 q), show ¬ q + 23 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 18 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 18 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 19 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 19 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 20 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 20 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 21 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 21 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 22 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 22 < 23) (Nat.le_add_left 23 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = C 1 * A + C 3 * (A * X ^ 2) - C 1 * (A * X ^ 3) + C 5 * (A * X ^ 4) - C 4 * (A * X ^ 5) + C 6 * (A * X ^ 6) - C 8 * (A * X ^ 7) + C 6 * (A * X ^ 8) - C 11 * (A * X ^ 9) + C 6 * (A * X ^ 10) - C 11 * (A * X ^ 11) + C 6 * (A * X ^ 12) - C 8 * (A * X ^ 13) + C 6 * (A * X ^ 14) - C 4 * (A * X ^ 15) + C 5 * (A * X ^ 16) - C 1 * (A * X ^ 17) + C 3 * (A * X ^ 18) + C 1 * (A * X ^ 20) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-X ^ 22 - X ^ 21 - X ^ 20 + 3 * X ^ 19 + 11 * X ^ 18 + 25 * X ^ 17 + 48 * X ^ 16 + 73 * X ^ 15 + 105 * X ^ 14 + 132 * X ^ 13 + 158 * X ^ 12 + 171 * X ^ 11 + 176 * X ^ 10 + 168 * X ^ 9 + 150 * X ^ 8 + 125 * X ^ 7 + 95 * X ^ 6 + 67 * X ^ 5 + 42 * X ^ 4 + 23 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 4 + X ^ 2 * C 11 + X ^ 3 * C 23 + X ^ 4 * C 42 + X ^ 5 * C 67 + X ^ 6 * C 95 + X ^ 7 * C 125 + X ^ 8 * C 150 + X ^ 9 * C 168 + X ^ 10 * C 176 + X ^ 11 * C 171 + X ^ 12 * C 158 + X ^ 13 * C 132 + X ^ 14 * C 105 + X ^ 15 * C 73 + X ^ 16 * C 48 + X ^ 17 * C 25 + X ^ 18 * C 11 + X ^ 19 * C 3 - X ^ 20 * C 1 - X ^ 21 * C 1 - X ^ 22 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 22 - X ^ 21 - X ^ 20 + 3 * X ^ 19 + 11 * X ^ 18 + 25 * X ^ 17 + 48 * X ^ 16 + 73 * X ^ 15 + 105 * X ^ 14 + 132 * X ^ 13 + 158 * X ^ 12 + 171 * X ^ 11 + 176 * X ^ 10 + 168 * X ^ 9 + 150 * X ^ 8 + 125 * X ^ 7 + 95 * X ^ 6 + 67 * X ^ 5 + 42 * X ^ 4 + 23 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 23 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 23 := ⟨n - 23, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 22 - X ^ 21 - X ^ 20 + 3 * X ^ 19 + 11 * X ^ 18 + 25 * X ^ 17 + 48 * X ^ 16 + 73 * X ^ 15 + 105 * X ^ 14 + 132 * X ^ 13 + 158 * X ^ 12 + 171 * X ^ 11 + 176 * X ^ 10 + 168 * X ^ 9 + 150 * X ^ 8 + 125 * X ^ 7 + 95 * X ^ 6 + 67 * X ^ 5 + 42 * X ^ 4 + 23 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 22 < n → (a n : ℤ) = -3 * a (n - 2) + a (n - 3) - 5 * a (n - 4) + 4 * a (n - 5) - 6 * a (n - 6) + 8 * a (n - 7) - 6 * a (n - 8) + 11 * a (n - 9) - 6 * a (n - 10) + 11 * a (n - 11) - 6 * a (n - 12) + 8 * a (n - 13) - 6 * a (n - 14) + 4 * a (n - 15) - 5 * a (n - 16) + a (n - 17) - 3 * a (n - 18) - a (n - 20) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 12, 17, 23, 26, 29, 36, 39, 43, 50, 52, 57, 61, 63, 73, 77, 75, 83, 91, 91, 95, 102, 105, 111, 114, 115, 127, 130, 125, 137, 146, 142, 147, 156, 159, 164, 165, 166, 182, 185, 175, 190, 201, 193, 200, 209, 211, 218] := Count.controls

/-- The step a(n + 120) = a(n) + Count.dv (n - 3) for n ≥ 3. -/
theorem a_step (n : ℕ) (hn : 3 ≤ n) : a (n + 120) = a n + Count.dv (n - 3) := Count.a_step n hn

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 0 .. 7. -/
theorem a_closed0 (k : ℕ) :
    a (120 * k + 3) = 515 * k + 12 ∧
    a (120 * k + 4) = 550 * k + 17 ∧
    a (120 * k + 5) = 535 * k + 23 ∧
    a (120 * k + 6) = 500 * k + 26 ∧
    a (120 * k + 7) = 535 * k + 29 ∧
    a (120 * k + 8) = 550 * k + 36 ∧
    a (120 * k + 9) = 515 * k + 39 ∧
    a (120 * k + 10) = 520 * k + 43 := Count.a_closed0 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 8 .. 15. -/
theorem a_closed1 (k : ℕ) :
    a (120 * k + 11) = 535 * k + 50 ∧
    a (120 * k + 12) = 530 * k + 52 ∧
    a (120 * k + 13) = 535 * k + 57 ∧
    a (120 * k + 14) = 520 * k + 61 ∧
    a (120 * k + 15) = 515 * k + 63 ∧
    a (120 * k + 16) = 550 * k + 73 ∧
    a (120 * k + 17) = 535 * k + 77 ∧
    a (120 * k + 18) = 500 * k + 75 := Count.a_closed1 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 16 .. 23. -/
theorem a_closed2 (k : ℕ) :
    a (120 * k + 19) = 535 * k + 83 ∧
    a (120 * k + 20) = 550 * k + 91 ∧
    a (120 * k + 21) = 515 * k + 91 ∧
    a (120 * k + 22) = 520 * k + 95 ∧
    a (120 * k + 23) = 535 * k + 102 ∧
    a (120 * k + 24) = 530 * k + 105 ∧
    a (120 * k + 25) = 535 * k + 111 ∧
    a (120 * k + 26) = 520 * k + 114 := Count.a_closed2 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 24 .. 31. -/
theorem a_closed3 (k : ℕ) :
    a (120 * k + 27) = 515 * k + 115 ∧
    a (120 * k + 28) = 550 * k + 127 ∧
    a (120 * k + 29) = 535 * k + 130 ∧
    a (120 * k + 30) = 500 * k + 125 ∧
    a (120 * k + 31) = 535 * k + 137 ∧
    a (120 * k + 32) = 550 * k + 146 ∧
    a (120 * k + 33) = 515 * k + 142 ∧
    a (120 * k + 34) = 520 * k + 147 := Count.a_closed3 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 32 .. 39. -/
theorem a_closed4 (k : ℕ) :
    a (120 * k + 35) = 535 * k + 156 ∧
    a (120 * k + 36) = 530 * k + 159 ∧
    a (120 * k + 37) = 535 * k + 164 ∧
    a (120 * k + 38) = 520 * k + 165 ∧
    a (120 * k + 39) = 515 * k + 166 ∧
    a (120 * k + 40) = 550 * k + 182 ∧
    a (120 * k + 41) = 535 * k + 185 ∧
    a (120 * k + 42) = 500 * k + 175 := Count.a_closed4 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 40 .. 47. -/
theorem a_closed5 (k : ℕ) :
    a (120 * k + 43) = 535 * k + 190 ∧
    a (120 * k + 44) = 550 * k + 201 ∧
    a (120 * k + 45) = 515 * k + 193 ∧
    a (120 * k + 46) = 520 * k + 200 ∧
    a (120 * k + 47) = 535 * k + 209 ∧
    a (120 * k + 48) = 530 * k + 211 ∧
    a (120 * k + 49) = 535 * k + 218 ∧
    a (120 * k + 50) = 520 * k + 217 := Count.a_closed5 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 48 .. 55. -/
theorem a_closed6 (k : ℕ) :
    a (120 * k + 51) = 515 * k + 219 ∧
    a (120 * k + 52) = 550 * k + 237 ∧
    a (120 * k + 53) = 535 * k + 237 ∧
    a (120 * k + 54) = 500 * k + 225 ∧
    a (120 * k + 55) = 535 * k + 243 ∧
    a (120 * k + 56) = 550 * k + 257 ∧
    a (120 * k + 57) = 515 * k + 245 ∧
    a (120 * k + 58) = 520 * k + 251 := Count.a_closed6 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 56 .. 63. -/
theorem a_closed7 (k : ℕ) :
    a (120 * k + 59) = 535 * k + 263 ∧
    a (120 * k + 60) = 530 * k + 264 ∧
    a (120 * k + 61) = 535 * k + 272 ∧
    a (120 * k + 62) = 520 * k + 269 ∧
    a (120 * k + 63) = 515 * k + 269 ∧
    a (120 * k + 64) = 550 * k + 292 ∧
    a (120 * k + 65) = 535 * k + 291 ∧
    a (120 * k + 66) = 500 * k + 276 := Count.a_closed7 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 64 .. 71. -/
theorem a_closed8 (k : ℕ) :
    a (120 * k + 67) = 535 * k + 297 ∧
    a (120 * k + 68) = 550 * k + 311 ∧
    a (120 * k + 69) = 515 * k + 296 ∧
    a (120 * k + 70) = 520 * k + 303 ∧
    a (120 * k + 71) = 535 * k + 317 ∧
    a (120 * k + 72) = 530 * k + 317 ∧
    a (120 * k + 73) = 535 * k + 325 ∧
    a (120 * k + 74) = 520 * k + 321 := Count.a_closed8 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 72 .. 79. -/
theorem a_closed9 (k : ℕ) :
    a (120 * k + 75) = 515 * k + 321 ∧
    a (120 * k + 76) = 550 * k + 348 ∧
    a (120 * k + 77) = 535 * k + 344 ∧
    a (120 * k + 78) = 500 * k + 325 ∧
    a (120 * k + 79) = 535 * k + 350 ∧
    a (120 * k + 80) = 550 * k + 366 ∧
    a (120 * k + 81) = 515 * k + 349 ∧
    a (120 * k + 82) = 520 * k + 355 := Count.a_closed9 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 80 .. 87. -/
theorem a_closed10 (k : ℕ) :
    a (120 * k + 83) = 535 * k + 370 ∧
    a (120 * k + 84) = 530 * k + 370 ∧
    a (120 * k + 85) = 535 * k + 378 ∧
    a (120 * k + 86) = 520 * k + 374 ∧
    a (120 * k + 87) = 515 * k + 372 ∧
    a (120 * k + 88) = 550 * k + 402 ∧
    a (120 * k + 89) = 535 * k + 398 ∧
    a (120 * k + 90) = 500 * k + 375 := Count.a_closed10 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 88 .. 95. -/
theorem a_closed11 (k : ℕ) :
    a (120 * k + 91) = 535 * k + 405 ∧
    a (120 * k + 92) = 550 * k + 421 ∧
    a (120 * k + 93) = 515 * k + 399 ∧
    a (120 * k + 94) = 520 * k + 407 ∧
    a (120 * k + 95) = 535 * k + 423 ∧
    a (120 * k + 96) = 530 * k + 424 ∧
    a (120 * k + 97) = 535 * k + 432 ∧
    a (120 * k + 98) = 520 * k + 425 := Count.a_closed11 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 96 .. 103. -/
theorem a_closed12 (k : ℕ) :
    a (120 * k + 99) = 515 * k + 424 ∧
    a (120 * k + 100) = 550 * k + 457 ∧
    a (120 * k + 101) = 535 * k + 452 ∧
    a (120 * k + 102) = 500 * k + 425 ∧
    a (120 * k + 103) = 535 * k + 457 ∧
    a (120 * k + 104) = 550 * k + 476 ∧
    a (120 * k + 105) = 515 * k + 451 ∧
    a (120 * k + 106) = 520 * k + 460 := Count.a_closed12 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 104 .. 111. -/
theorem a_closed13 (k : ℕ) :
    a (120 * k + 107) = 535 * k + 477 ∧
    a (120 * k + 108) = 530 * k + 476 ∧
    a (120 * k + 109) = 535 * k + 485 ∧
    a (120 * k + 110) = 520 * k + 477 ∧
    a (120 * k + 111) = 515 * k + 476 ∧
    a (120 * k + 112) = 550 * k + 512 ∧
    a (120 * k + 113) = 535 * k + 505 ∧
    a (120 * k + 114) = 500 * k + 475 := Count.a_closed13 k

/-- The closed form for n ≥ 3 with n - 3 mod 120 in 112 .. 119. -/
theorem a_closed14 (k : ℕ) :
    a (120 * k + 115) = 535 * k + 511 ∧
    a (120 * k + 116) = 550 * k + 532 ∧
    a (120 * k + 117) = 515 * k + 502 ∧
    a (120 * k + 118) = 520 * k + 511 ∧
    a (120 * k + 119) = 535 * k + 530 ∧
    a (120 * k + 120) = 530 * k + 529 ∧
    a (120 * k + 121) = 535 * k + 540 ∧
    a (120 * k + 122) = 520 * k + 529 := Count.a_closed14 k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 22 - X ^ 21 - X ^ 20 + 3 * X ^ 19 + 11 * X ^ 18 + 25 * X ^ 17 + 48 * X ^ 16 + 73 * X ^ 15 + 105 * X ^ 14 + 132 * X ^ 13 + 158 * X ^ 12 + 171 * X ^ 11 + 176 * X ^ 10 + 168 * X ^ 9 + 150 * X ^ 8 + 125 * X ^ 7 + 95 * X ^ 6 + 67 * X ^ 5 + 42 * X ^ 4 + 23 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 ∧
    ∀ n : ℕ, 22 < n → (a n : ℤ) = -3 * a (n - 2) + a (n - 3) - 5 * a (n - 4) + 4 * a (n - 5) - 6 * a (n - 6) + 8 * a (n - 7) - 6 * a (n - 8) + 11 * a (n - 9) - 6 * a (n - 10) + 11 * a (n - 11) - 6 * a (n - 12) + 8 * a (n - 13) - 6 * a (n - 14) + 4 * a (n - 15) - 5 * a (n - 16) + a (n - 17) - 3 * a (n - 18) - a (n - 20) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a311542

theorem OMA.solution : type_of% @OMA.S_oeis_a311542.main :=
  OMA.S_oeis_a311542.conjecture
