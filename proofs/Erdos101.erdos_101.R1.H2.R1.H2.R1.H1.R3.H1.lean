import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H1: a 1/27 share of a family of triples with distinct
-- entries is rainbow for some partition of the points into three classes V1, V2, V3.
-- Encode a coloring as a set of point-color pairs with at most one color per point, and a triple t as
-- the three pairs (t.1, 0), (t.2.1, 1), (t.2.2, 2). Coloring one point at a time, each choice among the
-- three colors keeps a triple through that point exactly when it gives the right color, and then the
-- triple's weight triples; averaging over the three colors gives a choice that does not decrease the
-- weighted count. The weights start at 3 and end at 81 for the triples kept, so 3 |T| <= 81 |T1|.

namespace OMAStepE101Rainbow

open Finset

section Greedy

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

theorem greedy (cls : α → β) (S : ι → Finset α) (D : Finset ι)
    (hD : ∀ e ∈ D, (S e).card ≤ 4 ∧ Set.InjOn cls ↑(S e)) (B : Finset β) :
    ∀ Y : Finset α,
      (∀ x ∈ Y, cls x ∈ B → (Y.filter (fun y => cls y = cls x)).card ≤ 3) →
      Set.InjOn cls ↑(Y.filter (fun y => cls y ∉ B)) →
      ∃ Y' ⊆ Y, Set.InjOn cls ↑Y' ∧
        ∑ e ∈ D.filter (fun e => S e ⊆ Y), 3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) ≤
          81 * (D.filter (fun e => S e ⊆ Y')).card := by
  induction B using Finset.induction_on with
  | empty =>
    intro Y _ hinj
    refine ⟨Y, Finset.Subset.refl Y, ?_, ?_⟩
    · have hY : Y.filter (fun y => cls y ∉ (∅ : Finset β)) = Y :=
        Finset.filter_true_of_mem (fun y _ => Finset.notMem_empty _)
      rwa [hY] at hinj
    · have h0 : ∀ e ∈ D.filter (fun e => S e ⊆ Y),
          3 ^ (4 - ((S e).filter (fun y => cls y ∈ (∅ : Finset β))).card) = 81 := by
        intro e _
        rw [Finset.filter_false_of_mem (fun y _ => Finset.notMem_empty _)]
        simp
      rw [Finset.sum_congr rfl h0, Finset.sum_const, smul_eq_mul, mul_comm]
  | insert b B hb ih =>
    intro Y hfib hinj
    by_cases hF : ∃ y ∈ Y, cls y = b
    · obtain ⟨y₀, hy₀Y, hy₀b⟩ := hF
      have hFne : (Y.filter (fun y => cls y = b)).Nonempty :=
        ⟨y₀, Finset.mem_filter.mpr ⟨hy₀Y, hy₀b⟩⟩
      have hFcard : (Y.filter (fun y => cls y = b)).card ≤ 3 := by
        have h := hfib y₀ hy₀Y (by rw [hy₀b]; exact Finset.mem_insert_self b B)
        rwa [hy₀b] at h
      have hstep : ∀ x ∈ Y.filter (fun y => cls y = b),
          ∃ Y' ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x), Set.InjOn cls ↑Y' ∧
            ∑ e ∈ D.filter (fun e => S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x)),
              3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) ≤
            81 * (D.filter (fun e => S e ⊆ Y')).card := by
        intro x hx
        apply ih
        · intro z hz hzB
          have hzY : z ∈ Y := (Finset.mem_filter.mp hz).1
          refine le_trans (Finset.card_le_card ?_) (hfib z hzY (Finset.mem_insert_of_mem hzB))
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw'.1).1, hw'.2⟩
        · intro z₁ hz₁ z₂ hz₂ heq
          have h₁ := Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)
          have h₂ := Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)
          have h₁' := Finset.mem_filter.mp h₁.1
          have h₂' := Finset.mem_filter.mp h₂.1
          by_cases hcb : cls z₁ = b
          · have hcb2 : cls z₂ = b := heq.symm.trans hcb
            rcases h₁'.2 with h | h
            · exact absurd hcb h
            rcases h₂'.2 with h' | h'
            · exact absurd hcb2 h'
            exact h.trans h'.symm
          · have hcb2 : cls z₂ ≠ b := fun h => hcb (heq.trans h)
            refine hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h₁'.1, ?_⟩))
              (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h₂'.1, ?_⟩)) heq
            · rw [Finset.mem_insert, not_or]
              exact ⟨hcb, h₁.2⟩
            · rw [Finset.mem_insert, not_or]
              exact ⟨hcb2, h₂.2⟩
      have hterm : ∀ e ∈ D, S e ⊆ Y →
          3 ^ (4 - ((S e).filter (fun y => cls y ∈ insert b B)).card) *
              (Y.filter (fun y => cls y = b)).card ≤
            ∑ x ∈ Y.filter (fun y => cls y = b),
              if S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) then
                3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) else 0 := by
        intro e he hSY
        by_cases hmeet : ∃ y ∈ S e, cls y = b
        · obtain ⟨y, hyS, hyb⟩ := hmeet
          have hyF : y ∈ Y.filter (fun y => cls y = b) := Finset.mem_filter.mpr ⟨hSY hyS, hyb⟩
          have huniq : ∀ z ∈ S e, cls z = b → z = y := fun z hz hzb =>
            (hD e he).2 (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hyS) (hzb.trans hyb.symm)
          have hzero : ∀ x ∈ Y.filter (fun y => cls y = b), x ≠ y →
              (if S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) then
                3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) else 0) = 0 := by
            intro x _ hxy
            rw [if_neg]
            intro hsub
            rcases (Finset.mem_filter.mp (hsub hyS)).2 with h | h
            · exact h hyb
            · exact hxy h.symm
          have hsubY : S e ⊆ Y.filter (fun y' => cls y' ≠ b ∨ y' = y) := by
            intro z hz
            refine Finset.mem_filter.mpr ⟨hSY hz, ?_⟩
            by_cases hzb : cls z = b
            · exact Or.inr (huniq z hz hzb)
            · exact Or.inl hzb
          rw [Finset.sum_eq_single_of_mem y hyF hzero, if_pos hsubY]
          have hins : (S e).filter (fun z => cls z ∈ insert b B) =
              insert y ((S e).filter (fun z => cls z ∈ B)) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hz, hzb | hzB⟩
              · exact Or.inl (huniq z hz hzb)
              · exact Or.inr ⟨hz, hzB⟩
            · rintro (rfl | ⟨hz, hzB⟩)
              · exact ⟨hyS, Or.inl hyb⟩
              · exact ⟨hz, Or.inr hzB⟩
          have hynot : y ∉ (S e).filter (fun z => cls z ∈ B) := by
            intro h
            have h' := (Finset.mem_filter.mp h).2
            rw [hyb] at h'
            exact hb h'
          have hk4 : ((S e).filter (fun z => cls z ∈ insert b B)).card ≤ 4 :=
            (Finset.card_filter_le _ _).trans (hD e he).1
          rw [hins, Finset.card_insert_of_notMem hynot] at hk4 ⊢
          generalize ((S e).filter (fun z => cls z ∈ B)).card = k at hk4 ⊢
          obtain ⟨j, hj⟩ : ∃ j, 4 - k = j + 1 := ⟨3 - k, by omega⟩
          rw [hj, show 4 - (k + 1) = j by omega, pow_succ]
          exact Nat.mul_le_mul_left _ hFcard
        · push_neg at hmeet
          have hsubAll : ∀ x ∈ Y.filter (fun y => cls y = b),
              S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) :=
            fun x _ z hz => Finset.mem_filter.mpr ⟨hSY hz, Or.inl (hmeet z hz)⟩
          rw [Finset.sum_congr rfl (fun x hx => if_pos (hsubAll x hx)), Finset.sum_const,
            smul_eq_mul]
          have hfeq : (S e).filter (fun z => cls z ∈ insert b B) =
              (S e).filter (fun z => cls z ∈ B) := by
            refine Finset.filter_congr fun z hz => ?_
            rw [Finset.mem_insert]
            have := hmeet z hz
            tauto
          rw [hfeq]
          exact (mul_comm _ _).le
      have havg : (∑ e ∈ D.filter (fun e => S e ⊆ Y),
            3 ^ (4 - ((S e).filter (fun y => cls y ∈ insert b B)).card)) *
              (Y.filter (fun y => cls y = b)).card ≤
          ∑ x ∈ Y.filter (fun y => cls y = b),
            ∑ e ∈ D.filter (fun e => S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x)),
              3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        calc ∑ e ∈ D, (if S e ⊆ Y then
                3 ^ (4 - ((S e).filter (fun y => cls y ∈ insert b B)).card) *
                  (Y.filter (fun y => cls y = b)).card else 0)
            ≤ ∑ e ∈ D, ∑ x ∈ Y.filter (fun y => cls y = b),
                (if S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) then
                  3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) else 0) := by
              refine Finset.sum_le_sum fun e he => ?_
              by_cases hSY : S e ⊆ Y
              · rw [if_pos hSY]
                exact hterm e he hSY
              · rw [if_neg hSY]
                exact Nat.zero_le _
          _ = ∑ x ∈ Y.filter (fun y => cls y = b), ∑ e ∈ D,
                (if S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) then
                  3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun x _ => (Finset.sum_filter _ _).symm)
      have hle : ∑ x ∈ Y.filter (fun y => cls y = b), (∑ e ∈ D.filter (fun e => S e ⊆ Y),
            3 ^ (4 - ((S e).filter (fun y => cls y ∈ insert b B)).card)) ≤
          ∑ x ∈ Y.filter (fun y => cls y = b),
            ∑ e ∈ D.filter (fun e => S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x)),
              3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        exact havg
      obtain ⟨x, hxF, hx⟩ := Finset.exists_le_of_sum_le hFne hle
      obtain ⟨Y', hY'sub, hY'inj, hY'bound⟩ := hstep x hxF
      exact ⟨Y', hY'sub.trans (Finset.filter_subset _ _), hY'inj, hx.trans hY'bound⟩
    · push_neg at hF
      have hYB : Y.filter (fun y => cls y ∉ B) = Y.filter (fun y => cls y ∉ insert b B) := by
        refine Finset.filter_congr fun y hy => ?_
        rw [Finset.mem_insert]
        have := hF y hy
        tauto
      obtain ⟨Y', hY'sub, hY'inj, hY'bound⟩ := ih Y
        (fun x hx hxB => hfib x hx (Finset.mem_insert_of_mem hxB)) (by rw [hYB]; exact hinj)
      refine ⟨Y', hY'sub, hY'inj, le_trans (le_of_eq ?_) hY'bound⟩
      refine Finset.sum_congr rfl fun e he => ?_
      have hSY := (Finset.mem_filter.mp he).2
      have hfeq : (S e).filter (fun z => cls z ∈ insert b B) =
          (S e).filter (fun z => cls z ∈ B) := by
        refine Finset.filter_congr fun z hz => ?_
        rw [Finset.mem_insert]
        have := hF z (hSY hz)
        tauto
      rw [hfeq]

end Greedy

section Rainbow

open EuclideanGeometry
open scoped Classical

/-- The points that receive color `c`. -/
noncomputable def colorClass (Y : Finset (ℝ² × Fin 3)) (c : Fin 3) : Finset ℝ² :=
  (Y.filter (fun y => y.2 = c)).image Prod.fst

lemma colorClass_disjoint {Y : Finset (ℝ² × Fin 3)}
    (hY : Set.InjOn Prod.fst (Y : Set (ℝ² × Fin 3))) {c d : Fin 3} (hcd : c ≠ d) :
    Disjoint (colorClass Y c) (colorClass Y d) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hb
  have hy' := Finset.mem_filter.mp hy
  have hz' := Finset.mem_filter.mp hz
  have hyz := hY (Finset.mem_coe.mpr hz'.1) (Finset.mem_coe.mpr hy'.1) hzy
  apply hcd
  rw [← hy'.2, ← hz'.2, hyz]

lemma colorClass_subset {Y : Finset (ℝ² × Fin 3)} {S : Finset ℝ²}
    (hY : Y ⊆ S ×ˢ (Finset.univ : Finset (Fin 3))) (c : Fin 3) : colorClass Y c ⊆ S := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_product.mp (hY (Finset.mem_filter.mp hy).1)).1

lemma mem_colorClass {Y : Finset (ℝ² × Fin 3)} {x : ℝ²} {c : Fin 3} (h : (x, c) ∈ Y) :
    x ∈ colorClass Y c :=
  Finset.mem_image.mpr ⟨(x, c), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem rainbow (S : Finset ℝ²) (T : Finset (S × S × S))
    (hT : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) :
    ∃ V1 V2 V3 : Finset ℝ², V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ T1 ⊆ T, T.card ≤ 27 * T1.card ∧
        ∀ t ∈ T1, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 := by
  obtain ⟨F, hFdef⟩ : ∃ F : (S × S × S) → Finset (ℝ² × Fin 3), ∀ t,
      F t = {((t.1 : ℝ²), 0), ((t.2.1 : ℝ²), 1), ((t.2.2 : ℝ²), 2)} := ⟨_, fun t => rfl⟩
  have hmem0 : ∀ t, ((t.1 : ℝ²), (0 : Fin 3)) ∈ F t := fun t => by
    rw [hFdef]
    exact Finset.mem_insert_self _ _
  have hmem1 : ∀ t, ((t.2.1 : ℝ²), (1 : Fin 3)) ∈ F t := fun t => by
    rw [hFdef]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmem2 : ∀ t, ((t.2.2 : ℝ²), (2 : Fin 3)) ∈ F t := fun t => by
    rw [hFdef]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hle3 : ∀ t, (F t).card ≤ 3 := fun t => by
    rw [hFdef]
    exact Finset.card_le_three
  have hF : ∀ t ∈ T, (F t).card ≤ 4 ∧
      Set.InjOn (Prod.fst : ℝ² × Fin 3 → ℝ²) (F t : Set (ℝ² × Fin 3)) := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := hT t ht
    have h12' : (t.1 : ℝ²) ≠ t.2.1 := fun h => h12 (Subtype.ext h)
    have h13' : (t.1 : ℝ²) ≠ t.2.2 := fun h => h13 (Subtype.ext h)
    have h23' : (t.2.1 : ℝ²) ≠ t.2.2 := fun h => h23 (Subtype.ext h)
    refine ⟨(hle3 t).trans (by norm_num), ?_⟩
    intro a ha b hb hab
    rw [Finset.mem_coe, hFdef] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  have hfib : ∀ x ∈ S ×ˢ (Finset.univ : Finset (Fin 3)), x.1 ∈ S →
      ((S ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun y => y.1 = x.1)).card ≤ 3 := by
    intro x _ _
    calc _ ≤ (({x.1} : Finset ℝ²) ×ˢ (Finset.univ : Finset (Fin 3))).card := by
          apply Finset.card_le_card
          intro y hy
          have hy' := Finset.mem_filter.mp hy
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hy'.2, Finset.mem_univ _⟩
      _ = 3 := by simp
  have hinj : Set.InjOn (Prod.fst : ℝ² × Fin 3 → ℝ²)
      (((S ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun y => y.1 ∉ S) :
        Finset (ℝ² × Fin 3)) : Set (ℝ² × Fin 3)) := by
    have hempty : (S ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun y => y.1 ∉ S) = ∅ :=
      Finset.filter_false_of_mem (fun y hy h => h (Finset.mem_product.mp hy).1)
    rw [hempty, Finset.coe_empty]
    exact Set.injOn_empty _
  obtain ⟨Y', hY'sub, hY'inj, hbound⟩ := greedy Prod.fst F T hF S
    (S ×ˢ (Finset.univ : Finset (Fin 3))) hfib hinj
  have hsubY : ∀ t ∈ T, F t ⊆ S ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro t _ y hy
    rw [hFdef] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_product.mpr ⟨t.1.2, Finset.mem_univ _⟩
    · exact Finset.mem_product.mpr ⟨t.2.1.2, Finset.mem_univ _⟩
    · exact Finset.mem_product.mpr ⟨t.2.2.2, Finset.mem_univ _⟩
  have hsum : 3 * T.card ≤ ∑ e ∈ T.filter (fun e => F e ⊆ S ×ˢ (Finset.univ : Finset (Fin 3))),
      3 ^ (4 - ((F e).filter (fun y => y.1 ∈ S)).card) := by
    rw [Finset.filter_true_of_mem hsubY]
    have h3 : ∀ e ∈ T, 3 ≤ 3 ^ (4 - ((F e).filter (fun y => y.1 ∈ S)).card) := by
      intro e _
      have hk : ((F e).filter (fun y => y.1 ∈ S)).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans (hle3 e)
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (4 - ((F e).filter (fun y => y.1 ∈ S)).card) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 3 * T.card = ∑ e ∈ T, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum h3
  have hfinal := hsum.trans hbound
  refine ⟨colorClass Y' 0, colorClass Y' 1, colorClass Y' 2,
    colorClass_subset hY'sub 0, colorClass_subset hY'sub 1, colorClass_subset hY'sub 2,
    colorClass_disjoint hY'inj (by decide), colorClass_disjoint hY'inj (by decide),
    colorClass_disjoint hY'inj (by decide), T.filter (fun e => F e ⊆ Y'),
    Finset.filter_subset _ _, by omega, ?_⟩
  intro t ht
  have hsub := (Finset.mem_filter.mp ht).2
  exact ⟨mem_colorClass (hsub (hmem0 t)), mem_colorClass (hsub (hmem1 t)),
    mem_colorClass (hsub (hmem2 t))⟩

end Rainbow

end OMAStepE101Rainbow

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H1 :=
  fun S T hT => OMAStepE101Rainbow.rainbow S T hT
