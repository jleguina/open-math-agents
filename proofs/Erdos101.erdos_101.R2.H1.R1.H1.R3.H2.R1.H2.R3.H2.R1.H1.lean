import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R3.H2.R1.H1: a random 4-coloring followed by peeling.
-- For a quadruple q with distinct coordinates, the colorings c : W -> Fin 4 giving its coordinates the
-- colors 0, 1, 2, 3 are those with four prescribed values, 4 ^ (n - 4) of the 4 ^ n colorings, so some
-- coloring keeps a set Q' of at least |Q| / 256 quadruples. Then peel Q' with theta = mu n / 512: among
-- sets X of pairs (coordinate, value) with |Q'| - theta |X| <= |keep X| take one of largest size. Only
-- the n pairs (c v, v) can occur, since a quadruple of Q' has its k-th coordinate in color class k, so
-- the result keeps at least |Q'| - theta n >= mu n ^ 2 / 256 - mu n ^ 2 / 512 quadruples, and a
-- coordinate fiber below theta would let X grow.

namespace OMAStepE101ColorPeel

open Finset
open scoped Classical

/-- The elements of `E` whose `f k` values avoid all pairs `(k, v)` of `X`. -/
noncomputable def keep {T V ι : Type*} (f : ι → T → V) (E : Finset T) (X : Finset (ι × V)) :
    Finset T :=
  E.filter (fun t => ∀ kv ∈ X, f kv.1 t ≠ kv.2)

/-- Peeling when only the pairs of `Y` can occur. -/
theorem peelY {T V ι : Type*} (f : ι → T → V) (θ : ℝ) (hθ : 0 ≤ θ) (E : Finset T)
    (Y : Finset (ι × V)) (hY : ∀ e ∈ E, ∀ k, (k, f k e) ∈ Y) :
    ∃ U ⊆ E, (E.card : ℝ) - θ * Y.card ≤ U.card ∧
      ∀ e ∈ U, ∀ k, θ ≤ ((U.filter (fun t => f k t = f k e)).card : ℝ) := by
  have h0 : (∅ : Finset (ι × V)) ∈ Y.powerset.filter
      (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card) := by
    rw [mem_filter]
    refine ⟨empty_mem_powerset _, ?_⟩
    have hk : keep f E ∅ = E := by
      unfold keep
      exact filter_true_of_mem (fun t _ kv hkv => absurd hkv (notMem_empty kv))
    rw [hk, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXG, hmax⟩ := exists_max_image (Y.powerset.filter
      (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card)) card ⟨∅, h0⟩
  obtain ⟨hXY, hXgood⟩ := mem_filter.mp hXG
  rw [mem_powerset] at hXY
  refine ⟨keep f E X, filter_subset _ _, ?_, ?_⟩
  · have hXc : (X.card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hXY
    have := mul_le_mul_of_nonneg_left hXc hθ
    linarith
  · intro e he k
    by_contra hlt
    push_neg at hlt
    have heE : e ∈ E := (mem_filter.mp he).1
    have hkX : (k, f k e) ∉ X := by
      intro h
      exact (mem_filter.mp he).2 (k, f k e) h rfl
    have hins : keep f E (insert (k, f k e) X) =
        (keep f E X).filter (fun t => ¬ f k t = f k e) := by
      unfold keep
      ext t
      simp only [mem_filter, mem_insert, forall_eq_or_imp, ne_eq]
      tauto
    have hsplit := card_filter_add_card_filter_not (s := keep f E X) (fun t => f k t = f k e)
    have hsplitR : (((keep f E X).filter (fun t => f k t = f k e)).card : ℝ) +
        ((keep f E X).filter (fun t => ¬ f k t = f k e)).card = (keep f E X).card := by
      exact_mod_cast hsplit
    have hgood' : insert (k, f k e) X ∈ Y.powerset.filter
        (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card) := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset (hY e heE k) hXY, ?_⟩
      rw [hins, card_insert_of_notMem hkX]
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hkX] at hle
    omega

/-- Functions with prescribed values on `A`. -/
theorem card_prescribed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (A : Finset α)
    (g : α → β) :
    ((univ : Finset (α → β)).filter (fun c => ∀ x ∈ A, c x = g x)).card =
      Fintype.card β ^ (Fintype.card α - A.card) := by
  have h : (univ : Finset (α → β)).filter (fun c => ∀ x ∈ A, c x = g x) =
      Fintype.piFinset (fun x => if x ∈ A then {g x} else univ) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc x
      split_ifs with hx
      · exact mem_singleton.mpr (hc x hx)
      · exact mem_univ _
    · intro hc x hx
      have hcx := hc x
      rw [if_pos hx] at hcx
      exact mem_singleton.mp hcx
  have h2 : ∀ x, (if x ∈ A then ({g x} : Finset β) else univ).card =
      if x ∈ A then 1 else Fintype.card β := by
    intro x
    split_ifs
    · exact card_singleton _
    · exact card_univ
  have h3 : (univ : Finset α).filter (fun x => ¬ x ∈ A) = univ \ A := by
    ext x
    simp
  rw [h, Fintype.card_piFinset, prod_congr rfl (fun x _ => h2 x), prod_ite, prod_const_one,
    one_mul, prod_const, h3, card_univ_sdiff]

/-- A quadruple has distinct coordinates. -/
def Distinct4 {α : Type*} (q : α × α × α × α) : Prop :=
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
    q.2.2.1 ≠ q.2.2.2

theorem card_good {α : Type*} [Fintype α] (q : α × α × α × α) (hd : Distinct4 q) :
    ((univ : Finset (α → Fin 4)).filter
      (fun c => c q.1 = 0 ∧ c q.2.1 = 1 ∧ c q.2.2.1 = 2 ∧ c q.2.2.2 = 3)).card =
      4 ^ (Fintype.card α - 4) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hd
  have hA : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset α).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  have heq : (univ : Finset (α → Fin 4)).filter
      (fun c => c q.1 = 0 ∧ c q.2.1 = 1 ∧ c q.2.2.1 = 2 ∧ c q.2.2.2 = 3) =
      (univ : Finset (α → Fin 4)).filter (fun c => ∀ x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset α),
        c x = (fun x => if x = q.1 then 0 else if x = q.2.1 then 1 else
          if x = q.2.2.1 then 2 else 3) x) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq]
    simp [h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  rw [heq, card_prescribed, hA, Fintype.card_fin]

theorem coloring {α : Type*} [Fintype α] (F : Finset (α × α × α × α))
    (hd : ∀ q ∈ F, Distinct4 q) :
    ∃ c : α → Fin 4, F.card ≤ 256 * (F.filter
      (fun q => c q.1 = 0 ∧ c q.2.1 = 1 ∧ c q.2.2.1 = 2 ∧ c q.2.2.2 = 3)).card := by
  have hsum : ∑ c ∈ (univ : Finset (α → Fin 4)), F.card ≤ ∑ c ∈ (univ : Finset (α → Fin 4)),
      256 * (F.filter (fun q => c q.1 = 0 ∧ c q.2.1 = 1 ∧ c q.2.2.1 = 2 ∧ c q.2.2.2 = 3)).card := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm]
    have hc : ∀ q ∈ F, ∑ c : α → Fin 4,
        (if c q.1 = 0 ∧ c q.2.1 = 1 ∧ c q.2.2.1 = 2 ∧ c q.2.2.2 = 3 then 1 else 0) =
          4 ^ (Fintype.card α - 4) := by
      intro q hq
      rw [← card_filter]
      exact card_good q (hd q hq)
    rw [sum_congr rfl hc, sum_const, smul_eq_mul]
    have h256 : 4 ^ Fintype.card α ≤ 256 * 4 ^ (Fintype.card α - 4) := by
      rcases Nat.lt_or_ge (Fintype.card α) 4 with h | h
      · have h0 : Fintype.card α - 4 = 0 := by omega
        rw [h0, pow_zero, mul_one]
        calc 4 ^ Fintype.card α ≤ 4 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 256 := by norm_num
      · rw [show 256 = 4 ^ 4 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 ^ Fintype.card α * F.card ≤ 256 * 4 ^ (Fintype.card α - 4) * F.card :=
          Nat.mul_le_mul_right _ h256
      _ = 256 * (F.card * 4 ^ (Fintype.card α - 4)) := by ring
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨c, hc⟩

theorem main4 {α : Type*} [Fintype α] (μ : ℝ) (hμ : 0 < μ) (Q : Finset (α × α × α × α))
    (hQ : μ * (Fintype.card α : ℝ) ^ 2 ≤ Q.card) (hd : ∀ q ∈ Q, Distinct4 q) :
    ∃ R ⊆ Q, (μ / 512) * (Fintype.card α : ℝ) ^ 2 ≤ R.card ∧
      (∃ χ : α → Fin 4, ∀ q ∈ R, χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3) ∧
      (∀ q ∈ R,
        (μ / 512) * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.1 = q.1)).card : ℝ) ∧
        (μ / 512) * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.2.1 = q.2.1)).card : ℝ) ∧
        (μ / 512) * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ) ∧
        (μ / 512) * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ)) := by
  obtain ⟨c, hc⟩ := coloring Q hd
  have hθ : 0 ≤ (μ / 512) * (Fintype.card α : ℝ) :=
    mul_nonneg (div_nonneg hμ.le (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨R, hRQ', hRc, hRf⟩ :=
    peelY (![Prod.fst, fun t => t.2.1, fun t => t.2.2.1, fun t => t.2.2.2] :
        Fin 4 → (α × α × α × α) → α)
      ((μ / 512) * Fintype.card α) hθ
      (Q.filter (fun q => c q.1 = 0 ∧ c q.2.1 = 1 ∧ c q.2.2.1 = 2 ∧ c q.2.2.2 = 3))
      ((univ : Finset α).image (fun v => (c v, v))) (by
        intro q hq k
        have hg := (mem_filter.mp hq).2
        refine mem_image.mpr ⟨(![Prod.fst, fun t => t.2.1, fun t => t.2.2.1, fun t => t.2.2.2] :
          Fin 4 → (α × α × α × α) → α) k q, mem_univ _, ?_⟩
        refine Prod.ext ?_ rfl
        show c ((![Prod.fst, fun t => t.2.1, fun t => t.2.2.1, fun t => t.2.2.2] :
          Fin 4 → (α × α × α × α) → α) k q) = k
        fin_cases k
        · exact hg.1
        · exact hg.2.1
        · exact hg.2.2.1
        · exact hg.2.2.2)
  have hY : (((univ : Finset α).image (fun v => (c v, v))).card : ℝ) ≤ Fintype.card α := by
    exact_mod_cast card_image_le.trans (le_of_eq card_univ)
  have hcR : (Q.card : ℝ) ≤ 256 * (Q.filter
      (fun q => c q.1 = 0 ∧ c q.2.1 = 1 ∧ c q.2.2.1 = 2 ∧ c q.2.2.2 = 3)).card := by
    exact_mod_cast hc
  refine ⟨R, hRQ'.trans (filter_subset _ _), ?_, ⟨c, fun q hq => (mem_filter.mp (hRQ' hq)).2⟩,
    ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hY hθ
    nlinarith
  · intro q hq
    exact ⟨hRf q hq 0, hRf q hq 1, hRf q hq 2, hRf q hq 3⟩

end OMAStepE101ColorPeel

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1.H1 := by
  intro μ hμ W Q hQ hd
  have h := OMAStepE101ColorPeel.main4 μ hμ Q (by rw [Fintype.card_coe]; exact hQ) hd
  rw [Fintype.card_coe] at h
  -- `main4` decides equality in `↥W` classically, the statement through the instance of `ℝ²`.
  convert h
