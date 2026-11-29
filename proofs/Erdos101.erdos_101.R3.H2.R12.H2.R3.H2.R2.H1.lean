import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R12.H2.R3.H2.R2.H1: a bipartite relation with at least n ^ 2 / k
-- related pairs between X and Y (|X|, |Y| <= n) has nonempty P inside X and Q inside Y in which every
-- vertex has at least n / (4 k) neighbours on the other side. Peel both sides at once: the vertices
-- are the disjoint union of X and Y, a pair is incident to its two ends, and with theta = n / (4 k)
-- take a largest set of vertices whose removal, with all pairs through them, loses at most
-- theta per vertex. At least n ^ 2 / k - theta 2 n = n ^ 2 / (2 k) > 0 pairs remain, so the remaining
-- sides P and Q are nonempty, and a remaining vertex lies in at least theta remaining pairs, whose
-- other ends are distinct remaining vertices.

namespace OMAStepE101BipartiteCore

open Finset EuclideanGeometry
open scoped Classical

/-- Peeling points, where removing a point also removes every element related to it. -/
theorem peelR {T V : Type*} [DecidableEq V] (R : T → V → Prop) [∀ t v, Decidable (R t v)]
    (θ : ℝ) (hθ : 0 ≤ θ) (E : Finset T) (Y : Finset V) :
    ∃ X ⊆ Y, (E.card : ℝ) - θ * Y.card ≤ (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card ∧
      ∀ v ∈ Y \ X,
        θ ≤ (((E.filter (fun t => ∀ v ∈ X, ¬ R t v)).filter (fun t => R t v)).card : ℝ) := by
  have h0 : (∅ : Finset V) ∈ Y.powerset.filter (fun X => (E.card : ℝ) - θ * X.card ≤
      (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card) := by
    refine mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩
    have hk : E.filter (fun t => ∀ v ∈ (∅ : Finset V), ¬ R t v) = E :=
      filter_true_of_mem (fun t _ v hv => absurd hv (notMem_empty v))
    rw [hk, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXm, hmax⟩ := exists_max_image (Y.powerset.filter (fun X =>
      (E.card : ℝ) - θ * X.card ≤ (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card)) card ⟨∅, h0⟩
  obtain ⟨hXY, hXg⟩ := mem_filter.mp hXm
  rw [mem_powerset] at hXY
  refine ⟨X, hXY, ?_, ?_⟩
  · have hXc : (X.card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hXY
    have := mul_le_mul_of_nonneg_left hXc hθ
    linarith
  · intro v hv
    by_contra hlt
    push_neg at hlt
    obtain ⟨hvY, hvX⟩ := mem_sdiff.mp hv
    have hins : E.filter (fun t => ∀ w ∈ insert v X, ¬ R t w) =
        (E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => ¬ R t v) := by
      ext t
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    have hsplit := card_filter_add_card_filter_not
      (s := E.filter (fun t => ∀ w ∈ X, ¬ R t w)) (p := fun t => R t v)
    have hsplitR : (((E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => R t v)).card : ℝ) +
        ((E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => ¬ R t v)).card =
        (E.filter (fun t => ∀ w ∈ X, ¬ R t w)).card := by exact_mod_cast hsplit
    have hgood' : insert v X ∈ Y.powerset.filter (fun X => (E.card : ℝ) - θ * X.card ≤
        (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card) := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvY hXY), ?_⟩
      rw [hins, card_insert_of_notMem hvX]
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hvX] at hle
    omega

/-- A pair is incident to its first end on the left and its second end on the right. -/
def Inc (e : ℝ² × ℝ²) (v : ℝ² ⊕ ℝ²) : Prop := Sum.elim (fun x => e.1 = x) (fun y => e.2 = y) v

theorem main (k n : ℕ) (X Y : Finset ℝ²) (R : ℝ² → ℝ² → Prop) (hn : 0 < n) (hX : X.card ≤ n)
    (hY : Y.card ≤ n) (hE : n ^ 2 ≤ k * ((X ×ˢ Y).filter (fun e => R e.1 e.2)).card) :
    ∃ P ⊆ X, ∃ Q ⊆ Y, P.Nonempty ∧ Q.Nonempty ∧
      (∀ x ∈ P, n ≤ 4 * k * (Q.filter (R x)).card) ∧
      (∀ y ∈ Q, n ≤ 4 * k * (P.filter (fun x => R x y)).card) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_mul] at hE
      have : 0 < n ^ 2 := by positivity
      omega
    · exact h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ : 0 ≤ (n : ℝ) / (4 * k) := by positivity
  obtain ⟨Z, hZV, hcard, hdeg⟩ := peelR Inc ((n : ℝ) / (4 * k)) hθ
    ((X ×ˢ Y).filter (fun e => R e.1 e.2)) (X.disjSum Y)
  set E' := ((X ×ˢ Y).filter (fun e => R e.1 e.2)).filter (fun t => ∀ v ∈ Z, ¬ Inc t v) with hE'
  have hEm : ∀ e ∈ E', e.1 ∈ X ∧ e.2 ∈ Y ∧ R e.1 e.2 ∧ Sum.inl e.1 ∉ Z ∧ Sum.inr e.2 ∉ Z := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    obtain ⟨heXY, hR⟩ := mem_filter.mp he1
    obtain ⟨hx, hy⟩ := mem_product.mp heXY
    exact ⟨hx, hy, hR, fun h => he2 _ h rfl, fun h => he2 _ h rfl⟩
  have hV : ((X.disjSum Y).card : ℝ) ≤ 2 * n := by
    rw [card_disjSum]
    have : X.card + Y.card ≤ 2 * n := by omega
    exact_mod_cast this
  have hEpos : (0 : ℝ) < E'.card := by
    have hER : ((n : ℝ)) ^ 2 ≤ k * ((X ×ˢ Y).filter (fun e => R e.1 e.2)).card := by
      exact_mod_cast hE
    have h1 : (n : ℝ) / (4 * k) * (X.disjSum Y).card ≤ (n : ℝ) / (4 * k) * (2 * n) :=
      mul_le_mul_of_nonneg_left hV hθ
    have h2 : (n : ℝ) / (4 * k) * (2 * n) = (n : ℝ) ^ 2 / (2 * k) := by
      field_simp
      ring
    have h3 : (n : ℝ) ^ 2 / k ≤ ((X ×ˢ Y).filter (fun e => R e.1 e.2)).card := by
      rw [div_le_iff₀ hkR]
      linarith
    have h4 : (0 : ℝ) < (n : ℝ) ^ 2 / (2 * k) := by positivity
    have h5 : (n : ℝ) ^ 2 / k = 2 * ((n : ℝ) ^ 2 / (2 * k)) := by
      field_simp
    linarith
  obtain ⟨e0, he0⟩ := card_pos.mp (by exact_mod_cast hEpos)
  obtain ⟨hx0, hy0, _, hz1, hz2⟩ := hEm e0 he0
  refine ⟨X.filter (fun x => Sum.inl x ∉ Z), filter_subset _ _,
    Y.filter (fun y => Sum.inr y ∉ Z), filter_subset _ _,
    ⟨e0.1, mem_filter.mpr ⟨hx0, hz1⟩⟩, ⟨e0.2, mem_filter.mpr ⟨hy0, hz2⟩⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxX, hxZ⟩ := mem_filter.mp hx
    have hd := hdeg (Sum.inl x) (mem_sdiff.mpr ⟨inl_mem_disjSum.mpr hxX, hxZ⟩)
    have hinj : (E'.filter (fun t => Inc t (Sum.inl x))).card ≤
        ((Y.filter (fun y => Sum.inr y ∉ Z)).filter (R x)).card := by
      refine card_le_card_of_injOn (fun e => e.2) ?_ ?_
      · intro e he
        obtain ⟨heE, hex⟩ := mem_filter.mp (mem_coe.mp he)
        have hex' : e.1 = x := hex
        obtain ⟨_, hy, hR, _, hz⟩ := hEm e heE
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hy, hz⟩, ?_⟩)
        rw [← hex']
        exact hR
      · intro e he f hf hef
        obtain ⟨_, hex⟩ := mem_filter.mp (mem_coe.mp he)
        obtain ⟨_, hfx⟩ := mem_filter.mp (mem_coe.mp hf)
        have h1 : e.1 = x := hex
        have h2 : f.1 = x := hfx
        exact Prod.ext (h1.trans h2.symm) hef
    have hc : (n : ℝ) / (4 * k) ≤
        (((Y.filter (fun y => Sum.inr y ∉ Z)).filter (R x)).card : ℝ) :=
      hd.trans (by exact_mod_cast hinj)
    rw [div_le_iff₀ (by positivity)] at hc
    have : (n : ℝ) ≤ 4 * k * ((Y.filter (fun y => Sum.inr y ∉ Z)).filter (R x)).card := by
      linarith
    exact_mod_cast this
  · intro y hy
    obtain ⟨hyY, hyZ⟩ := mem_filter.mp hy
    have hd := hdeg (Sum.inr y) (mem_sdiff.mpr ⟨inr_mem_disjSum.mpr hyY, hyZ⟩)
    have hinj : (E'.filter (fun t => Inc t (Sum.inr y))).card ≤
        ((X.filter (fun x => Sum.inl x ∉ Z)).filter (fun x => R x y)).card := by
      refine card_le_card_of_injOn (fun e => e.1) ?_ ?_
      · intro e he
        obtain ⟨heE, hey⟩ := mem_filter.mp (mem_coe.mp he)
        have hey' : e.2 = y := hey
        obtain ⟨hx, _, hR, hz, _⟩ := hEm e heE
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hx, hz⟩, ?_⟩)
        rw [← hey']
        exact hR
      · intro e he f hf hef
        obtain ⟨_, hey⟩ := mem_filter.mp (mem_coe.mp he)
        obtain ⟨_, hfy⟩ := mem_filter.mp (mem_coe.mp hf)
        have h1 : e.2 = y := hey
        have h2 : f.2 = y := hfy
        exact Prod.ext hef (h1.trans h2.symm)
    have hc : (n : ℝ) / (4 * k) ≤
        (((X.filter (fun x => Sum.inl x ∉ Z)).filter (fun x => R x y)).card : ℝ) :=
      hd.trans (by exact_mod_cast hinj)
    rw [div_le_iff₀ (by positivity)] at hc
    have : (n : ℝ) ≤ 4 * k * ((X.filter (fun x => Sum.inl x ∉ Z)).filter (fun x => R x y)).card := by
      linarith
    exact_mod_cast this

end OMAStepE101BipartiteCore

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2.H1 := by
  intro k n X Y R hn hX hY hE
  classical
  obtain ⟨P, hP, Q, hQ, hPn, hQn, h1, h2⟩ := OMAStepE101BipartiteCore.main k n X Y R hn hX hY
    (by convert hE)
  exact ⟨P, hP, Q, hQ, hPn, hQn, fun x hx => by convert h1 x hx, fun y hy => by convert h2 y hy⟩
