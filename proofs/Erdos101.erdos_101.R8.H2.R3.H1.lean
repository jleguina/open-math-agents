import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R8.H2.R3.H1: inversion in the unit circle. The map q -> q / |q|^2 is an
-- involution of the plane without the origin, hence injective on Sstar, and for q != 0 it sends the
-- circle |q|^2 = u . q through the origin onto the line p . u = 1, because (q / |q|^2) . u = 1 is
-- the equation u . q = |q|^2 divided by |q|^2. So P, the image of Sstar, has |P| = |Sstar|, every
-- line p . u = 1 with u != 0 meets P in as many points as the circle meets Sstar (at most four, and
-- exactly four for u in U), and for u = 0 the line is empty.

namespace OMAStepE101Inversion

/-- Inversion in the unit circle. -/
noncomputable def inv (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (q 0 ^ 2 + q 1 ^ 2)) • q

theorem inv_apply (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    inv q i = q i / (q 0 ^ 2 + q 1 ^ 2) := by
  simp only [inv, PiLp.smul_apply, smul_eq_mul]
  ring

theorem normsq_pos {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) : 0 < q 0 ^ 2 + q 1 ^ 2 := by
  by_contra h
  push_neg at h
  have h0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  apply hq
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [h0, PiLp.zero_apply]
  · rw [h1, PiLp.zero_apply]

theorem inv_inv {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) : inv (inv q) = q := by
  have hs := normsq_pos hq
  refine PiLp.ext fun i => ?_
  rw [inv_apply, inv_apply, inv_apply, inv_apply]
  field_simp

theorem dot_inv_iff {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    inv q 0 * u 0 + inv q 1 * u 1 = 1 ↔ q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 := by
  have hs := normsq_pos hq
  rw [inv_apply, inv_apply, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_eq_one_iff_eq hs.ne']
  constructor <;> intro h <;> linarith

end OMAStepE101Inversion

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3.H1 := by
  intro Sstar U h0 h4 hU
  have hne : ∀ q ∈ Sstar, q ≠ 0 := fun q hq h => h0 (h ▸ hq)
  have hinj : Set.InjOn OMAStepE101Inversion.inv (Sstar : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro q hq q' hq' h
    rw [← OMAStepE101Inversion.inv_inv (hne q hq), ← OMAStepE101Inversion.inv_inv (hne q' hq'), h]
  have hfilt : ∀ u : EuclideanSpace ℝ (Fin 2),
      (Sstar.image OMAStepE101Inversion.inv).filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) =
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).image
        OMAStepE101Inversion.inv := by
    intro u
    rw [Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun q hq => OMAStepE101Inversion.dot_inv_iff (hne q hq) u
  have hcard : ∀ u : EuclideanSpace ℝ (Fin 2),
      ((Sstar.image OMAStepE101Inversion.inv).filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card =
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
    intro u
    rw [hfilt u]
    exact Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  refine ⟨Sstar.image OMAStepE101Inversion.inv, Finset.card_image_of_injOn hinj, fun u => ?_,
    fun u hu => ?_⟩
  · by_cases hu : u = 0
    · rw [Finset.filter_false_of_mem]
      · simp
      · intro p _
        rw [hu, PiLp.zero_apply, PiLp.zero_apply]
        norm_num
    · rw [hcard u]
      exact h4 u hu
  · rw [hcard u]
    exact (hU u hu).2
