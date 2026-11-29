import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R2.H1: double counting of incidences. If every line of B
-- meets W in exactly one point, then summing over the points of W the number of lines of B through
-- them counts every line of B exactly once.

namespace OMAStepE101Incidences

open EuclideanGeometry Finset
open scoped Classical

theorem incidences (W : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (h : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card = B.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones B]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [← Finset.card_filter]
  exact h L hL

end OMAStepE101Incidences

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H1 :=
  fun W0 W1 W2 B h =>
    ⟨OMAStepE101Incidences.incidences W0 B (fun L hL => (h L hL).1),
      OMAStepE101Incidences.incidences W1 B (fun L hL => (h L hL).2.1),
      OMAStepE101Incidences.incidences W2 B (fun L hL => (h L hL).2.2)⟩
