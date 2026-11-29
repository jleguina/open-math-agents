import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H2: at most 4 |T|^2 three-point subsets of T contain
-- two points x, y with x 0 - x 1 = y 0 - y 1 spanning a four-point line of T.
-- Every such subset is {x, y, z} for an ordered pair (x, y) of this kind and a third point z of T.
-- For fixed x, all admissible y lie on the line through x of slope one, which is then a four-point
-- line containing x, so there are at most three of them. Hence there are at most 3 |T| pairs and at
-- most 3 |T|^2 subsets.

namespace OMAStepE101Diagonal

open EuclideanGeometry Finset
open scoped Classical

lemma lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t : ℝ²) i = p i + t * (q i - p i) := by
  rw [AffineMap.lineMap_apply_module']
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

lemma ne_coord {p q : ℝ²} (hpq : p ≠ q) : q 0 ≠ p 0 ∨ q 1 ≠ p 1 := by
  by_contra h
  push_neg at h
  apply hpq
  ext i
  fin_cases i
  · change p 0 = q 0
    exact h.1.symm
  · change p 1 = q 1
    exact h.2.symm

lemma mem_line_iff {p q x : ℝ²} (hpq : p ≠ q) :
    x ∈ line[ℝ, p, q] ↔ (q 1 - p 1) * (x 0 - p 0) = (q 0 - p 0) * (x 1 - p 1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]
    ring
  · intro h
    rcases ne_coord hpq with h0 | h1
    · have hd : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
      refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
      have key : (x 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) = x 1 - p 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff hd]
        linear_combination h
      ext i
      fin_cases i
      · change (AffineMap.lineMap p q ((x 0 - p 0) / (q 0 - p 0)) : ℝ²) 0 = x 0
        rw [lineMap_coord, div_mul_cancel₀ _ hd]
        ring
      · change (AffineMap.lineMap p q ((x 0 - p 0) / (q 0 - p 0)) : ℝ²) 1 = x 1
        rw [lineMap_coord, key]
        ring
    · have hd : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1
      have hx0 : (q 0 - p 0) * (x 1 - p 1) = (q 1 - p 1) * (x 0 - p 0) := h.symm
      refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
      have key : (x 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) = x 0 - p 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff hd]
        linear_combination hx0
      ext i
      fin_cases i
      · change (AffineMap.lineMap p q ((x 1 - p 1) / (q 1 - p 1)) : ℝ²) 0 = x 0
        rw [lineMap_coord, key]
        ring
      · change (AffineMap.lineMap p q ((x 1 - p 1) / (q 1 - p 1)) : ℝ²) 1 = x 1
        rw [lineMap_coord, div_mul_cancel₀ _ hd]
        ring

/-- For a fixed point `x` there are at most three admissible partners. -/
lemma partners_le_three (T : Finset ℝ²) (x : ℝ²) (hx : x ∈ T) :
    (T.filter (fun y => x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 3 := by
  by_cases hne : (T.filter (fun y => x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨-, hxy₀, hd₀, hL⟩ := Finset.mem_filter.mp hy₀
    have hset : (↑(T.filter (fun z => z ∈ line[ℝ, x, y₀])) : Set ℝ²) =
        (line[ℝ, x, y₀] : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [and_comm]
    have h4 : (T.filter (fun z => z ∈ line[ℝ, x, y₀])).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact hL.2
    have hxL : x ∈ T.filter (fun z => z ∈ line[ℝ, x, y₀]) :=
      Finset.mem_filter.mpr ⟨hx, left_mem_affineSpan_pair ℝ x y₀⟩
    have hsub : T.filter (fun y => x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ⊆
        (T.filter (fun z => z ∈ line[ℝ, x, y₀])).erase x := by
      intro y hy
      obtain ⟨hyT, hxy, hd, -⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_erase.mpr ⟨fun h => hxy h.symm, Finset.mem_filter.mpr ⟨hyT, ?_⟩⟩
      rw [mem_line_iff hxy₀]
      linear_combination (y 0 - x 0) * hd₀ - (y₀ 0 - x 0) * hd
    calc _ ≤ ((T.filter (fun z => z ∈ line[ℝ, x, y₀])).erase x).card := Finset.card_le_card hsub
      _ = 3 := by rw [Finset.card_erase_of_mem hxL, h4]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

theorem diag_count (T : Finset ℝ²) :
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2 := by
  have hP : ((T ×ˢ T).filter (fun q : ℝ² × ℝ² => q.1 ≠ q.2 ∧ q.1 0 - q.1 1 = q.2 0 - q.2 1 ∧
      line[ℝ, q.1, q.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 3 * T.card := by
    rw [Finset.card_filter, Finset.sum_product]
    calc ∑ x ∈ T, ∑ y ∈ T, (if x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) then 1 else 0)
        = ∑ x ∈ T, (T.filter (fun y => x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card :=
          Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
      _ ≤ ∑ x ∈ T, 3 := Finset.sum_le_sum (fun x hx => partners_le_three T x hx)
      _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ⊆
      (((T ×ˢ T).filter (fun q : ℝ² × ℝ² => q.1 ≠ q.2 ∧ q.1 0 - q.1 1 = q.2 0 - q.2 1 ∧
        line[ℝ, q.1, q.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))) ×ˢ T).image
        (fun w => ({w.1.1, w.1.2, w.2} : Finset ℝ²)) := by
    intro s hs
    obtain ⟨hsT, x, hx, y, hy, hxy, hd, hL⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub', hcard⟩ := Finset.mem_powersetCard.mp hsT
    have hz : ∃ z ∈ s, z ≠ x ∧ z ≠ y := by
      by_contra hno
      push_neg at hno
      have hpair : s ⊆ {x, y} := by
        intro z hz
        by_cases hzx : z = x
        · rw [hzx]
          exact Finset.mem_insert_self x {y}
        · rw [hno z hz hzx]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have h1 := Finset.card_le_card hpair
      have h2 : ({x, y} : Finset ℝ²).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z, hz, hzx, hzy⟩ := hz
    refine Finset.mem_image.mpr ⟨((x, y), z), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub' hx, hsub' hy⟩, hxy, hd, hL⟩,
        hsub' hz⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hx
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hy
      rw [Finset.mem_singleton.mp hw]
      exact hz
    · rw [hcard, Finset.card_eq_three.mpr ⟨x, y, z, hxy, fun h => hzx h.symm,
        fun h => hzy h.symm, rfl⟩]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = ((T ×ˢ T).filter (fun q : ℝ² × ℝ² => q.1 ≠ q.2 ∧ q.1 0 - q.1 1 = q.2 0 - q.2 1 ∧
          line[ℝ, q.1, q.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card * T.card :=
        Finset.card_product _ _
    _ ≤ 3 * T.card * T.card := Nat.mul_le_mul_right _ hP
    _ ≤ 4 * T.card ^ 2 := by nlinarith

end OMAStepE101Diagonal

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1.H2 :=
  fun T => OMAStepE101Diagonal.diag_count T
