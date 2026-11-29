import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R1.H1: a linear family of four-point sets. Let A be the union
-- of the line families Ls p over p in T and E the sets S n L for L in A. Each such set has four
-- points, contains a point of T and lies on a line, and two different ones meet in at most one point,
-- since two lines through two distinct points coincide; the same fact makes L -> S n L injective on A.
-- Double counting the pairs (p, L) with L in Ls p gives tau |S| |T| <= sum |Ls p| <= 4 |A|, because a
-- line of A carries at most four points of T, so |E| = |A| >= tau ^ 2 |S| ^ 2 / 4.

namespace OMAStepE101FourLines

open Finset EuclideanGeometry
open scoped Classical

theorem line_eq_of_mem {a b p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) : line[ℝ, a, b] = line[ℝ, p, q] := by
  have hcol : Collinear ℝ ({p, q, a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  apply le_antisymm
  · apply affineSpan_pair_le_of_mem_of_mem
    · exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
    · exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
  · exact affineSpan_pair_le_of_mem_of_mem hp hq

/-- Two four-point lines of a finite set through two distinct points coincide. -/
theorem lines_eq (S : Finset ℝ²) {L L' : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hL' : L' ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p x : ℝ²} (hpx : p ≠ x) (hp : p ∈ L) (hx : x ∈ L) (hp' : p ∈ L') (hx' : x ∈ L') :
    L = L' := by
  dsimp only [linesWithPointsFor] at hL hL'
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  obtain ⟨⟨a', _, b', _, _, rfl⟩, _⟩ := hL'
  rw [line_eq_of_mem hpx hp hx, line_eq_of_mem hpx hp' hx']

theorem collinear_of_subset_line {s : Set ℝ²} {p q : ℝ²} (h : s ⊆ line[ℝ, p, q]) :
    Collinear ℝ s := by
  have hc : Collinear ℝ (insert p s) := by
    rw [collinear_iff_of_mem (Set.mem_insert p s)]
    refine ⟨q -ᵥ p, fun z hz => ?_⟩
    rcases hz with rfl | hz
    · exact ⟨0, by simp⟩
    · obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h hz)
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hc.subset (Set.subset_insert p s)

theorem ncard_inter_eq (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = (T.filter fun p => p ∈ L).card := by
  have h : ((L : Set ℝ²) ∩ (T : Set ℝ²)) = ((T.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [h, Set.ncard_coe_finset]

theorem main (τ : ℝ) (hτ : 0 < τ) (S T : Finset ℝ²) (hTS : T ⊆ S) (hT : τ * S.card ≤ T.card)
    (hL : ∀ p ∈ T, ∃ Ls : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ Ls.card ∧
      ∀ L ∈ Ls, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ E : Finset (Finset ℝ²), (τ ^ 2 / 4) * S.card ^ 2 ≤ E.card ∧
      (∀ e ∈ E, e ⊆ S ∧ e.card = 4 ∧ (e ∩ T).Nonempty) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) ∧
      ∀ e ∈ E, Collinear ℝ (e : Set ℝ²) := by
  have hex : ∀ p, ∃ Ls : Finset (AffineSubspace ℝ ℝ²), p ∈ T → τ * S.card ≤ Ls.card ∧
      ∀ L ∈ Ls, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p
    by_cases hp : p ∈ T
    · obtain ⟨Ls, h⟩ := hL p hp
      exact ⟨Ls, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose Ls hLs using hex
  have hAline : ∀ L ∈ T.biUnion Ls, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by
    intro L hLA
    obtain ⟨p, hp, hLp⟩ := mem_biUnion.mp hLA
    exact ⟨((hLs p hp).2 L hLp).2, p, hp, ((hLs p hp).2 L hLp).1⟩
  have hcard4 : ∀ L ∈ T.biUnion Ls, (S.filter (fun x => x ∈ L)).card = 4 := by
    intro L hLA
    have h := (hAline L hLA).1
    dsimp only [linesWithPointsFor] at h
    obtain ⟨_, h4⟩ := h
    rwa [ncard_inter_eq] at h4
  have hinj : Set.InjOn (fun L => S.filter (fun x => x ∈ L))
      ((T.biUnion Ls : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL L' hL' heq
    have heq' : S.filter (fun x => x ∈ L) = S.filter (fun x => x ∈ L') := heq
    have h4 := hcard4 L (mem_coe.mp hL)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (S.filter (fun x => x ∈ L)).card)
    have hx' : x ∈ S.filter (fun x => x ∈ L') := heq' ▸ hx
    have hy' : y ∈ S.filter (fun x => x ∈ L') := heq' ▸ hy
    exact lines_eq S (hAline L (mem_coe.mp hL)).1 (hAline L' (mem_coe.mp hL')).1 hxy
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hx').2 (mem_filter.mp hy').2
  refine ⟨(T.biUnion Ls).image (fun L => S.filter (fun x => x ∈ L)), ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    have hsum : ∑ p ∈ T, (Ls p).card ≤ 4 * (T.biUnion Ls).card := by
      have h1 : ∀ p ∈ T, (Ls p).card = ∑ L ∈ T.biUnion Ls, if L ∈ Ls p then 1 else 0 := by
        intro p hp
        rw [← card_filter]
        congr 1
        ext L
        simp only [mem_filter]
        constructor
        · intro hLp
          exact ⟨mem_biUnion.mpr ⟨p, hp, hLp⟩, hLp⟩
        · intro h
          exact h.2
      rw [sum_congr rfl h1, sum_comm]
      calc ∑ L ∈ T.biUnion Ls, ∑ p ∈ T, (if L ∈ Ls p then 1 else 0) ≤
            ∑ L ∈ T.biUnion Ls, 4 := by
            apply sum_le_sum
            intro L hLA
            rw [← card_filter]
            calc (T.filter (fun p => L ∈ Ls p)).card ≤ (S.filter (fun x => x ∈ L)).card := by
                  apply card_le_card
                  intro p hp
                  obtain ⟨hpT, hpL⟩ := mem_filter.mp hp
                  exact mem_filter.mpr ⟨hTS hpT, ((hLs p hpT).2 L hpL).1⟩
              _ = 4 := hcard4 L hLA
        _ = 4 * (T.biUnion Ls).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hlow : (T.card : ℝ) * (τ * S.card) ≤ ∑ p ∈ T, ((Ls p).card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun p hp => (hLs p hp).1)
    have hsumR : (∑ p ∈ T, ((Ls p).card : ℝ)) ≤ 4 * (T.biUnion Ls).card := by
      exact_mod_cast hsum
    have hτS : 0 ≤ τ * S.card := mul_nonneg hτ.le (Nat.cast_nonneg _)
    have h2 : (τ * S.card) * (τ * S.card) ≤ (T.card : ℝ) * (τ * S.card) :=
      mul_le_mul_of_nonneg_right hT hτS
    nlinarith
  · intro e he
    obtain ⟨L, hLA, rfl⟩ := mem_image.mp he
    refine ⟨filter_subset _ _, hcard4 L hLA, ?_⟩
    obtain ⟨_, p, hpT, hpL⟩ := hAline L hLA
    exact ⟨p, mem_inter.mpr ⟨mem_filter.mpr ⟨hTS hpT, hpL⟩, hpT⟩⟩
  · intro e he f hf hef
    obtain ⟨L, hLA, rfl⟩ := mem_image.mp he
    obtain ⟨L', hL'A, rfl⟩ := mem_image.mp hf
    by_contra hcon
    push_neg at hcon
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hcon
    obtain ⟨hxL, hxL'⟩ := mem_inter.mp hx
    obtain ⟨hyL, hyL'⟩ := mem_inter.mp hy
    have hLL := lines_eq S (hAline L hLA).1 (hAline L' hL'A).1 hxy (mem_filter.mp hxL).2
      (mem_filter.mp hyL).2 (mem_filter.mp hxL').2 (mem_filter.mp hyL').2
    exact hef (by rw [hLL])
  · intro e he
    obtain ⟨L, hLA, rfl⟩ := mem_image.mp he
    have h := (hAline L hLA).1
    dsimp only [linesWithPointsFor] at h
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := h
    apply collinear_of_subset_line (p := a) (q := b)
    intro z hz
    exact (mem_filter.mp (mem_coe.mp hz)).2

end OMAStepE101FourLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R1.H1 := by
  intro τ hτ S T hTS _ hT hL
  exact OMAStepE101FourLines.main τ hτ S T hTS hT hL
