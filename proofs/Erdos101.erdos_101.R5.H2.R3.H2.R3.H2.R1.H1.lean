import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R3.H2.R3.H2.R1.H1: a family F of at least eta |V| ^ 4 maps
-- Fin 4 -> V has a pair (a, b) in V x V and at least eta |V| ^ 2 pairs (f 0, f 1) from members f with
-- f 2 = a and f 3 = b. The fibers of f -> (f 2, f 3) over the |V| ^ 2 pairs (a, b) partition F, so
-- some fiber has at least |F| / |V| ^ 2 >= eta |V| ^ 2 members, and f -> (f 0, f 1) is injective on
-- a fiber, since there the last two values are fixed.

namespace OMAStepE101Fiber

open Finset

theorem main {α : Type} (V : Finset α) (F : Finset (Fin 4 → α)) (η : ℝ) (hV : 0 < V.card)
    (hF : ∀ f ∈ F, ∀ i, f i ∈ V) (hη : η * (V.card : ℝ) ^ 4 ≤ F.card) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ P : Finset (α × α), η * (V.card : ℝ) ^ 2 ≤ P.card ∧
      ∀ e ∈ P, ∃ f ∈ F, f 2 = a ∧ f 3 = b ∧ f 0 = e.1 ∧ f 1 = e.2 := by
  classical
  have hfib : F.card = ∑ ab ∈ V ×ˢ V, (F.filter (fun f => (f 2, f 3) = ab)).card :=
    card_eq_sum_card_fiberwise (f := fun g => (g 2, g 3)) (fun f hf =>
      mem_coe.mpr (mem_product.mpr ⟨hF f (mem_coe.mp hf) 2, hF f (mem_coe.mp hf) 3⟩))
  have hsum : ∑ ab ∈ V ×ˢ V, η * (V.card : ℝ) ^ 2 ≤
      ∑ ab ∈ V ×ˢ V, ((F.filter (fun f => (f 2, f 3) = ab)).card : ℝ) := by
    rw [sum_const, card_product, nsmul_eq_mul, ← Nat.cast_sum, ← hfib]
    push_cast
    have h4 : (V.card : ℝ) * V.card * (η * V.card ^ 2) = η * V.card ^ 4 := by ring
    linarith
  have hne : (V ×ˢ V).Nonempty := (card_pos.mp hV).product (card_pos.mp hV)
  obtain ⟨⟨a, b⟩, hab, hle⟩ := exists_le_of_sum_le hne hsum
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  refine ⟨a, ha, b, hb, (F.filter (fun f => (f 2, f 3) = (a, b))).image (fun f => (f 0, f 1)),
    ?_, ?_⟩
  · rw [card_image_of_injOn]
    · exact hle
    · intro f hf g hg hfg
      obtain ⟨_, hf23⟩ := mem_filter.mp (mem_coe.mp hf)
      obtain ⟨_, hg23⟩ := mem_filter.mp (mem_coe.mp hg)
      obtain ⟨h0, h1⟩ := Prod.mk.inj hfg
      obtain ⟨h2, h3⟩ := Prod.mk.inj (hf23.trans hg23.symm)
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  · intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨hfF, hfab⟩ := mem_filter.mp hf
    exact ⟨f, hfF, (Prod.mk.inj hfab).1, (Prod.mk.inj hfab).2, rfl, rfl⟩

end OMAStepE101Fiber

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1.H1 := by
  intro α V F η hV hF hη
  exact OMAStepE101Fiber.main V F η hV hF hη
