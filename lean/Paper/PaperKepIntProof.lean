import PaperKepN

/-!
# The integral of what is kept (`KepInt`), part J: the theorem
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

open KeP in
/-- **T11.** What is kept is measurable; its integral over the held variables and the removed labels of the deep sites. -/
theorem kepInt [LamR] : KepInt := by
  intro δ Mc gM k hδ hMc _ _ _ _ _
  refine ⟨1, one_pos, fun A hA e1 e2 _ _ _ => ?_⟩
  obtain ⟨cD, Cc, Ce, cR₁, η₁, _, _, _, d1, d2, d3, hctx⟩ := LaP.ctx_ex A hA (e1 ▸ hδ) (e2 ▸ hMc)
  refine ⟨100, by norm_num, fun K hK => ⟨cR₁ / K, by positivity, fun cR hc hc' => ⟨η₁, d2, fun δ₀ hd _ => ⟨max 1 (Lk K), le_max_left _ _, fun Ct hCt a b _ _ => ?_⟩⟩⟩⟩
  obtain ⟨l1, hl1⟩ := PrP.pow_exp (2 * K * 256 / δ₀ ^ 2) 8
  obtain ⟨l2, hl2⟩ := PrP.pow_exp (1 / δ₀ ^ 2) 0
  obtain ⟨l3, hl3⟩ := PrP.pow_exp (1 / δ₀) 0
  refine ⟨max l1 (max l2 l3), fun M κ _ g P hG hxd hl n hN sR hB σ hσ => ?_⟩
  have H := hctx K hK cR hc hc' η₁ d2 le_rfl M κ g P hG
  have hms := ms_kepF H σ hN
  exact ⟨hms, fun x z => form z x K _ fun I => kep_coreI hN hσ hK d2 d3 hd hl1 hl2 hl3 hCt hG hxd hl hms x z I⟩

end

end PaperLean

#print axioms PaperLean.kepInt
