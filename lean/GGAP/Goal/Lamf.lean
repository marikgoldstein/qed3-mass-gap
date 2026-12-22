module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Quartic coupling λ_f = e_f² / 8. -/
def lamf (ℓ : ℝ) (N : ℕ) : ℝ := Real.exp (-2 * ℓ) / (8 * 5 ^ N)

end Higgs3dCurv

end
