module

public import GGAP.Goal.LamR
public import Mathlib.Analysis.Complex.Exponential

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Quartic coupling λ_f = κ e_f², `κ = lamR`. -/
def lamf [LamR] (ℓ : ℝ) (N : ℕ) : ℝ := lamR * Real.exp (-2 * ℓ) / 5 ^ N

end Higgs3dCurv

end
