module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Hopping factor exp(-|exp(i e_f B) ρ' - ρ|² / 2). -/
def hop (ef r r' B : ℝ) : ℝ :=
  Real.exp (-(1 / 2) * (r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos (ef * B)))

end Higgs3dCurv

end
