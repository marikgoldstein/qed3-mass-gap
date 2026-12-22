module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Squared vacuum modulus ρ_f². -/
def rhof2 (δ₀ ℓ : ℝ) (N : ℕ) : ℝ := δ₀ ^ 2 * Real.exp (2 * ℓ) / 5 ^ N

end Higgs3dCurv

end
