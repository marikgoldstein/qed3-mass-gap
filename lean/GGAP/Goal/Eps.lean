module

public import Mathlib.Basic.Real.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Lattice spacing ε_N = δ₀ · 5^(-N). -/
def eps (δ₀ : ℝ) (N : ℕ) : ℝ := δ₀ / 5 ^ N

end Higgs3dCurv

end
