module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Site factor ρ · exp(-λ_f (ρ² - ρ_f²)² - δm ρ² / 2). -/
def siteWeight (lamf rhof2 δm r : ℝ) : ℝ :=
  r * Real.exp (-(lamf * (r ^ 2 - rhof2) ^ 2) - δm / 2 * r ^ 2)

end Higgs3dCurv

end
