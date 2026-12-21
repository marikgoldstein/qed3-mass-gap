module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Lattice charge e_f. -/
def ef (ℓ : ℝ) (N : ℕ) : ℝ := Real.exp (-ℓ) / Real.sqrt (5 ^ N)

end Higgs3dCurv

end
