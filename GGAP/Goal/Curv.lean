module

public import GGAP.Goal.DB
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Villain curvature f_p = (dB)_p + (2π / e_f) · m_p. -/
def curv {n : ℕ} (ef : ℝ) (B : Bond n → ℝ) (m : Plaq n → ℤ) (p : Plaq n) : ℝ :=
  dB B p + 2 * Real.pi / ef * (m p : ℝ)

end Higgs3dCurv

end
