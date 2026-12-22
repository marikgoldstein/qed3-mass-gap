module

public import GGAP.Goal.EltIsPos
public import GGAP.Goal.Sbar
public import GGAP.Goal.Sform
public import GGAP.Goal.SformShift
public import GGAP.Goal.Sval
public import Mathlib.Analysis.Complex.Exponential

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Mass gap μ: |S(Θa · τ_t b) - S(Θa) S(b)|² ≤ exp(-2 μ t) · S(Θa · a) · S(Θb · b). -/
def Gap (μ : ℝ) (Z : Source → ℂ) : Prop :=
  ∀ a b : Elt, a.IsPos → b.IsPos → ∀ t : ℝ, 0 ≤ t →
    ‖SformShift Z t a b - Sbar Z a * Sval Z b‖ ^ 2
      ≤ Real.exp (-2 * μ * t) * (Sform Z a a).re * (Sform Z b b).re

end Higgs3dCurv

end
