module

public import GGAP.Goal.IsTest
public import GGAP.Goal.Shift
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Invariance under time translations. -/
def TimeInvariant (Z : Source → ℂ) : Prop := ∀ (t : ℝ) f, IsTest f → Z (shift t f) = Z f

end Higgs3dCurv

end
