module

public import GGAP.Goal.EltIsPos
public import GGAP.Goal.Sform

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Reflection positivity. -/
def ReflectionPositive (Z : Source → ℂ) : Prop :=
  ∀ a : Elt, a.IsPos → 0 ≤ (Sform Z a a).re ∧ (Sform Z a a).im = 0

end Higgs3dCurv

end
