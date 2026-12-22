module

public import GGAP.Goal.IsTest
public import GGAP.Goal.PositiveTime
public import GGAP.Goal.Shift
public import GGAP.Goal.Theta
public import Mathlib.Analysis.Complex.Norm

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Continuity in the time separation. -/
def TimeContinuous (Z : Source → ℂ) : Prop :=
  ∀ f₁ f₂, IsTest f₁ → IsTest f₂ → PositiveTime f₁ → PositiveTime f₂ →
    ContinuousOn (fun t : ℝ => Z (shift t f₂ - θ f₁)) (Set.Ici 0)

end Higgs3dCurv

end
