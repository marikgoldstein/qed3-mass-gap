module

public import GGAP.Goal.Source
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Smooth, compactly supported, antisymmetric. -/
def IsTest (f : Source) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ ∀ x i j, f x i j = - f x j i

end Higgs3dCurv

end
