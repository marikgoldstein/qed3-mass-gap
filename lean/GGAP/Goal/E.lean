module

public import GGAP.Goal.Site
public import Mathlib.Algebra.Notation.Pi.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Unit vector in direction μ. -/
def e (n : ℕ) (μ : Fin 3) : Site n := Pi.single μ 1

end Higgs3dCurv

end
