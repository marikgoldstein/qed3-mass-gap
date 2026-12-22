module

public import GGAP.Goal.Elt
public import GGAP.Goal.Theta
public import Mathlib.Basic.Complex.BigOperators

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- S(Θa · b). -/
def Sform (Z : Source → ℂ) (a b : Elt) : ℂ :=
  ∑ i, ∑ j, star (a.c i) * b.c j * Z (b.f j - θ (a.f i))

end Higgs3dCurv

end
