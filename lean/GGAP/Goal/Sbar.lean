module

public import GGAP.Goal.Elt
public import GGAP.Goal.Theta
public import Mathlib.Basic.Complex.BigOperators

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- S(Θa). -/
def Sbar (Z : Source → ℂ) (a : Elt) : ℂ := ∑ i, star (a.c i) * Z (-(θ (a.f i)))

end Higgs3dCurv

end
