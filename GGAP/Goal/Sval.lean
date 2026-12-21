module

public import GGAP.Goal.Elt
public import Mathlib.Basic.Complex.BigOperators

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- S(b). -/
def Sval (Z : Source → ℂ) (b : Elt) : ℂ := ∑ j, b.c j * Z (b.f j)

end Higgs3dCurv

end
