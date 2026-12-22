module

public import GGAP.Goal.Elt
public import GGAP.Goal.Shift
public import GGAP.Goal.Theta
public import Mathlib.Basic.Complex.BigOperators

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- S(Θa · τ_t b). -/
def SformShift (Z : Source → ℂ) (t : ℝ) (a b : Elt) : ℂ :=
  ∑ i, ∑ j, star (a.c i) * b.c j * Z (shift t (b.f j) - θ (a.f i))

end Higgs3dCurv

end
