module

public import Mathlib.Basic.Real.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Space-time ℝ³; coordinate 2 is time. -/
abbrev R3 := Fin 3 → ℝ

end Higgs3dCurv

end
