module

public import Mathlib.Basic.Real.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

def sgn (i : Fin 3) : ℝ := if i = 2 then -1 else 1

end Higgs3dCurv

end
