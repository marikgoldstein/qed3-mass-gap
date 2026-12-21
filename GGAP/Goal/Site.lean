module

public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Sites of the periodic box with `n` sites per side. -/
abbrev Site (n : ℕ) := Fin 3 → ZMod n

end Higgs3dCurv

end
