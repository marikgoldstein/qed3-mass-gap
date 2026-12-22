module

public import Mathlib.Data.Fin.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Planes `μ < ν`. -/
abbrev Plane := {p : Fin 3 × Fin 3 // p.1 < p.2}

end Higgs3dCurv

end
