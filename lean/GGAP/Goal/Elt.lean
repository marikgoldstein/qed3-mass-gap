module

public import GGAP.Goal.Source
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- A finite combination Σ_i c_i e(f_i). -/
structure Elt where
  len : ℕ
  c : Fin len → ℂ
  f : Fin len → Source

end Higgs3dCurv

end
