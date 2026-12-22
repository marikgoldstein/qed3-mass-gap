module

public import GGAP.Goal.Plaq
public import GGAP.Goal.R3
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Centre of a plaquette. -/
def centre {n : ℕ} (ε : ℝ) (p : Plaq n) : R3 :=
  fun i => ε * ((p.1 i).valMinAbs : ℝ)
    + ε / 2 * ((if i = p.2.1.1 then 1 else 0) + (if i = p.2.1.2 then 1 else 0))

end Higgs3dCurv

end
