module

public import GGAP.Goal.Source
public import Mathlib.Algebra.Module.Pi

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Time translation by `t`. -/
def shift (t : ℝ) (f : Source) : Source := fun x => f (x - t • (Pi.single 2 1 : R3))

end Higgs3dCurv

end
