module

public import GGAP.Goal.R3
public import GGAP.Goal.Sgn

@[expose] public noncomputable section

namespace Higgs3dCurv

def timeRefl (x : R3) : R3 := fun i => sgn i * x i

end Higgs3dCurv

end
