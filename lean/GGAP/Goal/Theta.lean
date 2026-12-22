module

public import GGAP.Goal.Source
public import GGAP.Goal.TimeRefl

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Time reflection. -/
def θ (f : Source) : Source := fun x i j => sgn i * sgn j * f (timeRefl x) i j

end Higgs3dCurv

end
