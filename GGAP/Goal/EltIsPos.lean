module

public import GGAP.Goal.Elt
public import GGAP.Goal.IsTest
public import GGAP.Goal.PositiveTime

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- All sources at positive time. -/
def Elt.IsPos (a : Elt) : Prop := ∀ i, IsTest (a.f i) ∧ PositiveTime (a.f i)

end Higgs3dCurv

end
