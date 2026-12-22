module

public import GGAP.Goal.Source
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Algebra.Support

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Supported at positive time. -/
def PositiveTime (f : Source) : Prop := tsupport f ⊆ {x | 0 < x 2}

end Higgs3dCurv

end
