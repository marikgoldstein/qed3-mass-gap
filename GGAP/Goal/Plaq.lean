module

public import GGAP.Goal.Plane
public import GGAP.Goal.Site

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Plaquettes `(x, (μ, ν))`. -/
abbrev Plaq (n : ℕ) := Site n × Plane

end Higgs3dCurv

end
