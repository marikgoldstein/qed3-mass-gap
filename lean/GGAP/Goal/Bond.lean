module

public import GGAP.Goal.Site

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Bonds `(x, μ)`. -/
abbrev Bond (n : ℕ) := Site n × Fin 3

end Higgs3dCurv

end
