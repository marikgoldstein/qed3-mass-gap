module

public import GGAP.Goal.E
public import GGAP.Goal.P01
public import GGAP.Goal.P02
public import GGAP.Goal.P12
public import GGAP.Goal.Plaq

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Flux of `m` out of the cube at `x`; `m` is closed when it vanishes. -/
def dm {n : ℕ} (m : Plaq n → ℤ) (x : Site n) : ℤ :=
  (m (x + e n 0, p12) - m (x, p12)) - (m (x + e n 1, p02) - m (x, p02))
    + (m (x + e n 2, p01) - m (x, p01))

end Higgs3dCurv

end
