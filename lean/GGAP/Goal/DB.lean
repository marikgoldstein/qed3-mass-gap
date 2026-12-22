module

public import GGAP.Goal.Bond
public import GGAP.Goal.E
public import GGAP.Goal.Plaq
public import Mathlib.Basic.Real.Basic

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Lattice curl of a bond field. -/
def dB {n : ℕ} (B : Bond n → ℝ) (p : Plaq n) : ℝ :=
  B (p.1, p.2.1.1) + B (p.1 + e n p.2.1.1, p.2.1.2)
    - B (p.1 + e n p.2.1.2, p.2.1.1) - B (p.1, p.2.1.2)

end Higgs3dCurv

end
