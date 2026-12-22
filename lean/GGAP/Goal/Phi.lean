module

public import GGAP.Goal.Centre
public import GGAP.Goal.Curv
public import GGAP.Goal.Source
public import Mathlib.Data.Fintype.Pi

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Smeared field strength ε^(3/2) Σ_p f_{μν(p)}(x_p) f_p. -/
def Phi (n : ℕ) [NeZero n] (ε ef : ℝ) (f : Source) (B : Bond n → ℝ) (m : Plaq n → ℤ) : ℝ :=
  Real.sqrt ε ^ 3 * ∑ p : Plaq n, f (centre ε p) p.2.1.1 p.2.1.2 * curv ef B m p

end Higgs3dCurv

end
