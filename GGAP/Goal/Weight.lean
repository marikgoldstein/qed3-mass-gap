module

public import GGAP.Goal.Curv
public import GGAP.Goal.Hop
public import GGAP.Goal.SiteWeight
public import Mathlib.Data.Fintype.Pi

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Weight of a configuration (ρ, B, m). -/
def weight (n : ℕ) [NeZero n] (ef lamf rhof2 δm : ℝ)
    (ρ : Site n → ℝ) (B : Bond n → ℝ) (m : Plaq n → ℤ) : ℝ :=
  (∏ x : Site n, siteWeight lamf rhof2 δm (ρ x)) *
  (∏ b : Bond n, hop ef (ρ b.1) (ρ (b.1 + e n b.2)) (B b)) *
  (∏ p : Plaq n, Real.exp (-(1 / 2) * curv ef B m p ^ 2))

end Higgs3dCurv

end
