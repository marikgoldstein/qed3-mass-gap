module

public import GGAP.Goal.BoxIntegral

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Expectation in the box. -/
def boxExpect (n : ℕ) [NeZero n] (ef lamf rhof2 δm : ℝ)
    (F : (Site n → ℝ) → (Bond n → ℝ) → (Plaq n → ℤ) → ℂ) : ℂ :=
  boxIntegral n ef lamf rhof2 δm F / boxIntegral n ef lamf rhof2 δm (fun _ _ _ => 1)

end Higgs3dCurv

end
