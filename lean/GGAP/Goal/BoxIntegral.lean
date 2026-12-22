module

public import GGAP.Goal.Dm
public import GGAP.Goal.Weight
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public noncomputable section

open MeasureTheory

namespace Higgs3dCurv

/-- Integral over ρ ≥ 0 and B ∈ (-π/e_f, π/e_f], sum over closed m. -/
def boxIntegral (n : ℕ) [NeZero n] (ef lamf rhof2 δm : ℝ)
    (F : (Site n → ℝ) → (Bond n → ℝ) → (Plaq n → ℤ) → ℂ) : ℂ :=
  ∫ ρ in {ρ : Site n → ℝ | ∀ x, 0 ≤ ρ x},
    ∫ B in {B : Bond n → ℝ | ∀ b, B b ∈ Set.Ioc (-(Real.pi / ef)) (Real.pi / ef)},
      ∑' m : Plaq n → ℤ,
        Set.indicator {m : Plaq n → ℤ | ∀ x, dm m x = 0}
          (fun m => F ρ B m * ((weight n ef lamf rhof2 δm ρ B m : ℝ) : ℂ)) m

end Higgs3dCurv

end
