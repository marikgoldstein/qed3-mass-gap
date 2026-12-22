module

public import GGAP.Goal.BoxExpect
public import GGAP.Goal.Ef
public import GGAP.Goal.Eps
public import GGAP.Goal.Lamf
public import GGAP.Goal.Phi
public import GGAP.Goal.Rhof2

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Generating functional of the box with `n ≠ 0` sites per side at level `N`. -/
def ZboxNZ [LamR] (δ₀ ℓ δm : ℝ) (N n : ℕ) [NeZero n] (f : Source) : ℂ :=
  boxExpect n (ef ℓ N) (lamf ℓ N) (rhof2 δ₀ ℓ N) δm
    (fun _ B m => Complex.exp (Complex.I * ((Phi n (eps δ₀ N) (ef ℓ N) f B m : ℝ) : ℂ)))

end Higgs3dCurv

end
