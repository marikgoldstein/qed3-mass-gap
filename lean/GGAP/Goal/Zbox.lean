module

public import GGAP.Goal.ZboxNZ

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- The same for every `n` (value 0 at `n = 0`, never used). -/
def Zbox (δ₀ ℓ δm : ℝ) (N n : ℕ) (f : Source) : ℂ :=
  if h : n = 0 then 0 else @ZboxNZ δ₀ ℓ δm N n ⟨h⟩ f

end Higgs3dCurv

end
