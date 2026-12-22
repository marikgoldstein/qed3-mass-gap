module

public import GGAP.Goal.Admissible
public import GGAP.Goal.IsTest
public import GGAP.Goal.Zbox

@[expose] public noncomputable section

open Filter Topology

namespace Higgs3dCurv

/-- Infinite-volume limit at level `N`, along admissible box sizes. -/
def IsLevelLimit [LamR] (δ₀ ℓ : ℝ) (δm : ℕ → ℕ → ℝ) (j N : ℕ) (ZN : Source → ℂ) : Prop :=
  ∃ nk : ℕ → ℕ, Tendsto nk atTop atTop ∧ (∀ k, Admissible j N (nk k)) ∧
    ∀ f, IsTest f → Tendsto (fun k => Zbox δ₀ ℓ (δm N (nk k)) N (nk k) f) atTop (𝓝 (ZN f))

end Higgs3dCurv

end
