module

public import GGAP.Goal.IsTest
public import Mathlib.Analysis.Complex.Norm

@[expose] public noncomputable section

open Filter Topology

namespace Higgs3dCurv

/-- Limit along the levels `Nk`. -/
def IsLimit (Zlev : ℕ → Source → ℂ) (Nk : ℕ → ℕ) (Z : Source → ℂ) : Prop :=
  ∀ f, IsTest f → Tendsto (fun k => Zlev (Nk k) f) atTop (𝓝 (Z f))

end Higgs3dCurv

end
