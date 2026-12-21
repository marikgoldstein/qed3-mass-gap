module

public import GGAP.Goal.IsLimit
public import GGAP.Goal.TimeContinuous
public import GGAP.Goal.TimeInvariant

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Continuum limit: a limit along increasing levels, time-invariant and time-continuous. -/
def IsContinuumLimit (Zlev : ℕ → Source → ℂ) (Z : Source → ℂ) : Prop :=
  ∃ Nk : ℕ → ℕ, StrictMono Nk ∧ IsLimit Zlev Nk Z ∧ TimeInvariant Z ∧ TimeContinuous Z

end Higgs3dCurv

end
