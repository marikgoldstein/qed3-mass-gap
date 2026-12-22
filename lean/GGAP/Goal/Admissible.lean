module

public import Mathlib.Algebra.Group.Nat.Defs

@[expose] public noncomputable section

namespace Higgs3dCurv

/-- Box sizes whose side is a multiple of j · δ₀. -/
def Admissible (j N n : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ n = k * j * 5 ^ N

end Higgs3dCurv

end
