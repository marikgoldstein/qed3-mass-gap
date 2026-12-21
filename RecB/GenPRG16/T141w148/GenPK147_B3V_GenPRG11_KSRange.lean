import ShipBase.B4
import RecB.Def.C17Fl9
import RecB.GenPGG2.HoleTreeK2
import RecB.GenPSBP11.StepDGKa

set_option autoImplicit false

namespace W0B.ChartB3V

variable {N M : ℕ} [NeZero M]

set_option linter.unusedSectionVars false

instance instNeZeroP : NeZero (M * 5 ^ N) := ⟨Nat.mul_ne_zero (NeZero.ne M) (by positivity)⟩

end W0B.ChartB3V

set_option autoImplicit false

variable {Mτ Kτ Nτ : ℕ} [NeZero Mτ]
