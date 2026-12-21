import ShipBase.B2
import RecB.GenPK80.GTiObj4

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPK80.GTiIface

open RecB.GenP1663.BprimeT (treeSum)

def treeTerm {k : ℕ} (w : Fin k → Fin k → ℝ) (T : SimpleGraph (Fin k)) : ℝ :=
  ∏ a, ∏ b, if a < b ∧ T.Adj a b then w a b else 1

def NumHyp (P : Params) : Prop :=
  0 < P.ν ∧ 0 < P.a ∧ P.a ≤ 2 * (10 : ℝ) ^ (-6 : ℤ) ∧ 0 < P.θ₀ ∧ P.θ₀ ≤ 1 ∧ 0 < P.ε₂ ∧ P.ε₂ ≤ 1 ∧ 0 ≤ P.η₁ ∧ 0 ≤ P.δF ∧
  1 ≤ P.Lab ∧ 2 * P.VD₀ * P.ε₂ ≤ (10 : ℝ) ^ (-355000 : ℤ) * P.a ∧
  909 / 100 * P.η3 + 101 / 100 * P.ε3 + 432 * Real.exp (-P.g2) ≤ P.ε₂ ∧ Real.log (684 * Real.exp 1) ≤ P.g2

end RecB.GenPK80.GTiIface

end
