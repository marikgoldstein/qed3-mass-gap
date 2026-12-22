import ShipBase.B2
import RecB.GenPK80.GTiSteps4

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPK112.GTiG4

open RecB.GenPK80.GTiIface

open RecB.GenP1663.BprimeT (treeSum)

theorem treeSum_eq {k : ℕ} (w : Fin k → Fin k → ℝ) :
    treeSum w = ∑ T ∈ univ.filter (fun T : SimpleGraph (Fin k) => T.IsTree), treeTerm w T := rfl

theorem treeTerm_nonneg {k : ℕ} {w : Fin k → Fin k → ℝ} (hw : ∀ a b, 0 ≤ w a b) (T : SimpleGraph (Fin k)) :
    0 ≤ treeTerm w T := by
  unfold treeTerm
  apply prod_nonneg; intro a _; apply prod_nonneg; intro b _
  split_ifs
  · exact hw a b
  · exact zero_le_one

theorem treeSum_nonneg {k : ℕ} {w : Fin k → Fin k → ℝ} (hw : ∀ a b, 0 ≤ w a b) : 0 ≤ treeSum w := by
  rw [treeSum_eq]; exact sum_nonneg (fun T _ => treeTerm_nonneg hw T)

theorem treeTerm_le_treeSum {k : ℕ} {w : Fin k → Fin k → ℝ} (hw : ∀ a b, 0 ≤ w a b) {T : SimpleGraph (Fin k)}
    (hT : T.IsTree) : treeTerm w T ≤ treeSum w := by
  rw [treeSum_eq]
  exact single_le_sum (f := fun T => treeTerm w T) (fun T _ => treeTerm_nonneg hw T) (by simp [hT])

theorem treeTerm_exp {k : ℕ} (x : Fin k → Fin k → ℝ) (T : SimpleGraph (Fin k)) :
    treeTerm (fun a b => Real.exp (x a b)) T =
      Real.exp (∑ a, ∑ b, if a < b ∧ T.Adj a b then x a b else 0) := by
  unfold treeTerm
  rw [Real.exp_sum]
  apply prod_congr rfl; intro a _
  rw [Real.exp_sum]
  apply prod_congr rfl; intro b _
  split_ifs <;> simp

end RecB.GenPK112.GTiG4

end
