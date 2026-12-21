import ShipBase.B2
import RecB.GenPK80.GTiSteps4

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPK80.GTiIface

open RecB.GenP1663.BprimeT (treeSum)

section G5proof

variable {M : ℕ} [NeZero M]

theorem dT_self (z : NewLeanP5.Cube M) : RecB.GenP1663.BprimeT.dT z z = 0 := by
  unfold RecB.GenP1663.BprimeT.dT
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i _
  simp [RecB.GenP1663.BprimeT.cd]

theorem dT_le_cubeDist1 (x y : NewLeanP5.Cube M) : RecB.GenP1663.BprimeT.dT x y ≤ cubeDist1 x y := by
  unfold RecB.GenP1663.BprimeT.dT cubeDist1
  apply Finset.sup_le
  intro i _
  exact Finset.single_le_sum (f := fun k => min ((x k - y k).val) ((y k - x k).val))
    (fun k _ => Nat.zero_le _) (Finset.mem_univ i)

end G5proof

end RecB.GenPK80.GTiIface

end
