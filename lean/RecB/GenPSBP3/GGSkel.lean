import ShipBase.B2
import RecB.GenPK80.GTiG5v4

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPSBP3.GGSkel

open RecB.GenPK80.GTiIface

open RecB.GenP1663.BprimeT (treeSum)

section Dist

variable {M : ℕ} [NeZero M]

def dInf (u v : NewLeanP5.A0Var M) : ℕ := RecB.GenP1663.BprimeT.dT (NewLeanP5.own u) (NewLeanP5.own v)

end Dist

structure GGParams extends Params where

  mG : ℝ

def NumG (P : GGParams) : Prop :=
  NumHyp P.toParams ∧ 0 < P.mG ∧ 8 * P.mG ≤ P.ν

inductive FKind
  | fac
  | vac
  | tail
  | site
  deriving DecidableEq

structure GGFrame (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) extends GasFrame V n where
  kind : Fac → FKind
  dI : V → V → ℕ
  aF : Fac → ℝ
  aC : Core → ℝ
  wF : Fac → ℝ
  wC : Core → ℝ
  lenF : Fac → ℕ
  lenC : Core → ℕ

end RecB.GenPSBP3.GGSkel

end
