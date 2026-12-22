import ShipBase.B2
import RecB.Def.K112StepZeroG2
import RecB.GenPSBP3.GGSkel

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.dupNamespace false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPSBP3.GGFrameK

open RecB.GenPK80.GTiIface

open RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2

open RecB.GenPSBP3.GGSkel (dInf GGParams NumG)

open RecB.GenP1663.BprimeT (treeSum)

structure GGFrameK (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) where
  F : GasFrameG2 V n
  dI : V → V → ℕ
  aP : F.G.PieceG → ℝ
  wP : F.G.PieceG → ℝ
  lenP : F.G.PieceG → ℕ

end RecB.GenPSBP3.GGFrameK

end
