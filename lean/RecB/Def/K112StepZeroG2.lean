import ShipBase.B2
import RecB.Def.K112StepZeroG

set_option autoImplicit false

noncomputable section

open Finset

open scoped Classical

namespace RecB.Def.K112StepZeroG2

open RecB.GenPK80.GTiIface RecB.Def.K112StepZeroG

structure GasFrameG2 (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) where
  G : GasFrameG V n

  carrHat : G.Carr → ℕ

  tailHat : G.Tail → ℕ
  tailTS : G.Tail → ℕ
  tailS : G.Tail → ℕ

  compHat : G.Comp → ℕ

  holeHat : G.Hole → ℕ
  holeTS : G.Hole → ℕ
  holeS : G.Hole → ℕ
  holeTH : G.Hole → ℕ
  holeH : G.Hole → ℕ

  intE : G.PieceG → Finset (V × V)

namespace GasFrameG2

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (F : GasFrameG2 V n)

def isNew : F.G.PieceG → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

def intLen : F.G.PieceG → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl Y) => F.carrHat Y - 1
  | Sum.inr (Sum.inr (Sum.inl T)) => F.tailHat T - 1 + F.tailTS T + F.tailS T
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl K)))) => F.compHat K - 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr H)))) =>
      F.holeHat H - 1 + F.holeTS H + F.holeS H + F.holeTH H + F.holeH H

end GasFrameG2

end RecB.Def.K112StepZeroG2

end
