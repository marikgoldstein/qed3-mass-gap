import ShipBase.B2
import RecB.GenPK80.GTiObj4

set_option autoImplicit false

noncomputable section

open Finset

open scoped Classical

namespace RecB.Def.K112StepZeroG

open RecB.GenPK80.GTiIface

structure GasFrameG (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) where

  base : GasFrame V n

  Carr : Type
  carrFin : Fintype Carr
  carrDec : DecidableEq Carr

  carrSupp : Carr → Finset V

  carrFun : Carr → (V → ℝ) → ℂ

  Tail : Type
  tailFin : Fintype Tail
  tailDec : DecidableEq Tail

  tailSupp : Tail → Finset V

  tailFun : Tail → (V → ℝ) → ℂ

  tailTree : Tail → ℕ

  Lin : Finset V

  linFun : V → (V → ℝ) → ℂ

  Comp : Type
  compFin : Fintype Comp
  compDec : DecidableEq Comp
  compSupp : Comp → Finset V
  compFun : Comp → (V → ℝ) → ℂ

  Hole : Type
  holeFin : Fintype Hole
  holeDec : DecidableEq Hole

  holeSupp : Hole → Finset V

  holeFun : Hole → (V → ℝ) → ℂ

  holeCores : Hole → Finset base.Core

  Kc : Finset V

  Zs : Finset V

attribute [instance] GasFrameG.carrFin GasFrameG.carrDec GasFrameG.tailFin GasFrameG.tailDec GasFrameG.compFin GasFrameG.compDec GasFrameG.holeFin GasFrameG.holeDec

namespace GasFrameG

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (G : GasFrameG V n)

abbrev PieceG : Type := G.base.Piece ⊕ G.Carr ⊕ G.Tail ⊕ V ⊕ G.Comp ⊕ G.Hole

def psuppG : G.PieceG → Finset V
  | Sum.inl P => G.base.psupp P
  | Sum.inr (Sum.inl Y) => G.carrSupp Y
  | Sum.inr (Sum.inr (Sum.inl T)) => G.tailSupp T
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) => {z}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl K)))) => G.compSupp K
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr H)))) => G.holeSupp H

def pfunG : G.PieceG → (V → ℝ) → ℂ
  | Sum.inl P => G.base.pfun P
  | Sum.inr (Sum.inl Y) => G.carrFun Y
  | Sum.inr (Sum.inr (Sum.inl T)) => G.tailFun T
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) => G.linFun z
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl K)))) => G.compFun K
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr H)))) => G.holeFun H

abbrev ConfigG : Type :=
  G.base.Config × Finset G.Carr × Finset G.Tail × Finset V × Finset G.Comp × Finset G.Hole

def newPieces (c : G.ConfigG) : Finset G.PieceG :=
  c.2.1.image (fun Y => Sum.inr (Sum.inl Y)) ∪ c.2.2.1.image (fun T => Sum.inr (Sum.inr (Sum.inl T))) ∪
    c.2.2.2.1.image (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))) ∪
    c.2.2.2.2.1.image (fun K => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl K))))) ∪
    c.2.2.2.2.2.image (fun H => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr H)))))

def piecesG (c : G.ConfigG) : Finset G.PieceG := (G.base.pieces c.1).image Sum.inl ∪ G.newPieces c

def newSupp (c : G.ConfigG) : Finset V := (G.newPieces c).biUnion G.psuppG

def ValidG (c : G.ConfigG) : Prop :=
  G.base.Valid c.1 ∧ c.2.2.2.1 ⊆ G.Lin ∧ Disjoint c.1.2.2.1 (G.newSupp c ∪ G.Zs)

def JoinedG (D₀ : ℕ) (P Q : G.PieceG) : Prop := setDist G.base.d (G.psuppG P) (G.psuppG Q) ≤ D₀

def WofG (K : Finset G.PieceG) : Finset V := K.biUnion G.psuppG

end GasFrameG

end RecB.Def.K112StepZeroG

end
