import ShipBase.B2
import RecB.Def.K112StepZeroG2
import RecB.GenPSBP3.GGSkel

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.dupNamespace false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPSBP11.GGFrameK2

open RecB.GenPK80.GTiIface

open RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2

open RecB.GenPSBP3.GGSkel (dInf GGParams NumG)

open RecB.GenP1663.BprimeT (treeSum)

structure GGFrameK2 (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) where
  F : GasFrameG2 V n
  dI : V → V → ℕ
  aP : F.G.PieceG → ℝ
  wP : F.G.PieceG → ℝ
  lenP : F.G.PieceG → ℕ

  ctx : F.G.PieceG → Finset F.G.base.Core

namespace GGFrameK2

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK2 V n)

def ValidK2 (c : Fr.F.G.ConfigG) : Prop :=
  Fr.F.G.ValidG c ∧ ∀ P ∈ Fr.F.G.newPieces c,
    Fr.ctx P = c.1.2.2.2.filter (fun Y => (Fr.F.G.base.S Y ∩ Fr.F.G.psuppG P).Nonempty)

abbrev PolyK2 : Type := {c : Fr.F.G.ConfigG // Fr.ValidK2 c ∧ (Fr.F.G.piecesG c).Nonempty}

def coresOf (K : Finset Fr.F.G.PieceG) : Finset Fr.F.G.base.Core := K.toLeft.toRight.toRight.toRight

def facsOf (K : Finset Fr.F.G.PieceG) : Finset Fr.F.G.base.Fac := K.toLeft.toRight.toLeft

def newOf (K : Finset Fr.F.G.PieceG) : Finset Fr.F.G.PieceG := K.filter (fun P => Fr.F.isNew P)

def keptX (K : Finset Fr.F.G.PieceG) : Finset V :=
  (Fr.facsOf K).biUnion Fr.F.G.base.fsupp ∪ (Fr.coresOf K).biUnion Fr.F.G.base.keep ∪
    (((Fr.newOf K).biUnion Fr.F.G.psuppG ∩ Fr.F.G.base.U) \
      ((Fr.facsOf K).biUnion Fr.F.G.base.fsupp ∪ (Fr.coresOf K).biUnion Fr.F.G.base.S))

def fcomp (K : Finset Fr.F.G.PieceG) (φ : V → ℝ) : ℂ :=
  (∏ P ∈ K, Fr.F.G.pfunG P φ) * ∏ u ∈ Fr.keptX K, (1 - Fr.F.G.base.Yfun u φ)

def IX (X : Fr.PolyK2) : Finset (Fin n) := X.1.1.1

def WX (X : Fr.PolyK2) : Finset V := Fr.F.G.WofG (Fr.F.G.piecesG X.1)

def RegOnce {k : ℕ} (X : Fin k → Fr.PolyK2) : Prop := ∀ i : Fin n, ∃! j : Fin k, i ∈ Fr.IX (X j)

def IsReg : Fr.F.G.PieceG → Prop
  | Sum.inl (Sum.inl _) => True
  | _ => False

def nonReg (c : Fr.F.G.ConfigG) : Finset Fr.F.G.PieceG := (Fr.F.G.piecesG c).filter (fun P => ¬ Fr.IsReg P)

def actPreG (P : GGParams) (c : Fin n → ℝ) (X : Fr.PolyK2) : ℝ :=
  (∏ i ∈ Fr.IX X, c i) * Real.exp (P.κbar ^ 2 * ((Fr.WX X).card : ℝ)) * ∏ Q ∈ Fr.nonReg X.1, Fr.aP Q

def pieceWG (r : Fin n → ℝ) : Fr.F.G.PieceG → ℝ
  | Sum.inl (Sum.inl i) => r i
  | Q => Fr.wP Q

def rStarG (P : GGParams) (i : Fin n) : ℝ := P.ε₂ * Real.exp (-P.a * ((Fr.F.G.base.Vr i).card : ℝ))

end GGFrameK2

end RecB.GenPSBP11.GGFrameK2

end
