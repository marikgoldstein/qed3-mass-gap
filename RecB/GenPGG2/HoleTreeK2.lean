import ShipBase.B2
import RecB.GenPGG2.MGGeomK2

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

open Finset

open scoped Classical

namespace RecB.GenPGG2.HoleTreeK2

open RecB.GenPK80.GTiIface

open RecB.Def.K112StepZeroG2

open RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP3.GGSkel (GGParams NumG dInf)

open RecB.GenPGG2.MGGeomK2

section Frame

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

def tsuppG (Fr : GGFrameK2 V n) (ht : Fr.F.G.Hole → Finset V) : Fr.F.G.PieceG → Finset V
  | Sum.inl Q => Fr.F.G.psuppG (Sum.inl Q)
  | Sum.inr (Sum.inl x) => Fr.F.G.psuppG (Sum.inr (Sum.inl x))
  | Sum.inr (Sum.inr (Sum.inl t)) => Fr.F.G.psuppG (Sum.inr (Sum.inr (Sum.inl t)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) => Fr.F.G.psuppG (Sum.inr (Sum.inr (Sum.inr (Sum.inl z))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) =>
      Fr.F.G.psuppG (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr h)))) => ht h

def TreeClauseOn (Fr : GGFrameK2 V n) (P : Fr.F.G.PieceG) (A : Finset V) : Prop :=
  (∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (fun a b => (a, b) ∈ Fr.F.intE P ∨ (b, a) ∈ Fr.F.intE P) u v) ∧
  (∀ e ∈ Fr.F.intE P, e.1 ∈ A ∧ e.2 ∈ A) ∧ ∑ e ∈ Fr.F.intE P, Fr.dI e.1 e.2 ≤ Fr.F.intLen P

def GeomHypG_dIa (Fr : GGFrameK2 V n) (ht : Fr.F.G.Hole → Finset V) : Prop :=
  ∀ P : Fr.F.G.PieceG, Fr.F.isNew P → TreeClauseOn Fr P (tsuppG Fr ht P)

def GeomG_dIa (Fr : GGFrameK2 V n) (P : GGParams) (ht : Fr.F.G.Hole → Finset V) : Prop :=
  GeomMetricG Fr P ∧
  (∀ Q : Fr.F.G.PieceG, ¬ Fr.IsReg Q → (tsuppG Fr ht Q).Nonempty ∧
    ∃ E : Finset (V × V), ∑ e ∈ E, Fr.dI e.1 e.2 ≤ Fr.lenP Q ∧
      ∀ u ∈ tsuppG Fr ht Q, ∀ v ∈ tsuppG Fr ht Q, Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) u v) ∧
  (∀ Q : Fr.F.G.PieceG, Fr.F.isNew Q → Fr.lenP Q = Fr.F.intLen Q) ∧ GeomHypG_dIa Fr ht ∧
  (∀ h : Fr.F.G.Hole, ht h ⊆ Fr.F.G.psuppG (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr h))))))

end Frame

end RecB.GenPGG2.HoleTreeK2

end
