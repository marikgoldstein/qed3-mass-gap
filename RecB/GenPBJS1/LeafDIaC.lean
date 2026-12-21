import ShipBase.B2
import RecB.GenPGG2.HoleTreeK2
import RecB.GenPSBP10.G14K2
import RecB.GenPSBP4.G13K2

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPBJS1.LeafDIaC

open RecB.GenPK80.GTiIface

open RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2

open RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP3.GGSkel (dInf GGParams NumG)

open RecB.GenP1663.BprimeT (treeSum)

open RecB.GenPGG2.HoleTreeK2 (GeomG_dIa tsuppG)

section Frame

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

def CoreCoverG (Fr : GGFrameK2 V n) (ht : Fr.F.G.Hole → Finset V) : Prop :=
  ∀ (X : Fr.PolyK2) (h : Fr.F.G.Hole),
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr h)))) : Fr.F.G.PieceG) ∈ Fr.F.G.piecesG X.1 →
    ∀ u ∈ Fr.F.G.psuppG (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr h))))), ∃ w ∈ ht h,
      Relation.ReflTransGen
        (fun x y => ∃ Q ∈ Fr.F.G.piecesG X.1, ¬ Fr.IsReg Q ∧ x ∈ tsuppG Fr ht Q ∧ y ∈ tsuppG Fr ht Q) u w

end Frame

end RecB.GenPBJS1.LeafDIaC

end
