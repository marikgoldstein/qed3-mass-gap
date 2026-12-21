import ShipBase.B2
import RecB.GenPBJS1.LeafDIaC
import RecB.GenPGG2.GeomDIaLemmas

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.deprecated false

noncomputable section

open MeasureTheory Finset PolymerGas

open scoped Classical

namespace RecB.GenPBJS1.G7dIa

open RecB.GenPK80.GTiIface

open RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2

open RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP3.GGSkel (GGParams NumG)

open RecB.GenPSBP4.G2bExactK2

open RecB.GenP1663.BprimeT (treeSum)

open RecB.GenPGG2.HoleTreeK2 (GeomG_dIa)

section Basic

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK2 V n)

theorem rStarG_nonnegK2 (P : GGParams) (hN : NumG P) (i : Fin n) : 0 ≤ Fr.rStarG P i := by
  unfold GGFrameK2.rStarG
  have := hN.1.2.2.2.2.2.1
  positivity

theorem psuppG_nonempty (P : GGParams) {ht : Fr.F.G.Hole → Finset V} (hG : GeomG_dIa Fr P ht) (Q : Fr.F.G.PieceG) : (Fr.F.G.psuppG Q).Nonempty :=
  RecB.GenPGG2.GeomDIaLemmas.psuppG_nonempty_of_dIa Fr P ht hG Q

theorem joined_witnessG (P : GGParams) {ht : Fr.F.G.Hole → Finset V} (hG : GeomG_dIa Fr P ht) {D₀ : ℕ} {A B : Fr.F.G.PieceG}
    (h : Fr.F.G.JoinedG D₀ A B) : ∃ u ∈ Fr.F.G.psuppG A, ∃ w ∈ Fr.F.G.psuppG B, Fr.F.G.base.d u w ≤ D₀ := by
  have hne : (Fr.F.G.psuppG A ×ˢ Fr.F.G.psuppG B).Nonempty :=
    (psuppG_nonempty Fr P hG A).product (psuppG_nonempty Fr P hG B)
  unfold GasFrameG.JoinedG setDist at h
  rw [dif_pos hne] at h
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' hne (fun p => Fr.F.G.base.d p.1 p.2)
  rw [hpe] at h
  exact ⟨p.1, (mem_product.1 hp).1, p.2, (mem_product.1 hp).2, h⟩

theorem WofG_nonempty (P : GGParams) {ht : Fr.F.G.Hole → Finset V} (hG : GeomG_dIa Fr P ht) {K : Finset Fr.F.G.PieceG} (hK : K.Nonempty) :
    (Fr.F.G.WofG K).Nonempty := by
  obtain ⟨A, hA⟩ := hK
  obtain ⟨u, hu⟩ := psuppG_nonempty Fr P hG A
  exact ⟨u, by unfold GasFrameG.WofG; exact mem_biUnion.2 ⟨A, hA, hu⟩⟩

end Basic

end RecB.GenPBJS1.G7dIa

end
