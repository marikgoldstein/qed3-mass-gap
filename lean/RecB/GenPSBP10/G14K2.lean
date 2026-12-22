import ShipBase.B2
import RecB.GenPK80.GGStepF2b
import RecB.GenPSBP10.G14K2Poly

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset PolymerGas

open scoped Classical

namespace RecB.GenPSBP10.G14K2

open RecB.GenPK80.GTiIface RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2 RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP10.G14K2Poly

open RecB.GenPK124.G4D RecB.GenPK124.G4C RecB.GenPK124.G4F RecB.GenPK80.GGStepF2b

open RecB.GenPSBP3.GGSkel (GGParams NumG)

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK2 V n)

def nodeG (Q : Fr.F.G.PieceG) (u : V) : Fin n ⊕ V :=
  match Q with
  | Sum.inl (Sum.inl i) => Sum.inl i
  | _ => Sum.inr u

theorem mem_nS_nodeG {Q : Fr.F.G.PieceG} {u : V} (hu : u ∈ Fr.F.G.psuppG Q) :
    u ∈ nS Fr.F.G.base (nodeG Fr Q u) := by
  rcases Q with (i | P') | Q'
  · exact hu
  · exact mem_singleton_self u
  · exact mem_singleton_self u

theorem nρ_nodeG_le {A B : Fr.F.G.PieceG} {u w : V} (hu : u ∈ Fr.F.G.psuppG A) (hw : w ∈ Fr.F.G.psuppG B) :
    nρ Fr.F.G.base (nodeG Fr A u) (nodeG Fr B w) ≤ (Fr.F.G.base.d u w : ℝ) := by
  unfold nρ
  exact_mod_cast setDist_le_of_mem Fr.F.G.base (mem_nS_nodeG Fr hu) (mem_nS_nodeG Fr hw)

end RecB.GenPSBP10.G14K2

end
