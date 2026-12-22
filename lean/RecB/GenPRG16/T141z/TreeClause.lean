import ShipBase.B4
import RecB.Def.C17Fl9
import RecB.GenPGG2.HoleTreeK2
import RecB.GenPSBP11.StepDGKa

set_option autoImplicit false

noncomputable section

open scoped Classical

namespace RecB.GenPMH2.TreeClause

theorem cd_le_dT {M : ℕ} (z y : NewLeanP5.Cube M) (i : Fin 3) : NewLeanP5.cd (z i) (y i) ≤ NewLeanP5.dT z y := by
  unfold NewLeanP5.dT
  exact Finset.le_sup (f := fun i => NewLeanP5.cd (z i) (y i)) (Finset.mem_univ i)

end RecB.GenPMH2.TreeClause

end
