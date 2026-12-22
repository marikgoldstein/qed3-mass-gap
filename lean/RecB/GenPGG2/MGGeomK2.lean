import ShipBase.B2
import RecB.GenPK110.GTiT125v4
import RecB.GenPK111.G405M
import RecB.GenPK111.G4E
import RecB.GenPK112.GTiG4
import RecB.GenPK80.GB3v4
import RecB.GenPSBP11.GGFrameK2
import RecB.GenPSBP3.GGFrameK
import RecB.GenPSBP7.StepDAbs

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

open Finset

open scoped Classical

namespace RecB.GenPGG2.MGGeomK2

open RecB.GenPK80.GTiIface

open RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP3.GGSkel (GGParams NumG dInf)

section Metric

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

def GeomMetricG (Fr : GGFrameK2 V n) (P : GGParams) : Prop :=
  (∀ i, (Fr.F.G.base.Vr i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (Fr.F.G.base.Vr i) (Fr.F.G.base.Vr j)) ∧
  (∀ x y z, Fr.F.G.base.d x z ≤ Fr.F.G.base.d x y + Fr.F.G.base.d y z) ∧
  (∀ (μ : ℝ), 0 < μ → ∀ u, ∑ v, Real.exp (-μ * (Fr.F.G.base.d u v : ℝ)) ≤ (P.NVar : ℝ) * Params.Smu μ) ∧
  (∀ u, ((univ.filter (fun v => Fr.F.G.base.d u v ≤ P.D₀)).card : ℝ) ≤ P.VD₀) ∧
  (∀ u v, Fr.dI u v ≤ Fr.F.G.base.d u v) ∧ (∀ u v, Fr.dI u v = Fr.dI v u) ∧ (∀ u, Fr.dI u u = 0) ∧
  (∀ x y z, Fr.dI x z ≤ Fr.dI x y + Fr.dI y z)

end Metric

end RecB.GenPGG2.MGGeomK2

end
