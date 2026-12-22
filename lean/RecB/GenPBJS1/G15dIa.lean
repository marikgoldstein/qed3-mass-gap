import ShipBase.B2
import RecB.GenPBJS1.G7dIa

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

set_option linter.deprecated false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPBJS1.G15dIa

open RecB.GenPK80.GTiIface

open RecB.GenPK112.GTiG4 (treeSum_eq treeTerm_nonneg treeSum_nonneg treeTerm_le_treeSum treeTerm_exp)

open RecB.Def.K112StepZeroG

open RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP3.GGSkel (GGParams NumG)

open RecB.GenP1663.BprimeT (treeSum)

open RecB.GenPGG2.HoleTreeK2 (GeomG_dIa)

open RecB.GenPBJS1.LeafDIaC (CoreCoverG)

section Gas

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK2 V n) (P : GGParams)

theorem rStar_nonneg (hN : NumG P) (i : Fin n) : 0 ≤ Fr.rStarG P i := by
  unfold GGFrameK2.rStarG; have := hN.1.2.2.2.2.2.1; positivity

theorem prod_regOnce {k : ℕ} {X : Fin k → Fr.PolyK2} (hX : Fr.RegOnce X) (f : Fin n → ℝ) :
    ∏ i, f i = ∏ j, ∏ i ∈ Fr.IX (X j), f i := by
  have hdisj : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun j => Fr.IX (X j)) := by
    intro j _ j' _ hjj'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j0, _, hj0⟩ := hX i
    exact hjj' ((hj0 j hi).trans (hj0 j' hi').symm)
  have hcover : (univ : Finset (Fin k)).biUnion (fun j => Fr.IX (X j)) = univ := by
    ext i; simp only [mem_biUnion, mem_univ, true_and, iff_true]
    obtain ⟨j0, hj0, _⟩ := hX i
    exact ⟨j0, hj0⟩
  rw [← prod_biUnion hdisj, hcover]

theorem norm_term_real {k : ℕ} (S : PolymerGas.PolymerSystem Fr.PolyK2) (X : Fin k → Fr.PolyK2) (ρ : Fr.PolyK2 → ℝ)
    (hρ : ∀ Y, 0 ≤ ρ Y) :
    ‖((S.ursell X : ℝ) : ℂ) * ∏ j, ((ρ (X j) : ℝ) : ℂ)‖ = |S.ursell X| * ∏ j, ρ (X j) := by
  rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  congr 1; apply prod_congr rfl; intro j _; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ _)]

end Gas

theorem weight_cancel (P : GGParams) (hε : 0 < P.ε₂) (x ci : ℝ) (hci : 0 < ci) :
    P.C * Real.exp (P.a * x) * ci * (P.ε₂ * Real.exp (-P.a * x) / ci) =
      4 * Real.exp (P.ν / 2 * ((P.D₀ : ℝ) + 1)) := by
  have hexp : Real.exp (P.a * x) * Real.exp (-P.a * x) = 1 := by
    rw [← Real.exp_add, show P.a * x + -P.a * x = 0 by ring, Real.exp_zero]
  have h1 : P.C * Real.exp (P.a * x) * ci * (P.ε₂ * Real.exp (-P.a * x) / ci) =
      P.C * P.ε₂ * (Real.exp (P.a * x) * Real.exp (-P.a * x)) * (ci / ci) := by ring
  rw [h1, hexp, div_self hci.ne', mul_one, mul_one]
  unfold Params.C
  rw [div_mul_cancel₀ _ hε.ne']

end RecB.GenPBJS1.G15dIa

end
