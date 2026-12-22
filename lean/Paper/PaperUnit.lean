import PaperRep

/-!
# The labels of the last level: unitary gauge

Paper, 5.5. A gauge invariant function of the configurations of a lattice is integrated over the moduli of the sites and the angles of the bonds: four real labels per site, the
radius `s = |ψ| - ρ` and three bond fields `a = angle/e`, with the measure `J₀ (1 + s/ρ) ds da`, `J₀ = 2π ρ (e/2π)³`. The labels are the variables `A0Var n` of the formal gas.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

variable {n : ℕ} [NeZero n]

/-- the configuration in unitary gauge that belongs to the labels. -/
def conf (e ρ : ℝ) (x : NewLeanP5.A0Var n → ℝ) : Yy n :=
  (fun y => ((ρ + x (Sum.inl y) : ℝ) : ℂ), fun b => Circle.exp (e * x (Sum.inr b)))

/-- the range of the labels: radii `ρ + s > 0`, angles in `(-π, π]`. -/
def rangeL (e ρ : ℝ) : Set (NewLeanP5.A0Var n → ℝ) :=
  {x | (∀ y, -ρ < x (Sum.inl y)) ∧ ∀ b, -(Real.pi / e) < x (Sum.inr b) ∧ x (Sum.inr b) ≤ Real.pi / e}

/-- the constant per site. -/
def J0 (e ρ : ℝ) : ℝ := 2 * Real.pi * ρ * (e / (2 * Real.pi)) ^ 3

/-- the density of the labels. -/
def labD (e ρ : ℝ) (x : NewLeanP5.A0Var n → ℝ) : ℝ := ∏ y : Si n, (J0 e ρ * (1 + x (Sum.inl y) / ρ))

/-- **Unitary gauge.** For non-negative measurable functions, and for integrable complex functions. -/
def UnitGauge : Prop := ∀ (n : ℕ) [NeZero n] (e ρ : ℝ), 0 < e → 0 < ρ →
  (∀ G : Yy n → ℝ≥0∞, Measurable G → GInv G → ∫⁻ Y, G Y ∂(volY n) = ∫⁻ x in rangeL (n := n) e ρ, ENNReal.ofReal (labD e ρ x) * G (conf e ρ x)) ∧
  ∀ G : Yy n → ℂ, Measurable G → Integrable G (volY n) → GInv G →
    IntegrableOn (fun x => ((labD e ρ x : ℝ) : ℂ) * G (conf e ρ x)) (rangeL (n := n) e ρ) ∧
    ∫ Y, G Y ∂(volY n) = ∫ x in rangeL (n := n) e ρ, ((labD e ρ x : ℝ) : ℂ) * G (conf e ρ x)

/-- the gauge invariant quantities in terms of the labels: the modulus, and the covariant difference of a bond. -/
def LabelValues : Prop := ∀ (n : ℕ) [NeZero n] (e ρ : ℝ), 0 < e → 0 < ρ → ∀ x ∈ rangeL (n := n) e ρ,
  (∀ y, ‖(conf e ρ x).1 y‖ = ρ + x (Sum.inl y)) ∧
  (∀ b : Bo n, Complex.arg (((conf e ρ x).2 b : ℂ) * (conf e ρ x).1 (b.1 + ev n b.2) * (starRingEnd ℂ) ((conf e ρ x).1 b.1)) = e * x (Sum.inr b)) ∧
  ∀ Y : Yy n, (∀ y, Y.1 y ≠ 0) → ∃ lam : Si n → Circle, ∃ x' ∈ rangeL (n := n) e ρ, gY lam Y = conf e ρ x'

end

end PaperLean
