import PaperChain
import PaperStart

/-!
# The first step of the representation, with the closed integer field

On the finest level the weight and the cutoffs contain the closed integer field `m`. A gauge transformation of the links moves `m` by a bijection (`StartGauge`); the sum over `m` is invariant. After the first step no
integer field is left: the density of the next level for the structure `i` contains the sum over `m`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

/-- the density of the next level for a function and a factor that contain the integer field. -/
def stepOpZ {n : ℕ} [NeZero n] (G : Yy (5 * n) → Cl (5 * n) → ℂ) (θ : Yy (5 * n) → Cl (5 * n) → Yy n → ℝ) (Y' : Yy n) : ℂ :=
  ∫ Y, (∑' m, G (eff Y' Y) m * ((θ (eff Y' Y) m Y' : ℝ) : ℂ)) * ((kerD (cl (eff Y' Y).2) Y.1 Y'.1 : ℝ) : ℂ) ∂(volY (5 * n))

/-- the factor of a structure of the first step; `σ lam Y` is the bijection of the integer fields that belongs to a gauge transformation. -/
structure FacZ {n : ℕ} [NeZero n] (σ : (Si (5 * n) → Circle) → Yy (5 * n) → Cl (5 * n) ≃ Cl (5 * n)) (θ : Yy (5 * n) → Cl (5 * n) → Yy n → ℝ) : Prop where
  meas : ∀ m, Measurable fun p : Yy (5 * n) × Yy n => θ p.1 m p.2
  bdd : ∃ B : ℝ, ∀ Y m Y', |θ Y m Y'| ≤ B
  block : ∀ (lam : Si (5 * n) → Circle), (∀ y : Si n, lam (corner y) = 1) → ∀ Y m Y', θ (gY lam Y) (σ lam Y m) Y' = θ Y m Y'
  coarse : ∀ (lam : Si n → Circle) Y m Y', θ (gY (fun x => lam (bl x)) Y) (σ (fun x => lam (bl x)) Y m) (gY lam Y') = θ Y m Y'

/-- **The first step.** -/
def RepFirst : Prop := ∀ (n : ℕ) [NeZero n] (G : Yy (5 * n) → Cl (5 * n) → ℂ) (σ : (Si (5 * n) → Circle) → Yy (5 * n) → Cl (5 * n) ≃ Cl (5 * n)),
  (∀ m, Measurable fun Y => G Y m) → ∫⁻ Y, ∑' m, ENNReal.ofReal ‖G Y m‖ ∂(volY (5 * n)) ≠ ⊤ → (∀ lam Y m, G (gY lam Y) (σ lam Y m) = G Y m) →
  ∀ (ι : Type) [Fintype ι] (θ : ι → Yy (5 * n) → Cl (5 * n) → Yy n → ℝ), (∀ i, FacZ σ (θ i)) → (∀ (Y : Yy (5 * n)) m (ψ : Si n → ℂ), ∑ i, θ i Y m (ψ, avuC Y.2) = 1) →
    (∀ i, Measurable (stepOpZ G (θ i)) ∧ Integrable (stepOpZ G (θ i)) (volY n) ∧ GInv (stepOpZ G (θ i))) ∧
    ∫ Y, (∑' m, G Y m) ∂(volY (5 * n)) = ∑ i, ∫ Y', stepOpZ G (θ i) Y' ∂(volY n)

end

end PaperLean
