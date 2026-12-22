import PaperAv

/-!
# One step of the representation: the density of the next level for every structure

Paper, 4.2 and (5.4), in the form without delta functions (`OneStep` of `PaperAv`). A function `G` of the configurations of a level, integrable and gauge invariant; a finite
family of factors `θ i` (the structures of the step) whose sum is 1 at every point where the new links are the averages of the old ones. The density of the next level for the
structure `i` is `stepOp G (θ i)`. The sum of the integrals of these densities is the integral of `G`, and every density is again integrable and gauge invariant; so the step can be repeated.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

/-- the action of a gauge function on a configuration. -/
def gY {m : ℕ} (lam : Si m → Circle) (Y : Yy m) : Yy m := (fun x => (lam x : ℂ) * Y.1 x, guC lam Y.2)

/-- gauge invariance under all gauge functions. -/
def GInv {m : ℕ} {E : Type} (G : Yy m → E) : Prop := ∀ (lam : Si m → Circle) (Y : Yy m), G (gY lam Y) = G Y

/-- the fine configuration that belongs to the raw variables `Y` and the new configuration `Y'`. -/
def eff {n : ℕ} (Y' : Yy n) (Y : Yy (5 * n)) : Yy (5 * n) := (Y.1, fib Y'.2 Y.2)

/-- the density of the next level: the integral over the raw variables of the function, the factor and the kernel at the fine configuration. -/
def stepOp {n : ℕ} [NeZero n] (G : Yy (5 * n) → ℂ) (θ : Yy (5 * n) → Yy n → ℝ) (Y' : Yy n) : ℂ :=
  ∫ Y, G (eff Y' Y) * ((θ (eff Y' Y) Y' * kerD (cl (eff Y' Y).2) Y.1 Y'.1 : ℝ) : ℂ) ∂(volY (5 * n))

/-- the factor of a structure: measurable, bounded, invariant under the block gauge functions of the fine level, and covariant under the gauge functions of the coarse level that are continued constantly to
    the blocks. -/
structure Fac {n : ℕ} (θ : Yy (5 * n) → Yy n → ℝ) : Prop where
  meas : Measurable fun p : Yy (5 * n) × Yy n => θ p.1 p.2
  bdd : ∃ B : ℝ, ∀ Y Y', |θ Y Y'| ≤ B
  block : ∀ Y', BlockInv fun Y => θ Y Y'
  coarse : ∀ (lam : Si n → Circle) Y Y', θ (gY (fun x => lam (bl x)) Y) (gY lam Y') = θ Y Y'

/-- **One step for complex functions.** -/
def OneStepC : Prop := ∀ (n : ℕ) [NeZero n] (F : Yy (5 * n) → Yy n → ℂ), (Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) →
  (∀ Y', BlockInv fun Y => F Y Y') →
  ∫⁻ Y, (∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (‖F Y (ψ, avuC Y.2)‖ * kerD (cl Y.2) Y.1 ψ)) ∂(volY (5 * n)) ≠ ⊤ →
    Integrable (fun p : Yy n × Yy (5 * n) => F (eff p.1 p.2) p.1 * (kerD (cl (eff p.1 p.2).2) p.2.1 p.1.1 : ℂ)) ((volY n).prod (volY (5 * n))) ∧
    ∫ Y, (∫ ψ : Si n → ℂ, F Y (ψ, avuC Y.2) * (kerD (cl Y.2) Y.1 ψ : ℂ)) ∂(volY (5 * n)) =
      ∫ Y', (∫ Y, F (eff Y' Y) Y' * (kerD (cl (eff Y' Y).2) Y.1 Y'.1 : ℂ) ∂(volY (5 * n))) ∂(volY n)

/-- **The step of the representation.** -/
def RepStep : Prop := ∀ (n : ℕ) [NeZero n] (G : Yy (5 * n) → ℂ), Measurable G → Integrable G (volY (5 * n)) → GInv G →
  ∀ (ι : Type) [Fintype ι] (θ : ι → Yy (5 * n) → Yy n → ℝ), (∀ i, Fac (θ i)) → (∀ (Y : Yy (5 * n)) (ψ : Si n → ℂ), ∑ i, θ i Y (ψ, avuC Y.2) = 1) →
    (∀ i, Measurable (stepOp G (θ i)) ∧ Integrable (stepOp G (θ i)) (volY n) ∧ GInv (stepOp G (θ i))) ∧
    ∫ Y, G Y ∂(volY (5 * n)) = ∑ i, ∫ Y', stepOp G (θ i) Y' ∂(volY n)

/-- a gauge invariant non-negative version: the integral of the modulus is not increased by a factor of modulus at most 1. -/
def RepAbs : Prop := ∀ (n : ℕ) [NeZero n] (G : Yy (5 * n) → ℂ), Measurable G → Integrable G (volY (5 * n)) → GInv G →
  ∀ θ : Yy (5 * n) → Yy n → ℝ, Fac θ → (∀ Y Y', |θ Y Y'| ≤ 1) → ∫ Y', ‖stepOp G θ Y'‖ ∂(volY n) ≤ ∫ Y, ‖G Y‖ ∂(volY (5 * n))

end

end PaperLean
