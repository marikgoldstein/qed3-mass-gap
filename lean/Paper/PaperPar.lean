import PaperUnitProof

/-!
# Partial return from the unitary gauge (T11 (a))

In unitary gauge the scalar field at a site is a positive number and the links carry the angles. For a set `D` of sites the phases can be put back at the sites of `D` only: the integral over the labels of `D` with the density of the labels is the integral over complex fields at the sites of `D` and over the links that start in `D` with Haar measure; the links that come from outside into `D` are multiplied by the
conjugate phase of the field at their end point.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

variable {n : ℕ} [NeZero n]

/-- the phase of a complex number (`1` for `0`). -/
def phC (w : ℂ) : Circle := toC (w / (‖w‖ : ℂ))

/-- the configuration with the labels `x` outside `D`, complex fields `ψ` on `D` and links `v` that start in `D`. -/
def confD (e ρ : ℝ) (x : NewLeanP5.A0Var n → ℝ) (D : Finset (Si n)) (ψ : ↥D → ℂ) (v : {b : Bo n // b.1 ∈ D} → Circle) : Yy n :=
  (fun y => if h : y ∈ D then ψ ⟨y, h⟩ else (conf e ρ x).1 y,
    fun b => if h : b.1 ∈ D then v ⟨b, h⟩ else if h' : b.1 + ev n b.2 ∈ D then (conf e ρ x).2 b * (phC (ψ ⟨_, h'⟩))⁻¹ else (conf e ρ x).2 b)

/-- **The partial return.** For non-negative gauge invariant functions and all fixed labels outside `D`. -/
def PartUnit : Prop := ∀ (n : ℕ) [NeZero n] (e ρ : ℝ), 0 < e → 0 < ρ → ∀ (D : Finset (Si n)) (G : Yy n → ℝ≥0∞), Measurable G → GInv G → ∀ x : NewLeanP5.A0Var n → ℝ,
  let X : ({u : NewLeanP5.A0Var n // NewLeanP5.own u ∈ D} → ℝ) → NewLeanP5.A0Var n → ℝ := fun z u => if h : NewLeanP5.own u ∈ D then z ⟨u, h⟩ else x u
  ∫⁻ z in {z | (∀ y, y ∈ D → -ρ < X z (Sum.inl y)) ∧ ∀ b : Bo n, b.1 ∈ D → -(Real.pi / e) < X z (Sum.inr b) ∧ X z (Sum.inr b) ≤ Real.pi / e},
      ENNReal.ofReal (∏ y ∈ D, (J0 e ρ * (1 + X z (Sum.inl y) / ρ))) * G (conf e ρ (X z)) =
    ∫⁻ ψ : (↥D → ℂ), ∫⁻ v : ({b : Bo n // b.1 ∈ D} → Circle), G (confD e ρ x D ψ v) ∂(Measure.pi fun _ => haarC)

end

end PaperLean
