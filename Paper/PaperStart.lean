import PaperAv

/-!
# The starting point: the lattice model as an integral over complex sites, links on the circle and closed integer fields

Paper, 4.1 (i): the model has a modulus `ρ_x ≥ 0`, an angle variable `B_b ∈ (-π/e, π/e]` and a closed integer field `m`. With independent
uniform phases at the sites the pair (modulus, phase) becomes a complex number, the angles become links on the circle, and the integer field takes up
the steps of `2π/e`. The expectations of functions of the curvature do not change.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators

namespace PaperLean

noncomputable section

variable {n : ℕ} [NeZero n]

/-- the closed integer fields on the plaquettes. -/
abbrev Cl (n : ℕ) [NeZero n] := {m : Pl n → ℤ // HiggsIF.IsClosedForm m}

/-- the curvature `F_p = (dB)_p + 2π m_p / e` of links on the circle, `B_b = arg(u_b)/e ∈ (-π/e, π/e]`. -/
def curvC (e : ℝ) (u : Bo n → Circle) (m : Pl n → ℤ) : Pl n → ℝ := HiggsIF.curv e (fun b => Complex.arg (u b) / e) m

/-- the finest action without the counterterm: kinetic energy, potential, curvature energy. -/
def act0 (lam ρ0 : ℝ) (Y : Yy n) (F : Pl n → ℝ) : ℝ :=
  1 / 2 * ∑ b, ‖covD (cl Y.2) Y.1 b‖ ^ 2 + lam * ∑ x, (‖Y.1 x‖ ^ 2 - ρ0 ^ 2) ^ 2 + 1 / 2 * ∑ p, F p ^ 2

/-- the weight of the model on the finest level. -/
def wgt0 (lam ρ0 dm : ℝ) (Y : Yy n) (F : Pl n → ℝ) : ℝ := Real.exp (-act0 lam ρ0 Y F - 1 / 2 * dm * ∑ x, ‖Y.1 x‖ ^ 2)

/-- the integral of a function of the curvature: over the sites and links, and the sum over the closed integer fields. -/
def int0 (e lam ρ0 dm : ℝ) (G : (Pl n → ℝ) → ℂ) : ℂ :=
  ∫ Y : Yy n, ∑' m : Cl n, (wgt0 lam ρ0 dm Y (curvC e Y.2 m.1) : ℂ) * G (curvC e Y.2 m.1) ∂(volY n)

/-- **The starting point.** For every bounded measurable function of the curvature the expectation of the formal model is a quotient of two integrals
    `int0`; the integrals converge absolutely, and the denominator is a positive number. -/
def Start : Prop := ∀ (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) (G : (Pl n → ℝ) → ℂ), c.κ = 1 → Measurable G → (∃ C : ℝ, ∀ F, ‖G F‖ ≤ C) →
  HiggsIF.torusExp (ZMod n) c (fun ω => G ω.1) = int0 c.γ c.lam c.ρ0 c.δm G / int0 c.γ c.lam c.ρ0 c.δm (fun _ : Pl n → ℝ => 1) ∧
  (∃ z : ℝ, 0 < z ∧ int0 c.γ c.lam c.ρ0 c.δm (fun _ : Pl n → ℝ => 1) = z) ∧
  ∫⁻ Y : Yy n, ∑' m : Cl n, ENNReal.ofReal (wgt0 c.lam c.ρ0 c.δm Y (curvC c.γ Y.2 m.1)) ∂(volY n) ≠ ⊤

/-- the weight, the curvature up to the integer field, and the sum over the closed integer fields are invariant under all gauge transformations of the
    circle: for every gauge function there is a bijection of the closed integer fields that keeps the curvature. -/
def StartGauge : Prop := ∀ (n : ℕ) [NeZero n] (e : ℝ), 0 < e → ∀ (lam : Si n → Circle) (u : Bo n → Circle),
  ∃ σ : Cl n ≃ Cl n, ∀ m : Cl n, curvC e (guC lam u) (σ m).1 = curvC e u m.1

end

end PaperLean
