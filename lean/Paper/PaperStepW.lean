import PaperOne

/-!
# The integral of one step as the exponential of a sum of densities, one for every cube (windows with parameters)

The fluctuation integral of a step: a real quadratic form with floor, ceiling and decay, a small perturbation of the form with parameters, small vertices with parameters, and one window for every cube, which may
depend on parameters too (at the edge of a removed region the centre of the window depends on the presence of the region). The densities are given by ONE formula (an integral over an additional mass `t` of the
expectation of the square of the field at the cube), so they are functions of the data that do not depend on a base point or on the system of parameters; the formula contains the logarithm of the determinant,
the vertices and the windows.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the data of the exponent: the real form `H`; the parts of its perturbation, reading the parameters in `T`, with bounds `h1`; the parts of the vertices, one for every finite set `A` of
    cubes and every `T`, with bounds `v`; a length for every `A`; the parts of the window of every cube, with bounds `xb`. -/
structure SDat (s : Sys Q) (L : Type) where
  H : Matrix L L ℝ
  H1 : Finset s.I → L → L → s.Om → ℂ
  h1 : Finset s.I → L → L → ℝ
  V : Finset Q → Finset s.I → (L → ℝ) → s.Om → ℂ
  v : Finset Q → Finset s.I → ℝ
  vb : Finset Q → ℝ
  len : Finset Q → ℕ
  X : Q → Finset s.I → (L → ℝ) → s.Om → ℂ
  xb : Q → Finset s.I → ℝ

variable {s : Sys Q}

/-- the exponent with the additional mass `t`. -/
def SDat.act (x : SDat s L) (t : ℝ) (y : L → ℝ) (ω : s.Om) : ℂ :=
  1 / 2 * ∑ u, ∑ u', (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω + if u = u' then (t : ℂ) else 0) * ((y u * y u' : ℝ) : ℂ) + ∑ A, ∑ T, x.V A T y ω

/-- the integrand and the integral. -/
def SDat.wgt (x : SDat s L) (t : ℝ) (y : L → ℝ) (ω : s.Om) : ℂ := (∏ q, ∑ T, x.X q T y ω) * Complex.exp (-x.act t y ω)
def SDat.Z (x : SDat s L) (t : ℝ) (ω : s.Om) : ℂ := ∫ y : L → ℝ, x.wgt t y ω

/-- the expectation of the square of the field at the cube `q`, with the mass `t`. -/
def SDat.sq (x : SDat s L) (cb : L → Q) (q : Q) (t : ℝ) (ω : s.Om) : ℂ :=
  (∫ y : L → ℝ, ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ) * x.wgt t y ω) / x.Z t ω

/-- **the density** at the cube `q`. -/
def SDat.dens (x : SDat s L) (cb : L → Q) (q : Q) (ω : s.Om) : ℂ :=
  1 / 2 * ∫ t in Set.Ioi (0 : ℝ), ((((labs cb {q}).card : ℝ) / (1 + t) : ℝ) : ℂ) - x.sq cb q t ω

/-- the conditions; `P₀` : the windows are 1 where all labels of the cube are at most `P₀`; `P` : they vanish where one label is beyond `P`; `ε` : the size of everything that is not the form `H`. -/
structure SDat.OK (x : SDat s L) (d : Q → Q → ℕ) (cb : L → Q) (cH CH ν₀ γ κ₁ P₀ P ε : ℝ) : Prop where
  symm : x.H.IsSymm
  floor : ∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (x.H *ᵥ y)
  ceil : ∀ y : L → ℝ, y ⬝ᵥ (x.H *ᵥ y) ≤ CH * (y ⬝ᵥ y)
  decay : ∀ u u', |x.H u u'| ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))
  H1_reads : ∀ T u u', s.Reads T (x.H1 T u u')
  H1_le : ∀ T u u' ω, ‖x.H1 T u u' ω‖ ≤ x.h1 T u u'
  h1_sum : ∀ u u', ∑ T, s.wt (cb u) T * x.h1 T u u' ≤ ε * Real.exp (-(6 * γ) * (d (cb u) (cb u') : ℝ))
  V_reads : ∀ A T y, s.Reads T (x.V A T y)
  V_local : ∀ A T ω, ReadsL (labs cb A) fun y => x.V A T y ω
  V_meas : ∀ A T ω, Measurable fun y => x.V A T y ω
  v_nonneg : ∀ A T, 0 ≤ x.v A T
  /-- a vertex vanishes at `0`; the bound is linear in the field, for fields in the windows -/
  V_le : ∀ A T y ω, (∀ u ∈ labs cb A, |y u| ≤ P) → ‖x.V A T y ω‖ ≤ x.v A T * ∑ u ∈ labs cb A, |y u|
  V_weight : ∀ A, A.Nonempty → ∃ q ∈ A, ∑ T, s.wt q T * x.v A T ≤ x.vb A
  graph : ∀ A, A.Nonempty → ∃ G : Finset (Q × Q), (∀ q ∈ A, ∀ q' ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q q') ∧
    ∑ e ∈ G, d e.1 e.2 ≤ x.len A ∧ G.card ≤ A.card
  V_sum : ∀ q, ∑ A ∈ univ.filter (fun A : Finset Q => q ∈ A), P * x.vb A * Real.exp (κ₁ * (A.card : ℝ) + 2 * γ * (x.len A : ℝ)) ≤ ε
  X_reads : ∀ q T y, s.Reads T (x.X q T y)
  X_local : ∀ q T ω, ReadsL (labs cb {q}) fun y => x.X q T y ω
  X_meas : ∀ q T ω, Measurable fun y => x.X q T y ω
  X_one : ∀ q T y ω, (∀ u ∈ labs cb {q}, |y u| ≤ P₀) → x.X q T y ω = if T = ∅ then 1 else 0
  X_zero : ∀ q T y ω, (∃ u ∈ labs cb {q}, P < |y u|) → x.X q T y ω = 0
  xb_nonneg : ∀ q T, 0 ≤ x.xb q T
  X_le : ∀ q T y ω, ‖x.X q T y ω‖ ≤ x.xb q T
  X_weight : ∀ q, ∑ T, s.wt q T * x.xb q T ≤ Real.exp P₀

/-- **The integral of one step.** For every class of forms, every number of labels per cube and every rate `γ` there are constants such that under the conditions the integral does not vanish, the
    densities are given by absolutely convergent integrals, the integral is `(2π)^(n/2) exp(-∑ densities)`, and every density is bounded by one constant in the norm of its cube. The rate `ν₁`
    of the inverse forms depends on the class only; `γ` has to be small against it. Along a curve of parameters on which the integrand is continuous, or holomorphic, at every point, the densities are continuous, or
    holomorphic. -/
def StepIntegralW : Prop := ∀ (cH CH ν₀ : ℝ) (n₀ : ℕ), 0 < cH → cH ≤ 1 → 1 ≤ CH → 0 < ν₀ → ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ (A₀ γ : ℝ), 1 ≤ A₀ → 0 < γ → 8 * γ ≤ ν₁ →
  ∃ κ₁ ε₀ Pm C₀ : ℝ, 0 < κ₁ ∧ 0 < ε₀ ∧ 0 < Pm ∧ 0 < C₀ ∧
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) →
      ∀ s : Sys Q, s.Lip d A₀ γ → ∀ (x : SDat s L) (P₀ P ε : ℝ), Pm ≤ P₀ → P₀ ≤ P → 0 ≤ ε → ε ≤ ε₀ → x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε →
        (∀ t : ℝ, 0 ≤ t → ∀ ω, Integrable (fun y => x.wgt t y ω) ∧ x.Z t ω ≠ 0) ∧
        (∀ q ω, IntegrableOn (fun t : ℝ => ((((labs cb {q}).card : ℝ) / (1 + t) : ℝ) : ℂ) - x.sq cb q t ω) (Set.Ioi 0)) ∧
        (∀ ω, x.Z 0 ω = (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-∑ q, x.dens cb q ω)) ∧
        (∀ q, s.NB q (x.dens cb q) C₀) ∧
        (∀ q (S : Set ℝ) (om : ℝ → s.Om), (∀ t : ℝ, 0 ≤ t → ∀ y, ContinuousOn (fun r => x.wgt t y (om r)) S) → ContinuousOn (fun r => x.dens cb q (om r)) S) ∧
        ∀ q (U : Set ℂ) (om : ℂ → s.Om), IsOpen U → (∀ t : ℝ, 0 ≤ t → ∀ y, DifferentiableOn ℂ (fun r => x.wgt t y (om r)) U) → DifferentiableOn ℂ (fun r => x.dens cb q (om r)) U

/-- **The densities are canonical.** Two sets of data whose integrands agree up to an orthogonal change of the labels that maps the labels of the cube `q` to those of the cube `q'` have the same densities at these cubes.
    (Used for the invariance under gauge transformations, charge conjugation and translations, and for the independence of the system of parameters.) -/
def DensCov : Prop := ∀ (Q L Q' L' : Type) [Fintype Q] [Fintype L] [Fintype Q'] [Fintype L'] (cb : L → Q) (cb' : L' → Q') (s : Sys Q) (s' : Sys Q') (x : SDat s L) (x' : SDat s' L') (ω : s.Om) (ω' : s'.Om)
    (R : (L → ℝ) ≃ₗ[ℝ] (L' → ℝ)) (q : Q) (q' : Q'), (∀ y, R y ⬝ᵥ R y = y ⬝ᵥ y) → (∀ y, ∑ u ∈ labs cb' {q'}, R y u ^ 2 = ∑ u ∈ labs cb {q}, y u ^ 2) → (labs cb' {q'}).card = (labs cb {q}).card →
    (∀ y, x'.wgt 0 (R y) ω' = x.wgt 0 y ω) → x'.dens cb' q' ω' = x.dens cb q ω

end

end PaperLean
