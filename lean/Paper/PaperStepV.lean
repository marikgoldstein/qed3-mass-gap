import PaperSwi
import PaperEni

/-!
# The step integral with vertices given by norms at every field

Near removed regions the vertices are known by bounds of their norms for every fixed field `y` only; a decomposition into parts with bounds that do not depend on `y` does not follow (it would cost a factor that grows with the number of parameters). `StepIntegralV` : the step integral for such vertices. It follows from `StepIntegralY`, where the vertices have parts whose bounds may
depend on `y`, with `PartsMeas` (measurable parts exist for systems with finitely many values) and `NBFin` (a function whose restrictions to finite sets of parameter values have the norm `B` has the norm `B`). `StepSwitchV` : `StepSwitch` for such vertices.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- data as in `SDat`; the bounds `v` of the parts of the vertices may depend on the field. -/
structure SDatY (s : Sys Q) (L : Type) where
  H : Matrix L L ℝ
  H1 : Finset s.I → L → L → s.Om → ℂ
  h1 : Finset s.I → L → L → ℝ
  V : Finset Q → Finset s.I → (L → ℝ) → s.Om → ℂ
  v : Finset Q → Finset s.I → (L → ℝ) → ℝ
  vb : Finset Q → ℝ
  len : Finset Q → ℕ
  X : Q → Finset s.I → (L → ℝ) → s.Om → ℂ
  xb : Q → Finset s.I → ℝ

/-- data as in `SDat`; the vertices are functions without a decomposition into parts. -/
structure SDatV (s : Sys Q) (L : Type) where
  H : Matrix L L ℝ
  H1 : Finset s.I → L → L → s.Om → ℂ
  h1 : Finset s.I → L → L → ℝ
  V : Finset Q → (L → ℝ) → s.Om → ℂ
  vb : Finset Q → ℝ
  len : Finset Q → ℕ
  X : Q → Finset s.I → (L → ℝ) → s.Om → ℂ
  xb : Q → Finset s.I → ℝ

variable {s : Sys Q}

/-- the integrands. -/
def SDatY.wgt (x : SDatY s L) (y : L → ℝ) (ω : s.Om) : ℂ :=
  (∏ q, ∑ T, x.X q T y ω) * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω) * ((y u * y u' : ℝ) : ℂ) + ∑ A, ∑ T, x.V A T y ω))
def SDatV.wgt (x : SDatV s L) (y : L → ℝ) (ω : s.Om) : ℂ :=
  (∏ q, ∑ T, x.X q T y ω) * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω) * ((y u * y u' : ℝ) : ℂ) + ∑ A, x.V A y ω))

/-- the conditions that do not concern the vertices: the form, its perturbation, the windows. -/
structure SOK (s : Sys Q) (H : Matrix L L ℝ) (H1 : Finset s.I → L → L → s.Om → ℂ) (h1 : Finset s.I → L → L → ℝ) (X : Q → Finset s.I → (L → ℝ) → s.Om → ℂ) (xb : Q → Finset s.I → ℝ)
    (d : Q → Q → ℕ) (cb : L → Q) (cH CH ν₀ γ P₀ P ε : ℝ) : Prop where
  symm : H.IsSymm
  floor : ∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)
  ceil : ∀ y : L → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ CH * (y ⬝ᵥ y)
  decay : ∀ u u', |H u u'| ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))
  H1_reads : ∀ T u u', s.Reads T (H1 T u u')
  H1_le : ∀ T u u' ω, ‖H1 T u u' ω‖ ≤ h1 T u u'
  h1_sum : ∀ u u', ∑ T, s.wt (cb u) T * h1 T u u' ≤ ε * Real.exp (-(6 * γ) * (d (cb u) (cb u') : ℝ))
  X_reads : ∀ q T y, s.Reads T (X q T y)
  X_local : ∀ q T ω, ReadsL (labs cb {q}) fun y => X q T y ω
  X_meas : ∀ q T ω, Measurable fun y => X q T y ω
  X_one : ∀ q T y ω, (∀ u ∈ labs cb {q}, |y u| ≤ P₀) → X q T y ω = if T = ∅ then 1 else 0
  X_zero : ∀ q T y ω, (∃ u ∈ labs cb {q}, P < |y u|) → X q T y ω = 0
  xb_nonneg : ∀ q T, 0 ≤ xb q T
  X_le : ∀ q T y ω, ‖X q T y ω‖ ≤ xb q T
  X_weight : ∀ q, ∑ T, s.wt q T * xb q T ≤ Real.exp P₀

/-- the networks of the vertices and the sum of their sizes. -/
structure GOK (vb : Finset Q → ℝ) (len : Finset Q → ℕ) (d : Q → Q → ℕ) (γ κ₁ P ε : ℝ) : Prop where
  vb_nonneg : ∀ A, 0 ≤ vb A
  graph : ∀ A, A.Nonempty → ∃ G : Finset (Q × Q), (∀ q ∈ A, ∀ q' ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q q') ∧
    ∑ e ∈ G, d e.1 e.2 ≤ len A ∧ G.card ≤ A.card
  V_sum : ∀ q, ∑ A ∈ univ.filter (fun A : Finset Q => q ∈ A), P * vb A * Real.exp (κ₁ * (A.card : ℝ) + 2 * γ * (len A : ℝ)) ≤ ε

/-- the conditions of `SDat.OK` with bounds of the parts that depend on the field. -/
structure SDatY.OK (x : SDatY s L) (d : Q → Q → ℕ) (cb : L → Q) (cH CH ν₀ γ κ₁ P₀ P ε : ℝ) : Prop where
  base : SOK s x.H x.H1 x.h1 x.X x.xb d cb cH CH ν₀ γ P₀ P ε
  net : GOK x.vb x.len d γ κ₁ P ε
  V_empty : ∀ T y ω, x.V ∅ T y ω = 0
  V_reads : ∀ A T y, s.Reads T (x.V A T y)
  V_local : ∀ A T ω, ReadsL (labs cb A) fun y => x.V A T y ω
  V_meas : ∀ A T ω, Measurable fun y => x.V A T y ω
  v_nonneg : ∀ A T y, 0 ≤ x.v A T y
  v_local : ∀ A T, ReadsL (labs cb A) (x.v A T)
  v_meas : ∀ A T, Measurable (x.v A T)
  V_le : ∀ A T y ω, (∀ u ∈ labs cb A, |y u| ≤ P) → ‖x.V A T y ω‖ ≤ x.v A T y
  /-- the bounds of the parts, weighted at one cube of `A`: linear in the field -/
  V_weight : ∀ A, A.Nonempty → ∃ q ∈ A, ∀ y : L → ℝ, (∀ u ∈ labs cb A, |y u| ≤ P) → ∑ T, s.wt q T * x.v A T y ≤ x.vb A * ∑ u ∈ labs cb A, |y u|

/-- the conditions with vertices given by norms at every field. -/
structure SDatV.OK (x : SDatV s L) (d : Q → Q → ℕ) (cb : L → Q) (cH CH ν₀ γ κ₁ P₀ P ε : ℝ) : Prop where
  base : SOK s x.H x.H1 x.h1 x.X x.xb d cb cH CH ν₀ γ P₀ P ε
  net : GOK x.vb x.len d γ κ₁ P ε
  V_empty : ∀ y ω, x.V ∅ y ω = 0
  V_local : ∀ A ω, ReadsL (labs cb A) fun y => x.V A y ω
  V_meas : ∀ A ω, Measurable fun y => x.V A y ω
  V_NB : ∀ A, A.Nonempty → ∃ q ∈ A, ∀ y : L → ℝ, (∀ u ∈ labs cb A, |y u| ≤ P) → s.NB q (x.V A y) (x.vb A * ∑ u ∈ labs cb A, |y u|)

/-- what is claimed for an integrand `w y ω`: with every additional mass `t` it is integrable and the integral does not vanish; the integral is `(2π)^(n/2) exp(-∑ densities)`; the densities are bounded in the norms of their cubes. -/
def StepOut (s : Sys Q) (cb : L → Q) (w : (L → ℝ) → s.Om → ℂ) (C₀ : ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ ω, Integrable (fun y : L → ℝ => w y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ))) ∧ ∫ y : L → ℝ, w y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ)) ≠ 0) ∧
  (∀ ω, ∫ y : L → ℝ, w y ω = (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-∑ q, densF cb (fun y => w y ω) q)) ∧
  ∀ q, s.NB q (fun ω => densF cb (fun y => w y ω) q) C₀

/-- **The integral of one step**, parts of the vertices with bounds that depend on the field. The constants are those of `StepIntegralW`. -/
def StepIntegralY : Prop := ∀ (cH CH ν₀ : ℝ) (n₀ : ℕ), 0 < cH → cH ≤ 1 → 1 ≤ CH → 0 < ν₀ → ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ (A₀ γ : ℝ), 1 ≤ A₀ → 0 < γ → 8 * γ ≤ ν₁ →
  ∃ κ₁ ε₀ Pm C₀ : ℝ, 0 < κ₁ ∧ 0 < ε₀ ∧ 0 < Pm ∧ 0 < C₀ ∧
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) →
      ∀ s : Sys Q, s.Lip d A₀ γ → ∀ (x : SDatY s L) (P₀ P ε : ℝ), Pm ≤ P₀ → P₀ ≤ P → 0 ≤ ε → ε ≤ ε₀ → x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε → StepOut s cb x.wgt C₀

/-- **The integral of one step**, vertices given by norms. -/
def StepIntegralV : Prop := ∀ (cH CH ν₀ : ℝ) (n₀ : ℕ), 0 < cH → cH ≤ 1 → 1 ≤ CH → 0 < ν₀ → ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ (A₀ γ : ℝ), 1 ≤ A₀ → 0 < γ → 8 * γ ≤ ν₁ →
  ∃ κ₁ ε₀ Pm C₀ : ℝ, 0 < κ₁ ∧ 0 < ε₀ ∧ 0 < Pm ∧ 0 < C₀ ∧
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) →
      ∀ s : Sys Q, s.Lip d A₀ γ → ∀ (x : SDatV s L) (P₀ P ε : ℝ), Pm ≤ P₀ → P₀ ≤ P → 0 ≤ ε → ε ≤ ε₀ → x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε → StepOut s cb x.wgt C₀

/-- **Measurable parts.** If the parameters have finitely many values and `F y` has the norm `b y` for every `y`, there are parts that are measurable in `y`, with measurable bounds, at the cost of a factor 2. -/
def PartsMeas : Prop := ∀ {Q α : Type} [MeasurableSpace α] (s : Sys Q) [Finite s.Om] (q : Q) (F : α → s.Om → ℂ) (b : α → ℝ), (∀ ω, Measurable fun y => F y ω) → Measurable b → (∀ y, s.NB q (F y) (b y)) →
  ∃ (f : Finset s.I → α → s.Om → ℂ) (v : Finset s.I → α → ℝ), (∀ T y, s.Reads T (f T y)) ∧ (∀ T ω, Measurable fun y => f T y ω) ∧ (∀ T, Measurable (v T)) ∧ (∀ T y, 0 ≤ v T y) ∧ (∀ T y ω, ‖f T y ω‖ ≤ v T y) ∧
    (∀ y ω, F y ω = ∑ T, f T y ω) ∧ ∀ y, ∑ T, s.wt q T * v T y ≤ 2 * b y

/-- **Norms from finite sets of values.** -/
def NBFin : Prop := ∀ {Q : Type} (s : Sys Q) (q : Q) (F : s.Om → ℂ) (B : ℝ), (∀ S : Finset s.Om, ∃ G : s.Om → ℂ, s.NB q G B ∧ ∀ ω ∈ S, G ω = F ω) → s.NB q F B

/-! ## switches -/

/-- data of a step for every state of the switches, as `SDatK`, with vertices given by norms. The form `x.H` is not used (it is put to `1`). -/
structure SDatKV (s : Sys Q) {J : Type} [Fintype J] (w : Wts Q J) (L : Type) where
  HK : (J → Bool) → Matrix L L ℝ
  x : SDatV (s.prod w.swi) L

variable {J : Type} [Fintype J] {w : Wts Q J}

def SDatKV.wgt (D : SDatKV s w L) (y : L → ℝ) (ω : (s.prod w.swi).Om) : ℂ :=
  (∏ q, ∑ T, D.x.X q T y ω) * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (((D.HK (swiV w ω) u u' : ℝ) : ℂ) + ∑ T, D.x.H1 T u u' ω) * ((y u * y u' : ℝ) : ℂ) + ∑ A, D.x.V A y ω))

structure SDatKV.OK (D : SDatKV s w L) (w₂ : Wts Q J) (d : Q → Q → ℕ) (cb : L → Q) (cH CH ν₀ γ κ₁ P₀ P ε : ℝ) : Prop where
  symm : ∀ K, (D.HK K).IsSymm
  floor : ∀ K, ∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (D.HK K *ᵥ y)
  ceil : ∀ K, ∀ y : L → ℝ, y ⬝ᵥ (D.HK K *ᵥ y) ≤ CH * (y ⬝ᵥ y)
  w₂_le : ∀ q S, 2 ^ S.card * w.wt q S ≤ w₂.wt q S
  decay : ∀ u u', w₂.swi.NB (cb u) (fun K => ((D.HK (fun j => K j) u u' : ℝ) : ℂ)) (CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ)))
  one : D.x.H = 1
  rest : D.x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε

/-- **One step with switches**, vertices given by norms: as `StepSwitch`. -/
def StepSwitchV : Prop := ∀ (cH CH ν₀ : ℝ) (n₀ : ℕ), 0 < cH → cH ≤ 1 → 1 ≤ CH → 0 < ν₀ → ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ γ : ℝ, 0 < γ → 8 * γ ≤ ν₁ →
  ∃ (κ₁ ε₀ Pm C₀ : ℝ) (n : ℕ), 0 < κ₁ ∧ 0 < ε₀ ∧ 0 < Pm ∧ 0 < C₀ ∧ 1 ≤ n ∧
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) →
      ∀ (s : Sys Q) (J : Type) [Fintype J] (w w' w₂ : Wts Q J) (C' : ℝ), (s.prod w.swi).Lip d 1 γ → 1 ≤ C' → (∀ q, ∑ S : Finset J, (2 * (n : ℝ)) ^ S.card * w'.wt q S / w.wt q S ≤ C') →
        ∀ (D : SDatKV s w L) (P₀ P ε : ℝ), Pm ≤ P₀ → P₀ ≤ P → 0 ≤ ε → ε ≤ ε₀ → D.OK w₂ d cb cH CH ν₀ γ κ₁ P₀ P ε →
          (∀ t : ℝ, 0 ≤ t → ∀ ω, Integrable (fun y : L → ℝ => D.wgt y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ))) ∧ ∫ y : L → ℝ, D.wgt y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ)) ≠ 0) ∧
          (∀ ω, ∫ y : L → ℝ, D.wgt y ω = (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-∑ q, densF cb (fun y => D.wgt y ω) q)) ∧
          ∀ q, (s.prod w'.swi).NB q (fun ω => densF cb (fun y => D.wgt y (pairO (fstO ω) (sndO ω))) q) (C₀ * C')

end

end PaperLean
