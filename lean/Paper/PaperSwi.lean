import PaperStepW
import PaperNety

/-!
# One step with switches, and two tools for the neighbourhood of removed regions

`StepSwitch` : the integral of one step when the data depend on finitely many switches (the presence of removed regions) by terms of order 1. The data are interpolated multi-affinely; on every small box of `[0,1]^J` the switches are ordinary parameters for `StepIntegralW`; `BoxSwitch` brings the bounds back to the corners.
`LocFloor` : a form with decaying entries that agrees near every cube with a form with a floor has a floor (partition of unity). `Shift1` : the critical point of a function that is a form plus small higher orders.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- data of a step for every state of the switches: a real form for every state; the rest (small part of the form, vertices, windows) as parts that read parameters of `s` and switches. The form `x.H` is not used (it is put to `1`). -/
structure SDatK (s : Sys Q) {J : Type} [Fintype J] (w : Wts Q J) (L : Type) where
  HK : (J → Bool) → Matrix L L ℝ
  x : SDat (s.prod w.swi) L

variable {s : Sys Q} {J : Type} [Fintype J] {w : Wts Q J}

/-- the integrand with the additional mass `t`. -/
def SDatK.wgt (D : SDatK s w L) (t : ℝ) (y : L → ℝ) (ω : (s.prod w.swi).Om) : ℂ :=
  (∏ q, ∑ T, D.x.X q T y ω) * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (((D.HK (swiV w ω) u u' : ℝ) : ℂ) + ∑ T, D.x.H1 T u u' ω + if u = u' then (t : ℂ) else 0) * ((y u * y u' : ℝ) : ℂ) + ∑ A, ∑ T, D.x.V A T y ω))
def SDatK.sq (D : SDatK s w L) (cb : L → Q) (q : Q) (t : ℝ) (ω : (s.prod w.swi).Om) : ℂ :=
  (∫ y : L → ℝ, ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ) * D.wgt t y ω) / ∫ y : L → ℝ, D.wgt t y ω
def SDatK.dens (D : SDatK s w L) (cb : L → Q) (q : Q) (ω : (s.prod w.swi).Om) : ℂ :=
  1 / 2 * ∫ t in Set.Ioi (0 : ℝ), ((((labs cb {q}).card : ℝ) / (1 + t) : ℝ) : ℂ) - D.sq cb q t ω

/-- the conditions: every form has floor and ceiling; the entries, as functions of the switches, have norms with the weights `w₂ ≥ 2^|S| w` that decay; the rest obeys `SDat.OK`. -/
structure SDatK.OK (D : SDatK s w L) (w₂ : Wts Q J) (d : Q → Q → ℕ) (cb : L → Q) (cH CH ν₀ γ κ₁ P₀ P ε : ℝ) : Prop where
  symm : ∀ K, (D.HK K).IsSymm
  floor : ∀ K, ∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (D.HK K *ᵥ y)
  ceil : ∀ K, ∀ y : L → ℝ, y ⬝ᵥ (D.HK K *ᵥ y) ≤ CH * (y ⬝ᵥ y)
  w₂_le : ∀ q S, 2 ^ S.card * w.wt q S ≤ w₂.wt q S
  decay : ∀ u u', w₂.swi.NB (cb u) (fun K => ((D.HK (fun j => K j) u u' : ℝ) : ℂ)) (CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ)))
  one : D.x.H = 1
  rest : D.x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε

/-- **One step with switches.** `n` : the number of the boxes in one direction, fixed by the class. The output has the weights `w'`, for which `∑_S (2n)^|S| w'(S)/w(S) ≤ C'` (the places of the switches are far from each other). -/
def StepSwitch : Prop := ∀ (cH CH ν₀ : ℝ) (n₀ : ℕ), 0 < cH → cH ≤ 1 → 1 ≤ CH → 0 < ν₀ → ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ γ : ℝ, 0 < γ → 8 * γ ≤ ν₁ →
  ∃ (κ₁ ε₀ Pm C₀ : ℝ) (n : ℕ), 0 < κ₁ ∧ 0 < ε₀ ∧ 0 < Pm ∧ 0 < C₀ ∧ 1 ≤ n ∧
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) →
      ∀ (s : Sys Q) (J : Type) [Fintype J] (w w' w₂ : Wts Q J) (C' : ℝ), (s.prod w.swi).Lip d 1 γ → (∀ q, ∑ S : Finset J, (2 * (n : ℝ)) ^ S.card * w'.wt q S / w.wt q S ≤ C') →
        ∀ (D : SDatK s w L) (P₀ P ε : ℝ), Pm ≤ P₀ → P₀ ≤ P → 0 ≤ ε → ε ≤ ε₀ → D.OK w₂ d cb cH CH ν₀ γ κ₁ P₀ P ε →
          (∀ t : ℝ, 0 ≤ t → ∀ ω, Integrable (fun y => D.wgt t y ω) ∧ ∫ y : L → ℝ, D.wgt t y ω ≠ 0) ∧
          (∀ ω, ∫ y : L → ℝ, D.wgt 0 y ω = (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-∑ q, D.dens cb q ω)) ∧
          ∀ q, (s.prod w'.swi).NB q (fun ω => D.dens cb q (pairO (fstO ω) (sndO ω))) (C₀ * C')

/-- **A floor from local floors.** Entries `≤ CH exp(-ν₀ d)`; near every cube, on the ball of radius `R`, the form agrees up to `ε` with a form that has the floor `cH`. Then the form has the floor `cH/2`, if `R` is large and `ε` small, depending on the class only. -/
def LocFloor : Prop := ∀ (cH CH ν₀ : ℝ) (n₀ : ℕ), 0 < cH → 0 < CH → 0 < ν₀ → ∃ (R : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) →
  ∀ H : Matrix L L ℝ, H.IsSymm → (∀ u u', |H u u'| ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) →
    (∀ q, ∃ Hq : Matrix L L ℝ, (∀ y : L → ℝ, (∀ u, R < d q (cb u) → y u = 0) → cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Hq *ᵥ y)) ∧ ∀ u u', d q (cb u) ≤ R → d q (cb u') ≤ R → |H u u' - Hq u u'| ≤ ε) →
      ∀ y : L → ℝ, cH / 2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)

/-- **The shift.** A vector field `G y = g + H y + n y` on the labels: `H` with floor, ceiling and decay; `g` small and concentrated near a set `Z` of cubes; `n` of higher order: `n 0 = 0`, small Lipschitz constant with decay on the ball `|y| ≤ P`. Then `G` has exactly one zero in the ball `|y| ≤ 2 K₁ A`, and it decays away from `Z`. -/
def Shift1 : Prop := ∀ (cH CH ν₀ : ℝ) (n₀ : ℕ), 0 < cH → cH ≤ CH → 0 < ν₀ → ∃ (K₁ g₁ lam : ℝ), 1 ≤ K₁ ∧ 0 < g₁ ∧ 0 < lam ∧ ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) →
  ∀ (H : Matrix L L ℝ) (g : L → ℝ) (m : (L → ℝ) → L → ℝ) (Z : Finset Q) (A P : ℝ), H.IsSymm → (∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)) → (∀ y : L → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ CH * (y ⬝ᵥ y)) →
    (∀ u u', |H u u'| ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) → Z.Nonempty → 0 ≤ A → 2 * K₁ * A ≤ P → (∀ u, ∃ z ∈ Z, |g u| ≤ A * Real.exp (-g₁ * (d (cb u) z : ℝ))) → m 0 = 0 →
      (∀ y y' : L → ℝ, (∀ u, |y u| ≤ P) → (∀ u, |y' u| ≤ P) → ∀ u, |m y u - m y' u| ≤ lam * ∑ u', Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ)) * |y u' - y' u'|) →
        ∃! y : L → ℝ, (∀ u, ∃ z ∈ Z, |y u| ≤ 2 * K₁ * A * Real.exp (-g₁ * (d (cb u) z : ℝ))) ∧ ∀ u, g u + ∑ u', H u u' * y u' + m y u = 0

end

end PaperLean
