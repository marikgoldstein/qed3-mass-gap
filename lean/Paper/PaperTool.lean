import PaperTrunc
import PaperPoly

/-!
# Three general tools for Section 6

`CombesThomas` : the inverse of a form with a floor and exponentially decaying entries decays (Lemma 1 of the one step theorem). `NBLimit` : the norms of the algebra of parameters are closed
under pointwise limits, and under integrals over an interval of a family that is continuous at every value of the parameters. `Shoot` : the choice of the counterterm (6.11), 6.4:
one number `x = μ₀` can be chosen such that all `μ_k` stay bounded and `μ_N = 0`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- **Combes-Thomas.** For every floor `c`, ceiling `C`, rate `ν₀` and number `n₀` of labels per cube there are a rate `ν₁` and a constant `K₁` such that the inverse of `B + t`, `t ≥ 0`, has entries at most
    `K₁/(c+t) exp(-ν₁ d)`. The second part: a perturbation with parameters, small in the norms of the algebra, keeps this. -/
def CombesThomas : Prop := ∀ (c C ν₀ : ℝ) (n₀ : ℕ), 0 < c → c ≤ C → 0 < ν₀ → ∃ ν₁ K₁ : ℝ, 0 < ν₁ ∧ ν₁ ≤ ν₀ ∧ 0 < K₁ ∧
  ∀ A : ℝ, 1 ≤ A → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) →
    ∀ B : Matrix L L ℝ, B.IsSymm → (∀ y : L → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) → (∀ y : L → ℝ, y ⬝ᵥ (B *ᵥ y) ≤ C * (y ⬝ᵥ y)) →
      (∀ u u', |B u u'| ≤ C * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) →
      IsUnit B.det ∧ (∀ t : ℝ, 0 ≤ t → ∀ u u', |(B + t • (1 : Matrix L L ℝ))⁻¹ u u'| ≤ K₁ / (c + t) * Real.exp (-ν₁ * (d (cb u) (cb u') : ℝ))) ∧
      ∀ (s : Sys Q) (γ : ℝ), 0 ≤ γ → 8 * γ ≤ ν₁ → s.Lip d A γ →
        ∀ (D : L → L → s.Om → ℂ), (∀ u u', s.NB (cb u) (D u u') (κ * c * Real.exp (-ν₁ * (d (cb u) (cb u') : ℝ)))) →
          ∀ t : ℝ, 0 ≤ t → ∃ G : L → L → s.Om → ℂ,
            (∀ ω, (Matrix.of fun u u' => ((B u u' + if u = u' then t else 0 : ℝ) : ℂ) + D u u' ω) * (Matrix.of fun u u' => G u u' ω) = 1) ∧
            ∀ u u', s.NB (cb u) (G u u') (2 * K₁ / (c + t) * Real.exp (-(ν₁ / 2) * (d (cb u) (cb u') : ℝ)))

/-- **Limits and integrals.** -/
def NBLimit : Prop := ∀ {Q : Type} (s : Sys Q) (q : Q),
  (∀ (F : ℕ → s.Om → ℂ) (G : s.Om → ℂ) (B : ℝ), (∀ n, s.NB q (F n) B) → (∀ ω, Filter.Tendsto (fun n => F n ω) Filter.atTop (nhds (G ω))) → s.NB q G B) ∧
  (∀ (F : ℝ → s.Om → ℂ) (b : ℝ → ℝ) (x y : ℝ), x ≤ y → (∀ ω, ContinuousOn (fun t => F t ω) (Set.Icc x y)) → ContinuousOn b (Set.Icc x y) → (∀ t ∈ Set.Icc x y, s.NB q (F t) (b t)) →
    s.NB q (fun ω => ∫ t in x..y, F t ω) (∫ t in x..y, b t)) ∧
  ∀ (F : ℝ → s.Om → ℂ) (b : ℝ → ℝ), (∀ ω, ContinuousOn (fun t => F t ω) (Set.Ici 0)) → ContinuousOn b (Set.Ici 0) → IntegrableOn b (Set.Ioi 0) →
    (∀ t, 0 ≤ t → s.NB q (F t) (b t)) → s.NB q (fun ω => ∫ t in Set.Ioi (0 : ℝ), F t ω) (∫ t in Set.Ioi (0 : ℝ), b t)

/-- **Shooting.** `m (k+1) x = a k * m k x + w k x` with `a k ≥ 4`; as long as `|m j x| ≤ M` for `j ≤ k` the number `w k x` is at most `C ≤ M` and depends continuously on `x`. Then there is an `x` with
    `|m k x| ≤ M` for all `k ≤ N` and `m N x = 0`. -/
def Shoot : Prop := ∀ (N : ℕ) (C M : ℝ) (a : ℕ → ℝ) (m w : ℕ → ℝ → ℝ), 0 ≤ C → C ≤ M → 0 < M → (∀ k, 4 ≤ a k) → (∀ x, m 0 x = x) → (∀ k x, m (k + 1) x = a k * m k x + w k x) →
  (∀ k, k < N → (∀ x, (∀ j ≤ k, |m j x| ≤ M) → |w k x| ≤ C) ∧ ContinuousOn (w k) {x | ∀ j ≤ k, |m j x| ≤ M}) →
    ∃ x, (∀ k ≤ N, |m k x| ≤ M) ∧ m N x = 0

end

end PaperLean
