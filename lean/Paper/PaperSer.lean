import PaperTay

/-!
# One step without regions: from Taylor coefficients to the data of the step integral

`SeriesStep` : pure calculus. An exponent that is a sum over cubes of power series in the labels, with coefficients that are functions of the parameters and decay in the network from the cube to the labels, and whose parts of order 1 vanish in the sum and of order 2 are close to a real form `H`, gives data `SDat` with the conditions `SDat.OK`.
`StepOne` : the densities of one step are local functions with an absolute bound (this replaces the statement `StepHF` of `PaperLoci`: the size of the domain is chosen after the rate).
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- the exponent of order `α` of one label, of two labels. -/
def ex1 {L : Type} (u : L) : L → ℕ := Pi.single u 1
def ex2 {L : Type} (u u' : L) : L → ℕ := Pi.single u 1 + Pi.single u' 1

/-- coefficients of power series in the labels, one series for every cube, with the size `B`, the radius `1/r`, the rate `gL`. -/
structure CoefB {Q L : Type} [Fintype Q] [Fintype L] (s : Sys Q) (d : Q → Q → ℕ) (cb : L → Q) (c : Q → (L → ℕ) → s.Om → ℂ) (B C₁ r gL : ℝ) : Prop where
  bd : ∀ q α, s.NB q (c q α) (B * C₁ ^ (univ.filter fun u => α u ≠ 0).card * r ^ (∑ u, α u) * Real.exp (-gL * (netp d (fun u => {cb u}) q (univ.filter fun u => α u ≠ 0) : ℝ)))

/-- **From coefficients to the data of the step integral.** `e` : the coupling; the coefficients `cE` of the energy have the size `C₁/e²`, the radius `1/(C₁ e)`, a high rate `gE`; those of the interactions `cW` have the size `B`, the radius `1/(C₁ e)`, the rate `4γ`. The windows `win` do not depend on parameters. Then there are data `x` with
    the conditions of `StepIntegralW` with `ε = C (ε₂ + (P³ + B P) e)`, and the integrand is the product of the windows and the exponential of minus the sum of all terms of order `≥ 1`. -/
def SeriesStep : Prop := SteinerRed → ∀ (cH CH ν₀ C₁ γ κ₁ : ℝ) (n₀ : ℕ), 0 < cH → 1 ≤ CH → 0 < ν₀ → 1 ≤ C₁ → 0 < γ → 0 < κ₁ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) → ∀ s : Sys Q, s.Lip d 1 γ →
    ∀ (H : Matrix L L ℝ) (cE cW : Q → (L → ℕ) → s.Om → ℂ) (gE e B ε₂ P₀ P : ℝ) (win : Q → (L → ℝ) → ℝ), 16 * γ ≤ gE → 0 < e → 0 ≤ B → 0 ≤ ε₂ → 1 ≤ P₀ → P₀ ≤ P → C * P * e ≤ 1 →
      H.IsSymm → (∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)) → (∀ y : L → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ CH * (y ⬝ᵥ y)) → (∀ u u', |H u u'| ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) →
      CoefB s d cb cE (C₁ / e ^ 2) C₁ (C₁ * e) gE → CoefB s d cb cW B C₁ (C₁ * e) (4 * γ) → (∀ u ω, ∑ q, cE q (ex1 u) ω = 0) →
      (∀ u u', s.NB (cb u) (fun ω => (if u = u' then 2 else 1) * ∑ q, cE q (ex2 u u') ω - (H u u' : ℂ)) (ε₂ * Real.exp (-(8 * γ) * (d (cb u) (cb u') : ℝ)))) →
      (∀ q, ReadsL (labs cb {q}) (win q) ∧ Measurable (win q)) → (∀ q y, 0 ≤ win q y ∧ win q y ≤ 1) → (∀ q y, (∀ u ∈ labs cb {q}, |y u| ≤ P₀) → win q y = 1) → (∀ q y, (∃ u ∈ labs cb {q}, P < |y u|) → win q y = 0) →
        ∃ x : SDat s L, x.OK d cb cH CH ν₀ γ κ₁ P₀ P (C * (ε₂ + (P ^ 3 + B * P) * e)) ∧
          ∀ (y : L → ℝ) ω, x.wgt 0 y ω = ((∏ q, win q y : ℝ) : ℂ) * Complex.exp (-∑ q, ∑' α : L → ℕ, if α = 0 then 0 else (cE q α ω + cW q α ω) * ((∏ u, y u ^ α u : ℝ) : ℂ))

variable {M N : ℕ} [NeZero M]

/-- **One step without regions.** For interactions `W` of the height `h+1` in the class with the bound `B` and `(P₀³ + B P₀) e ≤ ε₁`, `e` the coupling of the height `h+1`, the densities of the step are in the class of the height `h` with a bound `Cs` that does not depend on `B`.
    Order of the constants: the rate `g`, then the size `cs` of the domain, then `ε₁, Pm, Cs`. The second part: if `W` depends continuously on a real parameter, so do the densities. -/
def StepOne [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k →
  ∃ g₁ : ℝ, 0 < g₁ ∧ 64 * g₁ ≤ gM ∧ ∀ g : ℝ, 0 < g → g ≤ g₁ → ∃ cs : ℝ, 0 < cs ∧ cs ≤ k.c₂ ∧ ∀ cD : ℝ, 0 < cD → cD ≤ cs → ∃ ε₁ Pm Cs : ℝ, 0 < ε₁ ∧ 1 ≤ Pm ∧ 1 ≤ Cs ∧
    ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ : ℝ), p.StepOK δ Mc k cD h P₀ → Pm ≤ P₀ →
      (∀ (W : Si (side M (h + 1)) → FF M N → ℂ) (B : ℝ), 0 ≤ B → (P₀ ^ 3 + B * P₀) * p.ek h ≤ ε₁ → Loc p g cD (h + 1) W B → Loc p g cD h (p.SS h W) Cs) ∧
      ∀ (S : Set ℝ) (W : ℝ → Si (side M (h + 1)) → FF M N → ℂ) (B : ℝ), 0 ≤ B → (P₀ ^ 3 + B * P₀) * p.ek h ≤ ε₁ → (∀ r ∈ S, Loc p g cD (h + 1) (W r) B) →
        (∀ (F : FF M N) q, p.CritF (h + 1) F → FBd N (h + 1) (SysPt _) (fun _ => F) cD → ContinuousOn (fun r => W r q F) S) →
          ∀ (F : FF M N) q, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → ContinuousOn (fun r => p.SS h (W r) q F) S

end

end PaperLean
