import PaperLoci

/-!
# The energy of one step around a critical configuration

`EnStep`, `EngCube` : the local energy in closed form; `FirstOrd` : no term of first order in the labels; `VacForm` : the quadratic form at the zero configuration, a real form with floor, ceiling and decay that does not depend on the number of levels;
`CurvFloor` : the two estimates for its gauge part; `Osgood` : holomorphy in several variables.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M N : ℕ} [NeZero M]

/-- the local energy with the composed kernel, for any configuration and any data. -/
def enC [LamR] (h : ℕ) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (q : Si (side M h)) : ℂ :=
  ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = q), enD x₀ F x +
    (pin (N - h) / 2 * 5 ^ (N - h) : ℝ) * ((ζ q - mea N h F.α F.ψ q) * (ζ' q - mea N h (-F.α) F.ψ' q))

/-- **the step identity**, for all configurations and data, critical or not: with the data `zdn` at the height `h+1` the energy at a cube is the energy at the 125 cubes under it plus the exponent of one kernel. -/
def EnStep [LamR] : Prop := ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (q : Si (side M h)),
  enC h x₀ F ζ ζ' q = kerE N h F.α (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') ζ ζ' q +
    ∑ t : Offs, enC (h + 1) x₀ F (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') (pt (n := side M h) q t)

/-- for critical configurations the local energy of `PaperEngy` is the closed form. -/
def EngCube [LamR] : Prop := ∀ (δ Mc : ℝ) (M N h : ℕ) [NeZero M], h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (a : Bf M h), Crit K h x₀ F ζ ζ' a → ∀ q, mE h x₀ F q = enC h x₀ F ζ ζ' q

/-- **The total energy** of the height `h`: the exponents of the kernels of all steps add up to the exponent of the composed kernel, `(a_κ/2) 5^κ ∑ |ζ - mean|²`. -/
def EngTot [LamR] : Prop := ∀ (δ Mc : ℝ) (M N h : ℕ) [NeZero M], h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (a : Bf M h), Crit K h x₀ F ζ ζ' a →
  ∑ q, mE h x₀ F q = ∑ x, enD x₀ F x + (pin (N - h) / 2 * 5 ^ (N - h) : ℝ) * ∑ y, (ζ y - mea N h F.α F.ψ y) * (ζ' y - mea N h (-F.α) F.ψ' y)

/-- **The first order vanishes**: around a configuration that is critical at the height `h` the exponent of the step from the height `h+1` to `h`, without interactions, has no term of first order in the labels. -/
def FirstOrd [LamR] : Prop := ∀ (δ Mc g : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < g → g ≤ 1 → MinF1 δ Mc g k → MinF3 δ Mc g k → MinHol δ Mc k → ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ : ℝ), p.StepOK δ Mc k k.c₂ h P₀ →
  ∀ F : FF M N, p.CritF h F → FBd N h (SysPt _) (fun _ => F) (k.c₀ / 5) → ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) F fun u => r * y u) 0 0

/-- **The vacuum form.** For small `x₀ 5^(N-h)` there is a real symmetric matrix `H` on the labels of the step from the height `h+1` to the height `h` with `cH ≤ H ≤ CH`, `|H u u'| ≤ CH exp(-ν₀ d)`, such that the exponent of the step around the zero configuration, without interactions,
    is `H/2` to second order, for complex values of the labels. The constants depend on `δ, Mc, g, k` only. -/
def VacForm [LamR] : Prop := ∀ (δ Mc g : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < g → g ≤ 1 → MinF1 δ Mc g k → MinF3 δ Mc g k → MinHol δ Mc k →
  ∃ cH CH ν₀ cs : ℝ, 0 < cH ∧ cH ≤ 1 ∧ 1 ≤ CH ∧ 0 < ν₀ ∧ 0 < cs ∧ cs ≤ k.c₂ ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ : ℝ), p.StepOK δ Mc k cs h P₀ →
    ∃ H : Matrix (Lb (side M h)) (Lb (side M h)) ℝ, H.IsSymm ∧ (∀ y : Lb (side M h) → ℝ, cH * (∑ u, y u * y u) ≤ ∑ u, y u * ∑ u', H u u' * y u') ∧
      (∀ y : Lb (side M h) → ℝ, ∑ u, y u * ∑ u', H u u' * y u' ≤ CH * ∑ u, y u * y u) ∧
      (∀ u u', |H u u'| ≤ CH * Real.exp (-ν₀ * (NewLeanP5.dT (cbL u) (cbL u') : ℝ))) ∧
      ∀ y : Lb (side M h) → ℂ, Filter.Tendsto (fun r : ℂ => (p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (fun u => r * y u) - p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ 0) / r ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds (1 / 2 * ∑ u, y u * ∑ u', (H u u' : ℂ) * y u'))

/-- **Holomorphy in several variables** (Osgood's lemma). -/
def Osgood : Prop := ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ), IsOpen U → (∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, ∀ w ∈ Metric.ball z r, ‖f w‖ ≤ B) →
  (∀ z ∈ U, ∀ i, DifferentiableAt ℂ (fun t : ℂ => f (Function.update z i t)) (z i)) → DifferentiableOn ℂ f U

/-- the two elementary estimates for the gauge part: the curvature energy of the finest level under the minimiser is at least the curvature energy of the data (Schwarz), and on the fluctuation space (zero on the block trees, average 0) the curvature energy of one level controls the
    field; explicit constants. -/
def CurvFloor : Prop :=
  (∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ A : Bf M N, (∀ b, (A b).im = 0) → ∑ q, ‖cur (Qb N h A) q‖ ^ 2 ≤ (1 / 5 : ℝ) ^ (N - h) * ∑ q, ‖cur A q‖ ^ 2) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (A : Bo (5 * n) → ℂ), qbar A = 0 → (∀ b ∈ treeB n, A b = 0) → c * ∑ b, ‖A b‖ ^ 2 ≤ ∑ q, ‖cur A q‖ ^ 2

end

end PaperLean
