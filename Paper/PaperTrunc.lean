import ShipMain

/-!
# Truncated Gaussian expectations of local functions, with the rate of the Gaussian

The analytic core of the fluctuation integral of one step. A real Gaussian on finitely many labels, covariance between two
positive constants and exponentially decaying; functions `φ i` that read disjoint sets `W i` of labels, far from each other. Their truncated expectation is bounded by the
product of their masses under a slightly inflated covariance, times a sum over trees in which every edge has half of the decay of the covariance. No smoothness of the functions is used.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- a finite set of cubes with a distance; balls grow like in three dimensions. -/
structure Cubes (Q : Type) [Fintype Q] (d : Q → Q → ℕ) : Prop where
  self : ∀ q, d q q = 0
  symm : ∀ q q', d q q' = d q' q
  tri : ∀ q q' q'', d q q'' ≤ d q q' + d q' q''
  ball : ∀ q r, (univ.filter fun q' => d q q' ≤ r).card ≤ (2 * r + 1) ^ 3

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the class of the covariances: symmetric, between `c₁` and `c₂`, exponentially decaying. -/
structure CovClass (d : Q → Q → ℕ) (cb : L → Q) (C : Matrix L L ℝ) (c₁ c₂ K ν : ℝ) : Prop where
  symm : C.IsSymm
  floor : ∀ y : L → ℝ, c₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (C *ᵥ y)
  ceil : ∀ y : L → ℝ, y ⬝ᵥ (C *ᵥ y) ≤ c₂ * (y ⬝ᵥ y)
  decay : ∀ u v, |C u v| ≤ K * Real.exp (-ν * (d (cb u) (cb v) : ℝ))

/-- the Gaussian expectation. -/
def gE (C : Matrix L L ℝ) (F : (L → ℝ) → ℂ) : ℂ := ∫ y : L → ℝ, (PRF1P.pdens C y : ℂ) * F y

/-- the integral of a function of the labels in `W` against the Gaussian of covariance `lam • C` on these labels (the other labels are put to 0). -/
def gMass (C : Matrix L L ℝ) (W : Finset L) (lam : ℝ) (f : (L → ℝ) → ℝ) : ℝ :=
  ∫ x : (W → ℝ), PRF1P.pdens (lam • C.submatrix (Subtype.val : W → L) (Subtype.val : W → L)) x * f (PRF1P.ext W x)

/-- the function reads the labels in `W` only. -/
def ReadsL {E : Type} (W : Finset L) (f : (L → ℝ) → E) : Prop := ∀ x x' : L → ℝ, (∀ u ∈ W, x u = x' u) → f x = f x'

/-- **The truncated expectation.** For every class of covariances, every number `n₀` of labels per cube and every `η > 0` there are a distance `D` and a constant `K₁` such
    that for functions of disjoint sets of labels at mutual distance `> D` the truncated expectation is at most
    `∏ 2^|W i| mass(|φ i|) * ∑_{trees} ∏_{edges} K₁ exp(-(ν/2) m i j)`, where `m i j` is any lower bound of the distance of `W i` and `W j` with `m i j > D`. -/
def TruncBound : Prop := ∀ (c₁ c₂ K ν η : ℝ) (n₀ : ℕ), 0 < c₁ → c₁ ≤ c₂ → 0 ≤ K → 0 < ν → 0 < η → η ≤ 1 → ∃ (D : ℕ) (K₁ : ℝ), 0 < K₁ ∧
  ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q) (C : Matrix L L ℝ), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) →
    CovClass d cb C c₁ c₂ K ν → ∀ (n : ℕ), 1 ≤ n → ∀ (W : Fin n → Finset L) (m : Fin n → Fin n → ℕ) (φ : Fin n → (L → ℝ) → ℂ), (∀ i, (W i).Nonempty) →
      (∀ i j, i ≠ j → D < m i j ∧ m i j = m j i ∧ ∀ u ∈ W i, ∀ v ∈ W j, m i j ≤ d (cb u) (cb v)) →
      (∀ i, ReadsL (W i) (φ i) ∧ Measurable (φ i) ∧ ∃ B : ℝ, ∀ x, ‖φ i x‖ ≤ B) →
        ‖PolymerGas.cumOf (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, φ i y) univ‖ ≤
          (∏ i, (2 : ℝ) ^ (W i).card * gMass C (W i) (1 + η) fun y => ‖φ i y‖) *
            RecB.GenP1663.BprimeT.treeSum fun i j => K₁ * Real.exp (-(ν / 2) * (m i j : ℝ))

/-- the truncated expectation is linear in each function: used for functions with values in an algebra. -/
def TruncLinear : Prop := ∀ (L : Type) [Fintype L] (C : Matrix L L ℝ), C.PosDef → ∀ (n : ℕ), 1 ≤ n → ∀ (S : Fin n → Type) [∀ i, Fintype (S i)]
    (φ : ∀ i, S i → (L → ℝ) → ℂ), (∀ i s, Measurable (φ i s) ∧ ∃ B : ℝ, ∀ x, ‖φ i s x‖ ≤ B) →
      PolymerGas.cumOf (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, ∑ s, φ i s y) univ =
        ∑ σ : (∀ i, S i), PolymerGas.cumOf (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, φ i (σ i) y) univ

end

end PaperLean
