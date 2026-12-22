import PaperEni
import PaperRep

/-!
# The variables of a step: one complex number for every site, one angle for every free bond

The links of a step are `fib v u` with `v` the links of the coarse lattice and `u` raw links with Haar measure (`OneStep`). They depend on `u` only through the links at the free bonds inside the blocks and the ratios of the links of a face to the reference bond of the face (`refB`): a common factor of the 25 links of a face
drops out (`FaceCorr`). So the raw links can be replaced by independent uniform angles `θ b ∈ (-π, π]`, one for every free bond (`CoordRaw`), an exact identity for all links. For small angles the links of a step are the links at a centre times `exp(i extB y)`, `y` the change of the angles (`EffLin`): this is the
coordinate system of the fluctuations in `PaperEni`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

/-- the raw links with the angles `θ` at the free bonds and `1` on the trees and at the reference bonds. -/
def lnk {n : ℕ} (θ : frB n → ℝ) (b : Bo (5 * n)) : Circle := if hb : b ∉ treeB n ∧ b ∉ fcB n then Circle.exp (θ ⟨b, hb⟩) else 1

/-- the relative angles of raw links: the angle of the link inside a block, the angle of the ratio to the reference bond on a face. -/
def rel {n : ℕ} (u : Bo (5 * n) → Circle) (b : frB n) : ℝ := Complex.arg ((if (off b.1.1 b.1.2 : ℕ) = 4 then u b.1 * (u (refB b.1))⁻¹ else u b.1 : Circle) : ℂ)

/-- the box of the angles. -/
def boxA (n : ℕ) : Set (frB n → ℝ) := {θ | ∀ b, -Real.pi < θ b ∧ θ b ≤ Real.pi}

/-- **The raw links as angles.** (i) the links of a step depend on the relative angles only; (ii) the integral over the raw links of a function of the links of the step is the integral over independent uniform angles. -/
def CoordRaw : Prop := ∀ (n : ℕ) [NeZero n],
  (∀ (v : Bo n → Circle) (u : Bo (5 * n) → Circle), fib v u = fib v (lnk (rel u))) ∧ (∀ u : Bo (5 * n) → Circle, rel u ∈ boxA n) ∧ (∀ θ ∈ boxA n, rel (lnk θ) = θ) ∧ Measurable (rel (n := n)) ∧ Measurable (lnk (n := n)) ∧
  (∀ f : (Bo (5 * n) → Circle) → ℝ≥0∞, Measurable f → ∀ v : Bo n → Circle,
    ∫⁻ u, f (fib v u) ∂(Measure.pi fun _ => haarC) = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card (frB n)) * ∫⁻ θ in boxA n, f (fib v (lnk θ))) ∧
  ∀ f : (frB n → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ u : Bo (5 * n) → Circle, f (rel u) ∂(Measure.pi fun _ => haarC) = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card (frB n)) * ∫⁻ θ in boxA n, f θ

/-- **Linearity near a centre.** Inside the blocks the links are the raw links. On the face of the coarse bond `b'`: if the angles `θ` and the changes `y` at the free bonds of the two blocks are at most `1/100`, the links of the step at `θ + y` are those at `θ` times `exp(i extB y)`. -/
def EffLin : Prop := ∀ (n : ℕ) [NeZero n] (v : Bo n → Circle) (θ y : frB n → ℝ),
  (∀ b : Bo (5 * n), (off b.1 b.2 : ℕ) ≠ 4 → fib v (lnk fun b => θ b + y b) b = fib v (lnk θ) b * Circle.exp (extB (fun b => (y b : ℂ)) b).re) ∧
  ∀ b' : Bo n, (∀ b : frB n, (bl b.1.1 = b'.1 ∨ bl b.1.1 = b'.1 + ev n b'.2) → |θ b| ≤ 1 / 100 ∧ |y b| ≤ 1 / 100) →
    ∀ b : Bo (5 * n), (bl b.1, b.2) = b' → (off b.1 b.2 : ℕ) = 4 → fib v (lnk fun b => θ b + y b) b = fib v (lnk θ) b * Circle.exp (extB (fun b => (y b : ℂ)) b).re

/-- the centre: axial links with small angles on the faces relative to the reference bond are links of a step, with their own relative angles. -/
def EffCen : Prop := ∀ (n : ℕ) [NeZero n] (u : Bo (5 * n) → Circle), Axial (cl u) → fib (avuC u) (lnk (rel u)) = u

/-- **One step in the new variables** (`OneStep` with `CoordRaw`): the integral over the fine fields, for a factor `F` that is invariant under block gauge transformations. -/
def OneStepA : Prop := ∀ (n : ℕ) [NeZero n] (F : Yy (5 * n) → Yy n → ℂ), (Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) → ∀ Y' : Yy n, Integrable (fun Y : Yy (5 * n) => F (eff Y' Y) Y') (volY (5 * n)) →
  ∫ Y, F (eff Y' Y) Y' ∂(volY (5 * n)) = (((2 * Real.pi)⁻¹ ^ Fintype.card (frB n) : ℝ) : ℂ) * ∫ p in Set.univ ×ˢ boxA n, F (p.1, fib Y'.2 (lnk p.2)) Y' ∂((volume : Measure (Si (5 * n) → ℂ)).prod (volume : Measure (frB n → ℝ)))

end

end PaperLean
