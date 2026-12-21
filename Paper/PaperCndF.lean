import PaperCenF
import PaperStrc

/-!
# The conditions of the elements, the labels relative to the centre, and «cutoffs imply windows» (T1, T2)

An element of a step is a fine site, a coarse site, a fine bond or a fine plaquette. The condition of an element says that its part of the energy is not large: thresholds `t` for the scaled potential, the residual of the average, the covariant difference, the curvature. `CutWin` : if all conditions hold near a block with the threshold `t`, then the data of the next height are regular there, the labels
relative to the centre are at most `Cw t`, and the conditions of the next height hold with `Cw t`; `Cw` does not depend on the radius `s` of the ball of the centre. (Replaces `PaperCond`, `PaperCnd`: the condition `sqrt e t² ≤ 1` was missing.)
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M N : ℕ} [NeZero M]

/-- coupling and vacuum value (times the coupling) of the lattice of height `i`: `e₀ 5^(κ/2)`, `x₀ 5^κ`, `κ = N - i`. (`Par.ek h = Par.eh (h+1)`.) -/
def Par.eh (p : Par M N) (i : ℕ) : ℝ := p.e₀ * Real.sqrt 5 ^ (N - i)
def Par.xh (p : Par M N) (i : ℕ) : ℝ := p.x₀ * 5 ^ (N - i)

/-- the conditions at a site, a bond, a plaquette of the lattice of height `i`, and at a coarse site of a step. -/
def Par.cndX (p : Par M N) (i : ℕ) (t : ℝ) (Y : Yy (side M i)) (x : Si (side M i)) : Prop :=
  if Real.sqrt (p.eh i) ≤ p.xh i then p.xh i * |‖Y.1 x‖ - p.xh i / p.eh i| ≤ t else Real.sqrt (p.eh i) * ‖Y.1 x‖ ≤ t
def cndB {n : ℕ} (t : ℝ) (Y : Yy n) (b : Bo n) : Prop := ‖covD (cl Y.2) Y.1 b‖ ≤ t
def cndP {n : ℕ} (e t : ℝ) (Y : Yy n) (q : Pl n) : Prop := |Complex.arg (plaqU (cl Y.2) q)| / e ≤ t
def cndY {n : ℕ} (t : ℝ) (Y : Yy (5 * n)) (ψ : Si n → ℂ) (y : Si n) : Prop := ‖ψ y - avz (cl Y.2) Y.1 y‖ ≤ t

/-- the condition of an element of the step from the height `h+1` to `h`. -/
def Par.cnd (p : Par M N) (h : ℕ) (t : ℝ) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ) : El (side M h) → Prop
  | Sum.inl x => p.cndX (h + 1) t Y x
  | Sum.inr (Sum.inl y) => cndY t Y ψ y
  | Sum.inr (Sum.inr (Sum.inl b)) => cndB (n := 5 * side M h) t Y b
  | Sum.inr (Sum.inr (Sum.inr q)) => cndP (n := 5 * side M h) (p.eh (h + 1)) t Y q

/-- the configuration in the axial gauge of the blocks. -/
def axgC {n : ℕ} (u : Bo (5 * n) → Circle) (x : Si (5 * n)) : Circle := toC (axg (cl u) x)
def axY {n : ℕ} (Y : Yy (5 * n)) : Yy (5 * n) := gY (axgC Y.2) Y

/-- the labels relative to the centre at the sites and free bonds of the block of `y₀` are at most `t`; invariant under block gauge functions. -/
def Par.labLe (p : Par M N) (h s : ℕ) (c₇ t : ℝ) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (x : Si (side M (h + 1))) : Prop :=
  ‖(axY (n := side M h) Y).1 x - p.zc h s c₇ Y' x‖ ≤ t ∧ ∀ b : frB (side M h), b.1.1 = x → |rel (n := side M h) (axY (n := side M h) Y).2 b - p.tc h s c₇ Y' b| ≤ p.eh (h + 1) * t

/-- **Cutoffs imply windows.** `t` : the threshold; the numbers `cw`, `Cw` depend on the constants of Lemma 6.3 only. If every element with a site within `5(s+2)` of the block of `y₀` satisfies its condition with `t`, then (i) the data of the next height are regular on the ball of radius `s` around `y₀`; (ii) the labels over `y₀` relative to the centre are at most `Cw t`; (iii) every site,
    bond and plaquette of the next height with all its sites within distance 1 of `y₀` satisfies its condition with `Cw t`. -/
def CutWin : Prop := ∀ (δ Mc g : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < g → g ≤ 1 → MinF1 δ Mc g k → ∃ Cw cw : ℝ, 1 ≤ Cw ∧ 0 < cw ∧ ∀ (M N h s : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (c₇ t : ℝ), p.CenOK δ Mc k h s c₇ → 1 ≤ t →
  ((s : ℝ) + 1) * Real.sqrt (p.eh (h + 1)) * t ≤ cw * c₇ → Real.sqrt (p.eh (h + 1)) * t ^ 2 ≤ 1 → p.xh h ≤ cw * c₇ → ∀ (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ) (y₀ : Si (side M h)),
    (∀ e : El (side M h), (∃ x ∈ ste e, ∃ r : Offs, NewLeanP5.dT x (pt y₀ r) ≤ 5 * (s + 2)) → p.cnd h t Y ψ e) →
      let Y' : Yy (side M h) := (ψ, avuC (n := side M h) Y.2)
      p.Rgl h s c₇ Y' y₀ ∧ (∀ x, bl (n := side M h) x = y₀ → p.labLe h s c₇ (Cw * t) Y Y' x) ∧
      (∀ y, NewLeanP5.dT y y₀ ≤ 1 → p.cndX h (Cw * t) Y' y) ∧ (∀ b : Bo (side M h), NewLeanP5.dT b.1 y₀ ≤ 1 → NewLeanP5.dT (b.1 + ev _ b.2) y₀ ≤ 1 → cndB (Cw * t) Y' b) ∧
      ∀ q : Pl (side M h), (∀ i j : Fin 2, NewLeanP5.dT (q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2) y₀ ≤ 1) → cndP (p.eh h) (Cw * t) Y' q

end

end PaperLean
