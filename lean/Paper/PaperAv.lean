import ShipMain

/-!
# The averaging step: lattices, blocks, paths, averages, gauge transformations, one step as an identity of integrals

Paper, Section 4: every average of a level is transported with the links of that level;
there is no background link field and no rotation. The fine lattice of a step has `5 * n` sites per side, the coarse one `n`. Links are complex
numbers; `u⁻¹` stands where the paper has the complex conjugate (the same for links of modulus 1), so that the functions make sense for complex links.
No delta functions: the links of a step with a given average `v` are the links `fib v u`, `u` arbitrary.
-/

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

/-- the side of the lattice at height `i` above the unit scale; the finest lattice has the height `N`. -/
def side (M : ℕ) : ℕ → ℕ
  | 0 => M
  | i + 1 => 5 * side M i

/-- sites, bonds and plaquettes of the torus with `n` sites per side (those of the formal model). -/
abbrev Si (n : ℕ) := HiggsIF.Site (ZMod n)
abbrev Bo (n : ℕ) := HiggsIF.Bond (ZMod n)
abbrev Pl (n : ℕ) := HiggsIF.Plaq (ZMod n)
abbrev ev (n : ℕ) (μ : Fin 3) : Si n := HiggsIF.unitVec (ZMod n) μ

/-- the offsets of the points of a block. -/
abbrev Offs := Fin 3 → Fin 5

/-! ## blocks -/

/-- the block of a fine site. -/
def bl {n : ℕ} (x : Si (5 * n)) : Si n := fun i => (((x i).val / 5 : ℕ) : ZMod n)

/-- the offset of a fine site in its block. -/
def off {n : ℕ} (x : Si (5 * n)) : Offs := fun i => ⟨(x i).val % 5, Nat.mod_lt _ (by norm_num)⟩

/-- the fine site with block `y` and offset `t`. -/
def pt {n : ℕ} (y : Si n) (t : Offs) : Si (5 * n) := fun i => ((5 * (y i).val + (t i).val : ℕ) : ZMod (5 * n))

/-- the corner `5 y` of the block of `y`. -/
def corner {n : ℕ} (y : Si n) : Si (5 * n) := pt y fun _ => 0

/-! ## paths -/

/-- the product of the links along the straight run of `s` bonds from `x` in direction `μ`. -/
def run {m : ℕ} (u : Bo m → ℂ) (x : Si m) (μ : Fin 3) (s : ℕ) : ℂ := ∏ j ∈ range s, u (x + j • ev m μ, μ)

/-- the transport along the path `Γ` from the corner of the block of `y` to the point with offset `t`: first the direction 3, then 2, then 1. -/
def trans {n : ℕ} (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) : ℂ :=
  run u (corner y) 2 (t 2) * run u (corner y + (t 2 : ℕ) • ev (5 * n) 2) 1 (t 1) *
    run u (corner y + (t 2 : ℕ) • ev (5 * n) 2 + (t 1 : ℕ) • ev (5 * n) 1) 0 (t 0)

/-! ## the averages -/

/-- the logarithm with the branch `[-π, π)` ([BIJ85] (2.11)). -/
def lnb (w : ℂ) : ℂ := if w.arg = Real.pi then (Real.log ‖w‖ : ℂ) - (Real.pi : ℂ) * Complex.I else Complex.log w

/-- `(Q(u) z)(y)`: `5^(1/2)` times the average of `z` over the block of `y`, transported with `u`. -/
def avz {n : ℕ} (u : Bo (5 * n) → ℂ) (z : Si (5 * n) → ℂ) (y : Si n) : ℂ :=
  ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ∑ t : Offs, trans u y t * z (pt y t)

/-- the loop under the logarithm in [BIJ85] (2.10), for the coarse bond `b` and the offset `t`. -/
def loop {n : ℕ} (u : Bo (5 * n) → ℂ) (b : Bo n) (t : Offs) : ℂ :=
  trans u b.1 t * run u (pt b.1 t) b.2 5 * (trans u (b.1 + ev n b.2) t)⁻¹ * (run u (corner b.1) b.2 5)⁻¹

/-- `Q u`, the average of the links, [BIJ85] (2.10). -/
def avu {n : ℕ} (u : Bo (5 * n) → ℂ) (b : Bo n) : ℂ :=
  run u (corner b.1) b.2 5 * Complex.exp ((1 / 125 : ℂ) * ∑ t : Offs, lnb (loop u b t))

/-- the covariant difference `D_u z`. -/
def covD {m : ℕ} (u : Bo m → ℂ) (z : Si m → ℂ) (b : Bo m) : ℂ := u b * z (b.1 + ev m b.2) - z b.1

/-- the product of the links around a plaquette. -/
def plaqU {m : ℕ} (u : Bo m → ℂ) (p : Pl m) : ℂ :=
  u (p.1, p.2.1.1) * u (p.1 + ev m p.2.1.1, p.2.1.2) * (u (p.1 + ev m p.2.1.2, p.2.1.1))⁻¹ * (u (p.1, p.2.1.2))⁻¹

/-! ## gauge transformations and the axial gauge -/

/-- the action of a gauge function on a scalar field and on the links. -/
def gz {m : ℕ} (lam : Si m → ℂ) (z : Si m → ℂ) : Si m → ℂ := fun x => lam x * z x
def gu {m : ℕ} (lam : Si m → ℂ) (u : Bo m → ℂ) : Bo m → ℂ := fun b => lam b.1 * u b * (lam (b.1 + ev m b.2))⁻¹

/-- the axial condition: the transports from the corners are `1`. -/
def Axial {n : ℕ} (u : Bo (5 * n) → ℂ) : Prop := ∀ (y : Si n) (t : Offs), trans u y t = 1

/-- the bonds of the block trees: `124` per block. -/
def treeB (n : ℕ) : Set (Bo (5 * n)) := {b | (off b.1 b.2 : ℕ) ≤ 3 ∧ ∀ i, i < b.2 → (off b.1 i : ℕ) = 0}

/-- the gauge function that brings `u` to the axial gauge; it is `1` at the corners. -/
def axg {n : ℕ} (u : Bo (5 * n) → ℂ) (x : Si (5 * n)) : ℂ := trans u (bl x) (off x)

/-! ## links on the circle, measures -/

/-- the normalised Haar measure of the circle. -/
def haarC : Measure Circle := Measure.haarMeasure ⊤

/-- the action of a gauge function on links of the circle. -/
def guC {m : ℕ} (lam : Si m → Circle) (u : Bo m → Circle) : Bo m → Circle := fun b => lam b.1 * u b * (lam (b.1 + ev m b.2))⁻¹

/-- links of modulus 1 as complex numbers. -/
def cl {m : ℕ} (u : Bo m → Circle) : Bo m → ℂ := fun b => (u b : ℂ)

/-- the point of the circle over a complex number of modulus 1 (`1` for all other numbers). -/
def toC (w : ℂ) : Circle := if h : ‖w‖ = 1 then ⟨w, mem_sphere_zero_iff_norm.mpr h⟩ else 1

/-- `Q u` for links on the circle. -/
def avuC {n : ℕ} (u : Bo (5 * n) → Circle) (b : Bo n) : Circle := toC (avu (cl u) b)

/-- the links `u` with the links of the trees put to `1`. -/
def setT {n : ℕ} (u : Bo (5 * n) → Circle) : Bo (5 * n) → Circle := by
  classical
  exact fun e => if e ∈ treeB n then 1 else u e

/-- `fib v u`: axial links with the average exactly `v`. First the links of the trees are put to `1`, then all links across the face of the coarse
    bond `b` are multiplied by `v b / (Q u) b`. -/
def fib {n : ℕ} (v : Bo n → Circle) (u : Bo (5 * n) → Circle) : Bo (5 * n) → Circle := by
  classical
  exact fun e => if (off e.1 e.2 : ℕ) = 4 then v (bl e.1, e.2) * (avuC (setT u) (bl e.1, e.2))⁻¹ * setT u e else setT u e

/-- the configurations of a level: the scalar field and the links. -/
abbrev Yy (n : ℕ) := (Si n → ℂ) × (Bo n → Circle)

/-- the measure on the configurations of a level. -/
def volY (n : ℕ) [NeZero n] : Measure (Yy n) := (volume : Measure (Si n → ℂ)).prod (Measure.pi fun _ => haarC)

/-- the density of the kernel of one step, `a = 2`: `∏ (a/2π) exp(-(a/2) |ψ - Q(u) z|²)`. -/
def kerD {n : ℕ} [NeZero n] (u : Bo (5 * n) → ℂ) (z : Si (5 * n) → ℂ) (ψ : Si n → ℂ) : ℝ :=
  ∏ y : Si n, (1 / Real.pi * Real.exp (-‖ψ y - avz u z y‖ ^ 2))

/-! ## the statements of this module -/

/-- the side of the lattice at height `i`. -/
def SideEq : Prop := ∀ M i : ℕ, side M i = M * 5 ^ i

/-- a fine site is given by its block and its offset. -/
def BlockEquiv : Prop := ∀ (n : ℕ) [NeZero n], (∀ (y : Si n) (t : Offs), bl (pt y t) = y ∧ off (pt y t) = t) ∧ ∀ x : Si (5 * n), pt (bl x) (off x) = x

/-- a step of length 5 in the fine lattice is a step in the coarse one; a step of length 1 inside a block changes the offset only. -/
def PtShift : Prop := ∀ (n : ℕ) [NeZero n] (y : Si n) (t : Offs) (μ : Fin 3), pt (y + ev n μ) t = pt y t + 5 • ev (5 * n) μ ∧
  ∀ h : (t μ : ℕ) < 4, pt y (Function.update t μ ⟨t μ + 1, by omega⟩) = pt y t + ev (5 * n) μ

/-- the averages are covariant under gauge transformations, also under complex ones. -/
def Covariant : Prop := ∀ (n : ℕ) [NeZero n] (lam : Si (5 * n) → ℂ) (u : Bo (5 * n) → ℂ) (z : Si (5 * n) → ℂ), (∀ x, lam x ≠ 0) → (∀ b, u b ≠ 0) →
  (∀ y, avz (gu lam u) (gz lam z) y = lam (corner y) * avz u z y) ∧
  (∀ b, avu (gu lam u) b = lam (corner b.1) * avu u b * (lam (corner (b.1 + ev n b.2)))⁻¹) ∧
  (∀ b, covD (gu lam u) (gz lam z) b = lam b.1 * covD u z b) ∧ ∀ p, plaqU (gu lam u) p = plaqU u p

/-- the averages of links of modulus 1 have modulus 1; the average as a map of links on the circle is measurable. -/
def AvUnit : Prop := ∀ (n : ℕ) [NeZero n], (∀ (u : Bo (5 * n) → ℂ), (∀ b, ‖u b‖ = 1) → ∀ b, ‖avu u b‖ = 1) ∧
  (∀ (u : Bo (5 * n) → Circle) (b : Bo n), (avuC u b : ℂ) = avu (cl u) b) ∧ Measurable fun u : Bo (5 * n) → Circle => avuC u

/-- the face correction: multiplying the 25 links across the faces by numbers `g b` multiplies the averages by these numbers and changes no
    transport. -/
def FaceCorr : Prop := ∀ (n : ℕ) [NeZero n] (u : Bo (5 * n) → ℂ) (g : Bo n → ℂ), (∀ b, u b ≠ 0) → (∀ b, g b ≠ 0) →
  let u' : Bo (5 * n) → ℂ := fun e => if (off e.1 e.2 : ℕ) = 4 then g (bl e.1, e.2) * u e else u e
  (∀ b, avu u' b = g b * avu u b) ∧ ∀ y t, trans u' y t = trans u y t

/-- the axial gauge: links are axial if and only if the links of the trees are `1`; `axg u` brings `u` to the axial gauge, is `1` at the corners and
    has modulus 1 for links of modulus 1. -/
def AxialGauge : Prop := ∀ (n : ℕ) [NeZero n],
  (∀ u : Bo (5 * n) → ℂ, Axial u ↔ ∀ b ∈ treeB n, u b = 1) ∧
  (∀ u : Bo (5 * n) → ℂ, (∀ b, u b ≠ 0) → (∀ x, axg u x ≠ 0) ∧ (∀ y : Si n, axg u (corner y) = 1) ∧ Axial (gu (axg u) u)) ∧
  ∀ u : Bo (5 * n) → ℂ, (∀ b, ‖u b‖ = 1) → ∀ x, ‖axg u x‖ = 1

/-- the links `fib v u` are axial and have the average `v`; the map is measurable. -/
def FibProp : Prop := ∀ (n : ℕ) [NeZero n], (∀ (v : Bo n → Circle) (u : Bo (5 * n) → Circle), Axial (cl (fib v u)) ∧ avuC (fib v u) = v) ∧
  Measurable fun p : (Bo n → Circle) × (Bo (5 * n) → Circle) => fib p.1 p.2

/-- a function of the configurations of a level is invariant under the gauge functions that are `1` at the corners of the blocks. -/
def BlockInv {n : ℕ} {E : Type} (F : Yy (5 * n) → E) : Prop := ∀ (lam : Si (5 * n) → Circle) (Y : Yy (5 * n)), (∀ y : Si n, lam (corner y) = 1) →
  F (fun x => (lam x : ℂ) * Y.1 x, guC lam Y.2) = F Y

/-- **One step.** For a function `F` of the fine configuration and of the new one, invariant under block gauge transformations of the fine
    configuration, the integral over the fine fields, with the new scalar field distributed by the kernel around the average and the new links equal to the average of the links, is
    the integral over the new fields of the density of the step. -/
def OneStep : Prop := ∀ (n : ℕ) [NeZero n] (F : Yy (5 * n) → Yy n → ℝ), (Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) →
  (∀ Y Y', 0 ≤ F Y Y') → (∀ Y', BlockInv fun Y => F Y Y') →
  ∫⁻ Y, (∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (F Y (ψ, avuC Y.2) * kerD (cl Y.2) Y.1 ψ)) ∂(volY (5 * n)) =
    ∫⁻ Y', (∫⁻ Y, ENNReal.ofReal (F (Y.1, fib Y'.2 Y.2) Y' * kerD (cl (fib Y'.2 Y.2)) Y.1 Y'.1) ∂(volY (5 * n))) ∂(volY n)

/-- the kernel has mass 1 and is measurable. -/
def KerMass : Prop := ∀ (n : ℕ) [NeZero n], (∀ (u : Bo (5 * n) → ℂ) (z : Si (5 * n) → ℂ), ∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (kerD u z ψ) = 1) ∧
  Measurable fun p : Yy (5 * n) × (Si n → ℂ) => kerD (cl p.1.2) p.1.1 p.2

/-- a gauge function of the coarse lattice, continued constantly to the blocks: the links of a step and the kernel are covariant, so the density
    of the next level is gauge invariant if the density of this level is. -/
def CoarseCov : Prop := ∀ (n : ℕ) [NeZero n] (lam : Si n → Circle), (∀ (v : Bo n → Circle) (u : Bo (5 * n) → Circle),
    fib (guC lam v) u = guC (fun x => lam (bl x)) (fib v u)) ∧
  (∀ u : Bo (5 * n) → Circle, avuC (guC (fun x => lam (bl x)) u) = guC lam (avuC u)) ∧
  ∀ (u : Bo (5 * n) → Circle) (z : Si (5 * n) → ℂ) (ψ : Si n → ℂ),
    kerD (cl (guC (fun x => lam (bl x)) u)) (fun x => (lam (bl x) : ℂ) * z x) (fun y => (lam y : ℂ) * ψ y) = kerD (cl u) z ψ

end

end PaperLean
