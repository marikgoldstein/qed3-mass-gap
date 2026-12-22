import PaperUnTop
import PaperUnS

/-!
# The pieces of `HEx` and `CEx`. Proof on paper: Proposition C.2 of the paper

All fields are real. Height `N` : the fine lattice; height `h < N` : the unit lattice; `5^(N-h)` fine steps per unit; fine norms carry the weight `(1/125)^(N-h)` per site or bond.
All constants are the same for all `M`, `N`, `h`. The only pointwise tool is `Unc.ScTool`.

PIECES (each a `def … : Prop`)
* `QbF`   : the average of a bond field as a mean over lines.
* `PoiM`, `PoiT` : Poincare inequalities (S1) for the block mean and for the tents.
* `WEn`   : the weighted energy estimate (S2), once for all local averages.
* `Bub0`, `Bub1` : a fine function with given block means, a fine bond field whose averages see `J`; bounded energy, first differences only (no second order functions are needed).
* `Coer`  : the coercivity C1. `lam0` is the function with `R d*A = Δ lam0`.
* `Floor` : the floor of the unit lattice form on the fluctuation space.
INTERMEDIATE: `YDec` (from `WEn`, `PoiM`), `TentD` (from `WEn`, `PoiT`, `QbF`).
TARGETS: `yDec_of : WEn → PoiM → YDec`, `tentD_of : WEn → PoiT → QbF → TentD`, `coer_of : Bub0 → PoiT → QbF → Coer`,
`hEx_of : Unc.ScTool → YDec → TentD → Coer → Bub0 → Bub1 → QbF → HEx`, `cEx_of : Floor → CEx`.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

section Defs
variable {M N : ℕ} [NeZero M] (h : ℕ)

/-- the difference quotient in units of the height `h`; the positive Laplacian. -/
def Dn (ν : Fin 3) (f : Si (side M N) → ℝ) (x : Si (side M N)) : ℝ := (5 : ℝ) ^ (N - h) * (f (x + ev _ ν) - f x)
def lapS (f : Si (side M N) → ℝ) (x : Si (side M N)) : ℝ := (25 : ℝ) ^ (N - h) * ∑ ν : Fin 3, (2 * f x - f (x + ev _ ν) - f (x - ev _ ν))
/-- the difference quotient of a bond field, component by component. -/
def DnB (ν : Fin 3) (A : Bo (side M N) → ℝ) (b : Bo (side M N)) : ℝ := (5 : ℝ) ^ (N - h) * (A (b.1 + ev _ ν, b.2) - A b)
/-- `d*A` and `dA`. -/
def divr (A : Bo (side M N) → ℝ) (x : Si (side M N)) : ℝ := (5 : ℝ) ^ (N - h) * ∑ μ : Fin 3, (A (x - ev _ μ, μ) - A (x, μ))
def curr (A : Bo (side M N) → ℝ) (p : Pl (side M N)) : ℝ :=
  (5 : ℝ) ^ (N - h) * (A (p.1, p.2.1.1) + A (p.1 + ev _ p.2.1.1, p.2.1.2) - A (p.1 + ev _ p.2.1.2, p.2.1.1) - A (p.1, p.2.1.2))
/-- the block mean of a function; the average of a bond field. -/
def mnS (f : Si (side M N) → ℝ) (y : Si (side M h)) : ℝ := (1 / 125 : ℝ) ^ (N - h) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x
def Qr (A : Bo (side M N) → ℝ) (b : Bo (side M h)) : ℝ := (Qb N h (fun e => (A e : ℂ)) b).re
/-- the kernel of the average on the components `μ`: the tent of the cubes `y` and `y + μ`. -/
def tent (μ : Fin 3) (y : Si (side M h)) (x : Si (side M N)) : ℝ := (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), if prj N h (x - j • ev _ μ) = y then 1 else 0

end Defs

/-- the weight, and squares of fine norms. -/
def wt (N h : ℕ) : ℝ := (1 / 125 : ℝ) ^ (N - h)
def nS (N h : ℕ) {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ := wt N h * ∑ x, f x ^ 2
/-- the part of the square of the norm over one unit cube. -/
def nQ {M N : ℕ} [NeZero M] (h : ℕ) (f : Si (side M N) → ℝ) (z : Si (side M h)) : ℝ := wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = z), f x ^ 2

/-! ## elementary pieces -/

/-- **the average as a mean over lines**, and its kernel: between 0 and 1, adding up to 1, over the cubes `y` and `y + μ` only. -/
def QbF : Prop := ∀ (M N h : ℕ) [NeZero M], h ≤ N →
  (∀ (A : Bo (side M N) → ℝ) (y : Si (side M h)) (μ : Fin 3), Qr h A (y, μ) = wt N h * ∑ x, tent h μ y x * A (x, μ)) ∧
  (∀ (A : Bo (side M N) → ℝ) (y : Si (side M h)) (μ : Fin 3),
    Qr h A (y, μ) = wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), A (x + j • ev _ μ, μ)) ∧
  ∀ (μ : Fin 3) (x : Si (side M N)), (∀ y : Si (side M h), 0 ≤ tent h μ y x ∧ tent h μ y x ≤ 1 ∧ (tent h μ y x ≠ 0 → prj N h x = y ∨ prj N h x = y + ev _ μ)) ∧ ∑ y : Si (side M h), tent h μ y x = 1

/-- **Poincare inequalities**, for the block mean and for the tents. -/
def PoiM : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ f : Si (side M N) → ℝ, nS N h f ≤ c₀ * (∑ ν, nS N h (Dn h ν f) + ∑ y : Si (side M h), mnS h f y ^ 2)
def PoiT : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ (μ : Fin 3) (f : Si (side M N) → ℝ),
  nS N h f ≤ c₀ * (∑ ν, nS N h (Dn h ν f) + ∑ y : Si (side M h), (wt N h * ∑ x, tent h μ y x * f x) ^ 2)

/-- **the weighted energy estimate**, once for all local averages `f ↦ wt ∑ k i x f x` with a Poincare inequality: the solution of
`-Δu + a ∑ k_i ⟨k_i, u⟩ = g + ∑ D_ν* g_ν` (weak form), the right side over one unit cube `y`, decays in `L²` with its gradient. -/
def WEn : Prop := ∀ c : ℝ, 0 < c → ∃ δ₀ c₀ : ℝ, 0 < δ₀ ∧ 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ (ι : Type) [Fintype ι] (cb : ι → Si (side M h)) (k : ι → Si (side M N) → ℝ) (a : ℝ), 1 ≤ a → a ≤ 2 →
  (∀ i x, 0 ≤ k i x) → (∀ x, ∑ i, k i x ≤ 1) → (∀ i, wt N h * ∑ x, k i x ≤ 1) → (∀ i x, k i x ≠ 0 → NewLeanP5.dT (cb i) (prj N h x) ≤ 1) →
  (∀ f : Si (side M N) → ℝ, nS N h f ≤ c * (∑ ν, nS N h (Dn h ν f) + ∑ i, (wt N h * ∑ x, k i x * f x) ^ 2)) →
  ∀ (u g : Si (side M N) → ℝ) (gν : Fin 3 → Si (side M N) → ℝ) (y : Si (side M h)), (∀ x, prj N h x ≠ y → g x = 0 ∧ ∀ ν, gν ν x = 0) →
    (∀ f : Si (side M N) → ℝ, wt N h * ∑ x, ∑ ν, Dn h ν u x * Dn h ν f x + a * ∑ i, (wt N h * ∑ x, k i x * u x) * (wt N h * ∑ x, k i x * f x) =
      wt N h * ∑ x, (g x * f x + ∑ ν, gν ν x * Dn h ν f x)) →
    ∀ z : Si (side M h), nQ h u z + ∑ ν, nQ h (Dn h ν u) z ≤ c₀ * Real.exp (-δ₀ * (NewLeanP5.dT z y : ℝ)) * (nS N h g + ∑ ν, nS N h (gν ν))

/-- a fine function with given block means and bounded energy (first differences only). -/
def Bub0 : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ l : Si (side M h) → ℝ, ∃ ψ : Si (side M N) → ℝ, mnS h ψ = l ∧ ∑ ν, nS N h (Dn h ν ψ) + nS N h ψ ≤ c₀ * ∑ y, l y ^ 2
/-- a fine bond field whose averages see `J`, with bounded energy (first differences only). -/
def Bub1 : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ J : Bo (side M h) → ℝ, ∃ φ : Bo (side M N) → ℝ, ∑ e, J e ^ 2 ≤ ∑ e, J e * Qr h φ e ∧ ∑ ν, nS N h (DnB h ν φ) + nS N h φ ≤ c₀ * ∑ e, J e ^ 2

/-- **(C1)** the coercivity: `‖∇A‖² + ‖A‖² ≤ C (‖dA‖² + ‖R d*A‖² + ‖QA‖²)`. -/
def Coer : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (A : Bo (side M N) → ℝ) (lam0 : Si (side M N) → ℝ), mnS h lam0 = 0 →
  (∀ lam : Si (side M N) → ℝ, mnS h lam = 0 → ∑ x, (divr h A x - lapS h lam0 x) * lapS h lam x = 0) →
    ∑ ν, nS N h (DnB h ν A) + nS N h A ≤ c₀ * (nS N h (curr h A) + nS N h (lapS h lam0) + ∑ e, Qr h A e ^ 2)

/-- **(floor)** the curvature energy of a fine field controls its averages on the fluctuation space (height `i + 1 ≤ N`). -/
def Floor : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (M N i : ℕ) [NeZero M], i < N → ∀ (A : Bf M N) (B : Bf M (i + 1)), (∀ b, (A b).im = 0) → Qb N (i + 1) A = B →
  qbar (n := side M i) B = 0 → (∀ b ∈ treeB (side M i), B b = 0) → c₀ * ∑ b, ‖B b‖ ^ 2 ≤ (1 / 5 : ℝ) ^ (N - (i + 1)) * ∑ p, ‖cur A p‖ ^ 2

/-! ## intermediate statements -/

/-- the functions `Y e_y`: `(-Δ + a_κ Q'*Q') Y = 1` on the cube `y`, `0` elsewhere; `L²` decay with the gradient. -/
def YDec : Prop := ∃ δ₀ c₀ : ℝ, 0 < δ₀ ∧ 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (y : Si (side M h)) (Y : Si (side M N) → ℝ),
  (∀ x, lapS h Y x + pin (N - h) * mnS h Y (prj N h x) = if prj N h x = y then 1 else 0) →
    ∀ z : Si (side M h), nQ h Y z + ∑ ν, nQ h (Dn h ν Y) z ≤ c₀ * Real.exp (-δ₀ * (NewLeanP5.dT z y : ℝ))

/-- decay of the solutions of `(-Δ + Q*Q) A = u` for bond fields (weak form), `u` over one unit cube. -/
def TentD : Prop := ∃ δ₀ c₀ : ℝ, 0 < δ₀ ∧ 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (A u : Bo (side M N) → ℝ) (y : Si (side M h)), (∀ b, prj N h b.1 ≠ y → u b = 0) →
  (∀ β : Bo (side M N) → ℝ, wt N h * ∑ b, ∑ ν, DnB h ν A b * DnB h ν β b + ∑ e, Qr h A e * Qr h β e = wt N h * ∑ b, u b * β b) →
    ∀ z : Si (side M h), wt N h * ∑ b ∈ univ.filter (fun b : Bo (side M N) => prj N h b.1 = z), A b ^ 2 ≤ c₀ * Real.exp (-δ₀ * (NewLeanP5.dT z y : ℝ)) * nS N h u

/-! ## the pieces to be proved, in the form of theorems from statements -/

def YDecOf : Prop := WEn → PoiM → YDec
def TentDOf : Prop := WEn → PoiT → QbF → TentD
def CoerOf : Prop := Bub0 → PoiT → QbF → Coer
def HExOf : Prop := Unc.ScTool → YDec → TentD → Coer → Bub0 → Bub1 → QbF → HEx
def CExOf : Prop := Floor → CEx

/-- **the gauge input from the pieces.** -/
theorem litGauge_pieces (hS : Unc.ScTool) (a1 : QbF) (a2 : PoiM) (a3 : PoiT) (a4 : WEn) (a5 : Bub0) (a6 : Bub1) (a7 : Floor)
    (b1 : YDecOf) (b2 : TentDOf) (b3 : CoerOf) (b4 : HExOf) (b5 : CExOf) : LitGauge :=
  litGauge_of (b4 hS (b1 a4 a2) (b2 a4 a3 a1) (b3 a5 a3 a1) a5 a6 a1) (b5 a7)

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.litGauge_pieces
