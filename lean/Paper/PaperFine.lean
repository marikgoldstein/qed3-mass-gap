import PaperStrc
import PaperLam
import PaperPoly

/-!
# The composite minimiser of all averaging steps: fields, averages, printed inputs, critical equations

Lemma 6.3: potentials `U = exp(i α)`, `α` small on the whole torus, no base field.

UNITS. Everything is written in the units of the FINEST lattice (height `N`), at every level: `ψ = e₀ z₀`, `α` = the angle of a fine link, `ζ` on the lattice of height `h` = `5^(-κ) e_k z_k`, `κ = N - h` (so that `ζ` is
comparable to the mean of `ψ` over a block). An admissible field of the level `κ` has `|ψ|, |α| ≤ c 5^(-κ)` and first differences `≤ c 25^(-κ)`. So no field is ever rescaled when the level changes.
Averages of bond fields are means of line averages ([BIJ85] (2.13)); the link of a bond of height `h` has the angle `5^κ` times the average.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-! ## descending from the finest lattice -/

/-- the values at all heights `i ≤ N` that are obtained from a value at the height `N` by the steps `st`. -/
def desc {F : ℕ → Type} (st : ∀ i, F (i + 1) → F i) (N : ℕ) (f : ∀ i, F i) (i : ℕ) : F i :=
  if i < N then st i (desc st N f (i + 1)) else f i
termination_by N - i

/-- a value at the height `N` as a family over all heights; only the height `N` is used. -/
def emb {F : ℕ → Type} [∀ i, Inhabited (F i)] (N : ℕ) (f : F N) (i : ℕ) : F i := if e : N = i then e ▸ f else default

theorem emb_self {F : ℕ → Type} [∀ i, Inhabited (F i)] (N : ℕ) (f : F N) : emb N f N = f := by simp [emb]

theorem desc_lt {F : ℕ → Type} (st : ∀ i, F (i + 1) → F i) (N : ℕ) (f : ∀ i, F i) {i : ℕ} (h : i < N) : desc st N f i = st i (desc st N f (i + 1)) := by
  rw [desc]; simp [h]

theorem desc_ge {F : ℕ → Type} (st : ∀ i, F (i + 1) → F i) (N : ℕ) (f : ∀ i, F i) {i : ℕ} (h : ¬ i < N) : desc st N f i = f i := by
  rw [desc]; simp [h]

variable {M N : ℕ} [NeZero M]

/-- scalar fields and bond fields on the lattice of height `h`. -/
abbrev Sc (M h : ℕ) := Si (side M h) → ℂ
abbrev Bf (M h : ℕ) := Bo (side M h) → ℂ

/-- the site of height `h` over a fine site. -/
def prj (N h : ℕ) (x : Si (side M N)) : Si (side M h) := desc (F := fun i => Si (side M i)) (fun i x => bl (n := side M i) x) N (emb N x) h

/-- the linear average of a bond field, [BIJ85] (2.13): the mean over the 125 lines of the mean over the 5 bonds of a line. -/
def qbar {n : ℕ} (A : Bo (5 * n) → ℂ) (b : Bo n) : ℂ := (1 / 625 : ℂ) * ∑ t : Offs, ∑ s ∈ range 5, A (pt b.1 t + s • ev (5 * n) b.2, b.2)

/-- the average of a fine bond field at the height `h`. -/
def Qb (N h : ℕ) (α : Bf M N) : Bf M h := desc (F := fun i => Bf M i) (fun i A => qbar (n := side M i) A) N (emb N α) h

/-- the sum of a bond field over the path from the corner of the block of `y` to the point with offset `t` (direction 3, then 2, then 1, as in `trans`). -/
def treeS {n : ℕ} (c : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) : ℂ :=
  ∑ j ∈ range (t 2 : ℕ), c (corner y + j • ev (5 * n) 2, 2) + ∑ j ∈ range (t 1 : ℕ), c (corner y + (t 2 : ℕ) • ev (5 * n) 2 + j • ev (5 * n) 1, 1) +
    ∑ j ∈ range (t 0 : ℕ), c (corner y + (t 2 : ℕ) • ev (5 * n) 2 + (t 1 : ℕ) • ev (5 * n) 1 + j • ev (5 * n) 0, 0)

/-- the path sum minus its mean over the block. -/
def tw {n : ℕ} (c : Bo (5 * n) → ℂ) (x : Si (5 * n)) : ℂ := treeS c (bl x) (off x) - (1 / 125 : ℂ) * ∑ t : Offs, treeS c (bl x) t

/-- the phase of the composed average from the finest lattice to the height `h` (the factor of a level is its spacing). It is linear in `α`. -/
def th (N h : ℕ) (α : Bf M N) (x : Si (side M N)) : ℂ := ∑ i ∈ Ico h N, (5 : ℂ) ^ (N - (i + 1)) * tw (n := side M i) (Qb N (i + 1) α) (prj N (i + 1) x)

/-- the composed mean of a fine scalar field over the block of the site `y` of height `h`. -/
def mea (N h : ℕ) (α : Bf M N) (ψ : Sc M N) (y : Si (side M h)) : ℂ :=
  (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), Complex.exp (Complex.I * th N h α x) * ψ x

/-! ## differences -/

/-- the covariant Laplacian (positive sign), the covariant difference, the curvature, the divergence. -/
def lapA {n : ℕ} (α : Bo n → ℂ) (ψ : Si n → ℂ) (x : Si n) : ℂ :=
  ∑ μ : Fin 3, (2 * ψ x - Complex.exp (Complex.I * α (x, μ)) * ψ (x + ev n μ) - Complex.exp (-Complex.I * α (x - ev n μ, μ)) * ψ (x - ev n μ))
def dif {n : ℕ} (α : Bo n → ℂ) (ψ : Si n → ℂ) (b : Bo n) : ℂ := Complex.exp (Complex.I * α b) * ψ (b.1 + ev n b.2) - ψ b.1
def cur {n : ℕ} (α : Bo n → ℂ) (p : Pl n) : ℂ := α (p.1, p.2.1.1) + α (p.1 + ev n p.2.1.1, p.2.1.2) - α (p.1 + ev n p.2.1.2, p.2.1.1) - α (p.1, p.2.1.2)
def dvg {n : ℕ} (α : Bo n → ℂ) (x : Si n) : ℂ := ∑ μ : Fin 3, (α (x - ev n μ, μ) - α (x, μ))

/-! ## the printed inputs -/

/-- `a_κ = a (1 - 5⁻²)/(1 - 5^(-2κ))`, `a = 2`, [Ba1] (2.15); `σ_κ = ∑_{i<κ} 25^(-i)`, so that `a_κ σ_κ = 2`. -/
def pin (κ : ℕ) : ℝ := 2 * (1 - 1 / 25) / (1 - (1 / 25 : ℝ) ^ κ)
def sig (κ : ℕ) : ℝ := ∑ i ∈ range κ, (1 / 25 : ℝ) ^ i

/-- **[Ba1] = Bałaban, CMP 85 (1982), Proposition 2.1, (2.25), p. 610**, for `A = 0`, `Ω` = the torus, block side 5, `d = 3`, `a = 2`: the solution `φ` of `(-Δ^η + μ + a_κ P_κ) φ = f`, `η = 5^(-κ)`, `μ > 0`, and its first difference
    quotients are at most `c₀ exp(-δ₀ dist(x, supp f)) sup|f|`, with constants that do not depend on `κ`, on `μ`, on the torus; the side of the unit torus is a multiple of `2 M₁` (`M₁` = the size of the big blocks). Distances are
    measured in unit cubes. The lattice of height `h` is the unit lattice, `κ = N - h ≥ 1`. -/
def LitScalar : Prop := ∃ (M₁ : ℕ) (δ₀ c₀ : ℝ), 0 < M₁ ∧ 0 < δ₀ ∧ 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], 2 * M₁ ∣ M → h < N → ∀ (μ : ℝ), 0 < μ → ∀ φ f : Si (side M N) → ℝ,
  (∀ x, (25 : ℝ) ^ (N - h) * ∑ ν : Fin 3, (2 * φ x - φ (x + ev _ ν) - φ (x - ev _ ν)) + μ * φ x +
      pin (N - h) * ((1 / 125 : ℝ) ^ (N - h) * ∑ x' ∈ univ.filter (fun x' : Si (side M N) => prj N h x' = prj N h x), φ x') = f x) →
    ∀ (x : Si (side M N)) (D : ℕ) (B : ℝ), (∀ x', |f x'| ≤ B) → (∀ x', f x' ≠ 0 → D ≤ NewLeanP5.dT (prj N h x) (prj N h x')) →
      |φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * B ∧ ∀ ν, (5 : ℝ) ^ (N - h) * |φ (x + ev _ ν) - φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * B

/-- a bond field with the average `B` that minimises the curvature energy, in the gauge of [BIJ85] (4.4.1): its divergence is orthogonal to `Δλ` for all `λ` with mean 0 over the blocks of height `h`. -/
structure IsLan (N h : ℕ) (A : Bf M N) (B : Bf M h) : Prop where
  avg : Qb N h A = B
  mini : ∀ β : Bf M N, Qb N h β = 0 → ∑ p, cur A p * cur β p = 0
  gauge : ∀ lam : Sc M N, (∀ y, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), lam x = 0) → ∑ x, dvg A x * lapA 0 lam x = 0

/-- the kernels of the gauge minimisers `H_κ` (4.4.2) and of the unit lattice propagators `C^(κ)` (4.3.3) of [BIJ85] on one torus, for all heights, with their printed bounds (7.2.2) (the first two terms) and (7.2.3). For the finest level
    `H = 1`. `C h` lives on the bond fields of height `h ≥ 1` with average 0 that vanish on the block trees; the quadratic form of (4.3.1) is `⟨B, Δ B'⟩ = 5^(-κ) ∑_p cur(H B) cur(H B')`. -/
structure GKer (M N : ℕ) [NeZero M] (δ Mc : ℝ) where
  H : ∀ h, Bo (side M N) → Bo (side M h) → ℝ
  C : ∀ h, Bo (side M h) → Bo (side M h) → ℝ
  lan : ∀ h, h ≤ N → ∀ b', IsLan N h (fun b => (H h b b' : ℂ)) (Pi.single b' 1)
  H_le : ∀ h, h ≤ N → ∀ b b', |H h b b'| ≤ Mc * Real.exp (-δ * (NewLeanP5.dT (prj N h b.1) b'.1 : ℝ))
  dH_le : ∀ h, h ≤ N → ∀ b b' ν, (5 : ℝ) ^ (N - h) * |H h (b.1 + ev _ ν, b.2) b' - H h b b'| ≤ Mc * Real.exp (-δ * (NewLeanP5.dT (prj N h b.1) b'.1 : ℝ))
  C_symm : ∀ h b b', C h b b' = C h b' b
  C_avg : ∀ i, i < N → ∀ b', qbar (n := side M i) (fun b => (C (i + 1) b b' : ℂ)) = 0
  C_tree : ∀ i, i < N → ∀ b', ∀ b ∈ treeB (side M i), C (i + 1) b b' = 0
  C_inv : ∀ i, i < N → ∀ B : Bf M (i + 1), qbar (n := side M i) B = 0 → (∀ b ∈ treeB (side M i), B b = 0) → ∀ b',
    ((1 / 5 : ℝ) ^ (N - (i + 1)) : ℂ) * ∑ p, cur (fun b => ∑ e, (H (i + 1) b e : ℂ) * B e) p * cur (fun b => ∑ e, (H (i + 1) b e : ℂ) * (C (i + 1) e b' : ℂ)) p = B b'
  C_le : ∀ i, i < N → ∀ b b', |C (i + 1) b b'| ≤ Mc * Real.exp (-δ * (NewLeanP5.dT b.1 b'.1 : ℝ))

/-- **[BIJ85] = Bałaban, Imbrie, Jaffe, CMP 97 (1985), (7.2.2), (7.2.3), p. 325, with (4.3.1), (4.3.3), p. 311, (4.4.1), (4.4.2), p. 311-312**: the kernels exist, with bounds that are the same for all levels and all tori. -/
def LitGauge : Prop := ∃ (M₁ : ℕ) (δ Mc : ℝ), 0 < M₁ ∧ 0 < δ ∧ 1 ≤ Mc ∧ ∀ (M N : ℕ) [NeZero M], 2 * M₁ ∣ M → Nonempty (GKer M N δ Mc)

/-! ## the critical equations -/

/-- a fine configuration: the scalar field, its partner (the complex conjugate at real points), the angles of the links. -/
@[ext] structure FF (M N : ℕ) where
  ψ : Sc M N
  ψ' : Sc M N
  α : Bf M N

/-- the residual of the average, and the phases times the field that enter the current. -/
def eqS [LamR] (h : ℕ) (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) (ζ : Sc M h) (x : Si (side M N)) : ℂ :=
  lapA α ψ x + (pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) * (Complex.exp (-Complex.I * th N h α x) * (mea N h α ψ (prj N h x) - ζ (prj N h x))) + 4 * lamR * (ψ' x * ψ x - (x₀ : ℂ) ^ 2) * ψ x

/-- the current: the derivative of the kinetic energy by the angles, and the derivative of the exponent of the composed kernel. -/
def curJ (h : ℕ) (F : FF M N) (ζ ζ' : Sc M h) (e : Bo (side M N)) : ℂ :=
  1 / (2 * Complex.I) * (F.ψ' e.1 * Complex.exp (Complex.I * F.α e) * F.ψ (e.1 + ev _ e.2) - F.ψ e.1 * Complex.exp (-Complex.I * F.α e) * F.ψ' (e.1 + ev _ e.2)) +
    (pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) / (2 * Complex.I) * ∑ x, th N h (Pi.single e 1) x *
      ((ζ' (prj N h x) - mea N h (-F.α) F.ψ' (prj N h x)) * Complex.exp (Complex.I * th N h F.α x) * F.ψ x - (ζ (prj N h x) - mea N h F.α F.ψ (prj N h x)) * Complex.exp (-Complex.I * th N h F.α x) * F.ψ' x)

variable {δ Mc : ℝ}

/-- `H_h B`, and the operator `𝒟` of [BIJ85] (4.4.4) in the units of the finest lattice: `∑_{h < i ≤ N} 5^(-(N-i)) H_i C_i H_iᵀ`. -/
def GKer.HH (K : GKer M N δ Mc) (h : ℕ) (B : Bf M h) (b : Bo (side M N)) : ℂ := ∑ e, (K.H h b e : ℂ) * B e
def GKer.DD (K : GKer M N δ Mc) (h : ℕ) (J : Bf M N) (b : Bo (side M N)) : ℂ :=
  ∑ i ∈ Ioc h N, ((1 / 5 : ℝ) ^ (N - i) : ℝ) * K.HH i (fun e => ∑ e', (K.C i e e' : ℂ) * ∑ b', (K.H i b' e' : ℂ) * J b') b

/-- **the critical equations of the height `h`**: the equations of the scalar field and of its partner for the data `ζ, ζ'`, and the angles in the Landau form with the data `a = Qb α`. For `h = N` the data are the fields. -/
structure Crit [LamR] (K : GKer M N δ Mc) (h : ℕ) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (a : Bf M h) : Prop where
  avg : Qb N h F.α = a
  top : h = N → ∀ x, ζ (prj N h x) = F.ψ x ∧ ζ' (prj N h x) = F.ψ' x
  sca : h < N → ∀ x, eqS h x₀ F.α F.ψ F.ψ' ζ x = 0 ∧ eqS h x₀ (-F.α) F.ψ' F.ψ ζ' x = 0
  lnd : ∀ b, F.α b = K.HH h a b - K.DD h (curJ h F ζ ζ') b

/-! ## families -/

/-- the systems of the height `h`: rate `g` for the distance in units of the height `h`. -/
def SysH (N h : ℕ) (g : ℝ) (s : Sys (Si (side M N))) : Prop := s.Lip NewLeanP5.dT 1 (g * (1 / 5 : ℝ) ^ (N - h))

/-- the bounds of a family of fine configurations at the height `h`: `c 5^(-κ)` for the fields, `c 25^(-κ)` for the first differences, in the norms of the points. -/
structure FBd (N h : ℕ) (s : Sys (Si (side M N))) (F : s.Om → FF M N) (c : ℝ) : Prop where
  ψ_le : ∀ x, s.NB x (fun ω => (F ω).ψ x) (c * (1 / 5 : ℝ) ^ (N - h))
  ψ'_le : ∀ x, s.NB x (fun ω => (F ω).ψ' x) (c * (1 / 5 : ℝ) ^ (N - h))
  dψ_le : ∀ b : Bo (side M N), s.NB b.1 (fun ω => dif (F ω).α (F ω).ψ b) (c * (1 / 25 : ℝ) ^ (N - h))
  dψ'_le : ∀ b : Bo (side M N), s.NB b.1 (fun ω => dif (-(F ω).α) (F ω).ψ' b) (c * (1 / 25 : ℝ) ^ (N - h))
  α_le : ∀ b : Bo (side M N), s.NB b.1 (fun ω => (F ω).α b) (c * (1 / 5 : ℝ) ^ (N - h))
  dα_le : ∀ (b : Bo (side M N)) ν, s.NB b.1 (fun ω => (F ω).α (b.1 + ev _ ν, b.2) - (F ω).α b) (c * (1 / 25 : ℝ) ^ (N - h))

/-- the bounds of data on the lattice of height `h`, in the norms of all fine points over the site. -/
structure DBd (N h : ℕ) (s : Sys (Si (side M N))) (ζ ζ' : s.Om → Sc M h) (a : s.Om → Bf M h) (τ : ℝ) : Prop where
  ζ_le : ∀ x, s.NB x (fun ω => ζ ω (prj N h x)) (τ * (1 / 5 : ℝ) ^ (N - h))
  ζ'_le : ∀ x, s.NB x (fun ω => ζ' ω (prj N h x)) (τ * (1 / 5 : ℝ) ^ (N - h))
  a_le : ∀ x μ, s.NB x (fun ω => a ω (prj N h x, μ)) (τ * (1 / 5 : ℝ) ^ (N - h))

/-- real points. -/
def FF.Real (F : FF M N) : Prop := (∀ x, F.ψ' x = (starRingEnd ℂ) (F.ψ x)) ∧ ∀ b, (F.α b).im = 0
def DReal {h : ℕ} (ζ ζ' : Sc M h) (a : Bf M h) : Prop := (∀ y, ζ' y = (starRingEnd ℂ) (ζ y)) ∧ ∀ b, (a b).im = 0

/-- the trivial system: numbers. -/
def SysPt (Q : Type) : Sys Q := ⟨Empty, inferInstance, fun _ => Unit, fun _ _ => 1, fun _ => rfl, fun _ _ => le_refl 1, fun _ _ _ _ => le_refl 1, fun _ _ _ => by norm_num⟩

end

end PaperLean
