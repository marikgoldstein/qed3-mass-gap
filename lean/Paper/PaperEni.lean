import PaperMini
import PaperStepW

/-!
# The energy, the fluctuations of one step, the densities of all steps, as functions of a fine configuration

Everything without removed regions is a function of the fine configuration `F` (module `PaperFine`, units of the finest lattice): the data of every height are read off from `F` (`dat`), the local energy of the height `h` at a cube `q`
is a sum over the fine sites and the residuals under `q` (`mE`), a displacement of the data of the height `h+1` gives a new critical configuration (`dsp`), and the density of the step from the height `h+1` to the height `h` at
a cube is the function `densF` of the integrand (`wgF`). So the interactions of all heights are defined by recursion from the finest level (`Par.flow` in `PaperLoci`); no integral over configurations occurs here.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M N : ℕ} [NeZero M]

/-! ## holomorphic dependence of the minimiser -/

/-- **The minimiser depends holomorphically on its data**: if the data of a family of solutions with bounds `c₀/2` are holomorphic on an open set, so are the solutions. -/
def MinHol [LamR] (δ Mc : ℝ) (k : MinC) : Prop := ∀ (M N h : ℕ) [NeZero M], 2 * k.M₁ ∣ M → h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ), 0 ≤ x₀ → x₀ * 5 ^ (N - h) ≤ k.c₂ →
  ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → FF M N) (ζ ζ' : (Fin n → ℂ) → Sc M h) (a : (Fin n → ℂ) → Bf M h), IsOpen U →
    (∀ z ∈ U, Crit K h x₀ (F z) (ζ z) (ζ' z) (a z) ∧ FBd N h (SysPt _) (fun _ => F z) (k.c₀ / 2)) →
    (∀ y, DifferentiableOn ℂ (fun z => ζ z y) U ∧ DifferentiableOn ℂ (fun z => ζ' z y) U) → (∀ b, DifferentiableOn ℂ (fun z => a z b) U) →
      (∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) ∧ ∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U

/-! ## the data of a configuration, the energy -/

/-- the solution of the critical equations with given data, in the ball `c₀` (`0` if there is none). -/
def solv [LamR] {δ Mc : ℝ} (K : GKer M N δ Mc) (h : ℕ) (x₀ c₀ : ℝ) (ζ ζ' : Sc M h) (a : Bf M h) : FF M N :=
  if hh : ∃ F : FF M N, Crit K h x₀ F ζ ζ' a ∧ FBd N h (SysPt _) (fun _ => F) c₀ then Classical.choose hh else ⟨0, 0, 0⟩

/-- the scalar data of the height `h` of a configuration, read off from the scalar equation: the composed mean of `ψ + (25^κ/a_κ) (-Δ_α ψ + 4 lamR (ψ'ψ - x₀²)ψ)`. For `h = N` it is `ψ`. -/
def dat [LamR] (N h : ℕ) (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) : Sc M h :=
  mea N h α fun x => ψ x + ((25 : ℝ) ^ (N - h) / pin (N - h) : ℝ) * (lapA α ψ x + 4 * lamR * (ψ' x * ψ x - (x₀ : ℂ) ^ 2) * ψ x)
def FF.dat [LamR] (F : FF M N) (h : ℕ) (x₀ : ℝ) : Sc M h := PaperLean.dat N h x₀ F.α F.ψ F.ψ'
def FF.dat' [LamR] (F : FF M N) (h : ℕ) (x₀ : ℝ) : Sc M h := PaperLean.dat N h x₀ (-F.α) F.ψ' F.ψ

/-- the energy density at a fine site: kinetic energy and curvature energy of the bonds and plaquettes that start there, and the potential. -/
def enD [LamR] (x₀ : ℝ) (F : FF M N) (x : Si (side M N)) : ℂ :=
  1 / 2 * ∑ μ : Fin 3, dif F.α F.ψ (x, μ) * dif (-F.α) F.ψ' (x, μ) + lamR * (F.ψ' x * F.ψ x - (x₀ : ℂ) ^ 2) ^ 2 + 1 / 2 * ∑ p ∈ univ.filter (fun p : Pl (side M N) => p.1 = x), cur F.α p ^ 2

/-- the exponent of the kernel of the step from the height `i+1` to the height `i`, at the site `y`, for the data `ζ` of the height `i` and `ζ₁` of the height `i+1`. -/
def kerE (N i : ℕ) (α : Bf M N) (ζ₁ ζ₁' : Sc M (i + 1)) (ζ ζ' : Sc M i) (y : Si (side M i)) : ℂ := (5 : ℂ) ^ (N - i) * (rsd N i α ζ₁ ζ y * rsd N i (-α) ζ₁' ζ' y)

/-- **the local energy** of the height `h` at the cube `q` (times `e₀²`): the finest action over the fine sites under `q`, and the exponents of the kernels of all steps above the height `h` at the sites under `q`. -/
def mE [LamR] (h : ℕ) (x₀ : ℝ) (F : FF M N) (q : Si (side M h)) : ℂ :=
  ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = q), enD x₀ F x +
    ∑ i ∈ Ico h N, ∑ y ∈ univ.filter (fun y : Si (side M i) => prj i h y = q), kerE N i F.α (F.dat (i + 1) x₀) (F.dat' (i + 1) x₀) (F.dat i x₀) (F.dat' i x₀) y

/-- the energy of the height `h` is the energy of the height `h+1` and the exponent of one kernel. -/
def EngRec [LamR] : Prop := ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (x₀ : ℝ) (F : FF M N) (q : Si (side M h)),
  mE h x₀ F q = ∑ t : Offs, mE (h + 1) x₀ F (pt (n := side M h) q t) + kerE N h F.α (F.dat (h + 1) x₀) (F.dat' (h + 1) x₀) (F.dat h x₀) (F.dat' h x₀) q

/-- the data of a critical configuration are its data, at all finer heights too. -/
def DatEq [LamR] : Prop := ∀ (δ Mc : ℝ) (M N h : ℕ) [NeZero M], h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (a : Bf M h), Crit K h x₀ F ζ ζ' a →
  F.dat h x₀ = ζ ∧ F.dat' h x₀ = ζ' ∧ ∀ i, h ≤ i → i ≤ N → Crit K i x₀ F (F.dat i x₀) (F.dat' i x₀) (Qb N i F.α)

/-! ## the coordinates of the fluctuations of one step -/

/-- the reference bond of the face of a coarse bond: last site of the block in the direction of the bond, the other offsets 0. -/
def fcB (n : ℕ) : Set (Bo (5 * n)) := {b | (off b.1 b.2 : ℕ) = 4 ∧ ∀ i, i ≠ b.2 → (off b.1 i : ℕ) = 0}

/-- the free bonds: not in a block tree and not a reference bond. -/
def frB (n : ℕ) : Type := {b : Bo (5 * n) // b ∉ treeB n ∧ b ∉ fcB n}
instance (n : ℕ) [NeZero n] : Fintype (frB n) := by unfold frB; infer_instance

/-- the reference bond of the face of `b`. -/
def refB {n : ℕ} (b : Bo (5 * n)) : Bo (5 * n) := (pt (bl b.1) fun i => if i = b.2 then 4 else 0, b.2)

/-- a bond field from its values at the free bonds. Inside the blocks the value is the label; on the 25 bonds of a face the label is the value RELATIVE to the reference bond of the face, and a common value for the whole face makes the average `0` (a face has the weight `1/5` in the average). So a face
    whose labels are fixed moves only by a common value: this is what the raw links of a step do (`fib`). -/
def extB {n : ℕ} (y : frB n → ℂ) (b : Bo (5 * n)) : ℂ :=
  let A0 : Bo (5 * n) → ℂ := fun b => if hb : b ∉ treeB n ∧ b ∉ fcB n then y ⟨b, hb⟩ else 0
  if (off b.1 b.2 : ℕ) = 4 then A0 b - 5 * qbar A0 (bl b.1, b.2) else A0 b

/-- the labels of a step: two real numbers for every fine site, one for every free bond; the cube of a label is its site. -/
abbrev Lb (n : ℕ) := (Si (5 * n) × Fin 2) ⊕ frB n
def cbL {n : ℕ} : Lb n → Si (5 * n)
  | Sum.inl p => p.1
  | Sum.inr b => b.1.1

/-- the displacements of the scalar data, of its partner, of the angles, for complex values of the labels. -/
def dsZ {n : ℕ} (ε : ℝ) (y : Lb n → ℂ) (x : Si (5 * n)) : ℂ := ε * (y (Sum.inl (x, 0)) + Complex.I * y (Sum.inl (x, 1)))
def dsZ' {n : ℕ} (ε : ℝ) (y : Lb n → ℂ) (x : Si (5 * n)) : ℂ := ε * (y (Sum.inl (x, 0)) - Complex.I * y (Sum.inl (x, 1)))
def dsB {n : ℕ} (ε : ℝ) (y : Lb n → ℂ) (b : Bo (5 * n)) : ℂ := ε * extB (fun b => y (Sum.inr b)) b

/-- the coordinates: the fields `extB y` are exactly the bond fields that vanish on the trees and have average 0; the label of a face bond is its value minus the value at the reference bond. -/
def FlucCoord : Prop := ∀ (n : ℕ) [NeZero n],
  (∀ y : frB n → ℂ, qbar (extB y) = 0 ∧ (∀ b ∈ treeB n, extB y b = 0) ∧ ∀ b : frB n, y b = extB y b.1 - if (off b.1.1 b.1.2 : ℕ) = 4 then extB y (refB b.1) else 0) ∧
  (∀ A : Bo (5 * n) → ℂ, qbar A = 0 → (∀ b ∈ treeB n, A b = 0) → A = extB fun b => A b.1 - if (off b.1.1 b.1.2 : ℕ) = 4 then A (refB b.1) else 0) ∧
  (∀ (y : frB n → ℂ) (P : ℝ), (∀ b, ‖y b‖ ≤ P) → ∀ b, ‖extB y b‖ ≤ 6 * P) ∧
  (∀ y : frB n → ℂ, ∑ b, ‖y b‖ ^ 2 ≤ 50 * ∑ b, ‖extB y b‖ ^ 2) ∧
  ∀ x : Si (5 * n), 2 ≤ (univ.filter fun u : Lb n => cbL u = x).card ∧ (univ.filter fun u : Lb n => cbL u = x).card ≤ 5

/-! ## the integrand and the densities of one step -/

/-- the constants of the model in finest units: `e₀` the coupling, `x₀ = e₀ ρ₀`, the counterterm `μ₀`; the thresholds `P h` of the windows of the step from the height `h+1` to `h`; `K, c₀` for the minimiser. -/
structure Par (M N : ℕ) [NeZero M] where
  δ : ℝ
  Mc : ℝ
  K : GKer M N δ Mc
  c₀ : ℝ
  e₀ : ℝ
  x₀ : ℝ
  chi : ℕ → ℝ → ℝ

variable (p : Par M N)

/-- the size of a label of the height `h+1` in the data: `ε = e₀ 5^(-κ/2) = 5^(-κ) e_κ`, `κ = N - (h+1)`, for the scalar data and for the angles alike (`ζ = ε z`, and the link `exp(i e_κ A)` has in finest units the mean angle `ε A`). -/
def Par.ep (h : ℕ) : ℝ := p.e₀ * (Real.sqrt 5)⁻¹ ^ (N - (h + 1))

/-- the critical configuration of the height `h+1` whose data are those of `F`, displaced by the labels `y`. -/
def Par.dsp [LamR] (h : ℕ) (F : FF M N) (y : Lb (side M h) → ℂ) : FF M N :=
  solv p.K (h + 1) p.x₀ p.c₀ (fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) y x) (fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) y x)
    (fun b => Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) y b)

/-- the exponent of the step at the displacement `y` around `F`, for interactions `W` of the height `h+1`: energy, kernel of the step, interactions. -/
def Par.actS [LamR] (h : ℕ) (W : Si (side M (h + 1)) → FF M N → ℂ) (F : FF M N) (y : Lb (side M h) → ℂ) : ℂ :=
  ((p.e₀ ^ 2)⁻¹ : ℝ) * (∑ q, mE (h + 1) p.x₀ (p.dsp h F y) q + ∑ q, kerE N h F.α ((p.dsp h F y).dat (h + 1) p.x₀) ((p.dsp h F y).dat' (h + 1) p.x₀) (F.dat h p.x₀) (F.dat' h p.x₀) q) + ∑ q, W q (p.dsp h F y)

/-- the window of a site: the scalar displacement and the free bonds that start there. -/
def Par.win (h : ℕ) (x : Si (side M (h + 1))) (y : Lb (side M h) → ℝ) : ℝ :=
  p.chi h (Real.sqrt (y (Sum.inl (x, 0)) ^ 2 + y (Sum.inl (x, 1)) ^ 2)) * ∏ b : frB (side M h), if b.1.1 = x then p.chi h |y (Sum.inr b)| else 1

/-- the integrand of the step around `F`, normalised at `y = 0`. -/
def Par.wgF [LamR] (h : ℕ) (W : Si (side M (h + 1)) → FF M N → ℂ) (F : FF M N) (y : Lb (side M h) → ℝ) : ℂ :=
  ((∏ x, p.win h x y : ℝ) : ℂ) * Complex.exp (-(p.actS h W F (fun u => (y u : ℂ)) - p.actS h W F 0))

/-- the density of an integrand at a cube, by the mass formula (`SDat.dens` as a function of the integrand). -/
def densF {Q L : Type} [Fintype L] (cb : L → Q) (w : (L → ℝ) → ℂ) (q : Q) : ℂ :=
  1 / 2 * ∫ t in Set.Ioi (0 : ℝ), ((((univ.filter fun u => cb u = q).card : ℝ) / (1 + t) : ℝ) : ℂ) -
    (∫ y : L → ℝ, ((∑ u ∈ univ.filter (fun u => cb u = q), y u ^ 2 : ℝ) : ℂ) * (w y * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ)))) / ∫ y : L → ℝ, w y * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ))

/-- `SDat.dens` is `densF` of the integrand. -/
def DensEq : Prop := ∀ {Q L : Type} [Fintype Q] [Fintype L] (s : Sys Q) (x : SDat s L) (cb : L → Q) (q : Q) (ω : s.Om), x.dens cb q ω = densF cb (fun y => x.wgt 0 y ω) q

/-- the vacuum: `|ψ| = x₀` constant, no angles. -/
def Par.vac : FF M N := ⟨fun _ => (p.x₀ : ℂ), fun _ => (p.x₀ : ℂ), fun _ => 0⟩

end

end PaperLean
