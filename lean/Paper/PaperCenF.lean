import PaperCoo
import PaperLoci
import PaperStrc

/-!
# The centre of a step (localised minimiser) and the configurations of a step (the folding map reflects at bonds, so that it has a 1-Lipschitz lift to the fine lattice)

For a configuration `y` of the lattice of height `h` and a site `y₀` the field `y`, in the radial gauge of the ball of radius `s` around `y₀`, is folded onto the torus; the critical configuration `F` with these data gives the LABELS of the centre over the block of `y₀`: a complex number `zc x`
for every site and an angle `tc b` for every free bond (relative to the reference bond on a face). No correction on the faces is needed: labels determine links with the exact average. A configuration of the step is given by held labels and by the labels of the centre plus the fluctuation.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-! ## radial gauge and folding -/

/-- the product of the links along the straight run of `|t|` bonds from `x` in the direction `μ` (backwards for `t < 0`). -/
def runZ {n : ℕ} (v : Bo n → Circle) (x : Si n) (μ : Fin 3) (t : ℤ) : Circle :=
  if 0 ≤ t then ∏ j ∈ range t.toNat, v (x + j • ev n μ, μ) else ∏ j ∈ range (-t).toNat, (v (x - (j + 1) • ev n μ, μ))⁻¹

/-- the transport from `y₀` to `x` along the path in the directions 3, 2, 1, the short way around the torus: the gauge function of the radial gauge. -/
def radG {n : ℕ} (v : Bo n → Circle) (y₀ x : Si n) : Circle :=
  let t : Fin 3 → ℤ := fun i => (x i - y₀ i).valMinAbs
  runZ v y₀ 2 (t 2) * runZ v (y₀ + t 2 • ev n 2) 1 (t 1) * runZ v (y₀ + t 2 • ev n 2 + t 1 • ev n 1) 0 (t 0)

/-- the folding map of the circle with `n` points onto the interval `[-s, s]`: the identity on the interval, constant `s` outside it, and back to `-s` with slope `-1` before the interval is reached again (`4 s + 4 ≤ n`). It reflects at bonds: the values are `…, -s+1, -s, -s, -s+1, …`, the bond between the two sites with the value `-s` is mapped to a point. -/
def foldZ (n s : ℕ) (a : ZMod n) : ℤ :=
  if a.val ≤ s then a.val else if a.val + 3 * s + 1 ≤ n then s else if a.val + s < n then (n : ℤ) - 2 * s - 1 - a.val else (a.val : ℤ) - n

/-- the folding map of the torus onto the ball of radius `s` around `y₀`. -/
def fold {n : ℕ} (s : ℕ) (y₀ x : Si n) : Si n := fun i => y₀ i + ((foldZ n s (x i - y₀ i) : ℤ) : ZMod n)

/-- the angle of the folded links: of the link at the image of the bond, with its orientation; `0` if the bond is mapped to a point. -/
def foldA {n : ℕ} (s : ℕ) (y₀ : Si n) (v : Bo n → Circle) (b : Bo n) : ℝ :=
  let f₀ := foldZ n s (b.1 b.2 - y₀ b.2)
  let f₁ := foldZ n s (b.1 b.2 + 1 - y₀ b.2)
  if f₁ = f₀ + 1 then Complex.arg (v (fold s y₀ b.1, b.2)) else if f₀ = f₁ + 1 then -Complex.arg (v (fold s y₀ (b.1 + ev n b.2), b.2)) else 0

/-- **Folding keeps regularity**: neighbours go to neighbours or to one point, plaquettes to plaquettes, bonds or points; the folded field has the values of the field in the ball, its covariant differences are differences of the field at bonds of the ball or 0, the sum of its angles around a plaquette is up to sign the sum of the angles around a plaquette of the
    ball or 0; on the ball nothing changes. -/
def FoldLaw : Prop := ∀ (n s : ℕ) [NeZero n], 4 * s + 4 ≤ n → 1 ≤ s → ∀ (y₀ : Si n),
  (∀ x, NewLeanP5.dT (fold s y₀ x) y₀ ≤ s) ∧ (∀ x, NewLeanP5.dT x y₀ ≤ s → fold s y₀ x = x) ∧ (∀ x x', NewLeanP5.dT (fold s y₀ x) (fold s y₀ x') ≤ NewLeanP5.dT x x') ∧
  (∀ v : Bo n → Circle, (∀ b, NewLeanP5.dT b.1 y₀ ≤ s → NewLeanP5.dT (b.1 + ev n b.2) y₀ ≤ s → foldA s y₀ v b = Complex.arg (v b)) ∧
    (∀ b, ∃ b', (foldA s y₀ v b = 0 ∨ |foldA s y₀ v b| = |Complex.arg (v b')|) ∧ NewLeanP5.dT b'.1 y₀ ≤ s ∧ NewLeanP5.dT (b'.1 + ev n b'.2) y₀ ≤ s)) ∧
  ∀ (v v' : Bo n → Circle), (∀ b, NewLeanP5.dT b.1 y₀ ≤ s → NewLeanP5.dT (b.1 + ev n b.2) y₀ ≤ s → v b = v' b) → foldA s y₀ v = foldA s y₀ v'

/-- **The fine lift of the folding map**: a map of the finest lattice that is 1-Lipschitz, lies over the folding map of the height `i`, and is the identity over the ball. (A reversed block is traversed backwards; the last block of the constant part runs backwards through the block `s`.) So the system that is folded with it has the same rate. -/
def FineFold : Prop := ∀ (M N i s : ℕ) [NeZero M], i ≤ N → 4 * s + 4 ≤ side M i → 1 ≤ s → ∀ y₀ : Si (side M i), ∃ f : Si (side M N) → Si (side M N),
  (∀ x x', NewLeanP5.dT (f x) (f x') ≤ NewLeanP5.dT x x') ∧ (∀ x, prj N i (f x) = fold s y₀ (prj N i x)) ∧ ∀ x, NewLeanP5.dT (prj N i x) y₀ ≤ s → f x = x

/-- **The radial gauge**: gauge transformation by `radG` makes the links along the paths 1; under a gauge function `lam` of the configuration it changes to `lam y₀ * radG * lam⁻¹`; small angles around plaquettes of the ball give small links: at distance `≤ s` of `y₀` the angle is at most `2 s` times the largest one of a plaquette. -/
def RadLaw : Prop := ∀ (n : ℕ) [NeZero n] (v : Bo n → Circle) (y₀ : Si n),
  (∀ lam : Si n → Circle, ∀ x, radG (guC lam v) y₀ x = lam y₀ * radG v y₀ x * (lam x)⁻¹) ∧ radG v y₀ y₀ = 1 ∧
  ∀ (s : ℕ) (Ω : ℝ), 4 * s + 4 ≤ n → 0 ≤ Ω → 2 * (s : ℝ) * Ω ≤ 1 → (∀ p : Pl n, (∀ i j : Fin 2, NewLeanP5.dT (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) y₀ ≤ s) → |Complex.arg (plaqU (cl v) p)| ≤ Ω) →
    ∀ b : Bo n, NewLeanP5.dT b.1 y₀ ≤ s → NewLeanP5.dT (b.1 + ev n b.2) y₀ ≤ s → |Complex.arg (guC (radG v y₀) v b)| ≤ 2 * s * Ω

variable {M N : ℕ} [NeZero M]

/-! ## the centre -/

/-- the size of a unit of the scalar field of height `h` in finest units: `e₀ 5^(-κ/2)`, `κ = N - h`; so `ζ = ε z`. (`Par.ep h` is this number for the height `h+1`.) -/
def Par.eps (p : Par M N) (h : ℕ) : ℝ := p.e₀ * (Real.sqrt 5)⁻¹ ^ (N - h)

/-- the folded data around `y₀`: the scalar field in the radial gauge, times `ε`, and the angles, in finest units. -/
def Par.fz (p : Par M N) (h s : ℕ) (y : Yy (side M h)) (y₀ : Si (side M h)) : Sc M h := fun x => (p.eps h : ℂ) * ((radG y.2 y₀ (fold s y₀ x) : Circle) : ℂ) * y.1 (fold s y₀ x)
def Par.fa (_p : Par M N) (h s : ℕ) (y : Yy (side M h)) (y₀ : Si (side M h)) : Bf M h := fun b => (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (guC (radG y.2 y₀) y.2) b : ℝ) : ℂ)

/-- the data are small (regular): `c₇` is an absolute constant. -/
def Par.Rgl (p : Par M N) (h s : ℕ) (c₇ : ℝ) (y : Yy (side M h)) (y₀ : Si (side M h)) : Prop :=
  (∀ x, ‖p.fz h s y y₀ x‖ ≤ c₇ * (1 / 5 : ℝ) ^ (N - h)) ∧ ∀ b, ‖p.fa h s y y₀ b‖ ≤ c₇ * (1 / 5 : ℝ) ^ (N - h)

/-- the critical configuration of the folded data. -/
def Par.cF [LamR] (p : Par M N) (h s : ℕ) (y : Yy (side M h)) (y₀ : Si (side M h)) : FF M N :=
  solv p.K h p.x₀ p.c₀ (p.fz h s y y₀) (fun x => (starRingEnd ℂ) (p.fz h s y y₀ x)) (p.fa h s y y₀)

/-- **the labels of the centre** over the block of a site: the scalar field of the height `h+1` in the axial gauge of the block, and the angles of the free bonds, relative to the reference bond on a face; `0` where the data are not regular. -/
def Par.zc [LamR] (p : Par M N) (h s : ℕ) (c₇ : ℝ) (y : Yy (side M h)) (x : Si (side M (h + 1))) : ℂ :=
  let F := p.cF h s y (bl (n := side M h) x)
  if p.Rgl h s c₇ y (bl (n := side M h) x) then ((p.ep h)⁻¹ : ℝ) * Complex.exp (Complex.I * phs N h F.α x) * F.dat (h + 1) p.x₀ x else 0
def axA (N h : ℕ) (α : Bf M N) (b : Bo (side M (h + 1))) : ℝ := ((5 : ℂ) ^ (N - (h + 1)) * Qb N (h + 1) α b + phs N h α b.1 - phs N h α (b.1 + ev _ b.2)).re
def Par.tc [LamR] (p : Par M N) (h s : ℕ) (c₇ : ℝ) (y : Yy (side M h)) (b : frB (side M h)) : ℝ :=
  let F := p.cF h s y (bl b.1.1)
  if p.Rgl h s c₇ y (bl b.1.1) then axA N h F.α b.1 - (if (off b.1.1 b.1.2 : ℕ) = 4 then axA N h F.α (refB b.1) else 0) else 0

/-! ## the configurations of a step -/

/-- held labels of all steps: for the step from the height `h+1` to `h` a complex number for every site and an angle for every free bond of the height `h+1`; only the values at held sites and at the free bonds that start there are read. -/
abbrev Wd (M : ℕ) := ∀ h : ℕ, (Si (side M (h + 1)) → ℂ) × (frB (side M h) → ℝ)

/-- **the configuration of the height `h+1`** over `y`, with the held set `H`, the held labels `w` and the fluctuation `l` of the live labels. -/
def Par.cnf [LamR] (p : Par M N) (h s : ℕ) (c₇ : ℝ) (H : Finset (Si (side M (h + 1)))) (w : Wd M) (y : Yy (side M h)) (l : Lb (side M h) → ℝ) : Yy (side M (h + 1)) :=
  (fun x => if x ∈ H then (w h).1 x else p.zc h s c₇ y x + ((l (Sum.inl (x, 0)) : ℂ) + Complex.I * (l (Sum.inl (x, 1)) : ℂ)),
    fib y.2 (lnk fun b => if b.1.1 ∈ H then (w h).2 b else p.tc h s c₇ y b + p.ek h * l (Sum.inr b)))

/-- the hypotheses under which the centre is used: the constants of Lemma 6.3 and small regular data. -/
structure Par.CenOK [LamR] (p : Par M N) (δ Mc : ℝ) (k : MinC) (h s : ℕ) (c₇ : ℝ) : Prop where
  hδ : p.δ = δ
  hMc : p.Mc = Mc
  hc₀ : p.c₀ = k.c₀
  e_pos : 0 < p.e₀
  x_nonneg : 0 ≤ p.x₀
  x_le : p.x₀ * 5 ^ (N - h) ≤ k.c₂
  div : 2 * k.M₁ ∣ M
  s_pos : 1 ≤ s
  s_le : 4 * s + 4 ≤ side M h
  c_pos : 0 < c₇
  c_le : c₇ ≤ k.c₂

/-- **Covariance of the critical configuration of the folded data**, at every height: under a gauge function `lam` it is multiplied by the constant phase `lam y₀`; the angles do not change. (Without a solution in the ball both sides are 0.) -/
def CenCov [LamR] : Prop := ∀ (δ Mc g : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < g → g ≤ 1 → MinF1 δ Mc g k → ∀ (M N h s : ℕ) [NeZero M], h ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - h) ≤ k.c₂ → 2 * k.M₁ ∣ M → 4 * s + 4 ≤ side M h → 1 ≤ s →
  ∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)) (y₀ : Si (side M h)), p.cF h s (gY lam y) y₀ = ⟨fun x => (lam y₀ : ℂ) * (p.cF h s y y₀).ψ x, fun x => (starRingEnd ℂ) (lam y₀ : ℂ) * (p.cF h s y y₀).ψ' x, (p.cF h s y y₀).α⟩

/-- **Laws of the centre.** Under a gauge function `lam` of the lattice of height `h` the scalar labels are multiplied by `lam` of the block, the angles do not change; the labels over the block of `y₀` read `y` only at sites and bonds of the ball of radius `s` around `y₀`; they are measurable functions of `y`; the angles are small. -/
def CenLaw [LamR] : Prop := ∀ (δ Mc g : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < g → g ≤ 1 → MinF1 δ Mc g k → MinHol δ Mc k → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M N h s : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (c₇ : ℝ), p.CenOK δ Mc k h s c₇ →
  (∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)), (∀ y₀, p.Rgl h s c₇ (gY lam y) y₀ ↔ p.Rgl h s c₇ y y₀) ∧ (∀ x, p.zc h s c₇ (gY lam y) x = (lam (bl (n := side M h) x) : ℂ) * p.zc h s c₇ y x) ∧ ∀ b, p.tc h s c₇ (gY lam y) b = p.tc h s c₇ y b) ∧
  (∀ (y y' : Yy (side M h)) (y₀ : Si (side M h)), (∀ x, NewLeanP5.dT x y₀ ≤ s → y.1 x = y'.1 x) → (∀ b : Bo (side M h), NewLeanP5.dT b.1 y₀ ≤ s → NewLeanP5.dT (b.1 + ev _ b.2) y₀ ≤ s → y.2 b = y'.2 b) →
    (p.Rgl h s c₇ y y₀ ↔ p.Rgl h s c₇ y' y₀) ∧ (∀ x, bl (n := side M h) x = y₀ → p.zc h s c₇ y x = p.zc h s c₇ y' x) ∧ ∀ b : frB (side M h), bl b.1.1 = y₀ → p.tc h s c₇ y b = p.tc h s c₇ y' b) ∧
  (∀ x, Measurable fun y => p.zc h s c₇ y x) ∧ (∀ b, Measurable fun y => p.tc h s c₇ y b) ∧ (∀ y₀, MeasurableSet {y | p.Rgl h s c₇ y y₀}) ∧
  ∀ y b, |p.tc h s c₇ y b| ≤ C * c₇

end

end PaperLean
