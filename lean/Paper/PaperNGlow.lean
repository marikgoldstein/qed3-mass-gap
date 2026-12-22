import PaperNGv
import PaperMain

/-!
# The lower layer of `KapX0V`, local version

The densities `dnn σ` are SIGNED (`Geo.Theta` has a factor `-(1 - χ)` for every leader). So the local analysis is done in the
positive measure `ν* ∝ exp(-λ Σ_z h_z) |dnn|`, `h_z = f̂_z⁴ - 6 q f̂_z²`, `λ = exp(-l²/2)`, and compared with the true measure ONCE, by
Jensen's inequality. `q` is the second moment of `X₀`.

REGIME, and what fixes the numbers. `l = P.LL 0` (large, chosen last), `E₀ = exp(-l) = P.p.eh 0`, window `Pw = l⁴`, `M ≥ exp l`. Radii around the
plaquette `z`, in unit cubes: no component within `rA = ⌊l²⌋`; the labels that are integrated by parts lie within `rI = ⌊l²/4⌋`. They only have to be
large multiples of `l` (decay rates `κ'`, `1/Ct` are fixed before `l`, the errors wanted are `exp(-20 l)`) and small powers of `l` (volumes).
`K` is chosen in `TPre` before `l`, with `K γ/200 ≥ 21`, so that the hole-free functions agree with their limits up to `exp(-20 l)`.

PIECES
abstract (no model): `SchwarzLog` (a), `Jen` (b, PROVED: `jen`), `BoxTail` (c), `BoxIBP` (d1), `core_alg` (d2, PROVED), `BulkW` (a, gas only).
model: `CmpT` from them (`CmpOf`); `HEntT` (entries of the form decay), `L3T` (e), `L5T` (f), `CoreT` from them (`CoreOf`); `L7T` (g);
`C1y`, `CoupleT` (h, `CoupleOf`).
PROVED: `kapX0V_of : ExpEx → CmpT → CoreT → L7T → CoupleT → KapX0V`.
Order of the choices: `δ₀` and the class (inside `TPre`: `A, K, cR, η₀, δ₀, Ct`), then `l` (`l₀ ≤ P.LL 0`), then `n`, `M`, `z`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGloc

/-! ## 0. pure statements -/

/-- **one complex variable.** -/
def SchwarzLog : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Polynomial ℂ) (m W : ℝ), 0 ≤ m → 2 ≤ W →
  (∀ w : ℂ, ‖w‖ ≤ W → Real.exp (-m) ≤ ‖S.eval w‖ ∧ ‖S.eval w‖ ≤ Real.exp m) → |Real.log ‖S.eval 1‖ - Real.log ‖S.eval 0‖| ≤ C * m / W

/-- **components change little.** For a class there are `τ` and `C` such that, if every `|S c|` is at least `s₀` and `2 ≤ W ≤ exp(κ₀ s₀/4)`,
    the sum over all families, with the signed densities or with the absolute values times `exp(β |W c|)`, `β ≤ κ₀/8`, is the integral of
    the empty family up to a factor `exp(± C R³/W)`. -/
def BulkW : Prop := ∀ {μ Λ Kd ν κ' Cq κ₀ η : ℝ}, Cls μ Λ ν κ' Cq κ₀ η → ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
  ∀ (R : ℕ) [NeZero R] (K : Comps R) (E : Expo K) (cm : Fin 2 → ℝ), E.Conv → E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm →
    ∀ (s₀ : ℕ) (W : ℝ), (∀ c, s₀ ≤ (K.S c).card) → 2 ≤ W → W ≤ Real.exp (κ₀ * s₀ / 4) →
      0 < (E.intStr ∅).re ∧
      |Real.log ‖∑ σ ∈ K.fam ∅, E.intStr σ‖ - Real.log ‖E.intStr ∅‖| ≤ C * (R : ℝ) ^ 3 / W ∧
      ∀ β : ℝ, 0 ≤ β → β ≤ κ₀ / 8 → |Real.log ‖∑ σ ∈ K.fam ∅, (E.abst β).intStr σ‖ - Real.log ‖E.intStr ∅‖| ≤ C * (R : ℝ) ^ 3 / W

/-- **(b) the Jensen step.** `μ`, `ν` probabilities, `H`, `H'` bounded; if `∫ exp(-lam H) dμ ≤ exp(a) ∫ exp(-lam H') dν`, then the mean of `H` is at
    least the mean of `H'` in the tilted measure `exp(-lam H') ν / norm`, minus `a/lam`. -/
def Jen : Prop := ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (H : Ω → ℝ) (H' : Ω' → ℝ) (B lam a : ℝ), Measurable H → Measurable H' → (∀ x, |H x| ≤ B) → (∀ x, |H' x| ≤ B) → 0 < lam →
  ∫ x, Real.exp (-(lam * H x)) ∂μ ≤ Real.exp a * ∫ x, Real.exp (-(lam * H' x)) ∂ν →
    (∫ x, H' x * Real.exp (-(lam * H' x)) ∂ν) / (∫ x, Real.exp (-(lam * H' x)) ∂ν) - a / lam ≤ ∫ x, H x ∂μ

/-- **(c) the tails of the labels: a weighted radial integration by parts on a box.** `w` : weights in `(0,1]` with `Σ w² ≤ S`; `U` is `C¹` near the box; on the box
    `Σ w_v² x_v ∂_v U ≥ m q - 1`, `q = Σ w_v² x_v²` (floor of the form, small gradient of the rest). Then `∫ q^(k+1) e^(-U) ≤ (S + 2k + 1)/m ∫ q^k e^(-U)`:
    the boundary terms have the good sign. -/
def BoxTail : Prop := ∀ (ι : Type) [Fintype ι] (Pw m S : ℝ) (w : ι → ℝ) (U : (ι → ℝ) → ℝ), 0 < Pw → 0 < m → (∀ v, 0 < w v ∧ w v ≤ 1) → ∑ v, w v ^ 2 ≤ S →
  ContDiffOn ℝ 1 U {x | ∀ v, |x v| < 2 * Pw} →
  (∀ x : ι → ℝ, (∀ v, |x v| ≤ Pw) → m * ∑ v, w v ^ 2 * x v ^ 2 - 1 ≤ ∑ v, w v ^ 2 * x v * fderiv ℝ U x (Pi.single v 1)) →
  ∀ k : ℕ, ∫ x in {x : ι → ℝ | ∀ v, |x v| ≤ Pw}, (∑ v, w v ^ 2 * x v ^ 2) ^ (k + 1) * Real.exp (-U x) ≤
    (S + 2 * k + 1) / m * ∫ x in {x : ι → ℝ | ∀ v, |x v| ≤ Pw}, (∑ v, w v ^ 2 * x v ^ 2) ^ k * Real.exp (-U x)

/-- **(d1) integration by parts along a vector `a` on a box**, with a cutoff `θ` that vanishes near the faces of the coordinates that `a` moves. -/
def BoxIBP : Prop := ∀ (ι : Type) [Fintype ι] (Pw : ℝ) (U G θ : (ι → ℝ) → ℝ) (a : ι → ℝ), 0 < Pw →
  ContDiffOn ℝ 1 U {x | ∀ v, |x v| < 2 * Pw} → ContDiffOn ℝ 1 G {x | ∀ v, |x v| < 2 * Pw} → ContDiff ℝ 1 θ →
  (∀ x v, a v ≠ 0 → 3 / 4 * Pw ≤ |x v| → θ x = 0) →
    ∫ x in {x : ι → ℝ | ∀ v, |x v| ≤ Pw}, θ x * fderiv ℝ G x a * Real.exp (-U x) =
      ∫ x in {x : ι → ℝ | ∀ v, |x v| ≤ Pw}, (θ x * G x * fderiv ℝ U x a - fderiv ℝ θ x a * G x) * Real.exp (-U x)

/-- **(d2) the algebra of L6**, for real numbers. `m2, m4` : second and fourth moment of `f`; `V_j` : the derivatives of the small function along `v`;
    `v2 = E V₂`, `w1 = E V₁²`, `c13 = E V₁V₃`, `v22 = E V₂²`, `w12 = E V₁²V₂`, `w4 = E V₁⁴`, `v4 = E V₄`; `s, vs, ss` : the means of `S_y`, `V₂ S_y`, `S_y²`;
    `D` : the mean of `∂_y V₂`; `B = ⟨y, H y⟩ + E ∂_y² V`. `hvar` : `Var (V₂ + 2 S_y) ≥ 0`. -/
theorem core_alg {a m2 m4 v2 w1 c13 v22 w12 w4 v4 s vs ss D B ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h2 : |m2 - (a - v2 + w1)| ≤ ε) (h4 : |m4 - (3 * a ^ 2 - 6 * a * v2 + 6 * a * w1 - v4 + 4 * c13 + 3 * v22 - 6 * w12 + w4)| ≤ ε)
    (hs : |s| ≤ ε) (hvs : |vs - D| ≤ ε) (hss : |ss - B| ≤ ε) (hw4 : 0 ≤ w4) (hvar : (v2 + 2 * s) ^ 2 ≤ v22 + 4 * vs + 4 * ss) :
    -v4 - 12 * D - 12 * B - (4 * |c13| + 6 * |v2 * w1| + 3 * w1 ^ 2 + 6 * |w12|) - ε * (28 + 12 * |v2| + 6 * |a - v2 + w1|) ≤ m4 - 3 * m2 ^ 2 := by
  obtain ⟨x2, hx2⟩ : ∃ x, x = m2 - (a - v2 + w1) := ⟨_, rfl⟩
  have e2 : m2 = (a - v2 + w1) + x2 := by linarith
  rw [← hx2] at h2
  have a4 := (abs_le.1 h4).1
  have avs := (abs_le.1 hvs).2
  have ass := (abs_le.1 hss).2
  have b1 : -(4 * |c13|) ≤ 4 * c13 := by linarith [neg_abs_le c13]
  have b2 : -(6 * |v2 * w1|) ≤ 6 * (v2 * w1) := by linarith [neg_abs_le (v2 * w1)]
  have b3 : -(6 * |w12|) ≤ -(6 * w12) := by linarith [le_abs_self w12]
  have b4 : -(|v2| * ε) ≤ v2 * s := by
    have h : |v2 * s| ≤ |v2| * ε := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    linarith [neg_abs_le (v2 * s)]
  have b5 : (a - v2 + w1) * x2 ≤ |a - v2 + w1| * ε := by
    have h : |(a - v2 + w1) * x2| ≤ |a - v2 + w1| * ε := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith [le_abs_self ((a - v2 + w1) * x2)]
  have b6 : x2 ^ 2 ≤ ε := by
    have h := pow_le_pow_left₀ (abs_nonneg x2) h2 2
    rw [sq_abs] at h
    nlinarith
  have b7 : 0 ≤ s ^ 2 := sq_nonneg s
  have hv : v2 ^ 2 + 4 * (v2 * s) + 4 * s ^ 2 ≤ v22 + 4 * vs + 4 * ss := by nlinarith
  have e3 : m2 ^ 2 = (a - v2 + w1) ^ 2 + 2 * ((a - v2 + w1) * x2) + x2 ^ 2 := by rw [e2]; ring
  have e4 : (a - v2 + w1) ^ 2 = a ^ 2 - 2 * a * v2 + 2 * a * w1 + v2 ^ 2 - 2 * (v2 * w1) + w1 ^ 2 := by ring
  rw [e3, e4]
  nlinarith

/-- **(b) is proved.** -/
theorem jen : Jen := by
  intro Ω Ω' _ _ μ ν _ _ H H' B lam a hH hH' hB hB' hlam h
  have iH : Integrable H μ := Integrable.of_bound hH.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have bd : ∀ {X : Type} (F : X → ℝ), (∀ x, |F x| ≤ B) → ∀ x, ‖Real.exp (-(lam * F x))‖ ≤ Real.exp (lam * B) := by
    intro X F hF x
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (hF x)).1
    nlinarith
  have iE : Integrable (fun x => Real.exp (-(lam * H x))) μ :=
    Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hH).neg).aestronglyMeasurable _ (Filter.Eventually.of_forall (bd H hB))
  have iE' : Integrable (fun x => Real.exp (-(lam * H' x))) ν :=
    Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hH').neg).aestronglyMeasurable _ (Filter.Eventually.of_forall (bd H' hB'))
  have iHE : Integrable (fun x => H' x * Real.exp (-(lam * H' x))) ν := by
    refine Integrable.of_bound (hH'.mul (Real.measurable_exp.comp (measurable_const.mul hH').neg)).aestronglyMeasurable (B * Real.exp (lam * B)) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul (hB' x) (bd H' hB' x) (norm_nonneg _) ((abs_nonneg _).trans (hB' x))
  set Z := ∫ x, Real.exp (-(lam * H' x)) ∂ν with hZ
  have hZ0 : 0 < Z := integral_exp_pos iE'
  -- `exp(-lam E H) ≤ E exp(-lam H)`
  have j1 : Real.exp (-(lam * ∫ x, H x ∂μ)) ≤ ∫ x, Real.exp (-(lam * H x)) ∂μ := by
    have k : ∀ x, Real.exp (-(lam * ∫ x, H x ∂μ)) * (1 + (-(lam * H x) + lam * ∫ x, H x ∂μ)) ≤ Real.exp (-(lam * H x)) := by
      intro x
      have h1 := Real.add_one_le_exp (-(lam * H x) + lam * ∫ x, H x ∂μ)
      calc _ ≤ Real.exp (-(lam * ∫ x, H x ∂μ)) * Real.exp (-(lam * H x) + lam * ∫ x, H x ∂μ) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(lam * H x)) := by rw [← Real.exp_add]; congr 1; ring
    have i1 : Integrable (fun x => -(lam * H x)) μ := (iH.const_mul lam).neg
    have k2 := integral_mono (((integrable_const (1 : ℝ)).add (i1.add (integrable_const (lam * ∫ x, H x ∂μ)))).const_mul (Real.exp (-(lam * ∫ x, H x ∂μ)))) iE k
    have k3 : ∫ x, Real.exp (-(lam * ∫ x, H x ∂μ)) * (1 + (-(lam * H x) + lam * ∫ x, H x ∂μ)) ∂μ = Real.exp (-(lam * ∫ x, H x ∂μ)) := by
      have e1 : ∫ x, (1 + (-(lam * H x) + lam * ∫ x, H x ∂μ)) ∂μ = 1 := by
        rw [integral_add (f := fun _ => (1 : ℝ)) (g := fun x => -(lam * H x) + lam * ∫ x, H x ∂μ) (integrable_const _) (i1.add (integrable_const _)),
          integral_add (f := fun x => -(lam * H x)) (g := fun _ => lam * ∫ x, H x ∂μ) i1 (integrable_const _), integral_neg, integral_const_mul]
        simp
      rw [integral_const_mul, e1, mul_one]
    rw [← k3]
    exact k2
  -- the mean in the tilted measure
  set m := (∫ x, H' x * Real.exp (-(lam * H' x)) ∂ν) / Z with hm
  have j2 : Z ≤ Real.exp (-(lam * m)) := by
    have k : ∀ x, Real.exp (-(lam * H' x)) * (1 + (lam * H' x - lam * m)) ≤ Real.exp (-(lam * m)) := by
      intro x
      have h1 := Real.add_one_le_exp (lam * H' x - lam * m)
      calc _ ≤ Real.exp (-(lam * H' x)) * Real.exp (lam * H' x - lam * m) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(lam * m)) := by rw [← Real.exp_add]; congr 1; ring
    have e : ∀ x, Real.exp (-(lam * H' x)) * (1 + (lam * H' x - lam * m)) = (1 - lam * m) * Real.exp (-(lam * H' x)) + lam * (H' x * Real.exp (-(lam * H' x))) := fun x => by ring
    have k2 : ∫ x, Real.exp (-(lam * H' x)) * (1 + (lam * H' x - lam * m)) ∂ν ≤ ∫ _x, Real.exp (-(lam * m)) ∂ν := by
      refine integral_mono ?_ (integrable_const _) k
      simp only [e]
      exact (iE'.const_mul _).add (iHE.const_mul _)
    simp only [e] at k2
    rw [integral_add (iE'.const_mul _) (iHE.const_mul _), integral_const_mul, integral_const_mul, integral_const] at k2
    have k4 : ∫ x, H' x * Real.exp (-(lam * H' x)) ∂ν = m * Z := by rw [hm, div_mul_cancel₀ _ hZ0.ne']
    rw [k4, ← hZ] at k2
    simp at k2
    nlinarith
  have j3 : Real.exp (-(lam * ∫ x, H x ∂μ)) ≤ Real.exp (a + -(lam * m)) := by
    rw [Real.exp_add]
    exact j1.trans (h.trans (mul_le_mul_of_nonneg_left j2 (Real.exp_pos a).le))
  have j4 := Real.exp_le_exp.1 j3
  have j5 : lam * (m - a / lam) ≤ lam * ∫ x, H x ∂μ := by
    have : lam * (m - a / lam) = lam * m - a := by field_simp
    rw [this]; linarith
  exact le_of_mul_le_mul_left j5 hlam

/-! ## 1. objects at one point -/

section Objects

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-- the measure of the model with `N = n + 1` steps, and the normalised mean. -/
abbrev mdR [LamR] (n : ℕ) : Measure (Yy (side M (n + 1)) × Cl (side M (n + 1))) :=
  mdl (side M (n + 1)) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2)
def meanMd [LamR] (n : ℕ) (f : Yy (side M (n + 1)) × Cl (side M (n + 1)) → ℝ) : ℝ := (∫ q, f q ∂(mdR P n)) / (mdR P n).real Set.univ

/-- the angle of the unit plaquette `(z; 01)` over `E₀`, and the same cut off at `4 Pw`. -/
def fz (z : Si M) (v : Bo (side M 0) → Circle) : ℝ := Complex.arg (plaqU (cl v) (z, HiggsIF.d01)) / P.p.eh 0
def fh (z : Si M) (v : Bo (side M 0) → Circle) : ℝ := if |fz P z v| ≤ 4 * P.Pw then fz P z v else 0

/-- `h_z = f̂⁴ - 6 q f̂²`. -/
def hq (q : ℝ) (z : Si M) (v : Bo (side M 0) → Circle) : ℝ := fh P z v ^ 4 - 6 * q * fh P z v ^ 2

/-- the size of the tilt. -/
def lamS : ℝ := Real.exp (-(P.LL 0 ^ 2 / 2))

/-- the cubes at distance at most `r` of `z`. -/
def Ball (z : Cube M) (r : ℕ) : Finset (Cube M) := univ.filter fun q => dT z q ≤ r

/-- the radius of the neighbourhood that must be free of components: `⌊l²⌋`; the inner radius: `⌊l²/4⌋`. -/
def rA : ℕ := ⌊P.LL 0 ^ 2⌋₊
def rI : ℕ := ⌊P.LL 0 ^ 2 / 4⌋₊

/-- the moments of `X₀`. -/
def mX [LamR] (n : ℕ) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) (k : ℕ) : ℝ :=
  HiggsIF.torusExp (ZMod (side M (n + 1))) (SuP.cfP P he hx) (fun ω => (∑ p, wXP (n + 1) p * ω.1 p) ^ k)

/-- the unit energy; the coefficients of the flux of `(z; 01)`; `v_z = Hs⁻¹ c_z`. -/
def Eu [LamR] (x : A0Var M → ℝ) : ℝ := ∑ q, P.en0 x q
def cz (z : Si M) : A0Var M → ℝ := fun u => FlP.sum4 (Pi.single u 1) (z, HiggsIF.d01)
def vz [LamR] (z : Si M) : A0Var M → ℝ := P.HsF⁻¹ *ᵥ cz z

/-- **the coefficient of `t⁴` in `Eu (t v_z + t² y)`**. -/
def Q4 [LamR] (z : Si M) (y : A0Var M → ℝ) : ℝ :=
  1 / 2 * (y ⬝ᵥ (P.HsF *ᵥ y)) + 1 / 2 * iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, y] + 1 / 24 * iteratedFDeriv ℝ 4 (Eu P) 0 ![vz P z, vz P z, vz P z, vz P z]

/-- **the smooth small function `Vs`**: the energy without its quadratic part, the interaction, the logarithm of the density of the radial label, summed
    over all cubes, at the critical configuration `crt0 x` of the labels `x`. -/
def VsM [LamR] (x : A0Var M → ℝ) : ℝ :=
  ∑ q : Si M, (P.en0 x q - P.Qq q x + (P.p.WW P.μ₀ 0 q (P.crt0 x)).re - Real.log (1 + x (Sum.inl q) / P.rho))

/-- a label vector near `z` of size `E₀`. -/
def YSm (Ct : ℝ) (z : Si M) (y : A0Var M → ℝ) : Prop := ∀ u, |y u| ≤ Ct * P.p.eh 0 * Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct)

variable {n sR : ℕ} {hB : GeomB g sR}

/-- the configuration of the unit lattice of a point of the space of a family. -/
def cfP' (σ : Finset (P.cmp n sR hB).C) (p : Pnt (P.cmp n sR hB) σ) : Yy (side M 0) :=
  cfgF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)

/-- the weight of the positive tilted measure `ν*`. -/
def wS (E : Expo (P.cmp n sR hB)) (q : ℝ) (σ : Finset (P.cmp n sR hB).C) (p : Pnt (P.cmp n sR hB) σ) : ℝ :=
  ‖E.dnn σ p‖ * Real.exp (-(lamS P * ∑ z : Si M, hq P q z (cfP' P σ p).2))

/-- the mean in `ν*` of a function of the family and of the point. -/
def nuS (E : Expo (P.cmp n sR hB)) (q : ℝ) (F : ∀ σ : Finset (P.cmp n sR hB).C, Pnt (P.cmp n sR hB) σ → ℝ) : ℝ :=
  (∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, wS P E q σ p * F σ p) / ∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, wS P E q σ p

/-- `h_z` as such a function; the indicator that some `𝒲(c)` comes within `rA` of `z`. -/
def hS (q : ℝ) (z : Si M) : ∀ σ : Finset (P.cmp n sR hB).C, Pnt (P.cmp n sR hB) σ → ℝ := fun σ p => hq P q z (cfP' P σ p).2
def badS (z : Si M) : ∀ σ : Finset (P.cmp n sR hB).C, Pnt (P.cmp n sR hB) σ → ℝ :=
  fun σ _ => if Disjoint ((P.cmp n sR hB).WW σ) (Ball z (rA P)) then 0 else 1

/-- the rate `κ'` of Section 8 for the constants of `LocHyp`. -/
def k6 (γ Ct : ℝ) : ℝ := if h : 0 ≤ 4 * Ct ∧ 0 < γ / 4000 then Classical.choose (section6E (C₀ := 4 * Ct) (c₀ := γ / 4000) (κ := 1) h.1 h.2 one_pos) else 1

/-- the exponent of the model without observables. -/
def IsE [LamR] (A : RBase) (K Ct : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)) : Prop :=
  IsExp P n A.γ K P.Pw (k6 A.γ Ct) Ct (fun _ _ => 1) L E

/-- the values of the tilt parameter `q` that are used. -/
def qOK (q : ℝ) : Prop := 0 ≤ q ∧ q ≤ 3

end Objects

/-! ## 2. the statements at the points of the construction -/

/-- **CmpT: the comparison and the rarity of components.** `Zb` : the cubes near which components are not rare. -/
def CmpT [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ hB : GeomB g (40 * g.r), Even M → Real.exp (P.LL 0) ≤ (M : ℝ) →
  ∀ (L : Local (P.cmp n (40 * g.r) hB)) (E : Expo (P.cmp n (40 * g.r) hB)), IsE P A K Ct L E → ∀ q, qOK q →
    ∃ Zb : Finset (Si M), 2 * (Zb.card : ℝ) ≤ (M : ℝ) ^ 3 ∧ (∀ z ∉ Zb, nuS P E q (badS P z) ≤ Real.exp (-(P.LL 0 ^ 2 / 16))) ∧
      -(P.p.eh 0 ^ 3 * (M : ℝ) ^ 3) ≤ ∑ z ∈ Zb, (nuS P E q (hS P q z) + 3 * q ^ 2) ∧
      ∑ z, nuS P E q (hS P q z) - P.p.eh 0 ^ 3 * (M : ℝ) ^ 3 ≤ ∑ z, meanMd P n fun x => hq P q z (avN (n + 1) x.1.2)

/-- `CmpT` from the library and `BulkW` (Jensen in the model and in `ν*`; pigeonhole). -/
def CmpOf [LamR] : Prop := SchwarzLog → BulkW → IntSumU → LocHyp → ConvT → FormH → ThmC0 → PriceC → CmpT

/-- the entries of the form decay (`ent` in PaperFormProof). -/
def HEntT [LamR] : Prop := TPre fun _ _ _ Ct _ _ => fun {_ _} _ {_} P => ∀ u v, |P.HsF u v| ≤ Ct * Real.exp (-(1 / Ct) * (dT (own u) (own v) : ℝ))

/-- **(e) L3.** For every family whose sets `𝒲` stay at distance more than `rA` from `z`, the exponent depends on the labels within `rI` of `z` as
    `x·Hs x/2 + VsM x`, up to `exp(-20 l)`. (Only `gR`, the ties, the form and the windows read labels off `𝒲(σ)`; ties and long residues are
    `≤ exp(-κ' (rA - rI))`; the hole-free functions agree with `en0`, `WW` up to `exp(-(γ/200) K l)`.) -/
def L3T [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ hB : GeomB g (40 * g.r), Real.exp (P.LL 0) ≤ (M : ℝ) →
  ∀ (L : Local (P.cmp n (40 * g.r) hB)) (E : Expo (P.cmp n (40 * g.r) hB)), IsE P A K Ct L E → ∀ z : Si M,
    ∀ (σ : Finset (P.cmp n (40 * g.r) hB).C), (P.cmp n (40 * g.r) hB).Sep σ → Disjoint ((P.cmp n (40 * g.r) hB).WW σ) (Ball z (rA P)) →
      ∀ x x' w, (∀ u, |x u| ≤ P.Pw) → (∀ u, |x' u| ≤ P.Pw) → (∀ u, own u ∉ Ball z (rI P) → x u = x' u) → (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) →
        |(E.act σ x w - E.act σ x' w) - ((1 / 2 * (x ⬝ᵥ (P.HsF *ᵥ x)) + VsM P x) - (1 / 2 * (x' ⬝ᵥ (P.HsF *ᵥ x')) + VsM P x'))| ≤ Real.exp (-(20 * P.LL 0))

/-- **(f) L5.** `VsM` is smooth where the labels are below `2 Pw`; all its derivatives of order 1 to 4 are small; along `v_z`, `v_z`, `y` they are those of `Eu`
    at `0` up to the next order in `E₀`. (Cauchy along complex labels: `Fv`, `en_hol`, `Fv_fam`, `tay_main`, `Loc.hol`, `Loc.bd`; `D³Eu(0)(v,v,v) = 0` by charge
    conjugation, `v_z` has bond components only.) -/
def L5T [LamR] : Prop := TPre fun _ _ _ Ct _ _ => fun {M _} _ {_} P => Real.exp (P.LL 0) ≤ (M : ℝ) →
  ContDiffOn ℝ 5 (VsM P) {x | ∀ u, |x u| < 2 * P.Pw} ∧
  ∀ x, (∀ u, |x u| ≤ P.Pw) →
    (∀ (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ a : Fin k → A0Var M → ℝ, |iteratedFDeriv ℝ k (VsM P) x a| ≤ P.p.eh 0 ^ (9 / 10 : ℝ) * ∏ i, ∑ u, |a i u|) ∧
    ∀ z : Si M,
      |iteratedFDeriv ℝ 3 (VsM P) x ![vz P z, vz P z, vz P z]| ≤ P.p.eh 0 ^ (19 / 10 : ℝ) ∧
      |iteratedFDeriv ℝ 4 (VsM P) x ![vz P z, vz P z, vz P z, vz P z] - iteratedFDeriv ℝ 4 (Eu P) 0 ![vz P z, vz P z, vz P z, vz P z]| ≤ P.p.eh 0 ^ (29 / 10 : ℝ) ∧
      ∀ y, YSm P Ct z y → |iteratedFDeriv ℝ 3 (VsM P) x ![vz P z, vz P z, y] - iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, y]| ≤ P.p.eh 0 ^ (29 / 10 : ℝ)

/-- **CoreT (L4 and L6).** Where components are rare, `ν*(h_z) + 3 q² ≥ -24 Q4(z, y)` up to `E₀² √E₀`, for every small `y` near `z`. -/
def CoreT [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ hB : GeomB g (40 * g.r), Even M → Real.exp (P.LL 0) ≤ (M : ℝ) →
  ∀ (L : Local (P.cmp n (40 * g.r) hB)) (E : Expo (P.cmp n (40 * g.r) hB)), IsE P A K Ct L E → ∀ q, qOK q → ∀ z : Si M,
    nuS P E q (badS P z) ≤ Real.exp (-(P.LL 0 ^ 2 / 16)) → ∀ y, YSm P Ct z y →
      -(24 * Q4 P z y) - P.p.eh 0 ^ 2 * Real.sqrt (P.p.eh 0) ≤ nuS P E q (hS P q z) + 3 * q ^ 2

/-- `CoreT` from its pieces: `BoxTail` (weights `exp(-k₁ dist)`), `BoxIBP` along `v_z` and `y` cut to the inner ball, `core_alg`. -/
def CoreOf [LamR] : Prop := L3T → L5T → HEntT → FormH → ConvT → BoxTail → BoxIBP → CoreT

/-- **(g) L7'.** For every plaquette there is a small label vector `y` near it with `Q4 ≤ -E₀²/Ct`. (`y` : the second order part of the unit labels of the fine
    curve `A = t u`, `ρ = ρ₀ - t² κ η`, `u` the linear response to the flux of `z`, `η` a Lipschitz bump; the unit labels are the averages, so the kernel terms are
    0. Lower bound of `u`: `⟨c, v⟩ ≥ 4/Ct` by the ceiling of `Hs`, and Cauchy-Schwarz with the explicit weights of the flux.) -/
def L7T [LamR] : Prop := TPre fun _ _ _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → Even M → Real.exp (P.LL 0) ≤ (M : ℝ) →
  ∀ z : Si M, ∃ y, YSm P Ct z y ∧ Q4 P z y ≤ -(P.p.eh 0 ^ 2 / Ct)

/-- **C1 with the 8th moment kept.** -/
def C1y : Prop := ∃ l₁ : ℝ, ∀ l : ℝ, l₁ ≤ l → ∀ (N M : ℕ) [NeZero M], Even M → 2 ≤ M → ∀ lam ρ0 dm : ℝ, 0 < lam → 0 < ρ0 → ∀ z : Si (side M 0),
  (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm).real {q | Complex.arg (plaqU (cl (avN N q.1.2)) (z, HiggsIF.d01)) ≠ Higgs3dCurv.ef l N * qavN N (curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1) (z, HiggsIF.d01)} ≤
    Real.exp (-(7 * l)) * (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm).real Set.univ

/-- **CoupleT (L8).** With `q = E X₀²`: `0 ≤ q ≤ 3`, and for EVERY plaquette the mean of `h_z` in the model is `E X₀⁴ - 6 q²` up to `E₀³`. -/
def CoupleT [LamR] : Prop := TPre fun _ _ _ _ _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → Even M → Real.exp (P.LL 0) ≤ (M : ℝ) →
  ∀ (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀), qOK (mX P n he hx 2) ∧
    ∀ z : Si M, meanMd P n (fun x => hq P (mX P n he hx 2) z (avN (n + 1) x.1.2)) ≤ mX P n he hx 4 - 6 * mX P n he hx 2 ^ 2 + P.p.eh 0 ^ 3

/-- `CoupleT` from `C1y`, the facts `C2`, `C3` and the translations of `PaperNTs`, and the moments of the domination. -/
def CoupleOf [LamR] : Prop := C1y → AvgForm → MdlMean → AvgShift → CoupleT

/-! ## 3. the assembly, PROVED -/

/-- a lemma of the form `TPre` with `l₀` raised by a function of `Ct`, for `Ct ≥ 1`. -/
theorem TPre.raise [LamR] {C C' : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h : TPre C)
    (L : ℝ → ℝ) (hC : ∀ (A : RBase) (K cR Ct a b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g), 1 ≤ Ct → L Ct ≤ P.LL 0 →
      C A K cR Ct a b P → C' A K cR Ct a b P) : TPre C' := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₁, a1, H₁⟩ := h δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨γ₁, a1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₁, a2, H₁⟩ := H₁ A hA e1 e2 e3 e4 hγ
  refine ⟨K₁, a2, fun K hK => ?_⟩
  obtain ⟨c₁, a3, H₁⟩ := H₁ K hK
  refine ⟨c₁, a3, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, a4, H₁⟩ := H₁ cR hc hc'
  refine ⟨η₁, a4, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₁, a5, H₁⟩ := H₁ δ₀ hd hd'
  refine ⟨C₁, a5, fun Ct hCt a b ha hb => ?_⟩
  obtain ⟨l₁, H₁⟩ := H₁ Ct hCt a b ha hb
  exact ⟨max l₁ (L Ct), fun M κ _ g P hP hx hl => hC A K cR Ct a b P (a5.trans hCt) ((le_max_right _ _).trans hl) (H₁ M κ g P hP hx ((le_max_left _ _).trans hl))⟩

/-- `E ≤ exp(-2 |log y|)` gives `√E ≤ y` and `E ≤ y`. -/
theorem small_E {E y L : ℝ} (hy : 0 < y) (hEL : E ≤ Real.exp (-L)) (hL : 2 * |Real.log y| ≤ L) : Real.sqrt E ≤ y ∧ E ≤ y := by
  have h1 : Real.exp (-L) ≤ Real.exp (-(2 * |Real.log y|)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-|Real.log y|) ≤ y := by
    rcases le_or_gt y 1 with hy1 | hy1
    · rw [abs_of_nonpos (Real.log_nonpos hy.le hy1), neg_neg, Real.exp_log hy]
    · have : Real.exp (-|Real.log y|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg (Real.log y)])
      linarith
  have h3 : Real.exp (-(2 * |Real.log y|)) = Real.exp (-|Real.log y|) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h4 : E ≤ y ^ 2 := by
    calc E ≤ Real.exp (-(2 * |Real.log y|)) := hEL.trans h1
      _ = Real.exp (-|Real.log y|) ^ 2 := h3
      _ ≤ y ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  have h5 : Real.sqrt E ≤ y := by
    rw [show y = Real.sqrt (y ^ 2) from (Real.sqrt_sq hy.le).symm]
    exact Real.sqrt_le_sqrt h4
  refine ⟨h5, ?_⟩
  have h6 : Real.exp (-(2 * |Real.log y|)) ≤ Real.exp (-|Real.log y|) := Real.exp_le_exp.2 (by linarith [abs_nonneg (Real.log y)])
  linarith [hEL.trans (h1.trans h6)]

/-- the arithmetic of the pigeonhole: a lower bound `a ≥ 0` off a set of at most half of the points, a small loss on it, a small loss in the
    comparison, and the same upper bound at every point. -/
theorem pigeon {ι : Type} [Fintype ι] (s : Finset ι) (f m : ι → ℝ) {a b e T : ℝ} (hT : (Fintype.card ι : ℝ) = T) (hT0 : 0 < T) (ha : 0 ≤ a)
    (hs : 2 * (s.card : ℝ) ≤ T) (h1 : ∀ z ∉ s, a ≤ f z) (h2 : -(e * T) ≤ ∑ z ∈ s, f z) (h3 : ∑ z, f z - e * T ≤ ∑ z, m z) (h4 : ∀ z, m z ≤ b) :
    a / 2 - 2 * e ≤ b := by
  have k1 : ∑ z, f z = ∑ z ∈ s, f z + ∑ z ∈ sᶜ, f z := (sum_add_sum_compl s f).symm
  have k2 : ((sᶜ.card : ℕ) : ℝ) * a ≤ ∑ z ∈ sᶜ, f z := by
    have := card_nsmul_le_sum sᶜ f a fun z hz => h1 z (mem_compl.1 hz)
    simpa [nsmul_eq_mul] using this
  have k3 : ((sᶜ.card : ℕ) : ℝ) = T - s.card := by
    rw [card_compl, Nat.cast_sub (card_le_univ s), hT]
  have k4 : ∑ z, m z ≤ T * b := by
    have := sum_le_card_nsmul univ m b fun z _ => h4 z
    rw [nsmul_eq_mul, card_univ, hT] at this
    exact this
  have k5 : T / 2 * a ≤ (T - s.card) * a := mul_le_mul_of_nonneg_right (by linarith) ha
  rw [k3] at k2
  have k6 : T * (a / 2 - 2 * e) ≤ T * b := by nlinarith
  exact le_of_mul_le_mul_left k6 hT0

/-- **the assembly.** -/
theorem kapX0V_of [LamR] (hE : ExpEx) (hC : CmpT) (hK : CoreT) (h7 : L7T) (h8 : CoupleT) : KapX0V := by
  refine TPre.raise (((hE.and hC).and (hK.and h7)).and h8) (fun Ct => 2 * |Real.log (1 / Ct)|) ?_
  intro A K cR Ct a b M κ _ g P hCt hl hP n hn hB hM hMl he hx
  obtain ⟨⟨⟨hEP, hCP⟩, hKP, h7P⟩, h8P⟩ := hP
  have hobs : ObsX (g := g) n (fun _ _ => (1 : ℂ)) :=
    ⟨fun _ => measurable_const, fun _ => ⟨1, fun _ => by simp⟩, fun _ _ _ _ => rfl⟩
  obtain ⟨L, E, hLE⟩ := hEP n hn (40 * g.r) hB (fun _ _ => 1) hobs (k6 A.γ Ct)
  obtain ⟨hq2, h8z⟩ := h8P n hn hM hMl he hx
  set q := mX P n he hx 2 with hqdef
  obtain ⟨Zb, b1, b2, b3, b4⟩ := hCP n hn hB hM hMl L E hLE q hq2
  set e := P.p.eh 0 with hedef
  have he0 : 0 < e := by
    show 0 < P.p.eh 0
    unfold Par.eh
    positivity
  have hCt0 : 0 < Ct := by linarith
  have hy : 0 < 1 / Ct := by positivity
  have hEL : e ≤ Real.exp (-(2 * |Real.log (1 / Ct)|)) := by
    have h1 : e = Real.exp (-P.LL 0) := by
      unfold RPar.LL
      rw [neg_neg, Real.exp_log he0]
    rw [h1]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨s1, s2⟩ := small_E hy hEL le_rfl
  have he2 : 0 ≤ e ^ 2 := by positivity
  have t0 : e ^ 2 / Ct = e ^ 2 * (1 / Ct) := by ring
  have t1 : e ^ 2 * Real.sqrt e ≤ e ^ 2 / Ct := by rw [t0]; exact mul_le_mul_of_nonneg_left s1 he2
  have t2 : e ^ 3 ≤ e ^ 2 / Ct := by
    have : e ^ 3 = e ^ 2 * e := by ring
    rw [this, t0]
    exact mul_le_mul_of_nonneg_left s2 he2
  have hpos : 0 ≤ e ^ 2 / Ct := by positivity
  have hM0 : (0 : ℝ) < (M : ℝ) ^ 3 := by
    have : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    positivity
  have hcard : (Fintype.card (Si M) : ℝ) = (M : ℝ) ^ 3 := by
    have : Fintype.card (Si M) = M ^ 3 := by
      show Fintype.card (Fin 3 → ZMod M) = _
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [this]; push_cast; ring
  -- the lower bound off `Zb`
  have hgood : ∀ z ∉ Zb, 23 * (e ^ 2 / Ct) ≤ nuS P E q (hS P q z) + 3 * q ^ 2 := by
    intro z hz
    obtain ⟨y, y1, y2⟩ := h7P n hn hM hMl z
    have h : -(24 * Q4 P z y) - e ^ 2 * Real.sqrt e ≤ nuS P E q (hS P q z) + 3 * q ^ 2 := hKP n hn hB hM hMl L E hLE q hq2 z (b2 z hz) y y1
    have y2' : Q4 P z y ≤ -(e ^ 2 / Ct) := y2
    linarith
  have hsum : ∑ z : Si M, (nuS P E q (hS P q z) + 3 * q ^ 2) - e ^ 3 * (M : ℝ) ^ 3 ≤
      ∑ z : Si M, (meanMd P n (fun x => hq P q z (avN (n + 1) x.1.2)) + 3 * q ^ 2) := by
    rw [sum_add_distrib, sum_add_distrib]
    have := b4
    linarith
  have hup : ∀ z : Si M, meanMd P n (fun x => hq P q z (avN (n + 1) x.1.2)) + 3 * q ^ 2 ≤ mX P n he hx 4 - 3 * q ^ 2 + e ^ 3 := by
    intro z
    have := h8z z
    linarith
  have hfin := pigeon Zb _ _ hcard hM0 (by positivity) b1 hgood b3 hsum hup
  show e ^ 2 / Ct ≤ mX P n he hx 4 - 3 * mX P n he hx 2 ^ 2
  linarith

end NGloc

end

end PaperLean

#print axioms PaperLean.NGloc.kapX0V_of
#print axioms PaperLean.NGloc.jen
#print axioms PaperLean.NGloc.core_alg
