import PaperNGv
import PaperRthree

/-!
# The clause `NonGauss` of `GoalNG`

`Lim Z` : `Z` is a continuum limit of the model, for any counterterm.

A. What the clause says.
* `lim_law`, `law_one` : for every finite family of test sources `t ↦ Z (∑ t i • f i)` is the characteristic function of a probability measure (mean 0, finite eighth moments).
* `nonGauss_iff_law`, `gaussian_iff` : `NonGauss Z` iff for some test source the law of the smeared field is not a normal law; it fails iff `Z` is the functional of a centred Gaussian field
  (any covariance, also a degenerate one). No junk value.
* `not_mixture` : a limit with a gap is not a mixture of two different theories.
* `contact_ok`, `contact_free` : BUT a Gaussian field plus an ultralocal noise satisfies every clause on `Z`, also `NonGauss` and `Kur`, and is free at different points. The clause does not exclude it.
B. Sharper forms from the same hypotheses `KapX0V`, `LitScalar`, `LitGauge`.
* `goalKur_of_kapV` : the fourth cumulant of the limit exists and is positive; `nonGauss_of_kur`; `tay_moments`, `kur_iff` : it is `⟨Φ(g)⁴⟩ - 3 ⟨Φ(g)²⟩²`.
* `goalSep_of_kapV` : **the truncated four-point function of the limit is positive for four test sources in four disjoint consecutive time slabs** (`SepKur`).
  Proof without a new estimate: the source of `srcNG` is `φ(time) ψ ψ`. The curvature is closed, so `φ` may be replaced by `4 φ` on every fourth of `4m` thin slabs, up to `O(1/m)` in the mean square
  (`srcDeriv`), in four disjoint ways; so the fourth cumulant is, up to `O(1/m)`, a truncated function of four sources with disjoint supports, a sum of truncated functions of single slabs.
* `nonGauss_of_sep`, `not_sep_of_free`, `contact_not_sep`, `gauss_not_sep` : `SepKur` contains `NonGauss` and excludes every functional that is free at different points.
-/

set_option autoImplicit false

/-! # PART B (i), (ii): `Kur`, the goal with `Kur`, the assembly with any clause -/

section

open MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open NewLeanP5 ShipGas PaperLean

namespace R6

noncomputable section

/-- **the fourth cumulant of the limit exists and is positive**: along some test source `g` the functional `s ↦ Z (s • g)` has a Taylor
form of order 4 with real moments `μ` (error at most `C |s|^5` for all real `s`), and the fourth cumulant of `μ` is positive. -/
def Kur (Z : Source → ℂ) : Prop :=
  ∃ (g : Source) (μ : Fin 5 → ℝ) (C : ℝ), IsTest g ∧ (∀ s : ℝ, ‖Z (s • g) - tay4 μ s‖ ≤ C * |s| ^ 5) ∧ 0 < cum4 μ

/-- (i) the sharper clause contains `NonGauss`. -/
theorem nonGauss_of_kur {Z : Source → ℂ} (h : Kur Z) : NonGauss Z := by
  obtain ⟨g, μ, C, hg, h1, h2⟩ := h
  refine ⟨g, hg, ?_⟩
  rintro ⟨m, b, hmb⟩
  exact NGG1.not_gauss m b (cum4 μ) C h2 μ le_rfl fun s => by rw [← hmb s]; exact h1 s

/-- the goal `GoalNT` with one more clause `Q` for every continuum limit; `GoalNG` is `GoalWith NonGauss`. -/
def GoalWith [LamR] (Q : ℝ → (Source → ℂ) → Prop) : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z ∧ Q δ₀ Z)

/-- **the goal with a positive fourth cumulant**: `GoalNG` with `Kur Z` in place of `NonGauss Z`. -/
def GoalKur [LamR] : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z ∧ Kur Z)

theorem goalKur_eq [LamR] : GoalKur = GoalWith fun _ => Kur := rfl
theorem goalNG_eq [LamR] : GoalNG = GoalWith fun _ => NonGauss := rfl

theorem goalWith_mono [LamR] {Q Q' : ℝ → (Source → ℂ) → Prop} (h : ∀ d Z, Q d Z → Q' d Z) (H : GoalWith Q) : GoalWith Q' := by
  obtain ⟨δbar, h0, h1, H⟩ := H
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨ℓmin, H⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, a7⟩ := H ℓ hℓ
  exact ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, fun Z hZ => ⟨(a7 Z hZ).1, (a7 Z hZ).2.1, (a7 Z hZ).2.2.1, h _ _ (a7 Z hZ).2.2.2⟩⟩

theorem goalNG_of_goalKur [LamR] (h : GoalKur) : GoalNG := goalWith_mono (Q := fun _ => Kur) (Q' := fun _ => NonGauss) (fun _ _ => nonGauss_of_kur) h

/-- the limit argument with a clause `Q`: what has to be proved from the bound `KapX0At` at all levels. -/
def LimQ [LamR] (Q : ℝ → (Source → ℂ) → Prop) : Prop := ∀ (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ), 0 < j → Even j → ∀ (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ) (k : ℝ), 0 < k →
  (∀ N, 1 ≤ N → KapX0At δ₀ hδ ℓ j N (δm N) (n₀ N) k) →
  ∀ Zlev : ℕ → Source → ℂ, (∀ N, 1 ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) → ∀ Z : Source → ℂ, IsContinuumLimit Zlev Z → Q δ₀ Z

/-- the assembly `goalNGx_of` with the clause `Q` in place of `NonGauss`. -/
theorem goalWith_of [LamR] {Q : ℝ → (Source → ℂ) → Prop} (hQ : LimQ Q) (δbar : ℝ) (h0 : 0 < δbar)
    (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ)) (H : UniformNGx δbar) : GoalWith Q := by
  classical
  have g1 : ∀ δ₀ : ℝ, ∃ (j : ℕ) (m C₁ ℓmin : ℝ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → 0 < j ∧ Even j ∧ 0 < m ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ →
      ∃ (c₁ kk : ℝ) (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ), 0 < c₁ ∧ 0 < kk ∧
        (∀ N n, |δm N n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧
        ∀ N, 1 ≤ N → R2.GapAt δ₀ hδ ℓ j N (δm N) m ∧ FlucAt δ₀ hδ ℓ j N (δm N) (n₀ N) c₁ ∧ KapX0At δ₀ hδ ℓ j N (δm N) (n₀ N) kk := fun δ₀ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar then by
      obtain ⟨j, m, C₁, ℓmin, a1, a2, a3, a4⟩ := H δ₀ hr.1 hr.2
      refine ⟨j, m, C₁, ℓmin, fun hδ _ => ⟨a1, a2, a3, fun ℓ hℓ => ?_⟩⟩
      obtain ⟨c₁, kk, b1, bK, b2⟩ := a4 ℓ hℓ
      have hC1 : 0 ≤ C₁ * Real.exp (-2 * ℓ) := by
        obtain ⟨dm, n₀, e1, -⟩ := b2 1 le_rfl
        have e2 := (abs_nonneg _).trans (e1 0)
        by_contra h
        have : C₁ * Real.exp (-2 * ℓ) / 5 ^ 1 < 0 := div_neg_of_neg_of_pos (not_le.1 h) (by norm_num)
        linarith
      have b3 : ∀ N : ℕ, ∃ (dm : ℕ → ℝ) (n₀ : ℕ), (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧
          (1 ≤ N → R2.GapAt δ₀ hδ ℓ j N dm m ∧ FlucAt δ₀ hδ ℓ j N dm n₀ c₁ ∧ KapX0At δ₀ hδ ℓ j N dm n₀ kk) := fun N => by
        by_cases hN : 1 ≤ N
        · obtain ⟨dm, n₀, e1, e2, e3, e4⟩ := b2 N hN
          exact ⟨dm, n₀, e1, fun _ => ⟨e2, e3, e4⟩⟩
        · exact ⟨fun _ => 0, 0, fun n => by rw [abs_zero]; positivity, fun h => absurd h hN⟩
      choose δm n₀ b4 b5 using b3
      exact ⟨c₁, kk, δm, n₀, b1, bK, b4, b5⟩
    else ⟨0, 0, 0, 0, fun hδ hle => absurd ⟨hδ, hle⟩ hr⟩
  choose j m C₁ ℓmin hjℓ using g1
  have g2 : ∀ δ₀ ℓ : ℝ, ∃ (c₁ kk : ℝ) (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ →
      0 < c₁ ∧ 0 < kk ∧ (∀ N n, |δm N n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧
        ∀ N, 1 ≤ N → R2.GapAt δ₀ hδ ℓ (j δ₀) N (δm N) (m δ₀) ∧ FlucAt δ₀ hδ ℓ (j δ₀) N (δm N) (n₀ N) c₁ ∧
          KapX0At δ₀ hδ ℓ (j δ₀) N (δm N) (n₀ N) kk := fun δ₀ ℓ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar ∧ ℓmin δ₀ ≤ ℓ then by
      obtain ⟨c₁, kk, δm, n₀, b1, bK, b2, b3⟩ := (hjℓ δ₀ hr.1 hr.2.1).2.2.2 ℓ hr.2.2
      exact ⟨c₁, kk, δm, n₀, fun _ _ _ => ⟨b1, bK, b2, b3⟩⟩
    else ⟨0, 0, fun _ _ => 0, fun _ => 0, fun hδ hle hℓ => absurd ⟨hδ, hle, hℓ⟩ hr⟩
  choose c₁ kk δm n₀ hP using g2
  let D : PaperData := { δbar := δbar, ℓmin := ℓmin, N₀ := fun _ _ => 1, j := j, C := fun δ₀ ℓ => C₁ δ₀ * Real.exp (-2 * ℓ), m := fun δ₀ _ => m δ₀, δm := δm, ω := fun δ₀ ℓ N => NewLeanTop.fsE δ₀ ℓ (j δ₀) N (δm δ₀ ℓ) }
  have P4 : PaperFour D :=
    { regime := ⟨h0, h1, fun δ₀ hδ hle => ⟨(hjℓ δ₀ hδ hle).1, (hjℓ δ₀ hδ hle).2.1⟩⟩
      counterterm := fun δ₀ ℓ hδ hle hℓ => (hP δ₀ ℓ hδ hle hℓ).2.2.1
      fineState := fun δ₀ ℓ hδ hle _ N _ => ⟨NewLeanTop.fsE_isState δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ),
        NewLeanTop.fsE_latticeInvariant interface_proved δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ),
        NewLeanTop.fsE_cluster δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ)⟩
      reflectionPositive := fun δ₀ ℓ hδ hle _ Z hZ => (R2.free_part δ₀ ℓ hδ (j δ₀) (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ)).2.2 Z hZ }
  have hc : ∀ (δ₀ ℓ : ℝ), 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → FineClustering D δ₀ ℓ := by
    intro δ₀ ℓ hδ hle hℓ
    refine _root_.EG13T1.fineClustering_of_D3PosAtCC D δ₀ ℓ hδ (ShipMain.plainFamily δ₀ hδ (j δ₀) (fun _ => 1) (fun _ _ => 0) (fun _ => δm δ₀ ℓ))
      (hjℓ δ₀ hδ hle).1 (m δ₀) (hjℓ δ₀ hδ hle).2.2.1 ?_ rfl rfl rfl (fun _ => rfl)
    intro N hN F hF hCl hPos
    obtain ⟨K, hK, h⟩ := ((hP δ₀ ℓ hδ hle hℓ).2.2.2 N hN).1 F hF hCl hPos
    refine ⟨K, hK, fun q hq => ?_⟩
    obtain ⟨M₁, hM⟩ := h q hq
    exact ⟨M₁, fun M _ a1 a2 _ => hM M a1 a2⟩
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ⟨ℓmin δ₀, fun ℓ hℓ => ?_⟩⟩
  obtain ⟨hj0, hj2, hm, -⟩ := hjℓ δ₀ hδ hle
  obtain ⟨q1, qK, q2, q3⟩ := hP δ₀ ℓ hδ hle hℓ
  obtain ⟨fa, fb, fc⟩ := R2.free_part δ₀ ℓ hδ (j δ₀) hj0 hj2 (δm δ₀ ℓ)
  obtain ⟨ψ, ε₀, c₃, s1, s2, s3, s4⟩ := srcLow δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (n₀ δ₀ ℓ) (c₁ δ₀ ℓ) q1 fun N hN => (q3 N hN).2.1
  exact ⟨1, j δ₀, C₁ δ₀ * Real.exp (-2 * ℓ), m δ₀, δm δ₀ ℓ, hj0, hj2, hm, q2, R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ), fun N _ => fa N, fb, fun Z hZ =>
    ⟨fc Z hZ, (gap_of_fineClustering interface_proved P4 hc δ₀ ℓ hδ hle hℓ).2 Z hZ,
      limNT srcCont srcDeriv δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) (fun N _ => fa N) ψ ε₀ c₃ s1 s2 s3 s4 Z hZ,
      hQ δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) (n₀ δ₀ ℓ) (kk δ₀ ℓ) qK (fun N hN => (q3 N hN).2.2) (R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) (fun N _ => fa N) Z hZ⟩⟩

/-- the goal with the clause `Q` from the open bound and the two printed inputs. -/
theorem goalWith_of_kapV [LamR] {Q : ℝ → (Source → ℂ) → Prop} (hQ : LimQ Q) (hKap : KapX0V) (hS : LitScalar) (hG : LitGauge) : GoalWith Q := by
  obtain ⟨δbar, h0, h1, H⟩ := uniformNGv hKap hS hG
  exact goalWith_of hQ δbar h0 h1 H

theorem limQ_kur [LamR] : LimQ fun _ => Kur := by
  intro δ₀ hδ ℓ j hj hje δm n₀ k hk hK Zlev hlev Z hZ
  obtain ⟨g, cK, CK, N₁, hg, hcK, hKA⟩ := srcNG δ₀ hδ ℓ j hj hje δm 1 n₀ k hk hK
  obtain ⟨μ, -, hμc, hμ⟩ := NGG1.cont_step Zlev Z (max 1 N₁) hZ g hg cK CK fun N hN => by
    obtain ⟨n₁, h⟩ := hKA N ((le_max_right _ _).trans hN)
    exact NGG1.level_step δ₀ ℓ j N δm (Zlev N) (hlev N ((le_max_left _ _).trans hN)) g hg cK CK n₁ h
  exact ⟨g, μ, CK, hg, hμ, hcK.trans_le hμc⟩

/-- **(ii) the sharper goal from the same hypotheses.** -/
theorem goalKur_of_kapV [LamR] (hKap : KapX0V) (hS : LitScalar) (hG : LitGauge) : GoalKur := goalWith_of_kapV limQ_kur hKap hS hG

end

end R6

end

/-! # limits of laws: tightness, closedness of a class of laws under pointwise limits of the characteristic functions -/

section

open MeasureTheory Filter Topology

namespace R6

noncomputable section

/-! ## limits of laws -/

section Weak

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]

/-- Fatou for weak limits: a bound of the mean of a continuous non-negative function passes to the limit. -/
theorem fatou {ν : ℕ → ProbabilityMeasure E} {ν' : ProbabilityMeasure E} (h : Tendsto ν atTop (𝓝 ν')) {g : E → ℝ} (hg : Continuous g)
    (h0 : ∀ x, 0 ≤ g x) {K : ℝ} (hi : ∀ i, Integrable g (ν i : Measure E)) (hK : ∀ i, ∫ x, g x ∂(ν i : Measure E) ≤ K) :
    Integrable g (ν' : Measure E) ∧ ∫ x, g x ∂(ν' : Measure E) ≤ K := by
  have h1 := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μ := (ν' : Measure E)) (μs := fun i => (ν i : Measure E)) hg h0
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG
  have h2 : ∫⁻ x, ENNReal.ofReal (g x) ∂(ν' : Measure E) ≤ ENNReal.ofReal K := by
    refine h1.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨i, hi'⟩ := hb.exists
    refine hi'.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal (hK i)
  have h3 : Integrable g (ν' : Measure E) := by
    refine ⟨hg.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h3, ?_⟩
  have hK0 : 0 ≤ K := (integral_nonneg h0).trans (hK 0)
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ h0)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hK0).1 h2

/-- the cut of a number at height `R`. -/
def clip (R y : ℝ) : ℝ := max (-R) (min R y)

theorem clip_abs {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |clip R y| ≤ R := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_near {R : ℝ} (hR : 0 < R) (y : ℝ) : |y - clip R y| ≤ y ^ 2 / R := by
  rw [le_div_iff₀ hR]
  unfold clip
  rcases le_total R y with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith
  · rw [min_eq_right h]
    rcases le_total (-R) y with h' | h'
    · rw [max_eq_right h', sub_self, abs_zero, zero_mul]; positivity
    · rw [max_eq_left h', abs_of_nonpos (by linarith)]; nlinarith

theorem clip_cont (R : ℝ) : Continuous (clip R) := by unfold clip; fun_prop

theorem int_of_sq {ν : Measure E} [IsProbabilityMeasure ν] {g : E → ℝ} (hg : Continuous g) (hi : Integrable (fun x => g x ^ 2) ν) : Integrable g ν := by
  refine ((integrable_const (1 : ℝ)).add hi).mono' hg.measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  show ‖g x‖ ≤ 1 + g x ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (g x), sq_nonneg (|g x| - 1), abs_nonneg (g x)]

theorem clip_int {ν : Measure E} [IsProbabilityMeasure ν] {g : E → ℝ} (hg : Continuous g) {K R : ℝ} (hR : 0 < R) (hi : Integrable (fun x => g x ^ 2) ν)
    (hK : ∫ x, g x ^ 2 ∂ν ≤ K) : |∫ x, g x ∂ν - ∫ x, clip R (g x) ∂ν| ≤ K / R := by
  have i1 := int_of_sq hg hi
  have i2 : Integrable (fun x => clip R (g x)) ν := Integrable.of_bound ((clip_cont R).comp hg).measurable.aestronglyMeasurable R (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact clip_abs hR.le _)
  rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun x => g x ^ 2 / R) (hi.div_const R) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact clip_near hR _
  · rw [integral_div]; exact div_le_div_of_nonneg_right hK hR.le

/-- a mean converges when the second moments are bounded. -/
theorem mom_tendsto {ν : ℕ → ProbabilityMeasure E} {ν' : ProbabilityMeasure E} (h : Tendsto ν atTop (𝓝 ν')) {g : E → ℝ} (hg : Continuous g)
    {K : ℝ} (hi : ∀ i, Integrable (fun x => g x ^ 2) (ν i : Measure E)) (hK : ∀ i, ∫ x, g x ^ 2 ∂(ν i : Measure E) ≤ K) :
    Tendsto (fun i => ∫ x, g x ∂(ν i : Measure E)) atTop (𝓝 (∫ x, g x ∂(ν' : Measure E))) := by
  obtain ⟨j1, j2⟩ := fatou h (hg.pow 2) (fun x => sq_nonneg _) hi hK
  have hK0 : 0 ≤ K := (integral_nonneg fun x => sq_nonneg _).trans (hK 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR, hR2⟩ : ∃ R : ℝ, 0 < R ∧ K / R ≤ ε / 4 := by
    refine ⟨4 * (K + 1) / ε, by positivity, ?_⟩
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let G : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => clip R (g x)) ((clip_cont R).comp hg) R fun x => by
    rw [Real.norm_eq_abs]; exact clip_abs hR.le _
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h) G
  obtain ⟨i₀, h2⟩ := (Metric.tendsto_atTop.1 h1) (ε / 4) (by positivity)
  refine ⟨i₀, fun i hi' => ?_⟩
  have a1 := clip_int hg hR (hi i) (hK i)
  have a2 := clip_int hg hR j1 j2
  have a3 := h2 i hi'
  rw [Real.dist_eq] at a3 ⊢
  change |∫ x, clip R (g x) ∂(ν i : Measure E) - ∫ x, clip R (g x) ∂(ν' : Measure E)| < ε / 4 at a3
  rw [abs_le] at a1 a2
  rw [abs_lt] at a3 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end Weak

section Euc

variable {k : ℕ}

/-- the vectors of the values of `k` smeared fields. -/
abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- a law of `k` variables with mean 0 and eighth moments at most `M`. -/
structure Good (M : ℝ) (ν : Measure (Vec k)) : Prop where
  pr : IsProbabilityMeasure ν
  i8 : ∀ i, Integrable (fun x : Vec k => x i ^ 8) ν
  m8 : ∀ i, ∫ x : Vec k, x i ^ 8 ∂ν ≤ M
  m1 : ∀ i, ∫ x : Vec k, x i ∂ν = 0

theorem pow8 (y : ℝ) {n : ℕ} (hn : n ≤ 8) : |y| ^ n ≤ 1 + y ^ 8 := by
  have h6 : |y| ^ 8 = y ^ 8 := (show Even 8 by decide).pow_abs y
  have h0 : 0 ≤ |y| := abs_nonneg y
  rcases le_total |y| 1 with h | h
  · have := pow_le_one₀ (n := n) h0 h
    have : 0 ≤ |y| ^ 8 := by positivity
    linarith
  · have := pow_le_pow_right₀ h hn
    linarith

theorem ccoord (i : Fin k) : Continuous fun x : Vec k => x i := by fun_prop

namespace Good

variable {M : ℝ} {ν : Measure (Vec k)}

theorem ipow (h : Good M ν) (i : Fin k) {n : ℕ} (hn : n ≤ 8) : Integrable (fun x : Vec k => x i ^ n) ν := by
  have := h.pr
  refine ((integrable_const (1 : ℝ)).add (h.i8 i)).mono' ((ccoord i).pow n).measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  show ‖x i ^ n‖ ≤ 1 + x i ^ 8
  rw [Real.norm_eq_abs, abs_pow]; exact pow8 _ hn

theorem mpow (h : Good M ν) (i : Fin k) {n : ℕ} (hn : n ≤ 8) : |∫ x : Vec k, x i ^ n ∂ν| ≤ 1 + M := by
  have := h.pr
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun x : Vec k => 1 + x i ^ 8) ((integrable_const (1 : ℝ)).add (h.i8 i)) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_pow]; exact pow8 _ hn
  · rw [integral_add (integrable_const _) (h.i8 i)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [h.m8 i]

theorem inorm (h : Good M ν) : Integrable (fun x : Vec k => ‖x‖ ^ 2) ν ∧ ∫ x : Vec k, ‖x‖ ^ 2 ∂ν ≤ k * (1 + M) := by
  rw [mul_add, mul_one]
  have e : (fun x : Vec k => ‖x‖ ^ 2) = fun x => ∑ i, x i ^ 2 := by
    funext x; rw [EuclideanSpace.real_norm_sq_eq]
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => h.ipow i (by norm_num), ?_⟩
  rw [integral_finsetSum _ fun i _ => h.ipow i (by norm_num)]
  refine (Finset.sum_le_card_nsmul _ _ (1 + M) fun i _ => (le_abs_self _).trans (h.mpow i (by norm_num))).trans ?_
  simp

/-- the characteristic function near 0. -/
theorem char_near (h : Good M ν) (t : Vec k) : ‖charFun ν t - 1‖ ≤ ‖t‖ * (1 + k * (1 + M)) := by
  have := h.pr
  obtain ⟨i2, m2⟩ := h.inorm
  have e1 : Integrable (fun x : Vec k => Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I)) ν :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have e2 : charFun ν t - 1 = ∫ x : Vec k, (Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I) - 1) ∂ν := by
    rw [integral_sub e1 (integrable_const _), charFun_apply]; simp
  rw [e2]
  refine (norm_integral_le_of_norm_le (g := fun x : Vec k => ‖t‖ * (1 + ‖x‖ ^ 2)) (((integrable_const (1 : ℝ)).add i2).const_mul _) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [mul_comm]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm x t).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  · rw [integral_const_mul, integral_add (integrable_const _) i2]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

end Good

/-- **the class of these laws is closed under pointwise limits of the characteristic functions.** -/
theorem good_limit {M : ℝ} {ν : ℕ → Measure (Vec k)} (h : ∀ i, Good M (ν i)) {φ : Vec k → ℂ} (hφ : ∀ t, Tendsto (fun i => charFun (ν i) t) atTop (𝓝 (φ t))) :
    ∃ ν' : Measure (Vec k), Good M ν' ∧ ∀ t, charFun ν' t = φ t := by
  have := fun i => (h i).pr
  have h1 : ∀ t, ‖φ t - 1‖ ≤ ‖t‖ * (1 + k * (1 + M)) := fun t =>
    le_of_tendsto (((hφ t).sub_const 1).norm) (Eventually.of_forall fun i => (h i).char_near t)
  have h0 : φ 0 = 1 := by
    have := h1 0
    rw [norm_zero, zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hc : ContinuousAt φ 0 := by
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) h1 ?_
    have : Tendsto (fun t : Vec k => ‖t‖ * (1 + k * (1 + M))) (𝓝 0) (𝓝 (‖(0 : Vec k)‖ * (1 + k * (1 + M)))) := (continuous_norm.tendsto _).mul_const _
    rwa [norm_zero, zero_mul] at this
  have ht := isTightMeasureSet_of_tendsto_charFun hc hφ
  let P : ℕ → ProbabilityMeasure (Vec k) := fun i => ⟨ν i, (h i).pr⟩
  have hcp : IsCompact (closure (Set.range P)) := isCompact_closure_of_isTightMeasureSet (by
    convert ht using 1
    ext μ
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨P i, ⟨i, rfl⟩, rfl⟩)
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := ((Filter.hyperfilter_le_cofinite : (↑(Filter.hyperfilter ℕ) : Filter ℕ) ≤ Filter.cofinite).trans Nat.cofinite_eq_atTop.le)
  obtain ⟨p, -, hp⟩ := hcp.ultrafilter_le_nhds (U.map P) (le_principal_iff.2 (by
    refine Filter.mem_of_superset ?_ subset_closure
    exact Filter.mem_map.2 (Filter.univ_mem' fun i => ⟨i, rfl⟩)))
  have hp' : Tendsto P (U : Filter ℕ) (𝓝 p) := hp
  have hch : ∀ t, charFun (p : Measure (Vec k)) t = φ t := fun t => by
    have a1 : Tendsto (fun i => charFun (P i : Measure (Vec k)) t) (U : Filter ℕ) (𝓝 (charFun (p : Measure (Vec k)) t)) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hp'
      simp_rw [charFun_eq_integral_innerProbChar]
      exact hp' (BoundedContinuousFunction.innerProbChar t)
    exact tendsto_nhds_unique a1 ((hφ t).mono_left hU)
  have hw : Tendsto P atTop (𝓝 p) := ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => by rw [hch t]; exact hφ t
  refine ⟨p, ⟨inferInstance, fun i => ?_, fun i => ?_, fun i => ?_⟩, hch⟩
  · exact (fatou hw ((ccoord i).pow 8) (fun x => (show Even 8 by decide).pow_nonneg _) (fun a => (h a).i8 i) fun a => (h a).m8 i).1
  · exact (fatou hw ((ccoord i).pow 8) (fun x => (show Even 8 by decide).pow_nonneg _) (fun a => (h a).i8 i) fun a => (h a).m8 i).2
  · have a1 := mom_tendsto hw (ccoord i) (K := 1 + M) (fun a => (h a).ipow i (by norm_num)) fun a => (le_abs_self _).trans ((h a).mpow i (by norm_num))
    refine tendsto_nhds_unique a1 ?_
    refine tendsto_const_nhds.congr fun a => ((h a).m1 i).symm

end Euc

end

end R6

end

/-! # the box functional is the characteristic function of a law; the law of finitely many smeared fields in the limit -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean LowP DerP
open scoped BigOperators

namespace R6

noncomputable section

/-! ## the smeared fields on the box -/

/-- the squares of the coefficients of a test source are bounded, uniformly in the level and the box. -/
theorem cof_bdd {δ₀ : ℝ} (hδ : 0 < δ₀) {f : Source} (hf : IsTest f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (N n : ℕ) [NeZero n], ∑ p, cof (n := n) (eps δ₀ N) f p ^ 2 ≤ M := by
  obtain ⟨h1, h2, -⟩ := hf
  obtain ⟨A, hA⟩ := h2.exists_bound_of_continuous h1.continuous
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  obtain ⟨R, hR⟩ := h2.isCompact.isBounded.exists_norm_le
  have hA' : ∀ x i k, |f x i k| ≤ A := fun x i k => by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm (f x i) k).trans (norm_le_pi_norm (f x) i)).trans (hA x)
  have hR' : ∀ x i k, f x i k ≠ 0 → ∀ l, |x l| ≤ max R 0 := fun x i k h l => by
    have h3 : x ∈ tsupport f := subset_tsupport f (fun h0 => h (by rw [h0]; rfl))
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm x l).trans (hR x h3)).trans (le_max_left _ _)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  generalize max R 0 = R at hR' hR0
  refine ⟨3 * (A ^ 2 * (2 * (R + δ₀) + δ₀) ^ 3), by positivity, fun N n _ => ?_⟩
  have hε := eps_pos' δ₀ hδ N
  have hle := eps_le δ₀ hδ N
  generalize eps δ₀ N = ε at hε hle
  classical
  let G : ℤ → ℝ := fun k => if |ε * (k : ℝ)| ≤ R + ε then 1 else 0
  have hG : ε * ∑ k : ZMod n, G k.valMinAbs ≤ 2 * (R + δ₀) + δ₀ := by
    refine (few_torus (G := G) (A := 1) (R := R + ε) zero_le_one (by positivity) hε (fun k => ?_) (fun k hk => ?_) n).trans (by linarith)
    · show (if _ then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num
    · by_contra h; exact hk (if_neg h)
  have hG0 : 0 ≤ ε * ∑ k : ZMod n, G k.valMinAbs := mul_nonneg hε.le (sum_nonneg fun k _ => by
    show 0 ≤ (if _ then (1 : ℝ) else 0); split_ifs <;> norm_num)
  have key : ∀ (x : HiggsIF.Site (ZMod n)) (d : HiggsIF.Dir2), cof ε f (x, d) ^ 2 ≤ ε ^ 3 * A ^ 2 * (G (x 0).valMinAbs * G (x 1).valMinAbs * G (x 2).valMinAbs) := by
    intro x d
    unfold cof
    rw [mul_pow, sqrt_six hε.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h : f (centre ε (x, d)) d.1.1 d.1.2 = 0
    · show f (centre ε (x, d)) d.1.1 d.1.2 ^ 2 ≤ _
      rw [h, zero_pow two_ne_zero]
      have : ∀ k, 0 ≤ G k := fun k => by show 0 ≤ (if _ then (1 : ℝ) else 0); split_ifs <;> norm_num
      have := this (x 0).valMinAbs; have := ‹∀ k, 0 ≤ G k› (x 1).valMinAbs; have := ‹∀ k, 0 ≤ G k› (x 2).valMinAbs
      positivity
    · have h3 : ∀ l, G (x l).valMinAbs = 1 := fun l => if_pos (by
        have h4 := abs_le.1 (hR' _ _ _ h l)
        have h5 : centre ε (x, d) l = ε * ((x l).valMinAbs : ℝ) + ε / 2 * ((if l = d.1.1 then 1 else 0) + (if l = d.1.2 then 1 else 0)) := rfl
        have h6 : 0 ≤ ((if l = d.1.1 then (1 : ℝ) else 0) + (if l = d.1.2 then 1 else 0)) ∧ ((if l = d.1.1 then (1 : ℝ) else 0) + (if l = d.1.2 then 1 else 0)) ≤ 2 := by
          split_ifs <;> norm_num
        rw [h5] at h4
        rw [abs_le]
        constructor <;> nlinarith [h4.1, h4.2, h6.1, h6.2])
      rw [h3, h3, h3]
      show f (centre ε (x, d)) d.1.1 d.1.2 ^ 2 ≤ A ^ 2 * (1 * 1 * 1)
      rw [mul_one, mul_one, mul_one, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA' _ _ _) 2
  rw [sum_plaq]
  have h7 : ∀ x : HiggsIF.Site (ZMod n), cof ε f (x, HiggsIF.d01) ^ 2 + cof ε f (x, HiggsIF.d02) ^ 2 + cof ε f (x, HiggsIF.d12) ^ 2 ≤
      3 * (ε ^ 3 * A ^ 2 * (G (x 0).valMinAbs * G (x 1).valMinAbs * G (x 2).valMinAbs)) := fun x => by
    linarith [key x HiggsIF.d01, key x HiggsIF.d02, key x HiggsIF.d12]
  refine (sum_le_sum fun x _ => h7 x).trans ?_
  rw [← mul_sum, ← mul_sum, sum_site (fun k => G k.valMinAbs) (fun k => G k.valMinAbs) (fun k => G k.valMinAbs)]
  have h8 : ε ^ 3 * A ^ 2 * ((∑ k : ZMod n, G k.valMinAbs) * (∑ k : ZMod n, G k.valMinAbs) * ∑ k : ZMod n, G k.valMinAbs) = A ^ 2 * (ε * ∑ k : ZMod n, G k.valMinAbs) ^ 3 := by ring
  rw [h8]
  gcongr

theorem int8 (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) (y : HiggsIF.Plaq (ZMod n) → ℝ) : Integrable (fun ω => lin n y ω ^ 8) (TorusLibF.muT n c) := by
  have h1 := MomentsP8.integrable_exp_lin n c y
  have h2 := MomentsP8.integrable_exp_lin n c (fun p => -y p)
  refine ((h1.add h2).const_mul 40320).mono' ((lin_meas n y).pow_const 8).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  show ‖lin n y ω ^ 8‖ ≤ 40320 * (Real.exp (lin n y ω) + Real.exp (∑ p, -y p * ω.1 p))
  have e : ∑ p, -y p * ω.1 p = -lin n y ω := by
    unfold lin; rw [← sum_neg_distrib]; exact sum_congr rfl fun p _ => by ring
  rw [e, Real.norm_eq_abs, abs_pow]
  have h := Real.pow_div_factorial_le_exp |lin n y ω| (abs_nonneg _) 8
  have h3 : Real.exp |lin n y ω| ≤ Real.exp (lin n y ω) + Real.exp (-lin n y ω) := by
    rcases abs_cases (lin n y ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-lin n y ω)]
    · linarith [Real.exp_pos (lin n y ω)]
  have e4 : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [e4, div_le_iff₀ (by norm_num)] at h
  linarith

/-- the eighth moment. -/
theorem eighth (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) (y : HiggsIF.Plaq (ZMod n) → ℝ) (he : Even n) {M : ℝ} (hM : ∑ p, y p ^ 2 ≤ M) :
    ∫ ω, lin n y ω ^ 8 ∂(nuP n c) ≤ 800 * M ^ 4 := by
  have g := (interface_proved.gaussianMoments c n he y).2.2 4 (by norm_num)
  change HiggsIF.torusExp (ZMod n) c (fun ω => lin n y ω ^ 8) ≤ _ at g
  rw [tor_nu (int8 n c y)] at g
  refine g.trans ?_
  have S0 : 0 ≤ ∑ p, y p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize ∑ p, y p ^ 2 = S at hM S0
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_pos 1
  have e2 : Real.exp 1 ^ 4 ≤ 81 := (pow_le_pow_left₀ e0.le (show Real.exp 1 ≤ 3 by linarith) 4).trans (by norm_num)
  have e3 : (((2 * 4 : ℕ).factorial : ℕ) : ℝ) * (Real.exp 1 * S / (2 * ((4 : ℕ) : ℝ))) ^ 4 = 40320 / 4096 * (Real.exp 1 ^ 4 * S ^ 4) := by
    have : (((2 * 4 : ℕ).factorial : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [this]; push_cast; ring
  rw [e3]
  have e5 := mul_le_mul e2 (pow_le_pow_left₀ S0 hM 4) (by positivity) (by norm_num)
  have e6 : 0 ≤ M ^ 4 := by positivity
  linarith

variable {k : ℕ}

/-- the vector of the smeared fields on the box. -/
def vecB (δ₀ : ℝ) (N n : ℕ) [NeZero n] (f : Fin k → Source) (ω : HiggsIF.Cfg (ZMod n)) : Vec k :=
  WithLp.toLp 2 fun i => lin n (cof (eps δ₀ N) (f i)) ω

theorem vecB_meas (δ₀ : ℝ) (N n : ℕ) [NeZero n] (f : Fin k → Source) : Measurable (vecB δ₀ N n f) :=
  (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable.comp (measurable_pi_iff.2 fun _ => lin_meas n _)

/-- the law of the smeared fields on the box. -/
def lawB [LamR] (δ₀ ℓ dm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] (f : Fin k → Source) : Measure (Vec k) := (nuP n (goalCoeffs δ₀ ℓ N dm hδ)).map (vecB δ₀ N n f)

/-- **the box functional is the characteristic function of this law.** -/
theorem lawB_char [LamR] (δ₀ ℓ dm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] (f : Fin k → Source) (t : Vec k) :
    charFun (lawB δ₀ ℓ dm hδ N n f) t = Zbox δ₀ ℓ dm N n (∑ i, t i • f i) := by
  rw [R2.Zbox_eq δ₀ ℓ dm hδ, tor_nu (TorusLibF.integrable_of_bdd n _ _ (R2.obs_meas δ₀ N n _) ⟨1, fun ω => (R2.obs_norm δ₀ N n _ ω).le⟩), charFun_apply, lawB,
    integral_map (vecB_meas δ₀ N n f).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show Complex.exp (((inner ℝ (vecB δ₀ N n f ω) t : ℝ) : ℂ) * Complex.I) = R2.obs δ₀ N n (∑ i, t i • f i) ω
  unfold R2.obs
  rw [mul_comm]
  congr 3
  rw [PiLp.inner_apply, mul_sum]
  have e : ∀ i, inner ℝ ((vecB δ₀ N n f ω) i) (t i) = ∑ p, t i * (cof (eps δ₀ N) (f i) p * ω.1 p) := fun i => by
    show t i * lin n (cof (eps δ₀ N) (f i)) ω = _
    unfold lin; rw [mul_sum]
  rw [sum_congr rfl fun i _ => e i, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [cof, Pi.smul_apply, smul_eq_mul]
  ring

theorem lawB_good [LamR] (δ₀ ℓ dm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] (he : Even n) (f : Fin k → Source) {M : ℝ}
    (hM : ∀ i, ∑ p, cof (n := n) (eps δ₀ N) (f i) p ^ 2 ≤ M) : Good (800 * M ^ 4) (lawB δ₀ ℓ dm hδ N n f) := by
  have hm := vecB_meas δ₀ N n f
  have m8 : ∀ i, AEStronglyMeasurable (fun x : Vec k => x i ^ 8) ((nuP n (goalCoeffs δ₀ ℓ N dm hδ)).map (vecB δ₀ N n f)) := fun i => (show Measurable fun x : Vec k => x i ^ 8 by fun_prop).aestronglyMeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [lawB, integrable_map_measure (m8 i) hm.aemeasurable]
    exact int_nu (int8 n _ (cof (eps δ₀ N) (f i)))
  · rw [lawB, integral_map hm.aemeasurable (m8 i)]
    exact eighth n _ (cof (eps δ₀ N) (f i)) he (hM i)
  · rw [lawB, integral_map hm.aemeasurable (ccoord i).measurable.aestronglyMeasurable]
    have g := (interface_proved.gaussianMoments (goalCoeffs δ₀ ℓ N dm hδ) n he (cof (eps δ₀ N) (f i))).1
    change HiggsIF.torusExp (ZMod n) _ (lin n (cof (eps δ₀ N) (f i))) = 0 at g
    rw [tor_nu (int1 n _ _)] at g
    exact g

theorem sum_test (f : Fin k → Source) (hf : ∀ i, IsTest (f i)) (t : Fin k → ℝ) : IsTest (∑ i, t i • f i) := by
  classical
  have h : ∀ S : Finset (Fin k), IsTest (∑ i ∈ S, t i • f i) := fun S => by
    induction S using Finset.induction_on with
    | empty => rw [sum_empty]; exact R2.isTest_zero
    | insert a S ha ih => rw [sum_insert ha]; exact isTest_add_B (NGG1.isTest_smul _ (hf a)) ih
  exact h _

/-- **the law of `k` smeared fields in the limit.** For every continuum limit `Z` of the model (any counterterm) and every finite family of test sources
`f 0, …, f (k-1)` there is a probability measure on `ℝ^k` with the characteristic function `t ↦ Z (∑ t i • f i)`, mean 0 and finite eighth moments. -/
theorem limit_law [LamR] {δ₀ ℓ : ℝ} (hδ : 0 < δ₀) {j N₀ : ℕ} (hj : 0 < j) (hje : Even j) {δm : ℕ → ℕ → ℝ} {Zlev : ℕ → Source → ℂ}
    (H : ∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) {Z : Source → ℂ} (hZ : IsContinuumLimit Zlev Z) (f : Fin k → Source) (hf : ∀ i, IsTest (f i))
    {M : ℝ} (hM : ∀ i, ∀ (N n : ℕ) [NeZero n], ∑ p, cof (n := n) (eps δ₀ N) (f i) p ^ 2 ≤ M) :
    ∃ ν : Measure (Vec k), Good (800 * M ^ 4) ν ∧ ∀ t : Vec k, charFun ν t = Z (∑ i, t i • f i) := by
  have hlev : ∀ N, N₀ ≤ N → ∃ ν : Measure (Vec k), Good (800 * M ^ 4) ν ∧ ∀ t : Vec k, charFun ν t = Zlev N (∑ i, t i • f i) := by
    intro N hN
    obtain ⟨nk, -, hadm, hl⟩ := H N hN
    have hne : ∀ a, NeZero (nk a) := fun a => ⟨admissible_ne_zero j N _ hj (hadm a)⟩
    refine good_limit (ν := fun a => lawB δ₀ ℓ (δm N (nk a)) hδ N (nk a) f) (fun a => lawB_good δ₀ ℓ _ hδ N (nk a) (admissible_even j N _ hje (hadm a)) f fun i => hM i N (nk a)) fun t => ?_
    simp_rw [lawB_char]
    exact hl _ (sum_test f hf _)
  obtain ⟨Nk, hm, hl, -, -⟩ := hZ
  have h1 : ∀ a, ∃ ν : Measure (Vec k), Good (800 * M ^ 4) ν ∧ ∀ t : Vec k, charFun ν t = Zlev (Nk (a + N₀)) (∑ i, t i • f i) := fun a =>
    hlev _ ((Nat.le_add_left _ _).trans (hm.id_le _))
  choose ν g1 g2 using h1
  refine good_limit g1 fun t => ?_
  simp_rw [g2]
  exact (hl _ (sum_test f hf _)).comp (tendsto_add_atTop_nat N₀)

end

end R6

end

/-! # PART A 1: what `NonGauss` says for a limit of the model; PART B (iii) -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean LowP DerP
open scoped BigOperators

namespace R6

noncomputable section

/-- a continuum limit of the model, for any counterterm. -/
structure Lim [LamR] (Z : Source → ℂ) : Prop where
  ex : ∃ (δ₀ ℓ : ℝ) (_ : 0 < δ₀) (j N₀ : ℕ) (_ : 0 < j) (_ : Even j) (δm : ℕ → ℕ → ℝ) (Zlev : ℕ → Source → ℂ),
    (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧ IsContinuumLimit Zlev Z

/-! ## the law of finitely many smeared fields -/

theorem lim_law [LamR] {Z : Source → ℂ} (hZ : Lim Z) {k : ℕ} (f : Fin k → Source) (hf : ∀ i, IsTest (f i)) :
    ∃ (M : ℝ) (ν : Measure (Vec k)), Good M ν ∧ ∀ t : Vec k, charFun ν t = Z (∑ i, t i • f i) := by
  obtain ⟨δ₀, ℓ, hδ, j, N₀, hj, hje, δm, Zlev, H, hZ⟩ := hZ.ex
  choose M h0 hM using fun i => cof_bdd hδ (hf i)
  obtain ⟨ν, h1, h2⟩ := limit_law hδ hj hje H hZ f hf (M := ∑ i, M i) fun i N n _ => (hM i N n).trans (single_le_sum (fun i _ => h0 i) (mem_univ i))
  exact ⟨_, ν, h1, h2⟩

/-- **along every test source the limit is the characteristic function of a probability measure on `ℝ`** with mean 0 and finite eighth moment. -/
theorem law_one [LamR] {Z : Source → ℂ} (hZ : Lim Z) {g : Source} (hg : IsTest g) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ s : ℝ, charFun ν s = Z (s • g)) ∧ Integrable (fun x => x ^ 8) ν ∧ ∫ x, x ∂ν = 0 := by
  obtain ⟨M, ν, h1, h2⟩ := lim_law hZ (fun _ : Fin 1 => g) fun _ => hg
  have hm : Measurable fun x : Vec 1 => x 0 := by fun_prop
  have := h1.pr
  refine ⟨ν.map fun x => x 0, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun s => ?_, ?_, ?_⟩
  · have e := h2 (EuclideanSpace.single 0 s)
    rw [Fin.sum_univ_one] at e
    have e1 : (EuclideanSpace.single (0 : Fin 1) s : Vec 1) 0 = s := by simp
    rw [e1] at e
    rw [← e, charFun_apply, charFun_apply, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show Complex.exp (((inner ℝ (x 0) s : ℝ) : ℂ) * Complex.I) = Complex.exp (((inner ℝ x (EuclideanSpace.single (0 : Fin 1) s) : ℝ) : ℂ) * Complex.I)
    rw [PiLp.inner_apply, Fin.sum_univ_one, e1]
  · rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hm.aemeasurable]; exact h1.i8 0
  · rw [integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]; exact h1.m1 0

/-! ## the Taylor form and the moments -/

theorem int_lin3 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g h : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) (a b c : ℝ) :
    ∫ ω, (a * f ω + b * g ω + c * h ω) ∂ν = a * ∫ ω, f ω ∂ν + b * ∫ ω, g ω ∂ν + c * ∫ ω, h ω ∂ν := by
  have h1 : Integrable (fun ω => a * f ω) ν := hf.const_mul a
  have h2 : Integrable (fun ω => b * g ω) ν := hg.const_mul b
  have h3 : Integrable (fun ω => c * h ω) ν := hh.const_mul c
  have h4 : Integrable (fun ω => a * f ω + b * g ω) ν := h1.add h2
  rw [integral_add h4 h3, integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul]

theorem tay_unique {F : ℝ → ℂ} {μ ν : Fin 5 → ℝ} {C C' : ℝ} (h1 : ∀ s : ℝ, ‖F s - tay4 μ s‖ ≤ C * |s| ^ 5) (h2 : ∀ s : ℝ, ‖F s - tay4 ν s‖ ≤ C' * |s| ^ 5) : μ = ν := by
  refine NGG1.eq_of_coefD μ ν (NGG1.coeff_zero 1 one_pos 5 _ (C + C') fun s hs _ => ?_)
  rw [NGG1.sum_coefD]
  have e1 := h1 s
  have e2 := h2 s
  rw [abs_of_pos hs] at e1 e2
  calc ‖tay4 μ s - tay4 ν s‖ = ‖(F s - tay4 ν s) - (F s - tay4 μ s)‖ := by congr 1; ring
    _ ≤ ‖F s - tay4 ν s‖ + ‖F s - tay4 μ s‖ := norm_sub_le _ _
    _ ≤ (C + C') * s ^ 5 := by linarith

theorem law_tay {ν : Measure ℝ} [IsProbabilityMeasure ν] (h8 : Integrable (fun x => x ^ 8) ν) :
    ∃ C : ℝ, ∀ s : ℝ, ‖charFun ν s - tay4 (fun k => ∫ x, x ^ (k : ℕ) ∂ν) s‖ ≤ C * |s| ^ 5 := by
  have h6 : Integrable (fun x : ℝ => x ^ 6) ν := by
    refine ((integrable_const (1 : ℝ)).add h8).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    show ‖x ^ 6‖ ≤ 1 + x ^ 8
    rw [Real.norm_eq_abs, abs_pow]; exact pow8 _ (by norm_num)
  refine ⟨4 * (1 + ∫ x, x ^ 6 ∂ν), fun s => ?_⟩
  have h := NgS.char_tay (Y := fun x : ℝ => x) measurable_id h6 le_rfl s
  convert h using 3
  rw [charFun_apply_real]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show Complex.exp ((s : ℂ) * x * Complex.I) = Complex.exp (Complex.I * ((s * x : ℝ) : ℂ))
  congr 1; push_cast; ring

/-- **(iii)** for a limit of the model the numbers `μ` of a Taylor form of order 4 are the moments of the smeared field: `μ 0 = 1`, `μ 1 = 0`, and the fourth cumulant is `μ 4 - 3 (μ 2)²`. -/
theorem tay_moments [LamR] {Z : Source → ℂ} (hZ : Lim Z) {g : Source} (hg : IsTest g) {μ : Fin 5 → ℝ} {C : ℝ} (h : ∀ s : ℝ, ‖Z (s • g) - tay4 μ s‖ ≤ C * |s| ^ 5) :
    μ 0 = 1 ∧ μ 1 = 0 ∧ cum4 μ = μ 4 - 3 * μ 2 ^ 2 ∧ 0 ≤ μ 2 ∧ μ 2 ^ 2 ≤ μ 4 ∧
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ s : ℝ, charFun ν s = Z (s • g)) ∧ Integrable (fun x => x ^ 8) ν ∧ ∀ k : Fin 5, μ k = ∫ x, x ^ (k : ℕ) ∂ν := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := law_one hZ hg
  obtain ⟨C', h5⟩ := law_tay h3
  simp_rw [h2] at h5
  have e := tay_unique h h5
  have ip : ∀ n : ℕ, n ≤ 8 → Integrable (fun x : ℝ => x ^ n) ν := fun n hn => by
    refine ((integrable_const (1 : ℝ)).add h3).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    show ‖x ^ n‖ ≤ 1 + x ^ 8
    rw [Real.norm_eq_abs, abs_pow]; exact pow8 _ hn
  have e0 : μ 0 = 1 := by rw [e]; simp
  have e1 : μ 1 = 0 := by rw [e]; simpa using h4
  have e2 : μ 2 = ∫ x, x ^ 2 ∂ν := by rw [e]; rfl
  have e4 : μ 4 = ∫ x, x ^ 4 ∂ν := by rw [e]; rfl
  refine ⟨e0, e1, ?_, ?_, ?_, ν, h1, h2, h3, fun k => congrFun e k⟩
  · unfold cum4; rw [e1]; ring
  · rw [e2]; exact integral_nonneg fun x => sq_nonneg _
  · rw [e2, e4]
    generalize hm : ∫ x, x ^ 2 ∂ν = m
    have h6 : 0 ≤ ∫ x, (x ^ 2 - m) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    have h7 : ∫ x, (x ^ 2 - m) ^ 2 ∂ν = ∫ x, x ^ 4 ∂ν - 2 * m * ∫ x, x ^ 2 ∂ν + m ^ 2 := by
      have h8 : (fun x : ℝ => (x ^ 2 - m) ^ 2) = fun x => 1 * x ^ 4 + -2 * m * x ^ 2 + m ^ 2 * (1 : ℝ) := by funext x; ring
      rw [h8, int_lin3 (ip 4 (by norm_num)) (ip 2 (by norm_num)) (integrable_const (1 : ℝ))]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    rw [h7, hm] at h6
    nlinarith

/-! ## what `NonGauss` says for a limit of the model -/

/-- **`NonGauss` in plain words**: for some test source `g` the smeared field `Φ(g)` of the limit is a real random variable whose law is not a normal law
(a point mass counts as a normal law with variance 0). -/
theorem nonGauss_iff_law [LamR] {Z : Source → ℂ} (hZ : Lim Z) : NonGauss Z ↔
    ∃ (g : Source) (ν : Measure ℝ), IsTest g ∧ IsProbabilityMeasure ν ∧ (∀ s : ℝ, charFun ν s = Z (s • g)) ∧ ∀ (m : ℝ) (v : NNReal), ν ≠ ProbabilityTheory.gaussianReal m v := by
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨ν, h1, h2, -, -⟩ := law_one hZ hg
    refine ⟨g, ν, hg, h1, h2, fun m v e => h ⟨m, v, fun s => ?_⟩⟩
    rw [← h2 s, e, ProbabilityTheory.charFun_gaussianReal]
    congr 1; push_cast; ring
  · rintro ⟨g, ν, hg, h1, h2, h⟩
    refine ⟨g, hg, ?_⟩
    rintro ⟨m, b, e⟩
    have hb : 0 ≤ b := by
      by_contra hb
      have h3 := norm_charFun_le_one (μ := ν) 1
      rw [h2, e, Complex.norm_exp] at h3
      have h4 : ((((m * 1 : ℝ) : ℂ) * Complex.I - ((b * 1 ^ 2 / 2 : ℝ) : ℂ)).re) = -(b / 2) := by
        rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re]; ring
      rw [h4] at h3
      have := Real.exp_le_one_iff.1 h3
      linarith
    refine h m b.toNNReal (Measure.ext_of_charFun ?_)
    funext s
    rw [h2, e, ProbabilityTheory.charFun_gaussianReal, Real.coe_toNNReal b hb]
    congr 1
    push_cast; ring

/-- **the complement of `NonGauss` is exactly the Gaussian fields**: `NonGauss` fails iff `Z f = exp (-V f / 2)` with a form `V` that is quadratic on every
plane `a f + b g` of test sources, i.e. iff `Z` is the functional of a centred Gaussian field (any covariance, also a degenerate one). -/
theorem gaussian_iff [LamR] {Z : Source → ℂ} (hZ : Lim Z) : ¬ NonGauss Z ↔
    ∃ V : Source → ℝ, (∀ f, IsTest f → Z f = Complex.exp (((-(V f / 2) : ℝ)) : ℂ)) ∧
      ∀ f g, IsTest f → IsTest g → ∃ c : ℝ, ∀ a b : ℝ, V (a • f + b • g) = a ^ 2 * V f + 2 * a * b * c + b ^ 2 * V g := by
  constructor
  · intro h
    have h1 : ∀ g, IsTest g → ∃ m b : ℝ, ∀ s : ℝ, Z (s • g) = Complex.exp (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)) := fun g hg => by
      by_contra h2; exact h ⟨g, hg, h2⟩
    -- for every law of `Φ(g)`: the exponent is the second moment
    have h2 : ∀ g, IsTest g → ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∀ s : ℝ, charFun ν s = Z (s • g)) → Integrable (fun x => x ^ 8) ν → ∫ x, x ∂ν = 0 →
        Z g = Complex.exp (((-((∫ x, x ^ 2 ∂ν) / 2) : ℝ)) : ℂ) := by
      intro g hg ν a1 a2 a3 a4
      obtain ⟨m, b, e⟩ := h1 g hg
      obtain ⟨C, a5⟩ := law_tay a3
      obtain ⟨s₀, K, b1, b2⟩ := NGG1.gauss_taylor m b
      have e1 : (fun k : Fin 5 => ∫ x, x ^ (k : ℕ) ∂ν) = NGG1.gam m b := by
        refine NGG1.eq_of_coefD _ _ (NGG1.coeff_zero s₀ b1 5 _ (C + K) fun s hs hss => ?_)
        rw [NGG1.sum_coefD]
        have c1 := a5 s
        have c2 := b2 s hs hss
        rw [a2, e s, abs_of_pos hs] at c1
        generalize Complex.exp _ = w at c1 c2
        calc _ = ‖(w - tay4 (NGG1.gam m b) s) - (w - tay4 (fun k => ∫ x, x ^ (k : ℕ) ∂ν) s)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
          _ ≤ (C + K) * s ^ 5 := by linarith
      have e2 : ∫ x, x ∂ν = m := by have := congrFun e1 1; simpa [NGG1.gam] using this
      have e3 : ∫ x, x ^ 2 ∂ν = m ^ 2 + b := by have := congrFun e1 2; simpa [NGG1.gam] using this
      have e4 : m = 0 := by rw [← e2]; exact a4
      have e5 := e 1
      rw [one_smul] at e5
      rw [e5, e3, e4]
      congr 1; push_cast; ring
    classical
    have h3 : ∀ g : Source, ∃ v : ℝ, IsTest g → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ s : ℝ, charFun ν s = Z (s • g)) ∧ Integrable (fun x => x ^ 8) ν ∧ ∫ x, x ∂ν = 0 ∧ ∫ x, x ^ 2 ∂ν = v := fun g => by
      by_cases hg : IsTest g
      · obtain ⟨ν, a1, a2, a3, a4⟩ := law_one hZ hg
        exact ⟨_, fun _ => ⟨ν, a1, a2, a3, a4, rfl⟩⟩
      · exact ⟨0, fun h => absurd h hg⟩
    choose V hV using h3
    refine ⟨V, fun f hf => ?_, fun f g hf hg => ?_⟩
    · obtain ⟨ν, a1, a2, a3, a4, a5⟩ := hV f hf
      rw [h2 f hf ν a1 a2 a3 a4, a5]
    · -- the joint law of `Φ(f), Φ(g)`
      obtain ⟨M, ν, g1, g2⟩ := lim_law hZ (![f, g] : Fin 2 → Source) (by intro i; fin_cases i <;> assumption)
      have := g1.pr
      -- the second moment of `Φ(a f + b g)`
      have key : ∀ a b : ℝ, V (a • f + b • g) = ∫ x : Vec 2, (a * x 0 + b * x 1) ^ 2 ∂ν := by
        intro a b
        have ht : IsTest (a • f + b • g) := isTest_add_B (NGG1.isTest_smul a hf) (NGG1.isTest_smul b hg)
        obtain ⟨ν', a1, a2, a3, a4, a5⟩ := hV _ ht
        have hm : Measurable fun x : Vec 2 => a * x 0 + b * x 1 := by fun_prop
        have e1 : ν' = ν.map fun x => a * x 0 + b * x 1 := by
          have : IsProbabilityMeasure (ν.map fun x : Vec 2 => a * x 0 + b * x 1) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
          refine Measure.ext_of_charFun ?_
          funext s
          have e2 := g2 (WithLp.toLp 2 ![s * a, s * b])
          rw [Fin.sum_univ_two] at e2
          have e3 : (WithLp.toLp 2 ![s * a, s * b] : Vec 2) 0 • (![f, g] : Fin 2 → Source) 0 + (WithLp.toLp 2 ![s * a, s * b] : Vec 2) 1 • (![f, g] : Fin 2 → Source) 1 = s • (a • f + b • g) := by
            show (s * a) • f + (s * b) • g = _
            rw [smul_add, smul_smul, smul_smul]
          rw [e3] at e2
          rw [a2, ← e2, charFun_apply, charFun_apply, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          show Complex.exp (((inner ℝ x (WithLp.toLp 2 ![s * a, s * b] : Vec 2) : ℝ) : ℂ) * Complex.I) = Complex.exp (((inner ℝ (a * x 0 + b * x 1) s : ℝ) : ℂ) * Complex.I)
          congr 3
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          show (s * a) * x 0 + (s * b) * x 1 = s * (a * x 0 + b * x 1)
          ring
        rw [← a5, e1, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      have i0 := g1.ipow 0 (n := 2) (by norm_num)
      have i1 := g1.ipow 1 (n := 2) (by norm_num)
      have i01 : Integrable (fun x : Vec 2 => x 0 * x 1) ν := by
        refine (i0.add i1).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
        show ‖x 0 * x 1‖ ≤ x 0 ^ 2 + x 1 ^ 2
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
      have key2 : ∀ a b : ℝ, V (a • f + b • g) = a ^ 2 * ∫ x : Vec 2, x 0 ^ 2 ∂ν + 2 * a * b * ∫ x : Vec 2, x 0 * x 1 ∂ν + b ^ 2 * ∫ x : Vec 2, x 1 ^ 2 ∂ν := by
        intro a b
        rw [key]
        have e : (fun x : Vec 2 => (a * x 0 + b * x 1) ^ 2) = fun x => a ^ 2 * x 0 ^ 2 + 2 * a * b * (x 0 * x 1) + b ^ 2 * x 1 ^ 2 := by funext x; ring
        rw [e, int_lin3 i0 i01 i1]
      have kf := key2 1 0
      have kg := key2 0 1
      rw [one_smul, zero_smul, add_zero] at kf
      rw [one_smul, zero_smul, zero_add] at kg
      refine ⟨∫ x : Vec 2, x 0 * x 1 ∂ν, fun a b => ?_⟩
      rw [key2, kf, kg]; ring
  · rintro ⟨V, h1, h2⟩ ⟨g, hg, h⟩
    refine h ⟨0, V g, fun s => ?_⟩
    obtain ⟨c, hc⟩ := h2 g g hg hg
    have e := hc s 0
    rw [zero_smul, add_zero] at e
    rw [h1 _ (NGG1.isTest_smul s hg), e]
    congr 1; push_cast; ring

end

end R6

end

/-! # PART A 2: a limit with a gap is not a mixture; the contact factor -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean
open scoped BigOperators

namespace R6

noncomputable section

/-! ## a limit with a gap is not a mixture -/

/-- `e(f)`. -/
def one (f : Source) : Elt := ⟨1, fun _ => 1, fun _ => f⟩

theorem one_pos' {f : Source} (hf : IsTest f) (hf' : PositiveTime f) : (one f).IsPos := fun _ => ⟨hf, hf'⟩
theorem one_val (Z : Source → ℂ) (f : Source) : Sval Z (one f) = Z f := by
  show ∑ _i : Fin 1, (1 : ℂ) * Z f = Z f
  rw [Fin.sum_univ_one, one_mul]
theorem one_form (Z : Source → ℂ) (f : Source) : Sform Z (one f) (one f) = Z (f - θ f) := by
  show ∑ _i : Fin 1, ∑ _j : Fin 1, star (1 : ℂ) * 1 * Z (f - θ f) = Z (f - θ f)
  rw [Fin.sum_univ_one, Fin.sum_univ_one, star_one, one_mul, one_mul]
theorem one_shift (Z : Source → ℂ) (t : ℝ) (f : Source) : SformShift Z t (one f) (one f) = Z (shift t f - θ f) := by
  show ∑ _i : Fin 1, ∑ _j : Fin 1, star (1 : ℂ) * 1 * Z (shift t f - θ f) = Z (shift t f - θ f)
  rw [Fin.sum_univ_one, Fin.sum_univ_one, star_one, one_mul, one_mul]

theorem shift_theta (t : ℝ) (f : Source) : shift t f - θ (shift t f) = shift (-t) (shift (2 * t) f - θ f) := by
  funext x i k
  simp only [shift, θ, Pi.sub_apply]
  have h1 : (x - (-t) • (Pi.single 2 1 : R3)) - (2 * t) • (Pi.single 2 1 : R3) = x - t • (Pi.single 2 1 : R3) := by
    funext l; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : timeRefl x - t • (Pi.single 2 1 : R3) = timeRefl (x - (-t) • (Pi.single 2 1 : R3)) := by
    funext l; fin_cases l <;> simp [timeRefl, sgn] <;> ring
  rw [h1, h2]

/-- **a limit with a gap is not a mixture**: if `Z = w Z₁ + (1 - w) Z₂` with `0 < w < 1`, `Z₁`, `Z₂` reflection positive, `Z₁` invariant under time translations and
normalised, then `Z₁ = Z` on the test sources. So a mixture of two different theories (phases, sectors, Gaussian or not) has no gap. -/
theorem not_mixture {Z Z₁ Z₂ : Source → ℂ} {w μ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hmix : ∀ f, IsTest f → Z f = w * Z₁ f + (1 - w) * Z₂ f)
    (hR : ReflectionPositive Z) (h0 : Z 0 = 1) (hT : TimeInvariant Z) (hμ : 0 < μ) (hG : Gap μ Z)
    (hR₁ : ReflectionPositive Z₁) (h1 : Z₁ 0 = 1) (hT₁ : TimeInvariant Z₁) (hR₂ : ReflectionPositive Z₂) : ∀ f, IsTest f → Z₁ f = Z f := by
  -- first at positive time
  have key : ∀ f, IsTest f → PositiveTime f → Z₁ f = Z f := by
    intro f hf hf'
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (Sform Z (one f) (one f)).re := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by rw [hS]; exact (hR _ (one_pos' hf hf')).1
    have main : ∀ t : ℝ, 0 ≤ t → w * ‖Z₁ f - Z f‖ ^ 2 ≤ Real.exp (-2 * μ * t) * S := by
      intro t ht
      have p1 := isTest_shift_B t f hf
      have p2 := R3.shift_pos ht hf'
      have pa := one_pos' p1 p2
      have ps := R3.sh_pos pa (Z f)
      -- the form of `e(f_t) - Z f`
      have a1 := (R3.defect_nonneg hR h0 (one (shift t f)) pa).2.2
      rw [one_val, hT t f hf] at a1
      have a2 : (Sform Z (R3.sh (one (shift t f)) (Z f)) (R3.sh (one (shift t f)) (Z f))) =
          w * Sform Z₁ (R3.sh (one (shift t f)) (Z f)) (R3.sh (one (shift t f)) (Z f)) + (1 - w) * Sform Z₂ (R3.sh (one (shift t f)) (Z f)) (R3.sh (one (shift t f)) (Z f)) := by
        unfold Sform
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [hmix _ (isTest_sub_B _ _ (ps k).1 (isTest_theta_B _ (ps i).1))]; ring
      have a3 := (hR₂ _ ps).1
      have a4 := R3.sh_form Z₁ (one (shift t f)) (Z f) h1
      have a5 := (R3.defect_nonneg hR₁ h1 (one (shift t f)) pa).2.1
      rw [R3.sbar_eq hR₁ _ pa, one_val, hT₁ t f hf] at a4
      rw [one_val, hT₁ t f hf] at a5
      have a6 : ‖Z₁ f - Z f‖ ^ 2 ≤ (Sform Z₁ (R3.sh (one (shift t f)) (Z f)) (R3.sh (one (shift t f)) (Z f))).re := by
        rw [a4]
        have e1 : ‖Z₁ f - Z f‖ ^ 2 = ‖Z₁ f‖ ^ 2 + (star (Z f) * Z f - star (Z f) * Z₁ f - star (Z₁ f) * Z f).re := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
          simp [Complex.mul_re, Complex.sub_re]; ring
        rw [Complex.add_re, e1]
        linarith
      -- the gap
      have a7 : Sform Z (one (shift t f)) (one (shift t f)) = SformShift Z (2 * t) (one f) (one f) := by
        rw [one_form, one_shift, shift_theta, hT _ _ (isTest_sub_B _ _ (isTest_shift_B _ f hf) (isTest_theta_B f hf))]
      have a8 := hG (one f) (one f) (one_pos' hf hf') (one_pos' hf hf') (2 * t) (by linarith)
      rw [R3.prod_eq hR _ (one_pos' hf hf'), one_val, ← hS] at a8
      have a9 : ‖SformShift Z (2 * t) (one f) (one f) - ((‖Z f‖ ^ 2 : ℝ) : ℂ)‖ ≤ Real.exp (-2 * μ * t) * S := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have e : Real.exp (-2 * μ * (2 * t)) = Real.exp (-2 * μ * t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [e] at a8
        exact a8.trans (le_of_eq (by ring))
      rw [← a7, ← a1] at a9
      have a10 := (Complex.re_le_norm _).trans a9
      rw [a2, Complex.add_re, show ((1 : ℂ) - w) = ((1 - w : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at a10
      have a11 := mul_nonneg (sub_nonneg.2 hw1.le) a3
      have a12 := mul_le_mul_of_nonneg_left a6 hw0.le
      linarith
    have hlim : Tendsto (fun t : ℝ => Real.exp (-2 * μ * t) * S) atTop (𝓝 (0 * S)) := by
      refine Tendsto.mul_const S (Real.tendsto_exp_atBot.comp ?_)
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    rw [zero_mul] at hlim
    have h3 : w * ‖Z₁ f - Z f‖ ^ 2 ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t ht => main t ht⟩)
    have h4 : ‖Z₁ f - Z f‖ ^ 2 ≤ 0 := by
      by_contra h
      have := mul_pos hw0 (not_le.1 h)
      linarith
    have h5 : ‖Z₁ f - Z f‖ = 0 := by
      have := le_antisymm h4 (sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  -- a translation moves the support to positive time
  intro f hf
  obtain ⟨R, hR'⟩ := hf.2.1.isCompact.isBounded.exists_norm_le
  have hp : PositiveTime (shift (R + 1) f) := by
    intro x hx
    have h := hR' _ (LimP.shift_supp _ _ hx)
    have h2 := (abs_le.1 (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (x - (R + 1) • (Pi.single 2 1 : R3)) 2)).trans h)).1
    have h3 : (x - (R + 1) • (Pi.single 2 1 : R3)) 2 = x 2 - (R + 1) := by simp
    rw [h3] at h2
    show 0 < x 2
    linarith
  rw [← hT₁ (R + 1) f hf, ← hT (R + 1) f hf]
  exact key _ (isTest_shift_B _ f hf) hp

/-! ## a contact factor -/

/-- the functional of an ultralocal field on the time axis (a compound Poisson noise): it couples nothing at different points. -/
def Uc (f : Source) : ℝ := Real.exp (-∫ s, (1 - Real.cos (R3.ln f s)))

theorem Uc_pos (f : Source) : 0 < Uc f := Real.exp_pos _

theorem cos_int {u : ℝ → ℝ} (hu : R3.CC u) : Integrable fun s => 1 - Real.cos (u s) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_const.sub (Real.continuous_cos.comp hu.c)) ?_
  refine HasCompactSupport.intro hu.s.isCompact fun s hs => ?_
  rw [image_eq_zero_of_notMem_tsupport hs]; simp

theorem Uc_shift (t : ℝ) (f : Source) : Uc (shift t f) = Uc f := by
  unfold Uc
  rw [R3.ln_shift, integral_sub_right_eq_self (fun s => 1 - Real.cos (R3.ln f s)) t]

theorem Uc_neg (f : Source) : Uc (-f) = Uc f := by
  unfold Uc
  rw [R3.ln_neg]; simp only [Real.cos_neg]

theorem Uc_theta (f : Source) : Uc (θ f) = Uc f := by
  unfold Uc
  rw [R3.ln_theta, integral_neg_eq_self (fun s => 1 - Real.cos (R3.ln f s))]

/-- sources with disjoint supports on the time axis: the factor is multiplicative. -/
theorem Uc_mul {f g : Source} (hf : IsTest f) (hg : IsTest g) (h : ∀ s, R3.ln f s = 0 ∨ R3.ln g s = 0) : Uc (f + g) = Uc f * Uc g := by
  unfold Uc
  rw [← Real.exp_add, ← neg_add, ← integral_add (cos_int (R3.ln_cc hf)) (cos_int (R3.ln_cc hg))]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  show 1 - Real.cos (R3.ln f s + R3.ln g s) = 1 - Real.cos (R3.ln f s) + (1 - Real.cos (R3.ln g s))
  rcases h s with h | h <;> rw [h] <;> simp

theorem Uc_pair {f g : Source} (hf : IsTest f) (hf' : PositiveTime f) (hg : IsTest g) (hg' : PositiveTime g) {t : ℝ} (ht : 0 ≤ t) :
    Uc (shift t g - θ f) = Uc f * Uc g := by
  have p1 := isTest_shift_B t g hg
  have p2 := R3.shift_pos ht hg'
  rw [sub_eq_add_neg, Uc_mul p1 (isTest_neg_A (isTest_theta_B f hf)) fun s => ?_, Uc_shift, Uc_neg, Uc_theta, mul_comm]
  rcases le_total s 0 with hs | hs
  · exact Or.inl (R3.ln_pos p2 hs)
  · refine Or.inr ?_
    show -(R3.ln (θ f) s) = 0
    rw [R3.ln_theta]
    show -(R3.ln f (-s)) = 0
    rw [R3.ln_pos hf' (by linarith), neg_zero]

/-- the functional `Z₀` with the contact factor. -/
def Wc (Z₀ : Source → ℂ) (f : Source) : ℂ := Z₀ f * (Uc f : ℝ)

/-- the change of the coefficients that absorbs the factor. -/
def scl (a : Elt) : Elt := ⟨a.len, fun i => a.c i * ((Uc (a.f i) : ℝ) : ℂ), a.f⟩

theorem scl_pos {a : Elt} (h : a.IsPos) : (scl a).IsPos := h

/-- **the contact factor does not change the theory**: all scalar products at positive times and all transfer matrix elements of `Wc Z₀` are those of `Z₀` between rescaled vectors. -/
theorem Wc_shift (Z₀ : Source → ℂ) {a b : Elt} (ha : a.IsPos) (hb : b.IsPos) {t : ℝ} (ht : 0 ≤ t) : SformShift (Wc Z₀) t a b = SformShift Z₀ t (scl a) (scl b) := by
  unfold SformShift
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  show star (a.c i) * b.c k * (Z₀ (shift t (b.f k) - θ (a.f i)) * ((Uc (shift t (b.f k) - θ (a.f i)) : ℝ) : ℂ)) =
    star (a.c i * ((Uc (a.f i) : ℝ) : ℂ)) * (b.c k * ((Uc (b.f k) : ℝ) : ℂ)) * Z₀ (shift t (b.f k) - θ (a.f i))
  rw [Uc_pair (ha i).1 (ha i).2 (hb k).1 (hb k).2 ht, star_mul', R3.star_re]
  push_cast; ring

theorem Wc_form (Z₀ : Source → ℂ) {a b : Elt} (ha : a.IsPos) (hb : b.IsPos) : Sform (Wc Z₀) a b = Sform Z₀ (scl a) (scl b) := by
  rw [← R3.Sform_shift0, ← R3.Sform_shift0, Wc_shift Z₀ ha hb le_rfl]

theorem Wc_val (Z₀ : Source → ℂ) (a : Elt) : Sval (Wc Z₀) a = Sval Z₀ (scl a) := by
  unfold Sval
  refine sum_congr rfl fun i _ => ?_
  show a.c i * (Z₀ (a.f i) * ((Uc (a.f i) : ℝ) : ℂ)) = a.c i * ((Uc (a.f i) : ℝ) : ℂ) * Z₀ (a.f i)
  ring

theorem Wc_bar (Z₀ : Source → ℂ) (a : Elt) : Sbar (Wc Z₀) a = Sbar Z₀ (scl a) := by
  unfold Sbar
  refine sum_congr rfl fun i _ => ?_
  show star (a.c i) * (Z₀ (-(θ (a.f i))) * ((Uc (-(θ (a.f i))) : ℝ) : ℂ)) = star (a.c i * ((Uc (a.f i) : ℝ) : ℂ)) * Z₀ (-(θ (a.f i)))
  rw [Uc_neg, Uc_theta, star_mul', R3.star_re]; ring

/-- the inverse change of the coefficients. -/
def scl' (a : Elt) : Elt := ⟨a.len, fun i => a.c i * (((Uc (a.f i))⁻¹ : ℝ) : ℂ), a.f⟩

theorem scl_scl' (a : Elt) : scl (scl' a) = a := by
  obtain ⟨n, c, f⟩ := a
  unfold scl scl'
  congr 1
  funext i
  show c i * (((Uc (f i))⁻¹ : ℝ) : ℂ) * ((Uc (f i) : ℝ) : ℂ) = c i
  rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Uc_pos _).ne', Complex.ofReal_one, mul_one]

/-- every clause on the limit survives the contact factor. -/
theorem contact_clauses {Z₀ : Source → ℂ} {μ : ℝ} (h1 : TimeInvariant Z₀) (h2 : TimeContinuous Z₀) (h3 : ReflectionPositive Z₀) (h4 : Gap μ Z₀) (h5 : NonTriv Z₀) :
    TimeInvariant (Wc Z₀) ∧ TimeContinuous (Wc Z₀) ∧ ReflectionPositive (Wc Z₀) ∧ Gap μ (Wc Z₀) ∧ NonTriv (Wc Z₀) := by
  refine ⟨fun t f hf => ?_, fun f₁ f₂ a1 a2 p1 p2 => ?_, fun a ha => ?_, fun a b ha hb t ht => ?_, ?_⟩
  · unfold Wc; rw [h1 t f hf, Uc_shift]
  · have h := (h2 f₁ f₂ a1 a2 p1 p2).mul (continuousOn_const (c := ((Uc f₁ * Uc f₂ : ℝ) : ℂ)))
    refine h.congr fun t ht => ?_
    show Z₀ (shift t f₂ - θ f₁) * ((Uc (shift t f₂ - θ f₁) : ℝ) : ℂ) = _
    rw [Uc_pair a1 p1 a2 p2 ht]; rfl
  · rw [Wc_form Z₀ ha ha]; exact h3 _ (scl_pos ha)
  · rw [Wc_shift Z₀ ha hb ht, Wc_bar, Wc_val, Wc_form Z₀ ha ha, Wc_form Z₀ hb hb]
    exact h4 _ _ (scl_pos ha) (scl_pos hb) t ht
  · obtain ⟨a, ha, hne⟩ := h5
    refine ⟨scl' a, ha, ?_⟩
    rw [Wc_form Z₀ (a := scl' a) (b := scl' a) ha ha, Wc_bar, Wc_val, scl_scl']
    exact hne

end

end R6

end

/-! # PART A 2: a field that is free at different points and satisfies every clause on the limit -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean
open scoped BigOperators

namespace R6

noncomputable section

/-! ## the contact factor makes a free field non-Gaussian -/

theorem cos_tay (y : ℝ) : |(1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24)| ≤ 4 * |y| ^ 5 := by
  have h := (Complex.abs_re_le_norm _).trans (NgS.exp_five y)
  have e : (Complex.exp (Complex.I * y) - ∑ k ∈ range 5, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)).re = Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24) := by
    have e1 : ∑ k ∈ range 5, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ) = ((1 - y ^ 2 / 2 + y ^ 4 / 24 : ℝ) : ℂ) + ((y - y ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      linear_combination ((y : ℂ) ^ 2 / 2 + (y : ℂ) ^ 3 / 6 * Complex.I + (y : ℂ) ^ 4 / 24 * (Complex.I ^ 2 - 1)) * Complex.I_sq
    rw [e1, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    ring
  rw [e] at h
  rw [abs_sub_comm] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; ring

theorem tay4_even (α γ s : ℝ) : tay4 ![1, 0, α, 0, γ] s = ((1 - α * s ^ 2 / 2 + γ * s ^ 4 / 24 : ℝ) : ℂ) := by
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [tay4, Fin.sum_univ_five]
  simp only [Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, Nat.factorial]
  push_cast
  linear_combination ((s : ℂ) ^ 2 * α / 2 + (s : ℂ) ^ 4 * γ / 24 * (Complex.I ^ 2 - 1)) * Complex.I_sq

/-- the exponential of an even polynomial of order 4 with an error of order 5: the fourth cumulant is the coefficient `β`. -/
theorem exp_form {E : ℝ → ℝ} {α β R : ℝ} (hR : 0 ≤ R) (h : ∀ s, |E s - (α * s ^ 2 / 2 - β * s ^ 4 / 24)| ≤ R * |s| ^ 5) (h0 : ∀ s, 0 ≤ E s) :
    ∃ C : ℝ, ∀ s : ℝ, ‖((Real.exp (-E s) : ℝ) : ℂ) - tay4 ![1, 0, α, 0, β + 3 * α ^ 2] s‖ ≤ C * |s| ^ 5 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = |β| / 24 + R := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |α| / 2 + Q := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨(B ^ 3 * Real.exp B + R + Q * (B + |α|)) + (2 + |α| + |β + 3 * α ^ 2|), fun s => ?_⟩
  have hs0 : 0 ≤ |s| := abs_nonneg s
  rw [tay4_even, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have e4 : s ^ 4 = |s| ^ 4 := ((show Even 4 by decide).pow_abs s).symm
  have hE := h s
  have hE0 := h0 s
  rw [e2, e4] at hE ⊢
  generalize |s| = r at hs0 hE ⊢
  generalize E s = x at hE hE0 ⊢
  have c1 : 0 ≤ B ^ 3 * Real.exp B + R + Q * (B + |α|) := by positivity
  have c2 : 0 ≤ 2 + |α| + |β + 3 * α ^ 2| := by positivity
  have r5 : 0 ≤ r ^ 5 := by positivity
  rw [add_mul (B ^ 3 * Real.exp B + R + Q * (B + |α|)) (2 + |α| + |β + 3 * α ^ 2|)]
  rcases le_total r 1 with hr | hr
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg c2 r5))
    have p54 : r ^ 5 ≤ r ^ 4 := pow_le_pow_of_le_one hs0 hr (by norm_num)
    have p42 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hs0 hr (by norm_num)
    have p65 : r ^ 6 ≤ r ^ 5 := pow_le_pow_of_le_one hs0 hr (by norm_num)
    have r2 : 0 ≤ r ^ 2 := by positivity
    have r4 : 0 ≤ r ^ 4 := by positivity
    have q1 : |x - α * r ^ 2 / 2| ≤ Q * r ^ 4 := by
      have a1 : |β * r ^ 4 / 24| = |β| / 24 * r ^ 4 := by rw [abs_div, abs_mul, abs_of_nonneg r4, abs_of_pos (by norm_num : (0 : ℝ) < 24)]; ring
      calc |x - α * r ^ 2 / 2| = |(x - (α * r ^ 2 / 2 - β * r ^ 4 / 24)) - β * r ^ 4 / 24| := by congr 1; ring
        _ ≤ |x - (α * r ^ 2 / 2 - β * r ^ 4 / 24)| + |β * r ^ 4 / 24| := abs_sub _ _
        _ ≤ R * r ^ 4 + |β| / 24 * r ^ 4 := add_le_add (hE.trans (mul_le_mul_of_nonneg_left p54 hR)) a1.le
        _ = Q * r ^ 4 := by rw [hQ]; ring
    have a2 : |α * r ^ 2 / 2| = |α| / 2 * r ^ 2 := by rw [abs_div, abs_mul, abs_of_nonneg r2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have q2 : |x| ≤ B * r ^ 2 := by
      calc |x| = |(x - α * r ^ 2 / 2) + α * r ^ 2 / 2| := by congr 1; ring
        _ ≤ |x - α * r ^ 2 / 2| + |α * r ^ 2 / 2| := abs_add_le _ _
        _ ≤ Q * r ^ 2 + |α| / 2 * r ^ 2 := add_le_add (q1.trans (mul_le_mul_of_nonneg_left p42 hQ0)) a2.le
        _ = B * r ^ 2 := by rw [hB]; ring
    have q3 : |x| ≤ B := q2.trans (by nlinarith [pow_le_one₀ (n := 2) hs0 hr])
    have b1 : |Real.exp (-x) - (1 - x + x ^ 2 / 2)| ≤ B ^ 3 * Real.exp B * r ^ 5 := by
      have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-x : ℝ) : ℂ) 3
      have h2 : Complex.exp ((-x : ℝ) : ℂ) - ∑ m ∈ range 3, ((-x : ℝ) : ℂ) ^ m / (m.factorial : ℂ) = ((Real.exp (-x) - (1 - x + x ^ 2 / 2) : ℝ) : ℂ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        push_cast; ring
      rw [h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at h1
      refine h1.trans ?_
      have h3 : |x| ^ 3 ≤ (B * r ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) q2 3
      calc |x| ^ 3 * Real.exp |x| ≤ (B * r ^ 2) ^ 3 * Real.exp B := mul_le_mul h3 (Real.exp_le_exp.2 q3) (Real.exp_pos _).le (by positivity)
        _ = B ^ 3 * Real.exp B * r ^ 6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p65 (by positivity)
    have b2 : |x ^ 2 - (α * r ^ 2 / 2) ^ 2| ≤ 2 * (Q * (B + |α|)) * r ^ 5 := by
      have h1 : x ^ 2 - (α * r ^ 2 / 2) ^ 2 = (x - α * r ^ 2 / 2) * (x + α * r ^ 2 / 2) := by ring
      rw [h1, abs_mul]
      have h2 : |x + α * r ^ 2 / 2| ≤ (B + |α|) * r ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [a2]; nlinarith [abs_nonneg α]
      calc _ ≤ (Q * r ^ 4) * ((B + |α|) * r ^ 2) := mul_le_mul q1 h2 (abs_nonneg _) (by positivity)
        _ = Q * (B + |α|) * r ^ 6 := by ring
        _ ≤ Q * (B + |α|) * r ^ 5 := mul_le_mul_of_nonneg_left p65 (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hQ0 (add_nonneg hB0 (abs_nonneg α))) r5]
    have e : Real.exp (-x) - (1 - α * r ^ 2 / 2 + (β + 3 * α ^ 2) * r ^ 4 / 24) =
        (Real.exp (-x) - (1 - x + x ^ 2 / 2)) - (x - (α * r ^ 2 / 2 - β * r ^ 4 / 24)) + (x ^ 2 - (α * r ^ 2 / 2) ^ 2) / 2 := by ring
    rw [e]
    have t1 := abs_add_le ((Real.exp (-x) - (1 - x + x ^ 2 / 2)) - (x - (α * r ^ 2 / 2 - β * r ^ 4 / 24))) ((x ^ 2 - (α * r ^ 2 / 2) ^ 2) / 2)
    have t2 := abs_sub (Real.exp (-x) - (1 - x + x ^ 2 / 2)) (x - (α * r ^ 2 / 2 - β * r ^ 4 / 24))
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
    have t3 : |x ^ 2 - (α * r ^ 2 / 2) ^ 2| / 2 ≤ Q * (B + |α|) * r ^ 5 := by linarith
    calc _ ≤ B ^ 3 * Real.exp B * r ^ 5 + R * r ^ 5 + Q * (B + |α|) * r ^ 5 := by linarith
      _ = _ := by ring
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg c1 r5))
    have p1 : (1 : ℝ) ≤ r ^ 5 := one_le_pow₀ hr
    have p2 : r ^ 2 ≤ r ^ 5 := pow_le_pow_right₀ hr (by norm_num)
    have p4 : r ^ 4 ≤ r ^ 5 := pow_le_pow_right₀ hr (by norm_num)
    have x1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have x0 := Real.exp_pos (-x)
    have a1 : |α * r ^ 2 / 2| ≤ |α| * r ^ 5 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul_of_nonneg_left p2 (abs_nonneg α), mul_nonneg (abs_nonneg α) (by positivity : 0 ≤ r ^ 2)]
    have a2 : |(β + 3 * α ^ 2) * r ^ 4 / 24| ≤ |β + 3 * α ^ 2| * r ^ 5 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 4), abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      nlinarith [mul_le_mul_of_nonneg_left p4 (abs_nonneg (β + 3 * α ^ 2)), mul_nonneg (abs_nonneg (β + 3 * α ^ 2)) (by positivity : 0 ≤ r ^ 4)]
    rw [abs_le] at a1 a2 ⊢
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

/-- the functional: the Gaussian field of R3 (covariance `e^(-μ|s-t|)` on the time axis) with the contact factor. -/
def Zcon (μ : ℝ) : Source → ℂ := Wc (R3.Zg μ)

theorem ln_smul (s : ℝ) (f : Source) : R3.ln (s • f) = fun t => s * R3.ln f t := rfl

theorem pow_int {u : ℝ → ℝ} (hu : R3.CC u) (n : ℕ) (hn : n ≠ 0) : Integrable fun s => u s ^ n :=
  Continuous.integrable_of_hasCompactSupport (hu.c.pow n) (HasCompactSupport.intro hu.s.isCompact fun s hs => by
    show u s ^ n = 0
    rw [image_eq_zero_of_notMem_tsupport hs, zero_pow hn])

/-- the exponent of the contact factor along a source. -/
theorem con_exp {u : ℝ → ℝ} (hu : R3.CC u) (s : ℝ) : |(∫ t, (1 - Real.cos (s * u t))) - ((∫ t, u t ^ 2) * s ^ 2 / 2 - (∫ t, u t ^ 4) * s ^ 4 / 24)| ≤ 4 * (∫ t, |u t| ^ 5) * |s| ^ 5 := by
  have i2 := pow_int hu 2 (by norm_num)
  have i4 := pow_int hu 4 (by norm_num)
  have i5 : Integrable fun t => |u t| ^ 5 := by
    refine (pow_int hu 5 (by norm_num)).norm.congr (ae_of_all _ fun t => ?_)
    show ‖u t ^ 5‖ = |u t| ^ 5
    rw [norm_pow, Real.norm_eq_abs]
  have hsu : R3.CC fun t => s * u t := ⟨continuous_const.mul hu.c, hu.s.mul_left⟩
  have i0 := cos_int hsu
  have j2 : Integrable fun t => s ^ 2 / 2 * u t ^ 2 := i2.const_mul _
  have j4 : Integrable fun t => s ^ 4 / 24 * u t ^ 4 := i4.const_mul _
  have j24 : Integrable fun t => s ^ 2 / 2 * u t ^ 2 - s ^ 4 / 24 * u t ^ 4 := j2.sub j4
  have e : (∫ t, (1 - Real.cos (s * u t))) - ((∫ t, u t ^ 2) * s ^ 2 / 2 - (∫ t, u t ^ 4) * s ^ 4 / 24) =
      ∫ t, ((1 - Real.cos (s * u t)) - (s ^ 2 / 2 * u t ^ 2 - s ^ 4 / 24 * u t ^ 4)) := by
    rw [integral_sub i0 j24, integral_sub j2 j4, integral_const_mul, integral_const_mul]; ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i5.const_mul (4 * |s| ^ 5)) (ae_of_all _ fun t => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) ((cos_tay (s * u t)).trans (le_of_eq ?_))
    · congr 1; ring
    · rw [abs_mul, mul_pow]; ring
  · rw [integral_const_mul]; ring

/-- the source of the example: its density on the time axis is a plateau. -/
theorem con_source : ∃ f : Source, IsTest f ∧ (∀ t, 0 ≤ R3.ln f t) ∧ 0 < ∫ t, R3.ln f t ^ 4 := by
  obtain ⟨χ, hχ⟩ := LimP.plat_exists 1 (show (0 : ℝ) < 1 / 4 by norm_num)
  have h1 : Smo fun t => χ (1 * t - (-(1 / 2))) := LimP.smo_aff hχ.smo one_ne_zero _
  have h2 : χ (1 / 2) = 1 := hχ.one _ (by norm_num) (by norm_num)
  have ht := LimP.tsrc_test hχ.smo h1
  have e : ∀ t, R3.ln (tsrc χ fun t => χ (1 * t - (-(1 / 2)))) t = χ t := fun t => by
    show (if (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 then (1 : ℝ) else _) * (χ ((Pi.single 2 t : R3) 2) * χ (1 * (Pi.single 2 t : R3) 0 - (-(1 / 2))) * χ (1 * (Pi.single 2 t : R3) 1 - (-(1 / 2)))) = χ t
    have a0 : (Pi.single 2 t : R3) 0 = 0 := by simp
    have a1 : (Pi.single 2 t : R3) 1 = 0 := by simp
    have a2 : (Pi.single 2 t : R3) 2 = t := by simp
    have a3 : (1 : ℝ) * 0 - -(1 / 2) = 1 / 2 := by norm_num
    rw [a0, a1, a2, a3, h2]; simp
  refine ⟨_, ht, fun t => by rw [e]; exact (hχ.range t).1, ?_⟩
  have hcc := R3.ln_cc ht
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hcc.c.pow 4) (HasCompactSupport.intro hcc.s.isCompact fun s hs => by
    show _ ^ 4 = (0 : ℝ); rw [image_eq_zero_of_notMem_tsupport hs]; norm_num) (fun x => by show 0 ≤ _ ^ 4; positivity) (x := 1 / 2) ?_
  show R3.ln _ (1 / 2) ^ 4 ≠ 0
  rw [e, h2]; norm_num

/-- **a field that is free at different points satisfies every clause on `Z`, also the sharper one `Kur`**: `Zcon μ` is a Gaussian field with the covariance `e^(-μ|s-t|)`
plus an independent ultralocal noise. -/
theorem contact_ok (μ : ℝ) (hμ : 0 < μ) : TimeInvariant (Zcon μ) ∧ TimeContinuous (Zcon μ) ∧ ReflectionPositive (Zcon μ) ∧ Gap μ (Zcon μ) ∧ NonTriv (Zcon μ) ∧ NonGauss (Zcon μ) ∧ Kur (Zcon μ) := by
  obtain ⟨-, a1, a2, a3, a4, a5⟩ := R3.gaussian_ok μ hμ
  obtain ⟨b1, b2, b3, b4, b5⟩ := contact_clauses a1 a2 a3 a4 a5
  have hK : Kur (Zcon μ) := by
    obtain ⟨f, hf, h0, h4⟩ := con_source
    have hu := R3.ln_cc hf
    have K0p : 0 ≤ R3.K0 μ (R3.ln f) (R3.ln f) := integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (mul_nonneg (h0 _) (h0 _))
    obtain ⟨C, hC⟩ := exp_form (E := fun s => 1 / 2 * (s ^ 2 * R3.K0 μ (R3.ln f) (R3.ln f)) + ∫ t, (1 - Real.cos (s * R3.ln f t)))
      (α := R3.K0 μ (R3.ln f) (R3.ln f) + ∫ t, R3.ln f t ^ 2) (β := ∫ t, R3.ln f t ^ 4) (R := 4 * ∫ t, |R3.ln f t| ^ 5)
      (mul_nonneg (by norm_num) (integral_nonneg fun t => by positivity)) (fun s => by
        refine le_trans (le_of_eq ?_) (con_exp hu s)
        congr 1; ring) (fun s => add_nonneg (by positivity) (integral_nonneg fun t => by have := Real.cos_le_one (s * R3.ln f t); show 0 ≤ 1 - _; linarith))
    refine ⟨f, ![1, 0, R3.K0 μ (R3.ln f) (R3.ln f) + ∫ t, R3.ln f t ^ 2, 0, (∫ t, R3.ln f t ^ 4) + 3 * (R3.K0 μ (R3.ln f) (R3.ln f) + ∫ t, R3.ln f t ^ 2) ^ 2], C, hf, fun s => ?_, ?_⟩
    · have e : Zcon μ (s • f) = ((Real.exp (-(1 / 2 * (s ^ 2 * R3.K0 μ (R3.ln f) (R3.ln f)) + ∫ t, (1 - Real.cos (s * R3.ln f t)))) : ℝ) : ℂ) := by
        have k1 : R3.K0 μ (R3.ln (s • f)) (R3.ln (s • f)) = s ^ 2 * R3.K0 μ (R3.ln f) (R3.ln f) := by
          rw [ln_smul]; unfold R3.K0; rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          show _ = _
          ring
        show ((Real.exp (-(1 / 2) * R3.K0 μ (R3.ln (s • f)) (R3.ln (s • f))) : ℝ) : ℂ) * ((Real.exp (-∫ t, (1 - Real.cos (R3.ln (s • f) t))) : ℝ) : ℂ) = _
        rw [k1, ln_smul, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
      rw [e]; exact hC s
    · have : cum4 ![1, 0, R3.K0 μ (R3.ln f) (R3.ln f) + ∫ t, R3.ln f t ^ 2, 0, (∫ t, R3.ln f t ^ 4) + 3 * (R3.K0 μ (R3.ln f) (R3.ln f) + ∫ t, R3.ln f t ^ 2) ^ 2] = ∫ t, R3.ln f t ^ 4 := by
        simp only [cum4]; simp
      rw [this]; exact h4
  exact ⟨b1, b2, b3, b4, b5, nonGauss_of_kur hK, hK⟩

/-- **`Zcon` is free at different points**: for test sources `f`, `g` with disjoint supports the fields `Φ(f)`, `Φ(g)` are coupled by their covariance only. -/
theorem contact_free (μ : ℝ) {f g : Source} (hf : IsTest f) (hg : IsTest g) (h : ∀ x, x ∉ tsupport f ∨ x ∉ tsupport g) :
    ∃ c : ℝ, ∀ a b : ℝ, Zcon μ (a • f + b • g) = Zcon μ (a • f) * Zcon μ (b • g) * Complex.exp (((-(a * b * c) : ℝ)) : ℂ) := by
  refine ⟨R3.K0 μ (R3.ln f) (R3.ln g), fun a b => ?_⟩
  have h1 : ∀ s, R3.ln (a • f) s = 0 ∨ R3.ln (b • g) s = 0 := fun s => by
    rcases h (Pi.single 2 s) with h | h
    · left; show a * f (Pi.single 2 s) 0 1 = 0; rw [image_eq_zero_of_notMem_tsupport h]; simp
    · right; show b * g (Pi.single 2 s) 0 1 = 0; rw [image_eq_zero_of_notMem_tsupport h]; simp
  have hf' := NGG1.isTest_smul a hf
  have hg' := NGG1.isTest_smul b hg
  have k1 : ∀ (s t : ℝ) (u v : Source), R3.K0 μ (R3.ln (s • u)) (R3.ln (t • v)) = s * t * R3.K0 μ (R3.ln u) (R3.ln v) := fun s t u v => by
    rw [ln_smul, ln_smul]; unfold R3.K0; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show _ = _
    ring
  have k2 : R3.K0 μ (R3.ln (a • f + b • g)) (R3.ln (a • f + b • g)) = a * a * R3.K0 μ (R3.ln f) (R3.ln f) + 2 * (a * b * R3.K0 μ (R3.ln f) (R3.ln g)) + b * b * R3.K0 μ (R3.ln g) (R3.ln g) := by
    have k3 := R3.K0_sub μ (R3.ln_cc hf') (R3.ln_cc (NGG1.isTest_smul (-b) hg))
    have k4 : R3.ln (a • f + b • g) = fun s => R3.ln (a • f) s - R3.ln ((-b) • g) s := by
      funext s; show a * f _ 0 1 + b * g _ 0 1 = a * f _ 0 1 - -b * g _ 0 1; ring
    rw [k4, k3, k1, k1, k1, R3.K0_symm μ (R3.ln g)]; ring
  show ((Real.exp (-(1 / 2) * R3.K0 μ (R3.ln (a • f + b • g)) (R3.ln (a • f + b • g))) : ℝ) : ℂ) * ((Uc (a • f + b • g) : ℝ) : ℂ) =
    (((Real.exp (-(1 / 2) * R3.K0 μ (R3.ln (a • f)) (R3.ln (a • f))) : ℝ) : ℂ) * ((Uc (a • f) : ℝ) : ℂ)) * (((Real.exp (-(1 / 2) * R3.K0 μ (R3.ln (b • g)) (R3.ln (b • g))) : ℝ) : ℂ) * ((Uc (b • g) : ℝ) : ℂ)) * _
  rw [Uc_mul hf' hg' h1, k2, k1, k1, ← Complex.ofReal_exp]
  simp only [← Complex.ofReal_mul]
  congr 1
  have e : Real.exp (-(1 / 2) * (a * a * R3.K0 μ (R3.ln f) (R3.ln f) + 2 * (a * b * R3.K0 μ (R3.ln f) (R3.ln g)) + b * b * R3.K0 μ (R3.ln g) (R3.ln g))) =
      Real.exp (-(1 / 2) * (a * a * R3.K0 μ (R3.ln f) (R3.ln f))) * Real.exp (-(1 / 2) * (b * b * R3.K0 μ (R3.ln g) (R3.ln g))) * Real.exp (-(a * b * R3.K0 μ (R3.ln f) (R3.ln g))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e]; ring

end

end R6

end

/-! # thin plateaus in four families; a variable whose characteristic function is close to 1 -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean LimP
open scoped BigOperators

namespace R6

noncomputable section

/-! ## one plateau in four families of thin slabs -/

/-- the weight of the family `i`: 4 on the slabs `k ≡ i mod 4`, 0 on the others. -/
def wt4 (i k : ℕ) : ℝ := if k % 4 = i then 4 else 0

/-- the primitive of a combination of thin plateaus. -/
def smallG (σ : ℕ → ℝ) (χ : ℝ → ℝ) (n : ℕ) (δ t : ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ k ∈ range n, σ k * prim χ ((n : ℝ) * t - k * δ)

theorem smallG_deriv (σ : ℕ → ℝ) {χ : ℝ → ℝ} (h : Smo χ) {n : ℕ} (hn : 0 < n) (δ : ℝ) : deriv (smallG σ χ n δ) = sgnd σ χ n δ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  funext t
  have h1 : ∀ k ∈ range n, HasDerivAt (fun t => σ k * prim χ ((n : ℝ) * t - k * δ)) (σ k * (χ ((n : ℝ) * t - k * δ) * (n : ℝ))) t := by
    intro k _
    refine HasDerivAt.const_mul _ ?_
    refine (prim_deriv h _).comp t ?_
    simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).sub_const (k * δ)
  have h2 := (HasDerivAt.fun_sum h1).const_mul (n : ℝ)⁻¹
  refine h2.deriv.trans ?_
  unfold sgnd thin
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  field_simp

theorem wt4_sum {i : ℕ} (hi : i < 4) (m : ℕ) : ∑ k ∈ range (4 * m), (wt4 i k - 1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring]
    simp only [sum_range_succ]
    rw [ih]
    simp only [wt4]
    rw [show (4 * m) % 4 = 0 by omega, show (4 * m + 1) % 4 = 1 by omega, show (4 * m + 1 + 1) % 4 = 2 by omega, show (4 * m + 1 + 1 + 1) % 4 = 3 by omega]
    interval_cases i <;> norm_num

theorem wt4_le {i : ℕ} (hi : i < 4) (a : ℕ → ℝ) (ha : Antitone a) (m : ℕ) : |∑ k ∈ range (4 * m), (wt4 i k - 1) * a k| ≤ 6 * (a 0 - a (4 * m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring]
    simp only [sum_range_succ, wt4] at ih ⊢
    rw [show (4 * m) % 4 = 0 by omega, show (4 * m + 1) % 4 = 1 by omega, show (4 * m + 1 + 1) % 4 = 2 by omega, show (4 * m + 1 + 1 + 1) % 4 = 3 by omega]
    have h1 := ha (Nat.le_succ (4 * m))
    have h2 := ha (Nat.le_succ (4 * m + 1))
    have h3 := ha (Nat.le_succ (4 * m + 1 + 1))
    have h4 := ha (Nat.le_succ (4 * m + 1 + 1 + 1))
    simp only [Nat.succ_eq_add_one] at h1 h2 h3 h4
    rw [abs_le] at ih ⊢
    interval_cases i <;> norm_num at ih ⊢ <;> constructor <;> linarith [ih.1, ih.2]

theorem smallG_out {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {i m : ℕ} (hi : i < 4) (hm : 0 < m) {t : ℝ} (ht : ¬ (0 ≤ t ∧ t ≤ δ)) :
    smallG (fun k => wt4 i k - 1) χ (4 * m) δ t = 0 := by
  have hn' : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * m)
  unfold smallG
  rw [mul_eq_zero]; right
  rcases lt_or_ge t 0 with h | h
  · refine sum_eq_zero fun k _ => ?_
    rw [prim_low hχ, mul_zero]
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith [mul_nonneg hk0 hδ.le]
  · have h2 : δ < t := by by_contra h3; exact ht ⟨h, not_lt.1 h3⟩
    have h3 : ∑ k ∈ range (4 * m), (wt4 i k - 1) * prim χ (((4 * m : ℕ) : ℝ) * t - k * δ) = ∑ k ∈ range (4 * m), (wt4 i k - 1) * prim χ δ := by
      refine sum_congr rfl fun k hk => ?_
      have hk' : (k : ℝ) + 1 ≤ ((4 * m : ℕ) : ℝ) := by exact_mod_cast mem_range.1 hk
      rw [prim_high hχ]
      nlinarith
    rw [h3, ← sum_mul, wt4_sum hi, zero_mul]

theorem smallG_smo {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {i m : ℕ} (hi : i < 4) (hm : 0 < m) : Smo (smallG (fun k => wt4 i k - 1) χ (4 * m) δ) := by
  constructor
  · refine contDiff_const.mul (ContDiff.sum fun k _ => contDiff_const.mul ((prim_smooth hχ.smo).comp ?_))
    exact (contDiff_const.mul contDiff_id).sub contDiff_const
  · refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := δ)) fun t ht => smallG_out hδ hχ hi hm ht

theorem smallG_le {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {i m : ℕ} (hi : i < 4) (hm : 0 < m) (t : ℝ) :
    |smallG (fun k => wt4 i k - 1) χ (4 * m) δ t| ≤ 6 * δ / ((4 * m : ℕ) : ℝ) := by
  have hn' : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * m)
  have h1 := wt4_le hi (fun k => prim χ (((4 * m : ℕ) : ℝ) * t - k * δ)) (fun i k h => prim_mono hχ (by
    have : (i : ℝ) ≤ k := by exact_mod_cast h
    nlinarith)) m
  have h2 := (prim_le hδ hχ (((4 * m : ℕ) : ℝ) * t - ((0 : ℕ) : ℝ) * δ)).2
  have h3 := (prim_le hδ hχ (((4 * m : ℕ) : ℝ) * t - ((4 * m : ℕ) : ℝ) * δ)).1
  unfold smallG
  rw [abs_mul, abs_of_pos (inv_pos.2 hn'), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (inv_pos.2 hn').le
  linarith

/-- the four families against the sum of all slabs. -/
theorem sgnd_split (σ : ℕ → ℝ) (χ : ℝ → ℝ) (n : ℕ) (δ : ℝ) (m : ℕ) (t : ℝ) : sgnd (fun k => σ k - 1) χ n δ m t = sgnd σ χ n δ m t - sgnd (fun _ => 1) χ n δ m t := by
  unfold sgnd
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => by ring

/-- the families are bounded by 4 and live in `[0, δ]`. -/
theorem sgnd_wt4 {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (hn : 0 < n) (σ : ℕ → ℝ) (hσ : ∀ k, 0 ≤ σ k ∧ σ k ≤ 4) (t : ℝ) :
    |sgnd σ χ n δ n t| ≤ 4 ∧ (sgnd σ χ n δ n t ≠ 0 → |t| ≤ δ) := by
  constructor
  · have h1 := (plus_range hδ hχ (n := n) t).2
    have h2 : 0 ≤ sgnd σ χ n δ n t := sum_nonneg fun k _ => mul_nonneg (hσ k).1 (hχ.range _).1
    have h3 : sgnd σ χ n δ n t ≤ 4 * sgnd (fun _ => 1) χ n δ n t := by
      unfold sgnd
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (hσ k).2 (hχ.range _).1
    rw [abs_of_nonneg h2]; linarith
  · intro h
    by_contra ht
    refine h (plus_out hδ hχ hn (fun h2 => ht ?_) σ)
    rw [abs_of_pos h2.1]; exact h2.2.le

/-! ## a variable whose characteristic function is close to 1 near 0 -/

theorem cos_quart (y : ℝ) : y ^ 2 / 2 - y ^ 4 ≤ 1 - Real.cos y := by
  have e4 : |y| ^ 4 = y ^ 4 := (show Even 4 by decide).pow_abs y
  have e2 : |y| ^ 2 = y ^ 2 := sq_abs y
  rcases le_total |y| 1 with h | h
  · have h1 := (abs_le.1 (Real.cos_bound h)).2
    have h2 : 0 ≤ y ^ 4 := by positivity
    rw [e4] at h1
    linarith
  · have h1 := Real.cos_le_one y
    have h2 : 1 ≤ y ^ 2 := by rw [← e2]; exact one_le_pow₀ h
    nlinarith

section Var

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem second_small {Y : Ω → ℝ} (hm : Measurable Y) (h4 : Integrable (fun ω => Y ω ^ 4) ν) {A M s : ℝ} (hs : 0 < s)
    (hA : ‖∫ ω, Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I) ∂ν - 1‖ ≤ A * s) (hM : ∫ ω, Y ω ^ 4 ∂ν ≤ M) : ∫ ω, Y ω ^ 2 ∂ν ≤ 2 * A / s + 2 * s ^ 2 * M := by
  have i2 : Integrable (fun ω => Y ω ^ 2) ν := by
    refine ((integrable_const (1 : ℝ)).add h4).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    show ‖Y ω ^ 2‖ ≤ 1 + Y ω ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (Y ω ^ 2 - 1)]
  have iE : Integrable (fun ω => Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I)) ν :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have iC : Integrable (fun ω => Real.cos (s * Y ω)) ν := by
    have h := iE.re
    refine h.congr (ae_of_all _ fun ω => ?_)
    exact Complex.exp_ofReal_mul_I_re _
  have e1 : (∫ ω, Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I) ∂ν).re = ∫ ω, Real.cos (s * Y ω) ∂ν := by
    have h := integral_re iE
    refine Eq.trans h.symm ?_
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact Complex.exp_ofReal_mul_I_re _
  have h1 : 1 - ∫ ω, Real.cos (s * Y ω) ∂ν ≤ A * s := by
    have h := (Complex.abs_re_le_norm _).trans hA
    rw [Complex.sub_re, e1, Complex.one_re] at h
    linarith [(abs_le.1 h).1]
  have h2 : s ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂ν - s ^ 4 * ∫ ω, Y ω ^ 4 ∂ν ≤ 1 - ∫ ω, Real.cos (s * Y ω) ∂ν := by
    have j2 : Integrable (fun ω => s ^ 2 / 2 * Y ω ^ 2) ν := i2.const_mul _
    have j4 : Integrable (fun ω => s ^ 4 * Y ω ^ 4) ν := h4.const_mul _
    have e2 : 1 - ∫ ω, Real.cos (s * Y ω) ∂ν = ∫ ω, (1 - Real.cos (s * Y ω)) ∂ν := by
      rw [integral_sub (integrable_const _) iC]; simp
    rw [e2, ← integral_const_mul, ← integral_const_mul, ← integral_sub j2 j4]
    refine integral_mono (j2.sub j4) ((integrable_const _).sub iC) fun ω => ?_
    show s ^ 2 / 2 * Y ω ^ 2 - s ^ 4 * Y ω ^ 4 ≤ 1 - Real.cos (s * Y ω)
    have h5 := cos_quart (s * Y ω)
    linarith [show (s * Y ω) ^ 2 / 2 = s ^ 2 / 2 * Y ω ^ 2 by ring, show (s * Y ω) ^ 4 = s ^ 4 * Y ω ^ 4 by ring]
  have h3 : s ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂ν ≤ A * s + s ^ 4 * M := by
    have := mul_le_mul_of_nonneg_left hM (show 0 ≤ s ^ 4 by positivity)
    linarith
  have h4 : ∫ ω, Y ω ^ 2 ∂ν ≤ (A * s + s ^ 4 * M) / (s ^ 2 / 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine h4.trans (le_of_eq ?_)
  field_simp

end Var

end

end R6

end

/-! # `srcNG` for all plateaus; a uniform bound of the coefficients -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean
open scoped BigOperators

namespace R6

noncomputable section

section
open LowP DerP
/-- the squares of the coefficients of a source with values at most `A` and support in the box of radius `R` are bounded, uniformly in the level and the box. -/
theorem cof_bdd' {δ₀ : ℝ} (hδ : 0 < δ₀) {f : Source} {A R : ℝ} (hA0 : 0 ≤ A) (hR0 : 0 ≤ R) (hA' : ∀ x i k, |f x i k| ≤ A) (hR' : ∀ x i k, f x i k ≠ 0 → ∀ l, |x l| ≤ R)
    (N n : ℕ) [NeZero n] : ∑ p, cof (n := n) (eps δ₀ N) f p ^ 2 ≤ 3 * (A ^ 2 * (2 * (R + δ₀) + δ₀) ^ 3) := by
  have hε := eps_pos' δ₀ hδ N
  have hle := eps_le δ₀ hδ N
  generalize eps δ₀ N = ε at hε hle
  classical
  let G : ℤ → ℝ := fun k => if |ε * (k : ℝ)| ≤ R + ε then 1 else 0
  have hG : ε * ∑ k : ZMod n, G k.valMinAbs ≤ 2 * (R + δ₀) + δ₀ := by
    refine (few_torus (G := G) (A := 1) (R := R + ε) zero_le_one (by positivity) hε (fun k => ?_) (fun k hk => ?_) n).trans (by linarith)
    · show (if _ then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num
    · by_contra h; exact hk (if_neg h)
  have hG0 : 0 ≤ ε * ∑ k : ZMod n, G k.valMinAbs := mul_nonneg hε.le (sum_nonneg fun k _ => by
    show 0 ≤ (if _ then (1 : ℝ) else 0); split_ifs <;> norm_num)
  have key : ∀ (x : HiggsIF.Site (ZMod n)) (d : HiggsIF.Dir2), cof ε f (x, d) ^ 2 ≤ ε ^ 3 * A ^ 2 * (G (x 0).valMinAbs * G (x 1).valMinAbs * G (x 2).valMinAbs) := by
    intro x d
    unfold cof
    rw [mul_pow, sqrt_six hε.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h : f (centre ε (x, d)) d.1.1 d.1.2 = 0
    · show f (centre ε (x, d)) d.1.1 d.1.2 ^ 2 ≤ _
      rw [h, zero_pow two_ne_zero]
      have : ∀ k, 0 ≤ G k := fun k => by show 0 ≤ (if _ then (1 : ℝ) else 0); split_ifs <;> norm_num
      have := this (x 0).valMinAbs; have := ‹∀ k, 0 ≤ G k› (x 1).valMinAbs; have := ‹∀ k, 0 ≤ G k› (x 2).valMinAbs
      positivity
    · have h3 : ∀ l, G (x l).valMinAbs = 1 := fun l => if_pos (by
        have h4 := abs_le.1 (hR' _ _ _ h l)
        have h5 : centre ε (x, d) l = ε * ((x l).valMinAbs : ℝ) + ε / 2 * ((if l = d.1.1 then 1 else 0) + (if l = d.1.2 then 1 else 0)) := rfl
        have h6 : 0 ≤ ((if l = d.1.1 then (1 : ℝ) else 0) + (if l = d.1.2 then 1 else 0)) ∧ ((if l = d.1.1 then (1 : ℝ) else 0) + (if l = d.1.2 then 1 else 0)) ≤ 2 := by
          split_ifs <;> norm_num
        rw [h5] at h4
        rw [abs_le]
        constructor <;> nlinarith [h4.1, h4.2, h6.1, h6.2])
      rw [h3, h3, h3]
      show f (centre ε (x, d)) d.1.1 d.1.2 ^ 2 ≤ A ^ 2 * (1 * 1 * 1)
      rw [mul_one, mul_one, mul_one, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA' _ _ _) 2
  rw [sum_plaq]
  have h7 : ∀ x : HiggsIF.Site (ZMod n), cof ε f (x, HiggsIF.d01) ^ 2 + cof ε f (x, HiggsIF.d02) ^ 2 + cof ε f (x, HiggsIF.d12) ^ 2 ≤
      3 * (ε ^ 3 * A ^ 2 * (G (x 0).valMinAbs * G (x 1).valMinAbs * G (x 2).valMinAbs)) := fun x => by
    linarith [key x HiggsIF.d01, key x HiggsIF.d02, key x HiggsIF.d12]
  refine (sum_le_sum fun x _ => h7 x).trans ?_
  rw [← mul_sum, ← mul_sum, sum_site (fun k => G k.valMinAbs) (fun k => G k.valMinAbs) (fun k => G k.valMinAbs)]
  have h8 : ε ^ 3 * A ^ 2 * ((∑ k : ZMod n, G k.valMinAbs) * (∑ k : ZMod n, G k.valMinAbs) * ∑ k : ZMod n, G k.valMinAbs) = A ^ 2 * (ε * ∑ k : ZMod n, G k.valMinAbs) ^ 3 := by ring
  rw [h8]
  gcongr

end

open NgS NtL LowP Higgs3dCurv HiggsBridge Filter Topology in
/-- `SrcNG` with the source kept: the same proof as `srcNG` (PaperNGSrc), for every plateau `χ` with short ends. -/
theorem srcNG_plat [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ) (hj : 0 < j) (hje : Even j) (δm : ℕ → ℕ → ℝ) (N₀ : ℕ) (n₀ : ℕ → ℕ) (k : ℝ) (hk : 0 < k)
    (hF : ∀ N, N₀ ≤ N → KapX0At δ₀ hδ ℓ j N (δm N) (n₀ N) k) :
    ∃ (ψ : ℝ → ℝ) (ε₀ cK CK : ℝ), Smo ψ ∧ 0 < ε₀ ∧ 0 < cK ∧ ∀ χ, IsPlat δ₀ ε₀ χ → ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → ∃ n₁ : ℕ, KapAt δ₀ ℓ j N (δm N) n₁ (tsrc χ ψ) cK CK := by
  -- the numbers: `M` bounds the squares of the coefficients, `B` the 2nd and 6th moments, `r` the distance
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1602 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 90 * M ^ 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB, hM]; norm_num
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 / 2 + 11 * (1 + B) + 12 * (1 + B) ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨r, hr0, hr1, hrL⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * L ≤ k / 2 :=
    ⟨min 1 (k / 2 / L), lt_min one_pos (by positivity), min_le_left _ _, by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (k / 2 / L)) hL0.le
      rwa [div_mul_cancel₀ _ hL0.ne'] at this⟩
  have hrr : r ^ 2 ≤ 1 := by nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = r ^ 2 / 1000 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by rw [hκ]; linarith
  -- the source
  obtain ⟨τ, t1, t2, t3⟩ := smooth_tent (ε := κ / 2) (by positivity) (by linarith)
  have t4 : ∀ u, |τ u| ≤ 2 := fun u => by
    have a := abs_le.1 (t2 u)
    have b := Tn_01 u
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨psi δ₀ 1 τ, κ / 2 * δ₀, k / 2, 4 * (1 + B), psi_smo hδ t1, by positivity, by positivity, fun χ hχ => ?_⟩
  -- the level
  have hlim : Tendsto (fun N : ℕ => 1 / (5 : ℝ) ^ N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show 0 < κ / 2 by positivity))
  refine ⟨max N₀ N₁, fun N hN => ⟨max (n₀ N) (4 * 5 ^ N), fun n hadm hn => ?_⟩⟩
  have : NeZero n := ⟨admissible_ne_zero j N n hj hadm⟩
  have he := admissible_even j N n hje hadm
  have h1 := hF N ((le_max_left _ _).trans hN) n hadm ((le_max_left _ _).trans hn)
  have h2 : ∑ p : Pl n, (wXP N p - bb δ₀ N χ τ p) ^ 2 ≤ r ^ 2 := by
    refine (dd_sq ((le_max_right _ _).trans hn) hδ (show 0 < κ / 2 by positivity) hχ t4 t3 t2).trans ?_
    have r1 := (hN₁ N ((le_max_right _ _).trans hN)).le
    have r0 : 0 ≤ 1 / (5 : ℝ) ^ N := by positivity
    have r2 : (κ / 2 + 1 / (5 : ℝ) ^ N) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have r3 : κ ^ 2 ≤ κ := by nlinarith
    have r4 : r ^ 2 = 1000 * κ := by rw [hκ]; ring
    linarith
  have h3 : ∑ p : Pl n, bb δ₀ N χ τ p ^ 2 ≤ 800 := bb_sq hδ hχ t4 t3
  have h4 : ∑ p : Pl n, wXP N p ^ 2 ≤ M := by
    have e : ∑ p : Pl n, wXP N p ^ 2 ≤ ∑ p : Pl n, (2 * (wXP N p - bb δ₀ N χ τ p) ^ 2 + 2 * bb δ₀ N χ τ p ^ 2) :=
      Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (wXP N p - 2 * bb δ₀ N χ τ p)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e
    rw [hM]
    linarith
  have h3' : ∑ p : Pl n, bb δ₀ N χ τ p ^ 2 ≤ M := h3.trans (by rw [hM]; norm_num)
  have h5 := k4_lin n (goalCoeffs δ₀ ℓ N (δm N n) hδ) (bb δ₀ N χ τ) he (wXP N) hr0 h4 h3' h2 h1
  rw [← hB, ← hL] at h5
  have y6 := int_nu (int6 n (goalCoeffs δ₀ ℓ N (δm N n) hδ) (bb δ₀ N χ τ))
  have b6 := sixth n (goalCoeffs δ₀ ℓ N (δm N n) hδ) (bb δ₀ N χ τ) he h3'
  rw [← hB] at b6
  have g1 := (interface_proved.gaussianMoments (goalCoeffs δ₀ ℓ N (δm N n) hδ) n he (bb δ₀ N χ τ)).1
  change HiggsIF.torusExp (ZMod n) _ (lin n (bb δ₀ N χ τ)) = 0 at g1
  rw [tor_nu (int1 n _ _)] at g1
  refine ⟨fun k => ∫ ω, lin n (bb δ₀ N χ τ) ω ^ (k : ℕ) ∂(nuP n (goalCoeffs δ₀ ℓ N (δm N n) hδ)), fun k => ?_, ?_, fun s => ?_⟩
  · exact (mom_le y6 b6 (by omega)).trans (by linarith)
  · have e1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have e2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have e4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    unfold cum4
    simp only [e1, e2, e4, pow_one, g1]
    linarith
  · rw [Zbox_smul δ₀ ℓ (δm N n) hδ]
    have hE : Measurable fun ω => Complex.exp (Complex.I * ((s * lin n (bb δ₀ N χ τ) ω : ℝ) : ℂ)) :=
      Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul (lin_meas n _))))
    rw [tor_nu (TorusLibF.integrable_of_bdd n _ _ hE ⟨1, fun ω => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]⟩)]
    exact char_tay (lin_meas n _) y6 b6 s


end

end R6

end

/-! # the truncated four-point function of random variables -/

section

open Finset MeasureTheory
open scoped BigOperators

namespace R6

noncomputable section

/-! ## the truncated four-point function of random variables -/

section W

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `⟨ABCD⟩ - ⟨AB⟩⟨CD⟩ - ⟨AC⟩⟨BD⟩ - ⟨AD⟩⟨BC⟩`. -/
def W4 (ν : Measure Ω) (A B C D : Ω → ℝ) : ℝ :=
  ∫ ω, A ω * B ω * C ω * D ω ∂ν - (∫ ω, A ω * B ω ∂ν) * (∫ ω, C ω * D ω ∂ν) - (∫ ω, A ω * C ω ∂ν) * (∫ ω, B ω * D ω ∂ν) - (∫ ω, A ω * D ω ∂ν) * (∫ ω, B ω * C ω ∂ν)

variable (ν : Measure Ω)

theorem i2c (A B : Ω → ℝ) : ∫ ω, A ω * B ω ∂ν = ∫ ω, B ω * A ω ∂ν := by congr 1; funext ω; ring

theorem s01 (A B C D : Ω → ℝ) : W4 ν B A C D = W4 ν A B C D := by
  unfold W4
  rw [i2c ν B A, show (fun ω => B ω * A ω * C ω * D ω) = fun ω => A ω * B ω * C ω * D ω by funext ω; ring]; ring

theorem s02 (A B C D : Ω → ℝ) : W4 ν C B A D = W4 ν A B C D := by
  unfold W4
  rw [i2c ν C B, i2c ν C A, i2c ν B A, show (fun ω => C ω * B ω * A ω * D ω) = fun ω => A ω * B ω * C ω * D ω by funext ω; ring]; ring

theorem s03 (A B C D : Ω → ℝ) : W4 ν D B C A = W4 ν A B C D := by
  unfold W4
  rw [i2c ν D B, i2c ν D C, i2c ν D A, i2c ν C A, i2c ν B A, show (fun ω => D ω * B ω * C ω * A ω) = fun ω => A ω * B ω * C ω * D ω by funext ω; ring]; ring

theorem s12 (A B C D : Ω → ℝ) : W4 ν A C B D = W4 ν A B C D := by
  unfold W4
  rw [i2c ν C B, show (fun ω => A ω * C ω * B ω * D ω) = fun ω => A ω * B ω * C ω * D ω by funext ω; ring]; ring

theorem s13 (A B C D : Ω → ℝ) : W4 ν A D C B = W4 ν A B C D := by
  unfold W4
  rw [i2c ν D B, i2c ν D C, i2c ν C B, show (fun ω => A ω * D ω * C ω * B ω) = fun ω => A ω * B ω * C ω * D ω by funext ω; ring]; ring

theorem s23 (A B C D : Ω → ℝ) : W4 ν A B D C = W4 ν A B C D := by
  unfold W4
  rw [i2c ν D C, show (fun ω => A ω * B ω * D ω * C ω) = fun ω => A ω * B ω * C ω * D ω by funext ω; ring]; ring

/-- the truncated function is symmetric. -/
theorem W4_perm (σ : Equiv.Perm (Fin 4)) : ∀ F : Fin 4 → Ω → ℝ, W4 ν (F (σ 0)) (F (σ 1)) (F (σ 2)) (F (σ 3)) = W4 ν (F 0) (F 1) (F 2) (F 3) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro F; rfl
  | swap_mul f x y hxy ih =>
    intro F
    have h := ih fun i => F (Equiv.swap x y i)
    simp only [Equiv.Perm.mul_apply]
    rw [h]
    clear h ih
    fin_cases x <;> fin_cases y <;> first
      | exact absurd rfl hxy
      | exact s01 ν (F 0) (F 1) (F 2) (F 3)
      | exact s02 ν (F 0) (F 1) (F 2) (F 3)
      | exact s03 ν (F 0) (F 1) (F 2) (F 3)
      | exact s12 ν (F 0) (F 1) (F 2) (F 3)
      | exact s13 ν (F 0) (F 1) (F 2) (F 3)
      | exact s23 ν (F 0) (F 1) (F 2) (F 3)

/-- a variable with an eighth moment. -/
structure V8 (B : ℝ) (Y : Ω → ℝ) : Prop where
  me : Measurable Y
  i8 : Integrable (fun ω => Y ω ^ 8) ν
  m8 : ∫ ω, Y ω ^ 8 ∂ν ≤ B

variable {ν}

theorem sq_two (a b : ℝ) : (a * b) ^ 2 ≤ 1 + 1 / 2 * a ^ 8 + 1 / 2 * b ^ 8 := by
  have h1 : ∀ x : ℝ, x ^ 4 ≤ 1 + x ^ 8 := fun x => by nlinarith [sq_nonneg (x ^ 4 - 1), sq_nonneg (x ^ 4)]
  have h2 : (a * b) ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  linarith [h1 a, h1 b]

theorem sq_three (a b c : ℝ) : (a * b * c) ^ 2 ≤ 1 + 1 / 3 * a ^ 8 + 1 / 3 * b ^ 8 + 1 / 3 * c ^ 8 := by
  have h1 : ∀ x : ℝ, x ^ 6 ≤ 1 + x ^ 8 := fun x => by
    have := pow8 x (n := 6) (by norm_num)
    rwa [(show Even 6 by decide).pow_abs x] at this
  have h2 : (a * b * c) ^ 2 ≤ (a ^ 6 + b ^ 6 + c ^ 6) / 3 := by
    have h3 : a ^ 6 + b ^ 6 + c ^ 6 - 3 * (a * b * c) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) * ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) / 2 := by ring
    have h4 : 0 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) / 2 := by positivity
    linarith
  linarith [h1 a, h1 b, h1 c]

variable [IsProbabilityMeasure ν] {B : ℝ} {P Q R S X : Ω → ℝ}

theorem int_sq (hm : Measurable P) (h : Integrable (fun ω => P ω ^ 2) ν) : Integrable P ν := by
  refine ((integrable_const (1 : ℝ)).add h).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  show ‖P x‖ ≤ 1 + P x ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (P x), sq_nonneg (|P x| - 1), abs_nonneg (P x)]

/-- the square of a variable and of products of two and three. -/
theorem q1 (hP : V8 ν B P) : Integrable (fun ω => P ω ^ 2) ν ∧ ∫ ω, P ω ^ 2 ∂ν ≤ 1 + B := by
  have h0 : ∀ ω, P ω ^ 2 ≤ 1 + P ω ^ 8 := fun ω => by
    have := pow8 (P ω) (n := 2) (by norm_num); rwa [sq_abs] at this
  have hi : Integrable (fun ω => 1 + P ω ^ 8) ν := (integrable_const (1 : ℝ)).add hP.i8
  have h1 : Integrable (fun ω => P ω ^ 2) ν := hi.mono' (hP.me.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h0 ω)
  refine ⟨h1, (integral_mono h1 hi h0).trans ?_⟩
  rw [integral_add (integrable_const _) hP.i8]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [hP.m8]

theorem q2 (hP : V8 ν B P) (hQ : V8 ν B Q) : Integrable (fun ω => (P ω * Q ω) ^ 2) ν ∧ ∫ ω, (P ω * Q ω) ^ 2 ∂ν ≤ 1 + B := by
  have hi1 : Integrable (fun ω => 1 + 1 / 2 * P ω ^ 8) ν := (integrable_const (1 : ℝ)).add (hP.i8.const_mul _)
  have hi : Integrable (fun ω => 1 + 1 / 2 * P ω ^ 8 + 1 / 2 * Q ω ^ 8) ν := hi1.add (hQ.i8.const_mul _)
  have h1 : Integrable (fun ω => (P ω * Q ω) ^ 2) ν := hi.mono' ((hP.me.mul hQ.me).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_two _ _)
  refine ⟨h1, (integral_mono h1 hi fun ω => sq_two _ _).trans ?_⟩
  rw [integral_add hi1 (hQ.i8.const_mul _), integral_add (integrable_const _) (hP.i8.const_mul _), integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [hP.m8, hQ.m8]

theorem q3 (hP : V8 ν B P) (hQ : V8 ν B Q) (hR : V8 ν B R) : Integrable (fun ω => (P ω * Q ω * R ω) ^ 2) ν ∧ ∫ ω, (P ω * Q ω * R ω) ^ 2 ∂ν ≤ 1 + B := by
  have hi1 : Integrable (fun ω => 1 + 1 / 3 * P ω ^ 8) ν := (integrable_const (1 : ℝ)).add (hP.i8.const_mul _)
  have hi2 : Integrable (fun ω => 1 + 1 / 3 * P ω ^ 8 + 1 / 3 * Q ω ^ 8) ν := hi1.add (hQ.i8.const_mul _)
  have hi : Integrable (fun ω => 1 + 1 / 3 * P ω ^ 8 + 1 / 3 * Q ω ^ 8 + 1 / 3 * R ω ^ 8) ν := hi2.add (hR.i8.const_mul _)
  have h1 : Integrable (fun ω => (P ω * Q ω * R ω) ^ 2) ν := hi.mono' (((hP.me.mul hQ.me).mul hR.me).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_three _ _ _)
  refine ⟨h1, (integral_mono h1 hi fun ω => sq_three _ _ _).trans ?_⟩
  rw [integral_add hi2 (hR.i8.const_mul _), integral_add hi1 (hQ.i8.const_mul _), integral_add (integrable_const _) (hP.i8.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [hP.m8, hQ.m8, hR.m8]

theorem j2 (hP : V8 ν B P) (hQ : V8 ν B Q) : Integrable (fun ω => P ω * Q ω) ν := int_sq (hP.me.mul hQ.me) (q2 hP hQ).1

theorem j4 (hP : V8 ν B P) (hQ : V8 ν B Q) (hR : V8 ν B R) (hS : V8 ν B S) : Integrable (fun ω => P ω * Q ω * R ω * S ω) ν := by
  have h1 := (q2 hP hQ).1
  have h2 := (q2 hR hS).1
  refine (h1.add h2).mono' (((hP.me.mul hQ.me).mul hR.me).mul hS.me).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  show ‖P ω * Q ω * R ω * S ω‖ ≤ (P ω * Q ω) ^ 2 + (R ω * S ω) ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (P ω * Q ω + R ω * S ω), sq_nonneg (P ω * Q ω - R ω * S ω), sq_nonneg (P ω * Q ω), sq_nonneg (R ω * S ω)]

/-- Young's inequality for a small variable `D` and a variable `P`. -/
theorem young {D : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hD : Measurable D) (iD : Integrable (fun ω => D ω ^ 2) ν) (mD : ∫ ω, D ω ^ 2 ∂ν ≤ r ^ 2)
    (hP : Measurable P) (iP : Integrable (fun ω => P ω ^ 2) ν) (mP : ∫ ω, P ω ^ 2 ∂ν ≤ B) : Integrable (fun ω => D ω * P ω) ν ∧ |∫ ω, D ω * P ω ∂ν| ≤ r * (1 + B) / 2 := by
  have hq : 0 < 1 / (2 * r) := by positivity
  have h0 : ∀ ω, ‖D ω * P ω‖ ≤ 1 / (2 * r) * D ω ^ 2 + r / 2 * P ω ^ 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_mul]
    have h : 1 / (2 * r) * D ω ^ 2 + r / 2 * P ω ^ 2 - |D ω| * |P ω| = 1 / (2 * r) * (|D ω| - r * |P ω|) ^ 2 := by
      rw [← sq_abs (D ω), ← sq_abs (P ω)]; field_simp; ring
    have h1 : 0 ≤ 1 / (2 * r) * (|D ω| - r * |P ω|) ^ 2 := by positivity
    linarith
  have hi : Integrable (fun ω => 1 / (2 * r) * D ω ^ 2 + r / 2 * P ω ^ 2) ν := (iD.const_mul _).add (iP.const_mul _)
  refine ⟨hi.mono' (hD.mul hP).aestronglyMeasurable (ae_of_all _ h0), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ h0)).trans ?_
  rw [integral_add (iD.const_mul _) (iP.const_mul _), integral_const_mul, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left mD hq.le
  have h2 := mul_le_mul_of_nonneg_left mP (show 0 ≤ r / 2 by positivity)
  have h3 : 1 / (2 * r) * r ^ 2 = r / 2 := by field_simp
  rw [h3] at h1
  linarith

/-- **the truncated function changes little in the mean square.** -/
theorem W4_close {r : ℝ} (hr : 0 < r) {Y : Fin 4 → Ω → ℝ} (hX : V8 ν B X) (hY : ∀ i, V8 ν B (Y i)) (hD : ∀ i, ∫ ω, (Y i ω - X ω) ^ 2 ∂ν ≤ r ^ 2) :
    W4 ν X X X X ≤ W4 ν (Y 0) (Y 1) (Y 2) (Y 3) + 2 * r * (2 + B) * (1 + 3 * (1 + B)) := by
  have hB0 : 0 ≤ B := (integral_nonneg fun ω => by positivity).trans hX.m8
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = r * (1 + (1 + B)) / 2 := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have mD : ∀ i, Measurable fun ω => Y i ω - X ω := fun i => (hY i).me.sub hX.me
  have iD : ∀ i, Integrable (fun ω => (Y i ω - X ω) ^ 2) ν := fun i => by
    have h1 : (fun ω => (Y i ω - X ω) ^ 2) = fun ω => 1 * Y i ω ^ 2 + -2 * (Y i ω * X ω) + 1 * X ω ^ 2 := by funext ω; ring
    rw [h1]; exact (((q1 (hY i)).1.const_mul _).add ((j2 (hY i) hX).const_mul _)).add ((q1 hX).1.const_mul _)
  -- the pairs
  have p1 : ∀ i k, |∫ ω, Y i ω * Y k ω ∂ν - ∫ ω, X ω * X ω ∂ν| ≤ 2 * e := fun i k => by
    obtain ⟨a1, a2⟩ := young hr (mD i) (iD i) (hD i) (hY k).me (q1 (hY k)).1 (q1 (hY k)).2
    obtain ⟨b1, b2⟩ := young hr (mD k) (iD k) (hD k) hX.me (q1 hX).1 (q1 hX).2
    rw [← he] at a2 b2
    have h1 : ∫ ω, Y i ω * Y k ω ∂ν - ∫ ω, X ω * X ω ∂ν = ∫ ω, (Y i ω - X ω) * Y k ω ∂ν + ∫ ω, (Y k ω - X ω) * X ω ∂ν := by
      rw [← integral_sub (j2 (hY i) (hY k)) (j2 hX hX), ← integral_add a1 b1]
      congr 1; funext ω; ring
    rw [h1]
    exact (abs_add_le _ _).trans (by linarith)
  have p2 : ∀ {P Q : Ω → ℝ}, V8 ν B P → V8 ν B Q → |∫ ω, P ω * Q ω ∂ν| ≤ 1 + B := fun {P Q} hP hQ => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun ω => 1 / 2 * P ω ^ 2 + 1 / 2 * Q ω ^ 2) (((q1 hP).1.const_mul _).add ((q1 hQ).1.const_mul _)) (ae_of_all _ fun ω => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (P ω + Q ω), sq_nonneg (P ω - Q ω)]
    · rw [integral_add ((q1 hP).1.const_mul _) ((q1 hQ).1.const_mul _), integral_const_mul, integral_const_mul]
      linarith [(q1 hP).2, (q1 hQ).2]
  have p3 : ∀ i k l m, (∫ ω, Y i ω * Y k ω ∂ν) * (∫ ω, Y l ω * Y m ω ∂ν) ≤ (∫ ω, X ω * X ω ∂ν) * (∫ ω, X ω * X ω ∂ν) + 4 * e * (1 + B) := fun i k l m => by
    have a1 := p1 i k
    have a2 := p1 l m
    have a3 := p2 (hY l) (hY m)
    have a4 := p2 hX hX
    generalize ∫ ω, Y i ω * Y k ω ∂ν = u at *
    generalize ∫ ω, Y l ω * Y m ω ∂ν = v at *
    generalize ∫ ω, X ω * X ω ∂ν = x at *
    have h1 : u * v - x * x = (u - x) * v + x * (v - x) := by ring
    have h2 : |(u - x) * v| ≤ 2 * e * (1 + B) := by rw [abs_mul]; exact mul_le_mul a1 a3 (abs_nonneg _) (by positivity)
    have h3 : |x * (v - x)| ≤ (1 + B) * (2 * e) := by rw [abs_mul]; exact mul_le_mul a4 a2 (abs_nonneg _) (by positivity)
    linarith [le_abs_self ((u - x) * v), le_abs_self (x * (v - x))]
  -- the product of four
  have p4 : ∫ ω, X ω * X ω * X ω * X ω ∂ν ≤ ∫ ω, Y 0 ω * Y 1 ω * Y 2 ω * Y 3 ω ∂ν + 4 * e := by
    obtain ⟨a1, a2⟩ := young hr (mD 0) (iD 0) (hD 0) (((hY 1).me.mul (hY 2).me).mul (hY 3).me) (q3 (hY 1) (hY 2) (hY 3)).1 (q3 (hY 1) (hY 2) (hY 3)).2
    obtain ⟨b1, b2⟩ := young hr (mD 1) (iD 1) (hD 1) ((hX.me.mul (hY 2).me).mul (hY 3).me) (q3 hX (hY 2) (hY 3)).1 (q3 hX (hY 2) (hY 3)).2
    obtain ⟨c1, c2⟩ := young hr (mD 2) (iD 2) (hD 2) ((hX.me.mul hX.me).mul (hY 3).me) (q3 hX hX (hY 3)).1 (q3 hX hX (hY 3)).2
    obtain ⟨d1, d2⟩ := young hr (mD 3) (iD 3) (hD 3) ((hX.me.mul hX.me).mul hX.me) (q3 hX hX hX).1 (q3 hX hX hX).2
    rw [← he] at a2 b2 c2 d2
    simp only [Pi.mul_apply] at a1 a2 b1 b2 c1 c2 d1 d2
    have h1 : ∫ ω, Y 0 ω * Y 1 ω * Y 2 ω * Y 3 ω ∂ν - ∫ ω, X ω * X ω * X ω * X ω ∂ν = ∫ ω, (Y 0 ω - X ω) * (Y 1 ω * Y 2 ω * Y 3 ω) ∂ν + ∫ ω, (Y 1 ω - X ω) * (X ω * Y 2 ω * Y 3 ω) ∂ν
        + (∫ ω, (Y 2 ω - X ω) * (X ω * X ω * Y 3 ω) ∂ν + ∫ ω, (Y 3 ω - X ω) * (X ω * X ω * X ω) ∂ν) := by
      have ab : Integrable (fun ω => (Y 0 ω - X ω) * (Y 1 ω * Y 2 ω * Y 3 ω) + (Y 1 ω - X ω) * (X ω * Y 2 ω * Y 3 ω)) ν := a1.add b1
      have cd : Integrable (fun ω => (Y 2 ω - X ω) * (X ω * X ω * Y 3 ω) + (Y 3 ω - X ω) * (X ω * X ω * X ω)) ν := c1.add d1
      rw [← integral_sub (j4 (hY 0) (hY 1) (hY 2) (hY 3)) (j4 hX hX hX hX), ← integral_add a1 b1, ← integral_add c1 d1, ← integral_add ab cd]
      congr 1; funext ω; ring
    linarith [(abs_le.1 a2).1, (abs_le.1 b2).1, (abs_le.1 c2).1, (abs_le.1 d2).1]
  have t1 := p3 0 1 2 3
  have t2 := p3 0 2 1 3
  have t3 := p3 0 3 1 2
  unfold W4
  have h2 : 2 * r * (2 + B) * (1 + 3 * (1 + B)) = 4 * e + 3 * (4 * e * (1 + B)) := by rw [he]; ring
  linarith

/-- **one slot is linear**: if the truncated function of a finite sum is positive, it is positive for one of the terms. -/
theorem pick {ι : Type*} (K : Finset ι) (A : ι → Ω → ℝ) (hA : ∀ k, V8 ν B (A k)) (hP : V8 ν B P) (hQ : V8 ν B Q) (hR : V8 ν B R)
    (h : 0 < W4 ν (fun ω => ∑ k ∈ K, A k ω) P Q R) : ∃ k ∈ K, 0 < W4 ν (A k) P Q R := by
  have e : W4 ν (fun ω => ∑ k ∈ K, A k ω) P Q R = ∑ k ∈ K, W4 ν (A k) P Q R := by
    have e2 : ∀ {S : Ω → ℝ}, V8 ν B S → ∫ ω, (∑ k ∈ K, A k ω) * S ω ∂ν = ∑ k ∈ K, ∫ ω, A k ω * S ω ∂ν := fun {S} hS => by
      rw [← integral_finsetSum _ fun k _ => j2 (hA k) hS]
      congr 1; funext ω; rw [sum_mul]
    have e4 : ∫ ω, (∑ k ∈ K, A k ω) * P ω * Q ω * R ω ∂ν = ∑ k ∈ K, ∫ ω, A k ω * P ω * Q ω * R ω ∂ν := by
      rw [← integral_finsetSum _ fun k _ => j4 (hA k) hP hQ hR]
      congr 1; funext ω; rw [sum_mul, sum_mul, sum_mul]
    unfold W4
    rw [e4, e2 hP, e2 hQ, e2 hR, sum_mul, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  rw [e] at h
  by_contra hn
  push Not at hn
  exact absurd h (not_lt.2 (sum_nonpos hn))

/-- the same in all four slots. -/
theorem pick4 {ι : Type*} (K : Fin 4 → Finset ι) (A : ι → Ω → ℝ) (hA : ∀ k, V8 ν B (A k)) (hS : ∀ i, V8 ν B (fun ω => ∑ k ∈ K i, A k ω))
    (h : 0 < W4 ν (fun ω => ∑ k ∈ K 0, A k ω) (fun ω => ∑ k ∈ K 1, A k ω) (fun ω => ∑ k ∈ K 2, A k ω) (fun ω => ∑ k ∈ K 3, A k ω)) :
    ∃ κ : Fin 4 → ι, (∀ i, κ i ∈ K i) ∧ 0 < W4 ν (A (κ 0)) (A (κ 1)) (A (κ 2)) (A (κ 3)) := by
  obtain ⟨k0, m0, h⟩ := pick (K 0) A hA (hS 1) (hS 2) (hS 3) h
  rw [← s01] at h
  obtain ⟨k1, m1, h⟩ := pick (K 1) A hA (hA k0) (hS 2) (hS 3) h
  rw [s01, ← s02] at h
  obtain ⟨k2, m2, h⟩ := pick (K 2) A hA (hA k1) (hA k0) (hS 3) h
  rw [s02, ← s03] at h
  obtain ⟨k3, m3, h⟩ := pick (K 3) A hA (hA k1) (hA k2) (hA k0) h
  rw [s03] at h
  refine ⟨![k0, k1, k2, k3], fun i => ?_, h⟩
  fin_cases i
  · exact m0
  · exact m1
  · exact m2
  · exact m3

end W

end

end R6

end

/-! # linear functionals of a law; `SrcCont`, `SrcDeriv` in the limit -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean LowP DerP LimP
open scoped BigOperators

namespace R6

noncomputable section

/-! ## linear functionals of a law -/

section Lin

variable {k : ℕ} {ν : Measure (Vec k)} {Z : Source → ℂ} {f : Fin k → Source}

/-- `∑ τ i x i`. -/
def L (τ : Fin k → ℝ) (x : Vec k) : ℝ := ∑ i, τ i * x i

theorem L_meas (τ : Fin k → ℝ) : Measurable (L τ) := by unfold L; fun_prop

theorem inner_L (τ : Fin k → ℝ) (x : Vec k) : inner ℝ x (WithLp.toLp 2 τ : Vec k) = L τ x := by
  rw [PiLp.inner_apply]
  rfl

/-- the characteristic function of a linear functional. -/
theorem L_char (hc : ∀ t : Vec k, charFun ν t = Z (∑ i, t i • f i)) (τ : Fin k → ℝ) (s : ℝ) :
    ∫ x, Complex.exp (((s * L τ x : ℝ) : ℂ) * Complex.I) ∂ν = Z (s • ∑ i, τ i • f i) := by
  have h := hc (WithLp.toLp 2 fun i => s * τ i)
  have e1 : ∑ i, (WithLp.toLp 2 (fun i => s * τ i) : Vec k) i • f i = s • ∑ i, τ i • f i := by
    rw [smul_sum]; exact sum_congr rfl fun i _ => by rw [smul_smul]
  rw [e1] at h
  rw [← h, charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show Complex.exp (((s * L τ x : ℝ) : ℂ) * Complex.I) = Complex.exp (((inner ℝ x (WithLp.toLp 2 (fun i => s * τ i) : Vec k) : ℝ) : ℂ) * Complex.I)
  rw [inner_L]
  congr 3
  unfold L; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- the law of a linear functional is the law of the smeared field with the combined source. -/
theorem L_map (hp : IsProbabilityMeasure ν) (hc : ∀ t : Vec k, charFun ν t = Z (∑ i, t i • f i)) (τ : Fin k → ℝ) {ν₁ : Measure ℝ} (h1 : IsProbabilityMeasure ν₁)
    (h2 : ∀ s : ℝ, charFun ν₁ s = Z (s • ∑ i, τ i • f i)) : ν.map (L τ) = ν₁ := by
  have : IsProbabilityMeasure (ν.map (L τ)) := (Measure.isProbabilityMeasure_map_iff (L_meas τ).aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  funext s
  rw [h2, ← L_char hc, charFun_apply, integral_map (L_meas τ).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show Complex.exp (((inner ℝ (L τ x) s : ℝ) : ℂ) * Complex.I) = _
  rfl

theorem L_V8 (hp : IsProbabilityMeasure ν) (hc : ∀ t : Vec k, charFun ν t = Z (∑ i, t i • f i)) (τ : Fin k → ℝ) {ν₁ : Measure ℝ} (h1 : IsProbabilityMeasure ν₁)
    (h2 : ∀ s : ℝ, charFun ν₁ s = Z (s • ∑ i, τ i • f i)) {B : ℝ} (h3 : Integrable (fun x => x ^ 8) ν₁) (h4 : ∫ x, x ^ 8 ∂ν₁ ≤ B) :
    V8 ν B (L τ) ∧ W4 ν (L τ) (L τ) (L τ) (L τ) = ∫ x, x ^ 4 ∂ν₁ - 3 * (∫ x, x ^ 2 ∂ν₁) ^ 2 := by
  have e := L_map hp hc τ h1 h2
  have hm := (L_meas τ).aemeasurable (μ := ν)
  have e1 : ∀ n : ℕ, ∫ x, L τ x ^ n ∂ν = ∫ x, x ^ n ∂ν₁ := fun n => by
    rw [← e, integral_map hm (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ⟨⟨L_meas τ, ?_, ?_⟩, ?_⟩
  · rw [← e, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hm] at h3
    exact h3
  · rw [e1]; exact h4
  · unfold W4
    rw [← e1, ← e1]
    have a4 : (fun x : Vec k => L τ x * L τ x * L τ x * L τ x) = fun x => L τ x ^ 4 := by funext x; ring
    have a2 : (fun x : Vec k => L τ x * L τ x) = fun x => L τ x ^ 2 := by funext x; ring
    rw [a4, a2]; ring

end Lin

/-! ## the limit: laws of single sources with explicit bounds, sources of the form `tsrc φ ψ` -/

theorem cofM {δ₀ : ℝ} (hδ : 0 < δ₀) {ψ : ℝ → ℝ} (hψ : Smo ψ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : ℝ → ℝ, (∀ t, |φ t| ≤ 4) → (∀ t, φ t ≠ 0 → |t| ≤ δ₀) →
    ∀ (N n : ℕ) [NeZero n], ∑ p, cof (n := n) (eps δ₀ N) (tsrc φ ψ) p ^ 2 ≤ M := by
  obtain ⟨A, hA⟩ := hψ.2.exists_bound_of_continuous hψ.1.continuous
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  obtain ⟨R, -, hR0, -, hR, -⟩ := smo_data hψ
  refine ⟨3 * ((4 * A * A) ^ 2 * (2 * (max δ₀ R + δ₀) + δ₀) ^ 3), by positivity, fun φ h1 h2 N n _ => ?_⟩
  refine cof_bdd' hδ (by positivity) (hδ.le.trans (le_max_left _ _)) (fun x i k => ?_) (fun x i k h l => ?_) N n
  · have h3 : |(if i = 0 ∧ k = 1 then (1 : ℝ) else if i = 1 ∧ k = 0 then -1 else 0)| ≤ 1 := by split_ifs <;> norm_num
    show |(if i = 0 ∧ k = 1 then (1 : ℝ) else if i = 1 ∧ k = 0 then -1 else 0) * (φ (x 2) * ψ (x 0) * ψ (x 1))| ≤ 4 * A * A
    rw [abs_mul, abs_mul, abs_mul]
    have a0 := hA (x 0); have a1 := hA (x 1)
    rw [Real.norm_eq_abs] at a0 a1
    calc _ ≤ 1 * (4 * A * A) := mul_le_mul h3 (mul_le_mul (mul_le_mul (h1 _) a0 (abs_nonneg _) (by norm_num)) a1 (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = _ := one_mul _
  · have h3 : φ (x 2) * ψ (x 0) * ψ (x 1) ≠ 0 := right_ne_zero_of_mul h
    have h4 := right_ne_zero_of_mul h3
    have h5 := left_ne_zero_of_mul h3
    have h6 := right_ne_zero_of_mul h5
    have h7 := left_ne_zero_of_mul h5
    fin_cases l
    · exact (hR _ h6).trans (le_max_right _ _)
    · exact (hR _ h4).trans (le_max_right _ _)
    · exact (h2 _ h7).trans (le_max_left _ _)

theorem tsrc_smul (s : ℝ) (φ ψ : ℝ → ℝ) : s • tsrc φ ψ = tsrc (fun t => s * φ t) ψ := by
  funext x i k; simp only [tsrc, Pi.smul_apply, smul_eq_mul]; ring

section Model

variable [LamR]
variable {δ₀ ℓ : ℝ} (hδ : 0 < δ₀) {j N₀ : ℕ} (hj : 0 < j) (hje : Even j) {δm : ℕ → ℕ → ℝ} {Zlev : ℕ → Source → ℂ}
  (H : ∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) {Z : Source → ℂ} (hZ : IsContinuumLimit Zlev Z)
include hδ hj hje H hZ

theorem law_src {g : Source} (hg : IsTest g) {M : ℝ} (hM : ∀ (N n : ℕ) [NeZero n], ∑ p, cof (n := n) (eps δ₀ N) g p ^ 2 ≤ M) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ s : ℝ, charFun ν s = Z (s • g)) ∧ Integrable (fun x => x ^ 8) ν ∧ ∫ x, x ^ 8 ∂ν ≤ 800 * M ^ 4 ∧ ∫ x, x ∂ν = 0 := by
  obtain ⟨ν, h1, h2⟩ := limit_law hδ hj hje H hZ (fun _ : Fin 1 => g) (fun _ => hg) (M := M) fun _ N n _ => hM N n
  have hm : Measurable fun x : Vec 1 => x 0 := by fun_prop
  have := h1.pr
  refine ⟨ν.map fun x => x 0, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun s => ?_, ?_, ?_, ?_⟩
  · have e := h2 (EuclideanSpace.single 0 s)
    rw [Fin.sum_univ_one] at e
    have e1 : (EuclideanSpace.single (0 : Fin 1) s : Vec 1) 0 = s := by simp
    rw [e1] at e
    rw [← e, charFun_apply, charFun_apply, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show Complex.exp (((inner ℝ (x 0) s : ℝ) : ℂ) * Complex.I) = Complex.exp (((inner ℝ x (EuclideanSpace.single (0 : Fin 1) s) : ℝ) : ℂ) * Complex.I)
    rw [PiLp.inner_apply, Fin.sum_univ_one, e1]
  · rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hm.aemeasurable]; exact h1.i8 0
  · rw [integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]; exact h1.m8 0
  · rw [integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]; exact h1.m1 0

/-- `SrcCont` in the limit: a small time profile. -/
theorem nearC {ψ : ℝ → ℝ} (hψ : Smo ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : ℝ → ℝ, Smo φ → ∀ B : ℝ, 0 < B → ∫ t, φ t ^ 2 < B ^ 2 → ∀ s : ℝ, 0 < s → ‖Z (s • tsrc φ ψ) - 1‖ ≤ C * B * s := by
  obtain ⟨C, hC, h⟩ := srcCont δ₀ ℓ hδ j hj hje δm ψ hψ
  refine ⟨C, hC, fun φ hφ B hB hB2 s hs => ?_⟩
  have h1 := smo_cmul s hφ
  have h2 := pass H hZ (fun q => ‖q.1 - q.2‖) (by fun_prop) _ (tsrc_test h1 hψ) (tsrc_test smo_zero hψ) (h _ _ h1 smo_zero (s * B) (by positivity) (by
    have e : (fun t => (s * φ t - 0) ^ 2) = fun t => s ^ 2 * φ t ^ 2 := by funext t; ring
    rw [e, integral_const_mul, mul_pow]
    exact mul_lt_mul_of_pos_left hB2 (by positivity)))
  rw [tsrc_zero, R2.continuum_zero hδ hj H hZ, ← tsrc_smul] at h2
  exact h2.trans (le_of_eq (by ring))

/-- `SrcDeriv` in the limit: a time profile that is the derivative of a small function. -/
theorem nearD {ψ : ℝ → ℝ} (hψ : Smo ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : ℝ → ℝ, Smo φ → (∀ t, φ t ≠ 0 → 0 ≤ t ∧ t ≤ δ₀) → ∀ B : ℝ, 0 < B → (∀ t, |φ t| ≤ B) →
    ∀ s : ℝ, 0 < s → ‖Z (s • tsrc (deriv φ) ψ) - 1‖ ≤ C * B * s := by
  obtain ⟨C, hC, h⟩ := srcDeriv δ₀ ℓ hδ j hj hje δm δ₀ ψ hψ
  refine ⟨C, hC, fun φ hφ hs1 B hB hB2 s hs => ?_⟩
  have h1 := smo_cmul s hφ
  have e : deriv (fun t => s * φ t) = fun t => s * deriv φ t := by funext t; exact deriv_const_mul_field s
  have h3 := h _ h1 (fun t ht => hs1 t (right_ne_zero_of_mul ht)) (s * B) (by positivity) fun t => by
    rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left (hB2 t) hs.le
  rw [e, ← tsrc_smul] at h3
  have ht := NGG1.isTest_smul s (tsrc_test (smo_deriv hφ) hψ)
  have h2 := pass H hZ (fun q => ‖q.1 - 1‖) (by fun_prop) _ ht ht h3
  exact h2.trans (le_of_eq (by ring))

end Model

end

end R6

end

/-! # the clause `SepKur` and the goal with it, from the same hypotheses -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean LowP DerP LimP
open scoped BigOperators

namespace R6

noncomputable section

/-- **the truncated four-point function at different points is not zero**: there are four test sources with supports in four consecutive disjoint time slabs, and the joint law `P` on `ℝ⁴`
of the four smeared fields in the limit (its characteristic function is `s ↦ Z (∑ s i • f i)`; mean 0, finite eighth moments), with
`⟨x₀x₁x₂x₃⟩ - ⟨x₀x₁⟩⟨x₂x₃⟩ - ⟨x₀x₂⟩⟨x₁x₃⟩ - ⟨x₀x₃⟩⟨x₁x₂⟩ > 0`. -/
def SepKur (Z : Source → ℂ) : Prop :=
  ∃ (f : Fin 4 → Source) (P : Measure (Fin 4 → ℝ)), (∀ i, IsTest (f i)) ∧ (∀ i k, i < k → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f k), x 2 < y 2) ∧
    IsProbabilityMeasure P ∧ (∀ s : Fin 4 → ℝ, Z (∑ i, s i • f i) = ∫ x, Complex.exp (Complex.I * ((∑ i, s i * x i : ℝ) : ℂ)) ∂P) ∧
    (∀ i, Integrable (fun x : Fin 4 → ℝ => x i ^ 8) P) ∧ (∀ i, ∫ x : Fin 4 → ℝ, x i ∂P = 0) ∧
    0 < ∫ x : Fin 4 → ℝ, x 0 * x 1 * x 2 * x 3 ∂P - (∫ x : Fin 4 → ℝ, x 0 * x 1 ∂P) * (∫ x : Fin 4 → ℝ, x 2 * x 3 ∂P)
      - (∫ x : Fin 4 → ℝ, x 0 * x 2 ∂P) * (∫ x : Fin 4 → ℝ, x 1 * x 3 ∂P) - (∫ x : Fin 4 → ℝ, x 0 * x 3 ∂P) * (∫ x : Fin 4 → ℝ, x 1 * x 2 ∂P)

/-- a combination of thin plateaus with coefficients at most 4. -/
theorem sgnd_b4 {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (hn : 0 < n) (σ : ℕ → ℝ) (hσ : ∀ k, |σ k| ≤ 4) :
    (∀ t, |sgnd σ χ n δ n t| ≤ 4) ∧ (∀ t, sgnd σ χ n δ n t ≠ 0 → |t| ≤ δ) := by
  constructor
  · intro t
    have h1 := (plus_range hδ hχ (n := n) t).2
    have h3 : |sgnd σ χ n δ n t| ≤ 4 * sgnd (fun _ => 1) χ n δ n t := by
      unfold sgnd
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [one_mul, abs_mul, abs_of_nonneg (show 0 ≤ thin χ n δ k t from (hχ.range _).1)]
      exact mul_le_mul_of_nonneg_right (hσ k) (hχ.range _).1
    linarith
  · intro t h
    by_contra ht
    refine h (plus_out hδ hχ hn (fun h2 => ht ?_) σ)
    rw [abs_of_pos h2.1]; exact h2.2.le

/-- the combinations of the thin sources. -/
theorem tsrc_comb (χ ψ : ℝ → ℝ) (n : ℕ) (δ : ℝ) (τ : ℕ → ℝ) : ∑ k : Fin n, τ k • tsrc (fun t => 4 * thin χ n δ k t) ψ = tsrc (sgnd (fun k => 4 * τ k) χ n δ n) ψ := by
  funext x i l
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [tsrc, sgnd, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_range (fun k => 4 * τ k * thin χ n δ k (x 2)), sum_mul, sum_mul, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem thin_time {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (hn : 0 < n) (ψ : ℝ → ℝ) {k l : ℕ} (hkl : k < l) {x y : R3}
    (hx : x ∈ tsupport (tsrc (fun t => 4 * thin χ n δ k t) ψ)) (hy : y ∈ tsupport (tsrc (fun t => 4 * thin χ n δ l t) ψ)) : x 2 < y 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ (q : ℕ) (z : R3), z ∈ tsupport (tsrc (fun t => 4 * thin χ n δ q t) ψ) → 0 < (n : ℝ) * z 2 - q * δ ∧ (n : ℝ) * z 2 - q * δ < δ := by
    intro q z hz
    have h1 : z 2 ∈ tsupport (fun t => 4 * thin χ n δ q t) := tsrc_supp _ _ hz
    have h2 : z 2 ∈ tsupport (thin χ n δ q) := closure_mono (fun t ht => right_ne_zero_of_mul ht) h1
    exact hχ.supp (thin_supp n q h2)
  have h1 := (key k x hx).2
  have h2 := (key l y hy).1
  have h3 : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  have h4 : (n : ℝ) * x 2 < n * y 2 := by nlinarith
  exact lt_of_mul_lt_mul_left h4 hn'.le

/-- the last step: four thin sources in different slabs with a positive truncated function, put in the order of the time. -/
theorem sep_of_four {Z : Source → ℂ} {n : ℕ} {f : Fin n → Source} (hf : ∀ k, IsTest (f k)) (ht : ∀ k l, k < l → ∀ x ∈ tsupport (f k), ∀ y ∈ tsupport (f l), x 2 < y 2)
    {M : ℝ} {ν : Measure (Vec n)} (hg : Good M ν) (hc : ∀ t : Vec n, charFun ν t = Z (∑ i, t i • f i)) (κ : Fin 4 → Fin n) (hκ : Function.Injective κ)
    (h : 0 < W4 ν (fun x => x (κ 0)) (fun x => x (κ 1)) (fun x => x (κ 2)) (fun x => x (κ 3))) : SepKur Z := by
  classical
  have := hg.pr
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), Monotone (κ ∘ σ) := ⟨Tuple.sort κ, Tuple.monotone_sort κ⟩
  have hs : StrictMono (κ ∘ σ) := hσ.strictMono_of_injective (hκ.comp σ.injective)
  rw [← W4_perm ν σ (fun i x => x (κ i))] at h
  have hm : Measurable fun (x : Vec n) (i : Fin 4) => x (κ (σ i)) := measurable_pi_iff.2 fun i => by fun_prop
  have iq : ∀ G : (Fin 4 → ℝ) → ℝ, Measurable G → ∫ x, G x ∂(ν.map fun (x : Vec n) (i : Fin 4) => x (κ (σ i))) = ∫ x : Vec n, G (fun i => x (κ (σ i))) ∂ν := fun G hG =>
    integral_map hm.aemeasurable hG.aestronglyMeasurable
  refine ⟨fun i => f (κ (σ i)), ν.map fun x i => x (κ (σ i)), fun i => hf _, fun i k hik => ht _ _ (hs hik), (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun s => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · have e := hc (WithLp.toLp 2 fun k => ∑ i, if κ (σ i) = k then s i else 0)
    have e1 : ∑ k, (WithLp.toLp 2 (fun k => ∑ i, if κ (σ i) = k then s i else 0) : Vec n) k • f k = ∑ i, s i • f (κ (σ i)) := by
      show ∑ k, (∑ i, if κ (σ i) = k then s i else 0) • f k = _
      simp only [sum_smul, ite_smul, zero_smul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq univ (κ (σ i)) fun k => s i • f k, if_pos (mem_univ _)]
    rw [e1] at e
    rw [← e, charFun_apply, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show Complex.exp (((inner ℝ x (WithLp.toLp 2 (fun k => ∑ i, if κ (σ i) = k then s i else 0) : Vec n) : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * ((∑ i, s i * x (κ (σ i)) : ℝ) : ℂ))
    rw [inner_L, mul_comm]
    congr 3
    unfold L
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq univ (κ (σ i)) fun k => s i * x k, if_pos (mem_univ _)]
  · rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hm.aemeasurable]
    exact hg.i8 (κ (σ i))
  · rw [iq (fun x => x i) (by fun_prop)]
    exact hg.m1 (κ (σ i))
  · rw [iq (fun x => x 0 * x 1 * x 2 * x 3) (by fun_prop), iq (fun x => x 0 * x 1) (by fun_prop), iq (fun x => x 2 * x 3) (by fun_prop), iq (fun x => x 0 * x 2) (by fun_prop),
      iq (fun x => x 1 * x 3) (by fun_prop), iq (fun x => x 0 * x 3) (by fun_prop), iq (fun x => x 1 * x 2) (by fun_prop)]
    exact h

theorem limQ_sep [LamR] : LimQ fun _ => SepKur := by
  intro δ₀ hδ ℓ j hj hje δm n₀ kk hkk hK Zlev H Z hZ
  obtain ⟨ψ, ε₀, cK, CK, hψ, hε₀, hcK, hKA⟩ := srcNG_plat δ₀ hδ ℓ j hj hje δm 1 n₀ kk hkk hK
  obtain ⟨C₁, hC₁, nC⟩ := nearC hδ hj hje H hZ hψ
  obtain ⟨C₂, hC₂, nD⟩ := nearD hδ hj hje H hZ hψ
  obtain ⟨M, hM0, hM⟩ := cofM hδ hψ
  -- the numbers
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 800 * M ^ 4 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ 2 * r * (2 + B) * (1 + 3 * (1 + B)) ≤ cK / 4 := by
    refine ⟨cK / (8 * ((2 + B) * (1 + 3 * (1 + B)))), by positivity, le_of_eq ?_⟩
    have h1 : (2 + B) ≠ 0 := by positivity
    have h2 : 1 + 3 * (1 + B) ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = r / (2 * (1 + B)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs2 : 2 * s ^ 2 * (1 + B) ≤ r ^ 2 / 2 := by
    have e : 2 * s ^ 2 * (1 + B) = r ^ 2 / 2 / (1 + B) := by rw [hs]; field_simp
    rw [e]; exact div_le_self (by positivity) (by linarith)
  obtain ⟨a₀, ha⟩ : ∃ a₀ : ℝ, a₀ = r ^ 2 * s / 4 := ⟨_, rfl⟩
  have ha0 : 0 < a₀ := by rw [ha]; positivity
  have small : ∀ A : ℝ, A ≤ a₀ → 2 * A / s + 2 * s ^ 2 * (1 + B) ≤ r ^ 2 := fun A hA => by
    have h1 : 2 * A / s ≤ r ^ 2 / 2 := by rw [div_le_iff₀ hs0]; rw [ha] at hA; linarith
    linarith
  obtain ⟨b₀, hb0, hb1⟩ : ∃ b₀ : ℝ, 0 < b₀ ∧ C₁ * b₀ ≤ a₀ := by
    refine ⟨a₀ / (C₁ + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  -- the plateau
  obtain ⟨χ, hχ'⟩ := plat_exists δ₀ (show 0 < min ε₀ (b₀ ^ 2 / 5) from lt_min hε₀ (by positivity))
  have hχ : IsPlat δ₀ ε₀ χ := plat_mono (min_le_left _ _) hχ'
  -- the number of slabs
  obtain ⟨m, hm⟩ := exists_nat_gt (C₂ * (6 * δ₀) / a₀)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 4 * m := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hD2 : C₂ * (6 * δ₀ / n) ≤ a₀ := by
    rw [mul_div_assoc', div_le_iff₀ hn']
    rw [div_lt_iff₀ ha0] at hm
    have : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
    nlinarith
  -- laws of single sources
  have hsrc : ∀ φ : ℝ → ℝ, Smo φ → (∀ t, |φ t| ≤ 4) → (∀ t, φ t ≠ 0 → |t| ≤ δ₀) → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ s : ℝ, charFun ν s = Z (s • tsrc φ ψ)) ∧
      Integrable (fun x => x ^ 8) ν ∧ ∫ x, x ^ 8 ∂ν ≤ B ∧ ∫ x, x ∂ν = 0 := fun φ h1 h2 h3 => by
    rw [hB]; exact law_src hδ hj hje H hZ (tsrc_test h1 hψ) (hM φ h2 h3)
  have b4 : ∀ σ : ℕ → ℝ, (∀ k, |σ k| ≤ 4) → Smo (sgnd σ χ n δ₀ n) ∧ (∀ t, |sgnd σ χ n δ₀ n t| ≤ 4) ∧ (∀ t, sgnd σ χ n δ₀ n t ≠ 0 → |t| ≤ δ₀) := fun σ hσ =>
    ⟨sgnd_smo σ hχ.smo hn0 δ₀ n, sgnd_b4 hδ hχ hn0 σ hσ⟩
  have hχ4 : ∀ t, |χ t| ≤ 4 := fun t => by rw [abs_of_nonneg (hχ.range t).1]; linarith [(hχ.range t).2]
  have hχs : ∀ t, χ t ≠ 0 → |t| ≤ δ₀ := fun t h => by
    have := hχ.supp (subset_tsupport _ h); rw [abs_of_pos this.1]; exact this.2.le
  -- a small second moment
  have tiny : ∀ {k : ℕ} {ν : Measure (Vec k)} {f : Fin k → Source}, IsProbabilityMeasure ν → (∀ t : Vec k, charFun ν t = Z (∑ i, t i • f i)) → ∀ τ : Fin k → ℝ,
      V8 ν B (L τ) → ∀ A : ℝ, A ≤ a₀ → ‖Z (s • ∑ i, τ i • f i) - 1‖ ≤ A * s → ∫ x, L τ x ^ 2 ∂ν ≤ r ^ 2 := by
    intro k ν f hp hc τ hV A hA h
    have i4 : Integrable (fun x => L τ x ^ 4) ν := by
      have h2 := (q2 hV hV).1
      refine h2.congr (ae_of_all _ fun x => ?_)
      show (L τ x * L τ x) ^ 2 = L τ x ^ 4
      ring
    have m4 : ∫ x, L τ x ^ 4 ∂ν ≤ 1 + B := by
      refine le_trans (le_of_eq ?_) (q2 hV hV).2
      congr 1; funext x; ring
    rw [← L_char hc] at h
    exact (second_small hV.me i4 hs0 h m4).trans (small A hA)
  -- STEP A: the plateau against the sum of the thin plateaus
  obtain ⟨sU, bU, uU⟩ := b4 (fun _ => 1) fun _ => by norm_num
  obtain ⟨νU, u1, u2, u3, u4, u5⟩ := hsrc _ sU bU uU
  have kU : 3 / 4 * cK ≤ ∫ x, x ^ 4 ∂νU - 3 * (∫ x, x ^ 2 ∂νU) ^ 2 := by
    obtain ⟨νJ, v1, v2, v3, v4, v5⟩ := hsrc _ hχ.smo hχ4 hχs
    -- the fourth cumulant of the plateau
    have kJ : cK ≤ ∫ x, x ^ 4 ∂νJ - 3 * (∫ x, x ^ 2 ∂νJ) ^ 2 := by
      obtain ⟨N₁, hN₁⟩ := hKA χ hχ
      have hg := tsrc_test hχ.smo hψ
      obtain ⟨μ, -, hμc, hμ⟩ := NGG1.cont_step Zlev Z (max 1 N₁) hZ _ hg cK CK fun N hN => by
        obtain ⟨n₁, h⟩ := hN₁ N ((le_max_right _ _).trans hN)
        exact NGG1.level_step δ₀ ℓ j N δm (Zlev N) (H N ((le_max_left _ _).trans hN)) _ hg cK CK n₁ h
      obtain ⟨C', h5⟩ := law_tay v3
      simp_rw [v2] at h5
      have e := tay_unique hμ h5
      refine hμc.trans (le_of_eq ?_)
      have e1 : μ 1 = 0 := by rw [e]; simpa using v5
      have e2 : μ 2 = ∫ x, x ^ 2 ∂νJ := by rw [e]; rfl
      have e4 : μ 4 = ∫ x, x ^ 4 ∂νJ := by rw [e]; rfl
      unfold cum4; rw [e1, e2, e4]; ring
    -- the pair
    obtain ⟨ν, g1, g2⟩ := limit_law hδ hj hje H hZ (![tsrc χ ψ, tsrc (sgnd (fun _ => 1) χ n δ₀ n) ψ] : Fin 2 → Source)
      (by intro i; fin_cases i; exacts [tsrc_test hχ.smo hψ, tsrc_test sU hψ]) (M := M) (by
        intro i N n' _; fin_cases i; exacts [hM _ hχ4 hχs N n', hM _ bU uU N n'])
    have c0 : ∀ s : ℝ, charFun νJ s = Z (s • ∑ i, (![1, 0] : Fin 2 → ℝ) i • (![tsrc χ ψ, tsrc (sgnd (fun _ => 1) χ n δ₀ n) ψ] : Fin 2 → Source) i) := fun s => by
      rw [v2, Fin.sum_univ_two]; congr 2; simp
    have c1 : ∀ s : ℝ, charFun νU s = Z (s • ∑ i, (![0, 1] : Fin 2 → ℝ) i • (![tsrc χ ψ, tsrc (sgnd (fun _ => 1) χ n δ₀ n) ψ] : Fin 2 → Source) i) := fun s => by
      rw [u2, Fin.sum_univ_two]; congr 2; simp
    obtain ⟨w0, z0⟩ := L_V8 g1.pr g2 _ v1 c0 v3 v4
    obtain ⟨w1, z1⟩ := L_V8 g1.pr g2 _ u1 c1 u3 u4
    -- the difference
    have dS : Smo fun t => sgnd (fun _ => 1) χ n δ₀ n t - χ t := smo_sub sU hχ.smo
    obtain ⟨νd, x1, x2, x3, x4, x5⟩ := hsrc _ dS (fun t => by
      have h1 := plus_range hδ hχ (n := n) t
      have h2 := hχ.range t
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) (fun t ht => by
        by_contra h
        have h1 : χ t = 0 := by by_contra h2; exact h (hχs t h2)
        have h2 : sgnd (fun _ => 1) χ n δ₀ n t = 0 := by by_contra h2; exact h (uU t h2)
        exact ht (by rw [h1, h2, sub_zero]))
    have eS : ∑ i, (![-1, 1] : Fin 2 → ℝ) i • (![tsrc χ ψ, tsrc (sgnd (fun _ => 1) χ n δ₀ n) ψ] : Fin 2 → Source) i = tsrc (fun t => sgnd (fun _ => 1) χ n δ₀ n t - χ t) ψ := by
      rw [Fin.sum_univ_two]
      show (-1 : ℝ) • tsrc χ ψ + (1 : ℝ) • tsrc (sgnd (fun _ => 1) χ n δ₀ n) ψ = _
      funext x i k; simp only [tsrc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    obtain ⟨w2, -⟩ := L_V8 g1.pr g2 (![-1, 1] : Fin 2 → ℝ) x1 (fun s => by rw [eS]; exact x2 s) x3 x4
    have hsm := tiny g1.pr g2 _ w2 (C₁ * b₀) hb1 (by
      rw [eS]
      refine nC _ dS b₀ hb0 ?_ s hs0
      refine lt_of_le_of_lt (plus_close hδ hχ' hn0) ?_
      have h2 : min ε₀ (b₀ ^ 2 / 5) ≤ b₀ ^ 2 / 5 := min_le_right _ _
      have h3 : 0 < b₀ ^ 2 := by positivity
      linarith)
    have := g1.pr
    have hcl := W4_close (Y := fun _ => L ![0, 1]) hr0 w0 (fun _ => w1) fun _ => by
      refine le_trans (le_of_eq ?_) hsm
      congr 1; funext x
      simp only [L, Fin.sum_univ_two]
      congr 1
      show (0 * x 0 + 1 * x 1) - (1 * x 0 + 0 * x 1) = -1 * x 0 + 1 * x 1
      ring
    rw [z0, z1] at hcl
    linarith
  -- STEP B: the thin sources
  let T : Fin n → Source := fun k => tsrc (fun t => 4 * thin χ n δ₀ k t) ψ
  have sT : ∀ k : Fin n, Smo fun t => 4 * thin χ n δ₀ k t := fun k => smo_cmul 4 (thin_smo hχ.smo hn0 δ₀ k)
  have hT : ∀ k, IsTest (T k) := fun k => tsrc_test (sT k) hψ
  obtain ⟨ν, g1, g2⟩ := limit_law hδ hj hje H hZ T hT (M := M) (by
    intro k N n' _
    refine hM _ (fun t => ?_) (fun t ht => ?_) N n'
    · have h1 := hχ.range ((n : ℝ) * t - (k : ℕ) * δ₀)
      show |4 * χ ((n : ℝ) * t - (k : ℕ) * δ₀)| ≤ 4
      rw [abs_of_nonneg (by linarith [h1.1])]; linarith [h1.2]
    · have h1 := hχ.supp (subset_tsupport _ (right_ne_zero_of_mul ht))
      have h2 : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have h3 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      have h4 : 0 < (n : ℝ) * t := by nlinarith [h1.1, mul_nonneg h3 hδ.le]
      have h5 : 0 < t := (mul_pos_iff_of_pos_left hn').1 h4
      rw [abs_of_pos h5]
      have h6 : (n : ℝ) * t ≤ n * δ₀ := by nlinarith [h1.2]
      exact le_of_mul_le_mul_left h6 hn')
  rw [← hB] at g1
  have := g1.pr
  have comb : ∀ τ : ℕ → ℝ, ∑ k : Fin n, (fun k : Fin n => τ k) k • T k = tsrc (sgnd (fun k => 4 * τ k) χ n δ₀ n) ψ := fun τ => tsrc_comb χ ψ n δ₀ τ
  have cV : ∀ τ : ℕ → ℝ, (∀ k, |4 * τ k| ≤ 4) → V8 ν B (L fun k : Fin n => τ k) := fun τ hτ => by
    obtain ⟨sS, bS, uS⟩ := b4 _ hτ
    obtain ⟨ν₁, y1, y2, y3, y4, -⟩ := hsrc _ sS bS uS
    exact (L_V8 g1.pr g2 (fun k : Fin n => τ k) y1 (fun s => by rw [comb]; exact y2 s) y3 y4).1
  -- the sum of all slabs
  have e1 : (fun k : ℕ => 4 * (fun _ : ℕ => (1 / 4 : ℝ)) k) = fun _ => 1 := by funext k; norm_num
  have cU : ∑ k : Fin n, (1 / 4 : ℝ) • T k = tsrc (sgnd (fun _ => 1) χ n δ₀ n) ψ := by
    have h := comb fun _ => 1 / 4
    rw [e1] at h; exact h
  obtain ⟨wU, zU⟩ := L_V8 g1.pr g2 (fun _ : Fin n => (1 / 4 : ℝ)) u1 (fun s => by rw [cU]; exact u2 s) u3 u4
  -- the four families
  let ind : ℕ → ℕ → ℝ := fun i k => if k % 4 = i then 1 else 0
  have hind : ∀ i k, 4 * ind i k = wt4 i k := fun i k => by
    show 4 * (if k % 4 = i then (1 : ℝ) else 0) = if k % 4 = i then 4 else 0
    split_ifs <;> norm_num
  have hwt : ∀ i k, 0 ≤ wt4 i k ∧ wt4 i k ≤ 4 := fun i k => by unfold wt4; split_ifs <;> norm_num
  have wV : ∀ i : Fin 4, V8 ν B (L fun k : Fin n => ind i k) := fun i => cV _ fun k => by
    rw [hind, abs_of_nonneg (hwt _ _).1]; exact (hwt _ _).2
  have hdiff : ∀ i : Fin 4, ∫ x, (L (fun k : Fin n => ind i k) x - L (fun _ : Fin n => (1 / 4 : ℝ)) x) ^ 2 ∂ν ≤ r ^ 2 := fun i => by
    have e2 : (fun k : ℕ => 4 * (ind i k - 1 / 4)) = fun k => wt4 i k - 1 := by funext k; rw [mul_sub, hind]; norm_num
    have w3 := cV (fun k => ind i k - 1 / 4) fun k => by
      have h1 := congrFun e2 k
      change 4 * (ind i k - 1 / 4) = wt4 i k - 1 at h1
      rw [h1, abs_le]
      constructor <;> linarith [(hwt i k).1, (hwt i k).2]
    have cD : ∑ k : Fin n, (ind i k - 1 / 4) • T k = tsrc (sgnd (fun k => wt4 i k - 1) χ n δ₀ n) ψ := by
      have h := comb fun k => ind i k - 1 / 4
      rw [e2] at h; exact h
    have hsm := tiny g1.pr g2 _ w3 (C₂ * (6 * δ₀ / n)) hD2 (by
      rw [cD]
      have h1 := nD (smallG (fun k => wt4 i k - 1) χ (4 * m) δ₀) (smallG_smo hδ hχ i.isLt hm0) (fun t ht => by
        by_contra h; exact ht (smallG_out hδ hχ i.isLt hm0 h)) (6 * δ₀ / ((4 * m : ℕ) : ℝ)) (by positivity) (smallG_le hδ hχ i.isLt hm0) s hs0
      rw [smallG_deriv _ hχ.smo (by omega), ← hn] at h1
      exact h1)
    refine le_trans (le_of_eq ?_) hsm
    congr 1; funext x
    congr 1
    unfold L
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hW := W4_close (Y := fun i : Fin 4 => L fun k : Fin n => ind i k) hr0 wU wV hdiff
  rw [zU] at hW
  have hpos : 0 < W4 ν (L fun k : Fin n => ind (0 : Fin 4) k) (L fun k : Fin n => ind (1 : Fin 4) k) (L fun k : Fin n => ind (2 : Fin 4) k) (L fun k : Fin n => ind (3 : Fin 4) k) := by
    linarith
  -- STEP C: four slabs
  have eL : ∀ i : Fin 4, (L fun k : Fin n => ind i k) = fun x : Vec n => ∑ k ∈ univ.filter (fun k : Fin n => (k : ℕ) % 4 = i), x k := fun i => by
    funext x
    unfold L
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    show (if (k : ℕ) % 4 = i then (1 : ℝ) else 0) * x k = _
    split_ifs <;> simp
  have hx : ∀ k : Fin n, V8 ν B fun x : Vec n => x k := fun k => ⟨by fun_prop, g1.i8 k, g1.m8 k⟩
  rw [eL, eL, eL, eL] at hpos
  obtain ⟨κ, hκ, hfin⟩ := pick4 (fun i : Fin 4 => univ.filter fun k : Fin n => (k : ℕ) % 4 = i) (fun k (x : Vec n) => x k) hx (fun i => by rw [← eL]; exact wV i) hpos
  refine sep_of_four hT (fun k l hkl x hx y hy => thin_time hδ hχ hn0 ψ hkl hx hy) g1 g2 κ (fun a b hab => ?_) hfin
  have h1 := (mem_filter.1 (hκ a)).2
  have h2 := (mem_filter.1 (hκ b)).2
  rw [hab, h2] at h1
  exact Fin.ext h1.symm

/-- **the goal with a truncated four-point function that is positive at different points.** -/
def GoalSep [LamR] : Prop := GoalWith fun _ => SepKur

/-- **from the same three hypotheses.** -/
theorem goalSep_of_kapV [LamR] (hKap : KapX0V) (hS : LitScalar) (hG : LitGauge) : GoalSep := goalWith_of_kapV limQ_sep hKap hS hG

end

end R6

end

/-! # what `SepKur` excludes -/

section

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open PaperLean
open scoped BigOperators

namespace R6

noncomputable section

/-! ## what `SepKur` excludes -/

/-- the moments of a sum of two independent variables. -/
def conv (μ ν : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![μ 0 * ν 0, μ 0 * ν 1 + μ 1 * ν 0, μ 0 * ν 2 + 2 * μ 1 * ν 1 + μ 2 * ν 0, μ 0 * ν 3 + 3 * μ 1 * ν 2 + 3 * μ 2 * ν 1 + μ 3 * ν 0,
    μ 0 * ν 4 + 4 * μ 1 * ν 3 + 6 * μ 2 * ν 2 + 4 * μ 3 * ν 1 + μ 4 * ν 0]

theorem cum4_conv (μ ν : Fin 5 → ℝ) (h1 : μ 0 = 1) (h2 : ν 0 = 1) : cum4 (conv μ ν) = cum4 μ + cum4 ν := by
  simp only [cum4, conv]
  simp only [Matrix.cons_val, Fin.isValue]
  rw [h1, h2]; ring

/-- the terms of order 5 to 8 of the product of two Taylor polynomials. -/
def rem8 (μ ν : Fin 5 → ℝ) (s : ℝ) : ℂ :=
  Complex.I ^ 5 * ((μ 1 * ν 4 / 24 + μ 2 * ν 3 / 12 + μ 3 * ν 2 / 12 + μ 4 * ν 1 / 24 : ℝ) : ℂ) + (s : ℂ) * (Complex.I ^ 6 * ((μ 2 * ν 4 / 48 + μ 3 * ν 3 / 36 + μ 4 * ν 2 / 48 : ℝ) : ℂ))
    + (s : ℂ) ^ 2 * (Complex.I ^ 7 * ((μ 3 * ν 4 / 144 + μ 4 * ν 3 / 144 : ℝ) : ℂ)) + (s : ℂ) ^ 3 * (Complex.I ^ 8 * ((μ 4 * ν 4 / 576 : ℝ) : ℂ))

theorem tay4_mul (μ ν : Fin 5 → ℝ) (s : ℝ) : tay4 μ s * tay4 ν s - tay4 (conv μ ν) s = (s : ℂ) ^ 5 * rem8 μ ν s := by
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [tay4, Fin.sum_univ_five, conv]
  simp only [Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, Nat.factorial]
  unfold rem8
  generalize Complex.I = w
  push_cast
  ring

theorem cont_tay (μ : Fin 5 → ℝ) : Continuous (tay4 μ) := by unfold tay4; fun_prop

/-- the Taylor form of a product. -/
theorem tay_mul {G K : ℝ → ℂ} {μ ν : Fin 5 → ℝ} {s₀ C D : ℝ} (h1 : s₀ ≤ 1) (hC : 0 ≤ C) (hG : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖G s - tay4 μ s‖ ≤ C * s ^ 5)
    (hK : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖K s - tay4 ν s‖ ≤ D * s ^ 5) : ∃ E : ℝ, 0 ≤ E ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖G s * K s - tay4 (conv μ ν) s‖ ≤ E * s ^ 5 := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (cont_tay μ).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (cont_tay ν).continuousOn
  have hcr : Continuous (rem8 μ ν) := by unfold rem8; fun_prop
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcr.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (by simp))
  refine ⟨C * (B + |D|) + A * |D| + R, by positivity, fun s hs hss => ?_⟩
  have hI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.le, hss.trans h1⟩
  have s5 : 0 ≤ s ^ 5 := by positivity
  have s51 : s ^ 5 ≤ 1 := pow_le_one₀ hs.le (hss.trans h1)
  have a1 := hG s hs hss
  have a2 : ‖K s - tay4 ν s‖ ≤ |D| * s ^ 5 := (hK s hs hss).trans (mul_le_mul_of_nonneg_right (le_abs_self D) s5)
  have a3 : ‖K s‖ ≤ B + |D| := by
    calc ‖K s‖ = ‖tay4 ν s + (K s - tay4 ν s)‖ := by congr 1; ring
      _ ≤ ‖tay4 ν s‖ + ‖K s - tay4 ν s‖ := norm_add_le _ _
      _ ≤ B + |D| := add_le_add (hB s hI) (a2.trans (mul_le_of_le_one_right (abs_nonneg D) s51))
  have e : G s * K s - tay4 (conv μ ν) s = (G s - tay4 μ s) * K s + tay4 μ s * (K s - tay4 ν s) + (s : ℂ) ^ 5 * rem8 μ ν s := by
    rw [← tay4_mul]; ring
  rw [e]
  have b1 : ‖(G s - tay4 μ s) * K s‖ ≤ C * s ^ 5 * (B + |D|) := by
    rw [norm_mul]; exact mul_le_mul a1 a3 (norm_nonneg _) (by positivity)
  have b2 : ‖tay4 μ s * (K s - tay4 ν s)‖ ≤ A * (|D| * s ^ 5) := by
    rw [norm_mul]; exact mul_le_mul (hA s hI) a2 (norm_nonneg _) hA0
  have b3 : ‖(s : ℂ) ^ 5 * rem8 μ ν s‖ ≤ s ^ 5 * R := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hR s hI) s5
  refine (norm_add₃_le).trans ?_
  calc _ ≤ C * s ^ 5 * (B + |D|) + A * (|D| * s ^ 5) + s ^ 5 * R := add_le_add (add_le_add b1 b2) b3
    _ = _ := by ring

theorem tay_unique_small {F : ℝ → ℂ} {μ ν : Fin 5 → ℝ} {s₀ C C' : ℝ} (h0 : 0 < s₀) (h1 : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖F s - tay4 μ s‖ ≤ C * s ^ 5)
    (h2 : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖F s - tay4 ν s‖ ≤ C' * s ^ 5) : μ = ν := by
  refine NGG1.eq_of_coefD μ ν (NGG1.coeff_zero s₀ h0 5 _ (C + C') fun s hs hss => ?_)
  rw [NGG1.sum_coefD]
  calc ‖tay4 μ s - tay4 ν s‖ = ‖(F s - tay4 ν s) - (F s - tay4 μ s)‖ := by congr 1; ring
    _ ≤ ‖F s - tay4 ν s‖ + ‖F s - tay4 μ s‖ := norm_sub_le _ _
    _ ≤ (C + C') * s ^ 5 := by linarith [h1 s hs hss, h2 s hs hss]

section Var

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `⟨Y⁴⟩ - 3 ⟨Y²⟩²`. -/
def k4 (P : Measure Ω) (Y : Ω → ℝ) : ℝ := ∫ ω, Y ω ^ 4 ∂P - 3 * (∫ ω, Y ω ^ 2 ∂P) ^ 2

/-- the moments of a variable. -/
def mo (P : Measure Ω) (Y : Ω → ℝ) : Fin 5 → ℝ := fun k => ∫ ω, Y ω ^ (k : ℕ) ∂P

theorem cum4_mo {Y : Ω → ℝ} (h1 : ∫ ω, Y ω ∂P = 0) : mo P Y 0 = 1 ∧ cum4 (mo P Y) = k4 P Y := by
  have e0 : mo P Y 0 = 1 := by simp [mo]
  have e1 : mo P Y 1 = 0 := by simpa [mo] using h1
  have e2 : mo P Y 2 = ∫ ω, Y ω ^ 2 ∂P := rfl
  have e4 : mo P Y 4 = ∫ ω, Y ω ^ 4 ∂P := rfl
  refine ⟨e0, ?_⟩
  unfold cum4 k4; rw [e1, e2, e4]; ring

/-- the characteristic function of a variable. -/
def ch (P : Measure Ω) (Y : Ω → ℝ) (s : ℝ) : ℂ := ∫ ω, Complex.exp (Complex.I * ((s * Y ω : ℝ) : ℂ)) ∂P

theorem ch_tay {B : ℝ} {Y : Ω → ℝ} (h : V8 P B Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ‖ch P Y s - tay4 (mo P Y) s‖ ≤ C * s ^ 5 := by
  have i6 : Integrable (fun ω => Y ω ^ 6) P := by
    refine ((integrable_const (1 : ℝ)).add h.i8).mono' (h.me.pow_const 6).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    show ‖Y ω ^ 6‖ ≤ 1 + Y ω ^ 8
    rw [Real.norm_eq_abs, abs_pow]; exact pow8 _ (by norm_num)
  have h0 : 0 ≤ ∫ ω, Y ω ^ 6 ∂P := integral_nonneg fun ω => by positivity
  refine ⟨4 * (1 + ∫ ω, Y ω ^ 6 ∂P), by positivity, fun s hs => ?_⟩
  have := NgS.char_tay h.me i6 le_rfl s
  rwa [abs_of_pos hs] at this

/-- a variable with the characteristic function of a normal law has `k4 = 0`. -/
theorem k4_gauss {B : ℝ} {Y : Ω → ℝ} (h : V8 P B Y) (h1 : ∫ ω, Y ω ∂P = 0) {m b : ℝ} (hg : ∀ s : ℝ, ch P Y s = Complex.exp (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ))) : k4 P Y = 0 := by
  obtain ⟨C, -, hC⟩ := ch_tay h
  obtain ⟨s₀, K, h0, hK⟩ := NGG1.gauss_taylor m b
  have e := tay_unique_small h0 (fun s hs _ => hC s hs) (fun s hs hss => by rw [hg]; exact hK s hs hss)
  rw [← (cum4_mo h1).2, e, NGG1.gam, cum4_gauss]

/-- two variables coupled by a covariance only: the fourth cumulant is additive. -/
theorem k4_add {B : ℝ} {A D : Ω → ℝ} (hA : V8 P B A) (hD : V8 P B D) {B' : ℝ} (hS : V8 P B' fun ω => A ω + D ω) (mA : ∫ ω, A ω ∂P = 0) (mD : ∫ ω, D ω ∂P = 0) (mS : ∫ ω, (A ω + D ω) ∂P = 0) {c : ℝ}
    (hc : ∀ s : ℝ, ch P (fun ω => A ω + D ω) s = ch P A s * ch P D s * Complex.exp (((-(s ^ 2 * c) : ℝ)) : ℂ)) : k4 P (fun ω => A ω + D ω) = k4 P A + k4 P D := by
  obtain ⟨C1, p1, h1⟩ := ch_tay hA
  obtain ⟨C2, p2, h2⟩ := ch_tay hD
  obtain ⟨C3, p3, h3⟩ := ch_tay hS
  obtain ⟨s₀, K, q0, hK⟩ := NGG1.gauss_taylor 0 (2 * c)
  have hm : 0 < min s₀ 1 := lt_min q0 one_pos
  obtain ⟨E, pE, hE⟩ := tay_mul (min_le_right s₀ 1) p1 (fun s hs _ => h1 s hs) (fun s hs _ => h2 s hs)
  obtain ⟨E', pE', hE'⟩ := tay_mul (min_le_right s₀ 1) pE hE (fun s hs hss => hK s hs (hss.trans (min_le_left _ _)))
  have e := tay_unique_small hm (fun s hs _ => h3 s hs) (fun s hs hss => by
    have := hE' s hs hss
    have e2 : Complex.exp (((0 * s : ℝ) : ℂ) * Complex.I - ((2 * c * s ^ 2 / 2 : ℝ) : ℂ)) = Complex.exp (((-(s ^ 2 * c) : ℝ)) : ℂ) := by congr 1; push_cast; ring
    rw [e2, ← hc] at this
    exact this)
  have a1 := cum4_mo mA
  have a2 := cum4_mo mD
  have a3 := cum4_mo mS
  rw [← a3.2, e, cum4_conv _ _ (by simp [conv, a1.1, a2.1]) (by simp [NGG1.gam]), cum4_conv _ _ a1.1 a2.1, a1.2, a2.2, NGG1.gam, cum4_gauss, add_zero]

end Var

section Pol

variable {P : Measure (Fin 4 → ℝ)} [IsProbabilityMeasure P]

/-- `c 0 x 0 + … + c 3 x 3`. -/
def l4 (c : Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ := ∑ i, c i * x i

theorem l4_V8 {B : ℝ} (h : ∀ i, V8 P B fun x : Fin 4 → ℝ => x i) (c : Fin 4 → ℝ) : ∃ B', V8 P B' (l4 c) := by
  have hm : Measurable (l4 c) := by unfold l4; fun_prop
  have h0 : ∀ x : Fin 4 → ℝ, l4 c x ^ 8 ≤ ∑ i, 1 / 4 * (4 * c i) ^ 8 * x i ^ 8 := fun x => by
    have h1 := Real.pow_arith_mean_le_arith_mean_pow_of_even univ (fun _ : Fin 4 => (1 / 4 : ℝ)) (fun i => 4 * c i * x i) (fun _ _ => by norm_num) (by simp) (show Even 8 by decide)
    have e : ∑ i, (1 / 4 : ℝ) * (4 * c i * x i) = l4 c x := by unfold l4; exact sum_congr rfl fun i _ => by ring
    rw [e] at h1
    refine h1.trans (le_of_eq (sum_congr rfl fun i _ => by ring))
  have hi : Integrable (fun x : Fin 4 → ℝ => ∑ i, 1 / 4 * (4 * c i) ^ 8 * x i ^ 8) P := integrable_finsetSum _ fun i _ => (h i).i8.const_mul _
  refine ⟨∫ x, l4 c x ^ 8 ∂P, hm, hi.mono' (hm.pow_const 8).aestronglyMeasurable (ae_of_all _ fun x => ?_), le_rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h0 x

theorem l4_mean {B : ℝ} (h : ∀ i, V8 P B fun x : Fin 4 → ℝ => x i) (h1 : ∀ i, ∫ x : Fin 4 → ℝ, x i ∂P = 0) (c : Fin 4 → ℝ) : ∫ x, l4 c x ∂P = 0 := by
  unfold l4
  rw [integral_finsetSum _ fun i _ => (int_sq (h i).me (q1 (h i)).1).const_mul _]
  exact sum_eq_zero fun i _ => by rw [integral_const_mul, h1 i, mul_zero]

/-- the eight choices of signs. -/
def eps8 : Fin 8 → Fin 4 → ℝ := ![![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1]]
def sg8 : Fin 8 → ℝ := ![1, -1, -1, 1, -1, 1, 1, -1]

/-- **polarisation**: the truncated four-point function is a combination of fourth cumulants of single variables. -/
theorem polar {B : ℝ} (h : ∀ i, V8 P B fun x : Fin 4 → ℝ => x i) :
    ∑ a, sg8 a * k4 P (l4 (eps8 a)) = 192 * W4 P (fun x => x 0) (fun x => x 1) (fun x => x 2) (fun x => x 3) := by
  have i4 : ∀ c, Integrable (fun x => l4 c x ^ 4) P := fun c => by
    obtain ⟨B', hB⟩ := l4_V8 h c
    refine (q2 hB hB).1.congr (ae_of_all _ fun x => ?_)
    show (l4 c x * l4 c x) ^ 2 = l4 c x ^ 4
    ring
  have e4 : ∑ a, sg8 a * ∫ x, l4 (eps8 a) x ^ 4 ∂P = 192 * ∫ x : Fin 4 → ℝ, x 0 * x 1 * x 2 * x 3 ∂P := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun a _ => (i4 _).const_mul _]
    congr 1; funext x
    simp only [Fin.sum_univ_eight, l4, Fin.sum_univ_four, eps8, sg8, Matrix.cons_val, Fin.isValue]
    ring
  have e2 : ∀ c : Fin 4 → ℝ, ∫ x, l4 c x ^ 2 ∂P = ∑ i, ∑ k, c i * c k * ∫ x : Fin 4 → ℝ, x i * x k ∂P := fun c => by
    have e : (fun x : Fin 4 → ℝ => l4 c x ^ 2) = fun x => ∑ i, ∑ k, c i * c k * (x i * x k) := by
      funext x
      unfold l4
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (j2 (h i) (h k)).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => (j2 (h i) (h k)).const_mul _]
    exact sum_congr rfl fun k _ => integral_const_mul _ _
  unfold k4 W4
  simp only [mul_sub, sum_sub_distrib, e4, e2]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, eps8, sg8, Matrix.cons_val, Fin.isValue]
  rw [i2c P (fun x => x 1) (fun x => x 0), i2c P (fun x => x 2) (fun x => x 0), i2c P (fun x => x 3) (fun x => x 0), i2c P (fun x => x 2) (fun x => x 1), i2c P (fun x => x 3) (fun x => x 1), i2c P (fun x => x 3) (fun x => x 2)]
  ring

end Pol

/-- the characteristic functions in the joint law. -/
theorem ch_l4 {Z : Source → ℂ} {f : Fin 4 → Source} {P : Measure (Fin 4 → ℝ)} (hc : ∀ s : Fin 4 → ℝ, Z (∑ i, s i • f i) = ∫ x, Complex.exp (Complex.I * ((∑ i, s i * x i : ℝ) : ℂ)) ∂P)
    (c : Fin 4 → ℝ) (s : ℝ) : ch P (l4 c) s = Z (s • ∑ i, c i • f i) := by
  have e : s • ∑ i, c i • f i = ∑ i, (s * c i) • f i := by rw [smul_sum]; exact sum_congr rfl fun i _ => by rw [smul_smul]
  rw [e, hc fun i => s * c i]
  unfold ch
  congr 1; funext x
  congr 3
  unfold l4; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem sum_test' (f : Fin 4 → Source) (hf : ∀ i, IsTest (f i)) (c : Fin 4 → ℝ) : IsTest (∑ i, c i • f i) := sum_test f hf c

/-- **`SepKur` contains `NonGauss`.** -/
theorem nonGauss_of_sep {Z : Source → ℂ} (h : SepKur Z) : NonGauss Z := by
  obtain ⟨f, P, hf, -, hP, hc, h8, h1, hpos⟩ := h
  by_contra hn
  have hG : ∀ g, IsTest g → ∃ m b : ℝ, ∀ s : ℝ, Z (s • g) = Complex.exp (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)) := fun g hg => by
    by_contra h2; exact hn ⟨g, hg, h2⟩
  have hV : ∀ i, V8 P (∑ i, ∫ x : Fin 4 → ℝ, x i ^ 8 ∂P) fun x : Fin 4 → ℝ => x i := fun i =>
    ⟨by fun_prop, h8 i, single_le_sum (f := fun i => ∫ x : Fin 4 → ℝ, x i ^ 8 ∂P) (fun i _ => integral_nonneg fun x => by positivity) (mem_univ i)⟩
  have h0 : ∀ a, k4 P (l4 (eps8 a)) = 0 := fun a => by
    obtain ⟨B', hB⟩ := l4_V8 hV (eps8 a)
    obtain ⟨m, b, e⟩ := hG _ (sum_test' f hf (eps8 a))
    exact k4_gauss hB (l4_mean hV h1 _) fun s => by rw [ch_l4 hc]; exact e s
  have hp := polar hV
  rw [sum_eq_zero fun a _ => by rw [h0 a, mul_zero]] at hp
  have : W4 P (fun x => x 0) (fun x => x 1) (fun x => x 2) (fun x => x 3) = 0 := by linarith
  unfold W4 at this
  linarith

/-- the support of a combination. -/
theorem supp_comb (f : Fin 4 → Source) (c : Fin 4 → ℝ) {y : R3} (hy : y ∈ tsupport (∑ i, c i • f i)) : ∃ i, c i ≠ 0 ∧ y ∈ tsupport (f i) := by
  classical
  have h : tsupport (∑ i, c i • f i) ⊆ ⋃ i ∈ univ.filter (fun i => c i ≠ 0), tsupport (f i) := by
    refine closure_minimal ?_ (isClosed_biUnion_finset fun i _ => isClosed_tsupport (f i))
    intro x hx
    have hx' : ∑ i, c i • f i x ≠ 0 := by
      intro h0; apply hx; rw [Finset.sum_apply]; exact h0
    obtain ⟨i, -, hne⟩ := exists_ne_zero_of_sum_ne_zero hx'
    simp only [Set.mem_iUnion]
    exact ⟨i, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_smul hne⟩, subset_tsupport _ (right_ne_zero_of_smul hne)⟩
  obtain ⟨i, hi, h2⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h hy
  exact ⟨i, (mem_filter.1 hi).2, h2⟩

/-- **`SepKur` excludes every functional that is free at different points**: if fields smeared with sources in disjoint time slabs are coupled by a covariance only, `SepKur` fails.
This holds for every Gaussian field, and for a Gaussian field with an ultralocal noise (`Zcon`). -/
theorem not_sep_of_free {Z : Source → ℂ} (hz : ∀ f g, IsTest f → IsTest g → (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, x 2 < y 2) →
      ∃ c : ℝ, ∀ a b : ℝ, Z (a • f + b • g) = Z (a • f) * Z (b • g) * Complex.exp (((-(a * b * c) : ℝ)) : ℂ)) : ¬ SepKur Z := by
  rintro ⟨f, P, hf, ht, hP, hc, h8, h1, hpos⟩
  have hV : ∀ i, V8 P (∑ i, ∫ x : Fin 4 → ℝ, x i ^ 8 ∂P) fun x : Fin 4 → ℝ => x i := fun i =>
    ⟨by fun_prop, h8 i, single_le_sum (f := fun i => ∫ x : Fin 4 → ℝ, x i ^ 8 ∂P) (fun i _ => integral_nonneg fun x => by positivity) (mem_univ i)⟩
  -- the first field against a combination of the others
  have add : ∀ c1 c2 c3 : ℝ, k4 P (l4 ![1, c1, c2, c3]) = k4 P (l4 ![1, 0, 0, 0]) + k4 P (l4 ![0, c1, c2, c3]) := by
    intro c1 c2 c3
    obtain ⟨B1, v1⟩ := l4_V8 hV ![1, 0, 0, 0]
    obtain ⟨B2, v2⟩ := l4_V8 hV ![0, c1, c2, c3]
    obtain ⟨B3, v3⟩ := l4_V8 hV ![1, c1, c2, c3]
    have e : l4 ![1, c1, c2, c3] = fun x => l4 ![1, 0, 0, 0] x + l4 ![0, c1, c2, c3] x := by
      funext x; simp only [l4, Fin.sum_univ_four, Matrix.cons_val, Fin.isValue]; ring
    have m1 := l4_mean hV h1 ![1, 0, 0, 0]
    have m2 := l4_mean hV h1 ![0, c1, c2, c3]
    have m3 := l4_mean hV h1 ![1, c1, c2, c3]
    obtain ⟨c, hc'⟩ := hz (∑ i, (![1, 0, 0, 0] : Fin 4 → ℝ) i • f i) (∑ i, (![0, c1, c2, c3] : Fin 4 → ℝ) i • f i) (sum_test' f hf _) (sum_test' f hf _) (by
      intro x hx y hy
      obtain ⟨i, hi, hx'⟩ := supp_comb f _ hx
      obtain ⟨k, hk, hy'⟩ := supp_comb f _ hy
      have hi0 : i = 0 := by
        by_contra h; fin_cases i <;> simp at h hi
      have hk0 : k ≠ 0 := by
        rintro rfl; simp at hk
      subst hi0
      exact ht 0 k (Fin.pos_iff_ne_zero.2 hk0) x hx' y hy')
    have w1 : V8 P (max B1 B2) (l4 ![1, 0, 0, 0]) := ⟨v1.me, v1.i8, v1.m8.trans (le_max_left _ _)⟩
    have w2 : V8 P (max B1 B2) (l4 ![0, c1, c2, c3]) := ⟨v2.me, v2.i8, v2.m8.trans (le_max_right _ _)⟩
    rw [e] at v3 m3 ⊢
    refine k4_add w1 w2 v3 m1 m2 m3 (c := c) fun s => ?_
    rw [← e, ch_l4 hc, ch_l4 hc, ch_l4 hc]
    have h2 := hc' s s
    rw [← smul_add] at h2
    have e3 : ∑ i, (![1, 0, 0, 0] : Fin 4 → ℝ) i • f i + ∑ i, (![0, c1, c2, c3] : Fin 4 → ℝ) i • f i = ∑ i, (![1, c1, c2, c3] : Fin 4 → ℝ) i • f i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_smul]; congr 1; fin_cases i <;> simp
    rw [e3] at h2
    rw [h2]; congr 2; push_cast; ring
  -- the fourth cumulant is even
  have even : ∀ c1 c2 c3 : ℝ, k4 P (l4 ![0, -c1, -c2, -c3]) = k4 P (l4 ![0, c1, c2, c3]) := by
    intro c1 c2 c3
    have e : l4 ![0, -c1, -c2, -c3] = fun x => -l4 ![0, c1, c2, c3] x := by
      funext x; simp only [l4, Fin.sum_univ_four, Matrix.cons_val, Fin.isValue]; ring
    unfold k4; rw [e]
    congr 1
    · congr 1; funext x; ring
    · congr 3; funext x; ring
  have hp := polar hV
  have h0 : ∑ a, sg8 a * k4 P (l4 (eps8 a)) = 0 := by
    simp only [Fin.sum_univ_eight, eps8, sg8, Matrix.cons_val, Fin.isValue]
    rw [add 1 1 1, add 1 1 (-1), add 1 (-1) 1, add 1 (-1) (-1), add (-1) 1 1, add (-1) 1 (-1), add (-1) (-1) 1, add (-1) (-1) (-1)]
    have t1 := even 1 1 1
    have t2 := even 1 1 (-1)
    have t3 := even 1 (-1) 1
    have t4 := even 1 (-1) (-1)
    rw [neg_neg] at t2 t3 t4
    rw [t1, t2, t3, t4]; ring
  rw [h0] at hp
  have : W4 P (fun x => x 0) (fun x => x 1) (fun x => x 2) (fun x => x 3) = 0 := by linarith
  unfold W4 at this
  linarith

/-- the example with the contact term fails `SepKur`, although it satisfies every clause of `GoalNG` and `GoalKur` on the limit (`contact_ok`). -/
theorem contact_not_sep (μ : ℝ) : ¬ SepKur (Zcon μ) :=
  not_sep_of_free fun f g hf hg h => contact_free μ hf hg fun x => by
    by_contra h2
    push Not at h2
    exact lt_irrefl _ (h x h2.1 x h2.2)

/-- a Gaussian field fails `SepKur`. -/
theorem gauss_not_sep (μ : ℝ) : ¬ SepKur (R3.Zg μ) := fun h => by
  obtain ⟨g, hg, hn⟩ := nonGauss_of_sep h
  refine hn ⟨0, R3.K0 μ (R3.ln g) (R3.ln g), fun s => ?_⟩
  have k1 : R3.K0 μ (R3.ln (s • g)) (R3.ln (s • g)) = s ^ 2 * R3.K0 μ (R3.ln g) (R3.ln g) := by
    rw [ln_smul]; unfold R3.K0; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show _ = _
    ring
  show ((Real.exp (-(1 / 2) * R3.K0 μ (R3.ln (s • g)) (R3.ln (s • g))) : ℝ) : ℂ) = _
  rw [k1, Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- the goal with both clauses. -/
def GoalInt [LamR] : Prop := GoalWith fun _ Z => Kur Z ∧ SepKur Z

theorem goalInt_of_kapV [LamR] (hKap : KapX0V) (hS : LitScalar) (hG : LitGauge) : GoalInt :=
  goalWith_of_kapV (fun δ₀ hδ ℓ j hj hje δm n₀ k hk hK Zlev H Z hZ => ⟨limQ_kur δ₀ hδ ℓ j hj hje δm n₀ k hk hK Zlev H Z hZ, limQ_sep δ₀ hδ ℓ j hj hje δm n₀ k hk hK Zlev H Z hZ⟩) hKap hS hG

theorem goalNG_of_goalSep [LamR] (h : GoalSep) : GoalNG := goalWith_mono (Q := fun _ => SepKur) (Q' := fun _ => NonGauss) (fun _ _ => nonGauss_of_sep) h

end

end R6

end

/-! # two complements -/

section

open MeasureTheory Higgs3dCurv PaperLean

namespace R6

noncomputable section

/-- **`Kur` in plain words**: for some test source `g` the smeared field `Φ(g)` of the limit has `⟨Φ(g)⁴⟩ > 3 ⟨Φ(g)²⟩²`. -/
theorem kur_iff [LamR] {Z : Source → ℂ} (hZ : Lim Z) : Kur Z ↔ ∃ (g : Source) (ν : Measure ℝ), IsTest g ∧ IsProbabilityMeasure ν ∧ (∀ s : ℝ, charFun ν s = Z (s • g)) ∧
    Integrable (fun x => x ^ 8) ν ∧ ∫ x, x ∂ν = 0 ∧ 3 * (∫ x, x ^ 2 ∂ν) ^ 2 < ∫ x, x ^ 4 ∂ν := by
  constructor
  · rintro ⟨g, μ, C, hg, h, hpos⟩
    obtain ⟨-, h1, h2, -, -, ν, a1, a2, a3, a4⟩ := tay_moments hZ hg h
    refine ⟨g, ν, hg, a1, a2, a3, ?_, ?_⟩
    · have := a4 1; rw [h1] at this; simpa using this.symm
    · rw [h2] at hpos
      have e2 : μ 2 = ∫ x, x ^ 2 ∂ν := a4 2
      have e4 : μ 4 = ∫ x, x ^ 4 ∂ν := a4 4
      rw [e2, e4] at hpos; linarith
  · rintro ⟨g, ν, hg, a1, a2, a3, a4, a5⟩
    obtain ⟨C, hC⟩ := law_tay a3
    simp_rw [a2] at hC
    refine ⟨g, _, C, hg, hC, ?_⟩
    have := (cum4_mo (P := ν) (Y := fun x : ℝ => x) a4).2
    have e : (fun k : Fin 5 => ∫ x, x ^ (k : ℕ) ∂ν) = mo ν fun x : ℝ => x := rfl
    rw [e, this]; unfold k4; linarith

/-- `NonGauss` does not see the unit of length: with R3's `goalNT_any_mass` in mind, it does not help to fix the theory. -/
theorem nonGauss_rd {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) (Z : Source → ℂ) : NonGauss (R3.rd c a Z) ↔ NonGauss Z := by
  have e : ∀ (c a s : ℝ) (f : Source), R3.sc c a (s • f) = s • R3.sc c a f := fun c a s f => by
    funext x i j; simp only [R3.sc, Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨R3.sc c a g, R3.sc_test c ha hg, fun ⟨m, b, h1⟩ => h ⟨m, b, fun s => ?_⟩⟩
    show Z (R3.sc c a (s • g)) = _
    rw [e]; exact h1 s
  · rintro ⟨g, hg, h⟩
    refine ⟨R3.sc c⁻¹ a⁻¹ g, R3.sc_test c⁻¹ (inv_ne_zero ha) hg, fun ⟨m, b, h1⟩ => h ⟨m, b, fun s => ?_⟩⟩
    have h2 := h1 s
    change Z (R3.sc c a (s • R3.sc c⁻¹ a⁻¹ g)) = _ at h2
    rw [e, R3.sc_inv hc ha] at h2; exact h2

end

end R6

end

#print axioms R6.goalKur_of_kapV
#print axioms R6.nonGauss_of_kur
#print axioms R6.goalNG_of_goalKur
#print axioms R6.lim_law
#print axioms R6.law_one
#print axioms R6.nonGauss_iff_law
#print axioms R6.gaussian_iff
#print axioms R6.tay_moments
#print axioms R6.kur_iff
#print axioms R6.not_mixture
#print axioms R6.contact_clauses
#print axioms R6.contact_ok
#print axioms R6.contact_free
#print axioms R6.goalSep_of_kapV
#print axioms R6.nonGauss_of_sep
#print axioms R6.not_sep_of_free
#print axioms R6.contact_not_sep
#print axioms R6.gauss_not_sep
#print axioms R6.goalInt_of_kapV
#print axioms R6.goalNG_of_goalSep
#print axioms R6.nonGauss_rd
