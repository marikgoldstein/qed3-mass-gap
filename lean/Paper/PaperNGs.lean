import PaperNtV
import PaperNtLow

/-!
# The limit is not Gaussian: the statements

* `NonGauss Z` : for some test source `g` the function `s ↦ Z (s • g)` is not `exp (i m s - b s²/2)` for any real `m`, `b`.
* `GoalNG` : `GoalNT` with the clause `NonGauss Z` for every continuum limit, for the same counterterm.
* `KapAt` : at the level `N`, for all large admissible boxes, the box functional at `s • g` has a Taylor form of order 4
  whose moments `μ` are bounded by `C` and have the fourth cumulant at least `c`.
* `LimNG` : the limit argument (analysis only).
* `UniformNG` : `UniformNT` and `KapAt` for the same counterterm, with `g`, `c`, `C` chosen after `ℓ` and before `N`.
* `goalNG_of`, `mainNG_of` : the assembly.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Higgs3dCurv HiggsBridge

namespace PaperLean

noncomputable section

/-- the fourth cumulant of the moments `μ 1, …, μ 4` (the entry `μ 0` is not read). -/
def cum4 (μ : Fin 5 → ℝ) : ℝ := μ 4 - 4 * μ 3 * μ 1 - 3 * μ 2 ^ 2 + 12 * μ 2 * μ 1 ^ 2 - 6 * μ 1 ^ 4

/-- the Taylor polynomial of order 4 of a characteristic function with the moments `μ`: `∑ (i s)^k μ_k / k!`. -/
def tay4 (μ : Fin 5 → ℝ) (s : ℝ) : ℂ :=
  ∑ k : Fin 5, (Complex.I * (s : ℂ)) ^ (k : ℕ) * (μ k : ℂ) / ((Nat.factorial (k : ℕ) : ℕ) : ℂ)

/-- **(e) the limit is not Gaussian**: along some test source `g` the functional is not the characteristic function
of a normal law (any real mean `m`, any real `b`). -/
def NonGauss (Z : Source → ℂ) : Prop :=
  ∃ g : Source, IsTest g ∧ ¬ ∃ m b : ℝ, ∀ s : ℝ, Z (s • g) = Complex.exp (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ))

/-- **the goal, with a limit that is neither empty nor Gaussian**: `GoalNT` with the clause `NonGauss Z`. -/
def GoalNG [LamR] : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z ∧ NonGauss Z)

/-- the new statement contains the old one. -/
theorem goalNT_of_goalNG [LamR] (h : GoalNG) : GoalNT := by
  obtain ⟨δbar, h0, h1, H⟩ := h
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨ℓmin, H⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, a7⟩ := H ℓ hℓ
  exact ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, fun Z hZ => ⟨(a7 Z hZ).1, (a7 Z hZ).2.1, (a7 Z hZ).2.2.1⟩⟩

/-- **the lattice input at the level `N`** for the counterterm `dm` (a function of the side): for every admissible
side `n ≥ n₀` there are moments `μ`, bounded by `C`, with fourth cumulant at least `c`, such that the box functional
at `s • g` is their Taylor polynomial of order 4 up to `C |s|^5`, for every real `s`. -/
def KapAt [LamR] (δ₀ ℓ : ℝ) (j N : ℕ) (dm : ℕ → ℝ) (n₀ : ℕ) (g : Source) (c C : ℝ) : Prop :=
  ∀ n : ℕ, Admissible j N n → n₀ ≤ n → ∃ μ : Fin 5 → ℝ, (∀ k, |μ k| ≤ C) ∧ c ≤ cum4 μ ∧
    ∀ s : ℝ, ‖Zbox δ₀ ℓ (dm n) N n (s • g) - tay4 μ s‖ ≤ C * |s| ^ 5

/-- **the limit argument**: if `KapAt` holds at all levels `N ≥ N₀` with the same `g`, `c > 0`, `C`, then every
continuum limit of the level limits is not Gaussian. -/
def LimNG [LamR] : Prop := ∀ (δ₀ ℓ : ℝ) (j : ℕ) (δm : ℕ → ℕ → ℝ) (N₀ : ℕ) (Zlev : ℕ → Source → ℂ),
  (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) →
  ∀ (g : Source) (c C : ℝ), IsTest g → 0 < c → (∀ N, N₀ ≤ N → ∃ n₀ : ℕ, KapAt δ₀ ℓ j N (δm N) n₀ g c C) →
  ∀ Z : Source → ℂ, IsContinuumLimit Zlev Z → NonGauss Z

/-- **the uniform estimates with the fourth cumulant**: `UniformNT`, and after `ℓ` (before `N`) a test source `g` and
numbers `cK > 0`, `CK` such that every level `N ≥ 1` has `KapAt` for the SAME counterterm `dm` and the same `n₀`. -/
def UniformNG [LamR] (δbar : ℝ) : Prop := ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∃ (j : ℕ) (m C₁ ℓmin : ℝ), 0 < j ∧ Even j ∧ 0 < m ∧
  ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∃ (c₁ : ℝ) (g : Source) (cK CK : ℝ), 0 < c₁ ∧ IsTest g ∧ 0 < cK ∧
    ∀ N : ℕ, 1 ≤ N → ∃ (dm : ℕ → ℝ) (n₀ : ℕ), (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ R2.GapAt δ₀ hδ ℓ j N dm m ∧
      FlucAt δ₀ hδ ℓ j N dm n₀ c₁ ∧ KapAt δ₀ ℓ j N dm n₀ g cK CK

/-- the target of the middle layer: the uniform estimates with the fourth cumulant from the two printed inputs. -/
def UniformNGLit [LamR] : Prop := LitScalar → LitGauge → ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ UniformNG δbar

/-! ## tests of the statements -/

/-- test 1: a Gaussian functional (linear `L`, quadratic `Q`) is excluded by `NonGauss`. -/
theorem gauss_not_nonGauss (L Q : Source → ℝ) (hL : ∀ (s : ℝ) (g : Source), L (s • g) = s * L g)
    (hQ : ∀ (s : ℝ) (g : Source), Q (s • g) = s ^ 2 * Q g) :
    ¬ NonGauss (fun f => Complex.exp (((L f : ℝ) : ℂ) * Complex.I - ((Q f / 2 : ℝ) : ℂ))) := by
  rintro ⟨g, -, hg⟩
  apply hg
  refine ⟨L g, Q g, fun s => ?_⟩
  simp only [hL, hQ]
  congr 1
  push_cast
  ring

/-- test 2: the moments of a normal law have fourth cumulant 0. -/
theorem cum4_gauss (m b : ℝ) : cum4 ![1, m, m ^ 2 + b, m ^ 3 + 3 * m * b, m ^ 4 + 6 * m ^ 2 * b + 3 * b ^ 2] = 0 := by
  simp only [cum4]
  simp
  ring

open Classical in
/-- test 3: the functional that is 1 at the source 0 and 0 elsewhere is not Gaussian along any source `g ≠ 0`
(a normal characteristic function has no zero). -/
theorem dirac_nonGauss (g : Source) (hg : IsTest g) (h0 : g ≠ 0) :
    NonGauss (fun f => if f = 0 then 1 else 0) := by
  refine ⟨g, hg, ?_⟩
  rintro ⟨m, b, h⟩
  have h1 := h 1
  simp only [one_smul, h0, ↓reduceIte] at h1
  exact Complex.exp_ne_zero _ h1.symm

/-! ## the assembly -/

/-- **the goal from the uniform estimates**: the proof of `goalNT_of` with the clause `NonGauss`. -/
theorem goalNG_of [LamR] (hC : SrcCont) (hD : SrcDeriv) (hL : LimNT) (hLow : SrcLow) (hLG : LimNG) (δbar : ℝ) (h0 : 0 < δbar)
    (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ)) (H : UniformNG δbar) : GoalNG := by
  classical
  have g1 : ∀ δ₀ : ℝ, ∃ (j : ℕ) (m C₁ ℓmin : ℝ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → 0 < j ∧ Even j ∧ 0 < m ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ →
      ∃ (c₁ : ℝ) (g : Source) (cK CK : ℝ) (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ), 0 < c₁ ∧ IsTest g ∧ 0 < cK ∧
        (∀ N n, |δm N n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧
        ∀ N, 1 ≤ N → R2.GapAt δ₀ hδ ℓ j N (δm N) m ∧ FlucAt δ₀ hδ ℓ j N (δm N) (n₀ N) c₁ ∧ KapAt δ₀ ℓ j N (δm N) (n₀ N) g cK CK := fun δ₀ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar then by
      obtain ⟨j, m, C₁, ℓmin, a1, a2, a3, a4⟩ := H δ₀ hr.1 hr.2
      refine ⟨j, m, C₁, ℓmin, fun hδ _ => ⟨a1, a2, a3, fun ℓ hℓ => ?_⟩⟩
      obtain ⟨c₁, g, cK, CK, b1, bg, bK, b2⟩ := a4 ℓ hℓ
      have hC1 : 0 ≤ C₁ * Real.exp (-2 * ℓ) := by
        obtain ⟨dm, n₀, e1, -⟩ := b2 1 le_rfl
        have e2 := (abs_nonneg _).trans (e1 0)
        by_contra h
        have : C₁ * Real.exp (-2 * ℓ) / 5 ^ 1 < 0 := div_neg_of_neg_of_pos (not_le.1 h) (by norm_num)
        linarith
      have b3 : ∀ N : ℕ, ∃ (dm : ℕ → ℝ) (n₀ : ℕ), (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧
          (1 ≤ N → R2.GapAt δ₀ hδ ℓ j N dm m ∧ FlucAt δ₀ hδ ℓ j N dm n₀ c₁ ∧ KapAt δ₀ ℓ j N dm n₀ g cK CK) := fun N => by
        by_cases hN : 1 ≤ N
        · obtain ⟨dm, n₀, e1, e2, e3, e4⟩ := b2 N hN
          exact ⟨dm, n₀, e1, fun _ => ⟨e2, e3, e4⟩⟩
        · exact ⟨fun _ => 0, 0, fun n => by rw [abs_zero]; positivity, fun h => absurd h hN⟩
      choose δm n₀ b4 b5 using b3
      exact ⟨c₁, g, cK, CK, δm, n₀, b1, bg, bK, b4, b5⟩
    else ⟨0, 0, 0, 0, fun hδ hle => absurd ⟨hδ, hle⟩ hr⟩
  choose j m C₁ ℓmin hjℓ using g1
  have g2 : ∀ δ₀ ℓ : ℝ, ∃ (c₁ : ℝ) (g : Source) (cK CK : ℝ) (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ →
      0 < c₁ ∧ IsTest g ∧ 0 < cK ∧ (∀ N n, |δm N n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧
        ∀ N, 1 ≤ N → R2.GapAt δ₀ hδ ℓ (j δ₀) N (δm N) (m δ₀) ∧ FlucAt δ₀ hδ ℓ (j δ₀) N (δm N) (n₀ N) c₁ ∧
          KapAt δ₀ ℓ (j δ₀) N (δm N) (n₀ N) g cK CK := fun δ₀ ℓ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar ∧ ℓmin δ₀ ≤ ℓ then by
      obtain ⟨c₁, g, cK, CK, δm, n₀, b1, bg, bK, b2, b3⟩ := (hjℓ δ₀ hr.1 hr.2.1).2.2.2 ℓ hr.2.2
      exact ⟨c₁, g, cK, CK, δm, n₀, fun _ _ _ => ⟨b1, bg, bK, b2, b3⟩⟩
    else ⟨0, 0, 0, 0, fun _ _ => 0, fun _ => 0, fun hδ hle hℓ => absurd ⟨hδ, hle, hℓ⟩ hr⟩
  choose c₁ gs cK CK δm n₀ hP using g2
  -- the gap of every continuum limit
  let D : PaperData := { δbar := δbar, ℓmin := ℓmin, N₀ := fun _ _ => 1, j := j, C := fun δ₀ ℓ => C₁ δ₀ * Real.exp (-2 * ℓ), m := fun δ₀ _ => m δ₀, δm := δm, ω := fun δ₀ ℓ N => NewLeanTop.fsE δ₀ ℓ (j δ₀) N (δm δ₀ ℓ) }
  have P4 : PaperFour D :=
    { regime := ⟨h0, h1, fun δ₀ hδ hle => ⟨(hjℓ δ₀ hδ hle).1, (hjℓ δ₀ hδ hle).2.1⟩⟩
      counterterm := fun δ₀ ℓ hδ hle hℓ => (hP δ₀ ℓ hδ hle hℓ).2.2.2.1
      fineState := fun δ₀ ℓ hδ hle _ N _ => ⟨NewLeanTop.fsE_isState δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ),
        NewLeanTop.fsE_latticeInvariant interface_proved δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ),
        NewLeanTop.fsE_cluster δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ)⟩
      reflectionPositive := fun δ₀ ℓ hδ hle _ Z hZ => (R2.free_part δ₀ ℓ hδ (j δ₀) (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ)).2.2 Z hZ }
  have hc : ∀ (δ₀ ℓ : ℝ), 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → FineClustering D δ₀ ℓ := by
    intro δ₀ ℓ hδ hle hℓ
    refine _root_.EG13T1.fineClustering_of_D3PosAtCC D δ₀ ℓ hδ (ShipMain.plainFamily δ₀ hδ (j δ₀) (fun _ => 1) (fun _ _ => 0) (fun _ => δm δ₀ ℓ))
      (hjℓ δ₀ hδ hle).1 (m δ₀) (hjℓ δ₀ hδ hle).2.2.1 ?_ rfl rfl rfl (fun _ => rfl)
    intro N hN F hF hCl hPos
    obtain ⟨K, hK, h⟩ := ((hP δ₀ ℓ hδ hle hℓ).2.2.2.2 N hN).1 F hF hCl hPos
    refine ⟨K, hK, fun q hq => ?_⟩
    obtain ⟨M₁, hM⟩ := h q hq
    exact ⟨M₁, fun M _ a1 a2 _ => hM M a1 a2⟩
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ⟨ℓmin δ₀, fun ℓ hℓ => ?_⟩⟩
  obtain ⟨hj0, hj2, hm, -⟩ := hjℓ δ₀ hδ hle
  obtain ⟨q1, qg, qK, q2, q3⟩ := hP δ₀ ℓ hδ hle hℓ
  obtain ⟨fa, fb, fc⟩ := R2.free_part δ₀ ℓ hδ (j δ₀) hj0 hj2 (δm δ₀ ℓ)
  -- the source with a fluctuation
  obtain ⟨ψ, ε₀, c₃, s1, s2, s3, s4⟩ := hLow δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (n₀ δ₀ ℓ) (c₁ δ₀ ℓ) q1 fun N hN => (q3 N hN).2.1
  exact ⟨1, j δ₀, C₁ δ₀ * Real.exp (-2 * ℓ), m δ₀, δm δ₀ ℓ, hj0, hj2, hm, q2, R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ), fun N _ => fa N, fb, fun Z hZ =>
    ⟨fc Z hZ, (gap_of_fineClustering interface_proved P4 hc δ₀ ℓ hδ hle hℓ).2 Z hZ,
      hL hC hD δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) (fun N _ => fa N) ψ ε₀ c₃ s1 s2 s3 s4 Z hZ,
      hLG δ₀ ℓ (j δ₀) (δm δ₀ ℓ) 1 (R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) (fun N _ => fa N) (gs δ₀ ℓ) (cK δ₀ ℓ) (CK δ₀ ℓ) qg qK
        (fun N hN => ⟨n₀ δ₀ ℓ N, (q3 N hN).2.2⟩) Z hZ⟩⟩

/-- **the main theorem with a limit that is not Gaussian**, from the middle layer, the limit argument and the two printed inputs. -/
theorem mainNG_of [LamR] (hU : UniformNGLit) (hLG : LimNG) (hS : LitScalar) (hG : LitGauge) : GoalNG := by
  obtain ⟨δbar, h0, h1, H⟩ := hU hS hG
  exact goalNG_of srcCont srcDeriv limNT srcLow hLG δbar h0 h1 H

end

end PaperLean

#print axioms PaperLean.goalNG_of
#print axioms PaperLean.mainNG_of
#print axioms PaperLean.gauss_not_nonGauss
#print axioms PaperLean.cum4_gauss
#print axioms PaperLean.dirac_nonGauss
