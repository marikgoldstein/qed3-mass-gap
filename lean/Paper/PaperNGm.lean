import PaperNGs

/-!
# The limit is not Gaussian: the middle layer

In the form of the fluctuation `FlucAt`:
* `KapX0At` : at the level `N`, for all large admissible sides, the fourth moment of the averaged curvature `X₀` of the
  unit plaquette at 0 minus 3 times its squared second moment is at least `k` (the odd moments of linear functions
  vanish by `gaussianMoments`, so this is its fourth cumulant).
* `SrcNG` : `KapX0At` at all levels gives a smooth test source with `KapAt` from some level `N₁` on.
* `KapX0T` : the bound at one point `P` of the construction, in the form `TPre`: the target of the gas analysis.
* `UniformNGx` : `UniformNT` and `KapX0At` for the SAME counterterm; `UniformNGxOf` : it follows from the inputs and `KapX0T`.
* `goalNGx_of`, `mainNGx_of` : the assembly.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

/-- **the fourth cumulant of the averaged curvature at the level `N`** for the counterterm `dm`: for every admissible
side `n ≥ n₀` the fourth moment of `X₀ = ∑ wXP N p ω_p` minus 3 times the square of its second moment is at least `k`. -/
def KapX0At [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j N : ℕ) (dm : ℕ → ℝ) (n₀ : ℕ) (k : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], Admissible j N n → n₀ ≤ n →
    k ≤ HiggsIF.torusExp (ZMod n) (NewLeanP5.cf δ₀ ℓ hδ N (dm n)) (fun ω => (∑ p, wXP N p * ω.1 p) ^ 4)
      - 3 * (HiggsIF.torusExp (ZMod n) (NewLeanP5.cf δ₀ ℓ hδ N (dm n)) (fun ω => (∑ p, wXP N p * ω.1 p) ^ 2)) ^ 2

/-- **G7, the smooth source** (the analogue of `SrcLow`): if `KapX0At` holds with the same `k > 0` at all levels
`N ≥ N₀`, there are a test source `g`, numbers `cK > 0`, `CK` and a level `N₁` with `KapAt` at all levels `N ≥ N₁`. -/
def SrcNG [LamR] : Prop := ∀ (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ), 0 < j → Even j → ∀ (δm : ℕ → ℕ → ℝ) (N₀ : ℕ) (n₀ : ℕ → ℕ) (k : ℝ), 0 < k →
  (∀ N, N₀ ≤ N → KapX0At δ₀ hδ ℓ j N (δm N) (n₀ N) k) →
  ∃ (g : Source) (cK CK : ℝ) (N₁ : ℕ), IsTest g ∧ 0 < cK ∧ ∀ N, N₁ ≤ N → ∃ n₁ : ℕ, KapAt δ₀ ℓ j N (δm N) n₁ g cK CK

/-- **the bound at one point of the construction**: there is `cT > 0` such
that, in the common form `TPre` of the lemmas after the flow (so: for `l` large), the torus measure of every point `P`
with `N = n + 1` steps, the geometry `GeomB g (40 * g.r)` and an even side `M ≥ 3` has `E X₀⁴ - 3 (E X₀²)² ≥ 6 cT δ₀² E₀²`, `δ₀ = P.p.xh 0`, `E₀ = P.p.eh 0`. -/
def KapX0T [LamR] : Prop := ∃ cT : ℝ, 0 < cT ∧ TPre fun _ _ _ _ _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → GeomB g (40 * g.r) → Even M → 3 ≤ M →
  ∀ (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀),
    6 * cT * P.p.xh 0 ^ 2 * P.p.eh 0 ^ 2 ≤
      HiggsIF.torusExp (ZMod (side M (n + 1))) (SuP.cfP P he hx) (fun ω => (∑ p, wXP (n + 1) p * ω.1 p) ^ 4)
        - 3 * (HiggsIF.torusExp (ZMod (side M (n + 1))) (SuP.cfP P he hx) (fun ω => (∑ p, wXP (n + 1) p * ω.1 p) ^ 2)) ^ 2

/-- **the uniform estimates with the fourth cumulant of `X₀`**: `UniformNT`, and after `ℓ` a number `k > 0` with
`KapX0At` at every level `N ≥ 1` for the SAME counterterm `dm` and the same `n₀`. -/
def UniformNGx [LamR] (δbar : ℝ) : Prop := ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∃ (j : ℕ) (m C₁ ℓmin : ℝ), 0 < j ∧ Even j ∧ 0 < m ∧
  ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∃ (c₁ k : ℝ), 0 < c₁ ∧ 0 < k ∧
    ∀ N : ℕ, 1 ≤ N → ∃ (dm : ℕ → ℝ) (n₀ : ℕ), (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ R2.GapAt δ₀ hδ ℓ j N dm m ∧
      FlucAt δ₀ hδ ℓ j N dm n₀ c₁ ∧ KapX0At δ₀ hδ ℓ j N dm n₀ k

/-- **the construction with the fourth cumulant**: from the two printed inputs and `KapX0T` (the proof is that of
`uniformNT`, with `KapX0T` in the bundle of the lemmas after the flow and used where `FlucAt` is proved). -/
def UniformNGxOf [LamR] : Prop := LitScalar → LitGauge → KapX0T → ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ UniformNGx δbar

/-! ## the assembly -/

theorem goalNGx_of [LamR] (hC : SrcCont) (hD : SrcDeriv) (hL : LimNT) (hLow : SrcLow) (hLG : LimNG) (hSrc : SrcNG) (δbar : ℝ) (h0 : 0 < δbar)
    (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ)) (H : UniformNGx δbar) : GoalNG := by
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
  -- the gap of every continuum limit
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
  -- the source with a fluctuation
  -- the smooth source with a fourth cumulant
  obtain ⟨g, cK, CK, N₁, hg, hcK, hKA⟩ := hSrc δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (n₀ δ₀ ℓ) (kk δ₀ ℓ) qK fun N hN => (q3 N hN).2.2
  obtain ⟨ψ, ε₀, c₃, s1, s2, s3, s4⟩ := hLow δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (n₀ δ₀ ℓ) (c₁ δ₀ ℓ) q1 fun N hN => (q3 N hN).2.1
  exact ⟨1, j δ₀, C₁ δ₀ * Real.exp (-2 * ℓ), m δ₀, δm δ₀ ℓ, hj0, hj2, hm, q2, R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ), fun N _ => fa N, fb, fun Z hZ =>
    ⟨fc Z hZ, (gap_of_fineClustering interface_proved P4 hc δ₀ ℓ hδ hle hℓ).2 Z hZ,
      hL hC hD δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) (fun N _ => fa N) ψ ε₀ c₃ s1 s2 s3 s4 Z hZ,
      hLG δ₀ ℓ (j δ₀) (δm δ₀ ℓ) N₁ (R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) (fun N _ => fa N) g cK CK hg hcK hKA Z hZ⟩⟩

/-- **the main theorem with a limit that is not Gaussian**, from the four new statements and the two printed inputs. -/
theorem mainNGx_of [LamR] (hLG : LimNG) (hSrc : SrcNG) (hU : UniformNGxOf) (hKap : KapX0T) (hS : LitScalar) (hG : LitGauge) : GoalNG := by
  obtain ⟨δbar, h0, h1, H⟩ := hU hS hG hKap
  exact goalNGx_of srcCont srcDeriv limNT srcLow hLG hSrc δbar h0 h1 H

end

end PaperLean

#print axioms PaperLean.goalNGx_of
#print axioms PaperLean.mainNGx_of
