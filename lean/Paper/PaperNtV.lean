import PaperNtU

/-!
# The continuum limit is not empty: the final theorem from `SrcLow`

`goalNT_of` : from the uniform estimates `UniformNT` and the statements on the limit the goal `GoalNT`. `mainNT_of` : from the two printed inputs and `SrcLow`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Higgs3dCurv HiggsBridge

namespace PaperLean

noncomputable section

/-- **the goal from the uniform estimates** (the frame of `R2.infinite_mass`, with one rate). -/
theorem goalNT_of [LamR] (hC : SrcCont) (hD : SrcDeriv) (hL : LimNT) (hLow : SrcLow) (δbar : ℝ) (h0 : 0 < δbar) (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ)) (H : UniformNT δbar) : GoalNT := by
  classical
  -- one function `δm` for every pair `δ₀, ℓ`
  have g1 : ∀ δ₀ : ℝ, ∃ (j : ℕ) (m C₁ ℓmin : ℝ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → 0 < j ∧ Even j ∧ 0 < m ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ →
      ∃ (c₁ : ℝ) (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ), 0 < c₁ ∧ (∀ N n, |δm N n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ ∀ N, 1 ≤ N → R2.GapAt δ₀ hδ ℓ j N (δm N) m ∧ FlucAt δ₀ hδ ℓ j N (δm N) (n₀ N) c₁ := fun δ₀ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar then by
      obtain ⟨j, m, C₁, ℓmin, a1, a2, a3, a4⟩ := H δ₀ hr.1 hr.2
      refine ⟨j, m, C₁, ℓmin, fun hδ _ => ⟨a1, a2, a3, fun ℓ hℓ => ?_⟩⟩
      obtain ⟨c₁, b1, b2⟩ := a4 ℓ hℓ
      have hC1 : 0 ≤ C₁ * Real.exp (-2 * ℓ) := by
        obtain ⟨dm, n₀, e1, -⟩ := b2 1 le_rfl
        have e2 := (abs_nonneg _).trans (e1 0)
        by_contra h
        have : C₁ * Real.exp (-2 * ℓ) / 5 ^ 1 < 0 := div_neg_of_neg_of_pos (not_le.1 h) (by norm_num)
        linarith
      have b3 : ∀ N : ℕ, ∃ (dm : ℕ → ℝ) (n₀ : ℕ), (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ (1 ≤ N → R2.GapAt δ₀ hδ ℓ j N dm m ∧ FlucAt δ₀ hδ ℓ j N dm n₀ c₁) := fun N => by
        by_cases hN : 1 ≤ N
        · obtain ⟨dm, n₀, e1, e2, e3⟩ := b2 N hN
          exact ⟨dm, n₀, e1, fun _ => ⟨e2, e3⟩⟩
        · exact ⟨fun _ => 0, 0, fun n => by rw [abs_zero]; positivity, fun h => absurd h hN⟩
      choose δm n₀ b4 b5 using b3
      exact ⟨c₁, δm, n₀, b1, b4, b5⟩
    else ⟨0, 0, 0, 0, fun hδ hle => absurd ⟨hδ, hle⟩ hr⟩
  choose j m C₁ ℓmin hjℓ using g1
  have g2 : ∀ δ₀ ℓ : ℝ, ∃ (c₁ : ℝ) (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ →
      0 < c₁ ∧ (∀ N n, |δm N n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ ∀ N, 1 ≤ N → R2.GapAt δ₀ hδ ℓ (j δ₀) N (δm N) (m δ₀) ∧ FlucAt δ₀ hδ ℓ (j δ₀) N (δm N) (n₀ N) c₁ := fun δ₀ ℓ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar ∧ ℓmin δ₀ ≤ ℓ then by
      obtain ⟨c₁, δm, n₀, b1, b2, b3⟩ := (hjℓ δ₀ hr.1 hr.2.1).2.2.2 ℓ hr.2.2
      exact ⟨c₁, δm, n₀, fun _ _ _ => ⟨b1, b2, b3⟩⟩
    else ⟨0, fun _ _ => 0, fun _ => 0, fun hδ hle hℓ => absurd ⟨hδ, hle, hℓ⟩ hr⟩
  choose c₁ δm n₀ hP using g2
  -- the gap of every continuum limit
  let D : PaperData := { δbar := δbar, ℓmin := ℓmin, N₀ := fun _ _ => 1, j := j, C := fun δ₀ ℓ => C₁ δ₀ * Real.exp (-2 * ℓ), m := fun δ₀ _ => m δ₀, δm := δm, ω := fun δ₀ ℓ N => NewLeanTop.fsE δ₀ ℓ (j δ₀) N (δm δ₀ ℓ) }
  have P4 : PaperFour D :=
    { regime := ⟨h0, h1, fun δ₀ hδ hle => ⟨(hjℓ δ₀ hδ hle).1, (hjℓ δ₀ hδ hle).2.1⟩⟩
      counterterm := fun δ₀ ℓ hδ hle hℓ => (hP δ₀ ℓ hδ hle hℓ).2.1
      fineState := fun δ₀ ℓ hδ hle _ N _ => ⟨NewLeanTop.fsE_isState δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ),
        NewLeanTop.fsE_latticeInvariant interface_proved δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ),
        NewLeanTop.fsE_cluster δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ)⟩
      reflectionPositive := fun δ₀ ℓ hδ hle _ Z hZ => (R2.free_part δ₀ ℓ hδ (j δ₀) (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ)).2.2 Z hZ }
  have hc : ∀ (δ₀ ℓ : ℝ), 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → FineClustering D δ₀ ℓ := by
    intro δ₀ ℓ hδ hle hℓ
    refine _root_.EG13T1.fineClustering_of_D3PosAtCC D δ₀ ℓ hδ (ShipMain.plainFamily δ₀ hδ (j δ₀) (fun _ => 1) (fun _ _ => 0) (fun _ => δm δ₀ ℓ))
      (hjℓ δ₀ hδ hle).1 (m δ₀) (hjℓ δ₀ hδ hle).2.2.1 ?_ rfl rfl rfl (fun _ => rfl)
    intro N hN F hF hCl hPos
    obtain ⟨K, hK, h⟩ := ((hP δ₀ ℓ hδ hle hℓ).2.2 N hN).1 F hF hCl hPos
    refine ⟨K, hK, fun q hq => ?_⟩
    obtain ⟨M₁, hM⟩ := h q hq
    exact ⟨M₁, fun M _ a1 a2 _ => hM M a1 a2⟩
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ⟨ℓmin δ₀, fun ℓ hℓ => ?_⟩⟩
  obtain ⟨hj0, hj2, hm, -⟩ := hjℓ δ₀ hδ hle
  obtain ⟨q1, q2, q3⟩ := hP δ₀ ℓ hδ hle hℓ
  obtain ⟨fa, fb, fc⟩ := R2.free_part δ₀ ℓ hδ (j δ₀) hj0 hj2 (δm δ₀ ℓ)
  -- the source with a fluctuation
  obtain ⟨ψ, ε₀, c₃, s1, s2, s3, s4⟩ := hLow δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (n₀ δ₀ ℓ) (c₁ δ₀ ℓ) q1 fun N hN => (q3 N hN).2
  exact ⟨1, j δ₀, C₁ δ₀ * Real.exp (-2 * ℓ), m δ₀, δm δ₀ ℓ, hj0, hj2, hm, q2, R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ), fun N _ => fa N, fb, fun Z hZ =>
    ⟨fc Z hZ, (gap_of_fineClustering interface_proved P4 hc δ₀ ℓ hδ hle hℓ).2 Z hZ, hL hC hD δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) (fun N _ => fa N) ψ ε₀ c₃ s1 s2 s3 s4 Z hZ⟩⟩

/-- **the main theorem with a limit that is not empty**, from the two printed inputs and `SrcLow`. -/
theorem mainNT_of [LamR] (hLow : SrcLow) (hS : LitScalar) (hG : LitGauge) : GoalNT := by
  obtain ⟨δbar, h0, h1, H⟩ := uniformNT hS hG flowHF goodEx obsLaw expEx locThm intThm convT formH thmCThm priceC
    (unitTilt (unitBulk gasBulk) abstOK boundsMono freeLabel) boundsMono intSumU rowH mdlMean avgShift avgForm (avgLow mdlMean)
  exact goalNT_of srcCont srcDeriv limNT hLow δbar h0 h1 H

end

end PaperLean

#print axioms PaperLean.goalNT_of
#print axioms PaperLean.mainNT_of
