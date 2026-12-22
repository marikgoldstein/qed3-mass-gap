import PaperUncond
import PaperRtwo

/-!
# What the main theorem says

* `plain` : what the theorem says about one continuum limit, as one sentence of existence, with the definitions of the limits written out; no quantifier runs over an empty set.
* `nonTriv_of_sep`, `goalInt_iff` : clause 7 (`SepKur`) contains clause 5 (`NonTriv`).
* `zero_junk` : the functional 0, the value of a divergent integral, has the clauses 3 and 4 but neither 5 nor 7. The partition function is not 0: `R2.partition_ne_zero`.
* `lam_ratio`, `photon`, `higgs` : the quartic coupling is `κ e^2`; in the length unit of the sources the bare mass of the vector field is 1 and the square of the bare mass of the scalar field is `8 κ`.
* `smaller` : the bound `delta0 <= 10^(-399)` in the statement is a bound of the number `δbar`, not a claim for all `delta0` below it.
-/

set_option autoImplicit false

open Filter Topology Higgs3dCurv MeasureTheory

namespace R10

/-! ## clause 7 contains clause 5 -/

theorem sep_zero {Z : Source → ℂ} (h : R6.SepKur Z) : Z 0 = 1 := by
  obtain ⟨f, P, -, -, hP, hc, -⟩ := h
  have := hc 0
  simpa using this

theorem smul_test {f : Source} (hf : IsTest f) (a : ℝ) : IsTest (a • f) := by
  have := R6.sum_test (fun _ : Fin 1 => f) (fun _ => hf) (fun _ => a)
  simpa using this

theorem supp_smul (a : ℝ) (f : Source) : tsupport (a • f) ⊆ tsupport f :=
  closure_mono fun x hx => by
    intro h0; apply hx
    show a • f x = 0
    rw [h0, smul_zero]

/-- two compact supports, one before the other in time, are separated by a time plane. -/
theorem plane {f g : Source} (hf : IsTest f) (hg : IsTest g) (h : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, x 2 < y 2) (n1 : (tsupport f).Nonempty) (n2 : (tsupport g).Nonempty) :
    ∃ a : ℝ, (∀ x ∈ tsupport f, x 2 < a) ∧ ∀ y ∈ tsupport g, a < y 2 := by
  have c2 : Continuous fun x : R3 => x 2 := continuous_apply 2
  obtain ⟨x, hx, mx⟩ := hf.2.1.isCompact.exists_isMaxOn n1 c2.continuousOn
  obtain ⟨y, hy, my⟩ := hg.2.1.isCompact.exists_isMinOn n2 c2.continuousOn
  have hxy := h x hx y hy
  refine ⟨(x 2 + y 2) / 2, fun u hu => ?_, fun u hu => ?_⟩
  · have := mx hu; simp only [Set.mem_ofPred_eq] at this; linarith
  · have := my hu; simp only [Set.mem_ofPred_eq] at this; linarith

theorem zero_of_empty {f : Source} (h : ¬ (tsupport f).Nonempty) : f = 0 := by
  rw [Set.not_nonempty_iff_eq_empty, tsupport_eq_empty_iff] at h
  exact h

/-- **clause 7 contains clause 5.** -/
theorem nonTriv_of_sep {Z : Source → ℂ} (hI : TimeInvariant Z) (hs : R6.SepKur Z) : PaperLean.NonTriv Z := by
  by_contra hn
  have z0 := sep_zero hs
  refine R6.not_sep_of_free (fun f g hf hg h => ⟨0, fun a b => ?_⟩) hs
  have e : Complex.exp (((-(a * b * 0) : ℝ)) : ℂ) = 1 := by simp
  rw [e, mul_one]
  by_cases n1 : (tsupport f).Nonempty
  · by_cases n2 : (tsupport g).Nonempty
    · obtain ⟨t, h1, h2⟩ := plane hf hg h n1 n2
      exact R3.triv_iff_independent hI hn (smul_test hf a) (smul_test hg b) t (fun x hx => h1 x (supp_smul a f hx)) fun x hx => h2 x (supp_smul b g hx)
    · rw [zero_of_empty n2, smul_zero, add_zero, z0, mul_one]
  · rw [zero_of_empty n1, smul_zero, zero_add, z0, one_mul]

/-- the statement without clause 5. -/
def GoalInt6 [LamR] : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ R6.Kur Z ∧ R6.SepKur Z)

/-- **clause 5 can be left out**: the statement without it is the same statement. -/
theorem goalInt_iff [LamR] : R6.GoalInt ↔ GoalInt6 := by
  constructor
  · rintro ⟨δbar, h0, h1, H⟩
    refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
    obtain ⟨ℓmin, H⟩ := H δ₀ hδ hle
    refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
    obtain ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, a7⟩ := H ℓ hℓ
    exact ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, fun Z hZ => ⟨(a7 Z hZ).1, (a7 Z hZ).2.1, (a7 Z hZ).2.2.2⟩⟩
  · rintro ⟨δbar, h0, h1, H⟩
    refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
    obtain ⟨ℓmin, H⟩ := H δ₀ hδ hle
    refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
    obtain ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, a7⟩ := H ℓ hℓ
    refine ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, fun Z hZ => ?_⟩
    obtain ⟨p1, p2, p3, p4⟩ := a7 Z hZ
    obtain ⟨-, -, -, hTI, -⟩ := id hZ
    exact ⟨p1, p2, nonTriv_of_sep hTI p4, p3, p4⟩

/-! ## one continuum limit, in one sentence -/

theorem plain [LamR] : ∃ δbar : ℝ, 0 < δbar ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (C m : ℝ) (δm : ℕ → ℕ → ℝ) (Nk : ℕ → ℕ) (nk : ℕ → ℕ → ℕ) (Zk : ℕ → Source → ℂ) (Z : Source → ℂ),
      0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ StrictMono Nk ∧ (∀ k, Tendsto (nk k) atTop atTop) ∧ (∀ k i, nk k i ≠ 0 ∧ Even (nk k i)) ∧
      (∀ k f, IsTest f → Tendsto (fun i => Zbox δ₀ ℓ (δm (Nk k) (nk k i)) (Nk k) (nk k i) f) atTop (𝓝 (Zk k f))) ∧
      (∀ f, IsTest f → Tendsto (fun k => Zk k f) atTop (𝓝 (Z f))) ∧
      Z 0 = 1 ∧ TimeInvariant Z ∧ TimeContinuous Z ∧ ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ PaperLean.NonTriv Z ∧ R6.Kur Z ∧ R6.SepKur Z ∧
      (∃ μ₀ : ℝ, ∀ μ, μ₀ ≤ μ → ¬ Gap μ Z) := by
  obtain ⟨δbar, h0, -, H⟩ := PaperLean.mainThmU
  refine ⟨δbar, h0, fun δ₀ hδ hle => ?_⟩
  obtain ⟨ℓmin, H⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨N₀, j, C, m, δm, hj, hje, hm, hC, Zlev, hlev, ⟨Z, hZ⟩, hall⟩ := H ℓ hℓ
  obtain ⟨p1, p2, p3, p4, p5⟩ := hall Z hZ
  have z0 := R2.continuum_zero hδ hj hlev hZ
  obtain ⟨Nk, hN, hl, hTI, hTC⟩ := id hZ
  have hge : ∀ k, N₀ ≤ Nk (k + N₀) := fun k => (Nat.le_add_left _ _).trans (hN.id_le _)
  choose nk a1 a2 a3 using fun k => hlev _ (hge k)
  obtain ⟨μ₀, -, hμ⟩ := (R3.finite_mass p1 hTI hTC).1 p3
  refine ⟨C, m, δm, fun k => Nk (k + N₀), nk, fun k => Zlev (Nk (k + N₀)), Z, hm, hC, fun a b hab => hN (by omega), a1, fun k i => ?_, a3, fun f hf => (hl f hf).comp (tendsto_add_atTop_nat N₀),
    z0, hTI, hTC, p1, p2, p3, p4, p5, μ₀, hμ⟩
  obtain ⟨t, ht, he⟩ := a2 k i
  rw [he]
  refine ⟨by positivity, ?_⟩
  exact (hje.mul_left t).mul_right _

/-- the junk functional `Z = 0` (what a divergent integral would give) satisfies clauses 3 and 4, but not 5. -/
theorem zero_junk (μ : ℝ) : ReflectionPositive (fun _ => 0) ∧ Gap μ (fun _ => 0) ∧ ¬ PaperLean.NonTriv (fun _ => 0) ∧ ¬ R6.SepKur (fun _ => 0) := by
  refine ⟨fun a _ => by simp [Sform], fun a b _ _ t _ => by simp [Sform, SformShift, Sbar, Sval], fun ⟨a, _, h⟩ => h (by simp [Sform, Sbar, Sval]), ?_⟩
  rintro ⟨f, P, -, -, hP, hc, -⟩
  have := hc 0
  simp at this

/-! ## the parameters of the model -/

/-- the quartic coupling is `κ` times the square of the charge, `κ = lamR`. -/
theorem lam_ratio [LamR] (ℓ : ℝ) (N : ℕ) : lamf ℓ N = lamR * ef ℓ N ^ 2 := PaperLean.lamf_eq ℓ N

/-- the bare photon mass squared in lattice units is the square of the spacing: photon mass 1. -/
theorem photon (δ₀ ℓ : ℝ) (N : ℕ) : ef ℓ N ^ 2 * rhof2 δ₀ ℓ N = eps δ₀ N ^ 2 := by
  unfold ef rhof2 eps
  rw [div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, div_pow]
  have : Real.exp (((2 : ℕ) : ℝ) * -ℓ) * Real.exp (2 * ℓ) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  calc _ = δ₀ ^ 2 * (Real.exp (((2 : ℕ) : ℝ) * -ℓ) * Real.exp (2 * ℓ)) := by push_cast; ring
    _ = _ := by rw [this, mul_one]

/-- the bare Higgs mass squared `8 λ_f ρ_f²` is `8 κ` times the bare photon mass squared. -/
theorem higgs [LamR] (δ₀ ℓ : ℝ) (N : ℕ) : 8 * lamf ℓ N * rhof2 δ₀ ℓ N = 8 * lamR * eps δ₀ N ^ 2 := by
  rw [← photon δ₀ ℓ N, lam_ratio]; ring

/-- the smallness of `δ₀` is `δ₀ ≤ δbar` with a `δbar` that is not computed; the statement does not cover all `δ₀ ≤ 10^(-399)`: any smaller `δbar` proves it as well. -/
theorem smaller [LamR] (h : R6.GoalInt) : ∀ d : ℝ, 0 < d → ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ d ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ), 0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ, (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧ (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z → ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ PaperLean.NonTriv Z ∧ R6.Kur Z ∧ R6.SepKur Z) := by
  intro d hd
  obtain ⟨δbar, h0, h1, H⟩ := h
  exact ⟨min δbar d, lt_min h0 hd, min_le_right _ _, (min_le_left _ _).trans h1, fun δ₀ a b => H δ₀ a (b.trans (min_le_left _ _))⟩

end R10

#print axioms R10.plain
#print axioms R10.goalInt_iff
#print axioms R10.zero_junk
#print axioms R10.lam_ratio
#print axioms R10.photon
#print axioms R10.higgs
