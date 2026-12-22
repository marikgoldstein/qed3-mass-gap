import PaperNGs

/-!
# `LimNG`: the limit argument

Proof of `PaperLean.limNG : PaperLean.LimNG`.
1. `IsTest g → IsTest (s • g)`.
2. `limit_taylor`: a Taylor form of order 4 with bounded moments and fourth cumulant `≥ c` passes to pointwise
   limits (compactness of the box `[-C, C]^5`, continuity of `tay4` and `cum4` in the moments).
3. Used twice: along the boxes of `IsLevelLimit` (level `N`), then along the levels of `IsContinuumLimit`.
4. The normal law `exp (i m s - b s²/2)` has the Taylor form with the moments `gam m b` up to `K s^5` near `0`
   (`Complex.exp_bound` and a polynomial identity).
5. The coefficients of a polynomial of degree `< n` that is `O(s^n)` at `0⁺` vanish; so the moments of the limit are
   `gam m b`, whose fourth cumulant is `0` (`cum4_gauss`), against `cum4 ≥ c > 0`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Higgs3dCurv HiggsBridge

namespace PaperLean

noncomputable section

namespace NGG1

/-- step 1: a real multiple of a test source is a test source. -/
theorem isTest_smul (s : ℝ) {g : Source} (hg : IsTest g) : IsTest (s • g) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1.const_smul s, h2.smul_left (f := fun _ => s), fun x i j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, h3 x i j]
  ring

theorem cont_tay4 (s : ℝ) : Continuous (fun μ : Fin 5 → ℝ => tay4 μ s) := by
  unfold tay4
  fun_prop

theorem cont_cum4 : Continuous cum4 := by
  unfold cum4
  fun_prop

/-- step 2: the Taylor form passes to pointwise limits. -/
theorem limit_taylor (F : ℕ → ℝ → ℂ) (φ : ℝ → ℂ) (hF : ∀ s, Tendsto (fun i => F i s) atTop (𝓝 (φ s)))
    (c C : ℝ) (h : ∀ᶠ i in atTop, ∃ μ : Fin 5 → ℝ, (∀ k, |μ k| ≤ C) ∧ c ≤ cum4 μ ∧
      ∀ s, ‖F i s - tay4 μ s‖ ≤ C * |s| ^ 5) :
    ∃ μ : Fin 5 → ℝ, (∀ k, |μ k| ≤ C) ∧ c ≤ cum4 μ ∧ ∀ s, ‖φ s - tay4 μ s‖ ≤ C * |s| ^ 5 := by
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 h
  have h' : ∀ i : ℕ, ∃ μ : Fin 5 → ℝ, (∀ k, |μ k| ≤ C) ∧ c ≤ cum4 μ ∧
      ∀ s, ‖F (i + i₀) s - tay4 μ s‖ ≤ C * |s| ^ 5 := fun i => hi₀ (i + i₀) (Nat.le_add_left _ _)
  choose ν hν1 hν2 hν3 using h'
  have hS : IsCompact (Set.pi Set.univ (fun _ : Fin 5 => Set.Icc (-C) C)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem : ∀ i, ν i ∈ Set.pi Set.univ (fun _ : Fin 5 => Set.Icc (-C) C) := fun i =>
    Set.mem_univ_pi.2 (fun k => abs_le.1 (hν1 i k))
  obtain ⟨a, ha, ψ, hψ, hlim⟩ := hS.tendsto_subseq hmem
  refine ⟨a, fun k => abs_le.2 (Set.mem_univ_pi.1 ha k), ?_, fun s => ?_⟩
  · exact ge_of_tendsto' ((cont_cum4.tendsto a).comp hlim) (fun i => hν2 (ψ i))
  · have h0 : Tendsto (fun i => ψ i + i₀) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_right _ _) hψ.tendsto_atTop
    have h1 : Tendsto (fun i => F (ψ i + i₀) s) atTop (𝓝 (φ s)) := (hF s).comp h0
    have h2 : Tendsto (fun i => tay4 (ν (ψ i)) s) atTop (𝓝 (tay4 a s)) :=
      ((cont_tay4 s).tendsto a).comp hlim
    exact le_of_tendsto' ((h1.sub h2).norm) (fun i => hν3 (ψ i) s)

/-- step 3a: the level limit at the level `N`. -/
theorem level_step [LamR] (δ₀ ℓ : ℝ) (j N : ℕ) (δm : ℕ → ℕ → ℝ) (ZN : Source → ℂ)
    (hL : IsLevelLimit δ₀ ℓ δm j N ZN) (g : Source) (hg : IsTest g) (c C : ℝ) (n₀ : ℕ)
    (hK : KapAt δ₀ ℓ j N (δm N) n₀ g c C) :
    ∃ μ : Fin 5 → ℝ, (∀ k, |μ k| ≤ C) ∧ c ≤ cum4 μ ∧ ∀ s : ℝ, ‖ZN (s • g) - tay4 μ s‖ ≤ C * |s| ^ 5 := by
  obtain ⟨nk, hnk, hadm, hlim⟩ := hL
  refine limit_taylor (fun i s => Zbox δ₀ ℓ (δm N (nk i)) N (nk i) (s • g)) (fun s => ZN (s • g))
    (fun s => hlim _ (isTest_smul s hg)) c C ?_
  filter_upwards [tendsto_atTop.1 hnk n₀] with i hi
  exact hK (nk i) (hadm i) hi

/-- step 3b: the continuum limit. -/
theorem cont_step (Zlev : ℕ → Source → ℂ) (Z : Source → ℂ) (N₀ : ℕ) (hZ : IsContinuumLimit Zlev Z)
    (g : Source) (hg : IsTest g) (c C : ℝ)
    (hlev : ∀ N, N₀ ≤ N → ∃ μ : Fin 5 → ℝ, (∀ k, |μ k| ≤ C) ∧ c ≤ cum4 μ ∧
      ∀ s : ℝ, ‖Zlev N (s • g) - tay4 μ s‖ ≤ C * |s| ^ 5) :
    ∃ μ : Fin 5 → ℝ, (∀ k, |μ k| ≤ C) ∧ c ≤ cum4 μ ∧ ∀ s : ℝ, ‖Z (s • g) - tay4 μ s‖ ≤ C * |s| ^ 5 := by
  obtain ⟨Nk, hNk, hlim, -, -⟩ := hZ
  refine limit_taylor (fun i s => Zlev (Nk i) (s • g)) (fun s => Z (s • g))
    (fun s => hlim _ (isTest_smul s hg)) c C ?_
  filter_upwards [tendsto_atTop.1 hNk.tendsto_atTop N₀] with i hi
  exact hlev (Nk i) hi

/-- a number below `K s` for all small `s > 0` is at most `0`. -/
theorem le_zero_of_le_mul (x K s₀ : ℝ) (hs₀ : 0 < s₀) (h : ∀ s : ℝ, 0 < s → s ≤ s₀ → x ≤ K * s) : x ≤ 0 := by
  have h1 : Tendsto (fun s : ℝ => K * s) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => K * s) (𝓝 0) (𝓝 (K * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h2
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
  exact h s hs.1 hs.2.le

/-- step 5: a polynomial of degree `< n` bounded by `K s^n` for `0 < s ≤ s₀` is `0`. -/
theorem coeff_zero (s₀ : ℝ) (hs₀ : 0 < s₀) : ∀ (n : ℕ) (a : ℕ → ℂ) (K : ℝ),
    (∀ s : ℝ, 0 < s → s ≤ s₀ → ‖∑ k ∈ Finset.range n, a k * (s : ℂ) ^ k‖ ≤ K * s ^ n) →
    ∀ k, k < n → a k = 0 := by
  intro n
  induction n with
  | zero => intro a K _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro a K h
    have hnorm : ∀ s : ℝ, 0 < s → ‖a n * (s : ℂ) ^ n‖ = ‖a n‖ * s ^ n := by
      intro s hs
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have h1 : ∀ s : ℝ, 0 < s → s ≤ s₀ →
        ‖∑ k ∈ Finset.range n, a k * (s : ℂ) ^ k‖ ≤ (|K| * s₀ + ‖a n‖) * s ^ n := by
      intro s hs hss
      have e := h s hs hss
      rw [Finset.sum_range_succ] at e
      have hsn : 0 ≤ s ^ n := pow_nonneg hs.le n
      have e3 : K * s ^ (n + 1) ≤ |K| * s₀ * s ^ n := by
        have e4 : K * s ^ (n + 1) ≤ |K| * (s ^ n * s) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg hsn hs.le)
        have e5 : |K| * (s ^ n * s) ≤ |K| * (s ^ n * s₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hss hsn) (abs_nonneg K)
        calc K * s ^ (n + 1) ≤ |K| * (s ^ n * s₀) := e4.trans e5
          _ = |K| * s₀ * s ^ n := by ring
      calc ‖∑ k ∈ Finset.range n, a k * (s : ℂ) ^ k‖
          = ‖(∑ k ∈ Finset.range n, a k * (s : ℂ) ^ k + a n * (s : ℂ) ^ n) - a n * (s : ℂ) ^ n‖ := by
            rw [add_sub_cancel_right]
        _ ≤ ‖∑ k ∈ Finset.range n, a k * (s : ℂ) ^ k + a n * (s : ℂ) ^ n‖ + ‖a n * (s : ℂ) ^ n‖ :=
            norm_sub_le _ _
        _ ≤ |K| * s₀ * s ^ n + ‖a n‖ * s ^ n := by
            rw [hnorm s hs]
            linarith
        _ = (|K| * s₀ + ‖a n‖) * s ^ n := by ring
    have h2 := ih a (|K| * s₀ + ‖a n‖) h1
    have h3 : a n = 0 := by
      have h4 : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖a n‖ ≤ K * s := by
        intro s hs hss
        have e := h s hs hss
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by rw [h2 k (Finset.mem_range.1 hk), zero_mul]),
          zero_add, hnorm s hs] at e
        have hsn : 0 < s ^ n := pow_pos hs n
        have e2 : ‖a n‖ * s ^ n ≤ (K * s) * s ^ n := by
          calc ‖a n‖ * s ^ n ≤ K * s ^ (n + 1) := e
            _ = (K * s) * s ^ n := by ring
        exact le_of_mul_le_mul_right e2 hsn
      exact norm_le_zero_iff.1 (le_zero_of_le_mul _ K s₀ hs₀ h4)
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · exact h2 k hk
    · rw [hk]
      exact h3

/-- a natural number read in `Fin 5`. -/
def fin5 (k : ℕ) : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩

theorem fin5_val (k : Fin 5) : fin5 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)

/-- the coefficients of `tay4 μ - tay4 ν`. -/
def coefD (μ ν : Fin 5 → ℝ) (k : ℕ) : ℂ :=
  Complex.I ^ k * (((μ (fin5 k) - ν (fin5 k) : ℝ)) : ℂ) / ((Nat.factorial k : ℕ) : ℂ)

theorem sum_coefD (μ ν : Fin 5 → ℝ) (s : ℝ) :
    ∑ k ∈ Finset.range 5, coefD μ ν k * (s : ℂ) ^ k = tay4 μ s - tay4 ν s := by
  rw [Finset.sum_range, tay4, tay4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [coefD, fin5_val]
  push_cast
  ring

theorem eq_of_coefD (μ ν : Fin 5 → ℝ) (h : ∀ k, k < 5 → coefD μ ν k = 0) : μ = ν := by
  funext k
  have h1 := h k.val k.isLt
  simp only [coefD, fin5_val] at h1
  rcases div_eq_zero_iff.1 h1 with h2 | h2
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (pow_ne_zero _ Complex.I_ne_zero)
    · exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h3)
  · exact absurd h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

/-- the moments of the normal law with mean `m` and variance `b`. -/
def gam (m b : ℝ) : Fin 5 → ℝ := ![1, m, m ^ 2 + b, m ^ 3 + 3 * m * b, m ^ 4 + 6 * m ^ 2 * b + 3 * b ^ 2]

/-- the remainder: `∑_{k<5} z^k/k! - tay4 (gam m b) s = s^5 remP m b s` for `z = i m s - b s²/2`. -/
def remP (m b s : ℝ) : ℂ :=
  ((m : ℂ) * Complex.I) * (-(b : ℂ) / 2) ^ 2 / 2 + ((m : ℂ) * Complex.I) ^ 3 * (-(b : ℂ) / 2) / 6
  + (s : ℂ) * ((-(b : ℂ) / 2) ^ 3 / 6 + ((m : ℂ) * Complex.I) ^ 2 * (-(b : ℂ) / 2) ^ 2 / 4)
  + (s : ℂ) ^ 2 * (((m : ℂ) * Complex.I) * (-(b : ℂ) / 2) ^ 3 / 6)
  + (s : ℂ) ^ 3 * ((-(b : ℂ) / 2) ^ 4 / 24)

theorem cont_remP (m b : ℝ) : Continuous (remP m b) := by
  unfold remP
  fun_prop

theorem gauss_identity (m b s : ℝ) :
    ∑ k ∈ Finset.range 5, (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ)
      - tay4 (gam m b) s = (s : ℂ) ^ 5 * remP m b s := by
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tay4, Fin.sum_univ_five, gam, remP]
  simp only [Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, Nat.factorial]
  push_cast
  linear_combination (-((b : ℂ) * (s : ℂ) ^ 2 / 2 + (m : ℂ) * b * Complex.I * (s : ℂ) ^ 3 / 2
    + (m : ℂ) ^ 2 * b * Complex.I ^ 2 * (s : ℂ) ^ 4 / 4 + (b : ℂ) ^ 2 * (Complex.I ^ 2 - 1) * (s : ℂ) ^ 4 / 8))
    * Complex.I_sq

/-- step 4: the normal law has the Taylor form with the moments `gam m b`, up to `K s^5` for `0 < s ≤ s₀`. -/
theorem gauss_taylor (m b : ℝ) : ∃ s₀ K : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
    ‖Complex.exp (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)) - tay4 (gam m b) s‖ ≤ K * s ^ 5 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (cont_remP m b).continuousOn
  refine ⟨1 / (1 + (|m| + |b|)), (|m| + |b|) ^ 5 + M, by positivity, fun s hs hss => ?_⟩
  have hA0 : 0 ≤ |m| + |b| := by positivity
  have hsA : s * (1 + (|m| + |b|)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hss
  have hs1 : s ≤ 1 := by nlinarith
  have hz : ‖((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)‖ ≤ (|m| + |b|) * s := by
    have hs2 : s ^ 2 ≤ s := by nlinarith
    have hb2 : |b| * s ^ 2 ≤ |b| * s := mul_le_mul_of_nonneg_left hs2 (abs_nonneg b)
    calc ‖((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)‖
        ≤ ‖((m * s : ℝ) : ℂ) * Complex.I‖ + ‖((b * s ^ 2 / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |m * s| + |b * s ^ 2 / 2| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ = |m| * s + |b| * s ^ 2 / 2 := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hs, abs_of_nonneg (sq_nonneg s),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (|m| + |b|) * s := by nlinarith [abs_nonneg m, abs_nonneg b]
  have hz1 : ‖((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)‖ ≤ 1 := by
    refine hz.trans ?_
    nlinarith
  have e1 := (Complex.exp_bound hz1 (n := 5) (by norm_num)).trans
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 5) (by norm_num [Nat.factorial]))
  have e2 : ‖((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)‖ ^ 5 ≤ (|m| + |b|) ^ 5 * s ^ 5 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 5
  have e3 : ‖(s : ℂ) ^ 5 * remP m b s‖ ≤ s ^ 5 * M := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hM s ⟨hs.le, hs1⟩) (pow_nonneg hs.le 5)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ Finset.range 5,
    (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ)) _).trans ?_
  rw [gauss_identity m b s]
  calc _ ≤ (|m| + |b|) ^ 5 * s ^ 5 + s ^ 5 * M := add_le_add (e1.trans e2) e3
    _ = ((|m| + |b|) ^ 5 + M) * s ^ 5 := by ring

/-- steps 5 and 6: a normal law has no Taylor form of order 4 with fourth cumulant `≥ c > 0`. -/
theorem not_gauss (m b c C : ℝ) (hc : 0 < c) (μ : Fin 5 → ℝ) (hμ : c ≤ cum4 μ)
    (h : ∀ s : ℝ, ‖Complex.exp (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)) - tay4 μ s‖ ≤
      C * |s| ^ 5) : False := by
  obtain ⟨s₀, K, hs₀, hK⟩ := gauss_taylor m b
  have h1 : ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ‖∑ k ∈ Finset.range 5, coefD μ (gam m b) k * (s : ℂ) ^ k‖ ≤ (C + K) * s ^ 5 := by
    intro s hs hss
    rw [sum_coefD]
    have e1 := h s
    rw [abs_of_pos hs] at e1
    have e2 := hK s hs hss
    calc ‖tay4 μ s - tay4 (gam m b) s‖
        ≤ ‖tay4 μ s - Complex.exp (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ))‖
          + ‖Complex.exp (((m * s : ℝ) : ℂ) * Complex.I - ((b * s ^ 2 / 2 : ℝ) : ℂ)) - tay4 (gam m b) s‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * s ^ 5 + K * s ^ 5 := by
          rw [norm_sub_rev]
          exact add_le_add e1 e2
      _ = (C + K) * s ^ 5 := by ring
  have h2 := eq_of_coefD μ (gam m b) (coeff_zero s₀ hs₀ 5 (coefD μ (gam m b)) (C + K) h1)
  rw [h2, gam, cum4_gauss] at hμ
  linarith

end NGG1

open NGG1 in
/-- **the limit argument** `LimNG`: every continuum limit of level limits with `KapAt` is not Gaussian
(along the test source `g` of the hypothesis). -/
theorem limNG [LamR] : LimNG := by
  intro δ₀ ℓ j δm N₀ Zlev hlev g c C hg hc hK Z hZ
  have hl : ∀ N, N₀ ≤ N → ∃ μ : Fin 5 → ℝ, (∀ k, |μ k| ≤ C) ∧ c ≤ cum4 μ ∧
      ∀ s : ℝ, ‖Zlev N (s • g) - tay4 μ s‖ ≤ C * |s| ^ 5 := fun N hN => by
    obtain ⟨n₀, hn₀⟩ := hK N hN
    exact level_step δ₀ ℓ j N δm (Zlev N) (hlev N hN) g hg c C n₀ hn₀
  obtain ⟨μ, -, hμc, hμ⟩ := cont_step Zlev Z N₀ hZ g hg c C hl
  refine ⟨g, hg, ?_⟩
  rintro ⟨m, b, hmb⟩
  exact not_gauss m b c C hc μ hμc (fun s => by rw [← hmb s]; exact hμ s)

end

end PaperLean

#print axioms PaperLean.limNG
