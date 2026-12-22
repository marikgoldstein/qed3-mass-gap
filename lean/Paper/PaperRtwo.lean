import PaperMain
/-! What the statement `GoalStatement` guarantees and what it does not. No sorry. -/
set_option autoImplicit false
set_option linter.style.haveILetI false
open MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
namespace R2
noncomputable section

/-! ## 1. no junk values: the box functional is the mean of `exp(iΦ)` in a finite measure of positive mass -/

def obs (δ₀ : ℝ) (N n : ℕ) [NeZero n] (f : Source) (ω : HiggsIF.Cfg (ZMod n)) : ℂ :=
  Complex.exp (Complex.I * ((Real.sqrt (eps δ₀ N) ^ 3 * ∑ p : Plaq n, f (centre (eps δ₀ N) p) p.2.1.1 p.2.1.2 * ω.1 p : ℝ) : ℂ))

theorem obs_meas (δ₀ : ℝ) (N n : ℕ) [NeZero n] (f : Source) : Measurable (obs δ₀ N n f) := by
  unfold obs
  refine Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul ?_)))
  exact Finset.measurable_sum _ fun p _ => measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)

theorem obs_norm (δ₀ : ℝ) (N n : ℕ) [NeZero n] (f : Source) (ω : HiggsIF.Cfg (ZMod n)) : ‖obs δ₀ N n f ω‖ = 1 := by
  unfold obs; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem Zbox_eq [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] (f : Source) :
    Zbox δ₀ ℓ δm N n f = HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ) (obs δ₀ N n f) := by
  unfold Zbox
  rw [dite_eq_right (NeZero.ne n), ← boxExpect_eq_torusExp δ₀ ℓ δm hδ N n _ (obs_meas δ₀ N n f) ⟨1, fun ω => (obs_norm δ₀ N n f ω).le⟩]
  rfl

/-- the box functional is a normalised integral over a finite measure with positive mass; the integrand is integrable. -/
theorem Zbox_mean [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] (f : Source) :
    0 < (TorusLibF.muT n (goalCoeffs δ₀ ℓ N δm hδ)).real Set.univ ∧
    Integrable (obs δ₀ N n f) (TorusLibF.muT n (goalCoeffs δ₀ ℓ N δm hδ)) ∧
    Zbox δ₀ ℓ δm N n f = ((TorusLibF.muT n (goalCoeffs δ₀ ℓ N δm hδ)).real Set.univ)⁻¹ • ∫ ω, obs δ₀ N n f ω ∂(TorusLibF.muT n (goalCoeffs δ₀ ℓ N δm hδ)) := by
  have hi := TorusLibF.integrable_of_bdd n (goalCoeffs δ₀ ℓ N δm hδ) _ (obs_meas δ₀ N n f) ⟨1, fun ω => (obs_norm δ₀ N n f ω).le⟩
  exact ⟨TorusLibF.muT_real_pos n _, hi, by rw [Zbox_eq δ₀ ℓ δm hδ, TorusLibF.torusExp_eq n _ _ hi]⟩

theorem Zbox_zero [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) (hn : n ≠ 0) : Zbox δ₀ ℓ δm N n 0 = 1 := by
  haveI : NeZero n := ⟨hn⟩
  rw [Zbox_eq δ₀ ℓ δm hδ]
  have h : obs δ₀ N n (0 : Source) = fun _ => 1 := by funext ω; simp [obs]
  rw [h, TorusLib.torusExp_const]

theorem Zbox_norm_le [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) (f : Source) : ‖Zbox δ₀ ℓ δm N n f‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [Zbox]
  · haveI : NeZero n := ⟨hn⟩
    rw [Zbox_eq δ₀ ℓ δm hδ]
    exact TorusLib.torusExp_norm_le _ n _ 1 (obs_meas δ₀ N n f) fun ω => (obs_norm δ₀ N n f ω).le

/-- the partition function (the denominator) is not 0. -/
theorem partition_ne_zero [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] :
    boxIntegral n (ef ℓ N) (lamf ℓ N) (rhof2 δ₀ ℓ N) δm (fun _ _ _ => 1) ≠ 0 := by
  intro h
  have h1 := Zbox_zero δ₀ ℓ δm hδ N n (NeZero.ne n)
  unfold Zbox ZboxNZ boxExpect at h1
  rw [dite_eq_right (NeZero.ne n), h, div_zero] at h1
  exact zero_ne_one h1

theorem isTest_zero : IsTest (0 : Source) := ⟨contDiff_const, HasCompactSupport.zero, fun x i j => by simp⟩

/-- every level limit and every continuum limit has the value 1 at the source 0, so none of them is the junk functional 0. -/
theorem level_zero [LamR] {δ₀ ℓ : ℝ} (hδ : 0 < δ₀) {δm : ℕ → ℕ → ℝ} {j N : ℕ} (hj : 0 < j) {ZN : Source → ℂ} (h : IsLevelLimit δ₀ ℓ δm j N ZN) : ZN 0 = 1 := by
  obtain ⟨nk, -, hadm, hl⟩ := h
  refine tendsto_nhds_unique (hl 0 isTest_zero) ?_
  refine (tendsto_const_nhds (x := (1 : ℂ))).congr fun k => ?_
  exact (Zbox_zero δ₀ ℓ _ hδ N _ (admissible_ne_zero j N _ hj (hadm k))).symm

theorem continuum_zero [LamR] {δ₀ ℓ : ℝ} (hδ : 0 < δ₀) {δm : ℕ → ℕ → ℝ} {j N₀ : ℕ} (hj : 0 < j) {Zlev : ℕ → Source → ℂ}
    (h : ∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) {Z : Source → ℂ} (hZ : IsContinuumLimit Zlev Z) : Z 0 = 1 := by
  obtain ⟨Nk, hm, hl, -, -⟩ := hZ
  refine tendsto_nhds_unique (hl 0 isTest_zero) ?_
  refine (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_
  filter_upwards [hm.tendsto_atTop.eventually_ge_atTop N₀] with k hk
  exact (level_zero hδ hj (h _ hk)).symm

/-- the set of sources at positive time is not only {0}. -/
theorem sources_nontrivial : ∃ f : Source, IsTest f ∧ PositiveTime f ∧ f ≠ 0 := by
  let c : R3 := fun _ => 5
  let b : ContDiffBump c := ⟨1, 2, one_pos, one_lt_two⟩
  let s : Fin 3 → Fin 3 → ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hs : ∀ i j, s i j = -s j i := by intro i j; fin_cases i <;> fin_cases j <;> simp [s]
  refine ⟨fun x i j => b x * s i j, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact contDiff_pi.2 fun i => contDiff_pi.2 fun j => b.contDiff.mul contDiff_const
  · refine b.hasCompactSupport.mono ?_
    intro x hx hbx
    refine hx ?_
    funext i j; show b x * s i j = 0; rw [hbx, zero_mul]
  · intro x i j; show b x * s i j = -(b x * s j i); rw [hs i j]; ring
  · have h1 : tsupport (fun x i j => b x * s i j : Source) ⊆ tsupport b := by
      refine closure_mono ?_
      intro x hx hbx
      refine hx ?_
      funext i j; show b x * s i j = 0; rw [hbx, zero_mul]
    intro x hx
    have h2 : x ∈ Metric.closedBall c 2 := by have := h1 hx; rwa [b.tsupport_eq] at this
    have h3 : |x 2 - 5| ≤ 2 := by
      have := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)).1 (Metric.mem_closedBall.1 h2) 2
      rwa [Real.dist_eq] at this
    show 0 < x 2
    have := (abs_le.1 h3).1
    linarith
  · intro h
    have h1 := congrFun (congrFun (congrFun h c) 0) 1
    have h2 : b c = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have h3 : b c * s 0 1 = 0 := h1
    rw [h2] at h3
    simp [s] at h3

/-! ## 2. the constant functional 1 (field strength identically 0) satisfies every clause on `Z`, with every rate -/

theorem const_ok (μ : ℝ) (Z : Source → ℂ) (h : ∀ f, IsTest f → Z f = 1) : TimeInvariant Z ∧ TimeContinuous Z ∧ ReflectionPositive Z ∧ Gap μ Z := by
  have key : ∀ (a b : Elt), a.IsPos → b.IsPos → ∀ t : ℝ, SformShift Z t a b = Sbar Z a * Sval Z b := by
    intro a b ha hb t
    unfold SformShift Sbar Sval
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := isTest_theta_B _ (ha i).1
    rw [h _ (isTest_sub_B _ _ (isTest_shift_B t _ (hb j).1) h1), h _ (isTest_neg_A h1), h _ (hb j).1]
    ring
  have hS : ∀ a : Elt, a.IsPos → Sform Z a a = ((‖∑ i, a.c i‖ ^ 2 : ℝ) : ℂ) := by
    intro a ha
    have h2 : Sform Z a a = star (∑ i, a.c i) * ∑ i, a.c i := by
      unfold Sform
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [h _ (isTest_sub_B _ _ (ha j).1 (isTest_theta_B _ (ha i).1)), mul_one]
    rw [h2, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨fun t f hf => ?_, fun f₁ f₂ h1 h2 _ _ => ?_, fun a ha => ?_, fun a b ha hb t _ => ?_⟩
  · rw [h _ (isTest_shift_B t _ hf), h _ hf]
  · refine (continuousOn_const (c := (1 : ℂ))).congr fun t _ => ?_
    exact h _ (isTest_sub_B _ _ (isTest_shift_B t _ h2) (isTest_theta_B _ h1))
  · rw [hS a ha, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩
  · rw [key a b ha hb t, sub_self, norm_zero, hS a ha, hS b hb, Complex.ofReal_re, Complex.ofReal_re]
    have h1 : 0 ≤ Real.exp (-2 * μ * t) * ‖∑ i, a.c i‖ ^ 2 * ‖∑ i, b.c i‖ ^ 2 := by positivity
    simpa using h1

/-! ## 3. everything except the gap holds for EVERY counterterm -/

def Zl [LamR] (δ₀ ℓ : ℝ) (j : ℕ) (δm : ℕ → ℕ → ℝ) : ℕ → Source → ℂ :=
  fun N f => NewLeanTop.fsE δ₀ ℓ j N δm (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f))

/-- the library's existence proof (`hasLimitFunctional_of_paper`), for an arbitrary function `δm`; no bound on `δm`, no gap is used. -/
theorem limitFunctional [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j : ℕ) (hj : 0 < j) (hje : Even j) (δm : ℕ → ℕ → ℝ) :
    HiggsIF.HasLimitFunctional δ₀ 0 (fun _ => 0) (fun N => NewLeanTop.fsE δ₀ ℓ j N δm) := by
  classical
  have H := interface_proved
  have st := fun N => NewLeanTop.fsE_isState δ₀ ℓ hδ j N hj δm
  have cl := fun N => NewLeanTop.fsE_cluster δ₀ ℓ hδ j N hj δm
  have li := fun N => NewLeanTop.fsE_latticeInvariant H δ₀ ℓ hδ j N hj hje δm
  have hsf := H.seminormFacts δ₀ 0 (fun _ => 0) hδ ⟨0, fun r => by simp⟩
  refine H.passageToLimit δ₀ 0 (fun _ => 0) (fun N => Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N))
    (fun N => NewLeanTop.fsE δ₀ ℓ j N δm) (HiggsIF.pairNorm δ₀ 0 (fun _ => 0)) hδ measurable_const
    ⟨0, fun r => by simp⟩ (fun N _ => st N) (fun N _ => li N) ?_ hsf.2.2.1 hsf.2.2.2 ?_
  · intro N _ a k
    rw [iota_tauA_B]
    exact li N _ _ (isBBL_iota_B _ a)
  · intro N hN σ
    have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
    set F : HiggsIF.Cfg ℤ → ℂ :=
      fun x => ((min |HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ x| 2 : ℝ) : ℂ) with hFdef
    have hF : HiggsIF.IsBBL F := isBBL_minPhi_B _ σ
    obtain ⟨n₀, hn₀⟩ := fitsBound_B _ hε σ
    apply le_of_forall_pos_lt_add
    intro η hη
    obtain ⟨n, hn, hadm, hcl'⟩ := cl N {F}
      (by intro G hG; rw [Finset.mem_singleton.1 hG]; exact hF) η hη n₀
    haveI : NeZero n := ⟨admissible_ne_zero _ N n hj hadm⟩
    have hev : Even n := admissible_even _ N n hje hadm
    have h1 := hcl' F (Finset.mem_singleton_self F)
    have hfit := hn₀ n hn
    set c := goalCoeffs δ₀ ℓ N (δm N n) hδ with hc
    set a : HiggsIF.Plaq (ZMod n) → ℝ := fun p => coeffIF_B (HiggsIF.eps δ₀ N) σ (repPlaq_B n p) with ha
    have hPhi : ∀ ω : HiggsIF.Cfg (ZMod n),
        HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ (HiggsIF.per n ω) = ∑ p, a p * ω.1 p :=
      fun ω => Phi_per_eq_B _ hε n σ hfit ω
    have hJ := TorusLib.torusJensen c n (fun ω => F (HiggsIF.per n ω)) (fun _ => 0) a
      (hF.measurable.comp (measurable_per_B n)) measurable_const
      ⟨2, fun ω => ⟨by
        simp only [hFdef]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (by norm_num))]
        exact min_le_right _ _, by simp⟩⟩
      (fun ω => by
        simp only [hFdef, sub_zero]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (by norm_num)), ← hPhi]
        exact min_le_left _ _)
    rw [TorusLib.torusExp_const, sub_zero] at hJ
    have hTE := H.torusEstimate c δ₀ 0 (fun _ => 0) hδ measurable_const ⟨0, fun r => by simp⟩ σ N hN n hev hfit
    have hfun : (fun ω : HiggsIF.Cfg (ZMod n) => (HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ (HiggsIF.per n ω)) ^ 2)
        = fun ω => (∑ p, a p * ω.1 p) ^ 2 := by
      funext ω; rw [hPhi]
    rw [hfun] at hTE
    set Tn := HiggsIF.torusExp (ZMod n) c (fun ω => F (HiggsIF.per n ω))
    have t : ‖NewLeanTop.fsE δ₀ ℓ j N δm F‖ ≤ ‖Tn‖ + ‖Tn - NewLeanTop.fsE δ₀ ℓ j N δm F‖ := by
      have := norm_sub_le Tn (Tn - NewLeanTop.fsE δ₀ ℓ j N δm F)
      rwa [sub_sub_cancel] at this
    have hre := Complex.re_le_norm (NewLeanTop.fsE δ₀ ℓ j N δm F)
    linarith

/-- for every `δ₀ > 0`, every `ℓ`, every even `j > 0` and EVERY function `δm`: level limits exist at all `N`, a continuum limit exists, and every continuum limit is reflection positive. -/
theorem free_part [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j : ℕ) (hj : 0 < j) (hje : Even j) (δm : ℕ → ℕ → ℝ) :
    (∀ N, IsLevelLimit δ₀ ℓ δm j N (Zl δ₀ ℓ j δm N)) ∧ (∃ Z, IsContinuumLimit (Zl δ₀ ℓ j δm) Z) ∧
      ∀ Z, IsContinuumLimit (Zl δ₀ ℓ j δm) Z → ReflectionPositive Z := by
  have st := fun N => NewLeanTop.fsE_isState δ₀ ℓ hδ j N hj δm
  have cl := fun N => NewLeanTop.fsE_cluster δ₀ ℓ hδ j N hj δm
  exact ⟨fun N => levelLimit_of_fineState interface_proved δ₀ ℓ hδ δm j N hj hje _ (st N) (cl N),
    continuumLimit_exists δ₀ 0 _ (limitFunctional δ₀ ℓ hδ j hj hje δm), fun Z hZ =>
    NewLeanTop.rp_E δ₀ hδ 0 _ (fun N => NewLeanTop.fsE δ₀ ℓ j N δm) (fun N _ => st N)
      (fun N _ a ha => NewLeanTop.levelRP_E δ₀ ℓ hδ j N hj hje δm _ (cl N) 0 (Or.inl rfl) a ha) Z hZ⟩

/-! ## 4. the counterterm is not tied to anything: a counterterm of the size `C 5⁻ᴺ` for which the smeared field strength tends to 0 proves the statement -/

theorem goal_of_vanishing [LamR] (δbar : ℝ) (h0 : 0 < δbar) (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ))
    (H : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∃ (C : ℝ) (δm : ℕ → ℕ → ℝ), (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∀ f, IsTest f → ∀ η : ℝ, 0 < η → ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → Admissible 2 N n → ‖Zbox δ₀ ℓ (δm N n) N n f - 1‖ ≤ η) :
    GoalStatement := by
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨ℓmin, Hℓ⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨C, δm, hC, hV⟩ := Hℓ ℓ hℓ
  obtain ⟨fa, fb, fc⟩ := free_part δ₀ ℓ hδ 2 two_pos even_two δm
  refine ⟨0, 2, C, 1, δm, two_pos, even_two, one_pos, hC, Zl δ₀ ℓ 2 δm, fun N _ => fa N, fb, fun Z hZ => ⟨fc Z hZ, ?_⟩⟩
  refine (const_ok (1 / δ₀) Z fun f hf => ?_).2.2.2
  obtain ⟨Nk, hm, hl, -, -⟩ := hZ
  have hlev : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ‖Zl δ₀ ℓ 2 δm N f - 1‖ ≤ η := by
    intro η hη
    obtain ⟨N₁, hN⟩ := hV f hf η hη
    filter_upwards [eventually_ge_atTop N₁] with N hN1
    obtain ⟨n₁, hn⟩ := hN N hN1
    obtain ⟨nk, hnk, hadm, hlk⟩ := fa N
    refine le_of_tendsto ((hlk f hf).sub_const 1).norm ?_
    filter_upwards [hnk.eventually_ge_atTop n₁] with k hk
    exact hn _ hk (hadm k)
  have h2 : ‖Z f - 1‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    rw [zero_add]
    exact le_of_tendsto ((hl f hf).sub_const 1).norm (hm.tendsto_atTop.eventually (hlev η hη))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-! ## 5. a mistuned counterterm of the allowed size, and what the estimates of the proof give for it

The lattice weights of the level `N' + k` at `ℓ`, with the counterterm `dm' + 4 λ (ρ₀² - ρ₀'²)`, are a constant times the weights of the level `N'` at `ℓ + k (log 5)/2`, with the counterterm `dm'`. -/

/-- the parameter `ℓ` seen `k` levels earlier (the paper's `ℓ_{N-k}`). -/
def lv (ℓ : ℝ) (k : ℕ) : ℝ := ℓ + k * (Real.log 5 / 2)

theorem exp_lv (ℓ : ℝ) (k : ℕ) : Real.exp (-2 * lv ℓ k) = Real.exp (-2 * ℓ) / 5 ^ k := by
  unfold lv
  rw [show -2 * (ℓ + k * (Real.log 5 / 2)) = -2 * ℓ - k * Real.log 5 by ring, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem ef_lv (ℓ : ℝ) (N' k : ℕ) : ef (lv ℓ k) N' = ef ℓ (N' + k) := by
  have h1 : 0 < ef (lv ℓ k) N' := by unfold ef; positivity
  have h2 : 0 < ef ℓ (N' + k) := by unfold ef; positivity
  have h : ef (lv ℓ k) N' ^ 2 = ef ℓ (N' + k) ^ 2 := by
    rw [PaperLean.ef_sq, PaperLean.ef_sq, exp_lv, div_div, pow_add, mul_comm ((5 : ℝ) ^ k)]
  exact (pow_left_inj₀ h1.le h2.le two_ne_zero).1 h

theorem lamf_lv [LamR] (ℓ : ℝ) (N' k : ℕ) : lamf (lv ℓ k) N' = lamf ℓ (N' + k) := by rw [PaperLean.lamf_eq, PaperLean.lamf_eq, ef_lv]

/-- the mistuned counterterm. -/
def bad [LamR] (δ₀ ℓ : ℝ) (N' k : ℕ) (dm' : ℝ) : ℝ := dm' + 4 * lamf ℓ (N' + k) * (rhof2 δ₀ ℓ (N' + k) - rhof2 δ₀ (lv ℓ k) N')

theorem siteWeight_tune (lam a b dm' r : ℝ) :
    siteWeight lam a (dm' + 4 * lam * (a - b)) r = Real.exp (lam * (b ^ 2 - a ^ 2)) * siteWeight lam b dm' r := by
  unfold siteWeight
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

theorem weight_tune (n : ℕ) [NeZero n] (e lam a b dm' : ℝ) (ρ : Site n → ℝ) (B : Bond n → ℝ) (m : Plaq n → ℤ) :
    weight n e lam a (dm' + 4 * lam * (a - b)) ρ B m = Real.exp (lam * (b ^ 2 - a ^ 2)) ^ Fintype.card (Site n) * weight n e lam b dm' ρ B m := by
  unfold weight
  have h : ∏ x : Site n, siteWeight lam a (dm' + 4 * lam * (a - b)) (ρ x) = Real.exp (lam * (b ^ 2 - a ^ 2)) ^ Fintype.card (Site n) * ∏ x : Site n, siteWeight lam b dm' (ρ x) := by
    simp_rw [siteWeight_tune]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [h]; ring

theorem boxIntegral_tune (n : ℕ) [NeZero n] (e lam a b dm' : ℝ) (F : (Site n → ℝ) → (Bond n → ℝ) → (Plaq n → ℤ) → ℂ) :
    boxIntegral n e lam a (dm' + 4 * lam * (a - b)) F = ((Real.exp (lam * (b ^ 2 - a ^ 2)) ^ Fintype.card (Site n) : ℝ) : ℂ) * boxIntegral n e lam b dm' F := by
  unfold boxIntegral
  rw [← integral_const_mul]
  congr 1; funext ρ
  rw [← integral_const_mul]
  congr 1; funext B
  rw [← tsum_mul_left]
  congr 1; funext m
  by_cases hm : m ∈ {m : Plaq n → ℤ | ∀ x, dm m x = 0}
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, weight_tune]; push_cast; ring
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]

/-- **the two lattice models are the same measure**: level `N' + k`, `ℓ`, mistuned counterterm, and level `N'`, `ℓ + k (log 5)/2`, counterterm `dm'`. -/
theorem boxExpect_tune [LamR] (δ₀ ℓ dm' : ℝ) (N' k n : ℕ) [NeZero n] (F : (Site n → ℝ) → (Bond n → ℝ) → (Plaq n → ℤ) → ℂ) :
    boxExpect n (ef ℓ (N' + k)) (lamf ℓ (N' + k)) (rhof2 δ₀ ℓ (N' + k)) (bad δ₀ ℓ N' k dm') F =
      boxExpect n (ef (lv ℓ k) N') (lamf (lv ℓ k) N') (rhof2 δ₀ (lv ℓ k) N') dm' F := by
  unfold boxExpect bad
  rw [boxIntegral_tune, boxIntegral_tune, ef_lv, lamf_lv]
  exact mul_div_mul_left _ _ (by exact_mod_cast (pow_pos (Real.exp_pos _) _).ne')

/-- the mistuned counterterm has the size that `GoalStatement` allows, when `k ≤ N'`. -/
theorem bad_le [LamR] (δ₀ ℓ C₁ dm' : ℝ) (N' k : ℕ) (hk : k ≤ N') (h : |dm'| ≤ C₁ * Real.exp (-2 * lv ℓ k) / 5 ^ N') :
    |bad δ₀ ℓ N' k dm'| ≤ (C₁ * Real.exp (-2 * ℓ) + 8 * lamR * δ₀ ^ 2) / 5 ^ (N' + k) := by
  have e1 : 4 * lamf ℓ (N' + k) * rhof2 δ₀ ℓ (N' + k) = 4 * lamR * δ₀ ^ 2 * (1 / 5 ^ (N' + k)) * (1 / 5 ^ (N' + k)) := by
    unfold lamf rhof2
    rw [show -2 * ℓ = -(2 * ℓ) by ring, Real.exp_neg]
    have := (Real.exp_pos (2 * ℓ)).ne'
    field_simp
  have e2 : 4 * lamf ℓ (N' + k) * rhof2 δ₀ (lv ℓ k) N' = 4 * lamR * δ₀ ^ 2 * (1 / 5 ^ N') * (1 / 5 ^ N') := by
    rw [← lamf_lv]
    unfold lamf rhof2
    rw [show -2 * lv ℓ k = -(2 * lv ℓ k) by ring, Real.exp_neg]
    have := (Real.exp_pos (2 * lv ℓ k)).ne'
    field_simp
  have p1 : (0 : ℝ) < 1 / 5 ^ (N' + k) := by positivity
  have p2 : (1 : ℝ) / 5 ^ (N' + k) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have p3 : (1 / 5 ^ N' : ℝ) * (1 / 5 ^ N') ≤ 1 / 5 ^ (N' + k) := by
    rw [div_mul_div_comm, one_mul, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have e3 : C₁ * Real.exp (-2 * lv ℓ k) / 5 ^ N' = C₁ * Real.exp (-2 * ℓ) * (1 / 5 ^ (N' + k)) := by
    rw [exp_lv, pow_add]; field_simp
  rw [e3] at h
  unfold bad
  rw [mul_sub, e1, e2]
  have h0 : 0 ≤ 4 * lamR * δ₀ ^ 2 := by positivity
  have q1 : 0 ≤ 4 * lamR * δ₀ ^ 2 * (1 / 5 ^ (N' + k)) * (1 / 5 ^ (N' + k)) := by positivity
  have q2 : 4 * lamR * δ₀ ^ 2 * (1 / 5 ^ (N' + k)) * (1 / 5 ^ (N' + k)) ≤ 4 * lamR * δ₀ ^ 2 * (1 / 5 ^ (N' + k)) :=
    mul_le_of_le_one_right (by positivity) p2
  have q3 : 0 ≤ 4 * lamR * δ₀ ^ 2 * (1 / 5 ^ N') * (1 / 5 ^ N') := by positivity
  have q4 : 4 * lamR * δ₀ ^ 2 * (1 / 5 ^ N') * (1 / 5 ^ N') ≤ 4 * lamR * δ₀ ^ 2 * (1 / 5 ^ (N' + k)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left p3 h0
  have h5 := abs_le.1 h
  rw [show (C₁ * Real.exp (-2 * ℓ) + 8 * lamR * δ₀ ^ 2) / 5 ^ (N' + k) = C₁ * Real.exp (-2 * ℓ) * (1 / 5 ^ (N' + k)) + 2 * (4 * lamR * δ₀ ^ 2 * (1 / 5 ^ (N' + k))) by ring]
  exact abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩

/-! ### the gap of the lattice model at one level -/

/-- the inner clause of `ShipMain.UniformLatticeGap` at one level `N`, for the counterterm `dm` (a function of the side) and the rate `m` per cube of `5^N` sites. -/
def GapAt [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j N : ℕ) (dm : ℕ → ℝ) (m : ℝ) : Prop :=
  ∀ F : HiggsIF.Cfg ℤ → ℂ, HiggsIF.IsBBL F → PR31CC.CurvComb F → NewLeanP5.IsPosTime F →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 0 < q → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], j ∣ M → M₁ ≤ M →
      ‖NewLeanGen.torusCov (NewLeanP5.cf δ₀ ℓ hδ N (dm (M * 5 ^ N))) (M * 5 ^ N) (NewLeanGen.Theta0 F)
        (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F)‖ ≤ K * Real.exp (-m * ((q : ℝ) * j - 1))

theorem curv_indep {F : HiggsIF.Cfg ℤ → ℂ} (hF : PR31CC.CurvComb F) {ω ω' : HiggsIF.Cfg ℤ} (h : ω.1 = ω'.1) : F ω = F ω' := by
  obtain ⟨k, z, P, c, rfl⟩ := hF
  simp [PR31CC.curvChar, h]

theorem torusExp_tune [LamR] (δ₀ ℓ dm' : ℝ) (hδ : 0 < δ₀) (N' k n : ℕ) [NeZero n] (G : HiggsIF.Cfg (ZMod n) → ℂ) (hG : Measurable G)
    (hb : ∃ C : ℝ, ∀ ω, ‖G ω‖ ≤ C) (hi : ∀ a y y', G (a, y) = G (a, y')) :
    HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ (N' + k) (bad δ₀ ℓ N' k dm') hδ) G = HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ (lv ℓ k) N' dm' hδ) G := by
  rw [← boxExpect_eq_torusExp δ₀ ℓ _ hδ (N' + k) n G hG hb, ← boxExpect_eq_torusExp δ₀ (lv ℓ k) _ hδ N' n G hG hb, boxExpect_tune]
  congr 1; funext ρ B m
  rw [ef_lv]; exact hi _ _ _

theorem torusCov_tune [LamR] (δ₀ ℓ dm' : ℝ) (hδ : 0 < δ₀) (N' k n : ℕ) [NeZero n] (F : HiggsIF.Cfg ℤ → ℂ) (hF : HiggsIF.IsBBL F) (hC : PR31CC.CurvComb F) (s : ℤ) :
    NewLeanGen.torusCov (NewLeanP5.cf δ₀ ℓ hδ (N' + k) (bad δ₀ ℓ N' k dm')) n (NewLeanGen.Theta0 F) (NewLeanGen.tauF s F) =
      NewLeanGen.torusCov (NewLeanP5.cf δ₀ (lv ℓ k) hδ N' dm') n (NewLeanGen.Theta0 F) (NewLeanGen.tauF s F) := by
  obtain ⟨C, hCb⟩ := hF.bounded
  have m1 : Measurable fun ω => NewLeanGen.Theta0 F (HiggsIF.per n ω) := (NewLeanP5.measurable_Theta0_P4 hF.measurable).comp (measurable_per_B n)
  have m2 : Measurable fun ω => NewLeanGen.tauF s F (HiggsIF.per n ω) := (NewLeanP5.measurable_tauF_P4 _ hF.measurable).comp (measurable_per_B n)
  have b1 : ∀ ω : HiggsIF.Cfg ℤ, ‖NewLeanGen.Theta0 F ω‖ ≤ C := fun ω => by
    show ‖star (F (HiggsIF.pull NewLeanGen.R0 ω))‖ ≤ C
    rw [norm_star]; exact hCb _
  have b2 : ∀ ω : HiggsIF.Cfg ℤ, ‖NewLeanGen.tauF s F ω‖ ≤ C := fun ω => hCb _
  have i1 : ∀ a y y', NewLeanGen.Theta0 F (HiggsIF.per n (a, y)) = NewLeanGen.Theta0 F (HiggsIF.per n (a, y')) := fun a y y' =>
    congrArg star (curv_indep hC rfl)
  have i2 : ∀ a y y', NewLeanGen.tauF s F (HiggsIF.per n (a, y)) = NewLeanGen.tauF s F (HiggsIF.per n (a, y')) := fun a y y' => curv_indep hC rfl
  unfold NewLeanGen.torusCov
  rw [torusExp_tune δ₀ ℓ dm' hδ N' k n (fun ω => NewLeanGen.Theta0 F (HiggsIF.per n ω) * NewLeanGen.tauF s F (HiggsIF.per n ω)) (m1.mul m2) ⟨C * C, fun ω => by
      rw [norm_mul]; exact mul_le_mul (b1 _) (b2 _) (norm_nonneg _) ((norm_nonneg _).trans (b1 (HiggsIF.per n ω)))⟩ (fun a y y' => by rw [i1 a y y', i2 a y y']),
    torusExp_tune δ₀ ℓ dm' hδ N' k n (fun ω => NewLeanGen.Theta0 F (HiggsIF.per n ω)) m1 ⟨C, fun ω => b1 _⟩ i1, torusExp_tune δ₀ ℓ dm' hδ N' k n (fun ω => NewLeanGen.tauF s F (HiggsIF.per n ω)) m2 ⟨C, fun ω => b2 _⟩ i2]

/-- the gap at the level `N'`, `ℓ + k (log 5)/2`, with rate `m`, is a gap of the mistuned model at the level `N' + k`, `ℓ`, with the rate `m 5^k`. -/
theorem gapAt_tune [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j N' k : ℕ) (dm' : ℕ → ℝ) (m μ : ℝ) (hm : 0 < m) (hμ : μ ≤ m * 5 ^ k) (hj : 0 < j)
    (h : GapAt δ₀ hδ (lv ℓ k) j N' dm' m) : GapAt δ₀ hδ ℓ j (N' + k) (fun n => bad δ₀ ℓ N' k (dm' n)) μ := by
  intro F hF hC hP
  obtain ⟨K, hK, H⟩ := h F hF hC hP
  refine ⟨K, hK, fun q hq => ?_⟩
  obtain ⟨M₁, HM⟩ := H (q * 5 ^ k) (by positivity)
  refine ⟨M₁, fun M _ hjM hM => ?_⟩
  haveI : NeZero (M * 5 ^ k) := ⟨mul_ne_zero (NeZero.ne M) (by positivity)⟩
  have h1 := HM (M * 5 ^ k) (hjM.mul_right _) (hM.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  rw [torusCov_tune δ₀ ℓ _ hδ N' k _ F hF hC]
  have tr : ∀ (n n' : ℕ) [NeZero n] [NeZero n'] (s s' : ℕ), n = n' → s = s' →
      ‖NewLeanGen.torusCov (NewLeanP5.cf δ₀ (lv ℓ k) hδ N' (dm' n)) n (NewLeanGen.Theta0 F) (NewLeanGen.tauF (s : ℤ) F)‖ =
      ‖NewLeanGen.torusCov (NewLeanP5.cf δ₀ (lv ℓ k) hδ N' (dm' n')) n' (NewLeanGen.Theta0 F) (NewLeanGen.tauF (s' : ℤ) F)‖ := by
    intro n n' _ _ s s' h1 h2; subst h1; subst h2; rfl
  have a1 : M * 5 ^ (N' + k) = M * 5 ^ k * 5 ^ N' := by rw [pow_add]; ring
  have a2 : q * j * 5 ^ (N' + k) = q * 5 ^ k * j * 5 ^ N' := by rw [pow_add]; ring
  rw [tr _ _ _ _ a1 a2]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith))
  have c1 : (1 : ℝ) ≤ 5 ^ k := one_le_pow₀ (by norm_num)
  have c2 : (1 : ℝ) ≤ (q : ℝ) * j := by exact_mod_cast Nat.mul_pos hq hj
  push_cast
  have c3 : μ * ((q : ℝ) * j - 1) ≤ m * 5 ^ k * ((q : ℝ) * j - 1) := mul_le_mul_of_nonneg_right hμ (by linarith)
  have c4 : m ≤ m * 5 ^ k := le_mul_of_one_le_right hm.le c1
  nlinarith

/-- what the proof of the main theorem gives before it is weakened to `GoalStatement`: a rate that does not depend on `ℓ` and on `N`, for all `N ≥ 1`, with a counterterm of the size `C₁ e₀²` (assembly file, `massGap`: `N₀ = 1`, `C = 2 Cw e^(-2ℓ)`). -/
def Uniform [LamR] (δbar : ℝ) : Prop := ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∃ (j : ℕ) (m C₁ ℓmin : ℝ), 0 < j ∧ Even j ∧ 0 < m ∧
  ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∀ N : ℕ, 1 ≤ N → ∃ dm : ℕ → ℝ, (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ GapAt δ₀ hδ ℓ j N dm m

/-- one pair `δ₀, ℓ`: there is a counterterm of the allowed size for which the lattice model has every rate `μ` from some level on. -/
theorem point [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (j : ℕ) (hj : 0 < j) (m C₁ ℓmin : ℝ) (hm : 0 < m)
    (H : ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∀ N : ℕ, 1 ≤ N → ∃ dm : ℕ → ℝ, (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ GapAt δ₀ hδ ℓ j N dm m)
    (ℓ : ℝ) (hℓ : ℓmin ≤ ℓ) :
    ∃ (C : ℝ) (δm : ℕ → ℕ → ℝ), (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ ∀ μ : ℝ, ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → GapAt δ₀ hδ ℓ j N (δm N) μ := by
  have hl : ∀ k : ℕ, ℓmin ≤ lv ℓ k := fun k => hℓ.trans (by unfold lv; have := Real.log_pos (by norm_num : (1 : ℝ) < 5); have : 0 ≤ (k : ℝ) * (Real.log 5 / 2) := by positivity
                                                            linarith)
  have hC : 0 ≤ C₁ := by
    obtain ⟨dm, h1, -⟩ := H ℓ hℓ 1 le_rfl
    have h2 := (abs_nonneg _).trans (h1 0)
    by_contra h
    have : C₁ * Real.exp (-2 * ℓ) / 5 ^ 1 < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos _)) (by norm_num)
    linarith
  have h' : ∀ N : ℕ, ∃ dm : ℕ → ℝ, (∀ n, |dm n| ≤ (C₁ * Real.exp (-2 * ℓ) + 8 * lamR * δ₀ ^ 2) / 5 ^ N) ∧ ∀ μ : ℝ, 1 ≤ N → μ ≤ m * 5 ^ (N / 2) → GapAt δ₀ hδ ℓ j N dm μ := by
    intro N
    by_cases hN : 1 ≤ N
    · obtain ⟨N', hN'⟩ : ∃ N', N = N' + N / 2 := ⟨N - N / 2, by omega⟩
      obtain ⟨dm, h1, h2⟩ := H (lv ℓ (N / 2)) (hl _) N' (by omega)
      have hkN : N / 2 ≤ N' := by omega
      generalize N / 2 = k at *
      subst hN'
      exact ⟨fun n => bad δ₀ ℓ N' k (dm n), fun n => bad_le δ₀ ℓ C₁ _ N' k hkN (h1 n), fun μ _ hμ => gapAt_tune δ₀ hδ ℓ j N' k dm m μ hm hμ hj h2⟩
    · exact ⟨fun _ => 0, fun n => by rw [abs_zero]; positivity, fun μ h => absurd h hN⟩
  choose δm h1 h2 using h'
  refine ⟨_, δm, h1, fun μ => ?_⟩
  have ht : Tendsto (fun N : ℕ => m * (5 : ℝ) ^ (N / 2)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5)).comp (Nat.tendsto_div_const_atTop two_ne_zero)).const_mul_atTop hm
  obtain ⟨N₁, hN⟩ := eventually_atTop.1 (ht.eventually_ge_atTop μ)
  exact ⟨max N₁ 1, fun N h => h2 N μ ((le_max_right _ _).trans h) (hN N ((le_max_left _ _).trans h))⟩

/-- **the statement with an INFINITE mass**: from the uniform estimates, a counterterm of the allowed size for which every continuum limit has the gap `μ` for EVERY `μ`. In particular `GoalStatement` holds with this counterterm. -/
theorem infinite_mass [LamR] (δbar : ℝ) (h0 : 0 < δbar) (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ)) (H : Uniform δbar) :
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∃ (j : ℕ) (C : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ ∃ Zlev : ℕ → Source → ℂ, (∀ N, IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z, IsContinuumLimit Zlev Z) ∧ ∀ Z, IsContinuumLimit Zlev Z → ReflectionPositive Z ∧ ∀ μ : ℝ, 0 < μ → Gap μ Z := by
  have g1 : ∀ δ₀ : ℝ, ∃ (j : ℕ) (ℓmin : ℝ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → 0 < j ∧ Even j ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ →
      ∃ (C : ℝ) (δm : ℕ → ℕ → ℝ), (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ ∀ μ : ℝ, ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → GapAt δ₀ hδ ℓ j N (δm N) μ := fun δ₀ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar then by
      obtain ⟨j, m, C₁, ℓmin, a1, a2, a3, a4⟩ := H δ₀ hr.1 hr.2
      exact ⟨j, ℓmin, fun hδ _ => ⟨a1, a2, point δ₀ hδ j a1 m C₁ ℓmin a3 a4⟩⟩
    else ⟨0, 0, fun hδ hle => absurd ⟨hδ, hle⟩ hr⟩
  choose j ℓmin hjℓ using g1
  have g2 : ∀ δ₀ ℓ : ℝ, ∃ (C : ℝ) (δm : ℕ → ℕ → ℝ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ →
      (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ ∀ μ : ℝ, ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → GapAt δ₀ hδ ℓ (j δ₀) N (δm N) μ := fun δ₀ ℓ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar ∧ ℓmin δ₀ ≤ ℓ then by
      obtain ⟨C, δm, b1, b2⟩ := (hjℓ δ₀ hr.1 hr.2.1).2.2 ℓ hr.2.2
      exact ⟨C, δm, fun _ _ _ => ⟨b1, b2⟩⟩
    else ⟨0, fun _ _ => 0, fun hδ hle hℓ => absurd ⟨hδ, hle, hℓ⟩ hr⟩
  choose C δm hP using g2
  have gap : ∀ μ : ℝ, 0 < μ → ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ → ∀ Z, IsContinuumLimit (Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) Z → Gap μ Z := by
    intro μ hμ
    have g3 : ∀ δ₀ ℓ : ℝ, ∃ N₁ : ℕ, ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ → ∀ N, N₁ ≤ N → GapAt δ₀ hδ ℓ (j δ₀) N (δm δ₀ ℓ N) (μ * δ₀) := fun δ₀ ℓ =>
      if hr : 0 < δ₀ ∧ δ₀ ≤ δbar ∧ ℓmin δ₀ ≤ ℓ then by
        obtain ⟨N₁, h⟩ := (hP δ₀ ℓ hr.1 hr.2.1 hr.2.2).2 (μ * δ₀)
        exact ⟨N₁, fun _ _ _ => h⟩
      else ⟨0, fun hδ hle hℓ => absurd ⟨hδ, hle, hℓ⟩ hr⟩
    choose N₀ hN₀ using g3
    let D : PaperData := { δbar := δbar, ℓmin := ℓmin, N₀ := N₀, j := j, C := C, m := fun δ₀ _ => μ * δ₀, δm := δm, ω := fun δ₀ ℓ N => NewLeanTop.fsE δ₀ ℓ (j δ₀) N (δm δ₀ ℓ) }
    have P4 : PaperFour D :=
      { regime := ⟨h0, h1, fun δ₀ hδ hle => ⟨(hjℓ δ₀ hδ hle).1, (hjℓ δ₀ hδ hle).2.1⟩⟩
        counterterm := fun δ₀ ℓ hδ hle hℓ => (hP δ₀ ℓ hδ hle hℓ).1
        fineState := fun δ₀ ℓ hδ hle _ N _ => ⟨NewLeanTop.fsE_isState δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ),
          NewLeanTop.fsE_latticeInvariant interface_proved δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ),
          NewLeanTop.fsE_cluster δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ)⟩
        reflectionPositive := fun δ₀ ℓ hδ hle _ Z hZ => (free_part δ₀ ℓ hδ (j δ₀) (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ)).2.2 Z hZ }
    have hc : ∀ (δ₀ ℓ : ℝ), 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → FineClustering D δ₀ ℓ := by
      intro δ₀ ℓ hδ hle hℓ
      refine _root_.EG13T1.fineClustering_of_D3PosAtCC D δ₀ ℓ hδ (ShipMain.plainFamily δ₀ hδ (j δ₀) (fun _ => N₀ δ₀ ℓ) (fun _ _ => 0) (fun _ => δm δ₀ ℓ))
        (hjℓ δ₀ hδ hle).1 (μ * δ₀) (mul_pos hμ hδ) ?_ rfl rfl rfl (fun _ => rfl)
      intro N hN F hF hCl hPos
      obtain ⟨K, hK, h⟩ := hN₀ δ₀ ℓ hδ hle hℓ N hN F hF hCl hPos
      refine ⟨K, hK, fun q hq => ?_⟩
      obtain ⟨M₁, hM⟩ := h q hq
      exact ⟨M₁, fun M _ a1 a2 _ => hM M a1 a2⟩
    intro δ₀ ℓ hδ hle hℓ Z hZ
    have := (gap_of_fineClustering interface_proved P4 hc δ₀ ℓ hδ hle hℓ).2 Z hZ
    have e : D.m δ₀ ℓ / δ₀ = μ := mul_div_cancel_right₀ μ hδ.ne'
    rwa [e] at this
  refine fun δ₀ hδ hle => ⟨ℓmin δ₀, fun ℓ hℓ => ?_⟩
  obtain ⟨fa, fb, fc⟩ := free_part δ₀ ℓ hδ (j δ₀) (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ)
  exact ⟨j δ₀, C δ₀ ℓ, δm δ₀ ℓ, (hjℓ δ₀ hδ hle).1, (hjℓ δ₀ hδ hle).2.1, (hP δ₀ ℓ hδ hle hℓ).1, Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ), fa, fb,
    fun Z hZ => ⟨fc Z hZ, fun μ hμ => gap μ hμ δ₀ ℓ hδ hle hℓ Z hZ⟩⟩

/-- a functional with every rate factorises over the time 0: `S(Θa·a) = |S(a)|²`, no correlation across any time slice. -/
theorem factor {Z : Source → ℂ} (hT : TimeContinuous Z) (hg : ∀ μ : ℝ, 0 < μ → Gap μ Z) (f g : Source) (hf : IsTest f) (hf' : PositiveTime f) (hg1 : IsTest g) (hg' : PositiveTime g) :
    Z (g - θ f) = Z (-(θ f)) * Z g := by
  let a : Elt := ⟨1, fun _ => 1, fun _ => f⟩
  let b : Elt := ⟨1, fun _ => 1, fun _ => g⟩
  have ha : a.IsPos := fun _ => ⟨hf, hf'⟩
  have hb : b.IsPos := fun _ => ⟨hg1, hg'⟩
  have hpos : ∀ t : ℝ, 0 < t → Z (shift t g - θ f) = Z (-(θ f)) * Z g := by
    intro t ht
    set A : ℝ := (Sform Z a a).re * (Sform Z b b).re
    have hle : ∀ μ : ℝ, 0 < μ → ‖SformShift Z t a b - Sbar Z a * Sval Z b‖ ^ 2 ≤ Real.exp (-2 * μ * t) * A := fun μ hμ => by
      have := hg μ hμ a b ha hb t ht.le
      rwa [mul_assoc] at this
    have hlim : Tendsto (fun μ : ℝ => Real.exp (-2 * μ * t) * A) atTop (𝓝 (0 * A)) := by
      refine Tendsto.mul_const A (Real.tendsto_exp_atBot.comp ?_)
      have : Tendsto (fun μ : ℝ => -((2 * t) * μ)) atTop atBot := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith))
      refine this.congr fun μ => by ring
    have h2 : ‖SformShift Z t a b - Sbar Z a * Sval Z b‖ ^ 2 ≤ 0 * A := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hle)
    have h3 : SformShift Z t a b - Sbar Z a * Sval Z b = 0 := by
      rw [zero_mul] at h2
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (by positivity)))
    have h4 : SformShift Z t a b = Z (shift t g - θ f) := by simp [SformShift, a, b]
    have h5 : Sbar Z a * Sval Z b = Z (-(θ f)) * Z g := by simp [Sbar, Sval, a, b]
    rw [← h4, ← h5]; exact sub_eq_zero.1 h3
  have hc := hT f g hf hg1 hf' hg' 0 Set.self_mem_Ici
  have hs : shift 0 g = g := by funext x; simp [shift]
  have h6 : Tendsto (fun t : ℝ => Z (shift t g - θ f)) (𝓝[>] 0) (𝓝 (Z (shift 0 g - θ f))) := hc.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  rw [hs] at h6
  refine tendsto_nhds_unique h6 ?_
  refine (tendsto_const_nhds (x := Z (-(θ f)) * Z g)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hpos t ht).symm


/-- for all finite sums `a` at positive times: `S(Θa·a) = S(Θa) S(a)`; so the Hilbert space of the reconstruction is one-dimensional and "mass gap" is a statement about the zero space. -/
theorem factor_elt {Z : Source → ℂ} (hT : TimeContinuous Z) (hg : ∀ μ : ℝ, 0 < μ → Gap μ Z) (a : Elt) (ha : a.IsPos) : Sform Z a a = Sbar Z a * Sval Z a := by
  unfold Sform Sbar Sval
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [factor hT hg _ _ (ha i).1 (ha i).2 (ha j).1 (ha j).2]
  ring

/-! ## 6. the same without any extra hypothesis: the proof of the main theorem gives the uniform estimate -/

/-- the inner clause of `PaperLean.UnitScale` at one level. -/
def US [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j N : ℕ) (dm : ℕ → ℝ) (M₀ : ℕ) (μ Λ Kd ν κ' Cq κ₀ η τ : ℝ) : Prop :=
    ∀ F : HiggsIF.Cfg ℤ → ℂ, HiggsIF.IsBBL F → PR31CC.CurvComb F → NewLeanP5.IsPosTime F →
      ∃ (cm : Fin 2 → ℝ) (v s : ℕ), ∀ q : ℕ, s < q * j → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], j ∣ M → M₁ ≤ M → M₀ ≤ M →
        ∃ (K : PaperLean.Comps M) (E : PaperLean.Expo K), E.Conv ∧ E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm ∧
          (∀ i, (K.box i).card ≤ v) ∧ (∀ z ∈ K.box 0, ∀ y ∈ K.box 1, q * j ≤ NewLeanP5.dT z y + s) ∧
          ShipMain.torusMean δ₀ hδ ℓ N M (dm (M * 5 ^ N)) (NewLeanGen.Theta0 F) =
            (∑ σ ∈ K.fam {0}, E.intStr σ) / ∑ σ ∈ K.fam ∅, E.intStr σ ∧
          ShipMain.torusMean δ₀ hδ ℓ N M (dm (M * 5 ^ N)) (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F) =
            (∑ σ ∈ K.fam {1}, E.intStr σ) / ∑ σ ∈ K.fam ∅, E.intStr σ ∧
          ShipMain.torusMean δ₀ hδ ℓ N M (dm (M * 5 ^ N))
              (fun ω => NewLeanGen.Theta0 F ω * NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F ω) =
            (∑ σ ∈ K.fam Finset.univ, E.intStr σ) / ∑ σ ∈ K.fam ∅, E.intStr σ

open PaperLean ShipGas NewLeanP5 Finset Matrix in
/-- `gasExpansion_of_unitScale` and `uniform_lattice_gap_of_gas_expansion` (same proofs), at one level and with the constants kept. -/
theorem gapAt_of_unit [LamR] {μ Λ Kd ν κ' Cq κ₀ η : ℝ} (hμ : 0 < μ) (hμΛ : μ ≤ Λ) (hΛ : 1 ≤ Λ) (hν : 0 < ν) (hκ' : 0 < κ')
    (hCq : 1 ≤ Cq) (hκ₀ : 0 < κ₀) (hκ₀' : κ₀ ≤ κ' / 16) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ τ m : ℝ, 0 < τ ∧ 0 < m ∧ ∀ (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j N : ℕ) (dm : ℕ → ℝ) (M₀ : ℕ), US δ₀ hδ ℓ j N dm M₀ μ Λ Kd ν κ' Cq κ₀ η τ → GapAt δ₀ hδ ℓ j N dm m := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨D, ε, m, A, α, hε, hm, hA, hα, hCE⟩ := ShipGas.cluster_expansion (K := Λ * Kd) (div_pos hμ hΛ0) hν hκ₀ hη
  obtain ⟨τ, hτ, hG⟩ := goodOfBounds (Kd := Kd) hμ hμΛ hΛ hν hκ' hCq hκ₀ hκ₀' hη hη' hε D
  refine ⟨τ, m, hτ, hm, fun δ₀ hδ ℓ j N dm M₀ hU => ?_⟩
  intro F hF hCl hPos
  obtain ⟨c, v, s, hq⟩ := hU F hF hCl hPos
  set KK : ℝ := (A * Real.exp (α * v) * |c 0|) * (A * Real.exp (α * v) * |c 1|) * Real.exp (m * s) with hKK
  obtain ⟨CF, hCF⟩ := hF.bounded
  set K2 : ℝ := 2 * CF ^ 2 * Real.exp (m * s) with hK2
  refine ⟨max 1 (max KK K2), le_max_left _ _, fun q hq0 => ?_⟩
  by_cases hqs : s < q * j
  swap
  · refine ⟨0, fun M _ _ _ => ?_⟩
    refine (NewLeanP5.torusCov_norm_le_P4 _ _ _ _ (NewLeanP5.measurable_Theta0_P4 hF.measurable)
      (NewLeanP5.measurable_tauF_P4 _ hF.measurable) CF (fun ω => ?_) (fun ω => hCF _)).trans ?_
    · show ‖star (F (HiggsIF.pull NewLeanGen.R0 ω))‖ ≤ CF
      rw [norm_star]
      exact hCF _
    · have h1 : ((q : ℝ) * j) ≤ s := by exact_mod_cast not_lt.mp hqs
      have h2 : 1 ≤ Real.exp (m * s) * Real.exp (-m * ((q : ℝ) * j - 1)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc 2 * CF ^ 2 ≤ 2 * CF ^ 2 * (Real.exp (m * s) * Real.exp (-m * ((q : ℝ) * j - 1))) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = K2 * Real.exp (-m * ((q : ℝ) * j - 1)) := by rw [hK2]; ring
        _ ≤ max 1 (max KK K2) * Real.exp (-m * ((q : ℝ) * j - 1)) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  obtain ⟨M₁, hM⟩ := hq q hqs
  refine ⟨max M₁ M₀, fun M _ hj hM1 => ?_⟩
  obtain ⟨K, E, hC, hB, hcard, hd, e0, e1, e01⟩ := hM M hj ((le_max_left _ _).trans hM1) ((le_max_right _ _).trans hM1)
  obtain ⟨a, len, hGood⟩ := hG M K E c hC hB
  have hpd : E.Hs.PosDef := PaperLean.posDef_of_floor hμ hB.symm hB.floor
  have key : ∀ B : Finset (Fin 2), (∑ σ ∈ K.fam B, E.intStr σ) / ∑ σ ∈ K.fam ∅, E.intStr σ =
      ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) B / ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) ∅ := by
    intro B
    rw [ZB_rescale E hΛ0 hpd, ZB_rescale E hΛ0 hpd, theoremB M K E hC hpd D B, theoremB M K E hC hpd D ∅]
    refine mul_div_mul_left _ _ ?_
    have hZ := gauss_pos hpd
    exact_mod_cast (mul_pos (Real.exp_pos _) hZ).ne'
  rw [key] at e0 e1 e01
  have hcov : NewLeanGen.torusCov (cf δ₀ ℓ hδ N (dm (M * 5 ^ N))) (M * 5 ^ N) (NewLeanGen.Theta0 F)
      (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F) =
        ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) Finset.univ / ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) ∅ -
          ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) {0} / ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) ∅ *
            (ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) {1} / ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) ∅) := by
    rw [← e0, ← e1, ← e01]
    rfl
  rw [hcov]
  refine (hCE M (Piece K) (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) c a len hGood (q * j - s) (fun z hz y hy => by have := hd z hz y hy; omega)).trans ?_
  have hexp : ∀ i, A * Real.exp (α * ((psupp K (Sum.inl i)).card : ℝ)) * c i ≤ A * Real.exp (α * v) * |c i| := by
    intro i
    have h1 : α * ((psupp K (Sum.inl i)).card : ℝ) ≤ α * v := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard i) hα
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hA.le) (le_abs_self _) (hGood.c_nonneg i) (by positivity)
  have hpos : ∀ i, 0 ≤ A * Real.exp (α * ((psupp K (Sum.inl i)).card : ℝ)) * c i := fun i =>
    mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le) (hGood.c_nonneg i)
  have hd' : ((q : ℝ) * j) ≤ ((q * j - s : ℕ) : ℝ) + s := by
    have : q * j ≤ (q * j - s) + s := by omega
    exact_mod_cast this
  have hE : Real.exp (-m * ((q * j - s : ℕ) : ℝ)) ≤ Real.exp (m * s) * Real.exp (-m * ((q : ℝ) * j - 1)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc _ ≤ (A * Real.exp (α * v) * |c 0|) * (A * Real.exp (α * v) * |c 1|) *
        (Real.exp (m * s) * Real.exp (-m * ((q : ℝ) * j - 1))) :=
        mul_le_mul (mul_le_mul (hexp 0) (hexp 1) (hpos 1) (by positivity)) hE (Real.exp_pos _).le (by positivity)
    _ = KK * Real.exp (-m * ((q : ℝ) * j - 1)) := by rw [hKK]; ring
    _ ≤ max 1 (max KK K2) * Real.exp (-m * ((q : ℝ) * j - 1)) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le

section copy
open PaperLean ShipGas NewLeanP5 Finset Matrix
open scoped BigOperators Classical

set_option maxHeartbeats 3200000 in
/-- copy of the proof of `PaperLean.massGap`; only the form of the conclusion is changed: the uniform estimate is kept instead of being weakened to `GoalStatement`. -/
theorem uniformGap [LamR] (hS : LitScalar) (hG : LitGauge) (hF : FlowHF) (h1 : GoodEx) (h2 : ObsLaw) (h3 : ExpEx) (h4 : LocHyp) (h5 : IntSum) (h6 : ConvT) (h7 : FormH)
    (h8 : ThmC0) (h9 : PriceC) : ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ Uniform δbar := by
  obtain ⟨M₁', δ, Mc, hM₁', hδ, hMc, hK⟩ := hG
  obtain ⟨g₀, hg₀, hmin⟩ := minAllHol hS δ Mc hδ hMc
  have hgM : 0 < min g₀ 1 := lt_min hg₀ one_pos
  obtain ⟨k0, F1', F3', hol'⟩ := hmin (min g₀ 1) hgM (min_le_left _ _)
  let k : MinC := { k0 with M₁ := k0.M₁ * M₁', M₁_pos := Nat.mul_pos k0.M₁_pos hM₁' }
  have hdiv : ∀ M : ℕ, 2 * k.M₁ ∣ M → 2 * k0.M₁ ∣ M := fun M h => (Dvd.intro M₁' (by show 2 * k0.M₁ * M₁' = 2 * (k0.M₁ * M₁'); ring)).trans h
  have hdiv' : ∀ M : ℕ, 2 * k.M₁ ∣ M → 2 * M₁' ∣ M := fun M h => (Dvd.intro k0.M₁ (by show 2 * M₁' * k0.M₁ = 2 * (k0.M₁ * M₁'); ring)).trans h
  have F1 : MinF1 δ Mc (min g₀ 1) k := fun M N h _ hd => F1' M N h (hdiv M hd)
  have F3 : MinF3 δ Mc (min g₀ 1) k := fun M N h _ hd => F3' M N h (hdiv M hd)
  have hol : MinHol δ Mc k := fun M N h _ hd => hol' M N h (hdiv M hd)
  obtain ⟨gf, cD, Cw, ε₁, Pm, f1, f2, f3, f4, f5, f6, f7, hflow⟩ := hF δ Mc (min g₀ 1) k hδ hMc hgM (min_le_right _ _) F1 F3 hol
  obtain ⟨γ₀, hγ₀, H⟩ := ((((((TPre.tg h3).and (TPre.tg h4)).and (TPre.tg h5)).and (TPre.tg h6)).and (TPre.tg h7)).and (TPre.tg h8)).and (TPre.tg h9) δ Mc (min g₀ 1) k hδ hMc hgM (min_le_right _ _) F1 F3 hol
  let A : RBase := ⟨δ, Mc, min g₀ 1, k, min gf γ₀, cD, Cw⟩
  have hγA : 0 < A.γ := lt_min f1 hγ₀
  have hγ64 : 64 * A.γ ≤ min g₀ 1 := by
    have h : A.γ ≤ gf := min_le_left _ _
    linarith
  have hOK : A.OK := { δ_pos := hδ, Mc_le := hMc, gM_pos := hgM, gM_le := min_le_right _ _, F1 := F1, F3 := F3, hol := hol, γ_pos := hγA, γ_le := hγ64, cD_pos := f3, cD_le := f4, CW_le := f5 }
  have hFA : FlowA A := flowA_of δ Mc (min g₀ 1) k f6 f7 (min_le_left _ _) hflow
  have hGK : ∀ (M N : ℕ) [NeZero M], 2 * A.k.M₁ ∣ M → Nonempty (GKer M N A.δ A.Mc) := fun M N _ hd => hK M N (hdiv' M hd)
  obtain ⟨K, hK1, H⟩ := H A hOK rfl rfl rfl rfl (min_le_right _ _)
  obtain ⟨cR, hcR, H⟩ := H K le_rfl
  obtain ⟨η₀, hη₀, H⟩ := H cR hcR le_rfl
  refine ⟨min (min η₀ cD) ((10 : ℝ) ^ (-399 : ℤ)), lt_min (lt_min hη₀ f3) (by positivity), min_le_right _ _, fun δ₀ hδ₀ hle => ?_⟩
  have hle1 : δ₀ ≤ η₀ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : δ₀ ≤ cD := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle3 : δ₀ ≤ 1 := (hle.trans (min_le_right _ _)).trans ten_le
  obtain ⟨C₀, hC₀, H⟩ := H δ₀ hδ₀ hle1
  obtain ⟨l₁, HG⟩ := h1 A hOK hGK hFA K cR η₀ hK1 hcR hη₀ δ₀ hδ₀ hle1 hle2
  -- the constants of the class
  obtain ⟨Ct, hCt1, hCt2⟩ : ∃ Ct : ℝ, C₀ ≤ Ct ∧ 2 ≤ Ct := ⟨max C₀ 2, le_max_left _ _, le_max_right _ _⟩
  have hCt0 : 0 < Ct := by linarith
  replace H := H Ct hCt1
  obtain ⟨κ', Cq, hκ', hCq, hS6⟩ := section6E (C₀ := 4 * Ct) (c₀ := A.γ / 4000) (κ := 1) (by linarith) (by positivity) one_pos
  have hCq0 : 0 < Cq := by linarith
  have hk1 : 0 < k.M₁ := k.M₁_pos
  obtain ⟨τ, m, hτ, hm, hGap⟩ := gapAt_of_unit (μ := lamLo * δ₀ ^ 2 / 150) (Λ := Ct) (Kd := Ct) (ν := 1 / Ct) (κ' := κ') (Cq := Cq) (κ₀ := κ' / 16) (η := 1 / Ct)
    (by positivity) (by nlinarith [mul_le_of_le_one_left (sq_nonneg δ₀) lamLo_le_one]) (by linarith) (by positivity) hκ' hCq (by positivity) le_rfl (by positivity) (one_div_le_one_div_of_le (by norm_num) hCt2)
  let u1 : PP := ⟨(1, 1), one_pos, one_pos⟩
  obtain ⟨l₂, H⟩ := H (((((( u1, u1), u1), u1), u1), ⟨(κ', Cq⁻¹), hκ', inv_pos.2 hCq0⟩), ⟨(κ' / 16, τ), by positivity, hτ⟩)
  have hε : 0 < min τ 1 / Cq := div_pos (lt_min hτ one_pos) hCq0
  obtain ⟨l₃, hl₃, hsm⟩ := tht_small (Ct ^ 2) (min τ 1 / Cq) hε
  refine ⟨50 * k.M₁, m, 2 * Cw, max (max l₁ l₂) (max l₃ (max (1 / τ) 1)), by omega, ⟨25 * k.M₁, by ring⟩, hm, fun ℓ hℓ => ?_⟩
  have hℓ1 : l₁ ≤ ℓ := ((le_max_left _ _).trans (le_max_left _ _)).trans hℓ
  have hℓ2 : l₂ ≤ ℓ := ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ
  have hℓ3 : l₃ ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ
  have hℓ4 : 1 / τ ≤ ℓ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hℓ
  have hℓ5 : 1 ≤ ℓ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hℓ
  obtain ⟨M₀, μc, HG⟩ := HG ℓ hℓ1
  -- the counterterm as a function of the number of steps and of the side of the fine torus
  let δm : ℕ → ℕ → ℝ := fun N m => if 1 ≤ N ∧ 0 < m / 5 ^ N ∧ 50 * k.M₁ ∣ m / 5 ^ N ∧ M₀ N ≤ m / 5 ^ N then 2 * μc N (m / 5 ^ N) * Higgs3dCurv.ef ℓ N ^ 2 else 0
  refine fun N hN => ⟨δm N, fun m => ?_, hGap δ₀ hδ₀ ℓ (50 * k.M₁) N (δm N) (M₀ N) fun F hF hCl hPos => ?_⟩
  · have hCw : 0 ≤ Cw := by linarith
    show |if 1 ≤ N ∧ 0 < m / 5 ^ N ∧ 50 * k.M₁ ∣ m / 5 ^ N ∧ M₀ N ≤ m / 5 ^ N then 2 * μc N (m / 5 ^ N) * Higgs3dCurv.ef ℓ N ^ 2 else 0| ≤ _
    split_ifs with hc
    · obtain ⟨c1, c2, c3, c4⟩ := hc
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      haveI : NeZero (m / 5 ^ (n + 1)) := ⟨c2.ne'⟩
      have h := (HG n (m / 5 ^ (n + 1)) c3 c4).1
      rw [ef_sq, abs_mul, abs_mul, abs_two, abs_of_nonneg (show (0 : ℝ) ≤ Real.exp (-2 * ℓ) / 5 ^ (n + 1) by positivity), mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    · rw [abs_zero]; positivity
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨cX, v, s, hcX, hv1, HO⟩ := h2 F hF hCl hPos n
  refine ⟨fun _ => max 1 cX * Real.exp (Real.exp ℓ * (v : ℝ) * 125 ^ (2 * (n + 1))), v, s, fun q hq => ?_⟩
  obtain ⟨M₁, HM⟩ := HO (q * (50 * k.M₁)) hq
  refine ⟨M₁, fun M _ hj hM1 hM0 => ?_⟩
  obtain ⟨X, bx, x1, x2, x3, x4, x5, x6⟩ := HM M hM1
  obtain ⟨hμc, HP⟩ := HG n M hj hM0
  obtain ⟨κ, g, P, hN, hbx, hGd, hx0, hl0, hμ, he₀, hGB⟩ := HP bx fun i => ⟨(x4 i).1, (x4 i).2.1⟩
  have hB : GeomB g (40 * g.r) := hGB fun z hz y hy => (x5 z hz y hy).2
  have hOX : ObsX (g := g) n X := ⟨x1, fun i => ⟨cX, x2 i⟩, fun i G G' h => x3 i G G' fun q hq => h q fun z hz => by rw [hbx]; exact hq z hz⟩
  obtain ⟨⟨⟨⟨⟨⟨G3, G4⟩, G5⟩, G6⟩, G7⟩, G8⟩, G9⟩ := H M κ g P hGd hx0 (by rw [hl0]; exact hℓ2)
  obtain ⟨L, E, hE⟩ := G3 n hN (40 * g.r) hB X hOX κ'
  have hConv : E.Conv := G6 n hN (40 * g.r) hB X hOX κ' L E hE
  have hIS := G5 n hN (40 * g.r) hB X hOX κ' L E hE
  have hbox : ∀ i, (g.bx i g.N).image (up M g.N) = (bx i).image (up M (n + 1)) := by
    have h : ∀ m, m = n + 1 → ∀ i, (g.bx i m).image (up M m) = (bx i).image (up M (n + 1)) := by
      rintro m rfl i; rw [hbx i]
    exact h g.N hN
  -- the couplings
  obtain ⟨he0, hPw, hthE, hr0⟩ := coup P hGd hK1 hN ℓ hl0 Ct
  have hth : P.tht Ct ≤ min τ 1 / Cq := by rw [hthE]; exact hsm ℓ hℓ3
  have hth' : Cq * P.tht Ct ≤ min τ 1 := by rw [le_div_iff₀ hCq0] at hth; rw [mul_comm]; exact hth
  have hth0 : 0 ≤ P.tht Ct := by rw [hthE]; positivity
  have hth1 : P.tht Ct ≤ 1 := (le_mul_of_one_le_left hth0 hCq).trans (hth'.trans (min_le_right _ _))
  have hr : 1 / τ ≤ (g.r : ℝ) := hℓ4.trans (hr0 hℓ5)
  have hPwt : 1 / τ ≤ P.Pw := by
    rw [hPw]
    exact hℓ4.trans (le_self_pow₀ hℓ5 (by norm_num))
  have hbd := bounds_of (κ₀ := κ' / 16) P hCt2 hκ' hCq hτ hN (fun R _ K L adm P θ a1 a2 a3 a4 a5 => (hS6 R K L).2.2.2.2.2.2.2.2 adm P θ a1 a2 a3 a4 a5) X cX v hOX x2 (fun i => by rw [hbox]; exact (x4 i).2.2)
    L E hE hConv (by rw [hl0]; linarith) he0.le hPwt hr (hth'.trans (min_le_left _ _)) hth1 (G4 n hN (40 * g.r) hB X κ' L E hE) G7
    (G8 n hN (40 * g.r) hB X (fun _ => cX) hOX x2 (inv_le_one_of_one_le₀ hCq) L E hE hConv) (G9 n hN hB E (fun _ => cX) v fun i => by rw [hbox]; exact (x4 i).2.2)
  -- the expectations
  have hx0' : P.p.x₀ * 5 ^ (n + 1) = δ₀ := by
    have a1 : P.p.xh 0 = P.p.x₀ * 5 ^ (n + 1) := congrArg (fun m : ℕ => P.p.x₀ * (5 : ℝ) ^ m) (show g.N - 0 = n + 1 by omega)
    rw [← a1, hx0]
  have hdm : δm (n + 1) (M * 5 ^ (n + 1)) = 2 * P.μ₀ * P.p.e₀ ^ 2 := by
    have a1 : M * 5 ^ (n + 1) / 5 ^ (n + 1) = M := Nat.mul_div_cancel M (by positivity)
    show (if 1 ≤ n + 1 ∧ 0 < M * 5 ^ (n + 1) / 5 ^ (n + 1) ∧ 50 * k.M₁ ∣ M * 5 ^ (n + 1) / 5 ^ (n + 1) ∧ M₀ (n + 1) ≤ M * 5 ^ (n + 1) / 5 ^ (n + 1) then 2 * μc (n + 1) (M * 5 ^ (n + 1) / 5 ^ (n + 1)) * Higgs3dCurv.ef ℓ (n + 1) ^ 2 else 0) = _
    rw [a1, if_pos ⟨by omega, NeZero.pos M, hj, hM0⟩, hμ, he₀]
  obtain ⟨e0, e1, e01⟩ := x6 δ₀ ℓ (δm (n + 1) (M * 5 ^ (n + 1))) hδ₀
  have hI : ∀ G : (Pl (5 * side M n) → ℝ) → ℂ, int0 (n := 5 * side M n) (NewLeanP5.cf δ₀ ℓ hδ₀ (n + 1) (δm (n + 1) (M * 5 ^ (n + 1)))).γ (NewLeanP5.cf δ₀ ℓ hδ₀ (n + 1) (δm (n + 1) (M * 5 ^ (n + 1)))).lam
      (NewLeanP5.cf δ₀ ℓ hδ₀ (n + 1) (δm (n + 1) (M * 5 ^ (n + 1)))).ρ0 (δm (n + 1) (M * 5 ^ (n + 1))) G = int0 (n := 5 * side M n) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) G := by
    intro G
    show int0 (n := 5 * side M n) (Higgs3dCurv.ef ℓ (n + 1)) (Higgs3dCurv.lamf ℓ (n + 1)) (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ (n + 1))) (δm (n + 1) (M * 5 ^ (n + 1))) G = _
    rw [hdm, lamf_eq, rho_eq δ₀ ℓ hδ₀ (n + 1) P.p.x₀ hx0', he₀]
  have i0 := hIS ∅
  have i1 := hIS {0}
  have i2 := hIS {1}
  have i3 := hIS univ
  simp only [prod_empty, prod_singleton, Fin.prod_univ_two] at i0 i1 i2 i3
  refine ⟨P.cmp n (40 * g.r) hB, E, hConv, ?_, fun i => ?_, fun z hz y hy => ?_, ?_, ?_, ?_⟩
  · have hcm : P.cmB (fun _ => cX) v = fun _ => max 1 cX * Real.exp (Real.exp ℓ * (v : ℝ) * 125 ^ (2 * (n + 1))) := by
      funext i; unfold RPar.cmB; rw [hl0, hN]
    rw [← hcm, ← hx0]; exact hbd
  · show ((g.bx i g.N).image (up M g.N)).card ≤ v
    rw [hbox]; exact (x4 i).2.2
  · have hz' : z ∈ (g.bx 0 g.N).image (up M g.N) := hz
    have hy' : y ∈ (g.bx 1 g.N).image (up M g.N) := hy
    rw [hbox] at hz' hy'
    exact (x5 z hz' y hy').1
  · rw [← i0, ← i1, ← hI, ← hI]; exact e0
  · rw [← i0, ← i2, ← hI, ← hI]; exact e1
  · rw [← i0, ← i3, ← hI, ← hI]; exact e01


end copy

/-- **from the two printed inputs alone**: the statement `GoalStatement` with, in place of "a gap `m / δ₀`", "the gap `μ` for EVERY `μ > 0`" (infinite mass). -/
theorem main_infinite_mass [LamR] (hS : PaperLean.LitScalar) (hG : PaperLean.LitGauge) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
      ∃ (j : ℕ) (C : ℝ) (δm : ℕ → ℕ → ℝ), 0 < j ∧ Even j ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧ (∃ Z, IsContinuumLimit Zlev Z) ∧
          ∀ Z, IsContinuumLimit Zlev Z → ReflectionPositive Z ∧ (∀ μ : ℝ, 0 < μ → Gap μ Z) ∧
            ∀ a : Elt, a.IsPos → Sform Z a a = Sbar Z a * Sval Z a := by
  obtain ⟨δbar, h0, h1, H⟩ := uniformGap hS hG PaperLean.flowHF PaperLean.goodEx PaperLean.obsLaw PaperLean.expEx PaperLean.locThm PaperLean.intThm PaperLean.convT PaperLean.formH PaperLean.thmCThm PaperLean.priceC
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨ℓmin, h⟩ := infinite_mass δbar h0 h1 H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨j, C, δm, a1, a2, a3, Zlev, a4, a5, a6⟩ := h ℓ hℓ
  exact ⟨j, C, δm, a1, a2, a3, Zlev, a4, a5, fun Z hZ => ⟨(a6 Z hZ).1, (a6 Z hZ).2, fun a ha =>
    factor_elt hZ.choose_spec.2.2.2 (a6 Z hZ).2 a ha⟩⟩

/-- the same witness proves `GoalStatement`. -/
theorem goal_from_infinite_mass [LamR] (hS : PaperLean.LitScalar) (hG : PaperLean.LitGauge) : GoalStatement := by
  obtain ⟨δbar, h0, h1, H⟩ := main_infinite_mass hS hG
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨ℓmin, h⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨j, C, δm, a1, a2, a3, Zlev, a4, a5, a6⟩ := h ℓ hℓ
  exact ⟨0, j, C, 1, δm, a1, a2, one_pos, a3, Zlev, fun N _ => a4 N, a5, fun Z hZ => ⟨(a6 Z hZ).1, (a6 Z hZ).2.1 _ (by positivity)⟩⟩

end
end R2

#print axioms R2.Zbox_mean
#print axioms R2.partition_ne_zero
#print axioms R2.continuum_zero
#print axioms R2.sources_nontrivial
#print axioms R2.const_ok
#print axioms R2.free_part
#print axioms R2.goal_of_vanishing
#print axioms R2.boxExpect_tune
#print axioms R2.bad_le
#print axioms R2.infinite_mass
#print axioms R2.factor
#print axioms R2.uniformGap
#print axioms R2.main_infinite_mass
#print axioms R2.goal_from_infinite_mass
#print axioms R2.factor_elt
#check @R2.main_infinite_mass
#check @R2.boxExpect_tune
#print R2.bad
#print R2.lv
