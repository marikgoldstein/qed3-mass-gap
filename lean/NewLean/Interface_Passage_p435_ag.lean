import ShipBase.B2
import NewLean.Phase2_v3_p435_ag

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology TopologicalSpace Metric

namespace PassageP6

open HiggsIF HiggsBridge

def InBall (R : ℝ) (σ : T) : Prop :=
  (∀ μ ν, tsupport (σ.1.1 μ ν) ⊆ closedBall (0 : E3) R) ∧ tsupport σ.1.2 ⊆ closedBall (0 : E3) R

abbrev CML (j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => E3) ℝ

instance finiteDimensional_CML (j : ℕ) : FiniteDimensional ℝ (CML j) :=
  Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

instance secondCountable_CML (j : ℕ) : SecondCountableTopology (CML j) := inferInstance

abbrev Ball (R : ℝ) := closedBall (0 : E3) R

instance secondCountable_CBall (R : ℝ) (j : ℕ) : SecondCountableTopology C(Ball R, CML j) := inferInstance

abbrev Jet (R : ℝ) (k : ℕ) := (j : Fin (k + 1)) → (Fin 3 → Fin 3 → C(Ball R, CML j)) × C(Ball R, CML j)

instance secondCountable_Jet1 (R : ℝ) (j : ℕ) :
    SecondCountableTopology ((Fin 3 → Fin 3 → C(Ball R, CML j)) × C(Ball R, CML j)) := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance secondCountable_Jet (R : ℝ) (k : ℕ) : SecondCountableTopology (Jet R k) := inferInstance

theorem le_smoothTop (j : ℕ) : ((j : ℕ∞) : WithTop ℕ∞) ≤ smoothTop :=
  WithTop.coe_le_coe.mpr le_top

def jetMap (R : ℝ) (k : ℕ) (σ : T) : Jet R k := fun j =>
  (fun μ ν => ⟨fun x => iteratedFDeriv ℝ j (σ.1.1 μ ν) x,
      ((σ.isTestPair.smooth_f μ ν).continuous_iteratedFDeriv (le_smoothTop j)).comp continuous_subtype_val⟩,
    ⟨fun x => iteratedFDeriv ℝ j σ.1.2 x,
      (σ.isTestPair.smooth_h.continuous_iteratedFDeriv (le_smoothTop j)).comp continuous_subtype_val⟩)

theorem jet_close {R : ℝ} {k : ℕ} {σ σ' : T} {ε : ℝ} (h : dist (jetMap R k σ) (jetMap R k σ') < ε)
    (j : ℕ) (hj : j ≤ k) (x : E3) (hx : x ∈ closedBall (0 : E3) R) :
    (∀ μ ν, dist (iteratedFDeriv ℝ j (σ.1.1 μ ν) x) (iteratedFDeriv ℝ j (σ'.1.1 μ ν) x) < ε) ∧
      dist (iteratedFDeriv ℝ j σ.1.2 x) (iteratedFDeriv ℝ j σ'.1.2 x) < ε := by
  set i : Fin (k + 1) := ⟨j, by omega⟩
  set A := jetMap R k σ i
  set B := jetMap R k σ' i
  have h1 : dist A B < ε := (dist_le_pi_dist (jetMap R k σ) (jetMap R k σ') i).trans_lt h
  rw [Prod.dist_eq] at h1
  have h1a : dist A.1 B.1 < ε := (le_max_left _ _).trans_lt h1
  have h1b : dist A.2 B.2 < ε := (le_max_right _ _).trans_lt h1
  refine ⟨fun μ ν => ?_, ?_⟩
  · have h2 : dist (A.1 μ ν) (B.1 μ ν) ≤ dist A.1 B.1 :=
      (dist_le_pi_dist (A.1 μ) (B.1 μ) ν).trans (dist_le_pi_dist A.1 B.1 μ)
    exact ((ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : Ball R)).trans h2).trans_lt h1a
  · exact (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : Ball R)).trans_lt h1b

theorem exists_countable_jet_dense (R : ℝ) (k : ℕ) :
    ∃ D : Set T, D.Countable ∧ (∀ σ ∈ D, InBall R σ) ∧
      ∀ σ, InBall R σ → ∀ ε > 0, ∃ σ' ∈ D, dist (jetMap R k σ) (jetMap R k σ') < ε := by
  set s : Set (Jet R k) := jetMap R k '' {σ | InBall R σ}
  obtain ⟨t, hts, htc, hst⟩ := (IsSeparable.of_separableSpace s).exists_countable_dense_subset
  have hpre : ∀ y : t, ∃ σ, InBall R σ ∧ jetMap R k σ = y := fun y => hts y.2
  choose g hg1 hg2 using hpre
  have := htc.to_subtype
  refine ⟨Set.range g, Set.countable_range g, ?_, ?_⟩
  · rintro σ ⟨y, rfl⟩; exact hg1 y
  · intro σ hσ ε hε
    have hmem : jetMap R k σ ∈ closure t := hst ⟨σ, hσ, rfl⟩
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp
      (show jetMap R k σ ∈ @closure (Jet R k) PseudoMetricSpace.toUniformSpace.toTopologicalSpace t from hmem) ε hε
    exact ⟨g ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩, by rw [hg2]; exact hdist⟩

theorem exists_inBall (σ : T) : ∃ R : ℕ, InBall R σ := by
  have hK : IsCompact ((⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν)) ∪ tsupport σ.1.2) :=
    (isCompact_iUnion fun μ => isCompact_iUnion fun ν => (σ.isTestPair.compact_f μ ν).isCompact).union
      σ.isTestPair.compact_h.isCompact
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_gt r
  have hsub : ∀ x ∈ (⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν)) ∪ tsupport σ.1.2, x ∈ closedBall (0 : E3) R :=
    fun x hx => mem_closedBall_zero_iff.mpr ((hr x hx).trans hR.le)
  refine ⟨R, fun μ ν x hx => hsub x (Or.inl ?_), fun x hx => hsub x (Or.inr hx)⟩
  exact Set.mem_iUnion.2 ⟨μ, Set.mem_iUnion.2 ⟨ν, hx⟩⟩

theorem iteratedFDeriv_eq_zero_of_not_mem {f : E3 → ℝ} {R : ℝ} (h : tsupport f ⊆ closedBall (0 : E3) R)
    (j : ℕ) {x : E3} (hx : x ∉ closedBall (0 : E3) R) : iteratedFDeriv ℝ j f x = 0 := by
  by_contra hne
  exact hx (h (support_iteratedFDeriv_subset j hne))

theorem exists_countable_convTest_dense : ∃ D : Set T, D.Countable ∧ ∀ σ : T, ∃ s : ℕ → T, (∀ n, s n ∈ D) ∧
    ConvTest s σ := by
  choose D hDc hDb hDd using fun (R k : ℕ) => exists_countable_jet_dense (R : ℝ) k
  refine ⟨⋃ R : ℕ, ⋃ k : ℕ, D R k, Set.countable_iUnion fun R => Set.countable_iUnion fun k => hDc R k, ?_⟩
  intro σ
  obtain ⟨R, hR⟩ := exists_inBall σ
  have hex : ∀ n : ℕ, ∃ σ' ∈ D R n, dist (jetMap R n σ) (jetMap R n σ') < 1 / ((n : ℝ) + 1) :=
    fun n => hDd R n σ hR _ (by positivity)
  choose s hsD hsd using hex
  refine ⟨s, fun n => Set.mem_iUnion.2 ⟨R, Set.mem_iUnion.2 ⟨n, hsD n⟩⟩, ⟨closedBall (0 : E3) R,
    isCompact_closedBall _ _, fun n => hDb R n (s n) (hsD n)⟩, fun k => ⟨fun μ ν => ?_, ?_⟩⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨max k N₀, fun n hn => fun x => ?_⟩
    by_cases hx : x ∈ closedBall (0 : E3) R
    · have h1 := (jet_close (hsd n) k (le_of_max_le_left hn) x hx).1 μ ν
      refine h1.trans (lt_of_le_of_lt ?_ hN₀)
      have : (N₀ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [iteratedFDeriv_eq_zero_of_not_mem (hR.1 μ ν) k hx,
        iteratedFDeriv_eq_zero_of_not_mem ((hDb R n (s n) (hsD n)).1 μ ν) k hx, dist_self]
      exact hε
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨max k N₀, fun n hn => fun x => ?_⟩
    by_cases hx : x ∈ closedBall (0 : E3) R
    · have h1 := (jet_close (hsd n) k (le_of_max_le_left hn) x hx).2
      refine h1.trans (lt_of_le_of_lt ?_ hN₀)
      have : (N₀ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [iteratedFDeriv_eq_zero_of_not_mem hR.2 k hx,
        iteratedFDeriv_eq_zero_of_not_mem (hDb R n (s n) (hsD n)).2 k hx, dist_self]
      exact hε

theorem isBBL_comp {F : Cfg ℤ → ℂ} (hF : IsBBL F) {φ : ℂ → ℂ} (hφ : Continuous φ) :
    IsBBL (fun x => φ (F x)) := by
  obtain ⟨C, hC⟩ := hF.bounded
  obtain ⟨P, X, hPX⟩ := hF.isLocal
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) C).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨hφ.measurable.comp hF.measurable, ⟨B, fun x => hB _ (mem_closedBall_zero_iff.mpr (hC x))⟩,
    ⟨P, X, fun ω ω' h1 h2 => by simp only; rw [hPX ω ω' h1 h2]⟩⟩

theorem isBBL_const (c : ℂ) : IsBBL (fun _ : Cfg ℤ => c) :=
  ⟨measurable_const, ⟨‖c‖, fun _ => le_rfl⟩, ⟨∅, ∅, fun _ _ _ _ => rfl⟩⟩

variable {ρ0 : ℝ} {ω : (Cfg ℤ → ℂ) → ℂ}

theorem state_nonneg (hω : IsState ρ0 ω) {F : Cfg ℤ → ℂ} (hF : IsBBL F)
    (h : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ F x = r) : (ω F).im = 0 ∧ 0 ≤ (ω F).re := by
  obtain ⟨r, hr, he⟩ := hω.nonneg F hF (fun x _ => h x)
  rw [he]; simp [hr]

theorem state_im_zero (hω : IsState ρ0 ω) {F : Cfg ℤ → ℂ} (hF : IsBBL F) (h : ∀ x, (F x).im = 0) :
    (ω F).im = 0 := by
  set Fp : Cfg ℤ → ℂ := fun x => ((max (F x).re 0 : ℝ) : ℂ) with hFpdef
  set Fm : Cfg ℤ → ℂ := fun x => ((max (-(F x).re) 0 : ℝ) : ℂ) with hFmdef
  have hcp : Continuous fun z : ℂ => ((max z.re 0 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.max continuous_const)
  have hcm : Continuous fun z : ℂ => ((max (-z.re) 0 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.neg.max continuous_const)
  have hFp : IsBBL Fp := isBBL_comp hF hcp
  have hFm : IsBBL Fm := isBBL_comp hF hcm
  have hsplit : F = Fp + (-1 : ℂ) • Fm := by
    funext x
    apply Complex.ext
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Fp, Fm]
      norm_num
      rcases le_total 0 (F x).re with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    · simp [Fp, Fm, h x]
  have h1 := state_nonneg hω hFp (fun x => ⟨_, le_max_right _ _, rfl⟩)
  have h2 := state_nonneg hω hFm (fun x => ⟨_, le_max_right _ _, rfl⟩)
  rw [hsplit, hω.map_add _ _ hFp (isBBL_smul_B _ hFm), hω.map_smul _ _ hFm]
  simp [h1.1, h2.1]

theorem state_norm_le (hω : IsState ρ0 ω) {H G : Cfg ℤ → ℂ} (hH : IsBBL H) (hG : IsBBL G)
    (hGr : ∀ x, (G x).im = 0) (hle : ∀ x, ‖H x‖ ≤ (G x).re) : ‖ω H‖ ≤ (ω G).re := by
  set z := ω H with hz
  obtain ⟨u, hu1, hu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
    by_cases h0 : z = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨(starRingEnd ℂ z) / (‖z‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]; push_cast; ring
  set K : Cfg ℤ → ℂ := u • H with hKdef
  have hK : IsBBL K := isBBL_smul_B u hH
  set A : Cfg ℤ → ℂ := fun x => ((K x).re : ℂ) with hAdef
  set B : Cfg ℤ → ℂ := fun x => ((K x).im : ℂ) with hBdef
  have hA : IsBBL A := isBBL_comp hK (Complex.continuous_ofReal.comp Complex.continuous_re)
  have hB : IsBBL B := isBBL_comp hK (Complex.continuous_ofReal.comp Complex.continuous_im)
  have hKAB : K = A + Complex.I • B := by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, B]
    rw [mul_comm]; exact (Complex.re_add_im (K x)).symm
  have hωK : ω K = (‖z‖ : ℂ) := by rw [hKdef, hω.map_smul u H hH]; exact hu
  have hωK' : ω K = ω A + Complex.I * ω B := by
    rw [hKAB, hω.map_add _ _ hA (isBBL_smul_B _ hB), hω.map_smul _ _ hB]
  have hBim := state_im_zero hω hB (fun x => by simp [B])
  have hre : ‖z‖ = (ω A).re := by
    have := congrArg Complex.re (hωK.symm.trans hωK')
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, hBim] at this
    linarith
  set Dm : Cfg ℤ → ℂ := G + (-1 : ℂ) • A with hDm
  have hD : IsBBL Dm := isBBL_add_B hG (isBBL_smul_B _ hA)
  have hDnn := state_nonneg hω hD (fun x => by
    refine ⟨(G x).re - (K x).re, ?_, ?_⟩
    · have h1 : (K x).re ≤ ‖K x‖ := Complex.re_le_norm _
      have h2 : ‖K x‖ = ‖H x‖ := by simp only [K, Pi.smul_apply, smul_eq_mul, norm_mul, hu1, one_mul]
      linarith [hle x]
    · apply Complex.ext
      · simp [Dm, A]; ring
      · simp [Dm, A, hGr x])
  have hωD : ω Dm = ω G - ω A := by
    rw [hDm, hω.map_add _ _ hG (isBBL_smul_B _ hA), hω.map_smul _ _ hA]; ring
  rw [hωD, Complex.sub_re] at hDnn
  linarith [hDnn.2]

theorem coefS_finite (σ : T) {ε : ℝ} (hε : 0 < ε) : {z : Site ℤ | σ.1.2 (sitePos ε z) ≠ 0}.Finite := by
  obtain ⟨R, hR⟩ := σ.isTestPair.compact_h.isCompact.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := exists_nat_gt (R / ε + 1)
  refine (Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-(M : ℤ)) M) fun _ => Set.finite_Icc _ _).subset ?_
  intro z hz
  refine fun i _ => ?_
  have hmem : sitePos ε z ∈ tsupport σ.1.2 := subset_tsupport _ (Function.mem_support.2 hz)
  have hi : ‖sitePos ε z i‖ ≤ R := (norm_le_pi_norm _ i).trans (hR _ hmem)
  rw [Real.norm_eq_abs] at hi
  simp only [sitePos] at hi
  rw [abs_mul, abs_of_pos hε] at hi
  have h1 : |(z i : ℝ)| ≤ R / ε := by rw [le_div_iff₀ hε]; linarith
  have h2 := abs_le.1 h1
  constructor
  · have : (-(M : ℝ)) ≤ ((z i : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  · have : ((z i : ℤ) : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this

def plaqSupp (σ : T) {ε : ℝ} (hε : 0 < ε) : Finset (Plaq ℤ) := (RPD.coef_finite_D σ hε).toFinset

def siteSupp (σ : T) {ε : ℝ} (hε : 0 < ε) : Finset (Site ℤ) := (coefS_finite σ hε).toFinset

theorem Phi_eq_sum {ε : ℝ} (gd : ℝ → ℝ) (σ : T) (P : Finset (Plaq ℤ)) (Z : Finset (Site ℤ))
    (hP : ∀ p ∉ P, σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) = 0) (hZ : ∀ z ∉ Z, σ.1.2 (sitePos ε z) = 0)
    (x : Cfg ℤ) : Phi ε gd σ x = ε ^ (3 / 2 : ℝ) * (∑ p ∈ P, σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) * x.1 p)
      + ε ^ 3 * (∑ z ∈ Z, σ.1.2 (sitePos ε z) * gd (x.2 z)) := by
  unfold Phi
  rw [tsum_eq_sum (s := P) (fun p hp => by rw [hP p hp, zero_mul]),
    tsum_eq_sum (s := Z) (fun z hz => by rw [hZ z hz, zero_mul])]

theorem notMem_plaqSupp {σ : T} {ε : ℝ} (hε : 0 < ε) {p : Plaq ℤ} (hp : p ∉ plaqSupp σ hε) :
    σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) = 0 := by
  by_contra h; exact hp ((Set.Finite.mem_toFinset _).mpr h)

theorem notMem_siteSupp {σ : T} {ε : ℝ} (hε : 0 < ε) {z : Site ℤ} (hz : z ∉ siteSupp σ hε) :
    σ.1.2 (sitePos ε z) = 0 := by
  by_contra h; exact hz ((Set.Finite.mem_toFinset _).mpr h)

theorem Phi_sub {ε : ℝ} (hε : 0 < ε) (gd : ℝ → ℝ) (σ τ : T) (x : Cfg ℤ) :
    Phi ε gd (σ - τ) x = Phi ε gd σ x - Phi ε gd τ x := by
  set P := plaqSupp σ hε ∪ plaqSupp τ hε
  set Z := siteSupp σ hε ∪ siteSupp τ hε
  have hPσ : ∀ p ∉ P, σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) = 0 := fun p hp =>
    notMem_plaqSupp hε (fun h => hp (Finset.mem_union_left _ h))
  have hPτ : ∀ p ∉ P, τ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) = 0 := fun p hp =>
    notMem_plaqSupp hε (fun h => hp (Finset.mem_union_right _ h))
  have hZσ : ∀ z ∉ Z, σ.1.2 (sitePos ε z) = 0 := fun z hz =>
    notMem_siteSupp hε (fun h => hz (Finset.mem_union_left _ h))
  have hZτ : ∀ z ∉ Z, τ.1.2 (sitePos ε z) = 0 := fun z hz =>
    notMem_siteSupp hε (fun h => hz (Finset.mem_union_right _ h))
  have hPd : ∀ p ∉ P, (σ - τ).1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) = 0 := fun p hp => by
    show σ.1.1 _ _ _ - τ.1.1 _ _ _ = 0; rw [hPσ p hp, hPτ p hp, sub_zero]
  have hZd : ∀ z ∉ Z, (σ - τ).1.2 (sitePos ε z) = 0 := fun z hz => by
    show σ.1.2 _ - τ.1.2 _ = 0; rw [hZσ z hz, hZτ z hz, sub_zero]
  rw [Phi_eq_sum gd σ P Z hPσ hZσ, Phi_eq_sum gd τ P Z hPτ hZτ, Phi_eq_sum gd (σ - τ) P Z hPd hZd]
  have e1 : ∀ p, (σ - τ).1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) =
      σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) - τ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) := fun p => rfl
  have e2 : ∀ z, (σ - τ).1.2 (sitePos ε z) = σ.1.2 (sitePos ε z) - τ.1.2 (sitePos ε z) := fun z => rfl
  simp only [e1, e2, sub_mul, Finset.sum_sub_distrib]
  ring

theorem measurable_Phi {ε : ℝ} (hε : 0 < ε) {gd : ℝ → ℝ} (hgd : Measurable gd) (σ : T) :
    Measurable (Phi ε gd σ) := by
  have e := Phi_eq_sum gd σ (plaqSupp σ hε) (siteSupp σ hε) (fun p hp => notMem_plaqSupp hε hp)
    (fun z hz => notMem_siteSupp hε hz)
  rw [show Phi ε gd σ = _ from funext e]
  refine (measurable_const.mul (Finset.measurable_sum _ fun p _ => measurable_const.mul
    ((measurable_pi_apply p).comp measurable_fst))).add
    (measurable_const.mul (Finset.measurable_sum _ fun z _ => measurable_const.mul
      (hgd.comp ((measurable_pi_apply z).comp measurable_snd))))

theorem isBBL_comp_Phi {ε : ℝ} (hε : 0 < ε) {gd : ℝ → ℝ} (hgd : Measurable gd) (σ : T) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (hb : ∃ C : ℝ, ∀ r, ‖φ r‖ ≤ C) : IsBBL (fun x => φ (Phi ε gd σ x)) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨hφ.measurable.comp (measurable_Phi hε hgd σ), ⟨C, fun x => hC _⟩,
    ⟨plaqSupp σ hε, siteSupp σ hε, fun x x' h1 h2 => ?_⟩⟩
  simp only
  rw [Phi_eq_sum gd σ (plaqSupp σ hε) (siteSupp σ hε) (fun p hp => notMem_plaqSupp hε hp)
      (fun z hz => notMem_siteSupp hε hz) x,
    Phi_eq_sum gd σ (plaqSupp σ hε) (siteSupp σ hε) (fun p hp => notMem_plaqSupp hε hp)
      (fun z hz => notMem_siteSupp hε hz) x']
  have e1 : ∑ p ∈ plaqSupp σ hε, σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) * x.1 p =
      ∑ p ∈ plaqSupp σ hε, σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) * x'.1 p :=
    Finset.sum_congr rfl (fun p hp => by rw [h1 p hp])
  have e2 : ∑ z ∈ siteSupp σ hε, σ.1.2 (sitePos ε z) * gd (x.2 z) =
      ∑ z ∈ siteSupp σ hε, σ.1.2 (sitePos ε z) * gd (x'.2 z) :=
    Finset.sum_congr rfl (fun z hz => by rw [h2 z hz])
  rw [e1, e2]

theorem isBBL_expPhi {ε : ℝ} (hε : 0 < ε) {gd : ℝ → ℝ} (hgd : Measurable gd) (σ : T) :
    IsBBL (expPhi ε gd σ) :=
  isBBL_comp_Phi hε hgd σ (φ := fun r => Complex.exp (Complex.I * (r : ℂ)))
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    ⟨1, fun r => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]⟩

theorem isBBL_minPhi {ε : ℝ} (hε : 0 < ε) {gd : ℝ → ℝ} (hgd : Measurable gd) (σ : T) :
    IsBBL (fun x => ((min |Phi ε gd σ x| 2 : ℝ) : ℂ)) :=
  isBBL_comp_Phi hε hgd σ (φ := fun r => ((min |r| 2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_abs.min continuous_const))
    ⟨2, fun r => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_min (abs_nonneg _) (by norm_num))]
      exact min_le_right _ _⟩

theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ min |a - b| 2 := by
  refine le_min ?_ ?_
  · have e : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; push_cast; ring_nf
    rw [e, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  · calc _ ≤ ‖Complex.exp (Complex.I * (a : ℂ))‖ + ‖Complex.exp (Complex.I * (b : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [mul_comm Complex.I, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I]; norm_num

theorem norm_state_expPhi_le (hω : IsState ρ0 ω) {ε : ℝ} (hε : 0 < ε) {gd : ℝ → ℝ} (hgd : Measurable gd)
    (σ : T) : ‖ω (expPhi ε gd σ)‖ ≤ 1 := by
  have h := state_norm_le hω (isBBL_expPhi hε hgd σ) (isBBL_const 1) (fun _ => by simp)
    (fun x => by simp only [expPhi, Complex.one_re]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  rwa [hω.map_one, Complex.one_re] at h

theorem norm_state_expPhi_sub_le (hω : IsState ρ0 ω) {ε : ℝ} (hε : 0 < ε) {gd : ℝ → ℝ} (hgd : Measurable gd)
    (σ τ : T) : ‖ω (expPhi ε gd σ) - ω (expPhi ε gd τ)‖ ≤
      (ω (fun x => ((min |Phi ε gd (σ - τ) x| 2 : ℝ) : ℂ))).re := by
  have hH := isBBL_add_B (isBBL_expPhi hε hgd σ) (isBBL_smul_B (-1 : ℂ) (isBBL_expPhi hε hgd τ))
  have e : ω (expPhi ε gd σ) - ω (expPhi ε gd τ) = ω (expPhi ε gd σ + (-1 : ℂ) • expPhi ε gd τ) := by
    rw [hω.map_add _ _ (isBBL_expPhi hε hgd σ) (isBBL_smul_B _ (isBBL_expPhi hε hgd τ)),
      hω.map_smul _ _ (isBBL_expPhi hε hgd τ)]; ring
  rw [e]
  refine state_norm_le hω hH (isBBL_minPhi hε hgd (σ - τ)) (fun _ => Complex.ofReal_im _) (fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_re, expPhi]
  rw [Phi_sub hε gd σ τ x, neg_one_mul, ← sub_eq_add_neg]
  exact norm_exp_sub_exp_le _ _

theorem latTransl_act (w x : Site ℤ) : (latTransl_B w).act x = x + w := by
  funext α
  simp [LatSym.act, latTransl_B]
  rfl

theorem Phi_transl_lattice (ε : ℝ) (gd : ℝ → ℝ) (σ : T) (w : Site ℤ) (x : Cfg ℤ) :
    Phi ε gd (transl (fun i => ε * (w i : ℝ)) σ) x = Phi ε gd σ (pull (latTransl_B w) x) := by
  unfold Phi
  have e1 : (∑' p : Plaq ℤ, (transl (fun i => ε * (w i : ℝ)) σ).1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) * x.1 p) =
      ∑' q : Plaq ℤ, σ.1.1 q.2.1.1 q.2.1.2 (plaqCentre ε q) * (pull (latTransl_B w) x).1 q := by
    rw [← (Equiv.prodCongr (Equiv.addRight w) (Equiv.refl Dir2)).tsum_eq]
    refine tsum_congr fun q => ?_
    rw [pull_latTransl_B]
    have hc : plaqCentre ε (q.1 + w, q.2) - (fun i => ε * (w i : ℝ)) = plaqCentre ε q := by
      funext i
      simp only [plaqCentre, Pi.sub_apply, Pi.add_apply, Int.cast_add]
      ring
    show σ.1.1 _ _ (plaqCentre ε (q.1 + w, q.2) - fun i => ε * (w i : ℝ)) * x.1 (q.1 + w, q.2) = _
    rw [hc]
    rfl
  have e2 : (∑' z : Site ℤ, (transl (fun i => ε * (w i : ℝ)) σ).1.2 (sitePos ε z) * gd (x.2 z)) =
      ∑' z : Site ℤ, σ.1.2 (sitePos ε z) * gd ((pull (latTransl_B w) x).2 z) := by
    rw [← (Equiv.addRight w).tsum_eq]
    refine tsum_congr fun z => ?_
    show σ.1.2 (sitePos ε (z + w) - fun i => ε * (w i : ℝ)) * gd (x.2 (z + w)) =
      σ.1.2 (sitePos ε z) * gd (x.2 ((latTransl_B w).act z))
    have hc : sitePos ε (z + w) - (fun i => ε * (w i : ℝ)) = sitePos ε z := by
      funext i
      simp only [sitePos, Pi.sub_apply, Pi.add_apply, Int.cast_add]
      ring
    rw [latTransl_act, hc]
  rw [e1, e2]

theorem expPhi_transl_lattice (ε : ℝ) (gd : ℝ → ℝ) (σ : T) (w : Site ℤ) :
    expPhi ε gd (transl (fun i => ε * (w i : ℝ)) σ) = expPhi ε gd σ ∘ pull (latTransl_B w) := by
  funext x
  simp only [expPhi, Function.comp, Phi_transl_lattice]

theorem tsupport_comp_sub_subset (f : E3 → ℝ) (u : E3) :
    tsupport (fun ξ => f (ξ - u)) ⊆ {ξ | ξ - u ∈ tsupport f} :=
  closure_minimal (fun ξ hξ => subset_tsupport f hξ)
    ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const))

theorem tendstoUniformly_iteratedFDeriv_comp_sub {f : E3 → ℝ} (hf : ContDiff ℝ smoothTop f)
    (hc : HasCompactSupport f) (k : ℕ) {vs : ℕ → E3} {v : E3} (hv : Tendsto vs atTop (𝓝 v)) :
    TendstoUniformly (fun n => iteratedFDeriv ℝ k (fun ξ => f (ξ - vs n)))
      (iteratedFDeriv ℝ k (fun ξ => f (ξ - v))) atTop := by
  have e : ∀ u : E3, iteratedFDeriv ℝ k (fun ξ => f (ξ - u)) = fun x => iteratedFDeriv ℝ k f (x - u) :=
    fun u => funext fun x => iteratedFDeriv_comp_sub k u x
  simp only [e]
  set g := iteratedFDeriv ℝ k f
  have hgc : Continuous g := hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  have hgs : HasCompactSupport g := by
    refine IsCompact.of_isClosed_subset hc (isClosed_tsupport _) ?_
    exact closure_minimal (support_iteratedFDeriv_subset k) (isClosed_tsupport f)
  have hu := hgs.uniformContinuous_of_continuous hgc
  rw [Metric.uniformContinuous_iff] at hu
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := hu ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hv) δ hδ] with n hn
  intro x
  apply hδε
  rw [dist_sub_left, dist_comm]
  exact hn

theorem convTest_transl (σ : T) {vs : ℕ → E3} {v : E3} (hv : Tendsto vs atTop (𝓝 v)) :
    ConvTest (fun n => transl (vs n) σ) (transl v σ) := by
  obtain ⟨R, hR⟩ := exists_inBall σ
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto vs hv).exists_norm_le
  have hsub : ∀ (f : E3 → ℝ), tsupport f ⊆ closedBall (0 : E3) R → ∀ n,
      tsupport (fun ξ => f (ξ - vs n)) ⊆ closedBall (0 : E3) (R + B) := by
    intro f hf n ξ hξ'
    have h1 := hf (tsupport_comp_sub_subset f (vs n) hξ')
    rw [mem_closedBall_zero_iff] at h1 ⊢
    have h2 := hB (vs n) ⟨n, rfl⟩
    calc ‖ξ‖ = ‖(ξ - vs n) + vs n‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - vs n‖ + ‖vs n‖ := norm_add_le _ _
      _ ≤ R + B := add_le_add h1 h2
  refine ⟨⟨closedBall (0 : E3) (R + B), isCompact_closedBall _ _, fun n =>
    ⟨fun μ ν => hsub _ (hR.1 μ ν) n, hsub _ hR.2 n⟩⟩, fun k => ⟨fun μ ν => ?_, ?_⟩⟩
  · exact tendstoUniformly_iteratedFDeriv_comp_sub (σ.isTestPair.smooth_f μ ν) (σ.isTestPair.compact_f μ ν) k hv
  · exact tendstoUniformly_iteratedFDeriv_comp_sub σ.isTestPair.smooth_h σ.isTestPair.compact_h k hv

def linExt (g : T → ℂ) : Alg →ₗ[ℂ] ℂ where
  toFun a := a.coeff.sum fun σ z => z * g σ
  map_add' x y := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' c x := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [RingHom.id_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]

theorem linExt_single (g : T → ℂ) (σ : T) (r : ℂ) : linExt g (AddMonoidAlgebra.single σ r) = r * g σ := by
  show (AddMonoidAlgebra.single σ r).coeff.sum (fun σ z => z * g σ) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

theorem state_zero {ρ0 : ℝ} {ω : (Cfg ℤ → ℂ) → ℂ} (hω : IsState ρ0 ω) : ω 0 = 0 := by
  have h := hω.map_smul 0 0 isBBL_zero_B
  rwa [zero_smul, zero_mul] at h

theorem state_iota {ρ0 : ℝ} {ω : (Cfg ℤ → ℂ) → ℂ} (hω : IsState ρ0 ω) {ε : ℝ} (hε : 0 < ε) {gd : ℝ → ℝ}
    (hgd : Measurable gd) (a : Alg) :
    IsBBL (iota ε gd a) ∧ ω (iota ε gd a) = linExt (fun σ => ω (expPhi ε gd σ)) a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [RPD.iota_zero_D, map_zero]; exact ⟨isBBL_zero_B, state_zero hω⟩
  | add x y hx hy =>
    rw [RPD.iota_add_D, map_add]
    exact ⟨isBBL_add_B hx.1 hy.1, by rw [hω.map_add _ _ hx.1 hy.1, hx.2, hy.2]⟩
  | single σ r =>
    rw [RPD.iota_single_D, linExt_single]
    exact ⟨isBBL_smul_B r (isBBL_expPhi hε hgd σ), hω.map_smul r _ (isBBL_expPhi hε hgd σ)⟩

theorem tendsto_linExt {g : ℕ → T → ℂ} {G : T → ℂ} (h : ∀ σ, Tendsto (fun m => g m σ) atTop (𝓝 (G σ)))
    (a : Alg) : Tendsto (fun m => linExt (g m) a) atTop (𝓝 (linExt G a)) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | single σ r => simp only [linExt_single]; exact (h σ).const_mul r

theorem norm_linExt_le {G : T → ℂ} (hG : ∀ σ, ‖G σ‖ ≤ 1) (a : Alg) : ‖linExt G a‖ ≤ Mnorm a := by
  show ‖a.coeff.sum (fun σ z => z * G σ)‖ ≤ a.coeff.sum fun _ z => ‖z‖
  unfold Finsupp.sum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hG σ)

theorem linExt_translA {G : T → ℂ} {v : E3} (hG : ∀ σ, G (transl v σ) = G σ) (a : Alg) :
    linExt G (translA v a) = linExt G a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [translA]
  | add x y hx hy => rw [translA, AddMonoidAlgebra.mapDomain_add, map_add, map_add]; rw [← translA, ← translA, hx, hy]
  | single σ r => rw [translA, AddMonoidAlgebra.mapDomain_single, linExt_single, linExt_single, hG]

theorem continuous_linExt_mul_tauA {G : T → ℂ}
    (hG : ∀ ρ σ : T, Continuous fun t : ℝ => G (ρ + transl (Pi.single 2 t : E3) σ)) (x y : Alg) :
    Continuous fun t : ℝ => linExt G (x * tauA t y) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp only [RPD.tauA_zero_D, mul_zero, map_zero]; exact continuous_const
  | add y y' hy hy' => simp only [RPD.tauA_add_D, mul_add, map_add]; exact hy.add hy'
  | single σ r =>
    simp only [tauA_single_A]
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp only [zero_mul, map_zero]; exact continuous_const
    | add x x' hx hx' => simp only [add_mul, map_add]; exact hx.add hx'
    | single ρ c =>
      simp only [AddMonoidAlgebra.single_mul_single, linExt_single]
      exact continuous_const.mul (hG ρ σ)

theorem tendsto_eps_atTop {a0 : ℝ} {Nm : ℕ → ℕ} (hNm : StrictMono Nm) :
    Tendsto (fun m => eps a0 (Nm m)) atTop (𝓝 0) := by
  have h5 : Tendsto (fun N : ℕ => (5 : ℝ) ^ N) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h := (tendsto_const_div_atTop_nhds_zero_nat a0).comp hNm.tendsto_atTop
  have h' : Tendsto (fun N : ℕ => a0 / (5 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using h5.const_div_atTop a0 |>.mono_left le_rfl
  exact h'.comp hNm.tendsto_atTop

def latApprox (ε : ℝ) (v : E3) : Site ℤ := fun i => round (v i / ε)

theorem tendsto_latApprox {εs : ℕ → ℝ} (hpos : ∀ m, 0 < εs m) (h0 : Tendsto εs atTop (𝓝 0)) (v : E3) :
    Tendsto (fun m => (fun i => εs m * (latApprox (εs m) v i : ℝ) : E3)) atTop (𝓝 v) := by
  rw [tendsto_pi_nhds]
  intro i
  have hb : ∀ m, |εs m * (latApprox (εs m) v i : ℝ) - v i| ≤ εs m / 2 := by
    intro m
    have h := abs_sub_round (v i / εs m)
    have he : εs m * (latApprox (εs m) v i : ℝ) - v i = -(εs m * (v i / εs m - round (v i / εs m))) := by
      have hne : εs m ≠ 0 := (hpos m).ne'
      unfold latApprox; field_simp; ring
    rw [he, abs_neg, abs_mul, abs_of_pos (hpos m)]
    nlinarith [hpos m]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => (Real.norm_eq_abs _).trans_le (hb m)) ?_
  simpa using h0.div_const 2

theorem passageToLimit_proved : HiggsIF.PassageToLimit := by
  intro a0 N0 gd ρ0 ω p ha0 hgd _hgdb hstate hinv _htau hp hadm hest
  set f : ℕ → T → ℂ := fun N σ => ω N (expPhi (eps a0 N) gd σ) with hfdef
  have hε : ∀ N, 0 < eps a0 N := fun N => eps_pos ha0 N
  have hf1 : ∀ N, N0 ≤ N → ∀ σ, ‖f N σ‖ ≤ 1 := fun N hN σ =>
    norm_state_expPhi_le (hstate N hN) (hε N) hgd σ
  have hfL : ∀ N, N0 ≤ N → ∀ σ τ, ‖f N σ - f N τ‖ ≤ p (σ - τ) := fun N hN σ τ =>
    (norm_state_expPhi_sub_le (hstate N hN) (hε N) hgd σ τ).trans (hest N hN (σ - τ))
  have hpneg : ∀ σ, p (-σ) = p σ := fun σ => by
    rw [show -σ = (-1 : ℝ) • σ from (neg_one_smul ℝ σ).symm, hp.smul]; simp
  have hpsymm : ∀ σ τ, p (σ - τ) = p (τ - σ) := fun σ τ => by rw [← neg_sub, hpneg]

  obtain ⟨D, hDc, hDd⟩ := exists_countable_convTest_dense
  have hDp : ∀ σ, ∀ δ > 0, ∃ d ∈ D, p (d - σ) < δ := by
    intro σ δ hδ
    obtain ⟨s, hsD, hs⟩ := hDd σ
    obtain ⟨n, hn⟩ := ((hadm s σ hs).eventually (gt_mem_nhds hδ)).exists
    exact ⟨s n, hsD n, hn⟩

  have : Countable D := hDc.to_subtype
  set xs : ℕ → (D → ℂ) := fun m d => f (N0 + m) d with hxs
  have hcomp : IsCompact (Set.univ.pi fun _ : D => closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ m, xs m ∈ Set.univ.pi fun _ : D => closedBall (0 : ℂ) 1 := fun m d _ =>
    mem_closedBall_zero_iff.mpr (hf1 _ (by omega) _)
  obtain ⟨Lim, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  set Nm : ℕ → ℕ := fun m => N0 + φ m with hNmdef
  have hNm : StrictMono Nm := fun a b h => by simp only [Nm]; exact Nat.add_lt_add_left (hφ h) N0
  have hNm0 : ∀ m, N0 ≤ Nm m := fun m => Nat.le_add_right _ _
  have hconvD : ∀ d (hd : d ∈ D), Tendsto (fun m => f (Nm m) d) atTop (𝓝 (Lim ⟨d, hd⟩)) :=
    fun d hd => tendsto_pi_nhds.mp hlim ⟨d, hd⟩

  have hconv : ∀ σ, ∃ l, Tendsto (fun m => f (Nm m) σ) atTop (𝓝 l) := by
    intro σ
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨d, hd, hpd⟩ := hDp σ (δ / 3) (by positivity)
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp (hconvD d hd).cauchySeq (δ / 3) (by positivity)
    refine ⟨M, fun m hm n hn => ?_⟩
    have h1 := hfL (Nm m) (hNm0 m) σ d
    have h2 := hfL (Nm n) (hNm0 n) d σ
    have h3 := hM m hm n hn
    rw [dist_eq_norm] at h3 ⊢
    rw [hpsymm] at h1
    calc ‖f (Nm m) σ - f (Nm n) σ‖
        = ‖(f (Nm m) σ - f (Nm m) d) + (f (Nm m) d - f (Nm n) d) + (f (Nm n) d - f (Nm n) σ)‖ := by
          congr 1; ring
      _ ≤ ‖f (Nm m) σ - f (Nm m) d‖ + ‖f (Nm m) d - f (Nm n) d‖ + ‖f (Nm n) d - f (Nm n) σ‖ :=
          norm_add₃_le
      _ < δ := by linarith
  choose F hF using hconv
  have hF1 : ∀ σ, ‖F σ‖ ≤ 1 := fun σ =>
    le_of_tendsto' (hF σ).norm (fun m => hf1 _ (hNm0 m) σ)
  have hFL : ∀ σ τ, ‖F σ - F τ‖ ≤ p (σ - τ) := fun σ τ =>
    le_of_tendsto' ((hF σ).sub (hF τ)).norm (fun m => hfL _ (hNm0 m) σ τ)

  have hFtr : ∀ (v : E3) σ, F (transl v σ) = F σ := by
    intro v σ
    set εs : ℕ → ℝ := fun m => eps a0 (Nm m)
    set vs : ℕ → E3 := fun m i => εs m * (latApprox (εs m) v i : ℝ)
    have hvs : Tendsto vs atTop (𝓝 v) := tendsto_latApprox (fun m => hε _) (tendsto_eps_atTop hNm) v
    have hlat : ∀ m, f (Nm m) (transl (vs m) σ) = f (Nm m) σ := by
      intro m
      show ω (Nm m) (expPhi (eps a0 (Nm m)) gd (transl (fun i => eps a0 (Nm m) *
        (latApprox (εs m) v i : ℝ)) σ)) = _
      rw [expPhi_transl_lattice]
      exact hinv (Nm m) (hNm0 m) _ _ (isBBL_expPhi (hε _) hgd σ)
    have hsmall : Tendsto (fun m => p (transl (vs m) σ - transl v σ)) atTop (𝓝 0) :=
      hadm _ _ (convTest_transl σ hvs)
    have hdiff : Tendsto (fun m => f (Nm m) (transl v σ) - f (Nm m) σ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hsmall
      rw [← hlat m, hpsymm]
      exact hfL _ (hNm0 m) _ _
    have := tendsto_nhds_unique ((hF (transl v σ)).sub (hF σ)) hdiff
    exact sub_eq_zero.mp this

  have hFcont : ∀ ρ σ : T, Continuous fun t : ℝ => F (ρ + transl (Pi.single 2 t : E3) σ) := by
    intro ρ σ
    rw [continuous_iff_seqContinuous]
    intro ts t hts
    have hv : Tendsto (fun n => (Pi.single 2 (ts n) : E3)) atTop (𝓝 (Pi.single 2 t : E3)) :=
      ((continuous_single (A := fun _ : Fin 3 => ℝ) 2).tendsto t).comp hts
    have hsmall := hadm _ _ (convTest_transl σ hv)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hsmall
    refine (hFL _ _).trans (le_of_eq ?_)
    congr 1; abel

  refine ⟨Nm, linExt F, hNm, hNm0, fun a => ?_, fun t a => ?_, fun a _ b _ => ?_, fun a => ?_,
    fun v _ a => ?_⟩
  · have e : ∀ m, ω (Nm m) (iota (eps a0 (Nm m)) gd a) = linExt (f (Nm m)) a := fun m =>
      (state_iota (hstate _ (hNm0 m)) (hε _) hgd a).2
    simp only [e]
    exact tendsto_linExt hF a
  · exact linExt_translA (fun σ => hFtr _ σ) a
  · exact (continuous_linExt_mul_tauA hFcont (ThetaA a) b).continuousOn
  · exact norm_linExt_le hF1 a
  · exact linExt_translA (fun σ => hFtr _ σ) a

end PassageP6

end
