import ShipBase.B2
import NewLean.Interface_TorusSymmetry_v3_p435_ag

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace MomentsP8

open HiggsIF HiggsBridge.C2aux

section Torus

variable (n : ℕ) [NeZero n] (c : Coeffs)

theorem hop_neg (r r' ϑ : ℝ) : hop c r r' (-ϑ) = hop c r r' ϑ := by
  unfold hop
  rw [HiggsBridge.RPD.norm_exp_mul_sub_sq', HiggsBridge.RPD.norm_exp_mul_sub_sq', mul_neg, Real.cos_neg]

theorem curv_neg (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) (p : Plaq (ZMod n)) :
    curv c.γ (-B) (-m) p = -curv c.γ B m p := by
  simp only [curv, dBond, Pi.neg_apply, Int.cast_neg]
  ring

theorem weight_neg (ρt : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    weight (ZMod n) c ρt (-B) (-m) = weight (ZMod n) c ρt B m := by
  unfold weight
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Pi.neg_apply, hop_neg]
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [curv_neg, neg_sq]

theorem mp_neg_bond : MeasurePreserving (fun B : Bond (ZMod n) → ℝ => -B)
    (bondMeasure (ZMod n) c) (bondMeasure (ZMod n) c) :=
  measurePreserving_pi
    (fun _ : Bond (ZMod n) => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)))
    (fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)))
    (f := fun _ r => -r) (fun _ => HiggsBridge.RPD.mp_neg_Ioc _)

theorem isClosedForm_neg (m : Plaq (ZMod n) → ℤ) (hm : IsClosedForm m) : IsClosedForm (-m) := by
  intro x
  have := hm x
  simp only [dPlaq, Pi.neg_apply] at this ⊢
  linarith

def negCM : TorusLibF.CM n ≃ TorusLibF.CM n where
  toFun m := ⟨-m.1, isClosedForm_neg n m.1 m.2⟩
  invFun m := ⟨-m.1, isClosedForm_neg n m.1 m.2⟩
  left_inv m := Subtype.ext (neg_neg m.1)
  right_inv m := Subtype.ext (neg_neg m.1)

theorem torusIntegral_lin_eq_zero (a : Plaq (ZMod n) → ℝ) :
    HiggsIF.torusIntegral (ZMod n) c (fun ω => ∑ p, a p * ω.1 p) = 0 := by
  unfold HiggsIF.torusIntegral
  set I : TorusLibF.CM n → ℝ := fun m =>
    ∫ ρt, (∫ B, weight (ZMod n) c ρt B m.1 • (∑ p, a p * curv c.γ B m.1 p) ∂(bondMeasure (ZMod n) c))
      ∂(siteMeasure (ZMod n) c) with hI
  have key : ∀ m : TorusLibF.CM n, I (negCM n m) = -I m := by
    intro m
    simp only [hI, negCM, Equiv.coe_fn_mk]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ρt => ?_)
    beta_reduce
    rw [← (mp_neg_bond n c).integral_comp (MeasurableEquiv.neg _).measurableEmbedding, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun B => ?_)
    beta_reduce
    rw [weight_neg]
    simp only [curv_neg, mul_neg, Finset.sum_neg_distrib, smul_neg]
  have hS : ∑' m, I m = ∑' m, I (negCM n m) := ((negCM n).tsum_eq I).symm
  rw [tsum_congr key, tsum_neg] at hS
  change ∑' m, I m = 0
  linarith

theorem plaqF_mul_exp_le (b : Plaq (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    plaqF c B m * Real.exp (∑ p, b p * curv c.γ B m p)
      ≤ Real.exp (∑ p, b p ^ 2) * TorusLibF.plaqF4 n c B m := by
  unfold plaqF TorusLibF.plaqF4
  rw [Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) fun p _ => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (b p - curv c.γ B m p / 2)]

theorem measurable_lin (b : Plaq (ZMod n) → ℝ) :
    Measurable fun ω : Cfg (ZMod n) => ∑ p, b p * ω.1 p :=
  Finset.measurable_sum _ fun p _ => measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)

theorem integrable_exp_lin (b : Plaq (ZMod n) → ℝ) :
    Integrable (fun ω : Cfg (ZMod n) => Real.exp (∑ p, b p * ω.1 p)) (TorusLibF.muT n c) := by
  have hm : Measurable fun ω : Cfg (ZMod n) => Real.exp (∑ p, b p * ω.1 p) :=
    Real.measurable_exp.comp (measurable_lin n b)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine TorusLibF.lintegral_muT_lt_top n c (fun ω => ‖Real.exp (∑ p, b p * ω.1 p)‖ₑ) hm.enorm
    (fun B m => ENNReal.ofReal (Real.exp (∑ p, b p ^ 2)) * ENNReal.ofReal (TorusLibF.plaqF4 n c B m))
    (fun m => (TorusLibF.continuous_plaqF4 n c m).measurable.ennreal_ofReal.const_mul _) ?_ ?_
  · intro m q
    have hpl : 0 ≤ plaqF c q.2 m := Finset.prod_nonneg fun p _ => (Real.exp_pos _).le
    calc TorusLibF.wd n c m q * ‖Real.exp (∑ p, b p * (TorusLibF.Φ n c m q).1 p)‖ₑ
        ≤ (‖siteF c q.1‖ₑ * ENNReal.ofReal (plaqF c q.2 m))
            * ENNReal.ofReal (Real.exp (∑ p, b p * curv c.γ q.2 m p)) := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_left (TorusLibF.wd_le n c m q) _
      _ = ‖siteF c q.1‖ₑ * ENNReal.ofReal (plaqF c q.2 m * Real.exp (∑ p, b p * curv c.γ q.2 m p)) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul hpl]
      _ ≤ ‖siteF c q.1‖ₑ * ENNReal.ofReal (Real.exp (∑ p, b p ^ 2) * TorusLibF.plaqF4 n c q.2 m) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (plaqF_mul_exp_le n c b q.2 m)) _
      _ = ‖siteF c q.1‖ₑ * (ENNReal.ofReal (Real.exp (∑ p, b p ^ 2))
            * ENNReal.ofReal (TorusLibF.plaqF4 n c q.2 m)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  · have : ∀ m : TorusLibF.CM n, ∫⁻ B, ENNReal.ofReal (Real.exp (∑ p, b p ^ 2))
        * ENNReal.ofReal (TorusLibF.plaqF4 n c B m.1) ∂(bondMeasure (ZMod n) c)
        = ENNReal.ofReal (Real.exp (∑ p, b p ^ 2))
          * ∫⁻ B, ENNReal.ofReal (TorusLibF.plaqF4 n c B m.1) ∂(bondMeasure (ZMod n) c) :=
      fun m => lintegral_const_mul _ (TorusLibF.continuous_plaqF4 n c m.1).measurable.ennreal_ofReal
    rw [tsum_congr this, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (TorusLibF.tsum_lintegral_plaqF4_ne_top n c)

end Torus

theorem pow_div_factorial_le_cosh (x : ℝ) (k : ℕ) : x ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.cosh x :=
  le_hasSum (Real.hasSum_cosh x) k fun j _ => by
    have : 0 ≤ x ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) j
    positivity

theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := sum_le_hasSum (Finset.range 2) (fun j _ => by
    have : 0 ≤ x ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) j
    positivity) (Real.hasSum_cosh x)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

def boxZ (M : ℕ) : Finset (Site ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

theorem card_boxZ (M : ℕ) : ((boxZ M).card : ℝ) = (2 * M + 1) ^ 3 := by
  unfold boxZ
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [this]
  push_cast
  ring

def boxM (L ε : ℝ) : ℕ := ⌈L / ε⌉₊ + 1

theorem mem_boxZ {ε L : ℝ} (hε : 0 < ε) (z : Site ℤ) (hz : ∀ i, |ε * (z i : ℝ)| ≤ L + ε) :
    z ∈ boxZ (boxM L ε) := by
  unfold boxZ
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  have h1 : |(z i : ℝ)| ≤ L / ε + 1 := by
    have := hz i
    rw [abs_mul, abs_of_pos hε] at this
    rw [div_add_one hε.ne', le_div_iff₀ hε]
    linarith
  have h2 : L / ε ≤ (⌈L / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : |(z i : ℝ)| ≤ ((boxM L ε : ℕ) : ℝ) := by
    unfold boxM; push_cast; linarith
  have h4 : ((|z i| : ℤ) : ℝ) ≤ (((boxM L ε : ℕ) : ℤ) : ℝ) := by push_cast; exact h3
  exact_mod_cast h4

theorem eps_card_le {ε L a0 : ℝ} (hε : 0 < ε) (hεa : ε ≤ a0) (hL : 0 ≤ L) :
    ε ^ 3 * ((boxZ (boxM L ε)).card : ℝ) ≤ (2 * L + 5 * a0) ^ 3 := by
  rw [card_boxZ, ← mul_pow]
  have h1 : ((⌈L / ε⌉₊ : ℕ) : ℝ) < L / ε + 1 := Nat.ceil_lt_add_one (div_nonneg hL hε.le)
  have h2 : ε * (2 * ((boxM L ε : ℕ) : ℝ) + 1) ≤ 2 * L + 5 * a0 := by
    unfold boxM
    push_cast
    have h3 : ε * ((⌈L / ε⌉₊ : ℕ) : ℝ) ≤ ε * (L / ε + 1) := mul_le_mul_of_nonneg_left h1.le hε.le
    have h4 : ε * (L / ε + 1) = L + ε := by field_simp
    nlinarith
  exact pow_le_pow_left₀ (by positivity) h2 3

def VanishOut (L : ℝ) (g : E3 → ℝ) : Prop := ∀ ξ : E3, (∃ i, L < |ξ i|) → g ξ = 0

theorem site_zero {ε L : ℝ} (hε : 0 < ε) {g : E3 → ℝ} (hg : VanishOut L g) (z : Site ℤ)
    (hz : z ∉ boxZ (boxM L ε)) : g (sitePos ε z) = 0 := by
  by_contra hne
  apply hz
  refine mem_boxZ hε z fun i => ?_
  by_contra hi
  apply hne
  refine hg _ ⟨i, ?_⟩
  show L < |ε * (z i : ℝ)|
  linarith

theorem plaq_zero {ε L : ℝ} (hε : 0 < ε) {G : Dir2 → E3 → ℝ} (hG : ∀ d, VanishOut L (G d)) (p : Plaq ℤ)
    (hp : p ∉ boxZ (boxM L ε) ×ˢ (Finset.univ : Finset Dir2)) : G p.2 (plaqCentre ε p) = 0 := by
  by_contra hne
  apply hp
  rw [Finset.mem_product]
  refine ⟨mem_boxZ hε p.1 fun i => ?_, Finset.mem_univ _⟩
  have hi : |plaqCentre ε p i| ≤ L := by
    by_contra hi
    exact hne (hG p.2 _ ⟨i, lt_of_not_ge hi⟩)
  have e : plaqCentre ε p i = ε * (p.1 i : ℝ) + ε * (if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0) := by
    unfold plaqCentre; ring
  rw [e] at hi
  have hδ : |ε * (if i = p.2.1.1 ∨ i = p.2.1.2 then (1 : ℝ) / 2 else 0)| ≤ ε := by
    split_ifs
    · rw [abs_of_pos (by positivity)]; linarith
    · simp [hε.le]
  have := abs_sub_abs_le_abs_sub (ε * (p.1 i : ℝ) + ε * (if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0))
    (ε * (if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0))
  rw [add_sub_cancel_right] at this
  have h2 := abs_add_le (ε * (p.1 i : ℝ) + ε * (if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0))
    (-(ε * (if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0)))
  rw [abs_neg, add_neg_cancel_right] at h2
  linarith

theorem site_tsum_eq {ε L : ℝ} (hε : 0 < ε) {g : E3 → ℝ} (hg : VanishOut L g) (F : ℝ → ℝ) (hF : F 0 = 0) :
    ∑' z : Site ℤ, F (g (sitePos ε z)) = ∑ z ∈ boxZ (boxM L ε), F (g (sitePos ε z)) :=
  tsum_eq_sum fun z hz => by rw [site_zero hε hg z hz, hF]

theorem plaq_tsum_eq {ε L : ℝ} (hε : 0 < ε) {G : Dir2 → E3 → ℝ} (hG : ∀ d, VanishOut L (G d))
    (F : ℝ → ℝ) (hF : F 0 = 0) :
    ∑' p : Plaq ℤ, F (G p.2 (plaqCentre ε p))
      = ∑ p ∈ boxZ (boxM L ε) ×ˢ (Finset.univ : Finset Dir2), F (G p.2 (plaqCentre ε p)) :=
  tsum_eq_sum fun p hp => by rw [plaq_zero hε hG p hp, hF]

theorem site_sum_le {ε L a0 Mg : ℝ} (hε : 0 < ε) (hεa : ε ≤ a0) (hL : 0 ≤ L) {g : E3 → ℝ}
    (hg : VanishOut L g) (hM : ∀ ξ, |g ξ| ≤ Mg) :
    ε ^ 3 * ∑' z : Site ℤ, |g (sitePos ε z)| ≤ Mg * (2 * L + 5 * a0) ^ 3 := by
  have hM0 : 0 ≤ Mg := (abs_nonneg _).trans (hM 0)
  rw [site_tsum_eq hε hg (fun r => |r|) abs_zero]
  have h1 : ∑ z ∈ boxZ (boxM L ε), |g (sitePos ε z)| ≤ ((boxZ (boxM L ε)).card : ℝ) * Mg := by
    have := Finset.sum_le_card_nsmul (boxZ (boxM L ε)) (fun z => |g (sitePos ε z)|) Mg
      (fun z _ => hM _)
    simpa [nsmul_eq_mul] using this
  have h2 := eps_card_le hε hεa hL
  calc ε ^ 3 * ∑ z ∈ boxZ (boxM L ε), |g (sitePos ε z)|
      ≤ ε ^ 3 * (((boxZ (boxM L ε)).card : ℝ) * Mg) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (ε ^ 3 * ((boxZ (boxM L ε)).card : ℝ)) * Mg := by ring
    _ ≤ (2 * L + 5 * a0) ^ 3 * Mg := mul_le_mul_of_nonneg_right h2 hM0
    _ = Mg * (2 * L + 5 * a0) ^ 3 := by ring

theorem plaq_sum_le {ε L a0 Mg : ℝ} (hε : 0 < ε) (hεa : ε ≤ a0) (hL : 0 ≤ L) {G : Dir2 → E3 → ℝ}
    (hG : ∀ d, VanishOut L (G d)) (hM : ∀ d ξ, |G d ξ| ≤ Mg) :
    ε ^ 3 * ∑' p : Plaq ℤ, (G p.2 (plaqCentre ε p)) ^ 2 ≤ 3 * Mg ^ 2 * (2 * L + 5 * a0) ^ 3 := by
  have hM0 : 0 ≤ Mg := (abs_nonneg _).trans (hM d01 0)
  rw [plaq_tsum_eq hε hG (fun r => r ^ 2) (by norm_num)]
  have hcard : ((boxZ (boxM L ε) ×ˢ (Finset.univ : Finset Dir2)).card : ℝ)
      = ((boxZ (boxM L ε)).card : ℝ) * 3 := by
    rw [Finset.card_product, Finset.card_univ]
    have : Fintype.card Dir2 = 3 := by decide
    rw [this]; push_cast; ring
  have h1 : ∑ p ∈ boxZ (boxM L ε) ×ˢ (Finset.univ : Finset Dir2), (G p.2 (plaqCentre ε p)) ^ 2
      ≤ ((boxZ (boxM L ε) ×ˢ (Finset.univ : Finset Dir2)).card : ℝ) * Mg ^ 2 := by
    have := Finset.sum_le_card_nsmul (boxZ (boxM L ε) ×ˢ (Finset.univ : Finset Dir2))
      (fun p => (G p.2 (plaqCentre ε p)) ^ 2) (Mg ^ 2) (fun p _ => by
        have h := hM p.2 (plaqCentre ε p)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2)
    simpa [nsmul_eq_mul] using this
  rw [hcard] at h1
  have h2 := eps_card_le hε hεa hL
  calc ε ^ 3 * ∑ p ∈ boxZ (boxM L ε) ×ˢ (Finset.univ : Finset Dir2), (G p.2 (plaqCentre ε p)) ^ 2
      ≤ ε ^ 3 * (((boxZ (boxM L ε)).card : ℝ) * 3 * Mg ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (ε ^ 3 * ((boxZ (boxM L ε)).card : ℝ)) * (3 * Mg ^ 2) := by ring
    _ ≤ (2 * L + 5 * a0) ^ 3 * (3 * Mg ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 3 * Mg ^ 2 * (2 * L + 5 * a0) ^ 3 := by ring

theorem eps_le (a0 : ℝ) (ha0 : 0 < a0) (N : ℕ) : eps a0 N ≤ a0 := by
  unfold eps
  exact div_le_self ha0.le (one_le_pow₀ (by norm_num))

theorem cube_of_compact {K : Set E3} (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ξ : E3, (∃ i, L < |ξ i|) → ξ ∉ K := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine ⟨max C 0, le_max_right _ _, fun ξ hξ hmem => ?_⟩
  obtain ⟨i, hi⟩ := hξ
  have h1 := hC ξ hmem
  have h2 : |ξ i| ≤ ‖ξ‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ξ i
  linarith [le_max_left C 0]

theorem vanishOut_of_tsupport {K : Set E3} {L : ℝ} (hL : ∀ ξ : E3, (∃ i, L < |ξ i|) → ξ ∉ K)
    {g : E3 → ℝ} (hg : tsupport g ⊆ K) : VanishOut L g :=
  fun ξ hξ => image_eq_zero_of_notMem_tsupport fun h => hL ξ hξ (hg h)

theorem vanishOut_mono {L L' : ℝ} (h : L ≤ L') {g : E3 → ℝ} (hg : VanishOut L g) : VanishOut L' g :=
  fun ξ ⟨i, hi⟩ => hg ξ ⟨i, lt_of_le_of_lt h hi⟩

theorem testPair_cube (σ : T) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ μ ν, VanishOut L (σ.1.1 μ ν)) ∧ VanishOut L σ.1.2 := by
  have hK : IsCompact ((⋃ μ : Fin 3, ⋃ ν : Fin 3, tsupport (σ.1.1 μ ν)) ∪ tsupport σ.1.2) :=
    (isCompact_iUnion fun μ => isCompact_iUnion fun ν => σ.isTestPair.compact_f μ ν).union
      σ.isTestPair.compact_h
  obtain ⟨L, hL, hLK⟩ := cube_of_compact hK
  refine ⟨L, hL, fun μ ν => vanishOut_of_tsupport hLK fun x hx => ?_,
    vanishOut_of_tsupport hLK fun x hx => Or.inr hx⟩
  exact Or.inl (Set.mem_iUnion.2 ⟨μ, Set.mem_iUnion.2 ⟨ν, hx⟩⟩)

theorem testPair_bound (σ : T) : ∃ M : ℝ, (∀ μ ν ξ, |σ.1.1 μ ν ξ| ≤ M) ∧ ∀ ξ, |σ.1.2 ξ| ≤ M := by
  have hf : ∀ μ ν, ∃ C, ∀ x, ‖σ.1.1 μ ν x‖ ≤ C := fun μ ν =>
    (σ.isTestPair.smooth_f μ ν).continuous.bounded_above_of_compact_support (σ.isTestPair.compact_f μ ν)
  choose C hC using hf
  obtain ⟨Ch, hCh⟩ :=
    σ.isTestPair.smooth_h.continuous.bounded_above_of_compact_support σ.isTestPair.compact_h
  have hS0 : 0 ≤ ∑ μ, ∑ ν, |C μ ν| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ μ, ∑ ν, |C μ ν| + |Ch|, fun μ ν ξ => ?_, fun ξ => ?_⟩
  · have h1 : |C μ ν| ≤ ∑ ν', |C μ ν'| :=
      Finset.single_le_sum (f := fun ν' => |C μ ν'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
    have h2 : ∑ ν', |C μ ν'| ≤ ∑ μ', ∑ ν', |C μ' ν'| :=
      Finset.single_le_sum (f := fun μ' => ∑ ν', |C μ' ν'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
    have h3 := hC μ ν ξ
    rw [Real.norm_eq_abs] at h3
    linarith [le_abs_self (C μ ν), abs_nonneg Ch]
  · have h3 := hCh ξ
    rw [Real.norm_eq_abs] at h3
    linarith [le_abs_self Ch]

theorem rsum_le {ε a0 L M : ℝ} (hε : 0 < ε) (hεa : ε ≤ a0) (hL : 0 ≤ L) (σ : T)
    (hV : ∀ μ ν, VanishOut L (σ.1.1 μ ν)) (hM : ∀ μ ν ξ, |σ.1.1 μ ν ξ| ≤ M) :
    ε ^ 3 * ∑' p : Plaq ℤ, (σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p)) ^ 2 ≤ 3 * M ^ 2 * (2 * L + 5 * a0) ^ 3 :=
  plaq_sum_le hε hεa hL (G := fun d => σ.1.1 d.1.1 d.1.2) (fun _ => hV _ _) (fun _ _ => hM _ _ _)

theorem esum_le {ε a0 L M : ℝ} (hε : 0 < ε) (hεa : ε ≤ a0) (hL : 0 ≤ L) (σ : T)
    (hV : VanishOut L σ.1.2) (hM : ∀ ξ, |σ.1.2 ξ| ≤ M) :
    ε ^ 3 * ∑' z : Site ℤ, |σ.1.2 (sitePos ε z)| ≤ M * (2 * L + 5 * a0) ^ 3 :=
  site_sum_le hε hεa hL hV hM

theorem bddR (a0 : ℝ) (ha0 : 0 < a0) (N0 : ℕ) (σ : T) :
    BddAbove (Set.range fun N : {N : ℕ // N0 ≤ N} =>
      Real.sqrt (eps a0 N ^ 3 * ∑' p : Plaq ℤ, (σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre (eps a0 N) p)) ^ 2)) := by
  obtain ⟨L, hL, hVf, -⟩ := testPair_cube σ
  obtain ⟨M, hMf, -⟩ := testPair_bound σ
  refine ⟨Real.sqrt (3 * M ^ 2 * (2 * L + 5 * a0) ^ 3), ?_⟩
  rintro _ ⟨N, rfl⟩
  exact Real.sqrt_le_sqrt (rsum_le (eps_pos ha0 N) (eps_le a0 ha0 N) hL σ hVf hMf)

theorem bddE (a0 : ℝ) (ha0 : 0 < a0) (N0 : ℕ) (σ : T) :
    BddAbove (Set.range fun N : {N : ℕ // N0 ≤ N} =>
      eps a0 N ^ 3 * ∑' z : Site ℤ, |σ.1.2 (sitePos (eps a0 N) z)|) := by
  obtain ⟨L, hL, -, hVh⟩ := testPair_cube σ
  obtain ⟨M, -, hMh⟩ := testPair_bound σ
  refine ⟨M * (2 * L + 5 * a0) ^ 3, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact esum_le (eps_pos ha0 N) (eps_le a0 ha0 N) hL σ hVh hMh

theorem Rnorm_nonneg (a0 : ℝ) (N0 : ℕ) (σ : T) : 0 ≤ Rnorm a0 N0 σ :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

theorem Enorm_nonneg (a0 : ℝ) (ha0 : 0 < a0) (N0 : ℕ) (σ : T) : 0 ≤ Enorm a0 N0 σ :=
  Real.iSup_nonneg fun _ => mul_nonneg (pow_nonneg (eps_pos ha0 _).le 3) (tsum_nonneg fun _ => abs_nonneg _)

theorem supNorm_nonneg (gd : ℝ → ℝ) : 0 ≤ supNorm gd := Real.iSup_nonneg fun _ => abs_nonneg _

theorem pairNorm_nonneg (a0 : ℝ) (ha0 : 0 < a0) (N0 : ℕ) (gd : ℝ → ℝ) (σ : T) : 0 ≤ pairNorm a0 N0 gd σ :=
  add_nonneg (Rnorm_nonneg a0 N0 σ) (mul_nonneg (supNorm_nonneg gd) (Enorm_nonneg a0 ha0 N0 σ))

theorem sqrt_sum_add_le {ι : Type*} (s : Finset ι) {w : ℝ} (hw : 0 ≤ w) (f g : ι → ℝ) :
    Real.sqrt (w * ∑ i ∈ s, (f i + g i) ^ 2)
      ≤ Real.sqrt (w * ∑ i ∈ s, f i ^ 2) + Real.sqrt (w * ∑ i ∈ s, g i ^ 2) := by
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw, Real.sqrt_mul hw, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt s f g
  have hA := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (f i) : 0 ≤ ∑ i ∈ s, f i ^ 2)
  have hB := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (g i) : 0 ≤ ∑ i ∈ s, g i ^ 2)
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have e : ∑ i ∈ s, (f i + g i) ^ 2 = ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    have h : ∀ i, (f i + g i) ^ 2 = f i ^ 2 + 2 * (f i * g i) + g i ^ 2 := fun i => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e]
  nlinarith

theorem Rnorm_add (a0 : ℝ) (ha0 : 0 < a0) (N0 : ℕ) (σ σ' : T) :
    Rnorm a0 N0 (σ + σ') ≤ Rnorm a0 N0 σ + Rnorm a0 N0 σ' := by
  have : Nonempty {N : ℕ // N0 ≤ N} := ⟨⟨N0, le_rfl⟩⟩
  obtain ⟨L1, hL1, hV1, -⟩ := testPair_cube σ
  obtain ⟨L2, hL2, hV2, -⟩ := testPair_cube σ'
  set L := max L1 L2
  have hVa : ∀ μ ν, VanishOut L (σ.1.1 μ ν) := fun μ ν => vanishOut_mono (le_max_left _ _) (hV1 μ ν)
  have hVb : ∀ μ ν, VanishOut L (σ'.1.1 μ ν) := fun μ ν => vanishOut_mono (le_max_right _ _) (hV2 μ ν)
  have hVs : ∀ μ ν, VanishOut L ((σ + σ').1.1 μ ν) := fun μ ν ξ hξ => by
    show σ.1.1 μ ν ξ + σ'.1.1 μ ν ξ = 0
    rw [hVa μ ν ξ hξ, hVb μ ν ξ hξ, add_zero]
  unfold Rnorm
  refine ciSup_le fun N => ?_
  have hε := eps_pos ha0 N
  refine le_trans ?_ (add_le_add (le_ciSup (bddR a0 ha0 N0 σ) N) (le_ciSup (bddR a0 ha0 N0 σ') N))
  rw [plaq_tsum_eq hε (G := fun d => (σ + σ').1.1 d.1.1 d.1.2) (fun d => hVs _ _) (fun r => r ^ 2)
      (by norm_num),
    plaq_tsum_eq hε (G := fun d => σ.1.1 d.1.1 d.1.2) (fun d => hVa _ _) (fun r => r ^ 2) (by norm_num),
    plaq_tsum_eq hε (G := fun d => σ'.1.1 d.1.1 d.1.2) (fun d => hVb _ _) (fun r => r ^ 2) (by norm_num)]
  exact sqrt_sum_add_le _ (pow_nonneg hε.le 3) _ _

theorem Enorm_add (a0 : ℝ) (ha0 : 0 < a0) (N0 : ℕ) (σ σ' : T) :
    Enorm a0 N0 (σ + σ') ≤ Enorm a0 N0 σ + Enorm a0 N0 σ' := by
  have : Nonempty {N : ℕ // N0 ≤ N} := ⟨⟨N0, le_rfl⟩⟩
  obtain ⟨L1, hL1, -, hV1⟩ := testPair_cube σ
  obtain ⟨L2, hL2, -, hV2⟩ := testPair_cube σ'
  set L := max L1 L2
  have hVa : VanishOut L σ.1.2 := vanishOut_mono (le_max_left _ _) hV1
  have hVb : VanishOut L σ'.1.2 := vanishOut_mono (le_max_right _ _) hV2
  have hVs : VanishOut L (σ + σ').1.2 := fun ξ hξ => by
    show σ.1.2 ξ + σ'.1.2 ξ = 0
    rw [hVa ξ hξ, hVb ξ hξ, add_zero]
  unfold Enorm
  refine ciSup_le fun N => ?_
  have hε := eps_pos ha0 N
  refine le_trans ?_ (add_le_add (le_ciSup (bddE a0 ha0 N0 σ) N) (le_ciSup (bddE a0 ha0 N0 σ') N))
  rw [site_tsum_eq hε hVs (fun r => |r|) abs_zero, site_tsum_eq hε hVa (fun r => |r|) abs_zero,
    site_tsum_eq hε hVb (fun r => |r|) abs_zero, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (pow_nonneg hε.le 3)
  exact abs_add_le _ _

theorem Rnorm_smul (a0 : ℝ) (N0 : ℕ) (c : ℝ) (σ : T) : Rnorm a0 N0 (c • σ) = |c| * Rnorm a0 N0 σ := by
  unfold Rnorm
  rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]
  congr 1
  funext N
  show Real.sqrt (eps a0 N ^ 3 * ∑' p : Plaq ℤ, (c * σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre (eps a0 N) p)) ^ 2)
    = |c| * Real.sqrt (eps a0 N ^ 3 * ∑' p : Plaq ℤ, (σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre (eps a0 N) p)) ^ 2)
  simp_rw [mul_pow c]
  rw [tsum_mul_left, mul_left_comm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem Enorm_smul (a0 : ℝ) (N0 : ℕ) (c : ℝ) (σ : T) : Enorm a0 N0 (c • σ) = |c| * Enorm a0 N0 σ := by
  unfold Enorm
  rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]
  congr 1
  funext N
  show eps a0 N ^ 3 * ∑' z : Site ℤ, |c * σ.1.2 (sitePos (eps a0 N) z)|
    = |c| * (eps a0 N ^ 3 * ∑' z : Site ℤ, |σ.1.2 (sitePos (eps a0 N) z)|)
  simp_rw [abs_mul c]
  rw [tsum_mul_left, mul_left_comm]

theorem unif_of_iteratedFDeriv_zero {F : ℕ → E3 → ℝ} {f : E3 → ℝ}
    (h : TendstoUniformly (fun n => iteratedFDeriv ℝ 0 (F n)) (iteratedFDeriv ℝ 0 f) atTop) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ ξ, |F n ξ - f ξ| ≤ δ := by
  rw [Metric.tendstoUniformly_iff] at h
  intro δ hδ
  filter_upwards [h δ hδ] with n hn ξ
  have := hn ξ
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.dist_map,
    Real.dist_eq] at this
  rw [abs_sub_comm]
  exact this.le

theorem admissible_pairNorm (a0 : ℝ) (ha0 : 0 < a0) (N0 : ℕ) (gd : ℝ → ℝ) :
    Admissible (pairNorm a0 N0 gd) := by
  have : Nonempty {N : ℕ // N0 ≤ N} := ⟨⟨N0, le_rfl⟩⟩
  intro σs σ hconv
  obtain ⟨⟨K, hK, hKs⟩, hder⟩ := hconv
  obtain ⟨L1, hL1, hL1K⟩ := cube_of_compact hK
  obtain ⟨L2, hL2, hVf, hVh⟩ := testPair_cube σ
  set L := max L1 L2 with hLdef
  have hL : 0 ≤ L := le_trans hL1 (le_max_left _ _)
  have hVd : ∀ n μ ν, VanishOut L ((σs n - σ).1.1 μ ν) := fun n μ ν ξ hξ => by
    show (σs n).1.1 μ ν ξ - σ.1.1 μ ν ξ = 0
    rw [vanishOut_of_tsupport hL1K ((hKs n).1 μ ν) ξ
        (let ⟨i, hi⟩ := hξ; ⟨i, lt_of_le_of_lt (le_max_left _ _) hi⟩),
      vanishOut_mono (le_max_right _ _) (hVf μ ν) ξ hξ, sub_zero]
  have hVe : ∀ n, VanishOut L (σs n - σ).1.2 := fun n ξ hξ => by
    show (σs n).1.2 ξ - σ.1.2 ξ = 0
    rw [vanishOut_of_tsupport hL1K (hKs n).2 ξ
        (let ⟨i, hi⟩ := hξ; ⟨i, lt_of_le_of_lt (le_max_left _ _) hi⟩),
      vanishOut_mono (le_max_right _ _) hVh ξ hξ, sub_zero]
  have hu : ∀ δ > 0, ∀ᶠ n in atTop, (∀ μ ν ξ, |(σs n - σ).1.1 μ ν ξ| ≤ δ) ∧
      ∀ ξ, |(σs n - σ).1.2 ξ| ≤ δ := by
    intro δ hδ
    have h1 : ∀ᶠ n in atTop, ∀ μ ν ξ, |(σs n).1.1 μ ν ξ - σ.1.1 μ ν ξ| ≤ δ := by
      rw [eventually_all]; intro μ
      rw [eventually_all]; intro ν
      exact unif_of_iteratedFDeriv_zero ((hder 0).1 μ ν) δ hδ
    have h2 : ∀ᶠ n in atTop, ∀ ξ, |(σs n).1.2 ξ - σ.1.2 ξ| ≤ δ :=
      unif_of_iteratedFDeriv_zero (hder 0).2 δ hδ
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1, hn2⟩
  set C := (2 * L + 5 * a0) ^ 3 with hC
  have hC0 : 0 ≤ C := by positivity
  set S := supNorm gd with hS
  have hS0 : 0 ≤ S := supNorm_nonneg gd
  set X := Real.sqrt (3 * C) + S * C with hX
  have hX0 : 0 ≤ X := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hS0 hC0)
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η / (2 * (X + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  filter_upwards [hu δ hδ] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pairNorm_nonneg a0 ha0 N0 gd _)]
  have hR : Rnorm a0 N0 (σs n - σ) ≤ δ * Real.sqrt (3 * C) := by
    unfold Rnorm
    refine ciSup_le fun N => ?_
    have h := plaq_sum_le (eps_pos ha0 N) (eps_le a0 ha0 N) hL
      (G := fun d => (σs n - σ).1.1 d.1.1 d.1.2) (fun d => hVd n _ _) (fun d ξ => hn.1 _ _ _)
    refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
    rw [show 3 * δ ^ 2 * (2 * L + 5 * a0) ^ 3 = δ ^ 2 * (3 * C) by rw [hC]; ring,
      Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  have hE : Enorm a0 N0 (σs n - σ) ≤ δ * C := by
    unfold Enorm
    refine ciSup_le fun N => ?_
    exact site_sum_le (eps_pos ha0 N) (eps_le a0 ha0 N) hL (hVe n) hn.2
  have h1 : pairNorm a0 N0 gd (σs n - σ) ≤ δ * X := by
    unfold pairNorm
    have := mul_le_mul_of_nonneg_left hE hS0
    rw [hX]
    nlinarith
  have h2 : δ * X < η := by
    rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

theorem le_sq_add_of_forall {V R Q : ℝ} (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (h : ∀ l : ℝ, 0 < l → V ≤ (1 + l) * R ^ 2 + (1 + l⁻¹) * Q ^ 2) : V ≤ (R + Q) ^ 2 := by
  have hb : ∀ δ : ℝ, 0 < δ → V ≤ (R + Q + 2 * δ) ^ 2 := by
    intro δ hδ
    have hR' : 0 < R + δ := by linarith
    have hQ' : 0 < Q + δ := by linarith
    have hl : 0 < (Q + δ) / (R + δ) := div_pos hQ' hR'
    have h1 := h _ hl
    have h2 : (1 + (Q + δ) / (R + δ)) * R ^ 2 ≤ (1 + (Q + δ) / (R + δ)) * (R + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR (by linarith) 2) (by positivity)
    have h3 : (1 + ((Q + δ) / (R + δ))⁻¹) * Q ^ 2 ≤ (1 + ((Q + δ) / (R + δ))⁻¹) * (Q + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ (by linarith) 2) (by positivity)
    have e : (1 + (Q + δ) / (R + δ)) * (R + δ) ^ 2 + (1 + ((Q + δ) / (R + δ))⁻¹) * (Q + δ) ^ 2
        = (R + Q + 2 * δ) ^ 2 := by
      rw [inv_div]
      field_simp
      ring
    linarith
  have hlim : Tendsto (fun δ : ℝ => (R + Q + 2 * δ) ^ 2) (𝓝[>] 0) (𝓝 ((R + Q) ^ 2)) := by
    have hc : Continuous fun δ : ℝ => (R + Q + 2 * δ) ^ 2 := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hb δ hδ)

theorem Phi_split (ε : ℝ) (gd : ℝ → ℝ) (σ : T) (ω : Cfg ℤ) :
    Phi ε gd σ ω = Phi ε (fun _ => 0) σ ω + ε ^ 3 * ∑' z : Site ℤ, σ.1.2 (sitePos ε z) * gd (ω.2 z) := by
  unfold Phi
  simp only [mul_zero, tsum_zero, add_zero]

theorem rpow_three_halves_sq {ε : ℝ} (hε : 0 < ε) : (ε ^ (3 / 2 : ℝ)) ^ 2 = ε ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  norm_num

end MomentsP8

namespace HiggsIF

open MomentsP8

theorem gaussianMoments_of_domination (hGD : GaussianDomination) : GaussianMoments := by
  intro c n _ hn a
  set μ := TorusLibF.muT n c with hμ
  set Z := μ.real Set.univ with hZdef
  have hZ : 0 < Z := TorusLibF.muT_real_pos n c
  have hZi : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZ.le
  set s := ∑ p, a p ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hXm := measurable_lin n a

  have hexpI : ∀ t : ℝ, Integrable (fun ω : Cfg (ZMod n) => Real.exp (t * ∑ p, a p * ω.1 p)) μ := by
    intro t
    have h := integrable_exp_lin n c (fun p => t * a p)
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [Finset.mul_sum, mul_assoc]
  have hexpB : ∀ t : ℝ, Z⁻¹ * ∫ ω, Real.exp (t * ∑ p, a p * ω.1 p) ∂μ ≤ Real.exp (t ^ 2 * s / 2) := by
    intro t
    have h := hGD c n hn (fun p => t * a p)
    rw [TorusLibF.torusExp_eq n c _ (integrable_exp_lin n c _), smul_eq_mul] at h
    have e1 : (fun ω : Cfg (ZMod n) => Real.exp (∑ p, t * a p * ω.1 p))
        = fun ω => Real.exp (t * ∑ p, a p * ω.1 p) := by
      funext ω; simp only [Finset.mul_sum, mul_assoc]
    have e2 : 1 / 2 * ∑ p, (t * a p) ^ 2 = t ^ 2 * s / 2 := by
      rw [hs]
      simp only [mul_pow]
      rw [← Finset.mul_sum]
      ring
    rw [e1, e2] at h
    exact h

  have hcoshB : ∀ t : ℝ, Z⁻¹ * ∫ ω, (Real.exp (t * ∑ p, a p * ω.1 p)
      + Real.exp ((-t) * ∑ p, a p * ω.1 p)) ∂μ ≤ 2 * Real.exp (t ^ 2 * s / 2) := by
    intro t
    rw [integral_add (hexpI t) (hexpI (-t)), mul_add]
    have h1 := hexpB t
    have h2 := hexpB (-t)
    rw [neg_sq] at h2
    linarith
  refine ⟨?_, ?_, ?_⟩
  ·
    unfold HiggsIF.torusExp
    rw [torusIntegral_lin_eq_zero, smul_zero]
  ·
    rw [TorusLibF.torusExp_eq n c _ (TorusLibF.integrable_lin_sq n c a), smul_eq_mul]
    set V := Z⁻¹ * ∫ ω, (∑ p, a p * ω.1 p) ^ 2 ∂μ with hV
    have hbound : ∀ t : ℝ, 0 < t → V ≤ s * Real.exp (t ^ 2 * s / 2) := by
      intro t ht
      have hpt : ∀ ω : Cfg (ZMod n), t ^ 2 * (∑ p, a p * ω.1 p) ^ 2
          ≤ Real.exp (t * ∑ p, a p * ω.1 p) + Real.exp ((-t) * ∑ p, a p * ω.1 p) - 2 := by
        intro ω
        have h := one_add_sq_div_two_le_cosh (t * ∑ p, a p * ω.1 p)
        rw [Real.cosh_eq, ← neg_mul] at h
        nlinarith
      have hA : Integrable (fun ω : Cfg (ZMod n) => Real.exp (t * ∑ p, a p * ω.1 p)
          + Real.exp ((-t) * ∑ p, a p * ω.1 p)) μ := (hexpI t).add (hexpI (-t))
      have hB : Integrable (fun ω : Cfg (ZMod n) => Real.exp (t * ∑ p, a p * ω.1 p)
          + Real.exp ((-t) * ∑ p, a p * ω.1 p) - 2) μ := hA.sub (integrable_const (2 : ℝ))
      have hL : Integrable (fun ω : Cfg (ZMod n) => t ^ 2 * (∑ p, a p * ω.1 p) ^ 2) μ :=
        (TorusLibF.integrable_lin_sq n c a).const_mul (t ^ 2)
      have hint := integral_mono hL hB hpt
      rw [integral_const_mul, integral_sub hA (integrable_const _),
        integral_const, smul_eq_mul] at hint
      have hm := mul_le_mul_of_nonneg_left hint hZi
      have hc := hcoshB t
      have hZZ : Z⁻¹ * (Z * 2) = 2 := by field_simp
      have hu : Real.exp (t ^ 2 * s / 2) - 1 ≤ t ^ 2 * s / 2 * Real.exp (t ^ 2 * s / 2) := by
        have h1 := Real.add_one_le_exp (-(t ^ 2 * s / 2))
        have h2 : Real.exp (-(t ^ 2 * s / 2)) * Real.exp (t ^ 2 * s / 2) = 1 := by
          rw [← Real.exp_add]; simp
        have h3 := Real.exp_pos (t ^ 2 * s / 2)
        nlinarith
      have ht2 : 0 < t ^ 2 := by positivity
      have key : t ^ 2 * V ≤ t ^ 2 * (s * Real.exp (t ^ 2 * s / 2)) := by
        have e : Z⁻¹ * (t ^ 2 * ∫ ω, (∑ p, a p * ω.1 p) ^ 2 ∂μ) = t ^ 2 * V := by rw [hV]; ring
        rw [mul_sub, hZZ, e] at hm
        nlinarith
      exact le_of_mul_le_mul_left key ht2
    have hlim : Tendsto (fun t : ℝ => s * Real.exp (t ^ 2 * s / 2)) (𝓝[>] 0) (𝓝 s) := by
      have hc : Continuous fun t : ℝ => s * Real.exp (t ^ 2 * s / 2) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hbound t ht)
  ·
    intro k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _

    have hpt : ∀ (t : ℝ) (ω : Cfg (ZMod n)), t ^ (2 * k) * (∑ p, a p * ω.1 p) ^ (2 * k)
        ≤ ((2 * k).factorial : ℝ) / 2 * (Real.exp (t * ∑ p, a p * ω.1 p)
          + Real.exp ((-t) * ∑ p, a p * ω.1 p)) := by
      intro t ω
      have h := pow_div_factorial_le_cosh (t * ∑ p, a p * ω.1 p) k
      rw [Real.cosh_eq, ← neg_mul, div_le_iff₀ hfac, mul_pow] at h
      linarith
    have hI2k : Integrable (fun ω : Cfg (ZMod n) => (∑ p, a p * ω.1 p) ^ (2 * k)) μ := by
      refine (((hexpI 1).add (hexpI (-1))).const_mul (((2 * k).factorial : ℝ) / 2)).mono'
        (hXm.pow_const _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      have h := hpt 1 ω
      rw [one_pow, one_mul] at h
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)]
      exact h
    rw [TorusLibF.torusExp_eq n c _ hI2k, smul_eq_mul]
    set V := Z⁻¹ * ∫ ω, (∑ p, a p * ω.1 p) ^ (2 * k) ∂μ with hV
    have hbound : ∀ t : ℝ, t ^ (2 * k) * V ≤ ((2 * k).factorial : ℝ) * Real.exp (t ^ 2 * s / 2) := by
      intro t
      have hA : Integrable (fun ω : Cfg (ZMod n) => ((2 * k).factorial : ℝ) / 2 *
          (Real.exp (t * ∑ p, a p * ω.1 p) + Real.exp ((-t) * ∑ p, a p * ω.1 p))) μ :=
        ((hexpI t).add (hexpI (-t))).const_mul _
      have hL : Integrable (fun ω : Cfg (ZMod n) => t ^ (2 * k) * (∑ p, a p * ω.1 p) ^ (2 * k)) μ :=
        hI2k.const_mul _
      have hint := integral_mono hL hA (hpt t)
      rw [integral_const_mul, integral_const_mul] at hint
      have hm := mul_le_mul_of_nonneg_left hint hZi
      have hc := hcoshB t
      have e1 : Z⁻¹ * (t ^ (2 * k) * ∫ ω, (∑ p, a p * ω.1 p) ^ (2 * k) ∂μ) = t ^ (2 * k) * V := by
        rw [hV]; ring
      have e2 : Z⁻¹ * (((2 * k).factorial : ℝ) / 2 * ∫ ω, (Real.exp (t * ∑ p, a p * ω.1 p)
          + Real.exp ((-t) * ∑ p, a p * ω.1 p)) ∂μ)
          = ((2 * k).factorial : ℝ) / 2 * (Z⁻¹ * ∫ ω, (Real.exp (t * ∑ p, a p * ω.1 p)
          + Real.exp ((-t) * ∑ p, a p * ω.1 p)) ∂μ) := by ring
      rw [e1, e2] at hm
      nlinarith
    rcases hs0.lt_or_eq with hspos | hszero
    ·
      set τ : ℝ := 2 * k / s with hτ
      have hτpos : 0 < τ := by positivity
      have h := hbound (Real.sqrt τ)
      rw [pow_mul, Real.sq_sqrt hτpos.le] at h
      have e3 : τ * s / 2 = k := by rw [hτ]; field_simp
      rw [e3, ← Real.exp_one_pow] at h
      have e4 : (Real.exp 1 * s / (2 * k : ℝ)) ^ k = Real.exp 1 ^ k / τ ^ k := by
        rw [hτ, div_pow, div_pow, mul_pow]
        field_simp
      rw [e4, ← mul_div_assoc, le_div_iff₀ (pow_pos hτpos k)]
      linarith
    ·
      have ha : ∀ p, a p = 0 := by
        intro p
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (a p))).mp hszero.symm p
          (Finset.mem_univ p)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hX0 : (fun ω : Cfg (ZMod n) => (∑ p, a p * ω.1 p) ^ (2 * k)) = fun _ => 0 := by
        funext ω
        simp only [ha, zero_mul, Finset.sum_const_zero]
        exact zero_pow (by omega)
      have hV0 : V = 0 := by rw [hV, hX0]; simp
      rw [hV0, ← hszero, mul_zero, zero_div, zero_pow (by omega), mul_zero]

theorem torusEstimate_of_moments (hGM : GaussianMoments) : TorusEstimate := by
  intro c a0 N0 gd ha0 hgdm hgdb σ N hN n _ hn hfit
  set ε := eps a0 N with hεdef
  have hε : 0 < ε := eps_pos ha0 N
  set μ := TorusLibF.muT n c with hμ
  set Z := μ.real Set.univ with hZdef
  have hZ : 0 < Z := TorusLibF.muT_real_pos n c
  have hZi : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZ.le

  set a : Plaq (ZMod n) → ℝ := fun p => HiggsBridge.coeffIF_B ε σ (HiggsBridge.repPlaq_B n p) with ha
  set R := Rnorm a0 N0 σ with hRdef
  have hR0 : 0 ≤ R := Rnorm_nonneg a0 N0 σ
  have hsumR : ∑ p, a p ^ 2 ≤ R ^ 2 := by
    have e1 : ∑ p, a p ^ 2 = ∑' q : Plaq ℤ, HiggsBridge.coeffIF_B ε σ q ^ 2 :=
      (HiggsBridge.tsum_plaq_eq_sum_B ε hε n (fun q => HiggsBridge.coeffIF_B ε σ q ^ 2)
        (fun q hq => by
          rw [HiggsBridge.coeffIF_eq_zero_B ε n σ hfit q hq]
          ring)).symm
    have e2 : ∑' q : Plaq ℤ, HiggsBridge.coeffIF_B ε σ q ^ 2
        = ε ^ 3 * ∑' q : Plaq ℤ, (σ.1.1 q.2.1.1 q.2.1.2 (plaqCentre ε q)) ^ 2 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun q => ?_
      unfold HiggsBridge.coeffIF_B
      rw [mul_pow, rpow_three_halves_sq hε]
    have h3 : Real.sqrt (ε ^ 3 * ∑' q : Plaq ℤ, (σ.1.1 q.2.1.1 q.2.1.2 (plaqCentre ε q)) ^ 2) ≤ R :=
      le_ciSup (bddR a0 ha0 N0 σ) ⟨N, hN⟩
    rw [e1, e2]
    exact (Real.sqrt_le_left hR0).mp h3
  have hY2 : torusExp (ZMod n) c (fun ω => (∑ p, a p * ω.1 p) ^ 2) ≤ R ^ 2 :=
    ((hGM c n hn a).2.1).trans hsumR
  have hY2I := TorusLibF.integrable_lin_sq n c a
  rw [TorusLibF.torusExp_eq n c _ hY2I, smul_eq_mul, ← hμ, ← hZdef] at hY2

  obtain ⟨L, hL, -, hVh⟩ := testPair_cube σ
  set S := supNorm gd with hSdef
  have hS0 : 0 ≤ S := supNorm_nonneg gd
  set E := Enorm a0 N0 σ with hEdef
  have hE0 : 0 ≤ E := Enorm_nonneg a0 ha0 N0 σ
  obtain ⟨Cg, hCg⟩ := hgdb
  have hgdS : ∀ r, |gd r| ≤ S := fun r =>
    le_ciSup (f := fun r => |gd r|) ⟨Cg, by rintro _ ⟨r', rfl⟩; exact hCg r'⟩ r
  set D : Cfg (ZMod n) → ℝ := fun ω =>
    ε ^ 3 * ∑' z : Site ℤ, σ.1.2 (sitePos ε z) * gd (ω.2 (castSite n z)) with hD
  have hDsum : ∀ ω, D ω = ε ^ 3 * ∑ z ∈ boxZ (boxM L ε), σ.1.2 (sitePos ε z) * gd (ω.2 (castSite n z)) :=
    fun ω => by
      simp only [hD]
      rw [tsum_eq_sum fun z hz => by rw [site_zero hε hVh z hz, zero_mul]]
  have hDm : Measurable D := by
    have : D = fun ω => ε ^ 3 * ∑ z ∈ boxZ (boxM L ε), σ.1.2 (sitePos ε z) * gd (ω.2 (castSite n z)) :=
      funext hDsum
    rw [this]
    exact measurable_const.mul (Finset.measurable_sum _ fun z _ =>
      measurable_const.mul (hgdm.comp ((measurable_pi_apply _).comp measurable_snd)))
  have hDle : ∀ ω, |D ω| ≤ S * E := by
    intro ω
    rw [hDsum ω, abs_mul, abs_of_nonneg (pow_nonneg hε.le 3)]
    have h1 : |∑ z ∈ boxZ (boxM L ε), σ.1.2 (sitePos ε z) * gd (ω.2 (castSite n z))|
        ≤ ∑ z ∈ boxZ (boxM L ε), |σ.1.2 (sitePos ε z)| * S :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgdS _) (abs_nonneg _))
    have h2 : ε ^ 3 * ∑ z ∈ boxZ (boxM L ε), |σ.1.2 (sitePos ε z)| ≤ E := by
      rw [← site_tsum_eq hε hVh (fun r => |r|) abs_zero]
      exact le_ciSup (bddE a0 ha0 N0 σ) ⟨N, hN⟩
    calc ε ^ 3 * |∑ z ∈ boxZ (boxM L ε), σ.1.2 (sitePos ε z) * gd (ω.2 (castSite n z))|
        ≤ ε ^ 3 * ∑ z ∈ boxZ (boxM L ε), |σ.1.2 (sitePos ε z)| * S :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hε.le 3)
      _ = S * (ε ^ 3 * ∑ z ∈ boxZ (boxM L ε), |σ.1.2 (sitePos ε z)|) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ S * E := mul_le_mul_of_nonneg_left h2 hS0
  have hD2I : Integrable (fun ω => D ω ^ 2) μ :=
    Integrable.of_bound (hDm.pow_const 2).aestronglyMeasurable ((S * E) ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hDle ω) |>.trans' (by rw [sq_abs]))
  have hD2 : Z⁻¹ * ∫ ω, D ω ^ 2 ∂μ ≤ (S * E) ^ 2 := by
    have h := integral_mono hD2I (integrable_const ((S * E) ^ 2)) fun ω => by
      have := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hDle ω)
      rwa [sq_abs] at this
    rw [integral_const, smul_eq_mul] at h
    calc Z⁻¹ * ∫ ω, D ω ^ 2 ∂μ ≤ Z⁻¹ * (Z * (S * E) ^ 2) := mul_le_mul_of_nonneg_left h hZi
      _ = (S * E) ^ 2 := by field_simp

  have hsplit : (fun ω : Cfg (ZMod n) => (Phi ε gd σ (per n ω)) ^ 2)
      = fun ω => (∑ p, a p * ω.1 p + D ω) ^ 2 := by
    funext ω
    rw [Phi_split, HiggsBridge.Phi_per_eq_B ε hε n σ hfit ω]
    rfl
  have hYm := measurable_lin n a
  have hPI : Integrable (fun ω : Cfg (ZMod n) => (∑ p, a p * ω.1 p + D ω) ^ 2) μ := by
    have hB : Integrable (fun ω : Cfg (ZMod n) => 2 * (∑ p, a p * ω.1 p) ^ 2 + 2 * D ω ^ 2) μ :=
      (hY2I.const_mul 2).add (hD2I.const_mul 2)
    refine hB.mono' ((hYm.add hDm).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (∑ p, a p * ω.1 p - D ω)]
  rw [hsplit, TorusLibF.torusExp_eq n c _ hPI, smul_eq_mul]

  have hV : Z⁻¹ * ∫ ω, (∑ p, a p * ω.1 p + D ω) ^ 2 ∂μ ≤ (R + S * E) ^ 2 := by
    refine le_sq_add_of_forall hR0 (mul_nonneg hS0 hE0) fun l hl => ?_
    have hpt : ∀ ω : Cfg (ZMod n), (∑ p, a p * ω.1 p + D ω) ^ 2
        ≤ (1 + l) * (∑ p, a p * ω.1 p) ^ 2 + (1 + l⁻¹) * D ω ^ 2 := by
      intro ω
      have h0 := mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg (l * ∑ p, a p * ω.1 p - D ω))
      have hll : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
      have e : l⁻¹ * (l * ∑ p, a p * ω.1 p - D ω) ^ 2
          = (l * l⁻¹) * (l * (∑ p, a p * ω.1 p) ^ 2) - 2 * (l * l⁻¹) * ((∑ p, a p * ω.1 p) * D ω)
            + l⁻¹ * D ω ^ 2 := by ring
      rw [e, hll] at h0
      nlinarith
    have hRI : Integrable (fun ω : Cfg (ZMod n) =>
        (1 + l) * (∑ p, a p * ω.1 p) ^ 2 + (1 + l⁻¹) * D ω ^ 2) μ :=
      (hY2I.const_mul _).add (hD2I.const_mul _)
    have h := integral_mono hPI hRI hpt
    rw [integral_add (hY2I.const_mul _) (hD2I.const_mul _), integral_const_mul, integral_const_mul] at h
    have h' := mul_le_mul_of_nonneg_left h hZi
    have e : Z⁻¹ * ((1 + l) * ∫ ω, (∑ p, a p * ω.1 p) ^ 2 ∂μ + (1 + l⁻¹) * ∫ ω, D ω ^ 2 ∂μ)
        = (1 + l) * (Z⁻¹ * ∫ ω, (∑ p, a p * ω.1 p) ^ 2 ∂μ) + (1 + l⁻¹) * (Z⁻¹ * ∫ ω, D ω ^ 2 ∂μ) := by ring
    rw [e] at h'
    have hl1 : 0 ≤ 1 + l := by linarith
    have hl2 : 0 ≤ 1 + l⁻¹ := by have := inv_nonneg.mpr hl.le; linarith
    have := mul_le_mul_of_nonneg_left hY2 hl1
    have := mul_le_mul_of_nonneg_left hD2 hl2
    rw [mul_pow] at *
    nlinarith
  calc Real.sqrt (Z⁻¹ * ∫ ω, (∑ p, a p * ω.1 p + D ω) ^ 2 ∂μ) ≤ Real.sqrt ((R + S * E) ^ 2) :=
        Real.sqrt_le_sqrt hV
    _ = R + S * E := Real.sqrt_sq (add_nonneg hR0 (mul_nonneg hS0 hE0))
    _ = pairNorm a0 N0 gd σ := rfl

theorem seminormFacts_proved : SeminormFacts := by
  intro a0 N0 gd ha0 _
  refine ⟨bddR a0 ha0 N0, bddE a0 ha0 N0, ⟨pairNorm_nonneg a0 ha0 N0 gd, fun σ σ' => ?_, fun c σ => ?_⟩,
    admissible_pairNorm a0 ha0 N0 gd⟩
  · unfold pairNorm
    have h1 := Rnorm_add a0 ha0 N0 σ σ'
    have h2 := mul_le_mul_of_nonneg_left (Enorm_add a0 ha0 N0 σ σ') (supNorm_nonneg gd)
    linarith
  · unfold pairNorm
    rw [Rnorm_smul, Enorm_smul]
    ring

end HiggsIF

end
