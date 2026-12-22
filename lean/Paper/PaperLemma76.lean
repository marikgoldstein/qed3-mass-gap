import ShipMain

/-!
# Lemma 9.6 of the paper (the last integral)

The labels are split in three parts: `V1` (regular), `V2` (deep), `V3` (fresh, or near failed ones). `O` is the set of the retained labels.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

variable {V1 V2 V3 : Type} [Fintype V1] [Fintype V2] [Fintype V3] [DecidableEq V1] [DecidableEq V2] [DecidableEq V3]

/-- the vector with its entries outside `O` replaced by 0. -/
def cutO {V : Type} [DecidableEq V] (O : Finset V) (q : V → ℝ) : V → ℝ := fun a => if a ∈ O then q a else 0

/-- the labels with their three parts. -/
def comb3 (q1 : V1 → ℝ) (q2 : V2 → ℝ) (q3 : V3 → ℝ) : V1 ⊕ V2 ⊕ V3 → ℝ := Sum.elim q1 (Sum.elim q2 q3)

/-- the region of integration: the retained labels are at most `P`, those of the third part at most `B'`. -/
def reg76 (O : Finset (V1 ⊕ V2 ⊕ V3)) (P B' : ℝ) : Set (V1 ⊕ V2 ⊕ V3 → ℝ) :=
  {q | (∀ a ∈ O, |q a| ≤ P) ∧ ∀ a : V3, |q (Sum.inr (Sum.inr a))| ≤ B'}

/-- the retained labels of the second and the third part. -/
def O23 (O : Finset (V1 ⊕ V2 ⊕ V3)) : Finset (V1 ⊕ V2 ⊕ V3) := O.filter fun a => a.isRight

/-- `|q_O|² ≤ |q_1|² + P² |(Lab₂ ∪ Lab₃) ∩ O|`. -/
theorem cutO_sq_le (O : Finset (V1 ⊕ V2 ⊕ V3)) {P B' : ℝ} {q : V1 ⊕ V2 ⊕ V3 → ℝ} (hq : q ∈ reg76 O P B') :
    cutO O q ⬝ᵥ cutO O q ≤ ∑ a : V1, q (Sum.inl a) ^ 2 + P ^ 2 * (O23 O).card := by
  have h1 : cutO O q ⬝ᵥ cutO O q = ∑ a : V1 ⊕ V2 ⊕ V3, if a ∈ O then q a ^ 2 else 0 := by
    unfold dotProduct cutO
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [h1, Fintype.sum_sum_type]
  refine add_le_add (Finset.sum_le_sum fun a _ => ?_) ?_
  · split_ifs
    · exact le_rfl
    · positivity
  · have h2 : (∑ a : V2 ⊕ V3, if (Sum.inr a : V1 ⊕ V2 ⊕ V3) ∈ O then q (Sum.inr a) ^ 2 else 0) =
        ∑ a ∈ O23 O, q a ^ 2 := by
      have h3 : ∑ a ∈ O23 O, q a ^ 2 = ∑ a : V1 ⊕ V2 ⊕ V3, if a ∈ O then (if a.isRight then q a ^ 2 else 0) else 0 := by
        unfold O23
        rw [Finset.sum_filter, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h3]
      conv_rhs => rw [Fintype.sum_sum_type]
      simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false, ite_self, Finset.sum_const_zero, zero_add, Sum.isRight_inr, ite_true]
    rw [h2]
    calc ∑ a ∈ O23 O, q a ^ 2 ≤ ∑ _a ∈ O23 O, P ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have := hq.1 a (Finset.mem_filter.mp ha).1
          exact sq_le_sq' (by linarith [abs_le.mp this |>.1]) (abs_le.mp this).2
      _ = P ^ 2 * (O23 O).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]


/-- the pointwise bound: on the region the Gaussian factor in `q_1` keeps half of its strength. -/
theorem exponent_le {c C P B' τ : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hτ : 0 ≤ τ) (hτ0 : τ ≤ c / (2 * C)) {Q : Matrix (V1 ⊕ V2 ⊕ V3) (V1 ⊕ V2 ⊕ V3) ℝ}
    (hQ : ∀ y, y ⬝ᵥ (Q *ᵥ y) ≤ C * (y ⬝ᵥ y)) (O : Finset (V1 ⊕ V2 ⊕ V3)) {q : V1 ⊕ V2 ⊕ V3 → ℝ} (hq : q ∈ reg76 O P B') :
    τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2 ≤
      -(c / 4) * ∑ a : V1, q (Sum.inl a) ^ 2 + C / 2 * (τ * P ^ 2 * (O23 O).card) := by
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have h1 := hQ (cutO O q)
  have h2 := cutO_sq_le O hq
  have hs : 0 ≤ ∑ a : V1, q (Sum.inl a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : τ * C ≤ c / 2 := by
    calc τ * C ≤ c / (2 * C) * C := mul_le_mul_of_nonneg_right hτ0 hC.le
      _ = c / 2 := by field_simp
  have h4 : cutO O q ⬝ᵥ (Q *ᵥ cutO O q) ≤ C * (∑ a : V1, q (Sum.inl a) ^ 2 + P ^ 2 * (O23 O).card) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
  have h5 : τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) ≤ τ / 2 * (C * (∑ a : V1, q (Sum.inl a) ^ 2 + P ^ 2 * (O23 O).card)) :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : τ * C * ∑ a : V1, q (Sum.inl a) ^ 2 ≤ c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2 := mul_le_mul_of_nonneg_right h3 hs
  nlinarith [h5, h6]

/-- `det Q ≤ C^|Lab|`. -/
theorem det_le_pow {V : Type} [Fintype V] [DecidableEq V] {c C : ℝ} (hc : 0 < c) {Q : Matrix V V ℝ} (hs : Q.IsSymm)
    (hf : ∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)) (hQ : ∀ y, y ⬝ᵥ (Q *ᵥ y) ≤ C * (y ⬝ᵥ y)) : Q.det ≤ C ^ Fintype.card V ∧ 0 < Q.det := by
  have hsym : ∀ (M : Matrix V V ℝ), M.IsSymm → M.IsHermitian := fun M h => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact h
  have hstar : ∀ y : V → ℝ, star y = y := fun y => by funext i; simp
  have hp : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hsym Q hs) fun y hy => ?_
    have h1 : 0 < y ⬝ᵥ y := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
      fun h3 => hy (dotProduct_self_eq_zero.mp h3.symm)
    rw [hstar]
    exact lt_of_lt_of_le (mul_pos hc h1) (hf y)
  refine ⟨?_, hp.det_pos⟩
  have h := PRF1P.DataA.det_le_smul_P1AS6 Q (1 : Matrix V V ℝ) hp C ?_
  · rwa [Matrix.det_smul, Matrix.det_one, mul_one] at h
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hsym _ ?_)) fun y => ?_
    · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hs]
    · rw [hstar, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      linarith [hQ y]


/-- the integral over all labels, part by part. -/
theorem lintegral_comb3 (F : (V1 ⊕ V2 ⊕ V3 → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q = ∫⁻ q1 : V1 → ℝ, ∫⁻ q3 : V3 → ℝ, ∫⁻ q2 : V2 → ℝ, F (comb3 q1 q2 q3) := by
  have e1 := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : V1 ⊕ V2 ⊕ V3 => ℝ)).lintegral_comp hF
  rw [← e1]
  have m1 : Measurable fun p : (V1 → ℝ) × (V2 ⊕ V3 → ℝ) => F ((MeasurableEquiv.sumPiEquivProdPi (fun _ : V1 ⊕ V2 ⊕ V3 => ℝ)).symm p) :=
    hF.comp (MeasurableEquiv.measurable _)
  rw [Measure.volume_eq_prod, lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun q1 => ?_
  have m2 : Measurable fun r : V2 ⊕ V3 → ℝ => F ((MeasurableEquiv.sumPiEquivProdPi (fun _ : V1 ⊕ V2 ⊕ V3 => ℝ)).symm (q1, r)) :=
    m1.comp (measurable_prodMk_left)
  have e2 := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : V2 ⊕ V3 => ℝ)).lintegral_comp m2
  rw [← e2]
  have m3 : Measurable fun p : (V2 → ℝ) × (V3 → ℝ) => F ((MeasurableEquiv.sumPiEquivProdPi (fun _ : V1 ⊕ V2 ⊕ V3 => ℝ)).symm
      (q1, (MeasurableEquiv.sumPiEquivProdPi (fun _ : V2 ⊕ V3 => ℝ)).symm p)) := m2.comp (MeasurableEquiv.measurable _)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ m3.aemeasurable]
  refine lintegral_congr fun q3 => lintegral_congr fun q2 => ?_
  congr 1

/-- the Gaussian integral over the first part. -/
theorem lintegral_gauss {V : Type} [Fintype V] {b : ℝ} (hb : 0 < b) :
    ∫⁻ q : V → ℝ, ENNReal.ofReal (Real.exp (-b * ∑ a, q a ^ 2)) = ENNReal.ofReal ((Real.pi / b) ^ ((Fintype.card V : ℝ) / 2)) := by
  have h1 : (fun q : V → ℝ => Real.exp (-b * ∑ a, q a ^ 2)) = fun q => ∏ a, Real.exp (-b * q a ^ 2) := by
    funext q
    rw [← Real.exp_sum, Finset.mul_sum]
  have hi : Integrable fun q : V → ℝ => Real.exp (-b * ∑ a, q a ^ 2) := by
    rw [h1]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hb)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  congr 1
  rw [h1, integral_fintype_prod_volume_eq_prod (fun _ : V => fun x : ℝ => Real.exp (-b * x ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- the volume of the window of the third part. -/
theorem lintegral_box {V : Type} [Fintype V] {B' : ℝ} (hB : 0 ≤ B') :
    ∫⁻ q : V → ℝ, Set.indicator {q : V → ℝ | ∀ a, |q a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) q = ENNReal.ofReal ((2 * B') ^ Fintype.card V) := by
  have h1 : {q : V → ℝ | ∀ a, |q a| ≤ B'} = Set.Icc (fun _ => -B') (fun _ => B') := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, abs_le]
    exact ⟨fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩, fun h a => ⟨h.1 a, h.2 a⟩⟩
  rw [h1, lintegral_indicator_const measurableSet_Icc, one_mul, Real.volume_Icc_pi]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by linarith)]
  congr 2
  ring


set_option maxHeartbeats 1000000 in
/-- **Lemma 9.6 (the last integral).** `C'` depends on `c`, `C` and the constant `K` of the integral of `f` only. -/
theorem lemma76 {c C K : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hK : 0 ≤ K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (V1 V2 V3 : Type) [Fintype V1] [Fintype V2] [Fintype V3] [DecidableEq V1] [DecidableEq V2] [DecidableEq V3]
      (Q : Matrix (V1 ⊕ V2 ⊕ V3) (V1 ⊕ V2 ⊕ V3) ℝ) (O : Finset (V1 ⊕ V2 ⊕ V3)) (f : (V1 ⊕ V2 ⊕ V3 → ℝ) → ℝ) (h P B' τ lam : ℝ),
      Q.IsSymm → (∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)) → (∀ y, y ⬝ᵥ (Q *ᵥ y) ≤ C * (y ⬝ᵥ y)) →
      0 ≤ h → 1 ≤ B' → 0 ≤ τ → τ ≤ c / (2 * C) → 1 ≤ lam → Measurable f → (∀ q, 0 ≤ f q) →
      (∀ q1 q3, ∫⁻ q2 : V2 → ℝ, ENNReal.ofReal (f (comb3 q1 q2 q3)) ≤ ENNReal.ofReal (Real.exp (K * h * Fintype.card V2))) →
      ∫ q in reg76 O P B', (2 * Real.pi * lam) ^ (-(Fintype.card (V1 ⊕ V2 ⊕ V3) : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
          Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2) * f q ≤
        Real.exp (C' * (Fintype.card (V1 ⊕ V2 ⊕ V3) + h * Fintype.card V2 + Fintype.card V3 * Real.log B' + τ * P ^ 2 * (O23 O).card)) := by
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  refine ⟨|Real.log C| + |Real.log (4 * Real.pi / c)| + 2 + K + C, by positivity, ?_⟩
  intro V1 V2 V3 _ _ _ _ _ _ Q O f h P B' τ lam hs hfl hQ hh hB hτ hτ0 hlam hfm hf hint
  set n : ℕ := Fintype.card (V1 ⊕ V2 ⊕ V3) with hn
  set m : ℝ := τ * P ^ 2 * (O23 O).card with hm
  have hm0 : 0 ≤ m := by positivity
  obtain ⟨hdet, hdet0⟩ := det_le_pow hc hs hfl hQ
  set D : ℝ := C ^ ((n : ℝ) / 2) * Real.exp (C / 2 * m) with hD
  have hD0 : 0 ≤ D := by positivity
  -- the pointwise bound
  have hpt : ∀ q ∈ reg76 O P B', (2 * Real.pi * lam) ^ (-(n : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
        Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2) * f q ≤
      D * Real.exp (-(c / 4) * ∑ a : V1, q (Sum.inl a) ^ 2) * f q := by
    intro q hq
    refine mul_le_mul_of_nonneg_right ?_ (hf q)
    have a1 : (2 * Real.pi * lam) ^ (-(n : ℝ) / 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
      · nlinarith [Real.pi_gt_three]
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    have a2 : Q.det ^ ((1 : ℝ) / 2) ≤ C ^ ((n : ℝ) / 2) := by
      calc Q.det ^ ((1 : ℝ) / 2) ≤ (C ^ n) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hdet0.le hdet (by norm_num)
        _ = C ^ ((n : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]; congr 1; ring
    have a3 := exponent_le hc hcC hτ hτ0 hQ O hq
    have a4 : Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2) ≤
        Real.exp (C / 2 * m) * Real.exp (-(c / 4) * ∑ a : V1, q (Sum.inl a) ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by rw [hm]; linarith)
    calc (2 * Real.pi * lam) ^ (-(n : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
          Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2)
        ≤ 1 * C ^ ((n : ℝ) / 2) * (Real.exp (C / 2 * m) * Real.exp (-(c / 4) * ∑ a : V1, q (Sum.inl a) ^ 2)) := by
          refine mul_le_mul (mul_le_mul a1 a2 (by positivity) zero_le_one) a4 (Real.exp_pos _).le (by positivity)
      _ = D * Real.exp (-(c / 4) * ∑ a : V1, q (Sum.inl a) ^ 2) := by rw [hD]; ring
  -- the bound as a lower integral over all labels
  set G : (V1 ⊕ V2 ⊕ V3 → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-(c / 4) * ∑ a : V1, q (Sum.inl a) ^ 2)) *
      Set.indicator {r : V3 → ℝ | ∀ a, |r a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) (fun a => q (Sum.inr (Sum.inr a))) * ENNReal.ofReal (f q) with hG
  have hbox : MeasurableSet {r : V3 → ℝ | ∀ a, |r a| ≤ B'} := by
    have : {r : V3 → ℝ | ∀ a, |r a| ≤ B'} = ⋂ a, {r : V3 → ℝ | |r a| ≤ B'} := by ext r; simp
    rw [this]
    exact MeasurableSet.iInter fun a => measurableSet_le (measurable_pi_apply a).abs measurable_const
  have hGm : Measurable G := by
    have g1 : Measurable fun q : V1 ⊕ V2 ⊕ V3 → ℝ => ENNReal.ofReal (Real.exp (-(c / 4) * ∑ a : V1, q (Sum.inl a) ^ 2)) := by
      refine (Real.measurable_exp.comp (Measurable.const_mul ?_ _)).ennreal_ofReal
      exact Finset.measurable_fun_sum _ fun a _ => (measurable_pi_apply _).pow_const 2
    have g2 : Measurable fun q : V1 ⊕ V2 ⊕ V3 → ℝ =>
        Set.indicator {r : V3 → ℝ | ∀ a, |r a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) (fun a => q (Sum.inr (Sum.inr a))) :=
      (measurable_const.indicator hbox).comp (measurable_pi_iff.mpr fun a => measurable_pi_apply _)
    exact ((measurable_const.mul g1).mul g2).mul hfm.ennreal_ofReal
  have hle : ∫⁻ q in reg76 O P B', ENNReal.ofReal ((2 * Real.pi * lam) ^ (-(n : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
        Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2) * f q) ≤ ∫⁻ q, G q := by
    have hreg : MeasurableSet (reg76 O P B') := by
      have : reg76 O P B' = (⋂ a ∈ O, {q : V1 ⊕ V2 ⊕ V3 → ℝ | |q a| ≤ P}) ∩ ⋂ a : V3, {q | |q (Sum.inr (Sum.inr a))| ≤ B'} := by
        ext q; simp [reg76]
      rw [this]
      refine MeasurableSet.inter (Finset.measurableSet_biInter _ fun a _ => ?_) (MeasurableSet.iInter fun a => ?_)
      · exact measurableSet_le (measurable_pi_apply a).abs measurable_const
      · exact measurableSet_le (measurable_pi_apply _).abs measurable_const
    refine (setLIntegral_mono' hreg fun q hq => ?_).trans (setLIntegral_le_lintegral _ G)
    have b1 := hpt q hq
    have b2 : (fun a => q (Sum.inr (Sum.inr a))) ∈ {r : V3 → ℝ | ∀ a, |r a| ≤ B'} := hq.2
    rw [hG]
    simp only [Set.indicator_of_mem b2, mul_one]
    rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal b1
  have hval : ∫⁻ q, G q ≤ ENNReal.ofReal (D * (Real.pi / (c / 4)) ^ ((Fintype.card V1 : ℝ) / 2) * (2 * B') ^ Fintype.card V3 *
      Real.exp (K * h * Fintype.card V2)) := by
    rw [lintegral_comb3 G hGm]
    calc ∫⁻ q1 : V1 → ℝ, ∫⁻ q3 : V3 → ℝ, ∫⁻ q2 : V2 → ℝ, G (comb3 q1 q2 q3)
        ≤ ∫⁻ q1 : V1 → ℝ, ∫⁻ q3 : V3 → ℝ, ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-(c / 4) * ∑ a : V1, q1 a ^ 2)) *
            Set.indicator {r : V3 → ℝ | ∀ a, |r a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) q3 * ENNReal.ofReal (Real.exp (K * h * Fintype.card V2)) := by
          refine lintegral_mono fun q1 => lintegral_mono fun q3 => ?_
          have : ∀ q2 : V2 → ℝ, G (comb3 q1 q2 q3) = ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-(c / 4) * ∑ a : V1, q1 a ^ 2)) *
            Set.indicator {r : V3 → ℝ | ∀ a, |r a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) q3 * ENNReal.ofReal (f (comb3 q1 q2 q3)) := fun q2 => rfl
          simp only [this]
          rw [lintegral_const_mul' _ _ ?_]
          · exact mul_le_mul_right (hint q1 q3) _
          · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
            by_cases hq : q3 ∈ {r : V3 → ℝ | ∀ a, |r a| ≤ B'}
            · rw [Set.indicator_of_mem hq]; exact ENNReal.one_ne_top
            · rw [Set.indicator_of_notMem hq]; exact ENNReal.zero_ne_top
      _ = ENNReal.ofReal (D * (Real.pi / (c / 4)) ^ ((Fintype.card V1 : ℝ) / 2) * (2 * B') ^ Fintype.card V3 *
            Real.exp (K * h * Fintype.card V2)) := by
          have c1 : ∀ q1 : V1 → ℝ, ∫⁻ q3 : V3 → ℝ, ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-(c / 4) * ∑ a : V1, q1 a ^ 2)) *
              Set.indicator {r : V3 → ℝ | ∀ a, |r a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) q3 * ENNReal.ofReal (Real.exp (K * h * Fintype.card V2)) =
              ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-(c / 4) * ∑ a : V1, q1 a ^ 2)) *
                (ENNReal.ofReal ((2 * B') ^ Fintype.card V3) * ENNReal.ofReal (Real.exp (K * h * Fintype.card V2))) := by
            intro q1
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
              lintegral_box (by linarith), mul_assoc]
          simp only [c1]
          rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_gauss (by positivity)]
          rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  -- the numbers
  have hnum : D * (Real.pi / (c / 4)) ^ ((Fintype.card V1 : ℝ) / 2) * (2 * B') ^ Fintype.card V3 * Real.exp (K * h * Fintype.card V2) ≤
      Real.exp ((|Real.log C| + |Real.log (4 * Real.pi / c)| + 2 + K + C) * (n + h * Fintype.card V2 + Fintype.card V3 * Real.log B' + m)) := by
    have hB0 : 0 < B' := by linarith
    have hlB : 0 ≤ Real.log B' := Real.log_nonneg hB
    have e1 : C ^ ((n : ℝ) / 2) = Real.exp ((n : ℝ) / 2 * Real.log C) := by rw [Real.rpow_def_of_pos hC]; ring_nf
    have e2 : (Real.pi / (c / 4)) ^ ((Fintype.card V1 : ℝ) / 2) = Real.exp ((Fintype.card V1 : ℝ) / 2 * Real.log (4 * Real.pi / c)) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1
      have : Real.pi / (c / 4) = 4 * Real.pi / c := by field_simp
      rw [this]; ring
    have e3 : (2 * B') ^ Fintype.card V3 = Real.exp ((Fintype.card V3 : ℝ) * (Real.log 2 + Real.log B')) := by
      rw [← Real.log_mul (by norm_num) hB0.ne', Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hD, e1, e2, e3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcard : (n : ℝ) = Fintype.card V1 + Fintype.card V2 + Fintype.card V3 := by
      rw [hn, Fintype.card_sum, Fintype.card_sum]; push_cast; ring
    have v1 : (0 : ℝ) ≤ Fintype.card V1 := Nat.cast_nonneg _
    have v2 : (0 : ℝ) ≤ Fintype.card V2 := Nat.cast_nonneg _
    have v3 : (0 : ℝ) ≤ Fintype.card V3 := Nat.cast_nonneg _
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have l1 := le_abs_self (Real.log C)
    have l2 := le_abs_self (Real.log (4 * Real.pi / c))
    have p1 := abs_nonneg (Real.log C)
    have p2 := abs_nonneg (Real.log (4 * Real.pi / c))
    have l3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have t1 : (n : ℝ) / 2 * Real.log C ≤ |Real.log C| * n := by nlinarith
    have t2 : (Fintype.card V1 : ℝ) / 2 * Real.log (4 * Real.pi / c) ≤ |Real.log (4 * Real.pi / c)| * n := by nlinarith
    have t3 : (Fintype.card V3 : ℝ) * (Real.log 2 + Real.log B') ≤ n + Fintype.card V3 * Real.log B' := by nlinarith
    have t4 : 0 ≤ h * Fintype.card V2 := by positivity
    have t5 : 0 ≤ Fintype.card V3 * Real.log B' := by positivity
    set A : ℝ := |Real.log C| with hA
    set A2 : ℝ := |Real.log (4 * Real.pi / c)| with hA2
    set u : ℝ := h * Fintype.card V2 with hu
    set w : ℝ := Fintype.card V3 * Real.log B' with hw
    have t6 : K * h * Fintype.card V2 = K * u := by rw [hu]; ring
    rw [t6]
    have r1 : (A + A2 + 1) * n ≤ (A + A2 + 2 + K + C) * n := mul_le_mul_of_nonneg_right (by linarith) n0
    have r2 : K * u ≤ (A + A2 + 2 + K + C) * u := mul_le_mul_of_nonneg_right (by linarith) t4
    have r3 : 1 * w ≤ (A + A2 + 2 + K + C) * w := mul_le_mul_of_nonneg_right (by linarith) t5
    have r4 : C / 2 * m ≤ (A + A2 + 2 + K + C) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have r5 : (A + A2 + 2 + K + C) * ((n : ℝ) + u + w + m) =
        (A + A2 + 2 + K + C) * n + (A + A2 + 2 + K + C) * u + (A + A2 + 2 + K + C) * w + (A + A2 + 2 + K + C) * m := by ring
    have r6 : (A + A2 + 1) * (n : ℝ) = A * n + A2 * n + n := by ring
    rw [r5]
    linarith
  -- conclusion
  have hnn : 0 ≤ᵐ[volume.restrict (reg76 O P B')] fun q => (2 * Real.pi * lam) ^ (-(n : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
        Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2) * f q := by
    refine Filter.Eventually.of_forall fun q => ?_
    have := hf q
    have h2 : 0 ≤ (2 * Real.pi * lam) := by positivity
    simp only [Pi.zero_apply]
    positivity
  by_cases hme : AEStronglyMeasurable (fun q => (2 * Real.pi * lam) ^ (-(n : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
        Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2) * f q) (volume.restrict (reg76 O P B'))
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hme]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ((hle.trans hval).trans (ENNReal.ofReal_le_ofReal hnum))
  · rw [integral_undef fun hi => hme hi.aestronglyMeasurable]
    exact (Real.exp_pos _).le

end

end PaperLean

#print axioms PaperLean.lemma76
