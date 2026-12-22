import PaperThCG
import PaperLemma76
import PaperGoodOfBounds
import PaperIntSumProof

/-!
# The pinned mass of a family (`ThmC0`), part A: Lemma 9.6 for functions with values in `[0, ∞]`; the conditioned form
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

variable {V1 V2 V3 : Type} [Fintype V1] [Fintype V2] [Fintype V3] [DecidableEq V1] [DecidableEq V2] [DecidableEq V3]

set_option maxHeartbeats 1000000 in
/-- **Lemma 9.6 (the last integral)**, for a function `f` with values in `[0, ∞]`. -/
theorem lemma76L {c C K : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hK : 0 ≤ K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (V1 V2 V3 : Type) [Fintype V1] [Fintype V2] [Fintype V3] [DecidableEq V1] [DecidableEq V2] [DecidableEq V3]
      (Q : Matrix (V1 ⊕ V2 ⊕ V3) (V1 ⊕ V2 ⊕ V3) ℝ) (O : Finset (V1 ⊕ V2 ⊕ V3)) (f : (V1 ⊕ V2 ⊕ V3 → ℝ) → ℝ≥0∞) (h P B' τ lam : ℝ),
      Q.IsSymm → (∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)) → (∀ y, y ⬝ᵥ (Q *ᵥ y) ≤ C * (y ⬝ᵥ y)) →
      0 ≤ h → 1 ≤ B' → 0 ≤ τ → τ ≤ c / (2 * C) → 1 ≤ lam → Measurable f →
      (∀ q1 q3, ∫⁻ q2 : V2 → ℝ, f (comb3 q1 q2 q3) ≤ ENNReal.ofReal (Real.exp (K * h * Fintype.card V2))) →
      ∫⁻ q in reg76 O P B', ENNReal.ofReal ((2 * Real.pi * lam) ^ (-(Fintype.card (V1 ⊕ V2 ⊕ V3) : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
          Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2)) * f q ≤
        ENNReal.ofReal (Real.exp (C' * (Fintype.card (V1 ⊕ V2 ⊕ V3) + h * Fintype.card V2 + Fintype.card V3 * Real.log B' + τ * P ^ 2 * (O23 O).card))) := by
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  refine ⟨|Real.log C| + |Real.log (4 * Real.pi / c)| + 2 + K + C, by positivity, ?_⟩
  intro V1 V2 V3 _ _ _ _ _ _ Q O f h P B' τ lam hs hfl hQ hh hB hτ hτ0 hlam hfm hint
  set n : ℕ := Fintype.card (V1 ⊕ V2 ⊕ V3) with hn
  set m : ℝ := τ * P ^ 2 * (O23 O).card with hm
  have hm0 : 0 ≤ m := by positivity
  obtain ⟨hdet, hdet0⟩ := det_le_pow hc hs hfl hQ
  set D : ℝ := C ^ ((n : ℝ) / 2) * Real.exp (C / 2 * m) with hD
  have hD0 : 0 ≤ D := by positivity
  -- the pointwise bound
  have hpt : ∀ q ∈ reg76 O P B', (2 * Real.pi * lam) ^ (-(n : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
        Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2) ≤
      D * Real.exp (-(c / 4) * ∑ a : V1, q (Sum.inl a) ^ 2) := by
    intro q hq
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
      Set.indicator {r : V3 → ℝ | ∀ a, |r a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) (fun a => q (Sum.inr (Sum.inr a))) * f q with hG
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
    exact ((measurable_const.mul g1).mul g2).mul hfm
  have hle : ∫⁻ q in reg76 O P B', ENNReal.ofReal ((2 * Real.pi * lam) ^ (-(n : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
        Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2)) * f q ≤ ∫⁻ q, G q := by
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
    rw [← ENNReal.ofReal_mul hD0]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal b1) _
  have hval : ∫⁻ q, G q ≤ ENNReal.ofReal (D * (Real.pi / (c / 4)) ^ ((Fintype.card V1 : ℝ) / 2) * (2 * B') ^ Fintype.card V3 *
      Real.exp (K * h * Fintype.card V2)) := by
    rw [lintegral_comb3 G hGm]
    calc ∫⁻ q1 : V1 → ℝ, ∫⁻ q3 : V3 → ℝ, ∫⁻ q2 : V2 → ℝ, G (comb3 q1 q2 q3)
        ≤ ∫⁻ q1 : V1 → ℝ, ∫⁻ q3 : V3 → ℝ, ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-(c / 4) * ∑ a : V1, q1 a ^ 2)) *
            Set.indicator {r : V3 → ℝ | ∀ a, |r a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) q3 * ENNReal.ofReal (Real.exp (K * h * Fintype.card V2)) := by
          refine lintegral_mono fun q1 => lintegral_mono fun q3 => ?_
          have : ∀ q2 : V2 → ℝ, G (comb3 q1 q2 q3) = ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-(c / 4) * ∑ a : V1, q1 a ^ 2)) *
            Set.indicator {r : V3 → ℝ | ∀ a, |r a| ≤ B'} (fun _ => (1 : ℝ≥0∞)) q3 * f (comb3 q1 q2 q3) := fun q2 => rfl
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
  exact (hle.trans hval).trans (ENNReal.ofReal_le_ofReal hnum)

namespace TcP

/-- a nonnegative integral is at most `r` if its lower integral is. -/
theorem int_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 ≤ r) (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal r) : ∫ x, f x ∂μ ≤ r := by
  by_cases hm : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hm]
    exact ENNReal.toReal_le_of_le_ofReal hr h
  · rw [integral_undef fun hi => hm hi.aestronglyMeasurable]; exact hr

/-! ## the conditioned form -/

section Form

variable {U : Type} [Fintype U] [DecidableEq U] {Q : Matrix U U ℝ} {W : Finset U}

/-- the form of the labels in `W`, the others integrated out. -/
def Qw (Q : Matrix U U ℝ) (W : Finset U) : Matrix ↥W ↥W ℝ := (Q⁻¹.submatrix Subtype.val Subtype.val)⁻¹

theorem ext_dot (y : ↥W → ℝ) (z : U → ℝ) : PRF1P.ext W y ⬝ᵥ z = y ⬝ᵥ fun u : ↥W => z u.1 := by
  unfold dotProduct PRF1P.ext
  rw [← sum_subset (subset_univ W) fun u _ hu => by rw [dif_neg hu, zero_mul], ← sum_coe_sort W]
  exact sum_congr rfl fun u _ => by rw [dif_pos u.2]

theorem Qw_pos (hQ : Q.PosDef) : (Q⁻¹.submatrix (Subtype.val : ↥W → U) Subtype.val).PosDef := hQ.inv.submatrix Subtype.val_injective

/-- the ceiling of the conditioned form is that of the full form. -/
theorem Qw_ceil (hQ : Q.PosDef) (hs : Q.IsSymm) {C : ℝ} (hC : ∀ y : U → ℝ, y ⬝ᵥ (Q *ᵥ y) ≤ C * (y ⬝ᵥ y)) (y : ↥W → ℝ) : y ⬝ᵥ (Qw Q W *ᵥ y) ≤ C * (y ⬝ᵥ y) := by
  have hS := Qw_pos (W := W) hQ
  set u : ↥W → ℝ := Qw Q W *ᵥ y with hu
  set e : U → ℝ := PRF1P.ext W y with he
  set z : U → ℝ := Q⁻¹ *ᵥ PRF1P.ext W u with hz
  have hdQ : IsUnit Q.det := hQ.det_pos.ne'.isUnit
  have hdS : IsUnit (Q⁻¹.submatrix (Subtype.val : ↥W → U) Subtype.val).det := hS.det_pos.ne'.isUnit
  have a1 : Q *ᵥ z = PRF1P.ext W u := by rw [hz, mulVec_mulVec, mul_nonsing_inv _ hdQ, one_mulVec]
  have a2 : (fun w : ↥W => z w.1) = y := by
    have h1 : (fun w : ↥W => z w.1) = (Q⁻¹.submatrix (Subtype.val : ↥W → U) Subtype.val) *ᵥ u := by
      funext w
      show ∑ v, Q⁻¹ w.1 v * PRF1P.ext W u v = ∑ v : ↥W, Q⁻¹ w.1 v.1 * u v
      rw [← sum_subset (subset_univ W) fun v _ hv => by unfold PRF1P.ext; rw [dif_neg hv, mul_zero], ← sum_coe_sort W]
      exact sum_congr rfl fun v _ => by unfold PRF1P.ext; rw [dif_pos v.2]
    rw [h1, hu]
    unfold Qw
    rw [mulVec_mulVec, mul_nonsing_inv _ hdS, one_mulVec]
  have a3 : (fun w : ↥W => e w.1) = y := funext fun w => dif_pos w.2
  have a4 : (fun w : ↥W => PRF1P.ext W u w.1) = u := funext fun w => dif_pos w.2
  have b1 : z ⬝ᵥ (Q *ᵥ z) = y ⬝ᵥ u := by rw [a1, dotProduct_comm, ext_dot, a2, dotProduct_comm]
  have b2 : e ⬝ᵥ (Q *ᵥ z) = y ⬝ᵥ u := by rw [a1, he, ext_dot, a4]
  have b3 : z ⬝ᵥ (Q *ᵥ e) = y ⬝ᵥ u := by
    rw [← b2, dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have b4 : e ⬝ᵥ e = y ⬝ᵥ y := by rw [he, ext_dot]; exact congrArg (fun t => y ⬝ᵥ t) a3
  have b5 : 0 ≤ (z - e) ⬝ᵥ (Q *ᵥ (z - e)) := by
    have h := hQ.posSemidef.dotProduct_mulVec_nonneg (z - e)
    simpa using h
  have b6 : (z - e) ⬝ᵥ (Q *ᵥ (z - e)) = e ⬝ᵥ (Q *ᵥ e) - y ⬝ᵥ u := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, b1, b2, b3]; ring
  have b7 := hC e
  rw [b4] at b7
  linarith

theorem Qw_symm (hs : Q.IsSymm) : (Qw Q W).IsSymm := by
  unfold Qw
  have h1 : (Q⁻¹).IsSymm := by rw [IsSymm, transpose_nonsing_inv, hs]
  rw [IsSymm, transpose_nonsing_inv]
  congr 1
  ext i j
  exact congrFun (congrFun h1 i.1) j.1

/-- **the density of the labels in `W`** with the variance scaled by `lam`. -/
theorem pdens_eq (hQ : Q.PosDef) {lam : ℝ} (hl : 0 < lam) (y : ↥W → ℝ) : PRF1P.pdens (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ)) y =
    (2 * Real.pi * lam) ^ (-(Fintype.card ↥W : ℝ) / 2) * (Qw Q W).det ^ ((1 : ℝ) / 2) * Real.exp (-(1 / (2 * lam)) * (y ⬝ᵥ (Qw Q W *ᵥ y))) := by
  have hS := Qw_pos (W := W) hQ
  have hd := hS.det_pos
  unfold PRF1P.pdens
  have h1 : (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ))⁻¹ = lam⁻¹ • Qw Q W := by
    unfold Qw
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hl.ne', one_smul, mul_nonsing_inv _ hd.ne'.isUnit]
  have h2 : (Qw Q W).det = ((Q⁻¹.submatrix (Subtype.val : ↥W → U) Subtype.val).det)⁻¹ := by unfold Qw; rw [det_nonsing_inv, Ring.inverse_eq_inv']
  rw [h1, h2, det_smul]
  have h3 : (lam ^ Fintype.card ↥W * (Q⁻¹.submatrix (Subtype.val : ↥W → U) Subtype.val).det) ^ (-(1 : ℝ) / 2) = lam ^ (-(Fintype.card ↥W : ℝ) / 2) * ((Q⁻¹.submatrix (Subtype.val : ↥W → U) Subtype.val).det)⁻¹ ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hd.le, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]
    congr 2 <;> ring
  rw [h3, Real.mul_rpow (by positivity) hl.le, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h4 : -(1 / 2) * (lam⁻¹ * (y ⬝ᵥ (Qw Q W *ᵥ y))) = -(1 / (2 * lam)) * (y ⬝ᵥ (Qw Q W *ᵥ y)) := by field_simp
  rw [h4]
  ring

end Form

end TcP

end

end PaperLean
