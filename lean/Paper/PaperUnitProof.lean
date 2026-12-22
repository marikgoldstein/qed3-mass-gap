import PaperUnit
import PaperStartProof

/-!
# Proof of `UnitGauge` and `LabelValues` (module PaperUnit)

1. The labels over sites and bonds are one product space (`mpS`): the product of the site measure and the bond measure of the formal model is the Lebesgue measure on the range of
the labels. 2. The density: `cB * labD = dD` on the range (`labD_eq`). 3. The change of variables `StP.lint_change`, `StP.int_change` for functions that do not see the phases, divided by the
constant `cB = (2π/e)^(number of bonds)`. 4. The values of the gauge invariant quantities.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

namespace UnP

/-- the coefficients of the formal model with coupling `e` and radius `ρ`; the other three do not enter the measures. -/
def cf {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) : HiggsIF.Coeffs := ⟨e, 1, ρ, 1, 0, he, one_pos, hρ, zero_le_one⟩

/-- the labels from the site labels and the bond labels. -/
noncomputable def jn (n : ℕ) : ((Si n → ℝ) × (Bo n → ℝ)) ≃ᵐ (NewLeanP5.A0Var n → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : NewLeanP5.A0Var n => ℝ).symm

theorem jn_inl {n : ℕ} (q : (Si n → ℝ) × (Bo n → ℝ)) (y : Si n) : jn n q (Sum.inl y) = q.1 y := rfl

theorem jn_inr {n : ℕ} (q : (Si n → ℝ) × (Bo n → ℝ)) (b : Bo n) : jn n q (Sum.inr b) = q.2 b := rfl

/-- the ranges of the labels, one by one. -/
def sL {n : ℕ} (e ρ : ℝ) : NewLeanP5.A0Var n → Set ℝ := Sum.elim (fun _ => Set.Ioi (-ρ)) fun _ => Set.Ioc (-(Real.pi / e)) (Real.pi / e)

theorem rangeL_eq {n : ℕ} [NeZero n] (e ρ : ℝ) : rangeL (n := n) e ρ = Set.univ.pi (sL e ρ) := by
  ext x
  simp only [rangeL, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Sum.forall, sL, Sum.elim_inl, Sum.elim_inr, Set.mem_Ioi, Set.mem_Ioc]

theorem meas_sL {n : ℕ} (e ρ : ℝ) (i : NewLeanP5.A0Var n) : MeasurableSet (sL (n := n) e ρ i) := by
  cases i
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc

theorem meas_rangeL {n : ℕ} [NeZero n] (e ρ : ℝ) : MeasurableSet (rangeL (n := n) e ρ) := by
  rw [rangeL_eq]
  exact MeasurableSet.univ_pi (meas_sL e ρ)

/-- the measure of the formal model is the Lebesgue measure on the range of the labels. -/
theorem mpS {n : ℕ} [NeZero n] {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) :
    MeasurePreserving (jn n) (TorusLibF.nu n (cf he hρ)) (volume.restrict (rangeL (n := n) e ρ)) := by
  have h := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : NewLeanP5.A0Var n => ℝ) fun i => (volume : Measure ℝ).restrict (sL (n := n) e ρ i)
  have h0 : (Measure.pi fun i => (volume : Measure ℝ).restrict (sL (n := n) e ρ i)) = volume.restrict (rangeL (n := n) e ρ) := by
    rw [rangeL_eq, volume_pi, Measure.restrict_pi_pi]
  rw [h0] at h
  have h1 : TorusLibF.nu n (cf he hρ) = (Measure.pi fun i : Si n => (volume : Measure ℝ).restrict (sL (n := n) e ρ (Sum.inl i))).prod
      (Measure.pi fun i : Bo n => (volume : Measure ℝ).restrict (sL (n := n) e ρ (Sum.inr i))) := by
    simp only [TorusLibF.nu, HiggsIF.siteMeasure, HiggsIF.bondMeasure, sL, Sum.elim_inl, Sum.elim_inr, restrict_Ioi_eq_restrict_Ici]
    rfl
  rw [h1]
  exact h

theorem card_Bo (n : ℕ) [NeZero n] : Fintype.card (Bo n) = 3 * Fintype.card (Si n) := by
  rw [mul_comm]
  exact (Fintype.card_prod (Si n) (Fin 3)).trans (by rw [Fintype.card_fin])

/-- the density of the labels is non-negative on the range. -/
theorem labD_nonneg {n : ℕ} [NeZero n] {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) (x : NewLeanP5.A0Var n → ℝ) (hx : ∀ y : Si n, -ρ ≤ x (Sum.inl y)) :
    0 ≤ labD e ρ x := by
  refine Finset.prod_nonneg fun y _ => mul_nonneg (by unfold J0; positivity) ?_
  have h := hx y
  have h1 : 1 + x (Sum.inl y) / ρ = (ρ + x (Sum.inl y)) / ρ := by field_simp
  rw [h1]
  exact div_nonneg (by linarith) hρ.le

/-- the density of the labels, times the constant of the bonds. -/
theorem labD_eq {n : ℕ} [NeZero n] {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) (q : (Si n → ℝ) × (Bo n → ℝ)) (hq : ∀ y, -ρ ≤ q.1 y) :
    StP.cB n (cf he hρ) * ENNReal.ofReal (labD e ρ (jn n q)) = StP.dD ρ q.1 := by
  have h0 : (0 : ℝ) ≤ 2 * Real.pi / e := by positivity
  rw [StP.prod_two_pi _ _ hq, StP.cB, show (cf he hρ).γ = e from rfl, ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_mul (by positivity), card_Bo]
  congr 1
  simp only [labD, jn_inl]
  rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y _ => ?_
  unfold J0
  have hp := Real.pi_pos.ne'
  field_simp

theorem conf_jn {n : ℕ} [NeZero n] {e ρ : ℝ} (q : (Si n → ℝ) × (Bo n → ℝ)) : conf e ρ (jn n q) = StP.jJ ρ (q.1, StP.eE e q.2) := rfl

theorem inv_tP {n : ℕ} {E : Type} {G : Yy n → E} (hG : GInv G) (Y : Yy n) : G (StP.tP Y) = G (StP.moP Y) := by
  rw [StP.tP_eq]
  exact hG _ _

theorem meas_conf {n : ℕ} [NeZero n] (e ρ : ℝ) : Measurable (conf (n := n) e ρ) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun x => ?_) (measurable_pi_iff.mpr fun b => ?_)
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply _).const_add _)
  · exact Circle.exp.continuous.measurable.comp ((measurable_pi_apply _).const_mul _)

theorem meas_labD {n : ℕ} [NeZero n] (e ρ : ℝ) : Measurable (labD (n := n) e ρ) :=
  Finset.measurable_prod _ fun _ _ => (((measurable_pi_apply _).div_const _).const_add _).const_mul _

theorem lint {n : ℕ} [NeZero n] {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) (G : Yy n → ℝ≥0∞) (hG : Measurable G) (hi : GInv G) :
    ∫⁻ Y, G Y ∂(volY n) = ∫⁻ x in rangeL (n := n) e ρ, ENNReal.ofReal (labD e ρ x) * G (conf e ρ x) := by
  have h1 := StP.lint_change (cf he hρ) hG (inv_tP hi)
  have hm : Measurable fun x => ENNReal.ofReal (labD (n := n) e ρ x) * G (conf e ρ x) :=
    (ENNReal.measurable_ofReal.comp (meas_labD e ρ)).mul (hG.comp (meas_conf e ρ))
  rw [← (mpS he hρ).lintegral_comp hm]
  refine (ENNReal.mul_right_inj (StP.cB_ne_zero n (cf he hρ)) (StP.cB_ne_top n (cf he hρ))).mp ?_
  rw [h1, ← lintegral_const_mul' _ _ (StP.cB_ne_top n (cf he hρ))]
  refine lintegral_congr_ae ((StP.ae_box_nu (cf he hρ)).mono fun q hq => ?_)
  show StP.dD ρ q.1 * G (StP.jJ ρ (q.1, StP.eE e q.2)) = _
  rw [← labD_eq he hρ q hq.1, mul_assoc]
  rfl

theorem intble {n : ℕ} [NeZero n] {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) (G : Yy n → ℂ) (hG : Measurable G) (hI : Integrable G (volY n)) (hi : GInv G) :
    IntegrableOn (fun x => ((labD e ρ x : ℝ) : ℂ) * G (conf e ρ x)) (rangeL (n := n) e ρ) := by
  refine ⟨((Complex.measurable_ofReal.comp (meas_labD e ρ)).mul (hG.comp (meas_conf e ρ))).aestronglyMeasurable, ?_⟩
  have h1 := lint he hρ (fun Y => ‖G Y‖ₑ) hG.enorm fun lam Y => congrArg (fun z : ℂ => ‖z‖ₑ) (hi lam Y)
  have h2 : ∫⁻ x in rangeL (n := n) e ρ, ‖((labD e ρ x : ℝ) : ℂ) * G (conf e ρ x)‖ₑ =
      ∫⁻ x in rangeL (n := n) e ρ, ENNReal.ofReal (labD e ρ x) * ‖G (conf e ρ x)‖ₑ := by
    refine setLIntegral_congr_fun (meas_rangeL e ρ) fun x hx => ?_
    rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (labD_nonneg he hρ x fun y => (hx.1 y).le)]
  rw [HasFiniteIntegral, h2, ← h1]
  exact hI.2

theorem integ {n : ℕ} [NeZero n] {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) (G : Yy n → ℂ) (hG : Measurable G) (hi : GInv G) :
    ∫ Y, G Y ∂(volY n) = ∫ x in rangeL (n := n) e ρ, ((labD e ρ x : ℝ) : ℂ) * G (conf e ρ x) := by
  have h1 := StP.int_change (cf he hρ) hG (inv_tP hi)
  have hK : 0 < (StP.cB n (cf he hρ)).toReal := ENNReal.toReal_pos (StP.cB_ne_zero n _) (StP.cB_ne_top n _)
  rw [← (mpS he hρ).integral_comp' (f := jn n)]
  refine smul_right_injective ℂ hK.ne' ?_
  simp only []
  rw [h1, ← integral_smul]
  refine integral_congr_ae ((StP.ae_box_nu (cf he hρ)).mono fun q hq => ?_)
  show (StP.dD ρ q.1).toReal • G (StP.jJ ρ (q.1, StP.eE e q.2)) = _
  simp only []
  rw [← labD_eq he hρ q hq.1, conf_jn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (labD_nonneg he hρ _ hq.1), mul_smul, Complex.real_smul (x := labD e ρ _)]

/-- the angle of a positive multiple of a point of the circle. -/
theorem arg_val {t r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h1 : -Real.pi < t) (h2 : t ≤ Real.pi) :
    Complex.arg ((Circle.exp t : ℂ) * (r : ℂ) * (starRingEnd ℂ) (s : ℂ)) = t := by
  rw [Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul, mul_comm, Complex.arg_real_mul _ (mul_pos hr hs), Circle.arg_exp h1 h2]

/-- every configuration without zeros is gauge equivalent to one in unitary gauge. -/
theorem exists_unit {n : ℕ} [NeZero n] {e ρ : ℝ} (he : 0 < e) (Y : Yy n) (hY : ∀ y, Y.1 y ≠ 0) :
    ∃ lam : Si n → Circle, ∃ x' ∈ rangeL (n := n) e ρ, gY lam Y = conf e ρ x' := by
  refine ⟨fun y => (StP.ph (Y.1 y))⁻¹, Sum.elim (fun y => ‖Y.1 y‖ - ρ) fun b => Complex.arg (guC (fun y => (StP.ph (Y.1 y))⁻¹) Y.2 b) / e,
    ⟨fun y => ?_, fun b => StP.arg_box he _ b⟩, ?_⟩
  · have h := norm_pos_iff.mpr (hY y)
    simp only [Sum.elim_inl]
    linarith
  · refine Prod.ext (funext fun y => ?_) (funext fun b => ?_)
    · simp only [gY, conf, Sum.elim_inl, add_sub_cancel, Circle.coe_inv]
      rw [inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _), StP.ph_mul]
    · simp only [gY, conf, Sum.elim_inr]
      rw [mul_div_cancel₀ _ he.ne', Circle.exp_arg]

end UnP

/-- **Unitary gauge.** -/
theorem unitGauge : UnitGauge := fun _ _ _ _ he hρ =>
  ⟨fun G hG hi => UnP.lint he hρ G hG hi, fun G hG hI hi => ⟨UnP.intble he hρ G hG hI hi, UnP.integ he hρ G hG hi⟩⟩

/-- **The gauge invariant quantities in terms of the labels.** -/
theorem labelValues : LabelValues := by
  intro n _ e ρ he hρ x hx
  have h0 : ∀ y, 0 < ρ + x (Sum.inl y) := fun y => by linarith [hx.1 y]
  refine ⟨fun y => ?_, fun b => ?_, fun Y hY => UnP.exists_unit he Y hY⟩
  · rw [conf, Complex.norm_real, Real.norm_of_nonneg (h0 y).le]
  · have h1 := (hx.2 b).1
    have h2 := (hx.2 b).2
    rw [← neg_div, div_lt_iff₀ he] at h1
    rw [le_div_iff₀ he] at h2
    exact UnP.arg_val (h0 _) (h0 _) (by linarith) (by linarith)

end PaperLean

#print axioms PaperLean.unitGauge
#print axioms PaperLean.labelValues
