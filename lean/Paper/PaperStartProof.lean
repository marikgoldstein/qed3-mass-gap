import PaperStart
import PaperAvProof

/-!
# Proof of the starting point: `start : Start` and `startGauge : StartGauge` (module PaperStart)

The integral over complex sites and links on the circle is, up to a positive constant, the integral of the formal model:
`cB n c * int0 G = (2 pi)^(number of sites) * torusIntegral G`, `cB n c = (2 pi / gamma)^(number of bonds)` (`StP.int0_eq`).
1. a gauge transformation shifts the closed integer field by an exact one (`startGauge`); 2. the integrand is gauge invariant (`sC_gY`, `sE_gY`);
3. the phases of the sites go into the links, which preserves the product of the Haar measures (`mp_tP`); 4. the modulus of a complex number has the
density `2 pi (rho0 + r)`, the Haar measure of the circle is the image of the Lebesgue measure of the angles (`map_norm`, `map_exp`); 5. the identity
of the measures (`map_key`); 6. the sum over the closed integer fields converges and is measurable; 7. the weight of the formal model (`weight_eq`);
8. the integrals (`lint_change`, `int_change`, `int0_eq`) and `start`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

namespace StP

/-! ## step 1: the gauge transformations of the circle -/

/-- the exact integer fields are closed. -/
theorem closed_dBondInt {n : ℕ} (k : Bo n → ℤ) : HiggsIF.IsClosedForm (HiggsIF.dBondInt k) := by
  intro x
  simp only [HiggsIF.dPlaq, HiggsIF.dBondInt, HiggsIF.d01, HiggsIF.d02, HiggsIF.d12]
  rw [add_right_comm x (HiggsIF.unitVec (ZMod n) 1) (HiggsIF.unitVec (ZMod n) 0),
    add_right_comm x (HiggsIF.unitVec (ZMod n) 2) (HiggsIF.unitVec (ZMod n) 0),
    add_right_comm x (HiggsIF.unitVec (ZMod n) 2) (HiggsIF.unitVec (ZMod n) 1)]
  ring

theorem closed_add {n : ℕ} {m m' : Pl n → ℤ} (h : HiggsIF.IsClosedForm m) (h' : HiggsIF.IsClosedForm m') : HiggsIF.IsClosedForm (m + m') := by
  intro x
  have h1 := h x
  have h2 := h' x
  simp only [HiggsIF.dPlaq, Pi.add_apply] at *
  linear_combination h1 + h2

theorem closed_neg {n : ℕ} {m : Pl n → ℤ} (h : HiggsIF.IsClosedForm m) : HiggsIF.IsClosedForm (-m) := by
  intro x
  have h1 := h x
  simp only [HiggsIF.dPlaq, Pi.neg_apply] at *
  linear_combination -h1

/-- the shift of the closed integer fields by an exact field. -/
def shiftE {n : ℕ} (k : Bo n → ℤ) : {m : Pl n → ℤ // HiggsIF.IsClosedForm m} ≃ {m : Pl n → ℤ // HiggsIF.IsClosedForm m} where
  toFun m := ⟨m.1 + -HiggsIF.dBondInt k, closed_add m.2 (closed_neg (closed_dBondInt k))⟩
  invFun m := ⟨m.1 + HiggsIF.dBondInt k, closed_add m.2 (closed_dBondInt k)⟩
  left_inv m := by ext p; simp
  right_inv m := by ext p; simp

/-- the angle of a gauge transformed link. -/
theorem arg_guC {n : ℕ} (lam : Si n → Circle) (u : Bo n → Circle) (b : Bo n) : ∃ k : ℤ,
    Complex.arg (guC lam u b) = Complex.arg (u b) + Complex.arg (lam b.1) - Complex.arg (lam (b.1 + ev n b.2)) + k * (2 * Real.pi) := by
  have h : Circle.exp (Complex.arg (guC lam u b)) =
      Circle.exp (Complex.arg (u b) + Complex.arg (lam b.1) - Complex.arg (lam (b.1 + ev n b.2))) := by
    rw [Circle.exp_sub, Circle.exp_add, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, guC, div_eq_mul_inv, mul_comm (lam b.1)]
  exact Circle.exp_eq_exp.mp h

end StP

theorem startGauge : StartGauge := by
  intro n _ e he lam u
  choose k hk using StP.arg_guC lam u
  refine ⟨StP.shiftE k, fun m => ?_⟩
  funext p
  have h1 := hk (p.1, p.2.1.1)
  have h2 := hk (p.1 + HiggsIF.unitVec (ZMod n) p.2.1.1, p.2.1.2)
  have h3 := hk (p.1 + HiggsIF.unitVec (ZMod n) p.2.1.2, p.2.1.1)
  have h4 := hk (p.1, p.2.1.2)
  have h0 : e ≠ 0 := he.ne'
  simp only [ev, add_right_comm p.1 (HiggsIF.unitVec (ZMod n) p.2.1.2) (HiggsIF.unitVec (ZMod n) p.2.1.1)] at h1 h2 h3 h4
  simp only [curvC, HiggsIF.curv, HiggsIF.dBond, StP.shiftE, Equiv.coe_fn_mk, Pi.add_apply, Pi.neg_apply, HiggsIF.dBondInt]
  rw [h1, h2, h3, h4]
  push_cast
  field_simp
  ring

namespace StP

/-! ## step 2: the integrand is gauge invariant -/

/-- the action of a gauge function on a configuration. -/
noncomputable def gY {n : ℕ} (lam : Si n → Circle) (Y : Yy n) : Yy n := (fun x => (lam x : ℂ) * Y.1 x, guC lam Y.2)

theorem covD_gY {n : ℕ} (lam : Si n → Circle) (Y : Yy n) (b : Bo n) :
    covD (cl (gY lam Y).2) (gY lam Y).1 b = (lam b.1 : ℂ) * covD (cl Y.2) Y.1 b := by
  simp only [covD, cl, gY, guC, Circle.coe_mul, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero]

theorem wgt0_gY {n : ℕ} [NeZero n] (l ρ0 dm : ℝ) (lam : Si n → Circle) (Y : Yy n) (F : Pl n → ℝ) :
    wgt0 l ρ0 dm (gY lam Y) F = wgt0 l ρ0 dm Y F := by
  have h2 : ∀ x, ‖(gY lam Y).1 x‖ = ‖Y.1 x‖ := fun x => by simp [gY]
  simp only [wgt0, act0, covD_gY, h2, norm_mul, Circle.norm_coe, one_mul]

/-- the sum over the closed integer fields, with complex values and with values in `[0, ∞]`. -/
noncomputable def sC {n : ℕ} [NeZero n] (e l ρ0 dm : ℝ) (G : (Pl n → ℝ) → ℂ) (Y : Yy n) : ℂ :=
  ∑' m : Cl n, (wgt0 l ρ0 dm Y (curvC e Y.2 m.1) : ℂ) * G (curvC e Y.2 m.1)
noncomputable def sE {n : ℕ} [NeZero n] (e l ρ0 dm : ℝ) (Y : Yy n) : ℝ≥0∞ :=
  ∑' m : Cl n, ENNReal.ofReal (wgt0 l ρ0 dm Y (curvC e Y.2 m.1))

theorem sC_gY {n : ℕ} [NeZero n] {e : ℝ} (he : 0 < e) (l ρ0 dm : ℝ) (G : (Pl n → ℝ) → ℂ) (lam : Si n → Circle) (Y : Yy n) :
    sC e l ρ0 dm G (gY lam Y) = sC e l ρ0 dm G Y := by
  obtain ⟨σ, hσ⟩ := startGauge n e he lam Y.2
  unfold sC
  rw [← σ.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [wgt0_gY, show (gY lam Y).2 = guC lam Y.2 from rfl, hσ m]

theorem sE_gY {n : ℕ} [NeZero n] {e : ℝ} (he : 0 < e) (l ρ0 dm : ℝ) (lam : Si n → Circle) (Y : Yy n) :
    sE e l ρ0 dm (gY lam Y) = sE e l ρ0 dm Y := by
  obtain ⟨σ, hσ⟩ := startGauge n e he lam Y.2
  unfold sE
  rw [← σ.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [wgt0_gY, show (gY lam Y).2 = guC lam Y.2 from rfl, hσ m]

/-! ## step 3: the phases of the sites go into the links -/

/-- the phase of a complex number. -/
noncomputable def ph (z : ℂ) : Circle := Circle.exp (Complex.arg z)

theorem ph_mul (z : ℂ) : (ph z : ℂ) * (‖z‖ : ℂ) = z := by
  rw [ph, Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]

theorem meas_ph : Measurable ph := Circle.exp.continuous.measurable.comp Complex.measurable_arg

/-- the change of the links by the phases of the sites. -/
noncomputable def tP {n : ℕ} (Y : Yy n) : Yy n := (Y.1, guC (fun x => ph (Y.1 x)) Y.2)

/-- the configuration with the moduli of the sites. -/
noncomputable def moP {n : ℕ} (Y : Yy n) : Yy n := (fun x => (‖Y.1 x‖ : ℂ), Y.2)

theorem tP_eq {n : ℕ} (Y : Yy n) : tP Y = gY (fun x => ph (Y.1 x)) (moP Y) := by
  simp only [tP, gY, moP, ph_mul]

theorem mp_guC {n : ℕ} [NeZero n] (lam : Si n → Circle) :
    Measure.map (guC lam) (Measure.pi fun _ : Bo n => haarC) = Measure.pi fun _ : Bo n => haarC := by
  have h : guC lam = fun u : Bo n → Circle => fun b => (lam b.1 * (lam (b.1 + ev n b.2))⁻¹) * u b := by
    funext u b
    simp only [guC]
    rw [mul_right_comm]
  rw [h]
  exact (AvP.mp_mul fun b : Bo n => lam b.1 * (lam (b.1 + ev n b.2))⁻¹).map_eq

theorem mp_tP {n : ℕ} [NeZero n] : MeasurePreserving (tP (n := n)) (volY n) (volY n) := by
  unfold volY
  refine (MeasurePreserving.id (volume : Measure (Si n → ℂ))).skew_product
    (g := fun z u => guC (fun x => ph (z x)) u) ?_ (ae_of_all _ fun z => mp_guC _)
  refine measurable_pi_iff.mpr fun b => ?_
  simp only [Function.uncurry, guC]
  have h1 : ∀ x : Si n, Measurable fun a : (Si n → ℂ) × (Bo n → Circle) => ph (a.1 x) := fun x =>
    meas_ph.comp ((measurable_pi_apply x).comp measurable_fst)
  exact ((h1 _).mul ((measurable_pi_apply b).comp measurable_snd)).mul (h1 _).inv

/-! ## step 4: product measures with densities and constants; the Haar measure of the circle; the moduli of the sites -/

theorem lint_fin_prod {α : Type} [MeasurableSpace α] : ∀ (N : ℕ) (μ : Fin N → Measure α) [∀ i, SigmaFinite (μ i)] (f : Fin N → α → ℝ≥0∞),
    (∀ i, Measurable (f i)) → ∫⁻ x : Fin N → α, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂(μ i) := by
  intro N
  induction N with
  | zero => intro μ _ f _; simp
  | succ N ih =>
    intro μ _ f hf
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have h1 : Measurable fun x : Fin N → α => ∏ i, f (Fin.succ i) (x i) :=
      Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
    have h2 := lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun j : Fin N => μ j.succ) (hf 0).aemeasurable h1.aemeasurable
    rw [ih (fun j => μ j.succ) (fun j => f j.succ) fun i => hf _] at h2
    exact h2

theorem lint_pi_prod {α ι : Type} [Fintype ι] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (f : ι → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x : ι → α, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lint_fin_prod _ _ _ fun i => hf _

/-- the product of measures with densities. -/
theorem pi_wd {α ι : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {g : α → ℝ≥0∞} (hg : Measurable g)
    [SigmaFinite (μ.withDensity g)] :
    Measure.pi (fun _ : ι => μ.withDensity g) = (Measure.pi fun _ : ι => μ).withDensity fun x => ∏ i, g (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi, lint_pi_prod _ (fun _ => g) fun _ => hg]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- the product of measures with constants. -/
theorem pi_sm {α ι : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measure.pi (fun _ : ι => c • μ) = c ^ Fintype.card ι • Measure.pi fun _ : ι => μ := by
  have := μ.smul_finite hc
  refine Measure.pi_eq fun s hs => ?_
  simp [Finset.prod_mul_distrib]

/-- the Haar measure of the circle is the image of the Lebesgue measure of the angles. -/
theorem map_exp {g : ℝ} (hg : 0 < g) :
    Measure.map (fun B : ℝ => Circle.exp (g * B)) ((volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / g)) (Real.pi / g))) =
      ENNReal.ofReal (2 * Real.pi / g) • haarC := by
  have hT : 0 < 2 * Real.pi / g := by positivity
  have hF : Fact (0 < 2 * Real.pi / g) := ⟨hT⟩
  have h1 := (AddCircle.measurePreserving_mk (2 * Real.pi / g) (-(Real.pi / g))).map_eq
  rw [show -(Real.pi / g) + 2 * Real.pi / g = Real.pi / g by ring] at h1
  have h2 : (fun B : ℝ => Circle.exp (g * B)) = (AddCircle.toCircle (T := 2 * Real.pi / g)) ∘ fun B : ℝ => (B : AddCircle (2 * Real.pi / g)) := by
    funext B
    simp only [Function.comp, AddCircle.toCircle_apply_mk]
    congr 1
    field_simp
  have hm : Measurable (AddCircle.toCircle (T := 2 * Real.pi / g)) := AddCircle.continuous_toCircle.measurable
  rw [h2, ← Measure.map_map hm AddCircle.measurable_mk', h1]
  have hinv : (Measure.map (AddCircle.toCircle (T := 2 * Real.pi / g)) volume).IsMulLeftInvariant := by
    refine ⟨fun c => ?_⟩
    obtain ⟨x, rfl⟩ := Circle.exp_surjective c
    have h3 : (fun w : Circle => Circle.exp x * w) ∘ (AddCircle.toCircle (T := 2 * Real.pi / g)) =
        (AddCircle.toCircle (T := 2 * Real.pi / g)) ∘ fun y => ((x / g : ℝ) : AddCircle (2 * Real.pi / g)) + y := by
      funext y
      simp only [Function.comp, AddCircle.toCircle_add, AddCircle.toCircle_apply_mk]
      congr 2
      field_simp
    rw [Measure.map_map (measurable_const_mul _) hm, h3, ← Measure.map_map hm (measurable_const_add _), map_add_left_eq_self]
  have hfin : IsFiniteMeasure (Measure.map (AddCircle.toCircle (T := 2 * Real.pi / g)) volume) := Measure.isFiniteMeasure_map _ _
  have h4 := Measure.haarMeasure_unique (Measure.map (AddCircle.toCircle (T := 2 * Real.pi / g)) volume) ⊤
  rw [show haarC = Measure.haarMeasure ⊤ from rfl]
  refine h4.trans ?_
  congr 1
  rw [show ((⊤ : TopologicalSpace.PositiveCompacts Circle) : Set Circle) = Set.univ from rfl, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    AddCircle.measure_univ]

/-- the moduli of a complex number, shifted. -/
theorem map_norm (r0 : ℝ) : Measure.map (fun z : ℂ => ‖z‖ - r0) volume =
    ((volume : Measure ℝ).restrict (Set.Ici (-r0))).withDensity fun r => ENNReal.ofReal (2 * Real.pi * (r0 + r)) := by
  have hm : Measurable fun z : ℂ => ‖z‖ - r0 := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, ← Complex.lintegral_comp_polarCoord_symm,
    ← restrict_Ioi_eq_restrict_Ici]
  have h1 : (volume : Measure ℝ).restrict (Set.Ioi (-r0)) = Measure.map (fun r => -r0 + r) ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    have := ((measurePreserving_add_left (volume : Measure ℝ) (-r0)).restrict_preimage (measurableSet_Ioi (a := -r0))).map_eq
    rw [← this]
    congr 2
    ext r
    simp
  have h2 : Measurable fun r : ℝ => ENNReal.ofReal (2 * Real.pi * (r0 + r)) := by fun_prop
  have h3 : Measurable fun r : ℝ => ENNReal.ofReal r * f (|r| - r0) :=
    ENNReal.measurable_ofReal.mul (hf.comp ((continuous_abs.measurable).sub_const _))
  rw [h1, lintegral_map (h2.mul hf) (measurable_const_add _)]
  simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (|p.1| - r0)) (h3.comp measurable_fst).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  simp only [abs_of_pos hr0, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, Pi.mul_apply]
  rw [show -r0 + r = r - r0 by ring, show r0 + (r - r0) = r by ring, ENNReal.ofReal_mul (by positivity), show Real.pi - -Real.pi = 2 * Real.pi by ring]
  ring

/-! ## step 5: the measure of the formal model as an image of the measure on complex sites and links on the circle -/

/-- the moduli of the sites, shifted, and the links. -/
noncomputable def nN {n : ℕ} (r0 : ℝ) (Y : Yy n) : (Si n → ℝ) × (Bo n → Circle) := (fun x => ‖Y.1 x‖ - r0, Y.2)

/-- the configuration of moduli `r0 + r` and links. -/
noncomputable def jJ {n : ℕ} (r0 : ℝ) (q : (Si n → ℝ) × (Bo n → Circle)) : Yy n := (fun x => ((r0 + q.1 x : ℝ) : ℂ), q.2)

/-- links from angles. -/
noncomputable def eE {n : ℕ} (g : ℝ) (B : Bo n → ℝ) : Bo n → Circle := fun b => Circle.exp (g * B b)

/-- the density of the moduli. -/
noncomputable def dD {n : ℕ} [NeZero n] (r0 : ℝ) (r : Si n → ℝ) : ℝ≥0∞ := ∏ x, ENNReal.ofReal (2 * Real.pi * (r0 + r x))

theorem moP_eq {n : ℕ} (r0 : ℝ) (Y : Yy n) : moP Y = jJ r0 (nN r0 Y) := by
  simp only [moP, jJ, nN, add_sub_cancel]

theorem meas_nN {n : ℕ} (r0 : ℝ) : Measurable (nN (n := n) r0) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun x => ?_) measurable_snd
  exact ((measurable_pi_apply x).comp measurable_fst).norm.sub_const _

theorem meas_jJ {n : ℕ} (r0 : ℝ) : Measurable (jJ (n := n) r0) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun x => ?_) measurable_snd
  exact Complex.measurable_ofReal.comp (((measurable_pi_apply x).comp measurable_fst).const_add _)

theorem meas_eE {n : ℕ} (g : ℝ) : Measurable (eE (n := n) g) :=
  measurable_pi_iff.mpr fun b => Circle.exp.continuous.measurable.comp ((measurable_pi_apply b).const_mul _)

theorem meas_dD {n : ℕ} [NeZero n] (r0 : ℝ) : Measurable (dD (n := n) r0) :=
  Finset.measurable_prod _ fun x _ => ENNReal.measurable_ofReal.comp (((measurable_pi_apply x).const_add _).const_mul _)

theorem map_moduli {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) :
    Measure.map (fun z : Si n → ℂ => fun x => ‖z x‖ - c.ρ0) volume = (HiggsIF.siteMeasure (ZMod n) c).withDensity (dD c.ρ0) := by
  have hs : SigmaFinite (((volume : Measure ℝ).restrict (Set.Ici (-c.ρ0))).withDensity fun r => ENNReal.ofReal (2 * Real.pi * (c.ρ0 + r))) :=
    SigmaFinite.withDensity_ofReal _
  have hm : Measurable fun z : ℂ => ‖z‖ - c.ρ0 := by fun_prop
  have h := (measurePreserving_pi (fun _ : Si n => (volume : Measure ℂ))
    (fun _ : Si n => ((volume : Measure ℝ).restrict (Set.Ici (-c.ρ0))).withDensity fun r => ENNReal.ofReal (2 * Real.pi * (c.ρ0 + r)))
    (f := fun _ z => ‖z‖ - c.ρ0) fun _ => ⟨hm, map_norm c.ρ0⟩).map_eq
  rw [pi_wd _ (by fun_prop)] at h
  exact h

theorem map_links {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) :
    Measure.map (eE (n := n) c.γ) (HiggsIF.bondMeasure (ZMod n) c) =
      ENNReal.ofReal (2 * Real.pi / c.γ) ^ Fintype.card (Bo n) • Measure.pi fun _ : Bo n => haarC := by
  have hs : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi / c.γ) • haarC) := haarC.smul_finite ENNReal.ofReal_ne_top
  have hm : Measurable fun B : ℝ => Circle.exp (c.γ * B) := Circle.exp.continuous.measurable.comp (measurable_const_mul _)
  have h := (measurePreserving_pi (fun _ : Bo n => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)))
    (fun _ : Bo n => ENNReal.ofReal (2 * Real.pi / c.γ) • haarC)
    (f := fun _ B => Circle.exp (c.γ * B)) fun _ => ⟨hm, map_exp c.γ_pos⟩).map_eq
  rw [pi_sm _ ENNReal.ofReal_ne_top] at h
  exact h

/-- the measure identity. -/
theorem map_key {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) :
    ENNReal.ofReal (2 * Real.pi / c.γ) ^ Fintype.card (Bo n) • Measure.map (nN c.ρ0) (volY n) =
      Measure.map (Prod.map id (eE c.γ)) ((TorusLibF.nu n c).withDensity fun q => dD c.ρ0 q.1) := by
  have h1 : Measure.map (nN c.ρ0) (volY n) = (((HiggsIF.siteMeasure (ZMod n) c).withDensity (dD c.ρ0)).prod (Measure.pi fun _ : Bo n => haarC)) := by
    have hm : Measurable fun z : Si n → ℂ => fun x => ‖z x‖ - c.ρ0 := measurable_pi_iff.mpr fun x => (measurable_pi_apply x).norm.sub_const _
    rw [← map_moduli, ← Measure.map_id (μ := Measure.pi fun _ : Bo n => haarC), Measure.map_prod_map _ _ hm measurable_id]
    rfl
  have hD : SFinite ((HiggsIF.siteMeasure (ZMod n) c).withDensity (dD c.ρ0)) := inferInstance
  have hne : ENNReal.ofReal (2 * Real.pi / c.γ) ^ Fintype.card (Bo n) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [h1, ← Measure.prod_smul_right, ← map_links, TorusLibF.nu, ← prod_withDensity_left (meas_dD _),
    ← Measure.map_prod_map _ _ measurable_id (meas_eE _), Measure.map_id]

/-! ## step 6: the sum over the closed integer fields converges and is measurable -/

instance countable_Cl {n : ℕ} [NeZero n] : Countable (Cl n) := inferInstance

theorem meas_curvC {n : ℕ} (e : ℝ) (m : Pl n → ℤ) : Measurable fun Y : Yy n => curvC e Y.2 m := by
  have h : ∀ b : Bo n, Measurable fun Y : Yy n => Complex.arg (Y.2 b) / e := fun b =>
    (Complex.measurable_arg.comp (AvP.continuous_coeC.measurable.comp ((measurable_pi_apply b).comp measurable_snd))).div_const _
  refine measurable_pi_iff.mpr fun p => ?_
  simp only [curvC, HiggsIF.curv, HiggsIF.dBond]
  exact ((((h _).add (h _)).sub (h _)).sub (h _)).add_const _

/-- the exponent of the weight without the curvature. -/
noncomputable def kK {n : ℕ} [NeZero n] (l ρ0 dm : ℝ) (Y : Yy n) : ℝ :=
  -(1 / 2 * ∑ b, ‖covD (cl Y.2) Y.1 b‖ ^ 2) - l * ∑ x, (‖Y.1 x‖ ^ 2 - ρ0 ^ 2) ^ 2 - 1 / 2 * dm * ∑ x, ‖Y.1 x‖ ^ 2

theorem wgt0_eq {n : ℕ} [NeZero n] (l ρ0 dm : ℝ) (Y : Yy n) (F : Pl n → ℝ) :
    wgt0 l ρ0 dm Y F = Real.exp (kK l ρ0 dm Y) * ∏ p, Real.exp (-(F p) ^ 2 / 2) := by
  rw [← Real.exp_sum, ← Real.exp_add, wgt0, act0, kK]
  congr 1
  have h : ∑ p, -(F p) ^ 2 / 2 = -(1 / 2 * ∑ p, F p ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h]
  ring

theorem meas_kK {n : ℕ} [NeZero n] (l ρ0 dm : ℝ) : Measurable (kK (n := n) l ρ0 dm) := by
  have h1 : ∀ x : Si n, Measurable fun Y : Yy n => Y.1 x := fun x => (measurable_pi_apply x).comp measurable_fst
  have h2 : ∀ b : Bo n, Measurable fun Y : Yy n => ((Y.2 b : Circle) : ℂ) := fun b =>
    AvP.continuous_coeC.measurable.comp ((measurable_pi_apply b).comp measurable_snd)
  unfold kK covD cl
  fun_prop

theorem meas_wgt0 {n : ℕ} [NeZero n] (e l ρ0 dm : ℝ) (m : Pl n → ℤ) : Measurable fun Y : Yy n => wgt0 l ρ0 dm Y (curvC e Y.2 m) := by
  simp only [wgt0_eq]
  refine (Real.measurable_exp.comp (meas_kK l ρ0 dm)).mul (Finset.measurable_prod _ fun p _ => ?_)
  have h := (measurable_pi_apply p).comp (meas_curvC (n := n) e m)
  exact Real.measurable_exp.comp ((h.pow_const 2).neg.div_const _)

theorem wgt0_nonneg {n : ℕ} [NeZero n] (l ρ0 dm : ℝ) (Y : Yy n) (F : Pl n → ℝ) : 0 ≤ wgt0 l ρ0 dm Y F := (Real.exp_pos _).le

theorem arg_box {n : ℕ} {g : ℝ} (hg : 0 < g) (u : Bo n → Circle) (b : Bo n) :
    Complex.arg (u b) / g ∈ Set.Ioc (-(Real.pi / g)) (Real.pi / g) := by
  constructor
  · rw [← neg_div]
    exact div_lt_div_of_pos_right (Complex.neg_pi_lt_arg _) hg
  · exact div_le_div_of_nonneg_right (Complex.arg_le_pi _) hg.le

theorem sE_ne_top {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (Y : Yy n) : sE c.γ c.lam c.ρ0 c.δm Y ≠ ∞ := by
  have h1 := HiggsBridge.C2aux.tsum_plaqF_le c (fun b => Complex.arg (Y.2 b) / c.γ) (arg_box c.γ_pos Y.2)
  have h2 := ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun m : Pl n → ℤ => HiggsIF.IsClosedForm m))
    (fun m => ENNReal.ofReal (HiggsBridge.C2aux.plaqF c (fun b => Complex.arg (Y.2 b) / c.γ) m))
  have h3 : sE c.γ c.lam c.ρ0 c.δm Y = ENNReal.ofReal (Real.exp (kK c.lam c.ρ0 c.δm Y)) *
      ∑' m : Cl n, ENNReal.ofReal (HiggsBridge.C2aux.plaqF c (fun b => Complex.arg (Y.2 b) / c.γ) m.1) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [wgt0_eq, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  rw [h3]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (h2.trans h1))

theorem summable_wgt0 {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (Y : Yy n) :
    Summable fun m : Cl n => wgt0 c.lam c.ρ0 c.δm Y (curvC c.γ Y.2 m.1) := by
  have h := ENNReal.summable_toReal (sE_ne_top c Y)
  simpa only [ENNReal.toReal_ofReal (wgt0_nonneg _ _ _ _ _)] using h

theorem summable_sC {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) {G : (Pl n → ℝ) → ℂ} {C : ℝ} (hC : ∀ F, ‖G F‖ ≤ C) (Y : Yy n) :
    Summable fun m : Cl n => (wgt0 c.lam c.ρ0 c.δm Y (curvC c.γ Y.2 m.1) : ℂ) * G (curvC c.γ Y.2 m.1) := by
  refine Summable.of_norm_bounded ((summable_wgt0 c Y).mul_right C) fun m => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wgt0_nonneg _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (hC _) (wgt0_nonneg _ _ _ _ _)

theorem meas_sE {n : ℕ} [NeZero n] (e l ρ0 dm : ℝ) : Measurable (sE (n := n) e l ρ0 dm) :=
  Measurable.tsum fun m => (meas_wgt0 e l ρ0 dm m.1).ennreal_ofReal

theorem meas_sC {n : ℕ} [NeZero n] (e l ρ0 dm : ℝ) {G : (Pl n → ℝ) → ℂ} (hG : Measurable G) : Measurable (sC (n := n) e l ρ0 dm G) :=
  Measurable.tsum fun m => (Complex.measurable_ofReal.comp (meas_wgt0 e l ρ0 dm m.1)).mul (hG.comp (meas_curvC e m.1))

/-! ## step 7: the integrand of the formal model -/

/-- the curvature of the links with the angles `g B` for angles in the box. -/
theorem curvC_eE {n : ℕ} {g : ℝ} (hg : 0 < g) (B : Bo n → ℝ) (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / g)) (Real.pi / g)) (m : Pl n → ℤ) :
    curvC g (eE g B) m = HiggsIF.curv g B m := by
  have h : (fun b => Complex.arg (eE g B b) / g) = B := by
    funext b
    have h1 := (hB b).1
    have h2 := (hB b).2
    rw [← neg_div, div_lt_iff₀ hg] at h1
    rw [le_div_iff₀ hg] at h2
    rw [eE, Circle.arg_exp (by linarith) (by linarith)]
    field_simp
  rw [curvC, h]

/-- the weight of the formal model. -/
theorem weight_eq {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (hκ : c.κ = 1) (r : Si n → ℝ) (B : Bo n → ℝ) (m : Pl n → ℤ) :
    HiggsIF.weight (ZMod n) c r B m = (∏ x, (c.ρ0 + r x)) * wgt0 c.lam c.ρ0 c.δm (jJ c.ρ0 (r, eE c.γ B)) (HiggsIF.curv c.γ B m) := by
  have h1 : ∀ x : Si n, ‖(jJ c.ρ0 (r, eE c.γ B)).1 x‖ ^ 2 = (c.ρ0 + r x) ^ 2 := fun x => by
    rw [jJ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ∀ b : Bo n, HiggsIF.hop c (r b.1) (r (b.1 + HiggsIF.unitVec (ZMod n) b.2)) (B b) =
      Real.exp (-(1 / 2 * ‖covD (cl (jJ c.ρ0 (r, eE c.γ B)).2) (jJ c.ρ0 (r, eE c.γ B)).1 b‖ ^ 2)) := fun b => by
    rw [HiggsIF.hop, hκ, mul_one]
    simp only [covD, cl, jJ, eE, Circle.coe_exp, ev]
    rw [mul_comm Complex.I]
  rw [wgt0_eq, HiggsIF.weight]
  simp only [HiggsIF.siteFactor, h2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum]
  simp only [mul_assoc]
  congr 1
  simp only [← mul_assoc]
  congr 1
  rw [← Real.exp_add, ← Real.exp_add, kK]
  congr 1
  simp only [h1, Finset.sum_neg_distrib, Finset.mul_sum]
  ring

theorem prod_two_pi {n : ℕ} [NeZero n] (r0 : ℝ) (r : Si n → ℝ) (hr : ∀ x, -r0 ≤ r x) :
    dD r0 r = ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card (Si n) * ∏ x, (r0 + r x)) := by
  rw [dD, ← ENNReal.ofReal_prod_of_nonneg fun x _ => mul_nonneg (by positivity) (by linarith [hr x]), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

/-- the density times the sum with values in `[0, ∞]`. -/
theorem dD_sE {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (hκ : c.κ = 1) (r : Si n → ℝ) (B : Bo n → ℝ) (hr : ∀ x, -c.ρ0 ≤ r x)
    (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) :
    dD c.ρ0 r * sE c.γ c.lam c.ρ0 c.δm (jJ c.ρ0 (r, eE c.γ B)) =
      ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card (Si n)) * ∑' m : Cl n, TorusLibF.wd n c m.1 (r, B) := by
  have hp : 0 ≤ ∏ x, (c.ρ0 + r x) := Finset.prod_nonneg fun x _ => by linarith [hr x]
  rw [sE, prod_two_pi _ _ hr, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [TorusLibF.wd, weight_eq c hκ, show (jJ c.ρ0 (r, eE c.γ B)).2 = eE c.γ B from rfl, curvC_eE c.γ_pos B hB,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hp), ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- the density times the sum with complex values. -/
theorem dD_sC {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (hκ : c.κ = 1) (G : (Pl n → ℝ) → ℂ) (r : Si n → ℝ) (B : Bo n → ℝ) (hr : ∀ x, -c.ρ0 ≤ r x)
    (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) :
    (dD c.ρ0 r).toReal • sC c.γ c.lam c.ρ0 c.δm G (jJ c.ρ0 (r, eE c.γ B)) =
      ((2 * Real.pi) ^ Fintype.card (Si n)) • ∑' m : Cl n, HiggsIF.weight (ZMod n) c r B m.1 • G (HiggsIF.curv c.γ B m.1) := by
  have hp : 0 ≤ ∏ x, (c.ρ0 + r x) := Finset.prod_nonneg fun x _ => by linarith [hr x]
  rw [sC, prod_two_pi _ _ hr, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hp), Complex.real_smul, Complex.real_smul, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [weight_eq c hκ, show (jJ c.ρ0 (r, eE c.γ B)).2 = eE c.γ B from rfl, curvC_eE c.γ_pos B hB, Complex.real_smul]
  push_cast
  ring

/-! ## step 8: the integrals -/

/-- the constant per bonds. -/
noncomputable def cB (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi / c.γ) ^ Fintype.card (Bo n)

theorem cB_ne_top (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) : cB n c ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem cB_ne_zero (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) : cB n c ≠ 0 := by
  have h : 0 < 2 * Real.pi / c.γ := div_pos (by positivity) c.γ_pos
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr h).ne'

theorem ae_box_nu {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) :
    ∀ᵐ q ∂(TorusLibF.nu n c), (∀ x, -c.ρ0 ≤ q.1 x) ∧ ∀ b, q.2 b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ) :=
  (TorusLibF.ae_nu_ge n c).and
    ((Measure.quasiMeasurePreserving_snd (μ := HiggsIF.siteMeasure (ZMod n) c) (ν := HiggsIF.bondMeasure (ZMod n) c)).ae
      (HiggsBridge.C2aux.ae_box c))

theorem meas_dD1 {n : ℕ} [NeZero n] (r0 : ℝ) : Measurable fun q : (Si n → ℝ) × (Bo n → ℝ) => dD r0 q.1 := (meas_dD r0).comp measurable_fst

theorem dD_lt_top {n : ℕ} [NeZero n] (r0 : ℝ) (r : Si n → ℝ) : dD r0 r < ∞ := ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

/-- the change of variables for a function that does not see the phases, with values in `[0, ∞]`. -/
theorem lint_change {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) {f : Yy n → ℝ≥0∞} (hf : Measurable f) (hinv : ∀ Y, f (tP Y) = f (moP Y)) :
    cB n c * ∫⁻ Y, f Y ∂(volY n) = ∫⁻ q, dD c.ρ0 q.1 * f (jJ c.ρ0 (q.1, eE c.γ q.2)) ∂(TorusLibF.nu n c) := by
  have hj : Measurable fun q => f (jJ (n := n) c.ρ0 q) := hf.comp (meas_jJ _)
  have h1 : ∫⁻ Y, f Y ∂(volY n) = ∫⁻ q, f (jJ c.ρ0 q) ∂(Measure.map (nN c.ρ0) (volY n)) := by
    rw [lintegral_map hj (meas_nN _), ← mp_tP.lintegral_comp hf]
    exact lintegral_congr fun Y => by rw [hinv, moP_eq c.ρ0]
  have hm : Measurable (Prod.map (id : (Si n → ℝ) → (Si n → ℝ)) (eE (n := n) c.γ)) := measurable_id.prodMap (meas_eE _)
  have hg : Measurable fun q : (Si n → ℝ) × (Bo n → ℝ) => f (jJ c.ρ0 (Prod.map id (eE c.γ) q)) := hf.comp ((meas_jJ _).comp hm)
  rw [h1, ← smul_eq_mul, ← lintegral_smul_measure, cB, map_key, lintegral_map hj hm, lintegral_withDensity_eq_lintegral_mul _ (meas_dD1 _) hg]
  rfl

/-- the change of variables for a function that does not see the phases, with complex values. -/
theorem int_change {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) {f : Yy n → ℂ} (hf : Measurable f) (hinv : ∀ Y, f (tP Y) = f (moP Y)) :
    (cB n c).toReal • ∫ Y, f Y ∂(volY n) = ∫ q, (dD c.ρ0 q.1).toReal • f (jJ c.ρ0 (q.1, eE c.γ q.2)) ∂(TorusLibF.nu n c) := by
  have hj : Measurable fun q => f (jJ (n := n) c.ρ0 q) := hf.comp (meas_jJ _)
  have h1 : ∫ Y, f Y ∂(volY n) = ∫ q, f (jJ c.ρ0 q) ∂(Measure.map (nN c.ρ0) (volY n)) := by
    rw [integral_map (meas_nN _).aemeasurable hj.aestronglyMeasurable]
    conv_lhs => rw [← mp_tP.map_eq]
    rw [integral_map mp_tP.measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun Y => by simp only [hinv, moP_eq c.ρ0])
  have hm : Measurable (Prod.map (id : (Si n → ℝ) → (Si n → ℝ)) (eE (n := n) c.γ)) := measurable_id.prodMap (meas_eE _)
  rw [h1, ← integral_smul_measure, cB, map_key, integral_map hm.aemeasurable hj.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (meas_dD1 _) (ae_of_all _ fun q => dD_lt_top _ _)]
  rfl

theorem sE_inv {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (Y : Yy n) :
    sE c.γ c.lam c.ρ0 c.δm (tP Y) = sE c.γ c.lam c.ρ0 c.δm (moP Y) := by rw [tP_eq, sE_gY c.γ_pos]

theorem sC_inv {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (G : (Pl n → ℝ) → ℂ) (Y : Yy n) :
    sC c.γ c.lam c.ρ0 c.δm G (tP Y) = sC c.γ c.lam c.ρ0 c.δm G (moP Y) := by rw [tP_eq, sC_gY c.γ_pos]

theorem lint_wd {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) :
    ∫⁻ q, ∑' m : Cl n, TorusLibF.wd n c m.1 q ∂(TorusLibF.nu n c) = TorusLibF.muT n c Set.univ := by
  rw [lintegral_tsum fun m : Cl n => (TorusLibF.measurable_wd n c m.1).aemeasurable, ← lintegral_one, TorusLibF.lintegral_muT n c _ measurable_const]
  simp only [mul_one]

/-- the absolute convergence. -/
theorem lint_sE_ne_top {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (hκ : c.κ = 1) : ∫⁻ Y : Yy n, sE c.γ c.lam c.ρ0 c.δm Y ∂(volY n) ≠ ∞ := by
  have h1 := lint_change c (meas_sE c.γ c.lam c.ρ0 c.δm) (sE_inv (n := n) c)
  have h2 : ∫⁻ q, dD c.ρ0 q.1 * sE c.γ c.lam c.ρ0 c.δm (jJ c.ρ0 (q.1, eE c.γ q.2)) ∂(TorusLibF.nu n c) =
      ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card (Si n)) * TorusLibF.muT n c Set.univ := by
    rw [← lint_wd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr_ae ((ae_box_nu c).mono fun q hq => dD_sE c hκ q.1 q.2 hq.1 hq.2)
  rw [h2] at h1
  intro h
  rw [h, ENNReal.mul_top (cB_ne_zero n c)] at h1
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _) h1.symm

/-- the sum of the formal model is integrable. -/
theorem integrable_formal {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) {G : (Pl n → ℝ) → ℂ} (hG : Measurable G) {C : ℝ} (hC : ∀ F, ‖G F‖ ≤ C) :
    Integrable (fun q : (Si n → ℝ) × (Bo n → ℝ) => ∑' m : Cl n, HiggsIF.weight (ZMod n) c q.1 q.2 m.1 • G (HiggsIF.curv c.γ q.2 m.1))
      (TorusLibF.nu n c) := by
  have hm : ∀ m : Cl n, Measurable fun q : (Si n → ℝ) × (Bo n → ℝ) => HiggsIF.weight (ZMod n) c q.1 q.2 m.1 • G (HiggsIF.curv c.γ q.2 m.1) :=
    fun m => HiggsBridge.C2aux.measurable_integrand c (fun ω => G ω.1) (hG.comp measurable_fst) m.1
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ q, ‖∑' m : Cl n, HiggsIF.weight (ZMod n) c q.1 q.2 m.1 • G (HiggsIF.curv c.γ q.2 m.1)‖ₑ ∂(TorusLibF.nu n c) ≤
      ∫⁻ q, ENNReal.ofReal C * ∑' m : Cl n, TorusLibF.wd n c m.1 q ∂(TorusLibF.nu n c) := by
    refine lintegral_mono_ae ((ae_box_nu c).mono fun q hq => ?_)
    refine (enorm_tsum_le_tsum_enorm).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [enorm_smul, mul_comm, TorusLibF.wd, Real.enorm_of_nonneg (TorusLibF.weight_nonneg n c q.1 q.2 m.1 hq.1)]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _)
  refine lt_of_le_of_lt h1 ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_wd]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- **the identity of the integrals.** -/
theorem int0_eq {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) (hκ : c.κ = 1) {G : (Pl n → ℝ) → ℂ} (hG : Measurable G) (hb : ∃ C : ℝ, ∀ F, ‖G F‖ ≤ C) :
    (cB n c).toReal • int0 c.γ c.lam c.ρ0 c.δm G =
      ((2 * Real.pi) ^ Fintype.card (Si n)) • HiggsIF.torusIntegral (ZMod n) c (fun ω => G ω.1) := by
  obtain ⟨C, hC⟩ := hb
  have h1 := int_change c (meas_sC (n := n) c.γ c.lam c.ρ0 c.δm hG) (sC_inv c G)
  have h2 : ∫ q, (dD c.ρ0 q.1).toReal • sC c.γ c.lam c.ρ0 c.δm G (jJ c.ρ0 (q.1, eE c.γ q.2)) ∂(TorusLibF.nu n c) =
      ((2 * Real.pi) ^ Fintype.card (Si n)) •
        ∫ q, ∑' m : Cl n, HiggsIF.weight (ZMod n) c q.1 q.2 m.1 • G (HiggsIF.curv c.γ q.2 m.1) ∂(TorusLibF.nu n c) := by
    rw [← integral_smul]
    exact integral_congr_ae ((ae_box_nu c).mono fun q hq => dD_sC c hκ G q.1 q.2 hq.1 hq.2)
  have h3 := HiggsBridge.C2aux.integral_tsum_eq_torusIntegral (n := n) c (fun ω => G ω.1) (hG.comp measurable_fst) ⟨C, fun ω => hC _⟩
  have h4 := integral_prod _ (integrable_formal c hG hC)
  rw [show int0 c.γ c.lam c.ρ0 c.δm G = ∫ Y : Yy n, sC c.γ c.lam c.ρ0 c.δm G Y ∂(volY n) from rfl, h1, h2, ← h3]
  exact congrArg _ h4

end StP

/-- **The starting point.** -/
theorem start : Start := by
  intro n _ c G hκ hG hb
  have hK1 : 0 < (StP.cB n c).toReal := ENNReal.toReal_pos (StP.cB_ne_zero n c) (StP.cB_ne_top n c)
  have hK2 : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card (Si n) := by positivity
  have hZ : 0 < HiggsIF.torusZ (ZMod n) c := by
    rw [TorusLibF.torusZ_eq]
    exact TorusLibF.muT_real_pos n c
  have h1 := StP.int0_eq c hκ hG hb
  have h2 := StP.int0_eq (n := n) c hκ (G := fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  rw [HiggsBridge.C2aux.torusIntegral_one_complex] at h2
  have e1 : int0 c.γ c.lam c.ρ0 c.δm G =
      (((StP.cB n c).toReal⁻¹ * (2 * Real.pi) ^ Fintype.card (Si n) : ℝ) : ℂ) * HiggsIF.torusIntegral (ZMod n) c (fun ω => G ω.1) := by
    rw [Complex.ofReal_mul, mul_assoc, ← Complex.real_smul (x := (2 * Real.pi) ^ Fintype.card (Si n)), ← h1, ← Complex.real_smul, smul_smul,
      inv_mul_cancel₀ hK1.ne', one_smul]
  have e2 : int0 c.γ c.lam c.ρ0 c.δm (fun _ : Pl n → ℝ => 1) =
      (((StP.cB n c).toReal⁻¹ * (2 * Real.pi) ^ Fintype.card (Si n) : ℝ) : ℂ) * (HiggsIF.torusZ (ZMod n) c : ℂ) := by
    rw [Complex.ofReal_mul, mul_assoc, ← Complex.real_smul (x := (2 * Real.pi) ^ Fintype.card (Si n)), ← h2, ← Complex.real_smul, smul_smul,
      inv_mul_cancel₀ hK1.ne', one_smul]
  have hK : 0 < (StP.cB n c).toReal⁻¹ * (2 * Real.pi) ^ Fintype.card (Si n) := mul_pos (inv_pos.mpr hK1) hK2
  refine ⟨?_, ⟨_, mul_pos hK hZ, ?_⟩, StP.lint_sE_ne_top c hκ⟩
  · rw [e1, e2, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hK.ne'), HiggsIF.torusExp, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  · rw [e2, ← Complex.ofReal_mul]

end PaperLean

#print axioms PaperLean.start
#print axioms PaperLean.startGauge
