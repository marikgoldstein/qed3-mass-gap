import PaperChnW
import PaperAvProof
import PaperStartProof

/-!
# One step for complex functions, the first step, all steps: proofs of `OneStepC`, `RepStep`, `RepFirst`, `RepStepW`, `RepHistW`

`OneStepC` : the two sides are integrals of the same function for two measures on the pairs (fine configuration, new configuration); by `oneStep` the two measures agree on the sets that are invariant under block gauge functions, so the integrals of invariant functions with values in a Banach space agree (`integral_trim`).
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

namespace RpP

theorem en_real {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hx]

section OneStep

variable {n : ℕ} [NeZero n]

/-- the sets of pairs of configurations that are invariant under the block gauge functions of the fine one. -/
def mInv (n : ℕ) [NeZero n] : MeasurableSpace (Yy (5 * n) × Yy n) where
  MeasurableSet' := fun A => MeasurableSet A ∧ ∀ (lam : Si (5 * n) → Circle), (∀ y : Si n, lam (corner y) = 1) → ∀ Y Y', (gY lam Y, Y') ∈ A ↔ (Y, Y') ∈ A
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun A h => ⟨h.1.compl, fun lam hl Y Y' => not_congr (h.2 lam hl Y Y')⟩
  measurableSet_iUnion := fun f h => ⟨MeasurableSet.iUnion fun i => (h i).1, fun lam hl Y Y' => by
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => (h i).2 lam hl Y Y'⟩

theorem mInv_le : mInv n ≤ (inferInstance : MeasurableSpace (Yy (5 * n) × Yy n)) := fun _ h => h.1

theorem ms_inv {F : Yy (5 * n) → Yy n → ℂ} (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) (hi : ∀ Y', BlockInv fun Y => F Y Y') : @Measurable _ _ (mInv n) _ fun p : Yy (5 * n) × Yy n => F p.1 p.2 := by
  intro B hB
  refine ⟨hF hB, fun lam hl Y Y' => ?_⟩
  have h1 : F (gY lam Y) Y' = F Y Y' := hi Y' lam Y hl
  simp only [Set.mem_preimage, h1]

/-- the kernel as a density on the pairs (fine configuration, new scalar field), and on the pairs (new configuration, raw variables). -/
def k1 (p : Yy (5 * n) × (Si n → ℂ)) : ℝ := kerD (cl p.1.2) p.1.1 p.2
def k2 (p : Yy n × Yy (5 * n)) : ℝ := kerD (cl (eff p.1 p.2).2) p.2.1 p.1.1
def f1 (p : Yy (5 * n) × (Si n → ℂ)) : Yy (5 * n) × Yy n := (p.1, (p.2, avuC p.1.2))
def f2 (p : Yy n × Yy (5 * n)) : Yy (5 * n) × Yy n := (eff p.1 p.2, p.1)

theorem ms_k1 : Measurable (k1 (n := n)) := AvP.meas_kerD_cl
theorem ms_f1 : Measurable (f1 (n := n)) := measurable_fst.prodMk (measurable_snd.prodMk (AvP.meas_avuC.comp (measurable_snd.comp measurable_fst)))
theorem ms_eff : Measurable fun p : Yy n × Yy (5 * n) => eff p.1 p.2 := by
  have a1 : Measurable fun p : Yy n × Yy (5 * n) => p.2.1 := measurable_fst.comp measurable_snd
  have a2 : Measurable fun p : Yy n × Yy (5 * n) => p.1.2 := measurable_snd.comp measurable_fst
  have a3 : Measurable fun p : Yy n × Yy (5 * n) => p.2.2 := measurable_snd.comp measurable_snd
  have h2 := AvP.meas_fib.comp (a2.prodMk a3)
  exact a1.prodMk h2
theorem ms_f2 : Measurable (f2 (n := n)) := ms_eff.prodMk measurable_fst
theorem ms_k2 : Measurable (k2 (n := n)) := by
  have a1 : Measurable fun p : Yy n × Yy (5 * n) => p.1.1 := measurable_fst.comp measurable_fst
  have h1 := AvP.meas_kerD_cl.comp ((ms_eff (n := n)).prodMk a1)
  exact h1
theorem k1_nn (p : Yy (5 * n) × (Si n → ℂ)) : 0 ≤ k1 p := AvP.kerD_nonneg _ _ _
theorem k2_nn (p : Yy n × Yy (5 * n)) : 0 ≤ k2 p := AvP.kerD_nonneg _ _ _

instance sf_volY (m : ℕ) [NeZero m] : SigmaFinite (volY m) := by unfold volY; infer_instance

/-- the two measures on the pairs of configurations. -/
def nu1 (n : ℕ) [NeZero n] : Measure (Yy (5 * n) × Yy n) := (((volY (5 * n)).prod (volume : Measure (Si n → ℂ))).withDensity fun p => ENNReal.ofReal (k1 p)).map f1
def nu2 (n : ℕ) [NeZero n] : Measure (Yy (5 * n) × Yy n) := (((volY n).prod (volY (5 * n))).withDensity fun p => ENNReal.ofReal (k2 p)).map f2

/-- **the two measures agree on the invariant sets.** -/
theorem nu_eq : (nu1 n).trim mInv_le = (nu2 n).trim mInv_le := by
  refine @Measure.ext _ (mInv n) _ _ fun A hA => ?_
  rw [trim_measurableSet_eq mInv_le hA, trim_measurableSet_eq mInv_le hA]
  have hA1 : MeasurableSet A := hA.1
  let F : Yy (5 * n) → Yy n → ℝ := fun Y Y' => A.indicator (fun _ => (1 : ℝ)) (Y, Y')
  have hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2 := measurable_const.indicator hA1
  have h0 : ∀ Y Y', 0 ≤ F Y Y' := fun Y Y' => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 := oneStep n F hF h0 fun Y' lam Y hl => by
    have h2 := hA.2 lam hl Y Y'
    show A.indicator (fun _ => (1 : ℝ)) (gY lam Y, Y') = A.indicator (fun _ => (1 : ℝ)) (Y, Y')
    by_cases h3 : (Y, Y') ∈ A
    · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (h2.2 h3)]
    · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem fun h => h3 (h2.1 h)]
  have e1 : nu1 n A = ∫⁻ Y, (∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (F Y (ψ, avuC Y.2) * kerD (cl Y.2) Y.1 ψ)) ∂(volY (5 * n)) := by
    unfold nu1
    rw [Measure.map_apply ms_f1 hA1, withDensity_apply _ (ms_f1 hA1), ← lintegral_indicator (ms_f1 hA1)]
    have h4 : ∀ p : Yy (5 * n) × (Si n → ℂ), (f1 ⁻¹' A).indicator (fun p => ENNReal.ofReal (k1 p)) p = ENNReal.ofReal (F p.1 (p.2, avuC p.1.2) * kerD (cl p.1.2) p.1.1 p.2) := by
      intro p
      by_cases h3 : f1 p ∈ A
      · rw [Set.indicator_of_mem (show p ∈ f1 ⁻¹' A from h3)]
        show _ = ENNReal.ofReal (A.indicator (fun _ => (1 : ℝ)) (f1 p) * _)
        rw [Set.indicator_of_mem h3, one_mul]; rfl
      · rw [Set.indicator_of_notMem (show p ∉ f1 ⁻¹' A from h3)]
        show _ = ENNReal.ofReal (A.indicator (fun _ => (1 : ℝ)) (f1 p) * _)
        rw [Set.indicator_of_notMem h3, zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr h4, lintegral_prod]
    exact ((ENNReal.measurable_ofReal.comp ((hF.comp ms_f1).mul ms_k1))).aemeasurable
  have e2 : nu2 n A = ∫⁻ Y', (∫⁻ Y, ENNReal.ofReal (F (Y.1, fib Y'.2 Y.2) Y' * kerD (cl (fib Y'.2 Y.2)) Y.1 Y'.1) ∂(volY (5 * n))) ∂(volY n) := by
    unfold nu2
    rw [Measure.map_apply ms_f2 hA1, withDensity_apply _ (ms_f2 hA1), ← lintegral_indicator (ms_f2 hA1)]
    have h4 : ∀ p : Yy n × Yy (5 * n), (f2 ⁻¹' A).indicator (fun p => ENNReal.ofReal (k2 p)) p = ENNReal.ofReal (F (p.2.1, fib p.1.2 p.2.2) p.1 * kerD (cl (fib p.1.2 p.2.2)) p.2.1 p.1.1) := by
      intro p
      by_cases h3 : f2 p ∈ A
      · rw [Set.indicator_of_mem (show p ∈ f2 ⁻¹' A from h3)]
        show _ = ENNReal.ofReal (A.indicator (fun _ => (1 : ℝ)) (f2 p) * _)
        rw [Set.indicator_of_mem h3, one_mul]; rfl
      · rw [Set.indicator_of_notMem (show p ∉ f2 ⁻¹' A from h3)]
        show _ = ENNReal.ofReal (A.indicator (fun _ => (1 : ℝ)) (f2 p) * _)
        rw [Set.indicator_of_notMem h3, zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr h4, lintegral_prod]
    exact ((ENNReal.measurable_ofReal.comp ((hF.comp ms_f2).mul ms_k2))).aemeasurable
  rw [e1, e2, h1]

theorem int_nu1 {F : Yy (5 * n) → Yy n → ℂ} (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) :
    ∫ p, F p.1 p.2 ∂(nu1 n) = ∫ p : Yy (5 * n) × (Si n → ℂ), F p.1 (p.2, avuC p.1.2) * (kerD (cl p.1.2) p.1.1 p.2 : ℂ) ∂((volY (5 * n)).prod volume) := by
  unfold nu1
  rw [integral_map ms_f1.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul (f := fun p => ENNReal.ofReal (k1 p)) (ENNReal.measurable_ofReal.comp ms_k1) (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show (ENNReal.ofReal (k1 p)).toReal • F p.1 (p.2, avuC p.1.2) = _
  rw [ENNReal.toReal_ofReal (k1_nn p), Complex.real_smul, mul_comm]; rfl

theorem int_nu2 {F : Yy (5 * n) → Yy n → ℂ} (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) :
    ∫ p, F p.1 p.2 ∂(nu2 n) = ∫ p : Yy n × Yy (5 * n), F (eff p.1 p.2) p.1 * (kerD (cl (eff p.1 p.2).2) p.2.1 p.1.1 : ℂ) ∂((volY n).prod (volY (5 * n))) := by
  unfold nu2
  rw [integral_map ms_f2.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul (f := fun p => ENNReal.ofReal (k2 p)) (ENNReal.measurable_ofReal.comp ms_k2) (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show (ENNReal.ofReal (k2 p)).toReal • F (eff p.1 p.2) p.1 = _
  rw [ENNReal.toReal_ofReal (k2_nn p), Complex.real_smul, mul_comm]; rfl

end OneStep

end RpP

/-- one step for complex functions, with the integrability of both sides. -/
theorem RpP.oneI (n : ℕ) [NeZero n] (F : Yy (5 * n) → Yy n → ℂ) (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) (hi : ∀ Y', BlockInv fun Y => F Y Y')
    (hfin : ∫⁻ Y, (∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (‖F Y (ψ, avuC Y.2)‖ * kerD (cl Y.2) Y.1 ψ)) ∂(volY (5 * n)) ≠ ⊤) :
    Integrable (fun p : Yy (5 * n) × (Si n → ℂ) => F p.1 (p.2, avuC p.1.2) * (kerD (cl p.1.2) p.1.1 p.2 : ℂ)) ((volY (5 * n)).prod volume) ∧
    Integrable (fun p : Yy n × Yy (5 * n) => F (eff p.1 p.2) p.1 * (kerD (cl (eff p.1 p.2).2) p.2.1 p.1.1 : ℂ)) ((volY n).prod (volY (5 * n))) ∧
    ∫ Y, (∫ ψ : Si n → ℂ, F Y (ψ, avuC Y.2) * (kerD (cl Y.2) Y.1 ψ : ℂ)) ∂(volY (5 * n)) =
      ∫ Y', (∫ Y, F (eff Y' Y) Y' * (kerD (cl (eff Y' Y).2) Y.1 Y'.1 : ℂ) ∂(volY (5 * n))) ∂(volY n) := by
  have hN : Measurable fun p : Yy (5 * n) × Yy n => ‖F p.1 p.2‖ := hF.norm
  have h1 := oneStep n (fun Y Y' => ‖F Y Y'‖) hN (fun _ _ => norm_nonneg _) fun Y' lam Y hl => congrArg norm (hi Y' lam Y hl)
  rw [h1] at hfin
  have hm2 : Measurable fun p : Yy n × Yy (5 * n) => F (eff p.1 p.2) p.1 * (kerD (cl (eff p.1 p.2).2) p.2.1 p.1.1 : ℂ) := (hF.comp RpP.ms_f2).mul (Complex.measurable_ofReal.comp RpP.ms_k2)
  have hm1 : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => F p.1 (p.2, avuC p.1.2) * (kerD (cl p.1.2) p.1.1 p.2 : ℂ) := (hF.comp RpP.ms_f1).mul (Complex.measurable_ofReal.comp RpP.ms_k1)
  have hI2 : Integrable (fun p : Yy n × Yy (5 * n) => F (eff p.1 p.2) p.1 * (kerD (cl (eff p.1 p.2).2) p.2.1 p.1.1 : ℂ)) ((volY n).prod (volY (5 * n))) := by
    refine ⟨hm2.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm2.enorm.aemeasurable]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun Y' => lintegral_congr fun Y => ?_)) (lt_top_iff_ne_top.2 hfin)
    rw [enorm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, RpP.en_real (AvP.kerD_nonneg _ _ _)]
    rfl
  have hI1 : Integrable (fun p : Yy (5 * n) × (Si n → ℂ) => F p.1 (p.2, avuC p.1.2) * (kerD (cl p.1.2) p.1.1 p.2 : ℂ)) ((volY (5 * n)).prod volume) := by
    refine ⟨hm1.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm1.enorm.aemeasurable]
    rw [← h1] at hfin
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun Y => lintegral_congr fun ψ => ?_)) (lt_top_iff_ne_top.2 hfin)
    rw [enorm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, RpP.en_real (AvP.kerD_nonneg _ _ _)]
  refine ⟨hI1, hI2, ?_⟩
  have h2 : ∫ p, F p.1 p.2 ∂(RpP.nu1 n) = ∫ p, F p.1 p.2 ∂(RpP.nu2 n) := by
    have hs : @StronglyMeasurable _ _ _ (RpP.mInv n) fun p : Yy (5 * n) × Yy n => F p.1 p.2 := (RpP.ms_inv hF hi).stronglyMeasurable
    rw [integral_trim RpP.mInv_le hs, integral_trim RpP.mInv_le hs, RpP.nu_eq]
  rw [RpP.int_nu1 hF, RpP.int_nu2 hF, integral_prod _ hI1, integral_prod _ hI2] at h2
  exact h2

/-- **One step for complex functions.** -/
theorem oneStepC : OneStepC := fun n _ F hF hi hfin => (RpP.oneI n F hF hi hfin).2

namespace RpP

section Core

variable {n : ℕ} [NeZero n]

/-- the density of the next level for a function of both configurations. -/
def stF (F : Yy (5 * n) → Yy n → ℂ) (Y' : Yy n) : ℂ := ∫ Y, F (eff Y' Y) Y' * (kerD (cl (eff Y' Y).2) Y.1 Y'.1 : ℂ) ∂(volY (5 * n))

/-- the rotation of the raw scalar field by a gauge function. -/
def rotY (c : Si (5 * n) → Circle) (Y : Yy (5 * n)) : Yy (5 * n) := (fun x => (c x : ℂ) * Y.1 x, Y.2)

theorem mp_rot (c : Si (5 * n) → Circle) : MeasurePreserving (rotY c) (volY (5 * n)) (volY (5 * n)) := by
  have h : MeasurePreserving (fun z : Si (5 * n) → ℂ => fun i => rotation (c i) (z i)) volume volume := volume_preserving_pi fun i => (rotation (c i)).measurePreserving
  exact h.prod (MeasurePreserving.id (Measure.pi fun _ : Bo (5 * n) => haarC))

theorem rot_inv (c : Si (5 * n) → Circle) (Y : Yy (5 * n)) : rotY (fun x => (c x)⁻¹) (rotY c Y) = Y := by
  refine Prod.ext (funext fun x => ?_) rfl
  show (((c x)⁻¹ : Circle) : ℂ) * ((c x : ℂ) * Y.1 x) = Y.1 x
  rw [Circle.coe_inv, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

theorem rot_inv' (c : Si (5 * n) → Circle) (Y : Yy (5 * n)) : rotY c (rotY (fun x => (c x)⁻¹) Y) = Y := by
  refine Prod.ext (funext fun x => ?_) rfl
  show (c x : ℂ) * ((((c x)⁻¹ : Circle) : ℂ) * Y.1 x) = Y.1 x
  rw [Circle.coe_inv, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

def rotE (c : Si (5 * n) → Circle) : Yy (5 * n) ≃ᵐ Yy (5 * n) := ⟨⟨rotY c, rotY fun x => (c x)⁻¹, rot_inv c, rot_inv' c⟩, (mp_rot c).measurable, (mp_rot _).measurable⟩

theorem int_rot (c : Si (5 * n) → Circle) (f : Yy (5 * n) → ℂ) : ∫ Y, f (rotY c Y) ∂(volY (5 * n)) = ∫ Y, f Y ∂(volY (5 * n)) :=
  MeasurePreserving.integral_comp' (f := rotE c) (mp_rot c) f

theorem stF_inv {F : Yy (5 * n) → Yy n → ℂ} (hc : ∀ (lam : Si n → Circle) Y Y', F (gY (fun x => lam (bl x)) Y) (gY lam Y') = F Y Y') : GInv (stF F) := by
  intro lam Y'
  let c : Si (5 * n) → Circle := fun x => lam (bl x)
  unfold stF
  rw [← int_rot c fun Y => F (eff (gY lam Y') Y) (gY lam Y') * (kerD (cl (eff (gY lam Y') Y).2) Y.1 (gY lam Y').1 : ℂ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  show F (eff (gY lam Y') (rotY c Y)) (gY lam Y') * (kerD (cl (eff (gY lam Y') (rotY c Y)).2) (rotY c Y).1 (gY lam Y').1 : ℂ) = F (eff Y' Y) Y' * (kerD (cl (eff Y' Y).2) Y.1 Y'.1 : ℂ)
  have h1 : eff (gY lam Y') (rotY c Y) = gY c (eff Y' Y) := by
    refine Prod.ext rfl ?_
    show fib (guC lam Y'.2) Y.2 = guC c (fib Y'.2 Y.2)
    exact AvP.fib_guC lam Y'.2 Y.2
  rw [h1, hc lam (eff Y' Y) Y']
  congr 2
  exact ((coarseCov n lam).2.2 (fib Y'.2 Y.2) Y.1 Y'.1)

theorem ms_ker (Y : Yy (5 * n)) : Measurable fun ψ : Si n → ℂ => kerD (cl Y.2) Y.1 ψ := by
  have h : Measurable fun ψ : Si n → ℂ => ((Y, ψ) : Yy (5 * n) × (Si n → ℂ)) := measurable_prodMk_left
  have h2 := (ms_k1 (n := n)).comp h
  exact h2

theorem ker_one (Y : Yy (5 * n)) : ∫ ψ : Si n → ℂ, (kerD (cl Y.2) Y.1 ψ : ℂ) = 1 := by
  have h1 := (kerMass n).1 (cl Y.2) Y.1
  have hm := ms_ker Y
  have h2 : ∫ ψ : Si n → ℂ, kerD (cl Y.2) Y.1 ψ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ψ => AvP.kerD_nonneg _ _ _) hm.aestronglyMeasurable, h1, ENNReal.toReal_one]
  have h3 := integral_ofReal (𝕜 := ℂ) (f := fun ψ : Si n → ℂ => kerD (cl Y.2) Y.1 ψ) (μ := volume)
  rw [h2] at h3
  exact h3.trans (by simp)

/-- **the step for a finite family of functions** whose sum does not depend on the new scalar field. -/
theorem core {ι : Type} [Fintype ι] (F : ι → Yy (5 * n) → Yy n → ℂ) (hm : ∀ i, Measurable fun p : Yy (5 * n) × Yy n => F i p.1 p.2) (hb : ∀ i Y', BlockInv fun Y => F i Y Y')
    (hc : ∀ i (lam : Si n → Circle) Y Y', F i (gY (fun x => lam (bl x)) Y) (gY lam Y') = F i Y Y')
    (hf : ∀ i, ∫⁻ Y, (∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (‖F i Y (ψ, avuC Y.2)‖ * kerD (cl Y.2) Y.1 ψ)) ∂(volY (5 * n)) ≠ ⊤)
    (G0 : Yy (5 * n) → ℂ) (hs : ∀ᵐ Y ∂(volY (5 * n)), ∀ ψ : Si n → ℂ, ∑ i, F i Y (ψ, avuC Y.2) = G0 Y) :
    (∀ i, Measurable (stF (F i)) ∧ Integrable (stF (F i)) (volY n) ∧ GInv (stF (F i))) ∧ ∫ Y, G0 Y ∂(volY (5 * n)) = ∑ i, ∫ Y', stF (F i) Y' ∂(volY n) := by
  have h1 := fun i => oneI n (F i) (hm i) (hb i) (hf i)
  have hm2 : ∀ i, Measurable fun p : Yy n × Yy (5 * n) => F i (eff p.1 p.2) p.1 * (kerD (cl (eff p.1 p.2).2) p.2.1 p.1.1 : ℂ) := fun i => ((hm i).comp ms_f2).mul (Complex.measurable_ofReal.comp ms_k2)
  have hr : ∀ i, StronglyMeasurable (stF (F i)) := fun i => (hm2 i).stronglyMeasurable.integral_prod_right'
  have hl : ∀ i, Integrable (stF (F i)) (volY n) := fun i => (h1 i).2.1.integral_prod_left
  refine ⟨fun i => ⟨(hr i).measurable, hl i, stF_inv (hc i)⟩, ?_⟩
  have h2 : ∑ i, ∫ Y', stF (F i) Y' ∂(volY n) = ∑ i, ∫ Y, (∫ ψ : Si n → ℂ, F i Y (ψ, avuC Y.2) * (kerD (cl Y.2) Y.1 ψ : ℂ)) ∂(volY (5 * n)) := sum_congr rfl fun i _ => (h1 i).2.2.symm
  rw [h2, ← integral_finset_sum _ fun i _ => (h1 i).1.integral_prod_left]
  have h3 : ∀ᵐ Y ∂(volY (5 * n)), ∀ i, Integrable (fun ψ : Si n → ℂ => F i Y (ψ, avuC Y.2) * (kerD (cl Y.2) Y.1 ψ : ℂ)) := ae_all_iff.2 fun i => (h1 i).1.prod_right_ae
  refine integral_congr_ae ((hs.and h3).mono fun Y hY => ?_)
  obtain ⟨a1, a2⟩ := hY
  show G0 Y = ∑ i, ∫ ψ : Si n → ℂ, F i Y (ψ, avuC Y.2) * (kerD (cl Y.2) Y.1 ψ : ℂ)
  rw [← integral_finset_sum _ fun i _ => a2 i]
  have h4 : ∀ ψ : Si n → ℂ, ∑ i, F i Y (ψ, avuC Y.2) * (kerD (cl Y.2) Y.1 ψ : ℂ) = G0 Y * (kerD (cl Y.2) Y.1 ψ : ℂ) := fun ψ => by rw [← sum_mul, a1 ψ]
  rw [integral_congr_ae (Filter.Eventually.of_forall h4), integral_const_mul, ker_one, mul_one]

/-- the finiteness of the double integral from a bound that does not depend on the new field. -/
theorem fin_of {F : Yy (5 * n) → Yy n → ℂ} (b : Yy (5 * n) → ℝ≥0∞) (hF : ∀ Y Y', ENNReal.ofReal ‖F Y Y'‖ ≤ b Y) (hb : ∫⁻ Y, b Y ∂(volY (5 * n)) ≠ ⊤) :
    ∫⁻ Y, (∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (‖F Y (ψ, avuC Y.2)‖ * kerD (cl Y.2) Y.1 ψ)) ∂(volY (5 * n)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top hb (lintegral_mono fun Y => ?_)
  calc ∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (‖F Y (ψ, avuC Y.2)‖ * kerD (cl Y.2) Y.1 ψ) ≤ ∫⁻ ψ : Si n → ℂ, b Y * ENNReal.ofReal (kerD (cl Y.2) Y.1 ψ) := by
        refine lintegral_mono fun ψ => ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _)]
        exact mul_le_mul_left (hF Y _) _
    _ = b Y * ∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (kerD (cl Y.2) Y.1 ψ) := by
        rw [lintegral_const_mul]
        exact (ms_ker Y).ennreal_ofReal
    _ = b Y := by rw [(kerMass n).1, mul_one]

end Core

end RpP

/-- **The step of the representation.** -/
theorem repStep : RepStep := by
  intro n _ G hG hI hi ι _ θ hθ hs
  have hst : ∀ i, stepOp G (θ i) = RpP.stF fun Y Y' => G Y * (θ i Y Y' : ℂ) := fun i => by
    funext Y'
    unfold stepOp RpP.stF
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show _ = G (eff Y' Y) * (θ i (eff Y' Y) Y' : ℂ) * _
    push_cast; ring
  have h1 := RpP.core (fun i Y Y' => G Y * (θ i Y Y' : ℂ)) (fun i => (hG.comp measurable_fst).mul (Complex.measurable_ofReal.comp (hθ i).meas)) (fun i Y' lam Y hl => by
      have a1 : G (gY lam Y) = G Y := hi lam Y
      have a2 : θ i (gY lam Y) Y' = θ i Y Y' := (hθ i).block Y' lam Y hl
      show G (gY lam Y) * (θ i (gY lam Y) Y' : ℂ) = _
      rw [a1, a2]) (fun i lam Y Y' => by
      show G (gY _ Y) * (θ i (gY _ Y) (gY lam Y') : ℂ) = _
      rw [hi, (hθ i).coarse]) (fun i => by
      obtain ⟨B, hB⟩ := (hθ i).bdd
      refine RpP.fin_of (F := fun Y Y' => G Y * (θ i Y Y' : ℂ)) (fun Y => ENNReal.ofReal B * ‖G Y‖ₑ) (fun Y Y' => ?_) ?_
      · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB Y Y')
        rw [← ofReal_norm (G Y), ← ENNReal.ofReal_mul hB0]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB Y Y') (norm_nonneg _)
      · rw [lintegral_const_mul _ hG.enorm]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.2.ne) G (Filter.Eventually.of_forall fun Y ψ => by
      show ∑ i, G Y * (θ i Y (ψ, avuC Y.2) : ℂ) = G Y
      rw [← mul_sum, ← Complex.ofReal_sum, hs Y ψ, Complex.ofReal_one, mul_one])
  simp only [hst]
  exact h1

/-- **The first step.** -/
theorem repFirst : RepFirst := by
  intro n _ G σ hG hfin hi ι _ θ hθ hs
  have h1 := RpP.core (fun i Y Y' => ∑' m, G Y m * (θ i Y m Y' : ℂ)) (fun i => Measurable.tsum fun m => ((hG m).comp measurable_fst).mul (Complex.measurable_ofReal.comp ((hθ i).meas m)))
    (fun i Y' lam Y hl => by
      show ∑' m, G (gY lam Y) m * (θ i (gY lam Y) m Y' : ℂ) = ∑' m, G Y m * (θ i Y m Y' : ℂ)
      rw [← (σ lam Y).tsum_eq]
      exact tsum_congr fun m => by rw [hi, (hθ i).block lam hl])
    (fun i lam Y Y' => by
      show ∑' m, G (gY _ Y) m * (θ i (gY _ Y) m (gY lam Y') : ℂ) = ∑' m, G Y m * (θ i Y m Y' : ℂ)
      rw [← (σ (fun x => lam (bl x)) Y).tsum_eq]
      exact tsum_congr fun m => by rw [hi, (hθ i).coarse lam])
    (fun i => by
      obtain ⟨B, hB⟩ := (hθ i).bdd
      refine RpP.fin_of (F := fun Y Y' => ∑' m, G Y m * (θ i Y m Y' : ℂ)) (fun Y => ENNReal.ofReal B * ∑' m, ENNReal.ofReal ‖G Y m‖) (fun Y Y' => ?_) ?_
      · rw [ofReal_norm, ← ENNReal.tsum_mul_left]
        refine (enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun m => ?_)
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB Y m Y')
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hB0]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB Y m Y') (norm_nonneg _)
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (fun Y => ∑' m, G Y m) (by
      have hm : Measurable fun Y => ∑' m, ENNReal.ofReal ‖G Y m‖ := Measurable.tsum fun m => (hG m).norm.ennreal_ofReal
      refine (ae_lt_top hm hfin).mono fun Y hY ψ => ?_
      have h2 : Summable fun m => ‖G Y m‖ := by
        have h3 := ENNReal.summable_toReal hY.ne
        simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h3
      have h4 : ∀ i ∈ (univ : Finset ι), Summable fun m => G Y m * (θ i Y m (ψ, avuC Y.2) : ℂ) := fun i _ => by
        obtain ⟨B, hB⟩ := (hθ i).bdd
        refine Summable.of_norm_bounded (h2.mul_left B) fun m => ?_
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB Y m _) (norm_nonneg _)
      rw [← Summable.tsum_finsetSum h4]
      refine tsum_congr fun m => ?_
      rw [← mul_sum, ← Complex.ofReal_sum, hs Y m ψ, Complex.ofReal_one, mul_one])
  exact h1

/-- **One step with a window.** -/
theorem repStepW : RepStepW := by
  intro n _ G om hG hI hi hom hB hoi ι _ θ hθ hs
  obtain ⟨B, hB⟩ := hB
  have hB1 : ∀ Y, |1 - om Y| ≤ 1 + B := fun Y => by
    have h4 := abs_sub 1 (om Y)
    rw [abs_one] at h4
    linarith [hB Y]
  -- the factors with one more index
  let θ' : Option ι → Yy (5 * n) → Yy n → ℝ := fun o => match o with
    | none => fun Y _ => 1 - om Y
    | some i => θ i
  have hfac : ∀ o, Fac (θ' o) := fun o => match o with
    | none => ⟨(measurable_const.sub hom).comp measurable_fst, ⟨1 + B, fun Y _ => hB1 Y⟩, fun _ lam Y _ => by
        show 1 - om (gY lam Y) = 1 - om Y
        rw [hoi], fun lam Y _ => by
        show 1 - om (gY _ Y) = 1 - om Y
        rw [hoi]⟩
    | some i => hθ i
  have h1 := (repStep n G hG hI hi (Option ι) θ' hfac fun Y ψ => by
    rw [Fintype.sum_option]
    show 1 - om Y + ∑ i, θ i Y (ψ, avuC Y.2) = 1
    rw [hs Y ψ]; ring).2
  rw [Fintype.sum_option] at h1
  have hm2 : Measurable fun Y => G Y * ((1 - om Y : ℝ) : ℂ) := hG.mul (Complex.measurable_ofReal.comp (measurable_const.sub hom))
  have hI2 : Integrable (fun Y => G Y * ((1 - om Y : ℝ) : ℂ)) (volY (5 * n)) := by
    refine (hI.norm.mul_const (1 + B)).mono' hm2.aestronglyMeasurable (Filter.Eventually.of_forall fun Y => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hB1 Y) (norm_nonneg _)
  have h2 := (repStep n (fun Y => G Y * ((1 - om Y : ℝ) : ℂ)) hm2 hI2 (fun lam Y => by
    show G (gY lam Y) * ((1 - om (gY lam Y) : ℝ) : ℂ) = _
    rw [hi, hoi]) Unit (fun _ _ _ => 1) (fun _ => ⟨measurable_const, ⟨1, fun _ _ => by rw [abs_one]⟩, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) fun Y ψ => by simp).2
  have h3 : stepOp G (θ' none) = stepOp (fun Y => G Y * ((1 - om Y : ℝ) : ℂ)) fun _ _ => 1 := by
    funext Y'
    unfold stepOp
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show G (eff Y' Y) * (((1 - om (eff Y' Y)) * _ : ℝ) : ℂ) = G (eff Y' Y) * ((1 - om (eff Y' Y) : ℝ) : ℂ) * ((1 * _ : ℝ) : ℂ)
    push_cast; ring
  rw [Fintype.sum_unique] at h2
  rw [h3, ← h2] at h1
  have h4 : ∀ Y, G Y * (om Y : ℂ) = G Y - G Y * ((1 - om Y : ℝ) : ℂ) := fun Y => by push_cast; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h4), integral_sub hI hI2, h1]
  exact add_sub_cancel_left _ _

namespace RpP

variable {M : ℕ} [NeZero M] (S : SchW M)

/-- the density and the last history read the structures of the steps below only. -/
theorem dens_congr : ∀ (j : ℕ) (r : S.R j) (G : Yy (side M j) → ℂ) (t t' : ∀ h, S.T h), (∀ h, h < j → t h = t' h) → S.dens j r G t = S.dens j r G t' ∧ S.last j r t = S.last j r t' := by
  intro j
  induction j with
  | zero => intro r G t t' _; exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro r G t t' h
    have h1 := h j (Nat.lt_succ_self j)
    have h2 := ih (S.nx j r (t j)) (stepOp (n := side M j) G (S.θ j r (t j))) t t' fun i hi => h i (by omega)
    constructor
    · show S.dens j (S.nx j r (t j)) (stepOp (n := side M j) G (S.θ j r (t j))) t = S.dens j (S.nx j r (t' j)) (stepOp (n := side M j) G (S.θ j r (t' j))) t'
      rw [← h1]; exact h2.1
    · show S.last j (S.nx j r (t j)) t = S.last j (S.nx j r (t' j)) t'
      rw [← h1]; exact h2.2

theorem fac_sub {n : ℕ} {θ : Yy (5 * n) → Yy n → ℝ} (h : Fac θ) : Fac fun Y Y' => 1 - θ Y Y' where
  meas := measurable_const.sub h.meas
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    refine ⟨1 + B, fun Y Y' => ?_⟩
    have h4 := abs_sub 1 (θ Y Y')
    rw [abs_one] at h4
    linarith [hB Y Y']
  block := fun Y' lam Y hl => congrArg (fun a : ℝ => 1 - a) (h.block Y' lam Y hl)
  coarse := fun lam Y Y' => congrArg (fun a : ℝ => 1 - a) (h.coarse lam Y Y')

/-- the density of one factor is measurable, integrable and invariant. -/
theorem step_ok {n : ℕ} [NeZero n] {G : Yy (5 * n) → ℂ} (hG : Measurable G) (hI : Integrable G (volY (5 * n))) (hi : GInv G) {θ : Yy (5 * n) → Yy n → ℝ} (hθ : Fac θ) :
    Measurable (stepOp G θ) ∧ Integrable (stepOp G θ) (volY n) ∧ GInv (stepOp G θ) := by
  have h := (repStep n G hG hI hi Bool (fun b => cond b θ fun Y Y' => 1 - θ Y Y') (fun b => by
    cases b
    · exact fac_sub hθ
    · exact hθ) fun Y ψ => by
      rw [Fintype.sum_bool]
      show θ Y _ + (1 - θ Y _) = 1
      ring).1 true
  exact h

theorem dens_ok : ∀ (j : ℕ) (r : S.R j) (G : Yy (side M j) → ℂ), Measurable G → Integrable G (volY (side M j)) → GInv G → ∀ t : (∀ h, S.T h),
    Measurable (S.dens j r G t) ∧ Integrable (S.dens j r G t) (volY (side M 0)) ∧ GInv (S.dens j r G t) := by
  intro j
  induction j with
  | zero => intro r G h1 h2 h3 t; exact ⟨h1, h2, h3⟩
  | succ j ih =>
    intro r G h1 h2 h3 t
    obtain ⟨a1, a2, a3⟩ := step_ok (n := side M j) h1 h2 h3 (S.fac j r (t j))
    exact ih (S.nx j r (t j)) (stepOp (n := side M j) G (S.θ j r (t j))) a1 a2 a3 t

theorem fac_mul {n : ℕ} {θ : Yy (5 * n) → Yy n → ℝ} (h : Fac θ) {ω : Yy n → ℝ} (h1 : Measurable ω) (h2 : ∃ B : ℝ, ∀ Y, |ω Y| ≤ B) (h3 : GInv ω) : Fac fun Y Y' => θ Y Y' * ω Y' where
  meas := h.meas.mul (h1.comp measurable_snd)
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    obtain ⟨B', hB'⟩ := h2
    refine ⟨B * B', fun Y Y' => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hB Y Y') (hB' Y') (abs_nonneg _) ((abs_nonneg _).trans (hB Y Y'))
  block := fun Y' lam Y hl => congrArg (fun a : ℝ => a * ω Y') (h.block Y' lam Y hl)
  coarse := fun lam Y Y' => by rw [h.coarse, h3]

theorem stepOp_mul {n : ℕ} [NeZero n] (G : Yy (5 * n) → ℂ) (θ : Yy (5 * n) → Yy n → ℝ) (ω : Yy n → ℝ) (Y' : Yy n) : stepOp G (fun Y Y' => θ Y Y' * ω Y') Y' = stepOp G θ Y' * (ω Y' : ℂ) := by
  unfold stepOp
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  show G (eff Y' Y) * ((θ (eff Y' Y) Y' * ω Y' * _ : ℝ) : ℂ) = G (eff Y' Y) * ((θ (eff Y' Y) Y' * _ : ℝ) : ℂ) * (ω Y' : ℂ)
  push_cast; ring

/-- the structures of the steps `h ≤ j` are a structure of the step `j` and those of the steps below. -/
theorem sum_snoc (j : ℕ) (f : (∀ h : Fin (j + 1), S.T h) → ℂ) : ∑ t, f t = ∑ i : S.T j, ∑ t : (∀ h : Fin j, S.T h), f (Fin.snocEquiv (fun h : Fin (j + 1) => S.T h) (i, t)) := by
  rw [← Fintype.sum_prod_type' (fun (i : S.T j) (t : ∀ h : Fin j, S.T h) => f (Fin.snocEquiv (fun h : Fin (j + 1) => S.T h) (i, t)))]
  exact ((Fin.snocEquiv fun h : Fin (j + 1) => S.T h).sum_comp f).symm

end RpP

/-- **All steps, with the windows.** -/
theorem repHistW : RepHistW := by
  intro M _ S t₀ j r G h1 h2 h3
  refine ⟨?_, RpP.dens_ok S j r G h1 h2 h3⟩
  induction j with
  | zero =>
    rw [Fintype.sum_unique]
    rfl
  | succ j ih =>
    have hs := repStepW (side M j) G (S.om (j + 1) r) h1 h2 h3 (S.om_meas (j + 1) r) (S.om_bdd (j + 1) r) (S.om_inv (j + 1) r) (S.T j) (fun i Y Y' => S.θ j r i Y Y' * S.om j (S.nx j r i) Y')
      (fun i => RpP.fac_mul (S.fac j r i) (S.om_meas j _) (S.om_bdd j _) (S.om_inv j _)) (S.sum j r)
    refine Eq.trans hs ?_
    rw [RpP.sum_snoc S j]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨a1, a2, a3⟩ := RpP.step_ok (n := side M j) h1 h2 h3 (S.fac j r i)
    have h4 := ih (S.nx j r i) (stepOp (n := side M j) G (S.θ j r i)) a1 a2 a3
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun Y' => RpP.stepOp_mul (n := side M j) G (S.θ j r i) (S.om j (S.nx j r i)) Y')) (h4.trans (sum_congr rfl fun t _ => ?_))
    let T : ∀ h, S.T h := fun h => if hh : h < j + 1 then (Fin.snocEquiv (fun h : Fin (j + 1) => S.T h) (i, t)) ⟨h, hh⟩ else t₀ h
    let T' : ∀ h, S.T h := fun h => if hh : h < j then t ⟨h, hh⟩ else t₀ h
    have b1 : T j = i := by
      show (if hh : j < j + 1 then (Fin.snocEquiv (fun h : Fin (j + 1) => S.T h) (i, t)) ⟨j, hh⟩ else t₀ j) = i
      rw [dif_pos (Nat.lt_succ_self j)]
      exact Fin.snoc_last (α := fun h : Fin (j + 1) => S.T h) i t
    have b2 : ∀ h, h < j → T' h = T h := by
      intro h hh
      show (if hh : h < j then t ⟨h, hh⟩ else t₀ h) = (if hh : h < j + 1 then (Fin.snocEquiv (fun h : Fin (j + 1) => S.T h) (i, t)) ⟨h, hh⟩ else t₀ h)
      rw [dif_pos hh, dif_pos (show h < j + 1 by omega)]
      exact (Fin.snoc_castSucc (α := fun h : Fin (j + 1) => S.T h) i t ⟨h, hh⟩).symm
    have b3 := RpP.dens_congr S j (S.nx j r i) (stepOp (n := side M j) G (S.θ j r i)) T' T b2
    show ∫ Y, S.dens j (S.nx j r i) (stepOp (n := side M j) G (S.θ j r i)) T' Y * (S.om 0 (S.last j (S.nx j r i) T') Y : ℂ) ∂(volY (side M 0)) =
      ∫ Y, S.dens j (S.nx j r (T j)) (stepOp (n := side M j) G (S.θ j r (T j))) T Y * (S.om 0 (S.last j (S.nx j r (T j)) T) Y : ℂ) ∂(volY (side M 0))
    rw [b1, b3.1, b3.2]

end

end PaperLean

#print axioms PaperLean.oneStepC
#print axioms PaperLean.repStep
#print axioms PaperLean.repFirst
#print axioms PaperLean.repStepW
#print axioms PaperLean.repHistW
