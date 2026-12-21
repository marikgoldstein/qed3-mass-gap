import PaperNTs
import PaperIntF

/-!
# The tilt at the unit scale: `UnitTilt` from the bulk bounds and the bound of one free label
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace TiP

variable {R : ℕ} [NeZero R] {K : Comps R}

theorem norm_chi (E : Expo K) (σ : Finset K.C) (x : A0Var R → ℝ) : ‖((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ)‖ = ∏ u ∈ univ \ lab (K.WW σ), E.chi x u := by
  rw [Complex.norm_real, Real.norm_of_nonneg]
  refine prod_nonneg fun u _ => ?_
  unfold Expo.chi; split_ifs <;> norm_num

/-- the density of the tilted absolute values is the absolute value of the density times the factor of the cubes. -/
theorem abst_dens (E : Expo K) (lam : ℝ) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) :
    (E.abst lam).dens σ x w = ((Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ)) * ‖E.dens σ x w‖ : ℝ) : ℂ) := by
  have h1 : (E.abst lam).act σ x w = E.act σ x w := rfl
  have h2 : ∀ u, (E.abst lam).chi x u = E.chi x u := fun u => rfl
  have h3 : ∀ c, (E.abst lam).Phi c x (w c) = ((‖E.Phi c x (w c)‖ * Real.exp (lam * ((K.W c).card : ℝ)) : ℝ) : ℂ) := fun c => rfl
  have h4 : ‖E.dens σ x w‖ = (∏ c ∈ σ, ‖E.Phi c x (w c)‖) * (∏ u ∈ univ \ lab (K.WW σ), E.chi x u) * Real.exp (-E.act σ x w) := by
    unfold Expo.dens
    rw [norm_mul, norm_mul, norm_prod, norm_chi, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h5 : Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ)) = ∏ c ∈ σ, Real.exp (lam * ((K.W c).card : ℝ)) := by
    rw [mul_sum, Real.exp_sum]
  have h6 : (E.abst lam).dens σ x w = (∏ c ∈ σ, (E.abst lam).Phi c x (w c)) * ((∏ u ∈ univ \ lab (K.WW σ), (E.abst lam).chi x u : ℝ) : ℂ) * (Real.exp (-(E.abst lam).act σ x w) : ℂ) := rfl
  rw [h6, h1, h4, h5]
  simp only [h2, h3]
  rw [← Complex.ofReal_prod, prod_mul_distrib]
  push_cast
  ring

theorem abst_dnn (E : Expo K) (lam : ℝ) (σ : Finset K.C) (p : Pnt K σ) :
    (E.abst lam).dnn σ p = ((Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ)) * ‖E.dnn σ p‖ : ℝ) : ℂ) := abst_dens E lam σ _ _

theorem dnn_int (E : Expo K) (hE : E.Conv) (hP : 0 ≤ E.P) {σ : Finset K.C} (hσ : K.Sep σ) : Integrable (E.dnn σ) := IsP.dens_int E hE hP hσ

theorem intStr_eq (E : Expo K) (hE : E.Conv) (hP : 0 ≤ E.P) {σ : Finset K.C} (hσ : K.Sep σ) : E.intStr σ = ∫ p, E.dnn σ p := (integral_prod _ (dnn_int E hE hP hσ)).symm

theorem enn_ite (β : ℝ) (hβ : 0 ≤ β) (q : Prop) : ‖((1 + if q then β else 0 : ℝ) : ℂ)‖ₑ = 1 + if q then ENNReal.ofReal β else 0 := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_real]
  split_ifs
  · rw [Real.norm_of_nonneg (by linarith), ENNReal.ofReal_add zero_le_one hβ, ENNReal.ofReal_one]
  · rw [add_zero, norm_one, ENNReal.ofReal_one, add_zero]

/-- one family. -/
theorem one_fam (E : Expo K) (lam q β : ℝ) {σ : Finset K.C} (T : Finset (A0Var R)) (hT : Set.InjOn own (T : Set (A0Var R))) (B : A0Var R → Set (Pnt K σ))
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hβl : β ≤ Real.exp lam - 1) (hq : 1 ≤ q)
    (hfree : ∫⁻ p, ‖E.dnn σ p‖ₑ * ∏ u ∈ T.filter (fun u => own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0) ≤ ENNReal.ofReal q ^ (T.filter fun u => own u ∉ K.WW σ).card * ∫⁻ p, ‖E.dnn σ p‖ₑ) :
    ∫⁻ p, ‖E.dnn σ p * ((∏ u ∈ T, (1 + if p ∈ B u then β else 0) : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal q ^ T.card * ∫⁻ p, ‖(E.abst lam).dnn σ p‖ₑ := by
  have hb1 : 1 + ENNReal.ofReal β ≤ ENNReal.ofReal (Real.exp lam) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hβ]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have he1 : 1 ≤ ENNReal.ofReal (Real.exp lam) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hlam)
  have hq1 : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  -- the labels over the regions
  have hcard : (T.filter fun u => ¬ own u ∉ K.WW σ).card ≤ ∑ c ∈ σ, (K.W c).card := by
    refine le_trans ?_ (card_biUnion_le (s := σ) (t := K.W))
    refine card_le_card_of_injOn own (fun u hu => ?_) fun u hu u' hu' h => hT (mem_filter.1 hu).1 (mem_filter.1 hu').1 h
    exact not_not.1 (mem_filter.1 hu).2
  have h1 : ∀ p : Pnt K σ, ‖E.dnn σ p * ((∏ u ∈ T, (1 + if p ∈ B u then β else 0) : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal (Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ))) * (‖E.dnn σ p‖ₑ * ∏ u ∈ T.filter (fun u => own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0)) := by
    intro p
    have h2 : ‖((∏ u ∈ T, (1 + if p ∈ B u then β else 0) : ℝ) : ℂ)‖ₑ = ∏ u ∈ T, (1 + if p ∈ B u then ENNReal.ofReal β else 0) := by
      rw [Complex.ofReal_prod, ← ofReal_norm_eq_enorm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun u _ => norm_nonneg _]
      exact prod_congr rfl fun u _ => by rw [ofReal_norm_eq_enorm]; exact enn_ite β hβ _
    have h3 : ∏ u ∈ T, (1 + if p ∈ B u then ENNReal.ofReal β else 0) = (∏ u ∈ T.filter (fun u => own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0)) *
        ∏ u ∈ T.filter (fun u => ¬ own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0) := (prod_filter_mul_prod_filter_not T _ _).symm
    have h4 : ∏ u ∈ T.filter (fun u => ¬ own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0) ≤ ENNReal.ofReal (Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ))) := by
      calc _ ≤ ∏ u ∈ T.filter (fun u => ¬ own u ∉ K.WW σ), ENNReal.ofReal (Real.exp lam) := prod_le_prod' fun u _ => by
              split_ifs
              · exact hb1
              · rw [add_zero]; exact he1
        _ = ENNReal.ofReal (Real.exp lam) ^ (T.filter fun u => ¬ own u ∉ K.WW σ).card := prod_const _
        _ ≤ ENNReal.ofReal (Real.exp lam) ^ (∑ c ∈ σ, (K.W c).card) := pow_le_pow_right₀ he1 hcard
        _ = _ := by
              rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
              congr 2; push_cast; ring
    rw [enorm_mul, h2, h3]
    calc _ = ‖E.dnn σ p‖ₑ * (∏ u ∈ T.filter (fun u => own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0)) * ∏ u ∈ T.filter (fun u => ¬ own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0) := by ring
      _ ≤ ‖E.dnn σ p‖ₑ * (∏ u ∈ T.filter (fun u => own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0)) * ENNReal.ofReal (Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ))) := by gcongr
      _ = _ := by ring
  have h5 : ∀ p : Pnt K σ, ‖(E.abst lam).dnn σ p‖ₑ = ENNReal.ofReal (Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ))) * ‖E.dnn σ p‖ₑ := fun p => by
    rw [abst_dnn, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm_eq_enorm]
  calc _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ))) * (‖E.dnn σ p‖ₑ * ∏ u ∈ T.filter (fun u => own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0)) := lintegral_mono h1
    _ = ENNReal.ofReal (Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ))) * ∫⁻ p, ‖E.dnn σ p‖ₑ * ∏ u ∈ T.filter (fun u => own u ∉ K.WW σ), (1 + if p ∈ B u then ENNReal.ofReal β else 0) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (lam * ∑ c ∈ σ, ((K.W c).card : ℝ))) * (ENNReal.ofReal q ^ T.card * ∫⁻ p, ‖E.dnn σ p‖ₑ) := by
        gcongr
        refine hfree.trans ?_
        gcongr
        exact filter_subset _ _
    _ = ENNReal.ofReal q ^ T.card * ∫⁻ p, ‖(E.abst lam).dnn σ p‖ₑ := by
        simp only [h5]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring

end TiP

/-- **A5** from A2, A3 and A4. -/
theorem unitTilt (h1 : UnitBulk) (h2 : AbstOK) (h3 : BoundsMono) (h4 : FreeLabel) : UnitTilt := by
  intro μ Λ Kd ν κ' Cq κ₀ η hc
  have hκ := hc.κ₀_pos
  have hc2 : Cls μ Λ ν κ' Cq (κ₀ / 2) η := { hc with κ₀_pos := by linarith, κ₀_le := by have := hc.κ₀_le; linarith }
  obtain ⟨τ₁, t1, H1⟩ := h1 (Kd := Kd) hc
  obtain ⟨τ₂, t2, H2⟩ := h1 (Kd := Kd) hc2
  obtain ⟨τ₃, t3, H3⟩ := h4 hc.κ'_pos hc.Cq_one
  refine ⟨min τ₁ (min τ₂ τ₃), lt_min t1 (lt_min t2 t3), fun R _ K E cm hC hB Λ₁ hΛ T hT B hBm s hs hpr hsl β hβ hβl => ?_⟩
  have ht : 0 < min τ₁ (min τ₂ τ₃) := lt_min t1 (lt_min t2 t3)
  have hP : 0 < E.P := lt_of_lt_of_le (by positivity) hB.P_large
  have b1 := h3 R K E μ Λ Kd ν κ' Cq κ₀ η _ τ₁ cm ht (min_le_left _ _) hB
  have b3 := h3 R K E μ Λ Kd ν κ' Cq κ₀ η _ τ₃ cm ht ((min_le_right _ _).trans (min_le_right _ _)) hB
  obtain ⟨a1, a2⟩ := h2 R K E (κ₀ / 2) (by linarith) hC
  have b2 := h3 R K (E.abst (κ₀ / 2)) μ Λ Kd ν κ' Cq (κ₀ / 2) η _ τ₂ cm ht ((min_le_right _ _).trans (min_le_left _ _)) (a2 μ Λ Kd ν κ' Cq κ₀ η _ cm hc.η_pos le_rfl hB)
  obtain ⟨z0, z1, -⟩ := H1 R K E cm hC b1
  obtain ⟨-, -, z2⟩ := H2 R K (E.abst (κ₀ / 2)) cm a1 b2
  have hZ : (E.abst (κ₀ / 2)).Z0 = E.Z0 := rfl
  rw [hZ] at z2
  have hΛ0 : 0 ≤ Λ₁ := (sum_nonneg fun _ _ => abs_nonneg _).trans (hΛ (Sum.inl 0))
  set q : ℝ := 1 + 16 * β * s * (1 + E.P * Λ₁) with hq
  have hq1 : 1 ≤ q := by rw [hq]; have : 0 ≤ 16 * β * s * (1 + E.P * Λ₁) := by positivity
                         linarith
  have hsep : ∀ σ ∈ K.fam ∅, K.Sep σ := fun σ hσ => (mem_filter.1 hσ).2.1
  -- the sum of the absolute values
  have hZa : ∑ σ ∈ K.fam ∅, ∫⁻ p, ‖(E.abst (κ₀ / 2)).dnn σ p‖ₑ = ENNReal.ofReal ‖∑ σ ∈ K.fam ∅, (E.abst (κ₀ / 2)).intStr σ‖ := by
    have e1 : ∀ σ ∈ K.fam ∅, (E.abst (κ₀ / 2)).intStr σ = ((∫ p, ‖(E.abst (κ₀ / 2)).dnn σ p‖ : ℝ) : ℂ) := fun σ hσ => by
      rw [TiP.intStr_eq _ a1 hP.le (hsep σ hσ), ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show (E.abst (κ₀ / 2)).dnn σ p = ((‖(E.abst (κ₀ / 2)).dnn σ p‖ : ℝ) : ℂ)
      rw [TiP.abst_dnn, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [sum_congr rfl e1, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun σ _ => integral_nonneg fun p => norm_nonneg _), ENNReal.ofReal_sum_of_nonneg fun σ _ => integral_nonneg fun p => norm_nonneg _]
    refine sum_congr rfl fun σ hσ => ?_
    exact (ofReal_integral_norm_eq_lintegral_enorm (TiP.dnn_int _ a1 hP.le (hsep σ hσ))).symm
  -- the bound of the sum in `ℝ≥0∞`
  have key : ‖∑ σ ∈ K.fam ∅, ∫ p, E.dnn σ p * ((∏ u ∈ T, (1 + if p ∈ B σ u then β else 0) : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal (q ^ T.card * ‖∑ σ ∈ K.fam ∅, (E.abst (κ₀ / 2)).intStr σ‖) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith), ← hZa, mul_sum]
    refine (enorm_sum_le _ _).trans (sum_le_sum fun σ hσ => (enorm_integral_le_lintegral_enorm _).trans ?_)
    refine TiP.one_fam E (κ₀ / 2) q β T hT (B σ) (by linarith) hβ hβl hq1 ?_
    exact H3 R K E μ Λ Kd ν κ₀ η cm b3 Λ₁ hΛ σ (hsep σ hσ) (T.filter fun u => own u ∉ K.WW σ) (fun u hu => (mem_filter.1 hu).2) (B σ) (hBm σ) s hs
      (fun u hu u' hu' hne h p t => hpr σ (hsep σ hσ) u (mem_filter.1 hu).1 u' (mem_filter.1 hu').1 hne (mem_filter.1 hu).2 (mem_filter.1 hu').2 h p t)
      (fun u hu h p => hsl σ (hsep σ hσ) u (mem_filter.1 hu).1 (mem_filter.1 hu).2 h p) β hβ
  have key2 : ‖∑ σ ∈ K.fam ∅, ∫ p, E.dnn σ p * ((∏ u ∈ T, (1 + if p ∈ B σ u then β else 0) : ℝ) : ℂ)‖ ≤ q ^ T.card * ‖∑ σ ∈ K.fam ∅, (E.abst (κ₀ / 2)).intStr σ‖ := by
    rw [← ofReal_norm_eq_enorm] at key
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key
  refine key2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hR3 : 0 ≤ (R : ℝ) ^ 3 := by positivity
  calc _ ≤ Real.exp (κ₀ / 2 / 1000000 * (R : ℝ) ^ 3) * E.Z0 := z2
    _ ≤ Real.exp (κ₀ / 500000 * (R : ℝ) ^ 3) * (Real.exp (-(κ₀ / 1000000 * (R : ℝ) ^ 3)) * E.Z0) := by
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) z0.le
        have := mul_nonneg hκ.le hR3
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left z1 (Real.exp_pos _).le

end

end PaperLean

#print axioms PaperLean.unitTilt
