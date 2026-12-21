import PaperIntC
import PaperTheoremB
import PaperHelProof

/-!
# The sum over the families of components: `IntSum`, part D: integrability and the regrouping of labels
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace IsP

open NewLeanP5 ShipGas

section Conv

variable {R : ℕ} [NeZero R] {K : Comps R}

/-- the labels are in the window where the density is not 0. -/
theorem dens_win (E : Expo K) {σ : Finset K.C} (x : A0Var R → ℝ) (hx : ∀ u ∈ K.HH σ, x u = 0) (hP : 0 ≤ E.P) (w : ∀ c, K.Om c) (h : E.dens σ x w ≠ 0) (u : A0Var R) : |x u| ≤ E.P := by
  unfold Expo.dens at h
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 : ∏ u ∈ univ \ lab (K.WW σ), E.chi x u ≠ 0 := by
    intro h3
    exact (right_ne_zero_of_mul (left_ne_zero_of_mul h)) (by rw [h3, Complex.ofReal_zero])
  by_cases hu : u ∈ K.HH σ
  · rw [hx u hu, abs_zero]; exact hP
  by_cases hw : u ∈ lab (K.WW σ)
  · have hw' : own u ∈ K.WW σ := by simpa [lab] using hw
    obtain ⟨c, hc, h3⟩ := mem_biUnion.1 hw'
    refine E.Phi_win c x (w c) (prod_ne_zero_iff.1 h1 c hc) u (mem_sdiff.2 ⟨by simpa [lab] using h3, fun h4 => hu (mem_biUnion.2 ⟨c, hc, h4⟩)⟩)
  · exact chi_win E x h2 u (mem_sdiff.2 ⟨mem_univ _, hw⟩)

theorem dens_meas (E : Expo K) (σ : Finset K.C) : Measurable fun p : (A0Var R → ℝ) × (∀ c : σ, K.Om c) => E.dens σ p.1 (K.extw σ p.2) := by
  simp only [dens_eq]
  refine (measurable_const).mul (Measurable.mul ?_ (Measurable.mul ?_ ?_))
  · refine Complex.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    have h1 : Measurable fun x : A0Var R → ℝ => x ⬝ᵥ (E.Hs *ᵥ x) := by
      unfold dotProduct mulVec dotProduct
      fun_prop
    exact (h1.comp measurable_fst).const_mul _
  · exact Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun u _ => (chi_meas E u).comp measurable_fst)
  · simp only [← sum_core]
    exact Finset.measurable_sum _ fun ρ _ => Finset.measurable_sum _ fun τ _ => core_meas E σ ρ τ

/-- **the density of a structure is integrable** over the retained labels and the removed variables together. -/
theorem dens_int (E : Expo K) (hE : E.Conv) (hP : 0 ≤ E.P) {σ : Finset K.C} (hσ : K.Sep σ) :
    Integrable (fun p : (↥(univ \ K.HH σ) → ℝ) × (∀ c : σ, K.Om c) => E.dens σ (PRF1P.ext (univ \ K.HH σ) p.1) (K.extw σ p.2)) ((volume : Measure (↥(univ \ K.HH σ) → ℝ)).prod volume) := by
  have hb : ∀ (ρ : Finset (ResP R)) (τ : Finset (TieP R)), ∃ M : (∀ c : σ, K.Om c) → ℝ, Integrable M ∧ (∀ w, 0 ≤ M w) ∧ (ρ ⊆ RA σ → τ ⊆ TA σ → ∀ x, ∏ u ∈ univ \ lab (K.WW σ), E.chi x u ≠ 0 → ∀ w, ‖E.coreS σ ρ τ x (K.extw σ w)‖ ≤ M w) := by
    intro ρ τ
    by_cases hρ : ρ ⊆ RA σ
    · by_cases hτ : τ ⊆ TA σ
      · obtain ⟨M, h1, h2, h3⟩ := core_bound E hE σ ρ τ hσ fun p hp => (mem_filter.1 (hτ hp)).2
        refine ⟨M, h1, h2, fun _ _ x hx w => h3 x (fun A hA u hu => ?_) (fun p hp u hu => ?_) w⟩
        · refine chi_win E x hx u (mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩)
          have h4 : own u ∈ A.1 := by simpa [lab] using hu
          have h5 : own u ∈ K.WW σ := by simpa [lab] using h
          exact Finset.disjoint_left.1 (mem_filter.1 (hρ hA)).2 h4 h5
        · refine chi_win E x hx u (mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩)
          have h4 : own u ∈ p.1.2 := by simpa [lab] using hu
          have h5 : own u ∈ K.WW σ := by simpa [lab] using h
          exact Finset.disjoint_left.1 (mem_filter.1 (hτ hp)).2.2.2.2.2 h4 h5
      · exact ⟨0, integrable_zero _ _ _, fun _ => le_rfl, fun _ h => absurd h hτ⟩
    · exact ⟨0, integrable_zero _ _ _, fun _ => le_rfl, fun h => absurd h hρ⟩
  choose Mb hM1 hM2 hM3 using hb
  let MM : (∀ c : σ, K.Om c) → ℝ := fun w => ∑ ρ ∈ (RA σ).powerset, ∑ τ ∈ (TA σ).powerset, Mb ρ τ w
  have hMM : Integrable MM := integrable_finset_sum _ fun ρ _ => integrable_finset_sum _ fun τ _ => hM1 ρ τ
  let Cq : ℝ := ∑ u, ∑ v, |E.Hs u v| * E.P ^ 2
  let box : Set (↥(univ \ K.HH σ) → ℝ) := Set.univ.pi fun _ => Set.Icc (-E.P) E.P
  let f : (↥(univ \ K.HH σ) → ℝ) → ℝ := box.indicator fun _ => Real.exp (-E.q0) * Real.exp (1 / 2 * Cq)
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hf : Integrable f := by
    refine (integrable_indicator_iff hbox).2 (integrableOn_const ?_)
    show volume box ≠ ⊤
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  refine (hf.mul_prod hMM).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact ((dens_meas E σ).comp (((ext_meas _).comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  · have hMM0 : 0 ≤ MM p.2 := sum_nonneg fun ρ _ => sum_nonneg fun τ _ => hM2 ρ τ _
    have hf0 : ∀ r, 0 ≤ f r := fun r => Set.indicator_nonneg (fun _ _ => by positivity) r
    by_cases h0 : E.dens σ (PRF1P.ext (univ \ K.HH σ) p.1) (K.extw σ p.2) = 0
    · rw [h0, norm_zero]; exact mul_nonneg (hf0 _) hMM0
    have hx0 : ∀ u ∈ K.HH σ, PRF1P.ext (univ \ K.HH σ) p.1 u = 0 := fun u hu => dif_neg fun h => (mem_sdiff.1 h).2 hu
    have hw := dens_win E _ hx0 hP _ h0
    have hin : p.1 ∈ box := fun u _ => by
      have h1 := hw u.1
      have h2 : PRF1P.ext (univ \ K.HH σ) p.1 u.1 = p.1 u := dif_pos u.2
      rw [h2] at h1
      exact abs_le.1 h1
    have hfv : f p.1 = Real.exp (-E.q0) * Real.exp (1 / 2 * Cq) := Set.indicator_of_mem hin _
    have hchi : ∏ u ∈ univ \ lab (K.WW σ), E.chi (PRF1P.ext (univ \ K.HH σ) p.1) u ≠ 0 := by
      intro h1
      refine h0 ?_
      rw [dens_eq, h1, Complex.ofReal_zero, zero_mul, mul_zero, mul_zero]
    have hq : -(1 / 2) * (PRF1P.ext (univ \ K.HH σ) p.1 ⬝ᵥ (E.Hs *ᵥ PRF1P.ext (univ \ K.HH σ) p.1)) ≤ 1 / 2 * Cq := by
      have h1 : |PRF1P.ext (univ \ K.HH σ) p.1 ⬝ᵥ (E.Hs *ᵥ PRF1P.ext (univ \ K.HH σ) p.1)| ≤ Cq := by
        unfold dotProduct mulVec dotProduct
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_mul]
        calc _ ≤ E.P * (|E.Hs u v| * E.P) := mul_le_mul (hw u) (mul_le_mul_of_nonneg_left (hw v) (abs_nonneg _)) (by positivity) hP
          _ = _ := by ring
      have h2 := neg_le_of_abs_le h1
      linarith
    rw [dens_eq, hfv, norm_mul, norm_mul, norm_mul]
    have n1 : ‖((Real.exp (-E.q0) : ℝ) : ℂ)‖ = Real.exp (-E.q0) := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have n2 : ‖((Real.exp (-(1 / 2) * (PRF1P.ext (univ \ K.HH σ) p.1 ⬝ᵥ (E.Hs *ᵥ PRF1P.ext (univ \ K.HH σ) p.1))) : ℝ) : ℂ)‖ ≤ Real.exp (1 / 2 * Cq) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 hq
    have n3 : ‖((∏ u ∈ univ \ lab (K.WW σ), E.chi (PRF1P.ext (univ \ K.HH σ) p.1) u : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun u _ => chi_abs E _ u
    have n4 : ‖E.coreAll σ (PRF1P.ext (univ \ K.HH σ) p.1) (K.extw σ p.2)‖ ≤ MM p.2 := by
      rw [← sum_core]
      refine (norm_sum_le _ _).trans (sum_le_sum fun ρ hρ => (norm_sum_le _ _).trans (sum_le_sum fun τ hτ => ?_))
      exact hM3 ρ τ (mem_powerset.1 hρ) (mem_powerset.1 hτ) _ hchi _
    rw [n1, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul n2 ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le) (Real.exp_pos _).le
    calc _ ≤ 1 * MM p.2 := mul_le_mul n3 n4 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

end Conv

end IsP

end

end PaperLean
