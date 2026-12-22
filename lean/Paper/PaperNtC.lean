import PaperNtA
import PaperNtB
import PaperRegSum
import PaperStartFProof
import PaperConvProof

/-!
# A function of the averaged links in the exact formula, part 3: `IntSumU`
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace NtU

/-! ## the measure of the model as an iterated integral -/

section Mdl

variable {n : ℕ} [NeZero n]

theorem ms_wJ (e lam ρ0 dm : ℝ) : Measurable fun q : Yy n × Cl n => wgt0 lam ρ0 dm q.1 (curvC e q.1.2 q.2.1) :=
  measurable_from_prod_countable_left fun m => StP.meas_wgt0 e lam ρ0 dm m.1

theorem lint_mdl (c : HiggsIF.Coeffs) (F : Yy n × Cl n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q ∂(mdl n c.γ c.lam c.ρ0 c.δm) = ∫⁻ Y, ∑' m : Cl n, ENNReal.ofReal (wgt0 c.lam c.ρ0 c.δm Y (curvC c.γ Y.2 m.1)) * F (Y, m) ∂(volY n) := by
  unfold mdl
  rw [lintegral_withDensity_eq_lintegral_mul _ (ms_wJ c.γ c.lam c.ρ0 c.δm).ennreal_ofReal hF, lintegral_prod _ ((ms_wJ c.γ c.lam c.ρ0 c.δm).ennreal_ofReal.mul hF).aemeasurable]
  refine lintegral_congr fun Y => ?_
  rw [lintegral_count]
  rfl

theorem fin_mdl (c : HiggsIF.Coeffs) (hκ : c.κ = 1) : IsFiniteMeasure (mdl n c.γ c.lam c.ρ0 c.δm) := by
  refine ⟨lt_top_iff_ne_top.2 ?_⟩
  have h := lint_mdl (n := n) c (fun _ => 1) measurable_const
  rw [lintegral_one] at h
  rw [h]
  simp only [mul_one]
  exact StP.lint_sE_ne_top (n := n) c hκ

/-- the integral of a bounded function over the model. -/
theorem int_mdl (c : HiggsIF.Coeffs) (hκ : c.κ = 1) (F : Yy n × Cl n → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ q, |F q| ≤ C) :
    ((∫ q, F q ∂(mdl n c.γ c.lam c.ρ0 c.δm) : ℝ) : ℂ) = ∫ Y, ∑' m : Cl n, (wgt0 c.lam c.ρ0 c.δm Y (curvC c.γ Y.2 m.1) : ℂ) * (F (Y, m) : ℂ) ∂(volY n) := by
  haveI := fin_mdl (n := n) c hκ
  have hw := ms_wJ (n := n) c.γ c.lam c.ρ0 c.δm
  have hI : Integrable F (mdl n c.γ c.lam c.ρ0 c.δm) := ⟨hF.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC q)⟩
  have hI2 : Integrable (fun q : Yy n × Cl n => (wgt0 c.lam c.ρ0 c.δm q.1 (curvC c.γ q.1.2 q.2.1) : ℂ) * (F q : ℂ)) ((volY n).prod Measure.count) := by
    have h1 : Integrable (fun q => (ENNReal.ofReal (wgt0 c.lam c.ρ0 c.δm q.1 (curvC c.γ q.1.2 q.2.1))).toReal • F q) ((volY n).prod Measure.count) :=
      (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal (Filter.Eventually.of_forall fun q => ENNReal.ofReal_lt_top)).1 hI
    refine h1.ofReal.congr (Filter.Eventually.of_forall fun q => ?_)
    show ((((ENNReal.ofReal (wgt0 c.lam c.ρ0 c.δm q.1 (curvC c.γ q.1.2 q.2.1))).toReal • F q : ℝ)) : ℂ) = _
    rw [ENNReal.toReal_ofReal (StP.wgt0_nonneg _ _ _ _ _), smul_eq_mul, Complex.ofReal_mul]
  have h2 : ((∫ q, F q ∂(mdl n c.γ c.lam c.ρ0 c.δm) : ℝ) : ℂ) = ∫ q, (wgt0 c.lam c.ρ0 c.δm q.1 (curvC c.γ q.1.2 q.2.1) : ℂ) * (F q : ℂ) ∂((volY n).prod Measure.count) := by
    unfold mdl
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (Filter.Eventually.of_forall fun q => ENNReal.ofReal_lt_top), ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    show ((((ENNReal.ofReal (wgt0 c.lam c.ρ0 c.δm q.1 (curvC c.γ q.1.2 q.2.1))).toReal • F q : ℝ)) : ℂ) = _
    rw [ENNReal.toReal_ofReal (StP.wgt0_nonneg _ _ _ _ _), smul_eq_mul, Complex.ofReal_mul]
  rw [h2, integral_prod _ hI2]
  refine integral_congr_ae (hI2.prod_right_ae.mono fun Y hY => ?_)
  show ∫ m, (wgt0 c.lam c.ρ0 c.δm Y (curvC c.γ Y.2 m.1) : ℂ) * (F (Y, m) : ℂ) ∂Measure.count = _
  rw [integral_countable hY]
  refine tsum_congr fun m => ?_
  rw [show (Measure.count : Measure (Cl n)).real {m} = 1 by simp [Measure.real], one_smul]

end Mdl

end NtU

open NewLeanP5 ShipGas in
/-- **B1.** -/
theorem intSumU [LamR] : IntSumU := by
  refine TPre.use (((RLem.and (NtU.sumU schLawAll repFirst repHistW) oneStrAll).and heldRd).and regThm) (TPre.and startF convT) fun A _ => ⟨100, by norm_num, fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1 / 4, by norm_num, fun δ₀ hd _ => ⟨1, le_rfl, fun Ct hCt a b _ _ => ⟨-2 * Real.log δ₀, fun M κ _ g P hG hx hl H H' => ?_⟩⟩⟩⟩⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := H
  obtain ⟨h5, h6⟩ := H'
  intro n hN sR hB X hX κ' L E hE U hU hUb hUi
  obtain ⟨CU, hCU⟩ := hUb
  have hN0 : 0 < g.N := by omega
  have hQ := IsP.nums_ok hG (by norm_num) le_rfl hK hd hx hl hN0
  have he := ScP.eh_pos hG
  obtain ⟨h7, h8⟩ := h3 n hN X hX.meas
  have hUc : Measurable fun v : Bo (side M 0) → Circle => (U v : ℂ) := Complex.measurable_ofReal.comp hU
  have e0 := NtU.int_mdl (n := side M (n + 1)) (SuP.cfP P hG.e_pos hG.x_pos) rfl (fun q => U (avN (n + 1) q.1.2)) (hU.comp ((NtU.ms_avN (M := M) (n + 1)).comp (measurable_snd.comp measurable_fst))) CU fun q => hCU _
  refine e0.trans ?_
  refine (h1 n hN P.Pw (fun v => (U v : ℂ)) hUc ⟨CU, fun v => by rw [Complex.norm_real]; exact hCU v⟩ (fun lam v => by rw [hUi]) ∅).trans ?_
  refine (famSum g (P.omS n) sR hB ∅ _).trans (sum_congr rfl fun σ hσ => ?_)
  obtain ⟨hs, hm⟩ := (mem_filter.1 hσ).2
  have hS : IsFam g (famS P n σ) := IsP.isF hs
  have hmk : (Str.joinF (famS P n σ)).mks = ∅ := (famUn g (P.omS n) sR hB σ hs).2.1.trans hm
  have hPL : P.Pw ≤ P.PL Ct := by
    unfold RPar.PL
    have := hQ.Pw_one
    nlinarith
  have hu : Measurable fun y : A0Var M → ℝ => (U (conf (P.p.eh 0) P.rho y : Yy (side M 0)).2 : ℂ) := by
    refine hUc.comp (measurable_pi_iff.2 fun b => ?_)
    exact Circle.exp.continuous.measurable.comp (measurable_const.mul (measurable_pi_apply _))
  have key := IsP.fam_intU (P := P) (K := K) (X := X) hs hE (h6 n hN sR hB X hX κ' L E hE) hN hQ he (fun c hc => (h8 c hc).1 hX.reads)
    (fun c hc i hi q₁ hq₁ => by
      have h9 : IsFam g ({c.1} : Fam g) := SbP.isFam_sub hS (singleton_subset_iff.2 (mem_image_of_mem _ hc))
      exact (geoDist M κ g P.rh hG.pav hG.rh_mono (IsP.rh_25 hG (by norm_num) (by norm_num) hK hN0) _ h9 i hi).2.2.2.2.2.2.2.1 q₁ hq₁)
    (fun z hr hz w hR => IsP.idC_of (X := X) hQ hN0 hS (fun y w => h7 _ hS y w) (fun w z hz hk hk' => by
      have h9 : famS P n σ ∪ ∅ = famS P n σ := union_empty _
      have h10 := (h5 (famS P n σ) ∅ (by rw [h9]; exact hS) (disjoint_empty_right _) w z (fun u hu => (hz u (by rw [h9] at hu; exact hu)).trans hPL) (by rw [h9]; exact hk) (by rw [h9]; exact hk')).1.1
      rw [h9] at h10
      exact (h4 hN0 0 (Nat.zero_le _)).C0 _ hS w _ h10) z hr hz w hR)
    ((h2 n hN P.Pw hQ.Pw_one hQ.Pw_le hQ.sm hQ.sq X (fun i => ⟨hX.meas i, hX.bdd i, hX.reads i⟩) _ hS).mono fun x hx hl => (hx hl).2)
    (fun y => (U (conf (P.p.eh 0) P.rho y : Yy (side M 0)).2 : ℂ)) hu CU fun y => by rw [Complex.norm_real]; exact hCU _
  have hX1 : ∀ F, (fun F => ∏ i ∈ (Str.joinF (famS P n σ)).mks, X i F) F = 1 := fun F => by
    show ∏ i ∈ (Str.joinF (famS P n σ)).mks, X i F = 1
    rw [hmk, prod_empty]
  exact (NtU.ISg_GU P.Pw n (fun v => (U v : ℂ)) (Str.joinF (famS P n σ)) _ hX1).trans key

end

end PaperLean

#print axioms PaperLean.intSumU
