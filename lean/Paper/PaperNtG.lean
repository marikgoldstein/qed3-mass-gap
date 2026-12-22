import PaperNtF
import PaperNtC
import PaperNtT

/-!
# The fluctuation of the smeared curvature, part 2: Jensen, the average of the fine curvature, the second moment

`tilt_mdl` : the tilt for the model. `mean_low` : some plaquette has a small angle with probability at most 1/8. `fluc_one` : the second moment of the averaged curvature of the unit plaquette at 0 is at least `3 s²/16`, `s` independent of the number of steps and of the torus.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace FlP

section Mod

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (n : ℕ)

/-- the measure of the model for the parameters `P`. -/
abbrev mdP [LamR] : Measure (Yy (side M (n + 1)) × Cl (side M (n + 1))) := mdl (side M (n + 1)) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2)

/-- B1 for one set of parameters. -/
def IntUAt [LamR] {sR : ℕ} {hB : GeomB g sR} (E : Expo (P.cmp n sR hB)) : Prop :=
  ∀ U : (Bo (side M 0) → Circle) → ℝ, Measurable U → (∃ C, ∀ v, |U v| ≤ C) → (∀ (lam : Si (side M 0) → Circle) v, U (guC lam v) = U v) →
    ((∫ q, U (avN (n + 1) q.1.2) ∂(mdP P n) : ℝ) : ℂ) =
      ∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, E.dnn σ p * (U (cfgF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)).2 : ℂ)

variable {P n}

theorem fin_mdP [LamR] (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) : IsFiniteMeasure (mdP P n) := NtU.fin_mdl (n := side M (n + 1)) (SuP.cfP P he hx) rfl

/-- **the tilt for the model.** -/
theorem tilt_mdl [LamR] {sR : ℕ} {hB : GeomB g sR} {E : Expo (P.cmp n sR hB)} (hHs : E.Hs = P.HsF) (hPE : E.P = P.Pw) (hconv : E.Conv) {κ₀ Ct : ℝ} (hT : TiltAt E κ₀) (hI : IntUAt P n E) (hrow : ∀ u, ∑ v, |P.HsF u v| ≤ Ct)
    (he : 0 < P.p.eh 0) (hPw0 : 0 ≤ P.Pw) (hPw : P.p.eh 0 * (2 * P.Pw) ≤ 1) (hM : Even M) (hM2 : 2 ≤ M) {r s β : ℝ} (hr : r ≤ 1) (hs : 0 < s) (hrs : 2 * r ≤ P.p.eh 0 * s) (hβ : 0 ≤ β) (hβl : β ≤ Real.exp (κ₀ / 2) - 1) :
    ∫ q, Uz (M := M) r β (avN (n + 1) q.1.2) ∂(mdP P n) ≤ (1 + 16 * β * s * (1 + P.Pw * Ct)) ^ (Zev M).card * Real.exp (κ₀ / 500000 * (M : ℝ) ^ 3) * (mdP P n).real Set.univ := by
  have h1 := hI (Uz (M := M) r β) (ms_Uz r β) ⟨(1 + β) ^ (Zev M).card, fun v => (abs_of_nonneg (Uz_bd (M := M) hβ v).1).le.trans (Uz_bd (M := M) hβ v).2⟩ (Uz_gu r β)
  have h2 := hI (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩ fun _ _ => rfl
  have hsep : ∀ σ ∈ (P.cmp n sR hB).fam ∅, (P.cmp n sR hB).Sep σ := fun σ hσ => (mem_filter.1 hσ).2.1
  have e2 : (((mdP P n).real Set.univ : ℝ) : ℂ) = ∑ σ ∈ (P.cmp n sR hB).fam ∅, E.intStr σ := by
    have h3 : ∫ _q, (1 : ℝ) ∂(mdP P n) = (mdP P n).real Set.univ := by simp
    rw [h3] at h2
    rw [h2]
    refine sum_congr rfl fun σ hσ => ?_
    rw [TiP.intStr_eq E hconv (by rw [hPE]; exact hPw0) (hsep σ hσ)]
    simp only [Complex.ofReal_one, mul_one]
  have e1 : ((∫ q, Uz (M := M) r β (avN (n + 1) q.1.2) ∂(mdP P n) : ℝ) : ℂ) = ∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, E.dnn σ p * ((∏ u ∈ Tz M, (1 + if p ∈ Bset r σ u then β else 0) : ℝ) : ℂ) := by
    rw [h1]
    refine sum_congr rfl fun σ _ => integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show E.dnn σ p * _ = E.dnn σ p * _
    rw [prod_Tz]
  have h3 := hT Ct (by rw [hHs]; exact hrow) (Tz M) Tz_inj (Bset r) (ms_Bset r) s hs
    (fun σ _ u hu u' hu' hne _ _ h p t => B_priv hM hM2 r σ hu hu' hne h p t)
    (fun σ _ u hu _ h p => by rw [hPE]; exact B_slice hr he hrs hPw hM hM2 σ hu h p) β hβ hβl
  have n1 : ‖((∫ q, Uz (M := M) r β (avN (n + 1) q.1.2) ∂(mdP P n) : ℝ) : ℂ)‖ = ∫ q, Uz (M := M) r β (avN (n + 1) q.1.2) ∂(mdP P n) := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg (integral_nonneg fun q => (Uz_bd (M := M) hβ _).1)
  have n2 : ‖(((mdP P n).real Set.univ : ℝ) : ℂ)‖ = (mdP P n).real Set.univ := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg measureReal_nonneg
  rw [← e1, ← e2, n1, n2, hPE, Tz_card] at h3
  exact h3

/-- the product as an exponential. -/
theorem Uz_exp (r lam : ℝ) (v : Bo M → Circle) : Uz r (Real.exp lam - 1) v = Real.exp (lam * ∑ z ∈ Zev M, if pzz r z v then 1 else 0) := by
  unfold Uz
  rw [mul_sum, Real.exp_sum]
  refine prod_congr rfl fun z _ => ?_
  split_ifs <;> simp

theorem ms_av : Measurable fun q : Yy (side M (n + 1)) × Cl (side M (n + 1)) => avN (n + 1) q.1.2 := (NtU.ms_avN (M := M) (n + 1)).comp (measurable_snd.comp measurable_fst)

/-- Jensen's inequality for a bounded function and a finite measure. -/
theorem jensen {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (h0 : 0 < μ.real Set.univ) {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Real.exp ((μ.real Set.univ)⁻¹ * ∫ ω, f ω ∂μ) * μ.real Set.univ ≤ ∫ ω, Real.exp (f ω) ∂μ := by
  set c : ℝ := (μ.real Set.univ)⁻¹ * ∫ ω, f ω ∂μ with hc
  have hfi : Integrable f μ := ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC q)⟩
  have hei : Integrable (fun ω => Real.exp (f ω)) μ := ⟨(Real.measurable_exp.comp hf).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := Real.exp C) (Filter.Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC q)))⟩
  have h1 : ∀ ω, Real.exp c * (1 + (f ω - c)) ≤ Real.exp (f ω) := fun ω => by
    have h2 : 1 + (f ω - c) ≤ Real.exp (f ω - c) := by linarith [Real.add_one_le_exp (f ω - c)]
    calc _ ≤ Real.exp c * Real.exp (f ω - c) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h3 : ∫ ω, Real.exp c * (1 + (f ω - c)) ∂μ = Real.exp c * μ.real Set.univ := by
    have h4 : (fun ω => Real.exp c * (1 + (f ω - c))) = fun ω => Real.exp c * f ω + Real.exp c * (1 - c) := by funext ω; ring
    have h5 : ∫ ω, f ω ∂μ = c * μ.real Set.univ := by rw [hc]; have := h0.ne'; field_simp
    rw [h4, integral_add (hfi.const_mul _) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, h5]
    ring
  rw [← h3]
  exact integral_mono (((integrable_const _).add (hfi.sub (integrable_const _))).const_mul _) hei h1

/-- **some plaquette has a small angle with probability at most 1/8.** -/
theorem mean_low [LamR] (he₀ : 0 < P.p.e₀) (hx₀ : 0 < P.p.x₀) (hm : 0 < (mdP P n).real Set.univ) (hM : Even M) (hM2 : 2 ≤ M) {r κ₀ Q : ℝ} (hκ : 0 < κ₀) (hQ1 : 1 ≤ Q) (hQ : Q - 1 ≤ κ₀ / 32)
    (h : ∫ q, Uz (M := M) r (Real.exp (κ₀ / 2) - 1) (avN (n + 1) q.1.2) ∂(mdP P n) ≤ Q ^ (Zev M).card * Real.exp (κ₀ / 500000 * (M : ℝ) ^ 3) * (mdP P n).real Set.univ) :
    ∃ z ∈ Zev M, (mdP P n).real {q | pzz (M := M) r z (avN (n + 1) q.1.2)} ≤ 1 / 8 * (mdP P n).real Set.univ := by
  haveI := fin_mdP (n := n) he₀ hx₀
  set μ := mdP P n with hμ
  have hcZ := card_Zev hM hM2
  have hM0 : (0 : ℝ) < (M : ℝ) ^ 3 := by have : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
                                         positivity
  have hZ0 : (0 : ℝ) < ((Zev M).card : ℝ) := by linarith
  have hne : (Zev M).Nonempty := card_pos.1 (by exact_mod_cast hZ0)
  -- the number of small plaquettes
  let N : Yy (side M (n + 1)) × Cl (side M (n + 1)) → ℝ := fun q => ∑ z ∈ Zev M, if pzz (M := M) r z (avN (n + 1) q.1.2) then 1 else 0
  have hms : ∀ z, MeasurableSet {q : Yy (side M (n + 1)) × Cl (side M (n + 1)) | pzz (M := M) r z (avN (n + 1) q.1.2)} := fun z => ms_av (ms_pzz (M := M) r z)
  have hNm : Measurable N := Finset.measurable_sum _ fun z _ => Measurable.ite (hms z) measurable_const measurable_const
  have hNb : ∀ q, |κ₀ / 2 * N q| ≤ κ₀ / 2 * (Zev M).card := fun q => by
    have h1 : 0 ≤ N q := sum_nonneg fun z _ => by split_ifs <;> norm_num
    have h2 : N q ≤ (Zev M).card := by
      calc N q ≤ ∑ _z ∈ Zev M, (1 : ℝ) := sum_le_sum fun z _ => by split_ifs <;> norm_num
        _ = _ := by simp
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  have hJ := jensen μ hm (f := fun q => κ₀ / 2 * N q) (hNm.const_mul _) hNb
  have hU : ∀ q : Yy (side M (n + 1)) × Cl (side M (n + 1)), Uz (M := M) r (Real.exp (κ₀ / 2) - 1) (avN (n + 1) q.1.2) = Real.exp (κ₀ / 2 * N q) := fun q => Uz_exp r _ _
  simp only [hU] at h
  have h1 : Real.exp ((μ.real Set.univ)⁻¹ * ∫ q, κ₀ / 2 * N q ∂μ) ≤ Q ^ (Zev M).card * Real.exp (κ₀ / 500000 * (M : ℝ) ^ 3) := le_of_mul_le_mul_right (hJ.trans h) hm
  have h2 : Q ^ (Zev M).card ≤ Real.exp (((Zev M).card : ℝ) * (Q - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (Q - 1)]) _
  have h3 : (μ.real Set.univ)⁻¹ * ∫ q, κ₀ / 2 * N q ∂μ ≤ ((Zev M).card : ℝ) * (Q - 1) + κ₀ / 500000 * (M : ℝ) ^ 3 := by
    rw [← Real.exp_le_exp, Real.exp_add]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  -- the integral of the number
  have h4 : ∫ q, N q ∂μ = ∑ z ∈ Zev M, μ.real {q | pzz (M := M) r z (avN (n + 1) q.1.2)} := by
    show ∫ q, ∑ z ∈ Zev M, (if pzz (M := M) r z (avN (n + 1) q.1.2) then (1 : ℝ) else 0) ∂μ = _
    rw [integral_finset_sum]
    · refine sum_congr rfl fun z _ => ?_
      have e : (fun q : Yy (side M (n + 1)) × Cl (side M (n + 1)) => if pzz (M := M) r z (avN (n + 1) q.1.2) then (1 : ℝ) else 0) = {q | pzz (M := M) r z (avN (n + 1) q.1.2)}.indicator 1 := by
        funext q; simp [Set.indicator]
      rw [e, integral_indicator_one (hms z)]
    · intro z _
      exact ⟨(Measurable.ite (hms z) measurable_const measurable_const).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Filter.Eventually.of_forall fun q => by split_ifs <;> simp)⟩
  rw [integral_const_mul, h4] at h3
  -- the smallest term
  have h5 : ∑ z ∈ Zev M, μ.real {q | pzz (M := M) r z (avN (n + 1) q.1.2)} ≤ ∑ _z ∈ Zev M, 1 / 8 * μ.real Set.univ := by
    rw [sum_const, nsmul_eq_mul]
    set S := ∑ z ∈ Zev M, μ.real {q | pzz (M := M) r z (avN (n + 1) q.1.2)}
    have h6 : (μ.real Set.univ)⁻¹ * (κ₀ / 2 * S) ≤ ((Zev M).card : ℝ) * (κ₀ / 32) + κ₀ / 500000 * (2 * ((Zev M).card : ℝ)) := by
      refine h3.trans (add_le_add (mul_le_mul_of_nonneg_left hQ hZ0.le) (mul_le_mul_of_nonneg_left hcZ (by positivity)))
    rw [inv_mul_le_iff₀ hm] at h6
    have h7 : κ₀ / 2 * S ≤ κ₀ / 2 * (((Zev M).card : ℝ) * (1 / 8 * μ.real Set.univ)) := by
      refine h6.trans ?_
      have : 0 < κ₀ * ((Zev M).card : ℝ) * μ.real Set.univ := by positivity
      nlinarith
    exact le_of_mul_le_mul_left h7 (by linarith)
  exact exists_le_of_sum_le hne h5

end Mod

/-! ## the second moment -/

section Sec

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n : ℕ}

/-- **the second moment of the averaged curvature**, from a plaquette whose averaged links have a small angle with small probability. -/
theorem sec_low [LamR] (hMM : MdlMean) (hAS : AvgShift) (hAF : AvgForm) (he₀ : 0 < P.p.e₀) (hx₀ : 0 < P.p.x₀) (hM : Even M) (hM3 : 3 ≤ M) {r s : ℝ} (hs : 0 < s) (hrs : 2 * r = P.p.eh 0 * s) (hNn : g.N = n + 1) (z : Si (side M 0))
    (h1 : (mdP P n).real {q | pzz (M := M) r z (avN (n + 1) q.1.2)} ≤ 1 / 8 * (mdP P n).real Set.univ)
    (h2 : (mdP P n).real {q | Complex.arg (plaqU (cl (avN (n + 1) q.1.2)) (z, HiggsIF.d01)) ≠ P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01)} ≤ 1 / 8 * (mdP P n).real Set.univ) :
    3 / 16 * s ^ 2 ≤ HiggsIF.torusExp (ZMod (side M (n + 1))) (SuP.cfP P he₀ hx₀) fun ω => (∑ p, wXP (n + 1) p * ω.1 p) ^ 2 := by
  haveI := fin_mdP (n := n) he₀ hx₀
  set c := SuP.cfP P he₀ hx₀ with hc
  set μ := mdP P n with hμ
  obtain ⟨-, hm, hG⟩ := hMM (side M (n + 1)) c rfl
  have hm : 0 < μ.real Set.univ := hm
  have he : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  -- a function of the average of the fine curvature
  let h : ℝ → ℝ := fun x => if |P.p.e₀ * x| ≤ r then 1 else 0
  have hhm : Measurable h := Measurable.ite (measurableSet_le (measurable_const.mul measurable_id).abs measurable_const) measurable_const measurable_const
  have hhb : ∀ x, |h x| ≤ 1 := fun x => by show |if |P.p.e₀ * x| ≤ r then (1 : ℝ) else 0| ≤ 1; split_ifs <;> simp
  have hqm : ∀ (i : ℕ) (q : Pl (side M 0)), Measurable fun G : Pl (side M i) → ℝ => qavN i G q := by
    intro i
    induction i with
    | zero => intro q; exact measurable_pi_apply q
    | succ i ih =>
      intro q
      refine (ih q).comp (measurable_pi_iff.2 fun p => ?_)
      unfold qav
      exact measurable_const.mul (Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => measurable_pi_apply _)
  have e1 := hG (fun F => h (qavN (n + 1) F (z, HiggsIF.d01))) (hhm.comp (hqm _ _)) ⟨1, fun F => hhb _⟩
  have hFm : Measurable fun q : Yy (side M (n + 1)) × Cl (side M (n + 1)) => curvC P.p.e₀ q.1.2 q.2.1 := measurable_from_prod_countable_left fun m => StP.meas_curvC P.p.e₀ m.1
  have hA : MeasurableSet {q : Yy (side M (n + 1)) × Cl (side M (n + 1)) | |P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01)| ≤ r} :=
    measurableSet_le (measurable_const.mul ((hqm (n + 1) (z, HiggsIF.d01)).comp hFm)).abs measurable_const
  have e2 : ∫ q, h (qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01)) ∂μ = μ.real {q | |P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01)| ≤ r} := by
    have e : (fun q : Yy (side M (n + 1)) × Cl (side M (n + 1)) => h (qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01))) = {q | |P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01)| ≤ r}.indicator 1 := by
      funext q; simp [Set.indicator, h]
    rw [e, integral_indicator_one hA]
  have e3 : μ.real {q | |P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01)| ≤ r} ≤ 1 / 4 * μ.real Set.univ := by
    refine (measureReal_mono (s₂ := {q | pzz (M := M) r z (avN (n + 1) q.1.2)} ∪ {q | Complex.arg (plaqU (cl (avN (n + 1) q.1.2)) (z, HiggsIF.d01)) ≠ P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01)}) fun q hq => ?_).trans ((measureReal_union_le _ _).trans (by linarith))
    by_cases hq2 : Complex.arg (plaqU (cl (avN (n + 1) q.1.2)) (z, HiggsIF.d01)) = P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ q.1.2 q.2.1) (z, HiggsIF.d01)
    · left
      show |Complex.arg (plaqU (cl (avN (n + 1) q.1.2)) (z, HiggsIF.d01))| ≤ r
      rw [hq2]; exact hq
    · exact Or.inr hq2
  have e4 : HiggsIF.torusExp (ZMod (side M (n + 1))) c (fun ω => h (qavN (n + 1) ω.1 (z, HiggsIF.d01))) ≤ 1 / 4 := by
    have e5 : μ.real Set.univ * HiggsIF.torusExp (ZMod (side M (n + 1))) c (fun ω => h (qavN (n + 1) ω.1 (z, HiggsIF.d01))) ≤ μ.real Set.univ * (1 / 4) := by
      exact (le_of_eq (show μ.real Set.univ * HiggsIF.torusExp (ZMod (side M (n + 1))) c (fun ω => h (qavN (n + 1) ω.1 (z, HiggsIF.d01))) = _ from e1.symm)).trans ((le_of_eq e2).trans (e3.trans (le_of_eq (mul_comm _ _))))
    exact le_of_mul_le_mul_left e5 hm
  rw [hAS (n + 1) M hM c z h hhm ⟨1, hhb⟩] at e4
  -- the second moment
  have hsq : P.p.eh 0 = P.p.e₀ * Real.sqrt 5 ^ (n + 1) := congrArg (fun m : ℕ => P.p.e₀ * Real.sqrt 5 ^ m) (show g.N - 0 = n + 1 by omega)
  have hX : ∀ ω : HiggsIF.Cfg (ZMod (side M (n + 1))), P.p.e₀ * qavN (n + 1) ω.1 (0, HiggsIF.d01) = P.p.eh 0 * ∑ p, wXP (n + 1) p * ω.1 p := fun ω => by
    rw [← hAF (n + 1) M hM3 ω.1, hsq]
    have : (Real.sqrt 5 ^ (n + 1)) ≠ 0 := by positivity
    field_simp
  have hi1 := TorusLibF.integrable_lin_sq (side M (n + 1)) c (wXP (n + 1))
  have hlow : ∀ ω : HiggsIF.Cfg (ZMod (side M (n + 1))), (s / 2) ^ 2 * (1 - h (qavN (n + 1) ω.1 (0, HiggsIF.d01))) ≤ (∑ p, wXP (n + 1) p * ω.1 p) ^ 2 := fun ω => by
    show (s / 2) ^ 2 * (1 - if |P.p.e₀ * qavN (n + 1) ω.1 (0, HiggsIF.d01)| ≤ r then 1 else 0) ≤ _
    rw [hX]
    split_ifs with hh
    · rw [sub_self, mul_zero]; positivity
    · rw [sub_zero, mul_one]
      push Not at hh
      have h3 : s / 2 ≤ |∑ p, wXP (n + 1) p * ω.1 p| := by
        rw [abs_mul, abs_of_pos he] at hh
        have : P.p.eh 0 * (s / 2) ≤ P.p.eh 0 * |∑ p, wXP (n + 1) p * ω.1 p| := by linarith
        exact le_of_mul_le_mul_left this he
      rw [← sq_abs (∑ p, wXP (n + 1) p * ω.1 p)]
      exact pow_le_pow_left₀ (by positivity) h3 2
  have hhω : Measurable fun ω : HiggsIF.Cfg (ZMod (side M (n + 1))) => h (qavN (n + 1) ω.1 (0, HiggsIF.d01)) := hhm.comp ((hqm (n + 1) (0, HiggsIF.d01)).comp measurable_fst)
  haveI : IsFiniteMeasure (TorusLibF.muT (side M (n + 1)) c) := ⟨by
    have := TorusLibF.integrable_of_bdd (side M (n + 1)) c (fun _ => (1 : ℂ)) measurable_const ⟨1, fun _ => by simp⟩
    rw [integrable_const_iff] at this
    rcases this with h | h
    · exact absurd h one_ne_zero
    · exact h.measure_univ_lt_top⟩
  have hi2 : Integrable (fun ω : HiggsIF.Cfg (ZMod (side M (n + 1))) => h (qavN (n + 1) ω.1 (0, HiggsIF.d01))) (TorusLibF.muT (side M (n + 1)) c) :=
    ⟨hhω.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hhb _)⟩
  have hm2 := TorusLibF.muT_real_pos (side M (n + 1)) c
  rw [TorusLibF.torusExp_eq _ _ _ hi2, smul_eq_mul] at e4
  rw [TorusLibF.torusExp_eq _ _ _ hi1, smul_eq_mul]
  have h5 : ∫ ω, (s / 2) ^ 2 * (1 - h (qavN (n + 1) ω.1 (0, HiggsIF.d01))) ∂(TorusLibF.muT (side M (n + 1)) c) ≤ ∫ ω, (∑ p, wXP (n + 1) p * ω.1 p) ^ 2 ∂(TorusLibF.muT (side M (n + 1)) c) :=
    integral_mono (((integrable_const _).sub hi2).const_mul _) hi1 hlow
  rw [integral_const_mul, integral_sub (integrable_const _) hi2, integral_const, smul_eq_mul, mul_one] at h5
  rw [inv_mul_le_iff₀ hm2] at e4
  rw [le_inv_mul_iff₀ hm2]
  refine le_trans ?_ h5
  have : 0 ≤ (s / 2) ^ 2 := by positivity
  nlinarith

end Sec

end FlP

end

end PaperLean

#print axioms PaperLean.FlP.tilt_mdl
#print axioms PaperLean.FlP.mean_low
#print axioms PaperLean.FlP.sec_low
