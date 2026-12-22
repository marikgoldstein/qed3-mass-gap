import PaperOneG

/-!
# The density of one structure: `OneStr` from the intermediate statements
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace OsP

section Core

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} {σ : Fam g} {y : Yy (side M 0)}

/-- **the density of one structure at one configuration of the unit lattice** where the absolute density is finite. -/
theorem core_at [LamR] (L : ∀ h, h < n + 1 → ScP.Law P h) (heh : ∀ i, 0 < P.p.eh i) (hSV : ∀ h, h < n + 1 → SV P K h (RR σ h) (HO σ h))
    (a1 : ∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => th P K n (Str.joinF σ) (Xm n X σ) i p.1 p.2) (a2 : ∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => Th P K n (Str.joinF σ) (Xm n X σ) i p.1 p.2)
    (a3 : ∀ i Z y, ‖th P K n (Str.joinF σ) (Xm n X σ) i Z y‖ₑ ≤ Th P K n (Str.joinF σ) (Xm n X σ) i Z y)
    (a4 : ∀ i, i < n + 1 → ∀ (Z : Yy (5 * side M i)) y, th P K n (Str.joinF σ) (Xm n X σ) i Z y * (P.wnS K i (HO σ i) Z y : ℂ) = th P K n (Str.joinF σ) (Xm n X σ) i Z y)
    (a5 : ∀ i, i < n + 1 → ∀ (Z : Yy (5 * side M i)) y, Th P K n (Str.joinF σ) (Xm n X σ) i Z y * ENNReal.ofReal (P.wnS K i (HO σ i) Z y) = Th P K n (Str.joinF σ) (Xm n X σ) i Z y)
    (hW : ∀ i, i < n + 1 → ∀ (y : Yy (side M i)) (p : HX i (HO σ i) × LX i (HO σ i)), P.wnG i (HO σ i) y (exL p.2) ≠ 0 → P.wnS K i (HO σ i) (P.cnX i (HO σ i) y p) y = 1)
    (hAt : ∀ w v, At P K n X σ y w v)
    (f : (∀ c : ↥σ, HV n c.1) ≃ᵐ (∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) × Lf n σ) (hf : MeasurePreserving f (Measure.pi fun c : ↥σ => mHV n c.1) ((Measure.pi fun h : Fin (n + 1) => mHX (h : ℕ) (HO σ h)).prod Measure.count))
    (hf1 : ∀ w l, f (fun c => seI (w c) (l c)) = ((f w).1, l)) (hf2 : ∀ w (h : Fin (n + 1)), exH ((f w).1 h) = glu n σ w h)
    (hRm : ∀ c : ↥σ, Measurable fun w : HV n c.1 => P.Rgc n c.1 y w K X) (hu : ∀ c : ↥σ, P.uC c.1 y K = 1) (hfin : Ad (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) 0 y ≠ ⊤) :
    Integrable (fun w : ∀ c : ↥σ, HV n c.1 => (∏ c : ↥σ, P.Rgc n c.1 y (w c) K X) * ((P.GG σ (glu n σ w) (n + 1) 0 y : ℝ) : ℂ)) (Measure.pi fun c : ↥σ => mHV n c.1) ∧
    Fd (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) 0 y = (((∏ h ∈ range (n + 1), cst P h (RR σ h)) * e0 P n : ℝ) : ℂ) *
      ∫ w : (∀ c : ↥σ, HV n c.1), (∏ c : ↥σ, P.Rgc n c.1 y (w c) K X) * ((P.GG σ (glu n σ w) (n + 1) 0 y : ℝ) : ℂ) ∂(Measure.pi fun c : ↥σ => mHV n c.1) := by
  have he : ∀ i, 0 ≤ P.p.eh i := fun i => (heh i).le
  let Z : (∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) × Lf n σ → ℂ := fun p => ∏ c : ↥σ, P.Rgc n c.1 y (f.symm p c) K X
  have hZ : Measurable Z := Finset.measurable_prod _ fun c _ => (hRm c).comp ((measurable_pi_apply c).comp f.symm.measurable)
  have hsy : ∀ q l, f.symm (q, l) = fun c => seI (f.symm (q, (0 : Lf n σ)) c) (l c) := by
    intro q l
    have h := hf1 (f.symm (q, (0 : Lf n σ))) l
    rw [f.apply_symm_apply] at h
    exact f.symm_apply_eq.2 h.symm
  have hq : ∀ q (h : Fin (n + 1)), exH (q h) = glu n σ (f.symm (q, (0 : Lf n σ))) h := by
    intro q h
    rw [← hf2, f.apply_symm_apply]
  have hZB : ∀ q l, Z (q, l) = Bz P K n X σ y (f.symm (q, (0 : Lf n σ))) l * (Dt P K n σ y (f.symm (q, (0 : Lf n σ))) : ℂ) := by
    intro q l
    show ∏ c : ↥σ, P.Rgc n c.1 y (f.symm (q, l) c) K X = _
    rw [hsy q l]
    exact prod_Rgc hu _ l
  let B : (∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) × (∀ i : Fin (n + 1), LX (i : ℕ) (HO σ i)) → ℝ := fun p => Bv P σ (n + 1) y (zp σ p)
  have hB : Measurable B := (ms_Bv P σ L y).comp (ms_zp σ)
  have hB0 : ∀ p, 0 ≤ B p := fun p => Bv_nn P σ _ _ _
  let c0 : ℝ := (∏ h ∈ range (n + 1), cst P h (RR σ h)) * e0 P n
  have hc0 : 0 < c0 := mul_pos (prod_pos fun h _ => pow_pos (div_pos (heh _) (by positivity)) _) (Real.exp_pos _)
  -- the integrands
  have hGl : ∀ p, prP (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) (n + 1)) (t00 (HO σ)) (n + 1) (GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1)) (fun _ => 1) y (zp σ p) =
      ENNReal.ofReal c0 * ((∑' l, ‖Z (p.1, l)‖ₑ) * ENNReal.ofReal (B p)) := by
    intro p
    refine (prP_GG (w := f.symm (p.1, (0 : Lf n σ))) (q := p.1) (v := p.2) (hq p.1) (hAt _ _) hW he).trans ?_
    have h1 : ∑' l, ‖Z (p.1, l)‖ₑ = (∑' l, ‖Bz P K n X σ y (f.symm (p.1, (0 : Lf n σ))) l‖ₑ) * ‖(Dt P K n σ y (f.symm (p.1, (0 : Lf n σ))) : ℂ)‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun l => by rw [hZB, enorm_mul]
    rw [h1, mul_assoc]
  have hgb : ∀ p, prP (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) (n + 1)) (t00 (HO σ)) (n + 1) (gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1)) (fun _ => 1) y (zp σ p) =
      (c0 : ℂ) * ((∑' l, Z (p.1, l)) * ((B p : ℝ) : ℂ)) := by
    intro p
    refine (prP_gg (w := f.symm (p.1, (0 : Lf n σ))) (q := p.1) (v := p.2) (hq p.1) (hAt _ _) hW).trans ?_
    have h1 : ∑' l, Z (p.1, l) = (∑' l, Bz P K n X σ y (f.symm (p.1, (0 : Lf n σ))) l) * (Dt P K n σ y (f.symm (p.1, (0 : Lf n σ))) : ℂ) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun l => hZB _ _
    rw [h1, mul_assoc]
  have hZl : ∀ l, Measurable fun p : (∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) × (∀ i : Fin (n + 1), LX (i : ℕ) (HO σ i)) => Z (p.1, l) := fun l => hZ.comp (measurable_fst.prodMk measurable_const)
  have m1 : Measurable fun p : (∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) × (∀ i : Fin (n + 1), LX (i : ℕ) (HO σ i)) => (∑' l, ‖Z (p.1, l)‖ₑ) * ENNReal.ofReal (B p) := (Measurable.tsum fun l => (hZl l).enorm).mul hB.ennreal_ofReal
  have m2 : Measurable fun p : (∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) × (∀ i : Fin (n + 1), LX (i : ℕ) (HO σ i)) => (∑' l, Z (p.1, l)) * ((B p : ℝ) : ℂ) := (Measurable.tsum fun l => hZl l).mul (Complex.measurable_ofReal.comp hB)
  -- the chain
  obtain ⟨p1, p2⟩ := path_b (N := n + 1) (K := K) (R := RR σ) (H := HO σ) L (fun h => cst_nn he _ _) hSV a1 a2 a3 a4 a5 y
  have p2 := (p2 hfin).2
  rw [lint_zp σ (n + 1) _ (by simp only [hGl]; exact m1.const_mul _)] at p1
  simp only [hGl] at p1
  rw [lintegral_const_mul _ m1] at p1
  rw [int_zp σ (n + 1) _ (by simp only [hgb]; exact m2.const_mul _)] at p2
  simp only [hgb] at p2
  rw [integral_const_mul] at p2
  have hfin' : ∫⁻ p, (∑' l, ‖Z (p.1, l)‖ₑ) * ENNReal.ofReal (B p) ∂((Measure.pi fun i : Fin (n + 1) => mHX (i : ℕ) (HO σ i)).prod (Measure.pi fun i : Fin (n + 1) => (volume : Measure (LX (i : ℕ) (HO σ i))))) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc0)] at p1
    exact hfin p1
  obtain ⟨q1, q2⟩ := fub (Measure.pi fun i : Fin (n + 1) => mHX (i : ℕ) (HO σ i)) (Measure.pi fun i : Fin (n + 1) => (volume : Measure (LX (i : ℕ) (HO σ i)))) Z hZ B hB hB0 (fun q => P.GG σ (Wq σ q) (n + 1) 0 y) (fun q hq' => GG_b P σ L q y hq') hfin'
  have hpt : ∀ w, Z (f w) * ((P.GG σ (Wq σ (f w).1) (n + 1) 0 y : ℝ) : ℂ) = (∏ c : ↥σ, P.Rgc n c.1 y (w c) K X) * ((P.GG σ (glu n σ w) (n + 1) 0 y : ℝ) : ℂ) := by
    intro w
    rw [glu_Wq w (f w).1 (hf2 w)]
    show (∏ c : ↥σ, P.Rgc n c.1 y (f.symm (f w) c) K X) * _ = _
    rw [f.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · have h1 := (hf.integrable_comp_emb f.measurableEmbedding).2 q1
    exact h1.congr (Filter.Eventually.of_forall hpt)
  · rw [p2, q2, ← hf.integral_comp f.measurableEmbedding]
    refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall hpt))

end Core

end OsP

open OsP

/-- **T5.** The density of one structure, from the intermediate statements. -/
theorem oneStr [LamR] (h1 : StepVar) (h2 : WinEq) (h3 : FactS) (h4 : FactU) (h5 : TopSum) (h6 : HelVar) (h7 : HeldOK) : OneStr := by
  refine RLem.impG ((((((RLem.and fcts h1).and h2).and h3).and h4).and h5).and h7) fun A K cR η M κ _ g P hG H n hN Pw hP1 hP2 hP3 hP4 X hX σ hσ => ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hL, hp, heh, hρ, he₀, hx₀⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩ := H
  have hnN : ∀ {h : ℕ}, h < n + 1 → h < g.N := fun h => by omega
  choose C hC using fun i => (hX i).2.1
  have hXm : Measurable (Xm n X σ) := Finset.measurable_prod _ fun i _ => (hX i).1
  have hXb : ∀ F, ‖Xm n X σ F‖ ≤ ∏ i ∈ (Str.joinF σ).mks, max (C i) 0 := fun F => by
    unfold Xm
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hC i F).trans (le_max_left _ _)
  let tr : (Si (5 * side M n) → Circle) → Yy (5 * side M n) → Cl (5 * side M n) ≃ Cl (5 * side M n) := fun lam Y => Classical.choose (startGauge (5 * side M n) P.p.e₀ he₀ lam Y.2)
  have htr : ∀ lam Y m, curvC P.p.e₀ (guC lam Y.2) (tr lam Y m).1 = curvC P.p.e₀ Y.2 m.1 := fun lam Y m => Classical.choose_spec (startGauge (5 * side M n) P.p.e₀ he₀ lam Y.2) m
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := th_ok (P := P) (K := K) (n := n) (s := Str.joinF σ) (Xb := Xm n X σ) hN hL hK hp (fun i => (heh i).le) hXm tr htr
  obtain ⟨b1, b2, b3⟩ := F0_ok (P := P) (n := n) (Xb := Xm n X σ) he₀ hx₀ hXm hXb tr htr
  have hAfin : ∫⁻ y, Ad (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) 0 y ∂(volY (side M 0)) ≠ ⊤ := ne_top_of_le_ne_top b3 (fin_Ad a2 a6 a7 _ b1 b2 a8 n 0 (by omega))
  have hae := ae_lab (M := M) (heh 0) hρ (Ad (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) 0) (ms_Ad a2 (n + 1) 0) (inv_Ad a2 a6 (n + 1) 0) hAfin
  filter_upwards [hae, ae_restrict_mem (UnP.meas_rangeL (P.p.eh 0) P.rho)] with x hx hxr hlab
  have hU := h4 n hN Pw hP1 hP2 hP3 hP4 σ hσ x hxr.1 hxr.2 hlab
  have hRg : ∀ (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1), ∏ c : ↥σ, P.Rgc n c.1 y (w c) K X = (∏ c : ↥σ, P.zC n c.1 y (w c) K X * (((∏ h ∈ range (n + 1), P.kC n c.1 y (w c) h) * ∏ h ∈ range n, P.tC n c.1 y (w c) K h : ℝ) : ℂ)) * ((∏ c : ↥σ, P.uC c.1 y K : ℝ) : ℂ) := by
    intro y w
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    rw [Rgc_eq]
    push_cast
    ring
  show Integrable _ _ ∧ _
  by_cases hu0 : ∏ c : ↥σ, P.uC c.1 (conf (P.p.eh 0) P.rho x) K = 0
  · -- the conditions on the unit lattice fail: both sides vanish
    have h0 : ∀ w : ∀ c : ↥σ, HV n c.1, ∏ c : ↥σ, P.Rgc n c.1 (conf (P.p.eh 0) P.rho x) (w c) K X = 0 := fun w => by rw [hRg, hu0, Complex.ofReal_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · simp only [h0, zero_mul]; exact integrable_zero _ _ _
    · rw [hU, hu0]
      simp only [h0, zero_mul, integral_zero, mul_zero, Complex.ofReal_zero]
  · have hu : ∀ c : ↥σ, P.uC c.1 (conf (P.p.eh 0) P.rho x) K = 1 := by
      intro c
      have h8 := prod_ne_zero_iff.1 hu0 c (mem_univ _)
      unfold RPar.uC at h8 ⊢
      split_ifs at h8 ⊢ with h9
      · rfl
      · exact absurd rfl h8
    obtain ⟨f, hf, _, hf1, hf2⟩ := h6 M κ g n hN σ hσ
    have hAt : ∀ w v, At P K n X σ (conf (P.p.eh 0) P.rho x) w v := by
      intro w v
      obtain ⟨s1, s2⟩ := h3 n hN σ hσ (conf (P.p.eh 0) P.rho x) w (Va n σ v)
      obtain ⟨t1, t2⟩ := h5 n hN X (fun i => (hX i).2.2) σ hσ (conf (P.p.eh 0) P.rho x) w (Va n σ v)
      exact ⟨s1, s2, t1, t2⟩
    have hSV : ∀ h, h < n + 1 → SV P K h (RR σ h) (HO σ h) := fun h hh => h1 h (hnN hh) (RR σ h) (HO σ h) (fun x => UnR.mem_HO_iff σ (hnN hh) x)
    have hW : ∀ i, i < n + 1 → ∀ (y : Yy (side M i)) (p : HX i (HO σ i) × LX i (HO σ i)), P.wnG i (HO σ i) y (exL p.2) ≠ 0 → P.wnS K i (HO σ i) (P.cnX i (HO σ i) y p) y = 1 := fun i hi => h2 i (hnN hi) (RR σ i) (HO σ i) (fun x => UnR.mem_HO_iff σ (hnN hi) x)
    have hRm : ∀ c : ↥σ, Measurable fun w : HV n c.1 => P.Rgc n c.1 (conf (P.p.eh 0) P.rho x) w K X := by
      intro c
      have h8 := ((h7 n hN X (fun i => (hX i).1)).2 c.1 (hσ.1 c.1 c.2)).2.comp (measurable_prodMk_left (x := (conf (P.p.eh 0) P.rho x : Yy (side M 0))))
      exact h8
    obtain ⟨r1, r2⟩ := core_at (y := conf (P.p.eh 0) P.rho x) (fun h hh => hL h (hnN hh)) heh hSV a1 a2 a3 a4 a5 hW hAt f hf hf1 hf2 hRm hu hx
    have hd := congrFun (Fd_eq P K n (Str.joinF σ) (Xm n X σ)) (conf (P.p.eh 0) P.rho x)
    have h9 : ∏ c : ↥σ, P.uC c.1 (conf (P.p.eh 0) P.rho x) K = 1 := prod_eq_one fun c _ => hu c
    have hgg : ∀ w : ∀ c : ↥σ, HV n c.1, P.GG σ (glu n σ w) g.N 0 (conf (P.p.eh 0) P.rho x) = P.GG σ (glu n σ w) (n + 1) 0 (conf (P.p.eh 0) P.rho x) := fun w => congrArg (fun m => P.GG σ (glu n σ w) m 0 (conf (P.p.eh 0) P.rho x)) hN
    have hpr : ∏ h ∈ range g.N, (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR σ h).card) = ∏ h ∈ range (n + 1), (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR σ h).card) := congrArg (fun m => ∏ h ∈ range m, (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR σ h).card)) hN
    simp only [hgg, hpr]
    refine ⟨r1, ?_⟩
    rw [hU, h9, Complex.ofReal_one, one_mul]
    refine (hd.symm.trans r2).trans ?_
    congr 2
    rw [mul_comm]
    rfl

end

end PaperLean

#print axioms PaperLean.oneStr
