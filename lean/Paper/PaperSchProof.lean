import PaperModG
import PaperThreeProof
import PaperCenProof
import PaperStartProof
import PaperAvProof
import PaperCooProof
import PaperGeoProof

/-!
# The scheme of the steps, part A: conditions and windows under gauge functions, measurability
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace ScP

section Gauge

variable {n : ℕ} [NeZero n]

theorem plaq_gu (lam : Si n → Circle) (u : Bo n → Circle) (q : Pl n) : plaqU (cl (guC lam u)) q = plaqU (cl u) q := by
  have h : ∀ x, (lam x : ℂ) ≠ 0 := fun x => Circle.coe_ne_zero _
  have hu : ∀ b, (u b : ℂ) ≠ 0 := fun b => Circle.coe_ne_zero _
  simp only [plaqU, cl, guC, Circle.coe_mul, Circle.coe_inv]
  rw [add_right_comm q.1 (ev n q.2.1.2) (ev n q.2.1.1)]
  have h1 := h q.1; have h2 := h (q.1 + ev n q.2.1.1); have h3 := h (q.1 + ev n q.2.1.2); have h4 := h (q.1 + ev n q.2.1.1 + ev n q.2.1.2)
  have h5 := hu (q.1, q.2.1.1); have h6 := hu (q.1 + ev n q.2.1.1, q.2.1.2); have h7 := hu (q.1 + ev n q.2.1.2, q.2.1.1); have h8 := hu (q.1, q.2.1.2)
  field_simp

theorem norm_gY (lam : Si n → Circle) (Y : Yy n) (x : Si n) : ‖(gY lam Y).1 x‖ = ‖Y.1 x‖ := by
  show ‖(lam x : ℂ) * Y.1 x‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul]

theorem cndB_gY (t : ℝ) (lam : Si n → Circle) (Y : Yy n) (b : Bo n) : cndB t (gY lam Y) b ↔ cndB t Y b := by
  unfold cndB
  have h : covD (cl (gY lam Y).2) (gY lam Y).1 b = (lam b.1 : ℂ) * covD (cl Y.2) Y.1 b := StP.covD_gY lam Y b
  rw [h, norm_mul, Circle.norm_coe, one_mul]

theorem cndP_gY (e t : ℝ) (lam : Si n → Circle) (Y : Yy n) (q : Pl n) : cndP e t (gY lam Y) q ↔ cndP e t Y q := by
  unfold cndP
  rw [show (gY lam Y).2 = guC lam Y.2 from rfl, plaq_gu]

theorem avz_gY (lam : Si (5 * n) → Circle) (Y : Yy (5 * n)) (y : Si n) : avz (cl (gY lam Y).2) (gY lam Y).1 y = (lam (corner y) : ℂ) * avz (cl Y.2) Y.1 y := by
  have h := AvP.avz_gu (lam := fun x => (lam x : ℂ)) (fun x => Circle.coe_ne_zero _) (cl Y.2) Y.1 y
  rw [← h]
  have h1 : cl (gY lam Y).2 = gu (fun x => (lam x : ℂ)) (cl Y.2) := AvP.cl_guC lam Y.2
  rw [h1]
  rfl

/-- the axial gauge function of a transformed configuration. -/
theorem axgC_guC (lam : Si (5 * n) → Circle) (u : Bo (5 * n) → Circle) (x : Si (5 * n)) : axgC (guC lam u) x = lam (corner (bl x)) * axgC u x * (lam x)⁻¹ := by
  have h0 : ∀ (u : Bo (5 * n) → Circle) x, (axgC u x : ℂ) = axg (cl u) x := AvP.axC_coe
  refine Circle.ext ?_
  rw [h0, Circle.coe_mul, Circle.coe_mul, h0, AvP.cl_guC, Circle.coe_inv]
  unfold axg
  rw [AvP.trans_gu (fun x => Circle.coe_ne_zero _), AvP.pt_bl_off]

theorem axY_gY (lam : Si (5 * n) → Circle) (Y : Yy (5 * n)) : axY (gY lam Y) = gY (fun x => lam (corner (bl x))) (axY Y) := by
  refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
  · show (axgC (guC lam Y.2) x : ℂ) * ((lam x : ℂ) * Y.1 x) = (lam (corner (bl x)) : ℂ) * ((axgC Y.2 x : ℂ) * Y.1 x)
    rw [axgC_guC, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv]
    have := Circle.coe_ne_zero (lam x)
    field_simp
  · show axgC (guC lam Y.2) b.1 * (lam b.1 * Y.2 b * (lam (b.1 + ev (5 * n) b.2))⁻¹) * (axgC (guC lam Y.2) (b.1 + ev (5 * n) b.2))⁻¹ =
      lam (corner (bl b.1)) * (axgC Y.2 b.1 * Y.2 b * (axgC Y.2 (b.1 + ev (5 * n) b.2))⁻¹) * (lam (corner (bl (b.1 + ev (5 * n) b.2))))⁻¹
    rw [axgC_guC, axgC_guC]
    refine Circle.ext ?_
    simp only [Circle.coe_mul, Circle.coe_inv]
    have h1 := Circle.coe_ne_zero (lam b.1); have h2 := Circle.coe_ne_zero (lam (b.1 + ev (5 * n) b.2))
    have h3 := Circle.coe_ne_zero (lam (corner (bl (b.1 + ev (5 * n) b.2)))); have h4 := Circle.coe_ne_zero (axgC Y.2 (b.1 + ev (5 * n) b.2))
    field_simp

/-- the relative angles do not change under gauge functions that are constant on the blocks. -/
theorem rel_guC (mu : Si n → Circle) (u : Bo (5 * n) → Circle) (b : frB n) : rel (guC (fun x => mu (bl x)) u) b = rel u b := by
  unfold rel
  congr 2
  by_cases h : (off b.1.1 b.1.2 : ℕ) = 4
  · rw [if_pos h, if_pos h]
    have h1 : bl (refB b.1).1 = bl b.1.1 := AvP.bl_pt _ _
    have h2 : (off (refB b.1).1 (refB b.1).2 : ℕ) = 4 := by
      show ((off (pt (bl b.1.1) fun i => if i = b.1.2 then 4 else 0) b.1.2 : Fin 5) : ℕ) = 4
      rw [AvP.off_pt]; simp
    have h3 : bl ((refB b.1).1 + ev (5 * n) (refB b.1).2) = bl b.1.1 + ev n b.1.2 := by rw [AvP.bl_face _ _ h2, h1]; rfl
    have h4 : bl (b.1.1 + ev (5 * n) b.1.2) = bl b.1.1 + ev n b.1.2 := AvP.bl_face _ _ h
    simp only [guC]
    rw [h1, h3, h4]
    refine Circle.ext ?_
    simp only [Circle.coe_mul, Circle.coe_inv]
    have a1 := Circle.coe_ne_zero (mu (bl b.1.1)); have a2 := Circle.coe_ne_zero (mu (bl b.1.1 + ev n b.1.2)); have a3 := Circle.coe_ne_zero (u (refB b.1))
    field_simp
  · rw [if_neg h, if_neg h]
    have h4 : bl (b.1.1 + ev (5 * n) b.1.2) = bl b.1.1 := AvP.bl_in _ _ h
    simp only [guC]
    rw [h4, mul_right_comm, mul_inv_cancel, one_mul]

end Gauge

section Meas

variable {n : ℕ} [NeZero n]

theorem ms_cir {X : Type} [MeasurableSpace X] {f : X → Circle} (hf : Measurable fun x => (f x : ℂ)) : Measurable f := AvP.circle_emb.measurable_comp_iff.1 hf

theorem ms_link (b : Bo n) : Measurable fun Y : Yy n => Y.2 b := (measurable_pi_apply b).comp measurable_snd
theorem ms_linkC (b : Bo n) : Measurable fun Y : Yy n => (Y.2 b : ℂ) := AvP.continuous_coeC.measurable.comp (ms_link b)
theorem ms_site (x : Si n) : Measurable fun Y : Yy n => Y.1 x := (measurable_pi_apply x).comp measurable_fst

theorem ms_plaq (q : Pl n) : Measurable fun Y : Yy n => plaqU (cl Y.2) q := by
  unfold plaqU cl
  exact (((ms_linkC _).mul (ms_linkC _)).mul (ms_linkC _).inv).mul (ms_linkC _).inv

theorem ms_cndB (t : ℝ) (b : Bo n) : Measurable fun Y : Yy n => cndB t Y b := by
  refine measurableSet_setOf.1 (measurableSet_le (Measurable.norm ?_) measurable_const)
  unfold covD cl
  exact ((ms_linkC _).mul (ms_site _)).sub (ms_site _)

theorem ms_cndP (e t : ℝ) (q : Pl n) : Measurable fun Y : Yy n => cndP e t Y q := by
  refine measurableSet_setOf.1 (measurableSet_le ?_ measurable_const)
  exact ((Complex.measurable_arg.comp (ms_plaq q)).abs).div_const _

theorem ms_axgC (x : Si (5 * n)) : Measurable fun u : Bo (5 * n) → Circle => axgC u x := by
  refine ms_cir ?_
  have h0 : ∀ (u : Bo (5 * n) → Circle), (axgC u x : ℂ) = axg (cl u) x := fun u => AvP.axC_coe u x
  simp only [h0]
  exact (AvP.meas_trans _ _).comp AvP.meas_cl

theorem ms_axY1 (x : Si (5 * n)) : Measurable fun Y : Yy (5 * n) => (axY Y).1 x :=
  (AvP.continuous_coeC.measurable.comp ((ms_axgC x).comp measurable_snd)).mul (ms_site x)

theorem ms_axY2 : Measurable fun Y : Yy (5 * n) => (axY Y).2 := by
  refine measurable_pi_iff.mpr fun b => ?_
  have h1 : Measurable fun Y : Yy (5 * n) => axgC Y.2 b.1 := (ms_axgC _).comp measurable_snd
  have h2 : Measurable fun Y : Yy (5 * n) => axgC Y.2 (b.1 + ev (5 * n) b.2) := (ms_axgC _).comp measurable_snd
  have h3 : Measurable fun Y : Yy (5 * n) => Y.2 b := ms_link b
  have h4 : Measurable fun Y : Yy (5 * n) => axgC Y.2 b.1 * Y.2 b * (axgC Y.2 (b.1 + ev (5 * n) b.2))⁻¹ := Measurable.mul (Measurable.mul h1 h3) (Measurable.inv h2)
  exact h4

theorem ms_rel (b : frB n) : Measurable fun u : Bo (5 * n) → Circle => rel u b := by
  have ha : Measurable fun c : Circle => Complex.arg (c : ℂ) := Complex.measurable_arg.comp AvP.continuous_coeC.measurable
  have h1 : Measurable fun u : Bo (5 * n) → Circle => (if (off b.1.1 b.1.2 : ℕ) = 4 then u b.1 * (u (refB b.1))⁻¹ else u b.1 : Circle) := by
    by_cases h : (off b.1.1 b.1.2 : ℕ) = 4
    · simp only [if_pos h]
      have h2 : Measurable fun u : Bo (5 * n) → Circle => u b.1 := measurable_pi_apply _
      have h3 : Measurable fun u : Bo (5 * n) → Circle => u (refB b.1) := measurable_pi_apply _
      exact Measurable.mul h2 (Measurable.inv h3)
    · simp only [if_neg h]; exact measurable_pi_apply _
  exact ha.comp h1

theorem ms_cndY (t : ℝ) (y : Si n) : MeasurableSet {p : Yy (5 * n) × (Si n → ℂ) | cndY t p.1 p.2 y} := by
  have h1 : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => cl p.1.2 := AvP.meas_cl.comp (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => p.1.1 := measurable_fst.comp measurable_fst
  have h3 : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => p.2 := measurable_snd
  have h4 := (AvP.meas_avz y).comp (h1.prodMk h2)
  have h5 := (((measurable_pi_apply y).comp h3).sub h4).norm
  exact measurableSet_le h5 measurable_const

end Meas

/-! ## the conditions of a height and of a step -/

section Cond

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

theorem ms_cndX (i : ℕ) (t : ℝ) (x : Si (side M i)) : Measurable fun Y : Yy (side M i) => P.p.cndX i t Y x := by
  unfold Par.cndX
  have h := ms_site (n := side M i) x
  by_cases hc : Real.sqrt (P.p.eh i) ≤ P.p.xh i
  · simp only [if_pos hc]
    exact measurableSet_setOf.1 (measurableSet_le ((h.norm.sub_const _).abs.const_mul _) measurable_const)
  · simp only [if_neg hc]
    exact measurableSet_setOf.1 (measurableSet_le (h.norm.const_mul _) measurable_const)

theorem ms_cdc (i : ℕ) (t : ℝ) (e : EC (side M i)) : Measurable fun Y : Yy (side M i) => P.cdc i t Y e := by
  rcases e with x | b | q
  · exact ms_cndX P i t x
  · exact ms_cndB t b
  · exact ms_cndP _ t q

theorem cndX_gY (i : ℕ) (t : ℝ) (lam : Si (side M i) → Circle) (Y : Yy (side M i)) (x : Si (side M i)) : P.p.cndX i t (gY lam Y) x ↔ P.p.cndX i t Y x := by
  unfold Par.cndX
  rw [norm_gY]

theorem cdc_gY (i : ℕ) (t : ℝ) (lam : Si (side M i) → Circle) (Y : Yy (side M i)) (e : EC (side M i)) : P.cdc i t (gY lam Y) e ↔ P.cdc i t Y e := by
  rcases e with x | b | q
  · exact cndX_gY P i t lam Y x
  · exact cndB_gY t lam Y b
  · exact cndP_gY _ t lam Y q

/-- **what a step leaves is measurable and gauge invariant.** -/
theorem omW_ok (K : ℝ) (i : ℕ) (Dp : Finset (Si (side M i))) : Measurable (P.omW K i Dp) ∧ GInv (P.omW K i Dp) := by
  constructor
  · unfold RPar.omW
    refine Measurable.ite (measurableSet_setOf.2 (Measurable.forall fun e => Measurable.imp measurable_const (ms_cdc P i _ e))) measurable_const measurable_const
  · intro lam Y
    unfold RPar.omW
    simp only [cdc_gY]

variable (h : ℕ)

theorem ms_cnd (t : ℝ) (e : El (side M h)) : MeasurableSet {p : Yy (5 * side M h) × Yy (side M h) | P.p.cnd h t p.1 p.2.1 e} := by
  rcases e with x | y | b | q
  · exact measurableSet_setOf.2 ((ms_cndX P (h + 1) t x).comp measurable_fst)
  · have h1 : Measurable fun p : Yy (5 * side M h) × Yy (side M h) => ((p.1, p.2.1) : Yy (5 * side M h) × (Si (side M h) → ℂ)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact h1 (ms_cndY (n := side M h) t y)
  · exact measurableSet_setOf.2 ((ms_cndB (n := 5 * side M h) t b).comp measurable_fst)
  · exact measurableSet_setOf.2 ((ms_cndP (n := 5 * side M h) _ t q).comp measurable_fst)

/-- the conditions of a step under a pair of gauge functions `lam` (fine), `mu` (coarse) with `lam = mu` at the corners. -/
theorem cnd_gY (t : ℝ) (lam : Si (5 * side M h) → Circle) (mu : Si (side M h) → Circle) (hl : ∀ y, lam (corner y) = mu y) (Y : Yy (5 * side M h)) (ψ : Si (side M h) → ℂ) (e : El (side M h)) :
    P.p.cnd h t (gY (m := 5 * side M h) lam Y) (fun y => (mu y : ℂ) * ψ y) e ↔ P.p.cnd h t Y ψ e := by
  rcases e with x | y | b | q
  · exact cndX_gY P (h + 1) t lam Y x
  · show ‖(mu y : ℂ) * ψ y - avz (cl (gY (m := 5 * side M h) lam Y).2) (gY (m := 5 * side M h) lam Y).1 y‖ ≤ t ↔ ‖ψ y - avz (cl Y.2) Y.1 y‖ ≤ t
    rw [avz_gY, hl, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
  · exact cndB_gY (n := 5 * side M h) t lam Y b
  · exact cndP_gY (n := 5 * side M h) _ t lam Y q

/-- the labels relative to the centre under such a pair, if the centre is covariant. -/
theorem labLe_gY [LamR] {s : ℕ} {c₇ : ℝ} (t : ℝ) (lam : Si (5 * side M h) → Circle) (mu : Si (side M h) → Circle) (hl : ∀ y, lam (corner y) = mu y)
    (Y : Yy (5 * side M h)) (Y' Y'' : Yy (side M h)) (hz : ∀ x, P.p.zc h s c₇ Y'' x = (mu (bl (n := side M h) x) : ℂ) * P.p.zc h s c₇ Y' x) (ht : ∀ b, P.p.tc h s c₇ Y'' b = P.p.tc h s c₇ Y' b) (x : Si (side M (h + 1))) :
    P.p.labLe h s c₇ t (gY (m := 5 * side M h) lam Y) Y'' x ↔ P.p.labLe h s c₇ t Y Y' x := by
  unfold Par.labLe
  have h1 : axY (n := side M h) (gY (m := 5 * side M h) lam Y) = gY (fun x => mu (bl x)) (axY (n := side M h) Y) := by
    rw [axY_gY]; congr 1; funext x; exact hl _
  rw [h1]
  have h2 : ∀ b, rel (n := side M h) (gY (fun x => mu (bl x)) (axY (n := side M h) Y)).2 b = rel (n := side M h) (axY (n := side M h) Y).2 b := fun b => rel_guC mu _ b
  simp only [h2, ht, hz]
  have h3 : (gY (fun x => mu (bl x)) (axY (n := side M h) Y)).1 x - (mu (bl (n := side M h) x) : ℂ) * P.p.zc h s c₇ Y' x = (mu (bl (n := side M h) x) : ℂ) * ((axY (n := side M h) Y).1 x - P.p.zc h s c₇ Y' x) := by
    show (mu (bl x) : ℂ) * (axY (n := side M h) Y).1 x - _ = _; ring
  rw [h3, norm_mul, Circle.norm_coe, one_mul]

theorem ms_labLe [LamR] {s : ℕ} {c₇ : ℝ} (hz : ∀ x, Measurable fun y => P.p.zc h s c₇ y x) (ht : ∀ b, Measurable fun y => P.p.tc h s c₇ y b) (t : ℝ) (x : Si (side M (h + 1))) :
    Measurable fun p : Yy (5 * side M h) × Yy (side M h) => P.p.labLe h s c₇ t p.1 p.2 x := by
  have hf : Measurable (Prod.fst : Yy (5 * side M h) × Yy (side M h) → Yy (5 * side M h)) := measurable_fst
  have hs : Measurable (Prod.snd : Yy (5 * side M h) × Yy (side M h) → Yy (side M h)) := measurable_snd
  unfold Par.labLe
  refine Measurable.and ?_ (Measurable.forall fun b => Measurable.imp measurable_const ?_)
  · have h1 := (ms_axY1 (n := side M h) x).comp hf
    have h2 := (hz x).comp hs
    exact measurableSet_setOf.1 (measurableSet_le (h1.sub h2).norm measurable_const)
  · have h1 := ((ms_rel (n := side M h) b).comp (ms_axY2 (n := side M h))).comp hf
    have h2 := (ht b).comp hs
    exact measurableSet_setOf.1 (measurableSet_le (h1.sub h2).abs measurable_const)

theorem labLe_mono [LamR] {s : ℕ} {c₇ t t' : ℝ} (htt : t ≤ t') (he : 0 ≤ P.p.eh (h + 1)) {Y : Yy (side M (h + 1))} {Y' : Yy (side M h)} {x : Si (side M (h + 1))} (H : P.p.labLe h s c₇ t Y Y' x) : P.p.labLe h s c₇ t' Y Y' x :=
  ⟨H.1.trans htt, fun b hb => (H.2 b hb).trans (mul_le_mul_of_nonneg_left htt he)⟩

theorem cdc_mono (i : ℕ) {t t' : ℝ} (htt : t ≤ t') {Y : Yy (side M i)} {e : EC (side M i)} (H : P.cdc i t Y e) : P.cdc i t' Y e := by
  rcases e with x | b | q
  · show P.p.cndX i t' Y x
    have H : P.p.cndX i t Y x := H
    unfold Par.cndX at H ⊢
    split_ifs at H ⊢ with hc
    · exact H.trans htt
    · exact H.trans htt
  · exact le_trans (α := ℝ) H htt
  · exact le_trans (α := ℝ) H htt

end Cond

/-! ## the factor of a structure as a function of the numbers -/

section Theta

variable {E Q : Type} [Fintype E] [LinearOrder E] [Fintype Q]

theorem ms_Theta {X : Type} [MeasurableSpace X] (G : Geo E Q) (x : X → Geo.Num E Q) (t : Finset E × Finset E × Finset Q) (h1 : ∀ e, Measurable fun p => (x p).chi e)
    (h2 : ∀ V q, Measurable fun p => (x p).w V q) (h3 : ∀ V q, Measurable fun p => (x p).s V q) (h4 : ∀ V, Measurable fun p => (x p).W' V) : Measurable fun p => G.Theta (x p) t := by
  unfold Geo.Theta
  refine Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_) ?_) ?_) ?_) (h4 _)
  · exact Finset.measurable_prod _ fun e _ => measurable_const.sub (h1 e)
  · exact Finset.measurable_prod _ fun e _ => h1 e
  · exact Finset.measurable_prod _ fun e _ => (measurable_const.sub (h1 e)).neg
  · exact Finset.measurable_prod _ fun e _ => h1 e
  · exact Finset.measurable_prod _ fun q _ => h2 _ q
  · exact Finset.measurable_prod _ fun q _ => h3 _ q
  · exact Finset.measurable_prod _ fun q _ => (h2 _ q).sub (h3 _ q)

theorem Theta_W (G : Geo E Q) (c : E → ℝ) (w s : Finset E → Q → ℝ) (W W' : Finset E → ℝ) (t : Finset E × Finset E × Finset Q) :
    G.Theta ⟨c, w, s, fun V => W V * W' V⟩ t = G.Theta ⟨c, w, s, W⟩ t * W' t.1 := by
  simp only [Geo.Theta]; ring

theorem Theta_le (G : Geo E Q) (x : Geo.Num E Q) (h1 : ∀ e, 0 ≤ x.chi e ∧ x.chi e ≤ 1) (h2 : ∀ V q, 0 ≤ x.s V q ∧ x.s V q ≤ x.w V q ∧ x.w V q ≤ 1) (h3 : ∀ V, 0 ≤ x.W' V ∧ x.W' V ≤ 1)
    (t : Finset E × Finset E × Finset Q) (ht : G.IsStr t) : |G.Theta x t| ≤ 1 := by
  have h := Geo.signOne E Q G x h1 h2 h3 t ht
  have h4 : |(-1 : ℝ) ^ t.2.1.card * G.Theta x t| = |G.Theta x t| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← h4]
  exact abs_le.2 ⟨by linarith [h.1], h.2⟩

/-- **the sum over the structures with sharp cutoffs**: only the set of all violated elements is left. -/
theorem sum_sel (G : Geo E Q) (x : Geo.Num E Q) (hx : x.WinOne G) (h01 : ∀ e, x.chi e = 0 ∨ x.chi e = 1) (C : Finset E → ℝ) :
    ∑ t : Finset E × Finset E × Finset Q, (if G.IsStr t then G.Theta x t * C t.1 else 0) = C (G.EE.filter fun e => x.chi e = 0) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ V : Finset E, (∑ y : Finset E × Finset Q, if G.IsStr (V, y) then G.Theta x (V, y) * C V else 0) =
      if V ⊆ G.EE then ((∏ e ∈ V, (1 - x.chi e)) * ∏ e ∈ G.EE \ V, x.chi e) * C V else 0 := by
    intro V
    rw [Fintype.sum_prod_type]
    by_cases hV : V ⊆ G.EE
    · rw [if_pos hV, ← ThP.inner_sum_one G x hx V hV, sum_mul]
      refine sum_congr rfl fun L _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun D _ => ?_
      split_ifs
      · rfl
      · rw [zero_mul]
    · rw [if_neg hV]
      refine sum_eq_zero fun L _ => sum_eq_zero fun D _ => ?_
      rw [if_neg (show ¬ G.IsStr (V, L, D) from fun h => hV h.1)]
  rw [sum_congr rfl fun V _ => h1 V, sum_eq_single (G.EE.filter fun e => x.chi e = 0)]
  · rw [if_pos (filter_subset _ _)]
    have h2 : ∏ e ∈ G.EE.filter (fun e => x.chi e = 0), (1 - x.chi e) = 1 := prod_eq_one fun e he => by rw [(mem_filter.1 he).2, sub_zero]
    have h3 : ∏ e ∈ G.EE \ G.EE.filter (fun e => x.chi e = 0), x.chi e = 1 := prod_eq_one fun e he => by
      obtain ⟨a, b⟩ := mem_sdiff.1 he
      exact (h01 e).resolve_left fun h => b (mem_filter.2 ⟨a, h⟩)
    rw [h2, h3, one_mul, one_mul]
  · intro V _ hne
    split_ifs with hV
    · have h4 : (∏ e ∈ V, (1 - x.chi e)) * ∏ e ∈ G.EE \ V, x.chi e = 0 := by
        by_contra h
        have ha := left_ne_zero_of_mul h
        have hb := right_ne_zero_of_mul h
        refine hne (Subset.antisymm (fun e he => mem_filter.2 ⟨hV he, (h01 e).resolve_right fun h1 => prod_ne_zero_iff.1 ha e he (by rw [h1, sub_self])⟩) fun e he => ?_)
        by_contra h'
        exact prod_ne_zero_iff.1 hb e (mem_sdiff.2 ⟨(mem_filter.1 he).1, h'⟩) (mem_filter.1 he).2
      rw [h4, zero_mul]
    · rfl
  · intro h; exact absurd (mem_univ _) h

end Theta

/-! ## the numbers of a step -/

section Step

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (h : ℕ)

/-- the laws of the centre at the height `h` in the form that is used here. -/
structure Law [LamR] : Prop where
  rgl : ∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)) y₀, P.p.Rgl h (P.s h) P.c₇ (gY lam y) y₀ ↔ P.p.Rgl h (P.s h) P.c₇ y y₀
  zc : ∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)) x, P.p.zc h (P.s h) P.c₇ (gY lam y) x = (lam (bl (n := side M h) x) : ℂ) * P.p.zc h (P.s h) P.c₇ y x
  tc : ∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)) b, P.p.tc h (P.s h) P.c₇ (gY lam y) b = P.p.tc h (P.s h) P.c₇ y b
  mz : ∀ x, Measurable fun y => P.p.zc h (P.s h) P.c₇ y x
  mt : ∀ b, Measurable fun y => P.p.tc h (P.s h) P.c₇ y b
  mr : ∀ y₀, MeasurableSet {y | P.p.Rgl h (P.s h) P.c₇ y y₀}

variable {P h}

theorem winL_gY [LamR] (L : Law P h) (t : ℝ) (lam : Si (5 * side M h) → Circle) (mu : Si (side M h) → Circle) (hl : ∀ y, lam (corner y) = mu y) (Y : Yy (5 * side M h)) (Y' : Yy (side M h)) (x : Si (side M (h + 1))) :
    P.winL h t (gY (m := 5 * side M h) lam Y) (gY mu Y') x = P.winL h t Y Y' x := by
  unfold RPar.winL
  simp only [L.rgl, labLe_gY P h t lam mu hl Y Y' (gY mu Y') (L.zc mu Y') (L.tc mu Y') x]

theorem ms_winL [LamR] (L : Law P h) (t : ℝ) (x : Si (side M (h + 1))) : Measurable fun p : Yy (5 * side M h) × Yy (side M h) => P.winL h t p.1 p.2 x := by
  unfold RPar.winL
  refine Measurable.ite ?_ measurable_const measurable_const
  exact ((L.mr _).preimage measurable_snd).inter (measurableSet_setOf.2 (ms_labLe P h L.mz L.mt t x))

theorem winL_01 [LamR] (t : ℝ) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (x : Si (side M (h + 1))) : 0 ≤ P.winL h t Y Y' x ∧ P.winL h t Y Y' x ≤ 1 := by
  unfold RPar.winL; split_ifs <;> norm_num

theorem winL_mono [LamR] {t t' : ℝ} (htt : t ≤ t') (he : 0 ≤ P.p.eh (h + 1)) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (x : Si (side M (h + 1))) : P.winL h t Y Y' x ≤ P.winL h t' Y Y' x := by
  unfold RPar.winL
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, labLe_mono P h htt he h1.2⟩ h2
  · exact zero_le_one
  · exact le_rfl

/-- the numbers `w`, `s` lie between 0 and 1. -/
theorem num_ws [LamR] {K : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1)) (chi : El (side M h) → ℝ) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (W' : Finset (El (side M h)) → ℝ) (V : Finset (El (side M h))) (q : (g.p h).Q) :
    0 ≤ (P.numS K h chi Y Y' W').s V q ∧ (P.numS K h chi Y Y' W').s V q ≤ (P.numS K h chi Y Y' W').w V q ∧ (P.numS K h chi Y Y' W').w V q ≤ 1 := by
  refine ⟨prod_nonneg fun x _ => (winL_01 _ _ _ _).1, ?_, ?_⟩
  · refine Finset.prod_le_prod₀ (fun x _ => (winL_01 _ _ _ _).1) fun x _ => winL_mono ?_ he Y Y' x
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp
  · exact Finset.prod_le_one₀ (fun x _ => (winL_01 _ _ _ _).1) fun x _ => (winL_01 _ _ _ _).2

theorem chiS_01 (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ) (e : El (side M h)) : P.chiS h Y ψ e = 0 ∨ P.chiS h Y ψ e = 1 := by
  unfold RPar.chiS; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem chiS_gY (lam : Si (5 * side M h) → Circle) (mu : Si (side M h) → Circle) (hl : ∀ y, lam (corner y) = mu y) (Y : Yy (5 * side M h)) (Y' : Yy (side M h)) :
    P.chiS h (gY (m := 5 * side M h) lam Y) (gY mu Y').1 = P.chiS h Y Y'.1 := by
  funext e
  unfold RPar.chiS
  have h1 : P.p.cnd h (P.pk (h + 1)) (gY (m := 5 * side M h) lam Y) (gY mu Y').1 e ↔ P.p.cnd h (P.pk (h + 1)) Y Y'.1 e := cnd_gY P h _ lam mu hl Y Y'.1 e
  simp only [h1]

theorem ms_chiS (e : El (side M h)) : Measurable fun p : Yy (5 * side M h) × Yy (side M h) => P.chiS h p.1 p.2.1 e := by
  unfold RPar.chiS
  exact Measurable.ite (ms_cnd P h _ e) measurable_const measurable_const

/-- the numbers of a step under a pair of gauge functions. -/
theorem numS_gY [LamR] (L : Law P h) (K : ℝ) (chi : El (side M h) → ℝ) (W' : Finset (El (side M h)) → ℝ) (lam : Si (5 * side M h) → Circle) (mu : Si (side M h) → Circle) (hl : ∀ y, lam (corner y) = mu y) (Y : Yy (5 * side M h)) (Y' : Yy (side M h)) :
    P.numS K h chi (gY (m := 5 * side M h) lam Y) (gY mu Y') W' = P.numS K h chi Y Y' W' := by
  have hE : ∀ a b : Geo.Num (El (side M h)) (g.p h).Q, a.chi = b.chi → a.w = b.w → a.s = b.s → a.W' = b.W' → a = b := by
    rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h1 h2 h3 h4
    cases h1; cases h2; cases h3; cases h4; rfl
  exact hE _ _ rfl (funext fun _ => funext fun _ => prod_congr rfl fun x _ => winL_gY L _ lam mu hl Y Y' x) (funext fun _ => funext fun _ => prod_congr rfl fun x _ => winL_gY L _ lam mu hl Y Y' x) rfl

/-- the factor of a structure under a pair of gauge functions. -/
theorem thS_gY [LamR] (L : Law P h) (K : ℝ) (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (lam : Si (5 * side M h) → Circle) (mu : Si (side M h) → Circle) (hl : ∀ y, lam (corner y) = mu y) (Y : Yy (5 * side M h)) (Y' : Yy (side M h)) :
    P.thS K h Rm Dp t (gY (m := 5 * side M h) lam Y) (gY mu Y') = P.thS K h Rm Dp t Y Y' := by
  unfold RPar.thS
  rw [chiS_gY lam mu hl Y Y', numS_gY L K _ _ lam mu hl Y Y']
  have h1 : ∀ e, P.cdc (h + 1) (2 * K * P.pk (h + 2)) (gY (m := 5 * side M h) lam Y) e ↔ P.cdc (h + 1) (2 * K * P.pk (h + 2)) Y e := fun e => cdc_gY P (h + 1) _ lam Y e
  simp only [h1]

theorem gY_one {m : ℕ} (Y : Yy m) : gY (fun _ => 1) Y = Y := by
  refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
  · show ((1 : Circle) : ℂ) * Y.1 x = Y.1 x
    rw [Circle.coe_one, one_mul]
  · show (1 : Circle) * Y.2 b * (1 : Circle)⁻¹ = Y.2 b
    rw [inv_one, mul_one, one_mul]

/-- **T2: the factors are admissible.** -/
theorem thS_fac [LamR] (L : Law P h) {K : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1)) (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) : Fac (n := side M h) (P.thS K h Rm Dp t) where
  meas := by
    unfold RPar.thS
    by_cases ht : ((g.p h).geo Rm).IsStr t
    · simp only [if_pos ht]
      refine Measurable.mul (ms_Theta _ _ t (fun e => ms_chiS e) (fun V q => ?_) (fun V q => ?_) fun _ => measurable_const) ?_
      · exact Finset.measurable_prod _ fun x _ => ms_winL L _ x
      · exact Finset.measurable_prod _ fun x _ => ms_winL L _ x
      · refine Measurable.ite (measurableSet_setOf.2 ?_) measurable_const measurable_const
        exact Measurable.forall fun e => Measurable.imp measurable_const (Measurable.imp measurable_const ((ms_cdc P (h + 1) _ e).comp measurable_fst))
    · simp only [if_neg ht]; exact measurable_const
  bdd := by
    refine ⟨1, fun Y Y' => ?_⟩
    unfold RPar.thS
    split_ifs with h1 h2
    · rw [mul_one]
      refine Theta_le _ _ (fun e => ?_) (fun V q => num_ws hK hp he _ Y Y' _ V q) (fun _ => ⟨zero_le_one, le_rfl⟩) t h1
      show 0 ≤ P.chiS h Y Y'.1 e ∧ P.chiS h Y Y'.1 e ≤ 1
      rcases chiS_01 (P := P) Y Y'.1 e with h3 | h3 <;> rw [h3] <;> norm_num
    · rw [mul_zero, abs_zero]; exact zero_le_one
    · rw [abs_zero]; exact zero_le_one
  block := fun Y' lam Y hl => by
    have h1 := thS_gY L K Rm Dp t lam (fun _ => 1) hl Y Y'
    rw [gY_one] at h1
    exact h1
  coarse := fun lam Y Y' => thS_gY L K Rm Dp t (fun x => lam (bl x)) lam (fun y => by rw [AvP.bl_corner]) Y Y'

end Step

/-! ## the true curvature and the principal curvature -/

section Curv

variable {n : ℕ} [NeZero n]

theorem curvC_arg {e : ℝ} (he : 0 < e) (u : Bo n → Circle) (m : Pl n → ℤ) (q : Pl n) : ∃ k : ℤ, e * curvC e u m q = Complex.arg (plaqU (cl u) q) + k * (2 * Real.pi) := by
  let c : Circle := u (q.1, q.2.1.1) * u (q.1 + ev n q.2.1.1, q.2.1.2) * (u (q.1 + ev n q.2.1.2, q.2.1.1))⁻¹ * (u (q.1, q.2.1.2))⁻¹
  have hc : plaqU (cl u) q = (c : ℂ) := by simp only [plaqU, cl, c, Circle.coe_mul, Circle.coe_inv]
  have h1 : Circle.exp (Complex.arg (u (q.1, q.2.1.1)) + Complex.arg (u (q.1 + ev n q.2.1.1, q.2.1.2)) - Complex.arg (u (q.1 + ev n q.2.1.2, q.2.1.1)) - Complex.arg (u (q.1, q.2.1.2))) = Circle.exp (Complex.arg c) := by
    rw [Circle.exp_sub, Circle.exp_sub, Circle.exp_add, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, div_eq_mul_inv, div_eq_mul_inv]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h1
  refine ⟨k + m q, ?_⟩
  have h2 : curvC e u m q = Complex.arg (u (q.1, q.2.1.1)) / e + Complex.arg (u (q.1 + ev n q.2.1.1, q.2.1.2)) / e - Complex.arg (u (q.1 + ev n q.2.1.2, q.2.1.1)) / e - Complex.arg (u (q.1, q.2.1.2)) / e + 2 * Real.pi / e * (m q : ℝ) := rfl
  rw [h2, hc]
  have h3 : e * (Complex.arg (u (q.1, q.2.1.1)) / e + Complex.arg (u (q.1 + ev n q.2.1.1, q.2.1.2)) / e - Complex.arg (u (q.1 + ev n q.2.1.2, q.2.1.1)) / e - Complex.arg (u (q.1, q.2.1.2)) / e + 2 * Real.pi / e * (m q : ℝ)) =
      (Complex.arg (u (q.1, q.2.1.1)) + Complex.arg (u (q.1 + ev n q.2.1.1, q.2.1.2)) - Complex.arg (u (q.1 + ev n q.2.1.2, q.2.1.1)) - Complex.arg (u (q.1, q.2.1.2))) + 2 * Real.pi * (m q : ℝ) := by field_simp
  rw [h3, hk]
  push_cast; ring

theorem abs_int_ge {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  have := Int.one_le_abs hk
  exact_mod_cast this

/-- the principal curvature is the smaller one. -/
theorem prin_le {e : ℝ} (he : 0 < e) (u : Bo n → Circle) (m : Pl n → ℤ) (q : Pl n) : |Complex.arg (plaqU (cl u) q)| / e ≤ |curvC e u m q| := by
  obtain ⟨k, hk⟩ := curvC_arg he u m q
  have hpi := Real.pi_pos
  have ha := Complex.abs_arg_le_pi (plaqU (cl u) q)
  rw [div_le_iff₀ he, mul_comm, ← abs_of_pos he, ← abs_mul, abs_of_pos he, hk]
  by_cases h0 : k = 0
  · rw [h0]; simp
  · have h1 := abs_int_ge h0
    have h2 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]; nlinarith
    have h3 : |(k : ℝ) * (2 * Real.pi)| ≤ |Complex.arg (plaqU (cl u) q) + k * (2 * Real.pi)| + |Complex.arg (plaqU (cl u) q)| := by
      have := abs_sub_le (Complex.arg (plaqU (cl u) q) + k * (2 * Real.pi)) 0 (Complex.arg (plaqU (cl u) q))
      simp only [sub_zero, zero_sub, abs_neg, add_sub_cancel_left] at this
      exact this
    linarith

/-- if the true curvature is less than `π/e` it is the principal one. -/
theorem prin_eq {e t : ℝ} (he : 0 < e) (ht : t * e < Real.pi) (u : Bo n → Circle) (m : Pl n → ℤ) (q : Pl n) (h : |curvC e u m q| ≤ t) : curvC e u m q = Complex.arg (plaqU (cl u) q) / e := by
  obtain ⟨k, hk⟩ := curvC_arg he u m q
  have hpi := Real.pi_pos
  have ha := Complex.abs_arg_le_pi (plaqU (cl u) q)
  have h0 : k = 0 := by
    by_contra h0
    have h1 := abs_int_ge h0
    have h2 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]; nlinarith
    have h3 : (k : ℝ) * (2 * Real.pi) = e * curvC e u m q - Complex.arg (plaqU (cl u) q) := by linarith
    have h4 : |(k : ℝ) * (2 * Real.pi)| ≤ e * |curvC e u m q| + |Complex.arg (plaqU (cl u) q)| := by
      rw [h3]
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos he]
    nlinarith
  rw [h0, Int.cast_zero, zero_mul, add_zero] at hk
  rw [← hk]; field_simp

end Curv

/-! ## the first step -/

section First

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

theorem chiZ_01 (Y : Yy (side M (h + 1))) (m : Pl (5 * side M h) → ℤ) (ψ : Si (side M h) → ℂ) (e : El (side M h)) : P.chiZ h Y m ψ e = 0 ∨ P.chiZ h Y m ψ e = 1 := by
  rcases e with x | y | b | q
  · exact chiS_01 _ _ _
  · exact chiS_01 _ _ _
  · exact chiS_01 _ _ _
  · show (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem chiZ_gY (lam : Si (5 * side M h) → Circle) (mu : Si (side M h) → Circle) (hl : ∀ y, lam (corner y) = mu y) (Y : Yy (5 * side M h)) (Y' : Yy (side M h)) (m m' : Pl (5 * side M h) → ℤ)
    (hm : curvC P.p.e₀ (guC lam Y.2) m' = curvC P.p.e₀ Y.2 m) : P.chiZ h (gY (m := 5 * side M h) lam Y) m' (gY mu Y').1 = P.chiZ h Y m Y'.1 := by
  have h1 := chiS_gY (P := P) lam mu hl Y Y'
  funext e
  rcases e with x | y | b | q
  · exact congrFun h1 _
  · exact congrFun h1 _
  · exact congrFun h1 _
  · show (if |curvC (n := 5 * side M h) P.p.e₀ (guC lam Y.2) m' q| ≤ P.pk (h + 1) then (1 : ℝ) else 0) = if |curvC (n := 5 * side M h) P.p.e₀ Y.2 m q| ≤ P.pk (h + 1) then 1 else 0
    rw [hm]

theorem ms_chiZ (m : Pl (5 * side M h) → ℤ) (e : El (side M h)) : Measurable fun p : Yy (5 * side M h) × Yy (side M h) => P.chiZ h p.1 m p.2.1 e := by
  rcases e with x | y | b | q
  · exact ms_chiS (P := P) _
  · exact ms_chiS (P := P) _
  · exact ms_chiS (P := P) _
  · have h1 : Measurable fun p : Yy (5 * side M h) × Yy (side M h) => curvC (n := 5 * side M h) P.p.e₀ p.1.2 m q := (measurable_pi_iff.1 (StP.meas_curvC P.p.e₀ m) q).comp measurable_fst
    exact Measurable.ite (measurableSet_le h1.abs measurable_const) measurable_const measurable_const

theorem lz_gY (lam : Si (5 * side M h) → Circle) (Y : Yy (5 * side M h)) (m m' : Pl (5 * side M h) → ℤ) (hm : curvC P.p.e₀ (guC lam Y.2) m' = curvC P.p.e₀ Y.2 m) (q : Pl (5 * side M h)) :
    P.lz h (gY (m := 5 * side M h) lam Y) m' q ↔ P.lz h Y m q := by
  show curvC (n := 5 * side M h) P.p.e₀ (guC lam Y.2) m' q = Complex.arg (plaqU (cl (m := 5 * side M h) (guC lam Y.2)) q) / P.p.e₀ ↔ curvC (n := 5 * side M h) P.p.e₀ Y.2 m q = Complex.arg (plaqU (cl (m := 5 * side M h) Y.2) q) / P.p.e₀
  rw [hm, plaq_gu]

theorem thZ_gY [LamR] (L : Law P h) (K : ℝ) (Rm : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (lam : Si (5 * side M h) → Circle) (mu : Si (side M h) → Circle) (hl : ∀ y, lam (corner y) = mu y) (Y : Yy (5 * side M h)) (Y' : Yy (side M h))
    (m m' : Cl (5 * side M h)) (hm : curvC P.p.e₀ (guC lam Y.2) m'.1 = curvC P.p.e₀ Y.2 m.1) : P.thZ K h Rm t (gY (m := 5 * side M h) lam Y) m' (gY mu Y') = P.thZ K h Rm t Y m Y' := by
  unfold RPar.thZ
  rw [chiZ_gY lam mu hl Y Y' m.1 m'.1 hm, numS_gY L K _ _ lam mu hl Y Y']
  simp only [lz_gY lam Y m.1 m'.1 hm]

theorem thZ_fac [LamR] (L : Law P h) {K : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1)) (σ : (Si (5 * side M h) → Circle) → Yy (5 * side M h) → Cl (5 * side M h) ≃ Cl (5 * side M h))
    (hσ : ∀ lam Y m, curvC P.p.e₀ (guC lam Y.2) (σ lam Y m).1 = curvC P.p.e₀ Y.2 m.1) (Rm : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) : FacZ σ (P.thZ K h Rm t) where
  meas := fun m => by
    unfold RPar.thZ
    by_cases ht : ((g.p h).geo Rm).IsStr t
    · simp only [if_pos ht]
      refine ms_Theta _ _ t (fun e => ms_chiZ m.1 e) (fun V q => ?_) (fun V q => ?_) fun V => ?_
      · exact Finset.measurable_prod _ fun x _ => ms_winL L _ x
      · exact Finset.measurable_prod _ fun x _ => ms_winL L _ x
      · refine Measurable.ite (measurableSet_setOf.2 ?_) measurable_const measurable_const
        refine Measurable.forall fun q => Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
        have h1 : Measurable fun p : Yy (5 * side M h) × Yy (side M h) => curvC (n := 5 * side M h) P.p.e₀ p.1.2 m.1 q := (measurable_pi_iff.1 (StP.meas_curvC P.p.e₀ m.1) q).comp measurable_fst
        have h2 : Measurable fun p : Yy (5 * side M h) × Yy (side M h) => Complex.arg (plaqU (cl (m := 5 * side M h) p.1.2) q) / P.p.e₀ := ((Complex.measurable_arg.comp (ms_plaq (n := 5 * side M h) q)).div_const _).comp measurable_fst
        exact measurableSet_setOf.1 (measurableSet_eq_fun h1 h2)
    · simp only [if_neg ht]; exact measurable_const
  bdd := by
    refine ⟨1, fun Y m Y' => ?_⟩
    unfold RPar.thZ
    split_ifs with h1
    · refine Theta_le _ _ (fun e => ?_) (fun V q => num_ws hK hp he _ Y Y' _ V q) (fun V => ?_) t h1
      · show 0 ≤ P.chiZ h Y m.1 Y'.1 e ∧ P.chiZ h Y m.1 Y'.1 e ≤ 1
        rcases chiZ_01 (P := P) Y m.1 Y'.1 e with h3 | h3 <;> rw [h3] <;> norm_num
      · show 0 ≤ (if _ then (1 : ℝ) else 0) ∧ (if _ then (1 : ℝ) else 0) ≤ 1
        split_ifs <;> norm_num
    · rw [abs_zero]; exact zero_le_one
  block := fun lam hl Y m Y' => by
    have h1 := thZ_gY L K Rm t lam (fun _ => 1) hl Y Y' m (σ lam Y m) (hσ lam Y m)
    rw [gY_one] at h1
    exact h1
  coarse := fun lam Y m Y' => thZ_gY L K Rm t (fun x => lam (bl x)) lam (fun y => by rw [AvP.bl_corner]) Y Y' m _ (hσ _ Y m)

end First

/-! ## cutoffs imply windows -/

section Win

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

theorem mem_flt {α : Type} {s : Finset α} {p : α → Prop} {_ : DecidablePred p} {a : α} : a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem mem_EE (Rm : Finset (Si (side M (h + 1)))) (e : El (side M h)) : e ∈ ((g.p h).geo Rm).EE ↔ Disjoint (ste e) Rm := by
  simp [Paving.geo]

theorem mem_dpV (Rm : Finset (Si (side M (h + 1)))) (V : Finset (El (side M h))) (y : Si (side M h)) :
    y ∈ dpV (g := g) h Rm V ↔ ∃ x : Si (side M (h + 1)), (g.p h).pav x ∈ ((g.p h).geo Rm).dil 1 (((g.p h).geo Rm).AA V) ∧ bl (n := side M h) x = y := by
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
    exact ⟨x, (mem_flt.1 hx).2, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact Finset.mem_image.2 ⟨x, mem_flt.2 ⟨Finset.mem_univ _, hx⟩, hxy⟩

/-- the elements near a block whose cube is not next to a removed cube or a violated element are not violated. -/
theorem near_hyp {s ρ : ℕ} (hP : PavM (g.p h) ρ) (hs : 5 * (s + 2) + 4 ≤ ρ) (Rm : Finset (Si (side M (h + 1)))) (V : Finset (El (side M h))) (y₀ : Si (side M h)) (r₀ : Offs)
    (hy : (g.p h).pav (pt y₀ r₀) ∉ ((g.p h).geo Rm).dil 1 (((g.p h).geo Rm).AA V)) (e : El (side M h)) (he : ∃ x ∈ ste e, ∃ r : Offs, NewLeanP5.dT x (pt y₀ r) ≤ 5 * (s + 2)) :
    e ∈ ((g.p h).geo Rm).EE ∧ e ∉ V := by
  obtain ⟨x', hx', r, hr⟩ := he
  have hq : (g.p h).pav (pt y₀ r₀) = (g.p h).pav (pt y₀ r) := (g.p h).blk _ _ (by rw [AvP.bl_pt, AvP.bl_pt])
  rw [hq] at hy
  have key : ∀ x'' : Si (5 * side M h), NewLeanP5.dT x'' (pt y₀ r) ≤ ρ → (g.p h).pav x'' ∉ ((g.p h).geo Rm).AA V := by
    intro x'' h1 h2
    refine hy ((ThP.mem_dil_succ _ 0 _ _).2 ⟨(g.p h).pav x'', h2, ?_⟩)
    rcases hP.far x'' (pt y₀ r) h1 with h3 | h3
    · exact Or.inl h3.symm
    · exact Or.inr h3
  constructor
  · refine (mem_EE Rm e).2 ?_
    by_contra hd
    obtain ⟨x'', h1, h2⟩ := not_disjoint_iff.1 hd
    refine key x'' ?_ (mem_union_left _ (mem_image_of_mem _ h2))
    have h3 : NewLeanP5.dT x'' x' ≤ 4 := by
      rcases ste_near e x'' x' h1 hx' with h4 | h4
      · have := GeP.dT_up x'' x'
        rw [h4, SbP.dT_self] at this
        omega
      · omega
    have h5 := GeP.dT_tri x'' x' (pt y₀ r)
    omega
  · intro hV
    refine key x' (by omega) (mem_union_right _ (mem_biUnion.2 ⟨e, hV, mem_image_of_mem _ hx'⟩))

/-- the conclusion of `CutWin` at the height `h`. -/
def Cut [LamR] (P : RPar g) (h : ℕ) (Cw : ℝ) : Prop := ∀ (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ) (y₀ : Si (side M h)),
  (∀ e : El (side M h), (∃ x ∈ ste e, ∃ r : Offs, NewLeanP5.dT x (pt y₀ r) ≤ 5 * (P.s h + 2)) → P.p.cnd h (P.pk (h + 1)) Y ψ e) →
    let Y' : Yy (side M h) := (ψ, avuC (n := side M h) Y.2)
    P.p.Rgl h (P.s h) P.c₇ Y' y₀ ∧ (∀ x, bl (n := side M h) x = y₀ → P.p.labLe h (P.s h) P.c₇ (Cw * P.pk (h + 1)) Y Y' x) ∧
    (∀ y, NewLeanP5.dT y y₀ ≤ 1 → P.p.cndX h (Cw * P.pk (h + 1)) Y' y) ∧ (∀ b : Bo (side M h), NewLeanP5.dT b.1 y₀ ≤ 1 → NewLeanP5.dT (b.1 + ev _ b.2) y₀ ≤ 1 → cndB (Cw * P.pk (h + 1)) Y' b) ∧
    ∀ q : Pl (side M h), (∀ i j : Fin 2, NewLeanP5.dT (q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2) y₀ ≤ 1) → cndP (P.p.eh h) (Cw * P.pk (h + 1)) Y' q

/-- **the windows are 1** where the cutoffs of the not violated elements do not vanish. -/
theorem winOne [LamR] {Cw K : ℝ} (hc : Cut P h Cw) (hP : PavM (g.p h) (P.rh (h + 1))) (hs : 5 * (P.s h + 2) + 4 ≤ P.rh (h + 1)) (hK : Cw ≤ K) (hK1 : 1 ≤ K) (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1))
    (Rm : Finset (Si (side M (h + 1)))) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ) (chi : El (side M h) → ℝ) (hchi : ∀ e, chi e ≠ 0 → P.p.cnd h (P.pk (h + 1)) Y ψ e) (W0 : Finset (El (side M h)) → ℝ)
    (hW0 : ∀ V ⊆ ((g.p h).geo Rm).EE, ∏ e ∈ ((g.p h).geo Rm).EE \ V, chi e ≠ 0 → W0 V = 1) :
    (P.numS K h chi Y (ψ, avuC (n := side M h) Y.2) fun V => W0 V * P.omW K h (dpV (g := g) h Rm V) (ψ, avuC (n := side M h) Y.2)).WinOne ((g.p h).geo Rm) := by
  intro V hV hne
  have hcn : ∀ y₀ r₀, (g.p h).pav (pt y₀ r₀) ∉ ((g.p h).geo Rm).dil 1 (((g.p h).geo Rm).AA V) →
      ∀ e : El (side M h), (∃ x ∈ ste e, ∃ r : Offs, NewLeanP5.dT x (pt y₀ r) ≤ 5 * (P.s h + 2)) → P.p.cnd h (P.pk (h + 1)) Y ψ e := by
    intro y₀ r₀ hy e he'
    obtain ⟨a1, a2⟩ := near_hyp hP hs Rm V y₀ r₀ hy e he'
    exact hchi e (prod_ne_zero_iff.1 hne e (mem_sdiff.2 ⟨a1, a2⟩))
  have hCw : Cw * P.pk (h + 1) ≤ 2 * K * P.pk (h + 1) := mul_le_mul_of_nonneg_right (by linarith) hp
  have hCw2 : Cw * P.pk (h + 1) ≤ K ^ 2 * P.pk (h + 1) := mul_le_mul_of_nonneg_right (by nlinarith) hp
  constructor
  · intro q hq
    refine prod_eq_one fun x hx => ?_
    have hx' : (g.p h).pav x = q := (mem_filter.1 hx).2
    have h1 : (g.p h).pav (pt (bl (n := side M h) x) (off (n := side M h) x)) ∉ ((g.p h).geo Rm).dil 1 (((g.p h).geo Rm).AA V) := by
      rw [AvP.pt_bl_off, hx']
      exact fun h' => hq (ThP.dil_le _ (by norm_num) _ h')
    obtain ⟨b1, b2, _⟩ := hc Y ψ (bl (n := side M h) x) (hcn _ _ h1)
    unfold RPar.winL
    rw [if_pos ⟨b1, labLe_mono P h hCw2 he (b2 x rfl)⟩]
  · have hW : P.omW K h (dpV (g := g) h Rm V) (ψ, avuC (n := side M h) Y.2) = 1 := by
      unfold RPar.omW
      rw [if_pos]
      intro e hd
      have hy : ∀ y₀ ∈ crn e, ∀ r₀ : Offs, (g.p h).pav (pt y₀ r₀) ∉ ((g.p h).geo Rm).dil 1 (((g.p h).geo Rm).AA V) := by
        intro y₀ hy₀ r₀ h'
        exact disjoint_left.1 hd hy₀ ((mem_dpV Rm V y₀).2 ⟨pt y₀ r₀, h', AvP.bl_pt _ _⟩)
      refine cdc_mono P h hCw ?_
      have hr₀ : Offs := fun _ => 0
      rcases e with x | b | q
      · obtain ⟨_, _, b3, _⟩ := hc Y ψ x (hcn _ hr₀ (hy x (mem_singleton_self x) _))
        exact b3 x (by rw [SbP.dT_self]; exact Nat.zero_le _)
      · obtain ⟨_, _, _, b4, _⟩ := hc Y ψ b.1 (hcn _ hr₀ (hy b.1 (mem_insert_self _ _) _))
        refine b4 b (by rw [SbP.dT_self]; exact Nat.zero_le _) (dT_le_one _ _ fun i => ?_)
        rw [Pi.add_apply, ev_apply]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · left; rw [add_zero]
      · obtain ⟨_, _, _, _, b5⟩ := hc Y ψ q.1 (hcn _ hr₀ (hy q.1 (mem_insert_self _ _) _))
        refine b5 q fun i j => dT_le_one _ _ fun a => ?_
        have hne' : q.2.1.1 ≠ q.2.1.2 := ne_of_lt q.2.2
        rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ev_apply, ev_apply]
        by_cases h1 : a = q.2.1.1
        · have h2 : a ≠ q.2.1.2 := fun h => hne' (h1.symm.trans h)
          rw [if_pos h1, if_neg h2]
          fin_cases i
          · left; simp
          · right; right; simp
        · rw [if_neg h1]
          by_cases h2 : a = q.2.1.2
          · rw [if_pos h2]
            fin_cases j
            · left; simp
            · right; right; simp
          · rw [if_neg h2]; left; simp
    show W0 V * _ = 1
    rw [hW, hW0 V hV hne, one_mul]

end Win

/-! ## the sums -/

section Sums

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

theorem ste_toE {n : ℕ} [NeZero n] (e : EC (5 * n)) : ste (toE e) = crn e := by
  rcases e with x | b | q <;> rfl

theorem cnd_toE (t : ℝ) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ) (e : EC (side M (h + 1))) : P.p.cnd h t Y ψ (toE (n := side M h) e) ↔ P.cdc (h + 1) t Y e := by
  rcases e with x | b | q <;> exact Iff.rfl

/-- **T3: the sum over the structures of a step** is the window left by the step before. -/
theorem sum_step [LamR] {Cw K : ℝ} (hc : Cut P h Cw) (hP : PavM (g.p h) (P.rh (h + 1))) (hs : 5 * (P.s h + 2) + 4 ≤ P.rh (h + 1)) (hK : Cw ≤ K) (hK1 : 1 ≤ K) (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1)) (hpp : P.pk (h + 1) ≤ P.pk (h + 2))
    (Rm Dp : Finset (Si (side M (h + 1)))) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ) :
    ∑ t : Trip (g.p h), P.thS K h Rm Dp t Y (ψ, avuC (n := side M h) Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC (n := side M h) Y.2) = P.omW K (h + 1) Dp Y := by
  have hchi : ∀ e, P.chiS h Y ψ e ≠ 0 → P.p.cnd h (P.pk (h + 1)) Y ψ e := by
    intro e h1
    by_contra h2
    exact h1 (if_neg h2)
  have hw := winOne hc hP hs hK hK1 hp he Rm Y ψ (P.chiS h Y ψ) hchi (fun _ => 1) fun _ _ _ => rfl
  let C : Finset (El (side M h)) → ℝ := fun V => if ∀ e : EC (side M (h + 1)), Disjoint (crn e) Dp → (¬ Disjoint (crn e) Rm ∨ toE (n := side M h) e ∈ V) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) Y e then 1 else 0
  have h3 := sum_sel ((g.p h).geo Rm) _ hw (fun e => chiS_01 (P := P) Y ψ e) C
  have h4 : ∀ t : Trip (g.p h), P.thS K h Rm Dp t Y (ψ, avuC (n := side M h) Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC (n := side M h) Y.2) =
      if ((g.p h).geo Rm).IsStr t then ((g.p h).geo Rm).Theta (P.numS K h (P.chiS h Y ψ) Y (ψ, avuC (n := side M h) Y.2) fun V => (fun _ => (1 : ℝ)) V * P.omW K h (dpV (g := g) h Rm V) (ψ, avuC (n := side M h) Y.2)) t * C t.1 else 0 := by
    intro t
    unfold RPar.thS
    by_cases h5 : ((g.p h).geo Rm).IsStr t
    · rw [if_pos h5, if_pos h5]
      have h6 := Theta_W ((g.p h).geo Rm) (P.chiS h Y ψ) (P.numS K h (P.chiS h Y ψ) Y (ψ, avuC (n := side M h) Y.2) fun _ => 1).w (P.numS K h (P.chiS h Y ψ) Y (ψ, avuC (n := side M h) Y.2) fun _ => 1).s (fun _ => 1) (fun V => P.omW K h (dpV (g := g) h Rm V) (ψ, avuC (n := side M h) Y.2)) t
      have h7 : ((g.p h).geo Rm).Theta (P.numS K h (P.chiS h Y ψ) Y (ψ, avuC (n := side M h) Y.2) fun V => (fun _ => (1 : ℝ)) V * P.omW K h (dpV (g := g) h Rm V) (ψ, avuC (n := side M h) Y.2)) t =
          ((g.p h).geo Rm).Theta (P.numS K h (P.chiS h Y ψ) Y (ψ, avuC (n := side M h) Y.2) fun _ => 1) t * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC (n := side M h) Y.2) := h6
      rw [h7]
      show _ * C t.1 * _ = _ * _ * C t.1
      ring
    · rw [if_neg h5, if_neg h5, zero_mul]
  rw [sum_congr rfl fun t _ => h4 t]
  refine h3.trans ?_
  show (if _ then (1 : ℝ) else 0) = if _ then (1 : ℝ) else 0
  refine if_congr ⟨fun H e hd => ?_, fun H e hd _ => H e hd⟩ rfl rfl
  by_cases h5 : Disjoint (crn e) Rm
  · by_cases h6 : P.chiS h Y ψ (toE (n := side M h) e) = 0
    · refine H e hd (Or.inr (mem_flt.2 ⟨(mem_EE Rm _).2 ?_, h6⟩))
      exact (ste_toE (n := side M h) e).symm ▸ h5
    · have h7 := (cnd_toE (P := P) _ Y ψ e).1 (hchi _ h6)
      refine cdc_mono P (h + 1) ?_ h7
      nlinarith
  · exact H e hd (Or.inl h5)

/-- **T3 for the first step**: the sum is 1. -/
theorem sum_first [LamR] {Cw K : ℝ} (hc : Cut P h Cw) (hP : PavM (g.p h) (P.rh (h + 1))) (hs : 5 * (P.s h + 2) + 4 ≤ P.rh (h + 1)) (hK : Cw ≤ K) (hK1 : 1 ≤ K) (hp : 0 ≤ P.pk (h + 1)) (he₀ : 0 < P.p.e₀) (hee : P.p.eh (h + 1) = P.p.e₀) (hpi : P.pk (h + 1) * P.p.e₀ < Real.pi)
    (Rm : Finset (Si (side M (h + 1)))) (Y : Yy (5 * side M h)) (m : Cl (5 * side M h)) (ψ : Si (side M h) → ℂ) :
    ∑ t : Trip (g.p h), P.thZ K h Rm t Y m (ψ, avuC Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC Y.2) = 1 := by
  have hchi : ∀ e, P.chiZ h Y m.1 ψ e ≠ 0 → P.p.cnd h (P.pk (h + 1)) Y ψ e := by
    intro e h1
    rcases e with x | y | b | q
    · by_contra h2; exact h1 (if_neg h2)
    · by_contra h2; exact h1 (if_neg h2)
    · by_contra h2; exact h1 (if_neg h2)
    · have h2 : |curvC (n := 5 * side M h) P.p.e₀ Y.2 m.1 q| ≤ P.pk (h + 1) := by
        by_contra h2; exact h1 (if_neg h2)
      show |Complex.arg (plaqU (cl (m := 5 * side M h) Y.2) q)| / P.p.eh (h + 1) ≤ P.pk (h + 1)
      rw [hee]
      exact (prin_le he₀ Y.2 m.1 q).trans h2
  let W0 : Finset (El (side M h)) → ℝ := fun V => if ∀ q : Pl (5 * side M h), (Sum.inr (Sum.inr (Sum.inr q)) : El (side M h)) ∈ ((g.p h).geo Rm).EE → (Sum.inr (Sum.inr (Sum.inr q)) : El (side M h)) ∉ V → P.lz h Y m.1 q then 1 else 0
  have hW0 : ∀ V ⊆ ((g.p h).geo Rm).EE, ∏ e ∈ ((g.p h).geo Rm).EE \ V, P.chiZ h Y m.1 ψ e ≠ 0 → W0 V = 1 := by
    intro V _ hne
    refine if_pos fun q h1 h2 => ?_
    have h3 : P.chiZ h Y m.1 ψ (Sum.inr (Sum.inr (Sum.inr q))) ≠ 0 := prod_ne_zero_iff.1 hne _ (mem_sdiff.2 ⟨h1, h2⟩)
    have h4 : |curvC (n := 5 * side M h) P.p.e₀ Y.2 m.1 q| ≤ P.pk (h + 1) := by
      by_contra h4; exact h3 (if_neg h4)
    exact prin_eq he₀ hpi Y.2 m.1 q h4
  have hw := winOne hc hP hs hK hK1 hp (by rw [hee]; exact he₀.le) Rm Y ψ (P.chiZ h Y m.1 ψ) hchi W0 hW0
  have h3 := sum_sel ((g.p h).geo Rm) _ hw (fun e => chiZ_01 (P := P) Y m.1 ψ e) fun _ => 1
  have h4 : ∀ t : Trip (g.p h), P.thZ K h Rm t Y m (ψ, avuC Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC Y.2) =
      if ((g.p h).geo Rm).IsStr t then ((g.p h).geo Rm).Theta (P.numS K h (P.chiZ h Y m.1 ψ) Y (ψ, avuC (n := side M h) Y.2) fun V => W0 V * P.omW K h (dpV (g := g) h Rm V) (ψ, avuC (n := side M h) Y.2)) t * 1 else 0 := by
    intro t
    unfold RPar.thZ
    split_ifs with h5
    · rw [mul_one]
      exact (Theta_W ((g.p h).geo Rm) (P.chiZ h Y m.1 ψ) (P.numS K h (P.chiZ h Y m.1 ψ) Y (ψ, avuC (n := side M h) Y.2) fun _ => 1).w (P.numS K h (P.chiZ h Y m.1 ψ) Y (ψ, avuC (n := side M h) Y.2) fun _ => 1).s W0 (fun V => P.omW K h (dpV (g := g) h Rm V) (ψ, avuC (n := side M h) Y.2)) t).symm
    · rw [zero_mul]
  rw [sum_congr rfl fun t _ => h4 t]
  exact h3

end Sums

/-! ## the constants -/

section Const

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η : ℝ}

theorem eh_pos (H : P.Good A K cR η) (i : ℕ) : 0 < P.p.eh i := by have := H.e_pos; unfold Par.eh; positivity
theorem eh_exp (H : P.Good A K cR η) (i : ℕ) : P.p.eh i = Real.exp (-P.LL i) := by unfold RPar.LL; rw [neg_neg, Real.exp_log (eh_pos H i)]
theorem LL_one (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) {i : ℕ} (hi : i ≤ g.N) : 1 ≤ P.LL i := le_trans (by rw [le_div_iff₀ h0]; linarith) (H.L_large i hi)

theorem LL_mono (H : P.Good A K cR η) (i : ℕ) : P.LL i ≤ P.LL (i + 1) := by
  have b1 : P.p.eh (i + 1) ≤ P.p.eh i := by
    unfold Par.eh
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) (by omega)) H.e_pos.le
  unfold RPar.LL
  exact neg_le_neg (Real.log_le_log (eh_pos H (i + 1)) b1)

theorem sq_small (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) {i : ℕ} (hi : i ≤ g.N) {m : ℕ} (hm : m ≤ 100) : P.LL i ^ m * Real.sqrt (P.p.eh i) ≤ η := by
  have hL := LL_one H h0 h1 hi
  have hs : Real.sqrt (P.p.eh i) = Real.exp (-(P.LL i / 2)) := by
    rw [eh_exp H i, show Real.exp (-P.LL i) = Real.exp (-(P.LL i / 2)) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hs]
  refine le_trans ?_ (H.small i hi)
  exact mul_le_mul (pow_le_pow_right₀ hL hm) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)

theorem e_small (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) {i : ℕ} (hi : i ≤ g.N) {m : ℕ} (hm : m ≤ 100) : P.LL i ^ m * P.p.eh i ≤ η := by
  have hL := LL_one H h0 h1 hi
  rw [eh_exp H i]
  refine le_trans ?_ (H.small i hi)
  exact mul_le_mul (pow_le_pow_right₀ hL hm) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)

/-- everything that is needed at one height. -/
theorem step_ok (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) (hK : 100 ≤ K) (hcR : 0 < cR) (hKc : K * cR ≤ A.k.c₂) (hη2 : η ≤ A.k.c₂) {cw : ℝ} (hcw : 0 < cw) (hηw : η ≤ cw * cR) {h : ℕ} (hh : h < g.N) :
    P.p.CenOK A.δ A.Mc A.k h (P.s h) P.c₇ ∧ 1 ≤ P.pk (h + 1) ∧ ((P.s h : ℝ) + 1) * Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1) ≤ cw * P.c₇ ∧ Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1) ^ 2 ≤ 1 ∧ P.p.xh h ≤ cw * P.c₇ ∧ 5 * (P.s h + 2) + 4 ≤ P.rh (h + 1) := by
  have hL := LL_one H h0 h1 (show h + 1 ≤ g.N by omega)
  have hrl := H.rh_low (h + 1) (by omega) (by omega)
  have hru := H.rh_up (h + 1) (by omega) (by omega)
  have hr100 : 100 ≤ P.rh (h + 1) := by
    have : (100 : ℝ) ≤ P.rh (h + 1) := le_trans (by nlinarith) hrl
    exact_mod_cast this
  have hs := H.s_eq h
  have hsd := (H.side_le (h + 1) (by omega)).2
  have hside : side M (h + 1) = 5 * side M h := rfl
  have hK0 : 0 < K := by linarith
  have hxh : P.p.xh h ≤ η := by
    refine le_trans ?_ H.x_le
    unfold Par.xh
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) H.x_pos.le
  have hcc : η ≤ cw * P.c₇ := by
    rw [H.c₇_eq]
    refine hηw.trans (mul_le_mul_of_nonneg_left ?_ hcw.le)
    nlinarith
  refine ⟨⟨H.hδ, H.hMc, H.hc₀, H.e_pos, H.x_pos.le, hxh.trans hη2, H.div, by omega, by omega, by rw [H.c₇_eq]; positivity, by rw [H.c₇_eq]; exact hKc⟩, one_le_pow₀ hL, ?_, ?_, hxh.trans hcc, by omega⟩
  · have h2 : ((P.s h : ℝ) + 1) ≤ K / 5 * P.LL (h + 1) := by
      have h3 : 10 * (P.s h + 1) ≤ P.rh (h + 1) := by omega
      have h4 : (10 : ℝ) * ((P.s h : ℝ) + 1) ≤ P.rh (h + 1) := by exact_mod_cast h3
      linarith
    have h5 := sq_small H h0 h1 (show h + 1 ≤ g.N by omega) (show 9 ≤ 100 by norm_num)
    have h6 : 0 ≤ Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1) := mul_nonneg (Real.sqrt_nonneg _) (by unfold RPar.pk; positivity)
    calc ((P.s h : ℝ) + 1) * Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1) = ((P.s h : ℝ) + 1) * (Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1)) := by ring
      _ ≤ (K / 5 * P.LL (h + 1)) * (Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1)) := mul_le_mul_of_nonneg_right h2 h6
      _ = K / 5 * (P.LL (h + 1) ^ 9 * Real.sqrt (P.p.eh (h + 1))) := by unfold RPar.pk; ring
      _ ≤ K / 5 * η := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ K * (cw * cR) := by nlinarith
      _ = cw * P.c₇ := by rw [H.c₇_eq]; ring
  · have h5 := sq_small H h0 h1 (show h + 1 ≤ g.N by omega) (show 16 ≤ 100 by norm_num)
    calc Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1) ^ 2 = P.LL (h + 1) ^ 16 * Real.sqrt (P.p.eh (h + 1)) := by unfold RPar.pk; ring
      _ ≤ 1 := h5.trans h1

end Const

end ScP

/-- **T1, T2, T3: the scheme of the steps.** -/
theorem schLaw [LamR] (hcut : CutWin) : SchLaw := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨Cc, _, HC⟩ := cenLaw δ Mc gM k hδ hMc h0 h1 F1 hol
  obtain ⟨Cw, cw, hCw, hcw, HW⟩ := hcut δ Mc gM k hδ hMc h0 h1 F1
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A hA e1 e2 _ e4 _ κ₁ ε _ _ => ⟨1, max 100 Cw, le_rfl, le_trans (by norm_num) (le_max_left _ _), fun K hK => ?_⟩⟩
  have hK1 : 100 ≤ K := (le_max_left _ _).trans hK
  have hK2 : Cw ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := by linarith
  have hk2 : 0 < A.k.c₂ := A.k.c₂_pos
  refine ⟨A.k.c₂ / K, by positivity, fun cR hcR hcR' => ⟨min (min 1 A.k.c₂) (cw * cR), by positivity, fun M κ _ g P hG => ?_⟩⟩
  have hη0 : 0 < min (min 1 A.k.c₂) (cw * cR) := by positivity
  have hη1 : min (min 1 A.k.c₂) (cw * cR) ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hKc : K * cR ≤ A.k.c₂ := by rw [le_div_iff₀ hK0] at hcR'; linarith
  have hst := fun h (hh : h < g.N) => ScP.step_ok hG hη0 hη1 hK1 hcR hKc ((min_le_left _ _).trans (min_le_right _ _)) hcw (min_le_right _ _) hh
  have hLaw : ∀ h, h < g.N → ScP.Law P h := by
    intro h hh
    have hcen := (hst h hh).1
    rw [e1, e2, e4] at hcen
    obtain ⟨a1, _, a3, a4, a5, _⟩ := HC M g.N h (P.s h) hh P.p P.c₇ hcen
    exact ⟨fun lam y => (a1 lam y).1, fun lam y => (a1 lam y).2.1, fun lam y => (a1 lam y).2.2, a3, a4, a5⟩
  have hCut : ∀ h, h < g.N → ScP.Cut P h Cw := by
    intro h hh
    obtain ⟨b1, b2, b3, b4, b5, _⟩ := hst h hh
    rw [e1, e2, e4] at b1
    exact HW M g.N h (P.s h) hh P.p P.c₇ (P.pk (h + 1)) b1 b2 b3 b4 b5
  have hpk : ∀ h, h < g.N → 0 ≤ P.pk (h + 1) := fun h hh => zero_le_one.trans (hst h hh).2.1
  have heh : ∀ i, 0 < P.p.eh i := ScP.eh_pos hG
  refine ⟨fun h hh Rm Dp t => ScP.thS_fac (hLaw h hh) (by linarith) (hpk h hh) (heh _).le Rm Dp t, fun i _ Dp => ScP.omW_ok P K i Dp, fun h hh Rm Dp Y ψ => ?_, fun h hh => ?_⟩
  · have hh' : h < g.N := by omega
    refine ScP.sum_step (hCut h hh') (hG.pav h hh') (hst h hh').2.2.2.2.2 hK2 (by linarith) (hpk h hh') (heh _).le ?_ Rm Dp Y ψ
    have hL := ScP.LL_one hG hη0 hη1 (show h + 1 ≤ g.N by omega)
    exact pow_le_pow_left₀ (by linarith) (ScP.LL_mono hG (h + 1)) 8
  · have hh' : h < g.N := by omega
    have he₀ := hG.e_pos
    have hee : P.p.eh (h + 1) = P.p.e₀ := by unfold Par.eh; rw [hh, Nat.sub_self, pow_zero, mul_one]
    have hpi : P.pk (h + 1) * P.p.e₀ < Real.pi := by
      have h2 := ScP.e_small hG hη0 hη1 (show h + 1 ≤ g.N by omega) (show 8 ≤ 100 by norm_num)
      rw [hee] at h2
      have h3 : P.pk (h + 1) * P.p.e₀ ≤ 1 := h2.trans hη1
      linarith [Real.pi_gt_three]
    refine ⟨⟨fun lam Y => Classical.choose (startGauge (5 * side M h) P.p.e₀ he₀ lam Y.2), fun lam Y m => Classical.choose_spec (startGauge (5 * side M h) P.p.e₀ he₀ lam Y.2) m, fun Rm t => ?_⟩, fun Rm Y m ψ => ?_⟩
    · exact ScP.thZ_fac (hLaw h hh') (by linarith) (hpk h hh') (heh _).le _ (fun lam Y m => Classical.choose_spec (startGauge (5 * side M h) P.p.e₀ he₀ lam Y.2) m) Rm t
    · exact ScP.sum_first (hCut h hh') (hG.pav h hh') (hst h hh').2.2.2.2.2 hK2 (by linarith) (hpk h hh') he₀ hee hpi Rm Y m ψ

end

end PaperLean

#print axioms PaperLean.schLaw
