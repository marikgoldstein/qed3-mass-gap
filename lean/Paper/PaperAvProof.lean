import PaperAv

/-!
# Proofs of the eleven statements of the module `PaperAv` (the averaging step)

`sideEq`, `blockEquiv`, `ptShift`, `covariant`, `avUnit`, `faceCorr`, `axialGauge`, `fibProp`, `kerMass`, `coarseCov`, `oneStep`.
The helper lemmas are in the namespace `PaperLean.AvP`.
-/

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PaperLean

namespace AvP

/-! ## arithmetic of blocks -/

theorem ev_same {m : ℕ} (μ : Fin 3) : ev m μ μ = 1 := by simp [ev, HiggsIF.unitVec]

theorem ev_ne {m : ℕ} {μ i : Fin 3} (h : i ≠ μ) : ev m μ i = 0 := by simp [ev, HiggsIF.unitVec, h]

theorem add_smul_ev {m : ℕ} (x : Si m) (j : ℕ) (μ i : Fin 3) : (x + j • ev m μ) i = x i + if i = μ then (j : ZMod m) else 0 := by
  by_cases h : i = μ
  · subst h; simp [ev_same]
  · simp [ev_ne h, h]

theorem pt_val {n : ℕ} [NeZero n] (y : Si n) (t : Offs) (i : Fin 3) : (pt y t i).val = 5 * (y i).val + (t i).val := by
  have h1 := ZMod.val_lt (y i)
  have h2 := (t i).isLt
  unfold pt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem bl_pt {n : ℕ} [NeZero n] (y : Si n) (t : Offs) : bl (pt y t) = y := by
  funext i
  have h2 := (t i).isLt
  unfold bl
  rw [pt_val, show (5 * (y i).val + (t i).val) / 5 = (y i).val by omega, ZMod.natCast_zmod_val]

theorem off_pt {n : ℕ} [NeZero n] (y : Si n) (t : Offs) : off (pt y t) = t := by
  funext i
  have h2 := (t i).isLt
  apply Fin.ext
  show (pt y t i).val % 5 = _
  rw [pt_val]; omega

theorem pt_bl_off {n : ℕ} [NeZero n] (x : Si (5 * n)) : pt (bl x) (off x) = x := by
  funext i
  have h1 := ZMod.val_lt (x i)
  unfold pt bl off
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  show (((5 * ((x i).val / 5) + (x i).val % 5 : ℕ)) : ZMod (5 * n)) = x i
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- `5 * val` of a class mod `n` is well defined mod `5 n`. -/
theorem five_val {n : ℕ} [NeZero n] (k : ℕ) : ((5 * ((k : ZMod n)).val : ℕ) : ZMod (5 * n)) = ((5 * k : ℕ) : ZMod (5 * n)) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.mul_left' 5 (Nat.mod_modEq k n)

theorem five_val_add_one {n : ℕ} [NeZero n] (a : ZMod n) :
    ((5 * (a + 1).val : ℕ) : ZMod (5 * n)) = ((5 * a.val + 5 : ℕ) : ZMod (5 * n)) := by
  have h : a + 1 = ((a.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, five_val]; congr 1

/-- a step inside a block. -/
theorem pt_step {n : ℕ} [NeZero n] (y : Si n) (t : Offs) (μ : Fin 3) (j : ℕ) (h : (t μ : ℕ) + j < 5) :
    pt y t + j • ev (5 * n) μ = pt y (Function.update t μ ⟨t μ + j, h⟩) := by
  funext i
  rw [add_smul_ev]
  by_cases hi : i = μ
  · subst hi; simp [pt, add_assoc]
  · simp [pt, hi]

/-- a step into the next block. -/
theorem pt_step' {n : ℕ} [NeZero n] (y : Si n) (t : Offs) (μ : Fin 3) (j : ℕ) (h5 : 5 ≤ (t μ : ℕ) + j) (h : (t μ : ℕ) + j - 5 < 5) :
    pt y t + j • ev (5 * n) μ = pt (y + ev n μ) (Function.update t μ ⟨t μ + j - 5, h⟩) := by
  funext i
  rw [add_smul_ev]
  by_cases hi : i = μ
  · subst hi
    have e1 : (y + ev n i) i = y i + 1 := by simp [ev_same]
    simp only [pt, ite_true, Function.update_self, e1]
    rw [Nat.cast_add (5 * (y i + 1).val), five_val_add_one, ← Nat.cast_add, ← Nat.cast_add]
    congr 1; omega
  · have e1 : (y + ev n μ) i = y i := by simp [ev_ne hi]
    simp [pt, hi, e1]

theorem pt_shift {n : ℕ} [NeZero n] (y : Si n) (t : Offs) (μ : Fin 3) : pt (y + ev n μ) t = pt y t + 5 • ev (5 * n) μ := by
  rw [pt_step' y t μ 5 (by omega) (by have := (t μ).isLt; omega)]
  congr 1
  funext i
  by_cases hi : i = μ
  · subst hi; simp
  · simp [hi]

theorem corner_shift {n : ℕ} [NeZero n] (y : Si n) (μ : Fin 3) : corner (y + ev n μ) = corner y + 5 • ev (5 * n) μ := pt_shift y _ μ

theorem bl_corner {n : ℕ} [NeZero n] (y : Si n) : bl (corner y) = y := bl_pt y _
theorem off_corner {n : ℕ} [NeZero n] (y : Si n) : off (corner y) = fun _ => 0 := off_pt y _

/-- the end of the third leg. -/
theorem corner_legs {n : ℕ} [NeZero n] (y : Si n) (t : Offs) :
    corner y + (t 2 : ℕ) • ev (5 * n) 2 + (t 1 : ℕ) • ev (5 * n) 1 + (t 0 : ℕ) • ev (5 * n) 0 = pt y t := by
  funext i
  rw [add_smul_ev, add_smul_ev, add_smul_ev]
  fin_cases i <;> simp [corner, pt]

theorem corner_leg2 {n : ℕ} [NeZero n] (y : Si n) (t : Offs) :
    corner y + (t 2 : ℕ) • ev (5 * n) 2 = pt y ![0, 0, t 2] := by
  funext i
  rw [add_smul_ev]
  fin_cases i <;> simp [corner, pt]

theorem corner_leg21 {n : ℕ} [NeZero n] (y : Si n) (t : Offs) :
    corner y + (t 2 : ℕ) • ev (5 * n) 2 + (t 1 : ℕ) • ev (5 * n) 1 = pt y ![0, t 1, t 2] := by
  funext i
  rw [add_smul_ev, add_smul_ev]
  fin_cases i <;> simp [corner, pt]

end AvP

theorem sideEq : SideEq := by
  intro M i
  induction i with
  | zero => simp [side]
  | succ i ih => rw [side, ih, pow_succ]; ring

theorem blockEquiv : BlockEquiv := fun _ _ => ⟨fun y t => ⟨AvP.bl_pt y t, AvP.off_pt y t⟩, AvP.pt_bl_off⟩

theorem ptShift : PtShift := by
  intro n _ y t μ
  refine ⟨AvP.pt_shift y t μ, fun h => ?_⟩
  have := AvP.pt_step y t μ 1 (by omega)
  rw [one_smul] at this
  exact this.symm

namespace AvP

/-! ## runs and transports under gauge transformations -/

theorem run_succ {m : ℕ} (u : Bo m → ℂ) (x : Si m) (μ : Fin 3) (s : ℕ) :
    run u x μ (s + 1) = run u x μ s * u (x + s • ev m μ, μ) := by simp [run, prod_range_succ]

theorem run_zero {m : ℕ} (u : Bo m → ℂ) (x : Si m) (μ : Fin 3) : run u x μ 0 = 1 := by simp [run]

theorem run_ne {m : ℕ} {u : Bo m → ℂ} (hu : ∀ b, u b ≠ 0) (x : Si m) (μ : Fin 3) (s : ℕ) : run u x μ s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => hu _

theorem trans_ne {n : ℕ} {u : Bo (5 * n) → ℂ} (hu : ∀ b, u b ≠ 0) (y : Si n) (t : Offs) : trans u y t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (run_ne hu _ _ _) (run_ne hu _ _ _)) (run_ne hu _ _ _)

theorem run_gu {m : ℕ} {lam : Si m → ℂ} (hl : ∀ x, lam x ≠ 0) (u : Bo m → ℂ) (x : Si m) (μ : Fin 3) (s : ℕ) :
    run (gu lam u) x μ s = lam x * run u x μ s * (lam (x + s • ev m μ))⁻¹ := by
  induction s with
  | zero => simp [run_zero, hl x]
  | succ s ih =>
    rw [run_succ, run_succ, ih]
    have h1 := hl (x + s • ev m μ)
    have e1 : x + s • ev m μ + ev m μ = x + (s + 1) • ev m μ := by rw [succ_nsmul, add_assoc]
    simp only [gu, e1]
    field_simp

theorem trans_gu {n : ℕ} [NeZero n] {lam : Si (5 * n) → ℂ} (hl : ∀ x, lam x ≠ 0) (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) :
    trans (gu lam u) y t = lam (corner y) * trans u y t * (lam (pt y t))⁻¹ := by
  unfold trans
  rw [run_gu hl, run_gu hl, run_gu hl, corner_legs]
  have h1 := hl (corner y + (t 2 : ℕ) • ev (5 * n) 2)
  have h2 := hl (corner y + (t 2 : ℕ) • ev (5 * n) 2 + (t 1 : ℕ) • ev (5 * n) 1)
  field_simp

theorem loop_gu {n : ℕ} [NeZero n] {lam : Si (5 * n) → ℂ} (hl : ∀ x, lam x ≠ 0) {u : Bo (5 * n) → ℂ} (hu : ∀ b, u b ≠ 0)
    (b : Bo n) (t : Offs) : loop (gu lam u) b t = loop u b t := by
  unfold loop
  rw [trans_gu hl, trans_gu hl, run_gu hl, run_gu hl, pt_shift, corner_shift]
  have h1 := hl (corner b.1)
  have h2 := hl (pt b.1 t)
  have h3 := hl (pt b.1 t + 5 • ev (5 * n) b.2)
  have h4 := hl (corner b.1 + 5 • ev (5 * n) b.2)
  have h5 := trans_ne hu (b.1 + ev n b.2) t
  have h6 := run_ne hu (corner b.1) b.2 5
  field_simp

theorem avu_gu {n : ℕ} [NeZero n] {lam : Si (5 * n) → ℂ} (hl : ∀ x, lam x ≠ 0) {u : Bo (5 * n) → ℂ} (hu : ∀ b, u b ≠ 0)
    (b : Bo n) : avu (gu lam u) b = lam (corner b.1) * avu u b * (lam (corner (b.1 + ev n b.2)))⁻¹ := by
  unfold avu
  simp only [loop_gu hl hu]
  rw [run_gu hl, corner_shift]
  ring

theorem avz_gu {n : ℕ} [NeZero n] {lam : Si (5 * n) → ℂ} (hl : ∀ x, lam x ≠ 0) (u : Bo (5 * n) → ℂ) (z : Si (5 * n) → ℂ)
    (y : Si n) : avz (gu lam u) (gz lam z) y = lam (corner y) * avz u z y := by
  have h : ∑ t : Offs, trans (gu lam u) y t * gz lam z (pt y t) = lam (corner y) * ∑ t : Offs, trans u y t * z (pt y t) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [trans_gu hl]
    have h2 := hl (pt y t)
    simp only [gz]
    field_simp
  unfold avz
  rw [h]; ring

/-! ## links of modulus 1 -/

theorem norm_run {m : ℕ} {u : Bo m → ℂ} (hu : ∀ b, ‖u b‖ = 1) (x : Si m) (μ : Fin 3) (s : ℕ) : ‖run u x μ s‖ = 1 := by
  simp [run, hu]

theorem norm_trans {n : ℕ} {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (y : Si n) (t : Offs) : ‖trans u y t‖ = 1 := by
  simp [trans, norm_run hu]

theorem norm_loop {n : ℕ} {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (b : Bo n) (t : Offs) : ‖loop u b t‖ = 1 := by
  simp [loop, norm_run hu, norm_trans hu]

theorem lnb_re {w : ℂ} (hw : ‖w‖ = 1) : (lnb w).re = 0 := by
  unfold lnb
  split_ifs
  · simp [hw]
  · simp [Complex.log_re, hw]

theorem norm_avu {n : ℕ} {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (b : Bo n) : ‖avu u b‖ = 1 := by
  unfold avu
  rw [norm_mul, norm_run hu, one_mul, Complex.norm_exp]
  have : ((1 / 125 : ℂ) * ∑ t : Offs, lnb (loop u b t)).re = 0 := by
    have e : (1 / 125 : ℂ) = ((1 / 125 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.re_ofReal_mul, Complex.re_sum, sum_eq_zero fun t _ => lnb_re (norm_loop hu b t), mul_zero]
  rw [this, Real.exp_zero]

theorem cl_norm {m : ℕ} (u : Bo m → Circle) (b : Bo m) : ‖cl u b‖ = 1 := Circle.norm_coe _
theorem cl_ne {m : ℕ} (u : Bo m → Circle) (b : Bo m) : cl u b ≠ 0 := Circle.coe_ne_zero _

theorem toC_coe {w : ℂ} (hw : ‖w‖ = 1) : (toC w : ℂ) = w := by
  have h : toC w = ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩ := dite_eq_left hw
  exact congrArg (fun c : Circle => (c : ℂ)) h

theorem avuC_coe {n : ℕ} (u : Bo (5 * n) → Circle) (b : Bo n) : (avuC u b : ℂ) = avu (cl u) b := toC_coe (norm_avu (cl_norm u) b)

/-! ## measurability -/

theorem meas_run {m : ℕ} (x : Si m) (μ : Fin 3) (s : ℕ) : Measurable fun u : Bo m → ℂ => run u x μ s := by
  unfold run
  exact Finset.measurable_prod _ fun j _ => measurable_pi_apply _

theorem meas_trans {n : ℕ} (y : Si n) (t : Offs) : Measurable fun u : Bo (5 * n) → ℂ => trans u y t := by
  unfold trans
  exact ((meas_run _ _ _).mul (meas_run _ _ _)).mul (meas_run _ _ _)

theorem meas_loop {n : ℕ} (b : Bo n) (t : Offs) : Measurable fun u : Bo (5 * n) → ℂ => loop u b t := by
  unfold loop
  exact (((meas_trans _ _).mul (meas_run _ _ _)).mul (meas_trans _ _).inv).mul (meas_run _ _ _).inv

theorem meas_lnb : Measurable lnb := by
  unfold lnb
  refine Measurable.ite (measurableSet_eq_fun Complex.measurable_arg measurable_const) ?_ Complex.measurable_log
  exact ((Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm)).sub measurable_const)

theorem meas_avu {n : ℕ} (b : Bo n) : Measurable fun u : Bo (5 * n) → ℂ => avu u b := by
  unfold avu
  exact (meas_run _ _ _).mul (Complex.measurable_exp.comp (measurable_const.mul
    (Finset.measurable_sum _ fun t _ => meas_lnb.comp (meas_loop b t))))

theorem continuous_coeC : Continuous fun c : Circle => (c : ℂ) :=
  (continuous_subtype_val : Continuous ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ))

theorem meas_cl {m : ℕ} : Measurable fun u : Bo m → Circle => cl u :=
  measurable_pi_iff.mpr fun b => continuous_coeC.measurable.comp (measurable_pi_apply b)

theorem circle_emb : MeasurableEmbedding fun c : Circle => (c : ℂ) := by
  have h : Topology.IsClosedEmbedding fun c : Circle => (c : ℂ) := continuous_coeC.isClosedEmbedding Circle.coe_injective
  exact h.measurableEmbedding

theorem meas_avuC {n : ℕ} : Measurable fun u : Bo (5 * n) → Circle => avuC u := by
  refine measurable_pi_iff.mpr fun b => ?_
  rw [← circle_emb.measurable_comp_iff]
  have : (fun c : Circle => (c : ℂ)) ∘ (fun u : Bo (5 * n) → Circle => avuC u b) = fun u => avu (cl u) b := by
    funext u; exact avuC_coe u b
  rw [this]
  exact (meas_avu b).comp meas_cl

end AvP

theorem covariant : Covariant := by
  intro n _ lam u z hl hu
  refine ⟨AvP.avz_gu hl u z, AvP.avu_gu hl hu, fun b => ?_, fun p => ?_⟩
  · have h1 := hl (b.1 + ev (5 * n) b.2)
    simp only [covD, gu, gz]
    field_simp
  · obtain ⟨x, ⟨⟨μ, ν⟩, hp⟩⟩ := p
    have h1 := hl x
    have h2 := hl (x + ev (5 * n) μ)
    have h3 := hl (x + ev (5 * n) ν)
    have h4 := hl (x + ev (5 * n) μ + ev (5 * n) ν)
    have h5 := hu (x + ev (5 * n) ν, μ)
    have h6 := hu (x, ν)
    simp only [plaqU, gu]
    rw [add_right_comm x (ev (5 * n) ν)]
    field_simp

theorem avUnit : AvUnit := fun _ _ => ⟨fun _ hu b => AvP.norm_avu hu b, fun u b => AvP.avuC_coe u b, AvP.meas_avuC⟩

namespace AvP

/-! ## the face correction -/

/-- multiplication of the links across the faces. -/
noncomputable def fc {n : ℕ} (g : Bo n → ℂ) (u : Bo (5 * n) → ℂ) : Bo (5 * n) → ℂ :=
  fun e => if (off e.1 e.2 : ℕ) = 4 then g (bl e.1, e.2) * u e else u e

theorem fc_step {n : ℕ} [NeZero n] (g : Bo n → ℂ) (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) (μ : Fin 3) (j : ℕ) (hj : j < 5) :
    fc g u (pt y t + j • ev (5 * n) μ, μ) = (if j = 4 - (t μ : ℕ) then g (y, μ) else 1) * u (pt y t + j • ev (5 * n) μ, μ) := by
  have ht := (t μ).isLt
  unfold fc
  by_cases h : (t μ : ℕ) + j < 5
  · rw [pt_step y t μ j h]
    simp only [bl_pt, off_pt, Function.update_self]
    by_cases h4 : (t μ : ℕ) + j = 4
    · rw [ite_eq_left h4, ite_eq_left (by omega)]
    · rw [ite_eq_right h4, ite_eq_right (by omega), one_mul]
  · rw [pt_step' y t μ j (by omega) (by omega)]
    simp only [off_pt, Function.update_self]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), one_mul]

theorem run_fc_in {n : ℕ} [NeZero n] (g : Bo n → ℂ) (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) (μ : Fin 3) (s : ℕ)
    (hs : (t μ : ℕ) + s ≤ 4) : run (fc g u) (pt y t) μ s = run u (pt y t) μ s := by
  unfold run
  refine prod_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [fc_step g u y t μ j (by omega), ite_eq_right (by omega), one_mul]

theorem run_fc_5 {n : ℕ} [NeZero n] (g : Bo n → ℂ) (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) (μ : Fin 3) :
    run (fc g u) (pt y t) μ 5 = g (y, μ) * run u (pt y t) μ 5 := by
  unfold run
  rw [prod_congr rfl fun j hj => fc_step g u y t μ j (mem_range.mp hj), prod_mul_distrib, prod_ite_eq', ite_eq_left]
  exact mem_range.mpr (by omega)

theorem trans_pt {n : ℕ} [NeZero n] (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) :
    trans u y t = run u (pt y fun _ => 0) 2 (t 2) * run u (pt y ![0, 0, t 2]) 1 (t 1) * run u (pt y ![0, t 1, t 2]) 0 (t 0) := by
  unfold trans
  rw [corner_leg21, corner_leg2]; rfl

theorem le4 (a : Fin 5) : (a : ℕ) ≤ 4 := by omega

theorem trans_fc {n : ℕ} [NeZero n] (g : Bo n → ℂ) (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) : trans (fc g u) y t = trans u y t := by
  rw [trans_pt, trans_pt, run_fc_in, run_fc_in, run_fc_in]
  · simpa using le4 (t 0)
  · simpa using le4 (t 1)
  · simpa using le4 (t 2)

theorem loop_fc {n : ℕ} [NeZero n] {g : Bo n → ℂ} (hg : ∀ b, g b ≠ 0) (u : Bo (5 * n) → ℂ) (b : Bo n) (t : Offs) :
    loop (fc g u) b t = loop u b t := by
  unfold loop
  rw [trans_fc, trans_fc, run_fc_5, corner, run_fc_5, mul_inv]
  have h := hg b
  have e : g (b.1, b.2) = g b := rfl
  rw [e]
  field_simp

theorem avu_fc {n : ℕ} [NeZero n] {g : Bo n → ℂ} (hg : ∀ b, g b ≠ 0) (u : Bo (5 * n) → ℂ) (b : Bo n) :
    avu (fc g u) b = g b * avu u b := by
  unfold avu
  simp only [loop_fc hg]
  rw [corner, run_fc_5, mul_assoc]

/-! ## the axial gauge -/

/-- one more bond of the tree. -/
theorem trans_step {n : ℕ} [NeZero n] (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) (μ : Fin 3) (h : (t μ : ℕ) + 1 < 5)
    (h0 : ∀ i, i < μ → (t i : ℕ) = 0) : trans u y (Function.update t μ ⟨t μ + 1, h⟩) = trans u y t * u (pt y t, μ) := by
  have e := corner_legs y t
  unfold trans
  fin_cases μ
  · simp only [Fin.zero_eta, Function.update_self]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    rw [run_succ, ← e]; ring
  · have h0' : (t 0 : ℕ) = 0 := h0 0 (by decide)
    simp only [Fin.mk_one, Function.update_self]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    rw [h0', zero_smul, add_zero] at e
    rw [h0', run_zero, run_zero, run_succ, ← e]; ring
  · have h0' : (t 0 : ℕ) = 0 := h0 0 (by decide)
    have h1' : (t 1 : ℕ) = 0 := h0 1 (by decide)
    simp only [Fin.reduceFinMk, Function.update_self]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    rw [h0', h1', zero_smul, zero_smul, add_zero, add_zero] at e
    rw [h0', h1', run_zero, run_zero, run_zero, run_zero, run_succ, ← e]; ring

/-- a run in a tree. -/
theorem run_tree {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b ∈ treeB n, u b = 1) (y : Si n) (t : Offs) (μ : Fin 3) (s : ℕ)
    (hs : (t μ : ℕ) + s ≤ 4) (h0 : ∀ i, i < μ → (t i : ℕ) = 0) : run u (pt y t) μ s = 1 := by
  unfold run
  refine prod_eq_one fun j hj => hu _ ?_
  have hj := mem_range.mp hj
  rw [pt_step y t μ j (by omega)]
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [off_pt, Function.update_self]; omega
  · simp only [off_pt]
    rw [Function.update_of_ne (ne_of_lt hi)]
    exact h0 i hi

theorem axial_iff {n : ℕ} [NeZero n] (u : Bo (5 * n) → ℂ) : Axial u ↔ ∀ b ∈ treeB n, u b = 1 := by
  constructor
  · rintro hA ⟨x, μ⟩ ⟨h1, h2⟩
    have h1' : (off x μ : ℕ) ≤ 3 := h1
    have h := trans_step u (bl x) (off x) μ (by omega) h2
    rw [hA, hA, one_mul, pt_bl_off] at h
    exact h.symm
  · intro hu y t
    rw [trans_pt, run_tree hu, run_tree hu, run_tree hu]
    · simp
    · simpa using le4 (t 0)
    · intro i hi; exact absurd hi (by omega)
    · simpa using le4 (t 1)
    · intro i hi
      have : i = 0 := by omega
      subst this; rfl
    · simpa using le4 (t 2)
    · intro i hi; rfl

theorem axg_corner {n : ℕ} [NeZero n] (u : Bo (5 * n) → ℂ) (y : Si n) : axg u (corner y) = 1 := by
  unfold axg
  rw [bl_corner, off_corner]
  simp [trans, run]

theorem axial_axg {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, u b ≠ 0) : Axial (gu (axg u) u) := by
  intro y t
  have h : ∀ x, axg u x ≠ 0 := fun x => trans_ne hu _ _
  rw [trans_gu h, axg_corner, one_mul]
  unfold axg
  rw [bl_pt, off_pt, mul_inv_cancel₀ (trans_ne hu _ _)]

/-! ## the links of a step -/

theorem setT_tree {n : ℕ} (u : Bo (5 * n) → Circle) {e : Bo (5 * n)} (he : e ∈ treeB n) : setT u e = 1 := by
  unfold setT; exact ite_eq_left he

theorem setT_off {n : ℕ} (u : Bo (5 * n) → Circle) {e : Bo (5 * n)} (he : e ∉ treeB n) : setT u e = u e := by
  unfold setT; exact ite_eq_right he

theorem fib_face {n : ℕ} (v : Bo n → Circle) (u : Bo (5 * n) → Circle) {e : Bo (5 * n)} (he : (off e.1 e.2 : ℕ) = 4) :
    fib v u e = v (bl e.1, e.2) * (avuC (setT u) (bl e.1, e.2))⁻¹ * setT u e := by
  unfold fib; exact ite_eq_left he

theorem fib_in {n : ℕ} (v : Bo n → Circle) (u : Bo (5 * n) → Circle) {e : Bo (5 * n)} (he : (off e.1 e.2 : ℕ) ≠ 4) :
    fib v u e = setT u e := by
  unfold fib; exact ite_eq_right he

theorem cl_fib {n : ℕ} (v : Bo n → Circle) (u : Bo (5 * n) → Circle) :
    cl (fib v u) = fc (fun b => ((v b * (avuC (setT u) b)⁻¹ : Circle) : ℂ)) (cl (setT u)) := by
  funext e
  unfold cl fc
  by_cases he : (off e.1 e.2 : ℕ) = 4
  · rw [fib_face v u he, ite_eq_left he, Circle.coe_mul]
  · rw [fib_in v u he, ite_eq_right he]

theorem axial_setT {n : ℕ} [NeZero n] (u : Bo (5 * n) → Circle) : Axial (cl (setT u)) :=
  (axial_iff _).mpr fun b hb => by unfold cl; rw [setT_tree u hb, Circle.coe_one]

theorem axial_fib {n : ℕ} [NeZero n] (v : Bo n → Circle) (u : Bo (5 * n) → Circle) : Axial (cl (fib v u)) := by
  intro y t
  rw [cl_fib, trans_fc]
  exact axial_setT u y t

theorem avuC_fib {n : ℕ} [NeZero n] (v : Bo n → Circle) (u : Bo (5 * n) → Circle) : avuC (fib v u) = v := by
  funext b
  apply Circle.coe_injective
  rw [avuC_coe, cl_fib, avu_fc fun b => Circle.coe_ne_zero _, ← avuC_coe, ← Circle.coe_mul]
  exact congrArg (fun c : Circle => (c : ℂ)) (inv_mul_cancel_right _ _)

theorem meas_setT {n : ℕ} : Measurable fun u : Bo (5 * n) → Circle => setT u := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ treeB n
  · simp only [setT_tree _ he]; exact measurable_const
  · simp only [setT_off _ he]; exact measurable_pi_apply e

theorem meas_fib {n : ℕ} : Measurable fun p : (Bo n → Circle) × (Bo (5 * n) → Circle) => fib p.1 p.2 := by
  refine measurable_pi_iff.mpr fun e => ?_
  have h1 : Measurable fun p : (Bo n → Circle) × (Bo (5 * n) → Circle) => setT p.2 := meas_setT.comp measurable_snd
  by_cases he : (off e.1 e.2 : ℕ) = 4
  · simp only [fib_face _ _ he]
    exact (((measurable_pi_apply _).comp measurable_fst).mul ((measurable_pi_apply _).comp (meas_avuC.comp h1)).inv).mul
      ((measurable_pi_apply _).comp h1)
  · simp only [fib_in _ _ he]
    exact (measurable_pi_apply _).comp h1

/-! ## gauge functions of the coarse lattice -/

theorem bl_face {n : ℕ} [NeZero n] (x : Si (5 * n)) (μ : Fin 3) (h : (off x μ : ℕ) = 4) : bl (x + ev (5 * n) μ) = bl x + ev n μ := by
  have := pt_step' (bl x) (off x) μ 1 (by omega) (by omega)
  rw [one_smul, pt_bl_off] at this
  rw [this, bl_pt]

theorem bl_in {n : ℕ} [NeZero n] (x : Si (5 * n)) (μ : Fin 3) (h : (off x μ : ℕ) ≠ 4) : bl (x + ev (5 * n) μ) = bl x := by
  have := pt_step (bl x) (off x) μ 1 (by omega)
  rw [one_smul, pt_bl_off] at this
  rw [this, bl_pt]

theorem cl_guC {m : ℕ} (lam : Si m → Circle) (u : Bo m → Circle) : cl (guC lam u) = gu (fun x => (lam x : ℂ)) (cl u) := by
  funext b
  simp [cl, guC, gu]

theorem avuC_guC {n : ℕ} [NeZero n] (lam : Si (5 * n) → Circle) (u : Bo (5 * n) → Circle) :
    avuC (guC lam u) = guC (fun y => lam (corner y)) (avuC u) := by
  funext b
  apply Circle.coe_injective
  rw [avuC_coe, cl_guC, avu_gu (fun x => Circle.coe_ne_zero _) (cl_ne u), ← avuC_coe]
  simp [guC]

theorem kerD_guC {n : ℕ} [NeZero n] (lam : Si (5 * n) → Circle) (u : Bo (5 * n) → Circle) (z : Si (5 * n) → ℂ) (ψ : Si n → ℂ) :
    kerD (cl (guC lam u)) (fun x => (lam x : ℂ) * z x) (fun y => (lam (corner y) : ℂ) * ψ y) = kerD (cl u) z ψ := by
  unfold kerD
  refine prod_congr rfl fun y _ => ?_
  have h := avz_gu (lam := fun x => (lam x : ℂ)) (fun x => Circle.coe_ne_zero _) (cl u) z y
  rw [← cl_guC] at h
  have h' : avz (cl (guC lam u)) (fun x => (lam x : ℂ) * z x) y = (lam (corner y) : ℂ) * avz (cl u) z y := h
  rw [h', ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

theorem setT_mul_face {n : ℕ} {e : Bo (5 * n)} (he : (off e.1 e.2 : ℕ) = 4) : e ∉ treeB n := fun h => by
  have := h.1
  omega

theorem fib_guC {n : ℕ} [NeZero n] (lam : Si n → Circle) (v : Bo n → Circle) (u : Bo (5 * n) → Circle) :
    fib (guC lam v) u = guC (fun x => lam (bl x)) (fib v u) := by
  funext e
  by_cases he : (off e.1 e.2 : ℕ) = 4
  · simp only [guC]
    rw [fib_face _ _ he, fib_face _ _ he, bl_face _ _ he]
    have h : ∀ a v b q s : Circle, a * v * b⁻¹ * q⁻¹ * s = a * (v * q⁻¹ * s) * b⁻¹ := by
      intro a v b q s
      simp only [mul_assoc, mul_comm, mul_left_comm]
    exact h _ _ _ _ _
  · simp only [guC]
    rw [fib_in _ _ he, fib_in _ _ he, bl_in _ _ he, mul_comm, inv_mul_cancel_left]

end AvP

theorem faceCorr : FaceCorr := fun _ _ u g _ hg => ⟨AvP.avu_fc hg u, AvP.trans_fc g u⟩

theorem axialGauge : AxialGauge := fun _ _ => ⟨AvP.axial_iff,
  fun u hu => ⟨fun x => AvP.trans_ne hu _ _, AvP.axg_corner u, AvP.axial_axg hu⟩, fun _ hu _ => AvP.norm_trans hu _ _⟩

theorem fibProp : FibProp := fun _ _ => ⟨fun v u => ⟨AvP.axial_fib v u, AvP.avuC_fib v u⟩, AvP.meas_fib⟩

theorem coarseCov : CoarseCov := by
  intro n _ lam
  refine ⟨AvP.fib_guC lam, fun u => ?_, fun u z ψ => ?_⟩
  · rw [AvP.avuC_guC]; simp only [AvP.bl_corner]
  · have h := AvP.kerD_guC (fun x : Si (5 * n) => lam (bl x)) u z ψ
    simpa only [AvP.bl_corner] using h

namespace AvP

/-! ## the kernel -/

theorem gauss_int : ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) = Real.pi := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := 1) one_pos
  simpa using h

theorem gauss_integrable : Integrable fun w : ℂ => Real.exp (-‖w‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [gauss_int]; exact Real.pi_ne_zero

theorem gauss_shift (c : ℂ) : Integrable (fun w : ℂ => 1 / Real.pi * Real.exp (-‖w - c‖ ^ 2)) ∧
    ∫ w : ℂ, 1 / Real.pi * Real.exp (-‖w - c‖ ^ 2) = 1 := by
  constructor
  · exact (gauss_integrable.comp_sub_right c).const_mul _
  · rw [integral_const_mul, integral_sub_right_eq_self (fun w : ℂ => Real.exp (-‖w‖ ^ 2)) c, gauss_int]
    exact one_div_mul_cancel Real.pi_ne_zero

theorem kerD_nonneg {n : ℕ} [NeZero n] (u : Bo (5 * n) → ℂ) (z : Si (5 * n) → ℂ) (ψ : Si n → ℂ) : 0 ≤ kerD u z ψ :=
  prod_nonneg fun _ _ => mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le) (Real.exp_pos _).le

theorem kerD_mass {n : ℕ} [NeZero n] (u : Bo (5 * n) → ℂ) (z : Si (5 * n) → ℂ) :
    ∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (kerD u z ψ) = 1 := by
  have hi : Integrable fun ψ : Si n → ℂ => kerD u z ψ :=
    Integrable.fintype_prod (f := fun y (w : ℂ) => 1 / Real.pi * Real.exp (-‖w - avz u z y‖ ^ 2))
      fun y => (gauss_shift (avz u z y)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ψ => kerD_nonneg u z ψ)]
  have h : ∫ ψ : Si n → ℂ, kerD u z ψ = ∏ y : Si n, ∫ w : ℂ, 1 / Real.pi * Real.exp (-‖w - avz u z y‖ ^ 2) :=
    integral_fintype_prod_volume_eq_prod (fun y (w : ℂ) => 1 / Real.pi * Real.exp (-‖w - avz u z y‖ ^ 2))
  rw [h, prod_eq_one fun y _ => (gauss_shift (avz u z y)).2, ENNReal.ofReal_one]

theorem meas_avz {n : ℕ} (y : Si n) : Measurable fun q : (Bo (5 * n) → ℂ) × (Si (5 * n) → ℂ) => avz q.1 q.2 y := by
  unfold avz
  exact measurable_const.mul (Finset.measurable_sum _ fun t _ => ((meas_trans y t).comp measurable_fst).mul
    ((measurable_pi_apply _).comp measurable_snd))

theorem meas_kerD {n : ℕ} [NeZero n] :
    Measurable fun p : ((Bo (5 * n) → ℂ) × (Si (5 * n) → ℂ)) × (Si n → ℂ) => kerD p.1.1 p.1.2 p.2 := by
  unfold kerD
  refine Finset.measurable_prod _ fun y _ => measurable_const.mul (Real.measurable_exp.comp ?_)
  exact ((((measurable_pi_apply y).comp measurable_snd).sub ((meas_avz y).comp measurable_fst)).norm.pow_const 2).neg

theorem meas_kerD_cl {n : ℕ} [NeZero n] : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => kerD (cl p.1.2) p.1.1 p.2 := by
  have h1 : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => cl p.1.2 := meas_cl.comp (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => p.1.1 := measurable_fst.comp measurable_fst
  have h3 : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => p.2 := measurable_snd
  have h4 := (h1.prodMk h2).prodMk h3
  have h5 := (meas_kerD (n := n)).comp h4
  simpa only [Function.comp_def] using h5

end AvP

theorem kerMass : KerMass := fun _ _ => ⟨AvP.kerD_mass, AvP.meas_kerD_cl⟩

namespace AvP

/-! ## the Haar measure of the links -/

instance haarC_haar : haarC.IsHaarMeasure := by unfold haarC; infer_instance

instance haarC_prob : IsProbabilityMeasure haarC := ⟨by
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))
  exact h⟩

/-- multiplication of the links by numbers. -/
theorem mp_mul {ι : Type} [Fintype ι] (g : ι → Circle) :
    MeasurePreserving (fun u : ι → Circle => fun i => g i * u i) (Measure.pi fun _ => haarC) (Measure.pi fun _ => haarC) :=
  measurePreserving_pi _ _ fun i => measurePreserving_mul_left haarC (g i)

theorem lint_mul {ι : Type} [Fintype ι] (g : ι → Circle) {f : (ι → Circle) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (fun i => g i * u i) ∂(Measure.pi fun _ : ι => haarC) = ∫⁻ u, f u ∂(Measure.pi fun _ : ι => haarC) :=
  (mp_mul g).lintegral_comp hf

/-- the links split into two families. -/
def glue {ι : Type} (p : ι → Prop) [DecidablePred p] (a : {i // p i} → Circle) (c : {i // ¬ p i} → Circle) : ι → Circle :=
  fun i => if h : p i then a ⟨i, h⟩ else c ⟨i, h⟩

theorem meas_glue {ι : Type} (p : ι → Prop) [DecidablePred p] :
    Measurable fun q : ({i // p i} → Circle) × ({i // ¬ p i} → Circle) => glue p q.1 q.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold glue
  by_cases h : p i
  · simp only [h, dite_true]; exact (measurable_pi_apply _).comp measurable_fst
  · simp only [h, dite_false]; exact (measurable_pi_apply _).comp measurable_snd

theorem lint_split {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] {f : (ι → Circle) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂(Measure.pi fun _ : ι => haarC) =
      ∫⁻ a, ∫⁻ c, f (glue p a c) ∂(Measure.pi fun _ : {i // ¬ p i} => haarC) ∂(Measure.pi fun _ : {i // p i} => haarC) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => haarC) p
  have h1 : ∀ u : ι → Circle, u = (fun q : ({i // p i} → Circle) × ({i // ¬ p i} → Circle) => glue p q.1 q.2)
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Circle) p u) := by
    intro u; funext i
    show u i = glue p (fun i => u i) (fun i => u i) i
    unfold glue
    split_ifs <;> rfl
  have hf' : Measurable fun q : ({i // p i} → Circle) × ({i // ¬ p i} → Circle) => f (glue p q.1 q.2) := hf.comp (meas_glue p)
  have h2 := lintegral_prod (μ := Measure.pi fun _ : {i // p i} => haarC) (ν := Measure.pi fun _ : {i // ¬ p i} => haarC)
    (fun q : ({i // p i} → Circle) × ({i // ¬ p i} → Circle) => f (glue p q.1 q.2)) hf'.aemeasurable
  have h3 := hmp.lintegral_comp hf'
  refine Eq.trans ?_ (h3.trans h2)
  refine lintegral_congr fun u => ?_
  exact congrArg f (h1 u)

/-! ## integration over the links of the trees -/

theorem glue_pos {ι : Type} (p : ι → Prop) [DecidablePred p] (a : {i // p i} → Circle) (c : {i // ¬ p i} → Circle) {i : ι} (h : p i) :
    glue p a c i = a ⟨i, h⟩ := by unfold glue; exact dite_eq_left h
theorem glue_neg {ι : Type} (p : ι → Prop) [DecidablePred p] (a : {i // p i} → Circle) (c : {i // ¬ p i} → Circle) {i : ι} (h : ¬ p i) :
    glue p a c i = c ⟨i, h⟩ := by unfold glue; exact dite_eq_right h

/-- a run in a tree depends on the links of the tree only. -/
theorem run_congr_tree {n : ℕ} [NeZero n] {u u' : Bo (5 * n) → ℂ} (hu : ∀ b ∈ treeB n, u b = u' b) (y : Si n) (t : Offs) (μ : Fin 3)
    (s : ℕ) (hs : (t μ : ℕ) + s ≤ 4) (h0 : ∀ i, i < μ → (t i : ℕ) = 0) : run u (pt y t) μ s = run u' (pt y t) μ s := by
  unfold run
  refine prod_congr rfl fun j hj => hu _ ?_
  have hj := mem_range.mp hj
  rw [pt_step y t μ j (by omega)]
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [off_pt, Function.update_self]; omega
  · simp only [off_pt]
    rw [Function.update_of_ne (ne_of_lt hi)]
    exact h0 i hi

theorem trans_congr_tree {n : ℕ} [NeZero n] {u u' : Bo (5 * n) → ℂ} (hu : ∀ b ∈ treeB n, u b = u' b) (y : Si n) (t : Offs) :
    trans u y t = trans u' y t := by
  rw [trans_pt, trans_pt, run_congr_tree hu, run_congr_tree hu, run_congr_tree hu]
  · simpa using le4 (t 0)
  · intro i hi; exact absurd hi (by omega)
  · simpa using le4 (t 1)
  · intro i hi
    have : i = 0 := by omega
    subst this; rfl
  · simpa using le4 (t 2)
  · intro i hi; rfl

/-- the axial gauge function as numbers of the circle. -/
noncomputable def axC {n : ℕ} (u : Bo (5 * n) → Circle) (x : Si (5 * n)) : Circle := toC (axg (cl u) x)

theorem axC_coe {n : ℕ} (u : Bo (5 * n) → Circle) (x : Si (5 * n)) : (axC u x : ℂ) = axg (cl u) x :=
  toC_coe (norm_trans (cl_norm u) _ _)

theorem axC_corner {n : ℕ} [NeZero n] (u : Bo (5 * n) → Circle) (y : Si n) : axC u (corner y) = 1 := by
  apply Circle.coe_injective
  rw [axC_coe, axg_corner, Circle.coe_one]

theorem axC_tree {n : ℕ} [NeZero n] (u : Bo (5 * n) → Circle) {e : Bo (5 * n)} (he : e ∈ treeB n) : guC (axC u) u e = 1 := by
  have h : Axial (cl (guC (axC u) u)) := by
    rw [cl_guC]
    simp only [axC_coe]
    exact axial_axg (cl_ne u)
  apply Circle.coe_injective
  exact (axial_iff _).mp h e he

theorem axC_congr {n : ℕ} [NeZero n] {u u' : Bo (5 * n) → Circle} (hu : ∀ b ∈ treeB n, u b = u' b) : axC u = axC u' := by
  funext x
  have h : ∀ b ∈ treeB n, cl u b = cl u' b := fun b hb => congrArg (fun c : Circle => (c : ℂ)) (hu b hb)
  unfold axC axg
  rw [trans_congr_tree h]

/-- a function that is invariant under the block gauge transformations sees the links outside the trees only. -/
theorem lint_setT {n : ℕ} [NeZero n] {G : (Bo (5 * n) → Circle) → ℝ≥0∞} (hG : Measurable G)
    (hinv : ∀ (lam : Si (5 * n) → Circle) (u : Bo (5 * n) → Circle), (∀ y : Si n, lam (corner y) = 1) → G (guC lam u) = G u) :
    ∫⁻ u, G u ∂(Measure.pi fun _ : Bo (5 * n) => haarC) = ∫⁻ u, G (setT u) ∂(Measure.pi fun _ : Bo (5 * n) => haarC) := by
  classical
  let p : Bo (5 * n) → Prop := fun e => e ∈ treeB n
  rw [lint_split p hG, lint_split p (f := fun u => G (setT u)) (hG.comp meas_setT)]
  refine lintegral_congr fun a => ?_
  -- the gauge function depends on the links of the trees only
  let L : Si (5 * n) → Circle := axC (glue p a fun _ => 1)
  have hL : ∀ c, axC (glue p a c) = L := fun c => axC_congr fun b hb => by rw [glue_pos p _ _ hb, glue_pos p _ _ hb]
  have hset : ∀ c, setT (glue p a c) = glue p (fun _ => 1) c := by
    intro c; funext e
    by_cases he : e ∈ treeB n
    · rw [setT_tree _ he, glue_pos p _ _ he]
    · rw [setT_off _ he, glue_neg p _ _ he, glue_neg p _ _ he]
  have hgu : ∀ c, G (glue p a c) = G (glue p (fun _ => 1) fun i => (L i.1.1 * (L (i.1.1 + ev (5 * n) i.1.2))⁻¹) * c i) := by
    intro c
    rw [← hinv (axC (glue p a c)) (glue p a c) (axC_corner _)]
    congr 1
    funext e
    by_cases he : e ∈ treeB n
    · rw [axC_tree _ he, glue_pos p _ _ he]
    · rw [glue_neg p _ _ he, hL]
      unfold guC
      rw [glue_neg p _ _ he]
      exact mul_right_comm _ _ _
  simp only [hset]
  rw [lintegral_congr hgu]
  have hm : Measurable fun c : {i // ¬ p i} → Circle => ((fun _ => 1 : {i // p i} → Circle), c) := measurable_const.prodMk measurable_id
  exact lint_mul (fun i : {i // ¬ p i} => L i.1.1 * (L (i.1.1 + ev (5 * n) i.1.2))⁻¹) (f := fun c => G (glue p (fun _ => 1) c))
    (hG.comp ((meas_glue p).comp hm))

/-- multiplication of the links across the faces by numbers of the circle. -/
noncomputable def fcC {n : ℕ} (w : Bo n → Circle) (u : Bo (5 * n) → Circle) : Bo (5 * n) → Circle :=
  fun e => (if (off e.1 e.2 : ℕ) = 4 then w (bl e.1, e.2) else 1) * u e

theorem fib_eq {n : ℕ} (v : Bo n → Circle) (u : Bo (5 * n) → Circle) :
    fib v u = fcC (fun b => (avuC (setT u) b)⁻¹ * v b) (setT u) := by
  funext e
  unfold fcC
  by_cases he : (off e.1 e.2 : ℕ) = 4
  · rw [fib_face v u he, ite_eq_left he, mul_comm (v _)]
  · rw [fib_in v u he, ite_eq_right he, one_mul]

theorem setT_fcC {n : ℕ} (w : Bo n → Circle) (u : Bo (5 * n) → Circle) : setT (fcC w u) = fcC w (setT u) := by
  funext e
  by_cases he : e ∈ treeB n
  · have h4 : (off e.1 e.2 : ℕ) ≠ 4 := fun h => setT_mul_face h he
    unfold fcC
    rw [setT_tree _ he, setT_tree _ he, ite_eq_right h4, one_mul]
  · unfold fcC
    rw [setT_off _ he, setT_off _ he]

theorem meas_fcC {n : ℕ} : Measurable fun q : (Bo n → Circle) × (Bo (5 * n) → Circle) => fcC q.1 q.2 := by
  refine measurable_pi_iff.mpr fun e => ?_
  unfold fcC
  by_cases he : (off e.1 e.2 : ℕ) = 4
  · simp only [he, ite_true]
    exact ((measurable_pi_apply _).comp measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd)
  · simp only [he, ite_false, one_mul]
    exact (measurable_pi_apply _).comp measurable_snd

/-- **the links of a step**: the integral over all links is the integral over the averages `v` and the links `fib v u`. -/
theorem lint_fib {n : ℕ} [NeZero n] {G : (Bo (5 * n) → Circle) → ℝ≥0∞} (hG : Measurable G)
    (hinv : ∀ (lam : Si (5 * n) → Circle) (u : Bo (5 * n) → Circle), (∀ y : Si n, lam (corner y) = 1) → G (guC lam u) = G u) :
    ∫⁻ u, G u ∂(Measure.pi fun _ : Bo (5 * n) => haarC) =
      ∫⁻ v, ∫⁻ u, G (fib v u) ∂(Measure.pi fun _ : Bo (5 * n) => haarC) ∂(Measure.pi fun _ : Bo n => haarC) := by
  have hF : Measurable fun q : (Bo n → Circle) × (Bo (5 * n) → Circle) => G (fcC q.1 (setT q.2)) :=
    hG.comp (meas_fcC.comp (measurable_fst.prodMk (meas_setT.comp measurable_snd)))
  have h1 : ∀ w : Bo n → Circle, ∫⁻ u, G (fcC w (setT u)) ∂(Measure.pi fun _ : Bo (5 * n) => haarC) =
      ∫⁻ u, G (setT u) ∂(Measure.pi fun _ : Bo (5 * n) => haarC) := by
    intro w
    simp only [← setT_fcC]
    exact lint_mul (fun e : Bo (5 * n) => if (off e.1 e.2 : ℕ) = 4 then w (bl e.1, e.2) else 1) (hG.comp meas_setT)
  have h2 : ∀ u : Bo (5 * n) → Circle, ∫⁻ v, G (fib v u) ∂(Measure.pi fun _ : Bo n => haarC) =
      ∫⁻ w, G (fcC w (setT u)) ∂(Measure.pi fun _ : Bo n => haarC) := by
    intro u
    simp only [fib_eq]
    exact lint_mul (fun b => (avuC (setT u) b)⁻¹) (f := fun w => G (fcC w (setT u)))
      (hF.comp (measurable_id.prodMk measurable_const))
  rw [lintegral_lintegral_swap (f := fun (v : Bo n → Circle) (u : Bo (5 * n) → Circle) => G (fib v u)) (hG.comp meas_fib).aemeasurable,
    lintegral_congr h2,
    lintegral_lintegral_swap (f := fun (u : Bo (5 * n) → Circle) (w : Bo n → Circle) => G (fcC w (setT u)))
      (hF.comp measurable_swap).aemeasurable, lintegral_congr h1, lintegral_const, measure_univ, mul_one]
  exact lint_setT hG hinv

end AvP

namespace AvP

/-! ## one step -/

/-- rotations of the values of a scalar field preserve the Lebesgue measure. -/
theorem lint_rot {ι : Type} [Fintype ι] (g : ι → Circle) {f : (ι → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ι → ℂ, f (fun i => (g i : ℂ) * z i) = ∫⁻ z : ι → ℂ, f z := by
  have h : MeasurePreserving (fun z : ι → ℂ => fun i => rotation (g i) (z i)) volume volume :=
    volume_preserving_pi fun i => (rotation (g i)).measurePreserving
  exact h.lintegral_comp hf

/-- the integrand of a step. -/
noncomputable def stH {n : ℕ} [NeZero n] (F : Yy (5 * n) → Yy n → ℝ) (Y : Yy (5 * n)) (Y' : Yy n) : ℝ≥0∞ :=
  ENNReal.ofReal (F Y Y' * kerD (cl Y.2) Y.1 Y'.1)

theorem meas_stH {n : ℕ} [NeZero n] {F : Yy (5 * n) → Yy n → ℝ} (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) :
    Measurable fun p : Yy (5 * n) × Yy n => stH F p.1 p.2 := by
  have h1 : Measurable fun p : Yy (5 * n) × Yy n => (p.1, p.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h2 := (meas_kerD_cl (n := n)).comp h1
  have h3 : Measurable fun p : Yy (5 * n) × Yy n => kerD (cl p.1.2) p.1.1 p.2.1 := by
    simpa only [Function.comp_def] using h2
  unfold stH
  exact ENNReal.measurable_ofReal.comp (hF.mul h3)

theorem stH_inv {n : ℕ} [NeZero n] {F : Yy (5 * n) → Yy n → ℝ} (hinv : ∀ Y', BlockInv fun Y => F Y Y') (lam : Si (5 * n) → Circle)
    (hl : ∀ y : Si n, lam (corner y) = 1) (z : Si (5 * n) → ℂ) (u : Bo (5 * n) → Circle) (Y' : Yy n) :
    stH F (fun x => (lam x : ℂ) * z x, guC lam u) Y' = stH F (z, u) Y' := by
  have h1 : F (fun x => (lam x : ℂ) * z x, guC lam u) Y' = F (z, u) Y' := hinv Y' lam (z, u) hl
  have h2 := kerD_guC lam u z Y'.1
  simp only [hl, Circle.coe_one, one_mul] at h2
  unfold stH
  rw [h1, h2]

/-- the order of the integrations on the left side. -/
theorem fub_left {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] (f : A × B → C → ℝ≥0∞) (hf : Measurable fun q : (A × B) × C => f q.1 q.2) :
    ∫⁻ Y, ∫⁻ c, f Y c ∂ρ ∂(μ.prod ν) = ∫⁻ c, ∫⁻ b, ∫⁻ a, f (a, b) c ∂μ ∂ν ∂ρ := by
  rw [lintegral_lintegral_swap hf.aemeasurable]
  refine lintegral_congr fun c => ?_
  have h : Measurable fun Y : A × B => f Y c := hf.comp (measurable_id.prodMk measurable_const)
  exact lintegral_prod_symm _ h.aemeasurable

/-- the order of the integrations on the right side. -/
theorem fub_right {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ]
    (f : C × D → A × B → ℝ≥0∞) (hf : Measurable fun q : (C × D) × (A × B) => f q.1 q.2) :
    ∫⁻ Y', ∫⁻ Y, f Y' Y ∂(μ.prod ν) ∂(ρ.prod σ) = ∫⁻ c, ∫⁻ d, ∫⁻ b, ∫⁻ a, f (c, d) (a, b) ∂μ ∂ν ∂σ ∂ρ := by
  have h1 : Measurable fun Y' : C × D => ∫⁻ Y, f Y' Y ∂(μ.prod ν) := Measurable.lintegral_prod_right' hf
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun c => lintegral_congr fun d => ?_
  have h : Measurable fun Y : A × B => f (c, d) Y := hf.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod_symm _ h.aemeasurable

/-- the integral over the fine scalar field, for a fixed new scalar field and with the average of the links as new links. -/
noncomputable def stG {n : ℕ} [NeZero n] (F : Yy (5 * n) → Yy n → ℝ) (ψ : Si n → ℂ) (u : Bo (5 * n) → Circle) : ℝ≥0∞ :=
  ∫⁻ z : Si (5 * n) → ℂ, stH F (z, u) (ψ, avuC u)

theorem meas_stG {n : ℕ} [NeZero n] {F : Yy (5 * n) → Yy n → ℝ} (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2)
    (ψ : Si n → ℂ) : Measurable (stG F ψ) := by
  have h1 : Measurable fun q : (Bo (5 * n) → Circle) × (Si (5 * n) → ℂ) => ((q.2, q.1) : Yy (5 * n)) := measurable_swap
  have h2 : Measurable fun q : (Bo (5 * n) → Circle) × (Si (5 * n) → ℂ) => ((ψ, avuC q.1) : Yy n) :=
    measurable_const.prodMk (meas_avuC.comp measurable_fst)
  have h3 : Measurable fun q : (Bo (5 * n) → Circle) × (Si (5 * n) → ℂ) => stH F (q.2, q.1) (ψ, avuC q.1) :=
    (meas_stH hF).comp (h1.prodMk h2)
  exact Measurable.lintegral_prod_right' h3

theorem stG_inv {n : ℕ} [NeZero n] {F : Yy (5 * n) → Yy n → ℝ} (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2)
    (hinv : ∀ Y', BlockInv fun Y => F Y Y') (ψ : Si n → ℂ) (lam : Si (5 * n) → Circle) (u : Bo (5 * n) → Circle)
    (hl : ∀ y : Si n, lam (corner y) = 1) : stG F ψ (guC lam u) = stG F ψ u := by
  have e1 : avuC (guC lam u) = avuC u := by
    rw [avuC_guC]
    funext b
    simp only [guC, hl, one_mul, inv_one, mul_one]
  have h1 : Measurable fun z : Si (5 * n) → ℂ => ((z, guC lam u) : Yy (5 * n)) := measurable_id.prodMk measurable_const
  have h2 : Measurable fun _ : Si (5 * n) → ℂ => ((ψ, avuC u) : Yy n) := measurable_const
  have m4 : Measurable fun z : Si (5 * n) → ℂ => stH F (z, guC lam u) (ψ, avuC u) := (meas_stH hF).comp (h1.prodMk h2)
  unfold stG
  rw [e1, ← lint_rot lam m4]
  exact lintegral_congr fun z => stH_inv hinv lam hl z u _

theorem meas_stH_fib {n : ℕ} [NeZero n] {F : Yy (5 * n) → Yy n → ℝ} (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) :
    Measurable fun q : Yy n × Yy (5 * n) => stH F (q.2.1, fib q.1.2 q.2.2) q.1 := by
  have b1 : Measurable fun q : Yy n × Yy (5 * n) => q.1 := measurable_fst
  have b2 : Measurable fun q : Yy n × Yy (5 * n) => q.2 := measurable_snd
  have b3 : Measurable fun q : Yy n × Yy (5 * n) => q.1.2 := measurable_snd.comp b1
  have b4 : Measurable fun q : Yy n × Yy (5 * n) => q.2.2 := measurable_snd.comp b2
  have b5 : Measurable fun q : Yy n × Yy (5 * n) => q.2.1 := measurable_fst.comp b2
  have a3 : Measurable fun q : Yy n × Yy (5 * n) => fib (n := n) q.1.2 q.2.2 := by
    have h := (meas_fib (n := n)).comp (b3.prodMk b4)
    simpa only [Function.comp_def] using h
  exact (meas_stH (n := n) hF).comp ((b5.prodMk a3).prodMk b1)

theorem one_step {n : ℕ} [NeZero n] {F : Yy (5 * n) → Yy n → ℝ} (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2)
    (hinv : ∀ Y', BlockInv fun Y => F Y Y') :
    ∫⁻ Y, (∫⁻ ψ : Si n → ℂ, stH F Y (ψ, avuC Y.2)) ∂(volY (5 * n)) =
      ∫⁻ Y', (∫⁻ Y, stH F (Y.1, fib Y'.2 Y.2) Y' ∂(volY (5 * n))) ∂(volY n) := by
  have a1 : Measurable fun q : Yy (5 * n) × (Si n → ℂ) => ((q.2, avuC q.1.2) : Yy n) :=
    measurable_snd.prodMk (meas_avuC.comp (measurable_snd.comp measurable_fst))
  have m1 : Measurable fun q : Yy (5 * n) × (Si n → ℂ) => stH F q.1 (q.2, avuC q.1.2) :=
    (meas_stH hF).comp (measurable_fst.prodMk a1)
  have m2 := meas_stH_fib hF
  have l := fub_left (volume : Measure (Si (5 * n) → ℂ)) (Measure.pi fun _ : Bo (5 * n) => haarC) (volume : Measure (Si n → ℂ))
    (fun Y ψ => stH F Y (ψ, avuC Y.2)) m1
  have r := fub_right (volume : Measure (Si (5 * n) → ℂ)) (Measure.pi fun _ : Bo (5 * n) => haarC) (volume : Measure (Si n → ℂ))
    (Measure.pi fun _ : Bo n => haarC) (fun Y' Y => stH F (Y.1, fib Y'.2 Y.2) Y') m2
  unfold volY
  refine l.trans (Eq.trans ?_ r.symm)
  refine lintegral_congr fun ψ => ?_
  have h := lint_fib (meas_stG hF ψ) (stG_inv hF hinv ψ)
  refine Eq.trans h (lintegral_congr fun v => lintegral_congr fun u => ?_)
  unfold stG
  rw [avuC_fib]

end AvP

theorem oneStep : OneStep := fun _ _ _ hF _ hinv => AvP.one_step hF hinv

end PaperLean

#print axioms PaperLean.sideEq
#print axioms PaperLean.blockEquiv
#print axioms PaperLean.ptShift
#print axioms PaperLean.covariant
#print axioms PaperLean.avUnit
#print axioms PaperLean.faceCorr
#print axioms PaperLean.axialGauge
#print axioms PaperLean.fibProp
#print axioms PaperLean.kerMass
#print axioms PaperLean.coarseCov
#print axioms PaperLean.oneStep
