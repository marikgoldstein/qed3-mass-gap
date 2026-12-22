import PaperVarA
import PaperOneG
import PaperAdmProof
import PaperFactProof
import PaperLawProof

/-!
# One step in held and live labels: `StepVar` and `WinEq`
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace SvP

/-! ## values of the change of variables -/

section Val

variable {S B : Type} [Fintype S] [Fintype B] {H : Finset S} {base : B → S} {cb : (S × Fin 2) ⊕ B → S} {zc : S → ℂ} {tc : B → ℝ} {e : ℝ} {p : (({x : S // x ∈ H} → ℂ) × ({b : B // base b ∈ H} → ℝ)) × LL' H cb}

theorem Psi1h {x : S} (h : x ∈ H) : (Psi H base cb zc tc e p).1 x = p.1.1 ⟨x, h⟩ := dif_pos h
theorem Psi1l {x : S} (h : x ∉ H) : (Psi H base cb zc tc e p).1 x = zc x + ((exl H cb p.2 (Sum.inl (x, 0)) : ℂ) + Complex.I * (exl H cb p.2 (Sum.inl (x, 1)) : ℂ)) := dif_neg h
theorem Psi2h {b : B} (h : base b ∈ H) : (Psi H base cb zc tc e p).2 b = p.1.2 ⟨b, h⟩ := dif_pos h
theorem Psi2l {b : B} (h : base b ∉ H) : (Psi H base cb zc tc e p).2 b = tc b + e * exl H cb p.2 (Sum.inr b) := dif_neg h
theorem exl_pos {v : LL' H cb} {u : (S × Fin 2) ⊕ B} (h : cb u ∉ H) : exl H cb v u = v ⟨u, h⟩ := dif_pos h
theorem exl_neg {v : LL' H cb} {u : (S × Fin 2) ⊕ B} (h : ¬ cb u ∉ H) : exl H cb v u = 0 := dif_neg h

/-- `mp_Psi` for any instances of the finite types. -/
theorem mp_PsiI (hcb1 : ∀ x i, cb (Sum.inl (x, i)) = x) (hcb2 : ∀ b, cb (Sum.inr b) = base b) (i1 : Fintype {x : S // x ∈ H}) (i2 : Fintype {b : B // base b ∈ H}) (i3 : Fintype {u : (S × Fin 2) ⊕ B // cb u ∉ H}) (he : 0 < e) :
    MeasurePreserving (Psi H base cb zc tc e) (((@Measure.pi {x : S // x ∈ H} (fun _ => ℂ) i1 _ fun _ => (volume : Measure ℂ)).prod (@Measure.pi {b : B // base b ∈ H} (fun _ => ℝ) i2 _ fun _ => bet)).prod
      (@Measure.pi {u : (S × Fin 2) ⊕ B // cb u ∉ H} (fun _ => ℝ) i3 _ fun _ => (volume : Measure ℝ))) ((volume : Measure (S → ℂ)).prod (Measure.pi (nub H base e))) := by
  have h := mp_Psi H base cb hcb1 hcb2 zc tc he
  obtain rfl : i1 = Finset.Subtype.fintype H := Subsingleton.elim _ _
  obtain rfl : i2 = Subtype.fintype fun b => base b ∈ H := Subsingleton.elim _ _
  obtain rfl : i3 = Subtype.fintype fun u => cb u ∉ H := Subsingleton.elim _ _
  exact h

end Val

/-! ## the relative angles are uniform -/

theorem mp_relb {n : ℕ} [NeZero n] : MeasurePreserving (rel (n := n)) (Measure.pi fun _ => haarC) (Measure.pi fun _ : frB n => bet) := by
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have e : Measure.pi (fun _ : frB n => bet) = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card (frB n)) • (volume : Measure (frB n → ℝ)).restrict (boxA n) := by
    unfold bet
    rw [StP.pi_sm _ ENNReal.ofReal_ne_top, ← Measure.restrict_pi_pi, ← CrP.box_pi, ← ENNReal.ofReal_pow (by positivity), volume_pi]
  rw [e]
  exact CrP.mp_rel

/-- the number of the free bonds that start in a block. -/
theorem cnt_bd {n : ℕ} [NeZero n] (y : Si n) : ∑ b : frB n, (if bl b.1.1 = y then 1 else 0) = 248 := by
  have h1 := LaP.cnt_block y
  rw [Fintype.sum_sum_type] at h1
  have hs : ∀ f : Si (5 * n) → ℕ, ∑ x, (if bl x = y then f x else 0) = ∑ t : Offs, f (pt y t) := fun f => by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun x => off x) (fun t => pt y t) (fun _ _ => mem_univ _) (fun t _ => ?_) (fun x hx => ?_) (fun t _ => AvP.off_pt y t) (fun x hx => ?_)
    · simp [AvP.bl_pt]
    · rw [← (mem_filter.1 hx).2]; exact AvP.pt_bl_off x
    · show f x = f (pt y (off x)); rw [← (mem_filter.1 hx).2, AvP.pt_bl_off]
  have h2 : ∑ p : Si (5 * n) × Fin 2, (if bl (cbL (Sum.inl p : Lb n)) = y then 1 else 0) = 250 := by
    rw [Fintype.sum_prod_type]
    show ∑ x : Si (5 * n), ∑ i : Fin 2, (if bl x = y then 1 else 0) = 250
    have e : ∀ x : Si (5 * n), ∑ i : Fin 2, (if bl x = y then 1 else 0) = if bl x = y then 2 else 0 := fun x => by split_ifs <;> simp
    simp only [e]
    rw [hs fun _ => 2]; simp
  rw [h2] at h1
  have h3 : ∑ b : frB n, (if bl (cbL (Sum.inr b : Lb n)) = y then 1 else 0) = 248 := by omega
  exact h3

theorem cnt_bl {n : ℕ} [NeZero n] (R : Finset (Si n)) (H : Finset (Si (5 * n))) (hH : ∀ x, x ∈ H ↔ bl x ∈ R) : (univ.filter fun b : frB n => b.1.1 ∉ H).card = 248 * (univ \ R).card := by
  rw [Finset.card_filter]
  have e : ∀ b : frB n, (if b.1.1 ∉ H then 1 else 0) = ∑ y ∈ univ \ R, (if bl b.1.1 = y then 1 else 0) := fun b => by
    rw [Finset.sum_ite_eq]
    refine if_congr ?_ rfl rfl
    rw [hH]; simp
  simp only [e]
  rw [Finset.sum_comm]
  simp only [cnt_bd]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## the constants -/

/-- laws, small angles, the threshold of the windows. -/
structure Fct [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (K : ℝ) (h : ℕ) : Prop where
  law : ScP.Law P h
  tc : ∀ y b, |P.p.tc h (P.s h) P.c₇ y b| ≤ 1
  e_pos : 0 < P.p.eh (h + 1)
  P1 : P.P1 h = K ^ 2 * P.pk (h + 1)
  sm : P.p.eh (h + 1) * (K ^ 2 * P.pk (h + 1)) ≤ 1

theorem fct [LamR] : RLem fun _ K _ => fun {M _} _ {g} P => ∀ h, h < g.N → Fct P K h := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨Cc, hCc, HC⟩ := cenLaw δ Mc gM k hδ hMc h0 h1 F1 hol
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A hA e1 e2 _ e4 _ κ₁ ε _ _ => ⟨1, 100, le_rfl, by norm_num, fun K hK1 => ?_⟩⟩
  have hK0 : 0 < K := by linarith
  have hk2 : 0 < A.k.c₂ := A.k.c₂_pos
  refine ⟨min (A.k.c₂ / K) (1 / (Cc * K)), by positivity, fun cR hcR hcR' => ⟨min (min (min 1 A.k.c₂) (1 * cR)) (1 / K ^ 2), by positivity, fun M κ _ g P hG h hh => ?_⟩⟩
  have hη0 : 0 < min (min (min 1 A.k.c₂) (1 * cR)) (1 / K ^ 2) := by positivity
  have hη1 : min (min (min 1 A.k.c₂) (1 * cR)) (1 / K ^ 2) ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKc : K * cR ≤ A.k.c₂ := by have h2 := hcR'.trans (min_le_left _ _); rw [le_div_iff₀ hK0] at h2; linarith
  have hKc' : Cc * (K * cR) ≤ 1 := by have h2 := hcR'.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at h2; linarith
  have hst := ScP.step_ok hG hη0 hη1 hK1 hcR hKc ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) one_pos ((min_le_left _ _).trans (min_le_right _ _)) hh
  have hcen := hst.1
  rw [e1, e2, e4] at hcen
  obtain ⟨a1, _, a3, a4, a5, a6⟩ := HC M g.N h (P.s h) hh P.p P.c₇ hcen
  refine ⟨⟨fun lam y => (a1 lam y).1, fun lam y => (a1 lam y).2.1, fun lam y => (a1 lam y).2.2, a3, a4, a5⟩, fun y b => (a6 y b).trans (by rw [hG.c₇_eq]; exact hKc'), ScP.eh_pos hG _, hG.P1_eq h, ?_⟩
  have h5 := ScP.e_small hG hη0 hη1 (show h + 1 ≤ g.N by omega) (show 8 ≤ 100 by norm_num)
  have h6 : P.pk (h + 1) * P.p.eh (h + 1) ≤ 1 / K ^ 2 := h5.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h6
  linarith

/-! ## the windows in the coordinates -/

section Win

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (h : ℕ) (H : Finset (Si (side M (h + 1))))

/-- the configuration of a step from scalars and angles. -/
def Ef {n : ℕ} (y : Yy n) (q : (Si (5 * n) → ℂ) × (frB n → ℝ)) : Yy (5 * n) := (q.1, fib y.2 (lnk q.2))

theorem eff_Ef {n : ℕ} [NeZero n] (y : Yy n) (Y : Yy (5 * n)) : eff y Y = Ef y (Y.1, rel Y.2) := Prod.ext rfl (CrP.fib_rel y.2 Y.2)

theorem ms_Ef {n : ℕ} [NeZero n] (y : Yy n) : Measurable (Ef y) := by
  have h1 : Measurable fun q : (Si (5 * n) → ℂ) × (frB n → ℝ) => fib y.2 (lnk q.2) := (CrP.meas_fib_lnk y.2).comp measurable_snd
  exact measurable_fst.prodMk h1

/-- the windows of the live sites for scalars and angles. -/
def Wd' [LamR] (y : Yy (side M h)) (q : (Si (5 * side M h) → ℂ) × (frB (side M h) → ℝ)) : ℝ :=
  ∏ x ∈ univ \ H, if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) ∧ ‖q.1 x - P.p.zc h (P.s h) P.c₇ y x‖ ≤ P.P1 h ∧ ∀ b : frB (side M h), b.1.1 = x → |q.2 b - P.p.tc h (P.s h) P.c₇ y b| ≤ P.p.eh (h + 1) * P.P1 h then 1 else 0

variable {P h H} {K : ℝ}

theorem ms_Wd' [LamR] (y : Yy (side M h)) : Measurable (Wd' P h H y) := by
  unfold Wd'
  refine Finset.measurable_prod _ fun x _ => Measurable.ite ?_ measurable_const measurable_const
  refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le (((measurable_pi_apply x).comp measurable_fst).sub measurable_const).norm measurable_const
  · have h1 : {q : (Si (5 * side M h) → ℂ) × (frB (side M h) → ℝ) | ∀ b : frB (side M h), b.1.1 = x → |q.2 b - P.p.tc h (P.s h) P.c₇ y b| ≤ P.p.eh (h + 1) * P.P1 h} = ⋂ b : frB (side M h), {q | b.1.1 = x → |q.2 b - P.p.tc h (P.s h) P.c₇ y b| ≤ P.p.eh (h + 1) * P.P1 h} := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_iInter]
    refine (congrArg MeasurableSet h1).mpr (MeasurableSet.iInter fun b => ?_)
    by_cases hb : b.1.1 = x
    · have h2 : MeasurableSet {q : (Si (5 * side M h) → ℂ) × (frB (side M h) → ℝ) | |q.2 b - P.p.tc h (P.s h) P.c₇ y b| ≤ P.p.eh (h + 1) * P.P1 h} := measurableSet_le (((measurable_pi_apply b).comp measurable_snd).sub measurable_const).abs measurable_const
      refine (congrArg MeasurableSet ?_).mpr h2
      ext q; exact ⟨fun H' => H' hb, fun H' _ => H'⟩
    · refine (congrArg MeasurableSet ?_).mpr MeasurableSet.univ
      ext q; exact ⟨fun _ => trivial, fun _ h' => absurd h' hb⟩

/-- on the box of the angles the windows of the sum over structures are these windows. -/
theorem wnS_Ef [LamR] (hF : Fct P K h) (y : Yy (side M h)) (q : (Si (5 * side M h) → ℂ) × (frB (side M h) → ℝ)) (hq : ∀ b : frB (side M h), b.1.1 ∉ H → q.2 b ∈ Set.Ioc (-Real.pi) Real.pi) : P.wnS K h H (Ef (n := side M h) y q) y = Wd' P h H y q := by
  unfold RPar.wnS Wd'
  refine prod_congr rfl fun x hx => ?_
  have hxH : x ∉ H := (mem_sdiff.1 hx).2
  unfold RPar.winL
  refine if_congr (and_congr Iff.rfl ?_) rfl rfl
  unfold Par.labLe
  have h1 : (axY (n := side M h) (Ef (n := side M h) y q)).1 = q.1 := FsP.axY_fib1 q.1 y.2 (lnk q.2)
  have h2 : ∀ b : frB (side M h), b.1.1 = x → rel (n := side M h) (axY (n := side M h) (Ef (n := side M h) y q)).2 b = q.2 b := by
    intro b hb
    have e1 : axgC (n := side M h) (fib y.2 (lnk q.2)) = fun _ => 1 := funext fun x => by
      unfold axgC axg
      rw [AvP.axial_fib y.2 (lnk q.2)]
      exact Circle.coe_injective ((AvP.toC_coe (w := 1) norm_one).trans Circle.coe_one.symm)
    have e2 : axY (n := side M h) (Ef (n := side M h) y q) = Ef (n := side M h) y q := by
      show gY (axgC (n := side M h) (fib y.2 (lnk q.2))) (Ef (n := side M h) y q) = _
      rw [e1]
      exact ScP.gY_one (m := 5 * side M h) _
    rw [e2]
    refine (AdS.rel_fib y.2 q.2 b).trans ?_
    have h3 := hq b (by rw [hb]; exact hxH)
    exact Circle.arg_exp h3.1 h3.2
  rw [h1, hF.P1]
  refine and_congr Iff.rfl (forall_congr' fun b => forall_congr' fun hb => ?_)
  rw [h2 b hb]

/-- where the windows are not 0 the live angles lie in the box. -/
theorem Wd'_sup [LamR] (hF : Fct P K h) (y : Yy (side M h)) (q : (Si (5 * side M h) → ℂ) × (frB (side M h) → ℝ)) (h0 : Wd' P h H y q ≠ 0) (b : frB (side M h)) (hb : b.1.1 ∉ H) : q.2 b ∈ Set.Ioc (-Real.pi) Real.pi := by
  have h1 := prod_ne_zero_iff.1 h0 b.1.1 (mem_sdiff.2 ⟨mem_univ _, hb⟩)
  have h2 : |q.2 b - P.p.tc h (P.s h) P.c₇ y b| ≤ P.p.eh (h + 1) * P.P1 h := by
    by_contra h9
    refine h1 (if_neg fun H' => h9 (H'.2.2 b rfl))
  have h3 := hF.tc y b
  have h4 := hF.sm
  rw [hF.P1] at h2
  have h5 := Real.pi_gt_three
  rw [abs_le] at h2 h3
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem exl_exL (v : LX h H) (u : Lb (side M h)) : exl (S := Si (5 * side M h)) (B := frB (side M h)) H cbL v u = exL v u := by
  unfold exL
  by_cases hu : cbL u ∉ H
  · rw [dif_pos hu]; exact exl_pos (S := Si (5 * side M h)) (B := frB (side M h)) hu
  · rw [dif_neg hu]; exact exl_neg (S := Si (5 * side M h)) (B := frB (side M h)) hu

/-- the windows in the live labels. -/
theorem Wd'_Psi [LamR] (hF : Fct P K h) (y : Yy (side M h)) (p : HX h H × LX h H) :
    Wd' P h H y (Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1)) p) = P.wnG h H y (exL p.2) := by
  unfold Wd' RPar.wnG
  refine prod_congr rfl fun x hx => ?_
  have hxH : x ∉ H := (mem_sdiff.1 hx).2
  have he := hF.e_pos
  have h1 : ∀ q : (Si (5 * side M h) → ℂ) × (frB (side M h) → ℝ), q = Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1)) p →
      (‖q.1 x - P.p.zc h (P.s h) P.c₇ y x‖ = Real.sqrt (exL p.2 (Sum.inl (x, 0)) ^ 2 + exL p.2 (Sum.inl (x, 1)) ^ 2) ∧ ∀ b : frB (side M h), b.1.1 = x → q.2 b - P.p.tc h (P.s h) P.c₇ y b = P.p.eh (h + 1) * exL p.2 (Sum.inr b)) := by
    rintro q rfl
    refine ⟨?_, fun b hb => ?_⟩
    · have e1 : (Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1)) p).1 x = P.p.zc h (P.s h) P.c₇ y x + ((exL p.2 (Sum.inl (x, 0)) : ℂ) + Complex.I * (exL p.2 (Sum.inl (x, 1)) : ℂ)) := by
        refine (Psi1l (S := Si (5 * side M h)) (B := frB (side M h)) hxH).trans ?_
        rw [exl_exL, exl_exL]
      rw [e1, add_sub_cancel_left, mul_comm Complex.I, Complex.norm_add_mul_I]
    · have hbH : b.1.1 ∉ H := by rw [hb]; exact hxH
      have e1 : (Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1)) p).2 b = P.p.tc h (P.s h) P.c₇ y b + P.p.eh (h + 1) * exL p.2 (Sum.inr b) := by
        refine (Psi2l (S := Si (5 * side M h)) (B := frB (side M h)) (base := fun b => b.1.1) hbH).trans ?_
        rw [exl_exL]
      rw [e1, add_sub_cancel_left]
  obtain ⟨h2, h3⟩ := h1 _ rfl
  unfold RPar.wn
  by_cases hR : P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x)
  · rw [if_pos hR]
    refine if_congr ?_ rfl rfl
    rw [and_iff_right hR, h2]
    refine and_congr Iff.rfl (forall_congr' fun b => forall_congr' fun hb => ?_)
    rw [h3 b hb, abs_mul, abs_of_pos he]
    exact mul_le_mul_iff_right₀ he
  · rw [if_neg hR, if_neg fun H' => hR H'.1]

/-- the configuration of a step in held variables and live labels. -/
theorem cnX_Psi [LamR] (y : Yy (side M h)) (p : HX h H × LX h H) :
    P.cnX h H y p = Ef (n := side M h) y (Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1)) p) := by
  rw [OsP.cnX_eq]
  refine Prod.ext (funext fun x => ?_) (congrArg (fun f => fib y.2 (lnk f)) (funext fun b => ?_))
  · by_cases hx : x ∈ H
    · refine (if_pos hx).trans (Eq.trans ?_ (Psi1h (S := Si (5 * side M h)) (B := frB (side M h)) (tc := P.p.tc h (P.s h) P.c₇ y) (e := P.p.eh (h + 1)) hx).symm)
      exact dif_pos hx
    · refine (if_neg hx).trans (Eq.trans ?_ (Psi1l (S := Si (5 * side M h)) (B := frB (side M h)) (tc := P.p.tc h (P.s h) P.c₇ y) (e := P.p.eh (h + 1)) hx).symm)
      rw [exl_exL, exl_exL]
  · by_cases hx : b.1.1 ∈ H
    · refine (if_pos hx).trans (Eq.trans ?_ (Psi2h (S := Si (5 * side M h)) (B := frB (side M h)) (base := fun b => b.1.1) hx).symm)
      exact dif_pos hx
    · refine (if_neg hx).trans (Eq.trans ?_ (Psi2l (S := Si (5 * side M h)) (B := frB (side M h)) (base := fun b => b.1.1) hx).symm)
      rw [exl_exL]
      rfl

/-! ## the two theorems at one step -/

/-- the integral over the raw fields of a step is an integral over scalars and independent uniform angles. -/
theorem lint_raw {n : ℕ} [NeZero n] (G : (Si (5 * n) → ℂ) × (frB n → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ Y : Yy (5 * n), G (Y.1, rel Y.2) ∂(volY (5 * n)) = ∫⁻ q, G q ∂((volume : Measure (Si (5 * n) → ℂ)).prod (Measure.pi fun _ : frB n => bet)) := by
  have h1 := (MeasurePreserving.id (volume : Measure (Si (5 * n) → ℂ))).prod (mp_relb (n := n))
  exact h1.lintegral_comp hG

theorem step_var [LamR] (hF : Fct P K h) (R : Finset (Si (side M h))) (hH : ∀ x, x ∈ H ↔ bl (n := side M h) x ∈ R) (y : Yy (side M h)) :
    Measure.map (fun Y : Yy (5 * side M h) => eff y Y) ((volY (5 * side M h)).withDensity fun Y => ENNReal.ofReal (P.wnS K h H (eff y Y) y)) =
    ENNReal.ofReal ((P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ R).card)) • Measure.map (P.cnX h H y) (((mHX h H).prod (volume : Measure (LX h H))).withDensity fun p => ENNReal.ofReal (P.wnG h H y (exL p.2))) := by
  have he := hF.e_pos
  have m1 := OsP.ms_effy (n := side M h) y
  have m2 := OsP.ms_wnSy (H := H) (K := K) hF.law y
  have m3 : Measurable fun p : HX h H × LX h H => (P.cnX h H y p : Yy (5 * side M h)) := OsP.ms_cnXy (H := H) hF.law y
  have m4 := OsP.ms_wnGy (H := H) hF.law y
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  -- the function of the scalars and angles
  let G : (Si (5 * side M h) → ℂ) × (frB (side M h) → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal (Wd' P h H y q) * f (Ef (n := side M h) y q)
  have hG : Measurable G := (ms_Wd' y).ennreal_ofReal.mul (hf.comp (ms_Ef y))
  have hL : ∫⁻ Z, f Z ∂(Measure.map (fun Y : Yy (5 * side M h) => eff y Y) ((volY (5 * side M h)).withDensity fun Y => ENNReal.ofReal (P.wnS K h H (eff y Y) y))) =
      ∫⁻ q, G q ∂((volume : Measure (Si (5 * side M h) → ℂ)).prod (Measure.pi fun _ : frB (side M h) => bet)) := by
    rw [lintegral_map hf m1, lintegral_withDensity_eq_lintegral_mul (g := fun Y : Yy (5 * side M h) => f (eff y Y)) _ m2.ennreal_ofReal (hf.comp m1), ← lint_raw (n := side M h) G hG]
    refine lintegral_congr fun Y => ?_
    have h1 : eff y Y = Ef (n := side M h) y (Y.1, rel Y.2) := eff_Ef y Y
    have h2 : P.wnS K h H (Ef (n := side M h) y (Y.1, rel Y.2)) y = Wd' P h H y (Y.1, rel Y.2) := wnS_Ef hF y (Y.1, rel Y.2) fun b _ => CrP.rel_box Y.2 b
    show ENNReal.ofReal (P.wnS K h H (eff y Y) y) * f (eff y Y) = ENNReal.ofReal (Wd' P h H y (Y.1, rel Y.2)) * f (Ef (n := side M h) y (Y.1, rel Y.2))
    rw [h1, h2]
  have hR : ∫⁻ Z, f Z ∂(Measure.map (P.cnX h H y) (((mHX h H).prod (volume : Measure (LX h H))).withDensity fun p => ENNReal.ofReal (P.wnG h H y (exL p.2)))) =
      ∫⁻ q, G q ∂((volume : Measure (Si (5 * side M h) → ℂ)).prod (Measure.pi (nub (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) (P.p.eh (h + 1))))) := by
    have h1 : MeasurePreserving (Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1))) ((mHX h H).prod (volume : Measure (LX h H)))
      ((volume : Measure (Si (5 * side M h) → ℂ)).prod (Measure.pi (nub (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) (P.p.eh (h + 1))))) :=
      mp_PsiI (S := Si (5 * side M h)) (B := frB (side M h)) (H := H) (base := fun b => b.1.1) (cb := cbL) (fun _ _ => rfl) (fun _ => rfl) _ _ _ he
    refine Eq.trans ?_ (h1.lintegral_comp hG)
    refine (lintegral_map hf m3).trans ?_
    refine (lintegral_withDensity_eq_lintegral_mul (g := fun p : HX h H × LX h H => f (P.cnX h H y p)) _ m4.ennreal_ofReal (hf.comp m3)).trans ?_
    have h9 : ∀ p : HX h H × LX h H, ENNReal.ofReal (P.wnG h H y (exL p.2)) * f (P.cnX h H y p) = G (Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1)) p) := by
      intro p
      show _ = ENNReal.ofReal (Wd' P h H y (Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1)) p)) * f (Ef (n := side M h) y _)
      rw [Wd'_Psi hF y p, cnX_Psi y p]
    exact congrArg (fun F : HX h H × LX h H → ℝ≥0∞ => ∫⁻ p, F p ∂((mHX h H).prod (volume : Measure (LX h H)))) (funext h9)
  have hC' : (univ.filter fun b : frB (side M h) => b.1.1 ∉ H).card = 248 * (univ \ R).card := by
    have h7 := cnt_bl (n := side M h) R H hH
    refine Eq.trans ?_ h7
    congr 1
    ext b
    simp only [ScP.mem_flt]
    exact Iff.rfl
  have hC : ENNReal.ofReal ((P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ R).card)) = ENNReal.ofReal (P.p.eh (h + 1) / (2 * Real.pi)) ^ (univ.filter fun b : frB (side M h) => b.1.1 ∉ H).card := by
    rw [hC', ENNReal.ofReal_pow (by positivity)]
  have h5 := lint_nub (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) he G hG fun q hq b hb => by
    have h6 : Wd' P h H y q ≠ 0 := by
      intro h7
      apply hq
      show ENNReal.ofReal (Wd' P h H y q) * _ = 0
      rw [h7, ENNReal.ofReal_zero, zero_mul]
    exact Wd'_sup hF y q h6 b hb
  have h8 : ∫⁻ q, G q ∂((volume : Measure (Si (5 * side M h) → ℂ)).prod (Measure.pi fun _ : frB (side M h) => bet)) = ENNReal.ofReal ((P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ R).card)) *
      ∫⁻ q, G q ∂((volume : Measure (Si (5 * side M h) → ℂ)).prod (Measure.pi (nub (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) (P.p.eh (h + 1))))) := by
    rw [hC, ← h5]
    congr!
  refine hL.trans (Eq.trans ?_ (lintegral_smul_measure _ _).symm)
  exact h8.trans (congrArg (fun z => ENNReal.ofReal ((P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ R).card)) * z) hR.symm)

theorem win_eq [LamR] (hF : Fct P K h) (y : Yy (side M h)) (p : HX h H × LX h H) (h0 : P.wnG h H y (exL p.2) ≠ 0) : P.wnS K h H (P.cnX h H y p) y = 1 := by
  have h1 := Wd'_Psi hF y p
  have h2 : Wd' P h H y (Psi (S := Si (5 * side M h)) (B := frB (side M h)) H (fun b => b.1.1) cbL (P.p.zc h (P.s h) P.c₇ y) (P.p.tc h (P.s h) P.c₇ y) (P.p.eh (h + 1)) p) ≠ 0 := by rw [h1]; exact h0
  rw [cnX_Psi y p]
  refine (wnS_Ef hF y _ fun b hb => Wd'_sup hF y _ h2 b hb).trans ?_
  rw [h1]
  rcases OsP.wnG_01 (P := P) (H := H) y (exL p.2) with h3 | h3
  · exact absurd h3 h0
  · exact h3

end Win

end SvP

/-- **one step in held and live labels.** -/
theorem stepVar [LamR] : StepVar := RLem.impG SvP.fct fun _ _ _ _ _ _ _ _ _ _ H h hh R H' hH y => SvP.step_var (H h hh) R hH y

/-- where the windows of the live labels are not 0 the others are 1. -/
theorem winEq [LamR] : WinEq := RLem.impG SvP.fct fun _ _ _ _ _ _ _ _ _ _ H h hh _ _ _ y p h0 => SvP.win_eq (H h hh) y p h0

end

end PaperLean

#print axioms PaperLean.stepVar
#print axioms PaperLean.winEq
