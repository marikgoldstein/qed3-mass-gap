import PaperOnen
import PaperIter
import PaperRepProof
import PaperSchProof
import PaperUnrProof

/-!
# The density of one structure, assembly, part A: the steps as a chain in the held and live labels
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace OsP

section StepA

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {H : Finset (Si (side M (h + 1)))}

instance sf_mHX (h : ℕ) (H : Finset (Si (side M (h + 1)))) : SigmaFinite (mHX (M := M) h H) := by
  haveI h1 : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume.restrict (Set.Ioc (-Real.pi) Real.pi) : Measure ℝ)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold mHX
  infer_instance

/-- the configuration of a step in terms of its held labels. -/
theorem cnf_held [LamR] {N : ℕ} (p : Par M N) (s : ℕ) (c₇ : ℝ) (w : Wd M) (q : (Si (side M (h + 1)) → ℂ) × (frB (side M h) → ℝ)) (e : w h = q) (y : Yy (side M h)) (l : Lb (side M h) → ℝ) :
    p.cnf h s c₇ H w y l = (fun x => if x ∈ H then q.1 x else p.zc h s c₇ y x + ((l (Sum.inl (x, 0)) : ℂ) + Complex.I * (l (Sum.inl (x, 1)) : ℂ)),
      fib y.2 (lnk fun b => if b.1.1 ∈ H then q.2 b else p.tc h s c₇ y b + p.ek h * l (Sum.inr b))) := by
  subst e; rfl

theorem cnX_eq [LamR] (y : Yy (side M h)) (p : HX h H × LX h H) : P.cnX h H y p = (fun x => if x ∈ H then (exH p.1).1 x else P.p.zc h (P.s h) P.c₇ y x + ((exL p.2 (Sum.inl (x, 0)) : ℂ) + Complex.I * (exL p.2 (Sum.inl (x, 1)) : ℂ)),
      fib y.2 (lnk fun b => if b.1.1 ∈ H then (exH p.1).2 b else P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * exL p.2 (Sum.inr b))) :=
  cnf_held P.p (P.s h) P.c₇ _ (exH p.1) (dif_pos rfl) y (exL p.2)

/-- measurability of the configuration of a step in the new field and the variables. -/
theorem ms_cnX [LamR] (L : ScP.Law P h) : Measurable fun q : Yy (side M h) × (HX h H × LX h H) => P.cnX h H q.1 q.2 := by
  have hq1 : ∀ x : {x : Si (side M (h + 1)) // x ∈ H}, Measurable fun q : Yy (side M h) × (HX h H × LX h H) => q.2.1.1 x := fun x => (measurable_pi_apply x).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hq2 : ∀ b : {b : frB (side M h) // b.1.1 ∈ H}, Measurable fun q : Yy (side M h) × (HX h H × LX h H) => q.2.1.2 b := fun b => (measurable_pi_apply b).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hv : ∀ u, Measurable fun q : Yy (side M h) × (HX h H × LX h H) => exL q.2.2 u := by
    intro u
    unfold exL
    by_cases e : cbL u ∉ H
    · simp only [dif_pos e]; exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    · simp only [dif_neg e]; exact measurable_const
  have hy : Measurable fun q : Yy (side M h) × (HX h H × LX h H) => q.1 := measurable_fst
  simp only [cnX_eq]
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) ?_
  · by_cases hx : x ∈ H
    · simp only [if_pos hx, exH, dif_pos hx]; exact hq1 _
    · simp only [if_neg hx]
      exact ((L.mz x).comp hy).add ((Complex.measurable_ofReal.comp (hv _)).add ((Complex.measurable_ofReal.comp (hv _)).const_mul _))
  · have h3 : Measurable fun q : Yy (side M h) × (HX h H × LX h H) => (fun b : frB (side M h) => if b.1.1 ∈ H then (exH q.2.1).2 b else P.p.tc h (P.s h) P.c₇ q.1 b + P.p.ek h * exL q.2.2 (Sum.inr b)) := by
      refine measurable_pi_iff.2 fun b => ?_
      by_cases hb : b.1.1 ∈ H
      · simp only [if_pos hb, exH, dif_pos hb]; exact hq2 _
      · simp only [if_neg hb]; exact ((L.mt b).comp hy).add ((hv _).const_mul _)
    have h4 : Measurable fun q : Yy (side M h) × (HX h H × LX h H) => q.1.2 := measurable_snd.comp hy
    have h5 := CrP.meas_lnk.comp h3
    have h6 := AvP.meas_fib.comp (h4.prodMk h5)
    exact h6

theorem ms_wnG [LamR] (L : ScP.Law P h) : Measurable fun q : Yy (side M h) × (HX h H × LX h H) => P.wnG h H q.1 (exL q.2.2) := by
  have hv : ∀ u, Measurable fun q : Yy (side M h) × (HX h H × LX h H) => exL q.2.2 u := by
    intro u
    unfold exL
    by_cases e : cbL u ∉ H
    · simp only [dif_pos e]; exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    · simp only [dif_neg e]; exact measurable_const
  have hy : Measurable fun q : Yy (side M h) × (HX h H × LX h H) => q.1 := measurable_fst
  unfold RPar.wnG
  refine Finset.measurable_prod _ fun x _ => Measurable.ite ((L.mr _).preimage hy) ?_ measurable_const
  unfold RPar.wn
  refine Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_setOf.2 (Measurable.and ?_ (Measurable.forall fun b => Measurable.imp measurable_const ?_))
  · exact measurableSet_setOf.1 (measurableSet_le ((((hv _).pow_const 2).add ((hv _).pow_const 2)).sqrt) measurable_const)
  · exact measurableSet_setOf.1 (measurableSet_le (hv _).abs measurable_const)

theorem ms_wnS [LamR] (L : ScP.Law P h) (K : ℝ) : Measurable fun p : Yy (5 * side M h) × Yy (side M h) => P.wnS K h H p.1 p.2 := by
  unfold RPar.wnS
  exact Finset.measurable_prod _ fun x _ => ScP.ms_winL L _ x

theorem wnS_01 [LamR] (K : ℝ) (Y : Yy (side M (h + 1))) (y : Yy (side M h)) : P.wnS K h H Y y = 0 ∨ P.wnS K h H Y y = 1 := by
  by_cases h0 : ∀ x ∈ univ \ H, P.winL h (K ^ 2 * P.pk (h + 1)) Y y x = 1
  · exact Or.inr (prod_eq_one h0)
  · push Not at h0
    obtain ⟨x, hx, h1⟩ := h0
    refine Or.inl (prod_eq_zero hx ?_)
    unfold RPar.winL at h1 ⊢
    by_contra h2
    split_ifs at h1 h2
    · exact h1 rfl
    · exact h2 rfl

theorem wnG_01 (y : Yy (side M h)) (l : Lb (side M h) → ℝ) : P.wnG h H y l = 0 ∨ P.wnG h H y l = 1 := by
  by_cases h0 : ∀ x ∈ univ \ H, (if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x l else 0) = 1
  · exact Or.inr (prod_eq_one h0)
  · push Not at h0
    obtain ⟨x, hx, h1⟩ := h0
    refine Or.inl (prod_eq_zero hx ?_)
    by_contra h2
    unfold RPar.wn at h1 h2
    split_ifs at h1 h2
    · exact h1 rfl
    · exact h2 rfl
    · exact h2 rfl

/-- the constant of a step. -/
def cst (P : RPar g) (h : ℕ) (R : Finset (Si (side M h))) : ℝ := (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ R).card)

/-- the kernel of a step at the configuration `Z` of the height `h+1`. -/
def kr {n : ℕ} [NeZero n] (Z : Yy (5 * n)) (y : Yy n) : ℝ := kerD (cl Z.2) Z.1 y.1

theorem ms_kr {n : ℕ} [NeZero n] : Measurable fun p : Yy (5 * n) × Yy n => kr p.1 p.2 := by
  have a1 : Measurable fun p : Yy (5 * n) × Yy n => p.1 := measurable_fst
  have a2 : Measurable fun p : Yy (5 * n) × Yy n => p.2.1 := measurable_fst.comp measurable_snd
  have h1 := AvP.meas_kerD_cl.comp (a1.prodMk a2)
  exact h1

theorem kr_nn {n : ℕ} [NeZero n] (Z : Yy (5 * n)) (y : Yy n) : 0 ≤ kr Z y := AvP.kerD_nonneg _ _ _

variable {R : Finset (Si (side M h))} {K : ℝ}

theorem ms_effy {n : ℕ} [NeZero n] (y : Yy n) : Measurable fun Y : Yy (5 * n) => eff y Y := (RpP.ms_eff (n := n)).comp measurable_prodMk_left

theorem ms_wnSy [LamR] (L : ScP.Law P h) (y : Yy (side M h)) : Measurable fun Y : Yy (5 * side M h) => P.wnS K h H (eff y Y) y := by
  have h1 := (ms_wnS (H := H) L K).comp ((ms_effy y).prodMk (measurable_const (a := y)))
  exact h1
theorem ms_cnXy [LamR] (L : ScP.Law P h) (y : Yy (side M h)) : Measurable fun p : HX h H × LX h H => P.cnX h H y p := by
  have h1 := (ms_cnX (H := H) L).comp (measurable_prodMk_left (x := y))
  exact h1
theorem ms_wnGy [LamR] (L : ScP.Law P h) (y : Yy (side M h)) : Measurable fun p : HX h H × LX h H => P.wnG h H y (exL p.2) := by
  have h1 := (ms_wnG (H := H) L).comp (measurable_prodMk_left (x := y))
  exact h1

end StepA

/-! ## two measures with densities that have the same image -/

section Dens

variable {X1 X2 Z : Type} [MeasurableSpace X1] [MeasurableSpace X2] [MeasurableSpace Z] {μ1 : Measure X1} {μ2 : Measure X2} {a1 : X1 → Z} {a2 : X2 → Z} {w1 : X1 → ℝ} {w2 : X2 → ℝ} {c : ℝ}

theorem dens_b (h1 : Measurable a1) (h2 : Measurable a2) (k1 : Measurable w1) (k2 : Measurable w2) (n1 : ∀ x, 0 ≤ w1 x) (n2 : ∀ x, 0 ≤ w2 x) (hc : 0 ≤ c)
    (hE : Measure.map a1 (μ1.withDensity fun x => ENNReal.ofReal (w1 x)) = ENNReal.ofReal c • Measure.map a2 (μ2.withDensity fun x => ENNReal.ofReal (w2 x))) (f : Z → ℂ) (hf : Measurable f) :
    ∫ x, f (a1 x) * (w1 x : ℂ) ∂μ1 = (c : ℂ) * ∫ x, f (a2 x) * (w2 x : ℂ) ∂μ2 := by
  have e1 : ∫ z, f z ∂(Measure.map a1 (μ1.withDensity fun x => ENNReal.ofReal (w1 x))) = ∫ x, f (a1 x) * (w1 x : ℂ) ∂μ1 := by
    rw [integral_map h1.aemeasurable hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (w1 x)) k1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show (ENNReal.ofReal (w1 x)).toReal • f (a1 x) = _
    rw [ENNReal.toReal_ofReal (n1 x), Complex.real_smul, mul_comm]
  have e2 : ∫ z, f z ∂(ENNReal.ofReal c • Measure.map a2 (μ2.withDensity fun x => ENNReal.ofReal (w2 x))) = (c : ℂ) * ∫ x, f (a2 x) * (w2 x : ℂ) ∂μ2 := by
    rw [integral_smul_measure, integral_map h2.aemeasurable hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (w2 x)) k2.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ENNReal.toReal_ofReal hc, Complex.real_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show (ENNReal.ofReal (w2 x)).toReal • f (a2 x) = _
    rw [ENNReal.toReal_ofReal (n2 x), Complex.real_smul, mul_comm]
  rw [← e1, ← e2, hE]

theorem dens_l (h1 : Measurable a1) (h2 : Measurable a2) (k1 : Measurable w1) (k2 : Measurable w2)
    (hE : Measure.map a1 (μ1.withDensity fun x => ENNReal.ofReal (w1 x)) = ENNReal.ofReal c • Measure.map a2 (μ2.withDensity fun x => ENNReal.ofReal (w2 x))) (f : Z → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (a1 x) * ENNReal.ofReal (w1 x) ∂μ1 = ENNReal.ofReal c * ∫⁻ x, f (a2 x) * ENNReal.ofReal (w2 x) ∂μ2 := by
  have e1 : ∫⁻ z, f z ∂(Measure.map a1 (μ1.withDensity fun x => ENNReal.ofReal (w1 x))) = ∫⁻ x, f (a1 x) * ENNReal.ofReal (w1 x) ∂μ1 := by
    rw [lintegral_map hf h1, lintegral_withDensity_eq_lintegral_mul (g := fun x => f (a1 x)) _ k1.ennreal_ofReal (hf.comp h1)]
    exact lintegral_congr fun x => mul_comm _ _
  have e2 : ∫⁻ z, f z ∂(ENNReal.ofReal c • Measure.map a2 (μ2.withDensity fun x => ENNReal.ofReal (w2 x))) = ENNReal.ofReal c * ∫⁻ x, f (a2 x) * ENNReal.ofReal (w2 x) ∂μ2 := by
    rw [lintegral_smul_measure, lintegral_map hf h2, lintegral_withDensity_eq_lintegral_mul (g := fun x => f (a2 x)) _ k2.ennreal_ofReal (hf.comp h2), smul_eq_mul]
    exact congrArg _ (lintegral_congr fun x => mul_comm _ _)
  rw [← e1, ← e2, hE]

end Dens

section StepB

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {H : Finset (Si (side M (h + 1)))} {R : Finset (Si (side M h))} {K : ℝ}

theorem wnS_nn [LamR] (Y : Yy (side M (h + 1))) (y : Yy (side M h)) : 0 ≤ P.wnS K h H Y y := by rcases wnS_01 (P := P) (H := H) K Y y with e | e <;> rw [e]; norm_num
theorem wnG_nn (y : Yy (side M h)) (l : Lb (side M h) → ℝ) : 0 ≤ P.wnG h H y l := by rcases wnG_01 (P := P) (H := H) y l with e | e <;> rw [e]; norm_num

/-- the statement `StepVar` at one height. -/
def SV [LamR] (P : RPar g) (K : ℝ) (h : ℕ) (R : Finset (Si (side M h))) (H : Finset (Si (side M (h + 1)))) : Prop := ∀ y : Yy (side M h),
  Measure.map (fun Y : Yy (5 * side M h) => eff y Y) ((volY (5 * side M h)).withDensity fun Y => ENNReal.ofReal (P.wnS K h H (eff y Y) y)) =
    ENNReal.ofReal (cst P h R) • Measure.map (P.cnX h H y) (((mHX h H).prod (volume : Measure (LX h H))).withDensity fun p => ENNReal.ofReal (P.wnG h H y (exL p.2)))

/-- one step for complex functions. -/
theorem step_b [LamR] (L : ScP.Law P h) (hc : 0 ≤ cst P h R) (hE : SV P K h R H) (y : Yy (side M h)) (f : Yy (5 * side M h) → ℂ) (hf : Measurable f) :
    ∫ Y, f (eff y Y) * (P.wnS K h H (eff y Y) y : ℂ) ∂(volY (5 * side M h)) = (cst P h R : ℂ) * ∫ p, f (P.cnX h H y p) * (P.wnG h H y (exL p.2) : ℂ) ∂((mHX h H).prod (volume : Measure (LX h H))) :=
  dens_b (Z := Yy (5 * side M h)) (ms_effy y) (ms_cnXy (H := H) L y) (ms_wnSy (H := H) (K := K) L y) (ms_wnGy (H := H) L y) (fun _ => wnS_nn _ _) (fun _ => wnG_nn _ _) hc (hE y) f hf

/-- one step for functions with values in `[0, ∞]`. -/
theorem step_l [LamR] (L : ScP.Law P h) (hE : SV P K h R H) (y : Yy (side M h)) (f : Yy (5 * side M h) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ Y, f (eff y Y) * ENNReal.ofReal (P.wnS K h H (eff y Y) y) ∂(volY (5 * side M h)) = ENNReal.ofReal (cst P h R) * ∫⁻ p, f (P.cnX h H y p) * ENNReal.ofReal (P.wnG h H y (exL p.2)) ∂((mHX h H).prod (volume : Measure (LX h H))) :=
  dens_l (Z := Yy (5 * side M h)) (ms_effy y) (ms_cnXy (H := H) L y) (ms_wnSy (H := H) (K := K) L y) (ms_wnGy (H := H) L y) (hE y) f hf

end StepB

/-! ## the densities as a chain -/

section Rec

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the density at the height `i` after `k` steps from the height `i + k`, for factors `θ` of the steps; the same with values in `[0, ∞]`. -/
def Fd (θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℂ) : (k i : ℕ) → Yy (side M i) → ℂ
  | 0, _ => fun _ => 1
  | k + 1, i => fun y => ∫ Y : Yy (5 * side M i), Fd θ k (i + 1) (eff y Y) * (θ i (eff y Y) y * (kr (eff y Y) y : ℂ)) ∂(volY (5 * side M i))
def Ad (Θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℝ≥0∞) : (k i : ℕ) → Yy (side M i) → ℝ≥0∞
  | 0, _ => fun _ => 1
  | k + 1, i => fun y => ∫⁻ Y : Yy (5 * side M i), Ad Θ k (i + 1) (eff y Y) * (Θ i (eff y Y) y * ENNReal.ofReal (kr (eff y Y) y)) ∂(volY (5 * side M i))

variable {θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℂ} {Θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℝ≥0∞}

theorem ms_f2' {n : ℕ} [NeZero n] : Measurable fun p : Yy n × Yy (5 * n) => ((eff p.1 p.2, p.1) : Yy (5 * n) × Yy n) := RpP.ms_f2

theorem ms_Fd (hθ : ∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => θ i p.1 p.2) : ∀ k i, Measurable (Fd θ k i) := by
  intro k
  induction k with
  | zero => intro i; exact measurable_const
  | succ k ih =>
    intro i
    have h1 : Measurable fun p : Yy (5 * side M i) × Yy (side M i) => (Fd θ k (i + 1) : Yy (5 * side M i) → ℂ) p.1 * (θ i p.1 p.2 * (kr p.1 p.2 : ℂ)) :=
      ((ih (i + 1)).comp measurable_fst).mul ((hθ i).mul (Complex.measurable_ofReal.comp ms_kr))
    have h2 := h1.comp (ms_f2' (n := side M i))
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volY (5 * side M i))).measurable

theorem ms_Ad (hΘ : ∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => Θ i p.1 p.2) : ∀ k i, Measurable (Ad Θ k i) := by
  intro k
  induction k with
  | zero => intro i; exact measurable_const
  | succ k ih =>
    intro i
    have h1 : Measurable fun p : Yy (5 * side M i) × Yy (side M i) => (Ad Θ k (i + 1) : Yy (5 * side M i) → ℝ≥0∞) p.1 * (Θ i p.1 p.2 * ENNReal.ofReal (kr p.1 p.2)) :=
      ((ih (i + 1)).comp measurable_fst).mul ((hΘ i).mul ms_kr.ennreal_ofReal)
    have h2 := h1.comp (ms_f2' (n := side M i))
    exact h2.lintegral_prod_right' (ν := volY (5 * side M i))

variable (P : RPar g) (H : ∀ h, Finset (Si (side M (h + 1)))) (R : ∀ h, Finset (Si (side M h))) (K : ℝ)

/-- the variables, the configurations, the measures of the steps. -/
abbrev TT (i : ℕ) : Type := HX i (H i) × LX i (H i)
def tau (i : ℕ) : Measure (TT H i) := (mHX i (H i)).prod (volume : Measure (LX i (H i)))
instance sf_tau (i : ℕ) : SigmaFinite (tau H i) := by unfold tau; infer_instance
def phi [LamR] (N : ℕ) (i : ℕ) (y : Yy (side M i)) (t : TT H i) : Yy (side M (i + 1)) := if i < N then P.cnX i (H i) y t else (fun _ => 0, fun _ => 1)
def t00 (i : ℕ) : TT H i := ((fun _ => 0, fun _ => 0), fun _ => 0)

/-- the factors along the chain. -/
def gg [LamR] (θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℂ) (N : ℕ) (i : ℕ) (y : Yy (side M i)) (t : TT H i) : ℂ :=
  if i < N then (cst P i (R i) : ℂ) * (θ i (P.cnX i (H i) y t) y * (kr (n := side M i) (P.cnX i (H i) y t) y : ℂ) * (P.wnG i (H i) y (exL t.2) : ℂ)) else 0
def GG' [LamR] (Θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℝ≥0∞) (N : ℕ) (i : ℕ) (y : Yy (side M i)) (t : TT H i) : ℝ≥0∞ :=
  if i < N then ENNReal.ofReal (cst P i (R i)) * (Θ i (P.cnX i (H i) y t) y * ENNReal.ofReal (kr (n := side M i) (P.cnX i (H i) y t) y) * ENNReal.ofReal (P.wnG i (H i) y (exL t.2))) else 0

variable {P H R K}

/-- **the chain**: the density at the height 0 as one integral over the held and live labels of all steps. -/
theorem path_b [LamR] {N : ℕ} (L : ∀ h, h < N → ScP.Law P h) (hc : ∀ h, 0 ≤ cst P h (R h)) (hE : ∀ h, h < N → SV P K h (R h) (H h))
    (hθ : ∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => θ i p.1 p.2) (hΘ : ∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => Θ i p.1 p.2) (hle : ∀ i Z y, ‖θ i Z y‖ₑ ≤ Θ i Z y)
    (hw : ∀ i, i < N → ∀ (Z : Yy (5 * side M i)) y, θ i Z y * (P.wnS K i (H i) Z y : ℂ) = θ i Z y) (hW : ∀ i, i < N → ∀ (Z : Yy (5 * side M i)) y, Θ i Z y * ENNReal.ofReal (P.wnS K i (H i) Z y) = Θ i Z y) (y : Yy (side M 0)) :
    Ad Θ N 0 y = ∫⁻ t : (∀ i : Fin N, TT H i), prP (fun i => Yy (side M i)) (TT H) (phi P H N) (t00 H) N (GG' P H R Θ N) (fun _ => 1) y t ∂(Measure.pi fun i : Fin N => tau H i) ∧
    (Ad Θ N 0 y ≠ ⊤ → Integrable (fun t : (∀ i : Fin N, TT H i) => prP (fun i => Yy (side M i)) (TT H) (phi P H N) (t00 H) N (gg P H R θ N) (fun _ => 1) y t) (Measure.pi fun i : Fin N => tau H i) ∧
      Fd θ N 0 y = ∫ t : (∀ i : Fin N, TT H i), prP (fun i => Yy (side M i)) (TT H) (phi P H N) (t00 H) N (gg P H R θ N) (fun _ => 1) y t ∂(Measure.pi fun i : Fin N => tau H i)) := by
  have hΦ : ∀ i, Measurable fun p : Yy (side M i) × TT H i => phi P H N i p.1 p.2 := fun i => by
    unfold phi
    by_cases hi : i < N
    · simp only [if_pos hi]; exact ms_cnX (H := H i) (L i hi)
    · simp only [if_neg hi]; exact measurable_const
  have hk : ∀ i, i < N → Measurable fun p : Yy (side M i) × TT H i => ((P.cnX i (H i) p.1 p.2, p.1) : Yy (5 * side M i) × Yy (side M i)) := fun i hi => (ms_cnX (H := H i) (L i hi)).prodMk measurable_fst
  have hg : ∀ i, Measurable fun p : Yy (side M i) × TT H i => gg P H R θ N i p.1 p.2 := fun i => by
    unfold gg
    by_cases hi : i < N
    · simp only [if_pos hi]
      have h1 := (hθ i).comp (hk i hi)
      have h2 := (ms_kr (n := side M i)).comp (hk i hi)
      have h3 := ms_wnG (H := H i) (L i hi)
      exact ((h1.mul (Complex.measurable_ofReal.comp h2)).mul (Complex.measurable_ofReal.comp h3)).const_mul _
    · simp only [if_neg hi]; exact measurable_const
  have hG : ∀ i, Measurable fun p : Yy (side M i) × TT H i => GG' P H R Θ N i p.1 p.2 := fun i => by
    unfold GG'
    by_cases hi : i < N
    · simp only [if_pos hi]
      have h1 := (hΘ i).comp (hk i hi)
      have h2 := (ms_kr (n := side M i)).comp (hk i hi)
      have h3 := ms_wnG (H := H i) (L i hi)
      exact ((h1.mul h2.ennreal_ofReal).mul h3.ennreal_ofReal).const_mul _
    · simp only [if_neg hi]; exact measurable_const
  have hgG : ∀ i y t, ‖gg P H R θ N i y t‖ₑ ≤ GG' P H R Θ N i y t := fun i y t => by
    unfold gg GG'
    split_ifs with hi
    · have k1 : ‖((kr (n := side M i) (P.cnX i (H i) y t) y : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (kr (n := side M i) (P.cnX i (H i) y t) y) := RpP.en_real (kr_nn _ _)
      rw [enorm_mul, enorm_mul, enorm_mul, RpP.en_real (hc i), k1, RpP.en_real (wnG_nn _ _)]
      gcongr
      exact hle i _ _
    · simp
  -- the recursions
  let A : ∀ i, Yy (side M i) → ℝ≥0∞ := fun i => Ad Θ (N - i) i
  let F : ∀ i, Yy (side M i) → ℂ := fun i => Fd θ (N - i) i
  have hAN : A N = fun _ => 1 := by show Ad Θ (N - N) N = _; rw [Nat.sub_self]; rfl
  have hFN : F N = fun _ => 1 := by show Fd θ (N - N) N = _; rw [Nat.sub_self]; rfl
  have hr : ∀ i, i < N → ∀ y, A i y = ∫⁻ t, GG' P H R Θ N i y t * A (i + 1) (phi P H N i y t) ∂(tau H i) := by
    intro i hi y
    have e : N - i = (N - (i + 1)) + 1 := by omega
    show Ad Θ (N - i) i y = _
    rw [e]
    have b1 : Measurable fun Z : Yy (5 * side M i) => Θ i Z y := by
      have h1 := (hΘ i).comp (measurable_prodMk_right (y := y)); exact h1
    have b2 : Measurable fun Z : Yy (5 * side M i) => kr (n := side M i) Z y := by
      have h1 := (ms_kr (n := side M i)).comp (measurable_prodMk_right (y := y)); exact h1
    have b3 : Measurable fun Z : Yy (5 * side M i) => (Ad Θ (N - (i + 1)) (i + 1) : Yy (5 * side M i) → ℝ≥0∞) Z := ms_Ad hΘ (N - (i + 1)) (i + 1)
    have h1 := step_l (L i hi) (hE i hi) y (fun Z => Ad Θ (N - (i + 1)) (i + 1) Z * (Θ i Z y * ENNReal.ofReal (kr (n := side M i) Z y))) (b3.mul (b1.mul b2.ennreal_ofReal))
    have h2 : Ad Θ ((N - (i + 1)) + 1) i y = ∫⁻ Y : Yy (5 * side M i), (Ad Θ (N - (i + 1)) (i + 1) (eff y Y) * (Θ i (eff y Y) y * ENNReal.ofReal (kr (eff y Y) y))) * ENNReal.ofReal (P.wnS K i (H i) (eff y Y) y) ∂(volY (5 * side M i)) := by
      refine lintegral_congr fun Y => ?_
      have h3 := hW i hi (eff y Y) y
      calc _ = Ad Θ (N - (i + 1)) (i + 1) (eff y Y) * ((Θ i (eff y Y) y * ENNReal.ofReal (P.wnS K i (H i) (eff y Y) y)) * ENNReal.ofReal (kr (eff y Y) y)) := by rw [h3]
        _ = _ := by ring
    rw [h2]
    refine h1.trans ?_
    have hm : Measurable fun t : TT H i => (Ad Θ (N - (i + 1)) (i + 1) (P.cnX i (H i) y t) * (Θ i (P.cnX i (H i) y t) y * ENNReal.ofReal (kr (n := side M i) (P.cnX i (H i) y t) y))) * ENNReal.ofReal (P.wnG i (H i) y (exL t.2)) := by
      have a1 := ms_cnXy (H := H i) (L i hi) y
      have a2 := (hk i hi).comp (measurable_prodMk_left (x := y))
      exact (((ms_Ad hΘ _ _).comp a1).mul (((hΘ i).comp a2).mul ((ms_kr (n := side M i)).comp a2).ennreal_ofReal)).mul (ms_wnGy (H := H i) (L i hi) y).ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun t => ?_
    unfold GG' phi
    rw [if_pos hi, if_pos hi]
    show _ = _ * Ad Θ (N - (i + 1)) (i + 1) _
    ring
  have hrF : ∀ i, i < N → ∀ y, A i y ≠ ⊤ → F i y = ∫ t, gg P H R θ N i y t * F (i + 1) (phi P H N i y t) ∂(tau H i) := by
    intro i hi y _
    have e : N - i = (N - (i + 1)) + 1 := by omega
    show Fd θ (N - i) i y = _
    rw [e]
    have b1 : Measurable fun Z : Yy (5 * side M i) => θ i Z y := by
      have h1 := (hθ i).comp (measurable_prodMk_right (y := y)); exact h1
    have b2 : Measurable fun Z : Yy (5 * side M i) => kr (n := side M i) Z y := by
      have h1 := (ms_kr (n := side M i)).comp (measurable_prodMk_right (y := y)); exact h1
    have b3 : Measurable fun Z : Yy (5 * side M i) => (Fd θ (N - (i + 1)) (i + 1) : Yy (5 * side M i) → ℂ) Z := ms_Fd hθ (N - (i + 1)) (i + 1)
    have b4 : Measurable fun Z : Yy (5 * side M i) => (kr (n := side M i) Z y : ℂ) := Complex.measurable_ofReal.comp b2
    have h1 := step_b (L i hi) (hc i) (hE i hi) y (fun Z => Fd θ (N - (i + 1)) (i + 1) Z * (θ i Z y * (kr (n := side M i) Z y : ℂ))) (b3.mul (b1.mul b4))
    have h2 : Fd θ ((N - (i + 1)) + 1) i y = ∫ Y : Yy (5 * side M i), (Fd θ (N - (i + 1)) (i + 1) (eff y Y) * (θ i (eff y Y) y * (kr (eff y Y) y : ℂ))) * (P.wnS K i (H i) (eff y Y) y : ℂ) ∂(volY (5 * side M i)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
      have h3 := hw i hi (eff y Y) y
      calc _ = Fd θ (N - (i + 1)) (i + 1) (eff y Y) * ((θ i (eff y Y) y * (P.wnS K i (H i) (eff y Y) y : ℂ)) * (kr (eff y Y) y : ℂ)) := by rw [h3]
        _ = _ := by ring
    rw [h2]
    refine h1.trans ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    unfold gg phi
    simp only [if_pos hi]
    show _ = _ * Fd θ (N - (i + 1)) (i + 1) _
    ring
  have hA1 : A 0 y = Ad Θ N 0 y := by show Ad Θ (N - 0) 0 y = _; rw [Nat.sub_zero]
  have hF1 : F 0 y = Fd θ N 0 y := by show Fd θ (N - 0) 0 y = _; rw [Nat.sub_zero]
  have c1 := chain_l N (fun i => Yy (side M i)) (TT H) (tau H) (phi P H N) hΦ (t00 H) (GG' P H R Θ N) hG A (by rw [hAN]; exact measurable_const) hr y
  rw [hAN] at c1
  refine ⟨hA1.symm.trans c1, fun hfin => ?_⟩
  have c2 := chain_b N (fun i => Yy (side M i)) (TT H) (tau H) (phi P H N) hΦ (t00 H) (GG' P H R Θ N) hG A (by rw [hAN]; exact measurable_const) hr (gg P H R θ N) hg hgG F (by rw [hFN]; exact measurable_const) (fun y' => by rw [hFN, hAN]; simp) hrF y (hA1 ▸ hfin)
  rw [hFN, hF1] at c2
  exact c2

end Rec

end OsP

end

end PaperLean
