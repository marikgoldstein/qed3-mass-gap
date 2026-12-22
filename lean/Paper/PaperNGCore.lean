import PaperNGlow

/-!
# The core inequality of the non-Gaussianity: `coreOf : NGloc.CoreOf`

`CoreT` from `L3T` (the exponent near a plaquette), `L5T` (the smooth function `VsM`), `HEntT`, `FormH`, `ConvT`, `BoxTail`, `BoxIBP`.

THE PROOF. Everything is done in ONE box of inner labels (the labels over `Ball z (rI P)`), with all other variables fixed, and only one inequality
is averaged; no quotient of averages occurs.
A. `ibp_small` : with a cutoff `θ`, `∫ (G ∂_a U - ∂_a G) exp(-U)` over the box is at most (size of `G`) × (weight of the points where a label near `z` is above `Pw/2`).
B, C. `core_pt` : pointwise, for `f = ⟨H v, x⟩`, `V_j` the derivatives of `V` along `v`, `S = ∂_y U`, and for EVERY `q`,
   `f⁴ - 6 q f² + 3 q² ≥ [G ∂_v U - ∂_v G] + [G' ∂_y U - ∂_y G'] - 12 D³V(v,v,y) - 12 (⟨y, H y⟩ + ∂_y² V) - V₄ - small`,
   `G = f³ + 3 a f - f² V₁ - 5 a V₁ - f V₂ - V₃ + 3 V₁ V₂ + f V₁² - V₁³ - 6 q (f - V₁)`, `G' = -12 (V₂ + q - a) - 12 S + 12 s'`, `a = ⟨v, H v⟩`.
   (The square `3 (V₂ + q - a + 2 S - s')² ≥ 0` takes the place of the variance in `core_alg`.) `inner_core` : its integral over the box.
D. `tail_one`, `tail_all`, `wt_cond` : the tails of the labels from `BoxTail` with the weights `exp(-k d)`.
E, F. `fam_avg` : for a family without components near `z` the density is, in the inner labels, a constant times `exp(-U)` up to `exp(± 2 exp(-20 l))` (L3T; the tilt changes
   by at most `exp(-l²/2)` times a power of `l`); so nonnegative inner integrals give a nonnegative average. `sum_all` : the sum over the families; the others cost `l¹⁷ ν*(bad)`.
N. the numbers (`Num`), in powers of `s = exp(-l/10)`, so that `E₀ = s¹⁰`, `E₀² √E₀ = s²⁵`.
G, I, J, K. the vectors `v_z`, `y` cut to the inner half of the ball; the data of `inner_core` at a plaquette (`Hy`, `Hy.dat`, `Hy.tail`); `box_core`.
L. the assembly. `Ct` is taken above `150/(lamLo δ₀²)`, then `l` above a function of `Ct`.
`HEntT` is used for the rows of the form and for the change of the form by the weights; `Even M` is not used.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGcr

/-! ## A. one box: the inner labels, the integral, integration by parts -/

section Box

variable {ι A : Type} [Fintype ι] [Fintype A]

/-- the inner labels as a linear map into all labels; the point with the inner labels `y` and `x0` elsewhere. -/
def Lx (e : ι → A) : (ι → ℝ) →L[ℝ] (A → ℝ) :=
  ContinuousLinearMap.pi fun u => if h : ∃ i, e i = u then ContinuousLinearMap.proj h.choose else 0
def jx (e : ι → A) (x0 : A → ℝ) (y : ι → ℝ) : A → ℝ := fun u => Lx e y u + if ∃ i, e i = u then 0 else x0 u

variable {e : ι → A} (he : Function.Injective e) (x0 : A → ℝ)

include he in
theorem Lx_in (y : ι → ℝ) (i : ι) : Lx e y (e i) = y i := by
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  show (if h : ∃ j, e j = e i then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) h.choose else 0) y = y i
  rw [dif_pos h]
  show y h.choose = y i
  rw [he h.choose_spec]

theorem Lx_out (y : ι → ℝ) {u : A} (h : ¬ ∃ i, e i = u) : Lx e y u = 0 := by
  show (if h : ∃ j, e j = u then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) h.choose else 0) y = 0
  rw [dif_neg h]; rfl

include he in
theorem jx_in (y : ι → ℝ) (i : ι) : jx e x0 y (e i) = y i := by
  unfold jx
  rw [Lx_in he, if_pos ⟨i, rfl⟩, add_zero]

theorem jx_out (y : ι → ℝ) {u : A} (h : ¬ ∃ i, e i = u) : jx e x0 y u = x0 u := by
  unfold jx
  rw [Lx_out y h, if_neg h, zero_add]

theorem jx_fd (y : ι → ℝ) : HasFDerivAt (jx e x0) (Lx e) y := by
  have h := (Lx e).hasFDerivAt (x := y)
  exact h.add_const _

theorem jx_cd : ContDiff ℝ 5 (jx e x0) := by
  have h : ContDiff ℝ 5 (fun y => Lx e y) := (Lx e).contDiff
  exact h.add contDiff_const

include he in
theorem jx_lt {r : ℝ} (hx : ∀ u, |x0 u| < r) {y : ι → ℝ} (hy : ∀ v, |y v| < r) (u : A) : |jx e x0 y u| < r := by
  by_cases h : ∃ i, e i = u
  · obtain ⟨i, rfl⟩ := h; rw [jx_in he]; exact hy i
  · rw [jx_out x0 y h]; exact hx u

include he in
theorem jx_le {r : ℝ} (hx : ∀ u, |x0 u| ≤ r) {y : ι → ℝ} (hy : ∀ v, |y v| ≤ r) (u : A) : |jx e x0 y u| ≤ r := by
  by_cases h : ∃ i, e i = u
  · obtain ⟨i, rfl⟩ := h; rw [jx_in he]; exact hy i
  · rw [jx_out x0 y h]; exact hx u

include he in
theorem Lx_comp {a : A → ℝ} (ha : ∀ u, a u ≠ 0 → ∃ i, e i = u) : Lx e (a ∘ e) = a := by
  funext u
  by_cases h : ∃ i, e i = u
  · obtain ⟨i, rfl⟩ := h; rw [Lx_in he]; rfl
  · rw [Lx_out _ h]; by_contra h1; exact h (ha u (Ne.symm h1))

/-- the open and the closed box, the integral over the inner labels. -/
def Om (A : Type) [Fintype A] (Pw : ℝ) : Set (A → ℝ) := {x | ∀ u, |x u| < 2 * Pw}
def Bx (ι : Type) [Fintype ι] (Pw : ℝ) : Set (ι → ℝ) := {y | ∀ v, |y v| ≤ Pw}
def bI (e : ι → A) (x0 : A → ℝ) (Pw : ℝ) (U F : (A → ℝ) → ℝ) : ℝ := ∫ y in Bx ι Pw, F (jx e x0 y) * Real.exp (-U (jx e x0 y))

theorem Om_open (Pw : ℝ) : IsOpen (Om A Pw) := by
  have : Om A Pw = ⋂ u, {x : A → ℝ | |x u| < 2 * Pw} := by ext x; simp [Om]
  rw [this]
  exact isOpen_iInter_of_finite fun u => isOpen_lt (continuous_apply u).abs continuous_const

theorem Bx_cpt (Pw : ℝ) : IsCompact (Bx ι Pw) := by
  have : Bx ι Pw = Set.pi Set.univ fun _ : ι => Set.Icc (-Pw) Pw := by
    ext y; simp only [Bx, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Icc, abs_le]
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem Bx_meas (Pw : ℝ) : MeasurableSet (Bx ι Pw) := (Bx_cpt Pw).isClosed.measurableSet

variable {Pw : ℝ} {U : (A → ℝ) → ℝ}

include he in
theorem maps_Om (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) {y : ι → ℝ} (hy : y ∈ Bx ι Pw) : jx e x0 y ∈ Om A Pw := fun u => by
  have := jx_le he x0 hx hy u; linarith

include he in
theorem maps_Om' (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) {y : ι → ℝ} (hy : ∀ v, |y v| < 2 * Pw) : jx e x0 y ∈ Om A Pw :=
  jx_lt he x0 (fun u => by have := hx u; linarith) hy

include he in
theorem co_on (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) {F : (A → ℝ) → ℝ} (hF : ContinuousOn F (Om A Pw)) : ContinuousOn (fun y => F (jx e x0 y)) (Bx ι Pw) :=
  hF.comp (jx_cd x0).continuous.continuousOn fun _ hy => maps_Om he x0 hP hx hy

include he in
theorem bI_int (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) (hU : ContinuousOn U (Om A Pw)) {F : (A → ℝ) → ℝ} (hF : ContinuousOn F (Om A Pw)) :
    IntegrableOn (fun y => F (jx e x0 y) * Real.exp (-U (jx e x0 y))) (Bx ι Pw) :=
  ((co_on he x0 hP hx hF).mul (Real.continuous_exp.comp_continuousOn (co_on he x0 hP hx hU).neg)).integrableOn_compact (Bx_cpt Pw)

/-- bounded measurable factors keep the integral finite. -/
theorem int_bdd {f : (ι → ℝ) → ℝ} (hf : IntegrableOn f (Bx ι Pw)) {s : Set (ι → ℝ)} (hs : MeasurableSet s) : IntegrableOn (s.indicator f) (Bx ι Pw) := by
  unfold IntegrableOn at hf ⊢
  exact hf.indicator hs

include he in
/-- **integration by parts in the inner labels**, written with the derivatives in all labels. -/
theorem ibp_full (hI : NGloc.BoxIBP) (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) (hU : ContDiffOn ℝ 1 U (Om A Pw)) {G θ : (A → ℝ) → ℝ} (hG : ContDiffOn ℝ 1 G (Om A Pw)) (hθ : ContDiff ℝ 1 θ)
    {a : A → ℝ} (ha : ∀ u, a u ≠ 0 → ∃ i, e i = u) (h0 : ∀ x u, a u ≠ 0 → 3 / 4 * Pw ≤ |x u| → θ x = 0) :
    bI e x0 Pw U (fun x => θ x * fderiv ℝ G x a) = bI e x0 Pw U (fun x => θ x * G x * fderiv ℝ U x a - fderiv ℝ θ x a * G x) := by
  have hm : ∀ {y : ι → ℝ}, y ∈ {y : ι → ℝ | ∀ v, |y v| < 2 * Pw} → jx e x0 y ∈ Om A Pw := fun hy => maps_Om' he x0 hP hx hy
  have h1 := hI ι Pw (fun y => U (jx e x0 y)) (fun y => G (jx e x0 y)) (fun y => θ (jx e x0 y)) (a ∘ e) hP
    (hU.comp ((jx_cd x0).of_le (by norm_num)).contDiffOn fun y hy => hm hy) (hG.comp ((jx_cd x0).of_le (by norm_num)).contDiffOn fun y hy => hm hy)
    (hθ.comp ((jx_cd x0).of_le (by norm_num))) (fun y v hv h => h0 _ (e v) hv (by rw [jx_in he]; exact h))
  have fd : ∀ {F : (A → ℝ) → ℝ} {y : ι → ℝ}, DifferentiableAt ℝ F (jx e x0 y) → fderiv ℝ (fun y => F (jx e x0 y)) y (a ∘ e) = fderiv ℝ F (jx e x0 y) a := by
    intro F y hF
    have h2 : HasFDerivAt (fun y => F (jx e x0 y)) ((fderiv ℝ F (jx e x0 y)).comp (Lx e)) y := hF.hasFDerivAt.comp y (jx_fd x0 y)
    rw [h2.fderiv]
    show fderiv ℝ F (jx e x0 y) (Lx e (a ∘ e)) = _
    rw [Lx_comp he ha]
  have dO : ∀ {F : (A → ℝ) → ℝ}, ContDiffOn ℝ 1 F (Om A Pw) → ∀ y ∈ Bx ι Pw, DifferentiableAt ℝ F (jx e x0 y) := fun hF y hy =>
    (hF.contDiffAt ((Om_open Pw).mem_nhds (maps_Om he x0 hP hx hy))).differentiableAt (by norm_num)
  unfold bI
  refine Eq.trans ?_ (h1.trans ?_)
  · refine setIntegral_congr_fun (Bx_meas Pw) fun y hy => ?_
    show θ _ * fderiv ℝ G _ a * _ = θ _ * fderiv ℝ (fun y => G (jx e x0 y)) y (a ∘ e) * _
    rw [fd (dO hG y hy)]
  · refine setIntegral_congr_fun (Bx_meas Pw) fun y hy => ?_
    show (θ _ * G _ * fderiv ℝ (fun y => U (jx e x0 y)) y (a ∘ e) - fderiv ℝ (fun y => θ (jx e x0 y)) y (a ∘ e) * G _) * _ = (θ _ * G _ * fderiv ℝ U _ a - fderiv ℝ θ _ a * G _) * _
    rw [fd (dO hU y hy), fd ((hθ.differentiable (by norm_num)).differentiableAt)]

/-- the set where a label of `T` is not small. -/
def Bad (T : Finset A) (Pw : ℝ) : Set (A → ℝ) := {x | ∃ u ∈ T, Pw / 2 ≤ |x u|}

theorem Bad_closed (T : Finset A) (Pw : ℝ) : IsClosed (Bad T Pw) := by
  have : Bad T Pw = ⋃ u ∈ T, {x : A → ℝ | Pw / 2 ≤ |x u|} := by ext x; simp [Bad]
  rw [this]
  exact T.finite_toSet.isClosed_biUnion fun u _ => isClosed_le continuous_const (continuous_apply u).abs

include he in
/-- the mean of `G ∂_a U - ∂_a G` is small: with a cutoff `θ` that is 1 off the bad set. -/
theorem ibp_small (hI : NGloc.BoxIBP) (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) (hU : ContDiffOn ℝ 1 U (Om A Pw)) {G θ : (A → ℝ) → ℝ} (hG : ContDiffOn ℝ 1 G (Om A Pw)) (hθ : ContDiff ℝ 1 θ)
    {a : A → ℝ} (ha : ∀ u, a u ≠ 0 → ∃ i, e i = u) (h0 : ∀ x u, a u ≠ 0 → 3 / 4 * Pw ≤ |x u| → θ x = 0) (T : Finset A) (hθ1 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1)
    (h1 : ∀ x ∉ Bad T Pw, θ x = 1) (h2 : ∀ x ∉ Bad T Pw, fderiv ℝ θ x a = 0) {t g0 g1 : ℝ} (ht : ∀ x, |fderiv ℝ θ x a| ≤ t)
    (hg0 : ∀ x, (∀ u, |x u| ≤ Pw) → |G x| ≤ g0) (hg1 : ∀ x, (∀ u, |x u| ≤ Pw) → |G x * fderiv ℝ U x a - fderiv ℝ G x a| ≤ g1) :
    |bI e x0 Pw U (fun x => G x * fderiv ℝ U x a - fderiv ℝ G x a)| ≤ (t * g0 + g1) * bI e x0 Pw U ((Bad T Pw).indicator fun _ => 1) := by
  have cU := hU.continuousOn
  have cG := hG.continuousOn
  have cdU : ContinuousOn (fun x => fderiv ℝ U x a) (Om A Pw) := (hU.continuousOn_fderiv_of_isOpen (Om_open Pw) le_rfl).clm_apply continuousOn_const
  have cdG : ContinuousOn (fun x => fderiv ℝ G x a) (Om A Pw) := (hG.continuousOn_fderiv_of_isOpen (Om_open Pw) le_rfl).clm_apply continuousOn_const
  have cθ : ContinuousOn θ (Om A Pw) := hθ.continuous.continuousOn
  have cdθ : ContinuousOn (fun x => fderiv ℝ θ x a) (Om A Pw) := ((hθ.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn
  have cL : ContinuousOn (fun x => G x * fderiv ℝ U x a - fderiv ℝ G x a) (Om A Pw) := (cG.mul cdU).sub cdG
  have k1 := ibp_full he x0 hI hP hx hU hG hθ ha h0
  have k2 : bI e x0 Pw U (fun x => G x * fderiv ℝ U x a - fderiv ℝ G x a) =
      bI e x0 Pw U (fun x => fderiv ℝ θ x a * G x + (1 - θ x) * (G x * fderiv ℝ U x a - fderiv ℝ G x a)) := by
    have i1 := bI_int he x0 hP hx cU (F := fun x => θ x * fderiv ℝ G x a) (cθ.mul cdG)
    have i2 := bI_int he x0 hP hx cU (F := fun x => θ x * G x * fderiv ℝ U x a - fderiv ℝ θ x a * G x) (((cθ.mul cG).mul cdU).sub (cdθ.mul cG))
    have i3 := bI_int he x0 hP hx cU (F := fun x => fderiv ℝ θ x a * G x + (1 - θ x) * (G x * fderiv ℝ U x a - fderiv ℝ G x a)) ((cdθ.mul cG).add ((continuousOn_const (c := (1 : ℝ)).sub cθ).mul cL))
    have k3 : bI e x0 Pw U (fun x => G x * fderiv ℝ U x a - fderiv ℝ G x a) =
        bI e x0 Pw U (fun x => fderiv ℝ θ x a * G x + (1 - θ x) * (G x * fderiv ℝ U x a - fderiv ℝ G x a)) +
          (bI e x0 Pw U (fun x => θ x * G x * fderiv ℝ U x a - fderiv ℝ θ x a * G x) - bI e x0 Pw U (fun x => θ x * fderiv ℝ G x a)) := by
      unfold bI
      refine Eq.trans ?_ ((integral_add i3 (i2.sub i1)).trans (congrArg _ (integral_sub i2 i1)))
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [k3, k1, sub_self, add_zero]
  rw [k2]
  have ib : IntegrableOn (fun y => (Bad T Pw).indicator (fun _ => (1 : ℝ)) (jx e x0 y) * Real.exp (-U (jx e x0 y))) (Bx ι Pw) := by
    have i1 := bI_int he x0 hP hx cU (continuousOn_const (c := (1 : ℝ)))
    have hs : MeasurableSet ((jx e x0) ⁻¹' Bad T Pw) := (Bad_closed T Pw).measurableSet.preimage (jx_cd x0).continuous.measurable
    refine (int_bdd i1 hs).congr_fun (fun y _ => ?_) (Bx_meas Pw)
    by_cases h : jx e x0 y ∈ Bad T Pw
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ (jx e x0) ⁻¹' Bad T Pw from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ (jx e x0) ⁻¹' Bad T Pw from h), zero_mul]
  unfold bI
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (ib.const_mul _) ?_
  refine (ae_restrict_iff' (Bx_meas Pw)).2 (Filter.Eventually.of_forall fun y hy => ?_)
  have hj : ∀ u, |jx e x0 y u| ≤ Pw := jx_le he x0 hx hy
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases h : jx e x0 y ∈ Bad T Pw
  · rw [Set.indicator_of_mem h, mul_one, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (ht _) (hg0 _ hj) (abs_nonneg _) ((abs_nonneg _).trans (ht 0))
    · rw [abs_mul]
      have h3 := hθ1 (jx e x0 y)
      have h4 : |1 - θ (jx e x0 y)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
        _ ≤ g1 := by rw [one_mul]; exact hg1 _ hj
  · rw [Set.indicator_of_notMem h, mul_zero]
    simp only [h1 _ h, h2 _ h]; simp

end Box

/-! ## the cutoff -/

theorem deriv_bdd {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ} (h : ∀ t, r < |t| → deriv f t = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn (hf.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : r < |t|
  · rw [h t ht, abs_zero]; exact le_max_right _ _
  · exact (hC t (abs_le.1 (not_lt.1 ht))).trans (le_max_left _ _)

/-- the function of one label: 0 for `|t| ≤ 1/2`, 1 for `|t| ≥ 3/4`. -/
def bt (t : ℝ) : ℝ := Real.smoothTransition (16 / 5 * (t ^ 2 - 1 / 4))

theorem bt_cd : ContDiff ℝ 1 bt := Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))
theorem bt_nn (t : ℝ) : 0 ≤ bt t := Real.smoothTransition.nonneg _
theorem bt_zero {t : ℝ} (h : |t| ≤ 1 / 2) : bt t = 0 := Real.smoothTransition.zero_of_nonpos (by have := abs_le.1 h; nlinarith)
theorem bt_one {t : ℝ} (h : 3 / 4 ≤ |t|) : bt t = 1 := Real.smoothTransition.one_of_one_le (by
  have h1 : (3 / 4 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at h1; linarith)

theorem bt_der : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv bt t| ≤ C := by
  refine deriv_bdd bt_cd (r := 1) fun t ht => ?_
  have h : bt =ᶠ[nhds t] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (show t ∈ {t : ℝ | 1 < |t|} from ht)] with s hs
    exact bt_one (by have : 1 < |s| := hs; linarith)
  rw [h.deriv_eq, deriv_const]

theorem sT_der : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  refine deriv_bdd Real.smoothTransition.contDiff (r := 1) fun t ht => ?_
  rcases lt_abs.1 ht with h | h
  · have h1 : Real.smoothTransition =ᶠ[nhds t] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds (show t ∈ {t : ℝ | 1 < t} from h)] with s hs
      exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [h1.deriv_eq, deriv_const]
  · have h1 : Real.smoothTransition =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds (show t ∈ {t : ℝ | t < 0} by show t < 0; linarith)] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [h1.deriv_eq, deriv_const]

/-- **the cutoff.** -/
theorem cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type) [Fintype A] (T : Finset A) (Pw : ℝ), 0 < Pw → ∃ θ : (A → ℝ) → ℝ, ContDiff ℝ 1 θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
    (∀ x, ∀ u ∈ T, 3 / 4 * Pw ≤ |x u| → θ x = 0) ∧ (∀ x ∉ Bad T Pw, θ x = 1) ∧ (∀ x ∉ Bad T Pw, ∀ a, fderiv ℝ θ x a = 0) ∧
    ∀ x a, |fderiv ℝ θ x a| ≤ C / Pw * ∑ u ∈ T, |a u| := by
  obtain ⟨C₁, h1, hb⟩ := bt_der
  obtain ⟨C₂, h2, hs⟩ := sT_der
  refine ⟨C₂ * C₁, mul_nonneg h2 h1, fun A _ T Pw hP => ?_⟩
  have hd : ∀ (x : A → ℝ), HasFDerivAt (fun x : A → ℝ => 1 - ∑ u ∈ T, bt (x u / Pw)) (-∑ u ∈ T, (deriv bt (x u / Pw)) • (Pw⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) u))) x := by
    intro x
    refine (HasFDerivAt.fun_sum fun u _ => ?_).const_sub 1
    have k1 : HasFDerivAt (fun x : A → ℝ => x u / Pw) (Pw⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) u)) x := by
      have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) u).hasFDerivAt (x := x)).const_mul Pw⁻¹
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      show x u / Pw = Pw⁻¹ * x u
      rw [div_eq_inv_mul]
    exact ((bt_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp_hasFDerivAt x k1
  have hgood : ∀ x ∉ Bad T Pw, ∀ u ∈ T, |x u| < Pw / 2 := fun x hx u hu => by
    by_contra h; exact hx ⟨u, hu, not_lt.1 h⟩
  have hone : ∀ x ∉ Bad T Pw, Real.smoothTransition (1 - ∑ u ∈ T, bt (x u / Pw)) = 1 := fun x hx => by
    rw [sum_eq_zero fun u hu => bt_zero ?_, sub_zero]
    · exact Real.smoothTransition.one_of_one_le le_rfl
    · rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]; linarith [hgood x hx u hu]
  refine ⟨fun x => Real.smoothTransition (1 - ∑ u ∈ T, bt (x u / Pw)), ?_, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, hone, ?_, ?_⟩
  · refine Real.smoothTransition.contDiff.comp (contDiff_const.sub (ContDiff.sum fun u _ => bt_cd.comp ?_))
    exact (contDiff_apply ℝ ℝ u).div_const Pw
  · intro x u hu h
    refine Real.smoothTransition.zero_of_nonpos ?_
    have k : bt (x u / Pw) = 1 := bt_one (by rw [abs_div, abs_of_pos hP, le_div_iff₀ hP]; exact h)
    have := single_le_sum (f := fun u => bt (x u / Pw)) (fun u _ => bt_nn _) hu
    simp only [k] at this
    linarith
  · intro x hx a
    have h : (fun x : A → ℝ => Real.smoothTransition (1 - ∑ u ∈ T, bt (x u / Pw))) =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [(Bad_closed T Pw).isOpen_compl.mem_nhds hx] with y hy
      exact hone y hy
    rw [h.fderiv_eq, fderiv_fun_const]; rfl
  · intro x a
    have h := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt).comp_hasFDerivAt x (hd x)
    have h' : fderiv ℝ (fun x : A → ℝ => Real.smoothTransition (1 - ∑ u ∈ T, bt (x u / Pw))) x a =
        deriv Real.smoothTransition (1 - ∑ u ∈ T, bt (x u / Pw)) * -∑ u ∈ T, deriv bt (x u / Pw) * (Pw⁻¹ * a u) := by
      refine (congrArg (fun L : (A → ℝ) →L[ℝ] ℝ => L a) h.fderiv).trans ?_
      simp [ContinuousLinearMap.sum_apply]
    rw [h', abs_mul, abs_neg]
    have k : |∑ u ∈ T, deriv bt (x u / Pw) * (Pw⁻¹ * a u)| ≤ C₁ / Pw * ∑ u ∈ T, |a u| := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hP)]
      calc _ ≤ C₁ * (Pw⁻¹ * |a u|) := mul_le_mul_of_nonneg_right (hb _) (by positivity)
        _ = _ := by ring
    calc _ ≤ C₂ * (C₁ / Pw * ∑ u ∈ T, |a u|) := mul_le_mul (hs _) k (abs_nonneg _) h2
      _ = _ := by ring

/-! ## B. derivatives along fixed vectors; the pointwise identity -/

section Der

variable {A : Type} [Fintype A] {Pw : ℝ}

/-- the derivative along `a` as the derivative on a line. -/
theorem line {F : (A → ℝ) → ℝ} {x : A → ℝ} (h : DifferentiableAt ℝ F x) (a : A → ℝ) : HasDerivAt (fun t : ℝ => F (x + t • a)) (fderiv ℝ F x a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    simpa using this
  have h2 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • a) := by rw [zero_smul, add_zero]; exact h.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

theorem line_eq {F : (A → ℝ) → ℝ} {x : A → ℝ} (h : DifferentiableAt ℝ F x) {a : A → ℝ} {d : ℝ} (hd : HasDerivAt (fun t : ℝ => F (x + t • a)) d 0) : fderiv ℝ F x a = d :=
  (line h a).unique hd

/-- the derivatives along one vector. -/
def Vj (V : (A → ℝ) → ℝ) (j : ℕ) (a x : A → ℝ) : ℝ := iteratedFDeriv ℝ j V x fun _ => a

variable {V : (A → ℝ) → ℝ} (hV : ContDiffOn ℝ 5 V (Om A Pw))

include hV in
theorem cdAt {x : A → ℝ} (hx : x ∈ Om A Pw) : ContDiffAt ℝ 5 V x := hV.contDiffAt ((Om_open Pw).mem_nhds hx)

include hV in
theorem itf_cd {x : A → ℝ} (hx : x ∈ Om A Pw) {j : ℕ} (hj : j ≤ 4) (m : Fin j → A → ℝ) : ContDiffAt ℝ 1 (fun x => iteratedFDeriv ℝ j V x m) x := by
  have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j V) x := (cdAt hV hx).iteratedFDeriv_right (by
    have : ((1 + j : ℕ) : WithTop ℕ∞) ≤ ((5 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 + j ≤ 5)
    exact_mod_cast this)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => A → ℝ) ℝ m).contDiff.contDiffAt.comp x h1

include hV in
theorem itf_fd {x : A → ℝ} (hx : x ∈ Om A Pw) {j : ℕ} (hj : j ≤ 4) (m : Fin j → A → ℝ) (a : A → ℝ) :
    fderiv ℝ (fun x => iteratedFDeriv ℝ j V x m) x a = iteratedFDeriv ℝ (j + 1) V x (Fin.cons a m) := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ j V) x := ((cdAt hV hx).iteratedFDeriv_right (m := 1) (by
    have : ((1 + j : ℕ) : WithTop ℕ∞) ≤ ((5 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 + j ≤ 5)
    exact_mod_cast this)).differentiableAt (by norm_num)
  have h2 : HasFDerivAt (fun x => iteratedFDeriv ℝ j V x m) ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => A → ℝ) ℝ m).comp (fderiv ℝ (iteratedFDeriv ℝ j V) x)) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => A → ℝ) ℝ m).hasFDerivAt.comp x h1.hasFDerivAt
  rw [h2.fderiv, iteratedFDeriv_succ_apply_left]
  rw [Fin.cons_zero, Fin.tail_cons]
  rfl

include hV in
theorem Vj_line {x : A → ℝ} (hx : x ∈ Om A Pw) {j : ℕ} (hj : j ≤ 4) (a : A → ℝ) : HasDerivAt (fun t : ℝ => Vj V j a (x + t • a)) (Vj V (j + 1) a x) 0 := by
  have h := line ((itf_cd hV hx hj fun _ => a).differentiableAt (by norm_num)) a
  rw [itf_fd hV hx hj] at h
  have e : (Fin.cons a fun _ => a : Fin (j + 1) → A → ℝ) = fun _ => a := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [e] at h
  exact h

include hV in
theorem Vj_cd {j : ℕ} (hj : j ≤ 4) (a : A → ℝ) : ContDiffOn ℝ 1 (Vj V j a) (Om A Pw) := fun x hx => (itf_cd hV hx hj fun _ => a).contDiffWithinAt

theorem Vj_one (a x : A → ℝ) : Vj V 1 a x = fderiv ℝ V x a := by
  unfold Vj
  rw [iteratedFDeriv_one_apply]

include hV in
/-- the third derivative: the slots may be exchanged. -/
theorem sym3a {x : A → ℝ} (hx : x ∈ Om A Pw) (a b c : A → ℝ) : iteratedFDeriv ℝ 3 V x ![a, b, c] = iteratedFDeriv ℝ 3 V x ![a, c, b] := by
  have h1 := itf_fd hV hx (j := 2) (by norm_num) ![b, c] a
  have h2 := itf_fd hV hx (j := 2) (by norm_num) ![c, b] a
  have h3 : (fun x => iteratedFDeriv ℝ 2 V x ![b, c]) =ᶠ[nhds x] fun x => iteratedFDeriv ℝ 2 V x ![c, b] := by
    filter_upwards [(Om_open Pw).mem_nhds hx] with y hy
    have h4 := ((cdAt hV hy).isSymmSndFDerivAt (by simp; norm_cast)) b c
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact h4
  rw [h3.fderiv_eq] at h1
  exact h1.symm.trans h2

include hV in
theorem sym3b {x : A → ℝ} (hx : x ∈ Om A Pw) (a b c : A → ℝ) : iteratedFDeriv ℝ 3 V x ![a, b, c] = iteratedFDeriv ℝ 3 V x ![b, a, c] := by
  have key : ∀ a b : A → ℝ, iteratedFDeriv ℝ 3 V x ![a, b, c] = fderiv ℝ (fderiv ℝ fun x => iteratedFDeriv ℝ 1 V x ![c]) x a b := by
    intro a b
    have h1 := itf_fd hV hx (j := 2) (by norm_num) ![b, c] a
    have h3 : (fun x => iteratedFDeriv ℝ 2 V x ![b, c]) =ᶠ[nhds x] fun x => fderiv ℝ (fun x => iteratedFDeriv ℝ 1 V x ![c]) x b := by
      filter_upwards [(Om_open Pw).mem_nhds hx] with y hy
      exact (itf_fd hV hy (j := 1) (by norm_num) ![c] b).symm
    rw [h3.fderiv_eq] at h1
    refine h1.symm.trans ?_
    have h5 : ContDiffAt ℝ 2 (fun x => iteratedFDeriv ℝ 1 V x ![c]) x := by
      have h6 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ 1 V) x := (cdAt hV hx).iteratedFDeriv_right (by norm_cast)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => A → ℝ) ℝ ![c]).contDiff.contDiffAt.comp x h6
    have h7 : DifferentiableAt ℝ (fderiv ℝ fun x => iteratedFDeriv ℝ 1 V x ![c]) x := (h5.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
    rw [fderiv_clm_apply h7 (differentiableAt_const b)]
    simp
  have h5 : ContDiffAt ℝ 2 (fun x => iteratedFDeriv ℝ 1 V x ![c]) x := by
    have h6 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ 1 V) x := (cdAt hV hx).iteratedFDeriv_right (by norm_cast)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => A → ℝ) ℝ ![c]).contDiff.contDiffAt.comp x h6
  rw [key a b, key b a]
  exact (h5.isSymmSndFDerivAt (by simp)) a b

include hV in
theorem V2_line {x : A → ℝ} (hx : x ∈ Om A Pw) (v y : A → ℝ) : HasDerivAt (fun t : ℝ => Vj V 2 v (x + t • y)) (iteratedFDeriv ℝ 3 V x ![v, v, y]) 0 := by
  have h := line ((itf_cd hV hx (j := 2) (by norm_num) fun _ => v).differentiableAt (by norm_num)) y
  rw [itf_fd hV hx (j := 2) (by norm_num)] at h
  have e : (Fin.cons y fun _ => v : Fin 3 → A → ℝ) = ![y, v, v] := by
    funext i; fin_cases i <;> rfl
  rw [e, sym3b hV hx, sym3a hV hx] at h
  exact h

end Der

/-! ## C. the core in one box -/

section Core

variable {A : Type} [Fintype A] {Pw : ℝ} (H : Matrix A A ℝ) (V : (A → ℝ) → ℝ)

/-- the exponent of the box. -/
def Ux (x : A → ℝ) : ℝ := 1 / 2 * (x ⬝ᵥ (H *ᵥ x)) + V x

/-- the linear function `⟨H a, x⟩`. -/
def lf (a x : A → ℝ) : ℝ := (H *ᵥ a) ⬝ᵥ x

theorem lf_line (a b x : A → ℝ) : HasDerivAt (fun t : ℝ => lf H a (x + t • b)) (lf H a b) 0 := by
  have h : ∀ t : ℝ, lf H a (x + t • b) = lf H a x + t * lf H a b := fun t => by
    unfold lf; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lf H a b)).const_add (lf H a x)

theorem lf_cd (a : A → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (lf H a) := by
  unfold lf dotProduct
  exact ContDiff.sum fun u _ => contDiff_const.mul (contDiff_apply ℝ ℝ u)

theorem qf_cd {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : A → ℝ => 1 / 2 * (x ⬝ᵥ (H *ᵥ x))) := by
  refine contDiff_const.mul ?_
  unfold dotProduct
  refine ContDiff.sum fun u _ => (contDiff_apply ℝ ℝ u).mul ?_
  show ContDiff ℝ n fun x : A → ℝ => ∑ v, H u v * x v
  exact ContDiff.sum fun v _ => contDiff_const.mul (contDiff_apply ℝ ℝ v)

variable {H V}

theorem Ux_cd (hV : ContDiffOn ℝ 5 V (Om A Pw)) : ContDiffOn ℝ 5 (Ux H V) (Om A Pw) := (qf_cd H).contDiffOn.add hV

theorem lf_symm (hH : H.IsSymm) (a b : A → ℝ) : lf H a b = lf H b a := by
  unfold lf
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hH.eq]

theorem Ux_fd (hH : H.IsSymm) (hV : ContDiffOn ℝ 5 V (Om A Pw)) {x : A → ℝ} (hx : x ∈ Om A Pw) (a : A → ℝ) : fderiv ℝ (Ux H V) x a = lf H a x + Vj V 1 a x := by
  have hd : DifferentiableAt ℝ V x := (cdAt hV hx).differentiableAt (by norm_num)
  refine line_eq (((qf_cd H (n := 1)).contDiffAt.differentiableAt (by norm_num)).add hd) ?_
  have h1 := line hd a
  rw [← Vj_one] at h1
  refine HasDerivAt.add ?_ h1
  have h : ∀ t : ℝ, 1 / 2 * ((x + t • a) ⬝ᵥ (H *ᵥ (x + t • a))) = 1 / 2 * (x ⬝ᵥ (H *ᵥ x)) + t * lf H a x + t ^ 2 * (1 / 2 * (a ⬝ᵥ (H *ᵥ a))) := fun t => by
    have e1 : x ⬝ᵥ (H *ᵥ a) = lf H a x := dotProduct_comm _ _
    have e2 : a ⬝ᵥ (H *ᵥ x) = lf H a x := by rw [lf_symm hH]; exact dotProduct_comm _ _
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, e1, e2]
    simp only [smul_eq_mul]; ring
  simp only [h]
  have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const (lf H a x)).const_add (1 / 2 * (x ⬝ᵥ (H *ᵥ x)))).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (1 / 2 * (a ⬝ᵥ (H *ᵥ a))))
  refine h2.congr_deriv ?_
  simp

/-- the two functions of the integrations by parts. -/
def Gv (H : Matrix A A ℝ) (V : (A → ℝ) → ℝ) (v : A → ℝ) (q : ℝ) (x : A → ℝ) : ℝ :=
  lf H v x ^ 3 + 3 * lf H v v * lf H v x - lf H v x ^ 2 * Vj V 1 v x - 5 * lf H v v * Vj V 1 v x - lf H v x * Vj V 2 v x - Vj V 3 v x +
    3 * (Vj V 1 v x * Vj V 2 v x) + lf H v x * Vj V 1 v x ^ 2 - Vj V 1 v x ^ 3 - 6 * q * (lf H v x - Vj V 1 v x)
def Gy (H : Matrix A A ℝ) (V : (A → ℝ) → ℝ) (v y : A → ℝ) (q s : ℝ) (x : A → ℝ) : ℝ :=
  -(12 * (Vj V 2 v x + (q - lf H v v))) - 12 * (lf H y x + Vj V 1 y x) + 12 * s

/-- their derivatives. -/
def dGv (H : Matrix A A ℝ) (V : (A → ℝ) → ℝ) (v : A → ℝ) (q : ℝ) (x : A → ℝ) : ℝ :=
  3 * lf H v x ^ 2 * lf H v v + 3 * lf H v v ^ 2 - 2 * lf H v x * lf H v v * Vj V 1 v x - lf H v x ^ 2 * Vj V 2 v x - 5 * lf H v v * Vj V 2 v x -
    lf H v v * Vj V 2 v x - lf H v x * Vj V 3 v x - Vj V 4 v x + 3 * Vj V 2 v x ^ 2 + 3 * (Vj V 1 v x * Vj V 3 v x) + lf H v v * Vj V 1 v x ^ 2 +
    2 * lf H v x * (Vj V 1 v x * Vj V 2 v x) - 3 * Vj V 1 v x ^ 2 * Vj V 2 v x - 6 * q * (lf H v v - Vj V 2 v x)
def dGy (H : Matrix A A ℝ) (V : (A → ℝ) → ℝ) (v y : A → ℝ) (x : A → ℝ) : ℝ :=
  -(12 * iteratedFDeriv ℝ 3 V x ![v, v, y]) - 12 * (lf H y y + Vj V 2 y x)

theorem Gv_cd (hV : ContDiffOn ℝ 5 V (Om A Pw)) (v : A → ℝ) (q : ℝ) : ContDiffOn ℝ 1 (Gv H V v q) (Om A Pw) := by
  have f : ContDiffOn ℝ 1 (lf H v) (Om A Pw) := (lf_cd H v).contDiffOn
  have v1 := Vj_cd hV (j := 1) (by norm_num) v
  have v2 := Vj_cd hV (j := 2) (by norm_num) v
  have v3 := Vj_cd hV (j := 3) (by norm_num) v
  have c : ∀ r : ℝ, ContDiffOn ℝ 1 (fun _ : A → ℝ => r) (Om A Pw) := fun r => contDiffOn_const
  exact ((((((((((f.pow 3).add ((c _).mul f)).sub ((f.pow 2).mul v1)).sub ((c _).mul v1)).sub (f.mul v2)).sub v3).add ((c 3).mul (v1.mul v2))).add (f.mul (v1.pow 2))).sub (v1.pow 3)).sub ((c _).mul (f.sub v1)))

theorem Gy_cd (hV : ContDiffOn ℝ 5 V (Om A Pw)) (v y : A → ℝ) (q s : ℝ) : ContDiffOn ℝ 1 (Gy H V v y q s) (Om A Pw) := by
  have f : ContDiffOn ℝ 1 (lf H y) (Om A Pw) := (lf_cd H y).contDiffOn
  have v1 := Vj_cd hV (j := 1) (by norm_num) y
  have v2 := Vj_cd hV (j := 2) (by norm_num) v
  have c : ∀ r : ℝ, ContDiffOn ℝ 1 (fun _ : A → ℝ => r) (Om A Pw) := fun r => contDiffOn_const
  exact ((((c 12).mul (v2.add (c _))).neg).sub ((c 12).mul (f.add v1))).add (c _)

theorem Gv_fd (hV : ContDiffOn ℝ 5 V (Om A Pw)) (v : A → ℝ) (q : ℝ) {x : A → ℝ} (hx : x ∈ Om A Pw) : fderiv ℝ (Gv H V v q) x v = dGv H V v q x := by
  refine line_eq (((Gv_cd hV v q).contDiffAt ((Om_open Pw).mem_nhds hx)).differentiableAt (by norm_num)) ?_
  have f := lf_line H v v x
  have v1 := Vj_line hV hx (j := 1) (by norm_num) v
  have v2 := Vj_line hV hx (j := 2) (by norm_num) v
  have v3 := Vj_line hV hx (j := 3) (by norm_num) v
  have c : ∀ r : ℝ, HasDerivAt (fun _ : ℝ => r) 0 0 := fun r => hasDerivAt_const _ _
  have h := ((((((((((f.pow 3).add ((c (3 * lf H v v)).mul f)).sub ((f.pow 2).mul v1)).sub ((c (5 * lf H v v)).mul v1)).sub (f.mul v2)).sub v3).add ((c 3).mul (v1.mul v2))).add (f.mul (v1.pow 2))).sub (v1.pow 3)).sub ((c (6 * q)).mul (f.sub v1)))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  unfold dGv
  push_cast
  ring

theorem Gy_fd (hV : ContDiffOn ℝ 5 V (Om A Pw)) (v y : A → ℝ) (q s : ℝ) {x : A → ℝ} (hx : x ∈ Om A Pw) : fderiv ℝ (Gy H V v y q s) x y = dGy H V v y x := by
  refine line_eq (((Gy_cd hV v y q s).contDiffAt ((Om_open Pw).mem_nhds hx)).differentiableAt (by norm_num)) ?_
  have f := lf_line H y y x
  have v1 := Vj_line hV hx (j := 1) (by norm_num) y
  have v2 := V2_line hV hx v y
  have c : ∀ r : ℝ, HasDerivAt (fun _ : ℝ => r) 0 0 := fun r => hasDerivAt_const _ _
  have h := ((((c 12).mul (v2.add (c (q - lf H v v)))).neg).sub ((c 12).mul (f.add v1))).add (c (12 * s))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.add_apply]
  unfold dGy
  ring

/-- **the pointwise inequality**: the function of the core is the sum of two total derivatives, of squares, and of small terms. -/
theorem core_pt (f a V1 V2 V3 V4 fy W q s D3 B r : ℝ) (hr : V1 ^ 2 ≤ r) :
    let s' := if 0 ≤ q - a then r else 0
    ((f ^ 3 + 3 * a * f - f ^ 2 * V1 - 5 * a * V1 - f * V2 - V3 + 3 * (V1 * V2) + f * V1 ^ 2 - V1 ^ 3 - 6 * q * (f - V1)) * (f + V1) -
        (3 * f ^ 2 * a + 3 * a ^ 2 - 2 * f * a * V1 - f ^ 2 * V2 - 5 * a * V2 - a * V2 - f * V3 - V4 + 3 * V2 ^ 2 + 3 * (V1 * V3) + a * V1 ^ 2 +
          2 * f * (V1 * V2) - 3 * V1 ^ 2 * V2 - 6 * q * (a - V2))) +
      ((-(12 * (V2 + (q - a))) - 12 * (fy + W) + 12 * s') * (fy + W) - (-(12 * D3) - 12 * B)) +
      (-(12 * D3) - 12 * B - V4 + 6 * s' * V2 - 3 * s' ^ 2 + 4 * (V1 * V3) - 6 * (V1 ^ 2 * V2)) ≤ f ^ 4 - 6 * q * f ^ 2 + 3 * q ^ 2 := by
  intro s'
  have h0 : 0 ≤ 3 * (V2 + (q - a) + 2 * (fy + W) - s') ^ 2 := by positivity
  have h1 : 0 ≤ (V1 ^ 2) ^ 2 := by positivity
  have h2 : 6 * (q - a) * V1 ^ 2 ≤ 6 * s' * (q - a) := by
    by_cases h : 0 ≤ q - a
    · have e : s' = r := if_pos h
      rw [e]; nlinarith
    · have e : s' = 0 := if_neg h
      rw [e]; nlinarith [sq_nonneg V1]
  nlinarith

/-! bounds of polynomials -/

theorem bmul {x y a b : ℝ} (h : |x| ≤ a) (h' : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
theorem badd {x y a b : ℝ} (h : |x| ≤ a) (h' : |y| ≤ b) : |x + y| ≤ a + b := (abs_add_le _ _).trans (add_le_add h h')
theorem bsub {x y a b : ℝ} (h : |x| ≤ a) (h' : |y| ≤ b) : |x - y| ≤ a + b := (abs_sub _ _).trans (add_le_add h h')
theorem bneg {x a : ℝ} (h : |x| ≤ a) : |-x| ≤ a := by rwa [abs_neg]
theorem bpow {x a : ℝ} (h : |x| ≤ a) (n : ℕ) : |x ^ n| ≤ a ^ n := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n
theorem bcst {c : ℝ} (h : 0 ≤ c) : |c| ≤ c := le_of_eq (abs_of_nonneg h)

theorem Gv_bd {F q : ℝ} (hF : 1 ≤ F) (hq : 0 ≤ q) (hq3 : q ≤ 3) {f a V1 V2 V3 V4 : ℝ} (hf : |f| ≤ F) (ha : |a| ≤ F) (h1 : |V1| ≤ 1) (h2 : |V2| ≤ 1) (h3 : |V3| ≤ 1) (h4 : |V4| ≤ 1) :
    |f ^ 3 + 3 * a * f - f ^ 2 * V1 - 5 * a * V1 - f * V2 - V3 + 3 * (V1 * V2) + f * V1 ^ 2 - V1 ^ 3 - 6 * q * (f - V1)| ≤ 70 * F ^ 3 ∧
    |3 * f ^ 2 * a + 3 * a ^ 2 - 2 * f * a * V1 - f ^ 2 * V2 - 5 * a * V2 - a * V2 - f * V3 - V4 + 3 * V2 ^ 2 + 3 * (V1 * V3) + a * V1 ^ 2 +
          2 * f * (V1 * V2) - 3 * V1 ^ 2 * V2 - 6 * q * (a - V2)| ≤ 70 * F ^ 3 := by
  have hq' : |6 * q| ≤ 18 := by rw [abs_of_nonneg (by linarith)]; linarith
  have c3 : |(3 : ℝ)| ≤ 3 := bcst (by norm_num)
  have c2 : |(2 : ℝ)| ≤ 2 := bcst (by norm_num)
  have c5 : |(5 : ℝ)| ≤ 5 := bcst (by norm_num)
  have p1 : F ≤ F ^ 2 := by nlinarith
  have p2 : F ^ 2 ≤ F ^ 3 := by nlinarith [sq_nonneg F]
  constructor
  · refine (bsub (bsub (badd (badd (bsub (bsub (bsub (bsub (badd (bpow hf 3) (bmul (bmul c3 ha) hf)) (bmul (bpow hf 2) h1)) (bmul (bmul c5 ha) h1)) (bmul hf h2)) h3)
      (bmul c3 (bmul h1 h2))) (bmul hf (bpow h1 2))) (bpow h1 3)) (bmul hq' (bsub hf h1))).trans ?_
    nlinarith
  · refine (bsub (bsub (badd (badd (badd (badd (bsub (bsub (bsub (bsub (bsub (bsub (badd (bmul (bmul c3 (bpow hf 2)) ha) (bmul c3 (bpow ha 2))) (bmul (bmul (bmul c2 hf) ha) h1))
      (bmul (bpow hf 2) h2)) (bmul (bmul c5 ha) h2)) (bmul ha h2)) (bmul hf h3)) h4) (bmul c3 (bpow h2 2))) (bmul c3 (bmul h1 h3))) (bmul ha (bpow h1 2)))
      (bmul (bmul c2 hf) (bmul h1 h2))) (bmul (bmul c3 (bpow h1 2)) h2)) (bmul hq' (bsub ha h2))).trans ?_
    nlinarith

theorem Gy_bd {F q s : ℝ} (hF : 1 ≤ F) (hq : 0 ≤ q) (hq3 : q ≤ 3) (hs : 0 ≤ s) (hs1 : s ≤ 1) {fy a V2 W D3 B : ℝ} (hf : |fy| ≤ F) (ha : |a| ≤ F) (h1 : |W| ≤ 1) (h2 : |V2| ≤ 1) (h3 : |D3| ≤ 1) (hB : |B| ≤ F + 1) :
    |-(12 * (V2 + (q - a))) - 12 * (fy + W) + 12 * s| ≤ 100 * F ∧ |-(12 * D3) - 12 * B| ≤ 100 * F := by
  have hq' : |q| ≤ 3 := by rw [abs_of_nonneg hq]; exact hq3
  have hs' : |s| ≤ 1 := by rw [abs_of_nonneg hs]; exact hs1
  have c : |(12 : ℝ)| ≤ 12 := bcst (by norm_num)
  constructor
  · refine (badd (bsub (bneg (bmul c (badd h2 (bsub hq' ha)))) (bmul c (badd hf h1))) (bmul c hs')).trans ?_
    linarith
  · refine (bsub (bneg (bmul c h3)) (bmul c hB)).trans ?_
    linarith

end Core

section Inner

/-- the data of the core in one box: bounds on the closed box. -/
structure Dat {A : Type} [Fintype A] (H : Matrix A A ℝ) (V : (A → ℝ) → ℝ) (Pw : ℝ) (v y : A → ℝ) (F r K₀ : ℝ) : Prop where
  F1 : 1 ≤ F
  r0 : 0 ≤ r
  r1 : r ≤ 1
  hvv : |lf H v v| ≤ F
  hyy : |lf H y y| ≤ F
  fv : ∀ x, (∀ u, |x u| ≤ Pw) → |lf H v x| ≤ F
  fy : ∀ x, (∀ u, |x u| ≤ Pw) → |lf H y x| ≤ F
  V1 : ∀ x, (∀ u, |x u| ≤ Pw) → |Vj V 1 v x| ≤ 1
  V2 : ∀ x, (∀ u, |x u| ≤ Pw) → |Vj V 2 v x| ≤ 1
  V3 : ∀ x, (∀ u, |x u| ≤ Pw) → |Vj V 3 v x| ≤ 1
  V4 : ∀ x, (∀ u, |x u| ≤ Pw) → |Vj V 4 v x| ≤ 1
  W1 : ∀ x, (∀ u, |x u| ≤ Pw) → |Vj V 1 y x| ≤ 1
  W2 : ∀ x, (∀ u, |x u| ≤ Pw) → |Vj V 2 y x| ≤ 1
  D3 : ∀ x, (∀ u, |x u| ≤ Pw) → |iteratedFDeriv ℝ 3 V x ![v, v, y]| ≤ 1
  hr : ∀ x, (∀ u, |x u| ≤ Pw) → Vj V 1 v x ^ 2 ≤ r
  hK : ∀ x, (∀ u, |x u| ≤ Pw) → ∀ s, 0 ≤ s → s ≤ r →
    -K₀ ≤ -(12 * iteratedFDeriv ℝ 3 V x ![v, v, y]) - 12 * (lf H y y + Vj V 2 y x) - Vj V 4 v x + 6 * s * Vj V 2 v x - 3 * s ^ 2 + 4 * (Vj V 1 v x * Vj V 3 v x) - 6 * (Vj V 1 v x ^ 2 * Vj V 2 v x)

/-- **the core in one box.** -/
theorem inner_core (hI : NGloc.BoxIBP) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι A : Type} [Fintype ι] [Fintype A] {e : ι → A}, Function.Injective e → ∀ {x0 : A → ℝ} {Pw : ℝ}, 0 < Pw → (∀ u, |x0 u| ≤ Pw) →
    ∀ {H : Matrix A A ℝ} {V : (A → ℝ) → ℝ}, H.IsSymm → ContDiffOn ℝ 5 V (Om A Pw) → ∀ {T : Finset A}, (∀ u ∈ T, ∃ i, e i = u) → ∀ {v y : A → ℝ}, (∀ u, v u ≠ 0 → u ∈ T) → (∀ u, y u ≠ 0 → u ∈ T) →
    ∀ {F r K₀ q η κ : ℝ}, Dat H V Pw v y F r K₀ → 0 ≤ q → q ≤ 3 → C / Pw * ∑ u ∈ T, |v u| ≤ F → C / Pw * ∑ u ∈ T, |y u| ≤ F →
      bI e x0 Pw (Ux H V) ((Bad T Pw).indicator fun _ => 1) ≤ η * bI e x0 Pw (Ux H V) (fun _ => 1) → 0 ≤ η → 1000 * F ^ 4 * η ≤ κ →
        0 ≤ bI e x0 Pw (Ux H V) (fun x => lf H v x ^ 4 - 6 * q * lf H v x ^ 2 + 3 * q ^ 2 + K₀ + κ) := by
  obtain ⟨C, hC, hcut⟩ := cutoff
  refine ⟨C, hC, ?_⟩
  intro ι A _ _ e he x0 Pw hP hx H V hH hV T hT v y hv hy F r K₀ q η κ D hq hq3 hCv hCy htail hη hκ
  obtain ⟨θ, t1, t2, t3, t4, t5, t6⟩ := hcut A T Pw hP
  have hF := D.F1
  have hF0 : 0 ≤ F := by linarith
  have hU5 := Ux_cd (H := H) hV
  have hU := hU5.of_le (show (1 : WithTop ℕ∞) ≤ 5 by norm_num)
  have hbox : ∀ {x : A → ℝ}, (∀ u, |x u| ≤ Pw) → x ∈ Om A Pw := fun h u => by have := h u; linarith
  set s' : ℝ := if 0 ≤ q - lf H v v then r else 0 with hs'
  have hs0 : 0 ≤ s' := by rw [hs']; split_ifs; exacts [D.r0, le_rfl]
  have hsr : s' ≤ r := by rw [hs']; split_ifs; exacts [le_rfl, D.r0]
  have p1 : F ≤ F ^ 4 := le_self_pow₀ hF (by norm_num)
  have p2 : F ^ 2 ≤ F ^ 4 := pow_le_pow_right₀ hF (by norm_num)
  have p3 : F ^ 3 ≤ F ^ 4 := pow_le_pow_right₀ hF (by norm_num)
  have bv := ibp_small he x0 hI hP hx hU (Gv_cd (H := H) hV v q) t1 (fun u hu => hT u (hv u hu)) (fun x u hu h => t3 x u (hv u hu) h) T t2 t4 (fun x hx => t5 x hx v)
    (t := F) (g0 := 70 * F ^ 3) (g1 := 210 * F ^ 4) (fun x => (t6 x v).trans hCv) (fun x hx' => (Gv_bd hF hq hq3 (D.fv x hx') D.hvv (D.V1 x hx') (D.V2 x hx') (D.V3 x hx') (D.V4 x hx')).1) (fun x hx' => by
      rw [Ux_fd hH hV (hbox hx'), Gv_fd hV v q (hbox hx')]
      have h := Gv_bd hF hq hq3 (D.fv x hx') D.hvv (D.V1 x hx') (D.V2 x hx') (D.V3 x hx') (D.V4 x hx')
      refine (bsub (bmul h.1 (badd (D.fv x hx') (D.V1 x hx'))) h.2).trans ?_
      nlinarith)
  have bY := ibp_small he x0 hI hP hx hU (Gy_cd (H := H) hV v y q s') t1 (fun u hu => hT u (hy u hu)) (fun x u hu h => t3 x u (hy u hu) h) T t2 t4 (fun x hx => t5 x hx y)
    (t := F) (g0 := 100 * F) (g1 := 300 * F ^ 2) (fun x => (t6 x y).trans hCy) (fun x hx' => (Gy_bd hF hq hq3 hs0 (hsr.trans D.r1) (D.fy x hx') D.hvv (D.W1 x hx') (D.V2 x hx') (D.D3 x hx') (badd D.hyy (D.W2 x hx'))).1) (fun x hx' => by
      rw [Ux_fd hH hV (hbox hx'), Gy_fd hV v y q s' (hbox hx')]
      have h := Gy_bd hF hq hq3 hs0 (hsr.trans D.r1) (D.fy x hx') D.hvv (D.W1 x hx') (D.V2 x hx') (D.D3 x hx') (badd D.hyy (D.W2 x hx'))
      refine (bsub (bmul h.1 (badd (D.fy x hx') (D.W1 x hx'))) h.2).trans ?_
      nlinarith)
  set Bd := bI e x0 Pw (Ux H V) ((Bad T Pw).indicator fun _ => 1) with hBd
  set Z := bI e x0 Pw (Ux H V) (fun _ => 1) with hZ
  have hZ0 : 0 ≤ Z := by
    rw [hZ]; unfold bI
    exact integral_nonneg fun y => by positivity
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]; unfold bI
    exact integral_nonneg fun y => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le
  -- the integral of the pointwise inequality
  have cU := hU.continuousOn
  have mn : bI e x0 Pw (Ux H V) (fun x => Gv H V v q x * fderiv ℝ (Ux H V) x v - fderiv ℝ (Gv H V v q) x v) + bI e x0 Pw (Ux H V) (fun x => Gy H V v y q s' x * fderiv ℝ (Ux H V) x y - fderiv ℝ (Gy H V v y q s') x y) + κ * Z ≤
      bI e x0 Pw (Ux H V) (fun x => lf H v x ^ 4 - 6 * q * lf H v x ^ 2 + 3 * q ^ 2 + K₀ + κ) := by
    have cd : ∀ {G : (A → ℝ) → ℝ}, ContDiffOn ℝ 1 G (Om A Pw) → ∀ a : A → ℝ, ContinuousOn (fun x => G x * fderiv ℝ (Ux H V) x a - fderiv ℝ G x a) (Om A Pw) := fun hG a =>
      (hG.continuousOn.mul ((hU.continuousOn_fderiv_of_isOpen (Om_open Pw) le_rfl).clm_apply continuousOn_const)).sub ((hG.continuousOn_fderiv_of_isOpen (Om_open Pw) le_rfl).clm_apply continuousOn_const)
    have i1 := bI_int he x0 hP hx cU (cd (Gv_cd (H := H) hV v q) v)
    have i2 := bI_int he x0 hP hx cU (cd (Gy_cd (H := H) hV v y q s') y)
    have i3 := bI_int he x0 hP hx cU (continuousOn_const (c := (1 : ℝ)))
    have cf : Continuous (lf H v) := (lf_cd H v (n := 1)).continuous
    have i4 := bI_int he x0 hP hx cU (F := fun x => lf H v x ^ 4 - 6 * q * lf H v x ^ 2 + 3 * q ^ 2 + K₀ + κ)
      ((((((cf.pow 4).sub (continuous_const.mul (cf.pow 2))).add continuous_const).add continuous_const).add continuous_const).continuousOn)
    rw [hZ]
    unfold bI
    refine le_trans (le_of_eq ?_) (setIntegral_mono_on ((i1.add i2).add (i3.const_mul κ)) i4 (Bx_meas Pw) fun z hz => ?_)
    · refine Eq.symm ((integral_add (i1.add i2) (i3.const_mul κ)).trans ?_)
      refine congrArg₂ _ (integral_add i1 i2) (integral_const_mul _ _)
    · have hj : ∀ u, |jx e x0 z u| ≤ Pw := jx_le he x0 hx hz
      simp only [Pi.add_apply]
      rw [← add_mul, ← mul_assoc, ← add_mul, mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [Ux_fd hH hV (hbox hj), Gv_fd hV v q (hbox hj), Ux_fd hH hV (hbox hj), Gy_fd hV v y q s' (hbox hj)]
      have h1 := core_pt (lf H v (jx e x0 z)) (lf H v v) (Vj V 1 v (jx e x0 z)) (Vj V 2 v (jx e x0 z)) (Vj V 3 v (jx e x0 z)) (Vj V 4 v (jx e x0 z)) (lf H y (jx e x0 z)) (Vj V 1 y (jx e x0 z)) q s'
        (iteratedFDeriv ℝ 3 V (jx e x0 z) ![v, v, y]) (lf H y y + Vj V 2 y (jx e x0 z)) r (D.hr _ hj)
      have h2 := D.hK _ hj s' hs0 hsr
      simp only [← hs'] at h1
      unfold Gv dGv Gy dGy
      linarith
  have e1 := (abs_le.1 bv).1
  have e2 := (abs_le.1 bY).1
  have e3 : (F * (70 * F ^ 3) + 210 * F ^ 4 + (F * (100 * F) + 300 * F ^ 2)) * Bd ≤ 1000 * F ^ 4 * Bd := mul_le_mul_of_nonneg_right (by nlinarith) hBd0
  have e4 : 1000 * F ^ 4 * Bd ≤ 1000 * F ^ 4 * (η * Z) := mul_le_mul_of_nonneg_left htail (by positivity)
  have e5 : 1000 * F ^ 4 * (η * Z) ≤ κ * Z := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκ hZ0
  linarith

end Inner

/-! ## D. the tails of the inner labels -/

section Tail

variable {ι A : Type} [Fintype ι] [Fintype A] {e : ι → A} (he : Function.Injective e) (x0 : A → ℝ) {Pw : ℝ} {U : (A → ℝ) → ℝ}

include he in
theorem single_e (i : ι) : Lx e (Pi.single i 1) = Pi.single (e i) 1 := by
  have h : (Pi.single (e i) (1 : ℝ) : A → ℝ) ∘ e = Pi.single i 1 := by
    funext j
    show (Pi.single (e i) (1 : ℝ) : A → ℝ) (e j) = _
    by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (fun h => hj (he h))]
  rw [← h]
  refine Lx_comp he fun u hu => ⟨i, ?_⟩
  by_contra h1
  exact hu (Pi.single_eq_of_ne (Ne.symm h1) _)

include he in
theorem ind_int (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) (hU : ContinuousOn U (Om A Pw)) {s : Set (A → ℝ)} (cl : IsClosed s) :
    IntegrableOn (fun y => s.indicator (fun _ => (1 : ℝ)) (jx e x0 y) * Real.exp (-U (jx e x0 y))) (Bx ι Pw) := by
  have i1 := bI_int he x0 hP hx hU (continuousOn_const (c := (1 : ℝ)))
  have hs : MeasurableSet ((jx e x0) ⁻¹' s) := cl.measurableSet.preimage (jx_cd x0).continuous.measurable
  refine (int_bdd i1 hs).congr_fun (fun y _ => ?_) (Bx_meas Pw)
  by_cases h : jx e x0 y ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ (jx e x0) ⁻¹' s from h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ (jx e x0) ⁻¹' s from h), zero_mul]

include he in
/-- **one label**: the moments of the weighted square from `BoxTail`, then Chebyshev. -/
theorem tail_one (hT : NGloc.BoxTail) (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) (hU : ContDiffOn ℝ 1 U (Om A Pw)) {w : A → ℝ} (hw : ∀ u, 0 < w u ∧ w u ≤ 1) (i0 : ι) (hw1 : w (e i0) = 1) {m : ℝ} (hm : 0 < m)
    (hc : ∀ x, (∀ u, |x u| ≤ Pw) → (∀ u, (¬ ∃ i, e i = u) → x u = x0 u) → m * ∑ i, w (e i) ^ 2 * x (e i) ^ 2 - 1 ≤ ∑ i, w (e i) ^ 2 * x (e i) * fderiv ℝ U x (Pi.single (e i) 1)) (k : ℕ) :
    bI e x0 Pw U ({x | Pw / 2 ≤ |x (e i0)|}.indicator fun _ => 1) ≤ ((Fintype.card ι + 2 * k + 1) / m * (4 / Pw ^ 2)) ^ k * bI e x0 Pw U (fun _ => 1) := by
  have h1 := hT ι Pw m (Fintype.card ι) (fun i => w (e i)) (fun y => U (jx e x0 y)) hP hm (fun i => hw _)
    ((sum_le_card_nsmul univ (fun i => w (e i) ^ 2) 1 fun i _ => pow_le_one₀ (hw _).1.le (hw _).2).trans (by simp))
    (hU.comp ((jx_cd x0).of_le (by norm_num)).contDiffOn fun y hy => maps_Om' he x0 hP hx hy) (fun y hy => by
      have hj : ∀ u, |jx e x0 y u| ≤ Pw := jx_le he x0 hx hy
      have h := hc _ hj fun u hu => jx_out x0 y hu
      simp only [jx_in he] at h
      refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      congr 1
      have hd : DifferentiableAt ℝ U (jx e x0 y) := (hU.contDiffAt ((Om_open Pw).mem_nhds (maps_Om he x0 hP hx hy))).differentiableAt (by norm_num)
      have h2 : HasFDerivAt (fun y => U (jx e x0 y)) ((fderiv ℝ U (jx e x0 y)).comp (Lx e)) y := hd.hasFDerivAt.comp y (jx_fd x0 y)
      rw [h2.fderiv]
      show _ = fderiv ℝ U (jx e x0 y) (Lx e (Pi.single i 1))
      rw [single_e he])
  set M : ℕ → ℝ := fun k => ∫ y in Bx ι Pw, (∑ v, w (e v) ^ 2 * y v ^ 2) ^ k * Real.exp (-U (jx e x0 y)) with hM
  have hM0 : M 0 = bI e x0 Pw U (fun _ => 1) := by
    rw [hM]; unfold bI; simp only [pow_zero]
  have hMn : ∀ j, 0 ≤ M j := fun j => by
    rw [hM]
    exact integral_nonneg fun y => mul_nonneg (pow_nonneg (sum_nonneg fun v _ => by positivity) _) (Real.exp_pos _).le
  set ρ : ℝ := (Fintype.card ι + 2 * k + 1) / m with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have h2 : ∀ j, j ≤ k → M j ≤ ρ ^ j * M 0 := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ j ih =>
      intro hj
      have h3 : M (j + 1) ≤ (Fintype.card ι + 2 * j + 1) / m * M j := h1 j
      have h4 : ((Fintype.card ι : ℝ) + 2 * j + 1) / m ≤ ρ := by
        rw [hρ]
        refine div_le_div_of_nonneg_right ?_ hm.le
        have : (j : ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
        linarith
      calc M (j + 1) ≤ ρ * M j := h3.trans (mul_le_mul_of_nonneg_right h4 (hMn j))
        _ ≤ ρ * (ρ ^ j * M 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hρ0
        _ = ρ ^ (j + 1) * M 0 := by ring
  have cU := hU.continuousOn
  have h5 : bI e x0 Pw U ({x | Pw / 2 ≤ |x (e i0)|}.indicator fun _ => 1) ≤ (4 / Pw ^ 2) ^ k * M k := by
    have i1 : IntegrableOn (fun y => (∑ v, w (e v) ^ 2 * y v ^ 2) ^ k * Real.exp (-U (jx e x0 y))) (Bx ι Pw) := by
      have c1 : Continuous fun y : ι → ℝ => (∑ v, w (e v) ^ 2 * y v ^ 2) ^ k := (continuous_finset_sum _ fun v _ => continuous_const.mul ((continuous_apply v).pow 2)).pow k
      exact (c1.continuousOn.mul (Real.continuous_exp.comp_continuousOn (co_on he x0 hP hx cU).neg)).integrableOn_compact (Bx_cpt Pw)
    have cl : IsClosed {x : A → ℝ | Pw / 2 ≤ |x (e i0)|} := isClosed_le continuous_const (continuous_apply _).abs
    have ib : IntegrableOn (fun y => ({x : A → ℝ | Pw / 2 ≤ |x (e i0)|}).indicator (fun _ => (1 : ℝ)) (jx e x0 y) * Real.exp (-U (jx e x0 y))) (Bx ι Pw) :=
      ind_int he x0 hP hx cU cl
    rw [hM]
    unfold bI
    rw [← integral_const_mul]
    refine setIntegral_mono_on ib (i1.const_mul _) (Bx_meas Pw) fun y hy => ?_
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hq : 0 ≤ 4 / Pw ^ 2 * ∑ v, w (e v) ^ 2 * y v ^ 2 := mul_nonneg (by positivity) (sum_nonneg fun v _ => by positivity)
    by_cases h : jx e x0 y ∈ {x : A → ℝ | Pw / 2 ≤ |x (e i0)|}
    · rw [Set.indicator_of_mem h]
      refine one_le_pow₀ ?_
      have h' : Pw / 2 ≤ |y i0| := by have h9 : Pw / 2 ≤ |jx e x0 y (e i0)| := h; rwa [jx_in he] at h9
      have h6 : y i0 ^ 2 ≤ ∑ v, w (e v) ^ 2 * y v ^ 2 := by
        have := single_le_sum (f := fun v => w (e v) ^ 2 * y v ^ 2) (fun v _ => by positivity) (mem_univ i0)
        simpa [hw1] using this
      have h7 : (Pw / 2) ^ 2 ≤ y i0 ^ 2 := by rw [← sq_abs (y i0)]; exact pow_le_pow_left₀ (by positivity) h' 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [Set.indicator_of_notMem h]; exact pow_nonneg hq k
  calc _ ≤ (4 / Pw ^ 2) ^ k * M k := h5
    _ ≤ (4 / Pw ^ 2) ^ k * (ρ ^ k * M 0) := mul_le_mul_of_nonneg_left (h2 k le_rfl) (by positivity)
    _ = _ := by rw [hM0, mul_pow]; ring

include he in
/-- **all labels of `T`.** -/
theorem tail_all (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw) (hU : ContinuousOn U (Om A Pw)) (T : Finset A) (hTe : ∀ u ∈ T, ∃ i, e i = u) {η : ℝ}
    (h : ∀ i, e i ∈ T → bI e x0 Pw U ({x | Pw / 2 ≤ |x (e i)|}.indicator fun _ => 1) ≤ η * bI e x0 Pw U (fun _ => 1)) :
    bI e x0 Pw U ((Bad T Pw).indicator fun _ => 1) ≤ T.card * η * bI e x0 Pw U (fun _ => 1) := by
  have ib : ∀ {s : Set (A → ℝ)}, IsClosed s → IntegrableOn (fun y => s.indicator (fun _ => (1 : ℝ)) (jx e x0 y) * Real.exp (-U (jx e x0 y))) (Bx ι Pw) := fun cl => ind_int he x0 hP hx hU cl
  have cl : ∀ u : A, IsClosed {x : A → ℝ | Pw / 2 ≤ |x u|} := fun u => isClosed_le continuous_const (continuous_apply _).abs
  have h1 : bI e x0 Pw U ((Bad T Pw).indicator fun _ => 1) ≤ ∑ u ∈ T, bI e x0 Pw U ({x | Pw / 2 ≤ |x u|}.indicator fun _ => 1) := by
    unfold bI
    rw [← integral_finset_sum _ fun u _ => ib (cl u)]
    refine setIntegral_mono_on (ib (Bad_closed T Pw)) (integrable_finset_sum _ fun u _ => ib (cl u)) (Bx_meas Pw) fun y _ => ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have nn : ∀ u ∈ T, 0 ≤ ({x : A → ℝ | Pw / 2 ≤ |x u|}).indicator (fun _ => (1 : ℝ)) (jx e x0 y) := fun u _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases h : jx e x0 y ∈ Bad T Pw
    · rw [Set.indicator_of_mem h]
      obtain ⟨u, hu, hb⟩ := h
      refine le_trans (le_of_eq ?_) (single_le_sum nn hu)
      rw [Set.indicator_of_mem (show jx e x0 y ∈ {x : A → ℝ | Pw / 2 ≤ |x u|} from hb)]
    · rw [Set.indicator_of_notMem h]; exact sum_nonneg nn
  refine h1.trans ?_
  have h2 : ∀ u ∈ T, bI e x0 Pw U ({x | Pw / 2 ≤ |x u|}.indicator fun _ => 1) ≤ η * bI e x0 Pw U (fun _ => 1) := fun u hu => by
    obtain ⟨i, rfl⟩ := hTe u hu; exact h i hu
  refine (sum_le_card_nsmul T _ _ h2).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

end Tail

section Wt

variable {ι A : Type} [Fintype ι] [Fintype A] {e : ι → A} (he : Function.Injective e) {Pw : ℝ} {H : Matrix A A ℝ} {V : (A → ℝ) → ℝ}

include he in
/-- **the condition of `BoxTail`** for `x·Hx/2 + V` and weights under which the form changes little. -/
theorem wt_cond (hP : 0 < Pw) (hH : H.IsSymm) (hV : ContDiffOn ℝ 5 V (Om A Pw)) {μ ρ ω β : ℝ} (hμ : 0 ≤ μ) (hfl : ∀ z : A → ℝ, μ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (H *ᵥ z)) {w : A → ℝ} (hw : ∀ u, 0 < w u ∧ w u ≤ 1)
    {R : A → A → ℝ} (hR : ∀ u v, |H u v * (w u / w v - 1)| ≤ R u v) (hR1 : ∀ u, ∑ v, R u v ≤ μ / 4) (hR2 : ∀ v, ∑ u, R u v ≤ μ / 4)
    (hρ : ∀ u, ∑ v, |H u v| ≤ ρ) (hω : ∑ u with ¬ ∃ i, e i = u, w u ^ 2 ≤ ω) (h1 : Pw ^ 2 * ρ * ω ≤ 1 / 4)
    (hβ : ∀ x, (∀ u, |x u| ≤ Pw) → ∀ u, |Vj V 1 (Pi.single u 1) x| ≤ β) (h2 : Fintype.card ι * (Pw * β) ≤ 1 / 4) {x : A → ℝ} (hx : ∀ u, |x u| ≤ Pw) :
    3 / 4 * μ * ∑ i, w (e i) ^ 2 * x (e i) ^ 2 - 1 ≤ ∑ i, w (e i) ^ 2 * x (e i) * fderiv ℝ (Ux H V) x (Pi.single (e i) 1) := by
  have hxO : x ∈ Om A Pw := fun u => by have := hx u; linarith
  have hfd : ∀ u, fderiv ℝ (Ux H V) x (Pi.single u 1) = (H *ᵥ x) u + Vj V 1 (Pi.single u 1) x := fun u => by
    rw [Ux_fd hH hV hxO, lf_symm hH]
    unfold lf
    rw [dotProduct_single, mul_one]
  -- the full sum
  set z : A → ℝ := fun u => w u * x u with hz
  have hfull : 3 / 4 * μ * ∑ u, w u ^ 2 * x u ^ 2 ≤ ∑ u, w u ^ 2 * x u * (H *ᵥ x) u := by
    have k1 := ToP.schur (Matrix.of fun u v => H u v * (w u / w v - 1)) R (μ / 4) hR hR1 hR2 z
    have k2 := hfl z
    have k3 : z ⬝ᵥ z = ∑ u, w u ^ 2 * x u ^ 2 := sum_congr rfl fun u _ => by rw [hz]; ring
    have k4 : z ⬝ᵥ (H *ᵥ z) + z ⬝ᵥ ((Matrix.of fun u v => H u v * (w u / w v - 1)) *ᵥ z) = ∑ u, w u ^ 2 * x u * (H *ᵥ x) u := by
      rw [← dotProduct_add]
      refine sum_congr rfl fun u _ => ?_
      show z u * (∑ v, H u v * z v + ∑ v, H u v * (w u / w v - 1) * z v) = w u ^ 2 * x u * ∑ v, H u v * x v
      rw [← sum_add_distrib, mul_sum, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have := (hw v).1.ne'
      rw [hz]
      field_simp
      ring
    rw [← k4, ← k3]
    linarith
  have hspl : ∀ f : A → ℝ, ∑ u, f u = ∑ i, f (e i) + ∑ u with ¬ ∃ i, e i = u, f u := fun f => by
    rw [← sum_filter_add_sum_filter_not univ (fun u => ∃ i, e i = u) f]
    congr 1
    have e1 : (univ.filter fun u => ∃ i, e i = u) = univ.map ⟨e, he⟩ := by ext u; simp
    rw [e1, sum_map]; rfl
  have hHx : ∀ u, |(H *ᵥ x) u| ≤ ρ * Pw := fun u => by
    show |∑ v, H u v * x v| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ v, |H u v| * Pw := sum_le_sum fun v _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx v) (abs_nonneg _)
      _ ≤ ρ * Pw := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hρ u) hP.le
  have hout : ∑ u with ¬ ∃ i, e i = u, w u ^ 2 * x u * (H *ᵥ x) u ≤ 1 / 4 := by
    calc _ ≤ ∑ u with ¬ ∃ i, e i = u, w u ^ 2 * (Pw * (ρ * Pw)) := sum_le_sum fun u _ => by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (sq_nonneg _)
          rw [abs_mul]; exact mul_le_mul (hx u) (hHx u) (abs_nonneg _) hP.le
      _ = (∑ u with ¬ ∃ i, e i = u, w u ^ 2) * (Pw * (ρ * Pw)) := by rw [sum_mul]
      _ ≤ 1 / 4 := by
        by_cases hA : Nonempty A
        · obtain ⟨u⟩ := hA
          have hρ0 : 0 ≤ ρ := (sum_nonneg fun v _ => abs_nonneg (H u v)).trans (hρ u)
          calc _ ≤ ω * (Pw * (ρ * Pw)) := mul_le_mul_of_nonneg_right hω (by positivity)
            _ = Pw ^ 2 * ρ * ω := by ring
            _ ≤ 1 / 4 := h1
        · haveI := not_nonempty_iff.1 hA
          simp
  have hgr : -(1 / 4) ≤ ∑ i, w (e i) ^ 2 * x (e i) * Vj V 1 (Pi.single (e i) 1) x := by
    have k : |∑ i, w (e i) ^ 2 * x (e i) * Vj V 1 (Pi.single (e i) 1) x| ≤ Fintype.card ι * (Pw * β) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ (Pw * β) fun i _ => ?_).trans (by rw [nsmul_eq_mul, card_univ]))
      rw [mul_assoc, abs_mul, abs_mul]
      have h3 : |w (e i) ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hw _).1.le (hw _).2
      calc _ ≤ 1 * (Pw * β) := mul_le_mul h3 (mul_le_mul (hx _) (hβ x hx _) (abs_nonneg _) hP.le) (by positivity) zero_le_one
        _ = _ := one_mul _
    have := (abs_le.1 (k.trans h2)).1
    linarith
  have hlow : 3 / 4 * μ * ∑ i, w (e i) ^ 2 * x (e i) ^ 2 ≤ 3 / 4 * μ * ∑ u, w u ^ 2 * x u ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hspl fun u => w u ^ 2 * x u ^ 2]
    have : 0 ≤ ∑ u with ¬ ∃ i, e i = u, w u ^ 2 * x u ^ 2 := sum_nonneg fun u _ => by positivity
    linarith
  rw [hspl fun u => w u ^ 2 * x u * (H *ᵥ x) u] at hfull
  simp only [hfd, mul_add, sum_add_distrib]
  linarith

end Wt

/-! ## E. the average over the outer variables -/

section Avg

theorem exp_err {r δ t B : ℝ} (hr : |r| ≤ δ) (ht : |t| ≤ B) : t - (Real.exp δ - 1) * B ≤ Real.exp r * t := by
  have h1 : |Real.exp r - 1| ≤ Real.exp δ - 1 := by
    have h2 := abs_le.1 hr
    have h3 : Real.exp r ≤ Real.exp δ := Real.exp_le_exp.2 h2.2
    have h4 : Real.exp (-δ) ≤ Real.exp r := Real.exp_le_exp.2 h2.1
    have h5 : 2 ≤ Real.exp δ + Real.exp (-δ) := by linarith [Real.add_one_le_exp δ, Real.add_one_le_exp (-δ)]
    rw [abs_le]; constructor <;> linarith
  have h6 : |(Real.exp r - 1) * t| ≤ (Real.exp δ - 1) * B := bmul h1 ht
  have := (abs_le.1 h6).1
  linarith

/-- one inner integral. -/
theorem avg_inner {ι A : Type} [Fintype ι] [Fintype A] {e : ι → A} (he : Function.Injective e) (x0 : A → ℝ) {Pw : ℝ} {U Φ : (A → ℝ) → ℝ} (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw)
    (hU : ContinuousOn U (Om A Pw)) (hΦ : ContinuousOn Φ (Om A Pw)) {W : (ι → ℝ) → ℝ} {c δ B : ℝ} (hc : 0 ≤ c) (hW0 : ∀ y ∉ Bx ι Pw, W y = 0)
    (hW : ∀ y ∈ Bx ι Pw, ∃ r, |r| ≤ δ ∧ W y = c * Real.exp (-U (jx e x0 y)) * Real.exp r) (hB : ∀ x, (∀ u, |x u| ≤ Pw) → |Φ x| ≤ B)
    (hin : 0 ≤ bI e x0 Pw U (fun x => Φ x - (Real.exp δ - 1) * B)) : 0 ≤ ∫ y, W y * Φ (jx e x0 y) := by
  by_cases hi : Integrable fun y => W y * Φ (jx e x0 y)
  swap
  · rw [integral_undef hi]
  have h1 : ∫ y, W y * Φ (jx e x0 y) = ∫ y in Bx ι Pw, W y * Φ (jx e x0 y) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [hW0 y hy, zero_mul]
  rw [h1]
  refine le_trans (mul_nonneg hc hin) ?_
  unfold bI
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((bI_int he x0 hP hx hU (F := fun x => Φ x - (Real.exp δ - 1) * B) (hΦ.sub continuousOn_const)).const_mul c) hi.integrableOn (Bx_meas Pw) fun y hy => ?_
  obtain ⟨r, hr, hWy⟩ := hW y hy
  have h2 := exp_err hr (hB _ (jx_le he x0 hx hy))
  have h3 : 0 ≤ c * Real.exp (-U (jx e x0 y)) := mul_nonneg hc (Real.exp_pos _).le
  rw [hWy]
  calc _ = c * Real.exp (-U (jx e x0 y)) * (Φ (jx e x0 y) - (Real.exp δ - 1) * B) := by ring
    _ ≤ c * Real.exp (-U (jx e x0 y)) * (Real.exp r * Φ (jx e x0 y)) := mul_le_mul_of_nonneg_left h2 h3
    _ = _ := by ring

/-- the outer integrals. -/
theorem avg_outer {J Ω : Type} [Fintype J] [MeasureSpace Ω] [SigmaFinite (volume : Measure Ω)] (pr : J → Prop) [DecidablePred pr] (G : (J → ℝ) × Ω → ℝ)
    (h : ∀ o w, 0 ≤ ∫ y, G ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => ℝ) pr).symm (y, o), w)) : 0 ≤ ∫ p, G p := by
  by_cases hi : Integrable G
  swap
  · rw [integral_undef hi]
  have h1 : ∫ p, G p = ∫ w, ∫ x, G (x, w) := integral_prod_symm G hi
  rw [h1]
  refine integral_nonneg fun w => ?_
  show 0 ≤ ∫ x, G (x, w)
  by_cases hw : Integrable fun x => G (x, w)
  swap
  · rw [integral_undef hw]
  have mp := (volume_preserving_piEquivPiSubtypeProd (fun _ : J => ℝ) pr).symm
  have h2 : ∫ x, G (x, w) = ∫ a, G ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => ℝ) pr).symm a, w) := (mp.integral_comp' (fun x => G (x, w))).symm
  have h3 : Integrable fun a => G ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => ℝ) pr).symm a, w) := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hw
  rw [h2, show (volume : Measure (({i // pr i} → ℝ) × ({i // ¬ pr i} → ℝ))) = (volume : Measure ({i // pr i} → ℝ)).prod volume from rfl, integral_prod_symm _ h3]
  exact integral_nonneg fun o => h o w

end Avg

/-! ## the density of one family -/

section Fam

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) {n sR : ℕ} {hB : GeomB g sR}

theorem norm_dens {R : ℕ} [NeZero R] {K : Comps R} (E : Expo K) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) :
    ‖E.dens σ x w‖ = (∏ c ∈ σ, ‖E.Phi c x (w c)‖) * (∏ u ∈ univ \ lab (K.WW σ), E.chi x u) * Real.exp (-E.act σ x w) := by
  have h : ‖((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ)‖ = ∏ u ∈ univ \ lab (K.WW σ), E.chi x u := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    exact prod_nonneg fun u _ => by unfold Expo.chi; split_ifs <;> norm_num
  unfold Expo.dens
  rw [norm_mul, norm_mul, norm_prod, h, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- the sum of the functions of the tilt at the labels `x`. -/
def Tl (q : ℝ) (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) : ℝ := ∑ z : Si M, NGloc.hq P q z (cfgF P n σ x w).2

theorem hq_bd (q : ℝ) (hq : 0 ≤ q) (hq3 : q ≤ 3) (hP : 0 ≤ P.Pw) (z : Si M) (v : Bo (side M 0) → Circle) : |NGloc.hq P q z v| ≤ (4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2 := by
  have h : |NGloc.fh P z v| ≤ 4 * P.Pw := by
    unfold NGloc.fh
    split_ifs with h
    · exact h
    · rw [abs_zero]; linarith
  have hq' : |6 * q| ≤ 18 := by rw [abs_of_nonneg (by linarith)]; linarith
  exact bsub (bpow h 4) (bmul hq' (bpow h 2))

/-- a label that is not near `z` : the functions of the tilt far from `z` do not read the labels near `z`. -/
theorem hq_far (q : ℝ) (σ : Finset (P.cmp n sR hB).C) {x x' : A0Var M → ℝ} (w : ∀ c, (P.cmp n sR hB).Om c) {z z' : Si M} {r : ℕ} (hx : ∀ u, own u ∉ NGloc.Ball z r → x u = x' u) (hz : z' ∉ NGloc.Ball z (r + 1)) :
    NGloc.hq P q z' (cfgF P n σ x w).2 = NGloc.hq P q z' (cfgF P n σ x' w).2 := by
  have h1 : ∀ s : Si M, dT z' s ≤ 1 → s ∉ NGloc.Ball z r := fun s hs h => hz (by
    unfold NGloc.Ball at h ⊢
    rw [mem_filter] at h ⊢
    refine ⟨mem_univ _, ?_⟩
    have := MiP.dT_tri z s z'
    rw [MiP.dT_comm s z'] at this
    have := h.2; omega)
  have h2 : ∀ b : Bo M, dT z' b.1 ≤ 1 → labF P n σ x w (Sum.inr b) = labF P n σ x' w (Sum.inr b) := fun b hb => by
    unfold labF
    rw [hx (Sum.inr b) (h1 _ hb)]
  have e0 : dT z' z' ≤ 1 := by rw [MiP.dT_self]; norm_num
  have h3 : FlP.sum4 (labF P n σ x w) (z', HiggsIF.d01) = FlP.sum4 (labF P n σ x' w) (z', HiggsIF.d01) := by
    unfold FlP.sum4
    rw [h2 (z', _) e0, h2 (z' + ev M _, _) (MiP.dT_ev1 z' _), h2 (z' + ev M _, _) (MiP.dT_ev1 z' _), h2 (z', _) e0]
  have h4 : plaqU (cl (cfgF P n σ x w).2) (z', HiggsIF.d01) = plaqU (cl (cfgF P n σ x' w).2) (z', HiggsIF.d01) := by
    unfold cfgF
    exact ((FlP.plaq_conf (M := M) _ _ _ _).trans (congrArg (fun s : ℝ => Complex.exp (((P.p.eh 0 * s : ℝ) : ℂ) * Complex.I)) h3)).trans (FlP.plaq_conf (M := M) _ _ _ _).symm
  unfold NGloc.hq NGloc.fh NGloc.fz
  rw [h4]

theorem ball_card (z : Cube M) (r : ℕ) : (NGloc.Ball z r).card ≤ (2 * r + 1) ^ 3 := by
  unfold NGloc.Ball
  convert (MiP.cubesT (n := M)).ball z r

/-- the tilt changes little with the labels near `z`. -/
theorem Tl_diff {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 3) (hP : 0 ≤ P.Pw) (σ : Finset (P.cmp n sR hB).C) {x x' : A0Var M → ℝ} (w : ∀ c, (P.cmp n sR hB).Om c) {z : Si M} {r : ℕ} (hx : ∀ u, own u ∉ NGloc.Ball z r → x u = x' u) :
    |Tl P q σ x w - Tl P q σ x' w| ≤ (2 * r + 3) ^ 3 * (2 * ((4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2)) := by
  unfold Tl
  rw [← sum_sub_distrib]
  have h1 : ∑ z' : Si M, (NGloc.hq P q z' (cfgF P n σ x w).2 - NGloc.hq P q z' (cfgF P n σ x' w).2) = ∑ z' ∈ NGloc.Ball z (r + 1), (NGloc.hq P q z' (cfgF P n σ x w).2 - NGloc.hq P q z' (cfgF P n σ x' w).2) := by
    refine (sum_subset (subset_univ _) fun z' _ hz' => ?_).symm
    rw [hq_far P q σ w hx hz', sub_self]
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * ((4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2)) fun z' _ => ?_).trans ?_)
  · have := bsub (hq_bd P q hq hq3 hP z' (cfgF P n σ x w).2) (hq_bd P q hq hq3 hP z' (cfgF P n σ x' w).2)
    linarith
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := ball_card z (r + 1)
    have h2 : ((NGloc.Ball z (r + 1)).card : ℝ) ≤ ((2 * (r + 1) + 1) ^ 3 : ℕ) := by exact_mod_cast this
    refine h2.trans (le_of_eq ?_)
    push_cast; ring

variable {P}

/-- the labels near `z` are retained labels when no component is near `z`. -/
theorem near_ret {σ : Finset (P.cmp n sR hB).C} {z : Si M} (hg : Disjoint ((P.cmp n sR hB).WW σ) (NGloc.Ball z (NGloc.rA P))) (hr : NGloc.rI P ≤ NGloc.rA P) {u : A0Var M} (hu : own u ∈ NGloc.Ball z (NGloc.rI P)) :
    own u ∉ (P.cmp n sR hB).WW σ ∧ u ∉ (P.cmp n sR hB).HH σ := by
  have h1 : own u ∈ NGloc.Ball z (NGloc.rA P) := by
    unfold NGloc.Ball at hu ⊢
    rw [mem_filter] at hu ⊢
    exact ⟨mem_univ _, hu.2.trans hr⟩
  have h2 : own u ∉ (P.cmp n sR hB).WW σ := fun h => disjoint_left.1 hg h h1
  refine ⟨h2, fun h => h2 ?_⟩
  obtain ⟨c, hc, hu'⟩ := mem_biUnion.1 h
  exact mem_biUnion.2 ⟨c, hc, (mem_lab _ u).1 ((P.cmp n sR hB).H_sub c hu')⟩

/-- **the average of one family without components near `z`** is nonnegative when all inner integrals are. -/
theorem fam_avg (E : Expo (P.cmp n sR hB)) (hEP : E.P = P.Pw) (hP : 0 < P.Pw) {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 3) {z : Si M} (hr : NGloc.rI P ≤ NGloc.rA P) {σ : Finset (P.cmp n sR hB).C}
    (hg : Disjoint ((P.cmp n sR hB).WW σ) (NGloc.Ball z (NGloc.rA P))) {U Φ : (A0Var M → ℝ) → ℝ} {δ₁ δ₂ B : ℝ}
    (hL : ∀ x x' w, (∀ u, |x u| ≤ P.Pw) → (∀ u, |x' u| ≤ P.Pw) → (∀ u, own u ∉ NGloc.Ball z (NGloc.rI P) → x u = x' u) → (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → |(E.act σ x w - E.act σ x' w) - (U x - U x')| ≤ δ₁)
    (hδ : NGloc.lamS P * ((2 * NGloc.rI P + 3) ^ 3 * (2 * ((4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2))) ≤ δ₂)
    (hU : ContinuousOn U (Om (A0Var M) P.Pw)) (hΦ : ContinuousOn Φ (Om (A0Var M) P.Pw)) (hB' : ∀ x, (∀ u, |x u| ≤ P.Pw) → |Φ x| ≤ B)
    (hin : ∀ {ι : Type} [Fintype ι] {e : ι → A0Var M}, Function.Injective e → (∀ u, (∃ i, e i = u) ↔ own u ∈ NGloc.Ball z (NGloc.rI P)) → ∀ x0 : A0Var M → ℝ, (∀ u, |x0 u| ≤ P.Pw) →
      0 ≤ bI e x0 P.Pw U (fun x => Φ x - (Real.exp (δ₁ + δ₂) - 1) * B)) :
    0 ≤ ∫ p, NGloc.wS P E q σ p * Φ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) := by
  set J := univ \ (P.cmp n sR hB).HH σ with hJ
  set I := NGloc.Ball z (NGloc.rI P) with hI
  haveI : SigmaFinite (volume : Measure (∀ c : σ, (P.cmp n sR hB).Om c)) := inferInstance
  refine avg_outer (J := ↥J) (Ω := ∀ c : σ, (P.cmp n sR hB).Om c) (fun i => own i.1 ∈ I) (fun p => NGloc.wS P E q σ p * Φ (PRF1P.ext J p.1)) fun o w0 => ?_
  set w : ∀ c, (P.cmp n sR hB).Om c := (P.cmp n sR hB).extw σ w0 with hw
  set Eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥J => ℝ) (fun i => own i.1 ∈ I) with hEqv
  have eE : ∀ y (i : ↥J), Eqv.symm (y, o) i = if h : own i.1 ∈ I then y ⟨i, h⟩ else o ⟨i, h⟩ := fun y i => rfl
  set e : {i : ↥J // own i.1 ∈ I} → A0Var M := fun i => i.1.1 with he
  have hei : Function.Injective e := fun a b h => Subtype.ext (Subtype.ext h)
  have her : ∀ u, (∃ i, e i = u) ↔ own u ∈ I := fun u => by
    constructor
    · rintro ⟨i, rfl⟩; exact i.2
    · intro h; exact ⟨⟨⟨u, mem_sdiff.2 ⟨mem_univ _, (near_ret hg hr h).2⟩⟩, h⟩, rfl⟩
  set x0 : A0Var M → ℝ := PRF1P.ext J (Eqv.symm (0, o)) with hx0
  have hx0I : ∀ u, own u ∈ I → x0 u = 0 := fun u hu => by
    have hm : u ∈ J := mem_sdiff.2 ⟨mem_univ _, (near_ret hg hr hu).2⟩
    rw [hx0]; unfold PRF1P.ext; rw [dif_pos hm, eE, dif_pos hu]; rfl
  have hxj : ∀ y, PRF1P.ext J (Eqv.symm (y, o)) = jx e x0 y := fun y => by
    funext u
    by_cases hu : own u ∈ I
    · obtain ⟨i, rfl⟩ := (her u).2 hu
      rw [jx_in hei]
      unfold PRF1P.ext
      rw [dif_pos i.1.2, eE, dif_pos i.2]
    · rw [jx_out x0 y (fun h => hu ((her u).1 h)), hx0]
      unfold PRF1P.ext
      by_cases hm : u ∈ J
      · rw [dif_pos hm, dif_pos hm, eE, eE, dif_neg hu, dif_neg hu]
      · rw [dif_neg hm, dif_neg hm]
  have hoff : ∀ y u, own u ∉ I → jx e x0 y u = x0 u := fun y u hu => jx_out x0 y fun h => hu ((her u).1 h)
  -- the weight
  set N : (A0Var M → ℝ) → ℝ := fun x => (∏ c ∈ σ, ‖E.Phi c x (w c)‖) * ∏ u ∈ univ \ lab ((P.cmp n sR hB).WW σ), E.chi x u with hN
  have hwS : ∀ y, NGloc.wS P E q σ (Eqv.symm (y, o), w0) = N (jx e x0 y) * Real.exp (-E.act σ (jx e x0 y) w) * Real.exp (-(NGloc.lamS P * Tl P q σ (jx e x0 y) w)) := fun y => by
    unfold NGloc.wS
    have h1 : E.dnn σ (Eqv.symm (y, o), w0) = E.dens σ (jx e x0 y) w := by rw [← hxj]; rfl
    have h2 : ∑ z : Si M, NGloc.hq P q z (NGloc.cfP' P σ (Eqv.symm (y, o), w0)).2 = Tl P q σ (jx e x0 y) w := by rw [← hxj]; rfl
    rw [h1, h2, norm_dens]
  have hchi : ∀ x u, E.chi x u = if |x u| ≤ P.Pw then 1 else 0 := fun x u => by unfold Expo.chi; rw [hEP]
  have hphi : ∀ y, ∀ c ∈ σ, E.Phi c (jx e x0 y) (w c) = E.Phi c x0 (w c) := fun y c hc => E.Phi_reads c _ _ _ fun u hu => hoff y u fun h =>
    (near_ret hg hr h).1 (mem_biUnion.2 ⟨c, hc, (mem_lab _ u).1 (mem_sdiff.1 hu).1⟩)
  have hN0 : 0 ≤ N x0 := mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (prod_nonneg fun u _ => by rw [hchi]; split_ifs <;> norm_num)
  have hNin : ∀ y ∈ Bx {i : ↥J // own i.1 ∈ I} P.Pw, N (jx e x0 y) = N x0 := fun y hy => by
    rw [hN]
    refine congrArg₂ _ (prod_congr rfl fun c hc => by rw [hphi y c hc]) (prod_congr rfl fun u _ => ?_)
    rw [hchi, hchi]
    by_cases hu : own u ∈ I
    · obtain ⟨i, rfl⟩ := (her u).2 hu
      rw [jx_in hei, if_pos (hy i), hx0I _ hu, abs_zero, if_pos hP.le]
    · rw [hoff y u hu]
  have hNout : ∀ y ∉ Bx {i : ↥J // own i.1 ∈ I} P.Pw, N (jx e x0 y) = 0 := fun y hy => by
    have : ∃ i, ¬ |y i| ≤ P.Pw := by by_contra h; push_neg at h; exact hy h
    obtain ⟨i, hi⟩ := this
    rw [hN]
    refine mul_eq_zero_of_right _ (prod_eq_zero (i := e i) (mem_sdiff.2 ⟨mem_univ _, fun h => (near_ret hg hr i.2).1 ((mem_lab _ _).1 h)⟩) ?_)
    rw [hchi, jx_in hei, if_neg hi]
  show 0 ≤ ∫ y, NGloc.wS P E q σ (Eqv.symm (y, o), w0) * Φ (PRF1P.ext J (Eqv.symm (y, o)))
  simp only [hxj]
  by_cases hz : N x0 = 0
  · refine le_of_eq (Eq.symm ?_)
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    show NGloc.wS P E q σ (Eqv.symm (y, o), w0) * Φ (jx e x0 y) = 0
    rw [hwS]
    by_cases hy : y ∈ Bx {i : ↥J // own i.1 ∈ I} P.Pw
    · rw [hNin y hy, hz]; ring
    · rw [hNout y hy]; ring
  -- all labels are in the windows
  have hph0 : ∀ c ∈ σ, E.Phi c x0 (w c) ≠ 0 := fun c hc h => hz (mul_eq_zero_of_left (prod_eq_zero hc (by rw [h, norm_zero])) _)
  have hwin : ∀ u, |x0 u| ≤ P.Pw := fun u => by
    by_cases hu : u ∈ lab ((P.cmp n sR hB).WW σ)
    · by_cases hu' : u ∈ (P.cmp n sR hB).HH σ
      · have : x0 u = 0 := by rw [hx0]; unfold PRF1P.ext; rw [dif_neg fun h => (mem_sdiff.1 h).2 hu']
        rw [this, abs_zero]; exact hP.le
      · obtain ⟨c, hc, hcu⟩ := mem_biUnion.1 ((mem_lab _ u).1 hu)
        rw [← hEP]
        exact E.Phi_win c x0 (w c) (hph0 c hc) u (mem_sdiff.2 ⟨(mem_lab _ u).2 hcu, fun h => hu' (mem_biUnion.2 ⟨c, hc, h⟩)⟩)
    · by_contra h
      refine hz (mul_eq_zero_of_right _ (prod_eq_zero (i := u) (mem_sdiff.2 ⟨mem_univ _, hu⟩) ?_))
      rw [hchi, if_neg h]
  refine avg_inner hei x0 hP hwin hU hΦ (c := N x0 * Real.exp (-E.act σ x0 w) * Real.exp (-(NGloc.lamS P * Tl P q σ x0 w)) * Real.exp (U x0)) (by positivity) (fun y hy => by rw [hwS, hNout y hy]; ring) (fun y hy => ?_) hB' (hin hei her x0 hwin)
  have hjw : ∀ u, |jx e x0 y u| ≤ P.Pw := jx_le hei x0 hwin hy
  refine ⟨-((E.act σ (jx e x0 y) w - E.act σ x0 w) - (U (jx e x0 y) - U x0)) - NGloc.lamS P * (Tl P q σ (jx e x0 y) w - Tl P q σ x0 w), ?_, ?_⟩
  · have h1 := hL (jx e x0 y) x0 w hjw hwin (hoff y) fun c hc => by rw [hphi y c hc]; exact hph0 c hc
    have h2 := Tl_diff P hq hq3 hP.le σ w (hoff y)
    have hl : 0 ≤ NGloc.lamS P := (Real.exp_pos _).le
    refine bsub (bneg h1) ?_
    rw [abs_mul, abs_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left h2 hl).trans hδ
  · rw [hwS, hNin y hy]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    ring

end Fam

/-! ## F. the sum over the families -/

section Sum

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

/-- `c_z ⬝ x` is the sum of the labels around the plaquette. -/
theorem cz_dot (z : Si M) (x : A0Var M → ℝ) : NGloc.cz z ⬝ᵥ x = FlP.sum4 x (z, HiggsIF.d01) := by
  have h : ∀ b : A0Var M, ∑ u, (Pi.single u (1 : ℝ) : A0Var M → ℝ) b * x u = x b := fun b => by
    rw [sum_eq_single b (fun u _ hu => by rw [Pi.single_eq_of_ne (Ne.symm hu), zero_mul]) (fun h => absurd (mem_univ b) h), Pi.single_eq_same, one_mul]
  unfold NGloc.cz FlP.sum4 dotProduct
  simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, h]

/-- the angle of a plaquette with small labels, without components near it. -/
theorem fh_eq (he : 0 < P.p.eh 0) (hP : 0 ≤ P.Pw) (hs : P.p.eh 0 * (4 * P.Pw) ≤ 1) {σ : Finset (P.cmp n sR hB).C} {z : Si M} (hg : Disjoint ((P.cmp n sR hB).WW σ) (NGloc.Ball z (NGloc.rA P)))
    (hr : NGloc.rI P ≤ NGloc.rA P) (hr1 : 1 ≤ NGloc.rI P) {x : A0Var M → ℝ} (w : ∀ c, (P.cmp n sR hB).Om c) (hx : ∀ u, own u ∈ NGloc.Ball z (NGloc.rI P) → |x u| ≤ P.Pw) :
    NGloc.fh P z (cfgF P n σ x w).2 = NGloc.cz z ⬝ᵥ x := by
  have hb : ∀ s : Si M, dT z s ≤ 1 → s ∈ NGloc.Ball z (NGloc.rI P) := fun s hs => by
    unfold NGloc.Ball; rw [mem_filter]; exact ⟨mem_univ _, hs.trans hr1⟩
  have h2 : ∀ b : Bo M, dT z b.1 ≤ 1 → labF P n σ x w (Sum.inr b) = x (Sum.inr b) ∧ |x (Sum.inr b)| ≤ P.Pw := fun b hb' =>
    ⟨IsP.labF_out _ _ (near_ret hg hr (u := Sum.inr b) (hb _ hb')).2, hx _ (hb _ hb')⟩
  have e0 : dT z z ≤ 1 := by rw [MiP.dT_self]; norm_num
  have a1 := h2 (z, HiggsIF.d01.1.1) e0
  have a2 := h2 (z + ev M HiggsIF.d01.1.1, HiggsIF.d01.1.2) (MiP.dT_ev1 z _)
  have a3 := h2 (z + ev M HiggsIF.d01.1.2, HiggsIF.d01.1.1) (MiP.dT_ev1 z _)
  have a4 := h2 (z, HiggsIF.d01.1.2) e0
  have h3 : FlP.sum4 (labF P n σ x w) (z, HiggsIF.d01) = FlP.sum4 x (z, HiggsIF.d01) := by
    unfold FlP.sum4
    exact congrArg₂ _ (congrArg₂ _ (congrArg₂ _ a1.1 a2.1) a3.1) a4.1
  have h4 : |FlP.sum4 x (z, HiggsIF.d01)| ≤ 4 * P.Pw := by
    unfold FlP.sum4
    have := bsub (bsub (badd a1.2 a2.2) a3.2) a4.2
    refine this.trans (by linarith)
  have h5 : NGloc.fz P z (cfgF P n σ x w).2 = FlP.sum4 x (z, HiggsIF.d01) := by
    unfold NGloc.fz cfgF
    have e1 : Complex.arg (plaqU (cl (conf (P.p.eh 0) P.rho (labF P n σ x w)).2) (z, HiggsIF.d01)) = P.p.eh 0 * FlP.sum4 x (z, HiggsIF.d01) := by
      refine (congrArg Complex.arg ((FlP.plaq_conf (M := M) _ _ _ _).trans (congrArg (fun s : ℝ => Complex.exp (((P.p.eh 0 * s : ℝ) : ℂ) * Complex.I)) h3))).trans ?_
      have h6 : |P.p.eh 0 * FlP.sum4 x (z, HiggsIF.d01)| ≤ 1 := by
        rw [abs_mul, abs_of_pos he]; exact (mul_le_mul_of_nonneg_left h4 he.le).trans hs
      have h7 := abs_le.1 h6
      have hpi := Real.pi_gt_three
      rw [Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩
    exact (congrArg (· / P.p.eh 0) e1).trans (mul_div_cancel_left₀ _ he.ne')
  unfold NGloc.fh
  rw [h5, if_pos h4, cz_dot]

theorem ms_hq (q : ℝ) (z : Si M) : Measurable fun v : Bo (side M 0) → Circle => NGloc.hq P q z v := by
  have h1 : Measurable fun v : Bo (side M 0) → Circle => NGloc.fz P z v := (FlP.ms_arg (M := M) z).div_const _
  have h2 : Measurable fun v : Bo (side M 0) → Circle => NGloc.fh P z v := by
    unfold NGloc.fh
    exact Measurable.ite (measurableSet_le h1.abs measurable_const) h1 measurable_const
  exact (h2.pow_const 4).sub ((h2.pow_const 2).const_mul _)

theorem ms_cf (σ : Finset (P.cmp n sR hB).C) : Measurable fun p : Pnt (P.cmp n sR hB) σ => (NGloc.cfP' P σ p).2 :=
  measurable_pi_iff.2 fun b => Circle.exp.continuous.measurable.comp ((FlP.ms_labF σ (Sum.inr b)).const_mul _)

/-- the weight is integrable, also with a bounded function. -/
theorem wS_int (E : Expo (P.cmp n sR hB)) (hE : E.Conv) (hEP : 0 ≤ E.P) (hP : 0 ≤ P.Pw) {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 3) {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ)
    {F : Pnt (P.cmp n sR hB) σ → ℝ} (hF : Measurable F) {B : ℝ} (hFB : ∀ p, |F p| ≤ B) : Integrable fun p => NGloc.wS P E q σ p * F p := by
  have h0 : Integrable (E.dnn σ) := IsP.dens_int E hE hEP hσ
  have h1 : Integrable fun p => ‖E.dnn σ p‖ := h0.norm
  have hT : Measurable fun p : Pnt (P.cmp n sR hB) σ => ∑ z : Si M, NGloc.hq P q z (NGloc.cfP' P σ p).2 := Finset.measurable_sum _ fun z _ => (ms_hq q z).comp (ms_cf σ)
  have hG : Measurable fun p : Pnt (P.cmp n sR hB) σ => Real.exp (-(NGloc.lamS P * ∑ z : Si M, NGloc.hq P q z (NGloc.cfP' P σ p).2)) * F p :=
    (Real.measurable_exp.comp (hT.const_mul _).neg).mul hF
  have hl : 0 ≤ NGloc.lamS P := (Real.exp_pos _).le
  set c : ℝ := NGloc.lamS P * (Fintype.card (Si M) * ((4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2)) with hc
  have h2 : ∀ p, ‖Real.exp (-(NGloc.lamS P * ∑ z : Si M, NGloc.hq P q z (NGloc.cfP' P σ p).2)) * F p‖ ≤ Real.exp c * B := fun p => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hFB p) (norm_nonneg _) (Real.exp_pos _).le
    have h3 : |∑ z : Si M, NGloc.hq P q z (NGloc.cfP' P σ p).2| ≤ Fintype.card (Si M) * ((4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ _ fun z _ => hq_bd P q hq hq3 hP z _).trans (by rw [nsmul_eq_mul, card_univ]))
    have h4 := mul_le_mul_of_nonneg_left (neg_le.1 (neg_le_of_abs_le h3)) hl
    rw [hc]; linarith
  refine (h1.mul_bdd (c := Real.exp c * B) hG.aestronglyMeasurable (Filter.Eventually.of_forall h2)).congr (Filter.Eventually.of_forall fun p => ?_)
  show ‖E.dnn σ p‖ * (Real.exp _ * F p) = NGloc.wS P E q σ p * F p
  unfold NGloc.wS
  ring

theorem wS_nn (E : Expo (P.cmp n sR hB)) (q : ℝ) (σ : Finset (P.cmp n sR hB).C) (p : Pnt (P.cmp n sR hB) σ) : 0 ≤ NGloc.wS P E q σ p := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem fam_mem {σ : Finset (P.cmp n sR hB).C} (h : σ ∈ (P.cmp n sR hB).fam ∅) : (P.cmp n sR hB).Sep σ := (mem_filter.1 h).2.1

/-- the total weight is positive: the empty family. -/
theorem wS_pos (E : Expo (P.cmp n sR hB)) (hE : E.Conv) (hEP : 0 < E.P) (hP : 0 ≤ P.Pw) {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 3) : 0 < ∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, NGloc.wS P E q σ p := by
  have h0 : (∅ : Finset (P.cmp n sR hB).C) ∈ (P.cmp n sR hB).fam ∅ := by
    unfold Comps.fam
    rw [mem_filter]
    exact ⟨mem_univ _, fun c hc => absurd hc (notMem_empty c), biUnion_empty⟩
  have hnn : ∀ σ ∈ (P.cmp n sR hB).fam ∅, 0 ≤ ∫ p, NGloc.wS P E q σ p := fun σ _ => integral_nonneg fun p => wS_nn E q σ p
  refine lt_of_lt_of_le ?_ (single_le_sum hnn h0)
  have hi : Integrable fun p => NGloc.wS P E q ∅ p := by
    have := wS_int E hE hEP.le hP hq hq3 (fam_mem h0) (F := fun _ => 1) measurable_const (B := 1) (fun _ => by simp)
    simpa using this
  rw [integral_pos_iff_support_of_nonneg (fun p => wS_nn E q ∅ p) hi]
  set S : Set (↥(univ \ (P.cmp n sR hB).HH ∅) → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (-E.P) E.P with hS
  have hsub : S ×ˢ (Set.univ : Set (∀ c : ↥(∅ : Finset (P.cmp n sR hB).C), (P.cmp n sR hB).Om c)) ⊆ Function.support fun p => NGloc.wS P E q ∅ p := by
    intro p hp
    have hp1 : ∀ i, |p.1 i| < E.P := fun i => abs_lt.2 (hp.1 i (Set.mem_univ i))
    have hx : ∀ u, E.chi (PRF1P.ext (univ \ (P.cmp n sR hB).HH ∅) p.1) u = 1 := fun u => by
      unfold Expo.chi
      refine if_pos ?_
      unfold PRF1P.ext
      split_ifs with hu
      · exact (hp1 _).le
      · rw [abs_zero]; exact hEP.le
    show NGloc.wS P E q ∅ p ≠ 0
    unfold NGloc.wS
    refine mul_ne_zero ?_ (Real.exp_pos _).ne'
    show ‖E.dens ∅ _ _‖ ≠ 0
    rw [norm_dens]
    simp only [hx, prod_const_one, prod_empty, one_mul]
    exact (Real.exp_pos _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  show 0 < ((volume : Measure (↥(univ \ (P.cmp n sR hB).HH ∅) → ℝ)).prod (volume : Measure (∀ c : ↥(∅ : Finset (P.cmp n sR hB).C), (P.cmp n sR hB).Om c))) (S ×ˢ Set.univ)
  rw [Measure.prod_prod]
  refine ENNReal.mul_pos ?_ ?_
  · have ho : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    exact (ho.measure_pos volume ⟨fun _ => 0, fun i _ => ⟨by linarith, hEP⟩⟩).ne'
  · haveI : IsEmpty ↥(∅ : Finset (P.cmp n sR hB).C) := ⟨fun c => absurd c.2 (notMem_empty _)⟩
    rw [volume_pi, Measure.pi_of_empty]
    simp

/-- **the sum over all families**: when the average of every family without components near `z` of `h + C` is nonnegative, then `ν*(h) + C` is at least `-B ν*(bad)`. -/
theorem sum_all (E : Expo (P.cmp n sR hB)) (hE : E.Conv) (hEP : 0 < E.P) (hP : 0 ≤ P.Pw) {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 3) {z : Si M} {C B : ℝ} (hBC : (4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2 + |C| ≤ B)
    (h : ∀ σ ∈ (P.cmp n sR hB).fam ∅, Disjoint ((P.cmp n sR hB).WW σ) (NGloc.Ball z (NGloc.rA P)) → 0 ≤ ∫ p, NGloc.wS P E q σ p * (NGloc.hS P q z σ p + C)) :
    -(B * NGloc.nuS P E q (NGloc.badS P z)) ≤ NGloc.nuS P E q (NGloc.hS P q z) + C := by
  have hD := wS_pos E hE hEP hP hq hq3
  set D := ∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, NGloc.wS P E q σ p with hDd
  have hhS : ∀ (σ : Finset (P.cmp n sR hB).C) (p : Pnt (P.cmp n sR hB) σ), |NGloc.hS P q z σ p| ≤ (4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2 := fun σ p => hq_bd P q hq hq3 hP z _
  have hB0 : 0 ≤ B := le_trans (by positivity) hBC
  have i1 : ∀ σ ∈ (P.cmp n sR hB).fam ∅, Integrable fun p => NGloc.wS P E q σ p * NGloc.hS P q z σ p := fun σ hσ =>
    wS_int E hE hEP.le hP hq hq3 (fam_mem hσ) (F := NGloc.hS P q z σ) ((ms_hq q z).comp (ms_cf σ)) (hhS σ)
  have i2 : ∀ σ ∈ (P.cmp n sR hB).fam ∅, ∀ c : ℝ, Integrable fun p => NGloc.wS P E q σ p * c := fun σ hσ c =>
    wS_int E hE hEP.le hP hq hq3 (fam_mem hσ) (F := fun _ => c) measurable_const (fun _ => le_rfl)
  have key : ∀ σ ∈ (P.cmp n sR hB).fam ∅, -(B * ∫ p, NGloc.wS P E q σ p * NGloc.badS P z σ p) ≤ ∫ p, NGloc.wS P E q σ p * (NGloc.hS P q z σ p + C) := by
    intro σ hσ
    by_cases hd : Disjoint ((P.cmp n sR hB).WW σ) (NGloc.Ball z (NGloc.rA P))
    · have h1 : ∀ p, NGloc.badS P z σ p = 0 := fun p => if_pos hd
      simp only [h1, mul_zero, integral_zero, neg_zero]
      exact h σ hσ hd
    · have h1 : ∀ p, NGloc.badS P z σ p = 1 := fun p => if_neg hd
      simp only [h1]
      rw [← integral_const_mul, ← integral_neg]
      refine integral_mono ((i2 σ hσ 1).const_mul B).neg ?_ fun p => ?_
      · simp only [mul_add]; exact (i1 σ hσ).add (i2 σ hσ C)
      · have h2 := (abs_le.1 (hhS σ p)).1
        have h3 := neg_abs_le C
        have h4 := wS_nn E q σ p
        show -(B * (NGloc.wS P E q σ p * 1)) ≤ NGloc.wS P E q σ p * (NGloc.hS P q z σ p + C)
        nlinarith
  have hs := sum_le_sum key
  rw [sum_neg_distrib, ← mul_sum] at hs
  have h5 : ∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, NGloc.wS P E q σ p * (NGloc.hS P q z σ p + C) = (∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, NGloc.wS P E q σ p * NGloc.hS P q z σ p) + C * D := by
    rw [hDd, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ hσ => ?_
    simp only [mul_add]
    rw [integral_add (i1 σ hσ) (i2 σ hσ C), integral_mul_const]
    ring
  rw [h5] at hs
  unfold NGloc.nuS
  rw [← hDd]
  rw [← mul_div_assoc, ← neg_div, div_add' _ _ _ hD.ne']
  exact div_le_div_of_nonneg_right hs hD.le

end Sum

end NGcr

end

end PaperLean

open Finset MeasureTheory Matrix Filter

namespace PaperLean

noncomputable section

namespace NGcr

/-! ## N. the numbers -/

section Num

/-- the constants that depend on `Ct` : the sums over the lattice, the size `aC` of everything of order 1, the rate of the weights. -/
def S4 (t : ℝ) : ℝ := 4 * ToP.Ssh t
def aC (Ct : ℝ) : ℝ := 1 + 12 * Ct * (1 + S4 (1 / Ct))
def kC (Ct : ℝ) : ℝ := 1 / (16 * Ct ^ 3 * (S4 (1 / (2 * Ct)) + 1))
def sl (l : ℝ) : ℝ := Real.exp (-(l / 10))

theorem S4_nn (t : ℝ) : 0 ≤ S4 t := mul_nonneg (by norm_num) (ToP.Ssh_nonneg t)

/-- **what is needed of `l`.** -/
structure Num (Ct l : ℝ) : Prop where
  n1 : 1000 ≤ l
  n2 : 10 ^ 6 * aC Ct ^ 10 * sl l ≤ 1
  n3 : 10 ^ 6 * l ^ 100 * sl l ≤ 1
  n4 : aC Ct * S4 (1 / (2 * Ct)) * Real.exp (-((l ^ 2 / 4 - 1) / (4 * Ct))) ≤ sl l ^ 200
  n5 : l ^ 8 * aC Ct * S4 (kC Ct) * Real.exp (-(kC Ct * (l ^ 2 / 4 - 1) / 2)) ≤ 1 / 4
  n6 : (l ^ 6 + 2 * (l + 1) + 1) * (4 * Ct / 3) * (4 / l ^ 8) ≤ Real.exp (-40)
  n7 : l ^ 17 * Real.exp (-(l ^ 2 / 16)) ≤ sl l ^ 25 / 20
  n8 : Real.exp (-(l ^ 2 / 2)) * ((l ^ 2 / 2 + 3) ^ 3 * (2 * ((4 * l ^ 4) ^ 4 + 18 * (4 * l ^ 4) ^ 2))) ≤ sl l ^ 200

theorem ev1 (C : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) : ∀ᶠ l : ℝ in atTop, C * l ^ k * Real.exp (-(c * l)) ≤ 1 := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := k) hc).def (show (0 : ℝ) < 1 / (|C| + 1) by positivity)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with l hl hl0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at hl
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  calc C * l ^ k ≤ (|C| + 1) * l ^ k := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
    _ ≤ (|C| + 1) * (1 / (|C| + 1) * Real.exp (c * l)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = Real.exp (c * l) := by field_simp

theorem ev2 (C : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) (b : ℝ) : ∀ᶠ l : ℝ in atTop, C * l ^ k * Real.exp (-(c * l ^ 2)) ≤ Real.exp (-(b * l)) := by
  filter_upwards [ev1 |C| k one_pos, eventually_ge_atTop ((b + 1) / c), eventually_ge_atTop (0 : ℝ)] with l h1 h2 h3
  rw [div_le_iff₀ hc] at h2
  have h4 : Real.exp (-(c * l ^ 2)) ≤ Real.exp (-(1 * l)) * Real.exp (-(b * l)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
  calc C * l ^ k * Real.exp (-(c * l ^ 2)) ≤ |C| * l ^ k * Real.exp (-(c * l ^ 2)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (Real.exp_pos _).le
    _ ≤ |C| * l ^ k * (Real.exp (-(1 * l)) * Real.exp (-(b * l))) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = |C| * l ^ k * Real.exp (-(1 * l)) * Real.exp (-(b * l)) := by ring
    _ ≤ 1 * Real.exp (-(b * l)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := one_mul _

theorem sl_pow (l : ℝ) (n : ℕ) : sl l ^ n = Real.exp (-(n / 10 * l)) := by
  unfold sl; rw [← Real.exp_nat_mul]; congr 1; ring

theorem kC_pos {Ct : ℝ} (h : 1 ≤ Ct) : 0 < kC Ct := by
  have := S4_nn (1 / (2 * Ct)); unfold kC; positivity

theorem num_ev {Ct : ℝ} (hCt : 1 ≤ Ct) : ∀ᶠ l : ℝ in atTop, Num Ct l := by
  have hk := kC_pos hCt
  have hCt0 : 0 < Ct := by linarith
  have e2 := ev1 (10 ^ 6 * aC Ct ^ 10) 0 (show (0 : ℝ) < 1 / 10 by norm_num)
  have e3 := ev1 (10 ^ 6) 100 (show (0 : ℝ) < 1 / 10 by norm_num)
  have e4 := ev2 (aC Ct * S4 (1 / (2 * Ct)) * Real.exp (1 / (4 * Ct))) 0 (show 0 < 1 / (16 * Ct) by positivity) (200 / 10)
  have e5 := ev2 (4 * (aC Ct * S4 (kC Ct) * Real.exp (kC Ct / 2))) 8 (show 0 < kC Ct / 8 by positivity) 0
  have e7 := ev2 20 17 (show (0 : ℝ) < 1 / 16 by norm_num) (25 / 10)
  have e8 := ev2 (2 * (256 + 18 * 16)) 24 (show (0 : ℝ) < 1 / 2 by norm_num) (200 / 10)
  have e6 : ∀ᶠ l : ℝ in atTop, 5 * (16 * Ct / 3) * Real.exp 40 ≤ l := eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1000 : ℝ), e2, e3, e4, e5, e6, e7, e8] with l h1 h2 h3 h4 h5 h6 h7 h8
  have hl0 : 0 < l := by linarith
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) h2
    unfold sl; rw [pow_zero, mul_one]; congr 3; ring
  · refine le_trans (le_of_eq ?_) h3
    unfold sl; congr 3; ring
  · rw [sl_pow]
    refine le_trans (le_of_eq ?_) h4
    rw [pow_zero, mul_one, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    field_simp
    ring
  · have h9 : Real.exp (-(kC Ct * (l ^ 2 / 4 - 1) / 2)) = Real.exp (kC Ct / 2) * Real.exp (-(kC Ct / 8 * l ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h9]
    have h10 : Real.exp (-(0 * l)) = 1 := by simp
    rw [h10] at h5
    linarith
  · have hE : 0 < Real.exp 40 := Real.exp_pos _
    rw [Real.exp_neg, ← one_div, le_div_iff₀ hE]
    have k1 : l ^ 6 + 2 * (l + 1) + 1 ≤ 5 * l ^ 6 := by
      have : l ≤ l ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
      have : 1 ≤ l ^ 6 := one_le_pow₀ (by linarith)
      linarith
    calc (l ^ 6 + 2 * (l + 1) + 1) * (4 * Ct / 3) * (4 / l ^ 8) * Real.exp 40 ≤ 5 * l ^ 6 * (4 * Ct / 3) * (4 / l ^ 8) * Real.exp 40 := by gcongr
      _ = 5 * (16 * Ct / 3) * Real.exp 40 / l ^ 2 := by field_simp; ring
      _ ≤ l / l ^ 2 := by gcongr
      _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  · rw [sl_pow]
    have : l ^ 17 * Real.exp (-(l ^ 2 / 16)) = (20 * l ^ 17 * Real.exp (-(1 / 16 * l ^ 2))) / 20 := by
      rw [show 1 / 16 * l ^ 2 = l ^ 2 / 16 by ring]; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h7) (by norm_num)
  · rw [sl_pow]
    refine le_trans ?_ h8
    have k1 : (l ^ 2 / 2 + 3) ^ 3 ≤ (l ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have k2 : 2 * ((4 * l ^ 4) ^ 4 + 18 * (4 * l ^ 4) ^ 2) ≤ 2 * (256 + 18 * 16) * l ^ 16 := by
      have : l ^ 8 ≤ l ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    calc _ ≤ Real.exp (-(l ^ 2 / 2)) * ((l ^ 2) ^ 3 * (2 * (256 + 18 * 16) * l ^ 16)) := by gcongr
      _ = 2 * (256 + 18 * 16) * l ^ 22 * Real.exp (-(1 / 2 * l ^ 2)) := by rw [show 1 / 2 * l ^ 2 = l ^ 2 / 2 by ring]; ring
      _ ≤ 2 * (256 + 18 * 16) * l ^ 24 * Real.exp (-(1 / 2 * l ^ 2)) := by
        have : l ^ 22 ≤ l ^ 24 := pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr

theorem num_ex : ∃ L : ℝ → ℝ, ∀ Ct, 1 ≤ Ct → ∀ l, L Ct ≤ l → Num Ct l := by
  have h : ∀ Ct : ℝ, ∃ L : ℝ, 1 ≤ Ct → ∀ l, L ≤ l → Num Ct l := fun Ct => by
    by_cases hCt : 1 ≤ Ct
    · obtain ⟨L, hL⟩ := eventually_atTop.1 (num_ev hCt)
      exact ⟨L, fun _ l hl => hL l hl⟩
    · exact ⟨0, fun h => absurd h hCt⟩
  choose L hL using h
  exact ⟨L, fun Ct hCt l hl => hL Ct hCt l hl⟩

end Num

/-! ## G. the bounds near one plaquette -/

section Lat

variable {M : ℕ} [NeZero M]

theorem S4_sum {t : ℝ} (ht : 0 < t) (q : Cube M) : ∑ u : A0Var M, Real.exp (-t * (dT q (own u) : ℝ)) ≤ S4 t := by
  have h := ToP.labels (MiP.cubesT (n := M)) (cb := (own : A0Var M → Cube M)) (n₀ := 4) (fun q => FoP.own_card' q) ht q
  unfold S4; exact_mod_cast h

theorem S4_sum' {t : ℝ} (ht : 0 < t) (q : Cube M) : ∑ u : A0Var M, Real.exp (-t * (dT (own u) q : ℝ)) ≤ S4 t := by
  refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) (S4_sum ht q)
  rw [MiP.dT_comm]

/-- the sum of the absolute values; the restriction to a set of labels. -/
def nrm {A : Type} [Fintype A] (a : A → ℝ) : ℝ := ∑ u, |a u|
def ct {A : Type} (T : Finset A) (a : A → ℝ) : A → ℝ := fun u => if u ∈ T then a u else 0

theorem nrm_nn {A : Type} [Fintype A] (a : A → ℝ) : 0 ≤ nrm a := sum_nonneg fun _ _ => abs_nonneg _

theorem nrm_ct {A : Type} [Fintype A] (T : Finset A) (a : A → ℝ) : nrm (ct T a) ≤ nrm a := sum_le_sum fun u _ => by
  unfold ct; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem ct_abs {A : Type} (T : Finset A) (a : A → ℝ) (u : A) : |ct T a u| ≤ |a u| := by
  unfold ct; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- the values of a decaying vector: its sum, and the sum of what is cut off. -/
theorem dec_nrm {Ct c : ℝ} (hCt : 0 < Ct) (hc : 0 ≤ c) {z : Cube M} {a : A0Var M → ℝ} (h : ∀ u, |a u| ≤ c * Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct)) : nrm a ≤ c * S4 (1 / Ct) := by
  refine (sum_le_sum fun u _ => h u).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) (S4_sum' (t := 1 / Ct) (by positivity) z)) hc
  congr 1; ring

theorem dec_cut {Ct c : ℝ} (hCt : 0 < Ct) (hc : 0 ≤ c) {z : Cube M} {a : A0Var M → ℝ} (h : ∀ u, |a u| ≤ c * Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct)) {r : ℝ} {T : Finset (A0Var M)}
    (hT : ∀ u, u ∉ T → r ≤ (dT (own u) z : ℝ)) : nrm (a - ct T a) ≤ c * S4 (1 / (2 * Ct)) * Real.exp (-(r / (2 * Ct))) := by
  have k : ∀ u, |(a - ct T a) u| ≤ c * (Real.exp (-(1 / (2 * Ct)) * (dT (own u) z : ℝ)) * Real.exp (-(r / (2 * Ct)))) := fun u => by
    show |a u - ct T a u| ≤ _
    unfold ct
    split_ifs with hu
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_zero]
      refine (h u).trans (mul_le_mul_of_nonneg_left ?_ hc)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : r / (2 * Ct) ≤ (dT (own u) z : ℝ) / (2 * Ct) := div_le_div_of_nonneg_right (hT u hu) (by positivity)
      have h2 : -((dT (own u) z : ℕ) : ℝ) / Ct = -(1 / (2 * Ct)) * (dT (own u) z : ℝ) - (dT (own u) z : ℝ) / (2 * Ct) := by field_simp; ring
      rw [h2]; linarith
  refine (sum_le_sum fun u _ => k u).trans ?_
  rw [← mul_sum, ← sum_mul]
  have := S4_sum' (M := M) (t := 1 / (2 * Ct)) (by positivity) z
  calc _ ≤ c * (S4 (1 / (2 * Ct)) * Real.exp (-(r / (2 * Ct)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le) hc
    _ = _ := by ring

/-- a form with bounded columns. -/
theorem lf_bd {A : Type} [Fintype A] {H : Matrix A A ℝ} {ρ : ℝ} (hρ : ∀ w, ∑ u, |H u w| ≤ ρ) (a x : A → ℝ) {X : ℝ} (hx : ∀ u, |x u| ≤ X) (hX : 0 ≤ X) : |lf H a x| ≤ ρ * nrm a * X := by
  unfold lf dotProduct mulVec dotProduct
  calc _ ≤ ∑ u, ∑ w, |H u w| * |a w| * X := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
        rw [abs_mul, ← sum_mul]
        refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => by rw [abs_mul])) (hx u) (abs_nonneg _) (sum_nonneg fun w _ => by positivity)
    _ = ∑ w, (∑ u, |H u w|) * |a w| * X := by
        rw [sum_comm]; exact sum_congr rfl fun w _ => by rw [sum_mul, sum_mul]
    _ ≤ ∑ w, ρ * |a w| * X := sum_le_sum fun w _ => by have := hρ w; gcongr
    _ = _ := by unfold nrm; rw [mul_sum, sum_mul]

/-! multilinear differences -/

variable {A : Type} [Fintype A]

theorem mul3 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => A → ℝ) ℝ) {β B τ : ℝ} (hβ : 0 ≤ β) (hT : ∀ a, |T a| ≤ β * ∏ i, nrm (a i)) (hB : 0 ≤ B) (hτ : 0 ≤ τ) {a b c a' b' c' : A → ℝ}
    (ha : nrm a ≤ B) (hb : nrm b ≤ B) (hc : nrm c ≤ B) (ha' : nrm a' ≤ B) (hb' : nrm b' ≤ B) (hc' : nrm c' ≤ B) (h1 : nrm (a - a') ≤ τ) (h2 : nrm (b - b') ≤ τ) (h3 : nrm (c - c') ≤ τ) :
    |T ![a, b, c] - T ![a', b', c']| ≤ 3 * (β * B ^ 2 * τ) := by
  have e1 : T ![a - a', b, c] = T ![a, b, c] - T ![a', b, c] := by
    have h := T.map_update_sub ![a, b, c] 0 a a'
    have k : ∀ x : A → ℝ, Function.update ![a, b, c] 0 x = ![x, b, c] := fun x => by funext i; fin_cases i <;> rfl
    rwa [k, k, k] at h
  have e2 : T ![a', b - b', c] = T ![a', b, c] - T ![a', b', c] := by
    have h := T.map_update_sub ![a', b, c] 1 b b'
    have k : ∀ x : A → ℝ, Function.update ![a', b, c] 1 x = ![a', x, c] := fun x => by funext i; fin_cases i <;> rfl
    rwa [k, k, k] at h
  have e3 : T ![a', b', c - c'] = T ![a', b', c] - T ![a', b', c'] := by
    have h := T.map_update_sub ![a', b', c] 2 c c'
    have k : ∀ x : A → ℝ, Function.update ![a', b', c] 2 x = ![a', b', x] := fun x => by funext i; fin_cases i <;> rfl
    rwa [k, k, k] at h
  have p : ∀ x1 x2 x3 : A → ℝ, |T ![x1, x2, x3]| ≤ β * (nrm x1 * nrm x2 * nrm x3) := fun x1 x2 x3 => by
    have := hT ![x1, x2, x3]
    rwa [Fin.prod_univ_three] at this
  have n := fun x : A → ℝ => nrm_nn x
  have q1 : |T ![a - a', b, c]| ≤ β * (τ * B * B) := (p _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h1 hb (n _) hτ) hc (n _) (by positivity)) hβ)
  have q2 : |T ![a', b - b', c]| ≤ β * (B * τ * B) := (p _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul ha' h2 (n _) hB) hc (n _) (by positivity)) hβ)
  have q3 : |T ![a', b', c - c']| ≤ β * (B * B * τ) := (p _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul ha' hb' (n _) hB) h3 (n _) (by positivity)) hβ)
  have e : T ![a, b, c] - T ![a', b', c'] = T ![a - a', b, c] + T ![a', b - b', c] + T ![a', b', c - c'] := by rw [e1, e2, e3]; ring
  rw [e]
  refine (badd (badd q1 q2) q3).trans (le_of_eq (by ring))

theorem mul4 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => A → ℝ) ℝ) {β B τ : ℝ} (hβ : 0 ≤ β) (hT : ∀ a, |T a| ≤ β * ∏ i, nrm (a i)) (hB : 0 ≤ B) (hτ : 0 ≤ τ) {a a' : A → ℝ}
    (ha : nrm a ≤ B) (ha' : nrm a' ≤ B) (h1 : nrm (a - a') ≤ τ) : |T ![a, a, a, a] - T ![a', a', a', a']| ≤ 4 * (β * B ^ 3 * τ) := by
  have e1 : T ![a - a', a, a, a] = T ![a, a, a, a] - T ![a', a, a, a] := by
    have h := T.map_update_sub ![a, a, a, a] 0 a a'
    have k : ∀ x : A → ℝ, Function.update ![a, a, a, a] 0 x = ![x, a, a, a] := fun x => by funext i; fin_cases i <;> rfl
    rwa [k, k, k] at h
  have e2 : T ![a', a - a', a, a] = T ![a', a, a, a] - T ![a', a', a, a] := by
    have h := T.map_update_sub ![a', a, a, a] 1 a a'
    have k : ∀ x : A → ℝ, Function.update ![a', a, a, a] 1 x = ![a', x, a, a] := fun x => by funext i; fin_cases i <;> rfl
    rwa [k, k, k] at h
  have e3 : T ![a', a', a - a', a] = T ![a', a', a, a] - T ![a', a', a', a] := by
    have h := T.map_update_sub ![a', a', a, a] 2 a a'
    have k : ∀ x : A → ℝ, Function.update ![a', a', a, a] 2 x = ![a', a', x, a] := fun x => by funext i; fin_cases i <;> rfl
    rwa [k, k, k] at h
  have e4 : T ![a', a', a', a - a'] = T ![a', a', a', a] - T ![a', a', a', a'] := by
    have h := T.map_update_sub ![a', a', a', a] 3 a a'
    have k : ∀ x : A → ℝ, Function.update ![a', a', a', a] 3 x = ![a', a', a', x] := fun x => by funext i; fin_cases i <;> rfl
    rwa [k, k, k] at h
  have p : ∀ x1 x2 x3 x4 : A → ℝ, |T ![x1, x2, x3, x4]| ≤ β * (nrm x1 * nrm x2 * nrm x3 * nrm x4) := fun x1 x2 x3 x4 => by
    have := hT ![x1, x2, x3, x4]
    rwa [Fin.prod_univ_four] at this
  have n := fun x : A → ℝ => nrm_nn x
  have q1 : |T ![a - a', a, a, a]| ≤ β * (τ * B * B * B) := (p _ _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul h1 ha (n _) hτ) ha (n _) (by positivity)) ha (n _) (by positivity)) hβ)
  have q2 : |T ![a', a - a', a, a]| ≤ β * (B * τ * B * B) := (p _ _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul ha' h1 (n _) hB) ha (n _) (by positivity)) ha (n _) (by positivity)) hβ)
  have q3 : |T ![a', a', a - a', a]| ≤ β * (B * B * τ * B) := (p _ _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul ha' ha' (n _) hB) h1 (n _) (by positivity)) ha (n _) (by positivity)) hβ)
  have q4 : |T ![a', a', a', a - a']| ≤ β * (B * B * B * τ) := (p _ _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul ha' ha' (n _) hB) ha' (n _) (by positivity)) h1 (n _) (by positivity)) hβ)
  have e : T ![a, a, a, a] - T ![a', a', a', a'] = T ![a - a', a, a, a] + T ![a', a - a', a, a] + T ![a', a', a - a', a] + T ![a', a', a', a - a'] := by rw [e1, e2, e3, e4]; ring
  rw [e]
  refine (badd (badd (badd q1 q2) q3) q4).trans (le_of_eq (by ring))

end Lat

/-! ## I. one box near one plaquette -/

/-- the unit vector of a label (with the classical equality test). -/
abbrev sg {A : Type} (u : A) : A → ℝ := Pi.single u 1

theorem nrm_sg {A : Type} [Fintype A] (u : A) : nrm (sg u) = 1 := by
  unfold nrm
  have h1 : sg u u = 1 := Pi.single_eq_same _ _
  have h2 : ∀ w, w ≠ u → sg u w = 0 := fun w hw => Pi.single_eq_of_ne hw _
  rw [sum_eq_single u (fun w _ hw' => by rw [h2 w hw', abs_zero]) (fun h => absurd (mem_univ u) h), h1, abs_one]

section Pt

variable {M : ℕ} [NeZero M]

/-- the facts at one point of the construction: the form, the vectors, the small function. `D3c`, `D4c` : the values at the vacuum. -/
structure Hy (Ct l : ℝ) (H : Matrix (A0Var M) (A0Var M) ℝ) (V : (A0Var M → ℝ) → ℝ) (z : Si M) (v y : A0Var M → ℝ) (D3c D4c : ℝ) : Prop where
  hCt : 1 ≤ Ct
  N : Num Ct l
  symm : H.IsSymm
  floor : ∀ x : A0Var M → ℝ, 1 / Ct * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x)
  ent : ∀ u v, |H u v| ≤ Ct * Real.exp (-(1 / Ct) * (dT (own u) (own v) : ℝ))
  hv : H *ᵥ v = NGloc.cz z
  vd : ∀ u, |v u| ≤ 12 * Ct * Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct)
  yd : ∀ u, |y u| ≤ Ct * sl l ^ 10 * Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct)
  V5 : ContDiffOn ℝ 5 V (Om (A0Var M) (l ^ 4))
  Vk : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ a : Fin k → A0Var M → ℝ, |iteratedFDeriv ℝ k V x a| ≤ sl l ^ 9 * ∏ i, nrm (a i)
  V3 : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → |iteratedFDeriv ℝ 3 V x ![v, v, v]| ≤ sl l ^ 19
  V4 : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → |iteratedFDeriv ℝ 4 V x ![v, v, v, v] - D4c| ≤ sl l ^ 29
  Vy : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → |iteratedFDeriv ℝ 3 V x ![v, v, y] - D3c| ≤ sl l ^ 29

theorem sl_pos (l : ℝ) : 0 < sl l := Real.exp_pos _

variable {Ct l : ℝ}

theorem aC_facts (hCt : 1 ≤ Ct) : 1 ≤ aC Ct ∧ Ct * S4 (1 / Ct) ≤ aC Ct ∧ 12 * Ct ≤ aC Ct ∧ 12 * Ct * S4 (1 / Ct) ≤ aC Ct ∧ Ct ≤ aC Ct := by
  have h := S4_nn (1 / Ct)
  have h1 : 0 ≤ Ct * S4 (1 / Ct) := by positivity
  unfold aC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem Num.s1 (N : Num Ct l) : sl l ≤ 1 := by
  unfold sl; exact Real.exp_le_one_iff.2 (by linarith [N.n1])

/-- powers of `l` against `s`. -/
theorem Num.ls (N : Num Ct l) {k : ℕ} (hk : k ≤ 100) : 10 ^ 6 * l ^ k * sl l ≤ 1 := by
  have h1 : l ^ k ≤ l ^ 100 := pow_le_pow_right₀ (by linarith [N.n1]) hk
  have := sl_pos l
  calc _ ≤ 10 ^ 6 * l ^ 100 * sl l := by gcongr
    _ ≤ 1 := N.n3

/-- the radii. -/
theorem rI_bd (N : Num Ct l) : (⌊l ^ 2 / 4⌋₊ : ℝ) ≤ l ^ 2 / 4 ∧ l ^ 2 / 4 - 1 ≤ (⌊l ^ 2 / 4⌋₊ : ℝ) :=
  ⟨Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (l ^ 2 / 4)]⟩

theorem lab_card (N : Num Ct l) (z : Si M) {r : ℕ} (hr : r ≤ ⌊l ^ 2 / 4⌋₊) : ((lab (NGloc.Ball z r)).card : ℝ) ≤ l ^ 6 := by
  have h1 : (lab (NGloc.Ball z r)).card ≤ 4 * (2 * r + 1) ^ 3 := by
    rw [TcP.card_lab4]; exact Nat.mul_le_mul_left 4 (ball_card z r)
  have h2 : (r : ℝ) ≤ l ^ 2 / 4 := le_trans (by exact_mod_cast hr) (rI_bd N).1
  have h3 : ((lab (NGloc.Ball z r)).card : ℝ) ≤ 4 * (2 * r + 1) ^ 3 := by exact_mod_cast h1
  have hl := N.n1
  have h4 : 2 * (r : ℝ) + 1 ≤ 3 / 5 * l ^ 2 := by nlinarith
  calc _ ≤ 4 * (2 * (r : ℝ) + 1) ^ 3 := h3
    _ ≤ 4 * (3 / 5 * l ^ 2) ^ 3 := by gcongr
    _ ≤ l ^ 6 := by nlinarith [pow_pos (show 0 < l by linarith) 6]

variable {H : Matrix (A0Var M) (A0Var M) ℝ} {V : (A0Var M → ℝ) → ℝ} {z : Si M} {v y : A0Var M → ℝ} {D3c D4c : ℝ} (h : Hy Ct l H V z v y D3c D4c)

include h in
theorem Hy.row (u : A0Var M) : ∑ w, |H u w| ≤ aC Ct := by
  have hCt := h.hCt
  refine (sum_le_sum fun w _ => h.ent u w).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (S4_sum (by positivity) (own u)) (by linarith)).trans (aC_facts hCt).2.1

include h in
theorem Hy.col (w : A0Var M) : ∑ u, |H u w| ≤ aC Ct := by
  refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) (h.row w)
  rw [h.symm.apply]

/-- the inner half of the ball. -/
def TT (l : ℝ) (z : Si M) : Finset (A0Var M) := lab (NGloc.Ball z (⌊l ^ 2 / 4⌋₊ / 2))

theorem TT_mem {u : A0Var M} : u ∈ TT l z ↔ dT z (own u) ≤ ⌊l ^ 2 / 4⌋₊ / 2 := by
  unfold TT; rw [mem_lab]; unfold NGloc.Ball; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-! the weights `exp(-k d)`, `d` the distance to a cube `q` -/

def wt (k : ℝ) (q : Cube M) (u : A0Var M) : ℝ := Real.exp (-k * (dT (own u) q : ℝ))

theorem wt_01 {k : ℝ} (hk : 0 < k) (q : Cube M) (u : A0Var M) : 0 < wt k q u ∧ wt k q u ≤ 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by
  have : 0 ≤ k * (dT (own u) q : ℝ) := by positivity
  linarith)⟩

theorem kC_le (hCt : 1 ≤ Ct) : kC Ct ≤ 1 / (4 * Ct) := by
  have hCt0 : 0 < Ct := by linarith
  unfold kC
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 := S4_nn (1 / (2 * Ct))
  have h2 : Ct ≤ Ct ^ 3 := le_self_pow₀ hCt (by norm_num)
  nlinarith [mul_nonneg (pow_nonneg hCt0.le 3) h1]

/-- the change of the form by the weights. -/
theorem wt_R (hCt : 1 ≤ Ct) (hent : ∀ u v, |H u v| ≤ Ct * Real.exp (-(1 / Ct) * (dT (own u) (own v) : ℝ))) {k : ℝ} (hk : 0 < k) (hk4 : k ≤ 1 / (4 * Ct)) (q : Cube M) (u v : A0Var M) :
    |H u v * (wt k q u / wt k q v - 1)| ≤ 4 * Ct ^ 2 * k * Real.exp (-(1 / (2 * Ct)) * (dT (own u) (own v) : ℝ)) := by
  have hCt0 : 0 < Ct := by linarith
  set d : ℝ := (dT (own u) (own v) : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set t : ℝ := k * ((dT (own v) q : ℝ) - (dT (own u) q : ℝ)) with ht
  have h1 : wt k q u / wt k q v = Real.exp t := by unfold wt; rw [← Real.exp_sub]; congr 1; rw [ht]; ring
  have h2 : |t| ≤ k * d := by
    rw [ht, abs_mul, abs_of_pos hk]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have t1 : (dT (own u) q : ℝ) ≤ dT (own u) (own v) + dT (own v) q := by exact_mod_cast MiP.dT_tri _ _ _
    have t2 : (dT (own v) q : ℝ) ≤ dT (own v) (own u) + dT (own u) q := by exact_mod_cast MiP.dT_tri _ _ _
    rw [MiP.dT_comm (own v) (own u)] at t2
    rw [abs_le]; constructor <;> linarith
  have h3 : |Real.exp t - 1| ≤ k * d * Real.exp (k * d) := by
    have a1 := abs_le.1 h2
    have a2 : Real.exp t ≤ Real.exp (k * d) := Real.exp_le_exp.2 a1.2
    have a3 := Real.add_one_le_exp t
    have a4 : 0 ≤ k * d := by positivity
    have a5 : 1 ≤ Real.exp (k * d) := Real.one_le_exp a4
    have a6 := Real.add_one_le_exp (-(k * d))
    have a7 : Real.exp (k * d) * Real.exp (-(k * d)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have h4 : k * d * Real.exp (k * d) ≤ 4 * Ct * k * Real.exp (1 / (2 * Ct) * d) := by
    have b1 : k * d ≤ 1 / (4 * Ct) * d := mul_le_mul_of_nonneg_right hk4 hd0
    have b2 : 1 / (4 * Ct) * d ≤ Real.exp (1 / (4 * Ct) * d) := by linarith [Real.add_one_le_exp (1 / (4 * Ct) * d)]
    have b3 : d ≤ 4 * Ct * Real.exp (1 / (4 * Ct) * d) := by
      calc d = 4 * Ct * (1 / (4 * Ct) * d) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
    calc k * d * Real.exp (k * d) ≤ k * (4 * Ct * Real.exp (1 / (4 * Ct) * d)) * Real.exp (1 / (4 * Ct) * d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left b3 hk.le) (Real.exp_le_exp.2 b1) (Real.exp_pos _).le (by positivity)
      _ = 4 * Ct * k * (Real.exp (1 / (4 * Ct) * d) * Real.exp (1 / (4 * Ct) * d)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; field_simp; ring
  rw [h1, abs_mul]
  calc _ ≤ Ct * Real.exp (-(1 / Ct) * d) * (4 * Ct * k * Real.exp (1 / (2 * Ct) * d)) := mul_le_mul (hent u v) (h3.trans h4) (abs_nonneg _) (by positivity)
    _ = 4 * Ct ^ 2 * k * (Real.exp (-(1 / Ct) * d) * Real.exp (1 / (2 * Ct) * d)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; field_simp; ring

theorem wt_Rs (hCt : 1 ≤ Ct) : 4 * Ct ^ 2 * kC Ct * S4 (1 / (2 * Ct)) ≤ 1 / Ct / 4 := by
  have hCt0 : 0 < Ct := by linarith
  have hS := S4_nn (1 / (2 * Ct))
  unfold kC
  rw [div_div, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (pow_nonneg hCt0.le 3) hS, pow_pos hCt0 3]

/-- the weights outside of the ball. -/
theorem wt_out {k : ℝ} (hk : 0 < k) {ι : Type} [Fintype ι] {e : ι → A0Var M} (her : ∀ u, (∃ i, e i = u) ↔ own u ∈ NGloc.Ball z ⌊l ^ 2 / 4⌋₊) {i : ι} (hi : e i ∈ TT l z) :
    ∑ u with ¬ ∃ i, e i = u, wt k (own (e i)) u ^ 2 ≤ S4 k * Real.exp (-(k * (l ^ 2 / 4 - 1) / 2)) := by
  have hrI : l ^ 2 / 4 - 1 ≤ (⌊l ^ 2 / 4⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (l ^ 2 / 4)]
  have k1 : ∀ u ∈ univ.filter (fun u => ¬ ∃ i, e i = u), wt k (own (e i)) u ^ 2 ≤ Real.exp (-k * (dT (own u) (own (e i)) : ℝ)) * Real.exp (-(k * (l ^ 2 / 4 - 1) / 2)) := fun u hu => by
    have h1 : ¬ own u ∈ NGloc.Ball z ⌊l ^ 2 / 4⌋₊ := fun h9 => (mem_filter.1 hu).2 ((her u).2 h9)
    have h2 : ⌊l ^ 2 / 4⌋₊ < dT z (own u) := by
      by_contra h9; exact h1 (by unfold NGloc.Ball; rw [mem_filter]; exact ⟨mem_univ _, not_lt.1 h9⟩)
    have h3 := TT_mem.1 hi
    have h4 := MiP.dT_tri z (own (e i)) (own u)
    rw [MiP.dT_comm (own (e i)) (own u)] at h4
    have h5 : ⌊l ^ 2 / 4⌋₊ ≤ 2 * dT (own u) (own (e i)) := by omega
    have h6 : (⌊l ^ 2 / 4⌋₊ : ℝ) ≤ 2 * (dT (own u) (own (e i)) : ℝ) := by exact_mod_cast h5
    unfold wt
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  refine (sum_le_sum k1).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => (Real.exp_pos _).le).trans (S4_sum' hk (own (e i)))

include h in
theorem Hy.grad {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ l ^ 4) (u : A0Var M) : |Vj V 1 (sg u) x| ≤ sl l ^ 9 := by
  have h1 := h.Vk x hx 1 le_rfl (by norm_num) fun _ => sg u
  rw [Fin.prod_univ_one, nrm_sg, mul_one] at h1
  exact h1

theorem ran_card (N : Num Ct l) {ι : Type} [Fintype ι] {e : ι → A0Var M} (he : Function.Injective e) (her : ∀ u, (∃ i, e i = u) ↔ own u ∈ NGloc.Ball z ⌊l ^ 2 / 4⌋₊) : (Fintype.card ι : ℝ) ≤ l ^ 6 := by
  have h1 : Fintype.card ι ≤ (lab (NGloc.Ball z ⌊l ^ 2 / 4⌋₊)).card := by
    rw [← card_univ]
    exact card_le_card_of_injOn e (fun i _ => (mem_lab _ _).2 ((her _).1 ⟨i, rfl⟩)) fun i _ j _ hij => he hij
  exact le_trans (by exact_mod_cast h1) (lab_card N z le_rfl)

/-- the numbers of the tail. -/
theorem tail_num (hCt : 1 ≤ Ct) (N : Num Ct l) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ l ^ 6) : ((c + 2 * ⌈l⌉₊ + 1) / (3 / 4 * (1 / Ct)) * (4 / (l ^ 4) ^ 2)) ^ ⌈l⌉₊ ≤ sl l ^ 400 := by
  have hl0 : 0 < l := by linarith [N.n1]
  have hCt0 : 0 < Ct := by linarith
  have hc1 : ((⌈l⌉₊ : ℕ) : ℝ) ≤ l + 1 := (Nat.ceil_lt_add_one hl0.le).le
  have r1 : (c + 2 * ⌈l⌉₊ + 1) / (3 / 4 * (1 / Ct)) * (4 / (l ^ 4) ^ 2) ≤ Real.exp (-40) := by
    refine le_trans ?_ N.n6
    have e1 : (c + 2 * ⌈l⌉₊ + 1) / (3 / 4 * (1 / Ct)) * (4 / (l ^ 4) ^ 2) = (c + 2 * ⌈l⌉₊ + 1) * (4 * Ct / 3) * (4 / l ^ 8) := by field_simp
    rw [e1]
    gcongr
  calc _ ≤ Real.exp (-40) ^ ⌈l⌉₊ := pow_le_pow_left₀ (by positivity) r1 _
    _ ≤ sl l ^ 400 := by
      rw [← Real.exp_nat_mul, sl_pow]
      refine Real.exp_le_exp.2 ?_
      have := Nat.le_ceil l
      push_cast
      linarith

include h in
/-- the condition of the tail for the weights around one label. -/
theorem Hy.cond {ι : Type} [Fintype ι] {e : ι → A0Var M} (he : Function.Injective e) (her : ∀ u, (∃ i, e i = u) ↔ own u ∈ NGloc.Ball z ⌊l ^ 2 / 4⌋₊) {i : ι} (hi : e i ∈ TT l z) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ l ^ 4) :
    3 / 4 * (1 / Ct) * ∑ j, wt (kC Ct) (own (e i)) (e j) ^ 2 * x (e j) ^ 2 - 1 ≤ ∑ j, wt (kC Ct) (own (e i)) (e j) ^ 2 * x (e j) * fderiv ℝ (Ux H V) x (sg (e j)) := by
  have hCt := h.hCt
  have N := h.N
  have hl0 : 0 < l := by linarith [N.n1]
  have hCt0 : 0 < Ct := by linarith
  have hP : 0 < l ^ 4 := by positivity
  have hk := kC_pos hCt
  have hs := sl_pos l
  have hR1 : ∀ u : A0Var M, ∑ v : A0Var M, 4 * Ct ^ 2 * kC Ct * Real.exp (-(1 / (2 * Ct)) * (dT (own u) (own v) : ℝ)) ≤ 1 / Ct / 4 := fun u => by
    rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left (S4_sum (by positivity) (own u)) (by positivity)).trans (wt_Rs hCt)
  have hR2 : ∀ v : A0Var M, ∑ u : A0Var M, 4 * Ct ^ 2 * kC Ct * Real.exp (-(1 / (2 * Ct)) * (dT (own u) (own v) : ℝ)) ≤ 1 / Ct / 4 := fun v => by
    rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left (S4_sum' (by positivity) (own v)) (by positivity)).trans (wt_Rs hCt)
  have h89 : sl l ^ 9 ≤ sl l := by
    calc sl l ^ 9 ≤ sl l ^ 1 := pow_le_pow_of_le_one hs.le N.s1 (by norm_num)
      _ = sl l := pow_one _
  have hg : Fintype.card ι * (l ^ 4 * sl l ^ 9) ≤ 1 / 4 := by
    have h1 := N.ls (k := 10) (by norm_num)
    have h2 := ran_card N he her
    calc _ ≤ l ^ 6 * (l ^ 4 * sl l) := by gcongr
      _ = l ^ 10 * sl l := by ring
      _ ≤ 1 / 4 := by nlinarith
  have hn5 : (l ^ 4) ^ 2 * aC Ct * (S4 (kC Ct) * Real.exp (-(kC Ct * (l ^ 2 / 4 - 1) / 2))) ≤ 1 / 4 := by
    refine le_trans (le_of_eq ?_) N.n5
    ring
  have c1 := wt_01 (M := M) hk (own (e i))
  have c2 := wt_R hCt h.ent hk (kC_le hCt) (own (e i))
  have c3 := wt_out hk her hi
  have c4 : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → ∀ u, |Vj V 1 (sg u) x| ≤ sl l ^ 9 := fun x hx u => h.grad hx u
  refine wt_cond (w := wt (kC Ct) (own (e i))) (R := fun u v => 4 * Ct ^ 2 * kC Ct * Real.exp (-(1 / (2 * Ct)) * (dT (own u) (own v) : ℝ))) (ρ := aC Ct) (β := sl l ^ 9) (ω := S4 (kC Ct) * Real.exp (-(kC Ct * (l ^ 2 / 4 - 1) / 2)))
    he hP h.symm h.V5 (one_div_pos.2 hCt0).le h.floor c1 c2 hR1 hR2 h.row ?_ hn5 c4 hg hx
  convert c3

include h in
/-- **the tails in one box.** -/
theorem Hy.tail (hT : NGloc.BoxTail) {ι : Type} [Fintype ι] {e : ι → A0Var M} (he : Function.Injective e) (her : ∀ u, (∃ i, e i = u) ↔ own u ∈ NGloc.Ball z ⌊l ^ 2 / 4⌋₊) {x0 : A0Var M → ℝ} (hx : ∀ u, |x0 u| ≤ l ^ 4) :
    bI e x0 (l ^ 4) (Ux H V) ((Bad (TT l z) (l ^ 4)).indicator fun _ => 1) ≤ l ^ 6 * sl l ^ 400 * bI e x0 (l ^ 4) (Ux H V) (fun _ => 1) := by
  have hCt := h.hCt
  have N := h.N
  have hl := N.n1
  have hl0 : 0 < l := by linarith
  have hP : 0 < l ^ 4 := by positivity
  have hk := kC_pos hCt
  have hCt0 : 0 < Ct := by linarith
  have hs := sl_pos l
  have hU := (Ux_cd (H := H) h.V5).of_le (show (1 : WithTop ℕ∞) ≤ 5 by norm_num)
  have hZ0 : 0 ≤ bI e x0 (l ^ 4) (Ux H V) (fun _ => 1) := by
    unfold bI; exact integral_nonneg fun y => by positivity
  have hcard := ran_card N he her
  have hTe : ∀ u ∈ TT l z, ∃ i, e i = u := fun u hu => (her u).2 (by
    unfold NGloc.Ball; rw [mem_filter]; exact ⟨mem_univ _, (TT_mem.1 hu).trans (Nat.div_le_self _ _)⟩)
  have hrI := rI_bd N
  have one : ∀ i, e i ∈ TT l z → bI e x0 (l ^ 4) (Ux H V) ({x | l ^ 4 / 2 ≤ |x (e i)|}.indicator fun _ => 1) ≤ sl l ^ 400 * bI e x0 (l ^ 4) (Ux H V) (fun _ => 1) := by
    intro i hi
    have hw1 : wt (kC Ct) (own (e i)) (e i) = 1 := by unfold wt; rw [MiP.dT_self]; simp
    have ht := tail_one he x0 hT hP hx hU (wt_01 hk (own (e i))) i hw1 (m := 3 / 4 * (1 / Ct)) (by positivity) (fun x hx' _ => h.cond he her hi hx') ⌈l⌉₊
    exact ht.trans (mul_le_mul_of_nonneg_right (tail_num hCt N (Nat.cast_nonneg _) hcard) hZ0)
  refine (tail_all he x0 hP hx hU.continuousOn (TT l z) hTe one).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lab_card N z (Nat.div_le_self _ _)) (by positivity)) hZ0

end Pt

section Pt2

variable {M : ℕ} [NeZero M] {Ct l : ℝ} {H : Matrix (A0Var M) (A0Var M) ℝ} {V : (A0Var M → ℝ) → ℝ} {z : Si M} {v y : A0Var M → ℝ} {D3c D4c : ℝ}

/-- `a^k s^(m+1)` against `s^m`. -/
theorem Num.asm (N : Num Ct l) (hCt : 1 ≤ Ct) {k : ℕ} (hk : k ≤ 10) (m : ℕ) : 10 ^ 6 * (aC Ct ^ k * sl l ^ (m + 1)) ≤ sl l ^ m := by
  have h1 : aC Ct ^ k ≤ aC Ct ^ 10 := pow_le_pow_right₀ (aC_facts hCt).1 hk
  have hs := sl_pos l
  calc _ = 10 ^ 6 * aC Ct ^ k * sl l * sl l ^ m := by ring
    _ ≤ 10 ^ 6 * aC Ct ^ 10 * sl l * sl l ^ m := by gcongr
    _ ≤ 1 * sl l ^ m := mul_le_mul_of_nonneg_right N.n2 (by positivity)
    _ = _ := one_mul _

theorem Num.lsm (N : Num Ct l) {k : ℕ} (hk : k ≤ 100) (m : ℕ) : 10 ^ 6 * (l ^ k * sl l ^ (m + 1)) ≤ sl l ^ m := by
  have hs := sl_pos l
  calc _ = 10 ^ 6 * l ^ k * sl l * sl l ^ m := by ring
    _ ≤ 1 * sl l ^ m := mul_le_mul_of_nonneg_right (N.ls hk) (by positivity)
    _ = _ := one_mul _

theorem Num.sm (N : Num Ct l) {m n : ℕ} (h : m ≤ n) : sl l ^ n ≤ sl l ^ m := pow_le_pow_of_le_one (sl_pos l).le N.s1 h

variable (h : Hy Ct l H V z v y D3c D4c)

/-- the sizes of the vectors and of their parts in the inner half of the ball. -/
structure Sz (Ct l : ℝ) (z : Si M) (v y : A0Var M → ℝ) : Prop where
  v1 : nrm v ≤ aC Ct
  y1 : nrm y ≤ aC Ct * sl l ^ 10
  dv : nrm (v - ct (TT l z) v) ≤ sl l ^ 200
  dy : nrm (y - ct (TT l z) y) ≤ sl l ^ 200
  vs : ∀ u, |v u| ≤ aC Ct
  ys : ∀ u, |y u| ≤ aC Ct * sl l ^ 10

include h in
theorem Hy.sz : Sz Ct l z v y := by
  have hCt := h.hCt
  have N := h.N
  have hs := sl_pos l
  have hCt0 : 0 < Ct := by linarith
  obtain ⟨a1, a2, a3, a4, a5⟩ := aC_facts hCt
  have hout : ∀ u : A0Var M, u ∉ TT l z → (l ^ 2 / 4 - 1) / 2 ≤ (dT (own u) z : ℝ) := fun u hu => by
    have h1 : ⌊l ^ 2 / 4⌋₊ / 2 < dT z (own u) := not_le.1 fun h9 => hu (TT_mem.2 h9)
    rw [MiP.dT_comm] at h1
    have h2 : ⌊l ^ 2 / 4⌋₊ ≤ 2 * dT (own u) z := by omega
    have h3 : (⌊l ^ 2 / 4⌋₊ : ℝ) ≤ 2 * (dT (own u) z : ℝ) := by exact_mod_cast h2
    linarith [(rI_bd N).2]
  have hE : ∀ u : A0Var M, Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct) ≤ 1 := fun u => Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hCt0.le)
  have hS := S4_nn (1 / (2 * Ct))
  have e0 : (l ^ 2 / 4 - 1) / 2 / (2 * Ct) = (l ^ 2 / 4 - 1) / (4 * Ct) := by field_simp; ring
  have cut : ∀ {c : ℝ}, 0 ≤ c → c ≤ aC Ct → ∀ {a : A0Var M → ℝ}, (∀ u, |a u| ≤ c * Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct)) → nrm (a - ct (TT l z) a) ≤ sl l ^ 200 := by
    intro c hc0 hc a ha
    refine (dec_cut hCt0 hc0 ha hout).trans (le_trans ?_ N.n4)
    rw [e0]
    gcongr
  have s10 : sl l ^ 10 ≤ 1 := pow_le_one₀ hs.le N.s1
  have c2 : Ct * sl l ^ 10 ≤ aC Ct := by nlinarith
  refine ⟨(dec_nrm hCt0 (by positivity) h.vd).trans a4, ?_, cut (by positivity) a3 h.vd, cut (by positivity) c2 h.yd, fun u => ?_, fun u => ?_⟩
  · refine (dec_nrm hCt0 (by positivity) h.yd).trans ?_
    calc _ = Ct * S4 (1 / Ct) * sl l ^ 10 := by ring
      _ ≤ _ := by gcongr
  · exact (h.vd u).trans ((mul_le_of_le_one_right (by positivity) (hE u)).trans a3)
  · exact (h.yd u).trans ((mul_le_of_le_one_right (by positivity) (hE u)).trans (by gcongr))

/-- 24 times the coefficient `Q4`. -/
def Q24 (H : Matrix (A0Var M) (A0Var M) ℝ) (y : A0Var M → ℝ) (D3c D4c : ℝ) : ℝ := 12 * lf H y y + 12 * D3c + D4c

include h in
theorem Hy.Vb {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ l ^ 4) {j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) {a : A0Var M → ℝ} {c : ℝ} (ha : nrm a ≤ c) : |Vj V j a x| ≤ sl l ^ 9 * c ^ j := by
  have h1 := h.Vk x hx j hj hj4 fun _ => a
  rw [prod_const, card_univ, Fintype.card_fin] at h1
  have := sl_pos l
  refine h1.trans ?_
  have := nrm_nn a
  gcongr

theorem v3e (x a : A0Var M → ℝ) : Vj V 3 a x = iteratedFDeriv ℝ 3 V x ![a, a, a] := by
  unfold Vj; congr 1; funext i; fin_cases i <;> rfl
theorem v4e (x a : A0Var M → ℝ) : Vj V 4 a x = iteratedFDeriv ℝ 4 V x ![a, a, a, a] := by
  unfold Vj; congr 1; funext i; fin_cases i <;> rfl

include h in
/-- the third and fourth derivatives along the cut vectors. -/
theorem Hy.fine {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ l ^ 4) :
    |Vj V 3 (ct (TT l z) v) x| ≤ 2 * sl l ^ 19 ∧ |Vj V 4 (ct (TT l z) v) x - D4c| ≤ 2 * sl l ^ 29 ∧ |iteratedFDeriv ℝ 3 V x ![ct (TT l z) v, ct (TT l z) v, ct (TT l z) y] - D3c| ≤ 2 * sl l ^ 29 := by
  have N := h.N
  have hs := sl_pos l
  have hCt := h.hCt
  have ha := (aC_facts hCt).1
  have S := h.sz
  have hv' := (nrm_ct (TT l z) v).trans S.v1
  have hy1 : nrm y ≤ aC Ct := S.y1.trans (mul_le_of_le_one_right (by linarith) (pow_le_one₀ hs.le N.s1))
  have hy' := (nrm_ct (TT l z) y).trans hy1
  have p3 := mul3 (iteratedFDeriv ℝ 3 V x) (by positivity) (h.Vk x hx 3 (by norm_num) (by norm_num)) (by linarith) (by positivity) S.v1 S.v1 S.v1 hv' hv' hv' S.dv S.dv S.dv
  have py := mul3 (iteratedFDeriv ℝ 3 V x) (by positivity) (h.Vk x hx 3 (by norm_num) (by norm_num)) (by linarith) (by positivity) S.v1 S.v1 hy1 hv' hv' hy' S.dv S.dv S.dy
  have p4 := mul4 (iteratedFDeriv ℝ 4 V x) (by positivity) (h.Vk x hx 4 (by norm_num) (by norm_num)) (by linarith) (by positivity) S.v1 hv' S.dv
  have e2 : 3 * (sl l ^ 9 * aC Ct ^ 2 * sl l ^ 200) ≤ sl l ^ 29 := by
    have q := N.asm hCt (k := 2) (by norm_num) 208
    have q2 := N.sm (show 29 ≤ 208 by norm_num)
    have : 0 ≤ aC Ct ^ 2 * sl l ^ (208 + 1) := by positivity
    calc _ = 3 * (aC Ct ^ 2 * sl l ^ (208 + 1)) := by ring
      _ ≤ _ := by linarith
  have e3 : 4 * (sl l ^ 9 * aC Ct ^ 3 * sl l ^ 200) ≤ sl l ^ 29 := by
    have q := N.asm hCt (k := 3) (by norm_num) 208
    have q2 := N.sm (show 29 ≤ 208 by norm_num)
    have : 0 ≤ aC Ct ^ 3 * sl l ^ (208 + 1) := by positivity
    calc _ = 4 * (aC Ct ^ 3 * sl l ^ (208 + 1)) := by ring
      _ ≤ _ := by linarith
  have e4 := N.sm (show 19 ≤ 29 by norm_num)
  rw [v3e, v4e]
  have b1 := abs_le.1 p3
  have b2 := abs_le.1 py
  have b3 := abs_le.1 p4
  have b4 := abs_le.1 (h.V3 x hx)
  have b5 := abs_le.1 (h.V4 x hx)
  have b6 := abs_le.1 (h.Vy x hx)
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

include h in
theorem Hy.lfb (a : A0Var M → ℝ) {x : A0Var M → ℝ} {X c : ℝ} (ha : nrm a ≤ c) (hx : ∀ u, |x u| ≤ X) (hX : 0 ≤ X) : |lf H a x| ≤ aC Ct * c * X := by
  have h1 := (aC_facts h.hCt).1
  refine (lf_bd h.col a x hx hX).trans ?_
  gcongr

theorem lf_sub_l (a b x : A0Var M → ℝ) : lf H (a - b) x = lf H a x - lf H b x := by unfold lf; rw [mulVec_sub, sub_dotProduct]
theorem lf_sub_r (a b x : A0Var M → ℝ) : lf H x (a - b) = lf H x a - lf H x b := by unfold lf; rw [dotProduct_sub]

include h in
theorem Hy.yy : |lf H (ct (TT l z) y) (ct (TT l z) y) - lf H y y| ≤ sl l ^ 29 := by
  have N := h.N
  have hs := sl_pos l
  have hCt := h.hCt
  have ha := (aC_facts hCt).1
  have S := h.sz
  have hb : ∀ u, |y u| ≤ aC Ct := fun u => (S.ys u).trans (mul_le_of_le_one_right (by linarith) (pow_le_one₀ hs.le N.s1))
  have k1 := h.lfb (y - ct (TT l z) y) S.dy hb (by linarith)
  have k2 := h.lfb (y - ct (TT l z) y) S.dy (fun u => (ct_abs (TT l z) y u).trans (hb u)) (by linarith)
  have e : lf H (ct (TT l z) y) (ct (TT l z) y) - lf H y y = -(lf H (y - ct (TT l z) y) y + lf H (y - ct (TT l z) y) (ct (TT l z) y)) := by
    rw [lf_sub_l, lf_sub_l, lf_symm h.symm (ct (TT l z) y) y]; ring
  rw [e, abs_neg]
  refine (badd k1 k2).trans ?_
  have q := N.asm hCt (k := 2) (by norm_num) 199
  have q2 := N.sm (show 29 ≤ 199 by norm_num)
  have : 0 ≤ aC Ct ^ 2 * sl l ^ (199 + 1) := by positivity
  calc _ = 2 * (aC Ct ^ 2 * sl l ^ (199 + 1)) := by ring
    _ ≤ _ := by linarith

include h in
/-- **the data of the core in one box.** -/
theorem Hy.dat : Dat H V (l ^ 4) (ct (TT l z) v) (ct (TT l z) y) (10 * aC Ct ^ 3 * l ^ 4) (aC Ct ^ 2 * sl l ^ 18) (Q24 H y D3c D4c + sl l ^ 25 / 4) := by
  have N := h.N
  have hs := sl_pos l
  have hs1 := N.s1
  have hCt := h.hCt
  have ha := (aC_facts hCt).1
  have S := h.sz
  have hl := N.n1
  set a := aC Ct with had
  set s := sl l with hsd
  have hl4 : 1 ≤ l ^ 4 := one_le_pow₀ (by linarith)
  have hv' := (nrm_ct (TT l z) v).trans S.v1
  have hy10 := (nrm_ct (TT l z) y).trans S.y1
  have s10 : s ^ 10 ≤ 1 := pow_le_one₀ hs.le hs1
  have hy' : nrm (ct (TT l z) y) ≤ a := hy10.trans (mul_le_of_le_one_right (by linarith) s10)
  have hvs : ∀ u, |ct (TT l z) v u| ≤ a := fun u => (ct_abs _ _ u).trans (S.vs u)
  have hys : ∀ u, |ct (TT l z) y u| ≤ a := fun u => ((ct_abs _ _ u).trans (S.ys u)).trans (mul_le_of_le_one_right (by linarith) s10)
  have p1 : a ≤ a ^ 3 := le_self_pow₀ ha (by norm_num)
  have p2 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have p3 : 0 < a ^ 3 := by positivity
  have F1 : a ^ 3 * 1 ≤ a ^ 3 * l ^ 4 := mul_le_mul_of_nonneg_left hl4 p3.le
  have F2 : a * a * l ^ 4 ≤ 10 * a ^ 3 * l ^ 4 := by
    have : a * a ≤ 10 * a ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have F3 : a * a * a ≤ 10 * a ^ 3 * l ^ 4 := by nlinarith
  have one : ∀ {k : ℕ}, k ≤ 10 → s ^ 9 * a ^ k ≤ 1 := fun {k} hk => by
    have q := N.asm hCt hk 8
    have q2 : s ^ 8 ≤ 1 := pow_le_one₀ hs.le hs1
    have : 0 ≤ a ^ k * s ^ 9 := by positivity
    calc _ = a ^ k * s ^ (8 + 1) := by ring
      _ ≤ 1 := by linarith
  have w1 : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → |Vj V 1 (ct (TT l z) v) x| ≤ s ^ 9 * a := fun x hx => by simpa using h.Vb hx le_rfl (by norm_num) hv'
  have w2 : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → |Vj V 2 (ct (TT l z) v) x| ≤ s ^ 9 * a ^ 2 := fun x hx => h.Vb hx (by norm_num) (by norm_num) hv'
  have u2 : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → |Vj V 2 (ct (TT l z) y) x| ≤ s ^ 9 * (a * s ^ 10) ^ 2 := fun x hx => h.Vb hx (by norm_num) (by norm_num) hy10
  have sq1 : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ l ^ 4) → Vj V 1 (ct (TT l z) v) x ^ 2 ≤ a ^ 2 * s ^ 18 := fun x hx => by
    rw [← sq_abs]
    calc _ ≤ (s ^ 9 * a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (w1 x hx) 2
      _ = _ := by ring
  refine ⟨by nlinarith, by positivity, ?_, (h.lfb _ hv' hvs (by linarith)).trans F3, (h.lfb _ hy' hys (by linarith)).trans F3, fun x hx => (h.lfb _ hv' hx (by positivity)).trans F2, fun x hx => (h.lfb _ hy' hx (by positivity)).trans F2,
    fun x hx => (w1 x hx).trans (by simpa using one (k := 1) (by norm_num)), fun x hx => (w2 x hx).trans (one (by norm_num)), fun x hx => (h.Vb hx (by norm_num) (by norm_num) hv').trans (one (by norm_num)),
    fun x hx => (h.Vb hx (by norm_num) (by norm_num) hv').trans (one (by norm_num)), fun x hx => (h.Vb hx le_rfl (by norm_num) hy').trans (one (by norm_num)), fun x hx => (h.Vb hx (by norm_num) (by norm_num) hy').trans (one (by norm_num)), ?_, sq1, ?_⟩
  · have q := N.asm hCt (k := 2) (by norm_num) 17
    have q2 : s ^ 17 ≤ 1 := pow_le_one₀ hs.le hs1
    have : 0 ≤ a ^ 2 * s ^ 18 := by positivity
    calc a ^ 2 * s ^ 18 = a ^ 2 * s ^ (17 + 1) := by ring
      _ ≤ 1 := by linarith
  · intro x hx
    have k := h.Vk x hx 3 (by norm_num) (by norm_num) ![ct (TT l z) v, ct (TT l z) v, ct (TT l z) y]
    rw [Fin.prod_univ_three] at k
    refine k.trans (le_trans ?_ (one (k := 3) (by norm_num)))
    have n1 := nrm_nn (ct (TT l z) v)
    have n2 := nrm_nn (ct (TT l z) y)
    show s ^ 9 * (nrm (ct (TT l z) v) * nrm (ct (TT l z) v) * nrm (ct (TT l z) y)) ≤ _
    calc _ ≤ s ^ 9 * (a * a * a) := by gcongr
      _ = _ := by ring
  · intro x hx t ht0 htr
    obtain ⟨f3, f4, fy⟩ := h.fine hx
    have fyy := h.yy
    have m1 : |6 * t * Vj V 2 (ct (TT l z) v) x| ≤ 6 * (a ^ 2 * s ^ 18) * (s ^ 9 * a ^ 2) := bmul (bmul (bcst (by norm_num)) (by rw [abs_of_nonneg ht0]; exact htr)) (w2 x hx)
    have m2 : |3 * t ^ 2| ≤ 3 * (a ^ 2 * s ^ 18) ^ 2 := bmul (bcst (by norm_num)) (bpow (by rw [abs_of_nonneg ht0]; exact htr) 2)
    have m3 : |4 * (Vj V 1 (ct (TT l z) v) x * Vj V 3 (ct (TT l z) v) x)| ≤ 4 * (s ^ 9 * a * (2 * s ^ 19)) := bmul (bcst (by norm_num)) (bmul (w1 x hx) f3)
    have m4 : |6 * (Vj V 1 (ct (TT l z) v) x ^ 2 * Vj V 2 (ct (TT l z) v) x)| ≤ 6 * (a ^ 2 * s ^ 18 * (s ^ 9 * a ^ 2)) := bmul (bcst (by norm_num)) (bmul (by rw [abs_of_nonneg (sq_nonneg _)]; exact sq1 x hx) (w2 x hx))
    have m5 := u2 x hx
    have t1 := N.asm hCt (k := 4) (by norm_num) 26
    have t2 : 10 ^ 6 * (a ^ 4 * s ^ (35 + 1)) ≤ s ^ 35 := N.asm hCt (k := 4) (by norm_num) 35
    have t3 : 10 ^ 6 * (a ^ 1 * s ^ (27 + 1)) ≤ s ^ 27 := N.asm hCt (k := 1) (by norm_num) 27
    have t4 : 10 ^ 6 * (a ^ 2 * s ^ (28 + 1)) ≤ s ^ 28 := N.asm hCt (k := 2) (by norm_num) 28
    have t5 : 10 ^ 6 * (a ^ 0 * s ^ (28 + 1)) ≤ s ^ 28 := N.asm hCt (k := 0) (by norm_num) 28
    have o1 : s ^ 26 ≤ s ^ 25 := N.sm (by norm_num)
    have o2 : s ^ 35 ≤ s ^ 25 := N.sm (by norm_num)
    have o3 : s ^ 27 ≤ s ^ 25 := N.sm (by norm_num)
    have o4 : s ^ 28 ≤ s ^ 25 := N.sm (by norm_num)
    have r1 : 6 * (a ^ 2 * s ^ 18) * (s ^ 9 * a ^ 2) = 6 * (a ^ 4 * s ^ (26 + 1)) := by ring
    have r2 : 3 * (a ^ 2 * s ^ 18) ^ 2 = 3 * (a ^ 4 * s ^ (35 + 1)) := by ring
    have r3 : 4 * (s ^ 9 * a * (2 * s ^ 19)) = 8 * (a ^ 1 * s ^ (27 + 1)) := by ring
    have r4 : 6 * (a ^ 2 * s ^ 18 * (s ^ 9 * a ^ 2)) = 6 * (a ^ 4 * s ^ (26 + 1)) := by ring
    have r5 : s ^ 9 * (a * s ^ 10) ^ 2 = a ^ 2 * s ^ (28 + 1) := by ring
    have r6 : s ^ 29 = a ^ 0 * s ^ (28 + 1) := by ring
    rw [r1] at m1; rw [r2] at m2; rw [r3] at m3; rw [r4] at m4; rw [r5] at m5; rw [r6] at f4 fy fyy
    have hpos : 0 < s ^ 25 := by positivity
    have b1 := (abs_le.1 m1).1
    have b2 := (abs_le.1 m2).2
    have b3 := (abs_le.1 m3).1
    have b4 := (abs_le.1 m4).2
    have b5 := (abs_le.1 m5).2
    have b6 := (abs_le.1 f4).2
    have b7 := (abs_le.1 fy).2
    have b8 := (abs_le.1 fyy).2
    unfold Q24
    linarith

end Pt2

/-! ## K. the inner integrals, and the assembly -/

theorem bI_mono {ι A : Type} [Fintype ι] [Fintype A] {e : ι → A} (he : Function.Injective e) {x0 : A → ℝ} {Pw : ℝ} {U F G : (A → ℝ) → ℝ} (hP : 0 < Pw) (hx : ∀ u, |x0 u| ≤ Pw)
    (hU : ContinuousOn U (Om A Pw)) (hF : ContinuousOn F (Om A Pw)) (hG : ContinuousOn G (Om A Pw)) (h : ∀ x, (∀ u, |x u| ≤ Pw) → F x ≤ G x) : bI e x0 Pw U F ≤ bI e x0 Pw U G :=
  setIntegral_mono_on (bI_int he x0 hP hx hU hF) (bI_int he x0 hP hx hU hG) (Bx_meas Pw) fun _ hy => mul_le_mul_of_nonneg_right (h _ (jx_le he x0 hx hy)) (Real.exp_pos _).le

theorem cz_le {M : ℕ} [NeZero M] (z : Si M) {x : A0Var M → ℝ} {X : ℝ} (hx : ∀ u, |x u| ≤ X) : |NGloc.cz z ⬝ᵥ x| ≤ 4 * X := by
  rw [cz_dot]
  unfold FlP.sum4
  exact (bsub (bsub (badd (hx _) (hx _)) (hx _)) (hx _)).trans (by linarith)

theorem lin_cont {A : Type} [Fintype A] (c : A → ℝ) : Continuous fun x : A → ℝ => c ⬝ᵥ x := by
  unfold dotProduct; exact continuous_finset_sum _ fun u _ => continuous_const.mul (continuous_apply u)

/-- the function of the core, with its constant. -/
def Phc {M : ℕ} [NeZero M] (z : Si M) (q C : ℝ) (x : A0Var M → ℝ) : ℝ := (NGloc.cz z ⬝ᵥ x) ^ 4 - 6 * q * (NGloc.cz z ⬝ᵥ x) ^ 2 + C

theorem Phc_cont {M : ℕ} [NeZero M] (z : Si M) (q C : ℝ) : Continuous (Phc z q C) :=
  (((lin_cont _).pow 4).sub (continuous_const.mul ((lin_cont _).pow 2))).add continuous_const

section Pt3

variable {M : ℕ} [NeZero M] {Ct l : ℝ} {H : Matrix (A0Var M) (A0Var M) ℝ} {V : (A0Var M → ℝ) → ℝ} {z : Si M} {v y : A0Var M → ℝ} {D3c D4c : ℝ}

/-- the constant of the core. -/
def Ctt (l q : ℝ) (H : Matrix (A0Var M) (A0Var M) ℝ) (y : A0Var M → ℝ) (D3c D4c : ℝ) : ℝ := 3 * q ^ 2 + Q24 H y D3c D4c + 9 / 10 * sl l ^ 25

/-- the change of the function of the core when `v` is cut. -/
theorem Hy.chg (h : Hy Ct l H V z v y D3c D4c) {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 3) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ l ^ 4) :
    lf H (ct (TT l z) v) x ^ 4 - 6 * q * lf H (ct (TT l z) v) x ^ 2 ≤ (NGloc.cz z ⬝ᵥ x) ^ 4 - 6 * q * (NGloc.cz z ⬝ᵥ x) ^ 2 + sl l ^ 25 / 10 := by
  have N := h.N
  have hs := sl_pos l
  have hCt := h.hCt
  have ha := (aC_facts hCt).1
  have S := h.sz
  have hl := N.n1
  have hl4 : 1 ≤ l ^ 4 := one_le_pow₀ (by linarith)
  have e1 : NGloc.cz z ⬝ᵥ x = lf H v x := by unfold lf; rw [h.hv]
  have k1 : |lf H v x| ≤ aC Ct * aC Ct * l ^ 4 := h.lfb v S.v1 hx (by positivity)
  have k2 : |lf H (ct (TT l z) v) x| ≤ aC Ct * aC Ct * l ^ 4 := h.lfb _ ((nrm_ct (TT l z) v).trans S.v1) hx (by positivity)
  have k3 : |lf H (v - ct (TT l z) v) x| ≤ aC Ct * sl l ^ 200 * l ^ 4 := h.lfb _ S.dv hx (by positivity)
  rw [lf_sub_l] at k3
  rw [e1]
  have q3 : 10 ^ 6 * (aC Ct ^ 7 * sl l ^ 27) ≤ sl l ^ 26 := N.asm hCt (k := 7) (by norm_num) 26
  have q4 : 10 ^ 6 * (l ^ 16 * sl l ^ 26) ≤ sl l ^ 25 := N.lsm (k := 16) (by norm_num) 25
  have q6 : sl l ^ 173 ≤ 1 := pow_le_one₀ hs.le N.s1
  set f := lf H v x
  set f' := lf H (ct (TT l z) v) x
  set a := aC Ct
  set s := sl l with hsd
  have hX : 1 ≤ a * a * l ^ 4 := by nlinarith [mul_le_mul ha ha zero_le_one (by linarith : (0 : ℝ) ≤ a)]
  set X := a * a * l ^ 4 with hXd
  have hq' : |6 * q| ≤ 18 := by rw [abs_of_nonneg (by linarith)]; linarith
  have e2 : f' ^ 4 - 6 * q * f' ^ 2 - (f ^ 4 - 6 * q * f ^ 2) = -((f - f') * ((f + f') * (f ^ 2 + f' ^ 2) - 6 * q * (f + f'))) := by ring
  have k4 : |f' ^ 4 - 6 * q * f' ^ 2 - (f ^ 4 - 6 * q * f ^ 2)| ≤ a * s ^ 200 * l ^ 4 * ((X + X) * (X ^ 2 + X ^ 2) + 18 * (X + X)) := by
    rw [e2]
    exact bneg (bmul k3 (bsub (bmul (badd k1 k2) (badd (bpow k1 2) (bpow k2 2))) (bmul hq' (badd k1 k2))))
  have k5 : a * s ^ 200 * l ^ 4 * ((X + X) * (X ^ 2 + X ^ 2) + 18 * (X + X)) ≤ s ^ 25 / 10 := by
    have q1 : X ≤ X ^ 3 := le_self_pow₀ hX (by norm_num)
    have q2 : (X + X) * (X ^ 2 + X ^ 2) + 18 * (X + X) ≤ 40 * X ^ 3 := by nlinarith
    have q5 : l ^ 16 * s ^ 26 ≤ s ^ 25 := by
      have : 0 ≤ l ^ 16 * s ^ 26 := by positivity
      linarith
    calc _ ≤ a * s ^ 200 * l ^ 4 * (40 * X ^ 3) := by gcongr
      _ = 40 * (a ^ 7 * s ^ 27) * l ^ 16 * s ^ 173 := by rw [hXd]; ring
      _ ≤ 40 * (a ^ 7 * s ^ 27) * l ^ 16 * 1 := by gcongr
      _ ≤ s ^ 26 * (1 / 10) * l ^ 16 := by
        rw [mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have q8 : 0 ≤ a ^ 7 * s ^ 27 := by positivity
        linarith only [q3, q8]
      _ = (l ^ 16 * s ^ 26) / 10 := by ring
      _ ≤ _ := by linarith only [q5]
  have := (abs_le.1 (k4.trans k5)).2
  linarith

/-- **the inner integrals of the core.** -/
theorem box_core (hI : NGloc.BoxIBP) (hT : NGloc.BoxTail) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ} [NeZero M] {Ct l : ℝ} {H : Matrix (A0Var M) (A0Var M) ℝ} {V : (A0Var M → ℝ) → ℝ} {z : Si M} {v y : A0Var M → ℝ} {D3c D4c : ℝ},
    Hy Ct l H V z v y D3c D4c → C ≤ l → ∀ {q : ℝ}, 0 ≤ q → q ≤ 3 → ∀ {ι : Type} [Fintype ι] {e : ι → A0Var M}, Function.Injective e → (∀ u, (∃ i, e i = u) ↔ own u ∈ NGloc.Ball z ⌊l ^ 2 / 4⌋₊) →
      ∀ {x0 : A0Var M → ℝ}, (∀ u, |x0 u| ≤ l ^ 4) → 0 ≤ bI e x0 (l ^ 4) (Ux H V) (fun x => Phc z q (Ctt l q H y D3c D4c) x - sl l ^ 25 / 10) := by
  obtain ⟨C, hC, hcore⟩ := inner_core hI
  refine ⟨C, hC, ?_⟩
  intro M _ Ct l H V z v y D3c D4c h hCl q hq hq3 ι _ e he her x0 hx
  have N := h.N
  have hs := sl_pos l
  have hCt := h.hCt
  have ha := (aC_facts hCt).1
  have S := h.sz
  have hl := N.n1
  have hl0 : 0 < l := by linarith
  have hP : 0 < l ^ 4 := by positivity
  have hU := (Ux_cd (H := H) h.V5).continuousOn
  have hTe : ∀ u ∈ TT l z, ∃ i, e i = u := fun u hu => (her u).2 (by
    unfold NGloc.Ball; rw [mem_filter]; exact ⟨mem_univ _, (TT_mem.1 hu).trans (Nat.div_le_self _ _)⟩)
  have hsup : ∀ (a : A0Var M → ℝ) u, ct (TT l z) a u ≠ 0 → u ∈ TT l z := fun a u hu => by
    by_contra h9; exact hu (if_neg h9)
  have hCF : ∀ a : A0Var M → ℝ, nrm (ct (TT l z) a) ≤ aC Ct → C / l ^ 4 * ∑ u ∈ TT l z, |ct (TT l z) a u| ≤ 10 * aC Ct ^ 3 * l ^ 4 := fun a hn => by
    have h1 : ∑ u ∈ TT l z, |ct (TT l z) a u| ≤ aC Ct := (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => abs_nonneg _).trans hn
    have h2 : C / l ^ 4 ≤ 1 := by
      rw [div_le_one hP]; exact hCl.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h3 : 0 ≤ ∑ u ∈ TT l z, |ct (TT l z) a u| := sum_nonneg fun _ _ => abs_nonneg _
    have h4 : aC Ct ≤ aC Ct ^ 3 := le_self_pow₀ ha (by norm_num)
    have h5 : 1 ≤ l ^ 4 := one_le_pow₀ (by linarith)
    have h6 : aC Ct ^ 3 * 1 ≤ aC Ct ^ 3 * l ^ 4 := mul_le_mul_of_nonneg_left h5 (by positivity)
    calc _ ≤ 1 * aC Ct := mul_le_mul h2 h1 h3 zero_le_one
      _ ≤ _ := by linarith
  have hy' : nrm (ct (TT l z) y) ≤ aC Ct := ((nrm_ct (TT l z) y).trans S.y1).trans (mul_le_of_le_one_right (by linarith) (pow_le_one₀ hs.le N.s1))
  have hκ : 1000 * (10 * aC Ct ^ 3 * l ^ 4) ^ 4 * (l ^ 6 * sl l ^ 400) ≤ sl l ^ 25 / 4 := by
    have q1 := N.asm hCt (k := 6) (by norm_num) 60
    have q3 := N.lsm (k := 22) (by norm_num) 60
    have q4 : sl l ^ 253 ≤ 1 := pow_le_one₀ hs.le N.s1
    have q5 := N.sm (show 25 ≤ 180 by norm_num)
    have q6 : 0 < sl l ^ 180 := by positivity
    calc _ = 10 ^ 7 * (aC Ct ^ 6 * sl l ^ (60 + 1)) * (aC Ct ^ 6 * sl l ^ (60 + 1)) * (l ^ 22 * sl l ^ (60 + 1)) * sl l ^ 217 := by ring
      _ ≤ 10 ^ 7 * (sl l ^ 60 / 10 ^ 6) * (sl l ^ 60 / 10 ^ 6) * (sl l ^ 60 / 10 ^ 6) * 1 := by
        have w1 : aC Ct ^ 6 * sl l ^ (60 + 1) ≤ sl l ^ 60 / 10 ^ 6 := by rw [le_div_iff₀ (by norm_num)]; linarith
        have w2 : l ^ 22 * sl l ^ (60 + 1) ≤ sl l ^ 60 / 10 ^ 6 := by rw [le_div_iff₀ (by norm_num)]; linarith
        have w3 : sl l ^ 217 ≤ 1 := pow_le_one₀ hs.le N.s1
        gcongr
      _ = sl l ^ 180 / 10 ^ 11 := by ring
      _ ≤ _ := by linarith
  have hin := hcore he hP hx h.symm h.V5 hTe (v := ct (TT l z) v) (y := ct (TT l z) y) (hsup v) (hsup y) h.dat hq hq3 (hCF v ((nrm_ct _ _).trans S.v1)) (hCF y hy') (h.tail hT he her hx) (by positivity) hκ
  refine hin.trans (bI_mono he hP hx hU ?_ ((Phc_cont z q _).sub continuous_const).continuousOn fun x hx' => ?_)
  · have cf : Continuous (lf H (ct (TT l z) v)) := (lf_cd H _ (n := 1)).continuous
    exact ((((((cf.pow 4).sub (continuous_const.mul (cf.pow 2))).add continuous_const).add continuous_const).add continuous_const).continuousOn)
  · have hc := h.chg hq hq3 hx'
    have hpos : 0 < sl l ^ 25 := by positivity
    unfold Phc Ctt
    linarith

/-- the size of the constant, and of the function of the core. -/
theorem Hy.Cb (h : Hy Ct l H V z v y D3c D4c) {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 3) : (4 * l ^ 4) ^ 4 + 18 * (4 * l ^ 4) ^ 2 + |Ctt l q H y D3c D4c| ≤ l ^ 17 := by
  have N := h.N
  have hs := sl_pos l
  have hs1 := N.s1
  have hCt := h.hCt
  have ha := (aC_facts hCt).1
  have S := h.sz
  have hl := N.n1
  have h0 : ∀ u : A0Var M, |(0 : A0Var M → ℝ) u| ≤ l ^ 4 := fun u => by simp; positivity
  have p1 : ∀ n, sl l ^ n ≤ 1 := fun n => pow_le_one₀ hs.le hs1
  have hy1 : nrm y ≤ aC Ct := S.y1.trans (mul_le_of_le_one_right (by linarith) (p1 10))
  have b1 : |lf H y y| ≤ 1 := by
    refine (h.lfb y S.y1 (fun u => (S.ys u).trans (mul_le_of_le_one_right (by linarith) (p1 10))) (by linarith)).trans ?_
    have q1 := N.asm hCt (k := 3) (by norm_num) 9
    have : 0 ≤ aC Ct ^ 3 * sl l ^ (9 + 1) := by positivity
    calc _ = aC Ct ^ 3 * sl l ^ (9 + 1) := by ring
      _ ≤ 1 := by linarith [p1 9]
  have n1 := nrm_nn v
  have n2 := nrm_nn y
  have b2 : |D3c| ≤ 2 := by
    have k1 := h.Vy 0 h0
    have k2 := h.Vk 0 h0 3 (by norm_num) (by norm_num) ![v, v, y]
    rw [Fin.prod_univ_three] at k2
    have k3 : |iteratedFDeriv ℝ 3 V 0 ![v, v, y]| ≤ 1 := by
      refine k2.trans ?_
      show sl l ^ 9 * (nrm v * nrm v * nrm y) ≤ 1
      have q1 := N.asm hCt (k := 3) (by norm_num) 8
      have : 0 ≤ aC Ct ^ 3 * sl l ^ (8 + 1) := by positivity
      calc _ ≤ sl l ^ 9 * (aC Ct * aC Ct * aC Ct) := by have := S.v1; gcongr
        _ = aC Ct ^ 3 * sl l ^ (8 + 1) := by ring
        _ ≤ 1 := by linarith [p1 8]
    have k4 := bsub k3 k1
    rw [sub_sub_cancel] at k4
    linarith [p1 29]
  have b3 : |D4c| ≤ 2 := by
    have k1 := h.V4 0 h0
    have k2 := h.Vk 0 h0 4 (by norm_num) (by norm_num) ![v, v, v, v]
    rw [Fin.prod_univ_four] at k2
    have k3 : |iteratedFDeriv ℝ 4 V 0 ![v, v, v, v]| ≤ 1 := by
      refine k2.trans ?_
      show sl l ^ 9 * (nrm v * nrm v * nrm v * nrm v) ≤ 1
      have q1 := N.asm hCt (k := 4) (by norm_num) 8
      have : 0 ≤ aC Ct ^ 4 * sl l ^ (8 + 1) := by positivity
      calc _ ≤ sl l ^ 9 * (aC Ct * aC Ct * aC Ct * aC Ct) := by have := S.v1; gcongr
        _ = aC Ct ^ 4 * sl l ^ (8 + 1) := by ring
        _ ≤ 1 := by linarith [p1 8]
    have k4 := bsub k3 k1
    rw [sub_sub_cancel] at k4
    linarith [p1 29]
  have hq' : |q| ≤ 3 := by rw [abs_of_nonneg hq]; exact hq3
  have b4 : |Ctt l q H y D3c D4c| ≤ 3 * 3 ^ 2 + (12 * 1 + 12 * 2 + 2) + 9 / 10 * 1 := by
    unfold Ctt Q24
    exact badd (badd (bmul (bcst (by norm_num)) (bpow hq' 2)) (badd (badd (bmul (bcst (by norm_num)) b1) (bmul (bcst (by norm_num)) b2)) b3)) (bmul (bcst (by norm_num)) (by rw [abs_of_pos (by positivity)]; exact p1 25))
  have k1 : l ^ 8 ≤ l ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have k2 : 1 ≤ l ^ 16 := one_le_pow₀ (by linarith)
  have k3 : 1000 * l ^ 16 ≤ l ^ 17 := by
    calc _ ≤ l * l ^ 16 := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  calc _ ≤ 256 * l ^ 16 + 288 * l ^ 8 + (3 * 3 ^ 2 + (12 * 1 + 12 * 2 + 2) + 9 / 10 * 1) := by
        refine add_le_add (le_of_eq (by ring)) b4
    _ ≤ _ := by linarith

theorem Phc_bd (hl : 0 ≤ l) {q C B : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 3) (hB : (4 * l ^ 4) ^ 4 + 18 * (4 * l ^ 4) ^ 2 + |C| ≤ B) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ l ^ 4) : |Phc z q C x| ≤ B := by
  have hq' : |6 * q| ≤ 18 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h1 := cz_le z hx
  unfold Phc
  exact (badd (bsub (bpow h1 4) (bmul hq' (bpow h1 2))) (le_refl |C|)).trans hB

end Pt3

end NGcr

end

end PaperLean

open RecB.GenPK80.GTiIface (dVar)

namespace PaperLean

noncomputable section

namespace NGcr

/-! ## L. the assembly -/

/-- a lemma of the form `TPre` for `Ct` large (after `δ₀`) and `l` large (after `Ct`). -/
theorem raise2 [LamR] {C C' : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h : TPre C)
    (L : ℝ → ℝ) (hC : ∀ (A : RBase) (K cR Ct a b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g), 1 ≤ Ct → 1 / Ct ≤ lamLo * P.p.xh 0 ^ 2 / 150 → 0 < P.p.eh 0 → L Ct ≤ P.LL 0 →
      C A K cR Ct a b P → C' A K cR Ct a b P) : TPre C' := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₁, a1, H₁⟩ := h δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨γ₁, a1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₁, a2, H₁⟩ := H₁ A hA e1 e2 e3 e4 hγ
  refine ⟨K₁, a2, fun K hK => ?_⟩
  obtain ⟨c₁, a3, H₁⟩ := H₁ K hK
  refine ⟨c₁, a3, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, a4, H₁⟩ := H₁ cR hc hc'
  refine ⟨η₁, a4, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₁, a5, H₁⟩ := H₁ δ₀ hd hd'
  refine ⟨max C₁ (150 / (lamLo * δ₀ ^ 2)), a5.trans (le_max_left _ _), fun Ct hCt a b ha hb => ?_⟩
  have hCt1 : C₁ ≤ Ct := (le_max_left _ _).trans hCt
  have hCt2 : 150 / (lamLo * δ₀ ^ 2) ≤ Ct := (le_max_right _ _).trans hCt
  obtain ⟨l₁, H₁⟩ := H₁ Ct hCt1 a b ha hb
  refine ⟨max l₁ (L Ct), fun M κ _ g P hP hx hl => hC A K cR Ct a b P (a5.trans hCt1) ?_ ?_ ((le_max_right _ _).trans hl) (H₁ M κ g P hP hx ((le_max_left _ _).trans hl))⟩
  · have h9 : 0 < Ct := by linarith [a5.trans hCt1]
    rw [hx, div_le_iff₀ h9]
    rw [div_le_iff₀ (by positivity)] at hCt2
    linarith
  · have he := hP.e_pos
    unfold Par.eh; positivity

section Fin

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

theorem eh_sl (he : 0 < P.p.eh 0) : P.p.eh 0 = sl (P.LL 0) ^ 10 := by
  rw [sl_pow]
  unfold RPar.LL
  rw [show -(((10 : ℕ) : ℝ) / 10 * -Real.log (P.p.eh 0)) = Real.log (P.p.eh 0) by push_cast; ring, Real.exp_log he]

theorem eh_rpow (he : 0 < P.p.eh 0) (n : ℕ) : P.p.eh 0 ^ ((n : ℝ) / 10) = sl (P.LL 0) ^ n := by
  rw [Real.rpow_def_of_pos he, sl_pow]
  unfold RPar.LL
  congr 1; ring

/-- the vector `v_z` : the equation, the decay. -/
theorem vz_eq [LamR] (hs : P.HsF.IsSymm) {μ : ℝ} (hμ : 0 < μ) (hf : ∀ y : A0Var M → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.HsF *ᵥ y)) (z : Si M) : P.HsF *ᵥ NGloc.vz P z = NGloc.cz z := by
  have hpd := posDef_of_floor hμ hs hf
  have hdet : IsUnit P.HsF.det := (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  unfold NGloc.vz
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem vz_dec [LamR] {Ct : ℝ} (hCt : 1 ≤ Ct) (hd : ∀ u v, |P.HsF⁻¹ u v| ≤ Ct * Real.exp (-(1 / Ct) * (dVar u v : ℝ))) (z : Si M) (u : A0Var M) :
    |NGloc.vz P z u| ≤ 12 * Ct * Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct) := by
  have hCt0 : 0 < Ct := by linarith
  have e1 : NGloc.vz P z u = NGloc.cz z ⬝ᵥ fun w => P.HsF⁻¹ u w := dotProduct_comm _ _
  set E := Real.exp (-((dT (own u) z : ℕ) : ℝ) / Ct) with hE
  have h1 : ∀ w : A0Var M, dT z (own w) ≤ 1 → |P.HsF⁻¹ u w| ≤ 3 * Ct * E := fun w hw => by
    refine (hd u w).trans ?_
    have h2 : (dT (own u) (own w) : ℝ) ≤ (dVar u w : ℝ) := by exact_mod_cast RecB.GenPK80.GTiIface.dT_le_cubeDist1 (own u) (own w)
    have h3 : (dT (own u) z : ℝ) ≤ dT (own u) (own w) + 1 := by
      have h4 := MiP.dT_tri (own u) (own w) z
      rw [MiP.dT_comm (own w) z] at h4
      exact_mod_cast h4.trans (Nat.add_le_add_left hw _)
    have h5 : Real.exp (-(1 / Ct) * (dVar u w : ℝ)) ≤ 3 * E := by
      have h6 : -(1 / Ct) * (dVar u w : ℝ) ≤ 1 + -((dT (own u) z : ℕ) : ℝ) / Ct := by
        have h7 : ((dT (own u) z : ℝ) - 1) / Ct ≤ (dVar u w : ℝ) / Ct := div_le_div_of_nonneg_right (by linarith) hCt0.le
        have h8 : 1 / Ct ≤ 1 := by rw [div_le_one hCt0]; exact hCt
        have h9 : ((dT (own u) z : ℝ) - 1) / Ct = (dT (own u) z : ℝ) / Ct - 1 / Ct := sub_div _ _ _
        have h10 : -(1 / Ct) * (dVar u w : ℝ) = -((dVar u w : ℝ) / Ct) := by ring
        have h11 : -((dT (own u) z : ℕ) : ℝ) / Ct = -((dT (own u) z : ℝ) / Ct) := by ring
        rw [h10, h11]; linarith
      refine (Real.exp_le_exp.2 h6).trans ?_
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
    calc _ ≤ Ct * (3 * E) := mul_le_mul_of_nonneg_left h5 hCt0.le
      _ = _ := by ring
  have e0 : dT z z ≤ 1 := by rw [MiP.dT_self]; norm_num
  rw [e1, cz_dot]
  unfold FlP.sum4
  exact (bsub (bsub (badd (h1 (Sum.inr (z, _)) e0) (h1 (Sum.inr (z + ev M _, _)) (MiP.dT_ev1 z _))) (h1 (Sum.inr (z + ev M _, _)) (MiP.dT_ev1 z _))) (h1 (Sum.inr (z, _)) e0)).trans (le_of_eq (by ring))

/-- 24 times `Q4`. -/
theorem Q4_eq [LamR] (z : Si M) (y : A0Var M → ℝ) : 24 * NGloc.Q4 P z y =
    Q24 P.HsF y (iteratedFDeriv ℝ 3 (NGloc.Eu P) 0 ![NGloc.vz P z, NGloc.vz P z, y]) (iteratedFDeriv ℝ 4 (NGloc.Eu P) 0 ![NGloc.vz P z, NGloc.vz P z, NGloc.vz P z, NGloc.vz P z]) := by
  unfold NGloc.Q4 Q24 lf
  rw [dotProduct_comm (P.HsF *ᵥ y) y]
  ring

end Fin

/-- **`CoreOf`: the core inequality.** -/
theorem coreOf_aux [LamR] : NGloc.CoreOf := by
  intro hL3 hL5 hHe hFo hCo hT hI
  obtain ⟨C, hC, hbox⟩ := box_core hI hT
  obtain ⟨Ln, hLn⟩ := num_ex
  refine raise2 (((hL3.and hL5).and (hHe.and hFo)).and hCo) (fun Ct => max (Ln Ct) C) ?_
  intro A K cR Ct a b M κ _ g P hCt hδ he hl hyp n hn hB hM hMl L E hLE q hq z hbad y hy
  obtain ⟨⟨⟨h3, h5⟩, hent, hsym, hfl, -, hdec⟩, hcv⟩ := hyp
  have hobs : ObsX (g := g) n (fun _ _ => (1 : ℂ)) := ⟨fun _ => measurable_const, fun _ => ⟨1, fun _ => by simp⟩, fun _ _ _ _ => rfl⟩
  have hE : E.Conv := hcv n hn (40 * g.r) hB (fun _ _ => 1) hobs (NGloc.k6 A.γ Ct) L E hLE
  have hEP : E.P = P.Pw := hLE.Pw_eq
  obtain ⟨hq0, hq3⟩ := hq
  set l := P.LL 0 with hld
  have N : Num Ct l := hLn Ct hCt l ((le_max_left _ _).trans hl)
  have hCl : C ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := by linarith [N.n1]
  have hs := sl_pos l
  have hCt0 : 0 < Ct := by linarith
  have hPw : P.Pw = l ^ 4 := rfl
  have hPw0 : 0 < P.Pw := by rw [hPw]; positivity
  have hee : P.p.eh 0 = sl l ^ 10 := eh_sl P he
  have hr9 : P.p.eh 0 ^ (9 / 10 : ℝ) = sl l ^ 9 := by have := eh_rpow P he 9; exact_mod_cast this
  have hr19 : P.p.eh 0 ^ (19 / 10 : ℝ) = sl l ^ 19 := by have := eh_rpow P he 19; exact_mod_cast this
  have hr29 : P.p.eh 0 ^ (29 / 10 : ℝ) = sl l ^ 29 := by have := eh_rpow P he 29; exact_mod_cast this
  obtain ⟨h5a, h5b⟩ := h5 hMl
  have hfl' : ∀ x : A0Var M → ℝ, 1 / Ct * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P.HsF *ᵥ x) := fun x =>
    (mul_le_mul_of_nonneg_right hδ (sum_nonneg fun u _ => mul_self_nonneg (x u))).trans (hfl x)
  -- the data at the plaquette
  have H : Hy Ct l P.HsF (NGloc.VsM P) z (NGloc.vz P z) y (iteratedFDeriv ℝ 3 (NGloc.Eu P) 0 ![NGloc.vz P z, NGloc.vz P z, y]) (iteratedFDeriv ℝ 4 (NGloc.Eu P) 0 ![NGloc.vz P z, NGloc.vz P z, NGloc.vz P z, NGloc.vz P z]) := by
    refine ⟨hCt, N, hsym, hfl', hent, vz_eq P hsym (one_div_pos.2 hCt0) hfl' z, vz_dec P hCt hdec z, fun u => ?_, h5a, fun x hx k hk hk4 a => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← hee]; exact hy u
    · rw [← hr9]; exact (h5b x hx).1 k hk hk4 a
    · rw [← hr19]; exact ((h5b x hx).2 z).1
    · rw [← hr29]; exact ((h5b x hx).2 z).2.1
    · rw [← hr29]; exact ((h5b x hx).2 z).2.2 y hy
  set D3c := iteratedFDeriv ℝ 3 (NGloc.Eu P) 0 ![NGloc.vz P z, NGloc.vz P z, y] with hD3
  set D4c := iteratedFDeriv ℝ 4 (NGloc.Eu P) 0 ![NGloc.vz P z, NGloc.vz P z, NGloc.vz P z, NGloc.vz P z] with hD4
  have hCb := H.Cb hq0 hq3
  -- the radii
  have hrI : NGloc.rI P = ⌊l ^ 2 / 4⌋₊ := rfl
  have hr : NGloc.rI P ≤ NGloc.rA P := Nat.floor_mono (by have := sq_nonneg l; show l ^ 2 / 4 ≤ l ^ 2; linarith)
  have hr1 : 1 ≤ NGloc.rI P := by
    refine Nat.le_floor ?_
    show ((1 : ℕ) : ℝ) ≤ l ^ 2 / 4
    have := N.n1; push_cast; nlinarith
  have hU := (Ux_cd (H := P.HsF) h5a).continuousOn
  -- the numbers
  have t0 : Real.exp (-(20 * P.LL 0)) = sl l ^ 200 := by rw [sl_pow]; congr 1; push_cast; ring
  have t1 : NGloc.lamS P * ((2 * NGloc.rI P + 3) ^ 3 * (2 * ((4 * P.Pw) ^ 4 + 18 * (4 * P.Pw) ^ 2))) ≤ sl l ^ 200 := by
    refine le_trans ?_ N.n8
    have h9 : (2 * (NGloc.rI P : ℝ) + 3) ≤ l ^ 2 / 2 + 3 := by have := (rI_bd N).1; rw [hrI]; linarith
    rw [hPw]
    unfold NGloc.lamS
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h9 3) (by positivity)
  have t2 : (Real.exp (sl l ^ 200 + sl l ^ 200) - 1) * l ^ 17 ≤ sl l ^ 25 / 10 := by
    have q1 : sl l ^ 200 ≤ 1 / 2 := by
      have q2 : 10 ^ 6 * (l ^ 1 * sl l ^ 200) ≤ sl l ^ 199 := N.lsm (k := 1) (by norm_num) 199
      have q3 : sl l ^ 199 ≤ 1 := pow_le_one₀ hs.le N.s1
      have q4 : 0 < sl l ^ 200 := by positivity
      have q5 : 1 * sl l ^ 200 ≤ l ^ 1 * sl l ^ 200 := mul_le_mul_of_nonneg_right (by rw [pow_one]; linarith [N.n1]) q4.le
      linarith
    have q4 : 0 < sl l ^ 200 := by positivity
    have q5 := Real.abs_exp_sub_one_le (x := sl l ^ 200 + sl l ^ 200) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (show 0 < sl l ^ 200 + sl l ^ 200 by linarith)] at q5
    have q6 : 10 ^ 6 * (l ^ 17 * sl l ^ 200) ≤ sl l ^ 199 := N.lsm (k := 17) (by norm_num) 199
    have q7 := N.sm (show 25 ≤ 199 by norm_num)
    have q8 : 0 ≤ l ^ 17 * sl l ^ 200 := by positivity
    calc _ ≤ 2 * (sl l ^ 200 + sl l ^ 200) * l ^ 17 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans q5) (by positivity)
      _ = 4 * (l ^ 17 * sl l ^ 200) := by ring
      _ ≤ _ := by linarith
  have t3 : P.p.eh 0 * (4 * P.Pw) ≤ 1 := by
    rw [hee, hPw]
    have q6 : 10 ^ 6 * (l ^ 4 * sl l ^ 10) ≤ sl l ^ 9 := N.lsm (k := 4) (by norm_num) 9
    have q3 : sl l ^ 9 ≤ 1 := pow_le_one₀ hs.le N.s1
    have q8 : 0 ≤ l ^ 4 * sl l ^ 10 := by positivity
    calc _ = 4 * (l ^ 4 * sl l ^ 10) := by ring
      _ ≤ 1 := by linarith
  -- the families without components near `z`
  have hfam : ∀ σ ∈ (P.cmp n (40 * g.r) hB).fam ∅, Disjoint ((P.cmp n (40 * g.r) hB).WW σ) (NGloc.Ball z (NGloc.rA P)) → 0 ≤ ∫ p, NGloc.wS P E q σ p * (NGloc.hS P q z σ p + Ctt l q P.HsF y D3c D4c) := by
    intro σ hσ hd
    have h1 := fam_avg E hEP hPw0 hq0 hq3 hr hd (U := Ux P.HsF (NGloc.VsM P)) (Φ := Phc z q (Ctt l q P.HsF y D3c D4c)) (δ₁ := sl l ^ 200) (δ₂ := sl l ^ 200) (B := l ^ 17)
      (fun x x' w hx hx' hxx hph => by rw [← t0]; exact h3 n hn hB hMl L E hLE z σ (fam_mem hσ) hd x x' w hx hx' hxx hph) t1 hU (Phc_cont z q _).continuousOn
      (fun x hx => Phc_bd hl0.le hq0 hq3 hCb hx) (fun {ι} _ {e} hinj her x0 hx0 => by
        refine (hbox H hCl hq0 hq3 hinj her hx0).trans (bI_mono hinj hPw0 hx0 hU ((Phc_cont z q _).sub continuous_const).continuousOn ((Phc_cont z q _).sub continuous_const).continuousOn fun x _ => ?_)
        linarith)
    refine h1.trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)))
    show NGloc.wS P E q σ p * Phc z q _ _ = NGloc.wS P E q σ p * (NGloc.hS P q z σ p + _)
    by_cases h0 : NGloc.wS P E q σ p = 0
    · rw [h0, zero_mul, zero_mul]
    congr 1
    have hwin : ∀ u, own u ∈ NGloc.Ball z (NGloc.rI P) → |PRF1P.ext (univ \ (P.cmp n (40 * g.r) hB).HH σ) p.1 u| ≤ P.Pw := fun u hu => by
      by_contra h9
      refine h0 (mul_eq_zero_of_left ?_ _)
      show ‖E.dens σ _ _‖ = 0
      rw [norm_dens]
      refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (prod_eq_zero (i := u) (mem_sdiff.2 ⟨mem_univ _, fun h => (near_ret hd hr hu).1 ((mem_lab _ _).1 h)⟩) ?_)) _
      unfold Expo.chi
      rw [hEP, if_neg h9]
    have h2 := fh_eq he hPw0.le t3 hd hr hr1 ((P.cmp n (40 * g.r) hB).extw σ p.2) hwin
    show Phc z q _ _ = NGloc.hq P q z (cfgF P n σ _ _).2 + _
    unfold NGloc.hq Phc
    rw [h2]
  have hfin := sum_all E hE (by rw [hEP]; exact hPw0) hPw0.le hq0 hq3 (z := z) (C := Ctt l q P.HsF y D3c D4c) (B := l ^ 17) hCb hfam
  have t4 : l ^ 17 * NGloc.nuS P E q (NGloc.badS P z) ≤ sl l ^ 25 / 20 := (mul_le_mul_of_nonneg_left hbad (by positivity)).trans N.n7
  have t5 : P.p.eh 0 ^ 2 * Real.sqrt (P.p.eh 0) = sl l ^ 25 := by
    rw [hee, show sl l ^ 10 = (sl l ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  rw [t5, Q4_eq P z y, ← hD3, ← hD4]
  have t6 : 0 < sl l ^ 25 := by positivity
  unfold Ctt at hfin
  linarith

end NGcr

namespace NGloc

/-- **`CoreOf`.** -/
theorem coreOf [LamR] : CoreOf := NGcr.coreOf_aux

end NGloc

end

end PaperLean

#print axioms PaperLean.NGloc.coreOf

