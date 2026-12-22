import PaperNGlow

/-!
# Two lemmas of calculus on a box in `ℝ^ι`, `ι` finite: `BoxTail` and `BoxIBP`

Both follow from ONE statement, the divergence theorem on the closed box `{x | ∀ v, |x v| ≤ Pw}` for a field that is `C¹` on the open box of half side `2 Pw`
(`boxDiv`): if the component `F v` is `≥ 0` on the face `x v = Pw` and `≤ 0` on the face `x v = -Pw`, then `0 ≤ ∫ Σ_v ∂_v F_v`.
Source: Mathlib, `integral_divergence_of_hasFDerivAt_off_countable_of_equiv`, with the coordinates of `ι` numbered by `Fin (n + 1)`.

* `boxIBP` : `F v = a v * (θ G exp(-U))`. It is `0` on the faces `x v = ± Pw`, because `θ` is, or `a v = 0`; so `boxDiv` for `F` and for `-F` gives `∫ ∂_a (θ G exp(-U)) = 0`.
* `boxTail` : `F v = x v * (w v² q^k exp(-U))`, `q = Σ w² x²`; the signs on the faces are right. The divergence is
  `(Σ w² q^k + 2 k q^(k-1) Σ w⁴ x² - q^k Σ w² x ∂U) exp(-U) ≤ ((S + 2 k + 1) q^k - m q^(k+1)) exp(-U)`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace NGbox

variable {ι : Type} [Fintype ι]

/-- the closed box and the open box of twice the size. -/
def Bx (ι : Type) (Pw : ℝ) : Set (ι → ℝ) := {x | ∀ v, |x v| ≤ Pw}
def Dx (ι : Type) (Pw : ℝ) : Set (ι → ℝ) := {x | ∀ v, |x v| < 2 * Pw}

theorem bx_eq (Pw : ℝ) : Bx ι Pw = Set.Icc (fun _ => -Pw) (fun _ => Pw) := by
  ext x
  simp only [Bx, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩, fun h v => ⟨h.1 v, h.2 v⟩⟩

theorem bx_compact (Pw : ℝ) : IsCompact (Bx ι Pw) := by rw [bx_eq]; exact isCompact_Icc

theorem bx_meas (Pw : ℝ) : MeasurableSet (Bx ι Pw) := by rw [bx_eq]; exact measurableSet_Icc

theorem dx_open (Pw : ℝ) : IsOpen (Dx ι Pw) := by
  have h : Dx ι Pw = ⋂ v, {x : ι → ℝ | |x v| < 2 * Pw} := by ext x; simp [Dx]
  rw [h]
  exact isOpen_iInter_of_finite fun v => isOpen_lt (continuous_abs.comp (continuous_apply v)) continuous_const

theorem bx_sub {Pw : ℝ} (h : 0 < Pw) : Bx ι Pw ⊆ Dx ι Pw := fun x hx v => (hx v).trans_lt (by linarith)

/-- the value of a component of the divergence of a `C¹` field is continuous. -/
theorem cont_dir {Pw : ℝ} {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f (Dx ι Pw)) (a : ι → ℝ) : ContinuousOn (fun x => fderiv ℝ f x a) (Dx ι Pw) :=
  (hf.continuousOn_fderiv_of_isOpen (dx_open Pw) le_rfl).clm_apply continuousOn_const

theorem diffAt {Pw : ℝ} {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f (Dx ι Pw)) {x : ι → ℝ} (hx : x ∈ Dx ι Pw) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn one_ne_zero).differentiableAt ((dx_open Pw).mem_nhds hx)

theorem exp_der {U : (ι → ℝ) → ℝ} {x : ι → ℝ} (hU : DifferentiableAt ℝ U x) :
    HasFDerivAt (fun y => Real.exp (-U y)) (Real.exp (-U x) • -fderiv ℝ U x) x := hU.hasFDerivAt.neg.exp

/-- **the divergence theorem with signs on the faces.** -/
theorem boxDiv {Pw : ℝ} (hP : 0 < Pw) (F : ι → (ι → ℝ) → ℝ) (hF : ∀ v, ContDiffOn ℝ 1 (F v) (Dx ι Pw))
    (hp : ∀ v, ∀ x ∈ Bx ι Pw, x v = Pw → 0 ≤ F v x) (hm : ∀ v, ∀ x ∈ Bx ι Pw, x v = -Pw → F v x ≤ 0) :
    0 ≤ ∫ x in Bx ι Pw, ∑ v, fderiv ℝ (F v) x (Pi.single v 1) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  cases n with
  | zero =>
    haveI : IsEmpty ι := e.isEmpty
    simp
  | succ n =>
    set eL : (ι → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) e with heL
    have ev : ∀ (x : ι → ℝ) (i : Fin (n + 1)), eL x i = x (e.symm i) := by
      intro x i
      obtain ⟨v, rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e x v
    have evs : ∀ (y : Fin (n + 1) → ℝ) (v : ι), eL.symm y v = y (e v) := by
      intro y v
      have h := ev (eL.symm y) (e v)
      rw [eL.apply_symm_apply, e.symm_apply_apply] at h
      exact h.symm
    have hsing : ∀ i : Fin (n + 1), eL.symm (Pi.single i 1) = Pi.single (e.symm i) 1 := by
      intro i
      ext v
      rw [evs, Pi.single_apply, Pi.single_apply]
      exact if_congr (by rw [Equiv.eq_symm_apply]) rfl rfl
    have hcI : Set.Icc (fun _ : ι => -Pw) (fun _ => Pw) = Bx ι Pw := (bx_eq Pw).symm
    have key := integral_divergence_of_hasFDerivAt_off_countable_of_equiv eL
      (fun x y => by
        simp only [Pi.le_def, ev]
        exact ⟨fun h v => by simpa using h (e v), fun h i => h _⟩)
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e) (fun i => F (e.symm i)) (fun i x => fderiv ℝ (F (e.symm i)) x) ∅ Set.countable_empty
      (fun _ => -Pw) (fun _ => Pw) (fun _ => by linarith)
      (fun i => by rw [hcI]; exact (hF _).continuousOn.mono (bx_sub hP))
      (fun x hx i => (diffAt (hF _) (bx_sub hP (by rw [← hcI]; exact interior_subset hx.1))).hasFDerivAt)
      (fun x => ∑ v, fderiv ℝ (F v) x (Pi.single v 1))
      (fun x => by
        simp only [hsing]
        exact (Equiv.sum_comp e.symm fun v => fderiv ℝ (F v) x (Pi.single v 1)).symm)
      (by
        rw [hcI]
        exact (continuousOn_finset_sum _ fun v _ => (cont_dir (hF v) _).mono (bx_sub hP)).integrableOn_compact (bx_compact Pw))
    rw [hcI] at key
    rw [key]
    have face : ∀ (i : Fin (n + 1)) (c : ℝ), |c| ≤ Pw → ∀ y ∈ Set.Icc ((eL fun _ => -Pw) ∘ i.succAbove) ((eL fun _ => Pw) ∘ i.succAbove),
        eL.symm (i.insertNth c y) ∈ Bx ι Pw ∧ eL.symm (i.insertNth c y) (e.symm i) = c := by
      intro i c hc y hy
      refine ⟨fun v => ?_, by rw [evs, e.apply_symm_apply, Fin.insertNth_apply_same]⟩
      rw [evs]
      rcases Fin.eq_self_or_eq_succAbove i (e v) with h | ⟨j, h⟩
      · rw [h, Fin.insertNth_apply_same]; exact hc
      · rw [h, Fin.insertNth_apply_succAbove, abs_le]
        have h1 := hy.1 j
        have h2 := hy.2 j
        simp only [Function.comp, ev] at h1 h2
        exact ⟨h1, h2⟩
    refine Finset.sum_nonneg fun i _ => sub_nonneg.2 ?_
    refine (setIntegral_nonpos measurableSet_Icc fun y hy => ?_).trans (setIntegral_nonneg measurableSet_Icc fun y hy => ?_)
    · obtain ⟨h1, h2⟩ := face i (eL (fun _ => -Pw) i) (by rw [ev, abs_neg, abs_of_pos hP]) y hy
      exact hm _ _ h1 (by rw [h2, ev])
    · obtain ⟨h1, h2⟩ := face i (eL (fun _ => Pw) i) (by rw [ev, abs_of_pos hP]) y hy
      exact hp _ _ h1 (by rw [h2, ev])

/-! ## integration by parts along a vector -/

theorem dir_sum (L : (ι → ℝ) →L[ℝ] ℝ) (a : ι → ℝ) : ∑ v, a v * L (Pi.single v 1) = L a := by
  conv_rhs => rw [← Finset.univ_sum_single a, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : (Pi.single v (a v) : ι → ℝ) = a v • Pi.single v 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]

theorem ibp0 {Pw : ℝ} (hP : 0 < Pw) {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f (Dx ι Pw)) (a : ι → ℝ)
    (h0 : ∀ v, a v ≠ 0 → ∀ x, |x v| = Pw → f x = 0) : ∫ x in Bx ι Pw, fderiv ℝ f x a = 0 := by
  have one : ∀ b : ι → ℝ, (∀ v, b v ≠ 0 → ∀ x, |x v| = Pw → f x = 0) → 0 ≤ ∫ x in Bx ι Pw, fderiv ℝ f x b := by
    intro b hb
    have z : ∀ v x, |x v| = Pw → b v * f x = 0 := fun v x hx => by
      by_cases h : b v = 0
      · rw [h, zero_mul]
      · rw [hb v h x hx, mul_zero]
    have h := boxDiv hP (fun v x => b v * f x) (fun v => contDiffOn_const.mul hf)
      (fun v x _ h => (z v x (by rw [h, abs_of_pos hP])).ge) (fun v x _ h => (z v x (by rw [h, abs_neg, abs_of_pos hP])).le)
    refine h.trans (setIntegral_congr_fun (bx_meas Pw) fun x hx => ?_).le
    beta_reduce
    rw [← dir_sum (fderiv ℝ f x) b]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [fderiv_const_mul (diffAt hf (bx_sub hP hx))]
    simp
  refine le_antisymm ?_ (one a h0)
  have h := one (-a) fun v hv => h0 v (by simpa using hv)
  simp only [map_neg, integral_neg] at h
  linarith

end NGbox

open NGbox

/-- **integration by parts along a vector on a box, with a cutoff.** -/
theorem NGloc.boxIBP : NGloc.BoxIBP := by
  intro ι _ Pw U G θ a hP hU hG hθ h0
  change ContDiffOn ℝ 1 U (Dx ι Pw) at hU
  change ContDiffOn ℝ 1 G (Dx ι Pw) at hG
  change ∫ x in Bx ι Pw, _ = ∫ x in Bx ι Pw, _
  have hθ' : ContDiffOn ℝ 1 θ (Dx ι Pw) := hθ.contDiffOn
  have hf : ContDiffOn ℝ 1 (fun x => θ x * G x * Real.exp (-U x)) (Dx ι Pw) := (hθ'.mul hG).mul hU.neg.exp
  have h := ibp0 hP hf a fun v hv x hx => by rw [h0 x v hv (by rw [hx]; linarith)]; simp
  have cE : ContinuousOn (fun x => Real.exp (-U x)) (Bx ι Pw) := (hU.neg.exp.continuousOn).mono (bx_sub hP)
  have cG := hG.continuousOn.mono (bx_sub hP)
  have cθ := hθ'.continuousOn.mono (bx_sub hP)
  have dG := (cont_dir hG a).mono (bx_sub hP)
  have dU := (cont_dir hU a).mono (bx_sub hP)
  have dθ := (cont_dir hθ' a).mono (bx_sub hP)
  have i1 : IntegrableOn (fun x => θ x * fderiv ℝ G x a * Real.exp (-U x)) (Bx ι Pw) := ((cθ.mul dG).mul cE).integrableOn_compact (bx_compact Pw)
  have i2 : IntegrableOn (fun x => (θ x * G x * fderiv ℝ U x a - fderiv ℝ θ x a * G x) * Real.exp (-U x)) (Bx ι Pw) :=
    ((((cθ.mul cG).mul dU).sub (dθ.mul cG)).mul cE).integrableOn_compact (bx_compact Pw)
  rw [← sub_eq_zero, ← integral_sub i1 i2, ← h]
  refine setIntegral_congr_fun (bx_meas Pw) fun x hx => ?_
  have hx' := bx_sub hP hx
  have e : HasFDerivAt (fun x => θ x * G x * Real.exp (-U x)) _ x :=
    ((diffAt hθ' hx').hasFDerivAt.mul (diffAt hG hx').hasFDerivAt).mul (exp_der (diffAt hU hx'))
  beta_reduce
  rw [e.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-! ## the weighted radial integration by parts -/

namespace NGbox

variable {ι : Type} [Fintype ι]

/-- the weighted square, and the density with the power `k`. -/
def qq (w : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ v, w v ^ 2 * x v ^ 2

theorem qq_nonneg (w x : ι → ℝ) : 0 ≤ qq w x := Finset.sum_nonneg fun v _ => by positivity

theorem qq_smooth (w : ι → ℝ) : ContDiff ℝ 1 (qq w) := by
  unfold qq
  exact ContDiff.sum fun v _ => contDiff_const.mul ((contDiff_apply ℝ ℝ v).pow 2)

theorem qq_der (w x : ι → ℝ) (v : ι) : fderiv ℝ (qq w) x (Pi.single v 1) = 2 * (w v ^ 2 * x v) := by
  have h : HasFDerivAt (qq w) (∑ u, (w u ^ 2) • ((2 * x u) • (ContinuousLinearMap.proj u : (ι → ℝ) →L[ℝ] ℝ))) x := by
    unfold qq
    refine HasFDerivAt.fun_sum fun u _ => ?_
    have h1 : HasFDerivAt (fun y : ι → ℝ => y u) (ContinuousLinearMap.proj u : (ι → ℝ) →L[ℝ] ℝ) x := (ContinuousLinearMap.proj u : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have h2 := (h1.pow 2).const_mul (w u ^ 2)
    simpa using h2
  rw [h.fderiv, ContinuousLinearMap.sum_apply, Finset.sum_eq_single v]
  · simp
    ring
  · intro u _ hu
    simp [Pi.single_eq_of_ne hu]
  · simp

/-- the component of the field, and the diagonal entry of its derivative. -/
def fl (w : ι → ℝ) (U : (ι → ℝ) → ℝ) (k : ℕ) (v : ι) (x : ι → ℝ) : ℝ := x v * (w v ^ 2 * (qq w x ^ k * Real.exp (-U x)))

theorem fl_smooth {Pw : ℝ} (w : ι → ℝ) {U : (ι → ℝ) → ℝ} (hU : ContDiffOn ℝ 1 U (Dx ι Pw)) (k : ℕ) (v : ι) : ContDiffOn ℝ 1 (fl w U k v) (Dx ι Pw) := by
  unfold fl
  exact (contDiff_apply ℝ ℝ v).contDiffOn.mul (contDiffOn_const.mul (((qq_smooth w).pow k).contDiffOn.mul hU.neg.exp))

theorem fl_der (w : ι → ℝ) {U : (ι → ℝ) → ℝ} {x : ι → ℝ} (hU : DifferentiableAt ℝ U x) (k : ℕ) (v : ι) :
    fderiv ℝ (fl w U k v) x (Pi.single v 1) =
      (w v ^ 2 * qq w x ^ k + 2 * k * qq w x ^ (k - 1) * (w v ^ 4 * x v ^ 2) - qq w x ^ k * (w v ^ 2 * x v * fderiv ℝ U x (Pi.single v 1))) * Real.exp (-U x) := by
  have h1 : HasFDerivAt (fun y : ι → ℝ => y v) (ContinuousLinearMap.proj v : (ι → ℝ) →L[ℝ] ℝ) x := (ContinuousLinearMap.proj v : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have h2 := ((qq_smooth w).differentiable one_ne_zero x).hasFDerivAt.pow k
  have h3 := h1.mul ((h2.mul (exp_der hU)).const_mul (w v ^ 2))
  have h4 : HasFDerivAt (fl w U k v) _ x := h3
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, qq_der,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, nsmul_eq_mul]
  ring

/-- the pointwise bound of the divergence. -/
theorem fl_div {m S : ℝ} {w : ι → ℝ} (hw : ∀ v, 0 < w v ∧ w v ≤ 1) (hS : ∑ v, w v ^ 2 ≤ S) {U : (ι → ℝ) → ℝ} {x : ι → ℝ} (hU : DifferentiableAt ℝ U x)
    (h : m * qq w x - 1 ≤ ∑ v, w v ^ 2 * x v * fderiv ℝ U x (Pi.single v 1)) (k : ℕ) :
    ∑ v, fderiv ℝ (fl w U k v) x (Pi.single v 1) ≤ (S + 2 * k + 1) * (qq w x ^ k * Real.exp (-U x)) - m * (qq w x ^ (k + 1) * Real.exp (-U x)) := by
  have hq := qq_nonneg w x
  have hqk : 0 ≤ qq w x ^ k := pow_nonneg hq k
  have e : ∑ v, fderiv ℝ (fl w U k v) x (Pi.single v 1) =
      ((∑ v, w v ^ 2) * qq w x ^ k + 2 * k * qq w x ^ (k - 1) * (∑ v, w v ^ 4 * x v ^ 2) - qq w x ^ k * ∑ v, w v ^ 2 * x v * fderiv ℝ U x (Pi.single v 1)) * Real.exp (-U x) := by
    rw [Finset.sum_congr rfl fun v _ => fl_der w hU k v, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have h4 : ∑ v, w v ^ 4 * x v ^ 2 ≤ qq w x := by
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_of_le_one (hw v).1.le (hw v).2 (by norm_num)
  have h5 : 2 * k * qq w x ^ (k - 1) * (∑ v, w v ^ 4 * x v ^ 2) ≤ 2 * k * qq w x ^ k := by
    cases k with
    | zero => simp
    | succ j =>
      have := mul_le_mul_of_nonneg_left h4 (pow_nonneg hq j)
      have hj : (0 : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by positivity
      calc _ = 2 * ((j + 1 : ℕ) : ℝ) * (qq w x ^ j * (∑ v, w v ^ 4 * x v ^ 2)) := by rw [Nat.add_sub_cancel, mul_assoc]
        _ ≤ 2 * ((j + 1 : ℕ) : ℝ) * (qq w x ^ j * qq w x) := mul_le_mul_of_nonneg_left this hj
        _ = _ := by rw [pow_succ]
  have h6 := mul_le_mul_of_nonneg_right hS hqk
  have h7 := mul_le_mul_of_nonneg_left h hqk
  rw [e]
  calc _ ≤ ((S + 2 * k + 1) * qq w x ^ k - m * qq w x ^ (k + 1)) * Real.exp (-U x) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have e2 : qq w x ^ k * (m * qq w x - 1) = m * qq w x ^ (k + 1) - qq w x ^ k := by ring
        rw [e2] at h7
        linarith
    _ = _ := by ring

theorem tail {Pw m S : ℝ} {w : ι → ℝ} {U : (ι → ℝ) → ℝ} (hP : 0 < Pw) (hm : 0 < m) (hw : ∀ v, 0 < w v ∧ w v ≤ 1) (hS : ∑ v, w v ^ 2 ≤ S)
    (hU : ContDiffOn ℝ 1 U (Dx ι Pw)) (h : ∀ x ∈ Bx ι Pw, m * qq w x - 1 ≤ ∑ v, w v ^ 2 * x v * fderiv ℝ U x (Pi.single v 1)) (k : ℕ) :
    ∫ x in Bx ι Pw, qq w x ^ (k + 1) * Real.exp (-U x) ≤ (S + 2 * k + 1) / m * ∫ x in Bx ι Pw, qq w x ^ k * Real.exp (-U x) := by
  have cE : ContinuousOn (fun x => Real.exp (-U x)) (Bx ι Pw) := (hU.neg.exp.continuousOn).mono (bx_sub hP)
  have i1 : ∀ j : ℕ, IntegrableOn (fun x => qq w x ^ j * Real.exp (-U x)) (Bx ι Pw) := fun j =>
    (((qq_smooth w).continuous.pow j).continuousOn.mul cE).integrableOn_compact (bx_compact Pw)
  have nn : ∀ v (x : ι → ℝ), 0 ≤ w v ^ 2 * (qq w x ^ k * Real.exp (-U x)) := fun v x =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (qq_nonneg w x) k) (Real.exp_pos _).le)
  have h0 := boxDiv hP (fl w U k) (fl_smooth w hU k) (fun v x _ hx => mul_nonneg (by rw [hx]; exact hP.le) (nn v x))
    (fun v x _ hx => mul_nonpos_of_nonpos_of_nonneg (by rw [hx]; linarith) (nn v x))
  have i2 : IntegrableOn (fun x => ∑ v, fderiv ℝ (fl w U k v) x (Pi.single v 1)) (Bx ι Pw) :=
    (continuousOn_finset_sum _ fun v _ => (cont_dir (fl_smooth w hU k v) _).mono (bx_sub hP)).integrableOn_compact (bx_compact Pw)
  have h1 := setIntegral_mono_on i2 (((i1 k).const_mul (S + 2 * k + 1)).sub ((i1 (k + 1)).const_mul m)) (bx_meas Pw)
    fun x hx => fl_div hw hS (diffAt hU (bx_sub hP hx)) (h x hx) k
  have h2 : ∫ x in Bx ι Pw, ((S + 2 * k + 1) * (qq w x ^ k * Real.exp (-U x)) - m * (qq w x ^ (k + 1) * Real.exp (-U x))) =
      (S + 2 * k + 1) * (∫ x in Bx ι Pw, qq w x ^ k * Real.exp (-U x)) - m * ∫ x in Bx ι Pw, qq w x ^ (k + 1) * Real.exp (-U x) := by
    rw [integral_sub ((i1 k).const_mul _) ((i1 (k + 1)).const_mul _), integral_const_mul, integral_const_mul]
  have h3 := h0.trans (h1.trans h2.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

end NGbox

/-- **the weighted radial integration by parts on a box.** -/
theorem NGloc.boxTail : NGloc.BoxTail := fun _ι _ _Pw _m _S _w _U hP hm hw hS hU h k => tail hP hm hw hS hU h k

end

end PaperLean

#print axioms PaperLean.NGloc.boxIBP
#print axioms PaperLean.NGloc.boxTail
