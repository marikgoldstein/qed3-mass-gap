import PaperIndF
import PaperIndG
import PaperTayProof
import PaperCenProof
import PaperComProof
import PaperStepOneProof
import PaperGeoProof
import PaperCooProof

/-!
# Proofs of `TayLo`, `TayReg` (from `AdmStepN`), `KrSum`

* `tayLo` : `tayL` of `PaperTayProof` with displacements that depend on the parameters of the family (the same proof).
* `tayReg` (L3): `TyR.foldTay` : Taylor coefficients of a local function at the critical configuration of the FOLDED data of configurations that are, near `q` and up to a gauge function, a family of critical configurations displaced by linear functions of the labels
  (the radial gauge for real angles `TyR.rad_real`, folding of bond fields `TyR.foB`, the fine lift of the folding map, `tayLo` in the folded system, gauge invariance of the local function). `TyR.st_cL` : near `q` nothing depends on the states of the regions in `J`. `TyR.step_near` : the configurations of a step
  with labels are the reference of the step without labels (`AdmStepN` with `lab = 0`), displaced. `TyR.tay_core` : both together for one local function. The coefficients are the real parts of the complex ones, so that no reality of the interactions is needed.
* `krSum` : no hypothesis (`stepOne osgood`). `TyR.kq_sum` : the weighted sum of the coefficients of second order of a local function: one number for the constant field and one for every site, network weights with the rate of the function and the factor 2 for every parameter; the mixed difference at one site contains only the parts that read both numbers, so the sum over the sites
  costs the number of the parameters, which is at most the weight; the derivative from the mixed difference by the lemma of Schwarz and the estimate of Cauchy (`TyR.cauchy2`). `TyR.kq_rule` : the sum rule from the translations by one unit. `TyR.lc3_dat` : the relevant term of the finer height.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open TaP in
/-- **Taylor coefficients, general form.** -/
theorem tayLo [LamR] : TayLo := by
  intro δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  have hCm := k.Cm_le
  have hc1 := k.c₁_pos
  have hc2 := k.c₂_pos
  have hc0 := k.c₀_pos
  have hsm := k.small.1
  have hc20 : k.c₂ ≤ k.c₀ / 25 := le_trans (by nlinarith) hsm
  refine ⟨2 * k.Cm + k.c₂ / k.c₁, by have : 0 ≤ k.c₂ / k.c₁ := by positivity
                                     linarith, ?_⟩
  set C₁ : ℝ := 2 * k.Cm + k.c₂ / k.c₁ with hC₁
  have hq : 0 < k.c₂ / k.c₁ := by positivity
  have hC1 : 0 < C₁ := by rw [hC₁]; linarith
  intro M N i _ hiN p hpδ hpM hpc hdiv hx0 hx gf cf B f hgf hgfM hcf hcf2 hf s L _ w hs F hF hFb Dz Dz' Db R hR hD q
  subst hpδ; subst hpM
  -- numbers
  have hσ0 : 0 ≤ cf / C₁ := by positivity
  have hσ1 : cf / C₁ ≤ k.c₁ := by
    rw [div_le_iff₀ hC1]
    have : k.c₁ * (k.c₂ / k.c₁) = k.c₂ := by field_simp
    calc cf ≤ k.c₂ := hcf2
      _ = k.c₁ * (k.c₂ / k.c₁) := this.symm
      _ ≤ k.c₁ * C₁ := mul_le_mul_of_nonneg_left (by rw [hC₁]; linarith) hc1.le
  have hσ2 : k.Cm * (cf / C₁) ≤ cf / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hC1 two_pos]
    nlinarith [mul_pos hcf hq]
  have hs' : SysH N i gM (s.prod w.discs) := lip_mono hs (mul_le_mul_of_nonneg_right hgfM (by positivity))
  -- the displaced family
  have hF' : ∀ ω : (s.prod w.discs).Om, Crit p.K i p.x₀ (F (fstO ω)) ((F (fstO ω)).dat i p.x₀) ((F (fstO ω)).dat' i p.x₀) (Qb N i (F (fstO ω)).α) := fun ω => hF _
  obtain ⟨Fp, hFp, hcl, -, -⟩ := (hF3 M N i hdiv hiN p.K p.x₀ hx0 hx (s.prod w.discs) hs' (fun ω => F (fstO ω)) _ _ _ hF' (MiP.FBd.mono' (fbd_fst hFb) (by linarith))).2 _ _ _ (cf / C₁) hσ0 hσ1 hD
  have hFpd : ∀ ω, Crit p.K i p.x₀ (Fp ω) ((F (fstO ω)).dat i p.x₀ + Dz (fstO ω) (discV w R ω)) ((F (fstO ω)).dat' i p.x₀ + Dz' (fstO ω) (discV w R ω)) (Qb N i (F (fstO ω)).α + Db (fstO ω) (discV w R ω)) := hFp
  have hFpB : FBd N i (s.prod w.discs) Fp cf := MiP.FBd.mono' (MiP.FBd.addCl (fbd_fst hFb) hcl) (by linarith)
  -- the solutions as functions of the labels
  set Φ : (L → ℂ) → s.Om → FF M N := fun v ω => solv p.K i p.x₀ p.c₀ ((F ω).dat i p.x₀ + Dz ω v) ((F ω).dat' i p.x₀ + Dz' ω v) (Qb N i (F ω).α + Db ω v) with hΦ
  have hΦp : ∀ ω, Φ (discV w R ω) (fstO ω) = Fp ω := fun ω => by
    rw [hΦ]; show solv p.K i p.x₀ p.c₀ _ _ _ = _
    rw [hpc]
    exact solv_eq hF1 hdiv hiN p.K hx0 hx (hFp ω) (MiP.FBd.mono' (fbd_pt hFpB ω) (by linarith))
  have hCr : ∀ ω, p.CritF i (Fp ω) := fun ω => (datEq _ _ M N i hiN p.K p.x₀ _ _ _ _ (hFp ω)).2.2 i le_rfl hiN
  have hbd : ∀ x, prj N i x = q → (s.prod w.discs).NB x (fun ω => f q (Φ (discV w R ω) (fstO ω))) B := fun x hxq => by
    refine (hf.bd _ hs Fp hCr hFpB x).congr fun ω => ?_
    rw [hΦp, hxq]
  -- every point of the ball is a value of the discs
  have hpt : ∀ v ∈ Metric.ball (0 : L → ℂ) R, ∀ ω, ∃ ω' : (s.prod w.discs).Om, fstO ω' = ω ∧ discV w R ω' = v := fun v hv ω => by
    have hv' : ∀ u, ‖v u‖ < R := fun u => (norm_le_pi_norm v u).trans_lt (mem_ball_zero_iff.1 hv)
    refine ⟨pairO (s' := w.discs) ω fun u : L => (⟨v u / R, by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]; exact (div_le_one hR).2 (hv' u).le⟩ : Disc), rfl, funext fun u => ?_⟩
    show (R : ℂ) * (v u / R) = v u
    have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp
  -- holomorphy in the labels
  have hhol : ∀ ω, DifferentiableOn ℂ (fun v => f q (Φ v ω)) (Metric.ball 0 R) := fun ω => by
    let e := Fintype.equivFin L
    let T : (Fin (Fintype.card L) → ℂ) →ₗ[ℂ] (L → ℂ) := LinearMap.funLeft ℂ ℂ e
    let T' : (L → ℂ) →ₗ[ℂ] (Fin (Fintype.card L) → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
    have hTd : Differentiable ℂ T := (LinearMap.toContinuousLinearMap T).differentiable
    have hTd' : Differentiable ℂ T' := (LinearMap.toContinuousLinearMap T').differentiable
    have hTT : ∀ v, T (T' v) = v := fun v => funext fun u => by
      show v (e.symm (e u)) = v u
      rw [e.symm_apply_apply]
    let U : Set (Fin (Fintype.card L) → ℂ) := T ⁻¹' Metric.ball 0 R
    have hU : IsOpen U := Metric.isOpen_ball.preimage hTd.continuous
    have h1 : ∀ z ∈ U, Crit p.K i p.x₀ (Φ (T z) ω) ((F ω).dat i p.x₀ + Dz ω (T z)) ((F ω).dat' i p.x₀ + Dz' ω (T z)) (Qb N i (F ω).α + Db ω (T z)) ∧ p.CritF i (Φ (T z) ω) ∧ FBd N i (SysPt _) (fun _ => Φ (T z) ω) cf := fun z hz => by
      obtain ⟨ω', e1, e2⟩ := hpt (T z) hz ω
      have e3 := hΦp ω'
      rw [e1, e2] at e3
      have e4 := hFpd ω'
      rw [e2, e1] at e4
      rw [e3]
      exact ⟨e4, hCr ω', fbd_pt hFpB ω'⟩
    have hd := hHol M N i hdiv hiN p.K p.x₀ hx0 hx _ U (fun z => Φ (T z) ω) _ _ _ hU (fun z hz => ⟨(h1 z hz).1, MiP.FBd.mono' (h1 z hz).2.2 (by linarith)⟩)
      (fun y => ⟨((differentiable_const _).add ((lin_diff (Dz ω) y).comp hTd)).differentiableOn, ((differentiable_const _).add ((lin_diff (Dz' ω) y).comp hTd)).differentiableOn⟩)
      (fun b => ((differentiable_const _).add ((lin_diff (Db ω) b).comp hTd)).differentiableOn)
    have h2 := hf.hol _ U (fun z => Φ (T z) ω) hU (fun z hz => (h1 z hz).2) hd.1 hd.2 q
    have h3 := h2.comp (s := Metric.ball 0 R) hTd'.differentiableOn fun v hv => by
      show T (T' v) ∈ Metric.ball 0 R
      rwa [hTT]
    refine h3.congr fun v _ => ?_
    show f q (Φ v ω) = f q (Φ (T (T' v)) ω)
    rw [hTT]
  -- the discs of half the radius
  have hbd2 : ∀ x, prj N i x = q → (s.prod w.discs).NB x (fun ω => f q (Φ (discV w (R / 2) ω) (fstO ω))) B := fun x hxq => by
    refine (NB_sub (hbd x hxq) fun i => match i with
      | Sum.inl i => fun t => t
      | Sum.inr u => fun t => (⟨(show Disc from t).1 / 2, by
          have := (show Disc from t).2
          rw [norm_div]; have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]; linarith⟩ : Disc)).congr fun ω => ?_
    show f q (Φ (discV w (R / 2) ω) (fstO ω)) = f q (Φ _ (fstO ω))
    congr 2
    funext u
    show ((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω u).1 = (R : ℂ) * ((show Disc from sndO ω u).1 / 2)
    push_cast; ring
  obtain ⟨x₁, hx₁⟩ := MiP.fib_ne (M := M) hiN q
  obtain ⟨c, hc0', hcb, hcs⟩ := taylorNBx s w R (R / 2) B (by linarith) (by linarith) (fun v ω => f q (Φ v ω)) hhol x₁ (hbd2 x₁ hx₁)
  refine ⟨c, fun ω => ?_, fun x hxq α => hcb x (hbd2 x hxq) α, fun v hv ω => hcs v hv ω⟩
  rw [hc0' ω]
  show f q (solv p.K i p.x₀ p.c₀ ((F ω).dat i p.x₀ + Dz ω 0) ((F ω).dat' i p.x₀ + Dz' ω 0) (Qb N i (F ω).α + Db ω 0)) = f q (F ω)
  rw [map_zero, map_zero, map_zero, add_zero, add_zero, add_zero, hpc,
    solv_eq hF1 hdiv hiN p.K hx0 hx (hF ω) (MiP.FBd.mono' (fbd_pt hFb ω) (by linarith))]

namespace TyR

open NewLeanP5 (cd dT)

/-! ## the radial gauge for real angles -/

section
variable {n : ℕ}

/-- the links with the angles `A`. -/
def eA (A : Bo n → ℝ) : Bo n → Circle := fun b => Circle.exp (A b)

theorem cexp_sum {ι : Type} (J : Finset ι) (f : ι → ℝ) : Circle.exp (∑ i ∈ J, f i) = ∏ i ∈ J, Circle.exp (f i) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

def runR (A : Bo n → ℝ) (x : Si n) (μ : Fin 3) (t : ℤ) : ℝ :=
  if 0 ≤ t then ∑ j ∈ range t.toNat, A (x + j • ev n μ, μ) else ∑ j ∈ range (-t).toNat, -A (x - (j + 1) • ev n μ, μ)

def radR (A : Bo n → ℝ) (y₀ x : Si n) : ℝ :=
  let t : Fin 3 → ℤ := fun i => (x i - y₀ i).valMinAbs
  runR A y₀ 2 (t 2) + runR A (y₀ + t 2 • ev n 2) 1 (t 1) + runR A (y₀ + t 2 • ev n 2 + t 1 • ev n 1) 0 (t 0)

theorem runZ_exp (A : Bo n → ℝ) (x : Si n) (μ : Fin 3) (t : ℤ) : runZ (eA A) x μ t = Circle.exp (runR A x μ t) := by
  unfold runZ runR eA
  split_ifs
  · rw [cexp_sum]
  · rw [cexp_sum]; simp only [Circle.exp_neg]

theorem radG_exp (A : Bo n → ℝ) (y₀ x : Si n) : radG (eA A) y₀ x = Circle.exp (radR A y₀ x) := by
  unfold radG radR
  simp only [runZ_exp, Circle.exp_add]

theorem runR_smul (c : ℝ) (A : Bo n → ℝ) (x : Si n) (μ : Fin 3) (t : ℤ) : runR (fun b => c * A b) x μ t = c * runR A x μ t := by
  unfold runR
  split_ifs
  · rw [Finset.mul_sum]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem radR_smul (c : ℝ) (A : Bo n → ℝ) (y₀ x : Si n) : radR (fun b => c * A b) y₀ x = c * radR A y₀ x := by
  unfold radR
  simp only [runR_smul]; ring

/-- the curvature of real angles. -/
def cuR (A : Bo n → ℝ) (p : Pl n) : ℝ := A (p.1, p.2.1.1) + A (p.1 + ev n p.2.1.1, p.2.1.2) - A (p.1 + ev n p.2.1.2, p.2.1.1) - A (p.1, p.2.1.2)

theorem plaq_exp [NeZero n] (A : Bo n → ℝ) (p : Pl n) : plaqU (cl (eA A)) p = Complex.exp ((cuR A p : ℝ) * Complex.I) := by
  rw [CeP.plC_coe]
  have : CeP.plC (eA A) p = Circle.exp (cuR A p) := by
    unfold CeP.plC eA cuR
    rw [sub_eq_add_neg, sub_eq_add_neg, Circle.exp_add, Circle.exp_add, Circle.exp_add, Circle.exp_neg, Circle.exp_neg]
  rw [this, Circle.coe_exp]

theorem arg_exp {x : ℝ} (h : |x| ≤ 2) : Complex.arg ((Circle.exp x : Circle) : ℂ) = x := by
  rw [Circle.coe_exp]
  have h1 := abs_le.1 h
  have h2 := Real.pi_gt_three
  exact Complex.arg_exp_mul_I x |>.trans ((toIocMod_eq_self _).2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)

/-- **the radial gauge for real angles**: if the curvature of the angles is small on the ball, the angle of a link in the radial gauge is the angle plus the difference of a real gauge function. -/
theorem rad_real [NeZero n] {s : ℕ} (hs0 : 1 ≤ s) (hn : 4 * s + 4 ≤ n) {Ω : ℝ} (hΩ : 0 ≤ Ω) (h1 : 2 * (s : ℝ) * Ω ≤ 1) (A : Bo n → ℝ) (y₀ : Si n)
    (hA : ∀ p : Pl n, (∀ i j : Fin 2, dT (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) y₀ ≤ s) → |cuR A p| ≤ Ω) (b : Bo n) (hb : dT b.1 y₀ ≤ s) (hb' : dT (b.1 + ev n b.2) y₀ ≤ s) :
    Complex.arg ((guC (radG (eA A) y₀) (eA A) b : Circle) : ℂ) = A b + radR A y₀ b.1 - radR A y₀ (b.1 + ev n b.2) ∧ |A b + radR A y₀ b.1 - radR A y₀ (b.1 + ev n b.2)| ≤ 2 * s * Ω := by
  set X : ℝ := A b + radR A y₀ b.1 - radR A y₀ (b.1 + ev n b.2) with hX
  have hm : (0 : ℝ) ≤ 2 * s * Ω := by positivity
  have hs1 : (0 : ℝ) ≤ 2 * s := by positivity
  have hgu : ∀ t : ℝ, guC (radG (eA fun b => t * A b) y₀) (eA fun b => t * A b) b = Circle.exp (t * X) := fun t => by
    unfold guC
    rw [radG_exp, radG_exp, radR_smul, radR_smul, ← Circle.exp_neg]
    show _ * Circle.exp (t * A b) * _ = _
    rw [← Circle.exp_add, ← Circle.exp_add]
    congr 1; rw [hX]; ring
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |Complex.arg ((Circle.exp (t * X) : Circle) : ℂ)| ≤ 2 * s * Ω := fun t h0 ht => by
    have h := (radLaw n (eA fun b => t * A b) y₀).2.2 s Ω hn hΩ h1 (fun p hp => by
      rw [plaq_exp]
      have h2 : cuR (fun b => t * A b) p = t * cuR A p := by unfold cuR; ring
      have h3 : |cuR (fun b => t * A b) p| ≤ Ω := by
        rw [h2, abs_mul, abs_of_nonneg h0]
        calc t * |cuR A p| ≤ 1 * Ω := mul_le_mul ht (hA p hp) (abs_nonneg _) zero_le_one
          _ = Ω := one_mul _
      have hs2 : (1 : ℝ) ≤ s := by exact_mod_cast hs0
      have h5 : |cuR (fun b => t * A b) p| ≤ 2 := by nlinarith
      have h6 := arg_exp h5
      rw [Circle.coe_exp] at h6
      rw [h6]; exact h3) b hb hb'
    rwa [hgu] at h
  have hXle : |X| ≤ 2 * s * Ω := by
    by_contra hc
    rw [not_le] at hc
    have hX0 : 0 < |X| := hm.trans_lt hc
    set t : ℝ := min 1 (2 / |X|) with ht
    have ht0 : 0 ≤ t := le_min zero_le_one (by positivity)
    have h2 : |t * X| = min |X| 2 := by
      rw [abs_mul, abs_of_nonneg ht0, ht, min_mul_of_nonneg _ _ hX0.le, one_mul, div_mul_cancel₀ _ hX0.ne']
    have h3 := key t ht0 (min_le_left _ _)
    rw [arg_exp (by rw [h2]; exact min_le_right _ _), h2] at h3
    exact absurd h3 (not_le.2 (lt_min hc (by linarith)))
  refine ⟨?_, hXle⟩
  have h2 := hgu 1
  simp only [one_mul] at h2
  rw [show (fun b => A b) = A from rfl] at h2
  rw [h2, arg_exp (by linarith)]


/-! ## folding of bond fields -/

/-- a bond field, folded onto the ball: the value at the image of the bond, with its orientation. -/
def foB (s : ℕ) (y₀ : Si n) (A : Bo n → ℂ) (b : Bo n) : ℂ :=
  if foldZ n s (b.1 b.2 + 1 - y₀ b.2) = foldZ n s (b.1 b.2 - y₀ b.2) + 1 then A (fold s y₀ b.1, b.2)
  else if foldZ n s (b.1 b.2 - y₀ b.2) = foldZ n s (b.1 b.2 + 1 - y₀ b.2) + 1 then -A (fold s y₀ (b.1 + ev n b.2), b.2) else 0

/-- folding in the radial gauge: up to the difference of a real function on the torus, the folded angles are the angles, folded. -/
theorem foldA_rad [NeZero n] {s : ℕ} (hs0 : 1 ≤ s) (hn : 4 * s + 4 ≤ n) {Ω : ℝ} (hΩ : 0 ≤ Ω) (h1 : 2 * (s : ℝ) * Ω ≤ 1) (A : Bo n → ℝ) (y₀ : Si n)
    (hA : ∀ p : Pl n, (∀ i j : Fin 2, dT (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) y₀ ≤ s) → |cuR A p| ≤ Ω) (b : Bo n) :
    ((foldA s y₀ (guC (radG (eA A) y₀) (eA A)) b : ℝ) : ℂ) = foB s y₀ (fun b => (A b : ℂ)) b + (radR A y₀ (fold s y₀ b.1) - radR A y₀ (fold s y₀ (b.1 + ev n b.2)) : ℝ) ∧
      |foldA s y₀ (guC (radG (eA A) y₀) (eA A)) b| ≤ 2 * s * Ω := by
  have hR := rad_real hs0 hn hΩ h1 A y₀ hA
  have h0 : (0 : ℝ) ≤ 2 * s * Ω := by positivity
  unfold foB foldA
  have b1 := CeP.fold_ball hn y₀ b.1
  have b2 := CeP.fold_ball hn y₀ (b.1 + ev n b.2)
  simp only
  split_ifs with c1 c2
  · have e := CeP.fold_fwd y₀ b.1 b.2 c1
    have h := hR (fold s y₀ b.1, b.2) b1 (by rw [e]; exact b2)
    simp only [e] at h
    rw [h.1]
    refine ⟨by push_cast; ring, h.2⟩
  · have e := CeP.fold_bwd y₀ b.1 b.2 c2
    have h := hR (fold s y₀ (b.1 + ev n b.2), b.2) b2 (by rw [e]; exact b1)
    simp only [e] at h
    rw [h.1]
    refine ⟨by push_cast; ring, by rw [abs_neg]; exact h.2⟩
  · have c3 : foldZ n s (b.1 b.2 + 1 - y₀ b.2) = foldZ n s (b.1 b.2 - y₀ b.2) := by
      have h := CeP.foldZ_succ hn (b.1 b.2 - y₀ b.2)
      rw [show b.1 b.2 - y₀ b.2 + 1 = b.1 b.2 + 1 - y₀ b.2 by ring] at h
      tauto
    have e : fold s y₀ (b.1 + ev n b.2) = fold s y₀ b.1 := by
      funext i
      unfold fold
      by_cases hi : i = b.2
      · subst hi; rw [CeP.ev_at, c3]
      · rw [CeP.ev_ne _ hi]
    rw [e]
    simp [h0]

theorem foB_add (s : ℕ) (y₀ : Si n) (A B : Bo n → ℂ) (b : Bo n) : foB s y₀ (A + B) b = foB s y₀ A b + foB s y₀ B b := by
  unfold foB; split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
theorem foB_smul (s : ℕ) (y₀ : Si n) (c : ℂ) (A : Bo n → ℂ) (b : Bo n) : foB s y₀ (c • A) b = c * foB s y₀ A b := by
  unfold foB; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring

/-- folding as a linear map. -/
def foBL (s : ℕ) (y₀ : Si n) : (Bo n → ℂ) →ₗ[ℂ] (Bo n → ℂ) where
  toFun := foB s y₀
  map_add' A B := funext fun b => foB_add s y₀ A B b
  map_smul' c A := funext fun b => foB_smul s y₀ c A b
def foSL (s : ℕ) (y₀ : Si n) : (Si n → ℂ) →ₗ[ℂ] (Si n → ℂ) where
  toFun f := fun x => f (fold s y₀ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

section
variable {Q L : Type}

/-- weights seen from other points. -/
def wcm (w : Wts Q L) (f : Q → Q) : Wts Q L where
  wt := fun q T => w.wt (f q) T
  wt_empty := fun q => w.wt_empty (f q)
  one_le := fun q => w.one_le (f q)
  wt_mono := fun q => w.wt_mono (f q)
  wt_union := fun q => w.wt_union (f q)

theorem prod_cm [Fintype L] (s : Sys Q) (w : Wts Q L) (f : Q → Q) : (s.comap f).prod (wcm w f).discs = (s.prod w.discs).comap f := rfl
end

section
variable {n : ℕ} [NeZero n]

theorem foB_congr {s : ℕ} (hn : 4 * s + 4 ≤ n) (y₀ : Si n) (A A' : Bo n → ℂ) (h : ∀ b : Bo n, dT b.1 y₀ ≤ s → dT (b.1 + ev n b.2) y₀ ≤ s → A b = A' b) (b : Bo n) : foB s y₀ A b = foB s y₀ A' b := by
  have b1 := CeP.fold_ball hn y₀ b.1
  have b2 := CeP.fold_ball hn y₀ (b.1 + ev n b.2)
  unfold foB
  split_ifs with c1 c2
  · exact h _ b1 (by rw [CeP.fold_fwd y₀ b.1 b.2 c1]; exact b2)
  · rw [h (fold s y₀ (b.1 + ev n b.2), b.2) b2 (by rw [CeP.fold_bwd y₀ b.1 b.2 c2]; exact b1)]
  · rfl
end

section
variable {M N i : ℕ} [NeZero M]

/-- bounds at neighbouring blocks. -/
theorem nb_near {s : Sys (Si (side M N))} {g : ℝ} (hs : SysH N i g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hi : i ≤ N) {x z : Si (side M N)} (hxz : dT (prj N i x) (prj N i z) ≤ 1) {F : s.Om → ℂ} {B : ℝ} (h : s.NB z F B) : s.NB x F (9 * B) := by
  refine (Sys.NB.move hs x z zero_le_one h).mono ?_
  refine mul_le_mul_of_nonneg_right ?_ h.nonneg
  rw [one_mul]
  have h1 := MiP.dT_prj hi x z
  have h2 : dT x z ≤ 5 ^ (N - i) * 2 := by
    have : 5 ^ (N - i) * (dT (prj N i x) (prj N i z) + 1) ≤ 5 ^ (N - i) * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h3 : (dT x z : ℝ) ≤ 5 ^ (N - i) * 2 := by exact_mod_cast h2
  refine le_trans (Real.exp_le_exp.2 (?_ : _ ≤ ((2 : ℕ) : ℝ))) ((MiP.expn_le 2).trans (by norm_num))
  calc g * (1 / 5 : ℝ) ^ (N - i) * (dT x z : ℝ) ≤ g * (1 / 5 : ℝ) ^ (N - i) * (5 ^ (N - i) * 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = g * (((1 / 5 : ℝ) ^ (N - i) * 5 ^ (N - i)) * 2) := by ring
    _ = g * 2 := by rw [TaP.pow_cancel, one_mul]
    _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right hg1 (by norm_num)
    _ = _ := by norm_num

/-- folded data, in the system that is folded with the fine lift. -/
theorem dbd_fold [LamR] {s : Sys (Si (side M N))} {g : ℝ} (hs : SysH N i g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hi : i ≤ N) {s₁ : ℕ} (hn : 4 * s₁ + 4 ≤ side M i) (q : Si (side M i)) {fl : Si (side M N) → Si (side M N)}
    (hfl : ∀ x, prj N i (fl x) = fold s₁ q (prj N i x)) {ζ ζ' : s.Om → Sc M i} {a : s.Om → Bf M i} {τ : ℝ} (hτ : 0 ≤ τ) (H : DBd N i s ζ ζ' a τ) :
    DBd N i (s.comap fl) (fun ω => foSL s₁ q (ζ ω)) (fun ω => foSL s₁ q (ζ' ω)) (fun ω => foBL s₁ q (a ω)) (9 * τ) := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - i) := by positivity
  have hle : τ * (1 / 5 : ℝ) ^ (N - i) ≤ 9 * τ * (1 / 5 : ℝ) ^ (N - i) := by nlinarith [mul_nonneg hτ h5.le]
  have h0 : ∀ y, dT (fold s₁ q y) (fold s₁ q y) = 0 := fun y => MiP.dT_self _
  refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
  · have h := (H.ζ_le (fl x)).mono hle
    rw [hfl] at h; exact h
  · have h := (H.ζ'_le (fl x)).mono hle
    rw [hfl] at h; exact h
  · show s.NB (fl x) (fun ω => foB s₁ q (a ω) (prj N i x, μ)) _
    unfold foB
    split_ifs with c1 c2
    · have h := (H.a_le (fl x) μ).mono hle
      rw [hfl] at h; exact h
    · obtain ⟨z, hz⟩ := MiP.fib_ne (M := M) hi (fold s₁ q (prj N i x + ev _ μ))
      have h := H.a_le z μ
      rw [hz] at h
      refine ((nb_near hs hg hg1 hi (x := fl x) ?_ h).neg).mono (le_of_eq (by ring))
      rw [hfl, hz]
      exact (CeP.fold_lip hn q _ _).trans (MiP.dT_ev1 _ _)
    · exact CoP.nb0 (fl x) (by positivity)
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

/-- the hypothesis on a family of configurations: near `q`, up to a gauge function, it has the data of the family `F`, displaced by linear functions of the labels. -/
structure Near [LamR] {M N i : ℕ} [NeZero M] {L : Type} (p : Par M N) (s₁ : ℕ) (q : Si (side M i)) (F : FF M N) (Dz : (L → ℂ) →ₗ[ℂ] Sc M i) (Db : (L → ℂ) →ₗ[ℂ] Bf M i) (Ω : ℝ) (η : L → ℝ) (Y : Yy (side M i)) (μ : Si (side M i) → Circle) (A : Bo (side M i) → ℝ) : Prop where
  z : ∀ x, dT x q ≤ s₁ → (p.eps i : ℂ) * ((μ x : ℂ) * Y.1 x) = F.dat i p.x₀ x + Dz (fun u => (η u : ℂ)) x
  u : ∀ b : Bo (side M i), dT b.1 q ≤ s₁ → dT (b.1 + ev _ b.2) q ≤ s₁ → guC μ Y.2 b = Circle.exp (A b) ∧ (((1 / 5 : ℝ) ^ (N - i) * A b : ℝ) : ℂ) = Qb N i F.α b + Db (fun u => (η u : ℂ)) b
  cu : ∀ r : Pl (side M i), (∀ i' j : Fin 2, dT (r.1 + (i' : ℕ) • ev _ r.2.1.1 + (j : ℕ) • ev _ r.2.1.2) q ≤ s₁) → |cuR A r| ≤ Ω

/-- the folded data of a configuration that is near a family: a gauge transform of the folded data of the family. -/
theorem near_fold [LamR] {M N i : ℕ} [NeZero M] {L : Type} {p : Par M N} {s₁ : ℕ} {q : Si (side M i)} {F : FF M N} {Dz : (L → ℂ) →ₗ[ℂ] Sc M i} {Db : (L → ℂ) →ₗ[ℂ] Bf M i} {Ω : ℝ} {η : L → ℝ} {Y : Yy (side M i)} {μ : Si (side M i) → Circle} {A : Bo (side M i) → ℝ}
    (hs1 : 1 ≤ s₁) (hn : 4 * s₁ + 4 ≤ side M i) (hΩ : 0 ≤ Ω) (hΩ1 : 2 * (s₁ : ℝ) * Ω ≤ 1) (H : Near p s₁ q F Dz Db Ω η Y μ A) :
    ∃ lam : Si (side M i) → ℝ, (∀ x, p.fz i s₁ Y q x = Complex.exp (-Complex.I * lam x) * foSL s₁ q (F.dat i p.x₀ + Dz fun u => (η u : ℂ)) x) ∧
      (∀ b, p.fa i s₁ Y q b = foBL s₁ q (Qb N i F.α + Db fun u => (η u : ℂ)) b + ((1 / 5 : ℝ) ^ (N - i) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) ∧
      ∀ b, ‖p.fa i s₁ Y q b‖ ≤ 2 * s₁ * Ω * (1 / 5 : ℝ) ^ (N - i) := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - i) := by positivity
  set y₂ : Yy (side M i) := ((gY μ Y).1, eA A) with hy₂
  obtain ⟨e1, e2⟩ := CeP.D_loc p hs1 hn (y := gY μ Y) (y' := y₂) (y₀ := q) (fun x _ => rfl) (fun b h h' => (H.u b h h').1)
  rw [CeP.fz_gauge] at e1
  rw [CeP.fa_gauge] at e2
  have hfa : ∀ b, p.fa i s₁ y₂ q b = foBL s₁ q (Qb N i F.α + Db fun u => (η u : ℂ)) b + ((1 / 5 : ℝ) ^ (N - i) * (radR A q (fold s₁ q b.1) - radR A q (fold s₁ q (b.1 + ev _ b.2))) : ℝ) := fun b => by
    have h := (foldA_rad hs1 hn hΩ hΩ1 A q H.cu b).1
    have h2 : foBL s₁ q (Qb N i F.α + Db fun u => (η u : ℂ)) b = (((1 / 5 : ℝ) ^ (N - i) : ℝ) : ℂ) * foB s₁ q (fun b => (A b : ℂ)) b := by
      rw [← foB_smul]
      refine foB_congr hn q _ _ (fun b hb hb' => ?_) b
      rw [Pi.add_apply, ← (H.u b hb hb').2, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [h2]
    show (((1 / 5 : ℝ) ^ (N - i) * foldA s₁ q (guC (radG (eA A) q) (eA A)) b : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, h]; push_cast; ring
  have hfa' : ∀ b, ‖p.fa i s₁ y₂ q b‖ ≤ 2 * s₁ * Ω * (1 / 5 : ℝ) ^ (N - i) := fun b => by
    have h := (foldA_rad hs1 hn hΩ hΩ1 A q H.cu b).2
    show ‖(((1 / 5 : ℝ) ^ (N - i) * foldA s₁ q (guC (radG (eA A) q) (eA A)) b : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h5, mul_comm]
    exact mul_le_mul_of_nonneg_right h h5.le
  have hfz : ∀ x, p.fz i s₁ y₂ q x = Complex.exp (Complex.I * radR A q (fold s₁ q x)) * foSL s₁ q (F.dat i p.x₀ + Dz fun u => (η u : ℂ)) x := fun x => by
    have hb := CeP.fold_ball hn q x
    show (p.eps i : ℂ) * ((radG (eA A) q (fold s₁ q x) : Circle) : ℂ) * ((μ (fold s₁ q x) : ℂ) * Y.1 (fold s₁ q x)) = _ * (F.dat i p.x₀ (fold s₁ q x) + Dz (fun u => (η u : ℂ)) (fold s₁ q x))
    rw [← H.z _ hb, radG_exp, Circle.coe_exp, mul_comm Complex.I]; ring
  refine ⟨fun x => Complex.arg (μ q : ℂ) - radR A q (fold s₁ q x), fun x => ?_, fun b => ?_, fun b => by rw [e2]; exact hfa' b⟩
  · have h1 := congrFun e1 x
    rw [hfz] at h1
    have h2 : (μ q : ℂ) = Complex.exp (Complex.I * (Complex.arg (μ q : ℂ) : ℝ)) := by
      have := Complex.norm_mul_exp_arg_mul_I (μ q : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
      rw [mul_comm Complex.I]; exact this.symm
    have h3 : (μ q : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have h4 : p.fz i s₁ Y q x = (μ q : ℂ)⁻¹ * (Complex.exp (Complex.I * radR A q (fold s₁ q x)) * foSL s₁ q (F.dat i p.x₀ + Dz fun u => (η u : ℂ)) x) := by
      rw [← h1]; field_simp
    rw [h4, h2, ← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [← h2]
    push_cast; ring
  · rw [e2, hfa b]; push_cast; ring

end TyR

namespace TyR

open NewLeanP5 (cd dT)

theorem foBL_apply {n : ℕ} (s : ℕ) (y₀ : Si n) (A : Bo n → ℂ) (b : Bo n) : foBL s y₀ A b = foB s y₀ A b := rfl

theorem sys_fst {M N i : ℕ} {s s' : Sys (Si (side M N))} {g : ℝ} (hs : SysH N i g (s.prod s')) : SysH N i g s := fun x x' T => by
  classical
  have h := hs x x' (T.map ⟨Sum.inl, Sum.inl_injective⟩)
  have e1 : lft (T.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (s.I ⊕ s'.I)) = T := by ext u; simp [lft]
  have e2 : rgt (T.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (s.I ⊕ s'.I)) = ∅ := by ext u; simp [rgt]
  have e : ∀ z, (s.prod s').wt z (T.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (s.I ⊕ s'.I)) = s.wt z T := fun z => by
    show s.wt z (lft (T.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (s.I ⊕ s'.I))) * s'.wt z (rgt (T.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (s.I ⊕ s'.I))) = _
    rw [e1, e2, s'.wt_empty, mul_one]
  calc s.wt x T = _ := (e x).symm
    _ ≤ _ := h
    _ = _ := congrArg (1 * Real.exp (g * (1 / 5 : ℝ) ^ (N - i) * (dT x x' : ℝ)) * ·) (e x')

/-- **Taylor coefficients for configurations that are near a displaced family**, read off from the critical configuration of the folded data. -/
theorem foldTay [LamR] (δ Mc gM : ℝ) (k : MinC) (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (hF1 : MinF1 δ Mc gM k) (hF3 : MinF3 δ Mc gM k) (hHol : MinHol δ Mc k) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - i) ≤ k.c₂ →
    ∀ (gf cf B : ℝ) (f : Si (side M i) → FF M N → ℂ), 0 < gf → gf ≤ gM → 0 < cf → cf ≤ k.c₂ → Loc p gf cf i f B → ∀ (s₁ : ℕ) (q : Si (side M i)), 1 ≤ s₁ → 4 * s₁ + 4 ≤ side M i →
      ∀ (s : Sys (Si (side M N))) (L : Type) [Fintype L] (w : Wts (Si (side M N)) L), SysH N i gf (s.prod w.discs) → ∀ F : s.Om → FF M N, (∀ ω, p.CritF i (F ω)) → (∀ ω x, (F ω).dat' i p.x₀ x = (starRingEnd ℂ) ((F ω).dat i p.x₀ x)) →
        ∀ c : ℝ, 0 ≤ c → C₁ * c ≤ cf → FBd N i s F c →
        ∀ (Dz Dz' : s.Om → (L → ℂ) →ₗ[ℂ] Sc M i) (Db : s.Om → (L → ℂ) →ₗ[ℂ] Bf M i) (R : ℝ), 0 < R →
          DBd N i (s.prod w.discs) (fun v => Dz (fstO v) (discV w R v)) (fun v => Dz' (fstO v) (discV w R v)) (fun v => Db (fstO v) (discV w R v)) (cf / C₁) →
          (∀ ω (η : L → ℝ) x, Dz' ω (fun u => (η u : ℂ)) x = (starRingEnd ℂ) (Dz ω (fun u => (η u : ℂ)) x)) →
            ∀ (Y : s.Om → (L → ℝ) → Yy (side M i)) (P Ω : ℝ), P < R / 2 → 0 ≤ Ω → C₁ * (2 * s₁ * Ω) ≤ cf → (∀ ω η, (∀ u, |η u| ≤ P) → ∃ μ A, Near p s₁ q (F ω) (Dz ω) (Db ω) Ω η (Y ω η) μ A) →
              ∃ a : (L → ℕ) → s.Om → ℂ, (∀ x, prj N i x = q → ∀ α, s.NB x (a α) (2 ^ (univ.filter fun u => α u ≠ 0).card * B / ((R / 2) ^ (∑ u, α u) * w.wt x (univ.filter fun u => α u ≠ 0)))) ∧
                ∀ η : L → ℝ, (∀ u, |η u| ≤ P) → ∀ ω, HasSum (fun α : L → ℕ => a α ω * ((∏ u, η u ^ α u : ℝ) : ℂ)) (f q (p.cF i s₁ (Y ω η) q)) := by
  obtain ⟨Ct, hCt, hT⟩ := tayLo δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  obtain ⟨Cd, hCd, hD⟩ := CoP.dat_bd (δ := δ) (Mc := Mc) (gM := gM) hδ hMc hgM hgM1 k
  have hCm := k.Cm_le
  have hc2 := k.c₂_pos
  have hc0 := k.c₀_pos
  have hc20 : k.c₂ ≤ k.c₀ := k.c₂_le
  have hc01 := k.c₀_le
  refine ⟨9 * Ct * (Cd * (4 * k.Cm)), by nlinarith [mul_le_mul hCd hCm zero_le_one (zero_le_one.trans hCd)], ?_⟩
  set C₁ : ℝ := 9 * Ct * (Cd * (4 * k.Cm)) with hC₁
  have hCmC : 1 ≤ Cd * k.Cm := by nlinarith
  have hC1a : 9 * Ct ≤ C₁ := by rw [hC₁]; nlinarith
  have hC1b : 36 * (Cd * k.Cm) ≤ C₁ := by rw [hC₁]; nlinarith
  have hC1c : 36 * k.Cm ≤ C₁ := le_trans (by nlinarith) hC1b
  have hC1d : 36 * Cd ≤ C₁ := le_trans (by nlinarith) hC1b
  have hC1 : 0 < C₁ := by linarith
  intro M N i _ hiN p hpδ hpM hpc hdiv hx0 hx gf cf B f hgf hgfM hcf hcf2 hf s₁ q hs1 hn s L _ w hs F hF hFr c hc hcc hFb Dz Dz' Db R hR hDB hDr Y P Ω hP hΩ hΩc hY
  subst hpδ; subst hpM
  have hgf1 : gf ≤ 1 := hgfM.trans hgM1
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - i) := by positivity
  have hcc0 : c ≤ k.c₀ := by nlinarith
  obtain ⟨fl, hfl1, hfl2, hfl3⟩ := fineFold M N i s₁ hiN hn hs1 q
  -- the systems
  have hs0 : SysH N i gf s := sys_fst hs
  have hs0M : SysH N i gM s := CoP.sys_mono hs0 hgfM
  have hs2 : SysH N i gM (s.comap fl) := CoP.sys_comap hs0M hgM.le hfl1
  have hs3 : SysH N i gf ((s.comap fl).prod (wcm w fl).discs) := by rw [prod_cm]; exact CoP.sys_comap hs hgf.le hfl1
  -- the folded family
  have hd0 := fun x μ => hD M N i hiN p.K p.x₀ hx0 hx s hs0M F c hc hcc0 hF hFb i le_rfl hiN x μ
  have hDF : DBd N i s (fun ω => (F ω).dat i p.x₀) (fun ω => (F ω).dat' i p.x₀) (fun ω => Qb N i (F ω).α) (Cd * c) := ⟨fun x => (hd0 x 0).1, fun x => (hd0 x 0).2.1, fun x μ => (hd0 x μ).2.2⟩
  have hDF2 := dbd_fold hs0 hgf.le hgf1 hiN hn q hfl2 (by positivity) hDF
  set τ : ℝ := 9 * (Cd * c) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : k.Cm * τ ≤ cf / 4 := by
    have : 36 * (Cd * k.Cm) * c ≤ cf := (mul_le_mul_of_nonneg_right hC1b hc).trans hcc
    rw [hτ]; linarith
  have hτ2 : τ ≤ cf / 4 := le_trans (le_mul_of_one_le_left hτ0 hCm) hτ1
  obtain ⟨F₂, hF₂, hF₂b, hF₂d⟩ := CoP.ex_fam hF1 hdiv hiN p.K hx0 hx hs2 hτ0 (by linarith) hDF2
  have hDB2 := dbd_fold hs hgf.le hgf1 hiN hn q hfl2 (by positivity) hDB
  set Dz₂ : s.Om → (L → ℂ) →ₗ[ℂ] Sc M i := fun ω => foSL s₁ q ∘ₗ Dz ω with hDz₂
  set Dz₂' : s.Om → (L → ℂ) →ₗ[ℂ] Sc M i := fun ω => foSL s₁ q ∘ₗ Dz' ω with hDz₂'
  set Db₂ : s.Om → (L → ℂ) →ₗ[ℂ] Bf M i := fun ω => foBL s₁ q ∘ₗ Db ω with hDb₂
  have hσ : 9 * (cf / C₁) ≤ cf / Ct := by
    rw [mul_div_assoc', div_le_div_iff₀ hC1 (by linarith)]; nlinarith
  have hDB3 : DBd N i ((s.comap fl).prod (wcm w fl).discs) (fun v => Dz₂ (fstO v) (discV (wcm w fl) R v)) (fun v => Dz₂' (fstO v) (discV (wcm w fl) R v)) (fun v => Db₂ (fstO v) (discV (wcm w fl) R v)) (cf / Ct) :=
    ⟨fun x => (hDB2.ζ_le x).mono (mul_le_mul_of_nonneg_right hσ h5.le), fun x => (hDB2.ζ'_le x).mono (mul_le_mul_of_nonneg_right hσ h5.le), fun x μ => (hDB2.a_le x μ).mono (mul_le_mul_of_nonneg_right hσ h5.le)⟩
  obtain ⟨a, -, ha, has⟩ := hT M N i hiN p rfl rfl hpc hdiv hx0 hx gf cf B f hgf hgfM hcf hcf2 hf (s.comap fl) L (wcm w fl) hs3 F₂ hF₂ (MiP.FBd.mono' hF₂b (by linarith)) Dz₂ Dz₂' Db₂ R hR hDB3 q
  refine ⟨a, fun x hx α => ?_, fun η hη ω => ?_⟩
  · have h := ha x hx α
    have e : fl x = x := hfl3 x (by rw [hx, MiP.dT_self]; exact Nat.zero_le _)
    have h' : s.NB (fl x) (a α) (2 ^ (univ.filter fun u => α u ≠ 0).card * B / ((R / 2) ^ (∑ u, α u) * w.wt (fl x) (univ.filter fun u => α u ≠ 0))) := h
    rwa [e] at h'
  · set v : L → ℂ := fun u => (η u : ℂ) with hv
    have hvn : ∀ u, ‖v u‖ < R / 2 := fun u => by
      rw [hv]; simp only [Complex.norm_real, Real.norm_eq_abs]; exact (hη u).trans_lt hP
    have h := has v hvn ω
    have e : ∀ α : L → ℕ, ((∏ u, η u ^ α u : ℝ) : ℂ) = ∏ u, v u ^ α u := fun α => by rw [hv]; push_cast; rfl
    simp only [e]
    obtain ⟨μ, A, hN⟩ := hY ω η hη
    have hcf1 : cf ≤ 1 := by linarith
    have hΩ2 : 2 * (s₁ : ℝ) * Ω ≤ cf / C₁ := by rw [le_div_iff₀ hC1]; linarith
    have hC1i : cf / C₁ ≤ cf / (36 * k.Cm) := div_le_div_of_nonneg_left hcf.le (by linarith) hC1c
    have h36 : cf / (36 * k.Cm) = cf / k.Cm / 36 := by rw [div_div, mul_comm]
    have hq0 : 0 < cf / k.Cm := by positivity
    have hq1 : cf / k.Cm ≤ cf := div_le_self hcf.le hCm
    obtain ⟨lam, l1, l2, l3⟩ := near_fold hs1 hn hΩ (by linarith) hN
    -- the data
    set z : Sc M i := foSL s₁ q ((F ω).dat i p.x₀ + Dz ω v) with hz
    set aa : Bf M i := foBL s₁ q (Qb N i (F ω).α + Db ω v) with haa
    have g1 : (F₂ ω).dat i p.x₀ + Dz₂ ω v = z := by rw [(hF₂d ω).1, hz, map_add]; rfl
    have g2 : (F₂ ω).dat' i p.x₀ + Dz₂' ω v = CeP.cj z := by
      rw [(hF₂d ω).2.1]; funext x
      show (F ω).dat' i p.x₀ _ + Dz' ω v _ = (starRingEnd ℂ) ((F ω).dat i p.x₀ _ + Dz ω v _)
      rw [map_add, hFr, hDr]
    have g3 : Qb N i (F₂ ω).α + Db₂ ω v = aa := by rw [(hF₂d ω).2.2, haa, map_add]; rfl
    rw [g1, g2, g3] at h
    -- the point of the discs
    have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    let ω' : (s.prod w.discs).Om := pairO (s' := w.discs) ω fun u : L => (⟨v u / R, by
      rw [norm_div, hRn]; exact (div_le_one hR).2 (by have := hvn u; linarith)⟩ : Disc)
    have hω' : discV w R ω' = v := funext fun u => by
      show (R : ℂ) * (v u / R) = v u
      have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      field_simp
    set τ₂ : ℝ := cf / k.Cm / 2 with hτ₂
    have hτs : τ + 9 * (cf / C₁) ≤ τ₂ := by
      have h1 : τ ≤ cf / k.Cm / 4 := by rw [div_div, le_div_iff₀ (by positivity)]; linarith
      rw [hτ₂]; linarith
    have hz1 : ∀ x, ‖z x‖ ≤ τ₂ * (1 / 5 : ℝ) ^ (N - i) := fun y => by
      obtain ⟨x, rfl⟩ := MiP.fib_ne (M := M) hiN y
      have h1 := (hDF2.ζ_le x).norm_le ω
      have h2 := (hDB2.ζ_le x).norm_le ω'
      rw [hω'] at h2
      rw [hz, map_add]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right hτs h5.le
    have haa1 : ∀ b, ‖aa b‖ ≤ τ₂ * (1 / 5 : ℝ) ^ (N - i) := fun ⟨y, μ'⟩ => by
      obtain ⟨x, rfl⟩ := MiP.fib_ne (M := M) hiN y
      have h1 := (hDF2.a_le x μ').norm_le ω
      have h2 := (hDB2.a_le x μ').norm_le ω'
      rw [hω'] at h2
      rw [haa, map_add]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right hτs h5.le
    have hτ₂0 : 0 ≤ τ₂ := by positivity
    have hτ₂c : k.Cm * τ₂ ≤ cf := by
      have : k.Cm * (cf / k.Cm) = cf := by field_simp
      rw [hτ₂, mul_div_assoc', this]; linarith
    have hτ₂2 : τ₂ ≤ k.c₂ := by rw [hτ₂]; linarith
    obtain ⟨s1, s2, -⟩ := CeP.solv_small hgM hF1 hdiv hiN p.K hx0 hx hτ₂0 hτ₂2 (z, aa) ⟨hz1, haa1⟩
    obtain ⟨t1, t2, -⟩ := CeP.solv_small hgM hF1 hdiv hiN p.K hx0 hx hτ₂0 hτ₂2 (p.fz i s₁ (Y ω η) q, p.fa i s₁ (Y ω η) q) ⟨fun x => by
        show ‖p.fz i s₁ (Y ω η) q x‖ ≤ _
        rw [l1 x, norm_mul, CoP.nexp, one_mul]; exact hz1 x, fun b => (l3 b).trans (mul_le_mul_of_nonneg_right (by linarith) h5.le)⟩
    have hcF : p.cF i s₁ (Y ω η) q = solv p.K i p.x₀ k.c₀ (p.fz i s₁ (Y ω η) q) (CeP.cj (p.fz i s₁ (Y ω η) q)) (p.fa i s₁ (Y ω η) q) := by rw [← hpc]; rfl
    rw [hpc] at h
    rw [hcF]
    obtain ⟨u1, u2, u3⟩ := datEq _ _ M N i hiN p.K p.x₀ _ _ _ _ s1
    obtain ⟨v1, v2, v3⟩ := datEq _ _ M N i hiN p.K p.x₀ _ _ _ _ t1
    have hg := hf.gauge _ _ lam (u3 i le_rfl hiN) (v3 i le_rfl hiN) (MiP.FBd.mono' s2 hτ₂c) (MiP.FBd.mono' t2 hτ₂c) (fun y => by
      rw [v1, v2, u1, u2]
      refine ⟨l1 y, ?_⟩
      show (starRingEnd ℂ) (p.fz i s₁ (Y ω η) q y) = _ * (starRingEnd ℂ) (z y)
      rw [l1 y, map_mul, ← Complex.exp_conj]
      congr 2
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]) (fun b => by
      rw [s1.avg, t1.avg]; exact l2 b) q
    rw [hg]
    exact h

end TyR

namespace TyR

open NewLeanP5 (cd dT)

/-- a function of finitely many switches that does not change when one switch is changed is constant. -/
theorem sw_const {J α : Type} [Fintype J] (φ : (J → Bool) → α) (h : ∀ k k' : J → Bool, ∀ c, (∀ c', c' ≠ c → k c' = k' c') → φ k = φ k') (k k' : J → Bool) : φ k = φ k' := by
  have key : ∀ T : Finset J, ∀ k k' : J → Bool, (∀ c, c ∉ T → k c = k' c) → φ k = φ k' := fun T => by
    induction T using Finset.induction_on with
    | empty => intro k k' h'; rw [show k = k' from funext fun c => h' c (Finset.notMem_empty c)]
    | insert a T _ ih =>
      intro k k' h'
      rw [h k (Function.update k a (k' a)) a fun c hc => (Function.update_of_ne hc _ _).symm]
      refine ih _ _ fun c hc => ?_
      by_cases hca : c = a
      · subst hca; rw [Function.update_self]
      · rw [Function.update_of_ne hca]; exact h' c fun hh => (Finset.mem_insert.1 hh).elim hca hc
  exact key univ k k' fun c hc => absurd (Finset.mem_univ c) hc

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

theorem geo1d (hK : 1 ≤ K) (hP : P.Good A K cR 1) {h : ℕ} (hh : h ≤ g.N) {c : Str g.p} {q : Si (side M h)} (hq : q ∉ ovW h c) {x : Si (side M h)} (hx : dT x q ≤ P.rh h) {z : Si (side M h)} (hz : z ∈ ovR h c) : P.ro h < dT x z := by
  have h1 : up M h z ∈ c.RN g.N g.bx g.ρf := (mem_filter.1 hz).2
  have h2 : 4 * g.r < NewLeanP5.dT (up M h q) (up M h z) := by
    by_contra hn
    refine hq (mem_filter.2 ⟨mem_univ _, (SbP.mem_enl _ _ _).2 ⟨_, h1, ?_⟩⟩)
    rw [hP.ρw_eq]
    exact not_lt.1 hn
  have h3 := GeP.dT_unit h q z
  have h4 : 5 ^ h * (4 * g.r + 1) ≤ 5 ^ h * NewLeanP5.dT (up M h q) (up M h z) := Nat.mul_le_mul_left _ h2
  rw [show 5 ^ h * (4 * g.r + 1) = 4 * (5 ^ h * g.r) + 5 ^ h by ring] at h4
  have h5 := GeP.ro_rh hK hP hh
  have h6 := GeP.dT_tri q x z
  rw [GeP.dT_comm q x] at h6
  omega

theorem ho_ovR (c : Str g.p) {h : ℕ} (hh : h < g.N) {x : Si (side M (h + 1))} (hx : x ∈ HO {c} h) : x ∈ ovR (h + 1) c := by
  rw [GeP.mem_HO, GeP.joinF_single] at hx
  refine mem_filter.2 ⟨mem_univ _, mem_union_left _ ?_⟩
  exact SbP.R_zero c h hh.le (bl x) (SbP.Rq_R hh hx)

theorem pt_ovR {c : Str g.p} {h : ℕ} {z : Si (side M h)} (hz : z ∈ ovR h c) {z' : Si (side M (h + 1))} (e : bl (n := side M h) z' = z) : z' ∈ ovR (h + 1) c := by
  have h1 := (mem_filter.1 hz).2
  refine mem_filter.2 ⟨mem_univ z', ?_⟩
  show up M h (bl (n := side M h) z') ∈ c.RN g.N g.bx g.ρf
  rw [e]; exact h1

variable {h : ℕ} {K₁ J : Fam g} {q : Si (side M (h + 1))}

/-- the sites near a cube that is not over `𝒲(c)`, `c ∈ J`. -/
theorem st_HO (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J)) (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c) {x : Si (side M (h + 1))} (hx : dT x q ≤ P.rh (h + 1)) (k : ↥J → Bool) :
    x ∈ HO (stK K₁ J k) h ↔ x ∈ HO K₁ h := by
  have hsub : stK K₁ J k ⊆ K₁ ∪ J := by
    unfold stK
    refine Finset.union_subset_union (Finset.Subset.refl _) fun c hc => ?_
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hc
    exact c'.2
  rw [GeP.HO_union (SbP.isFam_sub hF hsub) hh, GeP.HO_union (SbP.isFam_sub hF Finset.subset_union_left) hh]
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hc, hxc⟩
    rcases Finset.mem_union.1 hc with h1 | h1
    · exact ⟨c, h1, hxc⟩
    · obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 h1
      have h2 := geo1d hK hP hh (hq c'.1 c'.2) hx (ho_ovR c'.1 hh hxc)
      rw [GeP.dT_comm, MiP.dT_self] at h2
      exact absurd h2 (Nat.not_lt_zero _)
  · rintro ⟨c, hc, hxc⟩
    exact ⟨c, Finset.mem_union_left _ hc, hxc⟩

theorem st_S (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) {u : Lb (side M h)} (hu : dT (cbL u) q ≤ P.rh (h + 1)) (k k' : ↥J → Bool) :
    S k u = S k' u := by
  refine sw_const (fun k => S k u) (fun k k' c hc => hS.loc k k' c hc u fun z hz => ?_) k k'
  have h2 := geo1d hK hP hh (hq c.1 c.2) hu (ho_ovR c.1 hh hz)
  exact lt_of_le_of_lt (le_max_right _ _) h2

/-- the coarse sites near a block near `q` are out of the range of the regions in `J`. -/
theorem st_Y (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c) {t : ℝ} {s : Sys (Si (side M g.N))} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR t h s K₁ J w Y)
    {x : Si (side M (h + 1))} (hx : dT x q ≤ P.rh (h + 1)) {y₁ : Si (side M h)} (hy : dT y₁ (bl (n := side M h) x) ≤ P.s h + 1) (ω : s.Om) (k k' : ↥J → Bool) : agr (Y ω k) (Y ω k') y₁ := by
  have h1 := sw_const (fun k => ((Y ω k).1 y₁, fun μ => (Y ω k).2 (y₁, μ))) (fun k k' c hc => by
    have hz : ∀ z ∈ ovR h c.1, P.ro h < dT y₁ z := fun z hz => by
      have hz' := pt_ovR hz (z' := pt (n := side M h) z fun _ => 0) (AvP.bl_pt _ _)
      have h2 := geo1d hK hP hh (hq c.1 c.2) hx hz'
      have h3 := GeP.dT_up (n := side M h) x (pt (n := side M h) z fun _ => 0)
      rw [AvP.bl_pt] at h3
      have h4 := GeP.dT_tri (bl (n := side M h) x) y₁ z
      rw [GeP.dT_comm (bl (n := side M h) x) y₁] at h4
      have h5 : 5 * (P.ro h + P.s h + 2) ≤ P.ro (h + 1) := le_max_left _ _
      have h6 := h2.trans_le h3
      have h7 := h4.trans (Nat.add_le_add_right hy _)
      have h8 := h5.trans_lt h6
      by_contra hc'
      have h9 := h7.trans (Nat.add_le_add_left (not_lt.1 hc') _)
      have h10 := Nat.mul_le_mul_left 5 h9
      omega
    obtain ⟨e1, e2⟩ := hY.A1 ω k k' c hc y₁ hz
    exact Prod.ext e1 (funext e2)) k k'
  exact ⟨congrArg Prod.fst h1, fun μ => congrFun (congrArg Prod.snd h1) μ⟩

end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

section
variable {n : ℕ} [NeZero n]

/-- the angle in `(-π, π]`. -/
def rdA (x : ℝ) : ℝ := Complex.arg (Circle.exp x : ℂ)

theorem exp_rdA (x : ℝ) : Circle.exp (rdA x) = Circle.exp x := Circle.exp_arg _

omit [NeZero n] in
theorem lnk_rd (θ : frB n → ℝ) : lnk (fun b => rdA (θ b)) = lnk θ := by
  funext b; unfold lnk; split_ifs
  · exact exp_rdA _
  · rfl

omit [NeZero n] in
theorem lnk_rd_add (θ y : frB n → ℝ) : lnk (fun b => rdA (θ b) + y b) = lnk fun b => θ b + y b := by
  funext b; unfold lnk; split_ifs
  · simp only [Circle.exp_add, exp_rdA]
  · rfl

theorem rel_fib (v : Bo n → Circle) (θ : frB n → ℝ) (b : frB n) : rel (fib v (lnk θ)) b = rdA (θ b) := by
  rw [rel, rdA]
  congr 2
  by_cases h : (off b.1.1 b.1.2 : ℕ) = 4
  · have hr : refB b.1 ∈ fcB n := EnG.refB_mem b.1
    have hf := CrP.fc_face hr
    have hbl : bl (refB b.1).1 = bl b.1.1 := AvP.bl_pt _ _
    rw [ite_eq_left h, AvP.fib_face _ _ h, AvP.fib_face _ _ hf, CrP.setT_lnk, CrP.lnk_free, CrP.lnk_not θ (Or.inr hr), hbl, mul_one]
    show v (bl b.1.1, b.1.2) * _ * _ * (v (bl b.1.1, b.1.2) * (avuC (lnk θ) (bl b.1.1, b.1.2))⁻¹)⁻¹ = _
    exact mul_inv_cancel_comm _ _
  · rw [ite_eq_right h, AvP.fib_in _ _ h, CrP.setT_lnk, CrP.lnk_free]

theorem axY_fib (z : Si (5 * n) → ℂ) (v : Bo n → Circle) (u : Bo (5 * n) → Circle) : (axY (z, fib v u)).2 = fib v u := by
  have h : axgC (fib v u) = fun _ => 1 := funext fun x => by
    unfold axgC axg
    rw [AvP.axial_fib v u]
    exact Circle.coe_injective ((AvP.toC_coe (w := 1) norm_one).trans Circle.coe_one.symm)
  show guC (axgC (fib v u)) (fib v u) = _
  rw [h]; funext b; simp [guC]

theorem extB_loc (y : frB n → ℂ) (b : Bo (5 * n)) (h : ∀ b' : frB n, dT b.1 b'.1.1 ≤ 8 → y b' = 0) : extB y b = 0 := by
  have h1 := TaP.extB_NB (n := n) (s := SysPt Unit) (q := ()) (P := 0) le_rfl (fun _ => y) b fun b' hb' => by
    rw [h b' hb']; exact (Sys.NB.const () (0 : ℂ)).mono (by simp)
  have h2 := h1.norm_le fun i => i.elim
  simpa using h2

theorem two_blocks {b : Bo (5 * n)} {b' : frB n} (h : bl b'.1.1 = bl b.1 ∨ bl b'.1.1 = bl b.1 + ev n b.2) : dT b.1 b'.1.1 ≤ 9 := by
  have h1 := MiP.dT_bl b.1 b'.1.1
  have h2 : dT (bl b.1) (bl b'.1.1) ≤ 1 := by
    rcases h with h | h
    · rw [h, MiP.dT_self]; omega
    · rw [h]; exact MiP.dT_ev1 _ _
  omega

/-- the links of a step read the angles near the bond only. -/
theorem fib_loc {v v' : Bo n → Circle} {θ θ' : frB n → ℝ} {b : Bo (5 * n)} (hv : v (bl b.1, b.2) = v' (bl b.1, b.2)) (h : ∀ b' : frB n, dT b.1 b'.1.1 ≤ 9 → θ b' = θ' b' ∧ |rdA (θ b')| ≤ 1 / 50) :
    fib v (lnk θ) b = fib v' (lnk θ') b := by
  by_cases hb : (off b.1 b.2 : ℕ) = 4
  · apply Circle.coe_injective
    rw [← lnk_rd θ, ← lnk_rd θ', CrP.fib_lnk v _ b hb fun b' hb' => (h b' (two_blocks hb')).2, CrP.fib_lnk v' _ b hb fun b' hb' => by rw [← (h b' (two_blocks hb')).1]; exact (h b' (two_blocks hb')).2, hv]
    have e : extB (fun b => ((rdA (θ b) : ℝ) : ℂ)) b = extB (fun b => ((rdA (θ' b) : ℝ) : ℂ)) b := by
      have h1 := CrP.extB_add (fun b => rdA (θ' b)) (fun b => rdA (θ b) - rdA (θ' b)) b
      simp only [add_sub_cancel] at h1
      rw [h1, extB_loc (fun b => ((rdA (θ b) - rdA (θ' b) : ℝ) : ℂ)) b fun b' hb' => by rw [(h b' (by omega)).1]; simp, add_zero]
    rw [e]
  · rw [AvP.fib_in _ _ hb, AvP.fib_in _ _ hb, CrP.setT_lnk, CrP.setT_lnk]
    unfold lnk
    split_ifs with hf
    · rw [(h ⟨b, hf⟩ (by show dT b.1 b.1 ≤ 9; rw [MiP.dT_self]; omega)).1]
    · rfl

/-- a change of the angles multiplies the links. -/
theorem fib_disp (v : Bo n → Circle) (θ y : frB n → ℝ) (b : Bo (5 * n)) (h : ∀ b' : frB n, dT b.1 b'.1.1 ≤ 9 → |rdA (θ b')| ≤ 1 / 100 ∧ |y b'| ≤ 1 / 100) :
    fib v (lnk fun b => θ b + y b) b = fib v (lnk θ) b * Circle.exp (extB (fun b => (y b : ℂ)) b).re := by
  rw [← lnk_rd_add, ← lnk_rd θ]
  obtain ⟨h1, h2⟩ := effLin n v (fun b => rdA (θ b)) y
  by_cases hb : (off b.1 b.2 : ℕ) = 4
  · exact h2 (bl b.1, b.2) (fun b' hb' => h b' (two_blocks hb')) b rfl hb
  · exact h1 b hb

end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

/-- the laws of the centre with the constant `Cc` for the bound of its angles. -/
def CenB [LamR] (δ Mc : ℝ) (k : MinC) (C : ℝ) : Prop := ∀ (M N h s : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (c₇ : ℝ), p.CenOK δ Mc k h s c₇ →
  (∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)), (∀ y₀, p.Rgl h s c₇ (gY lam y) y₀ ↔ p.Rgl h s c₇ y y₀) ∧ (∀ x, p.zc h s c₇ (gY lam y) x = (lam (bl (n := side M h) x) : ℂ) * p.zc h s c₇ y x) ∧ ∀ b, p.tc h s c₇ (gY lam y) b = p.tc h s c₇ y b) ∧
  (∀ (y y' : Yy (side M h)) (y₀ : Si (side M h)), (∀ x, NewLeanP5.dT x y₀ ≤ s → y.1 x = y'.1 x) → (∀ b : Bo (side M h), NewLeanP5.dT b.1 y₀ ≤ s → NewLeanP5.dT (b.1 + ev _ b.2) y₀ ≤ s → y.2 b = y'.2 b) →
    (p.Rgl h s c₇ y y₀ ↔ p.Rgl h s c₇ y' y₀) ∧ (∀ x, bl (n := side M h) x = y₀ → p.zc h s c₇ y x = p.zc h s c₇ y' x) ∧ ∀ b : frB (side M h), bl b.1.1 = y₀ → p.tc h s c₇ y b = p.tc h s c₇ y' b) ∧
  (∀ x, Measurable fun y => p.zc h s c₇ y x) ∧ (∀ b, Measurable fun y => p.tc h s c₇ y b) ∧ (∀ y₀, MeasurableSet {y | p.Rgl h s c₇ y y₀}) ∧
  ∀ y b, |p.tc h s c₇ y b| ≤ C * c₇

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the numbers that must be small in one step. -/
structure Num [LamR] (P : RPar g) (A : RBase) (K cR Cc : ℝ) (h : ℕ) : Prop where
  K1 : 1 ≤ K
  good : P.Good A K cR 1
  hh : h < g.N
  rh100 : 100 ≤ P.rh (h + 1)
  c7 : P.c₇ ≤ A.k.c₂
  c7p : 0 < P.c₇
  c7' : Cc * P.c₇ ≤ 1 / 400
  xh : P.p.xh 0 ≤ A.k.c₂
  ep : P.p.ek h * (K ^ 2 * P.pk (h + 1)) ≤ 1 / 2000

variable [LamR]
variable {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ}

theorem pow_xh (H : Num P A K cR Cc h) {i : ℕ} : P.p.x₀ * 5 ^ (g.N - i) ≤ A.k.c₂ :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) H.good.x_pos.le).trans H.xh

theorem s_side (H : Num P A K cR Cc h) : 4 * P.s h + 4 ≤ side M h ∧ 1 ≤ P.s h ∧ P.s h + 6 = P.rh (h + 1) / 10 := by
  have h1 := (H.good.side_le (h + 1) H.hh).2
  have h2 : side M (h + 1) = 5 * side M h := rfl
  have h3 := H.good.s_eq h
  have h4 := H.rh100
  omega

theorem cenOK (H : Num P A K cR Cc h) : P.p.CenOK A.δ A.Mc A.k h (P.s h) P.c₇ where
  hδ := H.good.hδ
  hMc := H.good.hMc
  hc₀ := H.good.hc₀
  e_pos := H.good.e_pos
  x_nonneg := H.good.x_pos.le
  x_le := pow_xh H
  div := H.good.div
  s_pos := (s_side H).2.1
  s_le := (s_side H).1
  c_pos := H.c7p
  c_le := H.c7

/-- the raw angles of a step. -/
def raw (P : RPar g) (h : ℕ) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) (b : frB (side M h)) : ℝ :=
  if b.1.1 ∈ HO σ h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * l (Sum.inr b)

theorem cn_snd (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) : (P.cn h σ y w l).2 = fib y.2 (lnk (raw P h σ y w l)) := rfl
theorem cn_fst (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) (x : Si (side M (h + 1))) : (P.cn h σ y w l).1 x =
    if x ∈ HO σ h then (w h).1 x else P.p.zc h (P.s h) P.c₇ y x + ((l (Sum.inl (x, 0)) : ℂ) + Complex.I * (l (Sum.inl (x, 1)) : ℂ)) := rfl

theorem ek_pos (H : Num P A K cR Cc h) : 0 < P.p.ek h := by unfold Par.ek; have := H.good.e_pos; positivity
theorem pk_nn (i : ℕ) : 0 ≤ P.pk i := by unfold RPar.pk; positivity

/-- the raw angles near a site that is near the live set are small. -/
theorem raw_small (H : Num P A K cR Cc h) (hC : CenB A.δ A.Mc A.k Cc) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {l : Lb (side M h) → ℝ}
    (hl : ∀ u, |l u| ≤ 2 * (K ^ 2 * P.pk (h + 1))) {q : Si (side M (h + 1))} (hq : ∃ z, z ∉ HO σ h ∧ dT q z ≤ P.rh (h + 1)) (b : frB (side M h)) (hb : dT b.1.1 q ≤ P.rh (h + 1)) : |rdA (raw P h σ y w l b)| ≤ 1 / 100 := by
  have hC1 := (hC M g.N h (P.s h) H.hh P.p P.c₇ (cenOK H)).2.2.2.2.2 y b
  have he := ek_pos H
  have h7 := H.c7'
  have hep := H.ep
  unfold raw
  split_ifs with hx
  · obtain ⟨z, hz, hqz⟩ := hq
    have hd : dT b.1.1 z ≤ 2 * P.rh (h + 1) := (GeP.dT_tri _ q _).trans ((Nat.add_le_add hb hqz).trans (le_of_eq (two_mul _).symm))
    have hrh1 : ∀ i, 25 ≤ P.rh i := fun i => by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [H.good.rh_zero.1]; exact GeP.rh_ge H.K1 H.good le_rfl (by have := H.hh; omega)
      · have h1 : 25 ≤ P.rh 1 := GeP.rh_ge H.K1 H.good le_rfl (by have := H.hh; omega)
        exact h1.trans (monotone_nat_of_le_succ H.good.rh_mono hi)
    have hl2 : b.1.1 ∉ layA σ h 2 := (geoDist M κ g P.rh H.good.pav H.good.rh_mono hrh1 σ hσ h H.hh).2.2.2.2.2.2.1 b.1.1 hx z hz hd
    obtain ⟨n, hn⟩ : ∃ n, g.N - h = n + 1 := ⟨g.N - h - 1, by have := H.hh; omega⟩
    rw [hn] at hOK
    have h1 := (hOK.1 b.1.1 hx hl2).2.2 b rfl
    have h2 : rel (n := side M h) (axY (n := side M h) (P.cn h σ y w 0)).2 b = rdA (raw P h σ y w 0 b) := by
      have h3 : (axY (n := side M h) (P.cn h σ y w 0)).2 = fib y.2 (lnk (raw P h σ y w 0)) := axY_fib _ _ _
      rw [h3, rel_fib]
    rw [h2] at h1
    unfold raw at h1
    rw [ite_eq_left hx] at h1
    have h4 : P.p.eh (h + 1) = P.p.ek h := rfl
    rw [h4] at h1
    have h5 := abs_sub_abs_le_abs_sub (rdA ((w h).2 b)) (P.p.tc h (P.s h) P.c₇ y b)
    linarith
  · have h1 : |P.p.ek h * l (Sum.inr b)| ≤ 1 / 1000 := by
      rw [abs_mul, abs_of_pos he]
      refine le_trans (mul_le_mul_of_nonneg_left (hl _) he.le) ?_
      have : P.p.ek h * (2 * (K ^ 2 * P.pk (h + 1))) = 2 * (P.p.ek h * (K ^ 2 * P.pk (h + 1))) := by ring
      rw [this]; linarith
    have h2 := abs_add_le (P.p.tc h (P.s h) P.c₇ y b) (P.p.ek h * l (Sum.inr b))
    have h3 : |P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * l (Sum.inr b)| ≤ 1 / 100 := by linarith
    rw [rdA, arg_exp (by linarith)]
    exact h3
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} {K₁ J : Fam g} {q : Si (side M (h + 1))}

theorem stK_off (K₁ J : Fam g) : stK K₁ J (fun _ => false) = K₁ := by
  unfold stK; simp

theorem PP_eq (H : Num P A K cR Cc h) : P.PP h = 9 / 8 * (K ^ 2 * P.pk (h + 1)) := by unfold RPar.PP; rw [H.good.P1_eq]

theorem lab_le (H : Num P A K cR Cc h) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) (k : ↥J → Bool) (u : Lb (side M h)) : |S k u + η u| ≤ 2 * (K ^ 2 * P.pk (h + 1)) := by
  have h1 := hS.le k u
  have h2 := hη u
  rw [PP_eq H] at h2
  have h3 : 0 ≤ K ^ 2 * P.pk (h + 1) := mul_nonneg (sq_nonneg _) (pk_nn _)
  have h4 := abs_add_le (S k u) (η u)
  linarith

/-- the configurations of a step near `q` do not depend on the states of the regions in `J`. -/
theorem st_step (H : Num P A K cR Cc h) (hC : CenB A.δ A.Mc A.k Cc) (hF : IsFam g (K₁ ∪ J)) (hlive : ∃ y, y ∉ HO K₁ h ∧ dT q y ≤ P.rh (h + 1)) (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c) {t : ℝ} {s : Sys (Si (side M g.N))} {w : Wd M}
    {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR t h s K₁ J w Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) (ω : s.Om) (k : ↥J → Bool) :
    (∀ x, dT x q ≤ P.rh (h + 1) → (P.stepY h K₁ J w Y S ω k η).1 x = (P.stepY h K₁ J w Y S ω (fun _ => false) η).1 x) ∧
      ∀ b : Bo (side M (h + 1)), dT b.1 q ≤ P.rh (h + 1) / 4 → (P.stepY h K₁ J w Y S ω k η).2 b = (P.stepY h K₁ J w Y S ω (fun _ => false) η).2 b := by
  have hh := H.hh
  have hcen := fun x (hx : dT x q ≤ P.rh (h + 1)) => (hC M g.N h (P.s h) hh P.p P.c₇ (cenOK H)).2.1 (Y ω k) (Y ω fun _ => false) (bl (n := side M h) x)
    (fun y₁ hy₁ => (st_Y H.K1 H.good hh hq hY hx (hy₁.trans (Nat.le_succ _)) ω k _).1) (fun b hb _ => (st_Y H.K1 H.good hh hq hY hx (hb.trans (Nat.le_succ _)) ω k _).2 b.2)
  have hHO : ∀ x, dT x q ≤ P.rh (h + 1) → (x ∈ HO (stK K₁ J k) h ↔ x ∈ HO (stK K₁ J fun _ => false) h) := fun x hx => by
    rw [st_HO H.K1 H.good hh hF hq hx k, st_HO H.K1 H.good hh hF hq hx]
  refine ⟨fun x hx => ?_, fun b hb => ?_⟩
  · unfold RPar.stepY
    rw [cn_fst, cn_fst, (hcen x hx).2.1 x rfl, st_S H.K1 H.good hh hq hS (u := Sum.inl (x, 0)) hx k (fun _ => false), st_S H.K1 H.good hh hq hS (u := Sum.inl (x, 1)) hx k (fun _ => false)]
    by_cases hx1 : x ∈ HO (stK K₁ J fun _ => false) h
    · rw [ite_eq_left hx1, ite_eq_left ((hHO x hx).2 hx1)]
    · rw [ite_eq_right hx1, ite_eq_right fun h' => hx1 ((hHO x hx).1 h')]
  · have hrh := H.rh100
    have hb' : dT b.1 q ≤ P.rh (h + 1) := hb.trans (Nat.div_le_self _ _)
    unfold RPar.stepY
    rw [cn_snd, cn_snd]
    refine fib_loc (n := side M h) ((st_Y H.K1 H.good hh hq hY hb' (y₁ := bl (n := side M h) b.1) (by rw [MiP.dT_self]; exact Nat.zero_le _) ω k _).2 b.2) fun b' hb1 => ?_
    have hb2 : dT b'.1.1 q ≤ P.rh (h + 1) := by
      have h1 := GeP.dT_tri b'.1.1 b.1 q
      have h2 : dT b'.1.1 b.1 ≤ 9 := (le_of_eq (MiP.dT_comm _ _)).trans hb1
      exact h1.trans ((Nat.add_le_add h2 hb).trans (by omega))
    have e : raw P h (stK K₁ J k) (Y ω k) w (fun u => S k u + η u) b' = raw P h (stK K₁ J fun _ => false) (Y ω fun _ => false) w (fun u => S (fun _ => false) u + η u) b' := by
      unfold raw
      simp only
      rw [(hcen b'.1.1 hb2).2.2 b' rfl, st_S H.K1 H.good hh hq hS (u := Sum.inr b') hb2 k (fun _ => false)]
      by_cases hx1 : b'.1.1 ∈ HO (stK K₁ J fun _ => false) h
      · exact (ite_eq_left ((hHO _ hb2).2 hx1)).trans (ite_eq_left hx1).symm
      · exact (ite_eq_right fun h' => hx1 ((hHO _ hb2).1 h')).trans (ite_eq_right hx1).symm
    refine ⟨e, ?_⟩
    rw [e]
    refine (raw_small H hC (by rw [stK_off]; exact SbP.isFam_sub hF Finset.subset_union_left) (hY.A4 ω _) (lab_le H hS hη _) (by rw [stK_off]; exact hlive) b' hb2).trans (by norm_num)

theorem st_cL (H : Num P A K cR Cc h) (hC : CenB A.δ A.Mc A.k Cc) (hF : IsFam g (K₁ ∪ J)) (hlive : ∃ y, y ∉ HO K₁ h ∧ dT q y ≤ P.rh (h + 1)) (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c) {t : ℝ} {s : Sys (Si (side M g.N))} {w : Wd M}
    {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR t h s K₁ J w Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) (ω : s.Om) (k : ↥J → Bool) :
    P.cL h (P.stepY h K₁ J w Y S ω k η) q = P.cL h (P.stepY h K₁ J w Y S ω (fun _ => false) η) q := by
  obtain ⟨h1, h2⟩ := st_step H hC hF hlive hq hY hS hη ω k
  have h3 := (H.good.side_le (h + 1) H.hh).2
  have h4 := H.rh100
  obtain ⟨e1, e2⟩ := CeP.D_loc P.p (s := P.rh (h + 1) / 4) (by omega) (by omega) (y := P.stepY h K₁ J w Y S ω k η) (y' := P.stepY h K₁ J w Y S ω (fun _ => false) η) (y₀ := q)
    (fun x hx => h1 x (hx.trans (Nat.div_le_self _ _))) (fun b hb _ => h2 b hb)
  show solv _ _ _ _ _ _ _ = solv _ _ _ _ _ _ _
  rw [e1, e2]
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

/-- the live labels only. -/
def lvL {n : ℕ} (H : Finset (Si (5 * n))) : (Lb n → ℂ) →ₗ[ℂ] (Lb n → ℂ) where
  toFun v := fun u => if cbL u ∈ H then 0 else v u
  map_add' v v' := by funext u; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- multiplication by a function. -/
def dgL {E : Type} (c : E → ℂ) : (E → ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun f := fun x => c x * f x
  map_add' f f' := by funext x; simp only [Pi.add_apply]; ring
  map_smul' a f := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

section
variable {M N i : ℕ} [NeZero M]

theorem Qb_im (hi : i ≤ N) {α : Bf M N} (hα : ∀ b, (α b).im = 0) (b : Bo (side M i)) : (((Qb N i α b).re : ℝ) : ℂ) = Qb N i α b := by
  have h := congrFun (MiP.Qb_cj hi α) b
  have h1 : MiP.cj α = α := funext fun b => Complex.conj_eq_iff_im.2 (hα b)
  rw [h1] at h
  exact (Complex.conj_eq_iff_re.1 h.symm)

/-- the curvature of the averages from the curvature near the site. -/
theorem cur_near (hi : i ≤ N) {α : Bf M N} {T : ℝ} (r : Pl (side M i)) (h : ∀ p : Pl (side M N), dT (prj N i p.1) r.1 ≤ 3 → ‖cur α p‖ ≤ T) : ‖cur (Qb N i α) r‖ ≤ 5 ^ (N - i) * T := by
  obtain ⟨x₀, hx₀⟩ := MiP.fib_ne (M := M) hi r.1
  have h1 := LeP.curQ_NB (s := SysPt (Si (side M N))) hi (α := fun _ => α) (x₀ := x₀) (D := 3 * 5 ^ (N - i)) (K := T) (fun z d hz => TaP.nb_pt _ (h (z, d) (by
      have h2 := TaP.dT_prj_low hi x₀ z
      rw [hx₀] at h2
      show dT (prj N i z) r.1 ≤ 3
      rw [MiP.dT_comm]
      by_contra hc
      have h3 : 5 ^ (N - i) * 4 ≤ 5 ^ (N - i) * dT r.1 (prj N i z) := Nat.mul_le_mul_left _ (not_le.1 hc)
      omega))) r.1 (fun x hx => by
        have h2 := MiP.dT_fib hi (x := x₀) (MiP.mem_fib.1 hx |>.trans hx₀.symm)
        omega) r.2
  exact h1.norm_le fun i => i.elim
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} {K₁ J : Fam g} {q : Si (side M (h + 1))}

theorem ep_ek (H : Num P A K cR Cc h) : (1 / 5 : ℝ) ^ (g.N - (h + 1)) * P.p.ek h = P.p.ep h := by
  have h1 := TaP.ep_size (h := h) P.p H.good.e_pos (1 / 2)
  have h2 := ek_pos H
  rw [← mul_one ((1 / 5 : ℝ) ^ (g.N - (h + 1)))]
  have h3 : P.p.ep h * (1 / P.p.ek h) = (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num]; convert h1 using 2; norm_num
  rw [← h3]; field_simp

/-- the phase between the reference and the configurations of a step. -/
def muR {n : ℕ} (lam : Si n → ℝ) (gam : Si n → Circle) (x : Si n) : Circle := Circle.exp (-lam x) * gam x

theorem cuR_le (H : Num P A K cR Cc h) {F : FF M g.N} {T : ℝ} {r : Pl (side M (h + 1))} (hcur : ‖cur (Qb g.N (h + 1) F.α) r‖ ≤ 5 ^ (g.N - (h + 1)) * (T * (1 / 25 : ℝ) ^ (g.N - (h + 1)))) {E : Bo (side M (h + 1)) → ℝ} {B : ℝ}
    (hx : ∀ b, |E b| ≤ 6 * B) : |cuR (fun b => 5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b).re + E b) r| ≤ T + 24 * B := by
  have h25 : (5 : ℝ) ^ (g.N - (h + 1)) * (5 ^ (g.N - (h + 1)) * (1 / 25 : ℝ) ^ (g.N - (h + 1))) = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h1 : |5 ^ (g.N - (h + 1)) * (cur (Qb g.N (h + 1) F.α) r).re| ≤ T := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (5 : ℝ) ^ (g.N - (h + 1)) * (5 ^ (g.N - (h + 1)) * (T * (1 / 25 : ℝ) ^ (g.N - (h + 1)))) := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hcur) (by positivity)
      _ = T * ((5 : ℝ) ^ (g.N - (h + 1)) * (5 ^ (g.N - (h + 1)) * (1 / 25 : ℝ) ^ (g.N - (h + 1)))) := by ring
      _ = T := by rw [h25, mul_one]
  have e : cuR (fun b => 5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b).re + E b) r = 5 ^ (g.N - (h + 1)) * (cur (Qb g.N (h + 1) F.α) r).re + cuR E r := by
    unfold cuR cur; simp only [Complex.sub_re, Complex.add_re]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  unfold cuR
  have a1 := hx (r.1, r.2.1.1)
  have a2 := hx (r.1 + ev _ r.2.1.1, r.2.1.2)
  have a3 := hx (r.1 + ev _ r.2.1.2, r.2.1.1)
  have a4 := hx (r.1, r.2.1.2)
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- **the configurations of a step near a reference of the step without labels.** -/
theorem step_near (H : Num P A K cR Cc h) (hC : CenB A.δ A.Mc A.k Cc) (hF : IsFam g (K₁ ∪ J)) (hlive : ∃ y, y ∉ HO K₁ h ∧ dT q y ≤ P.rh (h + 1)) {t : ℝ} {s : Sys (Si (side M g.N))} {w : Wd M}
    {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR t h s K₁ J w Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) (ω : s.Om)
    {F : FF M g.N} {lam : Si (side M (h + 1)) → ℝ} {gam : Si (side M (h + 1)) → Circle} (hR : P.IsRef (h + 1) F (gY gam (P.stepY h K₁ J w Y S ω (fun _ => false) fun _ => 0)) lam q (P.rh (h + 1))) {T : ℝ}
    (hcur : ∀ p : Pl (side M g.N), dT (prj g.N (h + 1) p.1) q ≤ P.rh (h + 1) / 2 → ‖cur F.α p‖ ≤ T * (1 / 25 : ℝ) ^ (g.N - (h + 1))) :
    ∃ A₀, Near P.p (P.rh (h + 1) / 4) q F (dgL (fun x => (muR lam gam x : ℂ)) ∘ₗ TaP.dsZL (n := side M h) (P.p.ep h) ∘ₗ lvL (HO K₁ h)) (TaP.dsBL (n := side M h) (P.p.ep h) ∘ₗ lvL (HO K₁ h)) (T + 24 * (P.p.ek h * P.PP h)) η
      (P.stepY h K₁ J w Y S ω (fun _ => false) η) (muR lam gam) A₀ := by
  have hrh := H.rh100
  have he := ek_pos H
  have h40 : ∀ {x : Si (side M (h + 1))}, dT x q ≤ P.rh (h + 1) / 4 → dT x q ≤ P.rh (h + 1) := fun hx => hx.trans (Nat.div_le_self _ _)
  have hσ : stK K₁ J (fun _ => false) = K₁ := stK_off K₁ J
  have hPP : 0 ≤ P.PP h := (abs_nonneg _).trans (hη (Sum.inl (0, 0)))
  have hePP : P.p.ek h * P.PP h ≤ 1 / 100 := by rw [PP_eq H]; have := H.ep; linarith
  set y : frB (side M h) → ℝ := fun b => P.p.ek h * (if b.1.1 ∈ HO K₁ h then 0 else η (Sum.inr b)) with hy
  have hyB : ∀ b, |y b| ≤ P.p.ek h * P.PP h := fun b => by
    rw [hy]; simp only [abs_mul, abs_of_pos he]
    refine mul_le_mul_of_nonneg_left ?_ he.le
    split_ifs
    · rw [abs_zero]; exact hPP
    · exact hη _
  set E : Bo (side M (h + 1)) → ℝ := fun b => (extB (n := side M h) (fun b => (y b : ℂ)) b).re with hE
  refine ⟨fun b => 5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b).re + E b, fun x hx => ?_, fun b hb hb' => ⟨?_, ?_⟩, fun r hr => ?_⟩
  · rw [hR.z x (h40 hx)]
    have e1 : (P.stepY h K₁ J w Y S ω (fun _ => false) η).1 x = (P.stepY h K₁ J w Y S ω (fun _ => false) fun _ => 0).1 x + (if x ∈ HO K₁ h then 0 else ((η (Sum.inl (x, 0)) : ℂ) + Complex.I * (η (Sum.inl (x, 1)) : ℂ))) := by
      unfold RPar.stepY
      rw [cn_fst, cn_fst, hσ]
      split_ifs
      · rw [add_zero]
      · push_cast; ring
    have e2 : ((muR lam gam x : Circle) : ℂ) = Complex.exp (-Complex.I * lam x) * gam x := by
      unfold muR; rw [Circle.coe_mul, Circle.coe_exp]; congr 2; push_cast; ring
    have e3 : (dgL (fun x => (muR lam gam x : ℂ)) ∘ₗ TaP.dsZL (n := side M h) (P.p.ep h) ∘ₗ lvL (HO K₁ h)) (fun u => (η u : ℂ)) x =
        (muR lam gam x : ℂ) * ((P.p.eps (h + 1) : ℂ) * (if x ∈ HO K₁ h then 0 else ((η (Sum.inl (x, 0)) : ℂ) + Complex.I * (η (Sum.inl (x, 1)) : ℂ)))) := by
      show (muR lam gam x : ℂ) * ((P.p.ep h : ℂ) * ((if x ∈ HO K₁ h then 0 else (η (Sum.inl (x, 0)) : ℂ)) + Complex.I * (if x ∈ HO K₁ h then 0 else (η (Sum.inl (x, 1)) : ℂ)))) = _
      have : P.p.ep h = P.p.eps (h + 1) := rfl
      rw [this]
      split_ifs <;> simp
    rw [e3, e1, e2]
    show _ = _ * _ * ((gam x : ℂ) * _) + _
    ring
  · have e1 : (P.stepY h K₁ J w Y S ω (fun _ => false) η).2 b = (P.stepY h K₁ J w Y S ω (fun _ => false) fun _ => 0).2 b * Circle.exp (E b) := by
      unfold RPar.stepY
      rw [cn_snd, cn_snd, hσ]
      have e2 : raw P h K₁ (Y ω fun _ => false) w (fun u => S (fun _ => false) u + η u) = fun b => raw P h K₁ (Y ω fun _ => false) w (fun u => S (fun _ => false) u + 0) b + y b := by
        funext b
        rw [hy]; unfold raw
        by_cases hx : b.1.1 ∈ HO K₁ h
        · simp only [ite_eq_left hx, mul_zero, add_zero]
        · simp only [ite_eq_right hx, add_zero]; ring
      rw [e2]
      refine fib_disp (n := side M h) _ _ _ _ fun b' hb1 => ⟨?_, (hyB b').trans hePP⟩
      have hb2 : dT b'.1.1 q ≤ P.rh (h + 1) := by
        have h1 := GeP.dT_tri b'.1.1 b.1 q
        have h2 : dT b'.1.1 b.1 ≤ 9 := (le_of_eq (MiP.dT_comm _ _)).trans hb1
        exact h1.trans ((Nat.add_le_add h2 hb).trans (by omega))
      refine raw_small H hC (SbP.isFam_sub hF Finset.subset_union_left) (by rw [← hσ]; exact hY.A4 ω _) (fun u => ?_) hlive b' hb2
      have := lab_le H hS (η := fun _ => 0) (fun u => by rw [abs_zero]; exact hPP) (fun _ => false) u
      exact this
    have hu := hR.u b (h40 hb) (h40 hb')
    apply Circle.coe_injective
    unfold guC
    rw [e1, Circle.exp_add, Circle.coe_mul (Circle.exp (5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b).re)), Circle.coe_exp]
    have e3 : ((5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b).re : ℝ) : ℂ) * Complex.I = Complex.I * (5 ^ (g.N - (h + 1)) * Qb g.N (h + 1) F.α b) := by
      push_cast; rw [Qb_im H.hh hR.real.2]; ring
    rw [e3, hu]
    unfold muR
    simp only [Circle.coe_mul, Circle.coe_inv, mul_inv, ← Circle.exp_neg, neg_neg]
    rw [Circle.coe_exp (-lam b.1), Circle.coe_exp (lam (b.1 + ev _ b.2))]
    show _ = Complex.exp _ * (((gam b.1 * _ * (gam (b.1 + ev _ b.2))⁻¹ : Circle)) : ℂ) * _ * _
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv]
    push_cast
    rw [show -(lam b.1 : ℂ) * Complex.I = -Complex.I * lam b.1 by ring, show (lam (b.1 + ev _ b.2) : ℂ) * Complex.I = Complex.I * lam (b.1 + ev _ b.2) by ring]
    ring
  · have e4 : ∀ b : Bo (5 * side M h), ((extB (fun b => (y b : ℂ)) b).re : ℂ) = (P.p.ek h : ℂ) * extB (fun b' => lvL (n := side M h) (HO K₁ h) (fun u => (η u : ℂ)) (Sum.inr b')) b := fun b => by
      rw [CrP.extB_re, ← TaP.extB_smul]
      congr 1; funext b'
      by_cases hx : b'.1.1 ∈ HO K₁ h
      · have l1 : lvL (n := side M h) (HO K₁ h) (fun u => (η u : ℂ)) (Sum.inr b') = 0 := ite_eq_left hx
        have l2 : y b' = P.p.ek h * 0 := congrArg (P.p.ek h * ·) (ite_eq_left hx)
        rw [l1, l2]; simp
      · have l1 : lvL (n := side M h) (HO K₁ h) (fun u => (η u : ℂ)) (Sum.inr b') = (η (Sum.inr b') : ℂ) := ite_eq_right hx
        have l2 : y b' = P.p.ek h * η (Sum.inr b') := congrArg (P.p.ek h * ·) (ite_eq_right hx)
        rw [l1, l2]; push_cast; ring
    set X : ℂ := extB (n := side M h) (fun b' => lvL (n := side M h) (HO K₁ h) (fun u => (η u : ℂ)) (Sum.inr b')) b with hX
    have k1 : ((E b : ℝ) : ℂ) = (P.p.ek h : ℂ) * X := e4 b
    have k2 := Qb_im H.hh hR.real.2 b
    have k3 : (((1 / 5 : ℝ) ^ (g.N - (h + 1)) * 5 ^ (g.N - (h + 1)) : ℝ) : ℂ) = 1 := by rw [TaP.pow_cancel, Complex.ofReal_one]
    show _ = Qb g.N (h + 1) F.α b + (P.p.ep h : ℂ) * X
    rw [← ep_ek H]
    simp only [Complex.ofReal_mul, Complex.ofReal_add] at k3 ⊢
    rw [k1, k2]
    linear_combination Qb g.N (h + 1) F.α b * k3
  · refine cuR_le H (cur_near H.hh r fun p hp => ?_) (fun b => (Complex.abs_re_le_norm _).trans ((flucCoord (side M h)).2.2.1 (fun b => (y b : ℂ)) _ (fun b => by rw [Complex.norm_real]; exact hyB b) b))
    refine hcur p ?_
    have h1 := hr 0 0
    simp only [Fin.val_zero, zero_smul, add_zero] at h1
    exact (GeP.dT_tri _ r.1 _).trans ((Nat.add_le_add hp h1).trans (by omega))
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

theorem NB_conj {Q : Type} {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : s.NB q (fun ω => (starRingEnd ℂ) (F ω)) B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  exact ⟨fun T ω => (starRingEnd ℂ) (f T ω), b, fun T => ⟨(h1 T).1, fun ω ω' hω => congrArg (starRingEnd ℂ) ((h1 T).2 ω ω' hω)⟩, fun T ω => by rw [RCLike.norm_conj]; exact h2 T ω, fun ω => (congrArg (starRingEnd ℂ) (h3 ω)).trans (map_sum _ _ _), h4⟩

/-- the real part keeps the bound. -/
theorem NB_re {Q : Type} {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : s.NB q (fun ω => (((F ω).re : ℝ) : ℂ)) B := by
  refine (((h.add (NB_conj h)).const_mul (1 / 2 : ℂ)).congr fun ω => ?_).mono (le_of_eq ?_)
  · rw [Complex.add_conj]; push_cast; ring
  · have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; ring

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} {K₁ J : Fam g} {q : Si (side M (h + 1))}

/-- **the size of the displacement** of the data by live labels, with phases that depend on the parameters. -/
theorem disp_bd (H : Num P A K cR Cc h) (Hs : Finset (Si (side M (h + 1)))) {s : Sys (Si (side M g.N))} {mu : s.Om → Si (side M (h + 1)) → ℂ} (hmu : ∀ x, s.NB x (fun ω => mu ω (prj g.N (h + 1) x)) 2) {ρ gL τ : ℝ} (hρ : 0 < ρ) (hg : 0 ≤ gL) (hg1 : gL ≤ 1)
    (hτ : 2 * (12 * 3 ^ 9 * ρ) ≤ τ) :
    let w := TaP.lbW (M := M) (N := g.N) (i := h + 1) H.hh (fun u : Lb (side M h) => cbL u) gL hg
    DBd g.N (h + 1) (s.prod w.discs) (fun v => (dgL (mu (fstO v)) ∘ₗ TaP.dsZL (n := side M h) (P.p.ep h) ∘ₗ lvL Hs) (discV w (2 * ρ / P.p.ek h) v))
      (fun v => (dgL (fun x => (starRingEnd ℂ) (mu (fstO v) x)) ∘ₗ TaP.dsZL' (n := side M h) (P.p.ep h) ∘ₗ lvL Hs) (discV w (2 * ρ / P.p.ek h) v))
      (fun v => (TaP.dsBL (n := side M h) (P.p.ep h) ∘ₗ lvL Hs) (discV w (2 * ρ / P.p.ek h) v)) τ := by
  intro w
  have hD := TaP.dbd_step (h := h) P.p H.good.e_pos H.hh hρ hg hg1 (le_refl (12 * 3 ^ 9 * ρ))
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  let φ : ∀ u : Lb (side M h), w.discs.D u → w.discs.D u := fun u t => if cbL (n := side M h) u ∈ Hs then (⟨0, by simp⟩ : Disc) else t
  have hφ : ∀ v : (s.prod w.discs).Om, lvL (n := side M h) Hs (discV w (2 * ρ / P.p.ek h) v) = fun u => ((2 * ρ / P.p.ek h : ℝ) : ℂ) * (show Disc from φ u (sndO v u)).1 := fun v => by
    funext u
    by_cases hu : cbL (n := side M h) u ∈ Hs
    · have e : φ u (sndO v u) = (⟨0, by simp⟩ : Disc) := ite_eq_left hu
      have e0 : lvL (n := side M h) Hs (discV w (2 * ρ / P.p.ek h) v) u = 0 := ite_eq_left hu
      rw [e0, e]; exact (mul_zero _).symm
    · have e : φ u (sndO v u) = sndO v u := ite_eq_right hu
      have e0 : lvL (n := side M h) Hs (discV w (2 * ρ / P.p.ek h) v) u = discV w (2 * ρ / P.p.ek h) v u := ite_eq_right hu
      rw [e0, e]; rfl
  have hfin : 2 * (12 * 3 ^ 9 * ρ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hτ h5.le
  refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
  · refine (((NeP.fst_NB (s' := w.discs) (hmu x)).mul (NeP.snd_NB (s := s) (TaP.NB_sub (hD.ζ_le x) φ))).congr fun v => ?_).mono hfin
    show mu (fstO v) _ * TaP.dsZL (n := side M h) (P.p.ep h) (lvL (n := side M h) Hs (discV w (2 * ρ / P.p.ek h) v)) _ = _
    rw [hφ]
  · refine (((NeP.fst_NB (s' := w.discs) (NB_conj (hmu x))).mul (NeP.snd_NB (s := s) (TaP.NB_sub (hD.ζ'_le x) φ))).congr fun v => ?_).mono hfin
    show (starRingEnd ℂ) (mu (fstO v) _) * TaP.dsZL' (n := side M h) (P.p.ep h) (lvL (n := side M h) Hs (discV w (2 * ρ / P.p.ek h) v)) _ = _
    rw [hφ]
  · refine ((NeP.snd_NB (s := s) (TaP.NB_sub (hD.a_le x μ) φ)).congr fun v => ?_).mono (le_trans ?_ hfin)
    · show TaP.dsBL (n := side M h) (P.p.ep h) (lvL (n := side M h) Hs (discV w (2 * ρ / P.p.ek h) v)) _ = _
      rw [hφ]
    · have : 0 ≤ 12 * 3 ^ 9 * ρ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
      linarith

theorem dpS_free (H : Num P A K cR Cc h) (hF : IsFam g K₁) (hlive : ∃ y, y ∉ HO K₁ h ∧ dT q y ≤ P.rh (h + 1)) {x : Si (side M (h + 1))} (hx : dT x q ≤ P.rh (h + 1)) : x ∉ dpS K₁ (h + 1) := by
  obtain ⟨z, hz, hqz⟩ := hlive
  have hrh := H.rh100
  have hrh1 : ∀ i, 25 ≤ P.rh i := fun i => by
    have h1 : 25 ≤ P.rh 1 := GeP.rh_ge H.K1 H.good le_rfl (by have := H.hh; omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [H.good.rh_zero.1]; exact h1
    · exact h1.trans (monotone_nat_of_le_succ H.good.rh_mono hi)
  have hG := geoDist M κ g P.rh H.good.pav H.good.rh_mono hrh1 K₁ hF
  have hz1 := (hG h H.hh).2.2.2.1 z hz
  have e : dpS K₁ (h + 1) = if h + 1 < g.N then deepS K₁ (h + 1) else layA K₁ h 1 := rfl
  rw [e]
  split_ifs with hN
  · intro hx1
    have hq1 : q ∉ RR K₁ (h + 1) := fun hq1 => by
      have h1 := hz1.1 q hq1
      rw [GeP.dT_comm] at h1
      omega
    have h2 := (hG (h + 1) hN).2.2.2.2.1 q hq1 x hx1
    rw [GeP.dT_comm] at h2
    omega
  · intro hx1
    have h2 := hz1.2 1 (by norm_num) x hx1
    have h3 := GeP.dT_tri x q z
    rw [GeP.dT_comm x z] at h3
    have h4 := h2.trans_le (h3.trans (Nat.add_le_add hx hqz))
    omega
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

/-- the conclusion of `foldTay` for the constant `C₁`. -/
def FoldT [LamR] (δ Mc gM : ℝ) (k : MinC) (C₁ : ℝ) : Prop :=
    ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - i) ≤ k.c₂ →
    ∀ (gf cf B : ℝ) (f : Si (side M i) → FF M N → ℂ), 0 < gf → gf ≤ gM → 0 < cf → cf ≤ k.c₂ → Loc p gf cf i f B → ∀ (s₁ : ℕ) (q : Si (side M i)), 1 ≤ s₁ → 4 * s₁ + 4 ≤ side M i →
      ∀ (s : Sys (Si (side M N))) (L : Type) [Fintype L] (w : Wts (Si (side M N)) L), SysH N i gf (s.prod w.discs) → ∀ F : s.Om → FF M N, (∀ ω, p.CritF i (F ω)) → (∀ ω x, (F ω).dat' i p.x₀ x = (starRingEnd ℂ) ((F ω).dat i p.x₀ x)) →
        ∀ c : ℝ, 0 ≤ c → C₁ * c ≤ cf → FBd N i s F c →
        ∀ (Dz Dz' : s.Om → (L → ℂ) →ₗ[ℂ] Sc M i) (Db : s.Om → (L → ℂ) →ₗ[ℂ] Bf M i) (R : ℝ), 0 < R →
          DBd N i (s.prod w.discs) (fun v => Dz (fstO v) (discV w R v)) (fun v => Dz' (fstO v) (discV w R v)) (fun v => Db (fstO v) (discV w R v)) (cf / C₁) →
          (∀ ω (η : L → ℝ) x, Dz' ω (fun u => (η u : ℂ)) x = (starRingEnd ℂ) (Dz ω (fun u => (η u : ℂ)) x)) →
            ∀ (Y : s.Om → (L → ℝ) → Yy (side M i)) (P Ω : ℝ), P < R / 2 → 0 ≤ Ω → C₁ * (2 * s₁ * Ω) ≤ cf → (∀ ω η, (∀ u, |η u| ≤ P) → ∃ μ A, Near p s₁ q (F ω) (Dz ω) (Db ω) Ω η (Y ω η) μ A) →
              ∃ a : (L → ℕ) → s.Om → ℂ, (∀ x, prj N i x = q → ∀ α, s.NB x (a α) (2 ^ (univ.filter fun u => α u ≠ 0).card * B / ((R / 2) ^ (∑ u, α u) * w.wt x (univ.filter fun u => α u ≠ 0)))) ∧
                ∀ η : L → ℝ, (∀ u, |η u| ≤ P) → ∀ ω, HasSum (fun α : L → ℕ => a α ω * ((∏ u, η u ^ α u : ℝ) : ℂ)) (f q (p.cF i s₁ (Y ω η) q))

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} {K₁ J : Fam g} {q : Si (side M (h + 1))}

/-- **Taylor coefficients in the live labels** of one local function of the height `h+1` at the critical configuration of the folded data. -/
theorem tay_core (hA : A.OK) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hT : FoldT A.δ A.Mc A.gM A.k C₁) (H : Num P A K cR Cc h) (hC : CenB A.δ A.Mc A.k Cc) {gf cf ρ gL B : ℝ} (hgf : 0 < gf) (hgfM : gf ≤ A.gM) (hcf : 0 < cf) (hcf2 : cf ≤ A.k.c₂) (hgL : 0 ≤ gL)
    (hsum : 9 / 50 * A.γ + gL ≤ gf) (hρ : 0 < ρ) (hρc : 2 * (12 * 3 ^ 9 * ρ) ≤ cf / C₁) (hcR0 : 0 ≤ cR) (hcR : C₁ * cR ≤ cf) (hePP : P.p.ek h * P.PP h < ρ)
    (hΩ : C₁ * (P.rh (h + 1) / 2 * (P.Omg K (h + 1) + 24 * (P.p.ek h * P.PP h))) ≤ cf) {f : Si (side M (h + 1)) → FF M g.N → ℂ} (hf : Loc P.p gf cf (h + 1) f B)
    (hF : IsFam g (K₁ ∪ J)) (hlive : ∃ y, y ∉ HO K₁ h ∧ dT q y ≤ P.rh (h + 1)) (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c) {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr) {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)}
    (hY : P.Adm K cR 1 h s K₁ J w Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) {gam : (s.prod (SysPt _)).Om → (↥J → Bool) → Si (side M (h + 1)) → Circle}
    (hgam : ∀ k x, (s.prod (SysPt _)).NB x (fun ω => ((gam ω k (prj g.N (h + 1) x) : Circle) : ℂ)) 2)
    (hY' : P.Adm K cR (1 / 2) (h + 1) (s.prod (SysPt _)) K₁ J w fun ω k => gY (gam ω k) (P.stepY h K₁ J w Y S (fstO ω) k fun _ => 0)) :
    ∃ a : (Lb (side M h) → ℕ) → s.Om → ℂ, (∀ x, prj g.N (h + 1) x = q → ∀ α, s.NB x (a α) (B * (54 * P.p.ek h / ρ) ^ (∑ u, α u) * Real.exp (-gL * (netL (n := side M h) q (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
      ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ ω k, HasSum (fun α => a α ω * ((∏ u, η u ^ α u : ℝ) : ℂ)) (f q (P.cL h (P.stepY h K₁ J w Y S ω k η) q)) := by
  have hh := H.hh
  have hrh := H.rh100
  have hek := ek_pos H
  have hside := (H.good.side_le (h + 1) hh).2
  have hK₁ : IsFam g K₁ := SbP.isFam_sub hF Finset.subset_union_left
  have hgL1 : gL ≤ 1 := by have := hA.gM_le; have := hA.γ_pos; linarith
  set w' := TaP.lbW (M := M) (N := g.N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL with hw'
  -- the systems
  have hs0 : SysH g.N h (9 / 10 * A.γ) s := sys_fst hs.2
  have hs1 : SysH g.N (h + 1) gf (s.prod w'.discs) := by
    have h1 : w'.discs.Lip NewLeanP5.dT 1 (gL * (1 / 5 : ℝ) ^ (g.N - (h + 1))) := netWts_lip _ _ _ _ _ _
    have h2 := (prodNB s w'.discs (MiP.lft (M := M) hh.le fun _ => 0)).2.2.2.1 NewLeanP5.dT 1 1 _ _ zero_le_one zero_le_one hs0 h1
    rw [one_mul] at h2
    refine TaP.lip_mono h2 ?_
    have e : g.N - h = (g.N - (h + 1)) + 1 := by omega
    calc 9 / 10 * A.γ * (1 / 5 : ℝ) ^ (g.N - h) + gL * (1 / 5 : ℝ) ^ (g.N - (h + 1)) = (9 / 50 * A.γ + gL) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by rw [e, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)
  -- the reference
  obtain ⟨lam, F', hFb', hcur', hRef'⟩ := hY'.A3 (fun _ => false) q fun x hx => by rw [stK_off]; exact dpS_free H hK₁ hlive hx
  let pt₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  let F : s.Om → FF M g.N := fun ω => F' (pairO ω pt₀)
  have hFb : FBd g.N (h + 1) s F cR := MiP.FBd.mono' ⟨fun x => NeP.fix_NB (hFb'.ψ_le x) pt₀, fun x => NeP.fix_NB (hFb'.ψ'_le x) pt₀, fun b => NeP.fix_NB (hFb'.dψ_le b) pt₀, fun b => NeP.fix_NB (hFb'.dψ'_le b) pt₀,
    fun b => NeP.fix_NB (hFb'.α_le b) pt₀, fun b ν => NeP.fix_NB (hFb'.dα_le b ν) pt₀⟩ (by linarith)
  have hRef : ∀ ω, P.IsRef (h + 1) (F ω) (gY (gam (pairO ω pt₀) fun _ => false) (P.stepY h K₁ J w Y S ω (fun _ => false) fun _ => 0)) lam q (P.rh (h + 1)) := fun ω => hRef' (pairO ω pt₀)
  let mu : s.Om → Si (side M (h + 1)) → ℂ := fun ω x => (muR lam (gam (pairO ω pt₀) fun _ => false) x : ℂ)
  have hmu : ∀ x, s.NB x (fun ω => mu ω (prj g.N (h + 1) x)) 2 := fun x => by
    refine (((NeP.fix_NB (hgam (fun _ => false) x) pt₀).const_mul ((Circle.exp (-lam (prj g.N (h + 1) x)) : Circle) : ℂ)).congr fun ω => ?_).mono (le_of_eq ?_)
    · show ((muR lam _ _ : Circle) : ℂ) = _
      unfold muR; rw [Circle.coe_mul]
    · rw [Circle.norm_coe, one_mul]
  have hD := disp_bd H (HO K₁ h) hmu hρ hgL hgL1 hρc
  have hPP : 0 ≤ P.PP h := by rw [PP_eq H]; have := mul_nonneg (sq_nonneg K) (pk_nn (P := P) (h + 1)); linarith
  have hOm : 0 ≤ P.Omg K (h + 1) := by
    have h1 : 0 < P.p.eh (h + 1) := hek
    have h2 := pk_nn (P := P) (h + 1)
    have h3 := H.K1
    unfold RPar.Omg; positivity
  have hR2 : 2 * ρ / P.p.ek h / 2 = ρ / P.p.ek h := by ring
  have hO1 : 0 ≤ P.p.ek h * P.PP h := mul_nonneg hek.le hPP
  have hO2 : (0 : ℝ) ≤ 1 / 2 * P.Omg K (h + 1) + 24 * (P.p.ek h * P.PP h) := by linarith
  have hs4 : 2 * ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) / 2 := by
    have h1 : ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) / 4 := Nat.cast_div_le
    linarith
  obtain ⟨a, ha, has⟩ := hT M g.N (h + 1) hh P.p H.good.hδ H.good.hMc H.good.hc₀ H.good.div H.good.x_pos.le (pow_xh H) gf cf B f hgf hgfM hcf hcf2 hf (P.rh (h + 1) / 4) q (by omega) (by omega) s (Lb (side M h)) w' hs1 F
    (fun ω => (hRef ω).crit) (fun ω x => OnS.dat_real (hRef ω).real _ x) cR hcR0 hcR hFb (fun ω => dgL (mu ω) ∘ₗ TaP.dsZL (n := side M h) (P.p.ep h) ∘ₗ lvL (HO K₁ h))
    (fun ω => dgL (fun x => (starRingEnd ℂ) (mu ω x)) ∘ₗ TaP.dsZL' (n := side M h) (P.p.ep h) ∘ₗ lvL (HO K₁ h)) (fun _ => TaP.dsBL (n := side M h) (P.p.ep h) ∘ₗ lvL (HO K₁ h)) (2 * ρ / P.p.ek h) (by positivity) hD
    (fun ω η x => by
      show (starRingEnd ℂ) (mu ω x) * ((P.p.ep h : ℂ) * ((if _ ∈ HO K₁ h then 0 else (η (Sum.inl (x, 0)) : ℂ)) - Complex.I * (if _ ∈ HO K₁ h then 0 else (η (Sum.inl (x, 1)) : ℂ)))) =
        (starRingEnd ℂ) (mu ω x * ((P.p.ep h : ℂ) * ((if _ ∈ HO K₁ h then 0 else (η (Sum.inl (x, 0)) : ℂ)) + Complex.I * (if _ ∈ HO K₁ h then 0 else (η (Sum.inl (x, 1)) : ℂ)))))
      split_ifs <;> simp [Complex.conj_ofReal, sub_eq_add_neg])
    (fun ω η => P.stepY h K₁ J w Y S ω (fun _ => false) η) (P.PP h) (1 / 2 * P.Omg K (h + 1) + 24 * (P.p.ek h * P.PP h)) (by rw [hR2, lt_div_iff₀ hek, mul_comm]; exact hePP) hO2 (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC₁)) hΩ
      exact mul_le_mul hs4 (by linarith) hO2 (by positivity)) fun ω η hη => by
        obtain ⟨A₀, hN⟩ := step_near H hC hF hlive hY hS hη ω (hRef ω) (T := 1 / 2 * P.Omg K (h + 1)) (fun p hp => hcur' (pairO ω pt₀) p hp)
        exact ⟨_, A₀, hN⟩
  refine ⟨a, fun x hx α => ?_, fun η hη ω k => ?_⟩
  · have h1 := ha x hx α
    rw [hR2] at h1
    refine h1.mono ?_
    set Sα : Finset (Lb (side M h)) := univ.filter fun u => α u ≠ 0 with hSα
    set m : ℕ := ∑ u, α u with hm
    have hW : 0 < w'.wt x Sα := zero_lt_one.trans_le (w'.one_le x Sα)
    have hpw : 0 < (ρ / P.p.ek h) ^ m := by positivity
    have hB : 0 ≤ B := by
      by_contra hB
      have h2 := h1.nonneg
      have h3 : 2 ^ Sα.card * B / ((ρ / P.p.ek h) ^ m * w'.wt x Sα) < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (not_le.1 hB)) (mul_pos hpw hW)
      linarith
    have hlow : Real.exp (gL * (netL (n := side M h) q Sα : ℝ)) ≤ 27 ^ Sα.card * w'.wt x Sα := by
      have := TaP.lbW_low (M := M) (N := g.N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL hgL1 x Sα
      rw [hx] at this; exact this
    have hinv : (w'.wt x Sα)⁻¹ ≤ 27 ^ Sα.card * Real.exp (-gL * (netL (n := side M h) q Sα : ℝ)) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hW (Real.exp_pos _), one_mul]
      exact hlow
    have hcard : Sα.card ≤ m := by
      rw [hm, Finset.card_eq_sum_ones]
      exact (Finset.sum_le_sum fun u hu => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hu).2).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have h54 : (54 : ℝ) ^ Sα.card ≤ 54 ^ m := pow_le_pow_right₀ (by norm_num) hcard
    have he : ((ρ / P.p.ek h) ^ m)⁻¹ = (P.p.ek h / ρ) ^ m := by rw [← inv_pow, inv_div]
    calc 2 ^ Sα.card * B / ((ρ / P.p.ek h) ^ m * w'.wt x Sα) = 2 ^ Sα.card * B * (P.p.ek h / ρ) ^ m * (w'.wt x Sα)⁻¹ := by rw [← he]; field_simp
      _ ≤ 2 ^ Sα.card * B * (P.p.ek h / ρ) ^ m * (27 ^ Sα.card * Real.exp (-gL * (netL (n := side M h) q Sα : ℝ))) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = B * 54 ^ Sα.card * (P.p.ek h / ρ) ^ m * Real.exp (-gL * (netL (n := side M h) q Sα : ℝ)) := by
        rw [show (54 : ℝ) = 2 * 27 by norm_num, mul_pow]; ring
      _ ≤ B * 54 ^ m * (P.p.ek h / ρ) ^ m * Real.exp (-gL * (netL (n := side M h) q Sα : ℝ)) := by gcongr
      _ = _ := by rw [mul_div_assoc, mul_pow]; ring
  · rw [st_cL H hC hF hlive hq hY hS hη ω k]
    exact has η hη ω
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

theorem Good_mono {η η' : ℝ} (h0 : 0 < η') (hη : η' ≤ η) (H : P.Good A K cR η') : P.Good A K cR η :=
  { H with
    x_le := H.x_le.trans hη
    L_large := fun i hi => (one_div_le_one_div_of_le h0 hη).trans (H.L_large i hi)
    small := fun i hi => (H.small i hi).trans hη }

theorem eh_exp (H : P.Good A K cR 1) (i : ℕ) : P.p.eh i = Real.exp (-P.LL i) := by
  have : 0 < P.p.eh i := by unfold Par.eh; have := H.e_pos; positivity
  unfold RPar.LL; rw [neg_neg, Real.exp_log this]

/-- powers of `L` times `e` are small. -/
theorem L_small {η : ℝ} (h1 : η ≤ 1) (h0 : 0 < η) (H : P.Good A K cR η) {i : ℕ} (hi : i ≤ g.N) {m : ℕ} (hm : m ≤ 100) : P.LL i ^ m * P.p.eh i ≤ η := by
  have hL : 1 ≤ P.LL i := le_trans (by rw [le_div_iff₀ h0]; linarith) (H.L_large i hi)
  rw [eh_exp (Good_mono h0 h1 H)]
  refine le_trans ?_ (H.small i hi)
  exact mul_le_mul (pow_le_pow_right₀ hL hm) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
end

/-- a lemma from another lemma and from a proof with own large and small constants. -/
theorem rlem_use [LamR] {C₀ C : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (H₀ : RLem C₀)
    (H : ∀ A : RBase, A.OK → 0 < A.δ → 1 ≤ A.Mc → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ cR₀ : ℝ, 0 < cR₀ ∧ ∀ cR : ℝ, 0 < cR → cR ≤ cR₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η₀ → C₀ A K cR P → C A K cR P) : RLem C := by
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, H₀⟩ := H₀ δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, fun A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8 => ?_⟩
  obtain ⟨Cd, K₀, c1, c2, H₀⟩ := H₀ A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8
  obtain ⟨K₀', c2', H⟩ := H A b1 b1.δ_pos b1.Mc_le
  refine ⟨Cd, max K₀ K₀', c1, c2.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨cR₀, d1, H₀⟩ := H₀ K ((le_max_left _ _).trans hK)
  obtain ⟨cR₀', d1', H⟩ := H K ((le_max_right _ _).trans hK)
  refine ⟨min cR₀ cR₀', lt_min d1 d1', fun cR e1 e2 => ?_⟩
  obtain ⟨η₀, f1, H₀⟩ := H₀ cR e1 (e2.trans (min_le_left _ _))
  obtain ⟨η₀', f1', H⟩ := H cR e1 (e2.trans (min_le_right _ _))
  exact ⟨min η₀ η₀', lt_min f1 f1', fun M κ _ g P hP => H M κ g P (Good_mono (lt_min f1 f1') (min_le_right _ _) hP) (H₀ M κ g P (Good_mono (lt_min f1 f1') (min_le_left _ _) hP))⟩

theorem dsB_zero {n : ℕ} [NeZero n] (ε : ℝ) (b : Bo (5 * n)) : dsB ε (fun _ => ((0 : ℝ) : ℂ)) b = 0 := by
  unfold dsB
  rw [extB_loc _ _ fun _ _ => Complex.ofReal_zero, mul_zero]

theorem hasSum_reC {ι : Type} {a : ι → ℂ} {r : ι → ℝ} {X : ℂ} (h : HasSum (fun i => a i * (r i : ℂ)) X) (c : ℝ) : HasSum (fun i => (((a i).re : ℝ) : ℂ) * (c : ℂ) * (r i : ℂ)) (((X.re * c : ℝ)) : ℂ) := by
  have h1 := (Complex.hasSum_re h).mul_right c
  have h2 := Complex.hasSum_ofReal.2 h1
  have e : (fun i => (((a i).re : ℝ) : ℂ) * (c : ℂ) * (r i : ℂ)) = fun i => (((a i * (r i : ℂ)).re * c : ℝ) : ℂ) := funext fun i => by
    rw [Complex.re_mul_ofReal]; push_cast; ring
  rw [e]; exact h2

end TyR

open TyR in
/-- **L3.** Taylor coefficients in the live labels of the hole-free local energy and interaction. -/
theorem tayReg [LamR] (hAdm : AdmStepN) : TayReg := by
  refine rlem_use hAdm fun A hA hδ hMc => ?_
  have hc2 := A.k.c₂_pos
  have hγ := hA.γ_pos
  have hγM := hA.γ_le
  have hgM := hA.gM_pos
  obtain ⟨C₁, hC₁, hT⟩ := foldTay A.δ A.Mc A.gM A.k hδ hMc hgM hA.gM_le hA.F1 hA.F3 hA.hol
  obtain ⟨Ce, cs, hCe, hcs, hcs2, hE⟩ := engLoc A.δ A.Mc A.gM A.k hδ hMc hgM hA.gM_le hA.F1
  obtain ⟨Cc, hCc, hC⟩ := cenLaw A.δ A.Mc A.gM A.k hδ hMc hgM hA.gM_le hA.F1 hA.hol
  have hCB : CenB A.δ A.Mc A.k Cc := hC
  have hC1p : 0 < C₁ := by linarith
  have hcD := hA.cD_pos
  -- the domains: one number for both functions
  set cf : ℝ := min cs A.cD with hcf
  have hcf0 : 0 < cf := lt_min hcs hcD
  set ρ : ℝ := cf / C₁ / (24 * 3 ^ 9) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρc : 2 * (12 * 3 ^ 9 * ρ) = cf / C₁ := by rw [hρ]; field_simp; norm_num
  have hρle : ∀ c, cf ≤ c → 2 * (12 * 3 ^ 9 * ρ) ≤ c / C₁ := fun c hc => hρc.le.trans (div_le_div_of_nonneg_right hc hC1p.le)
  refine ⟨max (max 100 (54 / ρ)) (max Ce A.CW), le_trans (by norm_num) ((le_max_left _ _).trans (le_max_left _ _)), fun K hK => ?_⟩
  have hK100 : 100 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hKρ : 54 / ρ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hKe : Ce ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKw : A.CW ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨min (min 1 (A.k.c₂ / K)) (min (1 / (400 * Cc * K)) (cf / C₁)), lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity)), fun cR hcR hcR' => ?_⟩
  have hcR1 : cR ≤ 1 := hcR'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcR2 : K * cR ≤ A.k.c₂ := by
    have := hcR'.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hK0] at this; linarith
  have hcR3 : Cc * (K * cR) ≤ 1 / 400 := by
    have := hcR'.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hcR4 : C₁ * cR ≤ cf := by
    have := hcR'.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hC1p] at this; linarith
  set m₀ : ℝ := min (min ρ cf) 1 with hm₀
  have hm0 : 0 < m₀ := lt_min (lt_min hρ0 hcf0) one_pos
  have hK8 : (1 : ℝ) ≤ K ^ 8 := one_le_pow₀ hK1
  set η₀ : ℝ := min (min 1 cf) (m₀ / (3000 * C₁ * K ^ 8)) with hη₀
  have hη0 : 0 < η₀ := lt_min (lt_min one_pos hcf0) (by positivity)
  have hη1 : η₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηc : η₀ ≤ cf := (min_le_left _ _).trans (min_le_right _ _)
  have hηm : 3000 * C₁ * K ^ 8 * η₀ ≤ m₀ := by
    have : η₀ ≤ m₀ / (3000 * C₁ * K ^ 8) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hηK : 3000 * (K ^ 2 * η₀) ≤ m₀ := by
    refine le_trans ?_ hηm
    have h1 : K ^ 2 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
    have h2 : K ^ 2 * η₀ ≤ C₁ * K ^ 8 * η₀ := by
      refine mul_le_mul_of_nonneg_right ?_ hη0.le
      calc K ^ 2 ≤ K ^ 8 := h1
        _ = 1 * K ^ 8 := (one_mul _).symm
        _ ≤ C₁ * K ^ 8 := mul_le_mul_of_nonneg_right hC₁ (by positivity)
    linarith
  have hm1 : m₀ ≤ 1 := min_le_right _ _
  have hmρ : m₀ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hmc : m₀ ≤ cf := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨η₀, hη0, fun M κ _ g P hP hA0 h hh K₁ J w s r hr Y hF hdis hs hY S hS q hlive hq => ?_⟩
  have hP1 := Good_mono hη0 hη1 hP
  have hL1 : 1 ≤ P.LL (h + 1) := GeP.LL_ge hP1 hh
  have heh : P.p.eh (h + 1) = P.p.ek h := rfl
  have hepk : P.p.ek h * P.pk (h + 1) ≤ η₀ := by
    have := L_small hη1 hη0 hP (i := h + 1) hh (m := 8) (by norm_num)
    rw [heh, mul_comm] at this; exact this
  have hNum : Num P A K cR Cc h :=
    { K1 := hK1
      good := hP1
      hh := hh
      rh100 := by
        have h1 := hP.rh_low (h + 1) (by omega) hh
        have h2 : (100 : ℝ) ≤ P.rh (h + 1) := by nlinarith
        exact_mod_cast h2
      c7 := by rw [hP.c₇_eq]; exact hcR2
      c7p := by rw [hP.c₇_eq]; positivity
      c7' := by rw [hP.c₇_eq]; exact hcR3
      xh := hP.x_le.trans (hηc.trans ((min_le_left _ _).trans hcs2))
      ep := by
        have : P.p.ek h * (K ^ 2 * P.pk (h + 1)) = K ^ 2 * (P.p.ek h * P.pk (h + 1)) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hepk (sq_nonneg K)
        linarith }
  have hek := ek_pos hNum
  have hpk := pk_nn (P := P) (h + 1)
  have hePP : P.p.ek h * P.PP h ≤ 9 / 8 * (K ^ 2 * η₀) := by
    rw [PP_eq hNum]
    have := mul_le_mul_of_nonneg_left hepk (sq_nonneg K)
    linarith
  have hePP2 : P.p.ek h * P.PP h < ρ := by linarith
  -- the curvature of the reference over the ball
  have hOm : ∀ c, cf ≤ c → C₁ * (P.rh (h + 1) / 2 * (P.Omg K (h + 1) + 24 * (P.p.ek h * P.PP h))) ≤ c := fun c hc => by
    refine le_trans ?_ (hmc.trans hc)
    have hrh := hP.rh_up (h + 1) (by omega) hh
    have hL := fun m hm => L_small hη1 hη0 hP (i := h + 1) hh (m := m) hm
    set L := P.LL (h + 1) with hLdef
    have e1 : P.pk (h + 1) = L ^ 8 := rfl
    have h10 : L ^ 10 * P.p.ek h ≤ η₀ := hL 10 (by norm_num)
    have h9 : L ^ 9 * P.p.ek h ≤ η₀ := hL 9 (by norm_num)
    have hrh0 : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
    have b1 : P.Omg K (h + 1) + 24 * (P.p.ek h * P.PP h) ≤ 2 * K ^ 7 * (L ^ 9 * P.p.ek h) + 27 * K ^ 2 * (L ^ 8 * P.p.ek h) := by
      rw [PP_eq hNum]; unfold RPar.Omg; rw [heh, e1]
      have : K ^ 6 * (P.rh (h + 1) : ℝ) * P.p.ek h * L ^ 8 ≤ K ^ 6 * (2 * K * L) * P.p.ek h * L ^ 8 := by gcongr
      linarith [this, show K ^ 6 * (2 * K * L) * P.p.ek h * L ^ 8 = 2 * K ^ 7 * (L ^ 9 * P.p.ek h) by ring]
    have b0 : 0 ≤ P.Omg K (h + 1) + 24 * (P.p.ek h * P.PP h) := by
      rw [PP_eq hNum]; unfold RPar.Omg; rw [heh]; positivity
    have b2 : (P.rh (h + 1) : ℝ) / 2 * (P.Omg K (h + 1) + 24 * (P.p.ek h * P.PP h)) ≤ 29 * K ^ 8 * η₀ := by
      calc _ ≤ (K * L) * (2 * K ^ 7 * (L ^ 9 * P.p.ek h) + 27 * K ^ 2 * (L ^ 8 * P.p.ek h)) := mul_le_mul (by linarith) b1 b0 (by positivity)
        _ = 2 * K ^ 8 * (L ^ 10 * P.p.ek h) + 27 * K ^ 3 * (L ^ 9 * P.p.ek h) := by ring
        _ ≤ 2 * K ^ 8 * η₀ + 27 * K ^ 8 * η₀ := by
          have h3 : K ^ 3 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
          have : 27 * K ^ 3 * (L ^ 9 * P.p.ek h) ≤ 27 * K ^ 8 * η₀ := mul_le_mul (by linarith) h9 (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 2 * K ^ 8 by positivity)
          linarith
        _ = _ := by ring
    calc _ ≤ C₁ * (29 * K ^ 8 * η₀) := mul_le_mul_of_nonneg_left b2 hC1p.le
      _ ≤ 3000 * C₁ * K ^ 8 * η₀ := by have : 0 ≤ C₁ * K ^ 8 * η₀ := by positivity
                                       linarith
      _ ≤ m₀ := hηm
  -- one step without labels
  have hs' : AdmSys A.γ (h + 1) (s.prod (SysPt _)) J 0 le_rfl := by
    refine ⟨by positivity, ?_⟩
    have h0 : SysH g.N h (9 / 10 * A.γ) s := sys_fst hs.2
    have hle : 9 / 10 * A.γ * (1 / 5 : ℝ) ^ (g.N - h) ≤ 9 / 10 * A.γ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    intro x x' T
    have h2 := (TaP.lip_mono h0 hle) x x' (lft (lft T))
    have e1 : ∀ z, (sysJ (h + 1) (s.prod (SysPt _)) J 0 le_rfl).wt z T = s.wt z (lft (lft T)) := fun z => by
      show s.wt z (lft (lft T)) * 1 * ((∏ _i ∈ rgt T, (1 : ℝ)) * Real.exp (0 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * _)) = _
      rw [Finset.prod_const_one, zero_mul, zero_mul, Real.exp_zero, one_mul, mul_one, mul_one]
    rw [e1, e1]; exact h2
  obtain ⟨gam, -, hgam, hY'⟩ := hA0 h hh K₁ J w s (SysPt _) r 0 hr le_rfl Y hF hdis hs hs' hY S hS (fun _ _ => 0) (fun _ _ => by
      rw [abs_zero]; positivity) (by
      have hb : 0 ≤ cR / (40 * A.k.Cm) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by have := A.k.Cm_le; positivity
      refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
      · refine (CoP.nb0 x hb).congr fun ω => ?_
        simp [dsZ]
      · refine (CoP.nb0 x hb).congr fun ω => ?_
        simp [dsZ']
      · refine (CoP.nb0 x hb).congr fun ω => ?_
        exact dsB_zero (n := side M h) _ _)
  have hK2 : 54 * P.p.ek h / ρ ≤ K * P.p.ek h / cR := by
    rw [mul_comm, mul_div_assoc, mul_comm K, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (hKρ.trans ?_) hek.le
    rw [le_div_iff₀ hcR]; nlinarith
  have hx0 : P.p.x₀ * 5 ^ (g.N - (h + 1)) ≤ cs :=
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le).trans hP.x_le).trans (hηc.trans (min_le_left _ _))
  have hLE := hE cs hcs le_rfl M g.N (h + 1) hP.div hh P.p hP.hδ hP.hMc hP.hc₀ hP.x_pos.le hx0
  have hLW := (hP.flow (h + 1) hh).1
  have hfE := min_le_left cs A.cD
  have hfW := min_le_right cs A.cD
  obtain ⟨a, ha, has⟩ := tay_core (ρ := ρ) (gL := 7 * A.γ) hA hC₁ hT hNum hCB hgM le_rfl hcs hcs2 (by positivity) (by linarith) hρ0 (hρle _ hfE) hcR.le (hcR4.trans hfE) hePP2 (hOm _ hfE) hLE hF hlive hq hs hY hS hgam hY'
  obtain ⟨b, hb, hbs⟩ := tay_core (ρ := ρ) (gL := 7 / 10 * A.γ) hA hC₁ hT hNum hCB hγ (by linarith) hcD hA.cD_le (by positivity) (by linarith) hρ0 (hρle _ hfW) hcR.le (hcR4.trans hfW) hePP2 (hOm _ hfW) hLW hF hlive hq hs hY hS hgam hY'
  have he0 := hP.e_pos
  have hek2 : (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (P.p.e₀ ^ 2)⁻¹ = (P.p.ek h)⁻¹ ^ 2 := by
    unfold Par.ek
    rw [mul_inv, mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm (g.N - (h + 1)) 2, pow_mul, Real.sq_sqrt (by norm_num), one_div, inv_pow]; ring
  refine ⟨fun α ω => (((a α ω).re : ℝ) : ℂ) * (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ), fun α ω => (((b α ω).re : ℝ) : ℂ) * ((1 : ℝ) : ℂ), fun x hx α => ⟨?_, ?_⟩, fun η hη ω k => ⟨?_, ?_⟩⟩
  · refine (((NB_re (ha x hx α)).const_mul (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)).congr fun ω => mul_comm _ _).mono ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : (54 * P.p.ek h / ρ) ^ (∑ u, α u) ≤ (K * P.p.ek h / cR) ^ (∑ u, α u) := pow_le_pow_left₀ (by positivity) hK2 _
    calc _ = Ce * ((1 / 5 : ℝ) ^ (g.N - (h + 1)) * (P.p.e₀ ^ 2)⁻¹) * (54 * P.p.ek h / ρ) ^ (∑ u, α u) * Real.exp (-(7 * A.γ) * (netL (n := side M h) q (univ.filter fun u => α u ≠ 0) : ℝ)) := by ring
      _ ≤ K * ((1 / 5 : ℝ) ^ (g.N - (h + 1)) * (P.p.e₀ ^ 2)⁻¹) * (K * P.p.ek h / cR) ^ (∑ u, α u) * Real.exp (-(7 * A.γ) * (netL (n := side M h) q (univ.filter fun u => α u ≠ 0) : ℝ)) := by gcongr
      _ = _ := by rw [hek2]
  · refine (((NB_re (hb x hx α)).const_mul ((1 : ℝ) : ℂ)).congr fun ω => mul_comm _ _).mono ?_
    rw [Complex.ofReal_one, norm_one, one_mul]
    have h1 : (54 * P.p.ek h / ρ) ^ (∑ u, α u) ≤ (K * P.p.ek h / cR) ^ (∑ u, α u) := pow_le_pow_left₀ (by positivity) hK2 _
    gcongr
  · have h1 := hasSum_reC (has η hη ω k) (P.p.e₀ ^ 2)⁻¹
    rw [← div_eq_mul_inv] at h1
    exact h1
  · have h1 := hasSum_reC (hbs η hη ω k) 1
    rw [mul_one] at h1
    exact h1

namespace TyR

open NewLeanP5 (cd dT)

/-- the mixed second derivative at 0 from the bound of the mixed difference. -/
theorem cauchy2 (H : ℂ → ℂ → ℂ) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (h1 : ∀ t ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (fun r => H r t) (Metric.ball 0 R)) (h2 : ∀ r ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (fun t => H r t) (Metric.ball 0 R))
    (hD : ∀ r ∈ Metric.ball (0 : ℂ) R, ∀ t ∈ Metric.ball (0 : ℂ) R, ‖H r t - H r 0 - H 0 t + H 0 0‖ ≤ M) : ‖deriv (fun t => deriv (fun r => H r t) 0) 0‖ ≤ 2 * M / R ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have hS : ∀ r ∈ Metric.ball (0 : ℂ) R, ∀ t ∈ Metric.ball (0 : ℂ) R, ‖H r t - H r 0 - H 0 t + H 0 0‖ ≤ M / R * ‖t‖ := fun r hr t ht => by
    have hd : DifferentiableOn ℂ (fun t => H r t - H r 0 - H 0 t + H 0 0) (Metric.ball 0 R) := (((h2 r hr).sub (differentiableOn_const _)).sub (h2 0 h0)).add (differentiableOn_const _)
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := M) hd (fun t ht => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have := hD r hr t ht
      simpa using this) ht
    rw [dist_eq_norm, dist_eq_norm] at h
    simpa using h
  refine norm_deriv_le_of_lip' (by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with t ht
  have hR2 : 0 < R / 2 := by positivity
  have hsub : Metric.closedBall (0 : ℂ) (R / 2) ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball (by linarith)
  have hd : DifferentiableOn ℂ (fun r => H r t - H r 0 - H 0 t + H 0 0) (Metric.ball 0 R) := (((h1 t ht).sub (h1 0 h0)).sub (differentiableOn_const _)).add (differentiableOn_const _)
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := M / R * ‖t‖) hR2 (hd.diffContOnCl_ball hsub) fun z hz => hS z (hsub (Metric.sphere_subset_closedBall hz)) t ht
  have hn : Metric.ball (0 : ℂ) R ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds _ hR
  have a1 : DifferentiableAt ℂ (fun r => H r t) 0 := (h1 t ht).differentiableAt hn
  have a2 : DifferentiableAt ℂ (fun r => H r 0) 0 := (h1 0 h0).differentiableAt hn
  have e : deriv (fun r => H r t - H r 0 - H 0 t + H 0 0) 0 = deriv (fun r => H r t) 0 - deriv (fun r => H r 0) 0 := by
    have h := ((a1.hasDerivAt.sub a2.hasDerivAt).sub_const (H 0 t)).add_const (H 0 0)
    exact h.deriv
  rw [e] at h3
  refine h3.trans (le_of_eq ?_)
  rw [sub_zero]; field_simp
end TyR

namespace TyR

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {M N l : ℕ} [NeZero M] {δ Mc gM : ℝ} {k : MinC}

/-- small complex data have the solution `solv`. -/
theorem solv_ok (hgM : 0 < gM) (hF1 : MinF1 δ Mc gM k) (hM : 2 * k.M₁ ∣ M) (hl : l ≤ N) (K : GKer M N δ Mc) {x₀ : ℝ} (hx : 0 ≤ x₀) (hx' : x₀ * 5 ^ (N - l) ≤ k.c₂) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) {ζ ζ' : Sc M l} {a : Bf M l}
    (h1 : ∀ x, ‖ζ x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - l)) (h2 : ∀ x, ‖ζ' x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - l)) (h3 : ∀ b, ‖a b‖ ≤ τ * (1 / 5 : ℝ) ^ (N - l)) :
    Crit K l x₀ (solv K l x₀ k.c₀ ζ ζ' a) ζ ζ' a ∧ CoP.CrF K l x₀ (solv K l x₀ k.c₀ ζ ζ' a) ∧ FBd N l (SysPt _) (fun _ => solv K l x₀ k.c₀ ζ ζ' a) (k.Cm * τ) := by
  have hle : k.Cm * τ ≤ k.c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hτ (zero_le_one.trans k.Cm_le)
    linarith [k.small.1, k.c₀_pos]
  obtain ⟨F, g1, g2, g3⟩ := CoP.ex_fam hF1 hM hl K hx hx' (MiP.sysPt_H hgM.le) (ζ := fun _ => ζ) (ζ' := fun _ => ζ') (a := fun _ => a) h0 hτ ⟨fun x => TaP.nb_pt _ (h1 _), fun x => TaP.nb_pt _ (h2 _), fun x μ => TaP.nb_pt _ (h3 _)⟩
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have e := g3 ω₀
  have g4 : Crit K l x₀ (F ω₀) ζ ζ' a := by have := g1 ω₀; unfold CoP.CrF at this; rwa [e.1, e.2.1, e.2.2] at this
  have g5 := TaP.fbd_pt g2 ω₀
  have g6 := TaP.solv_eq hF1 hM hl K hx hx' g4 (MiP.FBd.mono' g5 hle)
  rw [g6]
  exact ⟨g4, g1 ω₀, g5⟩

/-- a local function along data that depend holomorphically on one number. -/
theorem hol1 {p : Par M N} (hgM : 0 < gM) (hF1 : MinF1 p.δ p.Mc gM k) (hHol : MinHol p.δ p.Mc k) (hc₀ : p.c₀ = k.c₀) (hM : 2 * k.M₁ ∣ M) (hl : l ≤ N) (hx : 0 ≤ p.x₀) (hx' : p.x₀ * 5 ^ (N - l) ≤ k.c₂) {cD : ℝ} {f : Si (side M l) → FF M N → ℂ}
    (hf : ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → FF M N), IsOpen U → (∀ z ∈ U, p.CritF l (F z) ∧ FBd N l (SysPt _) (fun _ => F z) cD) →
      (∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) → (∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U) → ∀ q, DifferentiableOn ℂ (fun z => f q (F z)) U)
    {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hτD : k.Cm * τ ≤ cD) {ζ ζ' : ℂ → Sc M l} {ρ : ℝ} (d1 : ∀ x, Differentiable ℂ fun z => ζ z x) (d2 : ∀ x, Differentiable ℂ fun z => ζ' z x)
    (h1 : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ x, ‖ζ z x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - l)) (h2 : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ x, ‖ζ' z x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - l)) (q : Si (side M l)) :
    DifferentiableOn ℂ (fun z => f q (solv p.K l p.x₀ p.c₀ (ζ z) (ζ' z) 0)) (Metric.ball 0 ρ) := by
  rw [hc₀]
  let U : Set (Fin 1 → ℂ) := (fun v => v 0) ⁻¹' Metric.ball (0 : ℂ) ρ
  have hcr : Differentiable ℂ fun v : Fin 1 → ℂ => v 0 := differentiable_apply 0
  have hU : IsOpen U := Metric.isOpen_ball.preimage hcr.continuous
  have hle : k.Cm * τ ≤ k.c₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hτ (zero_le_one.trans k.Cm_le)
    linarith [k.small.1, k.c₀_pos]
  have key : ∀ v ∈ U, _ := fun v hv => solv_ok (a := 0) hgM hF1 hM hl p.K hx hx' h0 hτ (h1 (v 0) hv) (h2 (v 0) hv) fun b => by
    rw [Pi.zero_apply, norm_zero]; positivity
  have hd := hHol M N l hM hl p.K p.x₀ hx hx' 1 U (fun v => solv p.K l p.x₀ k.c₀ (ζ (v 0)) (ζ' (v 0)) 0) (fun v => ζ (v 0)) (fun v => ζ' (v 0)) (fun _ => 0) hU (fun v hv => ⟨(key v hv).1, MiP.FBd.mono' (key v hv).2.2 hle⟩)
    (fun y => ⟨((d1 y).comp hcr).differentiableOn, ((d2 y).comp hcr).differentiableOn⟩) fun b => differentiableOn_const _
  have h3 := hf 1 U (fun v => solv p.K l p.x₀ k.c₀ (ζ (v 0)) (ζ' (v 0)) 0) hU (fun v hv => ⟨(key v hv).2.1, MiP.FBd.mono' (key v hv).2.2 hτD⟩) hd.1 hd.2 q
  have hc : Differentiable ℂ fun z : ℂ => fun _ : Fin 1 => z := differentiable_pi.2 fun _ => differentiable_id
  exact h3.comp (s := Metric.ball 0 ρ) hc.differentiableOn fun z hz => hz

/-- the data of `kq`. -/
def zr (r : ℂ) : Sc M l := fun _ => r
def zt (x : Si (side M l)) (t : ℂ) : Sc M l := fun y => if y = x then t else 0

/-- **the weighted sum of the coefficients of second order.** One number `r` for the constant field and one number for every site, with weights that contain the network and the factor 2 for every parameter: the sum over the sites costs the number of the parameters only. -/
theorem kq_sum {p : Par M N} (hgM : 0 < gM) (hF1 : MinF1 p.δ p.Mc gM k) (hHol : MinHol p.δ p.Mc k) (hc₀ : p.c₀ = k.c₀) (hM : 2 * k.M₁ ∣ M) (hl : l ≤ N) (hx : 0 ≤ p.x₀) (hx' : p.x₀ * 5 ^ (N - l) ≤ k.c₂) {g cD B : ℝ} (hg : 0 < g) (hggM : g ≤ gM) (hg1 : g ≤ 1)
    {f : Si (side M l) → FF M N → ℂ} (hbd : ∀ s : Sys (Si (side M N)), SysH N l g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF l (F ω)) → FBd N l s F cD → ∀ x, s.NB x (fun ω => f (prj N l x) (F ω)) B)
    (hf : ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → FF M N), IsOpen U → (∀ z ∈ U, p.CritF l (F z) ∧ FBd N l (SysPt _) (fun _ => F z) cD) →
      (∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) → (∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U) → ∀ q, DifferentiableOn ℂ (fun z => f q (F z)) U)
    {τ : ℝ} (h0 : 0 < τ) (hτ : 2 * τ ≤ k.c₂) (hτD : k.Cm * (2 * τ) ≤ cD) (q : Si (side M l)) :
    ∑ x, ‖p.kq l f q x‖ * Real.exp (g * (dT q x : ℝ)) ≤ 24 * B / τ ^ 2 * 25 ^ (N - l) := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - l) := by positivity
  set R : ℝ := τ * (1 / 5 : ℝ) ^ (N - l) with hR
  have hR0 : 0 < R := by positivity
  have hnR : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
  -- the system
  let L := Option (Si (side M l))
  let pl : L → Finset (Si (side M N)) := fun o => match o with
    | none => univ
    | some y => MiP.fib N l y
  have hne : ∀ o, (pl o).Nonempty := fun o => match o with
    | none => ⟨fun _ => 0, mem_univ _⟩
    | some y => ⟨MiP.lft hl y, MiP.mem_fib.2 (MiP.prj_lft hl y)⟩
  let w : Wts (Si (side M N)) L := netWts dT pl (fun _ => 2) (g * (1 / 5 : ℝ) ^ (N - l)) hne (fun _ => one_le_two) (by positivity)
  let s : Sys (Si (side M N)) := w.discs
  have hs : SysH N l g s := netWts_lip _ _ _ _ _ _
  have hone : ∀ (x : Si (side M N)) (o : L), x ∈ pl o → s.NB x (fun ω => (R : ℂ) * (show Disc from ω o).1) (2 * R) := fun x o hxo => by
    refine ((Sys.NB.of_reads (s := s) x ({o} : Finset L) zero_le_one (F := fun ω => (show Disc from ω o).1) (fun ω ω' h => ?_) fun ω => (show Disc from ω o).2).const_mul (R : ℂ)).mono ?_
    · show (show Disc from ω o).1 = (show Disc from ω' o).1
      rw [h o (Finset.mem_singleton_self o)]
    · have h1 : netp dT pl x {o} = 0 := Nat.le_zero.1 (Nat.sInf_le ⟨∅, Finset.sum_empty, fun u hu => ⟨x, by rw [Finset.mem_singleton.1 hu]; exact hxo, Relation.ReflTransGen.refl⟩⟩)
      show ‖(R : ℂ)‖ * ((∏ _i ∈ ({o} : Finset L), (2 : ℝ)) * Real.exp (g * (1 / 5 : ℝ) ^ (N - l) * (netp dT pl x {o} : ℝ)) * 1) ≤ _
      rw [h1, hnR, Finset.prod_singleton]; simp; linarith
  have hD : DBd N l s (fun ω => zr (M := M) (l := l) ((R : ℂ) * (show Disc from ω none).1)) (fun ω y => (R : ℂ) * (show Disc from ω (some y)).1) (fun _ => 0) (2 * τ) :=
    ⟨fun x => (hone x none (mem_univ _)).mono (le_of_eq (by rw [hR]; ring)), fun x => (hone x (some (prj N l x)) (MiP.mem_fib.2 rfl)).mono (le_of_eq (by rw [hR]; ring)), fun x μ => CoP.nb0 x (by positivity)⟩
  obtain ⟨F, hF, hFb, hFd⟩ := CoP.ex_fam hF1 hM hl p.K hx hx' (CoP.sys_mono hs hggM) (by positivity) hτ hD
  obtain ⟨x₀, hx₀⟩ := MiP.fib_ne (M := M) hl q
  obtain ⟨φ, b, hb1, hb2, hb3, hb4⟩ : ∃ (φ : Finset L → s.Om → ℂ) (b : Finset L → ℝ), (∀ T, 0 ≤ b T ∧ s.Reads T (φ T)) ∧ (∀ T ω, ‖φ T ω‖ ≤ b T) ∧ (∀ ω, f (prj N l x₀) (F ω) = ∑ T, φ T ω) ∧
    ∑ T, w.wt x₀ T * b T ≤ B := hbd s hs F hF (MiP.FBd.mono' hFb hτD) x₀
  have hle : k.Cm * (2 * τ) ≤ k.c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hτ (zero_le_one.trans k.Cm_le)
    linarith [k.small.1, k.c₀_pos]
  -- the coefficient at one site
  have hx1 : ∀ x : Si (side M l), ‖p.kq l f q x‖ ≤ 2 * (4 * ∑ T ∈ univ.filter (fun T : Finset L => none ∈ T ∧ some x ∈ T), b T) / R ^ 2 := fun x => by
    have hdisc : ∀ r ∈ Metric.ball (0 : ℂ) R, ‖r / R‖ ≤ 1 := fun r hr => by
      rw [norm_div, hnR]; exact (div_le_one hR0).2 (mem_ball_zero_iff.1 hr).le
    let H : ℂ → ℂ → ℂ := fun r t => f q (solv p.K l p.x₀ p.c₀ (zr r) (zt x t) 0)
    have hzr : ∀ r ∈ Metric.ball (0 : ℂ) R, ∀ y, ‖zr (M := M) (l := l) r y‖ ≤ 2 * τ * (1 / 5 : ℝ) ^ (N - l) := fun r hr y => by
      have := mem_ball_zero_iff.1 hr
      show ‖r‖ ≤ _
      linarith
    have hzt : ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ y, ‖zt x t y‖ ≤ 2 * τ * (1 / 5 : ℝ) ^ (N - l) := fun t ht y => by
      have := mem_ball_zero_iff.1 ht
      unfold zt; split_ifs
      · linarith
      · rw [norm_zero]; linarith
    have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR0
    -- the point of the system
    let pω : ∀ r ∈ Metric.ball (0 : ℂ) R, ∀ t ∈ Metric.ball (0 : ℂ) R, s.Om := fun r hr t ht o => match o with
      | none => (⟨r / R, hdisc r hr⟩ : Disc)
      | some y => if y = x then (⟨t / R, hdisc t ht⟩ : Disc) else (⟨0, by simp⟩ : Disc)
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    have hval : ∀ r (hr : r ∈ Metric.ball (0 : ℂ) R) t (ht : t ∈ Metric.ball (0 : ℂ) R), H r t = ∑ T, φ T (pω r hr t ht) := fun r hr t ht => by
      rw [← hb3, hx₀]
      show f q _ = f q _
      congr 1
      have e := hFd (pω r hr t ht)
      have e1 : (F (pω r hr t ht)).dat l p.x₀ = zr r := by
        rw [e.1]; funext y
        show (R : ℂ) * (r / R) = r
        field_simp
      have e2 : (F (pω r hr t ht)).dat' l p.x₀ = zt x t := by
        rw [e.2.1]; funext y
        show (R : ℂ) * (show Disc from if y = x then (⟨t / R, hdisc t ht⟩ : Disc) else (⟨0, by simp⟩ : Disc)).1 = if y = x then t else 0
        split_ifs
        · show (R : ℂ) * (t / R) = t; field_simp
        · exact mul_zero _
      have g4 := hF (pω r hr t ht)
      unfold CoP.CrF at g4
      rw [e1, e2, e.2.2] at g4
      rw [hc₀]
      exact TaP.solv_eq hF1 hM hl p.K hx hx' g4 (MiP.FBd.mono' (TaP.fbd_pt hFb _) hle)
    refine cauchy2 H hR0 (mul_nonneg (by norm_num) (Finset.sum_nonneg fun T _ => (hb1 T).1)) (fun t ht => ?_) (fun r hr => ?_) fun r hr t ht => ?_
    · exact hol1 hgM hF1 hHol hc₀ hM hl hx hx' hf (by positivity) hτ hτD (ζ := fun r => zr r) (ζ' := fun _ => zt x t) (fun y => differentiable_id) (fun y => differentiable_const _) hzr (fun _ _ => hzt t ht) q
    · exact hol1 hgM hF1 hHol hc₀ hM hl hx hx' hf (by positivity) hτ hτD (ζ := fun _ => zr r) (ζ' := fun t => zt x t) (fun y => differentiable_const _) (fun y => by
        show Differentiable ℂ fun t : ℂ => if y = x then t else 0
        split_ifs
        · exact differentiable_id
        · exact differentiable_const _) (fun _ _ => hzr r hr) hzt q
    · rw [hval r hr t ht, hval r hr 0 h00, hval 0 h00 t ht, hval 0 h00 0 h00, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun T : Finset L => none ∈ T ∧ some x ∈ T)]
      have hz : ∑ T ∈ univ.filter (fun T : Finset L => ¬(none ∈ T ∧ some x ∈ T)), (φ T (pω r hr t ht) - φ T (pω r hr 0 h00) - φ T (pω 0 h00 t ht) + φ T (pω 0 h00 0 h00)) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hT' := (Finset.mem_filter.1 hT).2
        by_cases hn : none ∈ T
        · have hs' : some x ∉ T := fun h => hT' ⟨hn, h⟩
          have e1 : ∀ r hr, φ T (pω r hr t ht) = φ T (pω r hr 0 h00) := fun r hr => (hb1 T).2 _ _ fun o ho => by
            match o, ho with
            | none, _ => rfl
            | some y, ho =>
              have hy : y ≠ x := fun h => hs' (h ▸ ho)
              exact (ite_eq_right (α := Disc) hy).trans (ite_eq_right (α := Disc) hy).symm
          rw [e1 r hr, e1 0 h00]; ring
        · have e1 : ∀ t ht, φ T (pω r hr t ht) = φ T (pω 0 h00 t ht) := fun t ht => (hb1 T).2 _ _ fun o ho => by
            match o, ho with
            | none, ho => exact absurd ho hn
            | some y, _ => rfl
          rw [e1 t ht, e1 0 h00]; ring
      rw [hz, add_zero]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
      have a1 := hb2 T (pω r hr t ht)
      have a2 := hb2 T (pω r hr 0 h00)
      have a3 := hb2 T (pω 0 h00 t ht)
      have a4 := hb2 T (pω 0 h00 0 h00)
      have b1 := norm_add_le (φ T (pω r hr t ht) - φ T (pω r hr 0 h00) - φ T (pω 0 h00 t ht)) (φ T (pω 0 h00 0 h00))
      have b2 := norm_sub_le (φ T (pω r hr t ht) - φ T (pω r hr 0 h00)) (φ T (pω 0 h00 t ht))
      have b3 := norm_sub_le (φ T (pω r hr t ht)) (φ T (pω r hr 0 h00))
      linarith
  -- the sum over the sites
  have hT : ∀ T : Finset L, ∑ x : Si (side M l), (if none ∈ T ∧ some x ∈ T then b T else 0) * Real.exp (g * (dT q x : ℝ)) ≤ b T * (3 * w.wt x₀ T) := fun T => by
    have hw : w.wt x₀ T = 2 ^ T.card * Real.exp (g * (1 / 5 : ℝ) ^ (N - l) * (netp dT pl x₀ T : ℝ)) := by
      show (∏ _i ∈ T, (2 : ℝ)) * _ = _
      rw [Finset.prod_const]
    set E : ℝ := Real.exp (g * (1 / 5 : ℝ) ^ (N - l) * (netp dT pl x₀ T : ℝ)) with hE
    have h1 : ∀ x : Si (side M l), some x ∈ T → Real.exp (g * (dT q x : ℝ)) ≤ 3 * E := fun x hx => by
      obtain ⟨z, hz, hz2⟩ := netLow dT pl MiP.cubesT hne x₀ T (some x) hx
      have h2 := TaP.dT_prj_low hl x₀ z
      rw [hx₀, MiP.mem_fib.1 hz] at h2
      have h3 : (5 : ℝ) ^ (N - l) * (dT q x : ℝ) ≤ (netp dT pl x₀ T : ℝ) + 5 ^ (N - l) := by
        have : 5 ^ (N - l) * dT q x ≤ netp dT pl x₀ T + 5 ^ (N - l) := by omega
        exact_mod_cast this
      have h4 := TaP.pow_cancel (N - l)
      have h6 : (dT q x : ℝ) ≤ (1 / 5 : ℝ) ^ (N - l) * (netp dT pl x₀ T : ℝ) + 1 := by
        calc (dT q x : ℝ) = (1 / 5 : ℝ) ^ (N - l) * (5 ^ (N - l) * (dT q x : ℝ)) := by rw [← mul_assoc, h4, one_mul]
          _ ≤ (1 / 5 : ℝ) ^ (N - l) * ((netp dT pl x₀ T : ℝ) + 5 ^ (N - l)) := mul_le_mul_of_nonneg_left h3 h5.le
          _ = _ := by rw [mul_add, h4]
      have h7 : Real.exp (1 : ℝ) ≤ 3 := by have := MiP.expn_le 1; simpa using this
      calc Real.exp (g * (dT q x : ℝ)) ≤ Real.exp (1 + g * (1 / 5 : ℝ) ^ (N - l) * (netp dT pl x₀ T : ℝ)) := by
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left h6 hg.le
            nlinarith
        _ = Real.exp 1 * E := by rw [Real.exp_add]
        _ ≤ 3 * E := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    have hE0 : 0 < E := Real.exp_pos _
    have hcard : ((univ.filter fun x : Si (side M l) => some x ∈ T).card : ℝ) ≤ 2 ^ T.card := by
      have c1 : (univ.filter fun x : Si (side M l) => some x ∈ T).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn some (fun x hx => (Finset.mem_filter.1 hx).2) fun x _ y _ h => Option.some.inj h
      have c2 : T.card ≤ 2 ^ T.card := Nat.lt_two_pow_self.le
      exact_mod_cast c1.trans c2
    calc ∑ x : Si (side M l), (if none ∈ T ∧ some x ∈ T then b T else 0) * Real.exp (g * (dT q x : ℝ)) ≤ ∑ x : Si (side M l), if some x ∈ T then b T * (3 * E) else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : some x ∈ T
          · rw [ite_eq_left hx]
            refine mul_le_mul ?_ (h1 x hx) (Real.exp_pos _).le (hb1 T).1
            split_ifs
            · exact le_rfl
            · exact (hb1 T).1
          · rw [ite_eq_right hx, ite_eq_right fun h => hx h.2, zero_mul]
      _ = ((univ.filter fun x : Si (side M l) => some x ∈ T).card : ℝ) * (b T * (3 * E)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ T.card * (b T * (3 * E)) := mul_le_mul_of_nonneg_right hcard (mul_nonneg (hb1 T).1 (by positivity))
      _ = _ := by rw [hw]; ring
  have h25 : R ^ 2 * 25 ^ (N - l) = τ ^ 2 := by
    rw [hR, mul_pow, ← pow_mul, mul_comm (N - l) 2, pow_mul, mul_assoc, ← mul_pow]; norm_num
  calc ∑ x, ‖p.kq l f q x‖ * Real.exp (g * (dT q x : ℝ)) ≤ ∑ x : Si (side M l), ∑ T : Finset L, 8 / R ^ 2 * ((if none ∈ T ∧ some x ∈ T then b T else 0) * Real.exp (g * (dT q x : ℝ))) := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine (mul_le_mul_of_nonneg_right (hx1 x) (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ = 8 / R ^ 2 * ∑ T : Finset L, ∑ x : Si (side M l), (if none ∈ T ∧ some x ∈ T then b T else 0) * Real.exp (g * (dT q x : ℝ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
    _ ≤ 8 / R ^ 2 * ∑ T : Finset L, b T * (3 * w.wt x₀ T) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => hT T) (by positivity)
    _ = 24 / R ^ 2 * ∑ T : Finset L, w.wt x₀ T * b T := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
    _ ≤ 24 / R ^ 2 * B := mul_le_mul_of_nonneg_left hb4 (by positivity)
    _ = _ := by rw [← h25]; field_simp
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

/-- what the extraction uses of a local function: bound, holomorphy, translations by one unit. -/
structure Lc3 [LamR] {M N : ℕ} [NeZero M] (p : Par M N) (g cD : ℝ) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (B : ℝ) : Prop where
  bd : ∀ s : Sys (Si (side M N)), SysH N l g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF l (F ω)) → FBd N l s F cD → ∀ x, s.NB x (fun ω => f (prj N l x) (F ω)) B
  hol : ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → FF M N), IsOpen U → (∀ z ∈ U, p.CritF l (F z) ∧ FBd N l (SysPt _) (fun _ => F z) cD) →
    (∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) → (∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U) → ∀ q, DifferentiableOn ℂ (fun z => f q (F z)) U
  tr : ∀ (F : FF M N) (ν : Fin 3), p.CritF l F → FBd N l (SysPt _) (fun _ => F) cD → ∀ q, f (q + ev _ ν) (F.shift (OnS.wF N l ν)) = f q F

section
variable [LamR]
variable {M N l : ℕ} [NeZero M] {δ Mc gM : ℝ} {k : MinC}

theorem Lc3.of_loc {p : Par M N} {g cD B : ℝ} {f : Si (side M l) → FF M N → ℂ} (hl : l ≤ N) (H : Loc p g cD l f B) : Lc3 p g cD l f B where
  bd := H.bd
  hol := H.hol
  tr F ν h1 h2 q := by
    have h := H.trans F (ev _ ν) h1 h2 q
    have e0 : OnS.wI (M := M) l l ν = ev _ ν := by show 5 ^ (l - l) • ev _ ν = _; rw [Nat.sub_self, pow_zero, one_smul]
    rwa [← e0, OnS.upv_wI le_rfl hl, e0] at h

theorem Lc3.add {p : Par M N} {g cD B B' : ℝ} {f f' : Si (side M l) → FF M N → ℂ} (H : Lc3 p g cD l f B) (H' : Lc3 p g cD l f' B') : Lc3 p g cD l (fun q F => f q F + f' q F) (B + B') where
  bd s hs F hF hFb x := (H.bd s hs F hF hFb x).add (H'.bd s hs F hF hFb x)
  hol n U F hU hF h1 h2 q := (H.hol n U F hU hF h1 h2 q).add (H'.hol n U F hU hF h1 h2 q)
  tr F ν h1 h2 q := by rw [H.tr F ν h1 h2 q, H'.tr F ν h1 h2 q]

theorem dat_dV {j : ℕ} (x₀ : ℝ) (y : Si (side M j)) : (Differentiable ℂ fun v : MiP.Vc M N => (⟨v.1, v.2.1, v.2.2⟩ : FF M N).dat j x₀ y) ∧ Differentiable ℂ fun v : MiP.Vc M N => (⟨v.1, v.2.1, v.2.2⟩ : FF M N).dat' j x₀ y := by
  have hα : Differentiable ℂ fun v : MiP.Vc M N => v.2.2 := by fun_prop
  have hα' : Differentiable ℂ fun v : MiP.Vc M N => -v.2.2 := by fun_prop
  have hψ : Differentiable ℂ fun v : MiP.Vc M N => v.1 := by fun_prop
  have hψ' : Differentiable ℂ fun v : MiP.Vc M N => v.2.1 := by fun_prop
  exact ⟨ElP.dat_diff x₀ hα hψ hψ' y, ElP.dat_diff x₀ hα' hψ' hψ y⟩

/-- the products of the scalar data one height finer. -/
theorem lc3_dat (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (k : MinC) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - h) ≤ k.c₂ → ∀ (g cD : ℝ), 0 < g → g ≤ gM → 0 < cD → cD ≤ k.c₂ → ∀ m₁ : ℂ,
    Lc3 p g cD h (fun q F => m₁ * ∑ t : Offs, F.dat' (h + 1) p.x₀ (pt (n := side M h) q t) * F.dat (h + 1) p.x₀ (pt (n := side M h) q t)) (‖m₁‖ * (C * (1 / 25 : ℝ) ^ (N - h))) := by
  obtain ⟨C, hC, hD⟩ := CoP.dat_bd (δ := δ) (Mc := Mc) (gM := gM) hδ hMc hg hg1 k
  have hc2 := k.c₂_pos
  refine ⟨max 1 (125 * (9 * (C * k.c₂)) * (9 * (C * k.c₂))), le_max_left _ _, fun M N h _ hh p hpδ hpM hx0 hx g cD hg0 hggM hcD hcD2 m₁ => ?_⟩
  subst hpδ; subst hpM
  refine ⟨fun s hs F hF hFb x => ?_, fun n U F hU hF h1 h2 q => ?_, fun F ν hF hFb q => ?_⟩
  · have key : ∀ t : Offs, s.NB x (fun ω => (F ω).dat (h + 1) p.x₀ (pt (n := side M h) (prj N h x) t)) (9 * (C * k.c₂ * (1 / 5 : ℝ) ^ (N - h))) ∧ s.NB x (fun ω => (F ω).dat' (h + 1) p.x₀ (pt (n := side M h) (prj N h x) t)) (9 * (C * k.c₂ * (1 / 5 : ℝ) ^ (N - h))) := fun t => by
      obtain ⟨z, hz⟩ := MiP.fib_ne (M := M) hh (pt (n := side M h) (prj N h x) t)
      obtain ⟨a1, a2, -⟩ := hD M N h hh.le p.K p.x₀ hx0 hx s (CoP.sys_mono hs hggM) F cD hcD.le (hcD2.trans k.c₂_le) hF hFb (h + 1) (Nat.le_succ h) hh z 0
      rw [hz] at a1 a2
      have hxz : dT (prj N h x) (prj N h z) ≤ 1 := by
        have e : MiP.bls h (pt (n := side M h) (prj N h x) t) = prj N h x := AvP.bl_pt (n := side M h) _ _
        rw [MiP.prj_lt hh z, hz, e, MiP.dT_self]; exact Nat.zero_le _
      have hle : C * cD * (1 / 5 : ℝ) ^ (N - h) ≤ C * k.c₂ * (1 / 5 : ℝ) ^ (N - h) := by gcongr
      exact ⟨nb_near hs hg0.le (hggM.trans hg1) hh.le hxz (a1.mono hle), nb_near hs hg0.le (hggM.trans hg1) hh.le hxz (a2.mono hle)⟩
    refine ((Sys.NB.sum (s := s) (q := x) (univ : Finset Offs) fun t _ => (key t).2.mul (key t).1).const_mul m₁).mono (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h25 : (1 / 5 : ℝ) ^ (N - h) * (1 / 5 : ℝ) ^ (N - h) = (1 / 25 : ℝ) ^ (N - h) := by rw [← mul_pow]; norm_num
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [← h25]
    simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  · have hv : DifferentiableOn ℂ (fun z => MiP.ofF (F z)) U :=
      (differentiableOn_pi.2 fun x => (h1 x).1).prodMk ((differentiableOn_pi.2 fun x => (h1 x).2).prodMk (differentiableOn_pi.2 h2))
    have e3 : ∀ z, F z = (⟨(MiP.ofF (F z)).1, (MiP.ofF (F z)).2.1, (MiP.ofF (F z)).2.2⟩ : FF M N) := fun z => rfl
    have b1 : ∀ y, DifferentiableOn ℂ (fun z => (F z).dat (h + 1) p.x₀ y) U := fun y =>
      ((dat_dV (M := M) (N := N) (j := h + 1) p.x₀ y).1.comp_differentiableOn hv).congr fun z _ => congrArg (fun G : FF M N => G.dat (h + 1) p.x₀ y) (e3 z)
    have b2 : ∀ y, DifferentiableOn ℂ (fun z => (F z).dat' (h + 1) p.x₀ y) U := fun y =>
      ((dat_dV (M := M) (N := N) (j := h + 1) p.x₀ y).2.comp_differentiableOn hv).congr fun z _ => congrArg (fun G : FF M N => G.dat' (h + 1) p.x₀ y) (e3 z)
    exact (DifferentiableOn.fun_sum fun t _ => (b2 _).mul (b1 _)).const_mul m₁
  · have e0 : OnS.wI (M := M) h h ν = ev _ ν := by show 5 ^ (h - h) • ev _ ν = _; rw [Nat.sub_self, pow_zero, one_smul]
    refine congrArg (m₁ * ·) (Finset.sum_congr rfl fun t _ => ?_)
    have e2 := (OnS.blkI M h ν).p q t
    rw [e0] at e2
    rw [e2]
    obtain ⟨a1, a2⟩ := OnS.dat_sh (h := h) (ν := ν) (Nat.le_succ h) hh p.x₀ F (pt (n := side M h) q t)
    exact congrArg₂ (· * ·) a2 a1

/-- **the sum rule**: the sum of the coefficients over the cubes does not depend on the site. -/
theorem kq_rule {p : Par M N} (hgM : 0 < gM) (hF1 : MinF1 p.δ p.Mc gM k) (hc₀ : p.c₀ = k.c₀) (hM : 2 * k.M₁ ∣ M) (hl : l ≤ N) (hx : 0 ≤ p.x₀) (hx' : p.x₀ * 5 ^ (N - l) ≤ k.c₂) {g cD B : ℝ} {f : Si (side M l) → FF M N → ℂ} (H : Lc3 p g cD l f B)
    {τ : ℝ} (h0 : 0 < τ) (hτ : τ ≤ k.c₂) (hτD : k.Cm * τ ≤ cD) (x : Si (side M l)) : ∑ q, p.kq l f q x = p.aX l f := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - l) := by positivity
  set R : ℝ := τ * (1 / 5 : ℝ) ^ (N - l) with hR
  have hR0 : 0 < R := by positivity
  have hle : k.Cm * τ ≤ k.c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hτ (zero_le_one.trans k.Cm_le)
    linarith [k.small.1, k.c₀_pos]
  have hone : ∀ (ν : Fin 3) (q x : Si (side M l)), p.kq l f (q + ev _ ν) (x + ev _ ν) = p.kq l f q x := fun ν q x => by
    have e0 : OnS.wI (M := M) l l ν = ev _ ν := by show 5 ^ (l - l) • ev _ ν = _; rw [Nat.sub_self, pow_zero, one_smul]
    have key : ∀ r ∈ Metric.ball (0 : ℂ) R, ∀ t ∈ Metric.ball (0 : ℂ) R, f (q + ev _ ν) (solv p.K l p.x₀ p.c₀ (fun _ => r) (fun y => if y = x + ev _ ν then t else 0) 0) = f q (solv p.K l p.x₀ p.c₀ (fun _ => r) (fun y => if y = x then t else 0) 0) := fun r hr t ht => by
      have hzt : ∀ x : Si (side M l), ∀ y, ‖(fun y => if y = x then t else 0 : Sc M l) y‖ ≤ τ * (1 / 5 : ℝ) ^ (N - l) := fun x y => by
        have := mem_ball_zero_iff.1 ht
        dsimp only; split_ifs
        · linarith
        · rw [norm_zero]; linarith
      obtain ⟨a1, a2, a3⟩ := solv_ok (ζ := fun _ => r) (a := 0) hgM hF1 hM hl p.K hx hx' h0.le hτ (fun _ => (mem_ball_zero_iff.1 hr).le) (hzt x) (fun b => by rw [Pi.zero_apply, norm_zero]; positivity)
      rw [hc₀]
      set G := solv p.K l p.x₀ k.c₀ (fun _ => r) (fun y => if y = x then t else 0) 0 with hG
      have c1 := OnS.crit_sh (h := l) (ν := ν) le_rfl hl a1
      rw [e0] at c1
      have e1 : (fun y : Si (side M l) => if y - ev _ ν = x then t else 0) = fun y => if y = x + ev _ ν then t else 0 := funext fun y => by simp only [sub_eq_iff_eq_add]
      have e2 : OnS.shB (ev _ ν) (0 : Bf M l) = 0 := rfl
      rw [e1, e2] at c1
      have c2 := TaP.solv_eq hF1 hM hl p.K hx hx' c1 (MiP.FBd.mono' (OnS.fbd_sh _ a3) hle)
      rw [c2]
      exact H.tr G ν a2 (MiP.FBd.mono' a3 hτD) q
    have hn : Metric.ball (0 : ℂ) R ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds _ hR0
    unfold Par.kq
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hn] with t ht
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hn] with r hr
    exact key r hr t ht
  let Sx : Si (side M l) → ℂ := fun x => ∑ q, p.kq l f q x
  have hS : ∀ ν x, Sx (x + ev _ ν) = Sx x := fun ν x => by
    show ∑ q, p.kq l f q (x + ev _ ν) = ∑ q, p.kq l f q x
    rw [← Equiv.sum_comp (Equiv.addRight (ev (side M l) ν)) fun q => p.kq l f q (x + ev _ ν)]
    exact Finset.sum_congr rfl fun q _ => hone ν q x
  have hSn : ∀ ν (j : ℕ) x, Sx (x + j • ev _ ν) = Sx x := fun ν j => by
    induction j with
    | zero => intro x; rw [zero_nsmul, add_zero]
    | succ j ih => intro x; rw [succ_nsmul, ← add_assoc, hS, ih]
  show Sx x = Sx 0
  rw [ElP.vec_eq x, hSn, hSn, ← zero_add ((x 0).val • ev _ 0), hSn]
end

end TyR

namespace TyR

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

theorem Loc_mono {M N : ℕ} [NeZero M] {p : Par M N} {gf cD cD' B : ℝ} {l : ℕ} {f : Si (side M l) → FF M N → ℂ} (H : Loc p gf cD l f B) (h : cD' ≤ cD) : Loc p gf cD' l f B where
  bd s hs F hF hFb x := H.bd s hs F hF (MiP.FBd.mono' hFb h) x
  hol n U F hU hF h1 h2 q := H.hol n U F hU (fun z hz => ⟨(hF z hz).1, MiP.FBd.mono' (hF z hz).2 h⟩) h1 h2 q
  gauge F F' lam h1 h2 h3 h4 h5 h6 q := H.gauge F F' lam h1 h2 (MiP.FBd.mono' h3 h) (MiP.FBd.mono' h4 h) h5 h6 q
  conj F h1 h2 q := H.conj F h1 (MiP.FBd.mono' h2 h) q
  trans F v h1 h2 q := H.trans F v h1 (MiP.FBd.mono' h2 h) q
  real F h1 h2 h3 q := H.real F h1 (MiP.FBd.mono' h2 h) h3 q

/-- the coefficient of the relevant part is the sum of the coefficients of the densities of the step. -/
theorem mm_eq {h : ℕ} (hh : h < g.N) : P.p.mm P.μ₀ h = P.p.aX h (P.ff h) := by
  have e : g.N - h = (g.N - (h + 1)) + 1 := by omega
  unfold Par.mm
  rw [e]; rfl

theorem sharp_win (H : P.Good A K cR 1) (h : ℕ) (hP : 0 < P.P1 h) : IsWin (P.p.chi h) (P.P1 h) := by
  have e : P.p.chi h = fun r => if |r| ≤ P.P1 h then 1 else 0 := funext fun r => H.chi h r
  rw [e]
  refine ⟨Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const, fun r => ?_, fun r hr => ite_eq_left hr, fun r hr => ite_eq_right (by linarith)⟩
  split_ifs <;> norm_num
end

end TyR

open TyR in
/-- **the coefficients of the relevant part**: weighted sums over the sites, the size of `m`, the sum rule. -/
theorem krSum [LamR] : KrSum := by
  intro δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  obtain ⟨g₁, hg₁, hg₁64, hS⟩ := stepOne osgood δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  obtain ⟨C, hC, hdat⟩ := lc3_dat hδ hMc hgM hgM1 k
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, g₁, hg₁, fun A hA e1 e2 e3 e4 hγ₁ κ₁ ε _ _ => ?_⟩
  have hγ := hA.γ_pos
  have hγM : A.γ ≤ gM := by linarith
  have hγ1 : A.γ ≤ 1 := hγM.trans hgM1
  obtain ⟨cs, hcs, hcs2, hS⟩ := hS A.γ hγ hγ₁
  set cD : ℝ := min A.cD cs with hcD
  have hcD0 : 0 < cD := lt_min hA.cD_pos hcs
  have hcD1 : cD ≤ A.cD := min_le_left _ _
  have hcD2 : cD ≤ k.c₂ := (min_le_right _ _).trans hcs2
  obtain ⟨ε₁, Pm, Cs, hε₁, hPm, hCs, hS⟩ := hS cD hcD0 (min_le_right _ _)
  have hCW := hA.CW_le
  have hCm := k.Cm_le
  set Bf : ℝ := Cs + A.CW * C with hBf
  have hBf0 : 0 < Bf := by positivity
  set τ : ℝ := cD / (2 * k.Cm) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : k.Cm * (2 * τ) = cD := by rw [hτ]; field_simp
  have hτ2 : 2 * τ ≤ cD := by rw [← hτ1]; exact le_mul_of_one_le_left (by positivity) hCm
  refine ⟨1, max (max 1 Pm) (max A.CW (24 * Bf / τ ^ 2)), le_rfl, (le_max_left _ _).trans (le_max_left _ _), fun K hK => ⟨1, one_pos, fun cR _ _ => ?_⟩⟩
  have hK1 : 1 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hKP : Pm ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hKW : A.CW ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKB : 24 * Bf / τ ^ 2 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK0 : 0 < K := by linarith
  set η₀ : ℝ := min (min 1 cD) (ε₁ / (K ^ 6 + A.CW * K ^ 2)) with hη₀
  have hη0 : 0 < η₀ := lt_min (lt_min one_pos hcD0) (by positivity)
  have hη1 : η₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηc : η₀ ≤ cD := (min_le_left _ _).trans (min_le_right _ _)
  have hηe : (K ^ 6 + A.CW * K ^ 2) * η₀ ≤ ε₁ := by
    have : η₀ ≤ ε₁ / (K ^ 6 + A.CW * K ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨η₀, hη0, fun M κ _ g P hP h hh => ?_⟩
  have hP1 := Good_mono hη0 hη1 hP
  have hL1 : 1 ≤ P.LL (h + 1) := GeP.LL_ge hP1 hh
  have q1 : P.p.δ = δ := hP.hδ.trans e1
  have q2 : P.p.Mc = Mc := hP.hMc.trans e2
  have q3 : P.p.c₀ = k.c₀ := by rw [hP.hc₀, e4]
  have q4 : 2 * k.M₁ ∣ M := by rw [← e4]; exact hP.div
  have hxh : ∀ i, P.p.x₀ * 5 ^ (g.N - i) ≤ cD := fun i =>
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le).trans hP.x_le).trans hηc
  have heh : P.p.eh (h + 1) = P.p.ek h := rfl
  have hek : 0 < P.p.ek h := by unfold Par.ek; have := hP.e_pos; positivity
  have hL := fun m hm => L_small hη1 hη0 hP (i := h + 1) hh (m := m) hm
  have hP1e : P.P1 h = K ^ 2 * P.LL (h + 1) ^ 8 := hP.P1_eq h
  have hpk1 : 1 ≤ P.LL (h + 1) ^ 8 := one_le_pow₀ hL1
  have hKP1 : K ≤ P.P1 h := by rw [hP1e]; nlinarith [mul_le_mul hK1 hK1 zero_le_one hK0.le, mul_le_mul_of_nonneg_left hpk1 (sq_nonneg K)]
  -- the densities of the step
  have hOK : P.p.StepOK δ Mc k cD h (P.P1 h) := ⟨q1, q2, q3, hP.e_pos, hP.x_pos.le, hxh h, q4, sharp_win hP1 h (by linarith)⟩
  have hsm : (P.P1 h ^ 3 + A.CW * P.P1 h) * P.p.ek h ≤ ε₁ := by
    refine le_trans ?_ hηe
    rw [hP1e]
    have h24 := hL 24 (by norm_num)
    have h8 := hL 8 (by norm_num)
    rw [heh] at h24 h8
    calc _ = K ^ 6 * (P.LL (h + 1) ^ 24 * P.p.ek h) + A.CW * K ^ 2 * (P.LL (h + 1) ^ 8 * P.p.ek h) := by ring
      _ ≤ K ^ 6 * η₀ + A.CW * K ^ 2 * η₀ := by gcongr
      _ = _ := by ring
  have hW := Loc_mono (hP.flow (h + 1) hh).1 hcD1
  have hSS := (hS M g.N h hh P.p (P.P1 h) hOK (hKP.trans hKP1)).1 (P.p.WW P.μ₀ (h + 1)) A.CW (by linarith) hsm hW
  have hff : Lc3 P.p A.γ cD h (P.ff h) Bf := by
    have h1 := (Lc3.of_loc hh.le hSS).add (hdat M g.N h hh P.p q1 q2 hP.x_pos.le ((hxh h).trans hcD2) A.γ cD hγ hγM hcD0 hcD2 (P.p.mm P.μ₀ (h + 1)))
    have h2 : Cs + ‖P.p.mm P.μ₀ (h + 1)‖ * (C * (1 / 25 : ℝ) ^ (g.N - h)) ≤ Bf := by
      have h3 := (hP.flow (h + 1) hh).2
      have e : g.N - h = (g.N - (h + 1)) + 1 := by omega
      have h4 : (25 : ℝ) ^ (g.N - (h + 1)) * (1 / 25 : ℝ) ^ (g.N - (h + 1)) = 1 := by rw [← mul_pow]; norm_num
      have h5 : ‖P.p.mm P.μ₀ (h + 1)‖ * (C * (1 / 25 : ℝ) ^ (g.N - h)) ≤ A.CW * C := by
        calc _ ≤ A.CW * 25 ^ (g.N - (h + 1)) * (C * (1 / 25 : ℝ) ^ (g.N - h)) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = A.CW * C * ((25 : ℝ) ^ (g.N - (h + 1)) * (1 / 25 : ℝ) ^ (g.N - (h + 1))) * (1 / 25) := by rw [e, pow_succ]; ring
          _ = A.CW * C * (1 / 25) := by rw [h4, mul_one]
          _ ≤ A.CW * C := by have : 0 ≤ A.CW * C := by positivity
                             linarith
      linarith
    exact ⟨fun s hs F hF hFb x => (h1.bd s hs F hF hFb x).mono h2, h1.hol, h1.tr⟩
  have f1 : MinF1 P.p.δ P.p.Mc gM k := by rw [q1, q2]; exact hF1
  have f2 : MinHol P.p.δ P.p.Mc k := by rw [q1, q2]; exact hHol
  intro q
  refine ⟨?_, ?_, fun x => ?_⟩
  · have h1 := kq_sum hgM f1 f2 q3 q4 hh.le hP.x_pos.le ((hxh h).trans hcD2) hγ hγM hγ1 hff.bd hff.hol hτ0 (hτ2.trans hcD2) hτ1.le q
    refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Real.exp_pos _).le) (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right hKB (by positivity)
  · refine (Complex.abs_re_le_norm _).trans ((hP.flow h hh.le).2.trans ?_)
    exact mul_le_mul_of_nonneg_right hKW (by positivity)
  · have hτ3 : k.Cm * τ ≤ cD := by
      rw [← hτ1]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h1 := kq_rule hgM f1 q3 q4 hh.le hP.x_pos.le ((hxh h).trans hcD2) hff hτ0 (by linarith) hτ3 x
    show ∑ q, (P.p.kq h (P.ff h) q x).re = (P.p.mm P.μ₀ h).re
    rw [← Complex.re_sum, h1, mm_eq hh]

end

end PaperLean

#print axioms PaperLean.tayLo
#print axioms PaperLean.krSum
#print axioms PaperLean.tayReg
