import PaperIndG
import PaperCooProof
import PaperIrrProof
import PaperTayRProof
import PaperGeoProof
import PaperSchProof
import PaperElpProof
import PaperUnrProof
import PaperStepOneProof
import PaperStepWProof
import PaperAdmProof

/-!
# Holomorphic functions of several variables are smooth; measurable dependence of first and second derivatives
-/

set_option autoImplicit false

open Finset MeasureTheory Filter
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

/-- the remainder of first order of a bounded holomorphic function. -/
theorem rem_two {φ : ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ φ (Metric.ball 0 ρ)) (hB : ∀ s ∈ Metric.ball (0 : ℂ) ρ, ‖φ s‖ ≤ B) {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) ρ) :
    ‖φ s - φ 0 - s * deriv φ 0‖ ≤ (2 * ((2 * B + 1) / ρ) + 1) / ρ * ‖s‖ ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  have h1 : Set.MapsTo φ (Metric.ball 0 ρ) (Metric.ball (φ 0) (2 * B + 1)) := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm]
    have := (norm_sub_le (φ z) (φ 0)).trans (add_le_add (hB z hz) (hB 0 h0))
    linarith
  have h1' : Set.MapsTo φ (Metric.ball 0 ρ) (Metric.closedBall (φ 0) (2 * B + 1)) := fun z hz => Metric.ball_subset_closedBall (h1 hz)
  have h2 : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖dslope φ 0 z‖ ≤ (2 * B + 1) / ρ := fun z hz => Complex.norm_dslope_le_div_of_mapsTo_ball hd (by first | exact h1 | exact h1') hz
  have h3 : DifferentiableOn ℂ (dslope φ 0) (Metric.ball 0 ρ) := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h0)).2 hd
  have h4 : Set.MapsTo (dslope φ 0) (Metric.ball 0 ρ) (Metric.closedBall (dslope φ 0 0) (2 * ((2 * B + 1) / ρ) + 1)) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := (norm_sub_le (dslope φ 0 z) (dslope φ 0 0)).trans (add_le_add (h2 z hz) (h2 0 h0))
    linarith
  have h5 := Complex.dist_le_div_mul_dist_of_mapsTo_ball h3 h4 hs
  rw [dist_eq_norm, dist_zero_right] at h5
  have h6 : φ s - φ 0 - s * deriv φ 0 = s * (dslope φ 0 s - dslope φ 0 0) := by
    rw [dslope_same]
    have := sub_smul_dslope φ 0 s
    rw [sub_zero, smul_eq_mul] at this
    linear_combination -this
  rw [h6, norm_mul]
  calc _ ≤ ‖s‖ * ((2 * ((2 * B + 1) / ρ) + 1) / ρ * ‖s‖) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
    _ = _ := by ring

/-- a partial derivative of a holomorphic function is holomorphic. -/
theorem part_diff (n : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U) (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f U) (v : Fin n → ℂ) (hv : ‖v‖ ≤ 1) : DifferentiableOn ℂ (fun z => fderiv ℂ f z v) U := by
  -- the bound on a ball
  have hb : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z (2 * r) ⊆ U ∧ ∃ B : ℝ, ∀ w ∈ Metric.closedBall z (2 * r), ‖f w‖ ≤ B := fun z hz => by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
    have hs : Metric.closedBall z (2 * (r / 4)) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hrU
    obtain ⟨B, hB⟩ := (isCompact_closedBall z (2 * (r / 4))).exists_bound_of_continuousOn (hf.continuousOn.mono hs)
    exact ⟨r / 4, by positivity, hs, B, hB⟩
  -- the lines
  have hl : ∀ z ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall z (2 * r) ⊆ U → ∀ B : ℝ, (∀ w ∈ Metric.closedBall z (2 * r), ‖f w‖ ≤ B) → ∀ w ∈ Metric.ball z r,
      DifferentiableOn ℂ (fun s : ℂ => f (w + s • v)) (Metric.ball 0 r) ∧ (∀ s ∈ Metric.ball (0 : ℂ) r, ‖f (w + s • v)‖ ≤ B) ∧ deriv (fun s : ℂ => f (w + s • v)) 0 = fderiv ℂ f w v := fun z hz r hr hs B hB w hw => by
    have hin : ∀ s ∈ Metric.ball (0 : ℂ) r, w + s • v ∈ Metric.closedBall z (2 * r) := fun s hs => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff] at hs
      calc ‖w + s • v - z‖ = ‖(w - z) + s • v‖ := by congr 1; abel
        _ ≤ ‖w - z‖ + ‖s‖ * ‖v‖ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_smul_le _ _))
        _ ≤ r + r * 1 := add_le_add hw.le (mul_le_mul hs.le hv (norm_nonneg _) hr.le)
        _ = 2 * r := by ring
    have hc : Differentiable ℂ fun s : ℂ => w + s • v := by fun_prop
    refine ⟨hf.comp hc.differentiableOn fun s hs' => hs (hin s hs'), fun s hs' => hB _ (hin s hs'), ?_⟩
    have hwU : w ∈ U := by have := hs (hin 0 (Metric.mem_ball_self hr)); rwa [zero_smul, add_zero] at this
    have h1 : HasFDerivAt f (fderiv ℂ f w) (w + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]; exact ((hf w hwU).differentiableAt (hU.mem_nhds hwU)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℂ => w + s • v) v 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
      simpa using this
    exact (h1.comp_hasDerivAt (0 : ℂ) h2).deriv
  refine osgood n U _ hU (fun z hz => ?_) fun z hz j => ?_
  · obtain ⟨r, hr, hs, B, hB⟩ := hb z hz
    refine ⟨r, hr, B / (r / 2), fun w hw => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hl z hz r hr hs B hB w hw
    rw [← h3]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun s hs' => h2 s ?_
    · exact (h1.mono (Metric.closedBall_subset_ball (by linarith))).diffContOnCl_ball (Set.Subset.refl _)
    · rw [mem_sphere_zero_iff_norm] at hs'; rw [mem_ball_zero_iff, hs']; linarith
  · obtain ⟨r, hr, hs, B, hB⟩ := hb z hz
    set S := Metric.ball (z j) r with hS
    have hup : ∀ t ∈ S, Function.update z j t ∈ Metric.ball z r := fun t ht => by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
      intro i
      by_cases hi : i = j
      · subst hi; rw [Pi.sub_apply, Function.update_self]; rwa [hS, Metric.mem_ball, dist_eq_norm] at ht
      · rw [Pi.sub_apply, Function.update_of_ne hi, sub_self, norm_zero]; exact hr
    have hud : Differentiable ℂ fun t : ℂ => Function.update z j t := by
      refine differentiable_pi.2 fun i => ?_
      by_cases hi : i = j
      · subst hi; simp only [Function.update_self]; exact differentiable_id
      · simp only [Function.update_of_ne hi]; exact differentiable_const _
    set C := (2 * ((2 * B + 1) / r) + 1) / r with hC
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z (Metric.mem_closedBall_self (by positivity)))
    have hC0 : 0 ≤ C := by positivity
    let a : ℕ → ℂ := fun m => ((r / 2 / ((m : ℝ) + 1) : ℝ) : ℂ)
    have ha : ∀ m, ‖a m‖ = r / 2 / ((m : ℝ) + 1) := fun m => by
      show ‖((_ : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have ha0 : ∀ m, a m ≠ 0 := fun m => by
      rw [← norm_ne_zero_iff, ha]; positivity
    have har : ∀ m, a m ∈ Metric.ball (0 : ℂ) r := fun m => by
      rw [mem_ball_zero_iff, ha, div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hlim : TendstoUniformlyOn (fun (m : ℕ) (t : ℂ) => (a m)⁻¹ * (f (Function.update z j t + a m • v) - f (Function.update z j t))) (fun t => fderiv ℂ f (Function.update z j t) v) atTop S := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h1 : Tendsto (fun m : ℕ => C * (r / 2 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun m : ℕ => r / 2 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa using h2.const_mul C
      filter_upwards [h1.eventually (gt_mem_nhds hε)] with m hm t ht
      obtain ⟨g1, g2, g3⟩ := hl z hz r hr hs B hB _ (hup t ht)
      have g4 := rem_two hr g1 g2 (har m)
      rw [g3, zero_smul, add_zero] at g4
      rw [dist_comm, dist_eq_norm]
      have e : (a m)⁻¹ * (f (Function.update z j t + a m • v) - f (Function.update z j t)) - fderiv ℂ f (Function.update z j t) v =
          (a m)⁻¹ * (f (Function.update z j t + a m • v) - f (Function.update z j t) - a m * fderiv ℂ f (Function.update z j t) v) := by
        rw [mul_sub (a m)⁻¹ (_ - _), ← mul_assoc, inv_mul_cancel₀ (ha0 m), one_mul]
      rw [e, norm_mul, norm_inv]
      refine lt_of_le_of_lt ?_ hm
      have hn : 0 < ‖a m‖ := norm_pos_iff.2 (ha0 m)
      calc _ ≤ ‖a m‖⁻¹ * (C * ‖a m‖ ^ 2) := mul_le_mul_of_nonneg_left g4 (inv_nonneg.2 hn.le)
        _ = C * ‖a m‖ := by field_simp
        _ = _ := by rw [ha]
    have hdiff : DifferentiableOn ℂ (fun t => fderiv ℂ f (Function.update z j t) v) S := by
      refine hlim.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun m => ?_) Metric.isOpen_ball
      refine DifferentiableOn.const_mul (DifferentiableOn.sub ?_ ?_) _
      · refine hf.comp (hud.add_const _).differentiableOn fun t ht => ?_
        have h1 := hup t ht
        refine hs ?_
        have h2 := har m
        rw [Metric.mem_ball, dist_eq_norm] at h1
        rw [mem_ball_zero_iff] at h2
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖Function.update z j t + a m • v - z‖ = ‖(Function.update z j t - z) + a m • v‖ := by congr 1; abel
          _ ≤ ‖Function.update z j t - z‖ + ‖a m‖ * ‖v‖ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_smul_le _ _))
          _ ≤ r + r * 1 := add_le_add h1.le (mul_le_mul h2.le hv (norm_nonneg _) hr.le)
          _ = 2 * r := by ring
      · refine hf.comp hud.differentiableOn fun t ht => hs ?_
        exact Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall (hup t ht))
    exact (hdiff (z j) (Metric.mem_ball_self hr)).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- holomorphic functions of several variables are smooth. -/
theorem hol_smooth_fin (n : ℕ) (m : ℕ) : ∀ (U : Set (Fin n → ℂ)), IsOpen U → ∀ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f U → ContDiffOn ℂ m f U := by
  induction m with
  | zero => intro U _ f hf; exact contDiffOn_zero.2 hf.continuousOn
  | succ m ih =>
    intro U hU f hf
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hf, fun h => absurd h (by simp), ?_⟩
    have h1 : ∀ i : Fin n, ContDiffOn ℂ m (fun z => fderiv ℂ f z (Pi.single i 1)) U := fun i => ih U hU _ (part_diff n U hU f hf _ (by
      rw [Pi.norm_single]; simp))
    have e : fderiv ℂ f = fun z => ∑ i : Fin n, (fderiv ℂ f z (Pi.single i 1)) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) := funext fun z => by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [ContinuousLinearMap.sum_apply]
      conv_lhs => rw [show w = ∑ i, w i • (Pi.single i (1 : ℂ) : Fin n → ℂ) from by
        funext j; rw [Finset.sum_apply]; simp [Pi.single_apply]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [e]
    exact ContDiffOn.sum fun i _ => (h1 i).smul contDiffOn_const

theorem hol_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Set E} (hV : IsOpen V) {f : E → ℂ} (hf : DifferentiableOn ℂ f V) (m : ℕ) : ContDiffOn ℂ m f V := by
  set φ : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (Module.finBasis ℂ E).equivFunL with hφ
  have h1 : IsOpen (φ.symm ⁻¹' V) := hV.preimage φ.symm.continuous
  have h2 := hol_smooth_fin _ m _ h1 (f ∘ φ.symm) (hf.comp φ.symm.differentiable.differentiableOn fun y hy => hy)
  have h3 := h2.comp (φ.contDiff.contDiffOn (s := V)) fun y hy => by
    show φ.symm (φ y) ∈ V
    rwa [φ.symm_apply_apply]
  refine h3.congr fun y _ => ?_
  show f y = f (φ.symm (φ y))
  rw [φ.symm_apply_apply]

/-! ## measurable derivatives -/

section
variable {X L : Type} [MeasurableSpace X] [Fintype L]

/-- the difference quotient of first order, in the limit. -/
def D1 (f : X → (L → ℝ) → ℝ) (x : X) (l : L → ℝ) (u : L) : ℝ := limsup (fun n : ℕ => ((n : ℝ) + 1) * (f x (l + ((n : ℝ) + 1)⁻¹ • Pi.single u (1 : ℝ)) - f x l)) atTop
def D2 (f : X → (L → ℝ) → ℝ) (x : X) (u u' : L) : ℝ := limsup (fun n : ℕ => ((n : ℝ) + 1) * (D1 f x (((n : ℝ) + 1)⁻¹ • Pi.single u (1 : ℝ)) u' - D1 f x 0 u')) atTop

theorem ms_D1 {f : X → (L → ℝ) → ℝ} (hf : ∀ l, Measurable fun x => f x l) (l : L → ℝ) (u : L) : Measurable fun x => D1 f x l u :=
  Measurable.limsup fun n => measurable_const.mul ((hf _).sub (hf _))
theorem ms_D2 {f : X → (L → ℝ) → ℝ} (hf : ∀ l, Measurable fun x => f x l) (u u' : L) : Measurable fun x => D2 f x u u' :=
  Measurable.limsup fun n => measurable_const.mul ((ms_D1 hf _ _).sub (ms_D1 hf _ _))

theorem lim_quot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (L → ℝ) → E} {l : L → ℝ} (h : DifferentiableAt ℝ f l) (v : L → ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (f (l + ((n : ℝ) + 1)⁻¹ • v) - f l)) atTop (𝓝 (fderiv ℝ f l v)) :=
  h.hasFDerivAt.lim v (c := fun n : ℕ => ((n : ℝ) + 1)) (tendsto_norm_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

theorem D1_eq {f : X → (L → ℝ) → ℝ} {x : X} {l : L → ℝ} (h : DifferentiableAt ℝ (f x) l) (u : L) : D1 f x l u = fderiv ℝ (f x) l (Pi.single u 1) :=
  (lim_quot h (Pi.single u (1 : ℝ))).limsup_eq

theorem dv1_eq {f : X → (L → ℝ) → ℝ} {x : X} (h : ContDiffAt ℝ 2 (f x) 0) (u : L) : dv1 (f x) u = D1 f x 0 u :=
  (D1_eq (h.differentiableAt (by norm_num)) u).symm

theorem dv2_eq {f : X → (L → ℝ) → ℝ} {x : X} (h : ContDiffAt ℝ 2 (f x) 0) (u u' : L) : dv2 (f x) u u' = D2 f x u u' := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ (f x)) 0 := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := lim_quot h1 (Pi.single u (1 : ℝ))
  have h3 : ∀ᶠ l in 𝓝 (0 : L → ℝ), DifferentiableAt ℝ (f x) l := (h.eventually (by norm_num)).mono fun l hl => hl.differentiableAt (by norm_num)
  have h4 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ • Pi.single u (1 : ℝ) : L → ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.smul_const (Pi.single u (1 : ℝ) : L → ℝ)
  have h5 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (D1 f x (((n : ℝ) + 1)⁻¹ • Pi.single u (1 : ℝ)) u' - D1 f x 0 u')) atTop (𝓝 (dv2 (f x) u u')) := by
    have h6 := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single u' (1 : ℝ) : L → ℝ)).continuous.tendsto _).comp h2
    refine h6.congr' ?_
    filter_upwards [h4.eventually h3] with n hn
    rw [D1_eq hn, D1_eq h3.self_of_nhds]
    simp [mul_sub]
  exact h5.limsup_eq.symm

end

end

end LaP
end PaperLean

/-!
# Local functions at the critical configuration of the folded data: gauge invariance, measurability, smoothness
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT)

variable {M N : ℕ} [NeZero M]
variable [LamR]
variable {p : Par M N} {k : MinC} {gM g cD : ℝ} {l : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

theorem cF_gq (p : Par M N) (l s : ℕ) (f : Si (side M l) → FF M N → ℂ) (Y : Yy (side M l)) (q : Si (side M l)) :
    f q (p.cF l s Y q) = IrP.gq p l f q (p.fz l s Y q) (CeP.cj (p.fz l s Y q)) (p.fa l s Y q) := rfl

theorem sm_rgl {s : ℕ} {τ τ' : ℝ} {Y : Yy (side M l)} {q : Si (side M l)} (h : p.Rgl l s τ Y q) (hτ : τ ≤ τ') : IrP.Sm N l τ' (p.fz l s Y q) (CeP.cj (p.fz l s Y q)) (p.fa l s Y q) := by
  have h5 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (N - l) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hτ h5
  exact ⟨fun y => (h.1 y).trans h1, fun y => by unfold CeP.cj; rw [RCLike.norm_conj]; exact (h.1 y).trans h1, fun b => (h.2 b).trans h1⟩

theorem rgl_mono {s : ℕ} {τ τ' : ℝ} {Y : Yy (side M l)} {q : Si (side M l)} (h : p.Rgl l s τ Y q) (hτ : τ ≤ τ') : p.Rgl l s τ' Y q := by
  have h5 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (N - l) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hτ h5
  exact ⟨fun y => (h.1 y).trans h1, fun b => (h.2 b).trans h1⟩

/-- the value at a configuration multiplied by a constant phase. -/
theorem loc_ph (H : IrP.Cx p k gM g cD l f B) {F : FF M N} (hF : p.CritF l F) (hb : FBd N l (SysPt _) (fun _ => F) cD) (c : Circle) (q : Si (side M l)) :
    f q (CeP.phF (c : ℂ) ((starRingEnd ℂ) (c : ℂ)) F) = f q F := by
  have hc := CeP.cir_mul c
  have hc' : ‖(starRingEnd ℂ) (c : ℂ)‖ = 1 := by rw [RCLike.norm_conj, Circle.norm_coe]
  have d1 : ∀ y, (CeP.phF (c : ℂ) ((starRingEnd ℂ) (c : ℂ)) F).dat l p.x₀ y = (c : ℂ) * F.dat l p.x₀ y := fun y => CeP.dat_c hc F.α F.ψ F.ψ' y
  have d2 : ∀ y, (CeP.phF (c : ℂ) ((starRingEnd ℂ) (c : ℂ)) F).dat' l p.x₀ y = (starRingEnd ℂ) (c : ℂ) * F.dat' l p.x₀ y := fun y => CeP.dat_c (by rw [mul_comm]; exact hc) (-F.α) F.ψ' F.ψ y
  have e1 : Complex.exp (Complex.I * (Complex.arg (c : ℂ) : ℝ)) = (c : ℂ) := by
    rw [mul_comm, ← Circle.coe_exp, Circle.exp_arg]
  have e2 : Complex.exp (-Complex.I * ((-Complex.arg (c : ℂ) : ℝ) : ℂ)) = (c : ℂ) := by
    rw [show -Complex.I * ((-Complex.arg (c : ℂ) : ℝ) : ℂ) = Complex.I * (Complex.arg (c : ℂ) : ℝ) by push_cast; ring]; exact e1
  have e3 : Complex.exp (Complex.I * ((-Complex.arg (c : ℂ) : ℝ) : ℂ)) = (starRingEnd ℂ) (c : ℂ) := by
    have h1 := congrArg (starRingEnd ℂ) e1
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal] at h1
    rw [← h1]; congr 1; push_cast; ring
  refine H.loc.gauge F _ (fun _ => -Complex.arg (c : ℂ)) hF ?_ hb (CeP.fbd_c (Circle.norm_coe _) hc' hb) (fun y => ⟨?_, ?_⟩) (fun b => ?_) q
  · have h1 := CeP.crit_c hc hF
    have e4 : (fun x => (c : ℂ) * F.dat l p.x₀ x) = (CeP.phF (c : ℂ) ((starRingEnd ℂ) (c : ℂ)) F).dat l p.x₀ := (funext d1).symm
    have e5 : (fun x => (starRingEnd ℂ) (c : ℂ) * F.dat' l p.x₀ x) = (CeP.phF (c : ℂ) ((starRingEnd ℂ) (c : ℂ)) F).dat' l p.x₀ := (funext d2).symm
    rw [e4, e5] at h1
    exact h1
  · rw [d1, e2]
  · rw [d2, e3]
  · show Qb N l F.α b = _
    simp

/-- **gauge invariance.** -/
theorem cF_inv (H : IrP.Cx p k gM g cD l f B) {s : ℕ} {τ : ℝ} (hτ : τ ≤ IrP.tt k cD) {Y : Yy (side M l)} {q : Si (side M l)} (h : p.Rgl l s τ Y q) (lam : Si (side M l) → Circle) :
    f q (p.cF l s (gY lam Y) q) = f q (p.cF l s Y q) := by
  rw [CeP.cF_gauge p H.f1 H.hc₀ H.hd H.hl H.hx0 H.hx' s lam Y q]
  have h1 := H.sol (sm_rgl h hτ)
  exact loc_ph H (H.critF h1.1) h1.2.1 (lam q) q

/-! ## smoothness in the data -/

abbrev Dx (M l : ℕ) := Sc M l × Sc M l × Bf M l

/-- the open set of small data. -/
def Vo (N l : ℕ) (T : ℝ) : Set (Dx M l) := {d | (∀ y, ‖d.1 y‖ < T * lu N l) ∧ (∀ y, ‖d.2.1 y‖ < T * lu N l) ∧ ∀ b, ‖d.2.2 b‖ < T * lu N l}

theorem Vo_open (T : ℝ) : IsOpen (Vo (M := M) N l T) := by
  have e : Vo (M := M) N l T = (⋂ y, {d | ‖d.1 y‖ < T * lu N l}) ∩ ((⋂ y, {d | ‖d.2.1 y‖ < T * lu N l}) ∩ ⋂ b, {d | ‖d.2.2 b‖ < T * lu N l}) := by ext d; simp [Vo]
  rw [e]
  refine (isOpen_iInter_of_finite fun y => isOpen_lt ?_ continuous_const).inter ((isOpen_iInter_of_finite fun y => isOpen_lt ?_ continuous_const).inter (isOpen_iInter_of_finite fun b => isOpen_lt ?_ continuous_const))
  · exact ((continuous_apply y).comp continuous_fst).norm
  · exact ((continuous_apply y).comp (continuous_fst.comp continuous_snd)).norm
  · exact ((continuous_apply b).comp (continuous_snd.comp continuous_snd)).norm

theorem gq_smooth (H : IrP.Cx p k gM g cD l f B) (q : Si (side M l)) (m : ℕ) : ContDiffOn ℂ m (fun d : Dx M l => IrP.gq p l f q d.1 d.2.1 d.2.2) (Vo N l (IrP.tt k cD)) := by
  refine hol_smooth (Vo_open _) ?_ m
  refine H.hol (Vo_open _) (fun d hd => ⟨fun y => (hd.1 y).le, fun y => (hd.2.1 y).le, fun b => (hd.2.2 b).le⟩) (fun y => ?_) (fun y => ?_) (fun b => ?_) q
  · exact (show Differentiable ℂ fun d : Dx M l => d.1 y by fun_prop).differentiableOn
  · exact (show Differentiable ℂ fun d : Dx M l => d.2.1 y by fun_prop).differentiableOn
  · exact (show Differentiable ℂ fun d : Dx M l => d.2.2 b by fun_prop).differentiableOn

/-- the data as a function of the configuration. -/
def Dt3 (p : Par M N) (l s : ℕ) (q : Si (side M l)) (Y : Yy (side M l)) : Dx M l := (p.fz l s Y q, CeP.cj (p.fz l s Y q), p.fa l s Y q)

theorem Dt3_mem {s : ℕ} {τ T : ℝ} (hτ : τ < T) {Y : Yy (side M l)} {q : Si (side M l)} (h : p.Rgl l s τ Y q) : Dt3 p l s q Y ∈ Vo N l T := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - l) := by positivity
  have h1 : τ * (1 / 5 : ℝ) ^ (N - l) < T * lu N l := mul_lt_mul_of_pos_right hτ h5
  exact ⟨fun y => (h.1 y).trans_lt h1, fun y => by unfold Dt3 CeP.cj; rw [RCLike.norm_conj]; exact (h.1 y).trans_lt h1, fun b => (h.2 b).trans_lt h1⟩

/-- **measurability.** -/
theorem cF_meas (H : IrP.Cx p k gM g cD l f B) {τ : ℝ} (hτ : τ < IrP.tt k cD) (s : ℕ) (q : Si (side M l)) : Measurable fun Y : Yy (side M l) => if p.Rgl l s τ Y q then f q (p.cF l s Y q) else 0 := by
  have h1 : ContinuousOn (fun d : CeP.Et M l => IrP.gq p l f q d.1 (CeP.cj d.1) d.2) (CeP.Xs M l (τ * (1 / 5 : ℝ) ^ (N - l))) := by
    have hc : Continuous fun d : CeP.Et M l => ((d.1, CeP.cj d.1, d.2) : Dx M l) := by
      refine continuous_fst.prodMk (Continuous.prodMk (continuous_pi fun x => ?_) continuous_snd)
      exact Complex.continuous_conj.comp ((continuous_apply x).comp continuous_fst)
    refine ((gq_smooth H q 0).continuousOn).comp hc.continuousOn fun d hd => ?_
    have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - l) := by positivity
    have h1 : τ * (1 / 5 : ℝ) ^ (N - l) < IrP.tt k cD * lu N l := mul_lt_mul_of_pos_right hτ h5
    exact ⟨fun y => (hd.1 y).trans_lt h1, fun y => by unfold CeP.cj; rw [RCLike.norm_conj]; exact (hd.1 y).trans_lt h1, fun b => (hd.2 b).trans_lt h1⟩
  have h2 : Measurable ((CeP.Xs M l (τ * (1 / 5 : ℝ) ^ (N - l))).piecewise (fun d => IrP.gq p l f q d.1 (CeP.cj d.1) d.2) fun _ => 0) :=
    ContinuousOn.measurable_piecewise h1 continuousOn_const (CeP.Xs_closed _).measurableSet
  have h3 := h2.comp (CeP.ms_Dt p s q)
  refine (congrArg Measurable (funext fun Y => ?_)).mp h3
  by_cases hy : p.Rgl l s τ Y q
  · rw [if_pos hy, Function.comp_apply, Set.piecewise_eq_of_mem _ _ _ ((CeP.Rgl_iff p s τ Y q).1 hy)]; rfl
  · rw [if_neg hy, Function.comp_apply, Set.piecewise_eq_of_notMem _ _ _ fun h => hy ((CeP.Rgl_iff p s τ Y q).2 h)]

theorem Rgl_meas (p : Par M N) (l s : ℕ) (τ : ℝ) (q : Si (side M l)) : MeasurableSet {Y : Yy (side M l) | p.Rgl l s τ Y q} := CeP.ms_Dt p s q (CeP.Xs_closed _).measurableSet

/-- **smoothness along a smooth family of data.** -/
theorem cF_smooth (H : IrP.Cx p k gM g cD l f B) {τ : ℝ} (hτ : τ < IrP.tt k cD) {s : ℕ} {q : Si (side M l)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : E → Yy (side M l)} {e₀ : E} {m : ℕ}
    (hY : ContDiffAt ℝ m (fun e => Dt3 p l s q (Y e)) e₀) (h : p.Rgl l s τ (Y e₀) q) : ContDiffAt ℝ m (fun e => f q (p.cF l s (Y e) q)) e₀ := by
  have h1 : ContDiffAt ℝ m (fun d : Dx M l => IrP.gq p l f q d.1 d.2.1 d.2.2) (Dt3 p l s q (Y e₀)) :=
    ((gq_smooth H q m).contDiffAt ((Vo_open _).mem_nhds (Dt3_mem hτ h))).restrict_scalars ℝ
  exact ContDiffAt.comp (g := fun d : Dx M l => IrP.gq p l f q d.1 d.2.1 d.2.2) (f := fun e => Dt3 p l s q (Y e)) e₀ h1 hY

theorem Rgl_near {τ τ' : ℝ} (hτ : τ < τ') {s : ℕ} {q : Si (side M l)} {E : Type} [TopologicalSpace E] {Y : E → Yy (side M l)} {e₀ : E} (hY : ContinuousAt (fun e => Dt3 p l s q (Y e)) e₀) (h : p.Rgl l s τ (Y e₀) q) :
    ∀ᶠ e in 𝓝 e₀, p.Rgl l s τ' (Y e) q := by
  filter_upwards [hY.preimage_mem_nhds ((Vo_open (M := M) (N := N) (l := l) τ').mem_nhds (Dt3_mem hτ h))] with e he
  exact ⟨fun x => (he.1 x).le, fun b => (he.2.2 b).le⟩

end

end LaP
end PaperLean

/-!
# Smoothness of the links of a step in the labels
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

open NewLeanP5 (dT)

section
variable {n : ℕ} [NeZero n]

/-- the bonds that start in the two blocks of a coarse bond. -/
def TB (b' : Bo n) (b : Bo (5 * n)) : Prop := bl b.1 = b'.1 ∨ bl b.1 = b'.1 + ev n b'.2

theorem run_in (y : Si n) (t : Offs) (μ : Fin 3) {s : ℕ} (hs : (t μ : ℕ) + s ≤ 4) {j : ℕ} (hj : j ∈ range s) : bl (pt y t + j • ev (5 * n) μ) = y := by
  have := mem_range.1 hj
  rw [AvP.pt_step y t μ j (by omega), AvP.bl_pt]

theorem run_5 (b : Bo n) (t : Offs) {j : ℕ} (hj : j ∈ range 5) : TB b (pt b.1 t + j • ev (5 * n) b.2, b.2) := by
  have := mem_range.1 hj
  unfold TB
  by_cases h : (t b.2 : ℕ) + j < 5
  · left; show bl (pt b.1 t + j • ev (5 * n) b.2) = _; rw [AvP.pt_step _ t _ j h, AvP.bl_pt]
  · right; show bl (pt b.1 t + j • ev (5 * n) b.2) = _; rw [AvP.pt_step' _ t _ j (by omega) (by have := (t b.2).isLt; omega), AvP.bl_pt]

theorem trans_congr {u u' : Bo (5 * n) → ℂ} {y : Si n} (h : ∀ b, bl b.1 = y → u b = u' b) (t : Offs) : trans u y t = trans u' y t := by
  have key : ∀ (t : Offs) (μ : Fin 3) (s : ℕ), (t μ : ℕ) + s ≤ 4 → run u (pt y t) μ s = run u' (pt y t) μ s := fun t μ s hs =>
    prod_congr rfl fun j hj => h _ (run_in y t μ hs hj)
  rw [AvP.trans_pt, AvP.trans_pt, key, key, key]
  · simpa using AvP.le4 (t 0)
  · simpa using AvP.le4 (t 1)
  · simpa using AvP.le4 (t 2)

theorem run5_congr {u u' : Bo (5 * n) → ℂ} {b : Bo n} (h : ∀ e, TB b e → u e = u' e) (t : Offs) : run u (pt b.1 t) b.2 5 = run u' (pt b.1 t) b.2 5 :=
  prod_congr rfl fun j hj => h _ (run_5 b t hj)

theorem loop_congr {u u' : Bo (5 * n) → ℂ} {b : Bo n} (h : ∀ e, TB b e → u e = u' e) (t : Offs) : loop u b t = loop u' b t := by
  unfold loop
  rw [trans_congr (fun e he => h e (Or.inl he)) t, trans_congr (fun e he => h e (Or.inr he)) t, run5_congr h t, show corner b.1 = pt b.1 fun _ => 0 from rfl, run5_congr h]

theorem avu_congr {u u' : Bo (5 * n) → ℂ} {b : Bo n} (h : ∀ e, TB b e → u e = u' e) : avu u b = avu u' b := by
  unfold avu
  rw [show corner b.1 = pt b.1 fun _ => 0 from rfl, run5_congr h]
  simp only [loop_congr h]

/-- the links of a step at a bond depend on the raw links in the two blocks only. -/
theorem fib_congr {v : Bo n → Circle} {u u' : Bo (5 * n) → Circle} {b : Bo (5 * n)} (h : ∀ e, TB (bl b.1, b.2) e → u e = u' e) : fib v u b = fib v u' b := by
  have h1 : ∀ e, TB (bl b.1, b.2) e → setT u e = setT u' e := fun e he => by
    by_cases ht : e ∈ treeB n
    · rw [AvP.setT_tree _ ht, AvP.setT_tree _ ht]
    · rw [AvP.setT_off _ ht, AvP.setT_off _ ht, h e he]
  by_cases hb : (off b.1 b.2 : ℕ) = 4
  · rw [AvP.fib_face _ _ hb, AvP.fib_face _ _ hb, h1 b (Or.inl rfl)]
    congr 3
    refine Circle.ext ?_
    rw [AvP.avuC_coe, AvP.avuC_coe]
    exact avu_congr fun e he => by unfold cl; rw [h1 e he]
  · rw [AvP.fib_in _ _ hb, AvP.fib_in _ _ hb, h1 b (Or.inl rfl)]

theorem unit_mul {a b : ℂ} (ha : ‖a‖ = 1) {A B : ℝ} (h1 : ‖a - 1‖ ≤ A) (h2 : ‖b - 1‖ ≤ B) : ‖a * b - 1‖ ≤ A + B := by
  calc ‖a * b - 1‖ = ‖a * (b - 1) + (a - 1)‖ := by congr 1; ring
    _ ≤ ‖a‖ * ‖b - 1‖ + ‖a - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ A + B := by rw [ha]; linarith
theorem unit_inv {a : ℂ} (ha : ‖a‖ = 1) {A : ℝ} (h1 : ‖a - 1‖ ≤ A) : ‖a⁻¹ - 1‖ ≤ A := by
  have h0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  have : a⁻¹ - 1 = -(a⁻¹ * (a - 1)) := by field_simp; ring
  rw [this, norm_neg, norm_mul, norm_inv, ha, inv_one, one_mul]; exact h1

theorem unit_prod {u : ℕ → ℂ} {c : ℝ} (hu : ∀ j, ‖u j‖ = 1) : ∀ s : ℕ, (∀ j ∈ range s, ‖u j - 1‖ ≤ c) → ‖∏ j ∈ range s, u j - 1‖ ≤ s * c := fun s => by
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro h
    rw [prod_range_succ]
    have h1 := ih fun j hj => h j (mem_range.2 (by have := mem_range.1 hj; omega))
    have h2 := unit_mul (a := ∏ j ∈ range s, u j) (by rw [norm_prod]; exact prod_eq_one fun j _ => hu j) h1 (h s (mem_range.2 (by omega)))
    push_cast; linarith

/-- the loops of small links are near 1. -/
theorem loop_small {u : Bo (5 * n) → ℂ} (hu : ∀ e, ‖u e‖ = 1) {b : Bo n} {c : ℝ} (hc : 0 ≤ c) (h : ∀ e, TB b e → ‖u e - 1‖ ≤ c) (t : Offs) : ‖loop u b t - 1‖ ≤ 34 * c := by
  have r1 : ∀ (y : Si n), (∀ e, bl e.1 = y → ‖u e - 1‖ ≤ c) → ‖trans u y t - 1‖ ≤ 12 * c := fun y hy => by
    have key : ∀ (t : Offs) (μ : Fin 3) (s : ℕ), (t μ : ℕ) + s ≤ 4 → ‖run u (pt y t) μ s - 1‖ ≤ 4 * c := fun t μ s hs => by
      have h1 := unit_prod (u := fun j => u (pt y t + j • ev (5 * n) μ, μ)) (fun j => hu _) s fun j hj => hy _ (run_in y t μ hs hj)
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hc)
      have : s ≤ 4 := by omega
      exact_mod_cast this
    rw [AvP.trans_pt]
    have a1 := key (fun _ => 0) 2 (t 2) (by simpa using AvP.le4 (t 2))
    have a2 := key ![0, 0, t 2] 1 (t 1) (by simpa using AvP.le4 (t 1))
    have a3 := key ![0, t 1, t 2] 0 (t 0) (by simpa using AvP.le4 (t 0))
    have := unit_mul (by rw [norm_mul, AvP.norm_run hu, AvP.norm_run hu, one_mul]) (unit_mul (AvP.norm_run hu _ _ _) a1 a2) a3
    linarith
  have r2 : ∀ t : Offs, ‖run u (pt b.1 t) b.2 5 - 1‖ ≤ 5 * c := fun t => by
    have h1 := unit_prod (u := fun j => u (pt b.1 t + j • ev (5 * n) b.2, b.2)) (fun j => hu _) 5 fun j hj => h _ (run_5 b t hj)
    have h2 : ((5 : ℕ) : ℝ) = 5 := by norm_num
    rw [h2] at h1; exact h1
  unfold loop
  have a1 := r1 b.1 fun e he => h e (Or.inl he)
  have a2 := unit_inv (AvP.norm_trans hu _ _) (r1 (b.1 + ev n b.2) fun e he => h e (Or.inr he))
  have a3 := r2 t
  have a4 := unit_inv (AvP.norm_run hu _ _ _) (r2 fun _ => 0)
  have n1 : ‖trans u b.1 t * run u (pt b.1 t) b.2 5‖ = 1 := by rw [norm_mul, AvP.norm_trans hu, AvP.norm_run hu, one_mul]
  have n2 : ‖trans u b.1 t * run u (pt b.1 t) b.2 5 * (trans u (b.1 + ev n b.2) t)⁻¹‖ = 1 := by rw [norm_mul, n1, norm_inv, AvP.norm_trans hu, inv_one, one_mul]
  have := unit_mul n2 (unit_mul n1 (unit_mul (AvP.norm_trans hu _ _) a1 a3) a2) a4
  show ‖trans u b.1 t * run u (pt b.1 t) b.2 5 * (trans u (b.1 + ev n b.2) t)⁻¹ * (run u (pt b.1 fun _ => 0) b.2 5)⁻¹ - 1‖ ≤ _
  linarith

theorem slit_near {w : ℂ} (h : ‖w - 1‖ < 1) : w ∈ Complex.slitPlane := by
  left
  have h1 := Complex.abs_re_le_norm (w - 1)
  have h2 := abs_le.1 h1
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith [h2.1]

theorem exp_near (θ : ℝ) : ‖((Circle.exp θ : Circle) : ℂ) - 1‖ ≤ |θ| := by
  rw [Circle.coe_exp]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rwa [mul_comm Complex.I, Real.norm_eq_abs] at this

/-- a loop of a step in terms of the raw links. -/
theorem loop_fib (v : Bo n → Circle) (u : Bo (5 * n) → Circle) (b : Bo n) (t : Offs) : loop (cl (fib v u)) b t = loop (cl (setT u)) b t := by
  rw [AvP.cl_fib, AvP.loop_fc fun b => Circle.coe_ne_zero _]

theorem loop_guC (lam : Si (5 * n) → Circle) (u : Bo (5 * n) → Circle) (b : Bo n) (t : Offs) : loop (cl (guC lam u)) b t = loop (cl u) b t := by
  rw [AvP.cl_guC, AvP.loop_gu (fun x => Circle.coe_ne_zero _) (AvP.cl_ne u)]

/-! ## smoothness -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e₀ : E} {m : ℕ}

theorem sm_run {k : ℕ} {u : E → Bo k → ℂ} (hu : ∀ b, ContDiffAt ℝ m (fun e => u e b) e₀) (x : Si k) (μ : Fin 3) (s : ℕ) : ContDiffAt ℝ m (fun e => run (u e) x μ s) e₀ := by
  unfold run; exact contDiffAt_prod fun j _ => hu _

theorem sm_trans {u : E → Bo (5 * n) → ℂ} (hu : ∀ b, ContDiffAt ℝ m (fun e => u e b) e₀) (y : Si n) (t : Offs) : ContDiffAt ℝ m (fun e => trans (u e) y t) e₀ := by
  unfold trans; exact ((sm_run hu _ _ _).mul (sm_run hu _ _ _)).mul (sm_run hu _ _ _)

theorem sm_loop {u : E → Bo (5 * n) → ℂ} (hu : ∀ b, ContDiffAt ℝ m (fun e => u e b) e₀) (h1 : ∀ b, u e₀ b ≠ 0) (b : Bo n) (t : Offs) : ContDiffAt ℝ m (fun e => loop (u e) b t) e₀ := by
  unfold loop
  exact (((sm_trans hu _ _).mul (sm_run hu _ _ _)).mul ((sm_trans hu _ _).inv (AvP.trans_ne h1 _ _))).mul ((sm_run hu _ _ _).inv (AvP.run_ne h1 _ _ _))

theorem sm_lnb {w : E → ℂ} (hw : ContDiffAt ℝ m w e₀) (h : w e₀ ∈ Complex.slitPlane) : ContDiffAt ℝ m (fun e => lnb (w e)) e₀ := by
  have h1 : ContDiffAt ℝ m (fun e => Complex.log (w e)) e₀ := ((Complex.contDiffAt_log (n := (m : WithTop ℕ∞)) h).restrict_scalars ℝ).comp e₀ hw
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hw.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h)] with e he
  unfold lnb
  rw [if_neg (Complex.mem_slitPlane_iff_arg.1 he).1]

theorem sm_cexp {w : E → ℂ} (hw : ContDiffAt ℝ m w e₀) : ContDiffAt ℝ m (fun e => Complex.exp (w e)) e₀ := (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp e₀ hw

theorem sm_avu {u : E → Bo (5 * n) → ℂ} (hu : ∀ b, ContDiffAt ℝ m (fun e => u e b) e₀) (h1 : ∀ b, u e₀ b ≠ 0) (b : Bo n) (hl : ∀ t, loop (u e₀) b t ∈ Complex.slitPlane) : ContDiffAt ℝ m (fun e => avu (u e) b) e₀ := by
  unfold avu
  exact (sm_run hu _ _ _).mul (sm_cexp (contDiffAt_const.mul (ContDiffAt.sum fun t _ => sm_lnb (sm_loop hu h1 b t) (hl t))))

theorem sm_lnk {θ : E → frB n → ℝ} (hθ : ∀ b, ContDiffAt ℝ m (fun e => θ e b) e₀) (b : Bo (5 * n)) : ContDiffAt ℝ m (fun e => ((setT (lnk (θ e)) b : Circle) : ℂ)) e₀ := by
  by_cases ht : b ∈ treeB n
  · simp only [AvP.setT_tree _ ht]; exact contDiffAt_const
  · simp only [AvP.setT_off _ ht]
    unfold lnk
    by_cases hb : b ∉ treeB n ∧ b ∉ fcB n
    · simp only [dif_pos hb, Circle.coe_exp]
      exact sm_cexp ((Complex.ofRealCLM.contDiff.contDiffAt.comp e₀ (hθ _)).mul contDiffAt_const)
    · simp only [dif_neg hb]; exact contDiffAt_const

/-- the links of a step are smooth in the raw angles where the loops are not on the cut. -/
theorem sm_fib {v : Bo n → Circle} {θ : E → frB n → ℝ} (hθ : ∀ b, ContDiffAt ℝ m (fun e => θ e b) e₀) (b : Bo (5 * n)) (hl : ∀ t, loop (cl (setT (lnk (θ e₀)))) (bl b.1, b.2) t ∈ Complex.slitPlane) :
    ContDiffAt ℝ m (fun e => ((fib v (lnk (θ e)) b : Circle) : ℂ)) e₀ := by
  by_cases hb : (off b.1 b.2 : ℕ) = 4
  · simp only [AvP.fib_face _ _ hb, Circle.coe_mul, Circle.coe_inv, AvP.avuC_coe]
    refine (contDiffAt_const.mul (ContDiffAt.inv (sm_avu (u := fun e => cl (setT (lnk (θ e)))) (fun b => sm_lnk hθ b) (fun b => Circle.coe_ne_zero _) _ hl) ?_)).mul (sm_lnk hθ b)
    rw [← AvP.avuC_coe]; exact Circle.coe_ne_zero _
  · simp only [AvP.fib_in _ _ hb]; exact sm_lnk hθ b

/-- smoothness of the paths. -/
theorem sm_runZ {k : ℕ} {v : E → Bo k → Circle} (hv : ∀ b, ContDiffAt ℝ m (fun e => ((v e b : Circle) : ℂ)) e₀) (x : Si k) (μ : Fin 3) (t : ℤ) : ContDiffAt ℝ m (fun e => ((runZ (v e) x μ t : Circle) : ℂ)) e₀ := by
  have hc : ∀ (s : Finset ℕ) (f : ℕ → Circle), ((∏ j ∈ s, f j : Circle) : ℂ) = ∏ j ∈ s, (f j : ℂ) := fun s f => map_prod Circle.coeHom f s
  unfold runZ
  split_ifs
  · simp only [hc]; exact contDiffAt_prod fun j _ => hv _
  · simp only [hc, Circle.coe_inv]; exact contDiffAt_prod fun j _ => (hv _).inv (Circle.coe_ne_zero _)

theorem sm_radG {k : ℕ} {v : E → Bo k → Circle} (hv : ∀ b, ContDiffAt ℝ m (fun e => ((v e b : Circle) : ℂ)) e₀) (y₀ x : Si k) : ContDiffAt ℝ m (fun e => ((radG (v e) y₀ x : Circle) : ℂ)) e₀ := by
  unfold radG
  simp only [Circle.coe_mul]
  exact ((sm_runZ hv _ _ _).mul (sm_runZ hv _ _ _)).mul (sm_runZ hv _ _ _)

theorem sm_guR {k : ℕ} {v : E → Bo k → Circle} (hv : ∀ b, ContDiffAt ℝ m (fun e => ((v e b : Circle) : ℂ)) e₀) (y₀ : Si k) (b : Bo k) : ContDiffAt ℝ m (fun e => ((guC (radG (v e) y₀) (v e) b : Circle) : ℂ)) e₀ := by
  unfold guC
  simp only [Circle.coe_mul, Circle.coe_inv]
  exact ((sm_radG hv _ _).mul (hv _)).mul ((sm_radG hv _ _).inv (Circle.coe_ne_zero _))

theorem sm_arg {w : E → Circle} (hw : ContDiffAt ℝ m (fun e => ((w e : Circle) : ℂ)) e₀) (h : |Complex.arg (w e₀ : ℂ)| ≤ 1) : ContDiffAt ℝ m (fun e => Complex.arg (w e : ℂ)) e₀ := by
  have hs : ((w e₀ : Circle) : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2 ⟨fun he => by rw [he, abs_of_pos Real.pi_pos] at h; linarith [Real.pi_gt_three], Circle.coe_ne_zero _⟩
  have h1 : ContDiffAt ℝ m (fun e => Complex.log (w e : ℂ)) e₀ := ContDiffAt.comp (g := Complex.log) (f := fun e => ((w e : Circle) : ℂ)) e₀ ((Complex.contDiffAt_log (n := (m : WithTop ℕ∞)) hs).restrict_scalars ℝ) hw
  have h2 := ContDiffAt.comp (g := fun z : ℂ => z.im) (f := fun e => Complex.log (w e : ℂ)) e₀ Complex.imCLM.contDiff.contDiffAt h1
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun e => (Complex.log_im _).symm)

end

section
variable {M N : ℕ} [NeZero M] {l : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e₀ : E} {m : ℕ}

/-- **the folded data are smooth.** -/
theorem sm_Dt3 {p : Par M N} {s : ℕ} {τ : ℝ} (hτ : τ ≤ 1) {q : Si (side M l)} {Y : E → Yy (side M l)} (h1 : ∀ x, ContDiffAt ℝ m (fun e => (Y e).1 x) e₀) (h2 : ∀ b, ContDiffAt ℝ m (fun e => (((Y e).2 b : Circle) : ℂ)) e₀)
    (h : p.Rgl l s τ (Y e₀) q) : ContDiffAt ℝ m (fun e => Dt3 p l s q (Y e)) e₀ := by
  have z1 : ∀ x, ContDiffAt ℝ m (fun e => p.fz l s (Y e) q x) e₀ := fun x => (contDiffAt_const.mul (sm_radG h2 q _)).mul (h1 _)
  refine ContDiffAt.prodMk (contDiffAt_pi.2 z1) (ContDiffAt.prodMk (contDiffAt_pi.2 fun x => ?_) (contDiffAt_pi.2 fun b => ?_))
  · exact Complex.conjCLE.contDiff.contDiffAt.comp e₀ (z1 x)
  · have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - l) := by positivity
    have h3 : |foldA s q (guC (radG (Y e₀).2 q) (Y e₀).2) b| ≤ 1 := by
      have h4 := h.2 b
      have e1 : p.fa l s (Y e₀) q b = (((1 / 5 : ℝ) ^ (N - l) * foldA s q (guC (radG (Y e₀).2 q) (Y e₀).2) b : ℝ) : ℂ) := rfl
      rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h5, mul_comm τ] at h4
      exact (le_of_mul_le_mul_left h4 h5).trans hτ
    have h6 : ContDiffAt ℝ m (fun e => foldA s q (guC (radG (Y e).2 q) (Y e).2) b) e₀ := by
      unfold foldA at h3 ⊢
      simp only at h3 ⊢
      split_ifs at h3 ⊢
      · exact sm_arg (sm_guR h2 q _) h3
      · rw [abs_neg] at h3; exact (sm_arg (sm_guR h2 q _) h3).neg
      · exact contDiffAt_const
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp e₀ (contDiffAt_const.mul h6)

end

end

end LaP
end PaperLean

/-!
# The hole-free energy of a step is smooth in the labels near 0
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open TyR (raw cn_snd cn_fst)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- what is used of the parameters. -/
structure Ctx [LamR] (P : RPar g) (A : RBase) (K cR cD Cc Ce : ℝ) : Prop where
  K1 : 100 ≤ K
  ok : A.OK
  good : P.Good A K cR 1
  cR_pos : 0 < cR
  c7 : 2 * P.c₇ ≤ IrP.tt A.k cD
  c7' : P.c₇ ≤ 1 / 100
  Cc7 : Cc * P.c₇ ≤ 1 / 400
  cen : TyR.CenB A.δ A.Mc A.k Cc
  cE : ∀ l, l ≤ g.N → IrP.Cx P.p A.k A.gM A.gM cD l (fun q F => mE l P.p.x₀ F q) (Ce * (1 / 5 : ℝ) ^ (g.N - l))
  cW : ∀ l, l ≤ g.N → IrP.Cx P.p A.k A.gM A.γ cD l (P.p.WW P.μ₀ l) A.CW

variable [LamR]
variable {P : RPar g} {A : RBase} {K cR cD Cc Ce : ℝ}

namespace Ctx
variable (H : Ctx P A K cR cD Cc Ce)
include H

theorem K0 : 1 ≤ K := by linarith [H.K1]
theorem c7p : 0 < P.c₇ := by rw [H.good.c₇_eq]; have := H.K1; have := H.cR_pos; positivity
theorem c7t : P.c₇ < IrP.tt A.k cD := by linarith [H.c7, H.c7p]
theorem c72 : P.c₇ ≤ A.k.c₂ := H.c7t.le.trans (H.cE g.N le_rfl).tt_le
theorem rh100 {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ g.N) : 100 ≤ P.rh i := by
  have h2 := H.good.rh_low i h1 hi
  have h3 := GeP.LL_ge H.good hi
  have h4 : (100 : ℝ) ≤ P.rh i := by nlinarith [H.K1]
  exact_mod_cast h4
theorem xl {i : ℕ} (hi : i ≤ g.N) : P.p.x₀ * 5 ^ (g.N - i) ≤ A.k.c₂ := (H.cE i hi).hx'
theorem s_side {h : ℕ} (hh : h < g.N) : 4 * P.s h + 4 ≤ side M h ∧ 1 ≤ P.s h ∧ P.s h + 6 = P.rh (h + 1) / 10 := by
  have h1 := (H.good.side_le (h + 1) hh).2
  have h2 : side M (h + 1) = 5 * side M h := rfl
  have h3 := H.good.s_eq h
  have h4 := H.rh100 (i := h + 1) (by omega) hh
  omega
theorem cenOK {h : ℕ} (hh : h < g.N) : P.p.CenOK A.δ A.Mc A.k h (P.s h) P.c₇ where
  hδ := H.good.hδ
  hMc := H.good.hMc
  hc₀ := H.good.hc₀
  e_pos := H.good.e_pos
  x_nonneg := H.good.x_pos.le
  x_le := H.xl hh.le
  div := H.good.div
  s_pos := (H.s_side hh).2.1
  s_le := (H.s_side hh).1
  c_pos := H.c7p
  c_le := H.c72
/-- the laws of the centre. -/
theorem lawG {h : ℕ} (hh : h < g.N) (lam : Si (side M h) → Circle) (y : Yy (side M h)) : (∀ y₀, P.p.Rgl h (P.s h) P.c₇ (gY lam y) y₀ ↔ P.p.Rgl h (P.s h) P.c₇ y y₀) ∧
    (∀ x, P.p.zc h (P.s h) P.c₇ (gY lam y) x = (lam (bl (n := side M h) x) : ℂ) * P.p.zc h (P.s h) P.c₇ y x) ∧ ∀ b, P.p.tc h (P.s h) P.c₇ (gY lam y) b = P.p.tc h (P.s h) P.c₇ y b :=
  (H.cen M g.N h (P.s h) hh P.p P.c₇ (H.cenOK hh)).1 lam y
theorem lawZ {h : ℕ} (hh : h < g.N) (x : Si (side M (h + 1))) : Measurable fun y => P.p.zc h (P.s h) P.c₇ y x := (H.cen M g.N h (P.s h) hh P.p P.c₇ (H.cenOK hh)).2.2.1 x
theorem lawT {h : ℕ} (hh : h < g.N) (b : frB (side M h)) : Measurable fun y => P.p.tc h (P.s h) P.c₇ y b := (H.cen M g.N h (P.s h) hh P.p P.c₇ (H.cenOK hh)).2.2.2.1 b
theorem lawB {h : ℕ} (hh : h < g.N) (y : Yy (side M h)) (b : frB (side M h)) : |P.p.tc h (P.s h) P.c₇ y b| ≤ Cc * P.c₇ := (H.cen M g.N h (P.s h) hh P.p P.c₇ (H.cenOK hh)).2.2.2.2.2 y b
theorem side4 {h : ℕ} (hh : h < g.N) : 4 * (P.rh (h + 1) / 4) + 4 ≤ side M (h + 1) ∧ 1 ≤ P.rh (h + 1) / 4 ∧ 25 ≤ P.rh (h + 1) / 4 := by
  have h1 := (H.good.side_le (h + 1) hh).2
  have h4 := H.rh100 (i := h + 1) (by omega) hh
  omega

end Ctx

section step
variable (H : Ctx P A K cR cD Cc Ce) {h : ℕ} (hh : h < g.N)
include H hh

theorem near_live {c : Str g.p} {x z : Si (side M (h + 1))} (hx : x ∉ HO {c} h) (hz : z ∈ HO {c} h) (hd : dT z x ≤ 9) : z ∈ P.nrQ h c := by
  have h4 := H.rh100 (i := h + 1) (by omega) hh
  refine mem_filter.2 ⟨mem_univ _, fun hR => ?_, ⟨z, hz, by rw [MiP.dT_self]; omega⟩, x, hx, by omega⟩
  have h1 := GeP.far_RR (σ := {c}) (H.good.pav h hh) hx hR
  rw [MiP.dT_comm] at h1; omega

/-- **the links of the step are smooth functions of the labels near `0`** where the condition `okS` holds. -/
theorem sm_link {c : Str g.p} {y : Yy (side M h)} {w : Wd M} (hR : ∀ q ∈ P.nrQ h c, P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ (P.cn h {c} y w 0) q) (m : ℕ) (b : Bo (side M (h + 1))) :
    ContDiffAt ℝ m (fun l : Lb (side M h) → ℝ => (((P.cn h {c} y w l).2 b : Circle) : ℂ)) 0 := by
  have h4 := H.side4 hh
  simp only [cn_snd]
  have hraw : ∀ b', ContDiffAt ℝ m (fun l : Lb (side M h) → ℝ => raw P h {c} y w l b') 0 := fun b' => by
    unfold TyR.raw
    split_ifs
    · exact contDiffAt_const
    · exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.1 contDiffAt_id _))
  -- the two blocks
  have hd : ∀ x z : Si (side M (h + 1)), (bl (n := side M h) x = bl (n := side M h) b.1 ∨ bl (n := side M h) x = bl (n := side M h) b.1 + ev _ b.2) →
      (bl (n := side M h) z = bl (n := side M h) b.1 ∨ bl (n := side M h) z = bl (n := side M h) b.1 + ev _ b.2) → dT x z ≤ 9 := fun x z hx hz => by
    have h1 : dT x z + 1 ≤ 5 * (dT (bl (n := side M h) x) (bl (n := side M h) z) + 1) := MiP.dT_bl (n := side M h) x z
    have h2 : dT (bl (n := side M h) x) (bl (n := side M h) z) ≤ 1 := by
      have h3 := MiP.dT_ev1 (bl (n := side M h) b.1) b.2
      rcases hx with hx | hx <;> rcases hz with hz | hz <;> rw [hx, hz]
      · rw [MiP.dT_self]; omega
      · exact h3
      · rw [MiP.dT_comm]; exact h3
      · rw [MiP.dT_self]; omega
    omega
  by_cases hlive : ∃ x : Si (side M (h + 1)), x ∉ HO {c} h ∧ (bl (n := side M h) x = bl (n := side M h) b.1 ∨ bl (n := side M h) x = bl (n := side M h) b.1 + ev _ b.2)
  · obtain ⟨x₀, hx₀, hx₀b⟩ := hlive
    refine sm_fib (n := side M h) hraw b fun t => ?_
    by_cases hheld : ∃ z : Si (side M (h + 1)), z ∈ HO {c} h ∧ (bl (n := side M h) z = bl (n := side M h) b.1 ∨ bl (n := side M h) z = bl (n := side M h) b.1 + ev _ b.2)
    · -- a held site near a live site: the data are regular there
      obtain ⟨z, hz, hzb⟩ := hheld
      have hzQ := near_live H hh hx₀ hz (hd z x₀ hzb hx₀b)
      have hRz := hR z hzQ
      set V := (P.cn h {c} y w 0).2 with hV
      have hVe : V = fib y.2 (lnk (raw P h {c} y w 0)) := rfl
      set U : Bo (side M (h + 1)) → Circle := guC (radG V z) V with hU
      have hUb : ∀ e, TB (n := side M h) (bl (n := side M h) b.1, b.2) e → ‖cl U e - 1‖ ≤ 1 / 100 := fun e he => by
        have d1 : dT e.1 z ≤ 9 := hd _ _ he hzb
        have d2 : dT (e.1 + ev _ e.2) z ≤ 10 := by
          have h1 := MiP.dT_tri (e.1 + ev _ e.2) e.1 z
          have h2 := MiP.dT_ev1 e.1 e.2
          rw [MiP.dT_comm] at h2
          omega
        have h1 := hRz.2 e
        have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
        have e1 : P.p.fa (h + 1) (P.rh (h + 1) / 4) (P.cn h {c} y w 0) z e = (((1 / 5 : ℝ) ^ (g.N - (h + 1)) * foldA (P.rh (h + 1) / 4) z U e : ℝ) : ℂ) := rfl
        rw [e1, CeP.foldA_in h4.1 z U e (d1.trans (by omega)) (d2.trans (by omega)), Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h5, mul_comm P.c₇] at h1
        have h2 := (le_of_mul_le_mul_left h1 h5).trans H.c7'
        have h3 := exp_near (Complex.arg (U e : ℂ))
        rw [Circle.exp_arg] at h3
        exact h3.trans h2
      have h1 := loop_small (n := side M h) (AvP.cl_norm U) (by norm_num) hUb t
      have h2 : loop (n := side M h) (cl U) (bl (n := side M h) b.1, b.2) t = loop (n := side M h) (cl (setT (n := side M h) (lnk (raw P h {c} y w 0)))) (bl (n := side M h) b.1, b.2) t := by
        rw [hU, loop_guC (n := side M h), hVe, loop_fib (n := side M h)]
      rw [h2] at h1
      exact slit_near (lt_of_le_of_lt h1 (by norm_num))
    · -- no held site: the angles are those of the centre
      push Not at hheld
      refine slit_near (lt_of_le_of_lt (loop_small (n := side M h) (AvP.cl_norm _) (c := 1 / 400) (by norm_num) (fun e he => ?_) t) (by norm_num))
      unfold cl
      by_cases ht : e ∈ treeB (side M h)
      · rw [AvP.setT_tree _ ht]; simp
      · rw [AvP.setT_off _ ht]
        unfold lnk
        by_cases hb : e ∉ treeB (side M h) ∧ e ∉ fcB (side M h)
        · rw [dif_pos hb]
          refine (exp_near _).trans ?_
          have he' : e.1 ∉ HO {c} h := fun hc => hheld e.1 hc |>.elim fun h1 h2 => he.elim h1 h2
          unfold TyR.raw
          rw [if_neg he', Pi.zero_apply, mul_zero, add_zero]
          exact (H.lawB hh y _).trans H.Cc7
        · rw [dif_neg hb]; simp
  · -- only held sites: nothing depends on the labels
    push Not at hlive
    have e : (fun l : Lb (side M h) → ℝ => (((fib y.2 (lnk (raw P h {c} y w l)) b : Circle)) : ℂ)) = fun _ => (((fib y.2 (lnk (raw P h {c} y w 0)) b : Circle)) : ℂ) := funext fun l => by
      congr 1
      refine fib_congr (n := side M h) fun e he => ?_
      unfold lnk
      by_cases hb : e ∉ treeB (side M h) ∧ e ∉ fcB (side M h)
      · rw [dif_pos hb, dif_pos hb]
        have he' : e.1 ∈ HO {c} h := by
          by_contra hc
          exact he.elim (hlive e.1 hc).1 (hlive e.1 hc).2
        unfold TyR.raw
        rw [if_pos he', if_pos he']
      · rw [dif_neg hb, dif_neg hb]
    rw [e]; exact contDiffAt_const

theorem sm_site {c : Str g.p} (y : Yy (side M h)) (w : Wd M) (m : ℕ) (x : Si (side M (h + 1))) : ContDiffAt ℝ m (fun l : Lb (side M h) → ℝ => (P.cn h {c} y w l).1 x) 0 := by
  simp only [cn_fst]
  split_ifs
  · exact contDiffAt_const
  · have h1 : ∀ u, ContDiffAt ℝ m (fun l : Lb (side M h) → ℝ => ((l u : ℝ) : ℂ)) 0 := fun u =>
      ContDiffAt.comp (g := fun r : ℝ => (r : ℂ)) (f := fun l : Lb (side M h) → ℝ => l u) 0 Complex.ofRealCLM.contDiff.contDiffAt (contDiffAt_pi.1 contDiffAt_id _)
    exact contDiffAt_const.add ((h1 _).add (contDiffAt_const.mul (h1 _)))

/-- **the energy of one component is smooth near `0`.** -/
theorem sm_E0 {c : Str g.p} {y : Yy (side M h)} {w : Wd M} (hR : ∀ q ∈ P.nrQ h c, P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ (P.cn h {c} y w 0) q) (m : ℕ) : ContDiffAt ℝ m (P.E0 h y w c) 0 := by
  have h1 := sm_link H hh hR m
  have h2 := sm_site H hh (c := c) y w m
  unfold RPar.E0
  refine (ContDiffAt.sum fun q hq => ?_).add (ContDiffAt.sum fun y₁ _ => ?_)
  · have h3 := sm_Dt3 (p := P.p) (l := h + 1) (H.c7'.trans (by norm_num)) h2 h1 (hR q hq)
    have h4 := cF_smooth (H.cE (h + 1) hh) H.c7t h3 (hR q hq)
    unfold RPar.eL
    exact (ContDiffAt.comp (g := fun z : ℂ => z.re) (f := fun l => mE (h + 1) P.p.x₀ (P.cL h (P.cn h {c} y w l) q) q) 0 Complex.reCLM.contDiff.contDiffAt h4).div_const _
  · unfold kerX avz
    refine ContDiffAt.norm_sq ℝ (contDiffAt_const.sub (contDiffAt_const.mul (ContDiffAt.sum fun t _ => ?_)))
    exact (sm_trans (n := side M h) (u := fun l => cl (P.cn h {c} y w l).2) h1 y₁ t).mul (h2 _)

/-- regularity persists near `0`. -/
theorem rgl_ev {c : Str g.p} {y : Yy (side M h)} {w : Wd M} (hR : ∀ q ∈ P.nrQ h c, P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ (P.cn h {c} y w 0) q) {τ : ℝ} (hτ : P.c₇ < τ) :
    ∀ᶠ l in 𝓝 (0 : Lb (side M h) → ℝ), ∀ q ∈ P.nrQ h c, P.p.Rgl (h + 1) (P.rh (h + 1) / 4) τ (P.cn h {c} y w l) q := by
  refine (Filter.eventually_all_finset _).2 fun q hq => ?_
  have h3 := sm_Dt3 (p := P.p) (l := h + 1) (m := 0) (H.c7'.trans (by norm_num)) (sm_site H hh (c := c) y w 0) (sm_link H hh hR 0) (hR q hq)
  exact Rgl_near hτ h3.continuousAt (hR q hq)

end step

end

end LaP
end PaperLean

/-!
# Covariance of the functions with regions under gauge functions
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open TyR (raw cn_snd cn_fst)

/-! ## the rotation of the scalar labels -/

section rot
variable {n : ℕ} [NeZero n]

/-- the scalar labels at `x` multiplied by `θ x`. -/
def Ro [LamR] (θ : Si (5 * n) → Circle) : (Lb n → ℝ) ≃ₗ[ℝ] (Lb n → ℝ) := OnS.rotE fun x => -Complex.arg (θ x : ℂ)

theorem ro_inr [LamR] (θ : Si (5 * n) → Circle) (v : Lb n → ℝ) (b : frB n) : Ro θ v (Sum.inr b) = v (Sum.inr b) := rfl

theorem ro_z [LamR] (θ : Si (5 * n) → Circle) (v : Lb n → ℝ) (x : Si (5 * n)) :
    ((Ro θ v (Sum.inl (x, 0)) : ℝ) : ℂ) + Complex.I * ((Ro θ v (Sum.inl (x, 1)) : ℝ) : ℂ) = (θ x : ℂ) * ((v (Sum.inl (x, 0)) : ℂ) + Complex.I * (v (Sum.inl (x, 1)) : ℂ)) := by
  have key : ∀ a : ℝ, (θ x : ℂ) = (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I → ((Real.cos (-a) * v (Sum.inl (x, 0)) + Real.sin (-a) * v (Sum.inl (x, 1)) : ℝ) : ℂ) + Complex.I * ((Real.cos (-a) * v (Sum.inl (x, 1)) - Real.sin (-a) * v (Sum.inl (x, 0)) : ℝ) : ℂ) =
      (θ x : ℂ) * ((v (Sum.inl (x, 0)) : ℂ) + Complex.I * (v (Sum.inl (x, 1)) : ℂ)) := fun a e1 => by
    rw [e1, Real.cos_neg, Real.sin_neg]
    generalize v (Sum.inl (x, 0)) = r
    generalize v (Sum.inl (x, 1)) = t
    generalize Real.cos a = c
    generalize Real.sin a = s
    push_cast
    linear_combination (-(s : ℂ) * (t : ℂ)) * Complex.I_sq
  have e2 := key (Complex.arg (θ x : ℂ)) (by
    conv_lhs => rw [← Circle.exp_arg (θ x), Circle.coe_exp, Complex.exp_mul_I]
    push_cast; rfl)
  rw [← e2, ← OnS.rotR0 (fun x => -Complex.arg (θ x : ℂ)) v x, ← OnS.rotR1 (fun x => -Complex.arg (θ x : ℂ)) v x]
  rfl

theorem ro_app [LamR] (θ : Si (5 * n) → Circle) (v : Lb n → ℝ) (u : Lb n) : Ro θ v u = OnS.rotR (fun x => -Complex.arg (θ x : ℂ)) v u := rfl

theorem ro_two [LamR] (θ : Si (5 * n) → Circle) (v : Lb n → ℝ) (x : Si (5 * n)) : Ro θ v (Sum.inl (x, 0)) ^ 2 + Ro θ v (Sum.inl (x, 1)) ^ 2 = v (Sum.inl (x, 0)) ^ 2 + v (Sum.inl (x, 1)) ^ 2 := by
  rw [ro_app, ro_app]; exact OnS.rot_two (fun x => -Complex.arg (θ x : ℂ)) v x

theorem ro_sum [LamR] (θ : Si (5 * n) → Circle) (c : Si (5 * n) → ℝ) (v : Lb n → ℝ) : ∑ u : Lb n, c (cbL u) * Ro θ v u ^ 2 = ∑ u : Lb n, c (cbL u) * v u ^ 2 := by
  simp only [ro_app]; exact OnS.rot_sum (fun x => -Complex.arg (θ x : ℂ)) c v

theorem ro_sq [LamR] (θ : Si (5 * n) → Circle) (v : Lb n → ℝ) : ∑ u : Lb n, Ro θ v u ^ 2 = ∑ u : Lb n, v u ^ 2 := by simpa using ro_sum θ (fun _ => 1) v

theorem ro_filt [LamR] (θ : Si (5 * n) → Circle) (S : Si (5 * n) → Prop) (v : Lb n → ℝ) : ∑ u ∈ univ.filter (fun u : Lb n => S (cbL u)), Ro θ v u ^ 2 = ∑ u ∈ univ.filter (fun u : Lb n => S (cbL u)), v u ^ 2 := by
  have h := ro_sum θ (fun x => if S x then 1 else 0) v
  rw [Finset.sum_filter, Finset.sum_filter]
  simpa only [ite_mul, one_mul, zero_mul] using h

/-- the matrix of the rotation: it is orthogonal and connects labels of one site only. -/
def Rm [LamR] (θ : Si (5 * n) → Circle) : Matrix (Lb n) (Lb n) ℝ := Matrix.of fun a b => Ro θ (Pi.single b 1) a

theorem ro_mul [LamR] (θ : Si (5 * n) → Circle) (v : Lb n → ℝ) : Ro θ v = Rm θ *ᵥ v := by
  funext a
  conv_lhs => rw [show v = ∑ b, v b • (Pi.single b (1 : ℝ) : Lb n → ℝ) from by funext j; rw [Finset.sum_apply]; simp [Pi.single_apply]]
  rw [map_sum, Finset.sum_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

theorem rm_site [LamR] (θ : Si (5 * n) → Circle) {a b : Lb n} (h : cbL a ≠ cbL b) : Rm θ a b = 0 := by
  have h1 := ro_filt θ (fun x => x ≠ cbL b) (Pi.single b (1 : ℝ))
  have h2 : ∑ u ∈ univ.filter (fun u : Lb n => cbL u ≠ cbL b), (Pi.single b (1 : ℝ) : Lb n → ℝ) u ^ 2 = 0 := Finset.sum_eq_zero fun u hu => by
    have : u ≠ b := fun e => (mem_filter.1 hu).2 (by rw [e])
    rw [Pi.single_eq_of_ne this]; norm_num
  have h4 : ∑ u ∈ univ.filter (fun u : Lb n => cbL u ≠ cbL b), Ro θ (Pi.single b (1 : ℝ)) u ^ 2 = 0 := by rw [← h2]; convert h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg _).1 h4 a (mem_filter.2 ⟨mem_univ a, h⟩)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h3

theorem rm_orth [LamR] (θ : Si (5 * n) → Circle) : (Rm θ)ᵀ * Rm θ = 1 := by
  have h0 : ∀ v w : Lb n → ℝ, ∑ u, Ro θ v u * Ro θ w u = ∑ u, v u * w u := fun v w => by
    have h1 := ro_sq θ (v + w)
    have h2 := ro_sq θ v
    have h3 := ro_sq θ w
    rw [map_add] at h1
    have e : ∀ a b : Lb n → ℝ, ∑ u, (a + b) u ^ 2 = ∑ u, a u ^ 2 + ∑ u, b u ^ 2 + 2 * ∑ u, a u * b u := fun a b => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [Pi.add_apply]; ring
    rw [e, e, h2, h3] at h1; linarith
  ext a b
  have h1 := h0 (Pi.single a 1) (Pi.single b 1)
  show ∑ u, Rm θ u a * Rm θ u b = _
  refine (show _ = _ from h1).trans ?_
  rw [Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, Finset.sum_eq_single a (fun u _ hu => by rw [Pi.single_eq_of_ne hu]; simp) (fun h => absurd (mem_univ _) h)]; simp
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h : u = a
    · subst h; rw [Pi.single_eq_of_ne hab, mul_zero]
    · rw [Pi.single_eq_of_ne h, zero_mul]

theorem rm_orth' [LamR] (θ : Si (5 * n) → Circle) : Rm θ * (Rm θ)ᵀ = 1 := mul_eq_one_comm.1 (rm_orth θ)

/-- sums against the rotation inside a set of sites. -/
theorem rm_sub [LamR] (θ : Si (5 * n) → Circle) (S : Lb n → Prop) (hS : ∀ a b, cbL a = cbL b → (S a ↔ S b)) (a : {u // S u}) (F : Lb n → ℝ) : ∑ b, Rm θ a.1 b * F b = ∑ b : {u // S u}, Rm θ a.1 b.1 * F b.1 := by
  rw [← Finset.sum_subtype (univ.filter S) (fun x => by simp) fun b => Rm θ a.1 b * F b, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rfl
  · rw [rm_site θ fun e => h ((hS _ _ e).1 a.2), zero_mul]

end rot

theorem dv1_def {L : Type} [Fintype L] [DecidableEq L] (f : (L → ℝ) → ℝ) (u : L) : dv1 f u = fderiv ℝ f 0 (Pi.single u 1) := by
  unfold dv1; congr!
theorem dv2_def {L : Type} [Fintype L] [DecidableEq L] (f : (L → ℝ) → ℝ) (u u' : L) : dv2 f u u' = fderiv ℝ (fderiv ℝ f) 0 (Pi.single u 1) (Pi.single u' 1) := by
  unfold dv2; congr!

/-- derivatives of first and second order after the rotation. -/
theorem dv_rot [LamR] {n : ℕ} [NeZero n] (θ : Si (5 * n) → Circle) {f f' : (Lb n → ℝ) → ℝ} (h : ∀ᶠ l in 𝓝 (0 : Lb n → ℝ), f' (Ro θ l) = f l) :
    (∀ a, dv1 f' a = ∑ b, Rm θ a b * dv1 f b) ∧ ∀ a a', dv2 f' a a' = ∑ b, ∑ b', Rm θ a b * (Rm θ a' b' * dv2 f b b') := by
  let e : (Lb n → ℝ) ≃L[ℝ] (Lb n → ℝ) := (Ro θ).toContinuousLinearEquiv
  have he0 : ∀ l, e l = Ro θ l := fun _ => rfl
  have h1 : f' ∘ e =ᶠ[𝓝 0] f := h
  have h2 : (fun l => (fderiv ℝ f' (e l)).comp (e : (Lb n → ℝ) →L[ℝ] (Lb n → ℝ))) =ᶠ[𝓝 0] fderiv ℝ f := by
    refine EventuallyEq.trans (Eventually.of_forall fun l => ?_) h1.fderiv
    exact (e.comp_right_fderiv).symm
  -- the vectors that are mapped to the unit vectors
  have hs : ∀ a : Lb n, (Pi.single a (1 : ℝ) : Lb n → ℝ) = e (∑ b, Rm θ a b • (Pi.single b (1 : ℝ) : Lb n → ℝ)) := fun a => by
    have e1 : (∑ b, Rm θ a b • (Pi.single b (1 : ℝ) : Lb n → ℝ)) = (Rm θ)ᵀ *ᵥ Pi.single a 1 := by
      funext j; rw [Finset.sum_apply]; simp [Pi.single_apply, Matrix.mulVec_single]
    rw [he0, ro_mul, e1, Matrix.mulVec_mulVec, rm_orth', Matrix.one_mulVec]
  have h3 := h2.self_of_nhds
  simp only [map_zero] at h3
  refine ⟨fun a => ?_, fun a a' => ?_⟩
  · simp only [dv1_def]
    have h4 := congrArg (fun F : (Lb n → ℝ) →L[ℝ] ℝ => F (∑ b, Rm θ a b • (Pi.single b (1 : ℝ) : Lb n → ℝ))) h3
    simp only [ContinuousLinearMap.comp_apply] at h4
    have h5 : fderiv ℝ f' 0 (Pi.single a 1) = fderiv ℝ f 0 (∑ b, Rm θ a b • (Pi.single b (1 : ℝ) : Lb n → ℝ)) := by
      rw [← h4]; congr 1; exact hs a
    rw [h5, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
  · simp only [dv2_def]
    -- the derivative of `l ↦ (fderiv f' (e l)).comp e`
    let C : ((Lb n → ℝ) →L[ℝ] ℝ) ≃L[ℝ] ((Lb n → ℝ) →L[ℝ] ℝ) := e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    have hC : ∀ F v, C F v = F (e v) := fun F v => by simp [C]
    have h4 : (fun l => (fderiv ℝ f' (e l)).comp (e : (Lb n → ℝ) →L[ℝ] (Lb n → ℝ))) = C ∘ (fderiv ℝ f' ∘ e) := funext fun l => ContinuousLinearMap.ext fun v => (hC _ v).symm
    have h5 := h2.fderiv_eq (𝕜 := ℝ)
    rw [h4, C.comp_fderiv, e.comp_right_fderiv, map_zero] at h5
    have h6 : ∀ v v', fderiv ℝ (fderiv ℝ f) 0 v v' = fderiv ℝ (fderiv ℝ f') 0 (e v) (e v') := fun v v' => by
      rw [← h5]; exact hC _ v'
    conv_lhs => rw [hs a, hs a']
    rw [← h6, map_sum (fderiv ℝ (fderiv ℝ f) 0) _ univ, _root_.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, _root_.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => by rw [map_smul, smul_eq_mul]

end

end LaP
end PaperLean

/-!
# Covariance of the step and of the functions of all heights
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open TyR (raw cn_snd cn_fst)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

theorem dnTo_self : ∀ (h : ℕ) (x : Si (side M h)), dnTo h h x = x := fun h x => by
  cases h with
  | zero => simp [dnTo]
  | succ h => simp [dnTo]

theorem dnTo_succ {h i : ℕ} (hi : i + 1 ≠ h) (x : Si (side M (i + 1))) : dnTo h (i + 1) x = dnTo h i (bl (n := side M i) x) := by
  simp [dnTo, hi]

theorem dnTo_bl {h : ℕ} : ∀ (j : ℕ), h + 1 ≤ j → ∀ x : Si (side M j), dnTo h j x = bl (n := side M h) (dnTo (h + 1) j x) := fun j => by
  induction j with
  | zero => intro hj; omega
  | succ j ih =>
    intro hj x
    rcases Nat.eq_or_lt_of_le hj with he | hlt
    · obtain rfl : h = j := by omega
      rw [dnTo_succ (by omega), dnTo_self, dnTo_self]
    · rw [dnTo_succ (by omega), dnTo_succ (by omega), ih (by omega)]

/-- the gauge function continued constantly to the blocks. -/
def Tb {h : ℕ} (lam : Si (side M h) → Circle) : Si (side M (h + 1)) → Circle := fun x => lam (bl (n := side M h) x)

variable [LamR]
variable {P : RPar g} {A : RBase} {K cR cD Cc Ce : ℝ} (H : Ctx P A K cR cD Cc Ce)

section step
variable {h : ℕ} (hh : h < g.N)

section
include H hh

theorem cn_cov (σ : Fam g) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) :
    P.cn h σ (gY lam y) (lamW h lam w) (Ro (n := side M h) (Tb lam) l) = gY (Tb lam) (P.cn h σ y w l) := by
  have hL := H.lawG hh lam y
  refine Prod.ext (funext fun x => ?_) ?_
  · show (P.cn h σ (gY lam y) (lamW h lam w) (Ro (n := side M h) (Tb lam) l)).1 x = (Tb lam x : ℂ) * (P.cn h σ y w l).1 x
    rw [cn_fst, cn_fst]
    split_ifs with hx
    · show (lamW h lam w h).1 x = _
      unfold lamW
      rw [if_pos le_rfl]
      show (lam (dnTo h (h + 1) x) : ℂ) * (w h).1 x = _
      rw [dnTo_succ (by omega), dnTo_self]; rfl
    · rw [hL.2.1 x, ro_z (n := side M h) (Tb lam) l x]
      show (Tb lam x : ℂ) * _ + (Tb lam x : ℂ) * _ = _
      rw [← mul_add]
  · show (P.cn h σ (gY lam y) (lamW h lam w) (Ro (n := side M h) (Tb lam) l)).2 = guC (Tb lam) (P.cn h σ y w l).2
    rw [cn_snd, cn_snd]
    have e : raw P h σ (gY lam y) (lamW h lam w) (Ro (n := side M h) (Tb lam) l) = raw P h σ y w l := funext fun b => by
      unfold TyR.raw
      split_ifs
      · unfold lamW; rw [if_pos le_rfl]
      · rw [hL.2.2 b, ro_inr]
    rw [e]
    exact AvP.fib_guC (n := side M h) lam y.2 _

theorem kerX_cov (lam : Si (side M h) → Circle) (y : Yy (side M h)) (Y : Yy (side M (h + 1))) (q : Si (side M h)) : kerX (gY lam y) (gY (Tb lam) Y) q = kerX y Y q := by
  unfold kerX
  have e1 : avz (cl (gY (Tb lam) Y).2) (gY (Tb lam) Y).1 q = (lam q : ℂ) * avz (cl Y.2) Y.1 q := by
    have h1 := ScP.avz_gY (n := side M h) (Tb lam) Y q
    rw [h1]
    unfold Tb
    rw [AvP.bl_corner (n := side M h)]
  rw [e1]
  show ‖(lam q : ℂ) * y.1 q - _‖ ^ 2 = _
  rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]

theorem okS_cov (c : Str g.p) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) : P.okS h (gY lam y) (lamW h lam w) c ↔ P.okS h y w c := by
  unfold RPar.okS
  have h1 := cn_cov H hh {c} lam y w 0
  rw [map_zero] at h1
  rw [h1]
  simp only [CeP.Rgl_gauge]

/-- the energy of one component at regular labels. -/
theorem E0_cov1 (c : Str g.p) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) (hl : ∀ q ∈ P.nrQ h c, P.p.Rgl (h + 1) (P.rh (h + 1) / 4) (3 / 2 * P.c₇) (P.cn h {c} y w l) q) :
    P.E0 h (gY lam y) (lamW h lam w) c (Ro (n := side M h) (Tb lam) l) = P.E0 h y w c l := by
  have h7 := H.c7
  have h7p := H.c7p
  have e := cn_cov H hh {c} lam y w l
  have a1 : ∀ q ∈ P.nrQ h c, P.eL h (gY (Tb lam) (P.cn h {c} y w l)) q = P.eL h (P.cn h {c} y w l) q := fun q hq => by
    have h1 := cF_inv (H.cE (h + 1) hh) (τ := 3 / 2 * P.c₇) (s := P.rh (h + 1) / 4) (by linarith) (hl q hq) (Tb lam)
    exact congrArg (fun z : ℂ => z.re / P.p.e₀ ^ 2) h1
  have a2 : ∀ y₁, kerX (gY lam y) (gY (Tb lam) (P.cn h {c} y w l)) y₁ = kerX y (P.cn h {c} y w l) y₁ := fun y₁ => kerX_cov H hh lam y _ y₁
  unfold RPar.E0
  rw [e]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl a1) (Finset.sum_congr rfl fun y₁ _ => a2 y₁)

/-- the energy of one component near `0`. -/
theorem E0_cov (c : Str g.p) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) (hok : P.okS h y w c) :
    ∀ᶠ l in 𝓝 (0 : Lb (side M h) → ℝ), P.E0 h (gY lam y) (lamW h lam w) c (Ro (n := side M h) (Tb lam) l) = P.E0 h y w c l :=
  (rgl_ev H hh hok.1 (τ := 3 / 2 * P.c₇) (by linarith [H.c7p])).mono fun l hl => E0_cov1 H hh c lam y w l hl

end

omit H in
theorem livN_site (c : Str g.p) (r : ℕ) {a b : Lb (side M h)} (e : cbL a = cbL b) : LivN h c r a ↔ LivN h c r b := by
  unfold LivN; rw [e]

include H hh in
theorem sh1_cov (c : Str g.p) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) (u : Lb (side M h)) :
    P.sh1 h (gY lam y) (lamW h lam w) c u = Ro (n := side M h) (Tb lam) (P.sh1 h y w c) u := by
  rw [ro_mul]
  show _ = ∑ b, Rm (n := side M h) (Tb lam) u b * P.sh1 h y w c b
  have h0 : ∀ b, ¬ (LivN h c (P.rh (h + 1) / 2) b ∧ P.okS h y w c) → P.sh1 h y w c b = 0 := fun b hb => by unfold RPar.sh1; rw [dif_neg hb]
  by_cases hu : LivN h c (P.rh (h + 1) / 2) u ∧ P.okS h y w c
  · obtain ⟨hu1, hok⟩ := hu
    have hok' : P.okS h (gY lam y) (lamW h lam w) c := (okS_cov H hh c lam y w).2 hok
    obtain ⟨d1, d2⟩ := dv_rot (n := side M h) (Tb lam) (E0_cov H hh c lam y w hok)
    by_cases hn : nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u)
    · -- the matrices on the subtype
      set S : Lb (side M h) → Prop := fun u => LivN h c (P.rh (h + 1) / 2) u with hS
      have hSs : ∀ a b : Lb (side M h), cbL a = cbL b → (S a ↔ S b) := fun a b e => livN_site c _ e
      let U : Matrix {u // S u} {u // S u} ℝ := Matrix.of fun a b => Rm (n := side M h) (Tb lam) a.1 b.1
      let D : Matrix {u // S u} {u // S u} ℝ := Matrix.of fun a b => dv2 (P.E0 h y w c) a.1 b.1
      let D' : Matrix {u // S u} {u // S u} ℝ := Matrix.of fun a b => dv2 (P.E0 h (gY lam y) (lamW h lam w) c) a.1 b.1
      let v : {u // S u} → ℝ := fun a => dv1 (P.E0 h y w c) a.1
      let v' : {u // S u} → ℝ := fun a => dv1 (P.E0 h (gY lam y) (lamW h lam w) c) a.1
      have hU : U * Uᵀ = 1 := by
        ext a b
        have h1 := congrFun (congrFun (rm_orth' (n := side M h) (Tb lam)) a.1) b.1
        rw [Matrix.mul_apply] at h1
        have h2 := rm_sub (n := side M h) (Tb lam) S hSs a fun x => Rm (n := side M h) (Tb lam) b.1 x
        show ∑ x : {u // S u}, Rm (n := side M h) (Tb lam) a.1 x.1 * Rm (n := side M h) (Tb lam) b.1 x.1 = _
        rw [← h2]
        refine (show _ = _ from h1).trans ?_
        rw [Matrix.one_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hab, if_neg fun h => hab (Subtype.ext h)]
      have hU' : Uᵀ * U = 1 := mul_eq_one_comm.1 hU
      have hv : v' = U *ᵥ v := funext fun a => by
        show dv1 (P.E0 h (gY lam y) (lamW h lam w) c) a.1 = ∑ b : {u // S u}, Rm (n := side M h) (Tb lam) a.1 b.1 * dv1 (P.E0 h y w c) b.1
        rw [d1, rm_sub (n := side M h) (Tb lam) S hSs a]
      have hD : D' = U * D * Uᵀ := by
        ext a b
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        show dv2 (P.E0 h (gY lam y) (lamW h lam w) c) a.1 b.1 = ∑ x : {u // S u}, Rm (n := side M h) (Tb lam) a.1 x.1 * (∑ z : {u // S u}, dv2 (P.E0 h y w c) x.1 z.1 * Rm (n := side M h) (Tb lam) b.1 z.1)
        rw [d2]
        have h1 : ∀ x : Lb (side M h), ∑ b', Rm (n := side M h) (Tb lam) a.1 x * (Rm (n := side M h) (Tb lam) b.1 b' * dv2 (P.E0 h y w c) x b') = Rm (n := side M h) (Tb lam) a.1 x * ∑ z : {u // S u}, dv2 (P.E0 h y w c) x z.1 * Rm (n := side M h) (Tb lam) b.1 z.1 := fun x => by
          rw [← Finset.mul_sum, rm_sub (n := side M h) (Tb lam) S hSs b]
          congr 1
          exact Finset.sum_congr rfl fun z _ => mul_comm _ _
        simp only [h1]
        exact rm_sub (n := side M h) (Tb lam) S hSs a fun x => ∑ z : {u // S u}, dv2 (P.E0 h y w c) x z.1 * Rm (n := side M h) (Tb lam) b.1 z.1
      have hUi : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hU
      have hUti : (Uᵀ)⁻¹ = U := Matrix.inv_eq_right_inv hU'
      have hmain : D'⁻¹ *ᵥ v' = U *ᵥ (D⁻¹ *ᵥ v) := by
        rw [hD, hv, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hUi, hUti, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        congr 1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]
      have e1 : P.sh1 h (gY lam y) (lamW h lam w) c u = -(D'⁻¹ *ᵥ v') ⟨u, hu1⟩ := by
        unfold RPar.sh1; rw [dif_pos ⟨hu1, hok'⟩, if_pos hn]
      have e2 : ∀ b : {u // S u}, cbL b.1 = cbL u → P.sh1 h y w c b.1 = -(D⁻¹ *ᵥ v) b := fun b hb => by
        have hbn : nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL b.1) := by rw [hb]; exact hn
        unfold RPar.sh1; rw [dif_pos ⟨b.2, hok⟩, if_pos hbn]
      rw [e1, hmain, rm_sub (n := side M h) (Tb lam) S hSs ⟨u, hu1⟩]
      show -∑ b : {u // S u}, Rm (n := side M h) (Tb lam) u b.1 * (D⁻¹ *ᵥ v) b = _
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : cbL b.1 = cbL u
      · rw [e2 b hb]; ring
      · rw [rm_site (n := side M h) (Tb lam) fun h => hb h.symm]; ring
    · have e1 : P.sh1 h (gY lam y) (lamW h lam w) c u = 0 := by unfold RPar.sh1; rw [dif_pos ⟨hu1, hok'⟩, if_neg hn]
      rw [e1]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      by_cases hb : cbL b = cbL u
      · have hbn : ¬ nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL b) := by rw [hb]; exact hn
        have : P.sh1 h y w c b = 0 := by
          unfold RPar.sh1
          split_ifs <;> rfl
        rw [this, mul_zero]
      · rw [rm_site (n := side M h) (Tb lam) fun h => hb h.symm, zero_mul]
  · have hu' : ¬ (LivN h c (P.rh (h + 1) / 2) u ∧ P.okS h (gY lam y) (lamW h lam w) c) := by rwa [okS_cov H hh]
    have e1 : P.sh1 h (gY lam y) (lamW h lam w) c u = 0 := by unfold RPar.sh1; rw [dif_neg hu']
    rw [e1]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hb : cbL b = cbL u
    · rw [h0 b fun h => hu ⟨(livN_site c _ hb).1 h.1, h.2⟩, mul_zero]
    · rw [rm_site (n := side M h) (Tb lam) fun h => hb h.symm, zero_mul]

include H hh in
theorem shf_cov (σ : Fam g) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) : P.shf h σ (gY lam y) (lamW h lam w) = Ro (n := side M h) (Tb lam) (P.shf h σ y w) := by
  funext u
  have e : P.shf h σ y w = ∑ c ∈ σ, P.sh1 h y w c := funext fun u => by unfold RPar.shf; rw [Finset.sum_apply]
  rw [e, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => sh1_cov H hh c lam y w u

include H hh in
theorem cS_cov (σ : Fam g) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) (η : Lb (side M h) → ℝ) :
    P.cS h σ (gY lam y) (lamW h lam w) (Ro (n := side M h) (Tb lam) η) = gY (Tb lam) (P.cS h σ y w η) := by
  unfold RPar.cS
  rw [shf_cov H hh, ← cn_cov H hh]
  congr 1
  show Ro (n := side M h) (Tb lam) (P.shf h σ y w) + Ro (n := side M h) (Tb lam) η = _
  rw [← map_add]; rfl

omit H in
theorem wn_cov (Θ : Si (side M (h + 1)) → Circle) (x : Si (side M (h + 1))) (l : Lb (side M h) → ℝ) : P.wn h x (Ro (n := side M h) Θ l) = P.wn h x l := by
  have e : (Real.sqrt (Ro (n := side M h) Θ l (Sum.inl (x, 0)) ^ 2 + Ro (n := side M h) Θ l (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h ∧ ∀ b : frB (side M h), b.1.1 = x → |Ro (n := side M h) Θ l (Sum.inr b)| ≤ P.P1 h) ↔
      (Real.sqrt (l (Sum.inl (x, 0)) ^ 2 + l (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h ∧ ∀ b : frB (side M h), b.1.1 = x → |l (Sum.inr b)| ≤ P.P1 h) := by
    rw [ro_two (n := side M h) Θ l x]
    exact Iff.rfl
  unfold RPar.wn
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl

/-- covariance of the functions of a height; no reading of the older steps. -/
structure CovE {j : ℕ} (E : RF g j) : Prop where
  c : ∀ (σ : Fam g) (lam : Si (side M j) → Circle) (y : Yy (side M j)) (w : Wd M), (∀ q, E.mS σ (gY lam y) (lamW j lam w) q = E.mS σ y w q ∧ E.WS σ (gY lam y) (lamW j lam w) q = E.WS σ y w q) ∧
    ∀ i q, E.tS σ (gY lam y) (lamW j lam w) i q = E.tS σ y w i q
  low : ∀ (σ : Fam g) (y : Yy (side M j)) (w w' : Wd M), (∀ i, j ≤ i → w i = w' i) → E.mS σ y w = E.mS σ y w' ∧ E.WS σ y w = E.WS σ y w' ∧ E.tS σ y w = E.tS σ y w'

end step

omit H in
theorem top_cov (P : RPar g) (j : ℕ) : CovE (P.topF j) where
  low _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  c σ lam y w := by
    have n1 : ∀ x, ‖(gY lam y).1 x‖ = ‖y.1 x‖ := ScP.norm_gY lam y
    refine ⟨fun q => ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · unfold RPar.topF
      simp only [n1]
      congr 1
      · congr 2
        refine Finset.sum_congr rfl fun μ _ => ?_
        congr 1
        show ‖covD (cl (guC lam y.2)) (fun x => (lam x : ℂ) * y.1 x) (q, μ)‖ = _
        have h1 : covD (cl (guC lam y.2)) (fun x => (lam x : ℂ) * y.1 x) (q, μ) = (lam q : ℂ) * covD (cl y.2) y.1 (q, μ) := by
          unfold covD cl guC
          have h2 := Circle.coe_ne_zero (lam (q + ev _ μ))
          simp only [Circle.coe_mul, Circle.coe_inv]
          field_simp
        rw [h1, norm_mul, Circle.norm_coe, one_mul]
      · congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : plaqU (cl (gY lam y).2) r = plaqU (cl y.2) r := ScP.plaq_gu lam y.2 r
        rw [h1]
    · unfold RPar.topF
      simp only [n1]

section step2
variable {h : ℕ} (hh : h < g.N) {E : RF g (h + 1)} (HE : CovE E)
include H hh HE

theorem lamW_low (lam : Si (side M h) → Circle) (w : Wd M) : ∀ i, h + 1 ≤ i → lamW h lam w i = lamW (h + 1) (Tb lam) w i := fun i hi => by
  unfold lamW
  rw [if_pos (by omega), if_pos hi]
  refine Prod.ext (funext fun x => ?_) rfl
  show (lam (dnTo h (i + 1) x) : ℂ) * _ = (Tb lam (dnTo (h + 1) (i + 1) x) : ℂ) * _
  rw [dnTo_bl (i + 1) (by omega)]; rfl

theorem E_cov (σ : Fam g) (lam : Si (side M h) → Circle) (Y : Yy (side M (h + 1))) (w : Wd M) : (∀ q, E.mS σ (gY (Tb lam) Y) (lamW h lam w) q = E.mS σ Y w q ∧ E.WS σ (gY (Tb lam) Y) (lamW h lam w) q = E.WS σ Y w q) ∧
    ∀ i q, E.tS σ (gY (Tb lam) Y) (lamW h lam w) i q = E.tS σ Y w i q := by
  obtain ⟨h1, h2, h3⟩ := HE.low σ (gY (Tb lam) Y) _ _ (lamW_low H hh HE lam w)
  obtain ⟨h4, h5⟩ := HE.c σ (Tb lam) Y w
  exact ⟨fun q => ⟨by rw [h1]; exact (h4 q).1, by rw [h2]; exact (h4 q).2⟩, fun i q => by rw [h3]; exact h5 i q⟩

theorem EK_cov (σ : Fam g) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) (η : Lb (side M h) → ℝ) :
    P.EK h E σ (gY lam y) (lamW h lam w) (Ro (n := side M h) (Tb lam) η) = P.EK h E σ y w η := by
  unfold RPar.EK
  rw [cS_cov H hh]
  obtain ⟨h1, h2⟩ := E_cov H hh HE σ lam (P.cS h σ y w η) w
  simp only [h1, h2, kerX_cov H hh]

theorem wgS_cov (σ : Fam g) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) (η : Lb (side M h) → ℝ) :
    P.wgS h E σ (gY lam y) (lamW h lam w) (Ro (n := side M h) (Tb lam) η) = P.wgS h E σ y w η := by
  have h0 := EK_cov H hh HE σ lam y w 0
  rw [map_zero] at h0
  unfold RPar.wgS
  rw [EK_cov H hh HE, h0, shf_cov H hh]
  have e1 : (fun u => Ro (n := side M h) (Tb lam) (P.shf h σ y w) u + Ro (n := side M h) (Tb lam) η u) = Ro (n := side M h) (Tb lam) fun u => P.shf h σ y w u + η u := by
    show Ro (n := side M h) (Tb lam) (P.shf h σ y w) + Ro (n := side M h) (Tb lam) η = _
    rw [← map_add]; rfl
  have e2 := ro_filt (n := side M h) (Tb lam) (fun x => x ∈ HO σ h) η
  rw [e1]
  simp only [wn_cov, (H.lawG hh lam y).1]
  congr 3
  convert congrArg (fun r => 1 / 2 * r) e2

theorem dnS_cov (σ : Fam g) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M) (x : Si (side M (h + 1))) : P.dnS h E σ (gY lam y) (lamW h lam w) x = P.dnS h E σ y w x := by
  unfold RPar.dnS
  refine congrArg Complex.re (OnS.densF_iso (cb := cbL (n := side M h)) (cb' := cbL (n := side M h)) (Ro (n := side M h) (Tb lam)) (ro_sq (n := side M h) (Tb lam)) (q := x) (q' := x) ?_ ?_ ?_)
  · intro η
    have := ro_filt (n := side M h) (Tb lam) (fun z => z = x) η
    convert this
  · exact (by congr!)
  · intro η
    exact congrArg (fun r : ℝ => (r : ℂ)) (wgS_cov H hh HE σ lam y w η)

theorem step_cov : CovE (P.stepF h E) where
  low σ y w w' hw := by
    have hw0 := hw h le_rfl
    have hw1 : ∀ i, h + 1 ≤ i → w i = w' i := fun i hi => hw i (by omega)
    have c1 : ∀ (σ : Fam g) l, P.cn h σ y w l = P.cn h σ y w' l := fun σ l => by unfold RPar.cn Par.cnf; rw [hw0]
    have c2 : ∀ c, P.sh1 h y w c = P.sh1 h y w' c := fun c => by
      have e1 : P.E0 h y w c = P.E0 h y w' c := funext fun l => by unfold RPar.E0; rw [c1]
      have e2 : P.okS h y w c = P.okS h y w' c := by unfold RPar.okS; rw [c1]
      unfold RPar.sh1; simp only [e1, e2]
    have c3 : P.shf h σ y w = P.shf h σ y w' := funext fun u => by unfold RPar.shf; simp only [c2]
    have c4 : ∀ η, P.cS h σ y w η = P.cS h σ y w' η := fun η => by unfold RPar.cS; rw [c3, c1]
    have c5 := fun Y => HE.low σ Y w w' hw1
    have c6 : ∀ η, P.EK h E σ y w η = P.EK h E σ y w' η := fun η => by
      unfold RPar.EK; rw [c4, (c5 _).1, (c5 _).2.1, (c5 _).2.2]
    have c7 : P.dnS h E σ y w = P.dnS h E σ y w' := funext fun x => by
      unfold RPar.dnS RPar.wgS; simp only [c3, c6]
    unfold RPar.stepF
    refine ⟨?_, ?_, ?_⟩
    · funext q; simp only [c4, (c5 _).1]
    · funext q; simp only [c4, (c5 _).2.1, c7]
    · funext i q; simp only [c4, (c5 _).1, (c5 _).2.1, (c5 _).2.2]
  c σ lam y w := by
    have h0 := cS_cov H hh σ lam y w 0
    rw [map_zero] at h0
    obtain ⟨h1, h2⟩ := E_cov H hh HE σ lam (P.cS h σ y w 0) w
    have h3 : ∀ x, P.gx h (gY lam y) x = P.gx h y x := fun x => by unfold RPar.gx; rw [ScP.norm_gY]
    unfold RPar.stepF
    refine ⟨fun q => ⟨?_, ?_⟩, fun i q => ?_⟩
    · simp only [h0, h1, kerX_cov H hh]
    · simp only [h0, h1, dnS_cov H hh HE, h3]
    · simp only [h0]
      split_ifs with e
      · rw [(h1 _).1, (h1 _).2]
      · exact h2 i q

end step2

include H in
/-- **covariance at all heights.** -/
theorem Fh_cov {h : ℕ} (hh : h ≤ g.N) : CovE (P.Fh h) := by
  have key : ∀ n h, h + n = g.N → CovE (P.fun_ n h) := fun n => by
    induction n with
    | zero => intro h _; exact top_cov P h
    | succ n ih => intro h hn; exact step_cov H (by omega) (ih (h + 1) (by omega))
  exact key _ h (by omega)

/-- the recursion of the functions. -/
theorem Fh_step (P : RPar g) {h : ℕ} (hh : h < g.N) : P.Fh h = P.stepF h (P.Fh (h + 1)) := by
  unfold RPar.Fh
  rw [show g.N - h = (g.N - (h + 1)) + 1 by omega]; rfl
theorem Fh_top (P : RPar g) : P.Fh g.N = P.topF g.N := by
  unfold RPar.Fh; rw [Nat.sub_self]; rfl

end

end LaP
end PaperLean

/-!
# Measurability and reads; `RegLaw`, `HoleInv`
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open TyR (raw cn_snd cn_fst)

theorem ms_comp {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {f : Y → Z} {g : X → Y} (hf : Measurable f) (hg : Measurable g) {k : X → Z} (hk : ∀ x, k x = f (g x)) : Measurable k := by
  have : k = f ∘ g := funext hk
  rw [this]; exact hf.comp hg

/-- the densities are measurable in parameters. -/
theorem ms_densF {Z Q L : Type} [MeasurableSpace Z] [Fintype L] (cb : L → Q) {w : Z → (L → ℝ) → ℂ} (hw : Measurable fun p : Z × (L → ℝ) => w p.1 p.2) (q : Q) : Measurable fun z => densF cb (w z) q := by
  unfold densF
  refine measurable_const.mul ?_
  have hs : ∀ {A : (L → ℝ) → ℂ}, Measurable A → Measurable fun p : Z × ℝ => ∫ y : L → ℝ, A y * (w p.1 y * Complex.exp (-(p.2 / 2 * ∑ u, y u ^ 2 : ℝ))) := fun {A} hA => by
    have h1 : Measurable fun r : (Z × ℝ) × (L → ℝ) => A r.2 * (w r.1.1 r.2 * Complex.exp (-(r.1.2 / 2 * ∑ u, r.2 u ^ 2 : ℝ))) := by
      refine (hA.comp measurable_snd).mul ((hw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul ?_)
      refine Complex.measurable_exp.comp (Complex.measurable_ofReal.comp ?_).neg
      refine ((measurable_snd.comp measurable_fst).div_const 2).mul (Finset.measurable_sum _ fun u _ => ?_)
      exact ((measurable_pi_apply u).comp measurable_snd).pow_const 2
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (L → ℝ)))).measurable
  have h2 : Measurable fun p : Z × ℝ => ((((univ.filter fun u => cb u = q).card : ℝ) / (1 + p.2) : ℝ) : ℂ) -
      (∫ y : L → ℝ, ((∑ u ∈ univ.filter (fun u => cb u = q), y u ^ 2 : ℝ) : ℂ) * (w p.1 y * Complex.exp (-(p.2 / 2 * ∑ u, y u ^ 2 : ℝ)))) / ∫ y : L → ℝ, w p.1 y * Complex.exp (-(p.2 / 2 * ∑ u, y u ^ 2 : ℝ)) := by
    refine Measurable.sub ?_ (Measurable.div ?_ ?_)
    · exact Complex.measurable_ofReal.comp (measurable_const.div (measurable_const.add measurable_snd))
    · refine hs (A := fun y => ((∑ u ∈ univ.filter (fun u => cb u = q), y u ^ 2 : ℝ) : ℂ)) ?_
      exact Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun u _ => (measurable_pi_apply u).pow_const 2)
    · have := hs (A := fun _ => 1) measurable_const
      simpa only [one_mul] using this
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Set.Ioi 0))).measurable

/-- the entries of the inverse of a matrix are measurable. -/
theorem ms_inv {Z I : Type} [MeasurableSpace Z] [Fintype I] [DecidableEq I] {D : Z → Matrix I I ℝ} {v : Z → I → ℝ} (hD : ∀ a b, Measurable fun z => D z a b) (hv : ∀ a, Measurable fun z => v z a) (a : I) : Measurable fun z => ((D z)⁻¹ *ᵥ v z) a := by
  have h1 : Measurable fun z => (D z).det := by
    simp only [Matrix.det_apply]
    exact Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun i _ => hD _ _).const_smul _
  have h2 : ∀ i j, Measurable fun z => (D z).adjugate i j := fun i j => by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun k _ => ?_).const_smul _
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact hD _ _
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ (hv j)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact h1.inv.mul (h2 _ _)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}
variable [LamR]
variable {P : RPar g} {A : RBase} {K cR cD Cc Ce : ℝ} (H : Ctx P A K cR cD Cc Ce)

section step
variable {h : ℕ} (hh : h < g.N)

section
include H hh

theorem ms_cn {X : Type} [MeasurableSpace X] (σ : Fam g) {y : X → Yy (side M h)} {w : X → Wd M} {l : X → Lb (side M h) → ℝ} (hy : Measurable y) (hw : Measurable w) (hl : Measurable l) :
    Measurable fun x => P.cn h σ (y x) (w x) (l x) := by
  have hwh : Measurable fun x => w x h := (measurable_pi_apply h).comp hw
  have hlu : ∀ u, Measurable fun x => l x u := fun u => (measurable_pi_apply u).comp hl
  refine Measurable.prodMk (measurable_pi_iff.2 fun z => ?_) ?_
  · show Measurable fun x => (P.cn h σ (y x) (w x) (l x)).1 z
    simp only [cn_fst]
    split_ifs
    · exact (measurable_pi_apply z).comp (measurable_fst.comp hwh)
    · exact ((H.lawZ hh z).comp hy).add ((Complex.measurable_ofReal.comp (hlu _)).add (measurable_const.mul (Complex.measurable_ofReal.comp (hlu _))))
  · show Measurable fun x => (P.cn h σ (y x) (w x) (l x)).2
    simp only [cn_snd]
    have h1 : Measurable fun x => raw P h σ (y x) (w x) (l x) := measurable_pi_iff.2 fun b => by
      unfold TyR.raw
      split_ifs
      · exact (measurable_pi_apply b).comp (measurable_snd.comp hwh)
      · exact ((H.lawT hh b).comp hy).add (measurable_const.mul (hlu _))
    have h2 : Measurable fun x => lnk (n := side M h) (raw P h σ (y x) (w x) (l x)) := ms_comp (CrP.meas_lnk (n := side M h)) h1 fun x => rfl
    have h3 : Measurable fun x => (y x).2 := measurable_snd.comp hy
    exact ms_comp (AvP.meas_fib (n := side M h)) (h3.prodMk h2) fun x => rfl

theorem ms_kerX {X : Type} [MeasurableSpace X] {y : X → Yy (side M h)} {Y : X → Yy (side M (h + 1))} (hy : Measurable y) (hY : Measurable Y) (q : Si (side M h)) : Measurable fun x => kerX (y x) (Y x) q := by
  unfold kerX
  refine (Measurable.norm (Measurable.sub ((ScP.ms_site q).comp hy) ?_)).pow_const 2
  have h1 : Measurable fun x => (Y x).1 := measurable_fst.comp hY
  have h2 : Measurable fun x => (Y x).2 := measurable_snd.comp hY
  have h3 : Measurable fun x => cl (Y x).2 := ms_comp AvP.meas_cl h2 fun x => rfl
  exact ms_comp (AvP.meas_avz (n := side M h) q) (h3.prodMk h1) fun x => rfl

theorem ms_okS (c : Str g.p) : MeasurableSet {z : Yy (side M h) × Wd M | P.okS h z.1 z.2 c} := by
  unfold RPar.okS
  refine MeasurableSet.inter ?_ ?_
  · have h1 := ms_cn H hh {c} (y := fun z : Yy (side M h) × Wd M => z.1) (w := fun z => z.2) (l := fun _ => 0) measurable_fst measurable_snd measurable_const
    have e : {z : Yy (side M h) × Wd M | ∀ q ∈ P.nrQ h c, P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ (P.cn h {c} z.1 z.2 0) q} = ⋂ q ∈ P.nrQ h c, (fun z : Yy (side M h) × Wd M => P.cn h {c} z.1 z.2 0) ⁻¹' {Y | P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ Y q} := by
      ext z; simp
    exact (congrArg MeasurableSet e).mpr (Finset.measurableSet_biInter _ fun q _ => h1 (Rgl_meas P.p (h + 1) _ _ q))
  · have e : {z : Yy (side M h) × Wd M | ∀ x, nrS (P.nrQ h c) (P.rh (h + 1) / 4 + 1) x → P.p.Rgl h (P.s h) P.c₇ z.1 (bl (n := side M h) x) ∨ x ∈ HO {c} h} =
        ⋂ x : Si (side M (h + 1)), {z | nrS (P.nrQ h c) (P.rh (h + 1) / 4 + 1) x → P.p.Rgl h (P.s h) P.c₇ z.1 (bl (n := side M h) x) ∨ x ∈ HO {c} h} := by ext z; simp
    refine (congrArg MeasurableSet e).mpr (MeasurableSet.iInter fun x => ?_)
    by_cases h1 : nrS (P.nrQ h c) (P.rh (h + 1) / 4 + 1) x
    · by_cases h2 : x ∈ HO {c} h
      · simp [h1, h2]
      · simp only [h1, h2, or_false, true_implies]
        exact measurable_fst (Rgl_meas P.p h _ _ _)
    · simp [h1]

/-- the energy of one component with cut off local functions: measurable for fixed labels, and equal to the energy near `0`. -/
def gE (P : RPar g) (h : ℕ) (c : Str g.p) (z : Yy (side M h) × Wd M) (l : Lb (side M h) → ℝ) : ℝ :=
  ∑ q ∈ P.nrQ h c, (if P.p.Rgl (h + 1) (P.rh (h + 1) / 4) (3 / 2 * P.c₇) (P.cn h {c} z.1 z.2 l) q then P.eL h (P.cn h {c} z.1 z.2 l) q else 0) + ∑ y₁ ∈ P.nrY h c, kerX z.1 (P.cn h {c} z.1 z.2 l) y₁

theorem ms_gE (c : Str g.p) (l : Lb (side M h) → ℝ) : Measurable fun z : Yy (side M h) × Wd M => gE P h c z l := by
  have h7 := H.c7
  have h7p := H.c7p
  have h1 := ms_cn H hh {c} (y := fun z : Yy (side M h) × Wd M => z.1) (w := fun z => z.2) (l := fun _ => l) measurable_fst measurable_snd measurable_const
  unfold gE
  refine (Finset.measurable_sum _ fun q _ => ?_).add (Finset.measurable_sum _ fun y₁ _ => ms_kerX H hh measurable_fst h1 y₁)
  have h2 := (cF_meas (H.cE (h + 1) hh) (τ := 3 / 2 * P.c₇) (by linarith) (P.rh (h + 1) / 4) q).comp h1
  have h3 := (Complex.measurable_re.comp h2).div_const (P.p.e₀ ^ 2)
  refine (congrArg Measurable (funext fun z => ?_)).mp h3
  simp only [Function.comp_apply]
  split_ifs
  · rfl
  · simp

theorem gE_eq (c : Str g.p) (z : Yy (side M h) × Wd M) (hok : P.okS h z.1 z.2 c) : gE P h c z =ᶠ[𝓝 0] P.E0 h z.1 z.2 c := by
  refine (rgl_ev H hh hok.1 (τ := 3 / 2 * P.c₇) (by linarith [H.c7p])).mono fun l hl => ?_
  unfold gE RPar.E0
  congr 1
  exact Finset.sum_congr rfl fun q hq => by rw [if_pos (hl q hq)]


end

end step

end

end LaP
end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open TyR (raw cn_snd cn_fst)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}
variable [LamR]
variable {P : RPar g} {A : RBase} {K cR cD Cc Ce : ℝ} (H : Ctx P A K cR cD Cc Ce)

section step
variable {h : ℕ} (hh : h < g.N)

section
include H hh

/-- the linear response from the cut off energy. -/
def rsp (P : RPar g) (h : ℕ) (c : Str g.p) (z : Yy (side M h) × Wd M) (u : {u // LivN h c (P.rh (h + 1) / 2) u}) : ℝ :=
  ((Matrix.of fun a b : {u // LivN h c (P.rh (h + 1) / 2) u} => D2 (gE P h c) z a.1 b.1)⁻¹ *ᵥ fun a => D1 (gE P h c) z 0 a.1) u

theorem ms_rsp (c : Str g.p) (u : {u : Lb (side M h) // LivN h c (P.rh (h + 1) / 2) u}) : Measurable fun z => rsp P h c z u := by
  have h1 : ∀ a b : Lb (side M h), Measurable fun z => D2 (gE P h c) z a b := fun a b => ms_D2 (ms_gE H hh c) a b
  have h2 : ∀ a : Lb (side M h), Measurable fun z => D1 (gE P h c) z 0 a := fun a => ms_D1 (ms_gE H hh c) 0 a
  unfold rsp
  have h3 := ms_inv (I := {u : Lb (side M h) // LivN h c (P.rh (h + 1) / 2) u}) (D := fun z : Yy (side M h) × Wd M => Matrix.of fun a b => D2 (gE P h c) z a.1 b.1) (v := fun (z : Yy (side M h) × Wd M) a => D1 (gE P h c) z 0 a.1)
    (fun a b => by exact h1 a.1 b.1) (fun a => by exact h2 a.1) u
  exact h3

theorem sh1_rsp (c : Str g.p) (u : Lb (side M h)) (hu : LivN h c (P.rh (h + 1) / 2) u) (hn : nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u)) (z : Yy (side M h) × Wd M) (hz : P.okS h z.1 z.2 c) :
    P.sh1 h z.1 z.2 c u = -rsp P h c z ⟨u, hu⟩ := by
  have h1 := gE_eq H hh c z hz
  have h2 : ContDiffAt ℝ 2 (gE P h c z) 0 := (sm_E0 H hh hz.1 2).congr_of_eventuallyEq h1
  have e1 : ∀ a, dv1 (P.E0 h z.1 z.2 c) a = D1 (gE P h c) z 0 a := fun a => by
    rw [← dv1_eq h2]; unfold dv1; rw [h1.fderiv_eq]
  have e2 : ∀ a b, dv2 (P.E0 h z.1 z.2 c) a b = D2 (gE P h c) z a b := fun a b => by
    rw [← dv2_eq h2]; unfold dv2; rw [h1.fderiv.fderiv_eq]
  unfold RPar.sh1 rsp
  rw [dif_pos ⟨hu, hz⟩, if_pos hn]
  simp only [e1, e2]

theorem ms_sh1 (c : Str g.p) (u : Lb (side M h)) : Measurable fun z : Yy (side M h) × Wd M => P.sh1 h z.1 z.2 c u := by
  by_cases hu : LivN h c (P.rh (h + 1) / 2) u ∧ nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u)
  · obtain ⟨hu, hn⟩ := hu
    have e : (fun z : Yy (side M h) × Wd M => P.sh1 h z.1 z.2 c u) = {z : Yy (side M h) × Wd M | P.okS h z.1 z.2 c}.indicator fun z => -rsp P h c z ⟨u, hu⟩ := funext fun z => by
      by_cases hz : P.okS h z.1 z.2 c
      · rw [Set.indicator_of_mem (show z ∈ {z : Yy (side M h) × Wd M | P.okS h z.1 z.2 c} from hz), sh1_rsp H hh c u hu hn z hz]
      · rw [Set.indicator_of_notMem (show z ∉ {z : Yy (side M h) × Wd M | P.okS h z.1 z.2 c} from hz)]
        unfold RPar.sh1; rw [dif_neg fun h => hz h.2]
    rw [e]
    exact (ms_rsp H hh c ⟨u, hu⟩).neg.indicator (ms_okS H hh c)
  · have e : (fun z : Yy (side M h) × Wd M => P.sh1 h z.1 z.2 c u) = fun _ => 0 := funext fun z => by
      unfold RPar.sh1
      by_cases h1 : LivN h c (P.rh (h + 1) / 2) u ∧ P.okS h z.1 z.2 c
      · rw [dif_pos h1, if_neg fun h => hu ⟨h1.1, h⟩]
      · rw [dif_neg h1]
    rw [e]; exact measurable_const

theorem ms_shf (σ : Fam g) : Measurable fun z : Yy (side M h) × Wd M => P.shf h σ z.1 z.2 := measurable_pi_iff.2 fun u => by
  unfold RPar.shf; exact Finset.measurable_sum _ fun c _ => ms_sh1 H hh c u

theorem ms_cS (σ : Fam g) : Measurable fun r : (Yy (side M h) × Wd M) × (Lb (side M h) → ℝ) => P.cS h σ r.1.1 r.1.2 r.2 := by
  unfold RPar.cS
  exact ms_cn H hh σ (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) (measurable_pi_iff.2 fun u =>
    ((measurable_pi_apply u).comp ((ms_shf H hh σ).comp measurable_fst)).add ((measurable_pi_apply u).comp measurable_snd))

end

theorem ms_wn (x : Si (side M (h + 1))) : Measurable fun l : Lb (side M h) → ℝ => P.wn h x l := by
  let S : Set (Lb (side M h) → ℝ) := {l | Real.sqrt (l (Sum.inl (x, 0)) ^ 2 + l (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h} ∩ ⋂ b : frB (side M h), {l | b.1.1 = x → |l (Sum.inr b)| ≤ P.P1 h}
  have hS : MeasurableSet S := by
    refine MeasurableSet.inter (measurableSet_le ?_ measurable_const) (MeasurableSet.iInter fun b => ?_)
    · exact Real.continuous_sqrt.measurable.comp (((measurable_pi_apply _).pow_const 2).add ((measurable_pi_apply _).pow_const 2))
    · by_cases hb : b.1.1 = x
      · simp only [hb, true_implies]; exact measurableSet_le (measurable_norm.comp (measurable_pi_apply _)) measurable_const
      · simp [hb]
  have e : (fun l : Lb (side M h) → ℝ => P.wn h x l) = S.indicator fun _ => 1 := funext fun l => by
    have h1 : l ∈ S ↔ (Real.sqrt (l (Sum.inl (x, 0)) ^ 2 + l (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h ∧ ∀ b : frB (side M h), b.1.1 = x → |l (Sum.inr b)| ≤ P.P1 h) := by
      simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter]
    unfold RPar.wn
    by_cases hl : l ∈ S
    · rw [Set.indicator_of_mem hl, if_pos (h1.1 hl)]
    · rw [Set.indicator_of_notMem hl, if_neg fun h => hl (h1.2 h)]
  rw [e]; exact measurable_const.indicator hS

/-- measurability of the functions of a height. -/
structure MsE {j : ℕ} (E : RF g j) : Prop where
  m : ∀ (σ : Fam g) q, Measurable fun z : Yy (side M j) × Wd M => E.mS σ z.1 z.2 q
  W : ∀ (σ : Fam g) q, Measurable fun z : Yy (side M j) × Wd M => E.WS σ z.1 z.2 q
  t : ∀ (σ : Fam g) i q, Measurable fun z : Yy (side M j) × Wd M => E.tS σ z.1 z.2 i q

/-- the held labels that are read. -/
def RdE {j : ℕ} (E : RF g j) : Prop := ∀ σ : Fam g, IsFam g σ → ∀ (y : Yy (side M j)) (w w' : Wd M), HeldEq j σ w w' → E.mS σ y w = E.mS σ y w' ∧ E.WS σ y w = E.WS σ y w' ∧ E.tS σ y w = E.tS σ y w'

section
variable {E : RF g (h + 1)} (HE : MsE E)
include H hh HE

theorem ms_EK (σ : Fam g) : Measurable fun r : (Yy (side M h) × Wd M) × (Lb (side M h) → ℝ) => P.EK h E σ r.1.1 r.1.2 r.2 := by
  have h1 := ms_cS H hh σ
  have h2 : Measurable fun r : (Yy (side M h) × Wd M) × (Lb (side M h) → ℝ) => (P.cS h σ r.1.1 r.1.2 r.2, r.1.2) := h1.prodMk (measurable_snd.comp measurable_fst)
  unfold RPar.EK
  refine ((Finset.measurable_sum _ fun q _ => ?_).add (Finset.measurable_sum _ fun y₁ _ => ms_kerX H hh (measurable_fst.comp measurable_fst) h1 y₁)).add (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q _ => (HE.t σ i q).comp h2)
  exact ((HE.m σ q).comp h2).add ((HE.W σ q).comp h2)

theorem ms_wgS (σ : Fam g) : Measurable fun r : (Yy (side M h) × Wd M) × (Lb (side M h) → ℝ) => P.wgS h E σ r.1.1 r.1.2 r.2 := by
  have h1 := ms_EK H hh HE σ
  have h2 : Measurable fun r : (Yy (side M h) × Wd M) × (Lb (side M h) → ℝ) => P.EK h E σ r.1.1 r.1.2 0 := ms_comp h1 (measurable_fst.prodMk (measurable_const (a := (0 : Lb (side M h) → ℝ)))) fun z => rfl
  have h3 : Measurable fun r : (Yy (side M h) × Wd M) × (Lb (side M h) → ℝ) => fun u => P.shf h σ r.1.1 r.1.2 u + r.2 u := measurable_pi_iff.2 fun u =>
    ((measurable_pi_apply u).comp ((ms_shf H hh σ).comp measurable_fst)).add ((measurable_pi_apply u).comp measurable_snd)
  unfold RPar.wgS
  refine (Finset.measurable_prod _ fun x _ => ?_).mul (Real.measurable_exp.comp ((h1.sub h2).neg.sub (measurable_const.mul (Finset.measurable_sum _ fun u _ => ((measurable_pi_apply u).comp measurable_snd).pow_const 2))))
  split_ifs with hx
  · exact (ms_wn x).comp measurable_snd
  · exact Measurable.ite ((measurable_fst.comp measurable_fst) (Rgl_meas P.p h _ _ _)) ((ms_wn x).comp h3) measurable_const

theorem ms_dnS (σ : Fam g) (x : Si (side M (h + 1))) : Measurable fun z : Yy (side M h) × Wd M => P.dnS h E σ z.1 z.2 x := by
  unfold RPar.dnS
  have h1 : Measurable fun p : (Yy (side M h) × Wd M) × (Lb (side M h) → ℝ) => ((P.wgS h E σ p.1.1 p.1.2 p.2 : ℝ) : ℂ) := ms_comp Complex.measurable_ofReal (ms_wgS H hh HE σ) fun z => rfl
  exact ms_comp Complex.measurable_re (ms_densF (cbL (n := side M h)) (w := fun (z : Yy (side M h) × Wd M) η => ((P.wgS h E σ z.1 z.2 η : ℝ) : ℂ)) h1 x) fun z => rfl

theorem step_ms : MsE (P.stepF h E) := by
  have h1 : ∀ σ : Fam g, Measurable fun z : Yy (side M h) × Wd M => P.cS h σ z.1 z.2 0 := fun σ => ms_comp (ms_cS H hh σ) (measurable_id.prodMk (measurable_const (a := (0 : Lb (side M h) → ℝ)))) fun z => rfl
  have h2 : ∀ σ : Fam g, Measurable fun z : Yy (side M h) × Wd M => (P.cS h σ z.1 z.2 0, z.2) := fun σ => (h1 σ).prodMk measurable_snd
  have h3 : ∀ x, Measurable fun z : Yy (side M h) × Wd M => P.gx h z.1 x := fun x => by
    unfold RPar.gx
    exact (measurable_const.mul ((((ScP.ms_site x).comp measurable_fst).norm).pow_const 2)).sub measurable_const
  refine ⟨fun σ q => ?_, fun σ q => ?_, fun σ i q => ?_⟩
  · unfold RPar.stepF
    exact (Finset.measurable_sum _ fun t _ => (HE.m σ _).comp (h2 σ)).add (ms_kerX H hh measurable_fst (h1 σ) q)
  · unfold RPar.stepF
    exact (((Finset.measurable_sum _ fun t _ => ((HE.W σ _).comp (h2 σ)).add (ms_dnS H hh HE σ _)).sub measurable_const).sub (Finset.measurable_sum _ fun x _ => measurable_const.mul (h3 x))).add (measurable_const.mul (h3 q))
  · unfold RPar.stepF
    by_cases e : i = h
    · subst e
      simp only [dif_pos]
      exact ((HE.m σ _).comp (h2 σ)).add ((HE.W σ _).comp (h2 σ))
    · simp only [dif_neg e]
      exact (HE.t σ i q).comp (h2 σ)

end

include hh in
theorem cn_rd {σ : Fam g} {w w' : Wd M} (hw : ∀ x ∈ HO σ h, (w h).1 x = (w' h).1 x ∧ ∀ b : frB (side M h), b.1.1 = x → (w h).2 b = (w' h).2 b) (y : Yy (side M h)) (l : Lb (side M h) → ℝ) : P.cn h σ y w l = P.cn h σ y w' l := by
  refine Prod.ext (funext fun x => ?_) ?_
  · rw [cn_fst, cn_fst]
    split_ifs with hx
    · exact (hw x hx).1
    · rfl
  · rw [cn_snd, cn_snd]
    have : raw P h σ y w l = raw P h σ y w' l := funext fun b => by
      unfold TyR.raw
      split_ifs with hb
      · exact (hw _ hb).2 b rfl
      · rfl
    rw [this]

include hh in
theorem step_rd {E : RF g (h + 1)} (HE : RdE E) : RdE (P.stepF h E) := fun σ hσ y w w' hw => by
  have hw0 := hw h le_rfl hh
  have hw1 : HeldEq (h + 1) σ w w' := fun i hi => hw i (by omega)
  have c0 : ∀ c ∈ σ, ∀ l, P.cn h {c} y w l = P.cn h {c} y w' l := fun c hc l => cn_rd hh (fun x hx => hw0 x (by
    rw [((famUnion M κ g σ hσ).2 h hh).1]; exact mem_biUnion.2 ⟨c, hc, hx⟩)) y l
  have c2 : ∀ c ∈ σ, P.sh1 h y w c = P.sh1 h y w' c := fun c hc => by
    have e1 : P.E0 h y w c = P.E0 h y w' c := funext fun l => by unfold RPar.E0; rw [c0 c hc]
    have e2 : P.okS h y w c = P.okS h y w' c := by unfold RPar.okS; rw [c0 c hc]
    unfold RPar.sh1; simp only [e1, e2]
  have c3 : P.shf h σ y w = P.shf h σ y w' := funext fun u => by unfold RPar.shf; exact Finset.sum_congr rfl fun c hc => by rw [c2 c hc]
  have c4 : ∀ η, P.cS h σ y w η = P.cS h σ y w' η := fun η => by unfold RPar.cS; rw [c3, cn_rd hh hw0]
  have c5 := fun Y => HE σ hσ Y w w' hw1
  have c6 : ∀ η, P.EK h E σ y w η = P.EK h E σ y w' η := fun η => by
    unfold RPar.EK; rw [c4, (c5 _).1, (c5 _).2.1, (c5 _).2.2]
  have c7 : P.dnS h E σ y w = P.dnS h E σ y w' := funext fun x => by
    unfold RPar.dnS RPar.wgS; simp only [c3, c6]
  unfold RPar.stepF
  refine ⟨?_, ?_, ?_⟩
  · funext q; simp only [c4, (c5 _).1]
  · funext q; simp only [c4, (c5 _).2.1, c7]
  · funext i q; simp only [c4, (c5 _).1, (c5 _).2.1, (c5 _).2.2]

end step

theorem top_ms (P : RPar g) (j : ℕ) : MsE (P.topF j) := by
  have h1 : ∀ x, Measurable fun z : Yy (side M j) × Wd M => z.1.1 x := fun x => (ScP.ms_site x).comp measurable_fst
  refine ⟨fun σ q => ?_, fun σ q => ?_, fun σ i q => ?_⟩
  · unfold RPar.topF
    refine ((measurable_const.mul (Finset.measurable_sum _ fun μ _ => ?_)).add (measurable_const.mul ((((h1 q).norm.pow_const 2).sub measurable_const).pow_const 2))).add
      (measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_))
    · refine (Measurable.norm ?_).pow_const 2
      unfold covD
      exact (((ScP.ms_linkC _).comp measurable_fst).mul (h1 _)).sub (h1 _)
    · exact ((Complex.measurable_arg.comp ((ScP.ms_plaq r).comp measurable_fst)).div_const _).pow_const 2
  · unfold RPar.topF
    exact measurable_const.mul ((measurable_const.mul ((h1 q).norm.pow_const 2)).sub measurable_const)
  · exact measurable_const

theorem top_rd (P : RPar g) (j : ℕ) : RdE (P.topF j) := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

include H in
theorem Fh_ms {h : ℕ} (hh : h ≤ g.N) : MsE (P.Fh h) := by
  have key : ∀ n h, h + n = g.N → MsE (P.fun_ n h) := fun n => by
    induction n with
    | zero => intro h _; exact top_ms P h
    | succ n ih => intro h hn; exact step_ms H (by omega) (ih (h + 1) (by omega))
  exact key _ h (by omega)
theorem Fh_rd (P : RPar g) {h : ℕ} (hh : h ≤ g.N) : RdE (P.Fh h) := by
  have key : ∀ n h, h + n = g.N → RdE (P.fun_ n h) := fun n => by
    induction n with
    | zero => intro h _; exact top_rd P h
    | succ n ih => intro h hn; exact step_rd (by omega) (ih (h + 1) (by omega))
  exact key _ h (by omega)

/-! ## the constants -/

/-- the parameters are as in `Ctx` for large `K`, small `cR`, small `η`. -/
theorem ctx_ex (A : RBase) (hA : A.OK) (hδ : 0 < A.δ) (hMc : 1 ≤ A.Mc) : ∃ cD Cc Ce cR₁ η₁ : ℝ, 0 < cD ∧ cD ≤ A.k.c₂ ∧ 1 ≤ Ce ∧ 0 < cR₁ ∧ 0 < η₁ ∧ η₁ ≤ 1 ∧ ∀ K : ℝ, 100 ≤ K → ∀ cR : ℝ, 0 < cR → cR ≤ cR₁ / K → ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η → Ctx P A K cR cD Cc Ce := by
  have hgM := hA.gM_pos
  obtain ⟨Ce, cs, hCe, hcs, hcs2, hE⟩ := engLoc A.δ A.Mc A.gM A.k hδ hMc hgM hA.gM_le hA.F1
  obtain ⟨Cc, hCc, hC⟩ := cenLaw A.δ A.Mc A.gM A.k hδ hMc hgM hA.gM_le hA.F1 hA.hol
  have hcD := hA.cD_pos
  have hγ := hA.γ_pos
  have hγM := hA.γ_le
  set cD : ℝ := min cs A.cD with hcDd
  have hcD0 : 0 < cD := lt_min hcs hcD
  have hcDk : cD ≤ A.k.c₂ := (min_le_left _ _).trans hcs2
  have hCm := A.k.Cm_le
  have ht0 : 0 < IrP.tt A.k cD := div_pos hcD0 (by linarith)
  refine ⟨cD, Cc, Ce, min (IrP.tt A.k cD / 2) (min (1 / 100) (1 / (400 * Cc))), min 1 cD, hcD0, hcDk, hCe, lt_min (by positivity) (lt_min (by norm_num) (by positivity)), lt_min one_pos hcD0, min_le_left _ _, ?_⟩
  intro K hK cR hcR hcR' η hη hη' M κ _ g P hP
  have hK0 : 0 < K := by linarith
  rw [le_div_iff₀ hK0] at hcR'
  have hP1 := TyR.Good_mono hη (hη'.trans (min_le_left _ _)) hP
  have hc7 : P.c₇ = cR * K := by rw [hP.c₇_eq]; ring
  have hx : ∀ l, l ≤ g.N → P.p.x₀ * 5 ^ (g.N - l) ≤ cD := fun l hl =>
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le).trans hP.x_le).trans (hη'.trans (min_le_right _ _))
  have hF1 : MinF1 P.p.δ P.p.Mc A.gM A.k := by rw [hP.hδ, hP.hMc]; exact hA.F1
  have hHo : MinHol P.p.δ P.p.Mc A.k := by rw [hP.hδ, hP.hMc]; exact hA.hol
  refine ⟨hK, hA, hP1, hcR, ?_, ?_, ?_, hC, fun l hl => ?_, fun l hl => ?_⟩
  · rw [hc7]; have := hcR'.trans (min_le_left _ _); linarith
  · rw [hc7]; exact hcR'.trans ((min_le_right _ _).trans (min_le_left _ _))
  · rw [hc7]; have := hcR'.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  · exact ⟨hF1, hHo, hgM, le_rfl, hA.gM_le, hcD0, hcDk, hl, hP.hc₀, hP.div, hP.x_pos.le, hx l hl,
      TyR.Loc_mono (hE cs hcs le_rfl M g.N l hP.div hl P.p hP.hδ hP.hMc hP.hc₀ hP.x_pos.le ((hx l hl).trans (min_le_left _ _))) (min_le_left _ _)⟩
  · exact ⟨hF1, hHo, hγ, by linarith, hA.gM_le, hcD0, hcDk, hl, hP.hc₀, hP.div, hP.x_pos.le, hx l hl, TyR.Loc_mono (hP.flow l hl).1 (min_le_right _ _)⟩

/-- a claim for all parameters as in `Ctx` is a lemma of the common form. -/
theorem rlem_ctx {C : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop}
    (HC : ∀ (A : RBase) (K cR cD Cc Ce : ℝ) (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), Ctx P A K cR cD Cc Ce → C A K cR P) : RLem C := by
  refine TyR.rlem_use (C₀ := fun _ _ _ => fun {_ _} _ {_} _ => True) (GeP.rlem_of _ fun _ _ _ _ _ _ _ _ _ _ => trivial) fun A hA hδ hMc => ?_
  obtain ⟨cD, Cc, Ce, cR₁, η₁, h1, h2, h3, h4, h5, h6, h7⟩ := ctx_ex A hA hδ hMc
  refine ⟨100, by norm_num, fun K hK => ⟨cR₁ / K, by positivity, fun cR hcR hcR' => ⟨η₁, h5, fun M κ _ g P hP _ => HC A K cR cD Cc Ce M κ g P (h7 K hK cR hcR hcR' η₁ h5 le_rfl M κ g P hP)⟩⟩⟩

end

end LaP

open LaP in
/-- **L0.** -/
theorem regLaw [LamR] : RegLaw := by
  refine rlem_ctx fun A K cR cD Cc Ce M κ _ g P H h hh σ => ?_
  have h1 := Fh_cov H hh
  have h2 := Fh_ms H hh
  have h3 := Fh_rd P hh
  refine ⟨h1.c σ, fun hσ y w w' hw => ?_, fun q => ⟨h2.m σ q, h2.W σ q⟩, h2.t σ⟩
  obtain ⟨a1, a2, a3⟩ := h3 σ hσ y w w' hw
  exact ⟨fun q => ⟨congrFun a1 q, congrFun a2 q⟩, fun i q => congrFun (congrFun a3 i) q⟩

open LaP in
/-- the hole-free functions at the centre. -/
theorem holeInv [LamR] : HoleInv := by
  refine rlem_ctx fun A K cR cD Cc Ce M κ _ g P H h hh q => ?_
  have h7 := H.c7t
  refine ⟨fun lam y hy => ⟨(CeP.Rgl_gauge P.p _ _ lam y q).2 hy, ?_, ?_⟩, ?_, ?_⟩
  · exact congrArg (fun z : ℂ => z.re / P.p.e₀ ^ 2) (cF_inv (H.cE h hh) h7.le hy lam)
  · exact congrArg (fun z : ℂ => z.re) (cF_inv (H.cW h hh) h7.le hy lam)
  · have h3 := (Complex.measurable_re.comp (cF_meas (H.cE h hh) h7 (P.rh h / 4) q)).div_const (P.p.e₀ ^ 2)
    refine (congrArg Measurable (funext fun z => ?_)).mp h3
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · simp
  · have h3 := Complex.measurable_re.comp (cF_meas (H.cW h hh) h7 (P.rh h / 4) q)
    refine (congrArg Measurable (funext fun z => ?_)).mp h3
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · simp

end PaperLean

/-!
# The induction statement at the finest height
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

open NewLeanP5 (dT)

/-! ## the energy density in a gauge -/

/-- the principal angle of a plaquette is the curvature of small real angles. -/
theorem arg_cur {n : ℕ} [NeZero n] {y : Yy n} {α : Bo n → ℂ} {mu : Si n → Circle} (hα : ∀ b, (α b).im = 0) (r : Pl n) (hc : ‖cur α r‖ ≤ 3)
    (h1 : Complex.exp (Complex.I * α (r.1, r.2.1.1)) = cl (guC mu y.2) (r.1, r.2.1.1)) (h2 : Complex.exp (Complex.I * α (r.1 + ev n r.2.1.1, r.2.1.2)) = cl (guC mu y.2) (r.1 + ev n r.2.1.1, r.2.1.2))
    (h3 : Complex.exp (Complex.I * α (r.1 + ev n r.2.1.2, r.2.1.1)) = cl (guC mu y.2) (r.1 + ev n r.2.1.2, r.2.1.1)) (h4 : Complex.exp (Complex.I * α (r.1, r.2.1.2)) = cl (guC mu y.2) (r.1, r.2.1.2)) :
    ((Complex.arg (plaqU (cl y.2) r) : ℝ) : ℂ) = cur α r := by
  have him : (cur α r).im = 0 := by unfold cur; simp [hα]
  have hre : cur α r = (((cur α r).re : ℝ) : ℂ) := Complex.ext rfl (by rw [him, Complex.ofReal_im])
  have e1 : plaqU (cl y.2) r = Complex.exp (Complex.I * cur α r) := by
    rw [← ScP.plaq_gu mu y.2 r]
    unfold plaqU
    rw [← h1, ← h2, ← h3, ← h4, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; unfold cur; ring
  have h5 : |(cur α r).re| ≤ 3 := (Complex.abs_re_le_norm _).trans hc
  rw [e1]
  conv_rhs => rw [hre]
  congr 1
  rw [hre, mul_comm, Complex.arg_exp_mul_I]
  have h6 := abs_le.1 h5
  have h7 := Real.pi_gt_three
  exact (toIocMod_eq_self _).2 ⟨by linarith [h6.1], by linarith [h6.2]⟩

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the energy density of the finest level in a configuration that is, near `q`, the configuration `y` in a gauge. -/
theorem enD_top [LamR] (P : RPar g) (he : P.p.e₀ ≠ 0) {F : FF M g.N} (hF : F.Real) {y : Yy (side M g.N)} {mu : Si (side M g.N) → Circle} (q : Si (side M g.N)) (h0 : F.ψ q = (P.p.e₀ : ℂ) * (mu q : ℂ) * y.1 q)
    (h1 : ∀ ν, F.ψ (q + ev _ ν) = (P.p.e₀ : ℂ) * (mu (q + ev _ ν) : ℂ) * y.1 (q + ev _ ν)) (h2 : ∀ ν, Complex.exp (Complex.I * F.α (q, ν)) = cl (guC mu y.2) (q, ν)) (h3 : ∀ ν ν', Complex.exp (Complex.I * F.α (q + ev _ ν, ν')) = cl (guC mu y.2) (q + ev _ ν, ν'))
    (hc : ∀ r : Pl (side M g.N), r.1 = q → ‖cur F.α r‖ ≤ 3) (σ : Fam g) (w : Wd M) :
    enD P.p.x₀ F q = ((P.p.e₀ ^ 2 * (P.topF g.N).mS σ y w q : ℝ) : ℂ) ∧ F.ψ' q * F.ψ q - (P.p.x₀ : ℂ) ^ 2 = ((P.p.e₀ ^ 2 * ‖y.1 q‖ ^ 2 - P.p.x₀ ^ 2 : ℝ) : ℂ) := by
  have hnn : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hmu : ∀ x, ‖(mu x : ℂ)‖ = 1 := fun x => Circle.norm_coe _
  have p1 : F.ψ' q * F.ψ q = ((P.p.e₀ ^ 2 * ‖y.1 q‖ ^ 2 : ℝ) : ℂ) := by
    rw [hF.1, hnn, h0, norm_mul, norm_mul, hmu, mul_one, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have p2 : ∀ ν : Fin 3, dif F.α F.ψ (q, ν) * dif (-F.α) F.ψ' (q, ν) = ((P.p.e₀ ^ 2 * ‖covD (cl y.2) y.1 (q, ν)‖ ^ 2 : ℝ) : ℂ) := fun ν => by
    have e1 : dif F.α F.ψ (q, ν) = (P.p.e₀ : ℂ) * (mu q : ℂ) * covD (cl y.2) y.1 (q, ν) := by
      unfold dif covD
      show Complex.exp (Complex.I * F.α (q, ν)) * F.ψ (q + ev _ ν) - F.ψ q = _
      rw [h2, h1, h0]
      unfold cl guC
      have := Circle.coe_ne_zero (mu (q + ev _ ν))
      simp only [Circle.coe_mul, Circle.coe_inv]
      field_simp
    have e2 : dif (-F.α) F.ψ' (q, ν) = (starRingEnd ℂ) (dif F.α F.ψ (q, ν)) := by
      unfold dif
      show Complex.exp (Complex.I * -F.α (q, ν)) * F.ψ' (q + ev _ ν) - F.ψ' q = (starRingEnd ℂ) (Complex.exp (Complex.I * F.α (q, ν)) * F.ψ (q + ev _ ν) - F.ψ q)
      rw [map_sub, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, hF.1, hF.1, Complex.conj_eq_iff_im.2 (hF.2 _)]
      congr 3; ring
    rw [e2, mul_comm, hnn, e1, norm_mul, norm_mul, hmu, mul_one, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have p3 : ∀ r ∈ univ.filter (fun r : Pl (side M g.N) => r.1 = q), cur F.α r ^ 2 = ((Complex.arg (plaqU (cl y.2) r) ^ 2 : ℝ) : ℂ) := fun r hr => by
    have hr' := (mem_filter.1 hr).2
    rw [Complex.ofReal_pow, arg_cur (mu := mu) hF.2 r (hc r hr') (by rw [hr']; exact h2 _) (by rw [hr']; exact h3 _ _) (by rw [hr']; exact h3 _ _) (by rw [hr']; exact h2 _)]
  constructor
  · unfold enD RPar.topF
    simp only [p2, p1]
    rw [Finset.sum_congr rfl p3]
    have e3 : ∑ r ∈ univ.filter (fun r : Pl (side M g.N) => r.1 = q), (Complex.arg (plaqU (cl y.2) r) / P.p.e₀) ^ 2 = (∑ r ∈ univ.filter (fun r : Pl (side M g.N) => r.1 = q), Complex.arg (plaqU (cl y.2) r) ^ 2) / P.p.e₀ ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ => div_pow _ _ _
    rw [e3, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Finset.mul_sum]
    generalize ∑ ν : Fin 3, ‖covD (cl y.2) y.1 (q, ν)‖ ^ 2 = S1
    generalize ∑ r ∈ univ.filter (fun r : Pl (side M g.N) => r.1 = q), Complex.arg (plaqU (cl y.2) r) ^ 2 = S2
    have hreal : P.p.e₀ ^ 2 * (1 / 2 * S1 + lamR * P.p.e₀ ^ 2 * (‖y.1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 + 1 / 2 * (S2 / P.p.e₀ ^ 2)) = 1 / 2 * (P.p.e₀ ^ 2 * S1) + lamR * (P.p.e₀ ^ 2 * ‖y.1 q‖ ^ 2 - P.p.x₀ ^ 2) ^ 2 + 1 / 2 * S2 := by
      field_simp
    rw [hreal]; push_cast; ring
  · rw [p1]; push_cast; ring

/-- the functions of the finest level at `q` depend on the configuration near `q` only. -/
theorem top_loc [LamR] (P : RPar g) {y y' : Yy (side M g.N)} (q : Si (side M g.N)) (h0 : agr y y' q) (h1 : ∀ ν, agr y y' (q + ev _ ν)) (σ σ' : Fam g) (w w' : Wd M) :
    (P.topF g.N).mS σ y w q = (P.topF g.N).mS σ' y' w' q ∧ (P.topF g.N).WS σ y w q = (P.topF g.N).WS σ' y' w' q := by
  unfold RPar.topF
  constructor
  · have e1 : ∀ ν, covD (cl y.2) y.1 (q, ν) = covD (cl y'.2) y'.1 (q, ν) := fun ν => by
      unfold covD cl
      show (y.2 (q, ν) : ℂ) * y.1 (q + ev _ ν) - y.1 q = (y'.2 (q, ν) : ℂ) * y'.1 (q + ev _ ν) - y'.1 q
      rw [h0.2, h0.1, (h1 ν).1]
    have e2 : ∀ r ∈ univ.filter (fun r : Pl (side M g.N) => r.1 = q), (Complex.arg (plaqU (cl y.2) r) / P.p.e₀) ^ 2 = (Complex.arg (plaqU (cl y'.2) r) / P.p.e₀) ^ 2 := fun r hr => by
      have hr' := (mem_filter.1 hr).2
      have : plaqU (cl y.2) r = plaqU (cl y'.2) r := by
        unfold plaqU cl
        rw [hr', h0.2, h0.2, (h1 _).2, (h1 _).2]
      rw [this]
    simp only [e1, h0.1]
    rw [Finset.sum_congr rfl e2]
  · simp only [h0.1]

variable [LamR]
variable {P : RPar g} {A : RBase} {K cR cD Cc Ce : ℝ} (H : Ctx P A K cR cD Cc Ce)

include H in
theorem rh25 (i : ℕ) : 25 ≤ P.rh i := by
  have h0 : 25 ≤ P.rh 0 := by
    have h1 := H.good.rh_zero
    have h2 := g.r_pos
    have h3 := H.good.rh_dvd 1
    rw [h1.1]
    exact Nat.le_of_dvd (by omega) h3
  exact h0.trans (monotone_nat_of_le_succ H.good.rh_mono (Nat.zero_le i))

include H in
/-- **(C1) at the finest height.** -/
theorem top_C1 (hK : 2 * A.CW ≤ K) (hcRL : lamHi * cR ≤ 1) (hx : P.p.x₀ ≤ cR) (hL : 3 ≤ P.LL g.N) (hS1 : (P.rh g.N : ℝ) / 2 * P.Omg K g.N ≤ P.c₇) : P.IndC1 A K cR g.N := by
  intro K₁ J w s r hr Y hF hdis hs hY q hqR hqJ hdp x hxq
  have hcR : cR ≤ 1 := (le_mul_of_one_le_left H.cR_pos.le one_le_lamHi).trans hcRL
  have hG := H.good
  have hx' : x = q := by rw [← hxq, EnG.prj_top]
  subst hx'
  have he0 := hG.e_pos
  have hK1 : 1 ≤ K := H.K0
  have hrh := rh25 H g.N
  have hside := (hG.side_le g.N le_rfl).2
  set k₀ : ↥J → Bool := fun _ => false with hk₀
  -- the dependence on the states
  have hst : ∀ ω k z, dT z x ≤ P.rh g.N → agr (Y ω k) (Y ω k₀) z := fun ω k z hz => by
    have h1 := TyR.sw_const (fun k => ((Y ω k).1 z, fun μ => (Y ω k).2 (z, μ))) (fun k k' c hc => by
      obtain ⟨a1, a2⟩ := hY.A1 ω k k' c hc z fun z' hz' => TyR.geo1d hK1 hG le_rfl (hqJ c.1 c.2) hz hz'
      exact Prod.ext a1 (funext a2)) k k₀
    exact ⟨congrArg Prod.fst h1, fun μ => congrFun (congrArg Prod.snd h1) μ⟩
  have hev : ∀ (z : Si (side M g.N)) ν d, dT z x ≤ d → dT (z + ev _ ν) x ≤ d + 1 := fun z ν d hz => by
    have h1 := MiP.dT_tri (z + ev _ ν) z x
    have h2 := MiP.dT_ev1 z ν
    rw [MiP.dT_comm] at h2
    omega
  have hxx : dT x x = 0 := MiP.dT_self x
  -- the reference
  obtain ⟨lam, F, hFb, hcur, hR⟩ := hY.A3 k₀ x (by rw [TyR.stK_off]; exact hdp)
  rw [one_mul] at hFb hcur
  have hc5 : ∀ c : ℝ, c * (1 / 5 : ℝ) ^ (g.N - g.N) = c := fun c => by rw [Nat.sub_self, pow_zero, mul_one]
  have hc25 : ∀ c : ℝ, c * (1 / 25 : ℝ) ^ (g.N - g.N) = c := fun c => by rw [Nat.sub_self, pow_zero, mul_one]
  have heps : P.p.eps g.N = P.p.e₀ := by unfold Par.eps; rw [Nat.sub_self, pow_zero, mul_one]
  let mu : Si (side M g.N) → Circle := fun z => Circle.exp (-lam z)
  have hmu : ∀ z, (mu z : ℂ) = Complex.exp (-Complex.I * lam z) := fun z => by
    show ((Circle.exp (-lam z) : Circle) : ℂ) = _
    rw [Circle.coe_exp]; congr 1; push_cast; ring
  have hψ : ∀ ω z, dT z x ≤ P.rh g.N → (F ω).ψ z = (P.p.e₀ : ℂ) * (mu z : ℂ) * (Y ω k₀).1 z := fun ω z hz => by
    have h1 := (hR ω).z z hz
    have h2 := ((hR ω).crit.top rfl z).1
    rw [EnG.prj_top] at h2
    rw [← h2, h1, heps, hmu]
  have hα : ∀ ω (b : Bo (side M g.N)), dT b.1 x ≤ P.rh g.N → dT (b.1 + ev _ b.2) x ≤ P.rh g.N → Complex.exp (Complex.I * (F ω).α b) = cl (guC mu (Y ω k₀).2) b := fun ω b h1 h2 => by
    have h3 := (hR ω).u b h1 h2
    rw [EnG.Qb_top, Nat.sub_self, pow_zero, one_mul] at h3
    rw [h3]
    unfold cl guC
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, hmu, hmu, ← Complex.exp_neg]
    congr 2; ring
  -- small curvature
  have hOm0 : 0 ≤ P.Omg K g.N := by
    unfold RPar.Omg Par.eh; have := TyR.pk_nn (P := P) g.N; positivity
  have hrhR : (25 : ℝ) ≤ P.rh g.N := by exact_mod_cast hrh
  have hOm3 : P.Omg K g.N ≤ P.c₇ := by nlinarith
  have hcur' : ∀ ω (r : Pl (side M g.N)), dT r.1 x ≤ P.rh g.N / 2 → ‖cur (F ω).α r‖ ≤ P.Omg K g.N := fun ω r hr => by
    have h1 := hcur ω r (by rw [EnG.prj_top]; exact hr)
    rwa [hc25] at h1
  have hc7 := H.c7'
  have henD := fun ω σ => enD_top P he0.ne' (hR ω).real (y := Y ω k₀) (mu := mu) x (hψ ω x (by omega)) (fun ν => hψ ω _ ((hev x ν 0 hxx.le).trans (by omega))) (fun ν => hα ω (x, ν) (by show dT x x ≤ _; omega) ((hev x ν 0 hxx.le).trans (by omega)))
    (fun ν ν' => hα ω (x + ev _ ν, ν') ((hev x ν 0 hxx.le).trans (by omega)) ((hev _ ν' 1 (hev x ν 0 hxx.le)).trans (by omega))) (fun r hr => (hcur' ω r (by rw [hr]; omega)).trans (by linarith)) σ w
  have hloc := fun ω (k : ↥J → Bool) => top_loc P (y := Y ω k) (y' := Y ω k₀) x (hst ω k x (by omega)) (fun ν => hst ω k _ ((hev x ν 0 hxx.le).trans (by omega))) (stK K₁ J k) K₁ w w
  have hCW := H.ok.CW_le
  have hcRp := H.cR_pos
  have hx0 := hG.x_pos
  have eN : P.Fh g.N = P.topF g.N := Fh_top P
  rw [eN]
  refine ⟨?_, ?_, fun hfar => ?_⟩
  · -- the interactions
    have h1 : s.NB x (fun ω => (P.μ₀ : ℂ) * ((F ω).ψ' x * (F ω).ψ x - (P.p.x₀ : ℂ) ^ 2)) (‖(P.μ₀ : ℂ)‖ * (cR * cR + ‖(P.p.x₀ : ℂ) ^ 2‖)) := by
      have a1 := hFb.ψ'_le x
      have a2 := hFb.ψ_le x
      rw [hc5] at a1 a2
      exact ((a1.mul a2).sub (Sys.NB.const x _)).const_mul _
    refine ((NeP.fst_NB (s' := (regW g.N J r hr).swi) h1).congr fun ω => ?_).mono ?_
    · rw [(hloc (ordO ω) (kapO ω)).2]
      show _ = (P.μ₀ : ℂ) * ((F (ordO ω)).ψ' x * (F (ordO ω)).ψ x - (P.p.x₀ : ℂ) ^ 2)
      rw [(henD (ordO ω) K₁).2, ← Complex.ofReal_mul]
      rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have b1 : cR * cR + P.p.x₀ ^ 2 ≤ 2 := by nlinarith
      calc _ ≤ A.CW * 2 := mul_le_mul hG.μ_le b1 (by positivity) (by linarith)
        _ ≤ K := by linarith
  · -- the energies
    have h1 := ElP.enD_NB (x₀ := P.p.x₀) hcRp.le hcRL hFb hx0.le (by rw [show MiP.lu g.N g.N = 1 by unfold MiP.lu; rw [Nat.sub_self, pow_zero], mul_one]; exact hx) x
    rw [show MiP.lu g.N g.N = 1 by unfold MiP.lu; rw [Nat.sub_self, pow_zero], one_pow, mul_one] at h1
    refine ((NeP.fst_NB (s' := (regW g.N J r hr).swi) (h1.const_mul (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ))).congr fun ω => ?_).mono ?_
    · rw [(hloc (ordO ω) (kapO ω)).1]
      show _ = (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ) * enD P.p.x₀ (F (ordO ω)) x
      rw [(henD (ordO ω) K₁).1]
      norm_cast
      field_simp
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have e1 : P.p.e₀ = Real.exp (-P.LL g.N) := by
        rw [← TyR.eh_exp hG]; unfold Par.eh; rw [Nat.sub_self, pow_zero, mul_one]
      have e2 : (P.p.e₀ ^ 2)⁻¹ = Real.exp (2 * P.LL g.N) := by
        rw [e1, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      rw [e2]
      have e3 : Real.exp (3 * P.LL g.N) = Real.exp (2 * P.LL g.N) * Real.exp (P.LL g.N) := by rw [← Real.exp_add]; congr 1; ring
      rw [e3]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have e4 : (8 : ℝ) ≤ Real.exp 3 := by
        have h1 := Real.exp_one_gt_d9
        have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have e5 := Real.exp_le_exp.2 hL
      nlinarith
  · -- the folded data are the data: the differences are 0
    have hs1 : 1 ≤ P.rh g.N / 4 := by omega
    have hs4 : 4 * (P.rh g.N / 4) + 4 ≤ side M g.N := by omega
    have hRg : ∀ ω, P.p.Rgl g.N (P.rh g.N / 4) P.c₇ (Y ω k₀) x := fun ω => by
      constructor
      · intro z
        rw [hc5]
        have hb := CeP.fold_ball hs4 x z
        show ‖(P.p.eps g.N : ℂ) * ((radG (Y ω k₀).2 x (fold (P.rh g.N / 4) x z) : Circle) : ℂ) * (Y ω k₀).1 (fold (P.rh g.N / 4) x z)‖ ≤ _
        have h1 := (hFb.ψ_le (fold (P.rh g.N / 4) x z)).norm_le ω
        rw [hc5, hψ ω _ (hb.trans (by omega)), norm_mul, norm_mul, Circle.norm_coe, mul_one] at h1
        rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, heps]
        refine h1.trans ?_
        rw [hG.c₇_eq]; nlinarith
      · intro b
        rw [hc5]
        have e1 : P.p.fa g.N (P.rh g.N / 4) (Y ω k₀) x b = ((foldA (P.rh g.N / 4) x (guC (radG (Y ω k₀).2 x) (Y ω k₀).2) b : ℝ) : ℂ) := by
          unfold Par.fa; rw [Nat.sub_self, pow_zero, one_mul]
        rw [e1, Complex.norm_real, Real.norm_eq_abs]
        obtain ⟨b', h1, h2, h3⟩ := ((foldLaw (side M g.N) (P.rh g.N / 4) hs4 hs1 x).2.2.2.1 (guC (radG (Y ω k₀).2 x) (Y ω k₀).2)).2 b
        rcases h1 with h1 | h1
        · rw [h1, abs_zero]; exact H.c7p.le
        · rw [h1]
          have hs2 : 2 * ((P.rh g.N / 4 : ℕ) : ℝ) * P.Omg K g.N ≤ P.c₇ := by
            refine le_trans (mul_le_mul_of_nonneg_right ?_ hOm0) hS1
            have : ((P.rh g.N / 4 : ℕ) : ℝ) ≤ (P.rh g.N : ℝ) / 4 := Nat.cast_div_le
            linarith
          refine ((radLaw (side M g.N) (Y ω k₀).2 x).2.2 (P.rh g.N / 4) (P.Omg K g.N) hs4 hOm0 (hs2.trans (by linarith)) (fun r hr => ?_) b' h2 h3).trans hs2
          have c00 : dT r.1 x ≤ P.rh g.N / 4 := by have := hr 0 0; simpa using this
          have c1 := hev r.1 r.2.1.1 _ c00
          have c2 := hev r.1 r.2.1.2 _ c00
          have c3 := hev _ r.2.1.2 _ c1
          have c4 := hev _ r.2.1.1 _ c2
          have h4 := hcur' ω r (by omega)
          have h5 := arg_cur (y := Y ω k₀) (mu := mu) (hR ω).real.2 r (h4.trans (by linarith)) (hα ω _ (by show dT r.1 x ≤ _; omega) (by show dT (r.1 + ev _ r.2.1.1) x ≤ _; omega)) (hα ω _ (by show dT (r.1 + ev _ r.2.1.1) x ≤ _; omega) (by show dT (r.1 + ev _ r.2.1.1 + ev _ r.2.1.2) x ≤ _; omega))
            (hα ω _ (by show dT (r.1 + ev _ r.2.1.2) x ≤ _; omega) (by show dT (r.1 + ev _ r.2.1.2 + ev _ r.2.1.1) x ≤ _; omega)) (hα ω _ (by show dT r.1 x ≤ _; omega) (by show dT (r.1 + ev _ r.2.1.2) x ≤ _; omega))
          rw [← h5, Complex.norm_real] at h4
          exact h4
    have hmain : ∀ ω, (P.topF g.N).mS K₁ (Y ω k₀) w x = P.eLh g.N (Y ω k₀) x ∧ (P.topF g.N).WS K₁ (Y ω k₀) w x = P.wLh g.N (Y ω k₀) x := fun ω => by
      have hsol := (H.cE g.N le_rfl).sol (sm_rgl (hRg ω) H.c7t.le)
      set F₂ : FF M g.N := P.cLh g.N (Y ω k₀) x with hF₂
      have hcr : Crit P.p.K g.N P.p.x₀ F₂ (P.p.fz g.N (P.rh g.N / 4) (Y ω k₀) x) (CeP.cj (P.p.fz g.N (P.rh g.N / 4) (Y ω k₀) x)) (P.p.fa g.N (P.rh g.N / 4) (Y ω k₀) x) := hsol.1
      have hα2 : ∀ b, F₂.α b = ((foldA (P.rh g.N / 4) x (guC (radG (Y ω k₀).2 x) (Y ω k₀).2) b : ℝ) : ℂ) := fun b => by
        have h1 := congrFun hcr.avg b
        rw [EnG.Qb_top] at h1
        rw [h1]; unfold Par.fa; rw [Nat.sub_self, pow_zero, one_mul]
      have hψ2 : ∀ z, F₂.ψ z = P.p.fz g.N (P.rh g.N / 4) (Y ω k₀) x z ∧ F₂.ψ' z = CeP.cj (P.p.fz g.N (P.rh g.N / 4) (Y ω k₀) x) z := fun z => by
        have h1 := hcr.top rfl z
        rw [EnG.prj_top] at h1
        exact ⟨h1.1.symm, h1.2.symm⟩
      have hRe : F₂.Real := ⟨fun z => by rw [(hψ2 z).1, (hψ2 z).2]; rfl, fun b => by rw [hα2, Complex.ofReal_im]⟩
      have g1 : ∀ z, dT z x ≤ P.rh g.N / 4 → F₂.ψ z = (P.p.e₀ : ℂ) * ((radG (Y ω k₀).2 x z : Circle) : ℂ) * (Y ω k₀).1 z := fun z hz => by
        rw [(hψ2 z).1]
        unfold Par.fz
        rw [CeP.fold_id hs4 x z hz, heps]
      have g2 : ∀ b : Bo (side M g.N), dT b.1 x ≤ P.rh g.N / 4 → dT (b.1 + ev _ b.2) x ≤ P.rh g.N / 4 → Complex.exp (Complex.I * F₂.α b) = cl (guC (radG (Y ω k₀).2 x) (Y ω k₀).2) b := fun b h1 h2 => by
        rw [hα2, CeP.foldA_in hs4 x _ b h1 h2, mul_comm, ← Circle.coe_exp, Circle.exp_arg]; rfl
      have g3 : ∀ b, ‖F₂.α b‖ ≤ 1 / 100 := fun b => by
        have h1 := (hRg ω).2 b
        rw [hc5] at h1
        have h2 := congrFun hcr.avg b
        rw [EnG.Qb_top] at h2
        rw [h2]; linarith
      have g4 : ∀ r : Pl (side M g.N), r.1 = x → ‖cur F₂.α r‖ ≤ 3 := fun r _ => by
        unfold cur
        have h1 := norm_sub_le (F₂.α (r.1, r.2.1.1) + F₂.α (r.1 + ev _ r.2.1.1, r.2.1.2) - F₂.α (r.1 + ev _ r.2.1.2, r.2.1.1)) (F₂.α (r.1, r.2.1.2))
        have h2 := norm_sub_le (F₂.α (r.1, r.2.1.1) + F₂.α (r.1 + ev _ r.2.1.1, r.2.1.2)) (F₂.α (r.1 + ev _ r.2.1.2, r.2.1.1))
        have h3 := norm_add_le (F₂.α (r.1, r.2.1.1)) (F₂.α (r.1 + ev _ r.2.1.1, r.2.1.2))
        linarith [g3 (r.1, r.2.1.1), g3 (r.1 + ev _ r.2.1.1, r.2.1.2), g3 (r.1 + ev _ r.2.1.2, r.2.1.1), g3 (r.1, r.2.1.2)]
      have hE := enD_top P he0.ne' hRe (y := Y ω k₀) (mu := radG (Y ω k₀).2 x) x (g1 x (by omega)) (fun ν => g1 _ ((hev x ν 0 hxx.le).trans (by omega))) (fun ν => g2 (x, ν) (by show dT x x ≤ _; omega) ((hev x ν 0 hxx.le).trans (by omega)))
        (fun ν ν' => g2 (x + ev _ ν, ν') ((hev x ν 0 hxx.le).trans (by omega)) ((hev _ ν' 1 (hev x ν 0 hxx.le)).trans (by omega))) g4 K₁ w
      constructor
      · have e1 : mE g.N P.p.x₀ F₂ x = enD P.p.x₀ F₂ x := by
          unfold mE
          rw [Finset.Ico_self, Finset.sum_empty, add_zero]
          have : (univ.filter fun z : Si (side M g.N) => prj g.N g.N z = x) = {x} := by ext z; simp [EnG.prj_top]
          rw [this, Finset.sum_singleton]
        show _ = (mE g.N P.p.x₀ F₂ x).re / P.p.e₀ ^ 2
        rw [e1, hE.1, Complex.ofReal_re]
        field_simp
      · have e1 : P.p.WW P.μ₀ g.N x F₂ = P.μ₀ * (F₂.dat' g.N P.p.x₀ x * F₂.dat g.N P.p.x₀ x - (P.p.x₀ : ℂ) ^ 2) := by
          unfold Par.WW; rw [Nat.sub_self]; rfl
        have e2 := (datEq _ _ M g.N g.N le_rfl P.p.K P.p.x₀ F₂ _ _ _ hcr)
        have e3 : F₂.dat g.N P.p.x₀ x = F₂.ψ x := by rw [e2.1, (hψ2 x).1]
        have e4 : F₂.dat' g.N P.p.x₀ x = F₂.ψ' x := by rw [e2.2.1, (hψ2 x).2]
        show _ = (P.p.WW P.μ₀ g.N x F₂).re
        rw [e1, e3, e4, hE.2, ← Complex.ofReal_mul, Complex.ofReal_re]
        rfl
    -- the folded configuration does not depend on the states
    have hcL : ∀ ω k, P.cLh g.N (Y ω k) x = P.cLh g.N (Y ω k₀) x := fun ω k => by
      obtain ⟨e1, e2⟩ := CeP.D_loc P.p hs1 hs4 (y := Y ω k) (y' := Y ω k₀) (y₀ := x) (fun z hz => (hst ω k z (hz.trans (by omega))).1) (fun b hb _ => (hst ω k b.1 (hb.trans (by omega))).2 b.2)
      unfold RPar.cLh Par.cF; rw [e1, e2]
    constructor
    · refine ((Sys.NB.const x (0 : ℂ)).congr fun ω => ?_).mono (by rw [norm_zero]; exact (Real.exp_pos _).le)
      have e1 : P.eLh g.N (Y (ordO ω) (kapO ω)) x = P.eLh g.N (Y (ordO ω) k₀) x := by unfold RPar.eLh; rw [hcL]
      rw [e1, (hloc (ordO ω) (kapO ω)).1, (hmain (ordO ω)).1, sub_self, Complex.ofReal_zero]
    · refine ((Sys.NB.const x (0 : ℂ)).congr fun ω => ?_).mono (by rw [norm_zero]; exact (Real.exp_pos _).le)
      have e1 : P.wLh g.N (Y (ordO ω) (kapO ω)) x = P.wLh g.N (Y (ordO ω) k₀) x := by unfold RPar.wLh; rw [hcL]
      rw [e1, (hloc (ordO ω) (kapO ω)).2, (hmain (ordO ω)).2, sub_self, Complex.ofReal_zero]

/-- the induction statement at the finest height, from bounds of the numbers of this height. -/
theorem top_all (H : Ctx P A K cR cD Cc Ce) (hC1 : P.IndC1 A K cR g.N) : P.RegInd A K cR g.N where
  C0 σ _ w y _ := by
    unfold RPar.IdC
    rw [Fh_top, Nat.sub_self]
    have e1 : P.GG σ w 0 g.N y = Real.exp (-∑ q ∈ univ \ RR σ g.N, ((P.topF g.N).mS σ y w q + (P.topF g.N).WS σ y w q)) := rfl
    have e2 : P.Cst σ 0 g.N = 1 := rfl
    rw [e1, e2, Finset.Ico_self, Finset.sum_empty, sub_zero, one_mul]
    exact ⟨rfl, Real.exp_pos _⟩
  C1 := hC1
  C3 := by
    intro K₁ J w s ι _ pl a r₂ hne ha hr₂ r hr _ _ _ _ _ Y _ i hi hiN
    omega
  C3b := by
    intro K₁ J w s r hr _ _ _ Y _ i hi hiN
    omega

end

end LaP

open LaP in
/-- **L13 (corrected).** The induction statement at the finest height, if the side of the large cubes of the finest height is at most `2 K L`. (`RPar.Good` gives this bound for the heights `1 ≤ i ≤ N` only: for `N = 0` nothing bounds `rh 0` from above.) -/
theorem regTopR [LamR] : RLem fun A K cR => fun {_ _} _ {g} P => (P.rh g.N : ℝ) ≤ 2 * K * P.LL g.N → P.RegInd A K cR g.N := by
  refine TyR.rlem_use (C₀ := fun _ _ _ => fun {_ _} _ {_} _ => True) (GeP.rlem_of _ fun _ _ _ _ _ _ _ _ _ _ => trivial) fun A hA hδ hMc => ?_
  obtain ⟨cD, Cc, Ce, cR₁, η₁, h1, h2, h3, h4, h5, h6, h7⟩ := ctx_ex A hA hδ hMc
  have hCW := hA.CW_le
  refine ⟨max 100 (2 * A.CW), le_trans (by norm_num) (le_max_left _ _), fun K hK => ?_⟩
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hK
  have hK2 : 2 * A.CW ≤ K := (le_max_right _ _).trans hK
  refine ⟨min (1 / lamHi) (cR₁ / K), lt_min (one_div_pos.2 lamHi_pos) (by positivity), fun cR hcR hcR' => ?_⟩
  refine ⟨min (min η₁ (1 / 3)) (min cR (cR / (2 * K ^ 7))), lt_min (lt_min h5 (by norm_num)) (lt_min hcR (by positivity)), fun M κ _ g P hP _ hU => ?_⟩
  set η := min (min η₁ (1 / 3)) (min cR (cR / (2 * K ^ 7))) with hη
  have hη0 : 0 < η := lt_min (lt_min h5 (by norm_num)) (lt_min hcR (by positivity))
  have hη1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη3 : η ≤ 1 / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hηc : η ≤ cR := (min_le_right _ _).trans (min_le_left _ _)
  have hηK : η ≤ cR / (2 * K ^ 7) := (min_le_right _ _).trans (min_le_right _ _)
  have H := h7 K hK100 cR hcR (hcR'.trans (min_le_right _ _)) η hη0 hη1 M κ g P hP
  have hK0 : 0 < K := by linarith
  have hL3 : 3 ≤ P.LL g.N := le_trans (by rw [le_div_iff₀ hη0]; linarith) (hP.L_large g.N le_rfl)
  refine top_all H (top_C1 H hK2 (by have a1 := (le_div_iff₀ lamHi_pos).1 (hcR'.trans (min_le_left _ _)); rwa [mul_comm] at a1) ?_ hL3 ?_)
  · have h8 := hP.x_le
    have h9 : P.p.x₀ ≤ P.p.xh 0 := by
      unfold Par.xh
      exact le_mul_of_one_le_right hP.x_pos.le (one_le_pow₀ (by norm_num))
    linarith
  · have hs := TyR.L_small (hη3.trans (by norm_num)) hη0 hP (i := g.N) le_rfl (m := 10) (by norm_num)
    set L := P.LL g.N with hL
    have he : 0 < P.p.eh g.N := by unfold Par.eh; have := hP.e_pos; positivity
    have hr0 : (0 : ℝ) ≤ P.rh g.N := Nat.cast_nonneg _
    have e1 : P.pk g.N = L ^ 8 := rfl
    unfold RPar.Omg
    rw [e1, hP.c₇_eq]
    rw [le_div_iff₀ (by positivity)] at hηK
    calc (P.rh g.N : ℝ) / 2 * (K ^ 6 * P.rh g.N * P.p.eh g.N * L ^ 8) ≤ (2 * K * L) / 2 * (K ^ 6 * (2 * K * L) * P.p.eh g.N * L ^ 8) := by gcongr
      _ = 2 * K ^ 8 * (L ^ 10 * P.p.eh g.N) := by ring
      _ ≤ 2 * K ^ 8 * η := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = K * (η * (2 * K ^ 7)) := by ring
      _ ≤ K * cR := mul_le_mul_of_nonneg_left hηK hK0.le

/-- **L13 (corrected)**, for at least one step. -/
theorem regTopN [LamR] : RLem fun A K cR => fun {_ _} _ {g} P => 1 ≤ g.N → P.RegInd A K cR g.N := by
  refine TyR.rlem_use regTopR fun A _ _ _ => ⟨1, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun M κ _ g P hP h1 hN => h1 (hP.rh_up g.N hN le_rfl)⟩⟩⟩

end PaperLean

/-!
# Integrals over live and dead labels; the density of a dead site
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

section
variable {L : Type} [Fintype L]

/-- extension by zero. -/
def exT (S : L → Prop) (v : {u // S u} → ℝ) : L → ℝ := fun u => if hu : S u then v ⟨u, hu⟩ else 0
/-- extension by zero from the complement. -/
def exF (S : L → Prop) (v : {u // ¬ S u} → ℝ) : L → ℝ := fun u => if hu : S u then 0 else v ⟨u, hu⟩

/-- a product of a function of the labels in `S` and one of the other labels. -/
theorem int_split (S : L → Prop) (F G : (L → ℝ) → ℝ) (hF : ∀ l l', (∀ u, S u → l u = l' u) → F l = F l') (hG : ∀ l l', (∀ u, ¬ S u → l u = l' u) → G l = G l') :
    ∫ l, F l * G l = (∫ v : {u // S u} → ℝ, F (exT S v)) * ∫ v : {u // ¬ S u} → ℝ, G (exF S v) := by
  have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : L => ℝ) S
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) S with he
  have h1 : ∀ l : L → ℝ, F l * G l = (fun p : ({u // S u} → ℝ) × ({u // ¬ S u} → ℝ) => F (exT S p.1) * G (exF S p.2)) (e l) := fun l => by
    show F l * G l = F (exT S (e l).1) * G (exF S (e l).2)
    rw [hF l (exT S (e l).1) fun u hu => by unfold exT; rw [dif_pos hu]; rfl, hG l (exF S (e l).2) fun u hu => by unfold exF; rw [dif_neg hu]; rfl]
  simp only [h1]
  rw [hp.integral_comp' (g := fun p : ({u // S u} → ℝ) × ({u // ¬ S u} → ℝ) => F (exT S p.1) * G (exF S p.2))]
  exact integral_prod_mul (μ := (volume : Measure ({u // S u} → ℝ))) (ν := (volume : Measure ({u // ¬ S u} → ℝ))) (fun v => F (exT S v)) fun v => G (exF S v)

theorem gauss_half : ∫ z : L → ℝ, Real.exp (-(1 / 2 * ∑ u, z u ^ 2)) = (2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) := by
  rw [← StepP.gauss_total (L := L)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [dotProduct, pow_two]

theorem gauss_int {a : ℝ} (ha : 1 / 4 ≤ a) : Integrable fun z : L → ℝ => Real.exp (-(a * ∑ u, z u ^ 2)) := by
  refine (StepP.gauss_quarter (L := L)).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact (by fun_prop : Continuous fun z : L → ℝ => Real.exp (-(a * ∑ u, z u ^ 2))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have h : z ⬝ᵥ z = ∑ u, z u ^ 2 := by simp only [dotProduct, pow_two]
    rw [h]
    have h2 : 0 ≤ ∑ u, z u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
    nlinarith

end

section mass
variable {I : Type} [Fintype I]

/-- **the density of independent Gaussian labels in a star shaped window**: the mass formula gives the logarithm of the integral. -/
theorem mass_star (B : Set (I → ℝ)) (hB : MeasurableSet B) {r : ℝ} (hr : 0 < r) (hball : ∀ v : I → ℝ, (∀ i, |v i| ≤ r) → v ∈ B) (hstar : ∀ v ∈ B, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c • v ∈ B) :
    0 < ∫ v : I → ℝ, B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2)) ∧
    1 / 2 * ∫ t in Set.Ioi (0 : ℝ), ((Fintype.card I : ℝ) / (1 + t) -
        (∫ v : I → ℝ, (∑ i, v i ^ 2) * (B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2)) * Real.exp (-(t / 2 * ∑ i, v i ^ 2)))) / ∫ v : I → ℝ, B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2)) * Real.exp (-(t / 2 * ∑ i, v i ^ 2))) =
      (Fintype.card I : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log (∫ v : I → ℝ, B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2))) := by
  set q : (I → ℝ) → ℝ := fun v => ∑ i, v i ^ 2 with hq
  set b : (I → ℝ) → ℝ := B.indicator fun _ => (1 : ℝ) with hb
  have hq0 : ∀ v, 0 ≤ q v := fun v => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hqc : Continuous q := by rw [hq]; fun_prop
  have hbm : Measurable b := measurable_const.indicator hB
  have hb0 : ∀ v, 0 ≤ b v := fun v => Set.indicator_nonneg (fun _ _ => zero_le_one) v
  have hb1 : ∀ v, b v ≤ 1 := fun v => Set.indicator_le_self' (fun _ _ => zero_le_one) v
  set Z : ℝ → ℝ := fun t => ∫ v : I → ℝ, b v * Real.exp (-(1 / 2 * q v)) * Real.exp (-(t / 2 * q v)) with hZ
  set N2 : ℝ → ℝ := fun t => ∫ v : I → ℝ, q v * (b v * Real.exp (-(1 / 2 * q v)) * Real.exp (-(t / 2 * q v))) with hN2
  have hZ0 : ∫ v : I → ℝ, b v * Real.exp (-(1 / 2 * q v)) = Z 0 := by
    rw [hZ]; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp
  -- integrability
  have hee : ∀ t v, Real.exp (-(1 / 2 * q v)) * Real.exp (-(t / 2 * q v)) = Real.exp (-((1 + t) / 2 * q v)) := fun t v => by rw [← Real.exp_add]; congr 1; ring
  have hms : ∀ t, AEStronglyMeasurable (fun v : I → ℝ => b v * Real.exp (-(1 / 2 * q v)) * Real.exp (-(t / 2 * q v))) volume := fun t =>
    ((hbm.mul (Real.measurable_exp.comp ((measurable_const.mul hqc.measurable).neg))).mul (Real.measurable_exp.comp ((measurable_const.mul hqc.measurable).neg))).aestronglyMeasurable
  have hZi : ∀ t, -1 / 2 ≤ t → Integrable fun v : I → ℝ => b v * Real.exp (-(1 / 2 * q v)) * Real.exp (-(t / 2 * q v)) := fun t ht => by
    refine (gauss_int (L := I) (a := (1 + t) / 2) (by linarith)).mono' (hms t) (Eventually.of_forall fun v => ?_)
    rw [mul_assoc, hee, Real.norm_of_nonneg (mul_nonneg (hb0 v) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hb1 v)
  -- the derivative
  have hder : ∀ t, 0 ≤ t → HasDerivAt Z (-(1 / 2 * N2 t)) t := fun t ht => by
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (I → ℝ))) (F := fun s v => b v * Real.exp (-(1 / 2 * q v)) * Real.exp (-(s / 2 * q v)))
      (F' := fun s v => b v * Real.exp (-(1 / 2 * q v)) * (-(1 / 2 * q v) * Real.exp (-(s / 2 * q v)))) (bound := fun v => 4 * Real.exp (-(1 / 4 * q v))) (x₀ := t) (s := Metric.ball t (1 / 4)) (Metric.ball_mem_nhds t (by norm_num))
      (Eventually.of_forall hms) (hZi t (by linarith)) ?_ (Eventually.of_forall fun v s hs => ?_) ((gauss_int (L := I) le_rfl).const_mul 4) (Eventually.of_forall fun v s _ => ?_)
    · refine h1.2.congr_deriv ?_
      rw [hN2, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      show b v * Real.exp (-(1 / 2 * q v)) * (-(1 / 2 * q v) * Real.exp (-(t / 2 * q v))) = -(1 / 2 * (q v * (b v * Real.exp (-(1 / 2 * q v)) * Real.exp (-(t / 2 * q v)))))
      ring
    · exact ((hbm.mul (Real.measurable_exp.comp ((measurable_const.mul hqc.measurable).neg))).mul ((measurable_const.mul hqc.measurable).neg.mul (Real.measurable_exp.comp ((measurable_const.mul hqc.measurable).neg)))).aestronglyMeasurable
    · rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs1 := (abs_lt.1 hs).1
      have e1 : b v * Real.exp (-(1 / 2 * q v)) * (-(1 / 2 * q v) * Real.exp (-(s / 2 * q v))) = -(b v * (1 / 2 * q v * Real.exp (-((1 + s) / 2 * q v)))) := by rw [← hee]; ring
      rw [e1, norm_neg, Real.norm_of_nonneg (mul_nonneg (hb0 v) (mul_nonneg (by have := hq0 v; positivity) (Real.exp_pos _).le))]
      have e2 : 1 / 2 * q v ≤ 4 * Real.exp (1 / 8 * q v) := by
        have := Real.add_one_le_exp (1 / 8 * q v)
        nlinarith [hq0 v]
      have e3 : Real.exp (-((1 + s) / 2 * q v)) ≤ Real.exp (-(3 / 8 * q v)) := Real.exp_le_exp.2 (by nlinarith [hq0 v])
      calc _ ≤ 1 * (1 / 2 * q v * Real.exp (-((1 + s) / 2 * q v))) := mul_le_mul_of_nonneg_right (hb1 v) (mul_nonneg (by have := hq0 v; positivity) (Real.exp_pos _).le)
        _ ≤ 4 * Real.exp (1 / 8 * q v) * Real.exp (-(3 / 8 * q v)) := by rw [one_mul]; exact mul_le_mul e2 e3 (Real.exp_pos _).le (by positivity)
        _ = 4 * Real.exp (-(1 / 4 * q v)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · have h2 : HasDerivAt (fun s : ℝ => -(s / 2 * q v)) (-(1 / 2 * q v)) s := ((((hasDerivAt_id s).div_const 2).mul_const (q v)).neg).congr_deriv (by ring)
      exact ((h2.exp).const_mul (b v * Real.exp (-(1 / 2 * q v)))).congr_deriv (by ring)
  -- the scaled integral
  set Ψ : ℝ → ℝ := fun t => ∫ y : I → ℝ, b ((Real.sqrt (1 + t))⁻¹ • y) * Real.exp (-(1 / 2 * q y)) with hΨ
  have hqs : ∀ (c : ℝ) v, q (c • v) = c ^ 2 * q v := fun c v => by
    rw [hq]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have hΨi : ∀ t, Integrable fun y : I → ℝ => b ((Real.sqrt (1 + t))⁻¹ • y) * Real.exp (-(1 / 2 * q y)) := fun t => by
    refine (gauss_int (L := I) (a := 1 / 2) (by norm_num)).mono' ((hbm.comp (measurable_const_smul _)).mul (Real.measurable_exp.comp ((measurable_const.mul hqc.measurable).neg))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hb0 _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hb1 _)
  have hZΨ : ∀ t, 0 ≤ t → Ψ t = Real.sqrt (1 + t) ^ Fintype.card I * Z t := fun t ht => by
    have hR : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
    have h1 := Measure.integral_comp_smul (μ := (volume : Measure (I → ℝ))) (fun y : I → ℝ => b ((Real.sqrt (1 + t))⁻¹ • y) * Real.exp (-(1 / 2 * q y))) (Real.sqrt (1 + t))
    rw [Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity), smul_eq_mul] at h1
    have h2 : ∫ x : I → ℝ, b ((Real.sqrt (1 + t))⁻¹ • (Real.sqrt (1 + t) • x)) * Real.exp (-(1 / 2 * q (Real.sqrt (1 + t) • x))) = Z t := by
      rw [hZ]; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      show b ((Real.sqrt (1 + t))⁻¹ • (Real.sqrt (1 + t) • v)) * Real.exp (-(1 / 2 * q (Real.sqrt (1 + t) • v))) = b v * Real.exp (-(1 / 2 * q v)) * Real.exp (-(t / 2 * q v))
      rw [inv_smul_smul₀ hR.ne', hqs, Real.sq_sqrt (by linarith), mul_assoc, hee]; congr 3; ring
    rw [h2] at h1
    rw [h1]
    show _ = _ * (_ * Ψ t)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hΨmono : ∀ s t, 0 ≤ s → s ≤ t → Ψ s ≤ Ψ t := fun s t hs hst => by
    refine integral_mono (hΨi s) (hΨi t) fun y => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hy : (Real.sqrt (1 + s))⁻¹ • y ∈ B
    · have hR : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.2 (by linarith)
      have hR' : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
      have hle : Real.sqrt (1 + s) ≤ Real.sqrt (1 + t) := Real.sqrt_le_sqrt (by linarith)
      have h1 := hstar _ hy (Real.sqrt (1 + s) / Real.sqrt (1 + t)) (by positivity) (by rw [div_le_one hR']; exact hle)
      rw [smul_smul, show Real.sqrt (1 + s) / Real.sqrt (1 + t) * (Real.sqrt (1 + s))⁻¹ = (Real.sqrt (1 + t))⁻¹ by field_simp] at h1
      show b _ ≤ b _
      rw [hb, Set.indicator_of_mem hy, Set.indicator_of_mem h1]
    · show b _ ≤ b _
      have : b ((Real.sqrt (1 + s))⁻¹ • y) = 0 := by rw [hb, Set.indicator_of_notMem hy]
      rw [this]; exact hb0 _
  have hΨlim : Tendsto Ψ atTop (𝓝 ((2 * Real.pi) ^ ((Fintype.card I : ℝ) / 2))) := by
    rw [← gauss_half (L := I)]
    refine tendsto_integral_filter_of_dominated_convergence (fun y : I → ℝ => Real.exp (-(1 / 2 * q y))) (Eventually.of_forall fun t => (hΨi t).aestronglyMeasurable) (Eventually.of_forall fun t => Eventually.of_forall fun y => ?_) (gauss_int (L := I) (a := 1 / 2) (by norm_num))
      (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hb0 _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hb1 _)
    · have h1 : Tendsto (fun t : ℝ => (Real.sqrt (1 + t))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
      have h2 : ∀ i, Tendsto (fun t : ℝ => (Real.sqrt (1 + t))⁻¹ * y i) atTop (𝓝 0) := fun i => by simpa using h1.mul_const (y i)
      have h3 : ∀ᶠ t in atTop, ∀ i, |(Real.sqrt (1 + t))⁻¹ * y i| ≤ r := by
        rw [eventually_all]
        intro i
        have := ((h2 i).abs).eventually (gt_mem_nhds (by rw [abs_zero]; exact hr))
        exact this.mono fun t ht => le_of_lt ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h3] with t ht
      show Real.exp (-(1 / 2 * q y)) = b _ * _
      rw [hb, Set.indicator_of_mem (hball ((Real.sqrt (1 + t))⁻¹ • y) ht), one_mul]
  -- positivity
  have hZpos : 0 < Z 0 := by
    have h0 := hZi 0 (by norm_num)
    rw [hZ]
    refine (integral_pos_iff_support_of_nonneg (fun v => mul_nonneg (mul_nonneg (hb0 v) (Real.exp_pos _).le) (Real.exp_pos _).le) h0).2 ?_
    have h1 : IsOpen {v : I → ℝ | ∀ i, |v i| < r} := by
      have e : {v : I → ℝ | ∀ i, |v i| < r} = ⋂ i, {v | |v i| < r} := by ext v; simp
      rw [e]; exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
    refine (h1.measure_pos volume ⟨0, fun i => by simpa using hr⟩).trans_le (measure_mono fun v hv => ?_)
    have h2 : b v = 1 := by rw [hb, Set.indicator_of_mem (hball v fun i => (hv i).le)]
    rw [Function.mem_support, h2, one_mul]
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hΨpos : ∀ t, 0 ≤ t → 0 < Ψ t := fun t ht => by
    refine lt_of_lt_of_le ?_ (hΨmono 0 t le_rfl ht)
    rw [hZΨ 0 le_rfl]; simpa using hZpos
  have hZpos' : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => by
    have h1 := hΨpos t ht
    rw [hZΨ t ht] at h1
    exact (mul_pos_iff_of_pos_left (pow_pos (Real.sqrt_pos.2 (by linarith)) _)).1 h1
  -- the logarithm
  set G : ℝ → ℝ := fun t => Real.log (Z t) + (Fintype.card I : ℝ) / 2 * Real.log (1 + t) with hG
  have hGΨ : ∀ t, 0 ≤ t → G t = Real.log (Ψ t) := fun t ht => by
    have hR : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
    rw [hZΨ t ht, Real.log_mul (pow_pos hR _).ne' (hZpos' t ht).ne', Real.log_pow, Real.log_sqrt (by linarith)]
    show Real.log (Z t) + _ = _
    ring
  have hGder : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G (1 / 2 * ((Fintype.card I : ℝ) / (1 + t) - N2 t / Z t)) t := fun t ht => by
    have ht' : (0 : ℝ) ≤ t := ht
    have h1 := (hder t ht').log (hZpos' t ht').ne'
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := ((hasDerivAt_id t).const_add 1).log (by show (1 : ℝ) + t ≠ 0; linarith)
    refine (h1.add (h2.const_mul ((Fintype.card I : ℝ) / 2))).congr_deriv ?_
    ring
  have hGmono : MonotoneOn G (Set.Ici 0) := fun s hs t ht hst => by
    have hs' : (0 : ℝ) ≤ s := hs
    have ht' : (0 : ℝ) ≤ t := ht
    rw [hGΨ s hs', hGΨ t ht']
    exact Real.log_le_log (hΨpos s hs') (hΨmono s t hs' hst)
  have hGpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / 2 * ((Fintype.card I : ℝ) / (1 + t) - N2 t / Z t) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have h1 := hGder t ht'.le
    have hsub : Set.Ioi t ⊆ {t}ᶜ := fun x (hx : t < x) => ne_of_gt hx
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds (f := 𝓝[Set.Ioi t] t)) (h1.tendsto_slope.mono_left (nhdsWithin_mono t hsub)) ?_
    refine eventually_nhdsWithin_of_forall fun x (hx : t < x) => ?_
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hGmono ht'.le (ht'.le.trans hx.le) hx.le)) (by linarith)
  have hGlim : Tendsto G atTop (𝓝 ((Fintype.card I : ℝ) / 2 * Real.log (2 * Real.pi))) := by
    have h1 := hΨlim.log (by positivity)
    rw [Real.log_rpow (by positivity)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hGΨ t ht).symm
  have hfin := integral_Ioi_of_hasDerivAt_of_nonneg' hGder hGpos hGlim
  rw [integral_const_mul] at hfin
  rw [hZ0]
  refine ⟨hZpos, ?_⟩
  show 1 / 2 * ∫ t in Set.Ioi (0 : ℝ), ((Fintype.card I : ℝ) / (1 + t) - N2 t / Z t) = _
  rw [hfin]
  show _ - (Real.log (Z 0) + (Fintype.card I : ℝ) / 2 * Real.log (1 + 0)) = _
  rw [add_zero, Real.log_one, mul_zero, add_zero]

end mass

end

end LaP
end PaperLean

/-!
# The integrand of a step with dead labels: the dead sites split off
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

section
variable {Q L : Type} [Fintype L]

theorem dens_re (cb : L → Q) (r : (L → ℝ) → ℝ) (q : Q) : (densF cb (fun y => ((r y : ℝ) : ℂ)) q).re = 1 / 2 * ∫ t in Set.Ioi (0 : ℝ), (((univ.filter fun u => cb u = q).card : ℝ) / (1 + t) -
      (∫ y : L → ℝ, (∑ u ∈ univ.filter (fun u => cb u = q), y u ^ 2) * (r y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)))) / ∫ y : L → ℝ, r y * Real.exp (-(t / 2 * ∑ u, y u ^ 2))) := by
  have h2 : densF cb (fun y => ((r y : ℝ) : ℂ)) q = ((1 / 2 * ∫ t in Set.Ioi (0 : ℝ), (((univ.filter fun u => cb u = q).card : ℝ) / (1 + t) -
      (∫ y : L → ℝ, (∑ u ∈ univ.filter (fun u => cb u = q), y u ^ 2) * (r y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)))) / ∫ y : L → ℝ, r y * Real.exp (-(t / 2 * ∑ u, y u ^ 2))) : ℝ) : ℂ) := by
    unfold densF
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    simp only [integral_complex_ofReal]
    simp only [← Complex.ofReal_div, ← Complex.ofReal_sub]
    simp only [integral_complex_ofReal]
    push_cast; rfl
  rw [h2, Complex.ofReal_re]

/-- the sum of the squares of the labels at one site. -/
theorem sq_split (S : L → Prop) (l : L → ℝ) : ∑ u, l u ^ 2 = ∑ u ∈ univ.filter S, l u ^ 2 + ∑ u ∈ univ.filter (fun u => ¬ S u), l u ^ 2 := (Finset.sum_filter_add_sum_filter_not univ S fun u => l u ^ 2).symm

theorem sq_exT (S : L → Prop) (v : {u // S u} → ℝ) : ∑ u ∈ univ.filter S, exT S v u ^ 2 = ∑ i, v i ^ 2 := by
  rw [Finset.sum_subtype (univ.filter S) (p := S) (fun x => by simp) fun u => exT S v u ^ 2]
  exact Finset.sum_congr rfl fun i _ => by unfold exT; rw [dif_pos i.2]

/-- **the density at a site whose labels are independent of all others**, Gaussian in a star shaped window. -/
theorem dens_dead (cb : L → Q) (x : Q) (B : Set ({u // cb u = x} → ℝ)) (hB : MeasurableSet B) {r : ℝ} (hr : 0 < r) (hball : ∀ v : {u // cb u = x} → ℝ, (∀ i, |v i| ≤ r) → v ∈ B) (hstar : ∀ v ∈ B, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c • v ∈ B)
    {w R : (L → ℝ) → ℝ} (hR : ∀ l l', (∀ u, ¬ cb u = x → l u = l' u) → R l = R l')
    (hw : ∀ l, w l = B.indicator (fun _ => (1 : ℝ)) (fun i => l i.1) * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2)) * R l)
    (h0 : ∀ t : ℝ, 0 < t → ∫ y : L → ℝ, w y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)) ≠ 0) :
    0 < ∫ v : {u // cb u = x} → ℝ, B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2)) ∧
    Real.exp (-(densF cb (fun y => ((w y : ℝ) : ℂ)) x).re) = (∫ v : {u // cb u = x} → ℝ, B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2))) / (2 * Real.pi) ^ ((Fintype.card {u // cb u = x} : ℝ) / 2) := by
  obtain ⟨h1, h2⟩ := mass_star B hB hr hball hstar
  refine ⟨h1, ?_⟩
  have hcard : ((univ.filter fun u => cb u = x).card : ℝ) = (Fintype.card {u // cb u = x} : ℝ) := by rw [Fintype.card_subtype]
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), ((univ.filter fun u => cb u = x).card : ℝ) / (1 + t) - (∫ y : L → ℝ, (∑ u ∈ univ.filter (fun u => cb u = x), y u ^ 2) * (w y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)))) / ∫ y : L → ℝ, w y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)) =
      (Fintype.card {u // cb u = x} : ℝ) / (1 + t) - (∫ v : {u // cb u = x} → ℝ, (∑ i, v i ^ 2) * (B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2)) * Real.exp (-(t / 2 * ∑ i, v i ^ 2)))) /
        ∫ v : {u // cb u = x} → ℝ, B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2)) * Real.exp (-(t / 2 * ∑ i, v i ^ 2)) := fun t ht => by
    rw [hcard]
    congr 1
    -- the two factors
    set A : (L → ℝ) → ℝ := fun l => B.indicator (fun _ => (1 : ℝ)) (fun i => l i.1) * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2)) * Real.exp (-(t / 2 * ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2)) with hA
    set Rt : (L → ℝ) → ℝ := fun l => R l * Real.exp (-(t / 2 * ∑ u ∈ univ.filter (fun u => ¬ cb u = x), l u ^ 2)) with hRt
    have hwA : ∀ l, w l * Real.exp (-(t / 2 * ∑ u, l u ^ 2)) = A l * Rt l := fun l => by
      rw [hw, sq_split (fun u => cb u = x) l, mul_add, neg_add, Real.exp_add]; simp only [hA, hRt]; ring
    have hAr : ∀ l l' : L → ℝ, (∀ u, cb u = x → l u = l' u) → A l = A l' := fun l l' h => by
      have e1 : (fun i : {u // cb u = x} => l i.1) = fun i => l' i.1 := funext fun i => h _ i.2
      have e2 : ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2 = ∑ u ∈ univ.filter (fun u => cb u = x), l' u ^ 2 := Finset.sum_congr rfl fun u hu => by rw [h u (mem_filter.1 hu).2]
      simp only [hA, e1, e2]
    have hqr : ∀ l l' : L → ℝ, (∀ u, cb u = x → l u = l' u) → ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2 = ∑ u ∈ univ.filter (fun u => cb u = x), l' u ^ 2 := fun l l' h => Finset.sum_congr rfl fun u hu => by rw [h u (mem_filter.1 hu).2]
    have hRr : ∀ l l' : L → ℝ, (∀ u, ¬ cb u = x → l u = l' u) → Rt l = Rt l' := fun l l' h => by
      have e2 : ∑ u ∈ univ.filter (fun u => ¬ cb u = x), l u ^ 2 = ∑ u ∈ univ.filter (fun u => ¬ cb u = x), l' u ^ 2 := Finset.sum_congr rfl fun u hu => by rw [h u (mem_filter.1 hu).2]
      simp only [hRt, hR l l' h, e2]
    have hAe : ∀ v, A (exT (fun u => cb u = x) v) = B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2)) * Real.exp (-(t / 2 * ∑ i, v i ^ 2)) := fun v => by
      have e1 : (fun i : {u // cb u = x} => exT (fun u => cb u = x) v i.1) = v := funext fun i => by unfold exT; rw [dif_pos i.2]
      simp only [hA, e1, sq_exT]
    have d1 : ∫ y : L → ℝ, w y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)) = (∫ v : {u // cb u = x} → ℝ, A (exT (fun u => cb u = x) v)) * ∫ v : {u // ¬ cb u = x} → ℝ, Rt (exF (fun u => cb u = x) v) := by
      simp only [hwA]; exact int_split (fun u => cb u = x) A Rt hAr hRr
    have d2 : ∫ y : L → ℝ, (∑ u ∈ univ.filter (fun u => cb u = x), y u ^ 2) * (w y * Real.exp (-(t / 2 * ∑ u, y u ^ 2))) = (∫ v : {u // cb u = x} → ℝ, (∑ i, v i ^ 2) * A (exT (fun u => cb u = x) v)) * ∫ v : {u // ¬ cb u = x} → ℝ, Rt (exF (fun u => cb u = x) v) := by
      simp only [hwA, ← mul_assoc]
      have := int_split (fun u => cb u = x) (fun l => (∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2) * A l) Rt (fun l l' h => by simp only [hqr l l' h, hAr l l' h]) hRr
      simp only [sq_exT] at this
      exact this
    have h3 := h0 t ht
    rw [d1] at h3
    rw [d1, d2, mul_div_mul_right _ _ (right_ne_zero_of_mul h3)]
    simp only [hAe]
  have hlog : (densF cb (fun y => ((w y : ℝ) : ℂ)) x).re = (Fintype.card {u // cb u = x} : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log (∫ v : {u // cb u = x} → ℝ, B.indicator (fun _ => (1 : ℝ)) v * Real.exp (-(1 / 2 * ∑ i, v i ^ 2))) := by
    rw [dens_re, setIntegral_congr_fun measurableSet_Ioi key]; exact h2
  rw [hlog, neg_sub, Real.exp_sub, Real.exp_log h1, mul_comm ((Fintype.card {u // cb u = x} : ℝ) / 2), Real.rpow_def_of_pos (by positivity)]

/-- **the dead sites are integrated one by one**: `G x` depends on the labels at `x` only. -/
theorem dead_prod (cb : L → Q) (Hs : Finset Q) (F : (L → ℝ) → ℝ) (hF : ∀ l l', (∀ u, cb u ∉ Hs → l u = l' u) → F l = F l') (G : Q → (L → ℝ) → ℝ) (hG : ∀ x l l', (∀ u, cb u = x → l u = l' u) → G x l = G x l') :
    ∫ l, F l * ∏ x ∈ Hs, G x l = (∏ x ∈ Hs, (∫ v : {u // cb u = x} → ℝ, G x (exT (fun u => cb u = x) v)) / (2 * Real.pi) ^ ((Fintype.card {u // cb u = x} : ℝ) / 2)) * ∫ l, F l * ∏ x ∈ Hs, Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2)) := by
  set g : Q → (L → ℝ) → ℝ := fun x l => Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2)) with hg
  have hgr : ∀ x l l', (∀ u, cb u = x → l u = l' u) → g x l = g x l' := fun x l l' h => by
    simp only [hg]; congr 3; exact Finset.sum_congr rfl fun u hu => by rw [h u (mem_filter.1 hu).2]
  have key : ∀ T : Finset Q, T ⊆ Hs → ∫ l, F l * ((∏ x ∈ T, G x l) * ∏ x ∈ Hs \ T, g x l) = (∏ x ∈ T, (∫ v : {u // cb u = x} → ℝ, G x (exT (fun u => cb u = x) v)) / (2 * Real.pi) ^ ((Fintype.card {u // cb u = x} : ℝ) / 2)) * ∫ l, F l * ∏ x ∈ Hs, g x l := fun T => by
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      have haH : a ∈ Hs := hT (mem_insert_self a T)
      have hTH : T ⊆ Hs := (subset_insert a T).trans hT
      have h1 := ih hTH
      have e1 : Hs \ T = insert a (Hs \ insert a T) := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        by_cases hz : z = a
        · subst hz; simp [haH, ha]
        · simp [hz]
      have hn : a ∉ Hs \ insert a T := by simp
      set R : (L → ℝ) → ℝ := fun l => F l * ((∏ x ∈ T, G x l) * ∏ x ∈ Hs \ insert a T, g x l) with hR
      have hRr : ∀ l l' : L → ℝ, (∀ u, ¬ cb u = a → l u = l' u) → R l = R l' := fun l l' h => by
        have b1 : F l = F l' := hF l l' fun u hu => h u fun hc => hu (hc ▸ haH)
        have b2 : ∏ x ∈ T, G x l = ∏ x ∈ T, G x l' := Finset.prod_congr rfl fun x hx => hG x l l' fun u hu => h u fun hc => ha (by rw [← hc, hu]; exact hx)
        have b3 : ∏ x ∈ Hs \ insert a T, g x l = ∏ x ∈ Hs \ insert a T, g x l' := Finset.prod_congr rfl fun x hx => hgr x l l' fun u hu => h u fun hc => hn (by have e : x = a := hu.symm.trans hc; subst e; exact hx)
        simp only [hR, b1, b2, b3]
      have c1 : ∫ l, F l * ((∏ x ∈ insert a T, G x l) * ∏ x ∈ Hs \ insert a T, g x l) = (∫ v : {u // cb u = a} → ℝ, G a (exT (fun u => cb u = a) v)) * ∫ v : {u // ¬ cb u = a} → ℝ, R (exF (fun u => cb u = a) v) := by
        rw [← int_split (fun u => cb u = a) (G a) R (hG a) hRr]
        refine integral_congr_ae (Eventually.of_forall fun l => ?_)
        simp only [hR, Finset.prod_insert ha]; ring
      have c2 : ∫ l, F l * ((∏ x ∈ T, G x l) * ∏ x ∈ Hs \ T, g x l) = (2 * Real.pi) ^ ((Fintype.card {u // cb u = a} : ℝ) / 2) * ∫ v : {u // ¬ cb u = a} → ℝ, R (exF (fun u => cb u = a) v) := by
        rw [← gauss_half (L := {u // cb u = a})]
        have e2 : ∀ v : {u // cb u = a} → ℝ, Real.exp (-(1 / 2 * ∑ i, v i ^ 2)) = g a (exT (fun u => cb u = a) v) := fun v => by simp only [hg, sq_exT]
        simp only [e2]
        rw [← int_split (fun u => cb u = a) (g a) R (hgr a) hRr]
        refine integral_congr_ae (Eventually.of_forall fun l => ?_)
        simp only [hR]
        rw [e1, Finset.prod_insert hn]; ring
      rw [c2] at h1
      rw [c1, Finset.prod_insert ha, mul_assoc, ← h1]
      have hp : (2 * Real.pi) ^ ((Fintype.card {u // cb u = a} : ℝ) / 2) ≠ 0 := by positivity
      field_simp
  have h := key Hs (Finset.Subset.refl _)
  rw [sdiff_self] at h
  simpa [hg] using h

end

end

end LaP
end PaperLean

/-!
# The same with one name for the integral of a dead site
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

section
variable {Q L : Type} [Fintype L]

/-- the normalised integral of a function of the labels of one site. -/
def Zr (cb : L → Q) (x : Q) (G : (L → ℝ) → ℝ) : ℝ := (∫ v : {u // cb u = x} → ℝ, G (exT (fun u => cb u = x) v)) / (2 * Real.pi) ^ ((Fintype.card {u // cb u = x} : ℝ) / 2)

theorem dens_deadZ (cb : L → Q) (x : Q) (B : Set ({u // cb u = x} → ℝ)) (hB : MeasurableSet B) {r : ℝ} (hr : 0 < r) (hball : ∀ v : {u // cb u = x} → ℝ, (∀ i, |v i| ≤ r) → v ∈ B) (hstar : ∀ v ∈ B, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c • v ∈ B)
    {w R G : (L → ℝ) → ℝ} (hR : ∀ l l', (∀ u, ¬ cb u = x → l u = l' u) → R l = R l')
    (hG : ∀ l, G l = B.indicator (fun _ => (1 : ℝ)) (fun i => l i.1) * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2))) (hw : ∀ l, w l = G l * R l)
    (h0 : ∀ t : ℝ, 0 < t → ∫ y : L → ℝ, w y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)) ≠ 0) :
    Real.exp (-(densF cb (fun y => ((w y : ℝ) : ℂ)) x).re) = Zr cb x G := by
  rw [(dens_dead cb x B hB hr hball hstar hR (fun l => by rw [hw, hG]) h0).2]
  unfold Zr
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have e1 : (fun i : {u // cb u = x} => exT (fun u => cb u = x) v i.1) = v := funext fun i => by unfold exT; rw [dif_pos i.2]
  simp only
  rw [hG, e1, sq_exT (fun u => cb u = x) v]

/-- the Gaussian weight of the labels of one site. -/
def gZ (cb : L → Q) (x : Q) (l : L → ℝ) : ℝ := Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => cb u = x), l u ^ 2))

theorem dead_prodZ (cb : L → Q) (Hs : Finset Q) (F : (L → ℝ) → ℝ) (hF : ∀ l l', (∀ u, cb u ∉ Hs → l u = l' u) → F l = F l') (G : Q → (L → ℝ) → ℝ) (hG : ∀ x l l', (∀ u, cb u = x → l u = l' u) → G x l = G x l') :
    ∫ l, F l * ∏ x ∈ Hs, G x l = (∏ x ∈ Hs, Zr cb x (G x)) * ∫ l, F l * ∏ x ∈ Hs, gZ cb x l :=
  dead_prod cb Hs F hF G hG

end

end

end LaP
end PaperLean

/-!
# The integral over the live labels: covariance, reads, counting of the labels, windows
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open TyR (raw cn_snd cn_fst)

/-! ## counting -/

section count
variable {n : ℕ} [NeZero n]

theorem cnt_free : ∑ t : Offs, ∑ μ : Fin 3, (if ¬ ((t μ : ℕ) ≤ 3 ∧ ∀ i, i < μ → (t i : ℕ) = 0) ∧ ¬ ((t μ : ℕ) = 4 ∧ ∀ i, i ≠ μ → (t i : ℕ) = 0) then 1 else 0) = 248 := by
  have h : (@Finset.sum Offs ℕ _ Finset.univ fun t => @Finset.sum (Fin 3) ℕ _ Finset.univ fun μ => @ite ℕ (¬ ((t μ : ℕ) ≤ 3 ∧ ∀ i, i < μ → (t i : ℕ) = 0) ∧ ¬ ((t μ : ℕ) = 4 ∧ ∀ i, i ≠ μ → (t i : ℕ) = 0)) (by infer_instance) 1 0) = 248 := by decide +kernel
  convert h

/-- a block has 498 labels: 125 complex numbers and 248 angles. -/
theorem cnt_block (y : Si n) : ∑ u : Lb n, (if bl (cbL u) = y then 1 else 0) = 498 := by
  have hs : ∀ f : Si (5 * n) → ℕ, ∑ x, (if bl x = y then f x else 0) = ∑ t : Offs, f (pt y t) := fun f => by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun x => off x) (fun t => pt y t) (fun _ _ => mem_univ _) (fun t _ => ?_) (fun x hx => ?_) (fun t _ => AvP.off_pt y t) (fun x hx => ?_)
    · simp [AvP.bl_pt]
    · rw [← (mem_filter.1 hx).2]; exact AvP.pt_bl_off x
    · show f x = f (pt y (off x)); rw [← (mem_filter.1 hx).2, AvP.pt_bl_off]
  rw [Fintype.sum_sum_type]
  have h1 : ∑ p : Si (5 * n) × Fin 2, (if bl (cbL (Sum.inl p : Lb n)) = y then 1 else 0) = 250 := by
    rw [Fintype.sum_prod_type]
    show ∑ x : Si (5 * n), ∑ i : Fin 2, (if bl x = y then 1 else 0) = 250
    have e : ∀ x : Si (5 * n), ∑ i : Fin 2, (if bl x = y then 1 else 0) = if bl x = y then 2 else 0 := fun x => by split_ifs <;> simp
    simp only [e]
    rw [hs fun _ => 2]; simp
  have h2 : ∑ b : frB n, (if bl (cbL (Sum.inr b : Lb n)) = y then 1 else 0) = 248 := by
    show ∑ b : frB n, (if bl b.1.1 = y then 1 else 0) = 248
    have e1 : ∑ b : frB n, (if bl b.1.1 = y then 1 else 0) = ∑ b : Bo (5 * n), (if b ∉ treeB n ∧ b ∉ fcB n then (if bl b.1 = y then 1 else 0) else 0) := by
      refine Eq.trans ?_ (Finset.sum_filter _ _)
      exact (Finset.sum_subtype (univ.filter fun b : Bo (5 * n) => b ∉ treeB n ∧ b ∉ fcB n) (p := fun b => b ∉ treeB n ∧ b ∉ fcB n) (fun x => by simp) fun b => if bl b.1 = y then 1 else 0).symm
    rw [e1, Fintype.sum_prod_type]
    have e2 : ∀ x : Si (5 * n), ∑ μ : Fin 3, (if (x, μ) ∉ treeB n ∧ (x, μ) ∉ fcB n then (if bl x = y then 1 else 0) else 0) = if bl x = y then ∑ μ : Fin 3, (if (x, μ) ∉ treeB n ∧ (x, μ) ∉ fcB n then 1 else 0) else 0 := fun x => by
      split_ifs <;> simp
    refine (Finset.sum_congr rfl fun x _ => e2 x).trans ?_
    rw [hs fun x => ∑ μ : Fin 3, (if (x, μ) ∉ treeB n ∧ (x, μ) ∉ fcB n then 1 else 0), ← cnt_free]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ => if_congr ?_ rfl rfl
    unfold treeB fcB
    simp only [Set.mem_setOf_eq, AvP.off_pt]
  rw [h1, h2]

/-- the number of the labels over a set of blocks. -/
theorem cnt_live (R : Finset (Si n)) (S : Lb n → Prop) (hS : ∀ u, S u ↔ bl (cbL u) ∉ R) : Fintype.card {u : Lb n // S u} = 498 * (univ \ R).card := by
  rw [Fintype.card_subtype, Finset.card_filter]
  have e : ∀ u : Lb n, (if S u then 1 else 0) = ∑ y ∈ univ \ R, (if bl (cbL u) = y then 1 else 0) := fun u => by
    rw [Finset.sum_ite_eq]
    refine if_congr ?_ rfl rfl
    rw [hS]; simp
  simp only [e]
  rw [Finset.sum_comm]
  simp only [cnt_block]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

end count

/-- an integral over the labels in `S` as an integral over all labels, with a Gaussian weight for the others. -/
theorem int_live {L : Type} [Fintype L] (S : L → Prop) (T : (L → ℝ) → ℝ) (hT : ∀ l l', (∀ u, S u → l u = l' u) → T l = T l') :
    ∫ l, T l * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => ¬ S u), l u ^ 2)) = (∫ v : {u // S u} → ℝ, T (exT S v)) * (2 * Real.pi) ^ ((Fintype.card {u // ¬ S u} : ℝ) / 2) := by
  rw [int_split S T (fun l => Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => ¬ S u), l u ^ 2))) hT (fun l l' h => by
    have e2 : ∑ u ∈ univ.filter (fun u => ¬ S u), l u ^ 2 = ∑ u ∈ univ.filter (fun u => ¬ S u), l' u ^ 2 := Finset.sum_congr rfl fun u hu => by rw [h u (mem_filter.1 hu).2]
    show Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => ¬ S u), l u ^ 2)) = Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => ¬ S u), l' u ^ 2))
    rw [e2]), ← gauss_half (L := {u // ¬ S u})]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  show Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u => ¬ S u), exF S v u ^ 2)) = Real.exp (-(1 / 2 * ∑ i, v i ^ 2))
  congr 3
  rw [Finset.sum_subtype (univ.filter fun u => ¬ S u) (p := fun u => ¬ S u) (fun x => by simp) fun u => exF S v u ^ 2]
  exact Finset.sum_congr rfl fun i _ => by unfold exF; rw [dif_neg i.2]

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-! ## the integrand of `GG` -/

/-- the integrand of one step as a function of all labels. -/
def TT [LamR] (σ : Fam g) (w : Wd M) (n h : ℕ) (y : Yy (side M h)) (l : Lb (side M h) → ℝ) : ℝ :=
  (∏ x ∈ univ \ HO σ h, if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x l else 0) * (∏ y₁ ∈ univ \ RR σ h, (Real.pi⁻¹ * Real.exp (-kerX y (P.cn h σ y w l) y₁))) * P.GG σ w n (h + 1) (P.cn h σ y w l)

theorem GG_succ [LamR] (σ : Fam g) (w : Wd M) (n h : ℕ) (y : Yy (side M h)) : P.GG σ w (n + 1) h y = ∫ v : ({u : Lb (side M h) // cbL u ∉ HO σ h} → ℝ), TT P σ w n h y (exT (fun u => cbL u ∉ HO σ h) v) := by
  rw [RPar.GG]
  congr 1
  · congr!
  · funext v
    have e : (fun u : Lb (side M h) => if hu : cbL u ∉ HO σ h then v ⟨u, hu⟩ else 0) = exT (fun u => cbL u ∉ HO σ h) v := funext fun u => by
      unfold exT
      by_cases hu : cbL u ∉ HO σ h
      · rw [dif_pos hu, dif_pos hu]
      · rw [dif_neg hu, dif_neg hu]
    rw [← e]
    unfold TT
    congr!

theorem cn_live [LamR] (σ : Fam g) (w : Wd M) {h : ℕ} (y : Yy (side M h)) {l l' : Lb (side M h) → ℝ} (hl : ∀ u, cbL u ∉ HO σ h → l u = l' u) : P.cn h σ y w l = P.cn h σ y w l' := by
  refine Prod.ext (funext fun x => ?_) ?_
  · rw [cn_fst, cn_fst]
    split_ifs with hx
    · rfl
    · rw [hl (Sum.inl (x, 0)) hx, hl (Sum.inl (x, 1)) hx]
  · rw [cn_snd, cn_snd]
    have : raw P h σ y w l = raw P h σ y w l' := funext fun b => by
      unfold TyR.raw
      split_ifs with hb
      · rfl
      · rw [hl (Sum.inr b) hb]
    rw [this]

theorem wn_rd {h : ℕ} (x : Si (side M (h + 1))) {l l' : Lb (side M h) → ℝ} (hl : ∀ u, cbL u = x → l u = l' u) : P.wn h x l = P.wn h x l' := by
  have e1 : l (Sum.inl (x, 0)) = l' (Sum.inl (x, 0)) := hl _ rfl
  have e2 : l (Sum.inl (x, 1)) = l' (Sum.inl (x, 1)) := hl _ rfl
  have e : (Real.sqrt (l (Sum.inl (x, 0)) ^ 2 + l (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h ∧ ∀ b : frB (side M h), b.1.1 = x → |l (Sum.inr b)| ≤ P.P1 h) ↔
      (Real.sqrt (l' (Sum.inl (x, 0)) ^ 2 + l' (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h ∧ ∀ b : frB (side M h), b.1.1 = x → |l' (Sum.inr b)| ≤ P.P1 h) := by
    rw [e1, e2]
    refine and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun hb => ?_
    rw [hl (Sum.inr b) hb]
  unfold RPar.wn
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl

theorem TT_live [LamR] (σ : Fam g) (w : Wd M) (n h : ℕ) (y : Yy (side M h)) {l l' : Lb (side M h) → ℝ} (hl : ∀ u, cbL u ∉ HO σ h → l u = l' u) : TT P σ w n h y l = TT P σ w n h y l' := by
  unfold TT
  rw [cn_live P σ w y hl]
  congr 2
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [wn_rd P x fun u hu => hl u (by rw [hu]; exact (mem_sdiff.1 hx).2)]

variable {P}

theorem GG_rd [LamR] {σ : Fam g} {w w' : Wd M} : ∀ n h, h + n = g.N → HeldEq h σ w w' → ∀ y, P.GG σ w n h y = P.GG σ w' n h y := fun n => by
  induction n with
  | zero => intro h _ _ y; rfl
  | succ n ih =>
    intro h hn hw y
    have e : TT P σ w n h y = TT P σ w' n h y := funext fun l => by
      unfold TT
      rw [cn_rd (by omega) (hw h le_rfl (by omega)) y l, ih (h + 1) (by omega) fun i hi => hw i (by omega)]
    rw [GG_succ, GG_succ, e]

variable [LamR]
variable {A : RBase} {K cR cD Cc Ce : ℝ} (H : Ctx P A K cR cD Cc Ce)

include H in
theorem GG_cov (σ : Fam g) : ∀ n h, h + n = g.N → ∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M), P.GG σ (lamW h lam w) n h (gY lam y) = P.GG σ w n h y := fun n => by
  induction n with
  | zero =>
    intro h _ lam y w
    have h1 := ((top_cov P h).c σ lam y w).1
    show Real.exp (-∑ q ∈ univ \ RR σ h, ((P.topF h).mS σ (gY lam y) (lamW h lam w) q + (P.topF h).WS σ (gY lam y) (lamW h lam w) q)) = Real.exp (-∑ q ∈ univ \ RR σ h, ((P.topF h).mS σ y w q + (P.topF h).WS σ y w q))
    simp only [h1]
  | succ n ih =>
    intro h hn lam y w
    have hh : h < g.N := by omega
    have e : ∀ l, TT P σ (lamW h lam w) n h (gY lam y) (Ro (n := side M h) (Tb lam) l) = TT P σ w n h y l := fun l => by
      unfold TT
      have h2 : P.GG σ (lamW h lam w) n (h + 1) (gY (Tb lam) (P.cn h σ y w l)) = P.GG σ w n (h + 1) (P.cn h σ y w l) := by
        rw [← ih (h + 1) (by omega) (Tb lam) (P.cn h σ y w l) w]
        refine GG_rd n (h + 1) (by omega) (fun i hi _ x _ => ?_) _
        have h3 : lamW h lam w i = lamW (h + 1) (Tb lam) w i := lamW_low H hh (Fh_cov H (h := h + 1) hh) lam w i hi
        rw [h3]; exact ⟨rfl, fun _ _ => rfl⟩
      rw [cn_cov H hh, h2]
      simp only [wn_cov, (H.lawG hh lam y).1, kerX_cov H hh]
    rw [GG_succ, GG_succ]
    have h1 := int_live (fun u : Lb (side M h) => cbL u ∉ HO σ h) (TT P σ (lamW h lam w) n h (gY lam y)) fun l l' hl => TT_live P σ _ n h _ hl
    have h2 := int_live (fun u : Lb (side M h) => cbL u ∉ HO σ h) (TT P σ w n h y) fun l l' hl => TT_live P σ _ n h _ hl
    have h3 : ∫ l, TT P σ (lamW h lam w) n h (gY lam y) l * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u : Lb (side M h) => ¬ cbL u ∉ HO σ h), l u ^ 2)) = ∫ l, TT P σ w n h y l * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u : Lb (side M h) => ¬ cbL u ∉ HO σ h), l u ^ 2)) := by
      have hc : ∀ f : (Lb (side M h) → ℝ) → ℝ, ∫ l, f l = ∫ l, f (Ro (n := side M h) (Tb lam) l) := fun f => by
        have h4 := StepP.iso_int (Ro (n := side M h) (Tb lam)) (fun y => by
          have := ro_sq (n := side M h) (Tb lam) y
          simp only [dotProduct, ← pow_two]; exact this) fun l => ((f l : ℝ) : ℂ)
        rw [integral_complex_ofReal, integral_complex_ofReal] at h4
        exact_mod_cast h4
      rw [hc]
      refine integral_congr_ae (Eventually.of_forall fun l => ?_)
      have h5 := ro_filt (n := side M h) (Tb lam) (fun x => ¬ x ∉ HO σ h) l
      simp only
      rw [e l]
      congr 3
      convert congrArg (fun r => 1 / 2 * r) h5
    refine mul_right_cancel₀ (b := (2 * Real.pi) ^ ((Fintype.card {u : Lb (side M h) // ¬ cbL u ∉ HO σ h} : ℝ) / 2)) (by positivity) ?_
    refine Eq.trans ?_ (h1.symm.trans (Eq.trans ?_ (h2.trans ?_)))
    · congr!
    · convert h3
    · congr!

theorem dnTo_RR (σ : Fam g) {h : ℕ} : ∀ j, h ≤ j → j ≤ g.N → ∀ x ∈ RR σ j, dnTo h j x ∈ RR σ h := fun j => by
  induction j with
  | zero => intro hj _ x hx; obtain rfl : h = 0 := by omega
            rw [dnTo_self]; exact hx
  | succ j ih =>
    intro hj hjN x hx
    rcases Nat.eq_or_lt_of_le hj with he | hlt
    · subst he; rw [dnTo_self]; exact hx
    · rw [dnTo_succ (by omega)]
      refine ih (by omega) (by omega) _ ?_
      exact (UnR.mem_HO_iff σ (by omega : j < g.N) x).1 (UnR.RR_sub_HO σ j hx)

include H in
/-- the identity does not change under gauge functions that are 1 at the removed sites. -/
theorem IdC_gauge {h : ℕ} (hh : h ≤ g.N) {σ : Fam g} (hσ : IsFam g σ) (w : Wd M) (y : Yy (side M h)) (gam : Si (side M h) → Circle) (hg : ∀ x ∈ RR σ h, gam x = 1) (hI : P.IdC h σ w (gY gam y)) : P.IdC h σ w y := by
  have hw : HeldEq h σ (lamW h gam w) w := fun i hi hiN x hx => by
    unfold lamW
    rw [if_pos hi]
    refine ⟨?_, fun _ _ => rfl⟩
    show (gam (dnTo h (i + 1) x) : ℂ) * (w i).1 x = _
    rw [dnTo_succ (by omega), hg _ (dnTo_RR σ i hi hiN.le _ ((UnR.mem_HO_iff σ hiN x).1 hx)), Circle.coe_one, one_mul]
  have h1 := (Fh_cov H hh).c σ gam y w
  obtain ⟨a1, a2, a3⟩ := Fh_rd P hh σ hσ (gY gam y) _ _ hw
  have h2 := GG_cov H σ (g.N - h) h (by omega) gam y w
  rw [GG_rd (g.N - h) h (by omega) hw] at h2
  unfold RPar.IdC at hI ⊢
  rw [h2] at hI
  have b1 : ∀ q, (P.Fh h).mS σ (gY gam y) w q = (P.Fh h).mS σ y w q := fun q => by rw [← (h1.1 q).1, a1]
  have b2 : ∀ q, (P.Fh h).WS σ (gY gam y) w q = (P.Fh h).WS σ y w q := fun q => by rw [← (h1.1 q).2, a2]
  have b3 : ∀ i q, (P.Fh h).tS σ (gY gam y) w i q = (P.Fh h).tS σ y w i q := fun i q => by rw [← h1.2 i q, a3]
  simpa only [b1, b2, b3] using hI

end

end LaP
end PaperLean

/-!
# The exact identity: one step
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open TyR (raw cn_snd cn_fst)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-! ## the window of a dead site -/

theorem wn_iff {h : ℕ} (x : Si (side M (h + 1))) (l : Lb (side M h) → ℝ) : (P.wn h x l = 1 ↔ (Real.sqrt (l (Sum.inl (x, 0)) ^ 2 + l (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h ∧ ∀ b : frB (side M h), b.1.1 = x → |l (Sum.inr b)| ≤ P.P1 h)) ∧ (P.wn h x l = 0 ∨ P.wn h x l = 1) := by
  unfold RPar.wn
  split_ifs with h1
  · exact ⟨⟨fun _ => h1, fun _ => rfl⟩, Or.inr rfl⟩
  · exact ⟨⟨fun h => absurd h (by norm_num), fun h => absurd h h1⟩, Or.inl rfl⟩

/-- in the window all labels of the site are at most the threshold. -/
theorem wn_le {h : ℕ} {x : Si (side M (h + 1))} {l : Lb (side M h) → ℝ} (hw : P.wn h x l ≠ 0) (u : Lb (side M h)) (hu : cbL u = x) : |l u| ≤ P.P1 h := by
  have h1 := (wn_iff P x l).1.1 ((wn_iff P x l).2.resolve_left hw)
  rcases u with ⟨z, i⟩ | b
  · obtain rfl : z = x := hu
    refine le_trans ?_ h1.1
    refine Real.abs_le_sqrt ?_
    fin_cases i
    · show l (Sum.inl (z, 0)) ^ 2 ≤ _; nlinarith [sq_nonneg (l (Sum.inl (z, 1)))]
    · show l (Sum.inl (z, 1)) ^ 2 ≤ _; nlinarith [sq_nonneg (l (Sum.inl (z, 0)))]
  · exact h1.2 b hu

def Bx (h : ℕ) (x : Si (side M (h + 1))) : Set ({u : Lb (side M h) // cbL u = x} → ℝ) := {v | P.wn h x (exT (fun u => cbL u = x) v) = 1}

theorem wn_ind {h : ℕ} (x : Si (side M (h + 1))) (l : Lb (side M h) → ℝ) : P.wn h x l = (Bx P h x).indicator (fun _ => (1 : ℝ)) fun i => l i.1 := by
  have e : P.wn h x l = P.wn h x (exT (fun u => cbL u = x) fun i => l i.1) := wn_rd P x fun u hu => by unfold exT; rw [dif_pos hu]
  by_cases h1 : (fun i : {u : Lb (side M h) // cbL u = x} => l i.1) ∈ Bx P h x
  · rw [Set.indicator_of_mem h1, e]; exact h1
  · rw [Set.indicator_of_notMem h1, e]; exact (wn_iff P x _).2.resolve_right h1

theorem Bx_meas [LamR] (h : ℕ) (x : Si (side M (h + 1))) : MeasurableSet (Bx P h x) := by
  have h1 : Measurable fun v : {u : Lb (side M h) // cbL u = x} → ℝ => exT (fun u => cbL u = x) v := measurable_pi_iff.2 fun u => by
    unfold exT
    by_cases hu : cbL u = x
    · simp only [dif_pos hu]; exact measurable_pi_apply _
    · simp only [dif_neg hu]; exact measurable_const
  exact ((ms_wn x).comp h1) (measurableSet_singleton 1)

theorem Bx_ball {h : ℕ} (hP : 0 < P.P1 h) (x : Si (side M (h + 1))) (v : {u : Lb (side M h) // cbL u = x} → ℝ) (hv : ∀ i, |v i| ≤ P.P1 h / 2) : v ∈ Bx P h x := by
  have hb : ∀ u : Lb (side M h), |exT (fun u => cbL u = x) v u| ≤ P.P1 h / 2 := fun u => by
    unfold exT
    split_ifs with hu
    · exact hv _
    · rw [abs_zero]; linarith
  refine (wn_iff P x _).1.2 ⟨?_, fun b _ => (hb _).trans (by linarith)⟩
  rw [Real.sqrt_le_iff]
  refine ⟨hP.le, ?_⟩
  have a1 := sq_le_sq' (abs_le.1 (hb (Sum.inl (x, 0)))).1 (abs_le.1 (hb (Sum.inl (x, 0)))).2
  have a2 := sq_le_sq' (abs_le.1 (hb (Sum.inl (x, 1)))).1 (abs_le.1 (hb (Sum.inl (x, 1)))).2
  nlinarith

theorem Bx_star {h : ℕ} (x : Si (side M (h + 1))) (v : {u : Lb (side M h) // cbL u = x} → ℝ) (hv : v ∈ Bx P h x) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : c • v ∈ Bx P h x := by
  have hb : ∀ u : Lb (side M h), exT (fun u => cbL u = x) (c • v) u = c * exT (fun u => cbL u = x) v u := fun u => by
    unfold exT
    split_ifs with hu
    · rfl
    · rw [mul_zero]
  obtain ⟨a1, a2⟩ := (wn_iff P x _).1.1 hv
  refine (wn_iff P x _).1.2 ⟨?_, fun b hbx => ?_⟩
  · rw [Real.sqrt_le_iff] at a1 ⊢
    refine ⟨a1.1, ?_⟩
    rw [hb, hb]
    have : c ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (exT (fun u => cbL u = x) v (Sum.inl (x, 0))), sq_nonneg (exT (fun u => cbL u = x) v (Sum.inl (x, 1))), a1.2]
  · rw [hb, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (a2 b hbx)

variable {P}

/-- **one step of the exact identity.** -/
theorem idc_step [LamR] {h : ℕ} (hh : h < g.N) {σ : Fam g} (w : Wd M) (y : Yy (side M h)) (hP1 : 0 < P.P1 h) (hI : Integrable (P.wgS h (P.Fh (h + 1)) σ y w))
    (hInt : ∫ η, P.wgS h (P.Fh (h + 1)) σ y w η = (2 * Real.pi) ^ ((Fintype.card (Lb (side M h)) : ℝ) / 2) * Real.exp (-∑ x, P.dnS h (P.Fh (h + 1)) σ y w x))
    (hId : ∀ l : Lb (side M h) → ℝ, (∀ u, cbL u ∉ HO σ h → |l u| ≤ P.P1 h) → P.IdC (h + 1) σ w (P.cn h σ y w l)) (hKr : ∀ x, ∑ q, P.kR h q x = P.mR h) : P.IdC h σ w y := by
  set E := P.Fh (h + 1) with hE
  set S0 := P.shf h σ y w with hS0
  set n := g.N - (h + 1) with hn
  have hNh : g.N - h = n + 1 := by omega
  set hm := (univ \ RR σ h).card with hhm
  -- the live factor
  set Fl : (Lb (side M h) → ℝ) → ℝ := fun η => (∏ x ∈ univ \ HO σ h, if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => S0 u + η u else 0) * Real.exp (-(P.EK h E σ y w η - P.EK h E σ y w 0)) with hFl
  set gx : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → ℝ := gZ (cbL (n := side M h)) with hgxd
  have hgx : ∀ x l, gx x l = Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u : Lb (side M h) => cbL u = x), l u ^ 2)) := fun x l => by
    show gZ (cbL (n := side M h)) x l = _
    unfold gZ; congr!
  set Gx : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → ℝ := fun x l => P.wn h x l * gx x l with hGx
  have hcS : ∀ η η' : Lb (side M h) → ℝ, (∀ u, cbL u ∉ HO σ h → η u = η' u) → P.cS h σ y w η = P.cS h σ y w η' := fun η η' he => by
    unfold RPar.cS; exact cn_live P σ w y fun u hu => by rw [he u hu]
  have hFlr : ∀ η η' : Lb (side M h) → ℝ, (∀ u, cbL u ∉ HO σ h → η u = η' u) → Fl η = Fl η' := fun η η' he => by
    have e1 : P.EK h E σ y w η = P.EK h E σ y w η' := by unfold RPar.EK; rw [hcS η η' he]
    have e2 : ∀ x ∈ univ \ HO σ h, (if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => S0 u + η u else 0) = if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => S0 u + η' u else 0 := fun x hx => by
      rw [wn_rd P x (l := fun u => S0 u + η u) (l' := fun u => S0 u + η' u) fun u hu => by rw [he u (by rw [hu]; exact (mem_sdiff.1 hx).2)]]
    simp only [hFl]
    rw [e1, Finset.prod_congr rfl e2]
  have hgr : ∀ x (l l' : Lb (side M h) → ℝ), (∀ u, cbL u = x → l u = l' u) → gx x l = gx x l' := fun x l l' he => by
    have e2 : ∑ u ∈ univ.filter (fun u => cbL u = x), l u ^ 2 = ∑ u ∈ univ.filter (fun u => cbL u = x), l' u ^ 2 := Finset.sum_congr rfl fun u hu => by rw [he u (mem_filter.1 hu).2]
    simp only [hgx, e2]
  have hGr : ∀ x (l l' : Lb (side M h) → ℝ), (∀ u, cbL u = x → l u = l' u) → Gx x l = Gx x l' := fun x l l' he => by
    simp only [hGx]; rw [wn_rd P x he, hgr x l l' he]
  have hdead : ∀ η : Lb (side M h) → ℝ, ∑ u ∈ univ.filter (fun u : Lb (side M h) => cbL u ∈ HO σ h), η u ^ 2 = ∑ x ∈ HO σ h, ∑ u ∈ univ.filter (fun u => cbL u = x), η u ^ 2 := fun η => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun u : Lb (side M h) => cbL u ∈ HO σ h) (t := HO σ h) (g := cbL) fun u hu => (mem_filter.1 hu).2]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hx, h⟩⟩
  -- the integrand is the live factor times the dead factors
  have hw : ∀ η, P.wgS h E σ y w η = Fl η * ∏ x ∈ HO σ h, Gx x η := fun η => by
    have e1 : ∏ x : Si (side M (h + 1)), (if x ∈ HO σ h then P.wn h x η else if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => P.shf h σ y w u + η u else 0) =
        (∏ x ∈ univ \ HO σ h, if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => S0 u + η u else 0) * ∏ x ∈ HO σ h, P.wn h x η := by
      rw [← Finset.prod_sdiff (Finset.subset_univ (HO σ h))]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x hx => ?_) (Finset.prod_congr rfl fun x hx => ?_)
      · rw [if_neg (mem_sdiff.1 hx).2]
      · rw [if_pos hx]
    have e2 : ∏ x ∈ HO σ h, Gx x η = (∏ x ∈ HO σ h, P.wn h x η) * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u : Lb (side M h) => cbL u ∈ HO σ h), η u ^ 2)) := by
      simp only [hGx, hgx]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, hdead, Finset.mul_sum, Finset.sum_neg_distrib]
    unfold RPar.wgS
    rw [e1, e2, sub_eq_add_neg (-(P.EK h E σ y w η - P.EK h E σ y w 0)), Real.exp_add]
    simp only [hFl]
    calc _ = ((∏ x ∈ univ \ HO σ h, if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => S0 u + η u else 0) * ∏ x ∈ HO σ h, P.wn h x η) * (Real.exp (-(P.EK h E σ y w η - P.EK h E σ y w 0)) * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u : Lb (side M h) => cbL u ∈ HO σ h), η u ^ 2))) := by congr!
      _ = _ := by ring
  -- positivity of the integrals with an additional mass
  have hFl0 : ∀ η, 0 ≤ Fl η := fun η => by
    refine mul_nonneg (Finset.prod_nonneg fun x _ => ?_) (Real.exp_pos _).le
    split_ifs
    · rcases (wn_iff P x fun u => S0 u + η u).2 with h1 | h1 <;> rw [h1] <;> norm_num
    · exact le_rfl
  have hG0 : ∀ x η, 0 ≤ Gx x η := fun x η => by
    refine mul_nonneg ?_ (Real.exp_pos _).le
    rcases (wn_iff P x η).2 with h1 | h1 <;> rw [h1] <;> norm_num
  have hw0 : ∀ η, 0 ≤ P.wgS h E σ y w η := fun η => by rw [hw]; exact mul_nonneg (hFl0 η) (Finset.prod_nonneg fun x _ => hG0 x η)
  have hIpos : 0 < ∫ η, P.wgS h E σ y w η := by rw [hInt]; positivity
  have hmass : ∀ t : ℝ, 0 < t → ∫ η, P.wgS h E σ y w η * Real.exp (-(t / 2 * ∑ u, η u ^ 2)) ≠ 0 := fun t ht hz => by
    have hq : ∀ η : Lb (side M h) → ℝ, 0 ≤ ∑ u, η u ^ 2 := fun η => Finset.sum_nonneg fun u _ => sq_nonneg _
    have hcont : Continuous fun η : Lb (side M h) → ℝ => Real.exp (-(t / 2 * ∑ u, η u ^ 2)) := by fun_prop
    have hint : Integrable fun η => P.wgS h E σ y w η * Real.exp (-(t / 2 * ∑ u, η u ^ 2)) := by
      refine hI.mono' (hI.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun η => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hw0 η) (Real.exp_pos _).le)]
      refine mul_le_of_le_one_right (hw0 η) (Real.exp_le_one_iff.2 ?_)
      have := mul_nonneg (by linarith : 0 ≤ t / 2) (hq η); linarith
    have h1 := (integral_eq_zero_iff_of_nonneg (fun η => mul_nonneg (hw0 η) (Real.exp_pos _).le) hint).1 hz
    have h2 : (fun η => P.wgS h E σ y w η) =ᵐ[volume] 0 := h1.mono fun η hη => by
      have h3 : P.wgS h E σ y w η * Real.exp (-(t / 2 * ∑ u, η u ^ 2)) = 0 := hη
      exact (mul_eq_zero.1 h3).resolve_right (Real.exp_pos _).ne'
    rw [integral_congr_ae h2] at hIpos
    simp at hIpos
  -- the densities at the dead sites
  have hdens : ∀ x ∈ HO σ h, Real.exp (-P.dnS h E σ y w x) = Zr (cbL (n := side M h)) x (Gx x) := fun x hx => by
    set R : (Lb (side M h) → ℝ) → ℝ := fun l => Fl l * ∏ z ∈ (HO σ h).erase x, Gx z l with hR
    exact dens_deadZ (cbL (n := side M h)) x (Bx P h x) (Bx_meas P h x) (r := P.P1 h / 2) (by linarith) (Bx_ball P hP1 x) (Bx_star P x) (w := P.wgS h E σ y w) (R := R) (G := Gx x)
      (fun l l' he => by
        simp only [hR]
        rw [hFlr l l' fun u hu => he u fun hc => hu (by rw [hc]; exact hx)]
        congr 1
        exact Finset.prod_congr rfl fun z hz => hGr z l l' fun u hu => he u fun hc => (Finset.mem_erase.1 hz).1 (hu.symm.trans hc))
      (fun l => by
        rw [← wn_ind P x l]
        simp only [hGx, hgx]
        congr!)
      (fun l => by
        rw [hw, ← Finset.mul_prod_erase _ _ hx]
        simp only [hR]; ring) hmass
  -- the live integral
  have hlive : ∫ l, Fl l * ∏ x ∈ HO σ h, gx x l = (2 * Real.pi) ^ ((Fintype.card (Lb (side M h)) : ℝ) / 2) * Real.exp (-∑ x ∈ univ \ HO σ h, P.dnS h E σ y w x) := by
    have h1 := (integral_congr_ae (Eventually.of_forall hw)).trans (dead_prodZ (cbL (n := side M h)) (HO σ h) Fl hFlr Gx hGr)
    have hprod : ∏ x ∈ HO σ h, Zr (cbL (n := side M h)) x (Gx x) = Real.exp (-∑ x ∈ HO σ h, P.dnS h E σ y w x) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact (Finset.prod_congr rfl hdens).symm
    have h3 : (2 * Real.pi) ^ ((Fintype.card (Lb (side M h)) : ℝ) / 2) * Real.exp (-∑ x, P.dnS h E σ y w x) = Real.exp (-∑ x ∈ HO σ h, P.dnS h E σ y w x) * ∫ l, Fl l * ∏ x ∈ HO σ h, gx x l :=
      hInt.symm.trans (h1.trans (congrArg (fun r : ℝ => r * ∫ l, Fl l * ∏ x ∈ HO σ h, gx x l) hprod))
    rw [← Finset.sum_sdiff (Finset.subset_univ (HO σ h)), neg_add, Real.exp_add] at h3
    refine mul_left_cancel₀ (Real.exp_pos (-∑ x ∈ HO σ h, P.dnS h E σ y w x)).ne' ?_
    rw [← h3]; ring
  -- the integrand of `GG` at the shifted labels
  set C0 : ℝ := P.Cst σ n (h + 1) * (Real.pi⁻¹ ^ hm * Real.exp (-P.EK h E σ y w 0)) with hC0
  have hpt : ∀ η, TT P σ w n h y (fun u => S0 u + η u) = C0 * Fl η := fun η => by
    have ecS : P.cn h σ y w (fun u => S0 u + η u) = P.cS h σ y w η := rfl
    unfold TT
    simp only [hFl]
    by_cases hz : ∏ x ∈ univ \ HO σ h, (if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => S0 u + η u else 0) = 0
    · rw [hz]; ring
    · have hle : ∀ u, cbL u ∉ HO σ h → |S0 u + η u| ≤ P.P1 h := fun u hu => by
        have h1 := Finset.prod_ne_zero_iff.1 hz (cbL u) (mem_sdiff.2 ⟨mem_univ _, hu⟩)
        refine wn_le P (l := fun u => S0 u + η u) (x := cbL u) (fun h0 => h1 ?_) u rfl
        split_ifs
        · exact h0
        · rfl
      have h2 := (hId _ hle).1
      rw [ecS] at h2 ⊢
      rw [h2, Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
      have e3 : Ioo h g.N = Ico (h + 1) g.N := by ext i; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
      have e4 : P.EK h E σ y w η = ∑ q ∈ univ \ RR σ (h + 1), (E.mS σ (P.cS h σ y w η) w q + E.WS σ (P.cS h σ y w η) w q) + ∑ y₁ ∈ univ \ RR σ h, kerX y (P.cS h σ y w η) y₁ +
          ∑ i ∈ Ico (h + 1) g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), E.tS σ (P.cS h σ y w η) w i q := by unfold RPar.EK; rw [e3]
      have e5 : Real.exp (∑ y₁ ∈ univ \ RR σ h, -kerX y (P.cS h σ y w η) y₁) * Real.exp (-(∑ q ∈ univ \ RR σ (h + 1), (E.mS σ (P.cS h σ y w η) w q + E.WS σ (P.cS h σ y w η) w q)) - ∑ i ∈ Ico (h + 1) g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), E.tS σ (P.cS h σ y w η) w i q) =
          Real.exp (-P.EK h E σ y w 0) * Real.exp (-(P.EK h E σ y w η - P.EK h E σ y w 0)) := by
        rw [← Real.exp_add, ← Real.exp_add, e4, Finset.sum_neg_distrib]; congr 1; ring
      calc _ = (∏ x ∈ univ \ HO σ h, if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => S0 u + η u else 0) * P.Cst σ n (h + 1) * Real.pi⁻¹ ^ hm *
              (Real.exp (∑ y₁ ∈ univ \ RR σ h, -kerX y (P.cS h σ y w η) y₁) * Real.exp (-(∑ q ∈ univ \ RR σ (h + 1), (E.mS σ (P.cS h σ y w η) w q + E.WS σ (P.cS h σ y w η) w q)) - ∑ i ∈ Ico (h + 1) g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), E.tS σ (P.cS h σ y w η) w i q)) := by ring
        _ = _ := by rw [e5]; simp only [hC0]; ring
  -- the integral
  have hGG : P.GG σ w (n + 1) h y = C0 * (2 * Real.pi) ^ ((Fintype.card {u : Lb (side M h) // cbL u ∉ HO σ h} : ℝ) / 2) * Real.exp (-∑ x ∈ univ \ HO σ h, P.dnS h E σ y w x) := by
    have h1 := int_live (fun u : Lb (side M h) => cbL u ∉ HO σ h) (TT P σ w n h y) fun l l' hl => TT_live P σ w n h y hl
    set S1 : Lb (side M h) → ℝ := fun u => if cbL u ∈ HO σ h then 0 else S0 u with hS1
    have h2 : ∫ l, TT P σ w n h y l * Real.exp (-(1 / 2 * ∑ u ∈ univ.filter (fun u : Lb (side M h) => ¬ cbL u ∉ HO σ h), l u ^ 2)) = ∫ η, C0 * (Fl η * ∏ x ∈ HO σ h, gx x η) := by
      rw [← integral_add_left_eq_self _ S1]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      have e1 : TT P σ w n h y (S1 + η) = C0 * Fl η := by
        rw [← hpt η]
        exact TT_live P σ w n h y fun u hu => by simp only [Pi.add_apply, hS1, if_neg hu]
      have e2 : ∑ u ∈ univ.filter (fun u : Lb (side M h) => ¬ cbL u ∉ HO σ h), (S1 + η) u ^ 2 = ∑ x ∈ HO σ h, ∑ u ∈ univ.filter (fun u => cbL u = x), η u ^ 2 := by
        rw [← hdead]
        refine Finset.sum_congr ?_ fun u hu => ?_
        · ext u; simp
        · have := (mem_filter.1 hu).2
          simp only [Pi.add_apply, hS1, if_pos this, zero_add]
      simp only
      rw [e1, e2, mul_assoc]
      simp only [hgx]
      rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [integral_const_mul, hlive] at h2
    have h3 : (Fintype.card (Lb (side M h)) : ℝ) / 2 = (Fintype.card {u : Lb (side M h) // cbL u ∉ HO σ h} : ℝ) / 2 + (Fintype.card {u : Lb (side M h) // ¬ cbL u ∉ HO σ h} : ℝ) / 2 := by
      rw [← add_div]; congr 1
      have := Fintype.card_subtype_compl (fun u : Lb (side M h) => cbL u ∉ HO σ h)
      have h4 := Fintype.card_subtype_le (fun u : Lb (side M h) => cbL u ∉ HO σ h)
      rw [← Nat.cast_add]; congr 1; omega
    rw [GG_succ]
    refine mul_right_cancel₀ (b := (2 * Real.pi) ^ ((Fintype.card {u : Lb (side M h) // ¬ cbL u ∉ HO σ h} : ℝ) / 2)) (by positivity) ?_
    refine Eq.trans ?_ (h1.symm.trans (Eq.trans ?_ (h2.trans ?_)))
    · congr!
    · congr!
    · rw [h3, Real.rpow_add (by positivity)]; ring
  -- counting
  have hcnt : (2 * Real.pi) ^ ((Fintype.card {u : Lb (side M h) // cbL u ∉ HO σ h} : ℝ) / 2) = ((2 * Real.pi) ^ 249) ^ hm := by
    have h1 := cnt_live (n := side M h) (RR σ h) (fun u => cbL u ∉ HO σ h) fun u => not_congr (UnR.mem_HO_iff σ hh (cbL u))
    have h2 : (Fintype.card {u : Lb (side M h) // cbL u ∉ HO σ h} : ℝ) / 2 = ((249 * hm : ℕ) : ℝ) := by
      have h3 : Fintype.card {u : Lb (side M h) // cbL u ∉ HO σ h} = 498 * hm := by rw [hhm]; convert h1
      rw [h3]; push_cast; ring
    rw [h2, Real.rpow_natCast, pow_mul]
  -- the sums
  have hstep : P.Fh h = P.stepF h E := Fh_step P hh
  have hsum : P.EK h E σ y w 0 + ∑ x ∈ univ \ HO σ h, P.dnS h E σ y w x = ∑ q ∈ univ \ RR σ h, P.vS h q + ∑ q ∈ univ \ RR σ h, ((P.Fh h).mS σ y w q + (P.Fh h).WS σ y w q) + ∑ i ∈ Ico h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh h).tS σ y w i q := by
    set Y0 := P.cS h σ y w 0 with hY0
    have a1 := UnR.sum_split σ hh fun x => E.mS σ Y0 w x + E.WS σ Y0 w x
    have a2 : ∑ q ∈ univ \ RR σ h, ∑ t : Offs, P.dnS h E σ y w (pt (n := side M h) q t) = ∑ x ∈ univ \ HO σ h, P.dnS h E σ y w x := by
      have b1 := UnR.sum_split σ hh fun x => P.dnS h E σ y w x
      have b2 : ∑ x ∈ univ \ RR σ (h + 1), P.dnS h E σ y w x = ∑ x ∈ univ \ HO σ h, P.dnS h E σ y w x + ∑ x ∈ HO σ h \ RR σ (h + 1), P.dnS h E σ y w x := by
        have b3 : univ \ RR σ (h + 1) = (univ \ HO σ h) ∪ (HO σ h \ RR σ (h + 1)) := by
          ext x
          have := @UnR.RR_sub_HO M κ _ g σ h x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]; tauto
        rw [b3, Finset.sum_union]
        exact Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hx').1
      linarith
    have a3 : ∑ q ∈ univ \ RR σ h, (-∑ x ∈ univ \ RR σ h, P.kR h q x * P.gx h y x + (P.mR h - ∑ r ∈ RR σ h, P.kR h r q) * P.gx h y q) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm, neg_add_eq_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [← hKr x, ← Finset.sum_sdiff (Finset.subset_univ (RR σ h))]; ring
    have a4 : ∑ i ∈ Ico h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh h).tS σ y w i q = ∑ q ∈ HO σ h \ RR σ (h + 1), (E.mS σ Y0 w q + E.WS σ Y0 w q) + ∑ i ∈ Ico (h + 1) g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), E.tS σ Y0 w i q := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hh, hstep]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun q _ => ?_)
      · show (if e : h = h then _ else _) = _
        rw [dif_pos rfl]
      · show (if e : i = h then _ else _) = _
        rw [dif_neg (by have := Finset.mem_Ico.1 hi; omega)]
    have a5 : ∑ q ∈ univ \ RR σ h, ((P.Fh h).mS σ y w q + (P.Fh h).WS σ y w q) = ∑ q ∈ univ \ RR σ h, ∑ t : Offs, (E.mS σ Y0 w (pt (n := side M h) q t) + E.WS σ Y0 w (pt (n := side M h) q t)) + ∑ q ∈ univ \ RR σ h, kerX y Y0 q +
        ∑ q ∈ univ \ RR σ h, ∑ t : Offs, P.dnS h E σ y w (pt (n := side M h) q t) - ∑ q ∈ univ \ RR σ h, P.vS h q + ∑ q ∈ univ \ RR σ h, (-∑ x ∈ univ \ RR σ h, P.kR h q x * P.gx h y x + (P.mR h - ∑ r ∈ RR σ h, P.kR h r q) * P.gx h y q) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, hstep]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (∑ t : Offs, E.mS σ Y0 w (pt (n := side M h) q t) + kerX y Y0 q) + (∑ t : Offs, (E.WS σ Y0 w (pt (n := side M h) q t) + P.dnS h E σ y w (pt (n := side M h) q t)) - P.vS h q - ∑ x ∈ univ \ RR σ h, P.kR h q x * P.gx h y x + (P.mR h - ∑ r ∈ RR σ h, P.kR h r q) * P.gx h y q) = _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    have e3 : Ioo h g.N = Ico (h + 1) g.N := by ext i; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
    have a6 : P.EK h E σ y w 0 = ∑ q ∈ univ \ RR σ (h + 1), (E.mS σ Y0 w q + E.WS σ Y0 w q) + ∑ y₁ ∈ univ \ RR σ h, kerX y Y0 y₁ + ∑ i ∈ Ico (h + 1) g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), E.tS σ Y0 w i q := by unfold RPar.EK; rw [e3]
    rw [a6, a5, a4, a3, ← a1, a2]; ring
  -- the end
  have hCst : 0 < P.Cst σ n (h + 1) := by
    have key : ∀ n h, 0 < P.Cst σ n h := fun n => by
      induction n with
      | zero => intro h; exact one_pos
      | succ n ih =>
        intro h
        show 0 < P.Cst σ n (h + 1) * ∏ q ∈ univ \ RR σ h, (Real.pi⁻¹ * (2 * Real.pi) ^ 249 * Real.exp (-P.vS h q))
        exact mul_pos (ih _) (Finset.prod_pos fun q _ => by have := Real.pi_pos; positivity)
    exact key _ _
  have hfin : P.GG σ w (n + 1) h y = P.Cst σ (n + 1) h * Real.exp (-(∑ q ∈ univ \ RR σ h, ((P.Fh h).mS σ y w q + (P.Fh h).WS σ y w q)) - ∑ i ∈ Ico h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh h).tS σ y w i q) := by
    have e1 : P.Cst σ (n + 1) h = P.Cst σ n (h + 1) * (Real.pi⁻¹ ^ hm * ((2 * Real.pi) ^ 249) ^ hm * Real.exp (-∑ q ∈ univ \ RR σ h, P.vS h q)) := by
      show P.Cst σ n (h + 1) * ∏ q ∈ univ \ RR σ h, (Real.pi⁻¹ * (2 * Real.pi) ^ 249 * Real.exp (-P.vS h q)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_pow, ← Real.exp_sum, Finset.sum_neg_distrib]
    rw [hGG, hcnt, e1]
    simp only [hC0]
    have e2 : Real.exp (-P.EK h E σ y w 0) * Real.exp (-∑ x ∈ univ \ HO σ h, P.dnS h E σ y w x) = Real.exp (-∑ q ∈ univ \ RR σ h, P.vS h q) * Real.exp (-(∑ q ∈ univ \ RR σ h, ((P.Fh h).mS σ y w q + (P.Fh h).WS σ y w q)) - ∑ i ∈ Ico h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh h).tS σ y w i q) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
    calc _ = P.Cst σ n (h + 1) * (Real.pi⁻¹ ^ hm * ((2 * Real.pi) ^ 249) ^ hm) * (Real.exp (-P.EK h E σ y w 0) * Real.exp (-∑ x ∈ univ \ HO σ h, P.dnS h E σ y w x)) := by ring
      _ = _ := by rw [e2]; ring
  unfold RPar.IdC
  rw [hNh, hfin]
  refine ⟨rfl, mul_pos ?_ (Real.exp_pos _)⟩
  show 0 < P.Cst σ n (h + 1) * ∏ q ∈ univ \ RR σ h, (Real.pi⁻¹ * (2 * Real.pi) ^ 249 * Real.exp (-P.vS h q))
  exact mul_pos hCst (Finset.prod_pos fun q _ => by have := Real.pi_pos; positivity)

end

end LaP
end PaperLean

/-!
# `StepC0`
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Filter Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace LaP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open TyR (raw cn_snd cn_fst)

/-! ## the common form -/

theorem rlem_and [LamR] {C₁ C₂ : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (H₁ : RLem C₁) (H₂ : RLem C₂) :
    RLem fun A K cR => fun {_ _} _ {_} P => C₁ A K cR P ∧ C₂ A K cR P := by
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, H₁⟩ := H₁ δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, _, _, _, _, _, _, γ₁, a5', H₂⟩ := H₂ δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, min γ₀ γ₁, lt_min a5 a5', fun A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8 => ?_⟩
  obtain ⟨Cd, K₀, c1, c2, H₁⟩ := H₁ A b1 b2 b3 b4 b5 (b6.trans (min_le_left _ _)) κ₁ ε b7 b8
  obtain ⟨_, K₁, _, _, H₂⟩ := H₂ A b1 b2 b3 b4 b5 (b6.trans (min_le_right _ _)) κ₁ ε b7 b8
  refine ⟨Cd, max K₀ K₁, c1, c2.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨cR₀, d1, H₁⟩ := H₁ K ((le_max_left _ _).trans hK)
  obtain ⟨cR₁, d1', H₂⟩ := H₂ K ((le_max_right _ _).trans hK)
  refine ⟨min cR₀ cR₁, lt_min d1 d1', fun cR e1 e2 => ?_⟩
  obtain ⟨η₀, f1, H₁⟩ := H₁ cR e1 (e2.trans (min_le_left _ _))
  obtain ⟨η₁, f1', H₂⟩ := H₂ cR e1 (e2.trans (min_le_right _ _))
  exact ⟨min η₀ η₁, lt_min f1 f1', fun M κ _ g P hP => ⟨H₁ M κ g P (TyR.Good_mono (lt_min f1 f1') (min_le_left _ _) hP), H₂ M κ g P (TyR.Good_mono (lt_min f1 f1') (min_le_right _ _) hP)⟩⟩

theorem rpre_rlem [LamR] {C : ∀ (_cH _CH _ν₀ _κ₁ _ε _Cd : ℝ) (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} {C' : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop}
    (H : RPre C) (h : ∀ (cH CH ν₀ κ₁ ε Cd : ℝ) (A : RBase) (K cR : ℝ) (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), A.OK → C cH CH ν₀ κ₁ ε Cd A K cR P → C' A K cR P) : RLem C' := by
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, H⟩ := H δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, fun A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8 => ?_⟩
  obtain ⟨Cd, K₀, c1, c2, H⟩ := H A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8
  refine ⟨Cd, K₀, c1, c2, fun K hK => ?_⟩
  obtain ⟨cR₀, d1, H⟩ := H K hK
  refine ⟨cR₀, d1, fun cR e1 e2 => ?_⟩
  obtain ⟨η₀, f1, H⟩ := H cR e1 e2
  exact ⟨η₀, f1, fun M κ _ g P hP => h _ _ _ _ _ _ A K cR M κ g P b1 (H M κ g P hP)⟩

/-! ## families without parameters -/

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

theorem admSys0 (hγ : 0 < A.γ) {h : ℕ} {s : Sys (Si (side M g.N))} (hs : SysH g.N h (9 / 10 * A.γ) s) (J : Fam g) : AdmSys A.γ h s J 0 le_rfl := by
  refine ⟨by positivity, fun x x' T => ?_⟩
  have e1 : ∀ z, (sysJ h s J 0 le_rfl).wt z T = s.wt z (lft T) := fun z => by
    show s.wt z (lft T) * ((∏ _i ∈ rgt T, (1 : ℝ)) * Real.exp (0 * (1 / 5 : ℝ) ^ (g.N - h) * _)) = _
    rw [Finset.prod_const_one, zero_mul, zero_mul, Real.exp_zero, one_mul, mul_one]
  rw [e1, e1]; exact hs x x' _

theorem sysPP (N h : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) : SysH N h γ ((SysPt (Si (side M N))).prod (SysPt (Si (side M N)))) := fun q q' S => by
  show (1 : ℝ) * 1 ≤ 1 * Real.exp _ * (1 * 1)
  rw [one_mul, one_mul, mul_one]; exact Real.one_le_exp (by positivity)

theorem stK_empty (σ : Fam g) (k : ↥(∅ : Fam g) → Bool) : stK σ ∅ k = σ := by
  have : k = fun _ => false := funext fun c => absurd c.2 (Finset.notMem_empty _)
  rw [this, TyR.stK_off]

/-- one point of an admissible family is admissible. -/
theorem adm_pt {t : ℝ} {h : ℕ} {s : Sys (Si (side M g.N))} {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (ht : t ≤ 1) (hcR : 0 ≤ cR) (hO : 0 ≤ P.Omg K h) (H : P.Adm K cR t h s K₁ J w Y) (ω₀ : s.Om) :
    P.Adm K cR 1 h (SysPt _) K₁ J w fun _ k => Y ω₀ k where
  A1 _ k k' c hc x hx := H.A1 ω₀ k k' c hc x hx
  A2 _ _ _ _ _ := ⟨rfl, fun _ => rfl⟩
  A3 k q hq := by
    obtain ⟨lam, F, h1, h2, h3⟩ := H.A3 k q hq
    refine ⟨lam, fun _ => F ω₀, MiP.FBd.mono' (TaP.fbd_pt h1 ω₀) (mul_le_mul_of_nonneg_right ht hcR), fun _ p hp => (h2 ω₀ p hp).trans ?_, fun _ => h3 ω₀⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hO) (by positivity)
  A4 _ k := H.A4 ω₀ k

theorem ep_eq (P : RPar g) (h : ℕ) : P.p.ep h = P.p.ek h * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by
  unfold Par.ep Par.ek
  rw [mul_assoc, ← mul_pow]
  congr 2
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  linarith [h5]

/-- labels relative to the shift. -/
theorem stepY_lab (P : RPar g) {h : ℕ} (σ : Fam g) (w : Wd M) (y : Yy (side M h)) (S : (↥(∅ : Fam g) → Bool) → Lb (side M h) → ℝ) (l : Lb (side M h) → ℝ) (k : ↥(∅ : Fam g) → Bool) {s : Sys (Si (side M g.N))} (ω : s.Om) :
    P.stepY h σ ∅ w (fun (_ : s.Om) _ => y) S ω k (fun u => if cbL u ∈ HO σ h then 0 else l u - S k u) = P.cn h σ y w l := by
  unfold RPar.stepY
  rw [stK_empty]
  refine cn_live P σ w y fun u hu => ?_
  show S k u + (if cbL u ∈ HO σ h then 0 else l u - S k u) = l u
  rw [if_neg hu]; ring

/-- constant labels give small displacements. -/
theorem dbd_const (P : RPar g) {h : ℕ} (hh : h ≤ g.N) (hh' : h + 1 ≤ g.N) (hek : 0 < P.p.ek h) {T τ : ℝ} (hT : 0 ≤ T) (hsm : 12 * T * P.p.ek h ≤ τ) (lb : Lb (side M h) → ℝ) (hlb : ∀ u, |lb u| ≤ T) :
    DBd g.N (h + 1) ((SysPt (Si (side M g.N))).prod (SysPt (Si (side M g.N)))) (fun _ => dsZ (n := side M h) (P.p.ep h) fun u => (lb u : ℂ)) (fun _ => dsZ' (n := side M h) (P.p.ep h) fun u => (lb u : ℂ)) (fun _ => dsB (n := side M h) (P.p.ep h) fun u => (lb u : ℂ)) τ := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  have hτ : ∀ z : ℂ, ‖z‖ ≤ 6 * T → ‖(P.p.ep h : ℂ) * z‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [ep_eq]; positivity), ep_eq]
    calc _ ≤ P.p.ek h * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (6 * T) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 6 * T * P.p.ek h * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hT hek.le]) h5.le
  have hn : ∀ u, ‖((lb u : ℝ) : ℂ)‖ ≤ T := fun u => by rw [Complex.norm_real]; exact hlb u
  have hI : ∀ z : ℂ, ‖Complex.I * z‖ = ‖z‖ := fun z => by rw [norm_mul, Complex.norm_I, one_mul]
  have k1 : ∀ x : Si (side M (h + 1)), ‖dsZ (n := side M h) (P.p.ep h) (fun u => (lb u : ℂ)) x‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := fun x => by
    unfold dsZ
    refine hτ _ ((norm_add_le _ _).trans ?_)
    rw [hI]; linarith [hn (Sum.inl (x, 0)), hn (Sum.inl (x, 1))]
  have k2 : ∀ x : Si (side M (h + 1)), ‖dsZ' (n := side M h) (P.p.ep h) (fun u => (lb u : ℂ)) x‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := fun x => by
    unfold dsZ'
    refine hτ _ ((norm_sub_le _ _).trans ?_)
    rw [hI]; linarith [hn (Sum.inl (x, 0)), hn (Sum.inl (x, 1))]
  have k3 : ∀ b : Bo (side M (h + 1)), ‖dsB (n := side M h) (P.p.ep h) (fun u => (lb u : ℂ)) b‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := fun b => by
    have h1 := (flucCoord (side M h)).2.2.1 (fun b => ((lb (Sum.inr b) : ℝ) : ℂ)) T (fun b => hn _) b
    unfold dsB
    exact hτ _ h1
  exact ⟨fun x => (Sys.NB.const x _).mono (k1 _), fun x => (Sys.NB.const x _).mono (k2 _), fun x μ => (Sys.NB.const x _).mono (k3 _)⟩

/-- the claim of `DensReg` for one configuration. -/
def DInt (A : RBase) (K cR : ℝ) (P : RPar g) : Prop := ∀ h, h < g.N → P.RegInd A K cR (h + 1) → ∀ (σ : Fam g) (w : Wd M) (y : Yy (side M h)), IsFam g σ → P.Adm K cR 1 h (SysPt _) σ ∅ w (fun _ _ => y) →
  Integrable (P.wgS h (P.Fh (h + 1)) σ y w) ∧ ∫ η, P.wgS h (P.Fh (h + 1)) σ y w η = (2 * Real.pi) ^ ((Fintype.card (Lb (side M h)) : ℝ) / 2) * Real.exp (-∑ x, P.dnS h (P.Fh (h + 1)) σ y w x)

end

theorem dint_of [LamR] (H : DensReg) : RLem fun A K cR => fun {_ _} _ {_} P => DInt A K cR P := by
  refine rpre_rlem H fun cH CH ν₀ κ₁ ε Cd A K cR M κ _ g P hA HC h hh hR σ w y hσ hY => ?_
  have hγ := hA.γ_pos
  have h1 := (HC h hh hR σ ∅ w (SysPt _) 0 le_rfl (fun _ _ => y) (by rwa [Finset.union_empty]) (Finset.disjoint_empty_right _) (admSys0 hγ (MiP.sysPt_H (by positivity)) ∅) hY).1 (fun i => i.elim) (fun _ => false)
  rwa [stK_empty] at h1

/-- **the identity at the height `h`**, for one set of parameters. -/
theorem c0_step [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR cD Cc Ce : ℝ} (H : Ctx P A K cR cD Cc Ce) {h : ℕ} (hh : h < g.N) (hR : P.RegInd A K cR (h + 1)) (hsm : 12 * (2 * (K ^ 2 * P.pk (h + 1))) * P.p.ek h ≤ cR / (40 * A.k.Cm)) {σ : Fam g} (hσ : IsFam g σ) (w : Wd M) (y : Yy (side M h))
    (hY : P.Adm K cR 1 h (SysPt _) σ ∅ w (fun _ _ => y))
    (hAd : ∀ (K₁ J : Fam g) (w : Wd M) (s sL : Sys (Si (side M g.N))) (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') (Y : s.Om → (↥J → Bool) → Yy (side M h)),
      IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → AdmSys A.γ (h + 1) (s.prod sL) J r' hr' → P.Adm K cR 1 h s K₁ J w Y → ∀ S, P.ShOK K h K₁ J S →
        ∀ lab : (s.prod sL).Om → Lb (side M h) → ℝ, (∀ ω u, |lab ω u| ≤ 2 * K ^ 2 * P.pk (h + 1)) →
          DBd g.N (h + 1) (s.prod sL) (fun ω => dsZ (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsZ' (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsB (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (cR / (40 * A.k.Cm)) →
            ∃ gam : (s.prod sL).Om → (↥J → Bool) → Si (side M (h + 1)) → Circle, (∀ ω k, ∀ x ∈ HO (stK K₁ J k) h, gam ω k x = 1) ∧
              (∀ k x, (s.prod sL).NB x (fun ω => ((gam ω k (prj g.N (h + 1) x) : Circle) : ℂ)) 2) ∧
              P.Adm K cR (1 / 2) (h + 1) (s.prod sL) K₁ J w fun ω k => gY (gam ω k) (P.stepY h K₁ J w Y S (fstO ω) k (lab ω)))
    (hSh : P.ShOK K h σ ∅ (fun k => P.shf h (stK σ ∅ k) y w)) (hD : DInt A K cR P) (hKr : ∀ x, ∑ q, P.kR h q x = P.mR h) : P.IdC h σ w y := by
  have hG := H.good
  have hK1 := H.K0
  have hL := GeP.LL_ge hG (i := h + 1) hh
  have hpk : 1 ≤ P.pk (h + 1) := one_le_pow₀ hL
  have hP1e := hG.P1_eq h
  have hKp : 0 < K ^ 2 * P.pk (h + 1) := by positivity
  have hP1 : 0 < P.P1 h := by rw [hP1e]; exact hKp
  have he0 := hG.e_pos
  have hek : 0 < P.p.ek h := by unfold Par.ek; positivity
  have hγ := H.ok.γ_pos
  obtain ⟨i1, i2⟩ := hD h hh hR σ w y hσ hY
  refine idc_step hh w y hP1 i1 i2 (fun l hl => ?_) hKr
  -- the labels relative to the shift
  set S : (↥(∅ : Fam g) → Bool) → Lb (side M h) → ℝ := fun k => P.shf h (stK σ ∅ k) y w with hS
  let k₀ : ↥(∅ : Fam g) → Bool := fun _ => false
  let lb : Lb (side M h) → ℝ := fun u => if cbL u ∈ HO σ h then 0 else l u - S k₀ u
  have hlb : ∀ u, |lb u| ≤ 2 * (K ^ 2 * P.pk (h + 1)) := fun u => by
    show |if cbL u ∈ HO σ h then 0 else l u - S k₀ u| ≤ _
    split_ifs with hu
    · rw [abs_zero]; positivity
    · have a1 := hl u hu
      have a2 := hSh.le k₀ u
      rw [hP1e] at a1
      calc _ ≤ |l u| + |S k₀ u| := abs_sub _ _
        _ ≤ K ^ 2 * P.pk (h + 1) + K ^ 2 * P.pk (h + 1) / 8 := add_le_add a1 a2
        _ ≤ _ := by linarith
  have hDB := dbd_const P hh.le (Nat.succ_le_of_lt hh) hek (by positivity) hsm lb hlb
  obtain ⟨gam, g1, -, g2⟩ := hAd σ ∅ w (SysPt _) (SysPt _) 0 0 le_rfl le_rfl (fun _ _ => y) (by rwa [Finset.union_empty]) (Finset.disjoint_empty_right _) (admSys0 hγ (MiP.sysPt_H (by positivity)) ∅) (admSys0 hγ (sysPP g.N (h + 1) (by positivity)) ∅) hY S hSh
    (fun _ => lb) (fun _ u => (hlb u).trans (by linarith)) hDB
  let ω₀ : ((SysPt (Si (side M g.N))).prod (SysPt (Si (side M g.N)))).Om := fun i => i.elim (fun i => i.elim) fun i => i.elim
  have hO : 0 ≤ P.Omg K (h + 1) := by unfold RPar.Omg Par.eh; positivity
  have g3 := adm_pt (by norm_num) H.cR_pos.le hO g2 ω₀
  have e1 : (fun (_ : (SysPt (Si (side M g.N))).Om) (k : ↥(∅ : Fam g) → Bool) => gY (gam ω₀ k) (P.stepY h σ ∅ w (fun _ _ => y) S (fstO ω₀) k lb)) = fun _ _ => gY (gam ω₀ k₀) (P.cn h σ y w l) := by
    funext _ k
    obtain rfl : k = k₀ := funext fun c => absurd c.2 (Finset.notMem_empty _)
    exact congrArg (gY (gam ω₀ k₀)) (stepY_lab P σ w y S l k₀ (fstO ω₀))
  rw [e1] at g3
  have g4 := hR.C0 σ hσ w _ g3
  refine IdC_gauge H hh hσ w _ (gam ω₀ k₀) (fun x hx => g1 ω₀ k₀ x ?_) g4
  rw [stK_empty]; exact UnR.RR_sub_HO σ h hx

end

end LaP

open LaP in
/-- **L12.** The exact identity: one step (from `ShiftBd` and the first claim of `DensReg`). -/
theorem stepC0 [LamR] (hS : ShiftBd) (hD : DensReg) : StepC0 := by
  refine TyR.rlem_use (rlem_and admStepN (rlem_and hS (rlem_and (dint_of hD) krSum))) fun A hA hδ hMc => ?_
  obtain ⟨cD, Cc, Ce, cR₁, η₁, h1, h2, h3, h4, h5, h6, h7⟩ := ctx_ex A hA hδ hMc
  have hCm := A.k.Cm_le
  refine ⟨100, by norm_num, fun K hK => ⟨cR₁ / K, by positivity, fun cR hcR hcR' => ?_⟩⟩
  have hK0 : 0 < K := by linarith
  refine ⟨min η₁ (cR / (960 * A.k.Cm * K ^ 2)), lt_min h5 (by positivity), fun M κ _ g P hP hC => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hC
  have hη0 : 0 < min η₁ (cR / (960 * A.k.Cm * K ^ 2)) := lt_min h5 (by positivity)
  have H := h7 K hK cR hcR hcR' _ hη0 (min_le_left _ _) M κ g P hP
  intro h hh hR σ hσ w y hY
  have hs := TyR.L_small ((min_le_left _ _).trans h6) hη0 hP (i := h + 1) hh (m := 8) (by norm_num)
  have hsm : 12 * (2 * (K ^ 2 * P.pk (h + 1))) * P.p.ek h ≤ cR / (40 * A.k.Cm) := by
    have e1 : P.pk (h + 1) = P.LL (h + 1) ^ 8 := rfl
    have e2 : P.p.eh (h + 1) = P.p.ek h := rfl
    rw [e2, ← e1] at hs
    have hs' := hs.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hs' ⊢
    calc _ = P.pk (h + 1) * P.p.ek h * (960 * A.k.Cm * K ^ 2) := by ring
      _ ≤ _ := hs'
  have hγ := hA.γ_pos
  refine c0_step H hh hR hsm hσ w y hY (c1 h hh) ?_ c3 (fun x => (c4 h hh x).2.2 x)
  exact (c2 h hh σ ∅ w (SysPt _) 0 le_rfl (fun _ _ => y) (by rwa [Finset.union_empty]) (Finset.disjoint_empty_right _) (admSys0 hγ (MiP.sysPt_H (by positivity)) ∅) hY fun i => i.elim).2.1

end PaperLean

/-!
# The induction over the heights, for at least one step
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

open LaP in
/-- the induction statement at all heights, if the side of the large cubes of the finest height is at most `2 K L` (`RegAll` with this condition). -/
theorem regAllR [LamR] (h0 : StepC0) (h1 : StepC1) (h3 : StepC3) : RLem fun A K cR => fun {_ _} _ {g} P => (P.rh g.N : ℝ) ≤ 2 * K * P.LL g.N → ∀ h, h ≤ g.N → P.RegInd A K cR h := by
  refine TyR.rlem_use (rlem_and regTopR (rlem_and h0 (rlem_and h1 h3))) fun A _ _ _ => ⟨1, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun M κ _ g P _ hC hN => ?_⟩⟩⟩
  obtain ⟨c1, c2, c3, c4⟩ := hC
  have key : ∀ n h, h + n = g.N → ∀ j, h ≤ j → j ≤ g.N → P.RegInd A K cR j := fun n => by
    induction n with
    | zero => intro h hn j hj hjN; obtain rfl : j = g.N := by omega
              exact c1 hN
    | succ n ih =>
      intro h hn j hj hjN
      have h5 := ih (h + 1) (by omega)
      rcases Nat.eq_or_lt_of_le hj with e | e
      · subst e
        have h6 := h5 (h + 1) le_rfl (by omega)
        have h7 := c4 h (by omega) fun j hj hjN => h5 j hj hjN
        exact ⟨c2 h (by omega) h6, c3 h (by omega) h6, h7.1, h7.2⟩
      · exact h5 j e hjN
  exact fun h hh => key (g.N - h) h (by omega) h le_rfl hh

/-- the induction statement at all heights, for at least one step (`RegAll` with `1 ≤ N`). -/
theorem regAllN [LamR] (h0 : StepC0) (h1 : StepC1) (h3 : StepC3) : RLem fun A K cR => fun {_ _} _ {g} P => 1 ≤ g.N → ∀ h, h ≤ g.N → P.RegInd A K cR h := by
  refine TyR.rlem_use (regAllR h0 h1 h3) fun A _ _ _ => ⟨1, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun M κ _ g P hP h1 hN => h1 (hP.rh_up g.N hN le_rfl)⟩⟩⟩

end PaperLean

#print axioms PaperLean.regLaw
#print axioms PaperLean.holeInv
#print axioms PaperLean.regTopR
#print axioms PaperLean.regTopN
#print axioms PaperLean.stepC0
#print axioms PaperLean.regAllR
#print axioms PaperLean.regAllN
