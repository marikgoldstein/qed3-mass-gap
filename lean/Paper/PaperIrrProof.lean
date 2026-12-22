import PaperLoci
import PaperNetProof
import PaperPolyProof
import PaperTayProof
import PaperMinProof
import PaperMinfProof
import PaperAlgProof
import PaperEngProof
import PaperStepOneProof
import PaperComProof
import PaperCooProof

/-!
# Proof of `Extract` and `IrrDecay` (module `PaperLoci`): the relevant part of a local function, and Lemma 6.4

`extract : Extract` and `irrDecay : IrrDecay`, without open hypotheses (`minF2`, `datEq`, `minF4All`, `osgood`, the translation covariance `OnS.crit_sh` are proved in other modules).

* Part 1: the Taylor formula in ONE complex parameter in the norms `NB` (`rem1`, `ord1`, `ord2`, `ord4`, `der1`), from `taylorNB`. Several parameters are treated one after the other, the other ones belong to the system.
* Part 2: a holomorphic function on an open set of a finite dimensional space is twice differentiable (`fd_diff`, from `osgood`); its second derivative is symmetric.
* Part 3 (`Cx`): a local function as a function `gq` of the data (`ζ, ζ', a`): norm, holomorphy, real gauge functions, conjugation, translations, reality.
* Part 4: the form of second order `Qf q v u = ∑ K_q(x,x') v_x u_x'` at `a = 0` (second derivative). The phase `π/2` removes the parts `(ζ,ζ)` and `(ζ',ζ')`; `K_q` is symmetric (conjugation) and real; `kq q x = Qf q δ_x 1`.
* Part 5: `Qf_NB`: the form in the norms, by two discs with weights. It gives POINTWISE bounds `|K_q(x,x')| ≤ C B 25^κ exp(-(g/2)(d(q,x) + d(q,x')))`, `|kq q x| ≤ C B 25^κ exp(-g d(q,x))`; they are summable over the sites of the height `l`, so the summed bound with networks is not needed. `extract`.
* Part 6: the subtracted sum in the norms for every `n = l - h ≥ 0` (one bilinear value, no sum of moved norms); invariance under complex gauge functions (identity theorem in one complex parameter).
* Parts 7, 8: the axial gauge at `q` on the integer coordinates of a ball that does not wrap around the torus; the cut off at the radius `5^n/4`.
* Parts 9, 10: the bounds (6.10) of the data of the height `l` (`minF4All`), the data in the gauge.
* Parts 11 to 13: the four parts of the function: order at least 4 in the scalar data; the form of second order minus the subtracted sum; the angles, SHELL BY SHELL around `q` (one disc for the shell `j` with the weight `exp((4/5) g j)`, one disc for all angles up to the shell, one for the scalar data).
* Part 14: the assembly.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace IrP

noncomputable section

/-! ## Part 1: one complex parameter: the Taylor formula in the norms -/

section one
variable {Q : Type}

/-- the coefficients of a convergent power series are the derivatives. -/
theorem coef_uniq {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {c : ℕ → ℂ} (h : ∀ y : ℂ, ‖y‖ < r → HasSum (fun k => c k * y ^ k) (g y)) (k : ℕ) : c k = iteratedDeriv k g 0 / (k.factorial : ℂ) := by
  have h1 : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with y hy
    rw [zero_add]
    refine (h y (mem_ball_zero_iff.1 hy)).congr_fun ?_
    intro k
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  have h3 := h1.eq_formalMultilinearSeries h2
  have h4 := FormalMultilinearSeries.ofScalars_series_injective ℂ (𝕜 := ℂ) h3
  exact congrFun h4 k

theorem iter_even {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ y : ℂ, ‖y‖ < r → g (-y) = g y) {k : ℕ} (hk : Odd k) : iteratedDeriv k g 0 = 0 := by
  have h1 : (fun y => g (-y)) =ᶠ[nhds 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with y hy
    exact h y (mem_ball_zero_iff.1 hy)
  have h2 := h1.iteratedDeriv_eq k
  rw [iteratedDeriv_comp_neg, neg_zero, hk.neg_one_pow, neg_one_smul] at h2
  have h3 : iteratedDeriv k g 0 + iteratedDeriv k g 0 = 0 := by nth_rewrite 1 [← h2]; ring
  exact add_self_eq_zero.1 h3

/-- the system of one disc with the weight `W`. -/
abbrev D1 (W : Q → ℝ) (hW : ∀ x, 1 ≤ W x) : Sys Q := (CoP.oneW W hW).discs

variable {s : Sys Q} {W : Q → ℝ} {hW : ∀ x, 1 ≤ W x}

/-- the value of the disc parameter. -/
def dz (ω : (s.prod (D1 W hW)).Om) : ℂ := (show Disc from sndO ω ()).1

theorem dz_le (ω : (s.prod (D1 W hW)).Om) : ‖dz ω‖ ≤ 1 := (show Disc from sndO ω ()).2

theorem dz_NB (x : Q) : (s.prod (D1 W hW)).NB x (fun ω => dz ω) (W x) := by
  have h6 := Sys.NB.of_reads (s := D1 W hW) x ({()} : Finset Unit) (F := fun ω => (show Disc from ω ()).1) (M := 1) zero_le_one
      (fun ω ω' hω => congrArg (fun z : Disc => z.1) (hω () (Finset.mem_singleton_self _))) (fun ω => (show Disc from ω ()).2)
  refine (NeP.snd_NB (s := s) h6).mono (le_of_eq ?_)
  have : (D1 W hW).wt x ({()} : Finset Unit) = W x := CoP.oneW_wt (hW := hW) x _ (Finset.singleton_ne_empty _)
  exact (mul_one _).trans this

theorem D1_lip {d : Q → Q → ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (h : ∀ x x', W x ≤ Real.exp (γ * (d x x' : ℝ)) * W x') : (D1 W hW).Lip d 1 γ := CoP.oneW_lip (hW := hW) hγ h

/-- **the Taylor coefficients in one parameter.** -/
theorem tay1 (q : Q) {R R' B : ℝ} (hR : 0 < R') (hRR : R' < R) {F : ℂ → s.Om → ℂ} (hF : ∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R))
    (hB : (s.prod (D1 W hW)).NB q (fun ω => F ((R' : ℂ) * dz ω) (fstO ω)) B) :
    (∀ k, k ≠ 0 → s.NB q (fun ω => iteratedDeriv k (fun y => F y ω) 0 / (k.factorial : ℂ)) (2 * B / (R' ^ k * W q))) ∧
    ∀ y : ℂ, ‖y‖ < R' → ∀ ω, HasSum (fun k => iteratedDeriv k (fun y => F y ω) 0 / (k.factorial : ℂ) * y ^ k) (F y ω) := by
  have hF' : ∀ ω, DifferentiableOn ℂ (fun y : Unit → ℂ => F (y ()) ω) (Metric.ball 0 R) := fun ω => by
    refine (hF ω).comp (differentiable_apply ()).differentiableOn fun y hy => ?_
    rw [mem_ball_zero_iff] at hy ⊢
    exact (norm_le_pi_norm y ()).trans_lt hy
  obtain ⟨c, h0, h1, h2⟩ := taylorNB s (CoP.oneW W hW) q R R' B hR hRR (fun y ω => F (y ()) ω) hF' hB
  set c' : ℕ → s.Om → ℂ := fun k => c fun _ => k with hc'
  have hs : ∀ y : ℂ, ‖y‖ < R' → ∀ ω, HasSum (fun k => c' k ω * y ^ k) (F y ω) := fun y hy ω => by
    have h3 := h2 (fun _ => y) (fun _ => hy) ω
    have h4 := (Equiv.funUnique Unit ℕ).symm.hasSum_iff.2 h3
    refine h4.congr_fun fun k => ?_
    have h5 : (Equiv.funUnique Unit ℕ).symm k = fun _ => k := by funext u; rfl
    simp only [hc', Function.comp_apply, h5, Finset.univ_unique, Finset.prod_singleton]
  have he : ∀ k ω, c' k ω = iteratedDeriv k (fun y => F y ω) 0 / (k.factorial : ℂ) := fun k ω => coef_uniq hR (fun y hy => hs y hy ω) k
  refine ⟨fun k hk => ?_, fun y hy ω => ?_⟩
  · refine ((h1 fun _ => k).congr fun ω => (he k ω).symm).mono (le_of_eq ?_)
    have e1 : (univ.filter fun _ : Unit => k ≠ 0) = univ := by simp [hk]
    have e2 : (CoP.oneW W hW).wt q (univ : Finset Unit) = W q := by
      show (if (univ : Finset Unit) = ∅ then (1 : ℝ) else W q) = W q
      simp
    rw [e1, e2]; simp
  · exact (hs y hy ω).congr_fun fun k => by rw [he]

/-- **the remainder of order `m`** at a point with `|y| ≤ θ R'`. -/
theorem rem1 (q : Q) {R R' B : ℝ} (hR : 0 < R') (hRR : R' < R) {F : ℂ → s.Om → ℂ} (hF : ∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R))
    (hB : (s.prod (D1 W hW)).NB q (fun ω => F ((R' : ℂ) * dz ω) (fstO ω)) B) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) {y : ℂ} (hy : ‖y‖ ≤ θ * R') {m : ℕ} (hm : m ≠ 0) :
    s.NB q (fun ω => F y ω - ∑ k ∈ range m, iteratedDeriv k (fun y => F y ω) 0 / (k.factorial : ℂ) * y ^ k) (4 * θ ^ m * B / W q) := by
  obtain ⟨h1, h2⟩ := tay1 q hR hRR hF hB
  have hB0 : 0 ≤ B := hB.nonneg
  have hW0 : 0 < W q := zero_lt_one.trans_le (hW q)
  have hy' : ‖y‖ < R' := hy.trans_lt (by nlinarith)
  have h3 : ∀ k, s.NB q (fun ω => iteratedDeriv (k + m) (fun y => F y ω) 0 / ((k + m).factorial : ℂ) * y ^ (k + m)) (2 * B / W q * θ ^ m * θ ^ k) := fun k => by
    refine (((h1 (k + m) (by omega)).const_mul (y ^ (k + m))).congr fun ω => mul_comm _ _).mono ?_
    rw [norm_pow]
    have h4 : ‖y‖ ^ (k + m) ≤ (θ * R') ^ (k + m) := pow_le_pow_left₀ (norm_nonneg _) hy _
    calc ‖y‖ ^ (k + m) * (2 * B / (R' ^ (k + m) * W q)) ≤ (θ * R') ^ (k + m) * (2 * B / (R' ^ (k + m) * W q)) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 2 * B / W q * θ ^ m * θ ^ k := by rw [mul_pow, pow_add θ]; field_simp
  have hs : Summable fun k => 2 * B / W q * θ ^ m * θ ^ k := (summable_geometric_of_lt_one hθ (by linarith)).mul_left _
  refine ((Sys.NB.tsum h3 hs).congr fun ω => ?_).mono ?_
  · have h5 := h2 y hy' ω
    have h6 := h5.summable.sum_add_tsum_nat_add m
    rw [h5.tsum_eq] at h6
    rw [← h6]; ring
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hθ (by linarith)]
    have h7 : (1 - θ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc 2 * B / W q * θ ^ m * (1 - θ)⁻¹ ≤ 2 * B / W q * θ ^ m * 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 4 * θ ^ m * B / W q := by ring

/-- order 1. -/
theorem ord1 (q : Q) {R R' B : ℝ} (hR : 0 < R') (hRR : R' < R) {F : ℂ → s.Om → ℂ} (hF : ∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R))
    (hB : (s.prod (D1 W hW)).NB q (fun ω => F ((R' : ℂ) * dz ω) (fstO ω)) B) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) {y : ℂ} (hy : ‖y‖ ≤ θ * R') :
    s.NB q (fun ω => F y ω - F 0 ω) (4 * θ * B / W q) := by
  refine ((rem1 q hR hRR hF hB hθ hθ1 hy one_ne_zero).congr fun ω => ?_).mono (by rw [pow_one])
  simp

/-- order 2 for an even function. -/
theorem ord2 (q : Q) {R R' B : ℝ} (hR : 0 < R') (hRR : R' < R) {F : ℂ → s.Om → ℂ} (hF : ∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R))
    (hB : (s.prod (D1 W hW)).NB q (fun ω => F ((R' : ℂ) * dz ω) (fstO ω)) B) (he : ∀ ω y, ‖y‖ < R → F (-y) ω = F y ω) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) {y : ℂ} (hy : ‖y‖ ≤ θ * R') :
    s.NB q (fun ω => F y ω - F 0 ω) (4 * θ ^ 2 * B / W q) := by
  refine (rem1 q hR hRR hF hB hθ hθ1 hy two_ne_zero).congr fun ω => ?_
  have h1 : iteratedDeriv 1 (fun y => F y ω) 0 = 0 := iter_even (hR.trans hRR) (he ω) (by decide)
  simp only [Finset.sum_range_succ, h1]; simp

/-- order 4 for an even function, minus the part of order 2. -/
theorem ord4 (q : Q) {R R' B : ℝ} (hR : 0 < R') (hRR : R' < R) {F : ℂ → s.Om → ℂ} (hF : ∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R))
    (hB : (s.prod (D1 W hW)).NB q (fun ω => F ((R' : ℂ) * dz ω) (fstO ω)) B) (he : ∀ ω y, ‖y‖ < R → F (-y) ω = F y ω) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) {y : ℂ} (hy : ‖y‖ ≤ θ * R') :
    s.NB q (fun ω => F y ω - F 0 ω - deriv (deriv fun y => F y ω) 0 / 2 * y ^ 2) (4 * θ ^ 4 * B / W q) := by
  refine (rem1 q hR hRR hF hB hθ hθ1 hy four_ne_zero).congr fun ω => ?_
  have h1 : iteratedDeriv 1 (fun y => F y ω) 0 = 0 := iter_even (hR.trans hRR) (he ω) (by decide)
  have h3 : iteratedDeriv 3 (fun y => F y ω) 0 = 0 := iter_even (hR.trans hRR) (he ω) (by decide)
  have h2 : iteratedDeriv 2 (fun y => F y ω) 0 = deriv (deriv fun y => F y ω) 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Finset.sum_range_succ, h1, h3, h2]; simp; ring

/-- the first derivative. -/
theorem der1 (q : Q) {R R' B : ℝ} (hR : 0 < R') (hRR : R' < R) {F : ℂ → s.Om → ℂ} (hF : ∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R))
    (hB : (s.prod (D1 W hW)).NB q (fun ω => F ((R' : ℂ) * dz ω) (fstO ω)) B) : s.NB q (fun ω => deriv (fun y => F y ω) 0) (2 * B / (R' * W q)) := by
  refine (((tay1 q hR hRR hF hB).1 1 one_ne_zero).congr fun ω => ?_).mono (by rw [pow_one])
  rw [iteratedDeriv_one]; simp

end one

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

/-! ## Part 2: a holomorphic function of several variables is twice differentiable -/

section two

/-- the remainder of order 2 for numbers. -/
theorem num2 {g : ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (Metric.ball 0 ρ)) (hB : ∀ y, ‖y‖ < ρ → ‖g y‖ ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) {y : ℂ} (hy : ‖y‖ ≤ θ * (ρ / 2)) :
    ‖g y - g 0 - deriv g 0 * y‖ ≤ 4 * θ ^ 2 * B := by
  set s : Sys Unit := SysPt Unit
  have hW : ∀ _ : Unit, (1 : ℝ) ≤ (fun _ => 1) () := fun _ => le_rfl
  have h1 : (s.prod (D1 (fun _ => 1) hW)).NB () (fun ω => g (((ρ / 2 : ℝ) : ℂ) * dz ω)) B := by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by rw [norm_zero]; exact hρ))
    refine (Sys.NB.of_reads () univ hB0 (fun ω ω' h => by rw [show ω = ω' from funext fun i => h i (Finset.mem_univ i)]) fun ω => ?_).mono (le_of_eq ?_)
    · refine hB _ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have := dz_le ω
      nlinarith [norm_nonneg (dz ω)]
    · have e1 : (s.prod (D1 (fun _ => 1) hW)).wt () univ = 1 := by
        have e2 : ∀ T : Finset Unit, (CoP.oneW (fun _ : Unit => (1 : ℝ)) hW).wt () T = 1 := fun T => by unfold CoP.oneW; simp
        exact (congrArg (fun z : ℝ => (1 : ℝ) * z) (e2 _)).trans (mul_one _)
      rw [e1, one_mul]
  have h2 := rem1 (s := s) (hW := hW) () (R := ρ) (R' := ρ / 2) (by linarith) (by linarith) (F := fun y _ => g y) (fun _ => hg) h1 hθ hθ1 hy two_ne_zero
  have h3 := h2.norm_le (fun i => i.elim)
  simp only [Finset.sum_range_succ, iteratedDeriv_one, div_one] at h3
  refine (le_of_eq (congrArg norm ?_)).trans h3
  simp; ring

/-- the derivative of a holomorphic function is holomorphic (several variables), direction by direction. -/
theorem fd_dir {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {Φ : (Fin n → ℂ) → ℂ} (hΦ : DifferentiableOn ℂ Φ U) (v : Fin n → ℂ) : DifferentiableOn ℂ (fun w => fderiv ℂ Φ w v) U := by
  have hv : 0 < 1 + ‖v‖ := by positivity
  have hloc : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ U ∧ ∀ w ∈ Metric.ball z r, ‖Φ w‖ ≤ ‖Φ z‖ + 1 := fun z hz => by
    have h1 : ContinuousAt Φ z := (hΦ.continuousOn).continuousAt (hU.mem_nhds hz)
    have h2 : ∀ᶠ w in 𝓝 z, ‖Φ w‖ < ‖Φ z‖ + 1 := h1.norm.eventually_lt continuousAt_const (by linarith)
    obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hU.mem_nhds hz) h2)
    exact ⟨r, hr, fun w hw => (h3 hw).1, fun w hw => (h3 hw).2.le⟩
  -- along a line
  have hline : ∀ w ∈ U, HasDerivAt (fun y : ℂ => Φ (w + y • v)) (fderiv ℂ Φ w v) 0 := fun w hw => by
    have h1 : HasFDerivAt Φ (fderiv ℂ Φ w) (w + (0 : ℂ) • v) := by rw [zero_smul, add_zero]; exact ((hΦ w hw).differentiableAt (hU.mem_nhds hw)).hasFDerivAt
    have h2 : HasDerivAt (fun y : ℂ => w + y • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
    exact h1.comp_hasDerivAt (0 : ℂ) h2
  refine osgood n U _ hU (fun z hz => ?_) fun z hz i => ?_
  · obtain ⟨r, hr, h1, h2⟩ := hloc z hz
    refine ⟨r / 2, by positivity, (‖Φ z‖ + 1) / (r / (2 * (1 + ‖v‖)) / 2), fun w hw => ?_⟩
    have hwU : w ∈ U := h1 (Metric.ball_subset_ball (by linarith) hw)
    rw [← (hline w hwU).deriv]
    have hin : ∀ y : ℂ, ‖y‖ < r / (2 * (1 + ‖v‖)) → w + y • v ∈ Metric.ball z r := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have h3 : ‖y • v‖ ≤ r / 2 := by
        rw [norm_smul]
        calc ‖y‖ * ‖v‖ ≤ r / (2 * (1 + ‖v‖)) * (1 + ‖v‖) := mul_le_mul hy.le (by linarith) (norm_nonneg _) (by positivity)
          _ = r / 2 := by field_simp
      calc ‖w + y • v - z‖ = ‖(w - z) + y • v‖ := by congr 1; abel
        _ ≤ ‖w - z‖ + ‖y • v‖ := norm_add_le _ _
        _ < r := by linarith
    have hR : 0 < r / (2 * (1 + ‖v‖)) := by positivity
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun y hy => h2 _ (hin y ?_)
    · refine DifferentiableOn.diffContOnCl_ball (U := Metric.ball 0 (r / (2 * (1 + ‖v‖)))) ?_ (Metric.closedBall_subset_ball (by linarith))
      refine (hΦ.mono h1).comp ?_ fun y hy => hin y (mem_ball_zero_iff.1 hy)
      exact ((differentiable_id.smul_const v).const_add w).differentiableOn
    · rw [mem_sphere_zero_iff_norm.1 hy]; linarith
  · obtain ⟨r, hr, h1, h2⟩ := hloc z hz
    set ρ : ℝ := r / (2 * (1 + ‖v‖)) with hρd
    have hρ : 0 < ρ := by positivity
    set e : ℂ → (Fin n → ℂ) := fun t => Function.update z i t with he
    have he1 : ∀ t : ℂ, ‖t - z i‖ < ρ → ∀ y : ℂ, ‖y‖ < ρ → e t + y • v ∈ Metric.ball z r := fun t ht y hy => by
      rw [Metric.mem_ball, dist_eq_norm]
      have h3 : ‖y • v‖ ≤ ρ * ‖v‖ := by rw [norm_smul]; exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
      have h4 : ‖e t - z‖ ≤ ρ := by
        refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun j => ?_
        rw [he, Pi.sub_apply]
        by_cases hj : j = i
        · subst hj; simpa using ht.le
        · simp [Function.update_of_ne hj, hρ.le]
      have h5 : ρ * (1 + ‖v‖) = r / 2 := by rw [hρd]; field_simp
      calc ‖e t + y • v - z‖ = ‖(e t - z) + y • v‖ := by congr 1; abel
        _ ≤ ‖e t - z‖ + ‖y • v‖ := norm_add_le _ _
        _ ≤ ρ + ρ * ‖v‖ := add_le_add h4 h3
        _ < r := by nlinarith
    have hed : Differentiable ℂ e := by
      refine differentiable_pi.2 fun j => ?_
      by_cases hj : j = i
      · subst hj; simp [he]
      · simp only [he, Function.update_of_ne hj]; exact differentiable_const _
    set V : Set ℂ := Metric.ball (z i) ρ with hV
    have heU : ∀ t ∈ V, e t ∈ U := fun t ht => by
      have := he1 t (by rw [← dist_eq_norm]; exact ht) 0 (by rw [norm_zero]; exact hρ)
      rw [zero_smul, add_zero] at this
      exact h1 this
    -- the difference quotients
    set a : ℕ → ℂ := fun m => ((ρ / 4 / (m + 1) : ℝ) : ℂ) with ha
    have ha0 : ∀ m, a m ≠ 0 := fun m => Complex.ofReal_ne_zero.2 (by positivity : (0 : ℝ) < ρ / 4 / (m + 1)).ne'
    have ha1 : ∀ m, ‖a m‖ = ρ / 4 / (m + 1) := fun m => by rw [ha]; simp only [Complex.norm_real]; exact Real.norm_of_nonneg (by positivity)
    have ha2 : ∀ m, ‖a m‖ ≤ ρ / 4 := fun m => by rw [ha1]; exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have hq : ∀ m, ∀ t ∈ V, ‖(Φ (e t + a m • v) - Φ (e t)) / a m - fderiv ℂ Φ (e t) v‖ ≤ 16 * (‖Φ z‖ + 1) / ρ ^ 2 * ‖a m‖ := fun m t ht => by
      have ht' : ‖t - z i‖ < ρ := by rw [← dist_eq_norm]; exact ht
      have h3 : DifferentiableOn ℂ (fun y : ℂ => Φ (e t + y • v)) (Metric.ball 0 ρ) := by
        refine (hΦ.mono h1).comp ?_ fun y hy => he1 t ht' y (mem_ball_zero_iff.1 hy)
        exact ((differentiable_id.smul_const v).const_add _).differentiableOn
      have h4 := num2 hρ h3 (fun y hy => h2 _ (he1 t ht' y hy)) (θ := 2 * ‖a m‖ / ρ) (by positivity) (by rw [div_le_iff₀ hρ]; linarith [ha2 m]) (y := a m) (le_of_eq (by field_simp))
      rw [(hline (e t) (heU t ht)).deriv, zero_smul, add_zero] at h4
      have h5 : (Φ (e t + a m • v) - Φ (e t)) / a m - fderiv ℂ Φ (e t) v = (Φ (e t + a m • v) - Φ (e t) - fderiv ℂ Φ (e t) v * a m) / a m := by field_simp [ha0 m]
      rw [h5, norm_div, div_le_iff₀ (norm_pos_iff.2 (ha0 m))]
      refine h4.trans (le_of_eq ?_)
      field_simp; ring
    have hT : TendstoLocallyUniformlyOn (fun m t => (Φ (e t + a m • v) - Φ (e t)) / a m) (fun t => fderiv ℂ Φ (e t) v) Filter.atTop V := by
      refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h3 : Filter.Tendsto (fun m : ℕ => 16 * (‖Φ z‖ + 1) / ρ ^ 2 * ‖a m‖) Filter.atTop (𝓝 0) := by
        have h4 : Filter.Tendsto (fun m : ℕ => ‖a m‖) Filter.atTop (𝓝 0) := by
          simp only [ha1]
          exact tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa using h4.const_mul (16 * (‖Φ z‖ + 1) / ρ ^ 2)
      filter_upwards [h3.eventually_lt_const hε] with m hm t ht
      rw [dist_comm, dist_eq_norm]
      exact (hq m t ht).trans_lt hm
    have hD := hT.differentiableOn (Filter.Eventually.of_forall fun m => ?_) Metric.isOpen_ball
    · exact (hD (z i) (Metric.mem_ball_self hρ)).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    · have h3 : ∀ y : ℂ, ‖y‖ < ρ → DifferentiableOn ℂ (fun t => Φ (e t + y • v)) V := fun y hy =>
        (hΦ.mono h1).comp ((hed.add_const _).differentiableOn) fun t ht => he1 t (by rw [← dist_eq_norm]; exact ht) y hy
      have h4 := h3 0 (by rw [norm_zero]; exact hρ)
      simp only [zero_smul, add_zero] at h4
      exact ((h3 (a m) ((ha2 m).trans_lt (by linarith))).sub h4).div_const _

theorem differentiableOn_clm_of_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set F} {f : F → E →L[ℂ] ℂ} (h : ∀ v, DifferentiableOn ℂ (fun w => f w v) U) :
    DifferentiableOn ℂ f U := by
  set b := Module.finBasis ℂ E with hb
  have e : ∀ w, f w = ∑ i, f w (b i) • (LinearMap.toContinuousLinearMap (b.coord i)) := fun w => by
    ext x
    calc f w x = f w (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum, ContinuousLinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]; rfl
  have h1 : DifferentiableOn ℂ (fun w => ∑ i, f w (b i) • (LinearMap.toContinuousLinearMap (b.coord i) : E →L[ℂ] ℂ)) U :=
    DifferentiableOn.fun_sum fun i _ => (h (b i)).smul_const _
  exact h1.congr fun w _ => e w

/-- **a holomorphic function on an open set of a finite dimensional space is twice differentiable.** -/
theorem fd_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {Φ : E → ℂ} (hΦ : DifferentiableOn ℂ Φ U) : DifferentiableOn ℂ (fderiv ℂ Φ) U := by
  refine differentiableOn_clm_of_apply fun v => ?_
  set φ : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (Module.finBasis ℂ E).equivFunL with hφ
  set U' : Set (Fin (Module.finrank ℂ E) → ℂ) := φ.symm ⁻¹' U
  have h1 : DifferentiableOn ℂ (Φ ∘ φ.symm) U' := hΦ.comp φ.symm.differentiable.differentiableOn fun y hy => hy
  have h2 := fd_dir (hU.preimage φ.symm.continuous) h1 (φ v)
  have h3 : DifferentiableOn ℂ (fun w => fderiv ℂ (Φ ∘ φ.symm) (φ w) (φ v)) U := h2.comp φ.differentiable.differentiableOn fun y hy => by
    show φ.symm (φ y) ∈ U
    rwa [φ.symm_apply_apply]
  refine h3.congr fun w hw => ?_
  have h4 := φ.symm.comp_right_fderiv (f := Φ) (x := φ w)
  rw [h4]
  simp

/-- symmetry of the second derivative. -/
theorem sd_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {Φ : E → ℂ} (hΦ : DifferentiableOn ℂ Φ U) {x : E} (hx : x ∈ U) (v w : E) :
    fderiv ℂ (fderiv ℂ Φ) x v w = fderiv ℂ (fderiv ℂ Φ) x w v := by
  refine second_derivative_symmetric_of_eventually (f := Φ) (f' := fderiv ℂ Φ) (x := x) ?_ ((fd_diff hU hΦ x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt v w
  filter_upwards [hU.mem_nhds hx] with y hy
  exact ((hΦ y hy).differentiableAt (hU.mem_nhds hy)).hasFDerivAt

/-- the iterated derivative of a function of two variables along two directions. -/
theorem sd_mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {Φ : E → ℂ} (hΦ : DifferentiableOn ℂ Φ U) (h0 : (0 : E) ∈ U) (v w : E) :
    deriv (fun t : ℂ => deriv (fun r : ℂ => Φ (r • v + t • w)) 0) 0 = fderiv ℂ (fderiv ℂ Φ) 0 w v := by
  have h1 : (fun t : ℂ => deriv (fun r : ℂ => Φ (r • v + t • w)) 0) =ᶠ[𝓝 0] fun t => fderiv ℂ Φ (t • w) v := by
    have h2 : ∀ᶠ t : ℂ in 𝓝 0, t • w ∈ U := by
      have h3 : ContinuousAt (fun t : ℂ => t • w) 0 := (continuous_id.smul continuous_const).continuousAt
      exact h3.preimage_mem_nhds (by rw [zero_smul]; exact hU.mem_nhds h0)
    filter_upwards [h2] with t ht
    have h3 : HasFDerivAt Φ (fderiv ℂ Φ (t • w)) ((0 : ℂ) • v + t • w) := by rw [zero_smul, zero_add]; exact ((hΦ _ ht).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
    have h4 : HasDerivAt (fun r : ℂ => r • v + t • w) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const (t • w)
    exact (h3.comp_hasDerivAt (0 : ℂ) h4).deriv
  rw [h1.deriv_eq]
  have h5 : HasFDerivAt (fderiv ℂ Φ) (fderiv ℂ (fderiv ℂ Φ) 0) ((0 : ℂ) • w) := by rw [zero_smul]; exact ((fd_diff hU hΦ 0 h0).differentiableAt (hU.mem_nhds h0)).hasFDerivAt
  have h6 : HasDerivAt (fun t : ℂ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  have h7 := h5.comp_hasDerivAt (0 : ℂ) h6
  have h8 := h7.clm_apply (hasDerivAt_const (0 : ℂ) v)
  simpa using h8.deriv

end two

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT)

/-! ## Part 3: a local function as a function of the data -/

section ctx
variable {M N : ℕ} [NeZero M]

/-- the hypotheses of `Extract` for one torus. -/
structure Cx [LamR] (p : Par M N) (k : MinC) (gM g cD : ℝ) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (B : ℝ) : Prop where
  f1 : MinF1 p.δ p.Mc gM k
  ho : MinHol p.δ p.Mc k
  hg : 0 < g
  hgM : g ≤ gM
  hgM1 : gM ≤ 1
  hcD : 0 < cD
  hcD2 : cD ≤ k.c₂
  hl : l ≤ N
  hc₀ : p.c₀ = k.c₀
  hd : 2 * k.M₁ ∣ M
  hx0 : 0 ≤ p.x₀
  hx : p.x₀ * 5 ^ (N - l) ≤ cD
  loc : Loc p g cD l f B

/-- the size of the data that give configurations with the bound `cD`. -/
def tt [LamR] (k : MinC) (cD : ℝ) : ℝ := cD / k.Cm

/-- small data (numbers). -/
structure Sm (N l : ℕ) (τ : ℝ) (ζ ζ' : Sc M l) (a : Bf M l) : Prop where
  z : ∀ y, ‖ζ y‖ ≤ τ * lu N l
  z' : ∀ y, ‖ζ' y‖ ≤ τ * lu N l
  a : ∀ b, ‖a b‖ ≤ τ * lu N l

/-- the local function as a function of the data. -/
def gq [LamR] (p : Par M N) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (q : Si (side M l)) (ζ ζ' : Sc M l) (a : Bf M l) : ℂ := f q (solv p.K l p.x₀ p.c₀ ζ ζ' a)

variable [LamR]
variable {p : Par M N} {k : MinC} {gM g cD : ℝ} {l : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

namespace Cx

variable (H : Cx p k gM g cD l f B)
include H

theorem tt_pos : 0 < tt k cD := div_pos H.hcD (zero_lt_one.trans_le k.Cm_le)
theorem tt_le : tt k cD ≤ k.c₂ := (div_le_self H.hcD.le k.Cm_le).trans H.hcD2
theorem tt_mul : k.Cm * tt k cD = cD := by unfold tt; have := zero_lt_one.trans_le k.Cm_le; field_simp
theorem hx' : p.x₀ * 5 ^ (N - l) ≤ k.c₂ := H.hx.trans H.hcD2
theorem cD_c₀ : cD ≤ k.c₀ / 2 := by
  have h1 := k.small.1
  have h2 : cD ≤ k.Cm * k.c₂ := H.hcD2.trans (le_mul_of_one_le_left k.c₂_pos.le k.Cm_le)
  linarith [k.c₀_pos]
theorem cD_c₀' : cD ≤ k.c₀ := H.cD_c₀.trans (by linarith [k.c₀_pos])
theorem gM_pos : 0 < gM := H.hg.trans_le H.hgM

theorem dbd {ζ ζ' : Sc M l} {a : Bf M l} {τ : ℝ} (h : Sm N l τ ζ ζ' a) : DBd N l (SysPt (Si (side M N))) (fun _ => ζ) (fun _ => ζ') (fun _ => a) τ :=
  ⟨fun _ => TaP.nb_pt _ (h.z _), fun _ => TaP.nb_pt _ (h.z' _), fun _ _ => TaP.nb_pt _ (h.a _)⟩

/-- the solution for small data. -/
theorem sol {ζ ζ' : Sc M l} {a : Bf M l} (h : Sm N l (tt k cD) ζ ζ' a) :
    Crit p.K l p.x₀ (solv p.K l p.x₀ p.c₀ ζ ζ' a) ζ ζ' a ∧ FBd N l (SysPt _) (fun _ => solv p.K l p.x₀ p.c₀ ζ ζ' a) cD ∧ (DReal ζ ζ' a → (solv p.K l p.x₀ p.c₀ ζ ζ' a).Real) := by
  obtain ⟨F, h1, h2, h3⟩ := (H.f1 M N l H.hd H.hl p.K p.x₀ H.hx0 H.hx').1 (SysPt _) (MiP.sysPt_H H.gM_pos.le) (fun _ => ζ) (fun _ => ζ') (fun _ => a) (tt k cD) H.tt_pos.le H.tt_le (H.dbd h)
  set o : (SysPt (Si (side M N))).Om := fun i => i.elim
  have h4 := TaP.fbd_pt h2 o
  rw [H.tt_mul] at h4
  rw [H.hc₀, TaP.solv_eq H.f1 H.hd H.hl p.K H.hx0 H.hx' (h1 o) (MiP.FBd.mono' h4 H.cD_c₀')]
  exact ⟨h1 o, h4, h3 o⟩

theorem critF {F : FF M N} {ζ ζ' : Sc M l} {a : Bf M l} (h : Crit p.K l p.x₀ F ζ ζ' a) : p.CritF l F := (datEq _ _ M N l H.hl p.K p.x₀ F ζ ζ' a h).2.2 l le_rfl H.hl

/-- the value at a configuration is the value at its data. -/
theorem val {F : FF M N} {ζ ζ' : Sc M l} {a : Bf M l} (h : Crit p.K l p.x₀ F ζ ζ' a) (hb : FBd N l (SysPt _) (fun _ => F) cD) (q : Si (side M l)) : gq p l f q ζ ζ' a = f q F := by
  unfold gq
  rw [H.hc₀, TaP.solv_eq H.f1 H.hd H.hl p.K H.hx0 H.hx' h (MiP.FBd.mono' hb H.cD_c₀')]

theorem val' {F : FF M N} (h : p.CritF l F) (hb : FBd N l (SysPt _) (fun _ => F) cD) (q : Si (side M l)) : f q F = gq p l f q (F.dat l p.x₀) (F.dat' l p.x₀) (Qb N l F.α) := (H.val h hb q).symm

/-- the zero configuration. -/
theorem crit0 : Crit p.K l p.x₀ (⟨0, 0, 0⟩ : FF M N) 0 0 0 := by
  have hz : Sm N l (tt k cD) (0 : Sc M l) 0 0 := ⟨fun _ => by simpa using mul_nonneg H.tt_pos.le MiP.lu_pos.le, fun _ => by simpa using mul_nonneg H.tt_pos.le MiP.lu_pos.le, fun _ => by simpa using mul_nonneg H.tt_pos.le MiP.lu_pos.le⟩
  obtain ⟨F, h1, h2, -⟩ := (H.f1 M N l H.hd H.hl p.K p.x₀ H.hx0 H.hx').1 (SysPt _) (MiP.sysPt_H H.gM_pos.le) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 le_rfl k.c₂_pos.le
    ⟨fun _ => TaP.nb_pt _ (by simp), fun _ => TaP.nb_pt _ (by simp), fun _ _ => TaP.nb_pt _ (by simp)⟩
  set o : (SysPt (Si (side M N))).Om := fun i => i.elim
  have e : F o = ⟨0, 0, 0⟩ := by
    have e1 : ∀ x, (F o).ψ x = 0 := fun x => norm_le_zero_iff.1 (((h2.ψ_le x).norm_le o).trans (by simp))
    have e2 : ∀ x, (F o).ψ' x = 0 := fun x => norm_le_zero_iff.1 (((h2.ψ'_le x).norm_le o).trans (by simp))
    have e3 : ∀ x, (F o).α x = 0 := fun x => norm_le_zero_iff.1 (((h2.α_le x).norm_le o).trans (by simp))
    exact FF.ext (funext e1) (funext e2) (funext e3)
  rw [← e]; exact h1 o

theorem fbd0 : FBd N l (SysPt _) (fun _ => (⟨0, 0, 0⟩ : FF M N)) cD := by
  have h0 := mul_nonneg H.hcD.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) (N - l))
  have h1 := mul_nonneg H.hcD.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 25) (N - l))
  exact ⟨fun x => TaP.nb_pt _ (by simpa using h0), fun x => TaP.nb_pt _ (by simpa using h0), fun x => TaP.nb_pt _ (by simpa [dif] using h1), fun x => TaP.nb_pt _ (by simpa [dif] using h1),
    fun x => TaP.nb_pt _ (by simpa using h0), fun x ν => TaP.nb_pt _ (by simpa using h1)⟩

theorem val0 (q : Si (side M l)) : f q ⟨0, 0, 0⟩ = gq p l f q 0 0 0 := (H.val H.crit0 H.fbd0 q).symm

/-- **the norm** of the function along families of data. -/
theorem nb {s : Sys (Si (side M N))} (hs : SysH N l g s) {ζ ζ' : s.Om → Sc M l} {a : s.Om → Bf M l} (hD : DBd N l s ζ ζ' a (tt k cD)) (x : Si (side M N)) :
    s.NB x (fun ω => gq p l f (prj N l x) (ζ ω) (ζ' ω) (a ω)) B := by
  obtain ⟨F, h1, h2, -⟩ := (H.f1 M N l H.hd H.hl p.K p.x₀ H.hx0 H.hx').1 s (CoP.sys_mono hs H.hgM) ζ ζ' a (tt k cD) H.tt_pos.le H.tt_le hD
  rw [H.tt_mul] at h2
  exact (H.loc.bd s hs F (fun ω => H.critF (h1 ω)) h2 x).congr fun ω => H.val (h1 ω) (TaP.fbd_pt h2 ω) _

theorem B_nn : 0 ≤ B := (H.nb (MiP.sysPt_H H.hg.le) (H.dbd (⟨fun _ => by simpa using mul_nonneg H.tt_pos.le MiP.lu_pos.le, fun _ => by simpa using mul_nonneg H.tt_pos.le MiP.lu_pos.le, fun _ => by simpa using mul_nonneg H.tt_pos.le MiP.lu_pos.le⟩ : Sm N l (tt k cD) (0 : Sc M l) 0 0)) 0).nonneg

/-- **holomorphy** along holomorphic data. -/
theorem hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Set E} (hV : IsOpen V) {ζ ζ' : E → Sc M l} {a : E → Bf M l} (h : ∀ e ∈ V, Sm N l (tt k cD) (ζ e) (ζ' e) (a e))
    (hz : ∀ y, DifferentiableOn ℂ (fun e => ζ e y) V) (hz' : ∀ y, DifferentiableOn ℂ (fun e => ζ' e y) V) (ha : ∀ b, DifferentiableOn ℂ (fun e => a e b) V) (q : Si (side M l)) :
    DifferentiableOn ℂ (fun e => gq p l f q (ζ e) (ζ' e) (a e)) V := by
  set φ : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (Module.finBasis ℂ E).equivFunL with hφ
  set V' : Set (Fin (Module.finrank ℂ E) → ℂ) := φ.symm ⁻¹' V with hV'
  have hVo : IsOpen V' := hV.preimage φ.symm.continuous
  have hd : DifferentiableOn ℂ (fun y => φ.symm y) V' := φ.symm.differentiable.differentiableOn
  set F : (Fin (Module.finrank ℂ E) → ℂ) → FF M N := fun y => solv p.K l p.x₀ p.c₀ (ζ (φ.symm y)) (ζ' (φ.symm y)) (a (φ.symm y)) with hF
  have hS := fun y (hy : y ∈ V') => H.sol (h (φ.symm y) hy)
  have h1 := H.ho M N l H.hd H.hl p.K p.x₀ H.hx0 H.hx' _ V' F (fun y => ζ (φ.symm y)) (fun y => ζ' (φ.symm y)) (fun y => a (φ.symm y)) hVo
    (fun y hy => ⟨(hS y hy).1, MiP.FBd.mono' (hS y hy).2.1 H.cD_c₀⟩)
    (fun y => ⟨(hz y).comp hd fun y hy => hy, (hz' y).comp hd fun y hy => hy⟩) (fun b => (ha b).comp hd fun y hy => hy)
  have h2 := H.loc.hol _ V' F hVo (fun y hy => ⟨H.critF (hS y hy).1, (hS y hy).2.1⟩) h1.1 h1.2 q
  have h3 : DifferentiableOn ℂ (fun e => f q (F (φ e))) V := h2.comp φ.differentiable.differentiableOn fun y hy => by
    show φ.symm (φ y) ∈ V
    rwa [φ.symm_apply_apply]
  refine h3.congr fun e _ => ?_
  show gq p l f q (ζ e) (ζ' e) (a e) = f q (solv p.K l p.x₀ p.c₀ (ζ (φ.symm (φ e))) (ζ' (φ.symm (φ e))) (a (φ.symm (φ e))))
  rw [φ.symm_apply_apply]; rfl

/-- invariance under real gauge functions. -/
theorem gaugeR {ζ ζ' : Sc M l} {a : Bf M l} (lam : Si (side M l) → ℝ) (h : Sm N l (tt k cD) ζ ζ' a)
    (h' : Sm N l (tt k cD) (fun y => Complex.exp (-Complex.I * lam y) * ζ y) (fun y => Complex.exp (Complex.I * lam y) * ζ' y) (fun b => a b + ((lu N l * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ) : ℂ))) (q : Si (side M l)) :
    gq p l f q (fun y => Complex.exp (-Complex.I * lam y) * ζ y) (fun y => Complex.exp (Complex.I * lam y) * ζ' y) (fun b => a b + ((lu N l * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ) : ℂ)) = gq p l f q ζ ζ' a := by
  obtain ⟨a1, a2, -⟩ := H.sol h
  obtain ⟨b1, b2, -⟩ := H.sol h'
  obtain ⟨c1, c2, -⟩ := datEq _ _ M N l H.hl p.K p.x₀ _ _ _ _ a1
  obtain ⟨d1, d2, -⟩ := datEq _ _ M N l H.hl p.K p.x₀ _ _ _ _ b1
  refine H.loc.gauge _ _ lam (H.critF a1) (H.critF b1) a2 b2 (fun y => ?_) (fun b => ?_) q
  · rw [c1, c2, d1, d2]; exact ⟨rfl, rfl⟩
  · rw [a1.avg, b1.avg]; rfl

/-- charge conjugation. -/
theorem conj {ζ ζ' : Sc M l} {a : Bf M l} (h : Sm N l (tt k cD) ζ ζ' a) (q : Si (side M l)) : gq p l f q ζ' ζ (-a) = gq p l f q ζ ζ' a := by
  obtain ⟨a1, a2, -⟩ := H.sol h
  rw [H.val (OnS.crit_conj H.hl a1) (OnS.fbd_conj a2)]
  exact H.loc.conj _ (H.critF a1) a2 q

/-- translations by one unit vector of the height `l`. -/
theorem trans {ζ ζ' : Sc M l} {a : Bf M l} (h : Sm N l (tt k cD) ζ ζ' a) (ν : Fin 3) (q : Si (side M l)) :
    gq p l f (q + ev _ ν) (fun y => ζ (y - ev _ ν)) (fun y => ζ' (y - ev _ ν)) (fun b => a (b.1 - ev _ ν, b.2)) = gq p l f q ζ ζ' a := by
  obtain ⟨a1, a2, -⟩ := H.sol h
  have e : OnS.wI (M := M) l l ν = ev _ ν := by show 5 ^ (l - l) • ev (side M l) ν = _; rw [Nat.sub_self, pow_zero, one_smul]
  have h1 := OnS.crit_sh (ν := ν) (h := l) le_rfl H.hl a1
  have h2 := H.loc.trans _ (OnS.wI (M := M) l l ν) (H.critF a1) a2 q
  rw [OnS.upv_wI le_rfl H.hl] at h2
  have h3 := H.val h1 (OnS.fbd_sh (OnS.wF N l ν) a2) (q + ev _ ν)
  rw [e] at h2 h3
  exact h3.trans h2

/-- reality. -/
theorem real {ζ ζ' : Sc M l} {a : Bf M l} (h : Sm N l (tt k cD) ζ ζ' a) (hr : DReal ζ ζ' a) (q : Si (side M l)) : (gq p l f q ζ ζ' a).im = 0 := by
  obtain ⟨a1, a2, a3⟩ := H.sol h
  exact H.loc.real _ (H.critF a1) a2 (a3 hr) q

end Cx

end ctx

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT)

/-! ## Part 4: the form of second order -/

section sd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- the second derivative at `0`. -/
def d2 (Φ : E → ℂ) : E →L[ℂ] E →L[ℂ] ℂ := fderiv ℂ (fderiv ℂ Φ) 0

theorem d2_inv {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {Φ Ψ : E → ℂ} (hΦ : DifferentiableOn ℂ Φ U) (T : E →L[ℂ] E) (hT : ∀ w ∈ U, T w ∈ U ∧ Φ (T w) = Ψ w) (v w : E) :
    d2 Φ (T v) (T w) = d2 Ψ v w := by
  have h1 : DifferentiableOn ℂ (fun w => Φ (T w)) U := hΦ.comp T.differentiable.differentiableOn fun w hw => (hT w hw).1
  have h2 := sd_mixed hU h1 h0 w v
  have h3 := sd_mixed hU hΦ h0 (T w) (T v)
  have h4 : (fun w => Φ (T w)) =ᶠ[𝓝 0] Ψ := by filter_upwards [hU.mem_nhds h0] with w hw; exact (hT w hw).2
  have h5 : fderiv ℂ (fderiv ℂ fun w => Φ (T w)) 0 = fderiv ℂ (fderiv ℂ Ψ) 0 := h4.fderiv.fderiv_eq
  show fderiv ℂ (fderiv ℂ Φ) 0 (T v) (T w) = fderiv ℂ (fderiv ℂ Ψ) 0 v w
  rw [← h5, ← h2, ← h3]
  congr 1; funext t; congr 1; funext r
  show Φ (r • T w + t • T v) = Φ (T (r • w + t • v))
  rw [map_add, map_smul, map_smul]

/-- the second derivative along a ray. -/
theorem d2_ray {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {Φ : E → ℂ} (hΦ : DifferentiableOn ℂ Φ U) (w : E) : deriv (deriv fun t : ℂ => Φ (t • w)) 0 = d2 Φ w w := by
  refine Eq.trans ?_ (sd_mixed hU hΦ h0 w w)
  congr 1; funext t
  have h1 := deriv_comp_add_const (fun t : ℂ => Φ (t • w)) t 0
  rw [zero_add] at h1
  rw [← h1]
  congr 1; funext r
  rw [add_smul]

/-- a function that is real on the real axis has a real derivative. -/
theorem der_real {h : ℂ → ℂ} (hr : ∀ᶠ t : ℝ in 𝓝 0, (h t).im = 0) : (deriv h 0).im = 0 := by
  by_cases hd : DifferentiableAt ℂ h 0
  · have h1 : HasDerivAt h (deriv h 0) ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_zero]; exact hd.hasDerivAt
    have h2 := h1.comp_ofReal
    have h3 : HasDerivAt (fun t : ℝ => (h t).im) (deriv h 0).im 0 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)
    have h4 : (fun t : ℝ => (h t).im) =ᶠ[𝓝 0] fun _ => 0 := hr
    exact h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h4)
  · rw [deriv_zero_of_not_differentiableAt hd]; rfl

end sd

section form
variable {M N : ℕ} [NeZero M]

/-- the function of the scalar data at the angles `0`. -/
def Ph [LamR] (p : Par M N) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (q : Si (side M l)) (w : Sc M l × Sc M l) : ℂ := gq p l f q w.1 w.2 0

/-- the form of second order: `v` for `ζ'`, `u` for `ζ`. -/
def Qf [LamR] (p : Par M N) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (q : Si (side M l)) (v u : Sc M l) : ℂ := d2 (Ph p l f q) (0, v) (u, 0)

/-- the unit at a site. -/
abbrev dl {l : ℕ} (x : Si (side M l)) : Sc M l := Pi.single x 1

variable [LamR]
variable {p : Par M N} {k : MinC} {gM g cD : ℝ} {l : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

theorem Qf_add_l (q : Si (side M l)) (v v' u : Sc M l) : Qf p l f q (v + v') u = Qf p l f q v u + Qf p l f q v' u := by
  unfold Qf; rw [show ((0 : Sc M l), v + v') = (0, v) + (0, v') by simp, map_add]; rfl
theorem Qf_smul_l (q : Si (side M l)) (c : ℂ) (v u : Sc M l) : Qf p l f q (c • v) u = c * Qf p l f q v u := by
  unfold Qf; rw [show ((0 : Sc M l), c • v) = c • (0, v) by simp, map_smul]; rfl
theorem Qf_add_r (q : Si (side M l)) (v u u' : Sc M l) : Qf p l f q v (u + u') = Qf p l f q v u + Qf p l f q v u' := by
  unfold Qf; rw [show (u + u', (0 : Sc M l)) = (u, 0) + (u', 0) by simp, map_add]
theorem Qf_smul_r (q : Si (side M l)) (c : ℂ) (v u : Sc M l) : Qf p l f q v (c • u) = c * Qf p l f q v u := by
  unfold Qf; rw [show (c • u, (0 : Sc M l)) = c • (u, 0) by simp, map_smul]; rfl

def QfL (p : Par M N) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (q : Si (side M l)) (u : Sc M l) : Sc M l →ₗ[ℂ] ℂ :=
  { toFun := fun v => Qf p l f q v u, map_add' := fun v v' => Qf_add_l q v v' u, map_smul' := fun c v => Qf_smul_l q c v u }
def QfR (p : Par M N) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (q : Si (side M l)) (v : Sc M l) : Sc M l →ₗ[ℂ] ℂ :=
  { toFun := fun u => Qf p l f q v u, map_add' := fun u u' => Qf_add_r q v u u', map_smul' := fun c u => Qf_smul_r q c v u }

theorem sc_sum (v : Sc M l) : v = ∑ x, v x • dl x := by
  funext y; rw [Finset.sum_apply]; simp [Pi.single_apply]

theorem Qf_sum_l (q : Si (side M l)) (v u : Sc M l) : Qf p l f q v u = ∑ x, v x * Qf p l f q (dl x) u := by
  have h := congrArg (QfL p l f q u) (sc_sum v)
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [map_smul]; rfl
theorem Qf_sum_r (q : Si (side M l)) (v u : Sc M l) : Qf p l f q v u = ∑ x, u x * Qf p l f q v (dl x) := by
  have h := congrArg (QfR p l f q v) (sc_sum u)
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [map_smul]; rfl

namespace Cx

variable (H : Cx p k gM g cD l f B)
include H

/-- the ball of the scalar data. -/
theorem rad : 0 < tt k cD * lu N l := mul_pos H.tt_pos MiP.lu_pos

theorem smB {w : Sc M l × Sc M l} (hw : w ∈ Metric.ball (0 : Sc M l × Sc M l) (tt k cD * lu N l)) : Sm N l (tt k cD) w.1 w.2 0 := by
  rw [mem_ball_zero_iff] at hw
  exact ⟨fun y => ((norm_le_pi_norm w.1 y).trans (norm_fst_le w)).trans hw.le, fun y => ((norm_le_pi_norm w.2 y).trans (norm_snd_le w)).trans hw.le, fun b => by simpa using H.rad.le⟩

theorem Ph_diff (q : Si (side M l)) : DifferentiableOn ℂ (Ph p l f q) (Metric.ball (0 : Sc M l × Sc M l) (tt k cD * lu N l)) :=
  H.hol Metric.isOpen_ball (ζ := fun w : Sc M l × Sc M l => w.1) (ζ' := fun w => w.2) (a := fun _ => 0) (fun w hw => H.smB hw)
    (fun y => by fun_prop) (fun y => by fun_prop) (fun b => differentiableOn_const _) q

theorem mem0 : (0 : Sc M l × Sc M l) ∈ Metric.ball (0 : Sc M l × Sc M l) (tt k cD * lu N l) := Metric.mem_ball_self H.rad

/-- the phase `π/2`. -/
theorem phase (q : Si (side M l)) {w : Sc M l × Sc M l} (hw : w ∈ Metric.ball (0 : Sc M l × Sc M l) (tt k cD * lu N l)) (θ : ℝ) :
    Ph p l f q (Complex.exp (-Complex.I * θ) • w.1, Complex.exp (Complex.I * θ) • w.2) = Ph p l f q w := by
  have e : (fun b : Bo (side M l) => (0 : Bf M l) b + ((lu N l * ((fun _ => θ) (b.1 + ev _ b.2) - (fun _ : Si (side M l) => θ) b.1) : ℝ) : ℂ)) = 0 := by funext b; simp
  have h1 := H.smB hw
  have h2 : Sm N l (tt k cD) (fun y => Complex.exp (-Complex.I * θ) * w.1 y) (fun y => Complex.exp (Complex.I * θ) * w.2 y) 0 :=
    ⟨fun y => by rw [norm_mul, CoP.nexp, one_mul]; exact h1.z y, fun y => by rw [norm_mul, CoP.nexp', one_mul]; exact h1.z' y, h1.a⟩
  have h3 := H.gaugeR (fun _ => θ) h1 (by rw [e]; exact h2) q
  rw [e] at h3
  exact h3

theorem d2_uu (q : Si (side M l)) (u u' : Sc M l) : d2 (Ph p l f q) (u, 0) (u', 0) = 0 := by
  set T : (Sc M l × Sc M l) →L[ℂ] (Sc M l × Sc M l) := ContinuousLinearMap.prodMap ((-Complex.I) • ContinuousLinearMap.id ℂ (Sc M l)) (Complex.I • ContinuousLinearMap.id ℂ (Sc M l)) with hT
  have e1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have e2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have h1 := d2_inv Metric.isOpen_ball H.mem0 (H.Ph_diff q) (Ψ := Ph p l f q) T (fun w hw => ⟨by
      rw [mem_ball_zero_iff] at hw ⊢
      refine lt_of_le_of_lt (le_of_eq ?_) hw
      show ‖((-Complex.I) • w.1, Complex.I • w.2)‖ = ‖w‖
      rw [Prod.norm_def, Prod.norm_def, norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, one_mul], by
      have h2 := H.phase q hw (Real.pi / 2)
      rw [e1, e2] at h2; exact h2⟩) (u, 0) (u', 0)
  have h3 : ∀ u : Sc M l, T (u, 0) = (-Complex.I) • ((u, 0) : Sc M l × Sc M l) := fun u => by rw [hT]; ext <;> simp
  rw [h3, h3, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have h4 : -Complex.I * (-Complex.I * d2 (Ph p l f q) (u, 0) (u', 0)) = -d2 (Ph p l f q) (u, 0) (u', 0) := by linear_combination d2 (Ph p l f q) (u, 0) (u', 0) * Complex.I_mul_I
  rw [h4] at h1
  exact neg_eq_self.1 h1

theorem d2_sw (q : Si (side M l)) (v w : Sc M l × Sc M l) : d2 (Ph p l f q) (v.2, v.1) (w.2, w.1) = d2 (Ph p l f q) v w := by
  set T : (Sc M l × Sc M l) →L[ℂ] (Sc M l × Sc M l) := (ContinuousLinearMap.snd ℂ (Sc M l) (Sc M l)).prod (ContinuousLinearMap.fst ℂ (Sc M l) (Sc M l)) with hT
  exact d2_inv Metric.isOpen_ball H.mem0 (H.Ph_diff q) (Ψ := Ph p l f q) T (fun w hw => ⟨by
      rw [mem_ball_zero_iff] at hw ⊢
      refine lt_of_le_of_lt (le_of_eq ?_) hw
      show ‖(w.2, w.1)‖ = ‖w‖
      rw [Prod.norm_def, Prod.norm_def, max_comm], by
      have h2 := H.conj (H.smB hw) q
      rw [neg_zero] at h2; exact h2⟩) v w

theorem d2_vv (q : Si (side M l)) (v v' : Sc M l) : d2 (Ph p l f q) (0, v) (0, v') = 0 := (H.d2_sw q (0, v) (0, v')).symm.trans (H.d2_uu q v v')

theorem d2_symm (q : Si (side M l)) (v w : Sc M l × Sc M l) : d2 (Ph p l f q) v w = d2 (Ph p l f q) w v := sd_symm Metric.isOpen_ball (H.Ph_diff q) H.mem0 v w

/-- the form is symmetric. -/
theorem Qf_symm (q : Si (side M l)) (v u : Sc M l) : Qf p l f q v u = Qf p l f q u v := by
  unfold Qf
  rw [← H.d2_sw q (0, v) (u, 0)]
  exact H.d2_symm q _ _

theorem d2_diag (q : Si (side M l)) (u v u' v' : Sc M l) : d2 (Ph p l f q) (u, v) (u', v') = Qf p l f q v u' + Qf p l f q v' u := by
  have e : ∀ u v : Sc M l, (u, v) = ((u, 0) : Sc M l × Sc M l) + (0, v) := fun u v => by simp
  rw [e u v, e u' v', map_add, map_add, _root_.add_apply, _root_.add_apply, H.d2_uu, H.d2_vv, H.d2_symm q (u, 0) (0, v')]
  unfold Qf; ring

theorem ray (q : Si (side M l)) (u v : Sc M l) : deriv (deriv fun t : ℂ => gq p l f q (fun y => t * u y) (fun y => t * v y) 0) 0 = 2 * Qf p l f q v u := by
  have h1 := d2_ray Metric.isOpen_ball H.mem0 (H.Ph_diff q) (u, v)
  rw [H.d2_diag] at h1
  rw [two_mul]; exact h1

theorem kq_eq (q x : Si (side M l)) : p.kq l f q x = Qf p l f q (dl x) (fun _ => 1) := by
  have h1 := sd_mixed Metric.isOpen_ball (H.Ph_diff q) H.mem0 ((fun _ => 1, 0) : Sc M l × Sc M l) (0, dl x)
  refine Eq.trans ?_ h1
  unfold Par.kq
  congr 1; funext t; congr 1; funext r
  show f q _ = f q _
  congr 2
  · funext y; simp
  · funext y; simp [Pi.single_apply]

theorem Qf_one (q : Si (side M l)) (v : Sc M l) : Qf p l f q v (fun _ => 1) = ∑ x, p.kq l f q x * v x := by
  rw [Qf_sum_l]; exact Finset.sum_congr rfl fun x _ => by rw [H.kq_eq, mul_comm]

theorem kq_real (q x : Si (side M l)) : (p.kq l f q x).im = 0 := by
  have h1 := sd_mixed Metric.isOpen_ball (H.Ph_diff q) H.mem0 ((fun _ => 1, fun _ => 1) : Sc M l × Sc M l) (dl x, dl x)
  have h2 : (deriv (fun t : ℂ => deriv (fun r : ℂ => Ph p l f q (r • ((fun _ => 1, fun _ => 1) : Sc M l × Sc M l) + t • (dl x, dl x))) 0) 0).im = 0 := by
    set v : Sc M l × Sc M l := (fun _ => 1, fun _ => 1)
    set w : Sc M l × Sc M l := (dl x, dl x)
    have hc : Continuous fun rt : ℝ × ℝ => ((rt.2 : ℂ) • v + (rt.1 : ℂ) • w) := by fun_prop
    have h3 : ∀ᶠ rt : ℝ × ℝ in 𝓝 0, ((rt.2 : ℂ) • v + (rt.1 : ℂ) • w) ∈ Metric.ball (0 : Sc M l × Sc M l) (tt k cD * lu N l) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds _ H.rad)
    have h4 : ∀ᶠ rt : ℝ × ℝ in 𝓝 0, (Ph p l f q ((rt.2 : ℂ) • v + (rt.1 : ℂ) • w)).im = 0 := by
      filter_upwards [h3] with rt hrt
      refine H.real (H.smB hrt) ⟨fun y => ?_, fun b => rfl⟩ q
      show (rt.2 : ℂ) * 1 + (rt.1 : ℂ) * dl x y = (starRingEnd ℂ) ((rt.2 : ℂ) * 1 + (rt.1 : ℂ) * dl x y)
      by_cases hy : y = x
      · subst hy; simp
      · simp [Pi.single_eq_of_ne hy]
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, nhds_prod_eq] at h4
    refine der_real ?_
    filter_upwards [h4.curry] with t ht
    exact der_real (h := fun r : ℂ => Ph p l f q (r • v + (t : ℂ) • w)) ht
  rw [h1] at h2
  have h5 :  fderiv ℂ (fderiv ℂ (Ph p l f q)) 0 (dl x, dl x) ((fun _ => 1, fun _ => 1) : Sc M l × Sc M l) = 2 * p.kq l f q x := by
    refine (H.d2_diag q (dl x) (dl x) (fun _ => 1) (fun _ => 1)).trans ?_
    rw [H.Qf_symm q (fun _ => 1) (dl x), H.kq_eq]; ring
  rw [h5] at h2
  simpa using h2

theorem kq_sh (q x : Si (side M l)) (ν : Fin 3) : p.kq l f (q + ev _ ν) (x + ev _ ν) = p.kq l f q x := by
  set S : Sc M l →ₗ[ℂ] Sc M l := { toFun := fun v y => v (y - ev _ ν), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } with hS
  set T : (Sc M l × Sc M l) →L[ℂ] (Sc M l × Sc M l) := ContinuousLinearMap.prodMap (LinearMap.toContinuousLinearMap S) (LinearMap.toContinuousLinearMap S) with hT
  have hn : ∀ v : Sc M l, ‖S v‖ ≤ ‖v‖ := fun v => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun y => norm_le_pi_norm v (y - ev _ ν)
  have h1 := d2_inv Metric.isOpen_ball H.mem0 (H.Ph_diff (q + ev _ ν)) (Ψ := Ph p l f q) T (fun w hw => ⟨by
      rw [mem_ball_zero_iff] at hw ⊢
      refine lt_of_le_of_lt ?_ hw
      show ‖(S w.1, S w.2)‖ ≤ ‖w‖
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le_max (hn _) (hn _), H.trans (H.smB hw) ν q⟩) (0, dl x) (fun _ => 1, 0)
  rw [H.kq_eq, H.kq_eq]
  have e1 : T (0, dl x) = (0, dl (x + ev _ ν)) := by
    refine Prod.ext rfl (funext fun y => ?_)
    show dl x (y - ev _ ν) = dl (x + ev _ ν) y
    simp only [Pi.single_apply, sub_eq_iff_eq_add]
  have e2 : T (fun _ => 1, 0) = (fun _ => 1, 0) := rfl
  rw [e1, e2] at h1
  exact h1

end Cx
end form

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT)

/-! ## Part 5: weights, the bound of the form of second order, extraction -/

section wts
variable {M N : ℕ} [NeZero M] {l : ℕ}

/-- the weight `exp(r φ)`. -/
def wgt (r : ℝ) (φ : Si (side M N) → ℕ) (y : Si (side M N)) : ℝ := Real.exp (r * (φ y : ℝ))

theorem wgt_ge {r : ℝ} (hr : 0 ≤ r) (φ : Si (side M N) → ℕ) (y : Si (side M N)) : 1 ≤ wgt r φ y := Real.one_le_exp (by positivity)
theorem wgt_pos (r : ℝ) (φ : Si (side M N) → ℕ) (y : Si (side M N)) : 0 < wgt r φ y := Real.exp_pos _
theorem wgt_lip {r : ℝ} (hr : 0 ≤ r) {φ : Si (side M N) → ℕ} (hφ : ∀ y y', φ y ≤ dT y y' + φ y') (y y' : Si (side M N)) : wgt r φ y ≤ Real.exp (r * (dT y y' : ℝ)) * wgt r φ y' := by
  unfold wgt
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hφ y y') hr)

/-- one more disc with a weight of the rate `g₂`. -/
theorem prod_H {s : Sys (Si (side M N))} {g₁ g₂ : ℝ} (hg₂ : 0 ≤ g₂) (hs : SysH N l g₁ s) {φ : Si (side M N) → ℕ} (hφ : ∀ y y', φ y ≤ dT y y' + φ y') :
    SysH N l (g₁ + g₂) (s.prod (D1 (wgt (g₂ * lu N l) φ) (wgt_ge (mul_nonneg hg₂ MiP.lu_pos.le) φ))) := by
  have h0 : 0 ≤ g₂ * lu N l := mul_nonneg hg₂ MiP.lu_pos.le
  have h1 := (prodNB s (D1 (wgt (g₂ * lu N l) φ) (wgt_ge h0 φ)) (0 : Si (side M N))).2.2.2.1 dT 1 1 (g₁ * (1 / 5 : ℝ) ^ (N - l)) (g₂ * lu N l) zero_le_one zero_le_one hs (D1_lip h0 (wgt_lip h0 hφ))
  rw [one_mul] at h1
  have e : (g₁ + g₂) * (1 / 5 : ℝ) ^ (N - l) = g₁ * (1 / 5 : ℝ) ^ (N - l) + g₂ * lu N l := by unfold MiP.lu; ring
  unfold SysH
  rw [e]; exact h1

/-- the distance from a fine site, less `m`. -/
def phiS (z : Si (side M N)) (m : ℕ) (y : Si (side M N)) : ℕ := dT y z - m
theorem phiS_lip (z : Si (side M N)) (m : ℕ) (y y' : Si (side M N)) : phiS z m y ≤ dT y y' + phiS z m y' := by
  have := MiP.dT_tri y y' z
  unfold phiS; omega

/-- the weight of a parameter that sits at the site `z` of the height `l`. -/
theorem phiS_in (hl : l ≤ N) {z : Si (side M l)} {y : Si (side M N)} (h : prj N l y = z) : phiS (MiP.lft hl z) (5 ^ (N - l)) y = 0 := by
  have := MiP.dT_fib hl (x := y) (x' := MiP.lft hl z) (by rw [MiP.prj_lft, h])
  unfold phiS; omega
theorem phiS_out (hl : l ≤ N) (z : Si (side M l)) (y : Si (side M N)) : (dT (prj N l y) z : ℝ) - 2 ≤ lu N l * (phiS (MiP.lft hl z) (5 ^ (N - l)) y : ℝ) := by
  have h1 := TaP.dT_prj_low hl y (MiP.lft hl z)
  rw [MiP.prj_lft] at h1
  have h2 : 5 ^ (N - l) * dT (prj N l y) z ≤ phiS (MiP.lft hl z) (5 ^ (N - l)) y + 2 * 5 ^ (N - l) := by unfold phiS; omega
  have h3 : (5 : ℝ) ^ (N - l) * (dT (prj N l y) z : ℝ) ≤ (phiS (MiP.lft hl z) (5 ^ (N - l)) y : ℝ) + 2 * 5 ^ (N - l) := by exact_mod_cast h2
  have h4 := MiP.lu_mul (N := N) (h := l)
  have h5 := mul_le_mul_of_nonneg_left h3 (MiP.lu_pos (N := N) (h := l)).le
  have h6 : lu N l * ((5 : ℝ) ^ (N - l) * (dT (prj N l y) z : ℝ)) = (dT (prj N l y) z : ℝ) := by rw [← mul_assoc, h4, one_mul]
  have h7 : lu N l * ((phiS (MiP.lft hl z) (5 ^ (N - l)) y : ℝ) + 2 * 5 ^ (N - l)) = lu N l * (phiS (MiP.lft hl z) (5 ^ (N - l)) y : ℝ) + 2 := by linear_combination 2 * h4
  linarith

theorem wS_out {r : ℝ} (hr : 0 ≤ r) (hl : l ≤ N) (z : Si (side M l)) (y : Si (side M N)) : 1 / wgt (r * lu N l) (phiS (MiP.lft hl z) (5 ^ (N - l))) y ≤ Real.exp (2 * r) * Real.exp (-r * (dT (prj N l y) z : ℝ)) := by
  unfold wgt
  rw [one_div, ← Real.exp_neg, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (phiS_out hl z y) hr
  nlinarith

theorem dl_NB {s : Sys (Si (side M N))} {r : ℝ} (hr : 0 ≤ r) (hl : l ≤ N) (z : Si (side M l)) (y : Si (side M N)) :
    s.NB y (fun _ => dl z (prj N l y)) (1 / wgt (r * lu N l) (phiS (MiP.lft hl z) (5 ^ (N - l))) y) := by
  refine (Sys.NB.const y _).mono ?_
  by_cases h : prj N l y = z
  · rw [h, show dl z z = 1 from Pi.single_eq_same _ _, norm_one, wgt, phiS_in hl h]; simp
  · rw [show dl z (prj N l y) = 0 from Pi.single_eq_of_ne h _, norm_zero]; exact div_nonneg zero_le_one (wgt_pos _ _ _).le

end wts

section bound
variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD : ℝ} {l : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

namespace Cx

variable (H : Cx p k gM g cD l f B)
include H

/-- **the form of second order in the norms**: `u` and `v` depend on the parameters; two discs. -/
theorem Qf_NB {s : Sys (Si (side M N))} {g₁ g₂ g₃ : ℝ} (hs : SysH N l g₁ s) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃) (hsum : g₁ + g₂ + g₃ ≤ g)
    {φ₁ φ₂ : Si (side M N) → ℕ} (hφ₁ : ∀ y y', φ₁ y ≤ dT y y' + φ₁ y') (hφ₂ : ∀ y y', φ₂ y ≤ dT y y' + φ₂ y') {u v : s.Om → Sc M l} {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hv : ∀ x, s.NB x (fun ω => v ω (prj N l x)) (b₁ * (1 / wgt (g₂ * lu N l) φ₁ x))) (hu : ∀ x, s.NB x (fun ω => u ω (prj N l x)) (b₂ * (1 / wgt (g₃ * lu N l) φ₂ x))) (x₀ : Si (side M N)) :
    s.NB x₀ (fun ω => Qf p l f (prj N l x₀) (v ω) (u ω)) (16 * B * b₁ * b₂ / (tt k cD * lu N l) ^ 2 * (1 / wgt (g₂ * lu N l) φ₁ x₀) * (1 / wgt (g₃ * lu N l) φ₂ x₀)) := by
  set T := tt k cD * lu N l with hT
  have hT0 : 0 < T := H.rad
  have hr₂ : 0 ≤ g₂ * lu N l := mul_nonneg hg₂ MiP.lu_pos.le
  have hr₃ : 0 ≤ g₃ * lu N l := mul_nonneg hg₃ MiP.lu_pos.le
  set W₁ := wgt (g₂ * lu N l) φ₁
  set W₂ := wgt (g₃ * lu N l) φ₂
  have hW₁ : ∀ y, 1 ≤ W₁ y := wgt_ge hr₂ φ₁
  have hW₂ : ∀ y, 1 ≤ W₂ y := wgt_ge hr₃ φ₂
  have hp₁ : ∀ y, 0 < W₁ y := fun y => zero_lt_one.trans_le (hW₁ y)
  have hp₂ : ∀ y, 0 < W₂ y := fun y => zero_lt_one.trans_le (hW₂ y)
  set s₁ := s.prod (D1 W₁ hW₁)
  have hs₁ : SysH N l (g₁ + g₂) s₁ := prod_H hg₂ hs hφ₁
  have hs₂ : SysH N l g (s₁.prod (D1 W₂ hW₂)) := CoP.sys_mono (prod_H hg₃ hs₁ hφ₂) hsum
  have hvn : ∀ ω y, ‖v ω y‖ ≤ b₁ := fun ω y => by
    obtain ⟨x, hx⟩ := MiP.fib_ne H.hl y
    have h1 := (hv x).norm_le ω
    rw [hx] at h1
    exact h1.trans (mul_le_of_le_one_right hb₁.le (by rw [div_le_one (hp₁ x)]; exact hW₁ x))
  have hun : ∀ ω y, ‖u ω y‖ ≤ b₂ := fun ω y => by
    obtain ⟨x, hx⟩ := MiP.fib_ne H.hl y
    have h1 := (hu x).norm_le ω
    rw [hx] at h1
    exact h1.trans (mul_le_of_le_one_right hb₂.le (by rw [div_le_one (hp₂ x)]; exact hW₂ x))
  set V0 := Metric.ball (0 : Sc M l × Sc M l) T
  have hin : ∀ ω (r t : ℂ), ‖r‖ < T / b₂ → ‖t‖ < T / b₁ → r • ((u ω, 0) : Sc M l × Sc M l) + t • ((0, v ω) : Sc M l × Sc M l) ∈ V0 := fun ω r t hr ht => by
    rw [mem_ball_zero_iff]
    have e : r • ((u ω, 0) : Sc M l × Sc M l) + t • ((0, v ω) : Sc M l × Sc M l) = (r • u ω, t • v ω) := by ext <;> simp
    rw [e, Prod.norm_def]
    refine max_lt ?_ ?_
    · refine (pi_norm_lt_iff hT0).2 fun y => ?_
      show ‖r • u ω y‖ < T
      rw [norm_smul]
      calc ‖r‖ * ‖u ω y‖ ≤ ‖r‖ * b₂ := mul_le_mul_of_nonneg_left (hun ω y) (norm_nonneg _)
        _ < T / b₂ * b₂ := mul_lt_mul_of_pos_right hr hb₂
        _ = T := by field_simp
    · refine (pi_norm_lt_iff hT0).2 fun y => ?_
      show ‖t • v ω y‖ < T
      rw [norm_smul]
      calc ‖t‖ * ‖v ω y‖ ≤ ‖t‖ * b₁ := mul_le_mul_of_nonneg_left (hvn ω y) (norm_nonneg _)
        _ < T / b₁ * b₁ := mul_lt_mul_of_pos_right ht hb₁
        _ = T := by field_simp
  set q := prj N l x₀ with hq
  -- the derivative in the direction of `u`
  have R₁ : 0 < T / b₁ / 2 := by positivity
  have R₂ : 0 < T / b₂ / 2 := by positivity
  have hdz : ∀ ω : s₁.Om, ‖((T / b₁ / 2 : ℝ) : ℂ) * dz ω‖ < T / b₁ := fun ω => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg R₁.le]
    have := dz_le ω
    have h1 : 0 < T / b₁ := by positivity
    nlinarith [norm_nonneg (dz ω)]
  have h1 : s₁.NB x₀ (fun ω => deriv (fun r : ℂ => Ph p l f q (r • ((u (fstO ω), 0) : Sc M l × Sc M l) + (((T / b₁ / 2 : ℝ) : ℂ) * dz ω) • ((0, v (fstO ω)) : Sc M l × Sc M l))) 0) (2 * B / (T / b₂ / 2 * W₂ x₀)) := by
    refine der1 (s := s₁) (W := W₂) (hW := hW₂) x₀ (R := T / b₂) R₂ (by linarith [R₂]) (F := fun r ω => Ph p l f q (r • ((u (fstO ω), 0) : Sc M l × Sc M l) + (((T / b₁ / 2 : ℝ) : ℂ) * dz ω) • ((0, v (fstO ω)) : Sc M l × Sc M l))) (fun ω => ?_) ?_
    · refine (H.Ph_diff q).comp ?_ fun r hr => hin (fstO ω) r _ (mem_ball_zero_iff.1 hr) (hdz ω)
      exact ((differentiable_id.smul_const _).add_const _).differentiableOn
    · refine (H.nb hs₂ (ζ := fun ω => fun y => ((T / b₂ / 2 : ℝ) : ℂ) * dz ω * u (fstO (fstO ω)) y) (ζ' := fun ω => fun y => ((T / b₁ / 2 : ℝ) : ℂ) * dz (fstO ω) * v (fstO (fstO ω)) y) (a := fun _ => 0) ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩ x₀).congr fun ω => ?_
      · refine (((dz_NB x).const_mul _).mul (NeP.fst_NB (NeP.fst_NB (hu x)))).mono ?_
        rw [Complex.norm_real, Real.norm_of_nonneg R₂.le]
        have := hp₂ x
        calc T / b₂ / 2 * W₂ x * (b₂ * (1 / W₂ x)) = T / 2 := by field_simp
          _ ≤ T := by linarith
      · refine (NeP.fst_NB (((dz_NB x).const_mul _).mul (NeP.fst_NB (hv x)))).mono ?_
        rw [Complex.norm_real, Real.norm_of_nonneg R₁.le]
        have := hp₁ x
        calc T / b₁ / 2 * W₁ x * (b₁ * (1 / W₁ x)) = T / 2 := by field_simp
          _ ≤ T := by linarith
      · exact (Sys.NB.const x 0).mono (by rw [norm_zero]; exact hT0.le)
      · show gq p l f q _ _ 0 = gq p l f q _ _ 0
        congr 1
        · funext y; simp
        · funext y; simp
  -- the derivative in the direction of `v`
  have h2 := der1 (s := s) (W := W₁) (hW := hW₁) x₀ (R := T / b₁) R₁ (by linarith [R₁]) (F := fun t ω => deriv (fun r : ℂ => Ph p l f q (r • ((u ω, 0) : Sc M l × Sc M l) + t • ((0, v ω) : Sc M l × Sc M l))) 0) (fun ω => ?_) h1
  · refine (h2.congr fun ω => ?_).mono (le_of_eq ?_)
    · exact (sd_mixed Metric.isOpen_ball (H.Ph_diff q) H.mem0 (u ω, 0) (0, v ω)).symm
    · have := hp₁ x₀; have := hp₂ x₀
      field_simp; ring
  · have h3 : DifferentiableOn ℂ (fun t : ℂ => fderiv ℂ (Ph p l f q) (t • ((0, v ω) : Sc M l × Sc M l)) (u ω, 0)) (Metric.ball 0 (T / b₁)) := by
      have h4 : DifferentiableOn ℂ (fun t : ℂ => fderiv ℂ (Ph p l f q) (t • ((0, v ω) : Sc M l × Sc M l))) (Metric.ball 0 (T / b₁)) := by
        refine (fd_diff Metric.isOpen_ball (H.Ph_diff q)).comp ((differentiable_id.smul_const _).differentiableOn) fun t ht => ?_
        have h5 := hin ω 0 t (by rw [norm_zero]; positivity) (mem_ball_zero_iff.1 ht)
        rw [zero_smul, zero_add] at h5; exact h5
      exact h4.clm_apply (differentiableOn_const _)
    refine h3.congr fun t ht => ?_
    have h5 := hin ω 0 t (by rw [norm_zero]; positivity) (mem_ball_zero_iff.1 ht)
    have h6 : HasFDerivAt (Ph p l f q) (fderiv ℂ (Ph p l f q) ((0 : ℂ) • ((u ω, 0) : Sc M l × Sc M l) + t • ((0, v ω) : Sc M l × Sc M l))) ((0 : ℂ) • ((u ω, 0) : Sc M l × Sc M l) + t • ((0, v ω) : Sc M l × Sc M l)) :=
      ((H.Ph_diff q _ h5).differentiableAt (Metric.isOpen_ball.mem_nhds h5)).hasFDerivAt
    have h7 : HasDerivAt (fun r : ℂ => r • ((u ω, 0) : Sc M l × Sc M l) + t • ((0, v ω) : Sc M l × Sc M l)) (u ω, 0) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ((u ω, 0) : Sc M l × Sc M l)).add_const (t • ((0, v ω) : Sc M l × Sc M l))
    have h8 := (h6.comp_hasDerivAt (0 : ℂ) h7).deriv
    rw [zero_smul, zero_add] at h8
    exact h8

/-- the constant of the coefficients. -/
theorem K_le (q x x' : Si (side M l)) : ‖Qf p l f q (dl x) (dl x')‖ ≤ 16 * B / (tt k cD * lu N l) ^ 2 * (Real.exp (2 * g) * Real.exp (-(g / 2) * (dT q x : ℝ)) * Real.exp (-(g / 2) * (dT q x' : ℝ))) := by
  obtain ⟨x₀, hx₀⟩ := MiP.fib_ne H.hl q
  have hg2 : 0 ≤ g / 2 := by linarith [H.hg]
  have h1 := H.Qf_NB (s := SysPt _) (g₁ := 0) (g₂ := g / 2) (g₃ := g / 2) (MiP.sysPt_H le_rfl) hg2 hg2 (by linarith) (phiS_lip (MiP.lft H.hl x) (5 ^ (N - l))) (phiS_lip (MiP.lft H.hl x') (5 ^ (N - l))) (u := fun _ => dl x') (v := fun _ => dl x) one_pos one_pos
    (fun y => (dl_NB hg2 H.hl x y).mono (by rw [one_mul])) (fun y => (dl_NB hg2 H.hl x' y).mono (by rw [one_mul])) x₀
  have h2 := h1.norm_le fun i => i.elim
  rw [hx₀] at h2
  refine h2.trans ?_
  have h3 := wS_out hg2 H.hl x x₀
  have h4 := wS_out hg2 H.hl x' x₀
  rw [hx₀] at h3 h4
  have h0 : 0 ≤ 16 * B / (tt k cD * lu N l) ^ 2 := by have := H.B_nn; positivity
  rw [mul_one, mul_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul h3 h4 (one_div_nonneg.2 (wgt_pos _ _ _).le) (by positivity)).trans (le_of_eq ?_)) h0
  rw [show 2 * g = 2 * (g / 2) + 2 * (g / 2) by ring, Real.exp_add]; ring

theorem kq_le (q x : Si (side M l)) : ‖p.kq l f q x‖ ≤ 16 * B / (tt k cD * lu N l) ^ 2 * (Real.exp (2 * g) * Real.exp (-g * (dT q x : ℝ))) := by
  obtain ⟨x₀, hx₀⟩ := MiP.fib_ne H.hl q
  have h1 := H.Qf_NB (s := SysPt _) (g₁ := 0) (g₂ := g) (g₃ := 0) (MiP.sysPt_H le_rfl) H.hg.le le_rfl (by linarith) (phiS_lip (MiP.lft H.hl x) (5 ^ (N - l))) (φ₂ := fun _ => 0) (fun _ _ => Nat.zero_le _) (u := fun _ => fun _ => 1) (v := fun _ => dl x) one_pos one_pos
    (fun y => (dl_NB H.hg.le H.hl x y).mono (by rw [one_mul])) (fun y => (Sys.NB.one y).mono (by simp [wgt])) x₀
  have h2 := h1.norm_le fun i => i.elim
  rw [hx₀] at h2
  rw [H.kq_eq]
  refine h2.trans ?_
  have h3 := wS_out H.hg.le H.hl x x₀
  rw [hx₀] at h3
  have h0 : 0 ≤ 16 * B / (tt k cD * lu N l) ^ 2 := by have := H.B_nn; positivity
  have h5 : (1 : ℝ) / wgt (0 * lu N l) (fun _ : Si (side M N) => 0) x₀ = 1 := by simp [wgt]
  rw [mul_one, mul_one, h5, mul_one]
  exact mul_le_mul_of_nonneg_left h3 h0

/-- a function on the lattice that is invariant under the unit translations is constant. -/
theorem kq_sum (x : Si (side M l)) : ∑ q, p.kq l f q x = p.aX l f := by
  have h1 : ∀ (x : Si (side M l)) ν, ∑ q, p.kq l f q (x + ev _ ν) = ∑ q, p.kq l f q x := fun x ν => by
    rw [← Equiv.sum_comp (Equiv.addRight (ev (side M l) ν))]
    exact Finset.sum_congr rfl fun q _ => H.kq_sh q x ν
  have h2 := CoP.walk (n := side M l) (f := fun x => (∑ q, p.kq l f q x).re) (q := 0) (r := dT x 0) (a := 0) le_rfl (fun y μ _ _ => by rw [h1]; simp) le_rfl
  have h3 := CoP.walk (n := side M l) (f := fun x => (∑ q, p.kq l f q x).im) (q := 0) (r := dT x 0) (a := 0) le_rfl (fun y μ _ _ => by rw [h1]; simp) le_rfl
  rw [mul_zero] at h2 h3
  exact Complex.ext (sub_eq_zero.1 (abs_nonpos_iff.1 h2)) (sub_eq_zero.1 (abs_nonpos_iff.1 h3))

theorem aX_le : ‖p.aX l f‖ ≤ 16 * Real.exp (2 * g) * ToP.Ssh g / tt k cD ^ 2 * B * 25 ^ (N - l) := by
  have h0 : 0 ≤ 16 * B / (tt k cD * lu N l) ^ 2 := by have := H.B_nn; positivity
  have h1 : ‖p.aX l f‖ ≤ ∑ q : Si (side M l), 16 * B / (tt k cD * lu N l) ^ 2 * (Real.exp (2 * g) * Real.exp (-g * (dT (0 : Si (side M l)) q : ℝ))) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => by rw [MiP.dT_comm]; exact H.kq_le q 0)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ToP.shell MiP.cubesT H.hg 0) (Real.exp_pos _).le) h0).trans (le_of_eq ?_))
  have h2 : (25 : ℝ) ^ (N - l) = 1 / lu N l ^ 2 := by rw [← MiP.lu_sq, one_div_pow, one_div_one_div]
  have := H.tt_pos; have := MiP.lu_pos (N := N) (h := l)
  rw [h2]; field_simp

end Cx
end bound

end

end IrP

/-- **Extraction** (6.11). -/
theorem extract [LamR] : Extract := by
  intro δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho g cD hg hggM hcD hcD2
  refine ⟨max 1 (16 * Real.exp (2 * g) * ToP.Ssh g / IrP.tt k cD ^ 2), le_max_left _ _, ?_⟩
  intro M N l _ hl p hpδ hpMc hc₀ hd hx0 hx f B hL
  subst hpδ; subst hpMc
  have H : IrP.Cx p k gM g cD l f B := ⟨f1, ho, hg, hggM, hgM1, hcD, hcD2, hl, hc₀, hd, hx0, hx, hL⟩
  have hB := H.B_nn
  refine ⟨H.aX_le.trans ?_, ?_, H.kq_sum, fun F _ _ => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) (by positivity)
  · unfold Par.aX; rw [Complex.im_sum]; exact Finset.sum_eq_zero fun q _ => H.kq_real q 0
  · unfold Par.irr
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := univ) (t := univ), Finset.mul_sum]
    have e : ∀ x, ∑ q, p.kq l f q x * (F.dat' l p.x₀ x * F.dat l p.x₀ x) = p.aX l f * (F.dat' l p.x₀ x * F.dat l p.x₀ x) := fun x => by rw [← Finset.sum_mul, H.kq_sum]
    rw [Finset.sum_congr rfl fun x _ => e x]; ring

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT)

/-! ## Part 6: the subtracted sum in the norms; complex gauge functions -/

section gau
variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD : ℝ} {l : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

theorem nexpC (w : ℂ) : ‖Complex.exp (-Complex.I * w)‖ ≤ Real.exp ‖w‖ := (Complex.norm_exp_le_exp_norm _).trans (le_of_eq (by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]))
theorem nexpC' (w : ℂ) : ‖Complex.exp (Complex.I * w)‖ ≤ Real.exp ‖w‖ := (Complex.norm_exp_le_exp_norm _).trans (le_of_eq (by rw [norm_mul, Complex.norm_I, one_mul]))

namespace Cx

variable (H : Cx p k gM g cD l f B)
include H

/-- the sum that is subtracted, in the norms, for every distance of the heights. -/
theorem sumZ {s : Sys (Si (side M N))} (hs : SysH N l g s) {Z Z' : s.Om → Sc M l} {c : ℝ} (hc : 0 < c) (hZ : ∀ x, s.NB x (fun ω => Z ω (prj N l x)) (c * lu N l)) (hZ' : ∀ x, s.NB x (fun ω => Z' ω (prj N l x)) (c * lu N l))
    (x₀ : Si (side M N)) : s.NB x₀ (fun ω => ∑ x, p.kq l f (prj N l x₀) x * (Z' ω x * Z ω x)) (16 * B * c ^ 2 / tt k cD ^ 2) := by
  have hlu := MiP.lu_pos (N := N) (h := l)
  have hb : 0 < c * lu N l * (c * lu N l) := by positivity
  have h1 := H.Qf_NB (g₁ := g) (g₂ := 0) (g₃ := 0) hs le_rfl le_rfl (by linarith) (φ₁ := fun _ => 0) (φ₂ := fun _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (u := fun _ => fun _ => 1) (v := fun ω x => Z' ω x * Z ω x) hb one_pos
    (fun x => ((hZ' x).mul (hZ x)).mono (by simp [wgt])) (fun y => (Sys.NB.one y).mono (by simp [wgt])) x₀
  refine (h1.congr fun ω => (H.Qf_one _ _).symm).mono (le_of_eq ?_)
  have := H.tt_pos
  simp only [wgt, Nat.cast_zero, mul_zero, Real.exp_zero, div_one, mul_one]
  field_simp

/-- **invariance under complex gauge functions** (identity theorem on the line `Re lam + s Im lam`). -/
theorem gaugeC {ζ ζ' : Sc M l} {a : Bf M l} (lam : Si (side M l) → ℂ) {Λ : ℝ} (hΛ : ∀ y, ‖lam y‖ ≤ Λ) (hd : ∀ b : Bo (side M l), ‖lam (b.1 + ev _ b.2) - lam b.1‖ ≤ tt k cD / 4)
    (hz : ∀ y, ‖ζ y‖ ≤ tt k cD * Real.exp (-(3 * Λ)) * lu N l) (hz' : ∀ y, ‖ζ' y‖ ≤ tt k cD * Real.exp (-(3 * Λ)) * lu N l) (ha : ∀ b, ‖a b‖ ≤ tt k cD / 4 * lu N l) (q : Si (side M l)) :
    gq p l f q (fun y => Complex.exp (-Complex.I * lam y) * ζ y) (fun y => Complex.exp (Complex.I * lam y) * ζ' y) (fun b => a b + (lu N l : ℂ) * (lam (b.1 + ev _ b.2) - lam b.1)) = gq p l f q ζ ζ' a := by
  have hlu := MiP.lu_pos (N := N) (h := l)
  have ht := H.tt_pos
  set mu : ℂ → Si (side M l) → ℂ := fun s y => ((lam y).re : ℂ) + s * ((lam y).im : ℂ) with hmu
  have hre : ∀ w : ℂ, ∀ s : ℂ, ‖s‖ < 2 → ‖(w.re : ℂ) + s * (w.im : ℂ)‖ ≤ 3 * ‖w‖ := fun w s hs => by
    have h1 : ‖(w.re : ℂ)‖ ≤ ‖w‖ := by rw [Complex.norm_real]; exact Complex.abs_re_le_norm w
    have h2 : ‖(w.im : ℂ)‖ ≤ ‖w‖ := by rw [Complex.norm_real]; exact Complex.abs_im_le_norm w
    calc _ ≤ ‖(w.re : ℂ)‖ + ‖s * (w.im : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖w‖ + 2 * ‖w‖ := add_le_add h1 (by rw [norm_mul]; exact mul_le_mul hs.le h2 (norm_nonneg _) (by norm_num))
      _ = 3 * ‖w‖ := by ring
  have hmu1 : ∀ s : ℂ, ‖s‖ < 2 → ∀ y, ‖mu s y‖ ≤ 3 * Λ := fun s hs y => (hre (lam y) s hs).trans (by linarith [hΛ y])
  have hmu2 : ∀ (s : ℂ) (b : Bo (side M l)), mu s (b.1 + ev _ b.2) - mu s b.1 = (((lam (b.1 + ev _ b.2) - lam b.1).re : ℝ) : ℂ) + s * (((lam (b.1 + ev _ b.2) - lam b.1).im : ℝ) : ℂ) := fun s b => by
    rw [hmu, Complex.sub_re, Complex.sub_im]; push_cast; ring
  set Hh : ℂ → ℂ := fun s => gq p l f q (fun y => Complex.exp (-Complex.I * mu s y) * ζ y) (fun y => Complex.exp (Complex.I * mu s y) * ζ' y) (fun b => a b + (lu N l : ℂ) * (mu s (b.1 + ev _ b.2) - mu s b.1)) with hHh
  have hSm : ∀ s ∈ Metric.ball (0 : ℂ) 2, Sm N l (tt k cD) (fun y => Complex.exp (-Complex.I * mu s y) * ζ y) (fun y => Complex.exp (Complex.I * mu s y) * ζ' y) (fun b => a b + (lu N l : ℂ) * (mu s (b.1 + ev _ b.2) - mu s b.1)) := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    have hee : Real.exp (3 * Λ) * (tt k cD * Real.exp (-(3 * Λ)) * lu N l) = tt k cD * lu N l := by rw [Real.exp_neg]; field_simp
    refine ⟨fun y => ?_, fun y => ?_, fun b => ?_⟩
    · rw [norm_mul, ← hee]
      exact mul_le_mul ((nexpC _).trans (Real.exp_le_exp.2 (hmu1 s hs y))) (hz y) (norm_nonneg _) (Real.exp_pos _).le
    · rw [norm_mul, ← hee]
      exact mul_le_mul ((nexpC' _).trans (Real.exp_le_exp.2 (hmu1 s hs y))) (hz' y) (norm_nonneg _) (Real.exp_pos _).le
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlu.le, hmu2]
      have h1 := mul_le_mul_of_nonneg_left ((hre _ s hs).trans (mul_le_mul_of_nonneg_left (hd b) (by norm_num : (0 : ℝ) ≤ 3))) hlu.le
      have h2 := ha b
      nlinarith
  have hD : DifferentiableOn ℂ Hh (Metric.ball 0 2) := by
    refine H.hol Metric.isOpen_ball hSm (fun y => ?_) (fun y => ?_) (fun b => ?_) q
    · exact Differentiable.differentiableOn (by simp only [hmu]; fun_prop)
    · exact Differentiable.differentiableOn (by simp only [hmu]; fun_prop)
    · exact Differentiable.differentiableOn (by simp only [hmu]; fun_prop)
  have hS0 : Sm N l (tt k cD) ζ ζ' a := by
    have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0)
    have h1 : tt k cD * Real.exp (-(3 * Λ)) * lu N l ≤ tt k cD * lu N l := by
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.2 (by linarith))) hlu.le
    exact ⟨fun y => (hz y).trans h1, fun y => (hz' y).trans h1, fun b => (ha b).trans (by nlinarith)⟩
  have hR : ∀ s : ℝ, |s| < 2 → Hh s = gq p l f q ζ ζ' a := fun s hs => by
    have hs' : (s : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hs
    set mr : Si (side M l) → ℝ := fun y => (lam y).re + s * (lam y).im with hmr
    have e1 : ∀ y, mu s y = (mr y : ℂ) := fun y => by rw [hmu, hmr]; push_cast; ring
    have h1 := hSm s hs'
    simp only [hHh]
    have e2 : (fun b : Bo (side M l) => a b + (lu N l : ℂ) * (mu s (b.1 + ev _ b.2) - mu s b.1)) = fun b => a b + ((lu N l * (mr (b.1 + ev _ b.2) - mr b.1) : ℝ) : ℂ) := by
      funext b; rw [e1, e1]; push_cast; ring
    rw [e2] at h1 ⊢
    simp only [e1] at h1 ⊢
    exact H.gaugeR mr hS0 h1 q
  have hA : AnalyticOnNhd ℂ Hh (Metric.ball 0 2) := hD.analyticOnNhd Metric.isOpen_ball
  have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Hh z = (fun _ => gq p l f q ζ ζ' a) z := by
    have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, Hh (s : ℂ) = gq p l f q ζ ζ' a := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 2))] with s hs
      exact hR s (by simpa using hs)
    have h2 : Filter.Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact Complex.ofReal_ne_zero.2 hs
    exact h2.frequently h1.frequently
  have hE := hA.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const) (convex_ball (0 : ℂ) 2).isPreconnected (Metric.mem_ball_self (by norm_num)) hfr
  have hI := hE (x := Complex.I) (by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num)
  have e3 : ∀ y, mu Complex.I y = lam y := fun y => by rw [hmu]; dsimp only; rw [mul_comm]; exact Complex.re_add_im _
  simp only [hHh, e3] at hI
  exact hI

end Cx
end gau

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open NewLeanP5 (dT cd)

/-! ## Part 7: the axial gauge at a site -/

section zsum

/-- the sum from `0` to `m`, with the sign for `m < 0`. -/
def zs (f : ℤ → ℂ) (m : ℤ) : ℂ := ∑ j ∈ Finset.Ico 0 m, f j - ∑ j ∈ Finset.Ico m 0, f j

theorem zs_zero (f : ℤ → ℂ) : zs f 0 = 0 := by simp [zs]
theorem zs_succ (f : ℤ → ℂ) (m : ℤ) : zs f (m + 1) = zs f m + f m := by
  unfold zs
  rcases le_or_gt 0 m with h | h
  · have e1 : Finset.Ico 0 (m + 1) = insert m (Finset.Ico 0 m) := by ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have e2 : Finset.Ico (m + 1) 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have e3 : Finset.Ico m 0 = ∅ := Finset.Ico_eq_empty (by omega)
    rw [e1, e2, e3, Finset.sum_insert (by simp)]; simp; ring
  · have e1 : Finset.Ico m 0 = insert m (Finset.Ico (m + 1) 0) := by ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have e2 : Finset.Ico 0 (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have e3 : Finset.Ico 0 m = ∅ := Finset.Ico_eq_empty (by omega)
    rw [e1, e2, e3, Finset.sum_insert (by simp)]; simp
theorem zs_sub (f g : ℤ → ℂ) (m : ℤ) : zs (fun j => f j - g j) m = zs f m - zs g m := by unfold zs; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
theorem zs_tele (F : ℤ → ℂ) (m : ℤ) : zs (fun j => F (j + 1) - F j) m = F m - F 0 := by
  induction m using Int.induction_on with
  | zero => rw [zs_zero, sub_self]
  | succ i ih => rw [zs_succ, ih]; ring
  | pred i ih =>
    have h := zs_succ (fun j => F (j + 1) - F j) (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring, ih] at h
    linear_combination -h

variable {Q : Type} {s : Sys Q} {x₁ : Q}

theorem zs_NB {f : s.Om → ℤ → ℂ} {m : ℤ} {D : ℕ} (hm : m.natAbs ≤ D) {C : ℝ} (hC : 0 ≤ C) (h : ∀ j : ℤ, j.natAbs ≤ D → s.NB x₁ (fun ω => f ω j) C) : s.NB x₁ (fun ω => zs (f ω) m) ((m.natAbs : ℝ) * C) := by
  have h1 : s.NB x₁ (fun ω => ∑ j ∈ Finset.Ico 0 m, f ω j) (∑ _j ∈ Finset.Ico 0 m, C) := Sys.NB.sum _ fun j hj => h j (by rw [Finset.mem_Ico] at hj; omega)
  have h2 : s.NB x₁ (fun ω => ∑ j ∈ Finset.Ico m 0, f ω j) (∑ _j ∈ Finset.Ico m 0, C) := Sys.NB.sum _ fun j hj => h j (by rw [Finset.mem_Ico] at hj; omega)
  refine (h1.sub h2).mono (le_of_eq ?_)
  rw [Finset.sum_const, Finset.sum_const, Int.card_Ico, Int.card_Ico, nsmul_eq_mul, nsmul_eq_mul, ← add_mul, ← Nat.cast_add]
  congr 2; omega

end zsum

section ax
variable {L : ℕ} [NeZero L]

/-- the site at the integer position `(a, b, c)` from `q`. -/
def po (q : Si L) (a b c : ℤ) : Si L := fun i => q i + ((![a, b, c] i : ℤ) : ZMod L)

theorem po_zero (q : Si L) : po q 0 0 0 = q := by funext i; fin_cases i <;> simp [po]
theorem po_e0 (q : Si L) (a b c : ℤ) : po q a b c + ev L 0 = po q (a + 1) b c := by
  funext i; fin_cases i <;> simp [po, HiggsIF.unitVec, add_assoc]
theorem po_e1 (q : Si L) (a b c : ℤ) : po q a b c + ev L 1 = po q a (b + 1) c := by
  funext i; fin_cases i <;> simp [po, HiggsIF.unitVec, add_assoc]
theorem po_e2 (q : Si L) (a b c : ℤ) : po q a b c + ev L 2 = po q a b (c + 1) := by
  funext i; fin_cases i <;> simp [po, HiggsIF.unitVec, add_assoc]

theorem po_dT (q : Si L) {a b c : ℤ} {D : ℕ} (ha : a.natAbs ≤ D) (hb : b.natAbs ≤ D) (hc : c.natAbs ≤ D) : dT (po q a b c) q ≤ D := by
  refine Finset.sup_le fun i _ => (MiP.cd_cast (![a, b, c] i) (by simp [po])).trans ?_
  fin_cases i <;> simpa

/-- the axial gauge function: minus the sum over the path from `q`, the coordinates one after the other. -/
def lz (A : Bo L → ℂ) (q : Si L) (a b c : ℤ) : ℂ := -(zs (fun j => A (po q j 0 0, 0)) a + zs (fun j => A (po q a j 0, 1)) b + zs (fun j => A (po q a b j, 2)) c)

theorem lz_zero (A : Bo L → ℂ) (q : Si L) : lz A q 0 0 0 = 0 := by simp [lz, zs_zero]

theorem lz2 (A : Bo L → ℂ) (q : Si L) (a b c : ℤ) : A (po q a b c, 2) + lz A q a b (c + 1) - lz A q a b c = 0 := by
  unfold lz; rw [zs_succ]; ring
theorem lz1 (A : Bo L → ℂ) (q : Si L) (a b c : ℤ) : A (po q a b c, 1) + lz A q a (b + 1) c - lz A q a b c = zs (fun j => -LeP.qq A (po q a b j) 1 2) c := by
  have h1 := zs_tele (fun j => A (po q a b j, 1)) c
  have h2 : zs (fun j => -LeP.qq A (po q a b j) 1 2) c = zs (fun j => A (po q a b (j + 1), 1) - A (po q a b j, 1)) c - (zs (fun j => A (po q a (b + 1) j, 2)) c - zs (fun j => A (po q a b j, 2)) c) := by
    rw [← zs_sub, ← zs_sub]; congr 1; funext j
    unfold LeP.qq; rw [po_e1, po_e2]; ring
  rw [h2, h1]; unfold lz; rw [zs_succ]; ring
theorem lz0 (A : Bo L → ℂ) (q : Si L) (a b c : ℤ) : A (po q a b c, 0) + lz A q (a + 1) b c - lz A q a b c = zs (fun j => -LeP.qq A (po q a j 0) 0 1) b + zs (fun j => -LeP.qq A (po q a b j) 0 2) c := by
  have h1 := zs_tele (fun j => A (po q a b j, 0)) c
  have h1' := zs_tele (fun j => A (po q a j 0, 0)) b
  have h2 : zs (fun j => -LeP.qq A (po q a b j) 0 2) c = zs (fun j => A (po q a b (j + 1), 0) - A (po q a b j, 0)) c - (zs (fun j => A (po q (a + 1) b j, 2)) c - zs (fun j => A (po q a b j, 2)) c) := by
    rw [← zs_sub, ← zs_sub]; congr 1; funext j
    unfold LeP.qq; rw [po_e0, po_e2]; ring
  have h2' : zs (fun j => -LeP.qq A (po q a j 0) 0 1) b = zs (fun j => A (po q a (j + 1) 0, 0) - A (po q a j 0, 0)) b - (zs (fun j => A (po q (a + 1) j 0, 1)) b - zs (fun j => A (po q a j 0, 1)) b) := by
    rw [← zs_sub, ← zs_sub]; congr 1; funext j
    unfold LeP.qq; rw [po_e0, po_e1]; ring
  rw [h2, h1, h2', h1']; unfold lz; rw [zs_succ]; ring

/-- the field in the axial gauge. -/
def wz (A : Bo L → ℂ) (Z : Si L → ℂ) (q : Si L) (a b c : ℤ) : ℂ := Complex.exp (-Complex.I * lz A q a b c) * Z (po q a b c)

theorem wz_step (A : Bo L → ℂ) (Z : Si L → ℂ) (q : Si L) {a b c a' b' c' : ℤ} (μ : Fin 3) (hp : po q a b c + ev L μ = po q a' b' c') (hl : A (po q a b c, μ) + lz A q a' b' c' - lz A q a b c = 0) :
    wz A Z q a' b' c' - wz A Z q a b c = Complex.exp (-Complex.I * lz A q a b c) * dif A Z (po q a b c, μ) := by
  unfold wz dif
  dsimp only
  rw [hp, mul_sub, ← mul_assoc, ← Complex.exp_add]
  congr 3
  linear_combination (-Complex.I) * hl

theorem wz_sum (A : Bo L → ℂ) (Z : Si L → ℂ) (q : Si L) (a b c : ℤ) : wz A Z q a b c - Z q =
    zs (fun j => Complex.exp (-Complex.I * lz A q a b j) * dif A Z (po q a b j, 2)) c + zs (fun j => Complex.exp (-Complex.I * lz A q a j 0) * dif A Z (po q a j 0, 1)) b +
      zs (fun j => Complex.exp (-Complex.I * lz A q j 0 0) * dif A Z (po q j 0 0, 0)) a := by
  have h2 : ∀ j, wz A Z q a b (j + 1) - wz A Z q a b j = Complex.exp (-Complex.I * lz A q a b j) * dif A Z (po q a b j, 2) := fun j => wz_step A Z q 2 (po_e2 q a b j) (lz2 A q a b j)
  have h1 : ∀ j, wz A Z q a (j + 1) 0 - wz A Z q a j 0 = Complex.exp (-Complex.I * lz A q a j 0) * dif A Z (po q a j 0, 1) := fun j => wz_step A Z q 1 (po_e1 q a j 0) (by rw [lz1, zs_zero])
  have h0 : ∀ j, wz A Z q (j + 1) 0 0 - wz A Z q j 0 0 = Complex.exp (-Complex.I * lz A q j 0 0) * dif A Z (po q j 0 0, 0) := fun j => wz_step A Z q 0 (po_e0 q j 0 0) (by rw [lz0, zs_zero, zs_zero, add_zero])
  simp only [← h2, ← h1, ← h0]
  rw [zs_tele (fun j => wz A Z q a b j), zs_tele (fun j => wz A Z q a j 0), zs_tele (fun j => wz A Z q j 0 0)]
  have e : wz A Z q 0 0 0 = Z q := by unfold wz; rw [lz_zero, po_zero]; simp
  rw [e]; ring

/-- the integer coordinates of a site from `q`. -/
def cz (q x : Si L) (i : Fin 3) : ℤ := (x i - q i).valMinAbs

theorem vma {m : ℤ} (h : 2 * m.natAbs < L) : ((m : ZMod L)).valMinAbs = m := by
  rw [ZMod.valMinAbs_spec]; exact ⟨rfl, by constructor <;> omega⟩

theorem cz_le {q x : Si L} {D : ℕ} (hD : 2 * D < L) (hx : dT x q ≤ D) (i : Fin 3) : (cz q x i).natAbs ≤ dT x q := by
  obtain ⟨m, hm, e⟩ := MiP.cd_ex (x i) (q i)
  have h1 := MiP.cd_le x q i
  unfold cz; rw [← hm, vma (by omega), e]; exact h1

theorem cz_po (q x : Si L) : po q (cz q x 0) (cz q x 1) (cz q x 2) = x := by
  funext i
  have h : ((cz q x i : ℤ) : ZMod L) = x i - q i := ZMod.coe_valMinAbs _
  fin_cases i <;> simp only [po] <;> simp at h ⊢ <;> rw [h] <;> ring

theorem cz_ev {q x : Si L} {D : ℕ} (hD : 2 * (D + 1) < L) (hx : dT x q ≤ D) (μ : Fin 3) (i : Fin 3) : cz q (x + ev L μ) i = cz q x i + if i = μ then 1 else 0 := by
  have h1 := (cz_le (D := D) (by omega) hx i).trans hx
  have h : ((cz q x i : ℤ) : ZMod L) = x i - q i := ZMod.coe_valMinAbs _
  have h2 : (x + ev L μ) i - q i = ((cz q x i + (if i = μ then 1 else 0) : ℤ) : ZMod L) := by
    have h3 : ev L μ i = if i = μ then 1 else 0 := by simp [HiggsIF.unitVec, Pi.single_apply]
    rw [Pi.add_apply, h3]; push_cast; rw [h]
    split_ifs <;> ring
  conv_lhs => unfold cz
  rw [h2]
  exact vma (by split_ifs <;> omega)

end ax

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open NewLeanP5 (dT cd)

/-! ## Part 8: the cut off gauge function in the norms at one point -/

section cut
variable {L : ℕ} [NeZero L] {Q : Type} {s : Sys Q} {x₁ : Q}

/-- the gauge function in the ball. -/
def l0 (A : Bo L → ℂ) (q x : Si L) : ℂ := lz A q (cz q x 0) (cz q x 1) (cz q x 2)
/-- the gauge function with the cut off. -/
def lc (R : ℕ) (A : Bo L → ℂ) (q x : Si L) : ℂ := (CoP.chi R q x : ℂ) * l0 A q x

theorem l0_NB {A : s.Om → Bo L → ℂ} {q : Si L} {D : ℕ} (hD : 2 * D < L) {α : ℝ} (hα : 0 ≤ α) (hA : ∀ b : Bo L, dT b.1 q ≤ D → s.NB x₁ (fun ω => A ω b) α) {x : Si L} (hx : dT x q ≤ D) :
    s.NB x₁ (fun ω => l0 (A ω) q x) (3 * (dT x q : ℝ) * α) := by
  have hc := cz_le hD hx
  have h0 : ∀ {j : ℤ}, j.natAbs ≤ dT x q → j.natAbs ≤ D := fun h => h.trans hx
  have hz : (0 : ℤ).natAbs ≤ D := by simp
  have h1 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => A ω (po q j 0 0, 0)) (hc 0) hα fun j hj => hA _ (po_dT q (h0 hj) hz hz)
  have h2 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => A ω (po q (cz q x 0) j 0, 1)) (hc 1) hα fun j hj => hA _ (po_dT q (h0 (hc 0)) (h0 hj) hz)
  have h3 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => A ω (po q (cz q x 0) (cz q x 1) j, 2)) (hc 2) hα fun j hj => hA _ (po_dT q (h0 (hc 0)) (h0 (hc 1)) (h0 hj))
  refine (((h1.add h2).add h3).neg.congr fun ω => rfl).mono ?_
  have e : ∀ i, ((cz q x i).natAbs : ℝ) * α ≤ (dT x q : ℝ) * α := fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) hα
  linarith [e 0, e 1, e 2]

theorem dT_step (q x : Si L) (μ : Fin 3) : dT (x + ev L μ) q ≤ dT x q + 1 ∧ dT x q ≤ dT (x + ev L μ) q + 1 := by
  have h1 := MiP.dT_tri x (x + ev L μ) q; have h2 := MiP.dT_ev1 x μ
  have h3 := MiP.dT_tri (x + ev L μ) x q; rw [MiP.dT_comm (x + ev L μ) x] at h3
  omega

/-- the angles in the gauge, in the ball. -/
theorem l0_d {A : s.Om → Bo L → ℂ} {q : Si L} {D : ℕ} (hD : 2 * (D + 1) < L) {K : ℝ} (hK : 0 ≤ K) (hA : ∀ p : Pl L, dT p.1 q ≤ D → s.NB x₁ (fun ω => cur (A ω) p) K) {x : Si L} (hx : dT x q ≤ D) (μ : Fin 3) :
    s.NB x₁ (fun ω => A ω (x, μ) + l0 (A ω) q (x + ev L μ) - l0 (A ω) q x) (2 * (dT x q : ℝ) * K) := by
  have hc := cz_le (by omega : 2 * D < L) hx
  have h0 : ∀ {j : ℤ}, j.natAbs ≤ dT x q → j.natAbs ≤ D := fun h => h.trans hx
  have hz : (0 : ℤ).natAbs ≤ D := by simp
  have hq : ∀ a b c : ℤ, a.natAbs ≤ D → b.natAbs ≤ D → c.natAbs ≤ D → ∀ μ ν, s.NB x₁ (fun ω => -LeP.qq (A ω) (po q a b c) μ ν) K := fun a b c ha hb hc μ ν =>
    (LeP.qq_NB hK (fun d => hA (po q a b c, d) (po_dT q ha hb hc)) μ ν).neg
  have e : ∀ i, ((cz q x i).natAbs : ℝ) * K ≤ (dT x q : ℝ) * K := fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) hK
  have hs := cz_ev hD hx
  have hK0 : 0 ≤ (dT x q : ℝ) * K := by positivity
  fin_cases μ
  · have h2 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => -LeP.qq (A ω) (po q (cz q x 0) j 0) 0 1) (hc 1) hK fun j hj => hq _ _ _ (h0 (hc 0)) (h0 hj) hz 0 1
    have h3 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => -LeP.qq (A ω) (po q (cz q x 0) (cz q x 1) j) 0 2) (hc 2) hK fun j hj => hq _ _ _ (h0 (hc 0)) (h0 (hc 1)) (h0 hj) 0 2
    refine ((h2.add h3).congr fun ω => ?_).mono (by linarith [e 1, e 2])
    rw [← lz0, cz_po]
    show A ω (x, 0) + l0 (A ω) q (x + ev L 0) - _ = _
    unfold l0; rw [hs 0, hs 0, hs 0]; simp
  · have h3 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => -LeP.qq (A ω) (po q (cz q x 0) (cz q x 1) j) 1 2) (hc 2) hK fun j hj => hq _ _ _ (h0 (hc 0)) (h0 (hc 1)) (h0 hj) 1 2
    refine (h3.congr fun ω => ?_).mono (by linarith [e 2])
    rw [← lz1, cz_po]
    show A ω (x, 1) + l0 (A ω) q (x + ev L 1) - _ = _
    unfold l0; rw [hs 1, hs 1, hs 1]; simp
  · refine ((Sys.NB.const x₁ (0 : ℂ)).congr fun ω => ?_).mono (by rw [norm_zero]; linarith)
    rw [← lz2 (A ω) q (cz q x 0) (cz q x 1) (cz q x 2), cz_po]
    show A ω (x, 2) + l0 (A ω) q (x + ev L 2) - _ = _
    unfold l0; rw [hs 2, hs 2, hs 2]; simp

theorem chi_ge {R : ℕ} (hR : 1 ≤ R) (q x : Si L) : 1 - (dT x q : ℝ) / R ≤ CoP.chi R q x := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  unfold CoP.chi
  refine le_max_of_le_right (le_min ?_ (by linarith))
  have : 0 ≤ (dT x q : ℝ) / R := by positivity
  linarith

/-- **the bound of the gauge function**. -/
theorem lc_NB {A : s.Om → Bo L → ℂ} {q : Si L} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R + 4 < L) {α : ℝ} (hα : 0 ≤ α) (hA : ∀ b : Bo L, dT b.1 q ≤ 2 * R → s.NB x₁ (fun ω => A ω b) α) (x : Si L) (hx : dT x q ≤ 2 * R) :
    s.NB x₁ (fun ω => lc R (A ω) q x) (6 * R * α) := by
  refine ((l0_NB (D := 2 * R) (by omega) hα hA hx).const_mul (CoP.chi R q x : ℂ)).mono ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (CoP.chi_nn _ _ _)]
  have h2 : (dT x q : ℝ) ≤ 2 * R := by exact_mod_cast hx
  refine (mul_le_of_le_one_left (by positivity) (CoP.chi_le _ _ _)).trans ?_
  nlinarith

theorem lc_out {R : ℕ} (hR : 1 ≤ R) (A : Bo L → ℂ) {q x : Si L} (hx : 2 * R ≤ dT x q) : lc R A q x = 0 := by unfold lc; rw [CoP.chi_out hR hx]; simp

/-- **the angles in the gauge with the cut off.** -/
theorem lc_d {A : s.Om → Bo L → ℂ} {q : Si L} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R + 4 < L) {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) (hA : ∀ b : Bo L, dT b.1 q ≤ 2 * R + 1 → s.NB x₁ (fun ω => A ω b) α)
    (hC : ∀ p : Pl L, dT p.1 q ≤ 2 * R → s.NB x₁ (fun ω => cur (A ω) p) K) {x : Si L} (hx : dT x q ≤ 2 * R) (μ : Fin 3) :
    s.NB x₁ (fun ω => A ω (x, μ) + (lc R (A ω) q (x + ev L μ) - lc R (A ω) q x)) ((dT x q : ℝ) / R * α + 2 * (dT x q : ℝ) * K + 1 / R * (3 * ((dT x q : ℝ) + 1) * α)) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨d1, d2⟩ := dT_step q x μ
  have h1 := (hA (x, μ) (by show dT x q ≤ _; omega)).const_mul ((1 - CoP.chi R q x : ℝ) : ℂ)
  have h2 := (l0_d (D := 2 * R) (by omega) hK hC hx μ).const_mul ((CoP.chi R q x : ℝ) : ℂ)
  have h3 := (l0_NB (D := 2 * R + 1) (by omega) hα hA (x := x + ev L μ) (by omega)).const_mul ((CoP.chi R q (x + ev L μ) - CoP.chi R q x : ℝ) : ℂ)
  rw [Complex.norm_real] at h1 h2 h3
  refine (((h1.add h2).add h3).congr fun ω => ?_).mono (add_le_add (add_le_add ?_ ?_) ?_)
  · unfold lc; push_cast; ring
  · refine mul_le_mul_of_nonneg_right ?_ hα
    rw [Real.norm_of_nonneg (by linarith [CoP.chi_le R q x])]; linarith [chi_ge hR q x]
  · rw [Real.norm_of_nonneg (CoP.chi_nn _ _ _)]
    exact mul_le_of_le_one_left (by positivity) (CoP.chi_le _ _ _)
  · refine mul_le_mul (CoP.chi_lip hR q _ _ d1 d2) ?_ (by positivity) (by positivity)
    have : (dT (x + ev L μ) q : ℝ) ≤ dT x q + 1 := by exact_mod_cast d1
    nlinarith

theorem lc_d_out {A : Bo L → ℂ} {q : Si L} {R : ℕ} (hR : 1 ≤ R) {x : Si L} (hx : 2 * R < dT x q) (μ : Fin 3) : A (x, μ) + (lc R A q (x + ev L μ) - lc R A q x) = A (x, μ) := by
  obtain ⟨d1, d2⟩ := dT_step q x μ
  rw [lc_out hR A (by omega), lc_out hR A (by omega)]; simp

/-- **the field in the gauge** is close to its value at the centre. -/
theorem lc_Z {A : s.Om → Bo L → ℂ} {Z : s.Om → Si L → ℂ} {q : Si L} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R + 4 < L) {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) (hA : ∀ b : Bo L, dT b.1 q ≤ 2 * R → s.NB x₁ (fun ω => A ω b) α)
    (hZ : ∀ b : Bo L, dT b.1 q ≤ 2 * R → s.NB x₁ (fun ω => dif (A ω) (Z ω) b) K) {x : Si L} (hx : dT x q ≤ R) :
    s.NB x₁ (fun ω => Complex.exp (-Complex.I * lc R (A ω) q x) * Z ω x - Z ω q) (3 * (dT x q : ℝ) * (Real.exp (3 * R * α) * K)) := by
  have hc := cz_le (by omega : 2 * R < L) hx
  have h0 : ∀ {j : ℤ}, j.natAbs ≤ dT x q → j.natAbs ≤ R := fun h => h.trans hx
  have hz : (0 : ℤ).natAbs ≤ R := by simp
  have hK' : 0 ≤ Real.exp (3 * R * α) * K := by positivity
  have hb : ∀ a b c : ℤ, a.natAbs ≤ R → b.natAbs ≤ R → c.natAbs ≤ R → ∀ μ, s.NB x₁ (fun ω => Complex.exp (-Complex.I * lz (A ω) q a b c) * dif (A ω) (Z ω) (po q a b c, μ)) (Real.exp (3 * R * α) * K) := fun a b c ha hb hc μ => by
    have h1 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => A ω (po q j 0 0, 0)) ha hα fun j hj => hA _ ((po_dT q hj hz hz).trans (by omega))
    have h2 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => A ω (po q a j 0, 1)) hb hα fun j hj => hA _ ((po_dT q ha hj hz).trans (by omega))
    have h3 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => A ω (po q a b j, 2)) hc hα fun j hj => hA _ ((po_dT q ha hb hj).trans (by omega))
    have h4 : s.NB x₁ (fun ω => lz (A ω) q a b c) (3 * R * α) := by
      refine (((h1.add h2).add h3).neg.congr fun ω => rfl).mono ?_
      have e : ∀ m : ℤ, m.natAbs ≤ R → (m.natAbs : ℝ) * α ≤ R * α := fun m hm => mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hα
      linarith [e a ha, e b hb, e c hc]
    exact (MiP.nimul h4).exp.mul (hZ _ ((po_dT q ha hb hc).trans (by omega)))
  have h3 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => Complex.exp (-Complex.I * lz (A ω) q (cz q x 0) (cz q x 1) j) * dif (A ω) (Z ω) (po q (cz q x 0) (cz q x 1) j, 2)) (hc 2) hK' fun j hj => hb _ _ _ (h0 (hc 0)) (h0 (hc 1)) (h0 hj) 2
  have h2 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => Complex.exp (-Complex.I * lz (A ω) q (cz q x 0) j 0) * dif (A ω) (Z ω) (po q (cz q x 0) j 0, 1)) (hc 1) hK' fun j hj => hb _ _ _ (h0 (hc 0)) (h0 hj) hz 1
  have h1 := zs_NB (s := s) (x₁ := x₁) (f := fun ω j => Complex.exp (-Complex.I * lz (A ω) q j 0 0) * dif (A ω) (Z ω) (po q j 0 0, 0)) (hc 0) hK' fun j hj => hb _ _ _ (h0 hj) hz hz 0
  refine (((h3.add h2).add h1).congr fun ω => ?_).mono ?_
  · rw [← wz_sum]
    unfold wz lc l0
    rw [CoP.chi_in hR hx, cz_po]; simp
  · have e : ∀ i, ((cz q x i).natAbs : ℝ) * (Real.exp (3 * R * α) * K) ≤ (dT x q : ℝ) * (Real.exp (3 * R * α) * K) := fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) hK'
    linarith [e 0, e 1, e 2]

/-- the gauge function is odd in the angles. -/
theorem lc_neg (R : ℕ) (A : Bo L → ℂ) (q x : Si L) : lc R (-A) q x = -lc R A q x := by
  have h : ∀ (f : ℤ → ℂ) m, zs (fun j => -f j) m = -zs f m := fun f m => by unfold zs; rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; ring
  unfold lc l0 lz
  simp only [Pi.neg_apply, h]; ring

end cut

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT cd)

/-! ## Part 9: the data of the height `l` of a configuration that is critical at the height `h` -/

section raw
variable {M N : ℕ} [NeZero M] {l h : ℕ} {s : Sys (Si (side M N))}

/-- the bounds of (6.10): `A` the angles in units of the height `l`, `ε = 5^(-(l-h))`. -/
structure Raw (N l : ℕ) (s : Sys (Si (side M N))) (A : s.Om → Bf M l) (Z Z' : s.Om → Sc M l) (C ε : ℝ) : Prop where
  z : ∀ x, s.NB x (fun ω => Z ω (prj N l x)) (C * ε * lu N l)
  z' : ∀ x, s.NB x (fun ω => Z' ω (prj N l x)) (C * ε * lu N l)
  a : ∀ x μ, s.NB x (fun ω => A ω (prj N l x, μ)) (C * ε)
  dz : ∀ x μ, s.NB x (fun ω => dif (A ω) (Z ω) (prj N l x, μ)) (C * ε ^ 2 * lu N l)
  dz' : ∀ x μ, s.NB x (fun ω => dif (-(A ω)) (Z' ω) (prj N l x, μ)) (C * ε ^ 2 * lu N l)
  cu : ∀ x (p : Pl (side M l)), p.1 = prj N l x → s.NB x (fun ω => cur (A ω) p) (C * ε ^ 2)

theorem lu_split (h1 : h ≤ l) (h2 : l ≤ N) : lu N h = lu N l * lu l h := by unfold MiP.lu; rw [← pow_add]; congr 1; omega

/-- the angles in units of the height `l`. -/
def an (l : ℕ) (F : FF M N) : Bf M l := fun b => (5 : ℂ) ^ (N - l) * Qb N l F.α b

theorem raw_of [LamR] {p : Par M N} {k : MinC} {g cD C₄ : ℝ} (hhl : h ≤ l) (hl : l ≤ N) (hx0 : 0 ≤ p.x₀) (hx : p.x₀ * 5 ^ (N - h) ≤ k.c₂) (hcD : 0 < cD) (hcD2 : cD ≤ k.c₀)
    (F4 : ∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ (K : GKer M N p.δ p.Mc) (x₀ : ℝ), 0 ≤ x₀ → x₀ * 5 ^ (N - h) ≤ k.c₂ →
      ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ (F : s.Om → FF M N) (Z Z' : s.Om → ∀ i, Sc M i) (c : ℝ), 0 ≤ c → c ≤ k.c₀ → (∀ ω, Crit K h x₀ (F ω) (Z ω h) (Z' ω h) (Qb N h (F ω).α)) → (∀ ω, Lev N h (F ω) (Z ω) (Z' ω)) → FBd N h s F c →
        ∀ i, h ≤ i → i ≤ N → ∀ (x : Si (side M N)) (μ : Fin 3),
          s.NB x (fun ω => Z ω i (prj N i x)) (C₄ * c * (1 / 5 : ℝ) ^ (N - h)) ∧ s.NB x (fun ω => Z' ω i (prj N i x)) (C₄ * c * (1 / 5 : ℝ) ^ (N - h)) ∧
          s.NB x (fun ω => dif (fun b => (5 : ℂ) ^ (N - i) * Qb N i (F ω).α b) (Z ω i) (prj N i x, μ)) (C₄ * c * (1 / 25 : ℝ) ^ (N - h) * 5 ^ (N - i)) ∧
          s.NB x (fun ω => dif (fun b => -((5 : ℂ) ^ (N - i) * Qb N i (F ω).α b)) (Z' ω i) (prj N i x, μ)) (C₄ * c * (1 / 25 : ℝ) ^ (N - h) * 5 ^ (N - i)) ∧
          s.NB x (fun ω => Qb N i (F ω).α (prj N i x, μ)) (C₄ * c * (1 / 5 : ℝ) ^ (N - h)) ∧
          ∀ p : Pl (side M i), p.1 = prj N i x → s.NB x (fun ω => cur (Qb N i (F ω).α) p) (C₄ * c * (1 / 25 : ℝ) ^ (N - h) * 5 ^ (N - i)))
    (hs : SysH N h g s) {F : s.Om → FF M N} (hF : ∀ ω, p.CritF h (F ω)) (hb : FBd N h s F cD) :
    Raw N l s (fun ω => an l (F ω)) (fun ω => (F ω).dat l p.x₀) (fun ω => (F ω).dat' l p.x₀) (C₄ * cD) (lu l h) := by
  have hhN : h ≤ N := hhl.trans hl
  have hC : ∀ ω i, h ≤ i → i ≤ N → Crit p.K i p.x₀ (F ω) ((F ω).dat i p.x₀) ((F ω).dat' i p.x₀) (Qb N i (F ω).α) := fun ω => (datEq _ _ M N h hhN p.K p.x₀ _ _ _ _ (hF ω)).2.2
  have hL : ∀ ω, Lev N h (F ω) (fun i => (F ω).dat i p.x₀) (fun i => (F ω).dat' i p.x₀) := fun ω =>
    ⟨fun i h1 h2 => (datEq _ _ M N (i + 1) h2 p.K p.x₀ _ _ _ _ (minF2 _ _ M N i h2 p.K p.x₀ _ _ _ _ (hC ω i h1 h2.le))).1,
     fun i h1 h2 => (datEq _ _ M N (i + 1) h2 p.K p.x₀ _ _ _ _ (minF2 _ _ M N i h2 p.K p.x₀ _ _ _ _ (hC ω i h1 h2.le))).2.1⟩
  have key := F4 M N h hhN p.K p.x₀ hx0 hx s hs F (fun ω i => (F ω).dat i p.x₀) (fun ω i => (F ω).dat' i p.x₀) cD hcD.le hcD2 (fun ω => hC ω h le_rfl hhN) hL hb l hhl hl
  have e1 : (1 / 5 : ℝ) ^ (N - h) = lu N l * lu l h := lu_split hhl hl
  have e0 : lu N l * (5 : ℝ) ^ (N - l) = 1 := MiP.lu_mul
  have e2 : (1 / 25 : ℝ) ^ (N - h) * 5 ^ (N - l) = lu l h ^ 2 * lu N l := by
    rw [MiP.lu_sq, lu_split hhl hl]
    linear_combination (lu N l * lu l h ^ 2) * e0
  have n5 : ‖(5 : ℂ) ^ (N - l)‖ = (5 : ℝ) ^ (N - l) := by rw [norm_pow]; norm_num
  refine ⟨fun x => (key x 0).1.mono (le_of_eq (by rw [e1]; ring)), fun x => (key x 0).2.1.mono (le_of_eq (by rw [e1]; ring)), fun x μ => ?_, fun x μ => ?_, fun x μ => ?_, fun x p hp => ?_⟩
  · refine ((key x μ).2.2.2.2.1.const_mul ((5 : ℂ) ^ (N - l))).mono (le_of_eq ?_)
    rw [n5, e1]; linear_combination (C₄ * cD * lu l h) * e0
  · exact (key x μ).2.2.1.mono (le_of_eq (by rw [mul_assoc _ ((1 / 25 : ℝ) ^ (N - h)), e2]; ring))
  · exact (key x μ).2.2.2.1.mono (le_of_eq (by rw [mul_assoc _ ((1 / 25 : ℝ) ^ (N - h)), e2]; ring))
  · refine (((key x 0).2.2.2.2.2 p hp).const_mul ((5 : ℂ) ^ (N - l))).congr (fun ω => by unfold cur an; ring) |>.mono (le_of_eq ?_)
    rw [n5, mul_assoc _ ((1 / 25 : ℝ) ^ (N - h)), e2]; linear_combination (C₄ * cD * lu l h ^ 2) * e0

end raw

/-! ## Part 10: the data in the gauge at the site `q` -/

section gdata
variable {M N : ℕ} [NeZero M] {l h : ℕ} {s : Sys (Si (side M N))} {A : s.Om → Bf M l} {Z Z' : s.Om → Sc M l} {C g : ℝ}

/-- the radius of the cut off. -/
def rR (l h : ℕ) : ℕ := 5 ^ (l - h) / 4

theorem rR_facts (hhl : h < l) : 1 ≤ rR l h ∧ 4 * rR l h ≤ 5 ^ (l - h) ∧ 5 ^ (l - h) ≤ 8 * rR l h ∧ 5 ≤ 5 ^ (l - h) := by
  have h1 : 5 ≤ 5 ^ (l - h) := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ (l - h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold rR; omega

theorem side_ge {M l h : ℕ} (hM : 2 ≤ M) (hhl : h ≤ l) : 2 * 5 ^ (l - h) ≤ side M l := by
  have h1 : ∀ i, side M i = M * 5 ^ i := by
    intro i; induction i with
    | zero => simp [side]
    | succ i ih => rw [side, ih, pow_succ]; ring
  rw [h1]
  exact Nat.mul_le_mul hM (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- the gauge function, the data in the gauge. -/
def la (l h : ℕ) (A : Bf M l) (q x : Si (side M l)) : ℂ := lc (rR l h) A q x
def zg (l h : ℕ) (A : Bf M l) (Z : Sc M l) (q : Si (side M l)) : Sc M l := fun x => Complex.exp (-Complex.I * la l h A q x) * Z x
def zg' (l h : ℕ) (A : Bf M l) (Z' : Sc M l) (q : Si (side M l)) : Sc M l := fun x => Complex.exp (Complex.I * la l h A q x) * Z' x
def ag (l h : ℕ) (A : Bf M l) (q : Si (side M l)) : Bf M l := fun b => A b + (la l h A q (b.1 + ev _ b.2) - la l h A q b.1)

/-- the constant. -/
def cG (C : ℝ) : ℝ := 400 * C * Real.exp (14 * C)

theorem zg'_eq (A : Bf M l) (Z' : Sc M l) (q : Si (side M l)) : zg' l h A Z' q = zg l h (-A) Z' q := by
  funext x; unfold zg zg' la; rw [lc_neg]; congr 2; ring

variable (H : Raw N l s A Z Z' C (lu l h)) (hC : 0 < C) (hhl : h < l) (hl : l ≤ N) (hM : 2 ≤ M) (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1)
include H hC hhl hl hM hs hg hg1

theorem ballm {q : Si (side M l)} {x₁ : Si (side M N)} (hx₁ : dT (prj N l x₁) q ≤ 2 * rR l h + 1) {y : Si (side M l)} (hy : dT y q ≤ 2 * rR l h + 1) {F : s.Om → ℂ} {B : ℝ} (hF : ∀ x, prj N l x = y → s.NB x F B) : s.NB x₁ F (9 * B) := by
  obtain ⟨r1, r2, r3, r4⟩ := rR_facts hhl
  have h1 := MiP.dT_prj hl x₁ (MiP.lft hl y)
  rw [MiP.prj_lft] at h1
  have h2 := MiP.dT_tri (prj N l x₁) q y
  rw [MiP.dT_comm q y] at h2
  have h3 : 5 ^ (N - h) = 5 ^ (N - l) * 5 ^ (l - h) := by rw [← pow_add]; congr 1; omega
  have h4 : 5 ^ (N - l) * (dT (prj N l x₁) y + 1) ≤ 5 ^ (N - l) * (2 * 5 ^ (l - h)) := Nat.mul_le_mul_left _ (by omega)
  have h5 : dT x₁ (MiP.lft hl y) ≤ 2 * 5 ^ (N - h) := by rw [h3]; nlinarith
  refine (MiP.mv hs hg hg1 2 h5 (hF _ (MiP.prj_lft hl y))).mono (le_of_eq (by norm_num))

theorem eps_facts : 0 < lu l h ∧ (rR l h : ℝ) * lu l h ≤ 1 / 4 ∧ 1 ≤ 8 * (rR l h : ℝ) * lu l h ∧ (1 : ℝ) ≤ rR l h ∧ 1 / (rR l h : ℝ) ≤ 8 * lu l h ∧ lu l h ≤ 1 / 5 := by
  obtain ⟨r1, r2, r3, r4⟩ := rR_facts hhl
  have e0 : lu l h * (5 : ℝ) ^ (l - h) = 1 := MiP.lu_mul
  have hp := MiP.lu_pos (N := l) (h := h)
  have r1' : (1 : ℝ) ≤ rR l h := by exact_mod_cast r1
  have r2' : 4 * (rR l h : ℝ) ≤ 5 ^ (l - h) := by exact_mod_cast r2
  have r3' : (5 : ℝ) ^ (l - h) ≤ 8 * rR l h := by exact_mod_cast r3
  have r4' : (5 : ℝ) ≤ 5 ^ (l - h) := by exact_mod_cast r4
  have h8 : 1 ≤ 8 * (rR l h : ℝ) * lu l h := by nlinarith
  refine ⟨hp, by nlinarith, h8, r1', ?_, by nlinarith⟩
  rw [div_le_iff₀ (by linarith)]; linarith

theorem Lside : 4 * rR l h + 4 < side M l := by
  obtain ⟨r1, r2, r3, r4⟩ := rR_facts hhl
  have := side_ge (l := l) (h := h) hM hhl.le
  omega

theorem cG_ge : 400 * C ≤ cG C := by
  unfold cG; exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

theorem Abl {q : Si (side M l)} {x₁ : Si (side M N)} (hx₁ : dT (prj N l x₁) q ≤ 2 * rR l h + 1) (b : Bo (side M l)) (hb : dT b.1 q ≤ 2 * rR l h + 1) : s.NB x₁ (fun ω => A ω b) (9 * C * lu l h) :=
  (ballm H hC hhl hl hM hs hg hg1 hx₁ hb (fun x hx => by have := H.a x b.2; rw [hx] at this; exact this)).mono (le_of_eq (by ring))

/-- the gauge function is bounded. -/
theorem la_NB {q : Si (side M l)} {x₁ : Si (side M N)} (hx₁ : dT (prj N l x₁) q ≤ 2 * rR l h + 1) (y : Si (side M l)) : s.NB x₁ (fun ω => la l h (A ω) q y) (14 * C) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eps_facts H hC hhl hl hM hs hg hg1
  by_cases hy : dT y q ≤ 2 * rR l h
  · refine (lc_NB (rR_facts hhl).1 (Lside H hC hhl hl hM hs hg hg1) (by positivity) (fun b hb => Abl H hC hhl hl hM hs hg hg1 hx₁ b (by omega)) y hy).mono ?_
    have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 54 * C)
    nlinarith
  · refine ((Sys.NB.const x₁ (0 : ℂ)).congr fun ω => ?_).mono (by rw [norm_zero]; positivity)
    exact lc_out (rR_facts hhl).1 _ (by omega)

theorem la_le (q : Si (side M l)) (ω : s.Om) (y : Si (side M l)) : ‖la l h (A ω) q y‖ ≤ 14 * C :=
  (la_NB H hC hhl hl hM hs hg hg1 (q := q) (x₁ := MiP.lft hl q) (by rw [MiP.prj_lft, MiP.dT_self]; omega) y).norm_le ω

/-- the scalar data in the gauge. -/
theorem zg_NB (q : Si (side M l)) (x : Si (side M N)) : s.NB x (fun ω => zg l h (A ω) (Z ω) q (prj N l x)) (cG C * lu l h * lu N l) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eps_facts H hC hhl hl hM hs hg hg1
  have hlu := MiP.lu_pos (N := N) (h := l)
  have hc := cG_ge H hC hhl hl hM hs hg hg1
  by_cases hy : dT (prj N l x) q ≤ 2 * rR l h
  · refine ((MiP.nimul (la_NB H hC hhl hl hM hs hg hg1 (q := q) (x₁ := x) (by omega) (prj N l x))).exp.mul (H.z x)).mono ?_
    have : 0 ≤ Real.exp (14 * C) * (C * lu l h * lu N l) := by positivity
    unfold cG; nlinarith
  · refine ((H.z x).congr fun ω => ?_).mono ?_
    · unfold zg la; rw [lc_out (rR_facts hhl).1 _ (by omega)]; simp
    · have : 0 ≤ lu l h * lu N l := by positivity
      nlinarith

/-- the angles in the gauge. -/
theorem ag_NB (q : Si (side M l)) (x : Si (side M N)) (μ : Fin 3) : s.NB x (fun ω => ag l h (A ω) q (prj N l x, μ)) (cG C * lu l h) ∧
    s.NB x (fun ω => ag l h (A ω) q (prj N l x, μ)) (cG C * (1 + (dT (prj N l x) q : ℝ)) * lu l h ^ 2) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eps_facts H hC hhl hl hM hs hg hg1
  have hc := cG_ge H hC hhl hl hM hs hg hg1
  set ε := lu l h
  set R : ℝ := (rR l h : ℝ) with hR
  set d : ℝ := (dT (prj N l x) q : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  by_cases hy : dT (prj N l x) q ≤ 2 * rR l h
  · have h1 := lc_d (s := s) (x₁ := x) (A := A) (rR_facts hhl).1 (Lside H hC hhl hl hM hs hg hg1) (α := 9 * C * ε) (K := 9 * C * ε ^ 2) (by positivity) (by positivity) (fun b hb => Abl H hC hhl hl hM hs hg hg1 (by omega) b hb)
      (fun p hp => (ballm H hC hhl hl hM hs hg hg1 (q := q) (x₁ := x) (by omega) (y := p.1) (by omega) (fun x' hx' => H.cu x' p hx'.symm)).mono (le_of_eq (by ring))) hy μ
    have hd2 : d ≤ 2 * R := by rw [hd, hR]; exact_mod_cast hy
    have hRp : 0 < R := by linarith
    have f1 : d / R ≤ 2 := by rw [div_le_iff₀ hRp]; exact hd2
    have f2 : d / R ≤ 8 * d * ε := by
      rw [div_eq_mul_one_div]
      calc d * (1 / R) ≤ d * (8 * ε) := mul_le_mul_of_nonneg_left e5 hd0
        _ = _ := by ring
    have f3 : 1 / R * (3 * (d + 1) * (9 * C * ε)) ≤ 81 * C * ε := by
      rw [one_div_mul_eq_div, div_le_iff₀ hRp]
      have : d + 1 ≤ 3 * R := by linarith
      have h9 : 0 ≤ C * ε := by positivity
      nlinarith
    have f4 : 1 / R * (3 * (d + 1) * (9 * C * ε)) ≤ 216 * C * (d + 1) * ε ^ 2 := by
      calc 1 / R * (3 * (d + 1) * (9 * C * ε)) ≤ 8 * ε * (3 * (d + 1) * (9 * C * ε)) := mul_le_mul_of_nonneg_right e5 (by positivity)
        _ = _ := by ring
    have h9 : 0 ≤ C * ε := by positivity
    have h10 : 0 ≤ C * ε ^ 2 := by positivity
    constructor
    · refine h1.mono ?_
      have g1 : d / R * (9 * C * ε) ≤ 18 * (C * ε) := by nlinarith
      have g2 : 2 * d * (9 * C * ε ^ 2) ≤ 9 * (C * ε) := by
        have : d * ε ≤ 1 / 2 := by nlinarith
        nlinarith
      nlinarith
    · refine h1.mono ?_
      have g1 : d / R * (9 * C * ε) ≤ 72 * (C * ε ^ 2) * d := by nlinarith
      have g3 : 400 * (C * ε ^ 2) * (1 + d) ≤ cG C * (1 + d) * ε ^ 2 := by
        have : 0 ≤ (1 + d) * ε ^ 2 := by positivity
        nlinarith
      nlinarith [mul_nonneg h10 hd0]
  · have h1 : s.NB x (fun ω => ag l h (A ω) q (prj N l x, μ)) (C * ε) := (H.a x μ).congr fun ω => lc_d_out (rR_facts hhl).1 (by omega) μ
    have h9 : 0 ≤ C * ε := by positivity
    refine ⟨h1.mono (by nlinarith), h1.mono ?_⟩
    have hd2 : 2 * R ≤ d := by rw [hd, hR]; exact_mod_cast (not_le.1 hy).le
    have g1 : 1 ≤ 4 * d * ε := by nlinarith
    have g3 : 400 * C * ((1 + d) * ε ^ 2) ≤ cG C * ((1 + d) * ε ^ 2) := mul_le_mul_of_nonneg_right hc (by positivity)
    have g4 : C * ε * 1 ≤ C * ε * (4 * d * ε) := mul_le_mul_of_nonneg_left g1 h9
    nlinarith [mul_nonneg (mul_nonneg hC.le (sq_nonneg ε)) hd0, mul_nonneg hC.le (sq_nonneg ε)]

theorem la_d (q : Si (side M l)) (ω : s.Om) (b : Bo (side M l)) : ‖la l h (A ω) q (b.1 + ev _ b.2) - la l h (A ω) q b.1‖ ≤ 2 * cG C * lu l h := by
  obtain ⟨x, hx⟩ := MiP.fib_ne hl b.1
  have h1 := (ag_NB H hC hhl hl hM hs hg hg1 q x b.2).1.norm_le ω
  have h2 := (H.a x b.2).norm_le ω
  rw [hx] at h1 h2
  have hc := cG_ge H hC hhl hl hM hs hg hg1
  have e : la l h (A ω) q (b.1 + ev _ b.2) - la l h (A ω) q b.1 = ag l h (A ω) q (b.1, b.2) - A ω (b.1, b.2) := by unfold ag; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have e1 := MiP.lu_pos (N := l) (h := h)
  nlinarith

/-- the scalar data in the gauge are close to the value at `q`. -/
theorem zg_d (x₀ : Si (side M N)) (y : Si (side M l)) : s.NB x₀ (fun ω => zg l h (A ω) (Z ω) (prj N l x₀) y - Z ω (prj N l x₀))
    (cG C * (1 + (dT (prj N l x₀) y : ℝ)) * lu l h ^ 2 * lu N l * Real.exp (g / 5 * (dT (prj N l x₀) y : ℝ))) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eps_facts H hC hhl hl hM hs hg hg1
  have hc := cG_ge H hC hhl hl hM hs hg hg1
  have hlu := MiP.lu_pos (N := N) (h := l)
  set q := prj N l x₀ with hq
  set ε := lu l h
  set R : ℝ := (rR l h : ℝ) with hR
  rw [MiP.dT_comm q y]
  set d : ℝ := (dT y q : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hE : 1 ≤ Real.exp (g / 5 * d) := Real.one_le_exp (by positivity)
  have hx₀ : dT (prj N l x₀) q ≤ 2 * rR l h + 1 := by rw [← hq, MiP.dT_self]; omega
  have hX : 1 ≤ Real.exp (14 * C) := Real.one_le_exp (by positivity)
  set X := Real.exp (14 * C) with hXd
  have hcg : cG C = 400 * C * X := rfl
  have hZq : s.NB x₀ (fun ω => Z ω q) (C * ε * lu N l) := H.z x₀
  -- the target
  have ht : ∀ V : ℝ, V ≤ 400 * C * X * ((1 + d) * (ε ^ 2 * lu N l)) → V ≤ cG C * (1 + d) * ε ^ 2 * lu N l * Real.exp (g / 5 * d) := fun V hV => by
    refine hV.trans ?_
    rw [hcg]
    have : 0 ≤ 400 * C * X * ((1 + d) * (ε ^ 2 * lu N l)) := by positivity
    calc _ ≤ 400 * C * X * ((1 + d) * (ε ^ 2 * lu N l)) * Real.exp (g / 5 * d) := le_mul_of_one_le_right this hE
      _ = _ := by ring
  have hP : 0 ≤ C * (ε ^ 2 * lu N l) := by positivity
  by_cases hy : dT y q ≤ rR l h
  · have h1 := lc_Z (s := s) (x₁ := x₀) (A := A) (Z := Z) (q := q) (rR_facts hhl).1 (Lside H hC hhl hl hM hs hg hg1) (α := 9 * C * ε) (K := 9 * C * ε ^ 2 * lu N l) (by positivity) (by positivity) (fun b hb => Abl H hC hhl hl hM hs hg hg1 hx₀ b (by omega))
      (fun b hb => (ballm H hC hhl hl hM hs hg hg1 hx₀ (y := b.1) (by omega) (fun x' hx' => by have := H.dz x' b.2; rw [hx'] at this; exact this)).mono (le_of_eq (by ring))) hy
    refine h1.mono (ht _ ?_)
    have f1 : Real.exp (3 * R * (9 * C * ε)) ≤ X := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left e2 hC.le])
    calc 3 * d * (Real.exp (3 * R * (9 * C * ε)) * (9 * C * ε ^ 2 * lu N l)) ≤ 3 * d * (X * (9 * C * ε ^ 2 * lu N l)) := by gcongr
      _ = 27 * (C * (ε ^ 2 * lu N l)) * X * d := by ring
      _ ≤ 400 * (C * (ε ^ 2 * lu N l)) * X * (1 + d) := by gcongr <;> linarith
      _ = _ := by ring
  · have hd2 : R ≤ d := by rw [hd, hR]; exact_mod_cast (not_le.1 hy).le
    have g1 : 1 ≤ 8 * d * ε := by nlinarith
    have g2 : C * ε * lu N l ≤ 8 * d * (C * (ε ^ 2 * lu N l)) := by
      calc C * ε * lu N l = C * ε * lu N l * 1 := (mul_one _).symm
        _ ≤ C * ε * lu N l * (8 * d * ε) := mul_le_mul_of_nonneg_left g1 (by positivity)
        _ = _ := by ring
    by_cases hy2 : dT y q ≤ 2 * rR l h
    · have h1 : s.NB x₀ (fun ω => zg l h (A ω) (Z ω) q y) (X * (9 * (C * ε * lu N l))) := (MiP.nimul (la_NB H hC hhl hl hM hs hg hg1 hx₀ y)).exp.mul
        (ballm H hC hhl hl hM hs hg hg1 hx₀ (y := y) (by omega) (fun x' hx' => by have := H.z x'; rw [hx'] at this; exact this))
      refine (h1.sub hZq).mono (ht _ ?_)
      calc X * (9 * (C * ε * lu N l)) + C * ε * lu N l ≤ X * (9 * (C * ε * lu N l)) + X * (C * ε * lu N l) := by
            have : 0 ≤ C * ε * lu N l := by positivity
            nlinarith
        _ = 10 * X * (C * ε * lu N l) := by ring
        _ ≤ 10 * X * (8 * d * (C * (ε ^ 2 * lu N l))) := mul_le_mul_of_nonneg_left g2 (by positivity)
        _ = 80 * (C * (ε ^ 2 * lu N l)) * X * d := by ring
        _ ≤ 400 * (C * (ε ^ 2 * lu N l)) * X * (1 + d) := by gcongr <;> linarith
        _ = _ := by ring
    · have h2 := (H.z (MiP.lft hl y)).move hs x₀ (MiP.lft hl y) zero_le_one
      rw [MiP.prj_lft] at h2
      have h3 : Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x₀ (MiP.lft hl y) : ℝ)) ≤ 3 * Real.exp (g / 5 * d) := by
        have h4 := MiP.dT_prj hl x₀ (MiP.lft hl y)
        rw [MiP.prj_lft, ← hq, MiP.dT_comm q y] at h4
        have h5 : (dT x₀ (MiP.lft hl y) : ℝ) ≤ 5 ^ (N - l) * (d + 1) := by
          have : dT x₀ (MiP.lft hl y) ≤ 5 ^ (N - l) * (dT y q + 1) := by omega
          rw [hd]; exact_mod_cast this
        have h6 : (1 / 5 : ℝ) ^ (N - h) = lu N l * ε := lu_split hhl.le hl
        have h7 : lu N l * (5 : ℝ) ^ (N - l) = 1 := MiP.lu_mul
        have h8 : g * (1 / 5 : ℝ) ^ (N - h) * (dT x₀ (MiP.lft hl y) : ℝ) ≤ 1 + g / 5 * d := by
          calc g * (1 / 5 : ℝ) ^ (N - h) * (dT x₀ (MiP.lft hl y) : ℝ) ≤ g * (1 / 5 : ℝ) ^ (N - h) * (5 ^ (N - l) * (d + 1)) := mul_le_mul_of_nonneg_left h5 (by positivity)
            _ = g * ε * (d + 1) := by rw [h6]; linear_combination (g * ε * (d + 1)) * h7
            _ ≤ g * (1 / 5) * (d + 1) := by gcongr
            _ ≤ 1 + g / 5 * d := by nlinarith
        refine (Real.exp_le_exp.2 h8).trans ?_
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right MiP.exp1_le (Real.exp_pos _).le
      have h9 : s.NB x₀ (fun ω => zg l h (A ω) (Z ω) q y) (3 * Real.exp (g / 5 * d) * (C * ε * lu N l)) := by
        refine (h2.congr fun ω => ?_).mono ?_
        · unfold zg la; rw [lc_out (rR_facts hhl).1 _ (by omega)]; simp
        · rw [one_mul]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
      refine (h9.sub hZq).mono ?_
      set E := Real.exp (g / 5 * d)
      have h0 : 0 ≤ C * ε * lu N l := by positivity
      calc 3 * E * (C * ε * lu N l) + C * ε * lu N l ≤ 4 * E * (C * ε * lu N l) := by nlinarith
        _ ≤ 4 * E * (8 * d * (C * (ε ^ 2 * lu N l))) := mul_le_mul_of_nonneg_left g2 (by positivity)
        _ = 32 * E * (C * (ε ^ 2 * lu N l)) * d := by ring
        _ ≤ 400 * E * (C * (ε ^ 2 * lu N l)) * (1 + d) := by gcongr <;> linarith
        _ = 400 * C * ((1 + d) * ε ^ 2 * lu N l * E) := by ring
        _ ≤ cG C * ((1 + d) * ε ^ 2 * lu N l * E) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

end gdata

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT cd)

/-! ## Part 11: the form of second order minus the subtracted sum -/

theorem poly_exp {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (d : ℕ) : (1 + (d : ℝ)) * Real.exp (g / 5 * d) * Real.exp (-(g / 2) * d) ≤ 10 / g * Real.exp (-(g / 5) * d) := by
  have h1 := Real.add_one_le_exp (g / 10 * (d : ℝ))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2 : 1 + (d : ℝ) ≤ 10 / g * Real.exp (g / 10 * d) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    nlinarith
  calc (1 + (d : ℝ)) * Real.exp (g / 5 * d) * Real.exp (-(g / 2) * d) ≤ 10 / g * Real.exp (g / 10 * d) * Real.exp (g / 5 * d) * Real.exp (-(g / 2) * d) := by gcongr
    _ = 10 / g * Real.exp (-(g / 5) * d) := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

section quad
variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD : ℝ} {l h : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

/-- the constant of the part of second order. -/
def cQ (g t G : ℝ) : ℝ := 16 * Real.exp (2 * g) * G ^ 2 / t ^ 2 * (10 / g) ^ 2 * (ToP.Ssh (g / 5) ^ 2 + ToP.Ssh (g / 5))

namespace Cx

variable (H : Cx p k gM g cD l f B)
include H

theorem quad_alg (q : Si (side M l)) (a b : ℂ) (v u : Sc M l) : Qf p l f q (fun x => a + v x) (fun x => b + u x) - ∑ x, p.kq l f q x * ((a + v x) * (b + u x)) = Qf p l f q v u - ∑ x, p.kq l f q x * (v x * u x) := by
  have e1 : (fun x => a + v x) = a • (fun _ => (1 : ℂ)) + v := by funext x; simp
  have e2 : (fun x => b + u x) = b • (fun _ => (1 : ℂ)) + u := by funext x; simp
  have h1 := H.Qf_one q (fun _ => 1)
  have h2 := H.Qf_one q v
  have h3 := H.Qf_one q u
  rw [← H.Qf_symm q (fun _ => 1) u] at h3
  rw [e1, e2, Qf_add_l, Qf_add_r, Qf_add_r, Qf_smul_l, Qf_smul_r, Qf_smul_l, Qf_smul_r, h1, h2, h3]
  have e3 : ∑ x, p.kq l f q x * ((a + v x) * (b + u x)) = a * (b * ∑ x, p.kq l f q x * 1) + a * ∑ x, p.kq l f q x * u x + b * ∑ x, p.kq l f q x * v x + ∑ x, p.kq l f q x * (v x * u x) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e3]; ring

theorem quad_NB {s : Sys (Si (side M N))} (x₀ : Si (side M N)) {v u : s.Om → Sc M l} {G ε : ℝ} (hG : 0 < G) (hε : 0 < ε)
    (hv : ∀ y, s.NB x₀ (fun ω => v ω y) (G * (1 + (dT (prj N l x₀) y : ℝ)) * ε ^ 2 * lu N l * Real.exp (g / 5 * (dT (prj N l x₀) y : ℝ))))
    (hu : ∀ y, s.NB x₀ (fun ω => u ω y) (G * (1 + (dT (prj N l x₀) y : ℝ)) * ε ^ 2 * lu N l * Real.exp (g / 5 * (dT (prj N l x₀) y : ℝ)))) :
    s.NB x₀ (fun ω => Qf p l f (prj N l x₀) (v ω) (u ω) - ∑ x, p.kq l f (prj N l x₀) x * (v ω x * u ω x)) (cQ g (tt k cD) G * B * ε ^ 4) := by
  set q := prj N l x₀
  have hB := H.B_nn
  have ht := H.tt_pos
  have hlu := MiP.lu_pos (N := N) (h := l)
  have hg := H.hg
  have hg1 : g ≤ 1 := H.hgM.trans H.hgM1
  set t := tt k cD
  set K := 16 * B / (t * lu N l) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set m : ℝ := G * ε ^ 2 * lu N l with hm
  have hm0 : 0 ≤ m := by positivity
  set E : Si (side M l) → ℝ := fun x => 10 / g * Real.exp (-(g / 5) * (dT q x : ℝ)) with hE
  have hE0 : ∀ x, 0 ≤ E x := fun x => by positivity
  have hE1 : ∀ x, E x ≤ 10 / g := fun x => mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ dT q x := Nat.cast_nonneg _; nlinarith))
  have hES : ∑ x, E x ≤ 10 / g * ToP.Ssh (g / 5) := by
    rw [hE, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ToP.shell MiP.cubesT (by positivity) q) (by positivity)
  have hS := ToP.Ssh_nonneg (g / 5)
  have hp := fun x : Si (side M l) => poly_exp hg hg1 (dT q x)
  -- the double sum
  have h1 : s.NB x₀ (fun ω => Qf p l f q (v ω) (u ω)) (∑ x, ∑ x', K * Real.exp (2 * g) * m ^ 2 * (E x * E x')) := by
    have h2 : ∀ x x', s.NB x₀ (fun ω => Qf p l f q (dl x) (dl x') * (v ω x * u ω x')) (K * Real.exp (2 * g) * m ^ 2 * (E x * E x')) := fun x x' => by
      refine (((hv x).mul (hu x')).const_mul _).mono ?_
      have h3 := H.K_le q x x'
      have h4 : 0 ≤ (1 + (dT q x : ℝ)) * Real.exp (g / 5 * (dT q x : ℝ)) := by positivity
      have h5 : 0 ≤ (1 + (dT q x' : ℝ)) * Real.exp (g / 5 * (dT q x' : ℝ)) := by positivity
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
      calc 16 * B / (t * lu N l) ^ 2 * (Real.exp (2 * g) * Real.exp (-(g / 2) * (dT q x : ℝ)) * Real.exp (-(g / 2) * (dT q x' : ℝ))) *
            (G * (1 + (dT q x : ℝ)) * ε ^ 2 * lu N l * Real.exp (g / 5 * (dT q x : ℝ)) * (G * (1 + (dT q x' : ℝ)) * ε ^ 2 * lu N l * Real.exp (g / 5 * (dT q x' : ℝ))))
          = K * Real.exp (2 * g) * m ^ 2 * (((1 + (dT q x : ℝ)) * Real.exp (g / 5 * (dT q x : ℝ)) * Real.exp (-(g / 2) * (dT q x : ℝ))) * ((1 + (dT q x' : ℝ)) * Real.exp (g / 5 * (dT q x' : ℝ)) * Real.exp (-(g / 2) * (dT q x' : ℝ)))) := by rw [hK, hm]; ring
        _ ≤ K * Real.exp (2 * g) * m ^ 2 * (E x * E x') := mul_le_mul_of_nonneg_left (mul_le_mul (hp x) (hp x') (by positivity) (hE0 x)) (by positivity)
    refine (Sys.NB.sum univ fun x _ => Sys.NB.sum univ fun x' _ => h2 x x').congr fun ω => ?_
    rw [Qf_sum_l]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Qf_sum_r, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => by ring
  have h2 : s.NB x₀ (fun ω => ∑ x, p.kq l f q x * (v ω x * u ω x)) (∑ x, K * Real.exp (2 * g) * m ^ 2 * (E x * (10 / g))) := by
    refine Sys.NB.sum univ fun x _ => ?_
    refine (((hv x).mul (hu x)).const_mul _).mono ?_
    have h3 := H.kq_le q x
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    have e : Real.exp (-g * (dT q x : ℝ)) = Real.exp (-(g / 2) * (dT q x : ℝ)) * Real.exp (-(g / 2) * (dT q x : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    rw [e]
    calc 16 * B / (t * lu N l) ^ 2 * (Real.exp (2 * g) * (Real.exp (-(g / 2) * (dT q x : ℝ)) * Real.exp (-(g / 2) * (dT q x : ℝ)))) *
          (G * (1 + (dT q x : ℝ)) * ε ^ 2 * lu N l * Real.exp (g / 5 * (dT q x : ℝ)) * (G * (1 + (dT q x : ℝ)) * ε ^ 2 * lu N l * Real.exp (g / 5 * (dT q x : ℝ))))
        = K * Real.exp (2 * g) * m ^ 2 * (((1 + (dT q x : ℝ)) * Real.exp (g / 5 * (dT q x : ℝ)) * Real.exp (-(g / 2) * (dT q x : ℝ))) * ((1 + (dT q x : ℝ)) * Real.exp (g / 5 * (dT q x : ℝ)) * Real.exp (-(g / 2) * (dT q x : ℝ)))) := by rw [hK, hm]; ring
      _ ≤ K * Real.exp (2 * g) * m ^ 2 * (E x * (10 / g)) := mul_le_mul_of_nonneg_left (mul_le_mul (hp x) ((hp x).trans (hE1 x)) (by positivity) (hE0 x)) (by positivity)
  refine (h1.sub h2).mono ?_
  have h3 : ∑ x, ∑ x', K * Real.exp (2 * g) * m ^ 2 * (E x * E x') = K * Real.exp (2 * g) * m ^ 2 * ((∑ x, E x) * ∑ x, E x) := by rw [Finset.sum_mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  have h4 : ∑ x, K * Real.exp (2 * g) * m ^ 2 * (E x * (10 / g)) = K * Real.exp (2 * g) * m ^ 2 * ((∑ x, E x) * (10 / g)) := by rw [Finset.sum_mul, Finset.mul_sum]
  rw [h3, h4, ← mul_add]
  have h5 : 0 ≤ ∑ x, E x := Finset.sum_nonneg fun x _ => hE0 x
  have h6 : (∑ x, E x) * ∑ x, E x ≤ (10 / g * ToP.Ssh (g / 5)) * (10 / g * ToP.Ssh (g / 5)) := mul_le_mul hES hES h5 (by positivity)
  have h7 : (∑ x, E x) * (10 / g) ≤ 10 / g * ToP.Ssh (g / 5) * (10 / g) := mul_le_mul_of_nonneg_right hES (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add h6 h7) (by positivity)).trans (le_of_eq ?_)
  rw [hK, hm]; unfold cQ; field_simp

end Cx
end quad

/-! ## Part 12: one shell of the angles -/

section shell
variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD : ℝ} {l h : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

/-- the angles within the distance `j`, the shell `j` with the factor `η`, all with the factor `z`. -/
def aj (N l : ℕ) (A : Bf M l) (q : Si (side M l)) (j : ℕ) (z η : ℂ) : Bf M l := fun b => (lu N l : ℂ) * (z * ((if dT b.1 q < j then 1 else if dT b.1 q = j then η else 0) * A b))

theorem aj_one (A : Bf M l) (q : Si (side M l)) (j : ℕ) (z : ℂ) : aj N l A q j z 1 = aj N l A q (j + 1) z 0 := by
  funext b; unfold aj; congr 3
  rcases lt_trichotomy (dT b.1 q) j with h | h | h
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; split_ifs <;> rfl

/-- the weight of the shell `j`, seen from the fine site `x₀`. -/
def phiJ (l : ℕ) (x₀ : Si (side M N)) (j : ℕ) (y : Si (side M N)) : ℕ := (j - 1) * 5 ^ (N - l) - dT y x₀
theorem phiJ_lip (x₀ : Si (side M N)) (j : ℕ) (y y' : Si (side M N)) : phiJ l x₀ j y ≤ dT y y' + phiJ l x₀ j y' := by
  have := MiP.dT_tri y' y x₀
  rw [MiP.dT_comm y' y] at this
  unfold phiJ; omega
theorem phiJ_in (hl : l ≤ N) (x₀ : Si (side M N)) {j : ℕ} {y : Si (side M N)} (hy : dT (prj N l y) (prj N l x₀) = j) : phiJ l x₀ j y = 0 := by
  have h1 := TaP.dT_prj_low hl y x₀
  rw [hy] at h1
  unfold phiJ
  rcases j with _ | j
  · simp
  · rw [Nat.add_sub_cancel]
    have : 5 ^ (N - l) * (j + 1) = j * 5 ^ (N - l) + 5 ^ (N - l) := by ring
    omega

/-- the size of the angles in the shell. -/
def mj (ε : ℝ) (j : ℕ) : ℝ := min ε ((1 + (j : ℝ)) * ε ^ 2)

theorem mj_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < mj ε j := lt_min hε (by positivity)
theorem mj_mono {ε : ℝ} {i j : ℕ} (hij : i ≤ j) : mj ε i ≤ mj ε j := by
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact min_le_min le_rfl (by nlinarith [sq_nonneg ε])

/-- the scalar data and the angles in the gauge, with their bounds. -/
structure Gd (N l : ℕ) (s : Sys (Si (side M N))) (q : Si (side M l)) (A : s.Om → Bf M l) (Z Z' : s.Om → Sc M l) (G ε : ℝ) : Prop where
  z : ∀ x, s.NB x (fun ω => Z ω (prj N l x)) (G * ε * lu N l)
  z' : ∀ x, s.NB x (fun ω => Z' ω (prj N l x)) (G * ε * lu N l)
  a : ∀ x μ, s.NB x (fun ω => A ω (prj N l x, μ)) (G * mj ε (dT (prj N l x) q))

variable (H : Cx p k gM g cD l f B) {s : Sys (Si (side M N))} {q : Si (side M l)} {A : s.Om → Bf M l} {Z Z' : s.Om → Sc M l} {G ε : ℝ} (D : Gd N l s q A Z Z' G ε) (hG : 0 < G) (hε : 0 < ε)

/-- the radius for the scalar data, for the angles. -/
def Tt (t G ε : ℝ) : ℝ := t / (4 * G * ε)
def Uj (t G ε : ℝ) (j : ℕ) : ℝ := t / (8 * G * mj ε j)

include H D hG hε

theorem sm3 (ω : s.Om) (j : ℕ) {t z η : ℂ} (ht : ‖t‖ < 2 * Tt (tt k cD) G ε) (hz : ‖z‖ < 2 * Uj (tt k cD) G ε j) (hη : ‖η‖ < 4) :
    Sm N l (tt k cD) (fun y => t * Z ω y) (fun y => t * Z' ω y) (aj N l (A ω) q j z η) := by
  have hT := H.tt_pos
  have hlu := MiP.lu_pos (N := N) (h := l)
  have hm := mj_pos hε j
  have hs : ∀ y : Si (side M l), ‖Z ω y‖ ≤ G * ε * lu N l ∧ ‖Z' ω y‖ ≤ G * ε * lu N l ∧ ∀ μ, ‖A ω (y, μ)‖ ≤ G * mj ε (dT y q) := fun y => by
    obtain ⟨x, hx⟩ := MiP.fib_ne H.hl y
    rw [← hx]; exact ⟨(D.z x).norm_le ω, (D.z' x).norm_le ω, fun μ => (D.a x μ).norm_le ω⟩
  have h1 : 2 * Tt (tt k cD) G ε * (G * ε * lu N l) ≤ tt k cD * lu N l := by
    unfold Tt
    rw [show 2 * (tt k cD / (4 * G * ε)) * (G * ε * lu N l) = tt k cD * lu N l / 2 by field_simp; norm_num]
    linarith [mul_pos hT hlu]
  refine ⟨fun y => ?_, fun y => ?_, fun b => ?_⟩
  · rw [norm_mul]; exact (mul_le_mul ht.le (hs y).1 (norm_nonneg _) ((norm_nonneg _).trans ht.le)).trans h1
  · rw [norm_mul]; exact (mul_le_mul ht.le (hs y).2.1 (norm_nonneg _) ((norm_nonneg _).trans ht.le)).trans h1
  · unfold aj
    have h2 : ‖(if dT b.1 q < j then (1 : ℂ) else if dT b.1 q = j then η else 0) * A ω b‖ ≤ 4 * (G * mj ε j) := by
      rw [norm_mul]
      by_cases h3 : dT b.1 q ≤ j
      · refine mul_le_mul ?_ (((hs b.1).2.2 b.2).trans (mul_le_mul_of_nonneg_left (mj_mono h3) hG.le)) (norm_nonneg _) (by norm_num)
        split_ifs
        · rw [norm_one]; norm_num
        · exact hη.le
        · rw [norm_zero]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), norm_zero, zero_mul]; positivity
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlu.le]
    calc lu N l * (‖z‖ * _) ≤ lu N l * (2 * Uj (tt k cD) G ε j * (4 * (G * mj ε j))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hz.le h2 (norm_nonneg _) ((norm_nonneg _).trans hz.le)) hlu.le
      _ = tt k cD * lu N l := by unfold Uj; field_simp; norm_num

/-- the function of the four parameters. -/
def ps (_D : Gd N l s q A Z Z' G ε) (p : Par M N) (f : Si (side M l) → FF M N → ℂ) (j : ℕ) (t z η : ℂ) (ω : s.Om) : ℂ := gq p l f q (fun y => t * Z ω y) (fun y => t * Z' ω y) (aj N l (A ω) q j z η)

theorem ps_t (ω : s.Om) (j : ℕ) {z η : ℂ} (hz : ‖z‖ < 2 * Uj (tt k cD) G ε j) (hη : ‖η‖ < 4) : DifferentiableOn ℂ (fun t => ps D p f j t z η ω) (Metric.ball 0 (2 * Tt (tt k cD) G ε)) :=
  H.hol Metric.isOpen_ball (fun t ht => sm3 H D hG hε ω j (mem_ball_zero_iff.1 ht) hz hη) (fun y => by fun_prop) (fun y => by fun_prop) (fun b => differentiableOn_const _) q
theorem ps_z (ω : s.Om) (j : ℕ) {t η : ℂ} (ht : ‖t‖ < 2 * Tt (tt k cD) G ε) (hη : ‖η‖ < 4) : DifferentiableOn ℂ (fun z => ps D p f j t z η ω) (Metric.ball 0 (2 * Uj (tt k cD) G ε j)) :=
  H.hol Metric.isOpen_ball (fun z hz => sm3 H D hG hε ω j ht (mem_ball_zero_iff.1 hz) hη) (fun y => differentiableOn_const _) (fun y => differentiableOn_const _) (fun b => by unfold aj; fun_prop) q
theorem ps_e (ω : s.Om) (j : ℕ) {t z : ℂ} (ht : ‖t‖ < 2 * Tt (tt k cD) G ε) (hz : ‖z‖ < 2 * Uj (tt k cD) G ε j) : DifferentiableOn ℂ (fun η => ps D p f j t z η ω) (Metric.ball 0 4) :=
  H.hol Metric.isOpen_ball (fun η hη => sm3 H D hG hε ω j ht hz (mem_ball_zero_iff.1 hη)) (fun y => differentiableOn_const _) (fun y => differentiableOn_const _) (fun b => by unfold aj; split_ifs <;> fun_prop) q

/-- even in the scalar data; without scalar data even in the angles. -/
theorem ps_even_t (ω : s.Om) (j : ℕ) {t z η : ℂ} (ht : ‖t‖ < 2 * Tt (tt k cD) G ε) (hz : ‖z‖ < 2 * Uj (tt k cD) G ε j) (hη : ‖η‖ < 4) : ps D p f j (-t) z η ω = ps D p f j t z η ω := by
  have h1 := sm3 H D hG hε ω j ht hz hη
  have h2 := sm3 H D hG hε ω j (t := -t) (by rwa [norm_neg]) hz hη
  have e : (fun b : Bo (side M l) => aj N l (A ω) q j z η b + ((lu N l * ((fun _ => Real.pi) (b.1 + ev _ b.2) - (fun _ : Si (side M l) => Real.pi) b.1) : ℝ) : ℂ)) = aj N l (A ω) q j z η := by funext b; simp
  have e1 : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e2 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have e3 : (fun y => Complex.exp (-Complex.I * ((fun _ : Si (side M l) => Real.pi) y : ℂ)) * (t * Z ω y)) = fun y => -t * Z ω y := by funext y; rw [e1]; ring
  have e4 : (fun y => Complex.exp (Complex.I * ((fun _ : Si (side M l) => Real.pi) y : ℂ)) * (t * Z' ω y)) = fun y => -t * Z' ω y := by funext y; rw [e2]; ring
  have h3 := H.gaugeR (fun _ => Real.pi) h1 (by rw [e, e3, e4]; exact h2) q
  rw [e, e3, e4] at h3
  exact h3
theorem ps_even_z (ω : s.Om) (j : ℕ) {z η : ℂ} (hz : ‖z‖ < 2 * Uj (tt k cD) G ε j) (hη : ‖η‖ < 4) : ps D p f j 0 (-z) η ω = ps D p f j 0 z η ω := by
  have hT : 0 < Tt (tt k cD) G ε := by have := H.tt_pos; unfold Tt; positivity
  have h1 := sm3 H D hG hε ω j (t := 0) (by rw [norm_zero]; linarith) hz hη
  have h2 := H.conj h1 q
  refine Eq.trans ?_ h2
  unfold ps
  have e : ∀ X : Sc M l, (fun y => (0 : ℂ) * X y) = fun _ => 0 := fun X => by funext y; rw [zero_mul]
  rw [e, e]; congr 1
  funext b; unfold aj; simp only [Pi.neg_apply]; ring
theorem ps_zero (ω : s.Om) (j : ℕ) (t η : ℂ) : ps D p f j t 0 η ω = gq p l f q (fun y => t * Z ω y) (fun y => t * Z' ω y) 0 := by
  unfold ps; congr 1; funext b; unfold aj; simp

end shell

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT cd)

/-! ## Part 13: the sum over the shells, the fourth order -/

section sum
variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD : ℝ} {l h : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

/-- the weight `1`. -/
def W0 (N l : ℕ) : Si (side M N) → ℝ := wgt (0 * lu N l) fun _ => 0
theorem W0_eq (y : Si (side M N)) : W0 (M := M) N l y = 1 := by simp [W0, wgt]
theorem W0_ge (y : Si (side M N)) : 1 ≤ W0 (M := M) N l y := wgt_ge (mul_nonneg le_rfl MiP.lu_pos.le) _ y
theorem W0_H {s : Sys (Si (side M N))} {g₁ : ℝ} (hs : SysH N l g₁ s) : SysH N l g₁ (s.prod (D1 (W0 N l) W0_ge)) := by
  have h1 := prod_H (l := l) (g₂ := 0) le_rfl hs (φ := fun _ => 0) (fun _ _ => Nat.zero_le _)
  rw [add_zero] at h1; exact h1

/-- the constant of a shell, of the fourth order. -/
def cSh (t G : ℝ) : ℝ := 3 * (4096 * G ^ 3 / t ^ 3 + 512 * G ^ 2 / t ^ 2)

variable (H : Cx p k gM g cD l f B) {s : Sys (Si (side M N))} {x₀ : Si (side M N)} {A : s.Om → Bf M l} {Z Z' : s.Om → Sc M l} {G ε : ℝ} (D : Gd N l s (prj N l x₀) A Z Z' G ε) (hG : 0 < G) (hε : 0 < ε)
  (hs : SysH N l (g / 5) s) (hsm : ε ≤ tt k cD / (16 * G))

include H D hG hε hs hsm

theorem T_ge : 2 ≤ Tt (tt k cD) G ε := by
  have := H.tt_pos
  rw [le_div_iff₀ (by positivity)] at hsm
  unfold Tt; rw [le_div_iff₀ (by positivity)]; nlinarith
theorem U_ge (j : ℕ) : 2 ≤ Uj (tt k cD) G ε j := by
  have := H.tt_pos
  have hm := mj_pos hε j
  have hm2 : mj ε j ≤ ε := min_le_left _ _
  rw [le_div_iff₀ (by positivity)] at hsm
  unfold Uj; rw [le_div_iff₀ (by positivity)]; nlinarith

theorem dz1 {s' : Sys (Si (side M N))} (x : Si (side M N)) : (s'.prod (D1 (W0 N l) W0_ge)).NB x (fun ω => dz ω) 1 := (dz_NB x).mono (le_of_eq (W0_eq x))

/-- one shell in the norms. -/
theorem shell_NB (j : ℕ) : s.NB x₀ (fun ω => ps D p f j 1 1 1 ω - ps D p f j 1 1 0 ω) (cSh (tt k cD) G * ε ^ 4 * B * ((2 * (j : ℝ) + 1) ^ 3 * Real.exp (-(4 / 5 * g) * j))) := by
  have ht := H.tt_pos
  have hB := H.B_nn
  have hlu := MiP.lu_pos (N := N) (h := l)
  have hg := H.hg
  have hT2 := T_ge H D hG hε hs hsm
  have hU2 := U_ge H D hG hε hs hsm j
  have hm := mj_pos hε j
  set T := Tt (tt k cD) G ε with hTd
  set U := Uj (tt k cD) G ε j with hUd
  set q := prj N l x₀ with hq
  have hT : 0 < T := by linarith
  have hU : 0 < U := by linarith
  have h45 : 0 ≤ 4 / 5 * g := by linarith
  set We : Si (side M N) → ℝ := wgt (4 / 5 * g * lu N l) (phiJ l x₀ j) with hWe
  have hWe1 : ∀ y, 1 ≤ We y := wgt_ge (mul_nonneg h45 hlu.le) _
  have hWe0 : 0 < We x₀ := zero_lt_one.trans_le (hWe1 _)
  set S1 := s.prod (D1 (W0 N l) W0_ge) with hS1
  set S2 := S1.prod (D1 (W0 N l) W0_ge) with hS2
  have hs1 : SysH N l (g / 5) S1 := W0_H hs
  have hs2 : SysH N l (g / 5) S2 := W0_H hs1
  have hs3 : SysH N l g (S2.prod (D1 We hWe1)) := by
    have h1 := prod_H (l := l) (φ := phiJ l x₀ j) h45 hs2 (phiJ_lip x₀ j)
    rw [show g / 5 + 4 / 5 * g = g by ring] at h1; exact h1
  have nT : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(T : ℂ) * z‖ < 2 * T := fun z hz => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le]; nlinarith [norm_nonneg z]
  have nU : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(U : ℂ) * z‖ < 2 * U := fun z hz => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hU.le]; nlinarith [norm_nonneg z]
  have n1 : ‖(1 : ℂ)‖ < 4 := by rw [norm_one]; norm_num
  have n0 : ‖(0 : ℂ)‖ < 4 := by rw [norm_zero]; norm_num
  have m1 : ‖(1 : ℂ)‖ < 2 * T := by rw [norm_one]; linarith
  have m0 : ‖(0 : ℂ)‖ < 2 * T := by rw [norm_zero]; linarith
  -- the norm of the family
  have h0 : (S2.prod (D1 We hWe1)).NB x₀ (fun ω => ps D p f j (T * dz (fstO ω)) (U * dz (fstO (fstO ω))) (((2 : ℝ) : ℂ) * dz ω) (fstO (fstO (fstO ω)))) B := by
    have a1 : ∀ x, S2.NB x (fun ω => (T : ℂ) * dz ω) T := fun x => ((dz1 H D hG hε hs hsm x).const_mul (T : ℂ)).mono (le_of_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hT.le, mul_one]))
    have a2 : ∀ x, S1.NB x (fun ω => (U : ℂ) * dz ω) U := fun x => ((dz1 H D hG hε hs hsm x).const_mul (U : ℂ)).mono (le_of_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hU.le, mul_one]))
    have eT : T * (G * ε * lu N l) ≤ tt k cD * lu N l := by
      rw [hTd]; unfold Tt
      rw [show tt k cD / (4 * G * ε) * (G * ε * lu N l) = tt k cD * lu N l / 4 by field_simp]
      linarith [mul_pos ht hlu]
    have eU : lu N l * (U * (2 * (G * mj ε j))) ≤ tt k cD * lu N l := by
      rw [hUd]; unfold Uj
      rw [show lu N l * (tt k cD / (8 * G * mj ε j) * (2 * (G * mj ε j))) = tt k cD * lu N l / 4 by field_simp; norm_num]
      linarith [mul_pos ht hlu]
    refine H.nb hs3 ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩ x₀
    · exact (NeP.fst_NB ((a1 x).mul (NeP.fst_NB (NeP.fst_NB (D.z x))))).mono eT
    · exact (NeP.fst_NB ((a1 x).mul (NeP.fst_NB (NeP.fst_NB (D.z' x))))).mono eT
    · have a3 : (S2.prod (D1 We hWe1)).NB x (fun ω => ((if dT (prj N l x) q < j then (1 : ℂ) else if dT (prj N l x) q = j then ((2 : ℝ) : ℂ) * dz ω else 0) * A (fstO (fstO (fstO ω))) (prj N l x, μ))) (2 * (G * mj ε j)) := by
        have a4 : (S2.prod (D1 We hWe1)).NB x (fun ω => A (fstO (fstO (fstO ω))) (prj N l x, μ)) (G * mj ε (dT (prj N l x) q)) := NeP.fst_NB (NeP.fst_NB (NeP.fst_NB (D.a x μ)))
        have hp : 0 ≤ G * mj ε j := by positivity
        rcases lt_trichotomy (dT (prj N l x) q) j with h3 | h3 | h3
        · refine (a4.congr fun ω => by rw [ite_eq_left h3, one_mul]).mono ?_
          have := mul_le_mul_of_nonneg_left (mj_mono (ε := ε) h3.le) hG.le
          linarith
        · have a5 := ((dz_NB (s := S2) (hW := hWe1) x).const_mul ((2 : ℝ) : ℂ)).mul a4
          refine (a5.congr fun ω => by rw [ite_eq_right (by omega), ite_eq_left h3]).mono (le_of_eq ?_)
          have : We x = 1 := by rw [hWe]; unfold wgt; rw [phiJ_in H.hl x₀ h3]; simp
          rw [this, h3, Complex.norm_real]; norm_num
        · refine ((Sys.NB.const x (0 : ℂ)).congr fun ω => by rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]).mono (by rw [norm_zero]; positivity)
      refine (((NeP.fst_NB (NeP.fst_NB (a2 x))).mul a3).const_mul (lu N l : ℂ)).mono ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hlu.le]; exact eU
  -- the difference in the shell
  have h1 := ord1 (s := S2) (W := We) (hW := hWe1) x₀ (R := 4) (R' := 2) (by norm_num) (by norm_num) (F := fun η ω => ps D p f j (T * dz ω) (U * dz (fstO ω)) η (fstO (fstO ω)))
    (fun ω => ps_e H D hG hε _ j (nT _ (dz_le ω)) (nU _ (dz_le (fstO ω)))) h0 (θ := 1 / 2) (by norm_num) le_rfl (y := 1) (by rw [norm_one]; norm_num)
  set B1 := 4 * (1 / 2 : ℝ) * B / We x₀ with hB1
  have hB10 : 0 ≤ B1 := by positivity
  -- order 2 in the scalar data
  have h2 := ord2 (s := S1) (W := W0 N l) (hW := W0_ge) x₀ (R := 2 * T) (R' := T) hT (by linarith) (F := fun t ω => ps D p f j t (U * dz ω) 1 (fstO ω) - ps D p f j t (U * dz ω) 0 (fstO ω))
    (fun ω => (ps_t H D hG hε _ j (nU _ (dz_le ω)) n1).sub (ps_t H D hG hε _ j (nU _ (dz_le ω)) n0)) h1
    (fun ω y hy => by rw [ps_even_t H D hG hε _ j hy (nU _ (dz_le ω)) n1, ps_even_t H D hG hε _ j hy (nU _ (dz_le ω)) n0]) (θ := 1 / T) (by positivity) (by rw [div_le_div_iff₀ hT (by norm_num)]; linarith) (y := 1) (by rw [norm_one, one_div_mul_cancel hT.ne'])
  rw [W0_eq, div_one] at h2
  have h3 := ord1 (s := s) (W := W0 N l) (hW := W0_ge) x₀ (R := 2 * U) (R' := U) hU (by linarith) (F := fun z ω => (ps D p f j 1 z 1 ω - ps D p f j 1 z 0 ω) - (ps D p f j 0 z 1 ω - ps D p f j 0 z 0 ω))
    (fun ω => ((ps_z H D hG hε _ j m1 n1).sub (ps_z H D hG hε _ j m1 n0)).sub ((ps_z H D hG hε _ j m0 n1).sub (ps_z H D hG hε _ j m0 n0))) h2 (θ := 1 / U) (by positivity) (by rw [div_le_div_iff₀ hU (by norm_num)]; linarith) (y := 1) (by rw [norm_one, one_div_mul_cancel hU.ne'])
  rw [W0_eq, div_one] at h3
  -- no scalar data: order 2 in the angles
  have h1' : S1.NB x₀ (fun ω => ps D p f j 0 (U * dz ω) 1 (fstO ω) - ps D p f j 0 (U * dz ω) 0 (fstO ω)) B1 := by
    refine (NeP.fix_NB h1 (fun _ => (⟨0, by simp⟩ : Disc))).congr fun ω => ?_
    have e : dz (hW := W0_ge) (pairO (s := S1) (s' := D1 (W0 N l) W0_ge) ω (fun _ => (⟨0, by simp⟩ : Disc))) = 0 := rfl
    rw [e, mul_zero]; rfl
  have h4 := ord2 (s := s) (W := W0 N l) (hW := W0_ge) x₀ (R := 2 * U) (R' := U) hU (by linarith) (F := fun z ω => ps D p f j 0 z 1 ω - ps D p f j 0 z 0 ω)
    (fun ω => (ps_z H D hG hε _ j m0 n1).sub (ps_z H D hG hε _ j m0 n0)) h1' (fun ω y hy => by rw [ps_even_z H D hG hε _ j hy n1, ps_even_z H D hG hε _ j hy n0]) (θ := 1 / U) (by positivity) (by rw [div_le_div_iff₀ hU (by norm_num)]; linarith) (y := 1) (by rw [norm_one, one_div_mul_cancel hU.ne'])
  rw [W0_eq, div_one] at h4
  refine ((h3.add h4).congr fun ω => ?_).mono ?_
  · have z1 := ps_zero H D hG hε ω j 1 1
    have z2 := ps_zero H D hG hε ω j 1 0
    have z3 := ps_zero H D hG hε ω j 0 1
    have z4 := ps_zero H D hG hε ω j 0 0
    rw [z1, z2, z3, z4]; ring
  · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have eT : 1 / T = 4 * G * ε / tt k cD := by rw [hTd]; unfold Tt; rw [one_div_div]
    have eU : 1 / U ≤ 8 * G * ((1 + j) * ε ^ 2) / tt k cD := by
      rw [hUd]; unfold Uj; rw [one_div_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ht.le
    have eW : 1 / We x₀ ≤ 3 * Real.exp (-(4 / 5 * g) * j) := by
      rw [hWe]; unfold wgt
      have e1 : lu N l * (phiJ l x₀ j x₀ : ℝ) = ((j - 1 : ℕ) : ℝ) := by
        unfold phiJ; rw [MiP.dT_self, Nat.sub_zero]; push_cast
        have := MiP.lu_mul (N := N) (h := l)
        linear_combination ((j - 1 : ℕ) : ℝ) * this
      have e2 : (j : ℝ) - 1 ≤ ((j - 1 : ℕ) : ℝ) := by
        rcases j with _ | j
        · simp
        · simp
      rw [one_div, ← Real.exp_neg, mul_assoc, e1]
      have hg1 : g ≤ 1 := H.hgM.trans H.hgM1
      calc Real.exp (-(4 / 5 * g * ((j - 1 : ℕ) : ℝ))) ≤ Real.exp (1 + -(4 / 5 * g) * j) := Real.exp_le_exp.2 (by nlinarith)
        _ = Real.exp 1 * Real.exp (-(4 / 5 * g) * j) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right MiP.exp1_le (Real.exp_pos _).le
    have eB : B1 ≤ 6 * B * Real.exp (-(4 / 5 * g) * j) := by
      rw [hB1, div_eq_mul_one_div]
      calc 4 * (1 / 2) * B * (1 / We x₀) ≤ 4 * (1 / 2) * B * (3 * Real.exp (-(4 / 5 * g) * j)) := mul_le_mul_of_nonneg_left eW (by positivity)
        _ = _ := by ring
    set X := Real.exp (-(4 / 5 * g) * j)
    have hX : 0 < X := Real.exp_pos _
    set t := tt k cD
    have hU0 : 0 ≤ 1 / U := by positivity
    have p1 : (1 + (j : ℝ)) ≤ (2 * j + 1) ^ 3 := by nlinarith [mul_nonneg hj hj, mul_nonneg (mul_nonneg hj hj) hj]
    have p2 : (1 + (j : ℝ)) ^ 2 ≤ (2 * j + 1) ^ 3 := by nlinarith [mul_nonneg hj hj, mul_nonneg (mul_nonneg hj hj) hj]
    have q1 : 4 * (1 / U) * (4 * (1 / T) ^ 2 * B1) ≤ 4 * (8 * G * ((1 + j) * ε ^ 2) / t) * (4 * (4 * G * ε / t) ^ 2 * (6 * B * X)) := by rw [eT]; gcongr
    have q2 : 4 * (1 / U) ^ 2 * B1 ≤ 4 * (8 * G * ((1 + j) * ε ^ 2) / t) ^ 2 * (6 * B * X) := by gcongr
    refine (add_le_add q1 q2).trans ?_
    calc 4 * (8 * G * ((1 + j) * ε ^ 2) / t) * (4 * (4 * G * ε / t) ^ 2 * (6 * B * X)) + 4 * (8 * G * ((1 + j) * ε ^ 2) / t) ^ 2 * (6 * B * X)
        = 3 * (4096 * G ^ 3 / t ^ 3) * (ε ^ 4 * B * X) * (1 + j) + 3 * (512 * G ^ 2 / t ^ 2) * (ε ^ 4 * B * X) * (1 + j) ^ 2 := by field_simp; ring
      _ ≤ 3 * (4096 * G ^ 3 / t ^ 3) * (ε ^ 4 * B * X) * (2 * j + 1) ^ 3 + 3 * (512 * G ^ 2 / t ^ 2) * (ε ^ 4 * B * X) * (2 * j + 1) ^ 3 := by gcongr
      _ = _ := by unfold cSh; ring

/-- **the part of order at least 4**: the function minus its value at `0` and minus the form of second order. -/
theorem high_NB : s.NB x₀ (fun ω => gq p l f (prj N l x₀) (Z ω) (Z' ω) (fun b => (lu N l : ℂ) * A ω b) - gq p l f (prj N l x₀) 0 0 0 - Qf p l f (prj N l x₀) (Z' ω) (Z ω))
    ((cSh (tt k cD) G * ToP.Ssh (4 / 5 * g) + 1024 * G ^ 4 / tt k cD ^ 4) * B * ε ^ 4) := by
  have ht := H.tt_pos
  have hB := H.B_nn
  have hlu := MiP.lu_pos (N := N) (h := l)
  have hg := H.hg
  have hT2 := T_ge H D hG hε hs hsm
  have hU2 := U_ge H D hG hε hs hsm 0
  set q := prj N l x₀ with hq
  set J : ℕ := (univ.sup fun y => dT y q) + 1 with hJ
  have hJ1 : ∀ y, dT y q < J := fun y => Nat.lt_succ_of_le (Finset.le_sup (f := fun y => dT y q) (Finset.mem_univ y))
  have hcS : 0 ≤ cSh (tt k cD) G := by unfold cSh; positivity
  -- the shells
  have h1 : s.NB x₀ (fun ω => ps D p f J 1 1 0 ω - ps D p f 0 1 1 0 ω) (cSh (tt k cD) G * ToP.Ssh (4 / 5 * g) * B * ε ^ 4) := by
    have h2 := Sys.NB.sum (range J) fun j _ => shell_NB H D hG hε hs hsm j
    refine (h2.congr fun ω => ?_).mono ?_
    · have e : ∀ j, ps D p f j 1 1 1 ω = ps D p f (j + 1) 1 1 0 ω := fun j => by unfold ps; rw [aj_one]
      rw [Finset.sum_congr rfl fun j _ => by rw [e j]]
      exact (Finset.sum_range_sub (fun j => ps D p f j 1 1 0 ω) J).symm
    · rw [← Finset.mul_sum]
      have h3 := (ToP.Ssh_summable (t := 4 / 5 * g) (by positivity)).sum_le_tsum (range J) fun r _ => by positivity
      calc _ ≤ cSh (tt k cD) G * ε ^ 4 * B * ToP.Ssh (4 / 5 * g) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
  -- the fourth order of the scalar data
  set T := Tt (tt k cD) G ε with hTd
  have hT : 0 < T := by linarith
  have w0 : ‖(0 : ℂ)‖ < 2 * Uj (tt k cD) G ε 0 := by rw [norm_zero]; linarith
  have n0 : ‖(0 : ℂ)‖ < 4 := by rw [norm_zero]; norm_num
  have h4 : (s.prod (D1 (W0 N l) W0_ge)).NB x₀ (fun ω => ps D p f 0 (T * dz ω) 0 0 (fstO ω)) B := by
    have a1 : ∀ x, (s.prod (D1 (W0 N l) W0_ge)).NB x (fun ω => (T : ℂ) * dz ω) T := fun x => ((dz1 H D hG hε hs hsm x).const_mul (T : ℂ)).mono (le_of_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hT.le, mul_one]))
    have eT : T * (G * ε * lu N l) ≤ tt k cD * lu N l := by
      rw [hTd]; unfold Tt
      rw [show tt k cD / (4 * G * ε) * (G * ε * lu N l) = tt k cD * lu N l / 4 by field_simp]
      linarith [mul_pos ht hlu]
    refine H.nb (CoP.sys_mono (W0_H hs) (by linarith)) ⟨fun x => ((a1 x).mul (NeP.fst_NB (D.z x))).mono eT, fun x => ((a1 x).mul (NeP.fst_NB (D.z' x))).mono eT, fun x μ => ?_⟩ x₀
    refine ((Sys.NB.const x (0 : ℂ)).congr fun ω => ?_).mono (by rw [norm_zero]; positivity)
    unfold aj; simp
  have h5 := ord4 (s := s) (W := W0 N l) (hW := W0_ge) x₀ (R := 2 * T) (R' := T) hT (by linarith) (F := fun t ω => ps D p f 0 t 0 0 ω) (fun ω => ps_t H D hG hε ω 0 w0 n0) h4
    (fun ω y hy => ps_even_t H D hG hε ω 0 hy w0 n0) (θ := 1 / T) (by positivity) (by rw [div_le_div_iff₀ hT (by norm_num)]; linarith) (y := 1) (by rw [norm_one, one_div_mul_cancel hT.ne'])
  rw [W0_eq, div_one] at h5
  refine ((h1.add h5).congr fun ω => ?_).mono (le_of_eq ?_)
  · have e1 : ps D p f J 1 1 0 ω = gq p l f q (Z ω) (Z' ω) (fun b => (lu N l : ℂ) * A ω b) := by
      unfold ps; congr 1
      · funext y; rw [one_mul]
      · funext y; rw [one_mul]
      · funext b; unfold aj; rw [ite_eq_left (hJ1 b.1)]; ring
    have e0 : aj N l (A ω) q 0 1 0 = 0 := by funext b; unfold aj; simp
    have e2 : ps D p f 0 1 1 0 ω = ps D p f 0 1 0 0 ω := by rw [ps_zero H D hG hε]; unfold ps; rw [e0]
    have e3 : ps D p f 0 0 0 0 ω = gq p l f q 0 0 0 := by rw [ps_zero H D hG hε]; congr 1 <;> funext y <;> simp
    have e4 : (fun t => ps D p f 0 t 0 0 ω) = fun t => gq p l f q (fun y => t * Z ω y) (fun y => t * Z' ω y) 0 := by funext t; rw [ps_zero H D hG hε]
    have e5 := H.ray q (Z ω) (Z' ω)
    rw [← e4] at e5
    rw [e5, e1, e2, e3]; ring
  · rw [hTd]; unfold Tt; field_simp; ring

end sum

end

end IrP
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace IrP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT cd)

/-! ## Part 14: the decay of the irrelevant part -/

section last
variable {M N : ℕ} [NeZero M] {l h : ℕ} {s : Sys (Si (side M N))}

theorem fbdH (h1 : h ≤ l) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (H : FBd N h s F c) : FBd N l s F c := by
  have e : N - l ≤ N - h := by omega
  have e1 : c * (1 / 5 : ℝ) ^ (N - h) ≤ c * (1 / 5 : ℝ) ^ (N - l) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) e) hc
  have e2 : c * (1 / 25 : ℝ) ^ (N - h) ≤ c * (1 / 25 : ℝ) ^ (N - l) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) e) hc
  exact ⟨fun x => (H.ψ_le x).mono e1, fun x => (H.ψ'_le x).mono e1, fun b => (H.dψ_le b).mono e2, fun b => (H.dψ'_le b).mono e2, fun b => (H.α_le b).mono e1, fun b ν => (H.dα_le b ν).mono e2⟩

theorem Raw.neg {A : s.Om → Bf M l} {Z Z' : s.Om → Sc M l} {C ε : ℝ} (H : Raw N l s A Z Z' C ε) : Raw N l s (fun ω => -(A ω)) Z' Z C ε where
  z := H.z'
  z' := H.z
  a x μ := (H.a x μ).neg
  dz := H.dz'
  dz' x μ := (H.dz x μ).congr fun ω => by rw [neg_neg]
  cu x p hp := (H.cu x p hp).neg.congr fun ω => by unfold cur; simp only [Pi.neg_apply]; ring

theorem sysH_up {g : ℝ} (h1 : h ≤ l) (h2 : l ≤ N) (hs : SysH N h g s) {g' : ℝ} (hg' : g * lu l h ≤ g') : SysH N l g' s := by
  refine TaP.lip_mono hs ?_
  have e : (1 / 5 : ℝ) ^ (N - h) = lu N l * lu l h := lu_split h1 h2
  have hlu := MiP.lu_pos (N := N) (h := l)
  rw [e]
  calc g * (lu N l * lu l h) = g * lu l h * lu N l := by ring
    _ ≤ g' * lu N l := mul_le_mul_of_nonneg_right hg' hlu.le

variable [LamR]
variable {p : Par M N} {k : MinC} {gM g cD : ℝ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ}

/-- **the case of a large distance of the heights.** -/
theorem big (H : Cx p k gM g cD l f B) (hhl : h < l) (hM : 2 ≤ M) (hs : SysH N h g s) {A : s.Om → Bf M l} {Z Z' : s.Om → Sc M l} {C : ℝ} (hC : 0 < C) (R : Raw N l s A Z Z' C (lu l h))
    (h1 : lu l h ≤ tt k cD / (16 * cG C)) (h2 : lu l h ≤ tt k cD * Real.exp (-(3 * (14 * C))) / C) (x₀ : Si (side M N)) :
    s.NB x₀ (fun ω => gq p l f (prj N l x₀) (Z ω) (Z' ω) (fun b => (lu N l : ℂ) * A ω b) - gq p l f (prj N l x₀) 0 0 0 - ∑ x, p.kq l f (prj N l x₀) x * (Z' ω x * Z ω x))
      ((cSh (tt k cD) (cG C) * ToP.Ssh (4 / 5 * g) + 1024 * cG C ^ 4 / tt k cD ^ 4 + cQ g (tt k cD) (cG C)) * B * lu l h ^ 4) := by
  have hg := H.hg
  have hg1 : g ≤ 1 := H.hgM.trans H.hgM1
  have ht := H.tt_pos
  have hlu := MiP.lu_pos (N := N) (h := l)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eps_facts R hC hhl H.hl hM hs hg.le hg1
  have hc := cG_ge R hC hhl H.hl hM hs hg.le hg1
  have hG : 0 < cG C := by linarith
  set ε := lu l h with hε
  set G := cG C with hGd
  set q := prj N l x₀ with hq
  have R' := R.neg
  have D : Gd N l s q (fun ω => ag l h (A ω) q) (fun ω => zg l h (A ω) (Z ω) q) (fun ω => zg' l h (A ω) (Z' ω) q) G ε := by
    refine ⟨fun x => zg_NB R hC hhl H.hl hM hs hg.le hg1 q x, fun x => ?_, fun x μ => ?_⟩
    · exact (zg_NB R' hC hhl H.hl hM hs hg.le hg1 q x).congr fun ω => by rw [zg'_eq]
    · obtain ⟨a1, a2⟩ := ag_NB R hC hhl H.hl hM hs hg.le hg1 q x μ
      unfold mj
      rcases min_choice ε ((1 + (dT (prj N l x) q : ℝ)) * ε ^ 2) with h3 | h3
      · rw [h3]; exact a1
      · rw [h3]; exact a2.mono (le_of_eq (by ring))
  have k1 := high_NB H D hG e1 (sysH_up hhl.le H.hl hs (by nlinarith : g * lu l h ≤ g / 5)) h1
  have k2 := H.quad_NB x₀ (v := fun ω x => zg' l h (A ω) (Z' ω) q x - Z' ω q) (u := fun ω x => zg l h (A ω) (Z ω) q x - Z ω q) hG e1
    (fun y => (zg_d R' hC hhl H.hl hM hs hg.le hg1 x₀ y).congr fun ω => by rw [zg'_eq]) (fun y => zg_d R hC hhl H.hl hM hs hg.le hg1 x₀ y)
  refine ((k1.add k2).congr fun ω => ?_).mono (le_of_eq (by ring))
  -- the gauge transformation
  have hsm := h1
  rw [le_div_iff₀ (by positivity)] at h1 h2
  have k3 := H.gaugeC (ζ := Z ω) (ζ' := Z' ω) (a := fun b => (lu N l : ℂ) * A ω b) (la l h (A ω) q) (Λ := 14 * C) (la_le R hC hhl H.hl hM hs hg.le hg1 q ω)
    (fun b => (la_d R hC hhl H.hl hM hs hg.le hg1 q ω b).trans (by rw [← hGd, ← hε]; nlinarith))
    (fun y => by
      obtain ⟨x, hx⟩ := MiP.fib_ne H.hl y
      have := (R.z x).norm_le ω
      rw [hx] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hlu.le); linarith)
    (fun y => by
      obtain ⟨x, hx⟩ := MiP.fib_ne H.hl y
      have := (R.z' x).norm_le ω
      rw [hx] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hlu.le); linarith)
    (fun b => by
      obtain ⟨x, hx⟩ := MiP.fib_ne H.hl b.1
      have := (R.a x b.2).norm_le ω
      rw [hx] at this
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlu.le, mul_comm]
      refine mul_le_mul_of_nonneg_right (this.trans ?_) hlu.le
      nlinarith) q
  have k4 : (fun b : Bo (side M l) => (lu N l : ℂ) * A ω b + (lu N l : ℂ) * (la l h (A ω) q (b.1 + ev _ b.2) - la l h (A ω) q b.1)) = fun b => (lu N l : ℂ) * ag l h (A ω) q b := by
    funext b; unfold ag; ring
  rw [k4] at k3
  have k5 := H.quad_alg q (Z' ω q) (Z ω q) (fun x => zg' l h (A ω) (Z' ω) q x - Z' ω q) (fun x => zg l h (A ω) (Z ω) q x - Z ω q)
  simp only [add_sub_cancel] at k5
  have k6 : ∑ x, p.kq l f q x * (zg' l h (A ω) (Z' ω) q x * zg l h (A ω) (Z ω) q x) = ∑ x, p.kq l f q x * (Z' ω x * Z ω x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold zg zg'
    have : Complex.exp (Complex.I * la l h (A ω) q x) * Complex.exp (-Complex.I * la l h (A ω) q x) = 1 := by rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]
    linear_combination (p.kq l f q x * Z' ω x * Z ω x) * this
  rw [k6] at k5
  have k3' : gq p l f q (zg l h (A ω) (Z ω) q) (zg' l h (A ω) (Z' ω) q) (fun b => (lu N l : ℂ) * ag l h (A ω) q b) = gq p l f q (Z ω) (Z' ω) (fun b => (lu N l : ℂ) * A ω b) := k3
  have k5' : Qf p l f q (zg' l h (A ω) (Z' ω) q) (zg l h (A ω) (Z ω) q) - ∑ x, p.kq l f q x * (Z' ω x * Z ω x) =
    Qf p l f q (fun x => zg' l h (A ω) (Z' ω) q x - Z' ω q) (fun x => zg l h (A ω) (Z ω) q x - Z ω q) - ∑ x, p.kq l f q x * ((zg' l h (A ω) (Z' ω) q x - Z' ω q) * (zg l h (A ω) (Z ω) q x - Z ω q)) := k5
  show gq p l f q (Z ω) (Z' ω) (fun b => (lu N l : ℂ) * A ω b) - gq p l f q 0 0 0 - ∑ x, p.kq l f q x * (Z' ω x * Z ω x) =
    (gq p l f q (zg l h (A ω) (Z ω) q) (zg' l h (A ω) (Z' ω) q) (fun b => (lu N l : ℂ) * ag l h (A ω) q b) - gq p l f q 0 0 0 - Qf p l f q (zg' l h (A ω) (Z' ω) q) (zg l h (A ω) (Z ω) q)) +
      (Qf p l f q (fun x => zg' l h (A ω) (Z' ω) q x - Z' ω q) (fun x => zg l h (A ω) (Z ω) q x - Z ω q) - ∑ x, p.kq l f q x * ((zg' l h (A ω) (Z' ω) q x - Z' ω q) * (zg l h (A ω) (Z ω) q x - Z ω q)))
  linear_combination k5' - k3'

end last

end

end IrP

/-- **Lemma 6.4**: the irrelevant part. -/
theorem irrDecay [LamR] : IrrDecay := by
  intro δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho g cD hg hggM hcD hcD2
  have hg1 : g ≤ 1 := hggM.trans hgM1
  obtain ⟨C₄, hC₄, F4⟩ := minF4All δ Mc g k hδ hMc hg hg1
  set C := C₄ * cD with hCd
  have hC : 0 < C := by positivity
  set t := IrP.tt k cD with htd
  have ht : 0 < t := div_pos hcD (zero_lt_one.trans_le k.Cm_le)
  set G := IrP.cG C with hGd
  have hG : 0 < G := by rw [hGd]; unfold IrP.cG; positivity
  set ε₀ : ℝ := min (1 / 5) (min (t / (16 * G)) (t * Real.exp (-(3 * (14 * C))) / C)) with hε₀d
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set Cb : ℝ := IrP.cSh t G * ToP.Ssh (4 / 5 * g) + 1024 * G ^ 4 / t ^ 4 + IrP.cQ g t G with hCb
  set Cs : ℝ := (2 + 16 * C ^ 2 / t ^ 2) / ε₀ ^ 4 with hCs
  have hCb0 : 0 ≤ Cb := by
    have h1 := ToP.Ssh_nonneg (4 / 5 * g)
    have h2 := ToP.Ssh_nonneg (g / 5)
    rw [hCb]; unfold IrP.cSh IrP.cQ; positivity
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨1 + Cb + Cs, by linarith, ?_⟩
  intro M N l h _ hhl hl p hpδ hpMc hc₀ hd hx0 hx f B hL s hs F hF hFb x₀
  subst hpδ; subst hpMc
  have hxl : p.x₀ * 5 ^ (N - l) ≤ cD := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hx0).trans hx
  have H : IrP.Cx p k gM g cD l f B := ⟨f1, ho, hg, hggM, hgM1, hcD, hcD2, hl, hc₀, hd, hx0, hxl, hL⟩
  have hB := H.B_nn
  have hhN : h ≤ N := hhl.trans hl
  have hFl : ∀ ω, p.CritF l (F ω) := fun ω => (datEq _ _ M N h hhN p.K p.x₀ _ _ _ _ (hF ω)).2.2 l hhl hl
  have hFbl := IrP.fbdH hhl hcD.le hFb
  have R := IrP.raw_of hhl hl hx0 (hx.trans hcD2) hcD H.cD_c₀' F4 hs hF hFb
  rw [← hCd] at R
  have hε : 0 < MiP.lu l h := MiP.lu_pos
  have hε1 : MiP.lu l h ≤ 1 := MiP.lu_le
  have hlu := MiP.lu_pos (N := N) (h := l)
  have e4 : (1 / 5 : ℝ) ^ (4 * (l - h)) = MiP.lu l h ^ 4 := by unfold MiP.lu; rw [mul_comm, pow_mul]
  rw [e4]
  by_cases hc : MiP.lu l h ≤ ε₀
  · have hhl' : h < l := by
      refine lt_of_le_of_ne hhl fun e => ?_
      subst e
      have h1 : MiP.lu h h = 1 := by unfold MiP.lu; simp
      have h2 := hc.trans (min_le_left _ _)
      rw [h1] at h2; norm_num at h2
    have hM : 2 ≤ M := by
      have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hd
      have h2 := k.M₁_pos
      omega
    have h1 := IrP.big H hhl' hM hs hC R (hc.trans ((min_le_right _ _).trans (min_le_left _ _))) (hc.trans ((min_le_right _ _).trans (min_le_right _ _))) x₀
    refine (h1.congr fun ω => ?_).mono ?_
    · unfold Par.irr
      rw [H.val' (hFl ω) (TaP.fbd_pt hFbl ω), H.val0]
      have e5 : (fun b => (MiP.lu N l : ℂ) * IrP.an l (F ω) b) = Qb N l (F ω).α := by
        funext b; unfold IrP.an
        have e6 : (MiP.lu N l : ℂ) * (5 : ℂ) ^ (N - l) = 1 := by exact_mod_cast (MiP.lu_mul (N := N) (h := l))
        linear_combination (Qb N l (F ω).α b) * e6
      rw [e5]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB) (by positivity)
  · have hs' : SysH N l g s := IrP.sysH_up hhl hl hs (mul_le_of_le_one_right hg.le hε1)
    have h1 := hL.bd s hs' F hFl hFbl x₀
    have h2 : s.NB x₀ (fun _ => f (prj N l x₀) ⟨0, 0, 0⟩) B := by
      refine (Sys.NB.const x₀ _).mono ?_
      have h3 := (hL.bd (SysPt _) (MiP.sysPt_H hg.le) (fun _ => ⟨0, 0, 0⟩) (fun _ => H.critF H.crit0) H.fbd0 x₀).norm_le fun i => i.elim
      exact h3
    have hr : C * MiP.lu l h * MiP.lu N l ≤ C * MiP.lu N l := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hε1) hlu.le
    have h3 := H.sumZ hs' hC (fun x => (R.z x).mono hr) (fun x => (R.z' x).mono hr) x₀
    refine ((h1.sub h2).sub h3).mono ?_
    have h4 : ε₀ ^ 4 ≤ MiP.lu l h ^ 4 := pow_le_pow_left₀ hε₀.le (not_le.1 hc).le 4
    have h5 : Cs * ε₀ ^ 4 = 2 + 16 * C ^ 2 / t ^ 2 := by rw [hCs]; field_simp
    calc B + B + 16 * B * C ^ 2 / t ^ 2 = Cs * ε₀ ^ 4 * B := by rw [h5]; ring
      _ ≤ Cs * MiP.lu l h ^ 4 * B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hCs0) hB
      _ = Cs * B * MiP.lu l h ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB) (by positivity)

end PaperLean

#print axioms PaperLean.extract
#print axioms PaperLean.irrDecay
