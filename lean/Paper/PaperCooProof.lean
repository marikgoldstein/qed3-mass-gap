import PaperCoo
import PaperVaci
import PaperAvProof
import PaperStartProof
import PaperEngProof

/-!
# The variables of a step and holomorphy in several variables: proofs

Proofs of `Osgood` (module `PaperVaci`) and of `EffLin`, `EffCen`, `CoordRaw`, `OneStepA` (module `PaperCoo`). Helper lemmas are in the namespace `PaperLean.CrP`.

* `Osgood`: Cauchy's estimate makes the function Lipschitz (`lipA`) and its partial derivatives too (`lipP`); a change of one coordinate is linear up to a square (`quad`); the changes of the coordinates one after the other give the derivative (`osg_at`).
* `lnk_rel`: the links `lnk (rel u)` are the raw links up to a common factor on every face; `fib_rel` with the face correction. `avu_lnk`: the average of `lnk θ` for small angles is `exp(5 i qbar)`; `fib_lnk`, `effLin`. `effCen`.
* `ratH`: the ratios to the reference bonds are a continuous surjective homomorphism of compact groups, so the Haar measure goes to the Haar measure; `map_arg`; `mp_rel`: the relative angles are independent and uniform. `coordRaw`; `CrP.oneStepA_all` (no integrability needed); `oneStepA`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean
namespace CrP

/-! ## holomorphy in several variables -/

section osg
variable {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z₀ : Fin n → ℂ}

theorem upd_mem {w : Fin n → ℂ} {ρ : ℝ} {i : Fin n} {t : ℂ} (hρ : 0 < ρ) (hw : ∀ j, j ≠ i → dist (w j) (z₀ j) < ρ) (ht : dist t (z₀ i) < ρ) : Function.update w i t ∈ Metric.ball z₀ ρ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hρ]
  intro j
  by_cases h : j = i
  · subst h; simpa using ht
  · simpa [h] using hw j h

theorem crd {w : Fin n → ℂ} {ρ : ℝ} (hw : w ∈ Metric.ball z₀ ρ) (j : Fin n) : dist (w j) (z₀ j) < ρ := lt_of_le_of_lt (dist_le_pi_dist w z₀ j) (Metric.mem_ball.mp hw)

theorem dif_upd {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ w ∈ Metric.ball z₀ ρ, ∀ i, DifferentiableAt ℂ (fun t : ℂ => f (Function.update w i t)) (w i))
    {w : Fin n → ℂ} (hw : w ∈ Metric.ball z₀ ρ) (i : Fin n) {t : ℂ} (ht : dist t (z₀ i) < ρ) : DifferentiableAt ℂ (fun t : ℂ => f (Function.update w i t)) t := by
  have h := hd _ (upd_mem hρ (fun j _ => crd hw j) ht) i
  simpa using h

/-- one coordinate: Lipschitz by Cauchy's estimate. -/
theorem lip1 {r B : ℝ} (hr : 0 < r) (hb : ∀ w ∈ Metric.ball z₀ (4 * r), ‖f w‖ ≤ B) (hd : ∀ w ∈ Metric.ball z₀ (4 * r), ∀ i, DifferentiableAt ℂ (fun t : ℂ => f (Function.update w i t)) (w i))
    {w : Fin n → ℂ} (hw : w ∈ Metric.ball z₀ r) (i : Fin n) {t : ℂ} (ht : dist t (z₀ i) < r) : ‖f (Function.update w i t) - f w‖ ≤ B / r * ‖t - w i‖ := by
  have hw4 : w ∈ Metric.ball z₀ (4 * r) := Metric.ball_subset_ball (by linarith) hw
  have key : ∀ s ∈ Metric.ball (z₀ i) r, ‖deriv (fun t : ℂ => f (Function.update w i t)) s‖ ≤ B / r := by
    intro s hs
    have hs' := Metric.mem_ball.mp hs
    have hin : ∀ x ∈ Metric.closedBall s r, dist x (z₀ i) < 4 * r := by
      intro x hx
      have := dist_triangle x s (z₀ i)
      have hx' := Metric.mem_closedBall.mp hx
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ ?_
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball s hr.ne']
      exact fun x hx => (dif_upd (by linarith) hd hw4 i (hin x hx)).differentiableWithinAt
    · intro x hx
      exact hb _ (upd_mem (by linarith) (fun j _ => crd hw4 j) (hin x (Metric.sphere_subset_closedBall hx)))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun t : ℂ => f (Function.update w i t)) (s := Metric.ball (z₀ i) r) (C := B / r) (x := w i) (y := t)
    (fun x hx => dif_upd (by linarith) hd hw4 i (by have := Metric.mem_ball.mp hx; linarith)) key (convex_ball _ _) (Metric.mem_ball.mpr (crd hw i)) (Metric.mem_ball.mpr ht)
  simpa using h

/-- all coordinates: Lipschitz. -/
theorem lipA {r B : ℝ} (hr : 0 < r) (hb : ∀ w ∈ Metric.ball z₀ (4 * r), ‖f w‖ ≤ B) (hd : ∀ w ∈ Metric.ball z₀ (4 * r), ∀ i, DifferentiableAt ℂ (fun t : ℂ => f (Function.update w i t)) (w i))
    {w w' : Fin n → ℂ} (hw : w ∈ Metric.ball z₀ r) (hw' : w' ∈ Metric.ball z₀ r) : ‖f w' - f w‖ ≤ n * (B / r) * dist w' w := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hb z₀ (Metric.mem_ball_self (by linarith)))
  have hmem : ∀ s : Finset (Fin n), s.piecewise w' w ∈ Metric.ball z₀ r := by
    intro s
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    by_cases h : j ∈ s
    · simpa [h] using crd hw' j
    · simpa [h] using crd hw j
  have H : ∀ s : Finset (Fin n), ‖f (s.piecewise w' w) - f w‖ ≤ s.card * (B / r) * dist w' w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, card_insert_of_notMem hi]
      have h1 := lip1 hr hb hd (hmem s) i (crd hw' i)
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi, ← dist_eq_norm (w' i)] at h1
      have h2 : B / r * dist (w' i) (w i) ≤ B / r * dist w' w := mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) (by positivity)
      have h3 := norm_add_le (f (Function.update (s.piecewise w' w) i (w' i)) - f (s.piecewise w' w)) (f (s.piecewise w' w) - f w)
      rw [sub_add_sub_cancel] at h3
      push_cast
      nlinarith
  have := H univ
  simpa using this

/-- the partial derivatives are Lipschitz. -/
theorem lipP {ρ L : ℝ} (hρ : 0 < ρ) (hL : ∀ w ∈ Metric.ball z₀ (2 * ρ), ∀ w' ∈ Metric.ball z₀ (2 * ρ), ‖f w' - f w‖ ≤ L * dist w' w)
    (hd : ∀ w ∈ Metric.ball z₀ (2 * ρ), ∀ i, DifferentiableAt ℂ (fun t : ℂ => f (Function.update w i t)) (w i))
    {w w' : Fin n → ℂ} (hw : w ∈ Metric.ball z₀ ρ) (hw' : w' ∈ Metric.ball z₀ ρ) (i : Fin n) :
    ‖deriv (fun t : ℂ => f (Function.update w' i t)) (w' i) - deriv (fun t : ℂ => f (Function.update w i t)) (w i)‖ ≤ |L| * dist w' w / (ρ / 2) := by
  have hin : ∀ u ∈ Metric.ball z₀ ρ, ∀ x ∈ Metric.closedBall (0 : ℂ) (ρ / 2), dist (u i + x) (z₀ i) < 2 * ρ := by
    intro u hu x hx
    have h1 := crd hu i
    have h2 : ‖x‖ ≤ ρ / 2 := by simpa using hx
    have h3 := dist_triangle (u i + x) (u i) (z₀ i)
    have h4 : dist (u i + x) (u i) = ‖x‖ := by simp [dist_eq_norm]
    linarith
  have h2 : ∀ u ∈ Metric.ball z₀ ρ, u ∈ Metric.ball z₀ (2 * ρ) := fun u hu => Metric.ball_subset_ball (by linarith) hu
  have hD : ∀ u ∈ Metric.ball z₀ ρ, ∀ x ∈ Metric.closedBall (0 : ℂ) (ρ / 2), HasDerivAt (fun x : ℂ => f (Function.update u i (u i + x))) (deriv (fun t : ℂ => f (Function.update u i t)) (u i + x)) x := by
    intro u hu x hx
    exact HasDerivAt.comp_const_add (u i) x (dif_upd (by linarith) hd (h2 u hu) i (hin u hu x hx)).hasDerivAt
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (ρ / 2) := Metric.mem_closedBall_self (by linarith)
  have e : deriv (fun x : ℂ => f (Function.update w' i (w' i + x)) - f (Function.update w i (w i + x))) 0 =
      deriv (fun t : ℂ => f (Function.update w' i t)) (w' i) - deriv (fun t : ℂ => f (Function.update w i t)) (w i) := by
    have := ((hD w' hw' 0 h0).fun_sub (hD w hw 0 h0)).deriv
    simpa using this
  rw [← e]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by linarith)]
    exact fun x hx => ((hD w' hw' x hx).sub (hD w hw x hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := Metric.sphere_subset_closedBall hx
    refine (hL _ (upd_mem (by linarith) (fun j _ => crd (h2 w hw) j) (hin w hw x hx')) _ (upd_mem (by linarith) (fun j _ => crd (h2 w' hw') j) (hin w' hw' x hx'))).trans ?_
    refine mul_le_mul (le_abs_self L) ?_ dist_nonneg (abs_nonneg _)
    refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
    by_cases h : j = i
    · subst h; simpa using dist_le_pi_dist w' w j
    · simpa [h] using dist_le_pi_dist w' w j

/-- the change of one coordinate, to second order. -/
theorem quad {ρ C : ℝ} (hρ : 0 < ρ) (hC : ∀ w ∈ Metric.ball z₀ ρ, ∀ w' ∈ Metric.ball z₀ ρ, ∀ i, ‖deriv (fun t : ℂ => f (Function.update w' i t)) (w' i) - deriv (fun t : ℂ => f (Function.update w i t)) (w i)‖ ≤ C * dist w' w)
    (hC0 : 0 ≤ C) (hd : ∀ w ∈ Metric.ball z₀ ρ, ∀ i, DifferentiableAt ℂ (fun t : ℂ => f (Function.update w i t)) (w i))
    {w : Fin n → ℂ} (hw : w ∈ Metric.ball z₀ ρ) (i : Fin n) {t : ℂ} (ht : dist t (z₀ i) < ρ) :
    ‖f (Function.update w i t) - f w - (t - w i) * deriv (fun t : ℂ => f (Function.update w i t)) (w i)‖ ≤ C * ‖t - w i‖ ^ 2 := by
  set d := deriv (fun t : ℂ => f (Function.update w i t)) (w i) with hd0
  have hin : ∀ x ∈ segment ℝ (w i) t, dist x (z₀ i) < ρ := fun x hx => Metric.mem_ball.mp ((convex_ball (z₀ i) ρ).segment_subset (Metric.mem_ball.mpr (crd hw i)) (Metric.mem_ball.mpr ht) hx)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun t : ℂ => f (Function.update w i t) - t * d) (f' := fun x => deriv (fun t : ℂ => f (Function.update w i t)) x - 1 * d)
    (s := segment ℝ (w i) t) (C := C * ‖t - w i‖) (x := w i) (y := t)
    (fun x hx => ((dif_upd hρ hd hw i (hin x hx)).hasDerivAt.sub ((hasDerivAt_id x).mul_const d)).hasDerivWithinAt) ?_ (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  · simp only [Function.update_eq_self] at h
    have e : f (Function.update w i t) - f w - (t - w i) * d = f (Function.update w i t) - t * d - (f w - w i * d) := by ring
    rw [e]; refine h.trans (le_of_eq ?_); ring
  · intro x hx
    have h1 := hC w hw _ (upd_mem hρ (fun j _ => crd hw j) (hin x hx)) i
    simp only [Function.update_idem, Function.update_self] at h1
    rw [one_mul]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine (dist_pi_le_iff (norm_nonneg _)).mpr fun j => ?_
    by_cases h : j = i
    · subst h
      rw [Function.update_self, dist_eq_norm]
      exact norm_sub_le_of_mem_segment hx
    · simp [h]

theorem osg_at {r B : ℝ} (hr : 0 < r) (hb : ∀ w ∈ Metric.ball z₀ (4 * r), ‖f w‖ ≤ B) (hd : ∀ w ∈ Metric.ball z₀ (4 * r), ∀ i, DifferentiableAt ℂ (fun t : ℂ => f (Function.update w i t)) (w i)) : DifferentiableAt ℂ f z₀ := by
  set L := n * (B / r) with hL
  set ρ := r / 2 with hρd
  have hρ : 0 < ρ := by positivity
  have h2 : 2 * ρ = r := by rw [hρd]; ring
  set C := |L| / (ρ / 2) with hCd
  have hC0 : 0 ≤ C := by positivity
  have hC : ∀ w ∈ Metric.ball z₀ ρ, ∀ w' ∈ Metric.ball z₀ ρ, ∀ i, ‖deriv (fun t : ℂ => f (Function.update w' i t)) (w' i) - deriv (fun t : ℂ => f (Function.update w i t)) (w i)‖ ≤ C * dist w' w := by
    intro w hw w' hw' i
    have := lipP (L := L) hρ (by rw [h2]; exact fun w hw w' hw' => lipA hr hb hd hw hw') (by rw [h2]; exact fun w hw => hd w (Metric.ball_subset_ball (by linarith) hw)) hw hw' i
    refine this.trans (le_of_eq ?_); rw [hCd]; ring
  have hdρ : ∀ w ∈ Metric.ball z₀ ρ, ∀ i, DifferentiableAt ℂ (fun t : ℂ => f (Function.update w i t)) (w i) := fun w hw => hd w (Metric.ball_subset_ball (by linarith) hw)
  set p : Fin n → ℂ := fun i => deriv (fun t : ℂ => f (Function.update z₀ i t)) (z₀ i) with hp
  have hz : z₀ ∈ Metric.ball z₀ ρ := Metric.mem_ball_self hρ
  have T : ∀ h : Fin n → ℂ, ‖h‖ < ρ → ∀ s : Finset (Fin n), ‖f (s.piecewise (z₀ + h) z₀) - f z₀ - ∑ i ∈ s, h i * p i‖ ≤ s.card * (2 * C) * ‖h‖ ^ 2 := by
    intro h hh s
    have hds : ∀ s : Finset (Fin n), dist (s.piecewise (z₀ + h) z₀) z₀ ≤ ‖h‖ := by
      intro s
      refine (dist_pi_le_iff (norm_nonneg _)).mpr fun j => ?_
      by_cases hj : j ∈ s
      · simpa [hj] using norm_le_pi_norm h j
      · simp [hj]
    have hmem : ∀ s : Finset (Fin n), s.piecewise (z₀ + h) z₀ ∈ Metric.ball z₀ ρ := fun s => Metric.mem_ball.mpr (lt_of_le_of_lt (hds s) hh)
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, card_insert_of_notMem hi, sum_insert hi]
      have hhi := norm_le_pi_norm h i
      have hlt : dist ((z₀ + h) i) (z₀ i) < ρ := by simpa using lt_of_le_of_lt hhi hh
      have h1 := quad hρ hC hC0 hdρ (hmem s) i hlt
      have h3 := hC z₀ hz _ (hmem s) i
      set w := s.piecewise (z₀ + h) z₀ with hwd
      have hwi : w i = z₀ i := Finset.piecewise_eq_of_notMem _ _ _ hi
      have e1 : (z₀ + h) i - w i = h i := by rw [hwi]; simp
      rw [e1] at h1
      set d := deriv (fun t : ℂ => f (Function.update w i t)) (w i) with hdd
      have e : f (Function.update w i ((z₀ + h) i)) - f z₀ - (h i * p i + ∑ i ∈ s, h i * p i) =
          (f (Function.update w i ((z₀ + h) i)) - f w - h i * d) + h i * (d - p i) + (f w - f z₀ - ∑ i ∈ s, h i * p i) := by ring
      rw [e]
      have h4 : ‖h i * (d - p i)‖ ≤ ‖h‖ * (C * ‖h‖) := by
        rw [norm_mul]
        exact mul_le_mul hhi (h3.trans (mul_le_mul_of_nonneg_left (hds s) hC0)) (norm_nonneg _) (norm_nonneg _)
      have h5 : C * ‖h i‖ ^ 2 ≤ C * ‖h‖ ^ 2 := by gcongr
      refine (norm_add₃_le).trans ?_
      push_cast
      nlinarith
  have hF : HasFDerivAt f (∑ i, p i • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)) z₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : Fin n → ℂ => ‖h‖ ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound (n * (2 * C)) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hρ] with h hh
      have := T h (by simpa using hh) univ
      simp only [Finset.piecewise_univ, card_univ, Fintype.card_fin] at this
      have e : (∑ i, p i • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)) h = ∑ i, h i * p i := by
        simp [mul_comm]
      rw [e]
      simpa using this
    · have := Asymptotics.isLittleO_norm_pow_id (E' := Fin n → ℂ) (n := 2) (by norm_num)
      exact this
  exact hF.differentiableAt

end osg
end CrP

theorem osgood : Osgood := by
  intro n U f hU hb hd z hz
  obtain ⟨r₁, h1, B, hB⟩ := hb z hz
  obtain ⟨r₂, h2, hr₂⟩ := Metric.isOpen_iff.mp hU z hz
  have hr : 0 < min r₁ r₂ / 4 := by positivity
  have e : 4 * (min r₁ r₂ / 4) = min r₁ r₂ := by ring
  refine (CrP.osg_at (B := B) hr ?_ ?_).differentiableWithinAt
  · rw [e]; exact fun w hw => hB w (Metric.ball_subset_ball (min_le_left _ _) hw)
  · rw [e]; exact fun w hw => hd w (hr₂ (Metric.ball_subset_ball (min_le_right _ _) hw))

noncomputable section

namespace CrP

/-! ## the links `lnk θ` and the relative angles -/

section alg
variable {n : ℕ}

theorem lnk_free (θ : frB n → ℝ) (b : frB n) : lnk θ b.1 = Circle.exp (θ b) := by
  unfold lnk; exact dite_eq_left b.2

theorem lnk_not (θ : frB n → ℝ) {b : Bo (5 * n)} (h : b ∈ treeB n ∨ b ∈ fcB n) : lnk θ b = 1 := by
  unfold lnk; exact dite_eq_right fun h' => h.elim h'.1 h'.2

theorem lnk_exp [NeZero n] (θ : frB n → ℝ) (b : Bo (5 * n)) : (lnk θ b : ℂ) = Complex.exp (Complex.I * EnG.ext0 (fun b => (θ b : ℂ)) b) := by
  by_cases h : b ∉ treeB n ∧ b ∉ fcB n
  · have h1 := lnk_free θ ⟨b, h⟩
    have h2 : EnG.ext0 (fun b => (θ b : ℂ)) b = θ ⟨b, h⟩ := EnG.ext0_free _ ⟨b, h⟩
    rw [show lnk θ b = _ from h1, h2, Circle.coe_exp, mul_comm]
  · have h1 : lnk θ b = 1 := by unfold lnk; exact dite_eq_right h
    have h2 : EnG.ext0 (fun b => (θ b : ℂ)) b = 0 := by unfold EnG.ext0; exact dite_eq_right h
    rw [h1, h2]; simp

theorem setT_lnk (θ : frB n → ℝ) : setT (lnk θ) = lnk θ := by
  funext b
  by_cases h : b ∈ treeB n
  · rw [AvP.setT_tree _ h, lnk_not θ (Or.inl h)]
  · rw [AvP.setT_off _ h]

theorem fc_face {b : Bo (5 * n)} (h : b ∈ fcB n) : (off b.1 b.2 : ℕ) = 4 := h.1

variable [NeZero n]

/-- the ratio of a link of a face to the reference bond is a face correction. -/
theorem lnk_rel (u : Bo (5 * n) → Circle) (b : Bo (5 * n)) (hb : b ∉ treeB n) :
    lnk (rel u) b = if (off b.1 b.2 : ℕ) = 4 then (u (refB b))⁻¹ * u b else u b := by
  by_cases h : b ∈ fcB n
  · rw [lnk_not _ (Or.inr h), ite_eq_left h.1, EnG.refB_fix h, inv_mul_cancel]
  · have h1 := lnk_free (rel u) ⟨b, hb, h⟩
    rw [show lnk (rel u) b = _ from h1]
    unfold rel
    rw [Circle.exp_arg]
    split_ifs with h2
    · rw [mul_comm]
    · rfl

theorem avuC_lnk_rel (u : Bo (5 * n) → Circle) (c : Bo n) : avuC (setT (lnk (rel u))) c = (u (pt c.1 (EnG.t0 c.2), c.2))⁻¹ * avuC (setT u) c := by
  apply Circle.coe_injective
  rw [Circle.coe_mul, AvP.avuC_coe, AvP.avuC_coe]
  have h : cl (setT (lnk (rel u))) = AvP.fc (fun c : Bo n => (((u (pt c.1 (EnG.t0 c.2), c.2))⁻¹ : Circle) : ℂ)) (cl (setT u)) := by
    funext b
    unfold AvP.fc cl
    rw [setT_lnk]
    by_cases hb : b ∈ treeB n
    · rw [lnk_not _ (Or.inl hb), AvP.setT_tree _ hb, ite_eq_right (EnG.tree_off hb)]
    · rw [lnk_rel u b hb, AvP.setT_off _ hb]
      split_ifs
      · rw [Circle.coe_mul]; rfl
      · rfl
  rw [h, AvP.avu_fc fun b => Circle.coe_ne_zero _]

theorem fib_rel (v : Bo n → Circle) (u : Bo (5 * n) → Circle) : fib v u = fib v (lnk (rel u)) := by
  funext b
  by_cases h : (off b.1 b.2 : ℕ) = 4
  · have hb := AvP.setT_mul_face h
    rw [AvP.fib_face v _ h, AvP.fib_face v _ h, avuC_lnk_rel, setT_lnk, lnk_rel u b hb, ite_eq_left h, AvP.setT_off _ hb,
      show (pt (bl b.1) (EnG.t0 b.2), b.2) = refB b from rfl]
    have e : ∀ v q r x : Circle, v * q⁻¹ * x = v * (r⁻¹ * q)⁻¹ * (r⁻¹ * x) := by
      intro v q r x
      rw [mul_inv, inv_inv]
      calc v * q⁻¹ * x = v * q⁻¹ * x * (r * r⁻¹) := by rw [mul_inv_cancel, mul_one]
        _ = _ := by ac_rfl
    exact e _ _ _ _
  · rw [AvP.fib_in v _ h, AvP.fib_in v _ h, setT_lnk]
    by_cases hb : b ∈ treeB n
    · rw [AvP.setT_tree _ hb, lnk_not _ (Or.inl hb)]
    · rw [lnk_rel u b hb, ite_eq_right h, AvP.setT_off _ hb]

theorem rel_lnk (θ : frB n → ℝ) (hθ : θ ∈ boxA n) : rel (lnk θ) = θ := by
  funext b
  unfold rel
  have h : (if (off b.1.1 b.1.2 : ℕ) = 4 then lnk θ b.1 * (lnk θ (refB b.1))⁻¹ else lnk θ b.1) = Circle.exp (θ b) := by
    rw [lnk_not θ (b := refB b.1) (Or.inr (EnG.refB_mem _)), inv_one, mul_one, ite_self, lnk_free]
  rw [h]
  exact Circle.arg_exp (hθ b).1 (hθ b).2

omit [NeZero n] in
theorem rel_box (u : Bo (5 * n) → Circle) : rel u ∈ boxA n := fun _ => ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

omit [NeZero n] in
theorem meas_lnk : Measurable (lnk (n := n)) := by
  refine measurable_pi_iff.mpr fun b => ?_
  by_cases h : b ∉ treeB n ∧ b ∉ fcB n
  · have : (fun θ : frB n → ℝ => lnk θ b) = fun θ => Circle.exp (θ ⟨b, h⟩) := by funext θ; exact lnk_free θ ⟨b, h⟩
    rw [this]
    exact Circle.exp.continuous.measurable.comp (measurable_pi_apply _)
  · have : (fun θ : frB n → ℝ => lnk θ b) = fun _ => 1 := by funext θ; unfold lnk; exact dite_eq_right h
    rw [this]; exact measurable_const

/-! ## linearity near a centre -/

omit [NeZero n] in
theorem ext0_add (θ y : frB n → ℝ) (b : Bo (5 * n)) : EnG.ext0 (fun b => ((θ b + y b : ℝ) : ℂ)) b = EnG.ext0 (fun b => (θ b : ℂ)) b + EnG.ext0 (fun b => (y b : ℂ)) b := by
  unfold EnG.ext0
  split_ifs <;> simp

omit [NeZero n] in
theorem ext0_im (θ : frB n → ℝ) (b : Bo (5 * n)) : (EnG.ext0 (fun b => (θ b : ℂ)) b).im = 0 := by
  unfold EnG.ext0
  split_ifs <;> simp

omit [NeZero n] in
theorem ext0_re (θ : frB n → ℝ) (b : Bo (5 * n)) : ((EnG.ext0 (fun b => (θ b : ℂ)) b).re : ℂ) = EnG.ext0 (fun b => (θ b : ℂ)) b :=
  Complex.ext (by simp) (by rw [Complex.ofReal_im, ext0_im])

omit [NeZero n] in
theorem qbar_im (A : Bo (5 * n) → ℂ) (hA : ∀ b, (A b).im = 0) (c : Bo n) : (qbar A c).im = 0 := by
  have h1 : ((1 / 625 : ℂ)).im = 0 := by norm_num
  rw [qbar, Complex.mul_im, AlP.sum_im _ _ fun t => AlP.sum_im _ _ fun s => hA _, h1]; simp

theorem extB_re (y : frB n → ℝ) (b : Bo (5 * n)) : ((extB (fun b => (y b : ℂ)) b).re : ℂ) = extB (fun b => (y b : ℂ)) b := by
  refine Complex.ext (by simp) ?_
  rw [Complex.ofReal_im, EnG.extB_eq, EnG.faceF]
  have h5 : ((5 : ℂ)).im = 0 := by norm_num
  split_ifs
  · rw [Complex.sub_im, ext0_im, Complex.mul_im, qbar_im _ (ext0_im y), h5]; simp
  · simp [ext0_im]

theorem run_tree_sum (A : Bo (5 * n) → ℂ) (hA : ∀ b ∈ treeB n, A b = 0) (y : Si n) (t : Offs) (μ : Fin 3) (s : ℕ)
    (hs : (t μ : ℕ) + s ≤ 4) (h0 : ∀ i, i < μ → (t i : ℕ) = 0) : ∑ j ∈ range s, A (pt y t + j • ev (5 * n) μ, μ) = 0 := by
  refine sum_eq_zero fun j hj => hA _ ?_
  have hj := mem_range.mp hj
  rw [AvP.pt_step y t μ j (by omega)]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [AvP.off_pt]; simp only [Function.update_self]; omega
  · rw [AvP.off_pt, Function.update_of_ne (ne_of_lt hi)]; exact h0 i hi

theorem treeS_tree (A : Bo (5 * n) → ℂ) (hA : ∀ b ∈ treeB n, A b = 0) (y : Si n) (t : Offs) : treeS A y t = 0 := by
  unfold treeS
  rw [AvP.corner_leg21, AvP.corner_leg2, corner, run_tree_sum A hA, run_tree_sum A hA, run_tree_sum A hA]
  · simp
  · simpa using AvP.le4 (t 0)
  · intro i hi; exact absurd hi (by simp)
  · simpa using AvP.le4 (t 1)
  · intro i hi; fin_cases i <;> simp_all
  · simpa using AvP.le4 (t 2)
  · intro i hi; simp

/-- the average of the links `lnk θ` at a coarse bond with small angles around it. -/
theorem avu_lnk (θ : frB n → ℝ) (c : Bo n) (h : ∀ b : frB n, (bl b.1.1 = c.1 ∨ bl b.1.1 = c.1 + ev n c.2) → |θ b| ≤ 1 / 50) :
    avu (cl (lnk θ)) c = Complex.exp (Complex.I * (5 * qbar (EnG.ext0 fun b => (θ b : ℂ)) c)) := by
  set A := EnG.ext0 (fun b => (θ b : ℂ)) with hA
  have h0 : ∀ b ∈ treeB n, A b = 0 := fun b hb => EnG.ext0_tree _ hb
  have h1 : cl (lnk θ) = fun b => Complex.exp (Complex.I * A b) := funext fun b => lnk_exp θ b
  have hb : ∀ t : Offs, ‖∑ s ∈ range 5, A (pt c.1 t + s • ev (5 * n) c.2, c.2)‖ ≤ 1 := by
    intro t
    have h2 : ∀ s ∈ range 5, ‖A (pt c.1 t + s • ev (5 * n) c.2, c.2)‖ ≤ 1 / 50 := by
      intro s hs
      have hs := mem_range.mp hs
      have ht := (t c.2).isLt
      by_cases hf : (pt c.1 t + s • ev (5 * n) c.2, c.2) ∉ treeB n ∧ (pt c.1 t + s • ev (5 * n) c.2, c.2) ∉ fcB n
      · have e : A (pt c.1 t + s • ev (5 * n) c.2, c.2) = θ ⟨_, hf⟩ := EnG.ext0_free _ ⟨_, hf⟩
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        refine h _ ?_
        by_cases h5 : (t c.2 : ℕ) + s < 5
        · left; show bl (pt c.1 t + s • ev (5 * n) c.2) = c.1
          rw [AvP.pt_step c.1 t c.2 s h5, AvP.bl_pt]
        · right; show bl (pt c.1 t + s • ev (5 * n) c.2) = c.1 + ev n c.2
          rw [AvP.pt_step' c.1 t c.2 s (by omega) (by omega), AvP.bl_pt]
      · have e : A (pt c.1 t + s • ev (5 * n) c.2, c.2) = 0 := by rw [hA]; unfold EnG.ext0; exact dite_eq_right hf
        rw [e, norm_zero]; norm_num
    refine (norm_sum_le _ _).trans ((sum_le_sum h2).trans ?_)
    rw [sum_const, card_range]; norm_num
  rw [h1, AlP.avu_exp A c]
  · simp [AlP.tm, treeS_tree A h0]
  · intro t
    rw [treeS_tree A h0, treeS_tree A h0, zero_add, sub_zero]
    refine lt_of_le_of_lt (norm_sub_le _ _) ?_
    have := hb t
    have := hb fun _ => 0
    rw [show pt c.1 (fun _ => 0) = corner c.1 from rfl] at this
    linarith

/-- the links of a step on a face, for small angles. -/
theorem fib_lnk (v : Bo n → Circle) (θ : frB n → ℝ) (b : Bo (5 * n)) (hb : (off b.1 b.2 : ℕ) = 4)
    (h : ∀ b' : frB n, (bl b'.1.1 = bl b.1 ∨ bl b'.1.1 = bl b.1 + ev n b.2) → |θ b'| ≤ 1 / 50) :
    (fib v (lnk θ) b : ℂ) = v (bl b.1, b.2) * Complex.exp (Complex.I * extB (fun b => (θ b : ℂ)) b) := by
  rw [AvP.fib_face v _ hb, setT_lnk, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, AvP.avuC_coe, avu_lnk θ (bl b.1, b.2) h, lnk_exp, mul_assoc,
    ← Complex.exp_neg, ← Complex.exp_add, EnG.extB_eq, EnG.faceF, ite_eq_left hb]
  congr 2; ring

theorem extB_add (θ y : frB n → ℝ) (b : Bo (5 * n)) : extB (fun b => ((θ b + y b : ℝ) : ℂ)) b = extB (fun b => (θ b : ℂ)) b + extB (fun b => (y b : ℂ)) b := by
  have h : ∀ c : Bo n, qbar (EnG.ext0 fun b => ((θ b + y b : ℝ) : ℂ)) c = qbar (EnG.ext0 fun b => (θ b : ℂ)) c + qbar (EnG.ext0 fun b => (y b : ℂ)) c := by
    intro c
    simp only [qbar, ext0_add, sum_add_distrib, mul_add]
  rw [EnG.extB_eq, EnG.extB_eq, EnG.extB_eq, ext0_add]
  unfold EnG.faceF
  split_ifs
  · rw [h]; ring
  · ring

end alg
end CrP

theorem effLin : EffLin := by
  intro n _ v θ y
  refine ⟨fun b hb => ?_, fun b' h b hbb hb => ?_⟩
  · rw [AvP.fib_in v _ hb, AvP.fib_in v _ hb, CrP.setT_lnk, CrP.setT_lnk]
    apply Circle.coe_injective
    rw [Circle.coe_mul, CrP.lnk_exp, CrP.lnk_exp, Circle.coe_exp, CrP.extB_re, ← Complex.exp_add, CrP.ext0_add, EnG.extB_eq, EnG.faceF, ite_eq_right hb]
    congr 1; ring
  · subst hbb
    apply Circle.coe_injective
    rw [Circle.coe_mul, CrP.fib_lnk v (fun b => θ b + y b) b hb, CrP.fib_lnk v θ b hb, Circle.coe_exp, CrP.extB_re, CrP.extB_add, mul_assoc, ← Complex.exp_add]
    · congr 2; ring
    · intro b' hb'
      exact ((h b' hb').1).trans (by norm_num)
    · intro b' hb'
      have h1 := h b' hb'
      exact (abs_add_le _ _).trans (by linarith)

theorem effCen : EffCen := by
  intro n _ u hu
  have h1 : setT u = u := by
    funext b
    by_cases h : b ∈ treeB n
    · rw [AvP.setT_tree _ h]
      apply Circle.coe_injective
      exact (((AvP.axial_iff _).1 hu b h).trans Circle.coe_one.symm).symm
    · exact AvP.setT_off _ h
  rw [← CrP.fib_rel]
  funext b
  by_cases h : (off b.1 b.2 : ℕ) = 4
  · rw [AvP.fib_face _ _ h, h1, mul_inv_cancel, one_mul]
  · rw [AvP.fib_in _ _ h, h1]

namespace CrP

/-! ## the measures -/

section mea
variable {n : ℕ}

/-- the image of the Haar measure of the circle under the angle. -/
theorem map_arg : Measure.map (fun c : Circle => Complex.arg (c : ℂ)) haarC = ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi) := by
  have hpi := Real.pi_pos
  have h := StP.map_exp one_pos
  simp only [div_one, one_mul] at h
  have hm : Measurable fun B : ℝ => Circle.exp B := Circle.exp.continuous.measurable
  have ha : Measurable fun c : Circle => Complex.arg (c : ℂ) := Complex.measurable_arg.comp AvP.continuous_coeC.measurable
  have h0 : haarC = ENNReal.ofReal ((2 * Real.pi)⁻¹) • Measure.map (fun B : ℝ => Circle.exp B) ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rw [h, smul_smul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  rw [h0, Measure.map_smul, Measure.map_map ha hm]
  on_goal 2 => exact ha.aemeasurable
  congr 1
  have e : (fun c : Circle => Complex.arg (c : ℂ)) ∘ (fun B : ℝ => Circle.exp B) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with B hB
    exact Circle.arg_exp hB.1 hB.2
  rw [Measure.map_congr e, Measure.map_id]

/-- the ratios to the reference bonds: a homomorphism of compact groups. -/
def ratH (n : ℕ) : (Bo (5 * n) → Circle) →* (frB n → Circle) where
  toFun u b := if (off b.1.1 b.1.2 : ℕ) = 4 then u b.1 * (u (refB b.1))⁻¹ else u b.1
  map_one' := by funext b; simp
  map_mul' u w := by
    funext b
    simp only [Pi.mul_apply]
    split_ifs
    · rw [mul_inv]; ac_rfl
    · rfl

theorem rel_ratH (u : Bo (5 * n) → Circle) (b : frB n) : rel u b = Complex.arg (ratH n u b : ℂ) := rfl

theorem ratH_cont : Continuous (ratH n) := by
  refine continuous_pi fun b => ?_
  show Continuous fun u : Bo (5 * n) → Circle => if (off b.1.1 b.1.2 : ℕ) = 4 then u b.1 * (u (refB b.1))⁻¹ else u b.1
  split_ifs
  · exact (continuous_apply _).mul (continuous_apply _).inv
  · exact continuous_apply _

variable [NeZero n]

theorem ratH_surj : Function.Surjective (ratH n) := by
  intro w
  refine ⟨fun b => if hb : b ∉ treeB n ∧ b ∉ fcB n then w ⟨b, hb⟩ else 1, ?_⟩
  funext b
  have h1 : (if hb : refB b.1 ∉ treeB n ∧ refB b.1 ∉ fcB n then w ⟨refB b.1, hb⟩ else 1) = 1 := dite_eq_right fun h => h.2 (EnG.refB_mem _)
  have h2 : (if hb : b.1 ∉ treeB n ∧ b.1 ∉ fcB n then w ⟨b.1, hb⟩ else 1) = w b := dite_eq_left b.2
  have h3 : ∀ x y : Circle, y = 1 → x = w b → (if (off b.1.1 b.1.2 : ℕ) = 4 then x * y⁻¹ else x) = w b := by
    intro x y hy hx
    rw [hy, hx, inv_one, mul_one, ite_self]
  exact h3 _ _ h1 h2

theorem mp_ratH : MeasurePreserving (ratH n) (Measure.pi fun _ => haarC) (Measure.pi fun _ => haarC) :=
  MonoidHom.measurePreserving ratH_cont ratH_surj (by rw [measure_univ, measure_univ])

omit [NeZero n] in
theorem box_pi : boxA n = Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi := by
  ext θ; simp [boxA]

theorem meas_box : MeasurableSet (boxA n) := by
  rw [box_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- **the relative angles are independent and uniform.** -/
theorem mp_rel : MeasurePreserving (rel (n := n)) (Measure.pi fun _ => haarC) (ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card (frB n)) • (volume : Measure (frB n → ℝ)).restrict (boxA n)) := by
  have hpi := Real.pi_pos
  have ha : Measurable fun c : Circle => Complex.arg (c : ℂ) := Complex.measurable_arg.comp AvP.continuous_coeC.measurable
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hs : IsFiniteMeasure (ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h := measurePreserving_pi (fun _ : frB n => haarC) (fun _ : frB n => ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))
    (f := fun _ c => Complex.arg (c : ℂ)) fun _ => ⟨ha, map_arg⟩
  have e : Measure.pi (fun _ : frB n => ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card (frB n)) • (volume : Measure (frB n → ℝ)).restrict (boxA n) := by
    rw [StP.pi_sm _ ENNReal.ofReal_ne_top, ← Measure.restrict_pi_pi, ← box_pi, ← ENNReal.ofReal_pow (by positivity), volume_pi]
  rw [e] at h
  have h' := h.comp (mp_ratH (n := n))
  have e' : (fun (a : frB n → Circle) (i : frB n) => Complex.arg (a i : ℂ)) ∘ (ratH n) = rel := by
    funext u b; exact (rel_ratH u b).symm
  rw [e'] at h'
  exact h'

omit [NeZero n] in
theorem meas_fib_lnk (v : Bo n → Circle) : Measurable fun θ : frB n → ℝ => fib v (lnk θ) := by
  have h1 : Measurable fun θ : frB n → ℝ => ((v, lnk θ) : (Bo n → Circle) × (Bo (5 * n) → Circle)) := measurable_const.prodMk meas_lnk
  have h2 := (AvP.meas_fib (n := n)).comp h1
  exact h2

theorem lint_rel (f : (frB n → ℝ) → ℝ≥0∞) (hf : Measurable f) : ∫⁻ u : Bo (5 * n) → Circle, f (rel u) ∂(Measure.pi fun _ => haarC) =
    ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card (frB n)) * ∫⁻ θ in boxA n, f θ := by
  rw [mp_rel.lintegral_comp hf, lintegral_smul_measure, smul_eq_mul]

end mea
end CrP

theorem coordRaw : CoordRaw := fun n _ => ⟨CrP.fib_rel, CrP.rel_box, CrP.rel_lnk, CrP.mp_rel.measurable, CrP.meas_lnk, fun f hf v => by
    rw [← CrP.lint_rel (fun θ => f (fib v (lnk θ))) (hf.comp (CrP.meas_fib_lnk v))]
    exact lintegral_congr fun u => by rw [← CrP.fib_rel], CrP.lint_rel⟩

/-- `OneStepA` without the hypothesis of integrability. -/
theorem CrP.oneStepA_all (n : ℕ) [NeZero n] (F : Yy (5 * n) → Yy n → ℂ) (hF : Measurable fun p : Yy (5 * n) × Yy n => F p.1 p.2) (Y' : Yy n) :
    ∫ Y, F (eff Y' Y) Y' ∂(volY (5 * n)) = (((2 * Real.pi)⁻¹ ^ Fintype.card (frB n) : ℝ) : ℂ) * ∫ p in Set.univ ×ˢ boxA n, F (p.1, fib Y'.2 (lnk p.2)) Y' ∂((volume : Measure (Si (5 * n) → ℂ)).prod (volume : Measure (frB n → ℝ))) := by
  have hpi := Real.pi_pos
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card (frB n)) with hc
  have h1 : Measure.map (Prod.map id (rel (n := n))) (volY (5 * n)) = c • ((volume : Measure (Si (5 * n) → ℂ)).prod (volume : Measure (frB n → ℝ))).restrict (Set.univ ×ˢ boxA n) := by
    have h2 : IsFiniteMeasure (c • (volume : Measure (frB n → ℝ)).restrict (boxA n)) := ⟨by
      rw [← CrP.mp_rel.map_eq, Measure.map_apply CrP.mp_rel.measurable MeasurableSet.univ, Set.preimage_univ]; exact measure_lt_top _ _⟩
    rw [volY, ← Measure.map_prod_map _ _ measurable_id CrP.mp_rel.measurable, Measure.map_id, CrP.mp_rel.map_eq, Measure.prod_smul_right, ← Measure.prod_restrict, Measure.restrict_univ]
  have hG : Measurable fun p : (Si (5 * n) → ℂ) × (frB n → ℝ) => F (p.1, fib Y'.2 (lnk p.2)) Y' :=
    hF.comp ((measurable_fst.prodMk ((CrP.meas_fib_lnk Y'.2).comp measurable_snd)).prodMk measurable_const)
  have h3 := integral_map (μ := volY (5 * n)) (φ := Prod.map id (rel (n := n))) (measurable_id.prodMap CrP.mp_rel.measurable).aemeasurable (f := fun p => F (p.1, fib Y'.2 (lnk p.2)) Y') hG.aestronglyMeasurable
  rw [h1, integral_smul_measure, hc, ENNReal.toReal_ofReal (by positivity)] at h3
  rw [← Complex.real_smul, h3]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  show F (Y.1, fib Y'.2 Y.2) Y' = F (Y.1, fib Y'.2 (lnk (rel Y.2))) Y'
  rw [← CrP.fib_rel]

theorem oneStepA : OneStepA := fun n _ F hF Y' _ => CrP.oneStepA_all n F hF Y'

end

end PaperLean

#print axioms PaperLean.coordRaw
#print axioms PaperLean.effLin
#print axioms PaperLean.effCen
#print axioms PaperLean.oneStepA
#print axioms PaperLean.osgood
