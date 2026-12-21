import PaperTool
import PaperPolyProof

/-!
# Proof of `CombesThomas`, `NBLimit` and `Shoot`

* `labels`: sums of `exp(-t d)` over the labels. `schur`, `conj_decay`, `ct_first`: the conjugated form `exp(ρ u - ρ u') B u u'` keeps half of the floor, so the
  inverse of `B + t` decays. `Gs`, `Gs_NB`, `Gs_inv`: the Neumann series `G₀ - G₀ D G₀ + ...` entry by entry in the norms of the algebra.
* `NB_lim`: pointwise limits (along an ultrafilter for the parts), with converging bounds. `riem`: Riemann sums. `NB_int`, `NB_int_Ioi`: the integrals.
* `cut`, `shoot_aux`: the shrinking intervals of the shooting argument.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace ToP

noncomputable section

/-! ## sums over the cubes -/

/-- the sum over shells -/
def Ssh (t : ℝ) : ℝ := ∑' r : ℕ, (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-t * r)

theorem Ssh_summable {t : ℝ} (ht : 0 < t) : Summable fun r : ℕ => (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-t * r) := by
  have h := fun k : ℕ => Real.summable_pow_mul_exp_neg_nat_mul k ht
  refine ((((h 3).mul_left 8).add ((h 2).mul_left 12)).add (((h 1).mul_left 6).add (h 0))).congr fun r => ?_
  ring

theorem Ssh_nonneg (t : ℝ) : 0 ≤ Ssh t := tsum_nonneg fun r => by positivity

theorem shell {Q : Type} [Fintype Q] {d : Q → Q → ℕ} (hQ : Cubes Q d) {t : ℝ} (ht : 0 < t) (q₀ : Q) :
    ∑ q, Real.exp (-t * (d q₀ q : ℝ)) ≤ Ssh t := by
  let N := univ.image (d q₀)
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := N) (g := d q₀) fun q _ => Finset.mem_image_of_mem _ (Finset.mem_univ q)]
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) ((Ssh_summable ht).sum_le_tsum N fun r _ => by positivity)
  have h1 : ∑ q ∈ univ.filter (fun q => d q₀ q = r), Real.exp (-t * (d q₀ q : ℝ)) = ((univ.filter fun q => d q₀ q = r).card : ℝ) * Real.exp (-t * r) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h2 : (univ.filter fun q => d q₀ q = r).card ≤ (2 * r + 1) ^ 3 :=
    (Finset.card_le_card (Finset.monotone_filter_right _ fun q _ (hq : d q₀ q = r) => hq.le)).trans (hQ.ball q₀ r)
  exact_mod_cast h2

theorem labels {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} (hQ : Cubes Q d) {cb : L → Q} {n₀ : ℕ}
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {t : ℝ} (ht : 0 < t) (q₀ : Q) :
    ∑ l, Real.exp (-t * (d q₀ (cb l) : ℝ)) ≤ n₀ * Ssh t := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := cb) fun l _ => Finset.mem_univ _]
  refine le_trans (Finset.sum_le_sum (g := fun q => (n₀ : ℝ) * Real.exp (-t * (d q₀ q : ℝ))) fun q _ => ?_) ?_
  · have h1 : ∑ l ∈ univ.filter (fun l => cb l = q), Real.exp (-t * (d q₀ (cb l) : ℝ)) = ((univ.filter fun l => cb l = q).card : ℝ) * Real.exp (-t * (d q₀ q : ℝ)) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_eq_card_nsmul fun l hl => ?_
      rw [(Finset.mem_filter.1 hl).2]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn₀ q) (Real.exp_pos _).le
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (shell hQ ht q₀) (Nat.cast_nonneg _)

/-! ## the decay of the inverse of a real form -/

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- a form with a positive floor is invertible. -/
theorem floor_unit {M : Matrix L L ℝ} {m : ℝ} (hm : 0 < m) (h : ∀ y : L → ℝ, m * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y)) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h v
  rw [hv0, dotProduct_zero] at h1
  have h2 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h3 : v ⬝ᵥ v = 0 := le_antisymm (by by_contra h4; push Not at h4; nlinarith [mul_pos hm h4]) h2
  exact hv (dotProduct_self_eq_zero.1 h3)

/-- **Schur test.** -/
theorem schur (E : Matrix L L ℝ) (e : L → L → ℝ) (a : ℝ) (hE : ∀ u u', |E u u'| ≤ e u u') (h1 : ∀ u, ∑ u', e u u' ≤ a) (h2 : ∀ u', ∑ u, e u u' ≤ a)
    (y : L → ℝ) : -(a * (y ⬝ᵥ y)) ≤ y ⬝ᵥ (E *ᵥ y) := by
  have he : ∀ u u', 0 ≤ e u u' := fun u u' => (abs_nonneg _).trans (hE u u')
  have h3 : ∀ u u', -(e u u' * (y u * y u) / 2 + e u u' * (y u' * y u') / 2) ≤ y u * (E u u' * y u') := by
    intro u u'
    have h4 : |y u * (E u u' * y u')| ≤ e u u' * (|y u| * |y u'|) := by
      rw [abs_mul, abs_mul]
      calc |y u| * (|E u u'| * |y u'|) = |E u u'| * (|y u| * |y u'|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hE u u') (by positivity)
    have h5 : |y u| * |y u'| ≤ (y u * y u) / 2 + (y u' * y u') / 2 := by
      have := sq_nonneg (|y u| - |y u'|)
      nlinarith [abs_mul_abs_self (y u), abs_mul_abs_self (y u')]
    have h6 := mul_le_mul_of_nonneg_left h5 (he u u')
    have h7 := (abs_le.1 (h4.trans h6)).1
    linarith
  have h4 : ∑ u, ∑ u', e u u' * (y u * y u) / 2 ≤ a * (y ⬝ᵥ y) / 2 := by
    unfold dotProduct
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (h1 u) (mul_self_nonneg (y u))
    linarith
  have h5 : ∑ u, ∑ u', e u u' * (y u' * y u') / 2 ≤ a * (y ⬝ᵥ y) / 2 := by
    rw [Finset.sum_comm]
    unfold dotProduct
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (h2 u) (mul_self_nonneg (y u))
    linarith
  have h6 : y ⬝ᵥ (E *ᵥ y) = ∑ u, ∑ u', y u * (E u u' * y u') := by
    unfold Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  rw [h6]
  have h7 : ∑ u, ∑ u', -(e u u' * (y u * y u) / 2 + e u u' * (y u' * y u') / 2) ≤ ∑ u, ∑ u', y u * (E u u' * y u') :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => h3 u u'
  refine le_trans ?_ h7
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  linarith

/-- the conjugated form with a floor gives the decay of the inverse. -/
theorem conj_decay (M G : Matrix L L ℝ) (hG : M * G = 1) (ρ : L → ℝ) (u₀ : L) (hρ : ρ u₀ = 0) {m : ℝ} (hm : 0 < m)
    (h : ∀ y : L → ℝ, m * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((Matrix.of fun u u' => Real.exp (ρ u - ρ u') * M u u') *ᵥ y)) (u : L) :
    |G u u₀| ≤ 1 / m * Real.exp (-ρ u) := by
  set x : L → ℝ := fun u => Real.exp (ρ u) * G u u₀ with hx
  have h1 : (Matrix.of fun u u' => Real.exp (ρ u - ρ u') * M u u') *ᵥ x = fun u => if u = u₀ then 1 else 0 := by
    funext v
    have h2 : (M * G) v u₀ = if v = u₀ then 1 else 0 := by rw [hG, Matrix.one_apply]
    rw [Matrix.mul_apply] at h2
    have h3 : ((Matrix.of fun u u' => Real.exp (ρ u - ρ u') * M u u') *ᵥ x) v = Real.exp (ρ v) * ∑ w, M v w * G w u₀ := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Matrix.of_apply, hx]
      rw [sub_eq_add_neg, Real.exp_add]
      have h4 : Real.exp (-ρ w) * Real.exp (ρ w) = 1 := by rw [← Real.exp_add]; simp
      calc _ = (Real.exp (-ρ w) * Real.exp (ρ w)) * (Real.exp (ρ v) * (M v w * G w u₀)) := by ring
        _ = _ := by rw [h4, one_mul]
    rw [h3, h2]
    by_cases hv : v = u₀
    · subst hv; simp [hρ]
    · simp [hv]
  have h2 := h x
  rw [h1] at h2
  have h3 : (x ⬝ᵥ fun u => if u = u₀ then (1 : ℝ) else 0) = x u₀ := by simp [dotProduct]
  rw [h3] at h2
  have h4 : ∀ v, x v * x v ≤ x ⬝ᵥ x := fun v => Finset.single_le_sum (f := fun v => x v * x v) (fun v _ => mul_self_nonneg (x v)) (Finset.mem_univ v)
  have h5 : m * x u₀ ≤ 1 := by
    by_contra h6
    push Not at h6
    have h7 : 0 < x u₀ := by by_contra h8; push Not at h8; nlinarith
    have h8 := mul_le_mul_of_nonneg_left (h4 u₀) hm.le
    nlinarith
  have h6 : (m * x u) * (m * x u) ≤ 1 := by
    have h7 := mul_le_mul_of_nonneg_left (h4 u) hm.le
    calc (m * x u) * (m * x u) = m * (m * (x u * x u)) := by ring
      _ ≤ m * x u₀ := mul_le_mul_of_nonneg_left (h7.trans h2) hm.le
      _ ≤ 1 := h5
  have h7 : |m * x u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 h6
  rw [abs_mul, abs_of_pos hm, hx, abs_mul, abs_of_pos (Real.exp_pos _)] at h7
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), le_div_iff₀ hm]
  linarith

theorem dot_smul_one (M : Matrix L L ℝ) (t : ℝ) (y : L → ℝ) : y ⬝ᵥ ((M + t • (1 : Matrix L L ℝ)) *ᵥ y) = y ⬝ᵥ (M *ᵥ y) + t * (y ⬝ᵥ y) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- one entry of `B_θ - B`. -/
theorem exp_diff {ν₀ θ r s : ℝ} (hν : 0 < ν₀) (hθ : 0 ≤ θ) (hθν : θ ≤ ν₀ / 2) (hr : 0 ≤ r) (hs : |s| ≤ r) :
    |Real.exp (θ * s) - 1| * Real.exp (-ν₀ * r) ≤ θ * (4 / ν₀) * Real.exp (-(ν₀ / 4) * r) := by
  have h1 : |Real.exp (θ * s) - 1| ≤ θ * r * Real.exp (θ * r) := by
    have h2 : ∀ z : ℝ, |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
      intro z
      have a1 := Real.add_one_le_exp z
      have a2 := Real.add_one_le_exp (-z)
      have a3 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
      have a4 := Real.exp_pos z
      have a5 : Real.exp z - 1 ≤ z * Real.exp z := by nlinarith
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz, abs_of_nonneg (by linarith)]
        exact a5
      · rw [abs_of_nonpos hz, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hz])]
        have a6 : 1 ≤ Real.exp (-z) := Real.one_le_exp (by linarith)
        nlinarith
    have h3 : |θ * s| ≤ θ * r := by rw [abs_mul, abs_of_nonneg hθ]; exact mul_le_mul_of_nonneg_left hs hθ
    exact (h2 _).trans (mul_le_mul h3 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity))
  have h2 : r ≤ 4 / ν₀ * Real.exp (ν₀ / 4 * r) := by
    have := Real.add_one_le_exp (ν₀ / 4 * r)
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    nlinarith
  calc |Real.exp (θ * s) - 1| * Real.exp (-ν₀ * r) ≤ θ * r * Real.exp (θ * r) * Real.exp (-ν₀ * r) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ θ * (4 / ν₀ * Real.exp (ν₀ / 4 * r)) * Real.exp (θ * r) * Real.exp (-ν₀ * r) := by gcongr
    _ = θ * (4 / ν₀) * Real.exp (ν₀ / 4 * r + θ * r + -ν₀ * r) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ θ * (4 / ν₀) * Real.exp (-(ν₀ / 4) * r) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hθν hr]

/-- **First part of the theorem.** -/
theorem ct_first {c C ν₀ θ : ℝ} {n₀ : ℕ} (hc : 0 < c) (hC : 0 ≤ C) (hν : 0 < ν₀) (hθ : 0 < θ) (hθν : θ ≤ ν₀ / 2)
    (hθc : θ * (C * (4 / ν₀) * (n₀ * Ssh (ν₀ / 4))) ≤ c / 2) {d : Q → Q → ℕ} {cb : L → Q} (hQ : Cubes Q d)
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {B : Matrix L L ℝ} (hfl : ∀ y : L → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y))
    (hB : ∀ u u', |B u u'| ≤ C * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) {t : ℝ} (ht : 0 ≤ t) (u u₀ : L) :
    |(B + t • (1 : Matrix L L ℝ))⁻¹ u u₀| ≤ 2 / (c + t) * Real.exp (-θ * (d (cb u) (cb u₀) : ℝ)) := by
  have hct : 0 < c + t := by linarith
  have hunit : IsUnit (B + t • (1 : Matrix L L ℝ)).det := floor_unit hct fun y => by rw [dot_smul_one]; linarith [hfl y]
  have hG := Matrix.mul_nonsing_inv _ hunit
  set ρ : L → ℝ := fun u => θ * (d (cb u) (cb u₀) : ℝ) with hρ
  have hm : 0 < (c + t) / 2 := by linarith
  have key := conj_decay _ _ hG ρ u₀ (by simp [hρ, hQ.self]) hm (fun y => ?_) u
  · refine key.trans (le_of_eq ?_)
    rw [one_div_div, hρ]
    congr 2
    ring
  · set E : Matrix L L ℝ := Matrix.of fun u u' => (Real.exp (ρ u - ρ u') - 1) * B u u' with hE
    have h1 : (Matrix.of fun u u' => Real.exp (ρ u - ρ u') * (B + t • (1 : Matrix L L ℝ)) u u') = B + t • (1 : Matrix L L ℝ) + E := by
      ext v w
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hE]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw]; ring
    rw [h1, Matrix.add_mulVec, dotProduct_add, dot_smul_one]
    set e : L → L → ℝ := fun v w => C * (θ * (4 / ν₀) * Real.exp (-(ν₀ / 4) * (d (cb v) (cb w) : ℝ))) with he
    have h4 : 0 < ν₀ / 4 := by positivity
    have hrow : ∀ v, ∑ w, e v w ≤ c / 2 := fun v => by
      simp only [he, ← Finset.mul_sum]
      calc _ ≤ C * (θ * (4 / ν₀) * (n₀ * Ssh (ν₀ / 4))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (labels hQ hn₀ h4 (cb v)) (by positivity)) hC
        _ = θ * (C * (4 / ν₀) * (n₀ * Ssh (ν₀ / 4))) := by ring
        _ ≤ _ := hθc
    have h2 := schur E e (c / 2) (fun v w => ?_) hrow (fun w => ?_) y
    · have h3 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
      nlinarith [hfl y, mul_nonneg ht h3]
    · simp only [hE, Matrix.of_apply, he, abs_mul]
      have a1 : (d (cb v) (cb u₀) : ℝ) ≤ d (cb v) (cb w) + d (cb w) (cb u₀) := by exact_mod_cast hQ.tri _ _ _
      have a2 : (d (cb w) (cb u₀) : ℝ) ≤ d (cb v) (cb w) + d (cb v) (cb u₀) := by
        have := hQ.tri (cb w) (cb v) (cb u₀)
        rw [hQ.symm (cb w) (cb v)] at this
        exact_mod_cast this
      have a3 : ρ v - ρ w = θ * ((d (cb v) (cb u₀) : ℝ) - d (cb w) (cb u₀)) := by simp only [hρ]; ring
      rw [a3]
      have a4 := exp_diff (ν₀ := ν₀) (θ := θ) (r := (d (cb v) (cb w) : ℝ)) (s := (d (cb v) (cb u₀) : ℝ) - d (cb w) (cb u₀)) hν hθ.le hθν (Nat.cast_nonneg _)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      calc _ ≤ |Real.exp (θ * ((d (cb v) (cb u₀) : ℝ) - d (cb w) (cb u₀))) - 1| * (C * Real.exp (-ν₀ * (d (cb v) (cb w) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hB v w) (abs_nonneg _)
        _ = C * (|Real.exp (θ * ((d (cb v) (cb u₀) : ℝ) - d (cb w) (cb u₀))) - 1| * Real.exp (-ν₀ * (d (cb v) (cb w) : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a4 hC
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (hrow w)
      simp only [he]
      rw [hQ.symm (cb v) (cb w)]

/-! ## the perturbation with parameters -/

/-- the terms of the Neumann series: `G₀`, `-G₀ D G₀`, ... -/
def Gs {Ω : Type} (G0 : Matrix L L ℝ) (D : L → L → Ω → ℂ) : ℕ → L → L → Ω → ℂ
  | 0 => fun u u' _ => (G0 u u' : ℂ)
  | n + 1 => fun u u' ω => -∑ v, ∑ w, (G0 u v : ℂ) * (D v w ω * Gs G0 D n w u' ω)

theorem Gs_NB {d : Q → Q → ℕ} {cb : L → Q} (hQ : Cubes Q d) {n₀ : ℕ} (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀)
    {s : Sys Q} {A γ θ c t κ K S : ℝ} (hA : 1 ≤ A) (hθ : 0 < θ) (hγθ : 8 * γ ≤ θ) (hγ : 0 ≤ γ) (hs : s.Lip d A γ) (hc : 0 < c) (ht : 0 ≤ t) (hκ : 0 < κ) (hK : 0 < K)
    (hS : S = n₀ * Ssh (θ / 4)) (hκS : κ * (A ^ 2 * K * S ^ 2) ≤ 1 / 2)
    {G0 : Matrix L L ℝ} (hG : ∀ u u', |G0 u u'| ≤ K / (c + t) * Real.exp (-θ * (d (cb u) (cb u') : ℝ)))
    {D : L → L → s.Om → ℂ} (hD : ∀ u u', s.NB (cb u) (D u u') (κ * c * Real.exp (-θ * (d (cb u) (cb u') : ℝ)))) (n : ℕ) :
    ∀ u u', s.NB (cb u) (Gs G0 D n u u') ((1 / 2) ^ n * (K / (c + t) * Real.exp (-(θ / 2) * (d (cb u) (cb u') : ℝ)))) := by
  have hct : 0 < c + t := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; exact mul_nonneg (Nat.cast_nonneg _) (Ssh_nonneg _)
  have hθ4 : 0 < θ / 4 := by positivity
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  induction n with
  | zero =>
    intro u u'
    refine (Sys.NB.const (s := s) (cb u) (G0 u u' : ℂ)).mono ?_
    rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul]
    refine (hG u u').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have : (0 : ℝ) ≤ d (cb u) (cb u') := Nat.cast_nonneg _
    nlinarith
  | succ n ih =>
    intro u u'
    set g : ℝ := Real.exp (-(θ / 2) * (d (cb u) (cb u') : ℝ)) with hg
    set P : ℝ := (1 / 2) ^ n * (K / (c + t)) with hP
    have hP0 : 0 ≤ P := by positivity
    have hterm : ∀ v w, s.NB (cb u) (fun ω => (G0 u v : ℂ) * (D v w ω * Gs G0 D n w u' ω))
        (P * g * (K / (c + t) * (κ * c * A ^ 2)) * (Real.exp (-(θ / 4) * (d (cb u) (cb v) : ℝ)) * Real.exp (-(θ / 4) * (d (cb v) (cb w) : ℝ)))) := by
      intro v w
      have h1 := (hD v w).move hs (cb u) (cb v) hA0
      have h2 := (ih w u').move hs (cb u) (cb w) hA0
      refine ((h1.mul h2).const_mul (G0 u v : ℂ)).mono ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have a1 : (d (cb u) (cb w) : ℝ) ≤ (d (cb u) (cb v) : ℝ) + (d (cb v) (cb w) : ℝ) := by exact_mod_cast hQ.tri (cb u) (cb v) (cb w)
      have a2 : (d (cb u) (cb u') : ℝ) ≤ (d (cb u) (cb w) : ℝ) + (d (cb w) (cb u') : ℝ) := by exact_mod_cast hQ.tri (cb u) (cb w) (cb u')
      set a : ℝ := (d (cb u) (cb v) : ℝ)
      set b : ℝ := (d (cb v) (cb w) : ℝ)
      set e : ℝ := (d (cb u) (cb w) : ℝ)
      set f : ℝ := (d (cb w) (cb u') : ℝ)
      set k : ℝ := (d (cb u) (cb u') : ℝ)
      have a3 : 0 ≤ a := Nat.cast_nonneg _
      have a4 : 0 ≤ b := Nat.cast_nonneg _
      calc _ ≤ K / (c + t) * Real.exp (-θ * a) * (A * Real.exp (γ * a) * (κ * c * Real.exp (-θ * b)) *
              (A * Real.exp (γ * e) * ((1 / 2) ^ n * (K / (c + t) * Real.exp (-(θ / 2) * f))))) := mul_le_mul_of_nonneg_right (hG u v) (by positivity)
        _ = P * (K / (c + t) * (κ * c * A ^ 2)) * Real.exp (-θ * a + γ * a + -θ * b + γ * e + -(θ / 2) * f) := by
            simp only [Real.exp_add, hP]; ring
        _ ≤ P * (K / (c + t) * (κ * c * A ^ 2)) * Real.exp (-(θ / 2) * k + -(θ / 4) * a + -(θ / 4) * b) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left a1 hγ, mul_le_mul_of_nonneg_left (a2.trans (add_le_add_left a1 f)) hθ.le,
              mul_le_mul_of_nonneg_right hγθ a3, mul_le_mul_of_nonneg_right hγθ a4]
        _ = _ := by simp only [Real.exp_add, hg]; ring
    have hsum := (Sys.NB.sum univ fun v _ => Sys.NB.sum univ fun w _ => hterm v w).neg
    refine hsum.mono ?_
    have h1 : ∑ v, ∑ w, Real.exp (-(θ / 4) * (d (cb u) (cb v) : ℝ)) * Real.exp (-(θ / 4) * (d (cb v) (cb w) : ℝ)) ≤ S * S := by
      calc _ ≤ ∑ v, Real.exp (-(θ / 4) * (d (cb u) (cb v) : ℝ)) * S := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [← Finset.mul_sum, hS]
            exact mul_le_mul_of_nonneg_left (labels hQ hn₀ hθ4 (cb v)) (Real.exp_pos _).le
        _ ≤ _ := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ hS0
            rw [hS]
            exact labels hQ hn₀ hθ4 (cb u)
    simp only [← Finset.mul_sum] at h1 ⊢
    have h2 : K / (c + t) * (κ * c * A ^ 2) * (S * S) ≤ 1 / 2 := by
      have h3 : c / (c + t) ≤ 1 := (div_le_one hct).2 (by linarith)
      calc _ = c / (c + t) * (κ * (A ^ 2 * K * S ^ 2)) := by ring
        _ ≤ 1 * (κ * (A ^ 2 * K * S ^ 2)) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ _ := by rw [one_mul]; exact hκS
    calc _ ≤ P * g * (K / (c + t) * (κ * c * A ^ 2)) * (S * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = P * g * (K / (c + t) * (κ * c * A ^ 2) * (S * S)) := by ring
      _ ≤ P * g * (1 / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [pow_succ, hP]; ring

/-- the series is the inverse. -/
theorem Gs_inv {Ω : Type} {M G0 : Matrix L L ℝ} (hG : M * G0 = 1) (D : L → L → Ω → ℂ) (ω : Ω) (hsm : ∀ u u', Summable fun n => Gs G0 D n u u' ω) :
    (Matrix.of fun u u' => ((M u u' : ℝ) : ℂ) + D u u' ω) * (Matrix.of fun u u' => ∑' n, Gs G0 D n u u' ω) = 1 := by
  have hGc : ∀ u v, ∑ x, (M u x : ℂ) * (G0 x v : ℂ) = if u = v then 1 else 0 := fun u v => by
    have h1 : (M * G0) u v = if u = v then 1 else 0 := by rw [hG, Matrix.one_apply]
    rw [Matrix.mul_apply] at h1
    have h2 := congrArg (fun z : ℝ => (z : ℂ)) h1
    push_cast at h2
    rw [h2]
    split_ifs <;> simp
  ext u u'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ n, ∑ x, (M u x : ℂ) * Gs G0 D (n + 1) x u' ω = -∑ w, D u w ω * Gs G0 D n w u' ω := fun n => by
    simp only [Gs, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    calc _ = ∑ v, ∑ w, (∑ x, (M u x : ℂ) * (G0 x v : ℂ)) * (D v w ω * Gs G0 D n w u' ω) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by simp [hGc]
  have h2 : HasSum (fun n => ∑ x, (M u x : ℂ) * Gs G0 D n x u' ω) (∑ x, (M u x : ℂ) * ∑' n, Gs G0 D n x u' ω) :=
    hasSum_sum fun x _ => (hsm x u').hasSum.mul_left _
  have h3 : HasSum (fun n => -∑ w, D u w ω * Gs G0 D n w u' ω) (-∑ w, D u w ω * ∑' n, Gs G0 D n w u' ω) :=
    (hasSum_sum fun w _ => (hsm w u').hasSum.mul_left _).neg
  have h4 : HasSum (fun n => ∑ x, (M u x : ℂ) * Gs G0 D n x u' ω) ((-∑ w, D u w ω * ∑' n, Gs G0 D n w u' ω) + ∑ n ∈ Finset.range 1, ∑ x, (M u x : ℂ) * Gs G0 D n x u' ω) :=
    (hasSum_nat_add_iff 1).1 (h3.congr_fun h1)
  rw [h2.unique h4, Finset.sum_range_one]
  simp only [Gs, hGc]
  ring

end

end ToP

open ToP in
theorem combesThomas : CombesThomas := by
  intro c C ν₀ n₀ hc hcC hν
  have hC : 0 < C := hc.trans_le hcC
  set X : ℝ := C * (4 / ν₀) * (n₀ * Ssh (ν₀ / 4)) with hX
  have hX0 : 0 ≤ X := mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Ssh_nonneg _))
  set θ : ℝ := min (ν₀ / 2) (c / (2 * (X + 1))) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθν : θ ≤ ν₀ / 2 := min_le_left _ _
  have hθX : θ * X ≤ c / 2 := by
    calc θ * X ≤ c / (2 * (X + 1)) * (X + 1) := mul_le_mul (min_le_right _ _) (by linarith) hX0 (by positivity)
      _ = c / 2 := by field_simp
  refine ⟨θ, 2, hθ0, by linarith, two_pos, fun A hA => ?_⟩
  set S : ℝ := n₀ * Ssh (θ / 4) with hS
  have hS0 : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (Ssh_nonneg _)
  have hY : 0 ≤ A ^ 2 * 2 * S ^ 2 := by positivity
  refine ⟨min 1 (1 / (2 * (A ^ 2 * 2 * S ^ 2 + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  set κ : ℝ := min 1 (1 / (2 * (A ^ 2 * 2 * S ^ 2 + 1))) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκS : κ * (A ^ 2 * 2 * S ^ 2) ≤ 1 / 2 := by
    calc κ * (A ^ 2 * 2 * S ^ 2) ≤ 1 / (2 * (A ^ 2 * 2 * S ^ 2 + 1)) * (A ^ 2 * 2 * S ^ 2 + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hY (by positivity)
      _ = 1 / 2 := by field_simp
  intro Q L _ _ d cb hQ hn₀ B _ hfl _ hB
  refine ⟨floor_unit hc hfl, fun t ht u u' => ct_first hc hC.le hν hθ0 hθν hθX hQ hn₀ hfl hB ht u u', ?_⟩
  intro s γ hγ hγθ hs D hD t ht
  have hct : 0 < c + t := by linarith
  have hunit : IsUnit (B + t • (1 : Matrix L L ℝ)).det := floor_unit hct fun y => by rw [dot_smul_one]; linarith [hfl y]
  have hNB := Gs_NB hQ hn₀ hA hθ0 hγθ hγ hs hc ht hκ0 two_pos hS hκS
    (fun u u' => ct_first hc hC.le hν hθ0 hθν hθX hQ hn₀ hfl hB ht u u') hD
  have hgeo : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n := summable_geometric_two
  refine ⟨fun u u' ω => ∑' n, Gs (B + t • (1 : Matrix L L ℝ))⁻¹ D n u u' ω, fun ω => ?_, fun u u' => ?_⟩
  · have h1 := Gs_inv (Matrix.mul_nonsing_inv _ hunit) D ω fun u u' =>
      Summable.of_norm_bounded (hgeo.mul_right _) fun n => (hNB n u u').norm_le ω
    rw [← h1]
    congr 1
    ext u u'
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · refine (Sys.NB.tsum (fun n => hNB n u u') (hgeo.mul_right _)).mono (le_of_eq ?_)
    rw [tsum_mul_right, tsum_geometric_two]
    ring

namespace ToP

noncomputable section

/-! ## shooting -/

/-- a continuous function from below `-M` to above `M` runs once from `-M` to `M` inside `[-M, M]`. -/
theorem cut {f : ℝ → ℝ} {l r M : ℝ} (hlr : l ≤ r) (hc : ContinuousOn f (Set.Icc l r)) (hl : f l ≤ -M) (hr : M ≤ f r) (hM : 0 < M) :
    ∃ l' r', l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ f l' = -M ∧ f r' = M ∧ ∀ x ∈ Set.Icc l' r', |f x| ≤ M := by
  have hS : IsCompact (Set.Icc l r ∩ f ⁻¹' Set.Iic (-M)) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left
  obtain ⟨l', ⟨hl1, hl2⟩, hl3⟩ := hS.exists_isGreatest ⟨l, ⟨le_rfl, hlr⟩, hl⟩
  have hl2' : f l' ≤ -M := hl2
  have hc1 : ContinuousOn f (Set.Icc l' r) := hc.mono (Set.Icc_subset_Icc_left hl1.1)
  have hfl : f l' = -M := by
    obtain ⟨z, hz, hz2⟩ := intermediate_value_Icc hl1.2 hc1 (show -M ∈ Set.Icc (f l') (f r) from ⟨hl2, by linarith⟩)
    have h1 : z ≤ l' := hl3 ⟨⟨hl1.1.trans hz.1, hz.2⟩, le_of_eq hz2⟩
    have h2 : z = l' := le_antisymm h1 hz.1
    rw [← h2, hz2]
  have hT : IsCompact (Set.Icc l' r ∩ f ⁻¹' Set.Ici M) :=
    isCompact_Icc.of_isClosed_subset (hc1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
  obtain ⟨r', ⟨hr1, hr2⟩, hr3⟩ := hT.exists_isLeast ⟨r, ⟨hl1.2, le_rfl⟩, hr⟩
  have hr2' : M ≤ f r' := hr2
  have hfr : f r' = M := by
    obtain ⟨z, hz, hz2⟩ := intermediate_value_Icc hr1.1 (hc1.mono (Set.Icc_subset_Icc_right hr1.2)) (show M ∈ Set.Icc (f l') (f r') from ⟨by linarith, hr2⟩)
    have h1 : r' ≤ z := hr3 ⟨⟨hz.1, hz.2.trans hr1.2⟩, ge_of_eq hz2⟩
    have h2 : z = r' := le_antisymm hz.2 h1
    rw [← h2, hz2]
  refine ⟨l', r', hl1.1, hr1.1, hr1.2, hfl, hfr, fun x hx => abs_le.2 ⟨?_, ?_⟩⟩
  · by_contra h
    push Not at h
    have h1 : x ≤ l' := hl3 ⟨⟨hl1.1.trans hx.1, hx.2.trans hr1.2⟩, h.le⟩
    rw [le_antisymm h1 hx.1, hfl] at h
    exact lt_irrefl _ h
  · by_contra h
    push Not at h
    have h1 : r' ≤ x := hr3 ⟨⟨hx.1, hx.2.trans hr1.2⟩, h.le⟩
    rw [le_antisymm hx.2 h1, hfr] at h
    exact lt_irrefl _ h

theorem shoot_aux (N : ℕ) (C M : ℝ) (a : ℕ → ℝ) (m w : ℕ → ℝ → ℝ) (hCM : C ≤ M) (hM : 0 < M) (ha : ∀ k, 4 ≤ a k) (h0 : ∀ x, m 0 x = x)
    (hs : ∀ k x, m (k + 1) x = a k * m k x + w k x)
    (hw : ∀ k, k < N → (∀ x, (∀ j ≤ k, |m j x| ≤ M) → |w k x| ≤ C) ∧ ContinuousOn (w k) {x | ∀ j ≤ k, |m j x| ≤ M}) :
    ∀ k, k ≤ N → ∃ l r, l ≤ r ∧ (∀ x ∈ Set.Icc l r, ∀ j ≤ k, |m j x| ≤ M) ∧ ContinuousOn (m k) (Set.Icc l r) ∧ m k l = -M ∧ m k r = M := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨-M, M, by linarith, fun x hx j hj => ?_, ?_, h0 _, h0 _⟩
    · rw [Nat.le_zero.1 hj, h0]
      exact abs_le.2 hx
    · exact continuousOn_id.congr fun x _ => h0 x
  | succ k ih =>
    intro hk
    obtain ⟨l, r, hlr, hb, hc, hl, hr⟩ := ih (by omega)
    obtain ⟨hw1, hw2⟩ := hw k (by omega)
    have hc1 : ContinuousOn (m (k + 1)) (Set.Icc l r) :=
      ((continuousOn_const.mul hc).add (hw2.mono fun x hx => hb x hx)).congr fun x _ => hs k x
    have hl1 : m (k + 1) l ≤ -M := by
      have h1 := (abs_le.1 (hw1 l (hb l ⟨le_rfl, hlr⟩))).2
      rw [hs, hl]
      nlinarith [ha k]
    have hr1 : M ≤ m (k + 1) r := by
      have h1 := (abs_le.1 (hw1 r (hb r ⟨hlr, le_rfl⟩))).1
      rw [hs, hr]
      nlinarith [ha k]
    obtain ⟨l', r', h1, h2, h3, h4, h5, h6⟩ := cut hlr hc1 hl1 hr1 hM
    have hsub : Set.Icc l' r' ⊆ Set.Icc l r := Set.Icc_subset_Icc h1 h3
    refine ⟨l', r', h2, fun x hx j hj => ?_, hc1.mono hsub, h4, h5⟩
    rcases Nat.le_succ_iff.1 hj with h | h
    · exact hb x (hsub hx) j h
    · rw [h]; exact h6 x hx

end

end ToP

theorem shoot : Shoot := by
  intro N C M a m w _ hCM hM ha h0 hs hw
  obtain ⟨l, r, hlr, hb, hc, hl, hr⟩ := ToP.shoot_aux N C M a m w hCM hM ha h0 hs hw N le_rfl
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hlr hc (show (0 : ℝ) ∈ Set.Icc (m N l) (m N r) by rw [hl, hr]; constructor <;> linarith)
  exact ⟨x, fun k hk => hb x hx k hk, hx0⟩

namespace ToP

noncomputable section

/-! ## limits and integrals in the norms -/

theorem ulim (U : Ultrafilter ℕ) {E : Type} [NormedAddCommGroup E] [ProperSpace E] (g : ℕ → E) (R : ℝ) (h : ∀ n, ‖g n‖ ≤ R) :
    ∃ l, Filter.Tendsto g U (nhds l) := by
  obtain ⟨l, -, hl⟩ := (isCompact_closedBall (0 : E) R).ultrafilter_le_nhds (U.map g) (by
    refine Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun n => ?_))
    exact mem_closedBall_zero_iff.2 (h n))
  exact ⟨l, hl⟩

/-- pointwise limits, with bounds that converge. -/
theorem NB_lim {Q : Type} {s : Sys Q} {q : Q} {F : ℕ → s.Om → ℂ} {G : s.Om → ℂ} {B : ℕ → ℝ} {B' : ℝ} (h : ∀ n, s.NB q (F n) (B n))
    (hF : ∀ ω, Filter.Tendsto (fun n => F n ω) Filter.atTop (nhds (G ω))) (hB : Filter.Tendsto B Filter.atTop (nhds B')) : s.NB q G B' := by
  choose f b h1 h2 h3 h4 using h
  have hU : ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  obtain ⟨R, hR⟩ := hB.bddAbove_range
  have hbR : ∀ T n, b n T ≤ R := fun T n => by
    have h5 : s.wt q T * b n T ≤ ∑ T, s.wt q T * b n T :=
      Finset.single_le_sum (f := fun T => s.wt q T * b n T) (fun T _ => mul_nonneg (zero_le_one.trans (s.one_le q T)) (h1 n T).1) (Finset.mem_univ T)
    exact (le_mul_of_one_le_left (h1 n T).1 (s.one_le q T)).trans (h5.trans ((h4 n).trans (hR ⟨n, rfl⟩)))
  have hf : ∀ T ω, ∃ l, Filter.Tendsto (fun n => f n T ω) (Filter.hyperfilter ℕ : Ultrafilter ℕ) (nhds l) := fun T ω =>
    ulim _ _ R fun n => (h2 n T ω).trans (hbR T n)
  have hb : ∀ T, ∃ l, Filter.Tendsto (fun n => b n T) (Filter.hyperfilter ℕ : Ultrafilter ℕ) (nhds l) := fun T =>
    ulim _ _ R fun n => by rw [Real.norm_of_nonneg (h1 n T).1]; exact hbR T n
  choose f' hf' using hf
  choose b' hb' using hb
  refine ⟨f', b', fun T => ⟨ge_of_tendsto' (hb' T) fun n => (h1 n T).1, fun ω ω' hω => ?_⟩, fun T ω => ?_, fun ω => ?_, ?_⟩
  · refine tendsto_nhds_unique (hf' T ω) ((hf' T ω').congr fun n => ?_)
    exact ((h1 n T).2 ω ω' hω).symm
  · exact le_of_tendsto_of_tendsto' (hf' T ω).norm (hb' T) fun n => h2 n T ω
  · refine tendsto_nhds_unique ((hF ω).mono_left hU) ?_
    refine (tendsto_finsetSum Finset.univ fun T _ => hf' T ω).congr fun n => ?_
    exact (h3 n ω).symm
  · exact le_of_tendsto_of_tendsto' (tendsto_finsetSum Finset.univ fun T _ => (hb' T).const_mul (s.wt q T)) (hB.mono_left hU) h4

/-- the Riemann sums of a continuous function converge to the integral. -/
theorem riem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : ℝ → E) (x y : ℝ) (hxy : x ≤ y) (hg : ContinuousOn g (Set.Icc x y)) :
    Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), ((y - x) / ((n : ℝ) + 1)) • g (x + (i : ℝ) * ((y - x) / ((n : ℝ) + 1)))) Filter.atTop
      (nhds (∫ t in x..y, g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hy : 0 ≤ y - x := sub_nonneg.2 hxy
  have hε' : 0 < ε / (y - x + 1) := by positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hg) _ hε'
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((y - x) / δ)
  refine ⟨n₀, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := (y - x) / ((n : ℝ) + 1) with hh
  have hh0 : 0 ≤ h := div_nonneg hy hn1.le
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn1]
    rw [div_lt_iff₀ hδ] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hnh : ((n : ℝ) + 1) * h = y - x := by rw [hh]; field_simp
  set a : ℕ → ℝ := fun i => x + (i : ℝ) * h with ha
  have ha1 : ∀ i, a (i + 1) = a i + h := fun i => by simp only [ha]; push_cast; ring
  have ha2 : ∀ i, i ≤ n + 1 → a i ∈ Set.Icc x y := fun i hi => by
    have h1 : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi
    have h2 : (i : ℝ) * h ≤ ((n : ℝ) + 1) * h := mul_le_mul_of_nonneg_right h1 hh0
    have h3 : 0 ≤ (i : ℝ) * h := by positivity
    simp only [ha]
    constructor <;> linarith
  have hsub : ∀ i, i < n + 1 → Set.uIcc (a i) (a (i + 1)) ⊆ Set.Icc x y := fun i hi => by
    rw [Set.uIcc_of_le (by rw [ha1]; linarith)]
    exact Set.Icc_subset_Icc (ha2 i hi.le).1 (ha2 (i + 1) hi).2
  have hint : ∀ i, i < n + 1 → IntervalIntegrable g volume (a i) (a (i + 1)) := fun i hi => (hg.mono (hsub i hi)).intervalIntegrable
  have h1 : ∫ t in x..y, g t = ∑ i ∈ Finset.range (n + 1), ∫ t in a i..a (i + 1), g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    congr 1
    · simp [ha]
    · simp only [ha]; push_cast; rw [hnh]; ring
  rw [dist_eq_norm, h1, ← Finset.sum_sub_distrib]
  have h2 : ∀ i ∈ Finset.range (n + 1), ‖h • g (x + (i : ℝ) * h) - ∫ t in a i..a (i + 1), g t‖ ≤ ε / (y - x + 1) * h := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have h3 : h • g (x + (i : ℝ) * h) = ∫ _ in a i..a (i + 1), g (a i) := by
      rw [intervalIntegral.integral_const, ha1, add_sub_cancel_left]
    rw [h3, ← intervalIntegral.integral_sub intervalIntegrable_const (hint i hi')]
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i + 1)) (f := fun t => g (a i) - g t) (C := ε / (y - x + 1)) (by
      intro t ht
      have ht' : t ∈ Set.uIcc (a i) (a (i + 1)) := Set.uIoc_subset_uIcc ht
      rw [← dist_eq_norm]
      refine (hu _ (ha2 i hi'.le) t (hsub i hi' ht') ?_).le
      rw [Set.uIcc_of_le (by rw [ha1]; linarith), ha1] at ht'
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht'.1, ht'.2])
    have h5 : |a (i + 1) - a i| = h := by rw [ha1, add_sub_cancel_left, abs_of_nonneg hh0]
    rwa [h5] at h4
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum h2).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  calc ((n : ℝ) + 1) * (ε / (y - x + 1) * h) = ε / (y - x + 1) * (y - x) := by rw [← hnh]; ring
    _ < ε / (y - x + 1) * (y - x + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
    _ = ε := by field_simp

theorem NB_int {Q : Type} {s : Sys Q} {q : Q} (F : ℝ → s.Om → ℂ) (b : ℝ → ℝ) (x y : ℝ) (hxy : x ≤ y) (hF : ∀ ω, ContinuousOn (fun t => F t ω) (Set.Icc x y))
    (hb : ContinuousOn b (Set.Icc x y)) (h : ∀ t ∈ Set.Icc x y, s.NB q (F t) (b t)) : s.NB q (fun ω => ∫ t in x..y, F t ω) (∫ t in x..y, b t) := by
  refine NB_lim (F := fun (n : ℕ) ω => ∑ i ∈ Finset.range (n + 1), ((y - x) / ((n : ℝ) + 1)) • F (x + (i : ℝ) * ((y - x) / ((n : ℝ) + 1))) ω) (fun n => ?_)
    (fun ω => riem (fun t => F t ω) x y hxy (hF ω)) (riem b x y hxy hb)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh0 : 0 ≤ (y - x) / ((n : ℝ) + 1) := div_nonneg (sub_nonneg.2 hxy) hn1.le
  refine Sys.NB.sum _ fun i hi => ?_
  have h1 : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.1 hi).le
  have hnh : ((n : ℝ) + 1) * ((y - x) / ((n : ℝ) + 1)) = y - x := by field_simp
  have h2 : (i : ℝ) * ((y - x) / ((n : ℝ) + 1)) ≤ ((n : ℝ) + 1) * ((y - x) / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right h1 hh0
  have h3 : 0 ≤ (i : ℝ) * ((y - x) / ((n : ℝ) + 1)) := by positivity
  refine (((h (x + (i : ℝ) * ((y - x) / ((n : ℝ) + 1))) ⟨by linarith, by linarith⟩).const_mul (((y - x) / ((n : ℝ) + 1) : ℝ) : ℂ)).congr fun ω => ?_).mono (le_of_eq ?_)
  · rw [Complex.real_smul]
  · rw [Complex.norm_real, Real.norm_of_nonneg hh0, smul_eq_mul]

theorem NB_int_Ioi {Q : Type} {s : Sys Q} {q : Q} (F : ℝ → s.Om → ℂ) (b : ℝ → ℝ) (hF : ∀ ω, ContinuousOn (fun t => F t ω) (Set.Ici 0))
    (hb : ContinuousOn b (Set.Ici 0)) (hi : IntegrableOn b (Set.Ioi 0)) (h : ∀ t, 0 ≤ t → s.NB q (F t) (b t)) :
    s.NB q (fun ω => ∫ t in Set.Ioi (0 : ℝ), F t ω) (∫ t in Set.Ioi (0 : ℝ), b t) := by
  have hFi : ∀ ω, IntegrableOn (fun t => F t ω) (Set.Ioi 0) := fun ω => by
    refine Integrable.mono' hi (((hF ω).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact (h t (le_of_lt ht)).norm_le ω
  refine NB_lim (F := fun (n : ℕ) ω => ∫ t in (0 : ℝ)..(n : ℝ), F t ω) (B := fun n : ℕ => ∫ t in (0 : ℝ)..(n : ℝ), b t) (fun n => ?_)
    (fun ω => intervalIntegral_tendsto_integral_Ioi 0 (hFi ω) tendsto_natCast_atTop_atTop) (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_natCast_atTop_atTop)
  exact NB_int F b 0 n (Nat.cast_nonneg n) (fun ω => (hF ω).mono Set.Icc_subset_Ici_self) (hb.mono Set.Icc_subset_Ici_self) fun t ht => h t ht.1

end

end ToP

theorem nbLimit : NBLimit := by
  intro Q s q
  exact ⟨fun F G B h hF => ToP.NB_lim h hF tendsto_const_nhds, fun F b x y hxy hF hb h => ToP.NB_int F b x y hxy hF hb h,
    fun F b hF hb hi h => ToP.NB_int_Ioi F b hF hb hi h⟩

end PaperLean

#print axioms PaperLean.combesThomas
#print axioms PaperLean.nbLimit
#print axioms PaperLean.shoot
