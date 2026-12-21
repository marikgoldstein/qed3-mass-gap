import PaperNGAna

/-!
# L5T, the analytic assembly

`E` : a function with derivatives of size `C^(k+1) e^(k-2)`, without first derivative at `0`; `W`, `G` : functions with derivatives of size `C^(k+1) e^k`.
`V = E - (second order part of E at 0) + W - G`. The bounds of L5T for `V` on the window `p`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

open Finset Metric
open scoped BigOperators Classical

namespace PaperLean.NGana

noncomputable section

variable {L : Type} [Fintype L]

/-- bounds of the derivatives of order 1 to 5, with the `ℓ¹` norm in one slot. -/
structure DB (F : (L → ℝ) → ℝ) (r A : ℝ) : Prop where
  sm : ContDiffOn ℝ 5 F (ball 0 r)
  bd : ∀ (k : ℕ), k ≤ 5 → ∀ (j : Fin k) (x : L → ℝ), ‖x‖ ≤ r / 2 → ∀ a : Fin k → L → ℝ, |iteratedFDeriv ℝ k F x a| ≤ A / r ^ k * (∑ u, |a j u|) * ∏ i ∈ univ.erase j, ‖a i‖

theorem sup_l1 (a : L → ℝ) : ‖a‖ ≤ ∑ u, |a u| :=
  (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).2 fun u => single_le_sum (f := fun u => |a u|) (fun _ _ => abs_nonneg _) (mem_univ u)

/-- the second order part at `0`. -/
def qF (F : (L → ℝ) → ℝ) (x : L → ℝ) : ℝ := 1 / 2 * fderiv ℝ (fderiv ℝ F) 0 x x

section Quad
variable {F : (L → ℝ) → ℝ} {r : ℝ}

theorem qF_smooth (F : (L → ℝ) → ℝ) (n : ℕ) : ContDiff ℝ n (qF F) := by
  unfold qF
  exact contDiff_const.mul ((fderiv ℝ (fderiv ℝ F) 0).contDiff.clm_apply contDiff_id)

theorem qF_fd (hr : 0 < r) (hF : ContDiffOn ℝ 5 F (ball 0 r)) (x : L → ℝ) : fderiv ℝ (qF F) x = fderiv ℝ (fderiv ℝ F) 0 x := by
  have hs : IsSymmSndFDerivAt ℝ F 0 := (hF.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).isSymmSndFDerivAt (by simp; norm_num)
  set B := fderiv ℝ (fderiv ℝ F) 0 with hB
  have h1 : HasFDerivAt (fun x : L → ℝ => B x x) ((B x).comp (ContinuousLinearMap.id ℝ _) + B.flip x) x := by
    have h2 := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
    exact h2
  have h3 : HasFDerivAt (qF F) ((1 / 2 : ℝ) • ((B x).comp (ContinuousLinearMap.id ℝ _) + B.flip x)) x := h1.const_mul (1 / 2)
  rw [h3.fderiv]
  ext y
  have h4 : B y x = B x y := hs y x
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [h4]; ring

theorem qF_two (hr : 0 < r) (hF : ContDiffOn ℝ 5 F (ball 0 r)) (x : L → ℝ) (a : Fin 2 → L → ℝ) : iteratedFDeriv ℝ 2 (qF F) x a = fderiv ℝ (fderiv ℝ F) 0 (a 0) (a 1) := by
  rw [iteratedFDeriv_two_apply, funext (qF_fd hr hF), ContinuousLinearMap.fderiv]

theorem qF_high (hr : 0 < r) (hF : ContDiffOn ℝ 5 F (ball 0 r)) {k : ℕ} (hk : 3 ≤ k) (x : L → ℝ) (a : Fin k → L → ℝ) : iteratedFDeriv ℝ k (qF F) x a = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 + 2 := ⟨k - 3, by omega⟩
  have h : ‖iteratedFDeriv ℝ (i + 1 + 2) (qF F) x‖ = 0 := by
    rw [show i + 1 + 2 = (i + 1 + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fderiv ℝ (qF F)) = fun _ => fderiv ℝ (fderiv ℝ F) 0 := by
      rw [funext (qF_fd hr hF)]; exact funext fun y => ContinuousLinearMap.fderiv _
    rw [e, iteratedFDeriv_succ_const]; simp
  rw [norm_eq_zero.1 h]; rfl

end Quad

/-! ## the remainder `F - qF F` -/

theorem er {k : ℕ} (m : Fin k) (f : Fin k → ℝ) : ∏ i ∈ univ.erase m, f i = ∏ i, if i = m then 1 else f i := by
  rw [← mul_prod_erase univ _ (mem_univ m), if_pos rfl, one_mul]
  exact prod_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]

omit [Fintype L] in
theorem cons_erase {k : ℕ} (j : Fin k) (f : (L → ℝ) → ℝ) (x : L → ℝ) (a : Fin k → L → ℝ) :
    ∏ i ∈ univ.erase j.succ, f ((Fin.cons x a : Fin (k + 1) → L → ℝ) i) = f x * ∏ i ∈ univ.erase j, f (a i) := by
  rw [er, er, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_inj]
  rw [if_neg (Fin.succ_ne_zero j).symm]

theorem erase_le {k : ℕ} (j : Fin k) (a : Fin k → L → ℝ) : (∑ u, |a j u|) * ∏ i ∈ univ.erase j, ‖a i‖ ≤ ∏ i, ∑ u, |a i u| := by
  rw [← mul_prod_erase univ _ (mem_univ j)]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => abs_nonneg _)
  gcongr with i _
  exact sup_l1 _

section Rem
variable {F : (L → ℝ) → ℝ} {r A : ℝ}

theorem ball_star {r : ℝ} : ∀ x ∈ ball (0 : L → ℝ) r, ∀ s ∈ Set.Icc (0 : ℝ) 1, s • x ∈ ball (0 : L → ℝ) r := fun x hx s hs => by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  nlinarith [hs.2, norm_nonneg x]

theorem sm_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : L → ℝ) : ‖s • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg hs.1]; nlinarith [hs.2, norm_nonneg x]

theorem DB.diff (h : DB F r A) {k : ℕ} (hk : k ≤ 4) {x : L → ℝ} (hr : 0 < r) (hx : ‖x‖ ≤ r / 2) (a : Fin k → L → ℝ) (j : Fin k) :
    |iteratedFDeriv ℝ k F x a - iteratedFDeriv ℝ k F 0 a| ≤ A / r ^ (k + 1) * (∑ u, |a j u|) * (‖x‖ * ∏ i ∈ univ.erase j, ‖a i‖) := by
  have hxr : x ∈ ball (0 : L → ℝ) r := by rw [mem_ball_zero_iff]; linarith
  refine seg_diff isOpen_ball ball_star (h.sm.of_le (by exact_mod_cast Nat.succ_le_succ hk)) hxr a fun s hs => ?_
  have h2 := h.bd (k + 1) (by omega) j.succ (s • x) ((sm_le hs x).trans hx) (Fin.cons x a)
  rwa [cons_erase j (fun v => ‖v‖) x a, Fin.cons_succ] at h2

theorem rem_two (hr : 0 < r) (h : DB F r A) {x : L → ℝ} (hx : ‖x‖ ≤ r / 2) (a : Fin 2 → L → ℝ) (j : Fin 2) :
    |iteratedFDeriv ℝ 2 F x a - iteratedFDeriv ℝ 2 (qF F) x a| ≤ A / r ^ 3 * (∑ u, |a j u|) * (‖x‖ * ∏ i ∈ univ.erase j, ‖a i‖) := by
  have h1 := h.diff (k := 2) (by norm_num) hr hx a j
  rw [iteratedFDeriv_two_apply (𝕜 := ℝ) F 0] at h1
  rw [qF_two hr h.sm]
  exact h1

theorem rem_one (hr : 0 < r) (hA : 0 ≤ A) (h : DB F r A) (h0 : fderiv ℝ F 0 = 0) {x : L → ℝ} (hx : ‖x‖ ≤ r / 2) (a : Fin 1 → L → ℝ) :
    |iteratedFDeriv ℝ 1 F x a - iteratedFDeriv ℝ 1 (qF F) x a| ≤ A / r ^ 3 * (∑ u, |a 0 u|) * ‖x‖ ^ 2 := by
  have hxr : x ∈ ball (0 : L → ℝ) r := by rw [mem_ball_zero_iff]; linarith
  have hq : ∀ k : ℕ, ContDiff ℝ k (qF F) := qF_smooth F
  have hat : ∀ (k : ℕ), k ≤ 5 → ∀ y ∈ ball (0 : L → ℝ) r, ContDiffAt ℝ k F y := fun k hk y hy => (h.sm.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by exact_mod_cast hk)
  have hR : ContDiffOn ℝ (1 + 1 : ℕ) (F - qF F) (ball 0 r) := (h.sm.of_le (by norm_num)).sub (hq (1 + 1)).contDiffOn
  have e : ∀ (k : ℕ), k ≤ 5 → ∀ y ∈ ball (0 : L → ℝ) r, ∀ m : Fin k → L → ℝ, iteratedFDeriv ℝ k (F - qF F) y m = iteratedFDeriv ℝ k F y m - iteratedFDeriv ℝ k (qF F) y m := fun k hk y hy m => by
    rw [iteratedFDeriv_sub_apply (hat k hk y hy) (hq k).contDiffAt, _root_.sub_apply]
  have h1 := seg_diff isOpen_ball ball_star hR hxr a (C := A / r ^ 3 * (∑ u, |a 0 u|) * ‖x‖ ^ 2) fun s hs => by
    have hsx := (sm_le hs x).trans hx
    rw [e 2 (by norm_num) _ (ball_star x hxr s hs)]
    refine (rem_two hr h hsx (Fin.cons x a) 1).trans ?_
    have e1 := cons_erase (0 : Fin 1) (fun v => ‖v‖) x a
    have e2 : (Fin.succ 0 : Fin 2) = 1 := rfl
    rw [e2] at e1
    have e3 : (Fin.cons x a : Fin 2 → L → ℝ) 1 = a 0 := rfl
    have e4 : ∏ i ∈ (univ : Finset (Fin 1)).erase 0, ‖a i‖ = 1 := by
      rw [show (univ : Finset (Fin 1)).erase 0 = ∅ from rfl, prod_empty]
    rw [show ∏ i ∈ univ.erase (1 : Fin 2), ‖(Fin.cons x a : Fin 2 → L → ℝ) i‖ = ‖x‖ * ∏ i ∈ univ.erase (0 : Fin 1), ‖a i‖ from e1, e3, e4, mul_one, sq]
    have h5 : 0 ≤ A / r ^ 3 * ∑ u, |a 0 u| := mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sm_le hs x) (norm_nonneg _)) h5
  have h2 : iteratedFDeriv ℝ 1 (F - qF F) 0 a = 0 := by
    rw [e 1 (by norm_num) 0 (mem_ball_self hr), iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, h0, qF_fd hr h.sm, map_zero]; simp
  rwa [h2, sub_zero, e 1 (by norm_num) x hxr] at h1

end Rem

/-! ## the function `V` -/

section V
variable {E W G : (L → ℝ) → ℝ} {e C p : ℝ}

/-- the function of L5T. -/
def VV (E W G : (L → ℝ) → ℝ) (x : L → ℝ) : ℝ := E x - qF E x + W x - G x

/-- the constants in one place: `A / r^k` for `r = 1/(C e)`. -/
theorem pw_E (he : 0 < e) (hC : 1 ≤ C) (k : ℕ) : C / e ^ 2 / (1 / (C * e)) ^ (k + 2) = C ^ (k + 3) * e ^ k := by
  have hC0 : 0 < C := by linarith
  rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]
  field_simp
  ring
theorem pw_W (_he : 0 < e) (_hC : 1 ≤ C) (k : ℕ) : C / (1 / (C * e)) ^ k = C ^ (k + 1) * e ^ k := by
  rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]; ring

variable (he : 0 < e) (he1 : e ≤ 1) (hC : 1 ≤ C) (hp : 1 ≤ p) (hpr : p ≤ 1 / (C * e) / 2) (hE : DB E (1 / (C * e)) (C / e ^ 2)) (hW : DB W (1 / (C * e)) C) (hG : DB G (1 / (C * e)) C)
include he hC hE hW hG

theorem VV_d {k : ℕ} (hk : k ≤ 5) {x : L → ℝ} (hx : x ∈ ball (0 : L → ℝ) (1 / (C * e))) (a : Fin k → L → ℝ) :
    iteratedFDeriv ℝ k (VV E W G) x a = (iteratedFDeriv ℝ k E x a - iteratedFDeriv ℝ k (qF E) x a) + iteratedFDeriv ℝ k W x a - iteratedFDeriv ℝ k G x a := by
  have hat : ∀ {F : (L → ℝ) → ℝ} {A : ℝ}, DB F (1 / (C * e)) A → ContDiffAt ℝ k F x := fun h => (h.sm.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast hk)
  have hq : ContDiffAt ℝ k (qF E) x := (qF_smooth E k).contDiffAt
  have e1 : VV E W G = E - qF E + W - G := rfl
  have s1 : ContDiffAt ℝ k (E - qF E) x := (hat hE).sub hq
  have s2 : ContDiffAt ℝ k (E - qF E + W) x := s1.add (hat hW)
  rw [e1, iteratedFDeriv_sub_apply s2 (hat hG), iteratedFDeriv_add_apply s1 (hat hW), iteratedFDeriv_sub_apply (hat hE) hq]
  rfl

theorem VV_smooth : ContDiffOn ℝ 5 (VV E W G) (ball 0 (1 / (C * e))) :=
  ((hE.sm.sub (qF_smooth E 5).contDiffOn).add hW.sm).sub hG.sm

include he1 hp

/-- **all orders 1 to 4.** -/
theorem VV_all (h0 : fderiv ℝ E 0 = 0) {x : L → ℝ} (hx : ‖x‖ ≤ p) (hx2 : ‖x‖ ≤ 1 / (C * e) / 2) {k : ℕ} (h1 : 1 ≤ k) (h4 : k ≤ 4) (a : Fin k → L → ℝ) :
    |iteratedFDeriv ℝ k (VV E W G) x a| ≤ 3 * C ^ 5 * e * p ^ 2 * ∏ i, ∑ u, |a i u| := by
  have hC0 : 0 < C := by linarith
  have hr : 0 < 1 / (C * e) := by positivity
  have hxr : x ∈ ball (0 : L → ℝ) (1 / (C * e)) := by rw [mem_ball_zero_iff]; linarith
  rw [VV_d he hC hE hW hG (by omega) hxr]
  let j : Fin k := ⟨0, h1⟩
  have hP0 : 0 ≤ ∏ i, ∑ u, |a i u| := prod_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp
  have hpp : p ≤ p ^ 2 := by nlinarith
  -- `W` and `G`
  have hwg : ∀ {F : (L → ℝ) → ℝ}, DB F (1 / (C * e)) C → |iteratedFDeriv ℝ k F x a| ≤ C ^ 5 * e * p ^ 2 * ∏ i, ∑ u, |a i u| := fun {F} h => by
    have b1 := h.bd k (by omega) j x hx2 a
    rw [pw_W he hC, mul_assoc] at b1
    refine b1.trans (mul_le_mul ?_ (erase_le j a) (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)) (by positivity))
    have c1 : C ^ (k + 1) ≤ C ^ 5 := pow_le_pow_right₀ hC (by omega)
    have c2 : e ^ k ≤ e := by simpa using pow_le_pow_of_le_one he.le he1 h1
    calc C ^ (k + 1) * e ^ k ≤ C ^ 5 * e := mul_le_mul c1 c2 (by positivity) (by positivity)
      _ ≤ C ^ 5 * e * p ^ 2 := le_mul_of_one_le_right (by positivity) hp2
  -- `E` minus its second order part
  have hEE : |iteratedFDeriv ℝ k E x a - iteratedFDeriv ℝ k (qF E) x a| ≤ C ^ 5 * e * p ^ 2 * ∏ i, ∑ u, |a i u| := by
    have hAr : C / e ^ 2 / (1 / (C * e)) ^ 3 = C ^ 4 * e := by have := pw_E he hC 1; simpa using this
    have c4 : C ^ 4 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
    have hn := norm_nonneg x
    have hS : 0 ≤ ∑ u, |a j u| := sum_nonneg fun _ _ => abs_nonneg _
    have hP1 : 0 ≤ ∏ i ∈ univ.erase j, ‖a i‖ := prod_nonneg fun _ _ => norm_nonneg _
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · have b1 := rem_one hr (by positivity) hE h0 hx2 a
        rw [hAr] at b1
        refine b1.trans ?_
        rw [Fin.prod_univ_one]
        have hx3 : ‖x‖ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hn hx 2
        calc C ^ 4 * e * (∑ u, |a 0 u|) * ‖x‖ ^ 2 ≤ C ^ 5 * e * (∑ u, |a 0 u|) * p ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c4 he.le) hS) hx3 (by positivity) (by positivity)
          _ = _ := by ring
      · have b1 := rem_two hr hE hx2 a j
        rw [hAr] at b1
        refine b1.trans ?_
        calc C ^ 4 * e * (∑ u, |a j u|) * (‖x‖ * ∏ i ∈ univ.erase j, ‖a i‖) = (C ^ 4 * e * ‖x‖) * ((∑ u, |a j u|) * ∏ i ∈ univ.erase j, ‖a i‖) := by ring
          _ ≤ (C ^ 5 * e * p ^ 2) * ∏ i, ∑ u, |a i u| := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right c4 he.le) (hx.trans hpp) hn (by positivity)) (erase_le j a) (mul_nonneg hS hP1) (by positivity)
    · rw [qF_high hr hE.sm h3, sub_zero]
      have b1 := hE.bd k (by omega) j x hx2 a
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      rw [pw_E he hC, mul_assoc] at b1
      refine b1.trans (mul_le_mul ?_ (erase_le j a) (mul_nonneg hS hP1) (by positivity))
      have c1 : C ^ (i + 3) ≤ C ^ 5 := pow_le_pow_right₀ hC (by omega)
      have c2 : e ^ i ≤ e := by simpa using pow_le_pow_of_le_one he.le he1 (show 1 ≤ i by omega)
      calc C ^ (i + 3) * e ^ i ≤ C ^ 5 * e := mul_le_mul c1 c2 (by positivity) (by positivity)
        _ ≤ C ^ 5 * e * p ^ 2 := le_mul_of_one_le_right (by positivity) hp2
  have h5 := hwg hW
  have h6 := hwg hG
  rw [abs_le] at *
  constructor <;> linarith [hEE.1, hEE.2, h5.1, h5.2, h6.1, h6.2]

/-- **along a vector that `G` does not see**: the derivative of order 3 or 4, minus that of `E` at `0`. `m` : the `ℓ¹` norm of the vector in slot `j`; `b` : the product of the
    sup norms of the others. -/
theorem VV_slot {x : L → ℝ} (hx : ‖x‖ ≤ p) (hx2 : ‖x‖ ≤ 1 / (C * e) / 2) {k : ℕ} (h3 : 3 ≤ k) (h4 : k ≤ 4) (a : Fin k → L → ℝ) (j : Fin k) (hz : iteratedFDeriv ℝ k G x a = 0)
    {m b : ℝ} (hm : ∑ u, |a j u| ≤ m) (hb : ∏ i ∈ univ.erase j, ‖a i‖ ≤ b) :
    |iteratedFDeriv ℝ k (VV E W G) x a - iteratedFDeriv ℝ k E 0 a| ≤ 2 * C ^ 6 * e ^ (k - 1) * p * m * b := by
  have hC0 : 0 < C := by linarith
  have hr : 0 < 1 / (C * e) := by positivity
  have hxr : x ∈ ball (0 : L → ℝ) (1 / (C * e)) := by rw [mem_ball_zero_iff]; linarith
  rw [VV_d he hC hE hW hG (by omega) hxr, hz, qF_high hr hE.sm h3]
  have hS : 0 ≤ ∑ u, |a j u| := sum_nonneg fun _ _ => abs_nonneg _
  have hP1 : 0 ≤ ∏ i ∈ univ.erase j, ‖a i‖ := prod_nonneg fun _ _ => norm_nonneg _
  have hm0 : 0 ≤ m := hS.trans hm
  have hb0 : 0 ≤ b := hP1.trans hb
  have hn := norm_nonneg x
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have b1 := hE.diff (by omega) hr hx2 a j
  rw [show i + 1 + 1 = i + 2 from rfl, pw_E he hC] at b1
  have b2 := hW.bd (i + 1) (by omega) j x hx2 a
  rw [pw_W he hC] at b2
  have c1 : C ^ (i + 3) ≤ C ^ 6 := pow_le_pow_right₀ hC (by omega)
  have c2 : C ^ (i + 1 + 1) ≤ C ^ 6 := pow_le_pow_right₀ hC (by omega)
  have c3 : e ^ (i + 1) ≤ e ^ i := pow_le_pow_of_le_one he.le he1 (by omega)
  have d1 : C ^ (i + 3) * e ^ i * (∑ u, |a j u|) * (‖x‖ * ∏ i ∈ univ.erase j, ‖a i‖) ≤ C ^ 6 * e ^ i * m * (p * b) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right c1 (by positivity)) hm hS (by positivity)) (mul_le_mul hx hb hP1 hp0) (mul_nonneg hn hP1) (by positivity)
  have d2 : C ^ (i + 1 + 1) * e ^ (i + 1) * (∑ u, |a j u|) * ∏ i ∈ univ.erase j, ‖a i‖ ≤ C ^ 6 * e ^ i * m * (p * b) :=
    mul_le_mul (mul_le_mul (mul_le_mul c2 c3 (by positivity) (by positivity)) hm hS (by positivity)) (hb.trans (le_mul_of_one_le_left hb0 hp)) hP1 (by positivity)
  have b3 := abs_le.1 (b1.trans d1)
  have b4 := abs_le.1 (b2.trans d2)
  rw [abs_le]
  constructor <;> nlinarith [b3.1, b3.2, b4.1, b4.2]

end V

end

end PaperLean.NGana

#print axioms PaperLean.NGana.VV_all
#print axioms PaperLean.NGana.VV_slot
