import PaperNGm
import PaperNtLow

/-!
# From the averaged curvature to a smooth source (G7): `srcNG : SrcNG`

`X₀ = ∑ wXP ω` has `E X₀⁴ - 3 (E X₀²)² ≥ k` at every level (`KapX0At`). As in `srcLow` (E3): with the source `g = tsrc χ (psi δ₀ 1 τ)`,
`τ` a smooth function close to the tent and `χ` a plateau with short ends, `Zbox (s • g) = E exp (i s Y)`, `Y = ∑ bb ω` (`Zbox_smul`),
and the coefficients of `Y` are within `r` of `wXP` in `ℓ²`, uniformly in the level and the box (`dd_sq`), so `E (X₀ - Y)² ≤ r²` (`gaussianMoments`).
* `k4_close` : `E X⁴ - 3 (E X²)²` changes at most by `r (1/2 + 11 B + 12 B²)` when `E (X - Y)² ≤ r²` and the 2nd and 6th moments of `X`, `Y` are `≤ B`
  (Young's inequality with the parameter `r` in place of Hölder). So `E Y⁴ - 3 (E Y²)² ≥ k/2` for one small `r`; `E Y = 0`, so this is `cum4` of the moments of `Y`.
* `exp_five`, `char_tay` : `|exp (i x) - ∑_{k<5} (i x)^k / k!| ≤ 4 |x|^5` for all real `x`, and `E |Y|^5 ≤ 1 + E Y⁶`.
The third moment is not needed: in `cum4` it is multiplied by the mean, which is 0.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace NgS

open NtL LowP Higgs3dCurv HiggsBridge Filter Topology

/-! ## variables with a sixth moment -/

theorem pow_six (y : ℝ) {k : ℕ} (hk : k ≤ 6) : |y| ^ k ≤ 1 + y ^ 6 := by
  have h6 : |y| ^ 6 = y ^ 6 := (show Even 6 by decide).pow_abs y
  have h0 : 0 ≤ |y| := abs_nonneg y
  rcases le_total |y| 1 with h | h
  · have := pow_le_one₀ (n := k) h0 h
    have : 0 ≤ |y| ^ 6 := by positivity
    linarith
  · have := pow_le_pow_right₀ h hk
    linarith

section Var

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem int_pow {Y : Ω → ℝ} (hm : Measurable Y) (h6 : Integrable (fun ω => Y ω ^ 6) ν) {k : ℕ} (hk : k ≤ 6) : Integrable (fun ω => Y ω ^ k) ν := by
  refine ((integrable_const (1 : ℝ)).add h6).mono' (hm.pow_const k).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  show ‖Y ω ^ k‖ ≤ 1 + Y ω ^ 6
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_six _ hk

theorem mom_le {Y : Ω → ℝ} (h6 : Integrable (fun ω => Y ω ^ 6) ν) {B : ℝ} (hB : ∫ ω, Y ω ^ 6 ∂ν ≤ B) {k : ℕ} (hk : k ≤ 6) : |∫ ω, Y ω ^ k ∂ν| ≤ 1 + B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun ω => 1 + Y ω ^ 6) ((integrable_const (1 : ℝ)).add h6) (ae_of_all _ fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_pow]
    exact pow_six _ hk
  · rw [integral_add (integrable_const _) h6]
    simp only [integral_const, probReal_univ, one_smul]
    linarith

omit [IsProbabilityMeasure ν] in
theorem int_three {f g h h' : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) (hh' : Integrable h' ν) (a b : ℝ) :
    ∫ ω, (f ω + a * g ω + b * (h ω + h' ω)) ∂ν = ∫ ω, f ω ∂ν + a * ∫ ω, g ω ∂ν + b * (∫ ω, h ω ∂ν + ∫ ω, h' ω ∂ν) := by
  have h1 : Integrable (fun ω => a * g ω) ν := hg.const_mul a
  have h2 : Integrable (fun ω => f ω + a * g ω) ν := hf.add h1
  have h3 : Integrable (fun ω => b * (h ω + h' ω)) ν := (hh.add hh').const_mul b
  rw [integral_add h2 h3, integral_add hf h1, integral_const_mul, integral_const_mul, integral_add hh hh']

/-- the fourth cumulant (of variables with mean 0) under a small change in the mean square. -/
theorem k4_close {X Y : Ω → ℝ} (mX : Measurable X) (mY : Measurable Y) (iX : Integrable (fun ω => X ω ^ 6) ν) (iY : Integrable (fun ω => Y ω ^ 6) ν)
    {r B : ℝ} (hr : 0 < r) (hD : ∫ ω, (X ω - Y ω) ^ 2 ∂ν ≤ r ^ 2) (iD : Integrable (fun ω => (X ω - Y ω) ^ 2) ν)
    (X2 : ∫ ω, X ω ^ 2 ∂ν ≤ B) (Y2 : ∫ ω, Y ω ^ 2 ∂ν ≤ B) (X6 : ∫ ω, X ω ^ 6 ∂ν ≤ B) (Y6 : ∫ ω, Y ω ^ 6 ∂ν ≤ B) :
    ∫ ω, X ω ^ 4 ∂ν - 3 * (∫ ω, X ω ^ 2 ∂ν) ^ 2 ≤ ∫ ω, Y ω ^ 4 ∂ν - 3 * (∫ ω, Y ω ^ 2 ∂ν) ^ 2 + r * (1 / 2 + 11 * B + 12 * B ^ 2) := by
  have iX4 := int_pow mX iX (k := 4) (by norm_num)
  have iY4 := int_pow mY iY (k := 4) (by norm_num)
  have iX2 := int_pow mX iX (k := 2) (by norm_num)
  have iY2 := int_pow mY iY (k := 2) (by norm_num)
  have X20 : 0 ≤ ∫ ω, X ω ^ 2 ∂ν := integral_nonneg fun ω => sq_nonneg _
  have Y20 : 0 ≤ ∫ ω, Y ω ^ 2 ∂ν := integral_nonneg fun ω => sq_nonneg _
  have B0 : 0 ≤ B := X20.trans X2
  have hr2 : 1 / (2 * r) * r ^ 2 = r / 2 := by field_simp
  have hq : 0 ≤ 1 / (2 * r) := by positivity
  -- Young's inequality
  have yng : ∀ d p : ℝ, d * p ≤ 1 / (2 * r) * d ^ 2 + r / 2 * p ^ 2 := fun d p => by
    have h : 1 / (2 * r) * d ^ 2 + r / 2 * p ^ 2 - d * p = 1 / (2 * r) * (d - r * p) ^ 2 := by field_simp; ring
    have h1 : 0 ≤ 1 / (2 * r) * (d - r * p) ^ 2 := by positivity
    linarith
  have a4 : ∫ ω, X ω ^ 4 ∂ν ≤ ∫ ω, Y ω ^ 4 ∂ν + r / 2 + 8 * r * B := by
    have i : ∫ ω, X ω ^ 4 ∂ν ≤ ∫ ω, (Y ω ^ 4 + 1 / (2 * r) * (X ω - Y ω) ^ 2 + 4 * r * (X ω ^ 6 + Y ω ^ 6)) ∂ν := by
      refine integral_mono iX4 ((iY4.add (iD.const_mul _)).add ((iX.add iY).const_mul _)) fun ω => ?_
      show X ω ^ 4 ≤ Y ω ^ 4 + 1 / (2 * r) * (X ω - Y ω) ^ 2 + 4 * r * (X ω ^ 6 + Y ω ^ 6)
      generalize X ω = x; generalize Y ω = y
      have h1 := yng (x - y) ((x + y) * (x ^ 2 + y ^ 2))
      have h2 : ((x + y) * (x ^ 2 + y ^ 2)) ^ 2 ≤ 8 * (x ^ 6 + y ^ 6) := by
        have e1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
        have e2 : (x ^ 2 + y ^ 2) ^ 3 ≤ 4 * (x ^ 6 + y ^ 6) := by
          have h3 : 4 * (x ^ 6 + y ^ 6) - (x ^ 2 + y ^ 2) ^ 3 = 3 * ((x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) ^ 2) := by ring
          have h4 : 0 ≤ 3 * ((x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) ^ 2) := by positivity
          linarith
        have e3 := mul_le_mul_of_nonneg_right e1 (sq_nonneg (x ^ 2 + y ^ 2))
        rw [mul_pow]
        nlinarith [e3, e2]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ r / 2 by positivity)
      have h4 : (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) = x ^ 4 - y ^ 4 := by ring
      rw [h4] at h1
      linarith
    rw [int_three iY4 iD iX iY] at i
    have h1 := mul_le_mul_of_nonneg_left hD hq
    rw [hr2] at h1
    have h2 := mul_le_mul_of_nonneg_left (add_le_add X6 Y6) (show 0 ≤ 4 * r by positivity)
    linarith
  have a2 : ∫ ω, Y ω ^ 2 ∂ν ≤ ∫ ω, X ω ^ 2 ∂ν + (r / 2 + 2 * r * B) := by
    have i : ∫ ω, Y ω ^ 2 ∂ν ≤ ∫ ω, (X ω ^ 2 + 1 / (2 * r) * (X ω - Y ω) ^ 2 + r * (X ω ^ 2 + Y ω ^ 2)) ∂ν := by
      refine integral_mono iY2 ((iX2.add (iD.const_mul _)).add ((iX2.add iY2).const_mul _)) fun ω => ?_
      show Y ω ^ 2 ≤ X ω ^ 2 + 1 / (2 * r) * (X ω - Y ω) ^ 2 + r * (X ω ^ 2 + Y ω ^ 2)
      generalize X ω = x; generalize Y ω = y
      have h1 := yng (x - y) (-(x + y))
      have h2 : (-(x + y)) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ r / 2 by positivity)
      have h4 : (x - y) * -(x + y) = y ^ 2 - x ^ 2 := by ring
      rw [h4] at h1
      linarith
    rw [int_three iX2 iD iX2 iY2] at i
    have h1 := mul_le_mul_of_nonneg_left hD hq
    rw [hr2] at h1
    have h2 := mul_le_mul_of_nonneg_left (add_le_add X2 Y2) hr.le
    linarith
  generalize ∫ ω, X ω ^ 2 ∂ν = p at *
  generalize ∫ ω, Y ω ^ 2 ∂ν = q at *
  have hθ : 0 ≤ r / 2 + 2 * r * B := by positivity
  have h5 : q ^ 2 ≤ p ^ 2 + (r / 2 + 2 * r * B) * (2 * B) := by
    have h6 : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by ring
    have h7 : (q - p) * (q + p) ≤ (r / 2 + 2 * r * B) * (q + p) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h8 : (r / 2 + 2 * r * B) * (q + p) ≤ (r / 2 + 2 * r * B) * (2 * B) := mul_le_mul_of_nonneg_left (by linarith) hθ
    linarith
  nlinarith [h5, a4]

/-! ## the Taylor form -/

/-- Taylor's formula of order 4 for all real `x`. -/
theorem exp_five (x : ℝ) : ‖Complex.exp (Complex.I * x) - ∑ k ∈ range 5, (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤ 4 * |x| ^ 5 := by
  have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ |x| := abs_nonneg x
  rcases le_or_gt |x| 1 with h | h
  · have h1 := Complex.exp_bound (x := Complex.I * x) (by rw [hn]; exact h) (n := 5) (by norm_num)
    rw [hn] at h1
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    norm_num [Nat.factorial]
  · have h1 : ‖Complex.exp (Complex.I * x)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    refine (norm_sub_le _ _).trans ?_
    rw [h1]
    have h2 : ‖∑ k ∈ range 5, (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤ ∑ k ∈ range 5, |x| ^ 5 / (k.factorial : ℝ) := by
      refine norm_sum_le_of_le _ fun k hk => ?_
      rw [norm_div, norm_pow, hn, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ h.le (mem_range.1 hk).le) (by positivity)
    have h3 : ∑ k ∈ range 5, |x| ^ 5 / (k.factorial : ℝ) = 65 / 24 * |x| ^ 5 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    have h4 : (1 : ℝ) ≤ |x| ^ 5 := one_le_pow₀ h.le
    rw [h3] at h2
    linarith

/-- the characteristic function against the Taylor polynomial of its moments. -/
theorem char_tay {Y : Ω → ℝ} (hm : Measurable Y) (h6 : Integrable (fun ω => Y ω ^ 6) ν) {B : ℝ} (hB : ∫ ω, Y ω ^ 6 ∂ν ≤ B) (s : ℝ) :
    ‖∫ ω, Complex.exp (Complex.I * ((s * Y ω : ℝ) : ℂ)) ∂ν - tay4 (fun k => ∫ ω, Y ω ^ (k : ℕ) ∂ν) s‖ ≤ 4 * (1 + B) * |s| ^ 5 := by
  have hE : Integrable (fun ω => Complex.exp (Complex.I * ((s * Y ω : ℝ) : ℂ))) ν := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun ω => ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have iT : ∀ k ∈ range 5, Integrable (fun ω => (Complex.I * ((s * Y ω : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) ν := fun k hk => by
    have h1 : Integrable (fun ω => ((Y ω ^ k : ℝ) : ℂ)) ν := (int_pow hm h6 (k := k) (by have := mem_range.1 hk; omega)).ofReal (𝕜 := ℂ)
    refine (h1.const_mul ((Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ))).congr (ae_of_all _ fun ω => ?_)
    show (Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ) * ((Y ω ^ k : ℝ) : ℂ) = (Complex.I * ((s * Y ω : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
    push_cast
    ring
  have e : tay4 (fun k => ∫ ω, Y ω ^ (k : ℕ) ∂ν) s = ∫ ω, ∑ k ∈ range 5, (Complex.I * ((s * Y ω : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) ∂ν := by
    rw [integral_finsetSum _ iT]
    unfold tay4
    rw [Fin.sum_univ_eq_sum_range (fun k => (Complex.I * (s : ℂ)) ^ k * ((∫ ω, Y ω ^ k ∂ν : ℝ) : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) 5]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_complex_ofReal, mul_div_right_comm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show (Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ) * ((Y ω ^ k : ℝ) : ℂ) = (Complex.I * ((s * Y ω : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
    push_cast
    ring
  rw [e, ← integral_sub hE (integrable_finsetSum _ iT)]
  refine (norm_integral_le_of_norm_le (g := fun ω => 4 * |s| ^ 5 * (1 + Y ω ^ 6)) (((integrable_const (1 : ℝ)).add h6).const_mul _) (ae_of_all _ fun ω => ?_)).trans ?_
  · refine (exp_five (s * Y ω)).trans ?_
    rw [abs_mul, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_six _ (by norm_num)) (by positivity)
  · rw [integral_const_mul, integral_add (integrable_const _) h6]
    simp only [integral_const, probReal_univ, one_smul]
    have h1 : 0 ≤ 4 * |s| ^ 5 := by positivity
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right hB 1) h1
    refine h2.trans (le_of_eq ?_)
    ring

end Var

/-! ## linear functionals of the curvature on the torus -/

section Tor

variable (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) (y : HiggsIF.Plaq (ZMod n) → ℝ)

theorem int6 : Integrable (fun ω => lin n y ω ^ 6) (TorusLibF.muT n c) := by
  have h1 := MomentsP8.integrable_exp_lin n c y
  have h2 := MomentsP8.integrable_exp_lin n c (fun p => -y p)
  refine ((h1.add h2).const_mul 720).mono' ((lin_meas n y).pow_const 6).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  show ‖lin n y ω ^ 6‖ ≤ 720 * (Real.exp (lin n y ω) + Real.exp (∑ p, -y p * ω.1 p))
  have e : ∑ p, -y p * ω.1 p = -lin n y ω := by
    unfold lin; rw [← sum_neg_distrib]; exact sum_congr rfl fun p _ => by ring
  rw [e, Real.norm_eq_abs, abs_pow]
  have h := Real.pow_div_factorial_le_exp |lin n y ω| (abs_nonneg _) 6
  have h3 : Real.exp |lin n y ω| ≤ Real.exp (lin n y ω) + Real.exp (-lin n y ω) := by
    rcases abs_cases (lin n y ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-lin n y ω)]
    · linarith [Real.exp_pos (lin n y ω)]
  have e4 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [e4, div_le_iff₀ (by norm_num)] at h
  linarith

/-- the sixth moment. -/
theorem sixth (he : Even n) {M : ℝ} (hM : ∑ p, y p ^ 2 ≤ M) : ∫ ω, lin n y ω ^ 6 ∂(nuP n c) ≤ 90 * M ^ 3 := by
  have g := (interface_proved.gaussianMoments c n he y).2.2 3 (by norm_num)
  change HiggsIF.torusExp (ZMod n) c (fun ω => lin n y ω ^ 6) ≤ _ at g
  rw [tor_nu (int6 n c y)] at g
  refine g.trans ?_
  have S0 : 0 ≤ ∑ p, y p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize ∑ p, y p ^ 2 = S at hM S0
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_pos 1
  have e2 : Real.exp 1 ^ 3 ≤ 27 := (pow_le_pow_left₀ e0.le (show Real.exp 1 ≤ 3 by linarith) 3).trans (by norm_num)
  have e3 : (((2 * 3 : ℕ).factorial : ℕ) : ℝ) * (Real.exp 1 * S / (2 * ((3 : ℕ) : ℝ))) ^ 3 = 10 / 3 * (Real.exp 1 ^ 3 * S ^ 3) := by
    have : (((2 * 3 : ℕ).factorial : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [this]; push_cast; ring
  rw [e3]
  have e5 := mul_le_mul e2 (pow_le_pow_left₀ S0 hM 3) (by positivity) (by norm_num)
  linarith

/-- the fourth cumulant of a close functional. -/
theorem k4_lin (he : Even n) (a : HiggsIF.Plaq (ZMod n) → ℝ) {k r M : ℝ} (hr : 0 < r) (ha2 : ∑ p, a p ^ 2 ≤ M) (hy2 : ∑ p, y p ^ 2 ≤ M) (hd : ∑ p, (a p - y p) ^ 2 ≤ r ^ 2)
    (hk : k ≤ HiggsIF.torusExp (ZMod n) c (fun ω => lin n a ω ^ 4) - 3 * (HiggsIF.torusExp (ZMod n) c (fun ω => lin n a ω ^ 2)) ^ 2) :
    k ≤ ∫ ω, lin n y ω ^ 4 ∂(nuP n c) - 3 * (∫ ω, lin n y ω ^ 2 ∂(nuP n c)) ^ 2 + r * (1 / 2 + 11 * (1 + 90 * M ^ 3) + 12 * (1 + 90 * M ^ 3) ^ 2) := by
  rw [tor_nu (int4 n c a), tor_nu (int2 n c a)] at hk
  have h := (interface_proved.gaussianMoments c n he fun p => a p - y p).2.1
  change HiggsIF.torusExp (ZMod n) c (fun ω => lin n (fun p => a p - y p) ω ^ 2) ≤ _ at h
  have h := h.trans hd
  rw [tor_nu (int2 n c _)] at h
  have e : (fun ω => lin n (fun p => a p - y p) ω ^ 2) = fun ω => (lin n a ω - lin n y ω) ^ 2 := by
    funext ω
    congr 1
    unfold lin; rw [← sum_sub_distrib]; exact sum_congr rfl fun p _ => by ring
  have iD := int_nu (int2 n c fun p => a p - y p)
  rw [e] at h iD
  have a6 := int_nu (int6 n c a)
  have y6 := int_nu (int6 n c y)
  have b1 := sixth n c a he ha2
  have b2 := sixth n c y he hy2
  exact hk.trans (k4_close (lin_meas n a) (lin_meas n y) a6 y6 hr h iD ((le_abs_self _).trans (mom_le a6 b1 (by norm_num))) ((le_abs_self _).trans (mom_le y6 b2 (by norm_num)))
    (b1.trans (by linarith)) (b2.trans (by linarith)))

end Tor

/-! ## the source -/

theorem Zbox_smul [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (χ τ : ℝ → ℝ) (N n : ℕ) [NeZero n] (s : ℝ) : Zbox δ₀ ℓ δm N n (s • tsrc χ (psi δ₀ 1 τ)) =
    HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ) fun ω => Complex.exp (Complex.I * ((s * lin n (bb δ₀ N χ τ) ω : ℝ) : ℂ)) := by
  rw [R2.Zbox_eq δ₀ ℓ δm hδ]
  congr 1
  funext ω
  unfold R2.obs
  congr 3
  unfold lin
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have h := cof_psi hδ one_pos χ τ N n p
  rw [one_mul] at h
  rw [← h]
  simp only [DerP.cof, Pi.smul_apply, smul_eq_mul]
  ring

end NgS

open NgS NtL LowP Higgs3dCurv HiggsBridge Filter Topology in
/-- **G7, the smooth source.** -/
theorem srcNG [LamR] : SrcNG := by
  intro δ₀ hδ ℓ j hj hje δm N₀ n₀ k hk hF
  -- the numbers: `M` bounds the squares of the coefficients, `B` the 2nd and 6th moments, `r` the distance
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1602 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 90 * M ^ 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB, hM]; norm_num
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 / 2 + 11 * (1 + B) + 12 * (1 + B) ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨r, hr0, hr1, hrL⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * L ≤ k / 2 :=
    ⟨min 1 (k / 2 / L), lt_min one_pos (by positivity), min_le_left _ _, by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (k / 2 / L)) hL0.le
      rwa [div_mul_cancel₀ _ hL0.ne'] at this⟩
  have hrr : r ^ 2 ≤ 1 := by nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = r ^ 2 / 1000 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by rw [hκ]; linarith
  -- the source
  obtain ⟨τ, t1, t2, t3⟩ := smooth_tent (ε := κ / 2) (by positivity) (by linarith)
  have t4 : ∀ u, |τ u| ≤ 2 := fun u => by
    have a := abs_le.1 (t2 u)
    have b := Tn_01 u
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  obtain ⟨χ, hχ⟩ := LimP.plat_exists δ₀ (show 0 < κ / 2 * δ₀ by positivity)
  -- the level
  have hlim : Tendsto (fun N : ℕ => 1 / (5 : ℝ) ^ N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show 0 < κ / 2 by positivity))
  refine ⟨tsrc χ (psi δ₀ 1 τ), k / 2, 4 * (1 + B), max N₀ N₁, LimP.tsrc_test hχ.smo (psi_smo hδ t1), by positivity, fun N hN => ⟨max (n₀ N) (4 * 5 ^ N), fun n hadm hn => ?_⟩⟩
  have : NeZero n := ⟨admissible_ne_zero j N n hj hadm⟩
  have he := admissible_even j N n hje hadm
  have h1 := hF N ((le_max_left _ _).trans hN) n hadm ((le_max_left _ _).trans hn)
  have h2 : ∑ p : Pl n, (wXP N p - bb δ₀ N χ τ p) ^ 2 ≤ r ^ 2 := by
    refine (dd_sq ((le_max_right _ _).trans hn) hδ (show 0 < κ / 2 by positivity) hχ t4 t3 t2).trans ?_
    have r1 := (hN₁ N ((le_max_right _ _).trans hN)).le
    have r0 : 0 ≤ 1 / (5 : ℝ) ^ N := by positivity
    have r2 : (κ / 2 + 1 / (5 : ℝ) ^ N) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have r3 : κ ^ 2 ≤ κ := by nlinarith
    have r4 : r ^ 2 = 1000 * κ := by rw [hκ]; ring
    linarith
  have h3 : ∑ p : Pl n, bb δ₀ N χ τ p ^ 2 ≤ 800 := bb_sq hδ hχ t4 t3
  have h4 : ∑ p : Pl n, wXP N p ^ 2 ≤ M := by
    have e : ∑ p : Pl n, wXP N p ^ 2 ≤ ∑ p : Pl n, (2 * (wXP N p - bb δ₀ N χ τ p) ^ 2 + 2 * bb δ₀ N χ τ p ^ 2) :=
      Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (wXP N p - 2 * bb δ₀ N χ τ p)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e
    rw [hM]
    linarith
  have h3' : ∑ p : Pl n, bb δ₀ N χ τ p ^ 2 ≤ M := h3.trans (by rw [hM]; norm_num)
  have h5 := k4_lin n (goalCoeffs δ₀ ℓ N (δm N n) hδ) (bb δ₀ N χ τ) he (wXP N) hr0 h4 h3' h2 h1
  rw [← hB, ← hL] at h5
  have y6 := int_nu (int6 n (goalCoeffs δ₀ ℓ N (δm N n) hδ) (bb δ₀ N χ τ))
  have b6 := sixth n (goalCoeffs δ₀ ℓ N (δm N n) hδ) (bb δ₀ N χ τ) he h3'
  rw [← hB] at b6
  have g1 := (interface_proved.gaussianMoments (goalCoeffs δ₀ ℓ N (δm N n) hδ) n he (bb δ₀ N χ τ)).1
  change HiggsIF.torusExp (ZMod n) _ (lin n (bb δ₀ N χ τ)) = 0 at g1
  rw [tor_nu (int1 n _ _)] at g1
  refine ⟨fun k => ∫ ω, lin n (bb δ₀ N χ τ) ω ^ (k : ℕ) ∂(nuP n (goalCoeffs δ₀ ℓ N (δm N n) hδ)), fun k => ?_, ?_, fun s => ?_⟩
  · exact (mom_le y6 b6 (by omega)).trans (by linarith)
  · have e1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have e2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have e4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    unfold cum4
    simp only [e1, e2, e4, pow_one, g1]
    linarith
  · rw [Zbox_smul δ₀ ℓ (δm N n) hδ]
    have hE : Measurable fun ω => Complex.exp (Complex.I * ((s * lin n (bb δ₀ N χ τ) ω : ℝ) : ℂ)) :=
      Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul (lin_meas n _))))
    rw [tor_nu (TorusLibF.integrable_of_bdd n _ _ hE ⟨1, fun ω => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]⟩)]
    exact char_tay (lin_meas n _) y6 b6 s

end

end PaperLean

example [LamR] : PaperLean.SrcNG := PaperLean.srcNG

#print axioms PaperLean.srcNG
