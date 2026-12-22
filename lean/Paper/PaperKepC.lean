import PaperKepB
import PaperStartProof
import PaperParProof

/-!
# The integral of what is kept (`KepInt`), part C: the average over the phase, the sum over an integer
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

/-- the factor of a removed site label. -/
def g0 (ρ : ℝ) (m : ℂ) (s : ℝ) : ℝ := if -ρ < s then (1 + s / ρ) * gk m ((ρ + s : ℝ) : ℂ) else 0

theorem g0_nn {ρ : ℝ} (hρ : 0 < ρ) (m : ℂ) (s : ℝ) : 0 ≤ g0 ρ m s := by
  unfold g0
  split_ifs with h
  · have h1 : 0 ≤ 1 + s / ρ := by
      have : -1 < s / ρ := by rw [lt_div_iff₀ hρ]; linarith
      linarith
    exact mul_nonneg h1 (gk_nn _ _)
  · exact le_rfl

theorem g0_ms (ρ : ℝ) : Measurable fun p : ℂ × ℝ => g0 ρ p.1 p.2 := by
  unfold g0
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have h1 : Measurable fun p : ℂ × ℝ => 1 + p.2 / ρ := by fun_prop
  have h2 : Measurable fun p : ℂ × ℝ => (p.1, ((ρ + p.2 : ℝ) : ℂ)) := measurable_fst.prodMk (by fun_prop)
  exact h1.mul (LaP.ms_comp gk_ms h2 fun p => rfl)

/-- the integral over a removed site label. -/
def G0 (ρ : ℝ) (m : ℂ) : ℝ≥0∞ := ∫⁻ s : ℝ, ENNReal.ofReal (g0 ρ m s)

theorem G0_ms (ρ : ℝ) : Measurable (G0 ρ) := (g0_ms ρ).ennreal_ofReal.lintegral_prod_right'

theorem gk_rot (m : ℂ) (v : Circle) (z : ℂ) : gk ((v⁻¹ : Circle) * m) z = gk m ((v : ℂ) * z) := by
  unfold gk
  have h1 : (v : ℂ) * z - m = (v : ℂ) * (z - ((v⁻¹ : Circle) : ℂ) * m) := by
    rw [mul_sub, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  rw [h1, norm_mul, Circle.norm_coe, one_mul]

/-- the average of the kernel over the phase of its argument. -/
def hh (m : ℂ) (r : ℝ) : ℝ≥0∞ := ∫⁻ v : Circle, ENNReal.ofReal (gk m ((v : ℂ) * (r : ℂ))) ∂haarC

theorem coeC : Measurable fun v : Circle => (v : ℂ) := AvP.continuous_coeC.measurable

theorem hh_ms (m : ℂ) : Measurable (hh m) := by
  unfold hh
  have h : Measurable fun p : ℝ × Circle => ENNReal.ofReal (gk m ((p.2 : ℂ) * (p.1 : ℂ))) :=
    (gk_ms.comp (measurable_const.prodMk ((coeC.comp measurable_snd).mul (Complex.measurable_ofReal.comp measurable_fst)))).ennreal_ofReal
  exact h.lintegral_prod_right'

/-- the mass of the kernel in polar coordinates. -/
theorem hh_mass (m : ℂ) {ρ : ℝ} : ∫⁻ s in Set.Ici (-ρ), ENNReal.ofReal (2 * Real.pi * (ρ + s)) * hh m (ρ + s) = 2 := by
  have h1 : ∫⁻ z : ℂ, hh m (ρ + (‖z‖ - ρ)) = ∫⁻ s in Set.Ici (-ρ), ENNReal.ofReal (2 * Real.pi * (ρ + s)) * hh m (ρ + s) := by
    have a1 : Measurable fun z : ℂ => ‖z‖ - ρ := by fun_prop
    have a2 : Measurable fun s : ℝ => hh m (ρ + s) := (hh_ms m).comp (measurable_const_add _)
    have a3 := lintegral_map (μ := (volume : Measure ℂ)) a2 a1
    rw [← a3, StP.map_norm ρ, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) a2]
    rfl
  rw [← h1]
  have h2 : ∀ z : ℂ, hh m (ρ + (‖z‖ - ρ)) = ∫⁻ v : Circle, ENNReal.ofReal (gk m ((v : ℂ) * z)) ∂haarC := fun z => by
    have e : ρ + (‖z‖ - ρ) = ‖z‖ := by ring
    rw [e]
    unfold hh
    have h3 := lintegral_mul_right_eq_self (μ := haarC) (fun v : Circle => ENNReal.ofReal (gk m ((v : ℂ) * (‖z‖ : ℂ)))) (phC z)
    rw [← h3]
    refine lintegral_congr fun v => ?_
    rw [Circle.coe_mul, mul_assoc, PaP.phC_mul]
  rw [lintegral_congr h2]
  have h4 : Measurable fun p : ℂ × Circle => ENNReal.ofReal (gk m ((p.2 : ℂ) * p.1)) := (gk_ms.comp (measurable_const.prodMk ((coeC.comp measurable_snd).mul measurable_fst))).ennreal_ofReal
  rw [lintegral_lintegral_swap h4.aemeasurable]
  have h5 : ∀ v : Circle, ∫⁻ z : ℂ, ENNReal.ofReal (gk m ((v : ℂ) * z)) = 2 := fun v => by
    rw [← gk_mass (((v⁻¹ : Circle) : ℂ) * m)]
    exact lintegral_congr fun z => by rw [gk_rot]
  rw [lintegral_congr h5, lintegral_const, measure_univ, mul_one]

/-- **the average over the phase**: the factor of a removed site label, with the mean turned by a uniform phase, has the integral `1/(π ρ)`. -/
theorem avg {ρ : ℝ} (hρ : 0 < ρ) (m : ℂ) : ∫⁻ v : Circle, G0 ρ (((v⁻¹ : Circle) : ℂ) * m) ∂haarC ≤ ENNReal.ofReal (1 / (Real.pi * ρ)) := by
  unfold G0
  have hm : Measurable fun p : Circle × ℝ => ENNReal.ofReal (g0 ρ (((p.1⁻¹ : Circle) : ℂ) * m) p.2) :=
    ((g0_ms ρ).comp (((coeC.comp (measurable_inv.comp measurable_fst)).mul measurable_const).prodMk measurable_snd)).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∀ s : ℝ, ∫⁻ v : Circle, ENNReal.ofReal (g0 ρ (((v⁻¹ : Circle) : ℂ) * m) s) ∂haarC ≤ (Set.Ici (-ρ)).indicator (fun s => ENNReal.ofReal (1 / (2 * Real.pi * ρ)) * (ENNReal.ofReal (2 * Real.pi * (ρ + s)) * hh m (ρ + s))) s := by
    intro s
    by_cases hs : -ρ < s
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hs.le)]
      have h2 : ∀ v : Circle, ENNReal.ofReal (g0 ρ (((v⁻¹ : Circle) : ℂ) * m) s) = ENNReal.ofReal (1 + s / ρ) * ENNReal.ofReal (gk m ((v : ℂ) * ((ρ + s : ℝ) : ℂ))) := fun v => by
        unfold g0
        rw [if_pos hs, ENNReal.ofReal_mul' (gk_nn _ _), gk_rot]
      have h3 : Measurable fun v : Circle => ENNReal.ofReal (gk m ((v : ℂ) * ((ρ + s : ℝ) : ℂ))) := (gk_ms.comp (measurable_const.prodMk (coeC.mul measurable_const))).ennreal_ofReal
      rw [lintegral_congr h2, lintegral_const_mul _ h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h4 : 1 / (2 * Real.pi * ρ) * (2 * Real.pi * (ρ + s)) = 1 + s / ρ := by have := Real.pi_pos; field_simp
      rw [h4]
      exact le_rfl
    · have h2 : ∀ v : Circle, ENNReal.ofReal (g0 ρ (((v⁻¹ : Circle) : ℂ) * m) s) = 0 := fun v => by unfold g0; rw [if_neg hs, ENNReal.ofReal_zero]
      rw [lintegral_congr h2, lintegral_zero]
      exact bot_le
  refine (lintegral_mono h1).trans ?_
  have h5 : Measurable fun s : ℝ => ENNReal.ofReal (2 * Real.pi * (ρ + s)) * hh m (ρ + s) := (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (2 * Real.pi * (ρ + s))).mul ((hh_ms m).comp (measurable_const_add _))
  rw [lintegral_indicator measurableSet_Ici, lintegral_const_mul _ h5, hh_mass]
  have h6 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h6, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := Real.pi_pos
  field_simp

/-! ## the sum over an integer -/

theorem em1 : Real.exp (-1) < 1 := by
  have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
  rwa [Real.exp_zero] at this

theorem sum_abs : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · have h : ∀ n : ℕ, Real.exp (-|((n : ℤ) : ℝ)|) = Real.exp (-1) ^ n := fun n => by
      rw [← Real.exp_nat_mul]; congr 1
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]; ring
    simp only [h]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le em1
  · have h : ∀ n : ℕ, Real.exp (-|((-(n : ℤ) : ℤ) : ℝ)|) = Real.exp (-1) ^ n := fun n => by
      rw [← Real.exp_nat_mul]; congr 1
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]; ring
    simp only [h]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le em1

def Ci : ℝ := Real.exp 10 * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)

theorem Ci_one : 1 ≤ Ci := by
  unfold Ci
  have h1 : Real.exp (-|((0 : ℤ) : ℝ)|) ≤ ∑' k : ℤ, Real.exp (-|(k : ℝ)|) := sum_abs.le_tsum 0 fun k _ => (Real.exp_pos _).le
  rw [Int.cast_zero, abs_zero, neg_zero, Real.exp_zero] at h1
  have h2 : (1 : ℝ) ≤ Real.exp 10 := Real.one_le_exp (by norm_num)
  nlinarith

/-- **the sum over the integer of a plaquette.** -/
theorem int_sum {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (f : ℝ) : ∫⁻ l : ℤ, ENNReal.ofReal (Real.exp (-((f + 2 * Real.pi / e * (l : ℝ)) ^ 2 / 4))) ∂Measure.count ≤ ENNReal.ofReal Ci := by
  rw [lintegral_count]
  set t : ℝ := f * e / (2 * Real.pi) with ht
  have hπ := Real.pi_gt_three
  have h1 : ∀ l : ℤ, Real.exp (-((f + 2 * Real.pi / e * (l : ℝ)) ^ 2 / 4)) ≤ Real.exp 10 * Real.exp (-|((l + ⌊t⌋ : ℤ) : ℝ)|) := fun l => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : f + 2 * Real.pi / e * (l : ℝ) = 2 * Real.pi / e * (t + l) := by rw [ht]; field_simp
    have e2 : t + l = Int.fract t + ((l + ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith [Int.floor_add_fract t]
    set u : ℝ := Int.fract t with hu
    set k : ℝ := ((l + ⌊t⌋ : ℤ) : ℝ) with hk
    have hu0 : 0 ≤ u := Int.fract_nonneg t
    have hu1 : u < 1 := Int.fract_lt_one t
    have e3 : 6 ≤ 2 * Real.pi / e := by rw [le_div_iff₀ he]; nlinarith
    have e4 : 36 * (u + k) ^ 2 ≤ (2 * Real.pi / e * (t + l)) ^ 2 := by
      rw [e2, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    rw [e1]
    have e5 : |k| ≤ 9 * (u + k) ^ 2 + 10 := by
      have : k ^ 2 / 2 - u ^ 2 ≤ (u + k) ^ 2 := by nlinarith [sq_nonneg (2 * u + k)]
      have h2 : |k| ≤ k ^ 2 + 1 := by
        rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (k - 1), sq_nonneg (k + 1)]
      nlinarith
    linarith
  calc ∑' l : ℤ, ENNReal.ofReal (Real.exp (-((f + 2 * Real.pi / e * (l : ℝ)) ^ 2 / 4))) ≤ ∑' l : ℤ, ENNReal.ofReal (Real.exp 10 * Real.exp (-|((l + ⌊t⌋ : ℤ) : ℝ)|)) := ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal (h1 l)
    _ = ∑' k : ℤ, ENNReal.ofReal (Real.exp 10 * Real.exp (-|(k : ℝ)|)) := (Equiv.addRight ⌊t⌋).tsum_eq fun k : ℤ => ENNReal.ofReal (Real.exp 10 * Real.exp (-|(k : ℝ)|))
    _ = ENNReal.ofReal Ci := by
        unfold Ci
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (sum_abs.mul_left _)]

end KeP

end

end PaperLean
