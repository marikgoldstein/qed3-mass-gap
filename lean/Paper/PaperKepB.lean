import PaperKepA

/-!
# The integral of what is kept (`KepInt`), part B: integrals over one variable, integration in an order
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

/-! ## integration in an order -/

/-- **integration one variable after the other**: `f i` reads the variable `i` and variables of higher rank; its integral over the variable `i` is at most `C i`. -/
theorem tri {ι : Type} [Fintype ι] (E : ι → Type) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)] (r : ι → ℕ) (hr : Function.Injective r) (f : ι → (∀ i, E i) → ℝ≥0∞) (C : ι → ℝ≥0∞)
    (hm : ∀ i, Measurable (f i)) (hd : ∀ i j, r j < r i → ∀ a t, f i (Function.update a j t) = f i a) (hi : ∀ i a, ∫⁻ t, f i (Function.update a i t) ∂μ i ≤ C i) (hne : Nonempty (∀ i, E i)) :
    ∫⁻ a, ∏ i, f i a ∂Measure.pi μ ≤ ∏ i, C i := by
  have hF : Measurable fun a : (∀ i, E i) => ∏ i, f i a := Finset.measurable_prod _ fun i _ => hm i
  have key : ∀ (k : ℕ) (a : ∀ i, E i), (∫⋯∫⁻_univ.filter (fun i => r i < k), (fun a => ∏ i, f i a) ∂μ) a ≤ (∏ i ∈ univ.filter (fun i => r i < k), C i) * ∏ i ∈ univ.filter (fun i => ¬ r i < k), f i a := by
    intro k
    induction k with
    | zero =>
      intro a
      have h1 : univ.filter (fun i => r i < 0) = (∅ : Finset ι) := filter_false_of_mem fun i _ => by omega
      have h2 : univ.filter (fun i => ¬ r i < 0) = (univ : Finset ι) := filter_true_of_mem fun i _ => by omega
      rw [h1, h2, lmarginal_empty, prod_empty, one_mul]
    | succ k ih =>
      intro a
      by_cases hk : ∃ i, r i = k
      · obtain ⟨i, hi'⟩ := hk
        have h1 : univ.filter (fun j => r j < k + 1) = insert i (univ.filter fun j => r j < k) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro h
            rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
            · exact Or.inr h
            · exact Or.inl (hr (h.trans hi'.symm))
          · rintro (h | h)
            · rw [h, hi']; omega
            · omega
        have h2 : i ∉ univ.filter fun j => r j < k := fun h => by have := (mem_filter.1 h).2; omega
        have h3 : univ.filter (fun j => ¬ r j < k) = insert i (univ.filter fun j => ¬ r j < k + 1) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro h
            by_cases hj : r j = k
            · exact Or.inl (hr (hj.trans hi'.symm))
            · exact Or.inr (by omega)
          · rintro (h | h)
            · rw [h, hi']; omega
            · omega
        have h4 : i ∉ univ.filter fun j => ¬ r j < k + 1 := fun h => by have := (mem_filter.1 h).2; omega
        rw [h1, lmarginal_insert _ hF h2, prod_insert h2]
        have h5 : ∀ t, (∏ j ∈ univ.filter (fun j => ¬ r j < k), f j (Function.update a i t)) = f i (Function.update a i t) * ∏ j ∈ univ.filter (fun j => ¬ r j < k + 1), f j a := fun t => by
          rw [h3, prod_insert h4]
          congr 1
          refine prod_congr rfl fun j hj => hd j i ?_ a t
          have := (mem_filter.1 hj).2
          omega
        calc ∫⁻ t, (∫⋯∫⁻_univ.filter (fun i => r i < k), (fun a => ∏ i, f i a) ∂μ) (Function.update a i t) ∂μ i
            ≤ ∫⁻ t, (∏ j ∈ univ.filter (fun j => r j < k), C j) * (∏ j ∈ univ.filter (fun j => ¬ r j < k + 1), f j a) * f i (Function.update a i t) ∂μ i := by
              refine lintegral_mono fun t => (ih _).trans (le_of_eq ?_)
              rw [h5 t]; ring
          _ = (∏ j ∈ univ.filter (fun j => r j < k), C j) * (∏ j ∈ univ.filter (fun j => ¬ r j < k + 1), f j a) * ∫⁻ t, f i (Function.update a i t) ∂μ i :=
              lintegral_const_mul _ ((hm i).comp (measurable_update a))
          _ ≤ (∏ j ∈ univ.filter (fun j => r j < k), C j) * (∏ j ∈ univ.filter (fun j => ¬ r j < k + 1), f j a) * C i := mul_le_mul_right (hi i a) _
          _ = _ := by ring
      · have h1 : univ.filter (fun j => r j < k + 1) = univ.filter fun j => r j < k := by
          ext j
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro h
            rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
            · exact h
            · exact absurd ⟨j, h⟩ hk
          · intro h; omega
        have h2 : univ.filter (fun j => ¬ r j < k + 1) = univ.filter fun j => ¬ r j < k := by
          ext j
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro h; omega
          · intro h hc
            rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h' | h'
            · exact h h'
            · exact hk ⟨j, h'⟩
        rw [h1, h2]
        exact ih a
  obtain ⟨a₀⟩ := hne
  obtain ⟨k, hk⟩ : ∃ k, ∀ i, r i < k := ⟨(univ.sup r) + 1, fun i => Nat.lt_succ_of_le (le_sup (mem_univ i))⟩
  have h1 : univ.filter (fun i => r i < k) = (univ : Finset ι) := filter_true_of_mem fun i _ => hk i
  have h2 : univ.filter (fun i => ¬ r i < k) = (∅ : Finset ι) := filter_false_of_mem fun i _ => fun h => h (hk i)
  have h3 := key k a₀
  rw [h1, h2, prod_empty, mul_one] at h3
  rw [lintegral_eq_lmarginal_univ a₀]
  exact h3

/-- products of functions of separate variables. -/
theorem prd {ι : Type} [Fintype ι] (E : ι → Type) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)] (f : ∀ i, E i → ℝ≥0∞) (C : ι → ℝ≥0∞) (hm : ∀ i, Measurable (f i)) (hi : ∀ i, ∫⁻ t, f i t ∂μ i ≤ C i)
    (hne : Nonempty (∀ i, E i)) : ∫⁻ a : (∀ i, E i), ∏ i, f i (a i) ∂Measure.pi μ ≤ ∏ i, C i := by
  refine tri E μ (fun i => ((Fintype.equivFin ι i : Fin _) : ℕ)) (fun i j h => (Fintype.equivFin ι).injective (Fin.ext h)) (fun i a => f i (a i)) C (fun i => (hm i).comp (measurable_pi_apply i)) (fun i j hij a t => ?_) (fun i a => ?_) hne
  · have hne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    show f i (Function.update a j t i) = f i (a i)
    rw [Function.update_of_ne hne]
  · refine (lintegral_congr fun t => ?_).trans_le (hi i)
    show f i (Function.update a i t i) = f i t
    rw [Function.update_self]

/-! ## one variable -/

/-- the Gaussian kernel of a complex variable. -/
def gk (m z : ℂ) : ℝ := Real.pi⁻¹ * Real.exp (-(1 / 2) * ‖z - m‖ ^ 2)

theorem gk_nn (m z : ℂ) : 0 ≤ gk m z := by unfold gk; positivity

theorem gk_le (m z : ℂ) : gk m z ≤ 1 := by
  unfold gk
  have h1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h2 : Real.exp (-(1 / 2) * ‖z - m‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖z - m‖])
  exact mul_le_one₀ h1 (Real.exp_pos _).le h2

theorem gk_ms : Measurable fun p : ℂ × ℂ => gk p.1 p.2 := by unfold gk; fun_prop

theorem gau_all {b : ℝ} (hb : 0 < b) : ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-b * ‖z‖ ^ 2)) = ENNReal.ofReal (Real.pi / b) := by
  have h1 : ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) = Real.pi / b := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Complex.finrank_real_complex]
    norm_num
  have h2 : Integrable fun z : ℂ => Real.exp (-b * ‖z‖ ^ 2) := by
    by_contra h
    rw [integral_undef h] at h1
    have : 0 < Real.pi / b := div_pos Real.pi_pos hb
    linarith
  rw [← h1, ofReal_integral_eq_lintegral_ofReal h2 (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)]

/-- the mass of the kernel is 2. -/
theorem gk_mass (m : ℂ) : ∫⁻ z : ℂ, ENNReal.ofReal (gk m z) = 2 := by
  have h1 : ∫⁻ z : ℂ, ENNReal.ofReal (gk m z) = ∫⁻ z : ℂ, ENNReal.ofReal (gk 0 z) := by
    have h2 := lintegral_sub_right_eq_self (μ := (volume : Measure ℂ)) (fun z => ENNReal.ofReal (gk 0 z)) m
    rw [← h2]
    refine lintegral_congr fun z => ?_
    unfold gk
    rw [sub_zero]
  rw [h1]
  have h3 : ∀ z : ℂ, ENNReal.ofReal (gk 0 z) = ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (Real.exp (-(1 / 2) * ‖z‖ ^ 2)) := fun z => by
    unfold gk
    rw [sub_zero, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr h3, lintegral_const_mul _ (by fun_prop), gau_all (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  have h4 : Real.pi⁻¹ * (Real.pi / (1 / 2)) = 2 := by have := Real.pi_pos; field_simp
  rw [h4]; norm_num

/-- a ball. -/
theorem ball_mass {B : ℝ} (hB : 0 ≤ B) : ∫⁻ z : ℂ, ENNReal.ofReal (if ‖z‖ ≤ B then 1 else 0) = ENNReal.ofReal (Real.pi * B ^ 2) := by
  have h1 : ∀ z : ℂ, ENNReal.ofReal (if ‖z‖ ≤ B then 1 else 0) = (Metric.closedBall (0 : ℂ) B).indicator (fun _ => 1) z := fun z => by
    by_cases h : ‖z‖ ≤ B
    · rw [if_pos h, Set.indicator_of_mem (mem_closedBall_zero_iff.2 h), ENNReal.ofReal_one]
    · rw [if_neg h, Set.indicator_of_notMem (fun h' => h (mem_closedBall_zero_iff.1 h')), ENNReal.ofReal_zero]
  rw [lintegral_congr h1, lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, one_mul, Complex.volume_closedBall]
  rw [← ENNReal.ofReal_pow hB, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [NNReal.coe_real_pi, mul_comm]

/-- the factor of what is kept of the quartic term of the finest level (`lamLo e²/16`), with the mass term. -/
def qk [LamR] (K e R : ℝ) (z : ℂ) : ℝ := Real.exp (-(lamLo * e ^ 2 / 16 * (‖z‖ ^ 2 - R ^ 2) ^ 2 - K * e ^ 2 * ‖z‖ ^ 2))

theorem qk_ms [LamR] (K e R : ℝ) : Measurable (qk K e R) := by unfold qk; fun_prop

def Cq [LamR] (K : ℝ) : ℝ := Real.exp (3 * K) * (3 * Real.pi) + Real.exp (32 * K ^ 2 / lamLo + 2 / lamLo) * (4 * Real.pi)

theorem qk_mass [LamR] {K e R : ℝ} (hK : 0 ≤ K) (he : 0 < e) (he1 : e ≤ 1) (hR : 0 ≤ R) (hR1 : e * R ≤ 1) : ∫⁻ z : ℂ, ENNReal.ofReal (qk K e R z) ≤ ENNReal.ofReal (Cq K / e ^ 2) := by
  have h1 : ∀ z : ℂ, qk K e R z ≤ Real.exp (3 * K) * (if ‖z‖ ≤ Real.sqrt (2 * R ^ 2 + 1) then 1 else 0) + Real.exp (32 * K ^ 2 / lamLo + 2 / lamLo) * Real.exp (-(e / 4) * ‖z‖ ^ 2) := by
    intro z
    set s : ℝ := ‖z‖ ^ 2 with hs
    have hs0 : 0 ≤ s := sq_nonneg _
    have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he.le he1
    have hx : e ^ 2 * R ^ 2 ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) hR1
    by_cases h : ‖z‖ ≤ Real.sqrt (2 * R ^ 2 + 1)
    · rw [if_pos h, mul_one]
      have h2 : s ≤ 2 * R ^ 2 + 1 := by
        rw [hs]
        calc ‖z‖ ^ 2 ≤ Real.sqrt (2 * R ^ 2 + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = _ := Real.sq_sqrt (by positivity)
      have h3 : qk K e R z ≤ Real.exp (3 * K) := by
        unfold qk
        rw [← hs]
        refine Real.exp_le_exp.2 ?_
        have h4 : K * e ^ 2 * s ≤ K * 3 := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hK
          nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg e)]
        have h5 : 0 ≤ lamLo * e ^ 2 / 16 * (s - R ^ 2) ^ 2 := by positivity
        linarith
      exact h3.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h, mul_zero, zero_add, ← Real.exp_add]
      have h2 : 2 * R ^ 2 + 1 < s := by
        rw [hs]
        have := not_le.1 h
        calc 2 * R ^ 2 + 1 = Real.sqrt (2 * R ^ 2 + 1) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < ‖z‖ ^ 2 := pow_lt_pow_left₀ this (Real.sqrt_nonneg _) (by norm_num)
      unfold qk
      rw [← hs]
      refine Real.exp_le_exp.2 ?_
      have h3 : s ^ 2 / 4 ≤ (s - R ^ 2) ^ 2 := by nlinarith [sq_nonneg R]
      have h4 : lamLo * e ^ 2 / 16 * (s ^ 2 / 4) ≤ lamLo * e ^ 2 / 16 * (s - R ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : K * e ^ 2 * s ≤ e ^ 2 * (lamLo * s ^ 2 / 128 + 32 * K ^ 2 / lamLo) := by
        have h6 : K * s ≤ lamLo * s ^ 2 / 128 + 32 * K ^ 2 / lamLo := by
          have e1 : lamLo * s ^ 2 / 128 + 32 * K ^ 2 / lamLo - K * s = (lamLo * s - 64 * K) ^ 2 / (128 * lamLo) := by field_simp; ring
          have e2 : 0 ≤ (lamLo * s - 64 * K) ^ 2 / (128 * lamLo) := by positivity
          linarith
        calc K * e ^ 2 * s = e ^ 2 * (K * s) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h6 (sq_nonneg e)
      have h7 : e ^ 2 * (32 * K ^ 2 / lamLo) ≤ 32 * K ^ 2 / lamLo := mul_le_of_le_one_left (by positivity) he2
      have h8 : e * s / 4 ≤ lamLo * e ^ 2 * s ^ 2 / 128 + 2 / lamLo := by
        have e1 : lamLo * e ^ 2 * s ^ 2 / 128 + 2 / lamLo - e * s / 4 = (lamLo * (e * s) - 16) ^ 2 / (128 * lamLo) := by field_simp; ring
        have e2 : 0 ≤ (lamLo * (e * s) - 16) ^ 2 / (128 * lamLo) := by positivity
        linarith
      have h9 : e ^ 2 * (lamLo * s ^ 2 / 128 + 32 * K ^ 2 / lamLo) = lamLo * e ^ 2 * s ^ 2 / 128 + e ^ 2 * (32 * K ^ 2 / lamLo) := by ring
      have h10 : lamLo * e ^ 2 / 16 * (s ^ 2 / 4) = lamLo * e ^ 2 * s ^ 2 / 128 + lamLo * e ^ 2 * s ^ 2 / 128 := by ring
      linarith
  calc ∫⁻ z : ℂ, ENNReal.ofReal (qk K e R z) ≤ ∫⁻ z : ℂ, (ENNReal.ofReal (Real.exp (3 * K)) * ENNReal.ofReal (if ‖z‖ ≤ Real.sqrt (2 * R ^ 2 + 1) then 1 else 0) + ENNReal.ofReal (Real.exp (32 * K ^ 2 / lamLo + 2 / lamLo)) * ENNReal.ofReal (Real.exp (-(e / 4) * ‖z‖ ^ 2))) := by
        refine lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (h1 z)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by split_ifs <;> positivity) (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = ENNReal.ofReal (Real.exp (3 * K)) * ENNReal.ofReal (Real.pi * Real.sqrt (2 * R ^ 2 + 1) ^ 2) + ENNReal.ofReal (Real.exp (32 * K ^ 2 / lamLo + 2 / lamLo)) * ENNReal.ofReal (Real.pi / (e / 4)) := by
        have m1 : Measurable fun z : ℂ => ENNReal.ofReal (if ‖z‖ ≤ Real.sqrt (2 * R ^ 2 + 1) then 1 else 0) := (Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const).ennreal_ofReal
        rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ (by fun_prop), ball_mass (Real.sqrt_nonneg _), gau_all (by positivity)]
    _ ≤ ENNReal.ofReal (Cq K / e ^ 2) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.sq_sqrt (by positivity)]
        unfold Cq
        rw [add_div]
        have hx : e ^ 2 * R ^ 2 ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) hR1
        have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he.le he1
        have hπ := Real.pi_pos
        refine add_le_add ?_ ?_
        · rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [le_div_iff₀ (by positivity)]
          have h2 : (2 * R ^ 2 + 1) * e ^ 2 ≤ 3 := by nlinarith
          nlinarith
        · rw [mul_div_assoc (Real.exp _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [le_div_iff₀ (by positivity)]
          have h2 : Real.pi / (e / 4) * e ^ 2 = 4 * Real.pi * e := by field_simp
          rw [h2]
          nlinarith

end KeP

end

end PaperLean
