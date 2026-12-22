import ShipBase.B2
import RecB.GenPK80.GTiSteps4

set_option autoImplicit false

noncomputable section

namespace RecB.GenPK112.GTiLet4

open RecB.GenPK80.GTiIface

theorem hasSum_g {μ : ℝ} (hμ : 0 < μ) :
    HasSum (fun n : ℤ => Real.exp (-μ * |((n : ℤ) : ℝ)|)) ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) := by
  set q := Real.exp (-μ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq]; calc Real.exp (-μ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have h1 : HasSum (fun n : ℕ => Real.exp (-μ * |(((n : ℤ) : ℤ) : ℝ)|)) (1 - q)⁻¹ := by
    have := hasSum_geometric_of_lt_one hq0 hq1
    convert this using 1
    funext n
    rw [hq, ← Real.exp_nat_mul]
    congr 1; push_cast; rw [abs_of_nonneg (by positivity)]; ring
  have h2 : HasSum (fun n : ℕ => Real.exp (-μ * |(((-((n : ℤ) + 1)) : ℤ) : ℝ)|)) (q * (1 - q)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
    convert this using 1
    funext n
    rw [hq, ← pow_succ', ← Real.exp_nat_mul]
    congr 1; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; ring
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-μ * |((n : ℤ) : ℝ)|)) h1 h2
  have he : (1 + q) / (1 - q) = (1 - q)⁻¹ + q * (1 - q)⁻¹ := by rw [div_eq_mul_inv]; ring
  rw [he]; exact h3

def e3 : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv t := by rfl

theorem e3_symm_apply (t : ℤ × ℤ × ℤ) : e3.symm t = ![t.1, t.2.1, t.2.2] := rfl

theorem hasSum_Smu {μ : ℝ} (hμ : 0 < μ) :
    HasSum (fun x : Fin 3 → ℤ => Real.exp (-μ * ∑ k, |((x k : ℤ) : ℝ)|))
      (((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ 3) := by
  set s := (1 + Real.exp (-μ)) / (1 - Real.exp (-μ)) with hs
  set g : ℤ → ℝ := fun n => Real.exp (-μ * |((n : ℤ) : ℝ)|) with hg
  have h1 : HasSum g s := hasSum_g hμ
  have hg0 : 0 ≤ g := fun n => (Real.exp_pos _).le
  have h23 : HasSum (fun u : ℤ × ℤ => g u.1 * g u.2) (s * s) :=
    h1.mul h1 (h1.summable.mul_of_nonneg h1.summable hg0 hg0)
  have hg00 : 0 ≤ (fun u : ℤ × ℤ => g u.1 * g u.2) := fun u => mul_nonneg (hg0 _) (hg0 _)
  have h123 : HasSum (fun t : ℤ × (ℤ × ℤ) => g t.1 * (g t.2.1 * g t.2.2)) (s * (s * s)) :=
    h1.mul h23 (h1.summable.mul_of_nonneg h23.summable hg0 hg00)
  have hfun : (fun x : Fin 3 → ℤ => Real.exp (-μ * ∑ k, |((x k : ℤ) : ℝ)|)) ∘ e3.symm =
      (fun t : ℤ × (ℤ × ℤ) => g t.1 * (g t.2.1 * g t.2.2)) := by
    funext t
    show Real.exp (-μ * ∑ k, |(((e3.symm t) k : ℤ) : ℝ)|) = g t.1 * (g t.2.1 * g t.2.2)
    rw [e3_symm_apply, Fin.sum_univ_three]
    simp only [hg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have := (Equiv.hasSum_iff e3.symm).mp (hfun ▸ h123)
  convert this using 1
  ring

theorem Smu_eq {μ : ℝ} (hμ : 0 < μ) :
    Params.Smu μ = ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ 3 :=
  (hasSum_Smu hμ).tsum_eq

theorem Smu_ge {μ : ℝ} (hμ : 0 < μ) : (1 / μ) ^ 3 ≤ Params.Smu μ := by
  rw [Smu_eq hμ]
  set q := Real.exp (-μ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq]; calc Real.exp (-μ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have h1q : 0 < 1 - q := by linarith
  have key : 1 - q ≤ μ := by have := Real.add_one_le_exp (-μ); rw [← hq] at this; linarith
  have hbase : 1 / μ ≤ (1 + q) / (1 - q) := by rw [div_le_div_iff₀ hμ h1q]; nlinarith
  exact pow_le_pow_left₀ (by positivity) hbase 3

theorem one_le_Smu {μ : ℝ} (hμ : 0 < μ) : 1 ≤ Params.Smu μ := by
  rw [Smu_eq hμ]
  set q := Real.exp (-μ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq]; calc Real.exp (-μ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have h1q : 0 < 1 - q := by linarith
  have hbase : 1 ≤ (1 + q) / (1 - q) := by rw [le_div_iff₀ h1q]; linarith
  exact one_le_pow₀ hbase

end RecB.GenPK112.GTiLet4

end
