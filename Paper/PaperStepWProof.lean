import PaperStepW
import PaperOneProof
import PaperTruncProof
import PaperPolyProof

/-!
# Proof of `StepIntegralW` and `DensCov` (prover L11, 12-21)

A  the inverse of a form of the class decays (Combes-Thomas); B  exponential and second moment of a Gaussian; C  the parts of `exp h - 1`;
D  the system with one more parameter, a switch of large weight, and limits in the norms; E  integrals over the mass in the norms (Riemann sums);
F  the covariances of all masses are in one class, the mass of a product of pieces; G, H, I  the single pieces: observable, small fields, windows, pairs, vertices;
J, K, L, M  the family of pieces at a fixed mass, its sums, and the one-point theorem applied twice: with the switch (large fields and all interactions disappear at
the switch 0, the weight `(1+t)^(1/4)` of the switch gives the decay in the mass), and to the Gaussian restricted to small fields; N  bounds and scaling of the integrand;
O, P  the derivative in the mass, the limit of large mass, the exponential formula; Q, R  curves of parameters, assembly; S  covariance of the densities.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-! Part A: the inverse of a form of the class; the second moment and the exponential moment of a Gaussian -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

section Mat

variable {L : Type} [Fintype L]

/-- Schur test with a symmetric majorant. -/
theorem schur (m : L → L → ℝ) (hs : ∀ u v, m u v = m v u) (h0 : ∀ u v, 0 ≤ m u v) {κ : ℝ} (hr : ∀ u, ∑ v, m u v ≤ κ) (y : L → ℝ) :
    ∑ u, ∑ v, m u v * |y u * y v| ≤ κ * (y ⬝ᵥ y) := by
  have h1 : ∀ u v, m u v * |y u * y v| ≤ m u v * (y u * y u) / 2 + m v u * (y v * y v) / 2 := by
    intro u v
    rw [hs v u]
    have : |y u * y v| ≤ (y u * y u + y v * y v) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y u - y v), sq_nonneg (y u + y v)]
    have := mul_le_mul_of_nonneg_left this (h0 u v)
    linarith
  calc _ ≤ ∑ u, ∑ v, (m u v * (y u * y u) / 2 + m v u * (y v * y v) / 2) := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h1 u v
    _ = ∑ u, (∑ v, m u v) * (y u * y u) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun u v => m v u * (y v * y v) / 2), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ u, κ * (y u * y u) := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hr u) (mul_self_nonneg _)
    _ = _ := by rw [dotProduct, Finset.mul_sum]

theorem dot_self_nonneg (y : L → ℝ) : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)

theorem exp_sub_one_le_mul (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

theorem abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    exact exp_sub_one_le_mul x
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos h]
    have h2 := Real.add_one_le_exp x
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- the form of the inverse. -/
theorem inv_form {S : Matrix L L ℝ} (hS : S.IsSymm) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : ∀ y : L → ℝ, a * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y))
    (hc : ∀ y : L → ℝ, y ⬝ᵥ (S *ᵥ y) ≤ b * (y ⬝ᵥ y)) (y : L → ℝ) :
    b⁻¹ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S⁻¹ *ᵥ y) ∧ y ⬝ᵥ (S⁻¹ *ᵥ y) ≤ a⁻¹ * (y ⬝ᵥ y) := by
  have hP : S.PosDef := TrP.pd_of_floor hS ha hf
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  set x := S⁻¹ *ᵥ y with hx
  have e : S *ᵥ x = y := by rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hu, Matrix.one_mulVec]
  have ey : y ⬝ᵥ x = x ⬝ᵥ (S *ᵥ x) := by rw [e, dotProduct_comm]
  constructor
  · have h1 := le_trans (mul_nonneg ha.le (dot_self_nonneg (x - b⁻¹ • y))) (hf (x - b⁻¹ • y))
    have h2 : (x - b⁻¹ • y) ⬝ᵥ (S *ᵥ (x - b⁻¹ • y)) = x ⬝ᵥ (S *ᵥ x) - 2 * b⁻¹ * (y ⬝ᵥ y) + b⁻¹ ^ 2 * (y ⬝ᵥ (S *ᵥ y)) := by
      have e2 : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, e]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, e2, smul_eq_mul]
      rw [e]; ring
    rw [h2] at h1
    have h3 : b⁻¹ ^ 2 * (y ⬝ᵥ (S *ᵥ y)) ≤ b⁻¹ * (y ⬝ᵥ y) := by
      have := mul_le_mul_of_nonneg_left (hc y) (sq_nonneg b⁻¹)
      have e3 : b⁻¹ ^ 2 * (b * (y ⬝ᵥ y)) = b⁻¹ * (y ⬝ᵥ y) := by field_simp
      linarith
    rw [ey]; linarith
  · have h1 := hf x
    have h2 : 2 * (y ⬝ᵥ x) ≤ a⁻¹ * (y ⬝ᵥ y) + a * (x ⬝ᵥ x) := by
      have h3 := dot_self_nonneg (y - a • x)
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm x y] at h3
      have h4 := mul_nonneg (inv_pos.2 ha).le h3
      have e4 : a⁻¹ * (y ⬝ᵥ y - a * (y ⬝ᵥ x) - (a * (y ⬝ᵥ x) - a * (a * (x ⬝ᵥ x)))) = a⁻¹ * (y ⬝ᵥ y) - 2 * (y ⬝ᵥ x) + a * (x ⬝ᵥ x) := by
        field_simp; ring
      linarith
    rw [← ey] at h1
    linarith

/-- Combes-Thomas: the decay of the inverse of a form with floor `c`. -/
theorem combes {Q : Type} [Fintype Q] {d : Q → Q → ℕ} (hd : Cubes Q d) {cb : L → Q} {n₀ : ℕ} (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀)
    {B : Matrix L L ℝ} (hS : B.IsSymm) {c C' ν₀ θ : ℝ} (hc : 0 < c) (hC : 0 ≤ C') (hν : 0 < ν₀) (hθ : 0 < θ) (hθ1 : θ ≤ ν₀ / 4)
    (hθ2 : C' * (4 * θ / ν₀) * (n₀ * TrP.Ssh (ν₀ / 2)) ≤ c / 2)
    (hf : ∀ y : L → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) (hB : ∀ u u', |B u u'| ≤ C' * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) (u u₀ : L) :
    |B⁻¹ u u₀| ≤ 2 / c * Real.exp (-θ * (d (cb u) (cb u₀) : ℝ)) := by
  have hP : B.PosDef := TrP.pd_of_floor hS hc hf
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  set D : L → ℝ := fun u => Real.exp (θ * (d (cb u) (cb u₀) : ℝ)) with hD
  have hDp : ∀ u, 0 < D u := fun u => Real.exp_pos _
  set x : L → ℝ := fun u => B⁻¹ u u₀ with hx
  set y : L → ℝ := fun u => D u * x u with hy
  have hBx : ∀ u, ∑ v, B u v * x v = if u = u₀ then 1 else 0 := by
    intro u
    have := congrFun (congrFun (Matrix.mul_nonsing_inv B hu) u) u₀
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  -- the form of the conjugated matrix
  have h1 : y u₀ = ∑ u, ∑ v, (D u * B u v * (D v)⁻¹) * (y u * y v) := by
    have e : ∀ u, ∑ v, (D u * B u v * (D v)⁻¹) * (y u * y v) = D u * y u * ∑ v, B u v * x v := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have := (hDp v).ne'
      simp only [hy]; field_simp
    simp only [e, hBx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have : D u₀ = 1 := by simp [hD, hd.self]
    rw [this, one_mul]
  have h2 : y ⬝ᵥ (B *ᵥ y) = ∑ u, ∑ v, B u v * (y u * y v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  -- the difference
  set m : L → L → ℝ := fun u v => C' * (4 * θ / ν₀) * Real.exp (-(ν₀ / 2) * (d (cb u) (cb v) : ℝ)) with hm
  have hm0 : ∀ u v, 0 ≤ m u v := fun u v => by simp only [hm]; positivity
  have hdif : ∀ u v, |D u * B u v * (D v)⁻¹ - B u v| ≤ m u v := by
    intro u v
    set k : ℝ := (d (cb u) (cb v) : ℝ) with hk
    have hk0 : 0 ≤ k := Nat.cast_nonneg _
    have a1 : (d (cb u) (cb u₀) : ℝ) ≤ k + d (cb v) (cb u₀) := by rw [hk]; exact_mod_cast hd.tri (cb u) (cb v) (cb u₀)
    have a2 : (d (cb v) (cb u₀) : ℝ) ≤ k + d (cb u) (cb u₀) := by
      rw [hk, hd.symm (cb u) (cb v)]; exact_mod_cast hd.tri (cb v) (cb u) (cb u₀)
    set j : ℝ := (d (cb u) (cb u₀) : ℝ) - d (cb v) (cb u₀) with hj
    have hjk : |j| ≤ k := by rw [abs_le]; constructor <;> linarith
    have e1 : D u * B u v * (D v)⁻¹ - B u v = B u v * (Real.exp (θ * j) - 1) := by
      have : D u * (D v)⁻¹ = Real.exp (θ * j) := by
        simp only [hD]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; rw [hj]; ring
      rw [← this]; ring
    have e2 : |Real.exp (θ * j) - 1| ≤ θ * k * Real.exp (θ * k) := by
      have h3 : |θ * j| ≤ θ * k := by rw [abs_mul, abs_of_pos hθ]; exact mul_le_mul_of_nonneg_left hjk hθ.le
      have h4 : |Real.exp (θ * j) - 1| ≤ |θ * j| * Real.exp |θ * j| := abs_exp_sub_one_le _
      exact h4.trans (mul_le_mul h3 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity))
    have e3 : θ * k * Real.exp (θ * k) ≤ 4 * θ / ν₀ * Real.exp (ν₀ / 2 * k) := by
      have h5 : ν₀ / 4 * k ≤ Real.exp (ν₀ / 4 * k) := by linarith [Real.add_one_le_exp (ν₀ / 4 * k)]
      have h6 : Real.exp (θ * k) ≤ Real.exp (ν₀ / 4 * k) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hθ1 hk0)
      have h7 : Real.exp (ν₀ / 2 * k) = Real.exp (ν₀ / 4 * k) * Real.exp (ν₀ / 4 * k) := by rw [← Real.exp_add]; congr 1; ring
      have h8 : θ * k = 4 * θ / ν₀ * (ν₀ / 4 * k) := by field_simp
      rw [h7, h8, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← h8]
      exact mul_le_mul h5 h6 (Real.exp_pos _).le (Real.exp_pos _).le
    rw [e1, abs_mul]
    calc _ ≤ C' * Real.exp (-ν₀ * k) * (4 * θ / ν₀ * Real.exp (ν₀ / 2 * k)) :=
          mul_le_mul (hB u v) (e2.trans e3) (abs_nonneg _) (by positivity)
      _ = C' * (4 * θ / ν₀) * (Real.exp (-ν₀ * k) * Real.exp (ν₀ / 2 * k)) := by ring
      _ = _ := by rw [← Real.exp_add]; simp only [hm]; congr 2; ring
  have h3 : |∑ u, ∑ v, (D u * B u v * (D v)⁻¹) * (y u * y v) - ∑ u, ∑ v, B u v * (y u * y v)| ≤ c / 2 * (y ⬝ᵥ y) := by
    refine le_trans ?_ (schur m (fun u v => by simp only [hm]; rw [hd.symm]) hm0 (κ := c / 2) (fun u => ?_) y)
    · rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hdif u v) (abs_nonneg _)
    · simp only [hm]
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (TrP.labels hd hn₀ (by positivity) (cb u)) (by positivity)).trans hθ2
  have h4 : c / 2 * (y ⬝ᵥ y) ≤ y u₀ := by
    have a := (abs_le.1 h3).1
    have b := hf y
    rw [h2] at b
    rw [← h1] at a
    linarith
  have hsq : ∀ u, y u ^ 2 ≤ y ⬝ᵥ y := fun u => by
    rw [sq]; exact Finset.single_le_sum (f := fun u => y u * y u) (fun i _ => mul_self_nonneg _) (Finset.mem_univ u)
  have h5 : y u₀ ≤ 2 / c := by
    have h6 := hsq u₀
    have h7 : c / 2 * y u₀ ^ 2 ≤ y u₀ := (mul_le_mul_of_nonneg_left h6 (by positivity)).trans h4
    by_contra hn
    push Not at hn
    have h8 : 0 < y u₀ := lt_trans (by positivity) hn
    have h9 : 1 < c / 2 * y u₀ := by
      have := mul_lt_mul_of_pos_left hn (show 0 < c / 2 by positivity)
      have e9 : c / 2 * (2 / c) = 1 := by field_simp
      linarith
    nlinarith
  have h6 : |y u| ≤ 2 / c := by
    have h7 : y u ^ 2 ≤ (2 / c) ^ 2 := by
      have h8 : y ⬝ᵥ y ≤ (2 / c) * y u₀ := by
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / c by positivity)
        have e9 : 2 / c * (c / 2 * (y ⬝ᵥ y)) = y ⬝ᵥ y := by field_simp
        linarith
      have h9 : (2 / c) * y u₀ ≤ (2 / c) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left h5 (by positivity)
      exact (hsq u).trans (h8.trans h9)
    exact abs_le_of_sq_le_sq h7 (by positivity)
  have h7 : x u = y u * Real.exp (-θ * (d (cb u) (cb u₀) : ℝ)) := by
    simp only [hy, hD]
    rw [mul_right_comm, ← Real.exp_add]
    simp
  change |x u| ≤ _
  rw [h7, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le

end Mat

end

end StepP
end PaperLean

/-! Part B: the exponential moment and the second moment of a Gaussian -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

section Gau

variable {I : Type} [Fintype I]

theorem pdens_nonneg' {S : Matrix I I ℝ} (hP : S.PosDef) (x : I → ℝ) : 0 ≤ PRF1P.pdens S x := PRF1P.pdens_nonneg_P1AS5 S hP x

/-- the density times a small Gaussian growth is below a multiple of a wider density. -/
theorem pdens_exp_le {S : Matrix I I ℝ} (hS : S.IsSymm) {a₀ c κ : ℝ} (ha : 0 < a₀) (hc : 0 < c) (hf : ∀ y : I → ℝ, a₀ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y))
    (hcl : ∀ y : I → ℝ, y ⬝ᵥ (S *ᵥ y) ≤ c * (y ⬝ᵥ y)) (hκ : 0 ≤ κ) (hκ1 : 2 * κ * c ≤ 3 / 4) :
    ∃ S' : Matrix I I ℝ, S'.PosDef ∧ ∀ x, PRF1P.pdens S x * Real.exp (κ * (x ⬝ᵥ x)) ≤ 2 ^ Fintype.card I * PRF1P.pdens S' x := by
  have hP : S.PosDef := TrP.pd_of_floor hS ha hf
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  set a : ℝ := 1 - 2 * κ * c with haa
  have ha1 : 1 / 4 ≤ a := by rw [haa]; linarith
  have ha0 : 0 < a := by linarith
  refine ⟨a⁻¹ • S, hP.smul (inv_pos.2 ha0), fun x => ?_⟩
  have e1 : (a⁻¹ • S)⁻¹ = a • S⁻¹ := by
    have := Matrix.inv_smul' (A := S) (Units.mk0 a⁻¹ (inv_ne_zero ha0.ne')) hu
    simpa [Units.smul_def] using this
  have e2 : (a⁻¹ • S).det ^ (-(1 : ℝ) / 2) = a ^ ((Fintype.card I : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_smul, Real.mul_rpow (by positivity) hP.det_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow ha0.le,
      ← Real.rpow_neg ha0.le]
    congr 2; ring
  have h1 : κ * (x ⬝ᵥ x) ≤ κ * c * (x ⬝ᵥ (S⁻¹ *ᵥ x)) := by
    have := (inv_form hS ha hc hf hcl x).1
    have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hκ hc.le)
    have e : κ * c * (c⁻¹ * (x ⬝ᵥ x)) = κ * (x ⬝ᵥ x) := by field_simp
    linarith
  have h2 : 1 ≤ 2 ^ Fintype.card I * a ^ ((Fintype.card I : ℝ) / 2) := by
    have h3 : (2 : ℝ) ^ Fintype.card I = (4 : ℝ) ^ ((Fintype.card I : ℝ) / 2) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]; congr 1; ring
    rw [h3, ← Real.mul_rpow (by norm_num) ha0.le]
    exact Real.one_le_rpow (by linarith) (by positivity)
  unfold PRF1P.pdens
  rw [e1, e2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  set p : ℝ := (2 * Real.pi) ^ (-(Fintype.card I : ℝ) / 2) with hp
  have hp0 : 0 ≤ p := by positivity
  have hd0 : 0 ≤ S.det ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hP.det_pos.le _
  set q := x ⬝ᵥ (S⁻¹ *ᵥ x) with hq
  have h4 : Real.exp (-(1 / 2) * q) * Real.exp (κ * (x ⬝ᵥ x)) ≤ Real.exp (-(1 / 2) * (a * q)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; rw [haa]; linarith
  calc _ = p * S.det ^ (-(1 : ℝ) / 2) * (Real.exp (-(1 / 2) * q) * Real.exp (κ * (x ⬝ᵥ x))) := by ring
    _ ≤ p * S.det ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2) * (a * q)) := mul_le_mul_of_nonneg_left h4 (mul_nonneg hp0 hd0)
    _ = 1 * (p * S.det ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2) * (a * q))) := (one_mul _).symm
    _ ≤ (2 ^ Fintype.card I * a ^ ((Fintype.card I : ℝ) / 2)) * (p * S.det ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2) * (a * q))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem pdens_cont' (S : Matrix I I ℝ) : Continuous (PRF1P.pdens S) := TrP.pdens_cont S

/-- the exponential moment. -/
theorem exp_moment {S : Matrix I I ℝ} (hS : S.IsSymm) {a₀ c κ : ℝ} (ha : 0 < a₀) (hc : 0 < c) (hf : ∀ y : I → ℝ, a₀ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y))
    (hcl : ∀ y : I → ℝ, y ⬝ᵥ (S *ᵥ y) ≤ c * (y ⬝ᵥ y)) (hκ : 0 ≤ κ) (hκ1 : 2 * κ * c ≤ 3 / 4) :
    Integrable (fun x => PRF1P.pdens S x * Real.exp (κ * (x ⬝ᵥ x))) ∧ ∫ x, PRF1P.pdens S x * Real.exp (κ * (x ⬝ᵥ x)) ≤ 2 ^ Fintype.card I := by
  obtain ⟨S', hP', h⟩ := pdens_exp_le hS ha hc hf hcl hκ hκ1
  have hP : S.PosDef := TrP.pd_of_floor hS ha hf
  have hi : Integrable (fun x => 2 ^ Fintype.card I * PRF1P.pdens S' x) := (TrP.pdens_integrable S' hP').const_mul _
  have hi2 : Integrable (fun x => PRF1P.pdens S x * Real.exp (κ * (x ⬝ᵥ x))) := by
    refine hi.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · refine ((pdens_cont' S).mul ?_).aestronglyMeasurable
      refine Real.continuous_exp.comp (continuous_const.mul ?_)
      unfold dotProduct; fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pdens_nonneg' hP x) (Real.exp_pos _).le)]
      exact h x
  refine ⟨hi2, (integral_mono hi2 hi h).trans ?_⟩
  rw [integral_const_mul, PRF1P.pdens_integral_P1AS5 S' hP', mul_one]

theorem line_pdens (S : Matrix I I ℝ) (hS : S.IsSymm) (x v : I → ℝ) :
    HasLineDerivAt ℝ (PRF1P.pdens S) (-(v ⬝ᵥ (S⁻¹ *ᵥ x)) * PRF1P.pdens S x) x v := by
  have hS' : (S⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]
  unfold HasLineDerivAt
  have e : ∀ t : ℝ, (x + t • v) ⬝ᵥ (S⁻¹ *ᵥ (x + t • v)) = x ⬝ᵥ (S⁻¹ *ᵥ x) + 2 * (v ⬝ᵥ (S⁻¹ *ᵥ x)) * t + v ⬝ᵥ (S⁻¹ *ᵥ v) * t ^ 2 := by
    intro t
    have e2 : x ⬝ᵥ (S⁻¹ *ᵥ v) = v ⬝ᵥ (S⁻¹ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS'.eq, dotProduct_comm]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e2, smul_eq_mul]
    ring
  have h1 : HasDerivAt (fun t : ℝ => (x + t • v) ⬝ᵥ (S⁻¹ *ᵥ (x + t • v))) (2 * (v ⬝ᵥ (S⁻¹ *ᵥ x))) 0 := by
    simp only [e]
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (v ⬝ᵥ (S⁻¹ *ᵥ x)))).const_add (x ⬝ᵥ (S⁻¹ *ᵥ x))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (v ⬝ᵥ (S⁻¹ *ᵥ v)))
    refine h2.congr_deriv ?_
    simp
  unfold PRF1P.pdens
  have h3 := ((h1.const_mul (-(1 / 2 : ℝ))).exp).const_mul ((2 * Real.pi) ^ (-(Fintype.card I : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

/-- the second moment of a Gaussian. -/
theorem second_moment {S : Matrix I I ℝ} (hS : S.IsSymm) {a₀ c : ℝ} (ha : 0 < a₀) (hc : 0 < c) (hf : ∀ y : I → ℝ, a₀ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y))
    (hcl : ∀ y : I → ℝ, y ⬝ᵥ (S *ᵥ y) ≤ c * (y ⬝ᵥ y)) (u v : I) :
    Integrable (fun x => PRF1P.pdens S x * (x u * x v)) ∧ ∫ x, PRF1P.pdens S x * (x u * x v) = S u v := by
  have hP : S.PosDef := TrP.pd_of_floor hS ha hf
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  set κ : ℝ := 3 / 8 * c⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨hi, -⟩ := exp_moment hS ha hc hf hcl hκ0.le (by rw [hκ]; field_simp; norm_num)
  have hsq : ∀ (x : I → ℝ) u, x u ^ 2 ≤ x ⬝ᵥ x := fun x u => by
    rw [sq]; exact Finset.single_le_sum (f := fun u => x u * x u) (fun i _ => mul_self_nonneg _) (Finset.mem_univ u)
  have hdom : ∀ F : (I → ℝ) → ℝ, Continuous F → (∀ x, |F x| ≤ 1 + x ⬝ᵥ x) → Integrable fun x => PRF1P.pdens S x * F x := by
    intro F hF hF1
    refine (hi.const_mul (1 + κ⁻¹)).mono' ((pdens_cont' S).mul hF).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pdens_nonneg' hP x), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((hF1 x).trans ?_) (pdens_nonneg' hP x)
    have h0 := dot_self_nonneg x
    have h1 := Real.add_one_le_exp (κ * (x ⬝ᵥ x))
    have h2 : 1 ≤ Real.exp (κ * (x ⬝ᵥ x)) := Real.one_le_exp (by positivity)
    have h3 : κ⁻¹ * (κ * (x ⬝ᵥ x)) = x ⬝ᵥ x := by field_simp
    have h4 : κ⁻¹ * (κ * (x ⬝ᵥ x)) ≤ κ⁻¹ * Real.exp (κ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hab : ∀ a b : ℝ, |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := fun a b => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have i2 : ∀ u v, Integrable fun x : I → ℝ => PRF1P.pdens S x * (x u * x v) := fun u v => by
    refine hdom _ (by fun_prop) fun x => (hab _ _).trans ?_
    linarith [hsq x u, hsq x v]
  have i1 : ∀ u, Integrable fun x : I → ℝ => PRF1P.pdens S x * x u := fun u => by
    refine hdom _ (by fun_prop) fun x => ?_
    have := hab 1 (x u)
    rw [one_mul] at this
    linarith [hsq x u, dot_self_nonneg x]
  refine ⟨i2 u v, ?_⟩
  -- integration by parts
  have key : ∀ w, ∑ z, S⁻¹ w z * ∫ x, PRF1P.pdens S x * (x u * x z) = if u = w then 1 else 0 := by
    intro w
    have hE : ∀ x : I → ℝ, (Pi.single w (1 : ℝ) : I → ℝ) ⬝ᵥ (S⁻¹ *ᵥ x) = ∑ z, S⁻¹ w z * x z := fun x => by
      rw [single_one_dotProduct]; rfl
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (I → ℝ))) (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := fun x : I → ℝ => x u) (f' := fun _ => if u = w then 1 else 0) (g := PRF1P.pdens S)
      (g' := fun x => -((Pi.single w (1 : ℝ) : I → ℝ) ⬝ᵥ (S⁻¹ *ᵥ x)) * PRF1P.pdens S x) (v := Pi.single w 1) ?_ ?_ ?_ ?_ (fun x _ => line_pdens S hS x _)
    · simp only [ContinuousLinearMap.mul_apply', hE] at h
      rw [integral_const_mul, PRF1P.pdens_integral_P1AS5 S hP, mul_one] at h
      have e : ∀ x : I → ℝ, x u * (-(∑ z, S⁻¹ w z * x z) * PRF1P.pdens S x) = -∑ z, S⁻¹ w z * (PRF1P.pdens S x * (x u * x z)) := by
        intro x
        rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun z _ => by ring)
      simp only [e] at h
      rw [integral_neg, neg_inj, integral_finsetSum _ fun z _ => (i2 u z).const_mul _] at h
      simpa only [integral_const_mul] using h
    · simp only [ContinuousLinearMap.mul_apply']
      exact (TrP.pdens_integrable S hP).const_mul _
    · simp only [ContinuousLinearMap.mul_apply', hE]
      have e : (fun x : I → ℝ => x u * (-(∑ z, S⁻¹ w z * x z) * PRF1P.pdens S x)) = fun x => ∑ z, -(S⁻¹ w z * (PRF1P.pdens S x * (x u * x z))) := by
        funext x
        rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [e]
      exact integrable_finset_sum _ fun z _ => ((i2 u z).const_mul _).neg
    · simp only [ContinuousLinearMap.mul_apply']
      exact (i1 u).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    · intro x _
      unfold HasLineDerivAt
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single w (1 : ℝ) : I → ℝ) u)).const_add (x u)
      refine h1.congr_deriv ?_
      simp [Pi.single_apply]
  have h2 : ∀ z, ∑ w, S z w * ∑ z', S⁻¹ w z' * ∫ x, PRF1P.pdens S x * (x u * x z') = ∫ x, PRF1P.pdens S x * (x u * x z) := by
    intro z
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ z', ∑ w, S z w * (S⁻¹ w z' * ∫ x, PRF1P.pdens S x * (x u * x z')) = (if z = z' then 1 else 0) * ∫ x, PRF1P.pdens S x * (x u * x z') := by
      intro z'
      have h3 := congrFun (congrFun (Matrix.mul_nonsing_inv S hu) z) z'
      rw [Matrix.mul_apply, Matrix.one_apply] at h3
      rw [← h3, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by ring
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← h2 v]
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hS.apply u v

end Gau

end

end StepP
end PaperLean

/-! Part C: the parts of the exponential of a sum of parts -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

section Conv

variable {I : Type} [Fintype I] {R : Type} [CommRing R]

/-- the product of two families: the union of the sets. -/
def cv (f g : Finset I → R) (T : Finset I) : R := ∑ p : Finset I × Finset I, if p.1 ∪ p.2 = T then f p.1 * g p.2 else 0

def pw (h : Finset I → R) : ℕ → Finset I → R
  | 0 => fun T => if T = ∅ then 1 else 0
  | n + 1 => cv (pw h n) h

theorem sum_cv (f g : Finset I → R) (w : Finset I → R) : ∑ T, w T * cv f g T = ∑ p : Finset I × Finset I, w (p.1 ∪ p.2) * (f p.1 * g p.2) := by
  unfold cv
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem sum_pw (h : Finset I → R) (n : ℕ) : ∑ T, pw h n T = (∑ T, h T) ^ n := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    have := sum_cv (pw h n) h (fun _ => 1)
    simp only [one_mul] at this
    show ∑ T, cv (pw h n) h T = _
    rw [this, pow_succ, ← ih, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]

end Conv

section Parts

variable {I : Type} [Fintype I]

theorem pw_nonneg {b : Finset I → ℝ} (hb : ∀ T, 0 ≤ b T) (n : ℕ) (T : Finset I) : 0 ≤ pw b n T := by
  induction n generalizing T with
  | zero => simp only [pw]; split_ifs <;> norm_num
  | succ n ih =>
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs
    · exact mul_nonneg (ih _) (hb _)
    · exact le_rfl

theorem norm_pw {h : Finset I → ℂ} {b : Finset I → ℝ} {φ : ℝ} (hb : ∀ T, 0 ≤ b T) (hφ : 0 ≤ φ) (hh : ∀ T, ‖h T‖ ≤ b T * φ) (n : ℕ) (T : Finset I) :
    ‖pw h n T‖ ≤ pw b n T * φ ^ n := by
  induction n generalizing T with
  | zero => simp only [pw]; split_ifs <;> simp
  | succ n ih =>
    show ‖cv (pw h n) h T‖ ≤ cv (pw b n) b T * _
    unfold cv
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · rw [norm_mul]
      refine (mul_le_mul (ih _) (hh _) (norm_nonneg _) (mul_nonneg (pw_nonneg hb _ _) (pow_nonneg hφ _))).trans (le_of_eq ?_)
      rw [pow_succ]; ring
    · simp

theorem wt_pw {Q : Type} (s : Sys Q) (q : Q) {b : Finset s.I → ℝ} (hb : ∀ T, 0 ≤ b T) (n : ℕ) :
    ∑ T, s.wt q T * pw b n T ≤ (∑ T, s.wt q T * b T) ^ n := by
  have hw : ∀ T, 0 ≤ s.wt q T := fun T => zero_le_one.trans (s.one_le q T)
  induction n with
  | zero => simp [pw, s.wt_empty]
  | succ n ih =>
    show ∑ T, s.wt q T * cv (pw b n) b T ≤ _
    rw [sum_cv]
    calc _ ≤ ∑ p : Finset s.I × Finset s.I, (s.wt q p.1 * pw b n p.1) * (s.wt q p.2 * b p.2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine (mul_le_mul_of_nonneg_right (s.wt_union q p.1 p.2) (mul_nonneg (pw_nonneg hb _ _) (hb _))).trans (le_of_eq ?_)
          ring
      _ = (∑ T, s.wt q T * pw b n T) * ∑ T, s.wt q T * b T := by
          rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
      _ ≤ _ := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun T _ => mul_nonneg (hw T) (hb T))

theorem pw_reads {Q : Type} (s : Sys Q) {h : Finset s.I → s.Om → ℂ} (hr : ∀ T, s.Reads T (h T)) (n : ℕ) (T : Finset s.I) :
    s.Reads T fun ω => pw (fun T => h T ω) n T := by
  induction n generalizing T with
  | zero => intro ω ω' _; rfl
  | succ n ih =>
    intro ω ω' hω
    show cv _ _ T = cv _ _ T
    unfold cv
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · exact congrArg₂ (· * ·) (ih p.1 ω ω' fun i hi => hω i (hp ▸ Finset.mem_union_left _ hi)) (hr p.2 ω ω' fun i hi => hω i (hp ▸ Finset.mem_union_right _ hi))
    · rfl

theorem pw_meas {Y : Type} [MeasurableSpace Y] {h : Finset I → Y → ℂ} (hm : ∀ T, Measurable (h T)) (n : ℕ) (T : Finset I) :
    Measurable fun y => pw (fun T => h T y) n T := by
  induction n generalizing T with
  | zero => exact measurable_const
  | succ n ih =>
    show Measurable fun y => cv _ _ T
    unfold cv
    refine Finset.measurable_fun_sum _ fun p _ => ?_
    split_ifs
    · exact (ih _).mul (hm _)
    · exact measurable_const

theorem hasSum_exp_sub_one (x : ℝ) : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
  have h0 : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h := (hasSum_nat_add_iff' 1).2 h0
  simpa using h

theorem hasSum_cexp_sub_one (x : ℂ) : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp x - 1) := by
  have h0 : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℂ)) (Complex.exp x) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h := (hasSum_nat_add_iff' 1).2 h0
  simpa using h

/-- **the parts of `exp h - 1`.** -/
theorem exp_parts {Q : Type} (s : Sys Q) (q : Q) {Y : Type} [MeasurableSpace Y] (h : Finset s.I → Y → s.Om → ℂ) (b : Finset s.I → ℝ) (φ : Y → ℝ) (κ : ℝ)
    (hb : ∀ T, 0 ≤ b T) (hφ : ∀ y, 0 ≤ φ y) (hh : ∀ T y ω, ‖h T y ω‖ ≤ b T * φ y) (hκ : ∑ T, s.wt q T * b T ≤ κ) (hr : ∀ T y, s.Reads T (h T y))
    (hm : ∀ T ω, Measurable fun y => h T y ω) :
    ∃ (e : Finset s.I → Y → s.Om → ℂ) (β : Finset s.I → ℝ), (∀ T, 0 ≤ β T) ∧ ∑ T, s.wt q T * β T ≤ 1 ∧ (∀ T y, s.Reads T (e T y)) ∧
      (∀ T ω, Measurable fun y => e T y ω) ∧ (∀ T y ω, ‖e T y ω‖ ≤ β T * (Real.exp (2 * κ * φ y) - 1)) ∧
      (∀ y ω, ∑ T, e T y ω = Complex.exp (∑ T, h T y ω) - 1) ∧ ∀ ω y y', (∀ T, h T y ω = h T y' ω) → ∀ T, e T y ω = e T y' ω := by
  have hw : ∀ T, 0 ≤ s.wt q T := fun T => zero_le_one.trans (s.one_le q T)
  have hκ0 : 0 ≤ κ := (Finset.sum_nonneg fun T _ => mul_nonneg (hw T) (hb T)).trans hκ
  rcases hκ0.eq_or_lt with h0 | hκp
  · -- everything is zero
    have hz : ∀ T, b T = 0 := fun T => by
      have h1 : s.wt q T * b T ≤ 0 := (Finset.single_le_sum (f := fun T => s.wt q T * b T) (fun U _ => mul_nonneg (hw U) (hb U)) (Finset.mem_univ T)).trans
        (hκ.trans h0.symm.le)
      have h2 := s.one_le q T
      have h3 := hb T
      nlinarith
    have hz2 : ∀ T y ω, h T y ω = 0 := fun T y ω => by
      have := hh T y ω
      rw [hz, zero_mul] at this
      exact norm_le_zero_iff.1 this
    refine ⟨fun _ _ _ => 0, fun _ => 0, fun _ => le_rfl, by simp, fun _ _ _ _ _ => rfl, fun _ _ => measurable_const, fun T y ω => by simp, fun y ω => ?_,
      fun _ _ _ _ _ => rfl⟩
    simp [hz2]
  · have hp0 := fun n T => pw_nonneg hb n T
    set c : ℕ → Finset s.I → ℝ := fun n T => pw b (n + 1) T * (2 * κ)⁻¹ ^ (n + 1) with hc
    have hc0 : ∀ n T, 0 ≤ c n T := fun n T => mul_nonneg (hp0 _ _) (by positivity)
    have hcs : ∀ n, ∑ T, s.wt q T * c n T ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      have e : ∑ T, s.wt q T * c n T = (∑ T, s.wt q T * pw b (n + 1) T) * (2 * κ)⁻¹ ^ (n + 1) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ => by simp only [hc]; ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right ((wt_pw s q hb (n + 1)).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun T _ => mul_nonneg (hw T) (hb T)) hκ _))
        (by positivity)).trans (le_of_eq ?_)
      rw [← mul_pow]; congr 1; field_simp
    have hgs : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
      have := hasSum_geometric_two.mul_right (1 / 2 : ℝ)
      norm_num at this
      simpa [pow_succ] using this
    have hcT : ∀ T, Summable fun n => c n T := fun T => Summable.of_nonneg_of_le (fun n => hc0 n T)
      (fun n => (le_mul_of_one_le_left (hc0 n T) (s.one_le q T)).trans
        ((Finset.single_le_sum (f := fun T => s.wt q T * c n T) (fun U _ => mul_nonneg (hw U) (hc0 n U)) (Finset.mem_univ T)).trans (hcs n))) hgs.summable
    set β : Finset s.I → ℝ := fun T => ∑' n, c n T with hβ
    have hβ0 : ∀ T, 0 ≤ β T := fun T => tsum_nonneg fun n => hc0 n T
    set e : Finset s.I → Y → s.Om → ℂ := fun T y ω => ∑' n : ℕ, pw (fun T => h T y ω) (n + 1) T / ((n + 1).factorial : ℂ) with he
    have hterm : ∀ T y ω n, ‖pw (fun T => h T y ω) (n + 1) T / ((n + 1).factorial : ℂ)‖ ≤ β T * ((2 * κ * φ y) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      intro T y ω n
      rw [norm_div, Complex.norm_natCast]
      have h1 := norm_pw hb (hφ y) (fun T => hh T y ω) (n + 1) T
      have h2 : pw b (n + 1) T * φ y ^ (n + 1) = c n T * (2 * κ * φ y) ^ (n + 1) := by
        simp only [hc]; rw [mul_pow (2 * κ), inv_pow]; field_simp
      have h3 : c n T ≤ β T := (hcT T).le_tsum n fun m _ => hc0 m T
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right (h1.trans ?_) (by positivity)
      rw [h2]
      exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (mul_nonneg (by positivity) (hφ y)) _)
    have hsum : ∀ T y ω, Summable fun n : ℕ => pw (fun T => h T y ω) (n + 1) T / ((n + 1).factorial : ℂ) := fun T y ω =>
      Summable.of_norm_bounded ((hasSum_exp_sub_one (2 * κ * φ y)).summable.mul_left (β T)) (hterm T y ω)
    refine ⟨e, β, hβ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ∑ T, s.wt q T * β T = ∑' n, ∑ T, s.wt q T * c n T := by
        rw [Summable.tsum_finsetSum fun T _ => (hcT T).mul_left _]
        exact Finset.sum_congr rfl fun T _ => tsum_mul_left.symm
      rw [e1, ← hgs.tsum_eq]
      exact Summable.tsum_le_tsum hcs (summable_sum fun T _ => (hcT T).mul_left _) hgs.summable
    · intro T y ω ω' hω
      refine tsum_congr fun n => ?_
      exact congrArg (· / ((n + 1).factorial : ℂ)) (pw_reads s (fun T => hr T y) (n + 1) T ω ω' hω)
    · intro T ω
      have h1 : ∀ N : ℕ, Measurable fun y => ∑ n ∈ Finset.range N, pw (fun T => h T y ω) (n + 1) T / ((n + 1).factorial : ℂ) := fun N =>
        Finset.measurable_fun_sum _ fun n _ => (pw_meas (fun T => hm T ω) (n + 1) T).div_const _
      refine measurable_of_tendsto_metrizable h1 ?_
      rw [tendsto_pi_nhds]
      exact fun y => (hsum T y ω).hasSum.tendsto_sum_nat
    · intro T y ω
      exact tsum_of_norm_bounded ((hasSum_exp_sub_one (2 * κ * φ y)).mul_left (β T)) (hterm T y ω)
    · intro y ω
      simp only [he]
      rw [← Summable.tsum_finsetSum fun T _ => hsum T y ω, ← (hasSum_cexp_sub_one _).tsum_eq]
      refine tsum_congr fun n => ?_
      rw [← Finset.sum_div, sum_pw]
    · intro ω y y' hy T
      have : (fun T => h T y ω) = fun T => h T y' ω := funext hy
      simp only [he, this]

end Parts

end

end StepP
end PaperLean

/-! Part D: the system with one more parameter; limits and integrals in the norms -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

section Ext

variable {Q : Type}

/-- the system `s` with one more parameter, a switch, of weight `W`. -/
def xs (s : Sys Q) (W : ℝ) (hW : 1 ≤ W) : Sys Q where
  I := Option s.I
  fI := inferInstance
  D := fun i => Option.elim i Bool s.D
  wt := fun q T => s.wt q (Finset.eraseNone T) * if none ∈ T then W else 1
  wt_empty := fun q => by simp [s.wt_empty]
  one_le := fun q T => by
    have h := s.one_le q (Finset.eraseNone T)
    split_ifs
    · nlinarith
    · linarith
  wt_mono := fun q S T hST => by
    have h1 := s.wt_mono q _ _ (Finset.eraseNone.monotone hST)
    have h2 := s.one_le q (Finset.eraseNone S)
    have h3 := s.one_le q (Finset.eraseNone T)
    by_cases hS : none ∈ S
    · rw [ite_eq_left_iff.2 (fun h => absurd hS h), ite_eq_left_iff.2 (fun h => absurd (hST hS) h)]
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    · rw [ite_eq_right_iff.2 (fun h => absurd h hS)]
      split_ifs <;> nlinarith
  wt_union := fun q S T => by
    have h1 := s.wt_union q (Finset.eraseNone S) (Finset.eraseNone T)
    have h2 := s.one_le q (Finset.eraseNone S)
    have h3 := s.one_le q (Finset.eraseNone T)
    have e : ∀ a b c d : ℝ, a * c * (b * d) = a * b * (c * d) := fun a b c d => by ring
    rw [e]
    refine mul_le_mul (le_trans (s.wt_mono q _ (Finset.eraseNone S ∪ Finset.eraseNone T) ?_) h1) ?_ ?_ (by nlinarith)
    · intro i hi; simp at hi ⊢; exact hi
    · by_cases hS : none ∈ S <;> by_cases hT : none ∈ T <;> simp [hS, hT]
      nlinarith
    · split_ifs <;> linarith

theorem ins_era {I : Type} (T : Finset (Option I)) (h : none ∈ T) : Finset.insertNone (Finset.eraseNone T) = T := by
  ext i; cases i <;> simp [h]

theorem map_era {I : Type} (T : Finset (Option I)) (h : none ∉ T) : (Finset.eraseNone T).map Function.Embedding.some = T := by
  ext i; cases i <;> simp [h]

variable (s : Sys Q) (W : ℝ) (hW : 1 ≤ W)

def prx (ω' : (xs s W hW).Om) : s.Om := fun i => ω' (some i)
def sgx (ω' : (xs s W hW).Om) : Bool := ω' none
def mkx (ω : s.Om) (σ : Bool) : (xs s W hW).Om := fun i => match i with
  | none => σ
  | some i => ω i

theorem prx_mkx (ω : s.Om) (σ : Bool) : prx s W hW (mkx s W hW ω σ) = ω := rfl
theorem sgx_mkx (ω : s.Om) (σ : Bool) : sgx s W hW (mkx s W hW ω σ) = σ := rfl

theorem xs_lip {d : Q → Q → ℕ} {A γ : ℝ} (h : s.Lip d A γ) : (xs s W hW).Lip d A γ := by
  intro q q' T
  show s.wt q (Finset.eraseNone T) * _ ≤ A * Real.exp (γ * (d q q' : ℝ)) * (s.wt q' (Finset.eraseNone T) * _)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h q q' _) ?_
  split_ifs <;> linarith

/-- sums over the sets of parameters of the larger system. -/
theorem sum_xs {R : Type} [AddCommMonoid R] (g g' : Finset s.I → R) :
    ∑ T : Finset (Option s.I), (if none ∈ T then g (Finset.eraseNone T) else g' (Finset.eraseNone T)) = ∑ T : Finset s.I, g T + ∑ T : Finset s.I, g' T := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun T : Finset (Option s.I) => none ∈ T)]
  congr 1
  · refine Finset.sum_bij' (i := fun T _ => Finset.eraseNone T) (j := fun T _ => Finset.insertNone T) ?_ ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_univ _
    · intro T _; simp
    · intro T hT
      have h := (Finset.mem_filter.1 hT).2
      ext i
      cases i <;> simp [h]
    · intro T _; ext i; simp
    · intro T hT; rw [if_pos (Finset.mem_filter.1 hT).2]
  · refine Finset.sum_bij' (i := fun T _ => Finset.eraseNone T) (j := fun T _ => T.map Function.Embedding.some) ?_ ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_univ _
    · intro T _; simp
    · intro T hT
      have h := (Finset.mem_filter.1 hT).2
      ext i
      cases i <;> simp [h]
    · intro T _; ext i; simp
    · intro T hT; rw [if_neg (Finset.mem_filter.1 hT).2]

/-- the parts `fu` do not depend on the switch, the parts `fb` are multiplied with it. -/
def lf (fu fb : Finset s.I → s.Om → ℂ) (T : Finset (xs s W hW).I) (ω' : (xs s W hW).Om) : ℂ :=
  if none ∈ (show Finset (Option s.I) from T) then (if sgx s W hW ω' then fb (Finset.eraseNone (show Finset (Option s.I) from T)) (prx s W hW ω') else 0)
    else fu (Finset.eraseNone (show Finset (Option s.I) from T)) (prx s W hW ω')

def lb (bu bb : Finset s.I → ℝ) (T : Finset (xs s W hW).I) : ℝ :=
  if none ∈ (show Finset (Option s.I) from T) then bb (Finset.eraseNone (show Finset (Option s.I) from T)) else bu (Finset.eraseNone (show Finset (Option s.I) from T))

theorem lf_reads {fu fb : Finset s.I → s.Om → ℂ} (hu : ∀ T, s.Reads T (fu T)) (hb : ∀ T, s.Reads T (fb T)) (T : Finset (xs s W hW).I) :
    (xs s W hW).Reads T (lf s W hW fu fb T) := by
  intro ω ω' h
  have hp : ∀ i ∈ Finset.eraseNone (show Finset (Option s.I) from T), prx s W hW ω i = prx s W hW ω' i := fun i hi => h (some i) (Finset.mem_eraseNone.1 hi)
  unfold lf
  by_cases hT : none ∈ (show Finset (Option s.I) from T)
  · have hs : sgx s W hW ω = sgx s W hW ω' := h none hT
    rw [if_pos hT, if_pos hT, hs, hb _ _ _ hp]
  · rw [if_neg hT, if_neg hT, hu _ _ _ hp]

theorem lf_sum (fu fb : Finset s.I → s.Om → ℂ) (ω' : (xs s W hW).Om) :
    ∑ T, lf s W hW fu fb T ω' = ∑ T, fu T (prx s W hW ω') + if sgx s W hW ω' then ∑ T, fb T (prx s W hW ω') else 0 := by
  have h := sum_xs s (fun T => if sgx s W hW ω' then fb T (prx s W hW ω') else 0) (fun T => fu T (prx s W hW ω'))
  rw [add_comm]
  refine h.trans ?_
  congr 1
  split_ifs <;> simp

theorem lb_wt (bu bb : Finset s.I → ℝ) (q : Q) :
    ∑ T, (xs s W hW).wt q T * lb s W hW bu bb T = ∑ T, s.wt q T * bu T + W * ∑ T, s.wt q T * bb T := by
  have h := sum_xs s (fun T => W * (s.wt q T * bb T)) (fun T => s.wt q T * bu T)
  rw [← Finset.mul_sum, add_comm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun T _ => ?_
  show s.wt q (Finset.eraseNone (show Finset (Option s.I) from T)) * _ * _ = _
  unfold lb
  split_ifs <;> ring

theorem lf_le {fu fb : Finset s.I → s.Om → ℂ} {bu bb : Finset s.I → ℝ} {g : ℝ} (hu : ∀ T ω, ‖fu T ω‖ ≤ bu T * g) (hb : ∀ T ω, ‖fb T ω‖ ≤ bb T * g)
    (T : Finset (xs s W hW).I) (ω' : (xs s W hW).Om) : ‖lf s W hW fu fb T ω'‖ ≤ lb s W hW bu bb T * g := by
  unfold lf lb
  by_cases hT : none ∈ (show Finset (Option s.I) from T)
  · rw [if_pos hT, if_pos hT]
    split_ifs
    · exact hb _ _
    · rw [norm_zero]; exact (norm_nonneg _).trans (hb _ (prx s W hW ω'))
  · rw [if_neg hT, if_neg hT]; exact hu _ _

/-- the difference between the two values of the switch is small by the weight of the switch. -/
theorem nb_switch {s : Sys Q} {W : ℝ} {hW : 1 ≤ W} {q : Q} {F : (xs s W hW).Om → ℂ} {B : ℝ} (h : (xs s W hW).NB q F B) :
    s.NB q (fun ω => F (mkx s W hW ω true) - F (mkx s W hW ω false)) (2 * B / W) := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have hW0 : 0 < W := by linarith
  let ins : Finset s.I → Finset (xs s W hW).I := fun T => (Finset.insertNone T : Finset (Option s.I))
  refine ⟨fun T ω => f (ins T) (mkx s W hW ω true) - f (ins T) (mkx s W hW ω false), fun T => 2 * b (ins T), fun T => ⟨by linarith [(h1 (ins T)).1], ?_⟩, ?_, ?_, ?_⟩
  · intro ω ω' hω
    have : ∀ σ, f (ins T) (mkx s W hW ω σ) = f (ins T) (mkx s W hW ω' σ) := fun σ => (h1 (ins T)).2 _ _ fun i hi => by
      cases i with
      | none => rfl
      | some i => exact hω i (Finset.some_mem_insertNone.1 hi)
    show f (ins T) (mkx s W hW ω true) - f (ins T) (mkx s W hW ω false) = _
    rw [this true, this false]
  · intro T ω
    refine (norm_sub_le _ _).trans ?_
    linarith [h2 (ins T) (mkx s W hW ω true), h2 (ins T) (mkx s W hW ω false)]
  · intro ω
    show F _ - F _ = _
    rw [h3, h3, ← Finset.sum_sub_distrib]
    have h := sum_xs s (fun T => f (ins T) (mkx s W hW ω true) - f (ins T) (mkx s W hW ω false)) (fun _ => (0 : ℂ))
    simp only [Finset.sum_const_zero, add_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with hT
    · have : ins (Finset.eraseNone (show Finset (Option s.I) from T)) = T := ins_era _ hT
      rw [this]
    · rw [sub_eq_zero]
      refine (h1 T).2 _ _ fun i hi => ?_
      cases i with
      | none => exact absurd hi hT
      | some i => rfl
  · have h := sum_xs s (fun T => s.wt q T * W * b (ins T)) (fun T => s.wt q T * b (show Finset (Option s.I) from T.map Function.Embedding.some))
    have h5 : ∑ T, s.wt q T * W * b (ins T) ≤ B := by
      refine le_trans ?_ h4
      have h6 : 0 ≤ ∑ T, s.wt q T * b (show Finset (Option s.I) from T.map Function.Embedding.some) :=
        Finset.sum_nonneg fun T _ => mul_nonneg (zero_le_one.trans (s.one_le q T)) (h1 _).1
      refine (le_add_of_nonneg_right h6).trans (le_of_eq (h.symm.trans ?_))
      refine Finset.sum_congr rfl fun T _ => ?_
      show _ = s.wt q (Finset.eraseNone (show Finset (Option s.I) from T)) * _ * b T
      split_ifs with hT
      · have : ins (Finset.eraseNone (show Finset (Option s.I) from T)) = T := ins_era _ hT
        rw [this]
      · have : (show Finset (Option s.I) from (Finset.eraseNone (show Finset (Option s.I) from T)).map Function.Embedding.some) = T := map_era _ hT
        rw [this, mul_one]
    have e : ∑ T, s.wt q T * (2 * b (ins T)) = 2 / W * ∑ T, s.wt q T * W * b (ins T) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
    ring

end Ext

section Lim

variable {Q : Type} {s : Sys Q} {q : Q}

/-- the balls of the norm are closed under pointwise limits. -/
theorem nb_lim {F : ℕ → s.Om → ℂ} {G : s.Om → ℂ} {B : ℝ} (h : ∀ n, s.NB q (F n) B) (hl : ∀ ω, Filter.Tendsto (fun n => F n ω) Filter.atTop (nhds (G ω))) :
    s.NB q G B := by
  choose f b h1 h2 h3 h4 using h
  have hw : ∀ T, 0 ≤ s.wt q T := fun T => zero_le_one.trans (s.one_le q T)
  have hbB : ∀ T n, b n T ≤ B := fun T n =>
    (le_mul_of_one_le_left (h1 n T).1 (s.one_le q T)).trans
      ((Finset.single_le_sum (f := fun T => s.wt q T * b n T) (fun U _ => mul_nonneg (hw U) (h1 n U).1) (Finset.mem_univ T)).trans (h4 n))
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ Filter.atTop := by rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  have hb' : ∀ T, ∃ x, Filter.Tendsto (fun n => b n T) U (nhds x) := fun T => by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).ultrafilter_le_nhds (U.map fun n => b n T)
      (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun n => ⟨(h1 n T).1, hbB T n⟩)))
    exact ⟨x, hx⟩
  have hf' : ∀ T ω, ∃ x, Filter.Tendsto (fun n => f n T ω) U (nhds x) := fun T ω => by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (U.map fun n => f n T ω)
      (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun n => by
        show f n T ω ∈ Metric.closedBall (0 : ℂ) B
        rw [mem_closedBall_zero_iff]; exact (h2 n T ω).trans (hbB T n))))
    exact ⟨x, hx⟩
  choose b' hb'' using hb'
  choose f' hf'' using hf'
  refine ⟨f', b', fun T => ⟨ge_of_tendsto' (hb'' T) fun n => (h1 n T).1, fun ω ω' hω => ?_⟩, fun T ω => ?_, fun ω => ?_, ?_⟩
  · refine tendsto_nhds_unique (hf'' T ω) ((hf'' T ω').congr fun n => ?_)
    exact ((h1 n T).2 ω ω' hω).symm
  · exact le_of_tendsto_of_tendsto' (hf'' T ω).norm (hb'' T) fun n => h2 n T ω
  · refine tendsto_nhds_unique ((hl ω).mono_left hU) ?_
    exact (tendsto_finsetSum _ fun T _ => hf'' T ω).congr fun n => (h3 n ω).symm
  · exact le_of_tendsto' (tendsto_finsetSum _ fun T _ => (hb'' T).const_mul _) h4

end Lim

end

end StepP
end PaperLean

/-! Part E: the integral over the mass in the norms (Riemann sums) -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

section Rie

/-- Riemann sums of a continuous function. -/
theorem riemann (g : ℝ → ℂ) (R : ℕ) (hc : ContinuousOn g (Set.Icc 0 (R : ℝ))) :
    Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (R * (n + 1)), (((n : ℝ) + 1)⁻¹ : ℂ) * g ((k : ℝ) * ((n : ℝ) + 1)⁻¹)) Filter.atTop
      (nhds (∫ t in (0 : ℝ)..R, g t)) := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hu (ε / ((R : ℝ) + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  refine ⟨N, fun n hn => ?_⟩
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  have hmδ : m⁻¹ < δ := by
    rw [inv_lt_comm₀ hm0 hδ]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set a : ℕ → ℝ := fun k => (k : ℝ) * m⁻¹ with ha
  have ha1 : ∀ k, a (k + 1) = a k + m⁻¹ := fun k => by simp only [ha]; push_cast; ring
  have haR : a (R * (n + 1)) = R := by simp only [ha, hm]; push_cast; field_simp
  have hmono : Monotone a := fun i j hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have ha0 : a 0 = 0 := by simp [ha]
  have hin : ∀ k < R * (n + 1), Set.uIcc (a k) (a (k + 1)) ⊆ Set.Icc 0 (R : ℝ) := by
    intro k hk
    rw [Set.uIcc_of_le (hmono (Nat.le_succ k)), ← ha0, ← haR]
    exact Set.Icc_subset_Icc (hmono (Nat.zero_le _)) (hmono hk)
  have hint : ∀ k < R * (n + 1), IntervalIntegrable g volume (a k) (a (k + 1)) := fun k hk => (hc.mono (hin k hk)).intervalIntegrable
  have e1 : ∫ t in (0 : ℝ)..R, g t = ∑ k ∈ Finset.range (R * (n + 1)), ∫ t in a k..a (k + 1), g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, ha0, haR]
  rw [e1, dist_eq_norm, ← Finset.sum_sub_distrib]
  have h2 : ∀ k ∈ Finset.range (R * (n + 1)), ‖((m⁻¹ : ℝ) : ℂ) * g ((k : ℝ) * m⁻¹) - ∫ t in a k..a (k + 1), g t‖ ≤ ε / ((R : ℝ) + 1) * m⁻¹ := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have e2 : ((m⁻¹ : ℝ) : ℂ) * g ((k : ℝ) * m⁻¹) = ∫ t in a k..a (k + 1), g (a k) := by
      rw [intervalIntegral.integral_const, ha1, add_sub_cancel_left, Complex.real_smul]
    rw [e2, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk')]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1)) (f := fun t => g (a k) - g t) (C := ε / ((R : ℝ) + 1)) fun t ht => by
      have ht' : t ∈ Set.uIcc (a k) (a (k + 1)) := Set.uIoc_subset_uIcc ht
      have h4 := h (a k) (hin k hk' Set.left_mem_uIcc) t (hin k hk' ht') (by
        rw [Set.uIcc_of_le (hmono (Nat.le_succ k)), ha1] at ht'
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht'.1, ht'.2])
      rw [← dist_eq_norm]; exact h4.le
    rw [ha1, add_sub_cancel_left, abs_of_pos (by positivity)] at h3
    rw [ha1]
    exact h3
  have h5 := (norm_sum_le _ _).trans (Finset.sum_le_sum h2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h5
  have e6 : ((R * (n + 1) : ℕ) : ℝ) * (ε / ((R : ℝ) + 1) * m⁻¹) = R * (ε / ((R : ℝ) + 1)) := by push_cast; rw [hm]; field_simp
  rw [e6] at h5
  have h7 : (R : ℝ) * (ε / ((R : ℝ) + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt h5 h7)
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hm]; push_cast; rfl

variable {Q : Type} {s : Sys Q} {q : Q}

theorem nb_int_fin (g : ℝ → s.Om → ℂ) (b : ℝ → ℝ) (hb0 : ∀ t, 0 ≤ t → 0 ≤ b t) (hanti : AntitoneOn b (Set.Ici 0))
    (hg : ∀ t, 0 ≤ t → s.NB q (g t) (b t)) (hc : ∀ ω, ContinuousOn (fun t => g t ω) (Set.Ici 0)) (R : ℕ) :
    s.NB q (fun ω => ∫ t in (0 : ℝ)..R, g t ω) (b 0 + ∫ t in (0 : ℝ)..R, b t) := by
  refine nb_lim (F := fun n ω => ∑ k ∈ Finset.range (R * (n + 1)), (((n : ℝ) + 1)⁻¹ : ℂ) * g ((k : ℝ) * ((n : ℝ) + 1)⁻¹) ω) (fun n => ?_)
    fun ω => riemann (fun t => g t ω) R ((hc ω).mono fun t ht => ht.1)
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have h1 := Sys.NB.sum (Finset.range (R * (n + 1))) fun k (_ : k ∈ Finset.range (R * (n + 1))) =>
    (hg ((k : ℝ) * m⁻¹) (by positivity)).const_mul ((m⁻¹ : ℝ) : ℂ)
  refine (h1.congr fun ω => ?_).mono ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm]; push_cast; rfl
  · set f : ℝ → ℝ := fun x => m⁻¹ * b (x * m⁻¹) with hf
    have hf0 : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx => mul_nonneg (by positivity) (hb0 _ (by positivity))
    have e1 : ∀ k : ℕ, ‖((m⁻¹ : ℝ) : ℂ)‖ * b ((k : ℝ) * m⁻¹) = f k := fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp only [e1]
    have h2 : ∑ k ∈ Finset.range (R * (n + 1)), f k ≤ f 0 + ∑ k ∈ Finset.range (R * (n + 1)), f (k + 1 : ℕ) := by
      have h3 := Finset.sum_range_succ (fun k : ℕ => f k) (R * (n + 1))
      have h4 := Finset.sum_range_succ' (fun k : ℕ => f k) (R * (n + 1))
      have h5 := hf0 ((R * (n + 1) : ℕ) : ℝ) (Nat.cast_nonneg _)
      rw [h3] at h4
      simp only [Nat.cast_zero] at h4
      linarith
    have h3 : ∑ k ∈ Finset.range (R * (n + 1)), f (k + 1 : ℕ) ≤ ∫ t in (0 : ℝ)..R, b t := by
      have h4 := AntitoneOn.sum_le_integral (f := f) (x₀ := 0) (a := R * (n + 1)) (fun x hx y hy hxy =>
        mul_le_mul_of_nonneg_left (hanti (Set.mem_Ici.2 (mul_nonneg hx.1 (by positivity))) (Set.mem_Ici.2 (mul_nonneg hy.1 (by positivity)))
          (mul_le_mul_of_nonneg_right hxy (by positivity))) (by positivity))
      simp only [zero_add] at h4
      refine h4.trans (le_of_eq ?_)
      simp only [hf]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_right, zero_mul]
      congr 1
      rw [hm]; push_cast; field_simp
    have h4 : f 0 ≤ b 0 := by
      simp only [hf, zero_mul]
      exact mul_le_of_le_one_left (hb0 0 le_rfl) hm1
    linarith

/-- **the integral over the mass.** -/
theorem nb_int (g : ℝ → s.Om → ℂ) (b : ℝ → ℝ) (hb0 : ∀ t, 0 ≤ t → 0 ≤ b t) (hanti : AntitoneOn b (Set.Ici 0)) (hbi : IntegrableOn b (Set.Ioi 0))
    (hg : ∀ t, 0 ≤ t → s.NB q (g t) (b t)) (hc : ∀ ω, ContinuousOn (fun t => g t ω) (Set.Ici 0)) :
    (∀ ω, IntegrableOn (fun t => g t ω) (Set.Ioi 0)) ∧ s.NB q (fun ω => ∫ t in Set.Ioi (0 : ℝ), g t ω) (b 0 + ∫ t in Set.Ioi (0 : ℝ), b t) := by
  have hi : ∀ ω, IntegrableOn (fun t => g t ω) (Set.Ioi 0) := fun ω => by
    refine hbi.mono' (((hc ω).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact (hg t (le_of_lt ht)).norm_le ω
  refine ⟨hi, nb_lim (F := fun R ω => ∫ t in (0 : ℝ)..(R : ℕ), g t ω) (fun R => ?_) fun ω =>
    intervalIntegral_tendsto_integral_Ioi 0 (hi ω) tendsto_natCast_atTop_atTop⟩
  refine (nb_int_fin g b hb0 hanti hg hc R).mono (add_le_add le_rfl ?_)
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg R)]
  refine setIntegral_mono_set hbi ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => hb0 t (le_of_lt ht))) ?_
  exact (Set.Ioc_subset_Ioi_self).eventuallyLE

end Rie

end

end StepP
end PaperLean

/-! Part F: the class of the covariances of all masses; the mass of a product of pieces -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the scaled form with the mass `t`, and its inverse. -/
def Bt (H : Matrix L L ℝ) (t : ℝ) : Matrix L L ℝ := (1 + t)⁻¹ • (H + t • (1 : Matrix L L ℝ))
def Ct (H : Matrix L L ℝ) (t : ℝ) : Matrix L L ℝ := (Bt H t)⁻¹

theorem Bt_symm {H : Matrix L L ℝ} (hH : H.IsSymm) (t : ℝ) : (Bt H t).IsSymm := by
  unfold Bt
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, hH.eq, Matrix.transpose_smul, Matrix.transpose_one]

theorem Bt_quad (H : Matrix L L ℝ) (t : ℝ) (y : L → ℝ) : y ⬝ᵥ (Bt H t *ᵥ y) = (1 + t)⁻¹ * (y ⬝ᵥ (H *ᵥ y) + t * (y ⬝ᵥ y)) := by
  unfold Bt
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, smul_eq_mul]

theorem Bt_floor {H : Matrix L L ℝ} {cH : ℝ} (hf : ∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)) {t : ℝ} (ht : 0 ≤ t) (y : L → ℝ) :
    (cH + t) / (1 + t) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Bt H t *ᵥ y) := by
  rw [Bt_quad, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [hf y]

theorem Bt_ceil {H : Matrix L L ℝ} {CH : ℝ} (hf : ∀ y : L → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ CH * (y ⬝ᵥ y)) {t : ℝ} (ht : 0 ≤ t) (y : L → ℝ) :
    y ⬝ᵥ (Bt H t *ᵥ y) ≤ (CH + t) / (1 + t) * (y ⬝ᵥ y) := by
  rw [Bt_quad, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [hf y]

/-- **the covariances of all masses are in one class.** -/
theorem cov_class (cH CH ν₀ : ℝ) (n₀ : ℕ) (hc : 0 < cH) (hc1 : cH ≤ 1) (hC : 1 ≤ CH) (hν : 0 < ν₀) : ∃ ν₁ : ℝ, 0 < ν₁ ∧
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) →
      ∀ H : Matrix L L ℝ, H.IsSymm → (∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)) → (∀ y : L → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ CH * (y ⬝ᵥ y)) →
        (∀ u u', |H u u'| ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) → ∀ t : ℝ, 0 ≤ t → CovClass d cb (Ct H t) CH⁻¹ cH⁻¹ (2 / cH) ν₁ := by
  set S : ℝ := n₀ * TrP.Ssh (ν₀ / 2) with hS
  have hS0 : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (TrP.Ssh_nonneg _)
  set θ : ℝ := min (ν₀ / 4) (cH * ν₀ / (8 * CH * (S + 1))) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ2 : CH * (4 * θ / ν₀) * S ≤ cH / 2 := by
    have h1 : θ ≤ cH * ν₀ / (8 * CH * (S + 1)) := min_le_right _ _
    have h2 : CH * (4 * θ / ν₀) * S ≤ CH * (4 * (cH * ν₀ / (8 * CH * (S + 1))) / ν₀) * S := by gcongr
    have h3 : CH * (4 * (cH * ν₀ / (8 * CH * (S + 1))) / ν₀) * S = cH / 2 * (S / (S + 1)) := by field_simp; ring
    have h4 : S / (S + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [h3] at h2
    nlinarith
  refine ⟨θ, hθ0, ?_⟩
  intro Q L _ _ d cb hd hn₀ H hH hf hcl hdec t ht
  have h1t : 0 < 1 + t := by linarith
  have hBs := Bt_symm hH t
  have hf' : ∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Bt H t *ᵥ y) := fun y => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg y)) (Bt_floor hf ht y)
    rw [le_div_iff₀ h1t]; nlinarith
  have hc' : ∀ y : L → ℝ, y ⬝ᵥ (Bt H t *ᵥ y) ≤ CH * (y ⬝ᵥ y) := fun y => by
    refine (Bt_ceil hcl ht y).trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg y))
    rw [div_le_iff₀ h1t]; nlinarith
  refine ⟨?_, fun y => (inv_form hBs hc (by linarith) hf' hc' y).1, fun y => (inv_form hBs hc (by linarith) hf' hc' y).2, fun u v => ?_⟩
  · unfold Ct; rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hBs.eq]
  · refine combes hd hn₀ hBs hc (by linarith) hν hθ0 (min_le_left _ _) hθ2 hf' (fun u u' => ?_) u v
    unfold Bt
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h1t)]
    rw [inv_mul_le_iff₀ h1t]
    have h5 := hdec u u'
    by_cases huu : u = u'
    · subst huu
      rw [hd.self] at h5 ⊢
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, ite_true] at h5 ⊢
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg ht]; nlinarith
    · simp only [huu, ite_false, mul_zero, add_zero]
      have h6 : 0 ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ)) := by positivity
      nlinarith

/-- the diagonal of the covariance tends to 1. -/
theorem Ct_diag {H : Matrix L L ℝ} (hH : H.IsSymm) {cH CH : ℝ} (hc : 0 < cH) (hc1 : cH ≤ 1) (hC : 1 ≤ CH)
    (hf : ∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)) (hcl : ∀ y : L → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ CH * (y ⬝ᵥ y)) {t : ℝ} (ht : 0 ≤ t) (u : L) :
    |Ct H t u u - 1| ≤ (CH + cH⁻¹) / (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have h := inv_form (Bt_symm hH t) (a := (cH + t) / (1 + t)) (b := (CH + t) / (1 + t)) (by positivity) (by positivity) (Bt_floor hf ht) (Bt_ceil hcl ht)
    (Pi.single u 1)
  have e1 : (Pi.single u (1 : ℝ) : L → ℝ) ⬝ᵥ (Pi.single u 1) = 1 := by simp
  have e2 : (Pi.single u (1 : ℝ) : L → ℝ) ⬝ᵥ ((Bt H t)⁻¹ *ᵥ (Pi.single u 1)) = Ct H t u u := by simp [Ct]
  rw [e1, e2, mul_one, mul_one, inv_div, inv_div] at h
  have h3 : cH⁻¹ / (1 + t) = 1 / (cH * (1 + t)) := by field_simp
  rw [abs_le, add_div]
  constructor
  · have h4 : 1 - (CH - 1) / (1 + t) ≤ (1 + t) / (CH + t) := by
      rw [le_div_iff₀ (by positivity), sub_mul, one_mul, div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h1t]
      nlinarith
    have h5 : (CH - 1) / (1 + t) ≤ CH / (1 + t) := div_le_div_of_nonneg_right (by linarith) h1t.le
    have h6 : 0 ≤ cH⁻¹ / (1 + t) := by positivity
    linarith [h.1]
  · have h4 : (1 + t) / (cH + t) ≤ 1 + 1 / (cH * (1 + t)) := by
      rw [div_le_iff₀ (by positivity), add_mul, one_mul, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hc.le ht]
    have h6 : 0 ≤ CH / (1 + t) := by positivity
    rw [h3]
    linarith [h.2]

theorem ext_sq (W : Finset L) (x : W → ℝ) : ∑ u ∈ W, PRF1P.ext W x u ^ 2 = x ⬝ᵥ x := by
  rw [← Finset.sum_coe_sort W]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [PRF1P.ext, sq]

/-- the mass of a function with a small Gaussian growth. -/
theorem gMass_exp {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {c₁ c₂ K ν : ℝ} (hc : CovClass d cb C c₁ c₂ K ν) (h1 : 0 < c₁) (h2 : 0 < c₂) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : 4 * κ * c₂ ≤ 3 / 4) (W : Finset L) (f : (L → ℝ) → ℝ) (A : ℝ) (hA : 0 ≤ A) (hf0 : ∀ y, 0 ≤ f y)
    (hf : ∀ y, f y ≤ A * Real.exp (κ * ∑ u ∈ W, y u ^ 2)) : gMass C W (1 + 1) f ≤ A * 2 ^ W.card := by
  set S : Matrix W W ℝ := ((1 : ℝ) + 1) • C.submatrix (Subtype.val : W → L) (Subtype.val : W → L) with hS
  have hq : ∀ y : W → ℝ, y ⬝ᵥ (S *ᵥ y) = 2 * (y ⬝ᵥ (C.submatrix (Subtype.val : W → L) (Subtype.val : W → L) *ᵥ y)) := fun y => by
    rw [hS, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; norm_num
  have hSs : S.IsSymm := by
    rw [hS, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_submatrix, hc.symm.eq]
  have hfl : ∀ y : W → ℝ, 2 * c₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y) := fun y => by
    obtain ⟨y', e1, e2⟩ := TrP.quad_ext C (Subtype.val : W → L) Subtype.val_injective y
    rw [hq, ← e1, ← e2]; linarith [hc.floor y']
  have hcl : ∀ y : W → ℝ, y ⬝ᵥ (S *ᵥ y) ≤ 2 * c₂ * (y ⬝ᵥ y) := fun y => by
    obtain ⟨y', e1, e2⟩ := TrP.quad_ext C (Subtype.val : W → L) Subtype.val_injective y
    rw [hq, ← e1, ← e2]; linarith [hc.ceil y']
  have hP : S.PosDef := TrP.pd_of_floor hSs (by positivity) hfl
  obtain ⟨hi, hb⟩ := exp_moment hSs (by positivity) (by positivity) hfl hcl hκ (by linarith)
  have e : gMass C W (1 + 1) f = ∫ x : W → ℝ, @PRF1P.pdens W _ (fun a b => Classical.propDecidable (a = b)) S x * f (PRF1P.ext W x) := by
    unfold gMass
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact congrArg (· * f (PRF1P.ext W x)) (TrP.pdens_inst _ _ _ _)
  rw [e]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (pdens_nonneg' hP x) (hf0 _)) (hi.const_mul A)
    (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · have := hf (PRF1P.ext W x)
    rw [ext_sq] at this
    refine (mul_le_mul_of_nonneg_left this (pdens_nonneg' hP x)).trans (le_of_eq ?_)
    ring
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hb.trans (le_of_eq ?_)) hA
    rw [Fintype.card_coe]

/-- the mass of a product of pieces. -/
theorem mass_prod {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {c₁ c₂ K ν : ℝ} (hc : CovClass d cb C c₁ c₂ K ν) (h1 : 0 < c₁) (h2 : 0 < c₂) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : 4 * κ * c₂ ≤ 3 / 4) {n₀ : ℕ} (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {P : Type} [Fintype P] (sp : P → Finset Q)
    (g : P → (L → ℝ) → ℝ) (a' : P → ℝ) (θ : P → L → ℝ) (hg0 : ∀ p y, 0 ≤ g p y) (ha : ∀ p, 0 ≤ a' p) (hθ : ∀ p u, 0 ≤ θ p u)
    (hg : ∀ p y, g p y ≤ a' p * Real.exp (∑ u ∈ labs cb (sp p), θ p u * y u ^ 2)) (hθs : ∀ u, ∑ p, θ p u ≤ κ) (b : Finset P) :
    gMass C (labs cb (b.biUnion sp)) (1 + 1) (fun y => ∏ p ∈ b, g p y) ≤ ∏ p ∈ b, a' p * 2 ^ (n₀ * (sp p).card) := by
  have hA : 0 ≤ ∏ p ∈ b, a' p := Finset.prod_nonneg fun p _ => ha p
  refine (gMass_exp hc h1 h2 hκ hκ1 _ _ (∏ p ∈ b, a' p) hA (fun y => Finset.prod_nonneg fun p _ => hg0 p y) fun y => ?_).trans ?_
  · refine (Finset.prod_le_prod₀ (fun p _ => hg0 p y) fun p _ => hg p y).trans ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
    calc _ ≤ ∑ p ∈ b, ∑ u ∈ labs cb (b.biUnion sp), θ p u * y u ^ 2 := Finset.sum_le_sum fun p hp =>
          Finset.sum_le_sum_of_subset_of_nonneg (OnP.labs_mono cb (Finset.subset_biUnion_of_mem sp hp)) fun u _ _ => mul_nonneg (hθ p u) (sq_nonneg _)
      _ = ∑ u ∈ labs cb (b.biUnion sp), (∑ p ∈ b, θ p u) * y u ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
      _ ≤ ∑ u ∈ labs cb (b.biUnion sp), κ * y u ^ 2 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ b) fun p _ _ => hθ p u).trans (hθs u)) (sq_nonneg _)
      _ = _ := by rw [Finset.mul_sum]
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) hA
    refine (OnP.labs_card cb n₀ hn₀ _).trans ?_
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ Finset.card_biUnion_le

end

end StepP
end PaperLean

/-! Part G: single pieces, and the data of a family of pieces -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- one piece: like `PData`, with the size written as `a exp(∑ θ y²)`. -/
structure Pc1 (S : Sys Q) (L : Type) where
  sp : Finset Q
  len : ℕ
  f : Finset S.I → (L → ℝ) → S.Om → ℂ
  β : Finset S.I → ℝ
  g : (L → ℝ) → ℝ
  a : ℝ
  θ : L → ℝ

def Pc1.F {S : Sys Q} (p : Pc1 S L) (y : L → ℝ) (ω : S.Om) : ℂ := ∑ T, p.f T y ω

structure Pc1.OK {S : Sys Q} (p : Pc1 S L) (d : Q → Q → ℕ) (cb : L → Q) : Prop where
  ne : p.sp.Nonempty
  graph : ∃ G : Finset (Q × Q), (∀ q ∈ p.sp, ∀ q' ∈ p.sp, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q q') ∧
    ∑ e ∈ G, d e.1 e.2 ≤ p.len ∧ G.card ≤ p.sp.card
  β_nonneg : ∀ T, 0 ≤ p.β T
  a_nonneg : 0 ≤ p.a
  θ_nonneg : ∀ u, 0 ≤ p.θ u
  g_nonneg : ∀ y, 0 ≤ p.g y
  f_reads : ∀ T y, S.Reads T (p.f T y)
  f_local : ∀ T ω, ReadsL (labs cb p.sp) fun y => p.f T y ω
  f_meas : ∀ T ω, Measurable fun y => p.f T y ω
  f_le : ∀ T y ω, ‖p.f T y ω‖ ≤ p.β T * p.g y
  g_local : ReadsL (labs cb p.sp) p.g
  g_meas : Measurable p.g
  g_bdd : ∃ B : ℝ, ∀ y, p.g y ≤ B
  weight : ∃ q ∈ p.sp, ∑ T, S.wt q T * p.β T ≤ 1
  g_le : ∀ y, p.g y ≤ p.a * Real.exp (∑ u ∈ labs cb p.sp, p.θ u * y u ^ 2)

/-- the data of a family. -/
def toPD {S : Sys Q} {P : Type} (n₀ : ℕ) (p : P → Pc1 S L) : PData S L P where
  sp := fun i => (p i).sp
  len := fun i => (p i).len
  f := fun i => (p i).f
  β := fun i => (p i).β
  g := fun i => (p i).g
  a := fun i => (p i).a * 2 ^ (n₀ * (p i).sp.card)

theorem toPD_ok {S : Sys Q} {P : Type} [Fintype P] {n₀ : ℕ} {p : P → Pc1 S L} {d : Q → Q → ℕ} {cb : L → Q} (hp : ∀ i, (p i).OK d cb)
    {C : Matrix L L ℝ} {c₁ c₂ K ν : ℝ} (hc : CovClass d cb C c₁ c₂ K ν) (h1 : 0 < c₁) (h2 : 0 < c₂) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : 4 * κ * c₂ ≤ 3 / 4)
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) (hθ : ∀ u, ∑ i, (p i).θ u ≤ κ) (o : P) {κ₀ γ ε : ℝ}
    (hs : ∀ q, ∑ i ∈ univ.filter (fun i => i ≠ o ∧ q ∈ (p i).sp), (p i).a * 2 ^ (n₀ * (p i).sp.card) *
      Real.exp (κ₀ * ((p i).sp.card : ℝ) + 2 * γ * ((p i).len : ℝ)) ≤ ε) : (toPD n₀ p).OK d cb C o 1 κ₀ γ ε where
  ne := fun i => (hp i).ne
  graph := fun i => (hp i).graph
  β_nonneg := fun i => (hp i).β_nonneg
  a_nonneg := fun i => mul_nonneg (hp i).a_nonneg (by positivity)
  g_nonneg := fun i => (hp i).g_nonneg
  f_reads := fun i => (hp i).f_reads
  f_local := fun i => (hp i).f_local
  f_meas := fun i => (hp i).f_meas
  f_le := fun i => (hp i).f_le
  g_local := fun i => (hp i).g_local
  g_meas := fun i => (hp i).g_meas
  g_bdd := fun i => (hp i).g_bdd
  weight := fun i => (hp i).weight
  mass := fun b => mass_prod hc h1 h2 hκ hκ1 hn₀ (fun i => (p i).sp) (fun i => (p i).g) (fun i => (p i).a) (fun i => (p i).θ)
    (fun i => (hp i).g_nonneg) (fun i => (hp i).a_nonneg) (fun i => (hp i).θ_nonneg) (fun i => (hp i).g_le) hθ b
  sums := hs

/-! ### boxes -/

/-- the labels in `W` are at most `B` after scaling with `r`. -/
def bx (r : ℝ) (W : Finset L) (B : ℝ) (y : L → ℝ) : Prop := ∀ u ∈ W, |r * y u| ≤ B

theorem bx_meas (r : ℝ) (W : Finset L) (B : ℝ) : MeasurableSet {y : L → ℝ | bx r W B y} := by
  have e : {y : L → ℝ | bx r W B y} = ⋂ u ∈ W, {y : L → ℝ | |r * y u| ≤ B} := by ext y; simp [bx]
  rw [e]
  refine (isClosed_biInter fun u _ => ?_).measurableSet
  exact isClosed_le (by fun_prop) continuous_const

theorem bx_congr {r : ℝ} {W : Finset L} {B : ℝ} {y y' : L → ℝ} (h : ∀ u ∈ W, y u = y' u) : bx r W B y ↔ bx r W B y' := by
  unfold bx
  constructor
  · intro h1 u hu; rw [← h u hu]; exact h1 u hu
  · intro h1 u hu; rw [h u hu]; exact h1 u hu

theorem mem_labs1 {cb : L → Q} {u : L} {q : Q} : u ∈ labs cb {q} ↔ cb u = q := by simp [labs]

/-- outside of the box the Gaussian growth compensates a large factor. -/
theorem out_box {r B κ : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hκ : 0 ≤ κ) {W : Finset L} {y : L → ℝ} (h : ¬ bx r W B y) :
    1 ≤ Real.exp (-(κ * (B / r) ^ 2)) * Real.exp (κ * ∑ u ∈ W, y u ^ 2) := by
  unfold bx at h
  push Not at h
  obtain ⟨u, hu, h1⟩ := h
  rw [← Real.exp_add]
  apply Real.one_le_exp
  have h2 : (B / r) ^ 2 ≤ y u ^ 2 := by
    rw [abs_mul, abs_of_pos hr] at h1
    have h3 : B / r ≤ |y u| := by rw [div_le_iff₀ hr]; linarith
    rw [← sq_abs (y u)]
    exact pow_le_pow_left₀ (by positivity) h3 2
  have h3 : y u ^ 2 ≤ ∑ u ∈ W, y u ^ 2 := Finset.single_le_sum (f := fun u => y u ^ 2) (fun _ _ => sq_nonneg _) hu
  have := mul_le_mul_of_nonneg_left (h2.trans h3) hκ
  linarith

theorem single_graph (d : Q → Q → ℕ) (q : Q) : ∃ G : Finset (Q × Q), (∀ q₁ ∈ ({q} : Finset Q), ∀ q' ∈ ({q} : Finset Q),
    Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q₁ q') ∧ ∑ e ∈ G, d e.1 e.2 ≤ 0 ∧ G.card ≤ ({q} : Finset Q).card :=
  ⟨∅, fun q₁ h1 q' h2 => by rw [Finset.mem_singleton.1 h1, Finset.mem_singleton.1 h2], by simp, by simp⟩

/-! ### the observable -/

theorem pc_obs (S : Sys Q) (d : Q → Q → ℕ) (cb : L → Q) (q₀ : Q) {κ r B : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    ∃ p : Pc1 S L, p.OK d cb ∧ p.sp = {q₀} ∧ p.len = 0 ∧
      (∀ y ω, p.F y ω = if bx r (labs cb {q₀}) B y then ((∑ u ∈ labs cb {q₀}, y u ^ 2 : ℝ) : ℂ) else 0) ∧ p.a = κ⁻¹ ∧
      p.θ = fun u => if cb u = q₀ then κ else 0 := by
  set N : (L → ℝ) → ℝ := fun y => if bx r (labs cb {q₀}) B y then ∑ u ∈ labs cb {q₀}, y u ^ 2 else 0 with hN
  have hN0 : ∀ y, 0 ≤ N y := fun y => by
    simp only [hN]; split_ifs
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  have hNl : ReadsL (labs cb {q₀}) N := fun y y' h => by
    simp only [hN]
    by_cases hb : bx r (labs cb {q₀}) B y
    · rw [ite_eq_left hb, ite_eq_left ((bx_congr h).1 hb)]; exact Finset.sum_congr rfl fun u hu => by rw [h u hu]
    · rw [ite_eq_right hb, ite_eq_right (fun h' => hb ((bx_congr h).2 h'))]
  have hNm : Measurable N := Measurable.ite (bx_meas r _ B) (by fun_prop) measurable_const
  refine ⟨⟨{q₀}, 0, fun T y _ => if T = ∅ then (N y : ℂ) else 0, fun T => if T = ∅ then 1 else 0, N, κ⁻¹, fun u => if cb u = q₀ then κ else 0⟩, ?_, rfl, rfl,
    fun y ω => ?_, rfl, rfl⟩
  · refine ⟨Finset.singleton_nonempty _, single_graph d q₀, fun T => ?_, by positivity, fun u => ?_, hN0, fun T y ω ω' _ => rfl, fun T ω y y' h => ?_,
      fun T ω => ?_, fun T y ω => ?_, hNl, hNm, ?_, ⟨q₀, Finset.mem_singleton_self _, ?_⟩, fun y => ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · dsimp only; split_ifs
      · exact hκ.le
      · exact le_rfl
    · dsimp only; rw [hNl y y' h]
    · dsimp only; split_ifs
      · exact Complex.measurable_ofReal.comp hNm
      · exact measurable_const
    · dsimp only; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hN0 y), one_mul]
      · simp
    · refine ⟨∑ u ∈ labs cb {q₀}, (B / r) ^ 2, fun y => ?_⟩
      show N y ≤ _
      simp only [hN]; split_ifs with hb
      · refine Finset.sum_le_sum fun u hu => ?_
        have h1 := hb u hu
        rw [abs_mul, abs_of_pos hr] at h1
        rw [← sq_abs (y u)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [le_div_iff₀ hr]; linarith) 2
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · simp [S.wt_empty]
    · show N y ≤ κ⁻¹ * Real.exp (∑ u ∈ labs cb {q₀}, (if cb u = q₀ then κ else 0) * y u ^ 2)
      have e : ∑ u ∈ labs cb {q₀}, (if cb u = q₀ then κ else 0) * y u ^ 2 = κ * ∑ u ∈ labs cb {q₀}, y u ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (mem_labs1.1 hu)]
      rw [e]
      have h1 : N y ≤ ∑ u ∈ labs cb {q₀}, y u ^ 2 := by
        simp only [hN]; split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine h1.trans ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hκ]
      linarith [Real.add_one_le_exp (κ * ∑ u ∈ labs cb {q₀}, y u ^ 2)]
  · unfold Pc1.F
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hN]
    split_ifs <;> simp

/-! ### small fields -/

theorem pc_small (S : Sys Q) (d : Q → Q → ℕ) (cb : L → Q) (q : Q) {κ r B : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ p : Pc1 S L, p.OK d cb ∧ p.sp = {q} ∧ p.len = 0 ∧ (∀ y ω, p.F y ω = if bx r (labs cb {q}) B y then 0 else -1) ∧
      p.a = Real.exp (-(κ * (B / r) ^ 2)) ∧ p.θ = fun u => if cb u = q then κ else 0 := by
  set N : (L → ℝ) → ℝ := fun y => if bx r (labs cb {q}) B y then 0 else 1 with hN
  have hN0 : ∀ y, 0 ≤ N y := fun y => by simp only [hN]; split_ifs <;> norm_num
  have hNl : ReadsL (labs cb {q}) N := fun y y' h => by simp only [hN, bx_congr h]
  have hNm : Measurable N := Measurable.ite (bx_meas r _ B) measurable_const measurable_const
  refine ⟨⟨{q}, 0, fun T y _ => if T = ∅ then ((-N y : ℝ) : ℂ) else 0, fun T => if T = ∅ then 1 else 0, N, Real.exp (-(κ * (B / r) ^ 2)),
    fun u => if cb u = q then κ else 0⟩, ?_, rfl, rfl, fun y ω => ?_, rfl, rfl⟩
  · refine ⟨Finset.singleton_nonempty _, single_graph d q, fun T => ?_, (Real.exp_pos _).le, fun u => ?_, hN0, fun T y ω ω' _ => rfl, fun T ω y y' h => ?_,
      fun T ω => ?_, fun T y ω => ?_, hNl, hNm, ⟨1, fun y => ?_⟩, ⟨q, Finset.mem_singleton_self _, ?_⟩, fun y => ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · dsimp only; split_ifs
      · exact hκ
      · exact le_rfl
    · dsimp only; rw [hNl y y' h]
    · dsimp only; split_ifs
      · exact Complex.measurable_ofReal.comp hNm.neg
      · exact measurable_const
    · dsimp only; split_ifs
      · rw [Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_nonneg (hN0 y), one_mul]
      · simp
    · show N y ≤ 1; simp only [hN]; split_ifs <;> norm_num
    · simp [S.wt_empty]
    · show N y ≤ Real.exp (-(κ * (B / r) ^ 2)) * Real.exp (∑ u ∈ labs cb {q}, (if cb u = q then κ else 0) * y u ^ 2)
      have e : ∑ u ∈ labs cb {q}, (if cb u = q then κ else 0) * y u ^ 2 = κ * ∑ u ∈ labs cb {q}, y u ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (mem_labs1.1 hu)]
      rw [e]
      simp only [hN]; split_ifs with hb
      · positivity
      · exact out_box hr hB hκ hb
  · unfold Pc1.F
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hN]
    split_ifs <;> simp

end

end StepP
end PaperLean

/-! Part H: the pieces of the windows, of the pairs and of the vertices, with the switch -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

theorem ite_reads {s : Sys Q} (c : Prop) {f g : Finset s.I → s.Om → ℂ} (hf : ∀ T, s.Reads T (f T)) (hg : ∀ T, s.Reads T (g T)) (T : Finset s.I) :
    s.Reads T (if c then f T else g T) := by
  split_ifs
  · exact hf T
  · exact hg T

/-- the window of one cube, restricted to the large fields -/
theorem pc_win (s : Sys Q) (W : ℝ) (hW : 1 ≤ W) (d : Q → Q → ℕ) (cb : L → Q) (q : Q) {κ r B : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hB : 0 ≤ B)
    (X : Finset s.I → (L → ℝ) → s.Om → ℂ) (xb : Finset s.I → ℝ) {E : ℝ} (hE : 0 < E) (hXr : ∀ T y, s.Reads T (X T y))
    (hXl : ∀ T ω, ReadsL (labs cb {q}) fun y => X T y ω) (hXm : ∀ T ω, Measurable fun y => X T y ω) (hx0 : ∀ T, 0 ≤ xb T)
    (hXx : ∀ T y ω, ‖X T y ω‖ ≤ xb T) (hw : ∑ T, s.wt q T * xb T ≤ E) :
    ∃ p : Pc1 (xs s W hW) L, p.OK d cb ∧ p.sp = {q} ∧ p.len = 0 ∧
      (∀ y ω', p.F y ω' = if bx r (labs cb {q}) B y then 0 else (if sgx s W hW ω' then ∑ T, X T (fun u => r * y u) (prx s W hW ω') else 0) - 1) ∧
      p.a = (1 + W * E) * Real.exp (-(κ * (B / r) ^ 2)) ∧ p.θ = fun u => if cb u = q then κ else 0 := by
  have hW0 : 0 < W := by linarith
  set K : ℝ := 1 + W * E with hK
  have hK0 : 0 < K := by positivity
  set N : (L → ℝ) → ℝ := fun y => if bx r (labs cb {q}) B y then 0 else K with hN
  have hN0 : ∀ y, 0 ≤ N y := fun y => by simp only [hN]; split_ifs <;> [exact le_rfl; exact hK0.le]
  have hNl : ReadsL (labs cb {q}) N := fun y y' h => by simp only [hN, bx_congr h]
  have hNm : Measurable N := Measurable.ite (bx_meas r _ B) measurable_const measurable_const
  set fu : (L → ℝ) → Finset s.I → s.Om → ℂ := fun y T _ => if T = ∅ then (if bx r (labs cb {q}) B y then 0 else -1) else 0 with hfu
  set fb : (L → ℝ) → Finset s.I → s.Om → ℂ := fun y T ω => if bx r (labs cb {q}) B y then 0 else X T (fun u => r * y u) ω with hfb
  set bu : Finset s.I → ℝ := fun T => if T = ∅ then K⁻¹ else 0 with hbu
  set bb : Finset s.I → ℝ := fun T => K⁻¹ * xb T with hbb
  have hsc : ∀ {y y' : L → ℝ}, (∀ u ∈ labs cb {q}, y u = y' u) → ∀ u ∈ labs cb {q}, r * y u = r * y' u := fun h u hu => by rw [h u hu]
  have hub : ∀ y T ω, ‖fu y T ω‖ ≤ bu T * N y := fun y T ω => by
    simp only [hfu, hbu, hN]
    split_ifs <;> simp [hK0.ne']
  have hbb' : ∀ y T ω, ‖fb y T ω‖ ≤ bb T * N y := fun y T ω => by
    simp only [hfb, hbb, hN]
    split_ifs
    · simp
    · rw [mul_right_comm, inv_mul_cancel₀ hK0.ne', one_mul]; exact hXx T _ ω
  refine ⟨⟨{q}, 0, fun T y => lf s W hW (fu y) (fb y) T, lb s W hW bu bb, N, K * Real.exp (-(κ * (B / r) ^ 2)),
    fun u => if cb u = q then κ else 0⟩, ?_, rfl, rfl, fun y ω' => ?_, rfl, rfl⟩
  · refine ⟨Finset.singleton_nonempty _, single_graph d q, fun T => ?_, by positivity, fun u => ?_, hN0, fun T y => ?_, fun T ω' y y' h => ?_,
      fun T ω' => ?_, fun T y ω' => lf_le s W hW (hub y) (hbb' y) T ω', hNl, hNm, ⟨K, fun y => ?_⟩, ⟨q, Finset.mem_singleton_self _, ?_⟩, fun y => ?_⟩
    · show 0 ≤ lb s W hW bu bb T
      unfold lb; simp only [hbu, hbb]; split_ifs
      · exact mul_nonneg (by positivity) (hx0 _)
      · positivity
      · exact le_rfl
    · dsimp only; split_ifs
      · exact hκ
      · exact le_rfl
    · refine lf_reads s W hW (fun T ω ω' _ => rfl) (fun T ω ω' hω => ?_) T
      simp only [hfb]
      split_ifs
      · rfl
      · exact hXr T _ ω ω' hω
    · have e1 : fu y = fu y' := by funext T ω; simp only [hfu, bx_congr h]
      have e2 : fb y = fb y' := by
        funext T ω; simp only [hfb, bx_congr h]
        rw [show X T (fun u => r * y u) ω = X T (fun u => r * y' u) ω from hXl T ω _ _ (hsc h)]
      show lf s W hW (fu y) (fb y) T ω' = lf s W hW (fu y') (fb y') T ω'
      rw [e1, e2]
    · show Measurable fun y => lf s W hW (fu y) (fb y) T ω'
      unfold lf
      split_ifs
      · exact Measurable.ite (bx_meas r _ B) measurable_const ((hXm _ _).comp (by fun_prop))
      · exact measurable_const
      · simp only [hfu]
        split_ifs
        · exact Measurable.ite (bx_meas r _ B) measurable_const measurable_const
        · exact measurable_const
    · show N y ≤ K; simp only [hN]; split_ifs <;> [exact hK0.le; exact le_rfl]
    · show ∑ T, (xs s W hW).wt q T * lb s W hW bu bb T ≤ 1
      rw [lb_wt]
      have e1 : ∑ T, s.wt q T * bu T = K⁻¹ := by simp [hbu, s.wt_empty]
      have e2 : ∑ T, s.wt q T * bb T = K⁻¹ * ∑ T, s.wt q T * xb T := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by simp only [hbb]; ring
      rw [e1, e2]
      have h3 := mul_le_mul_of_nonneg_left hw hW0.le
      have h4 : K⁻¹ + W * (K⁻¹ * ∑ T, s.wt q T * xb T) = K⁻¹ * (1 + W * ∑ T, s.wt q T * xb T) := by ring
      rw [h4, inv_mul_le_iff₀ hK0, mul_one, hK]
      linarith
    · show N y ≤ K * Real.exp (-(κ * (B / r) ^ 2)) * Real.exp (∑ u ∈ labs cb {q}, (if cb u = q then κ else 0) * y u ^ 2)
      have e : ∑ u ∈ labs cb {q}, (if cb u = q then κ else 0) * y u ^ 2 = κ * ∑ u ∈ labs cb {q}, y u ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (mem_labs1.1 hu)]
      rw [e, mul_assoc]
      simp only [hN]; split_ifs with hb
      · positivity
      · exact le_mul_of_one_le_right hK0.le (out_box hr hB hκ hb)
  · show ∑ T, lf s W hW (fu y) (fb y) T ω' = _
    rw [lf_sum]
    simp only [hfu, hfb, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs with h1 h2 <;> simp [add_comm, sub_eq_add_neg]

/-- one pair of labels -/
theorem pc_pair (s : Sys Q) (W : ℝ) (hW : 1 ≤ W) {d : Q → Q → ℕ} (hd : Cubes Q d) (cb : L → Q) (u u' : L) {r B σ : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hWr : W * r ^ 2 ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (H1 : Finset s.I → s.Om → ℂ) (h1 : Finset s.I → ℝ) (hr1 : ∀ T, s.Reads T (H1 T)) (h10 : ∀ T, 0 ≤ h1 T)
    (h1l : ∀ T ω, ‖H1 T ω‖ ≤ h1 T) (hw : ∑ T, s.wt (cb u) T * h1 T ≤ σ ^ 2) :
    ∃ p : Pc1 (xs s W hW) L, p.OK d cb ∧ p.sp = {cb u, cb u'} ∧ p.len = d (cb u) (cb u') ∧
      (∀ y ω', p.F y ω' = if sgx s W hW ω' ∧ bx r (labs cb {cb u, cb u'}) B y then
        Complex.exp (-(1 / 2 * (∑ T, H1 T (prx s W hW ω')) * ((r * y u * (r * y u') : ℝ) : ℂ))) - 1 else 0) ∧
      p.a = σ ∧ p.θ = fun v => σ * ((if v = u then 1 else 0) + if v = u' then 1 else 0) := by
  have hW0 : 0 < W := by linarith
  set D : Finset L := labs cb {cb u, cb u'} with hD
  have hu : u ∈ D := by simp [hD, labs]
  have hu' : u' ∈ D := by simp [hD, labs]
  set φ : (L → ℝ) → ℝ := fun y => if bx r D B y then |r * y u * (r * y u')| else 0 with hφ
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => by simp only [hφ]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have hφm : Measurable φ := Measurable.ite (bx_meas r _ B) (by fun_prop) measurable_const
  have hφl : ReadsL D φ := fun y y' h => by simp only [hφ, bx_congr h, h u hu, h u' hu']
  obtain ⟨e, β, hβ0, hβ1, her, hem, hel, hes, hec⟩ := exp_parts s (cb u) (Y := L → ℝ)
    (fun T y ω => if bx r D B y then -(1 / 2 * H1 T ω * ((r * y u * (r * y u') : ℝ) : ℂ)) else 0) (fun T => h1 T / 2) φ (σ ^ 2 / 2)
    (fun T => by linarith [h10 T]) hφ0 (fun T y ω => by
      simp only [hφ]; split_ifs
      · rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
        rw [this]; linarith [h1l T ω]
      · simp)
    (by
      have : ∑ T, s.wt (cb u) T * (h1 T / 2) = (∑ T, s.wt (cb u) T * h1 T) / 2 := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]; linarith)
    (fun T y ω ω' hω => by dsimp only; rw [hr1 T ω ω' hω])
    (fun T ω => Measurable.ite (bx_meas r _ B) (by fun_prop) measurable_const)
  have e2 : ∀ y, 2 * (σ ^ 2 / 2) * φ y = σ ^ 2 * φ y := fun y => by ring
  simp only [e2] at hel
  set N : (L → ℝ) → ℝ := fun y => W * (Real.exp (σ ^ 2 * φ y) - 1) with hN
  have hx0 : ∀ y, 0 ≤ σ ^ 2 * φ y := fun y => mul_nonneg (sq_nonneg _) (hφ0 y)
  have hN0 : ∀ y, 0 ≤ N y := fun y => mul_nonneg hW0.le (by linarith [Real.one_le_exp (hx0 y)])
  have hNl : ReadsL D N := fun y y' h => by simp only [hN, hφl y y' h]
  have hNm : Measurable N := by simp only [hN]; fun_prop
  have hG : ∀ y ω, ∑ T, e T y ω = if bx r D B y then Complex.exp (-(1 / 2 * (∑ T, H1 T ω) * ((r * y u * (r * y u') : ℝ) : ℂ))) - 1 else 0 := fun y ω => by
    rw [hes]
    split_ifs with hb
    · rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    · simp
  have hle : ∀ y T ω', ‖lf s W hW (fun _ _ => 0) (fun T ω => e T y ω) T ω'‖ ≤ lb s W hW (fun _ => 0) (fun T => W⁻¹ * β T) T * N y := fun y T ω' => by
    refine lf_le s W hW (fun T ω => by rw [norm_zero, zero_mul]) (fun T ω => ?_) T ω'
    refine (hel T y ω).trans (le_of_eq ?_)
    simp only [hN]; field_simp
  refine ⟨⟨{cb u, cb u'}, d (cb u) (cb u'), fun T y => lf s W hW (fun _ _ => 0) (fun T ω => e T y ω) T, lb s W hW (fun _ => 0) (fun T => W⁻¹ * β T), N, σ,
    fun v => σ * ((if v = u then 1 else 0) + if v = u' then 1 else 0)⟩, ?_, rfl, rfl, fun y ω' => ?_, rfl, rfl⟩
  · refine ⟨⟨cb u, by simp⟩, ⟨{(cb u, cb u')}, ?_, by simp, ?_⟩, fun T => ?_, hσ, fun v => ?_, hN0, fun T y => ?_, fun T ω' y y' h => ?_,
      fun T ω' => ?_, fun T y ω' => hle y T ω', hNl, hNm, ?_, ⟨cb u, by simp, ?_⟩, fun y => ?_⟩
    · intro q hq q' hq'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
      have h12 : Relation.ReflTransGen (fun a b => (a, b) ∈ ({(cb u, cb u')} : Finset (Q × Q)) ∨ (b, a) ∈ ({(cb u, cb u')} : Finset (Q × Q))) (cb u) (cb u') :=
        Relation.ReflTransGen.single (Or.inl (by simp))
      have h21 : Relation.ReflTransGen (fun a b => (a, b) ∈ ({(cb u, cb u')} : Finset (Q × Q)) ∨ (b, a) ∈ ({(cb u, cb u')} : Finset (Q × Q))) (cb u') (cb u) :=
        Relation.ReflTransGen.single (Or.inr (by simp))
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact h12
      · exact h21
      · exact Relation.ReflTransGen.refl
    · rw [Finset.card_singleton]; exact Finset.card_pos.2 ⟨cb u, by simp⟩
    · show 0 ≤ lb s W hW (fun _ => 0) (fun T => W⁻¹ * β T) T
      unfold lb; split_ifs
      · exact mul_nonneg (by positivity) (hβ0 _)
      · exact le_rfl
    · dsimp only; split_ifs <;> simp [hσ]
    · exact lf_reads s W hW (fu := fun _ _ => 0) (fb := fun T ω => e T y ω) (fun T ω ω' _ => rfl) (fun T => her T y) T
    · have h' : ∀ v ∈ D, y v = y' v := h
      have e2 : (fun (T : Finset s.I) (ω : s.Om) => e T y ω) = fun T ω => e T y' ω := by
        funext T ω
        refine hec ω y y' (fun T => ?_) T
        simp only [bx_congr h', h' u hu, h' u' hu']
      show lf s W hW (fun _ _ => 0) (fun T ω => e T y ω) T ω' = lf s W hW (fun _ _ => 0) (fun T ω => e T y' ω) T ω'
      rw [e2]
    · show Measurable fun y => lf s W hW (fun _ _ => 0) (fun T ω => e T y ω) T ω'
      unfold lf
      split_ifs
      · exact hem _ _
      · exact measurable_const
      · exact measurable_const
    · refine ⟨W * (Real.exp (σ ^ 2 * (B * B)) - 1), fun y => ?_⟩
      show N y ≤ _
      simp only [hN]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) _) hW0.le
      simp only [hφ]; split_ifs with hb
      · rw [abs_mul]; exact mul_le_mul (hb u hu) (hb u' hu') (abs_nonneg _) hB
      · exact mul_nonneg hB hB
    · show ∑ T, (xs s W hW).wt (cb u) T * lb s W hW (fun _ => 0) (fun T => W⁻¹ * β T) T ≤ 1
      rw [lb_wt]
      have e2 : ∑ T, s.wt (cb u) T * (W⁻¹ * β T) = W⁻¹ * ∑ T, s.wt (cb u) T * β T := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
      rw [e2]
      simp only [mul_zero, Finset.sum_const_zero, zero_add]
      rw [mul_inv_cancel_left₀ hW0.ne']
      exact hβ1
    · show N y ≤ σ * Real.exp (∑ v ∈ D, (σ * ((if v = u then 1 else 0) + if v = u' then 1 else 0)) * y v ^ 2)
      have e3 : ∑ v ∈ D, (σ * ((if v = u then 1 else 0) + if v = u' then 1 else 0)) * y v ^ 2 = σ * (y u ^ 2 + y u' ^ 2) := by
        have : ∀ v, (σ * ((if v = u then (1 : ℝ) else 0) + if v = u' then 1 else 0)) * y v ^ 2 =
            (if v = u then σ * y v ^ 2 else 0) + if v = u' then σ * y v ^ 2 else 0 := fun v => by split_ifs <;> ring
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', hu, hu', ite_true]; ring
      rw [e3]
      set z : ℝ := σ * (y u ^ 2 + y u' ^ 2) / 2 with hz
      have hz0 : 0 ≤ z := by positivity
      have hab : |y u * y u'| ≤ (y u ^ 2 + y u' ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y u - y u'), sq_nonneg (y u + y u')]
      have h5 : φ y ≤ r ^ 2 * |y u * y u'| := by
        simp only [hφ]; split_ifs
        · refine le_of_eq ?_
          rw [show r * y u * (r * y u') = r ^ 2 * (y u * y u') by ring, abs_mul, abs_of_nonneg (sq_nonneg r)]
        · positivity
      have h6 : σ ^ 2 * |y u * y u'| ≤ σ * z := by
        rw [hz, sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hab hσ) hσ
      have h7 : W * (σ ^ 2 * φ y) ≤ σ * z := by
        have : W * (σ ^ 2 * φ y) ≤ (W * r ^ 2) * (σ ^ 2 * |y u * y u'|) := by
          have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ W * σ ^ 2 by positivity)
          linarith
        refine this.trans ((mul_le_of_le_one_left (by positivity) hWr).trans h6)
      have h8 : σ ^ 2 * φ y ≤ z := by
        have : σ ^ 2 * φ y ≤ W * (σ ^ 2 * φ y) := le_mul_of_one_le_left (hx0 y) hW
        exact this.trans (h7.trans (mul_le_of_le_one_left hz0 hσ1))
      calc N y ≤ W * (σ ^ 2 * φ y * Real.exp (σ ^ 2 * φ y)) := mul_le_mul_of_nonneg_left (exp_sub_one_le_mul _) hW0.le
        _ = W * (σ ^ 2 * φ y) * Real.exp (σ ^ 2 * φ y) := by ring
        _ ≤ σ * z * Real.exp z := mul_le_mul h7 (Real.exp_le_exp.2 h8) (Real.exp_pos _).le (by positivity)
        _ ≤ σ * Real.exp z * Real.exp z := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hσ) (Real.exp_pos _).le
            linarith [Real.add_one_le_exp z]
        _ = _ := by rw [mul_assoc, ← Real.exp_add, hz]; congr 2; ring
  · show ∑ T, lf s W hW (fun _ _ => 0) (fun T ω => e T y ω) T ω' = _
    rw [lf_sum, Finset.sum_const_zero, zero_add]
    by_cases h1 : sgx s W hW ω' = true
    · simp only [h1, ite_true, true_and]; exact hG y _
    · simp only [h1, false_and]; rfl

end

end StepP
end PaperLean

/-! Part I: the pieces of the vertices -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- one set of cubes; the switch acts on the small fields only -/
theorem pc_set (s : Sys Q) (W : ℝ) (hW : 1 ≤ W) (d : Q → Q → ℕ) (cb : L → Q) (A : Finset Q) (hA : A.Nonempty) (len : ℕ) {r B m vb N : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hm : 0 ≤ m) (hWm : W * m ≤ B)
    (V : Finset s.I → (L → ℝ) → s.Om → ℂ) (v : Finset s.I → ℝ) (hVr : ∀ T y, s.Reads T (V T y))
    (hVl : ∀ T ω, ReadsL (labs cb A) fun y => V T y ω) (hVm : ∀ T ω, Measurable fun y => V T y ω) (hv0 : ∀ T, 0 ≤ v T)
    (hVv : ∀ T y ω, (∀ u ∈ labs cb A, |y u| ≤ B) → ‖V T y ω‖ ≤ v T * ∑ u ∈ labs cb A, |y u|) (hw : ∃ q ∈ A, ∑ T, s.wt q T * v T ≤ vb)
    (hN : ((labs cb A).card : ℝ) ≤ N) (hx1 : 2 * vb * (N * B) ≤ 1)
    (hG : ∃ G : Finset (Q × Q), (∀ q ∈ A, ∀ q' ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q q') ∧
      ∑ e ∈ G, d e.1 e.2 ≤ len ∧ G.card ≤ A.card) :
    ∃ p : Pc1 (xs s W hW) L, p.OK d cb ∧ p.sp = A ∧ p.len = len ∧
      (∀ y ω', p.F y ω' = if bx r (labs cb A) B y ∧ (bx r (labs cb A) m y → sgx s W hW ω' = true) then
        Complex.exp (-∑ T, V T (fun u => r * y u) (prx s W hW ω')) - 1 else 0) ∧
      p.a = 12 * (vb * (N * B)) ∧ p.θ = fun _ => 0 := by
  have hW0 : 0 < W := by linarith
  obtain ⟨q, hqA, hw⟩ := hw
  have hvb : 0 ≤ vb := (Finset.sum_nonneg fun T _ => mul_nonneg (zero_le_one.trans (s.one_le q T)) (hv0 T)).trans hw
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  set D : Finset L := labs cb A with hD
  set φ : (L → ℝ) → ℝ := fun y => if bx r D B y then ∑ u ∈ D, |r * y u| else 0 with hφ
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => by
    simp only [hφ]; split_ifs <;> [exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl]
  have hφm : Measurable φ := Measurable.ite (bx_meas r _ B) (by fun_prop) measurable_const
  have hφl : ReadsL D φ := fun y y' h => by
    simp only [hφ, bx_congr h]
    split_ifs
    · exact Finset.sum_congr rfl fun u hu => by rw [h u hu]
    · rfl
  have hsc : ∀ {y y' : L → ℝ}, (∀ u ∈ D, y u = y' u) → ∀ u ∈ D, r * y u = r * y' u := fun h u hu => by rw [h u hu]
  have hφB : ∀ y, φ y ≤ N * B := fun y => by
    simp only [hφ]; split_ifs with hb
    · refine (Finset.sum_le_card_nsmul _ _ B hb).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hN hB
    · positivity
  have hφs : ∀ y, bx r D m y → φ y ≤ N * m := fun y hs => by
    simp only [hφ]; split_ifs with hb
    · refine (Finset.sum_le_card_nsmul _ _ m hs).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hN hm
    · positivity
  obtain ⟨e, β, hβ0, hβ1, her, hem, hel, hes, hec⟩ := exp_parts s q (Y := L → ℝ)
    (fun T y ω => if bx r D B y then -V T (fun u => r * y u) ω else 0) v φ vb hv0 hφ0 (fun T y ω => by
      simp only [hφ]; split_ifs with hb
      · rw [norm_neg]; exact hVv T _ ω hb
      · simp) hw
    (fun T y ω ω' hω => by dsimp only; rw [hVr T _ ω ω' hω])
    (fun T ω => Measurable.ite (bx_meas r _ B) ((hVm T ω).comp (by fun_prop)).neg measurable_const)
  set G : (L → ℝ) → ℝ := fun y => Real.exp (2 * vb * φ y) - 1 with hGd
  have hx0 : ∀ y, 0 ≤ 2 * vb * φ y := fun y => mul_nonneg (by positivity) (hφ0 y)
  have hG0 : ∀ y, 0 ≤ G y := fun y => by simp only [hGd]; linarith [Real.one_le_exp (hx0 y)]
  have hG3 : ∀ y, G y ≤ 3 * (2 * vb * φ y) := fun y => by
    have h1 : 2 * vb * φ y ≤ 1 := (mul_le_mul_of_nonneg_left (hφB y) (by positivity)).trans hx1
    have h2 : Real.exp (2 * vb * φ y) ≤ 3 := (Real.exp_le_exp.2 h1).trans (by linarith [Real.exp_one_lt_d9])
    refine (exp_sub_one_le_mul _).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (hx0 y)
  set K : (L → ℝ) → ℝ := fun y => 2 * if bx r D m y then W * G y else G y with hK
  have hK0 : ∀ y, 0 ≤ K y := fun y => by
    simp only [hK]; split_ifs
    · exact mul_nonneg (by norm_num) (mul_nonneg hW0.le (hG0 y))
    · exact mul_nonneg (by norm_num) (hG0 y)
  have hGl : ReadsL D G := fun y y' h => by simp only [hGd, hφl y y' h]
  have hKl : ReadsL D K := fun y y' h => by simp only [hK, bx_congr h, hGl y y' h]
  have hGm : Measurable G := by simp only [hGd]; fun_prop
  have hKm : Measurable K := (Measurable.ite (bx_meas r _ m) (hGm.const_mul W) hGm).const_mul 2
  have hKB : ∀ y, K y ≤ 12 * (vb * (N * B)) := fun y => by
    simp only [hK]; split_ifs with hs
    · have h1 := (hG3 y).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφs y hs) (show 0 ≤ 2 * vb by positivity)) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_left h1 hW0.le
      have h3 : W * (3 * (2 * vb * (N * m))) = 6 * vb * N * (W * m) := by ring
      have h4 : 6 * vb * N * (W * m) ≤ 6 * vb * N * B := mul_le_mul_of_nonneg_left hWm (by positivity)
      linarith
    · have h1 := (hG3 y).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφB y) (show 0 ≤ 2 * vb by positivity)) (by norm_num))
      linarith
  have hGs : ∀ y ω, ∑ T, e T y ω = if bx r D B y then Complex.exp (-∑ T, V T (fun u => r * y u) ω) - 1 else 0 := fun y ω => by
    rw [hes]
    split_ifs with hb
    · rw [Finset.sum_neg_distrib]
    · simp
  set fu : (L → ℝ) → Finset s.I → s.Om → ℂ := fun y T ω => if bx r D m y then 0 else e T y ω with hfu
  set fb : (L → ℝ) → Finset s.I → s.Om → ℂ := fun y T ω => if bx r D m y then e T y ω else 0 with hfb
  set bu : Finset s.I → ℝ := fun T => β T / 2 with hbu
  set bb : Finset s.I → ℝ := fun T => W⁻¹ * (β T / 2) with hbb
  have hle : ∀ y T ω', ‖lf s W hW (fu y) (fb y) T ω'‖ ≤ lb s W hW bu bb T * K y := fun y T ω' => by
    refine lf_le s W hW (fun T ω => ?_) (fun T ω => ?_) T ω'
    · simp only [hfu, hbu, hK]; split_ifs
      · rw [norm_zero]; exact mul_nonneg (by linarith [hβ0 T]) (mul_nonneg (by norm_num) (mul_nonneg hW0.le (hG0 y)))
      · refine (hel T y ω).trans (le_of_eq ?_); simp only [hGd]; ring
    · simp only [hfb, hbb, hK]; split_ifs
      · refine (hel T y ω).trans (le_of_eq ?_); simp only [hGd]; field_simp
      · rw [norm_zero]; exact mul_nonneg (mul_nonneg (by positivity) (by linarith [hβ0 T])) (mul_nonneg (by norm_num) (hG0 y))
  refine ⟨⟨A, len, fun T y => lf s W hW (fu y) (fb y) T, lb s W hW bu bb, K, 12 * (vb * (N * B)), fun _ => 0⟩, ?_, rfl, rfl, fun y ω' => ?_, rfl, rfl⟩
  · refine ⟨hA, hG, fun T => ?_, by positivity, fun _ => le_rfl, hK0, fun T y => ?_, fun T ω' y y' h => ?_, fun T ω' => ?_, fun T y ω' => hle y T ω', hKl, hKm,
      ⟨_, hKB⟩, ⟨q, hqA, ?_⟩, fun y => ?_⟩
    · show 0 ≤ lb s W hW bu bb T
      unfold lb; simp only [hbu, hbb]; split_ifs
      · exact mul_nonneg (by positivity) (by linarith [hβ0 (Finset.eraseNone (show Finset (Option s.I) from T))])
      · linarith [hβ0 (Finset.eraseNone (show Finset (Option s.I) from T))]
    · refine lf_reads s W hW (fun T ω ω' hω => ?_) (fun T ω ω' hω => ?_) T
      · simp only [hfu]; rw [her T y ω ω' hω]
      · simp only [hfb]; rw [her T y ω ω' hω]
    · have h' : ∀ v ∈ D, y v = y' v := h
      have e2 : ∀ T ω, e T y ω = e T y' ω := fun T ω => by
        refine hec ω y y' (fun T => ?_) T
        simp only [bx_congr h']
        rw [show V T (fun u => r * y u) ω = V T (fun u => r * y' u) ω from hVl T ω _ _ (hsc h')]
      have e3 : fu y = fu y' := by funext T ω; simp only [hfu, bx_congr h', e2]
      have e4 : fb y = fb y' := by funext T ω; simp only [hfb, bx_congr h', e2]
      show lf s W hW (fu y) (fb y) T ω' = lf s W hW (fu y') (fb y') T ω'
      rw [e3, e4]
    · show Measurable fun y => lf s W hW (fu y) (fb y) T ω'
      unfold lf
      split_ifs
      · exact Measurable.ite (bx_meas r _ m) (hem _ _) measurable_const
      · exact measurable_const
      · exact Measurable.ite (bx_meas r _ m) measurable_const (hem _ _)
    · show ∑ T, (xs s W hW).wt q T * lb s W hW bu bb T ≤ 1
      rw [lb_wt]
      have e2 : ∑ T, s.wt q T * bu T = (∑ T, s.wt q T * β T) / 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun T _ => by simp only [hbu]; ring
      have e3 : ∑ T, s.wt q T * bb T = W⁻¹ * ((∑ T, s.wt q T * β T) / 2) := by
        rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by simp only [hbb]; ring
      rw [e2, e3, mul_inv_cancel_left₀ hW0.ne']
      linarith
    · show K y ≤ 12 * (vb * (N * B)) * Real.exp (∑ v ∈ D, 0 * y v ^ 2)
      simp only [zero_mul, Finset.sum_const_zero, Real.exp_zero, mul_one]
      exact hKB y
  · show ∑ T, lf s W hW (fu y) (fb y) T ω' = _
    rw [lf_sum]
    simp only [hfu, hfb]
    have hz : ∑ T : Finset s.I, (0 : ℂ) = 0 := Finset.sum_const_zero
    by_cases hb : bx r D B y <;> by_cases hs : bx r D m y <;> by_cases h1 : sgx s W hW ω' = true <;> simp [hb, hs, h1, hGs]

end

end StepP
end PaperLean

/-! Part J: the family of pieces of one step at a fixed mass -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the pieces: the observable, the pairs of labels, the sets of cubes, the windows. -/
abbrev Pcs (Q L : Type) : Type := Option ((L × L) ⊕ ({A : Finset Q // A.Nonempty} ⊕ Q))

/-- the integrand without the Gaussian, in the scaled variable. -/
def SI {s : Sys Q} (x : SDat s L) (r : ℝ) (y : L → ℝ) (ω : s.Om) : ℂ :=
  (∏ q, ∑ T, x.X q T (fun u => r * y u) ω) * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (∑ T, x.H1 T u u' ω) * ((r * y u * (r * y u') : ℝ) : ℂ) +
    ∑ A, ∑ T, x.V A T (fun u => r * y u) ω))

/-- the restriction to small fields. -/
def sm (cb : L → Q) (r m : ℝ) (y : L → ℝ) : ℂ := ∏ q, if bx r (labs cb {q}) m y then 1 else 0

def Sq (cb : L → Q) (q : Q) (y : L → ℝ) : ℂ := ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ)

/-- the observable. -/
def Fo (cb : L → Q) (r P : ℝ) (q : Q) (y : L → ℝ) : ℂ := if bx r (labs cb {q}) P y then Sq cb q y else 0

theorem prod_none {R : Type} [CommMonoid R] {α : Type} [Fintype α] [DecidableEq (Option α)] (f : Option α → R) : ∏ i ∈ univ.erase (none : Option α), f i = ∏ a, f (some a) := by
  have h : univ.erase (none : Option α) = univ.map Function.Embedding.some := by
    ext i; cases i <;> simp
  rw [h, Finset.prod_map]; rfl

/-- **the family of pieces.** -/
theorem family {s : Sys Q} [hne : Nonempty s.Om] (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hd : Cubes Q d) {n₀ : ℕ}
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (hγ : 0 < γ) (hκ₁ : 1 ≤ κ₁) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε2 : 2 * n₀ * ε ≤ 1) (hP0 : 0 < P₀) (hPP : P₀ ≤ P) {κ' : ℝ} (hκ' : 0 < κ') {w : ℝ} (hw : 1 ≤ w) (q₀ : Q) :
    ∃ p : Pcs Q L → Pc1 (xs s w hw) L, (∀ i, (p i).OK d cb) ∧
      ((p none).sp = {q₀} ∧ (p none).len = 0 ∧ (p none).a = κ'⁻¹ ∧ (p none).θ = fun u => if cb u = q₀ then κ' else 0) ∧
      (∀ e : L × L, (p (some (.inl e))).sp = {cb e.1, cb e.2} ∧ (p (some (.inl e))).len = d (cb e.1) (cb e.2) ∧
        (p (some (.inl e))).a = Real.sqrt ε * Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)) ∧
        (p (some (.inl e))).θ = fun v => Real.sqrt ε * Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)) * ((if v = e.1 then 1 else 0) + if v = e.2 then 1 else 0)) ∧
      (∀ A : {A : Finset Q // A.Nonempty}, (p (some (.inr (.inl A)))).sp = A.1 ∧ (p (some (.inr (.inl A)))).len = x.len A.1 ∧
        (p (some (.inr (.inl A)))).a = 12 * (x.vb A.1 * (n₀ * (A.1.card : ℝ) * P)) ∧ (p (some (.inr (.inl A)))).θ = fun _ => 0) ∧
      (∀ q : Q, (p (some (.inr (.inr q)))).sp = {q} ∧ (p (some (.inr (.inr q)))).len = 0 ∧
        (p (some (.inr (.inr q)))).a = (1 + w * Real.exp P₀) * Real.exp (-(κ' * (P₀ * w) ^ 2)) ∧
        (p (some (.inr (.inr q)))).θ = fun u => if cb u = q then κ' else 0) ∧
      (∀ y ω', (p none).F y ω' = Fo cb (w ^ 2)⁻¹ P q₀ y) ∧
      (∀ y ω, ∏ i, (1 + (p (some i)).F y (mkx s w hw ω true)) = SI x (w ^ 2)⁻¹ y ω) ∧
      ∀ y ω, ∏ i, (1 + (p (some i)).F y (mkx s w hw ω false)) = sm cb (w ^ 2)⁻¹ (P₀ / w) y := by
  obtain ⟨ω₀⟩ := hne
  have hw0 : 0 < w := by linarith
  have hP : 0 < P := lt_of_lt_of_le hP0 hPP
  set r : ℝ := (w ^ 2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set m : ℝ := P₀ / w with hm
  have hm0 : 0 ≤ m := by positivity
  have hmP0 : m ≤ P₀ := div_le_self hP0.le hw
  have hmr : m / r = P₀ * w := by rw [hm, hr]; field_simp
  have hwr : w * r ^ 2 ≤ 1 := by
    have : w * r ^ 2 = (w ^ 3)⁻¹ := by rw [hr]; field_simp
    rw [this]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hw)
  have hwm : w * m ≤ P := by
    have : w * m = P₀ := by rw [hm]; field_simp
    rw [this]; exact hPP
  have h10 : ∀ T u u', 0 ≤ x.h1 T u u' := fun T u u' => (norm_nonneg _).trans (hx.H1_le T u u' ω₀)
  -- the observable
  obtain ⟨po, ho1, ho2, ho3, ho4, ho5, ho6⟩ := pc_obs (xs s w hw) d cb q₀ (κ := κ') (r := r) (B := P) hκ' hr0
  -- the pairs
  have hpair := fun e : L × L => pc_pair s w hw hd cb e.1 e.2 (r := r) (B := P) (σ := Real.sqrt ε * Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)))
    hr0 hP.le hwr (by positivity) (by
      have h1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
      have h2 : Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ 3 * γ * (d (cb e.1) (cb e.2) : ℝ) := by positivity
        linarith)
      exact mul_le_one₀ h1 (Real.exp_pos _).le h2)
    (fun T => x.H1 T e.1 e.2) (fun T => x.h1 T e.1 e.2) (fun T => hx.H1_reads T e.1 e.2) (fun T => h10 T _ _) (fun T ω => hx.H1_le T _ _ ω) (by
      refine (hx.h1_sum e.1 e.2).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hε0, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)
  choose pp hp1 hp2 hp3 hp4 hp5 hp6 using hpair
  -- the vertices
  have hvb : ∀ A : Finset Q, A.Nonempty → 0 ≤ x.vb A := fun A hA => by
    obtain ⟨q, -, h⟩ := hx.V_weight A hA
    exact (Finset.sum_nonneg fun T _ => mul_nonneg (zero_le_one.trans (s.one_le q T)) (hx.v_nonneg A T)).trans h
  have hvb2 : ∀ A : Finset Q, A.Nonempty → P * x.vb A * (A.card : ℝ) ≤ ε := fun A hA => by
    obtain ⟨q, hq⟩ := id hA
    have h1 := Finset.single_le_sum (f := fun A : Finset Q => P * x.vb A * Real.exp (κ₁ * (A.card : ℝ) + 2 * γ * (x.len A : ℝ)))
      (s := univ.filter fun A : Finset Q => q ∈ A) (fun B hB => mul_nonneg (mul_nonneg hP.le (hvb B ⟨q, (Finset.mem_filter.1 hB).2⟩)) (Real.exp_pos _).le)
      (Finset.mem_filter.2 ⟨Finset.mem_univ A, hq⟩)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP.le (hvb A hA))) (h1.trans (hx.V_sum q))
    have h2 := Real.add_one_le_exp (κ₁ * (A.card : ℝ) + 2 * γ * (x.len A : ℝ))
    have h3 : 0 ≤ 2 * γ * (x.len A : ℝ) := by positivity
    have h4 : (A.card : ℝ) ≤ κ₁ * A.card := le_mul_of_one_le_left (Nat.cast_nonneg _) hκ₁
    linarith
  have hset := fun A : {A : Finset Q // A.Nonempty} => pc_set s w hw d cb A.1 A.2 (x.len A.1) (r := r) (B := P) (m := m) (vb := x.vb A.1) (N := n₀ * (A.1.card : ℝ))
    hr0 hP.le hm0 hwm (x.V A.1) (x.v A.1) (hx.V_reads A.1) (hx.V_local A.1) (hx.V_meas A.1) (hx.v_nonneg A.1) (hx.V_le A.1) (hx.V_weight A.1 A.2)
    (by exact_mod_cast OnP.labs_card cb n₀ hn₀ A.1) (by
      have h1 := hvb2 A.1 A.2
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * n₀ by positivity)
      linarith) (hx.graph A.1 A.2)
  choose pv hv1 hv2 hv3 hv4 hv5 hv6 using hset
  -- the windows
  have hwin := fun q : Q => pc_win s w hw d cb q (κ := κ') (r := r) (B := m) hκ'.le hr0 hm0 (x.X q) (x.xb q) (E := Real.exp P₀) (Real.exp_pos _)
    (hx.X_reads q) (hx.X_local q) (hx.X_meas q) (hx.xb_nonneg q) (hx.X_le q) (hx.X_weight q)
  choose pw hw1 hw2 hw3 hw4 hw5 hw6 using hwin
  have hV0 : ∀ T y ω, x.V ∅ T y ω = 0 := fun T y ω => by
    have := hx.V_le ∅ T y ω (fun u hu => by simp [labs] at hu)
    have e : labs cb (∅ : Finset Q) = ∅ := by simp [labs]
    rw [e, Finset.sum_empty, mul_zero] at this
    exact norm_le_zero_iff.1 this
  refine ⟨fun i => match i with
    | none => po
    | some (.inl e) => pp e
    | some (.inr (.inl A)) => pv A
    | some (.inr (.inr q)) => pw q, ?_, ⟨ho2, ho3, ho5, ho6⟩, fun e => ⟨hp2 e, hp3 e, hp5 e, hp6 e⟩, fun A => ⟨hv2 A, hv3 A, hv5 A, hv6 A⟩,
    fun q => ⟨hw2 q, hw3 q, by rw [← hmr]; exact hw5 q, hw6 q⟩, ho4, fun y ω => ?_, fun y ω => ?_⟩
  · rintro (_ | e | A | q)
    · exact ho1
    · exact hp1 e
    · exact hv1 A
    · exact hw1 q
  · rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [hp4, hv4, hw4, sgx_mkx, prx_mkx, true_and, imp_true_iff, and_true, ite_true]
    by_cases hall : ∀ u, |r * y u| ≤ P
    · have hb : ∀ W : Finset L, bx r W P y := fun W u _ => hall u
      simp only [hb, ite_true, add_sub_cancel]
      unfold SI
      have e1 : ∏ q, (1 + if bx r (labs cb {q}) m y then 0 else ∑ T, x.X q T (fun u => r * y u) ω - 1) = ∏ q, ∑ T, x.X q T (fun u => r * y u) ω := by
        refine Finset.prod_congr rfl fun q _ => ?_
        split_ifs with hs
        · have : ∀ T, x.X q T (fun u => r * y u) ω = if T = ∅ then 1 else 0 := fun T => hx.X_one q T _ ω fun u hu => (hs u hu).trans hmP0
          simp [this]
        · ring
      have e2 : ∏ A : {A : Finset Q // A.Nonempty}, Complex.exp (-∑ T, x.V A.1 T (fun u => r * y u) ω) = Complex.exp (-∑ A, ∑ T, x.V A T (fun u => r * y u) ω) := by
        rw [← Complex.exp_sum]
        congr 1
        rw [Finset.sum_neg_distrib, neg_inj, ← Finset.sum_subtype (univ.filter fun A : Finset Q => A.Nonempty) (by simp)
          (fun A => ∑ T, x.V A T (fun u => r * y u) ω), Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs with hA
        · rfl
        · rw [Finset.not_nonempty_iff_eq_empty.1 hA]; simp [hV0]
      have e3 : ∏ e : L × L, Complex.exp (-(1 / 2 * (∑ T, x.H1 T e.1 e.2 ω) * ((r * y e.1 * (r * y e.2) : ℝ) : ℂ))) =
          Complex.exp (-(1 / 2 * ∑ u, ∑ u', (∑ T, x.H1 T u u' ω) * ((r * y u * (r * y u') : ℝ) : ℂ))) := by
        rw [← Complex.exp_sum, Finset.sum_neg_distrib]
        congr 2
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u' _ => by ring
      rw [e1, e2, e3, neg_add, Complex.exp_add]; ring
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      have hz : ∀ T, x.X (cb u) T (fun u => r * y u) ω = 0 := fun T => hx.X_zero (cb u) T _ ω ⟨u, mem_labs1.2 rfl, hu⟩
      have hnb : ¬ bx r (labs cb {cb u}) m y := fun h => by linarith [h u (mem_labs1.2 rfl), hmP0.trans hPP]
      have e1 : ∏ q, (1 + if bx r (labs cb {q}) m y then 0 else ∑ T, x.X q T (fun u => r * y u) ω - 1) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (cb u)) ?_
        rw [ite_eq_right hnb]; simp [hz]
      have e2 : ∏ q, ∑ T, x.X q T (fun u => r * y u) ω = 0 := Finset.prod_eq_zero (Finset.mem_univ (cb u)) (by simp [hz])
      unfold SI
      rw [e1, e2]; ring
  · rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [hp4, hv4, hw4, sgx_mkx, prx_mkx, false_and, Bool.false_eq_true, ite_false, add_zero, Finset.prod_const_one, one_mul, zero_sub]
    unfold sm
    have e1 : ∏ q, (1 + if bx r (labs cb {q}) m y then 0 else (-1 : ℂ)) = ∏ q, if bx r (labs cb {q}) m y then 1 else 0 := by
      refine Finset.prod_congr rfl fun q _ => ?_
      split_ifs <;> ring
    rw [e1]
    by_cases hall : ∀ u, |r * y u| ≤ m
    · have hb : ∀ W : Finset L, bx r W m y := fun W u _ => hall u
      simp [hb]
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      have hnb : ¬ bx r (labs cb {cb u}) m y := fun h => by linarith [h u (mem_labs1.2 rfl)]
      have : ∏ q, (if bx r (labs cb {q}) m y then (1 : ℂ) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ (cb u)) (by rw [ite_eq_right hnb])
      rw [this, mul_zero]

end

end StepP
end PaperLean

/-! Part K: the sums over the pieces -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the weight of a pair. -/
def sgm (d : Q → Q → ℕ) (cb : L → Q) (γ ε : ℝ) (e : L × L) : ℝ := Real.sqrt ε * Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ))

theorem th_pair {d : Q → Q → ℕ} (hd : Cubes Q d) {cb : L → Q} {n₀ : ℕ} (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {γ ε : ℝ} (hγ : 0 < γ) (u : L) :
    ∑ e : L × L, sgm d cb γ ε e * ((if u = e.1 then 1 else 0) + if u = e.2 then 1 else 0) ≤ Real.sqrt ε * (2 * (n₀ * TrP.Ssh (3 * γ))) := by
  have h1 := TrP.labels hd hn₀ (t := 3 * γ) (by positivity) (cb u)
  have e : ∑ e : L × L, sgm d cb γ ε e * ((if u = e.1 then 1 else 0) + if u = e.2 then 1 else 0) = ∑ b, sgm d cb γ ε (u, b) + ∑ a, sgm d cb γ ε (a, u) := by
    simp only [mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
    congr 1
    · rw [Finset.sum_comm]; simp
    · simp
  have e2 : ∀ a, sgm d cb γ ε (a, u) = sgm d cb γ ε (u, a) := fun a => by simp only [sgm]; rw [hd.symm]
  rw [e]
  simp only [e2]
  have e3 : ∑ b, sgm d cb γ ε (u, b) = Real.sqrt ε * ∑ b, Real.exp (-(3 * γ) * (d (cb u) (cb b) : ℝ)) := by rw [Finset.mul_sum]; rfl
  rw [e3]
  have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ε)
  linarith

theorem s_pair {d : Q → Q → ℕ} (hd : Cubes Q d) {cb : L → Q} {n₀ : ℕ} (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {γ ε κ₀ : ℝ} (hγ : 0 < γ)
    (hκ₀ : 0 ≤ κ₀) (q : Q) :
    ∑ e : L × L, (if q ∈ ({cb e.1, cb e.2} : Finset Q) then sgm d cb γ ε e * 2 ^ (n₀ * ({cb e.1, cb e.2} : Finset Q).card) *
      Real.exp (κ₀ * ((({cb e.1, cb e.2} : Finset Q).card : ℕ) : ℝ) + 2 * γ * (d (cb e.1) (cb e.2) : ℝ)) else 0) ≤
      Real.sqrt ε * (2 * (n₀ * (2 ^ (n₀ * 2) * Real.exp (κ₀ * 2) * (n₀ * TrP.Ssh γ)))) := by
  set K : ℝ := Real.sqrt ε * (2 ^ (n₀ * 2) * Real.exp (κ₀ * 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  set G : L × L → ℝ := fun e => K * Real.exp (-γ * (d (cb e.1) (cb e.2) : ℝ)) with hG
  have hG0 : ∀ e, 0 ≤ G e := fun e => mul_nonneg hK0 (Real.exp_pos _).le
  have h1 : ∀ e : L × L, sgm d cb γ ε e * 2 ^ (n₀ * ({cb e.1, cb e.2} : Finset Q).card) *
      Real.exp (κ₀ * ((({cb e.1, cb e.2} : Finset Q).card : ℕ) : ℝ) + 2 * γ * (d (cb e.1) (cb e.2) : ℝ)) ≤ G e := fun e => by
    have hc : ({cb e.1, cb e.2} : Finset Q).card ≤ 2 := Finset.card_le_two
    have hc' : ((({cb e.1, cb e.2} : Finset Q).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hc
    have h2 : (2 : ℝ) ^ (n₀ * ({cb e.1, cb e.2} : Finset Q).card) ≤ 2 ^ (n₀ * 2) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hc)
    have h3 : Real.exp (κ₀ * ((({cb e.1, cb e.2} : Finset Q).card : ℕ) : ℝ) + 2 * γ * (d (cb e.1) (cb e.2) : ℝ)) ≤
        Real.exp (κ₀ * 2) * Real.exp (2 * γ * (d (cb e.1) (cb e.2) : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left hc' hκ₀) le_rfl)
    have hs0 : 0 ≤ sgm d cb γ ε e := by unfold sgm; positivity
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 hs0) h3 (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
    have e2 : Real.exp (-γ * (d (cb e.1) (cb e.2) : ℝ)) = Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)) * Real.exp (2 * γ * (d (cb e.1) (cb e.2) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hG, hK, sgm]; rw [e2]; ring
  have h2 : ∀ e : L × L, (if q ∈ ({cb e.1, cb e.2} : Finset Q) then sgm d cb γ ε e * 2 ^ (n₀ * ({cb e.1, cb e.2} : Finset Q).card) *
      Real.exp (κ₀ * ((({cb e.1, cb e.2} : Finset Q).card : ℕ) : ℝ) + 2 * γ * (d (cb e.1) (cb e.2) : ℝ)) else 0) ≤
      (if cb e.1 = q then G e else 0) + if cb e.2 = q then G e else 0 := fun e => by
    by_cases ha : cb e.1 = q
    · rw [ite_eq_left (by simp [ha]), ite_eq_left ha]
      refine (h1 e).trans (le_add_of_nonneg_right ?_)
      split_ifs <;> [exact hG0 e; exact le_rfl]
    · by_cases hb : cb e.2 = q
      · rw [ite_eq_left (by simp [hb]), ite_eq_right ha, ite_eq_left hb, zero_add]; exact h1 e
      · rw [ite_eq_right (by simp [Ne.symm ha, Ne.symm hb]), ite_eq_right ha, ite_eq_right hb, add_zero]
  refine (Finset.sum_le_sum fun e _ => h2 e).trans ?_
  have hS := TrP.labels hd hn₀ hγ q
  have hSn : 0 ≤ (n₀ : ℝ) * TrP.Ssh γ := mul_nonneg (Nat.cast_nonneg _) (TrP.Ssh_nonneg _)
  have h3 : ∑ e : L × L, (if cb e.1 = q then G e else 0) ≤ n₀ * (K * (n₀ * TrP.Ssh γ)) := by
    rw [Fintype.sum_prod_type]
    calc _ = ∑ a ∈ univ.filter (fun a => cb a = q), ∑ b, K * Real.exp (-γ * (d q (cb b) : ℝ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with ha
          · exact Finset.sum_congr rfl fun b _ => by simp only [hG, ha]
          · exact Finset.sum_const_zero
      _ ≤ ∑ a ∈ univ.filter (fun a => cb a = q), K * (n₀ * TrP.Ssh γ) := Finset.sum_le_sum fun a _ => by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hS hK0
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn₀ q) (mul_nonneg hK0 hSn)
  have h4 : ∑ e : L × L, (if cb e.2 = q then G e else 0) = ∑ e : L × L, (if cb e.1 = q then G e else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm L L) _ _ fun e => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, hG]
    rw [hd.symm]; rfl
  rw [Finset.sum_add_distrib, h4]
  refine (add_le_add h3 h3).trans (le_of_eq ?_)
  rw [hK]; ring

theorem sum_ne (g : Finset Q → ℝ) : ∑ A : {A : Finset Q // A.Nonempty}, g A.1 = ∑ A ∈ univ.filter (fun A : Finset Q => A.Nonempty), g A := by
  rw [← Finset.sum_subtype (univ.filter fun A : Finset Q => A.Nonempty) (by simp) g]

theorem s_set {d : Q → Q → ℕ} {cb : L → Q} {s : Sys Q} {x : SDat s L} {cH CH ν₀ γ κ₀ P₀ P ε : ℝ} (n₀ : ℕ) (hκ₀ : 0 ≤ κ₀) (hP : 0 ≤ P)
    (hx : x.OK d cb cH CH ν₀ γ (κ₀ + n₀ + 1) P₀ P ε) (q : Q) :
    ∑ A : {A : Finset Q // A.Nonempty}, (if q ∈ A.1 then 12 * (x.vb A.1 * (n₀ * (A.1.card : ℝ) * P)) * 2 ^ (n₀ * A.1.card) *
      Real.exp (κ₀ * (A.1.card : ℝ) + 2 * γ * (x.len A.1 : ℝ)) else 0) ≤ 12 * n₀ * ε := by
  have hvb : ∀ A : Finset Q, A.Nonempty → 0 ≤ x.vb A := fun A hA => by
    obtain ⟨q, -, h⟩ := hx.V_weight A hA
    exact (Finset.sum_nonneg fun T _ => mul_nonneg (zero_le_one.trans (s.one_le q T)) (hx.v_nonneg A T)).trans h
  have h1 : ∀ A : {A : Finset Q // A.Nonempty}, (if q ∈ A.1 then 12 * (x.vb A.1 * (n₀ * (A.1.card : ℝ) * P)) * 2 ^ (n₀ * A.1.card) *
      Real.exp (κ₀ * (A.1.card : ℝ) + 2 * γ * (x.len A.1 : ℝ)) else 0) ≤
      (if q ∈ A.1 then 12 * n₀ * (P * x.vb A.1 * Real.exp ((κ₀ + n₀ + 1) * (A.1.card : ℝ) + 2 * γ * (x.len A.1 : ℝ))) else 0) := fun A => by
    split_ifs
    · set k : ℝ := (A.1.card : ℝ) with hk
      have hk0 : 0 ≤ k := Nat.cast_nonneg _
      have h2 : k ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
      have h3 : (2 : ℝ) ^ (n₀ * A.1.card) ≤ Real.exp (n₀ * k) := by
        rw [show (n₀ : ℝ) * k = ((n₀ * A.1.card : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      have e1 : Real.exp ((κ₀ + n₀ + 1) * k + 2 * γ * (x.len A.1 : ℝ)) = Real.exp k * Real.exp (n₀ * k) * Real.exp (κ₀ * k + 2 * γ * (x.len A.1 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [e1]
      have h4 : k * 2 ^ (n₀ * A.1.card) ≤ Real.exp k * Real.exp (n₀ * k) := mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le
      have h5 : 0 ≤ 12 * n₀ * (P * x.vb A.1) * Real.exp (κ₀ * k + 2 * γ * (x.len A.1 : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hP (hvb A.1 A.2))) (Real.exp_pos _).le
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      linarith
    · exact le_rfl
  refine (Finset.sum_le_sum fun A _ => h1 A).trans ?_
  rw [sum_ne fun A => if q ∈ A then 12 * n₀ * (P * x.vb A * Real.exp ((κ₀ + n₀ + 1) * (A.card : ℝ) + 2 * γ * (x.len A : ℝ))) else 0]
  have h2 : ∑ A ∈ univ.filter (fun A : Finset Q => A.Nonempty), (if q ∈ A then 12 * n₀ * (P * x.vb A * Real.exp ((κ₀ + n₀ + 1) * (A.card : ℝ) + 2 * γ * (x.len A : ℝ))) else 0) =
      12 * n₀ * ∑ A ∈ univ.filter (fun A : Finset Q => q ∈ A), P * x.vb A * Real.exp ((κ₀ + n₀ + 1) * (A.card : ℝ) + 2 * γ * (x.len A : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hq : q ∈ A
    · rw [ite_eq_left ⟨q, hq⟩]
    · simp only [hq, ite_false]; split_ifs <;> rfl
  rw [h2]
  exact mul_le_mul_of_nonneg_left (hx.V_sum q) (by positivity)

/-- the size of the windows. -/
theorem s_win {κ' P₀ w : ℝ} (hκ' : 0 < κ') (hP1 : 1 ≤ P₀) (hP2 : 2 / κ' ≤ P₀) (hw : 1 ≤ w) :
    (1 + w * Real.exp P₀) * Real.exp (-(κ' * (P₀ * w) ^ 2)) ≤ 4 / (κ' * P₀) := by
  have hP0 : 0 < P₀ := by linarith
  have hw0 : 0 < w := by linarith
  have h1 : 1 ≤ w * Real.exp P₀ := by nlinarith [Real.one_le_exp hP0.le]
  have h2 : P₀ ≤ κ' * (P₀ * w) ^ 2 / 2 := by
    rw [div_le_iff₀ hκ'] at hP2
    have h3 : 1 ≤ w ^ 2 := one_le_pow₀ hw
    have h4 : 2 * P₀ ≤ P₀ * κ' * P₀ := mul_le_mul_of_nonneg_right hP2 hP0.le
    have h5 : P₀ * κ' * P₀ ≤ P₀ * κ' * P₀ * w ^ 2 := le_mul_of_one_le_right (by positivity) h3
    have e : κ' * (P₀ * w) ^ 2 = P₀ * κ' * P₀ * w ^ 2 := by ring
    rw [e]; linarith
  set z : ℝ := κ' * (P₀ * w) ^ 2 / 2 with hz
  have hz0 : 0 < z := by positivity
  have h3 : Real.exp (-(κ' * (P₀ * w) ^ 2)) = Real.exp (-z) * Real.exp (-z) := by rw [← Real.exp_add]; congr 1; rw [hz]; ring
  have h4 : Real.exp P₀ * Real.exp (-z) ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
  have h5 : Real.exp (-z) ≤ 1 / z := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hz0 (by linarith [Real.add_one_le_exp z])
  calc _ ≤ (2 * w * Real.exp P₀) * Real.exp (-(κ' * (P₀ * w) ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 2 * w * ((Real.exp P₀ * Real.exp (-z)) * Real.exp (-z)) := by rw [h3]; ring
    _ ≤ 2 * w * (1 * (1 / z)) := mul_le_mul_of_nonneg_left (mul_le_mul h4 h5 (Real.exp_pos _).le zero_le_one) (by positivity)
    _ = 4 / (κ' * (P₀ * P₀ * w)) := by rw [hz]; field_simp; ring
    _ ≤ _ := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left ?_ hκ'.le)
        have : 1 ≤ P₀ * w := by nlinarith
        nlinarith

end

end StepP
end PaperLean

/-! Part L: the Gaussian expectation of the observable -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

theorem obs_gauss_aux {W : Type} [Fintype W] {S : Matrix W W ℝ} (hSs : S.IsSymm) {c₁ c₂ : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂)
    (hfl : ∀ y : W → ℝ, c₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y)) (hcl : ∀ y : W → ℝ, y ⬝ᵥ (S *ᵥ y) ≤ c₂ * (y ⬝ᵥ y)) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : 4 * κ * c₂ ≤ 3 / 4) {n₀ : ℕ} (hWn : Fintype.card W ≤ n₀) {r P δ : ℝ} (hr : 0 < r) (hP : 0 ≤ P) (hδ0 : 0 ≤ δ) (hδ : ∀ u, |S u u - 1| ≤ δ)
    (g : (W → ℝ) → ℝ) (hg : g = fun x => if ∀ u : W, |r * x u| ≤ P then ∑ u, x u ^ 2 else 0) (hgm : Measurable g) :
    |(∫ x : W → ℝ, PRF1P.pdens S x * g x) - (Fintype.card W : ℝ)| ≤ κ⁻¹ * 2 ^ n₀ * Real.exp (-(κ * (P / r) ^ 2)) + n₀ * δ := by
  have hP' : S.PosDef := TrP.pd_of_floor hSs h1 hfl
  obtain ⟨hi, hb⟩ := exp_moment (κ := 2 * κ) hSs h1 h2 hfl hcl (by positivity) (by linarith)
  have hsm := fun u => second_moment hSs h1 h2 hfl hcl u u
  have hi2 : Integrable fun x : W → ℝ => PRF1P.pdens S x * ∑ u, x u ^ 2 := by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun u _ => by simpa only [sq] using (hsm u).1
  have e3 : ∫ x : W → ℝ, PRF1P.pdens S x * ∑ u, x u ^ 2 = ∑ u : W, S u u := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun u _ => by simpa only [sq] using (hsm u).1]
    exact Finset.sum_congr rfl fun u _ => by simpa only [sq] using (hsm u).2
  have hdif : ∀ x : W → ℝ, |PRF1P.pdens S x * g x - PRF1P.pdens S x * ∑ u, x u ^ 2| ≤
      κ⁻¹ * Real.exp (-(κ * (P / r) ^ 2)) * (PRF1P.pdens S x * Real.exp (2 * κ * (x ⬝ᵥ x))) := fun x => by
    have hp0 := pdens_nonneg' hP' x
    have hq : ∑ u, x u ^ 2 = x ⬝ᵥ x := Finset.sum_congr rfl fun u _ => by rw [sq]
    simp only [hg]; split_ifs with hbx
    · rw [sub_self, abs_zero]; positivity
    · rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hp0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)), hq]
      have h3 : 1 ≤ Real.exp (-(κ * (P / r) ^ 2)) * Real.exp (κ * (x ⬝ᵥ x)) := by
        push Not at hbx
        obtain ⟨u, hu⟩ := hbx
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have h4 : (P / r) ^ 2 ≤ x u ^ 2 := by
          rw [abs_mul, abs_of_pos hr] at hu
          have h3 : P / r ≤ |x u| := by rw [div_le_iff₀ hr]; linarith
          rw [← sq_abs (x u)]
          exact pow_le_pow_left₀ (by positivity) h3 2
        have h5 : x u ^ 2 ≤ x ⬝ᵥ x := by rw [← hq]; exact Finset.single_le_sum (f := fun u => x u ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ u)
        have := mul_le_mul_of_nonneg_left (h4.trans h5) hκ.le
        linarith
      have h4 : x ⬝ᵥ x ≤ κ⁻¹ * Real.exp (κ * (x ⬝ᵥ x)) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hκ]; linarith [Real.add_one_le_exp (κ * (x ⬝ᵥ x))]
      have h5 : Real.exp (2 * κ * (x ⬝ᵥ x)) = Real.exp (κ * (x ⬝ᵥ x)) * Real.exp (κ * (x ⬝ᵥ x)) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ PRF1P.pdens S x * (κ⁻¹ * Real.exp (κ * (x ⬝ᵥ x)) * 1) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h4 hp0
        _ ≤ PRF1P.pdens S x * (κ⁻¹ * Real.exp (κ * (x ⬝ᵥ x)) * (Real.exp (-(κ * (P / r) ^ 2)) * Real.exp (κ * (x ⬝ᵥ x)))) := by gcongr
        _ = _ := by rw [h5]; ring
  have hig : Integrable fun x : W → ℝ => PRF1P.pdens S x * g x := by
    have h3 : Integrable fun x : W → ℝ => PRF1P.pdens S x * g x - PRF1P.pdens S x * ∑ u, x u ^ 2 :=
      (hi.const_mul (κ⁻¹ * Real.exp (-(κ * (P / r) ^ 2)))).mono' (((pdens_cont' S).measurable.mul hgm).sub ((pdens_cont' S).measurable.mul (by fun_prop))).aestronglyMeasurable
        (Filter.Eventually.of_forall hdif)
    exact (h3.add hi2).congr (Filter.Eventually.of_forall fun x => by simp)
  have h6 : |(∫ x : W → ℝ, PRF1P.pdens S x * g x) - ∑ u : W, S u u| ≤ κ⁻¹ * 2 ^ n₀ * Real.exp (-(κ * (P / r) ^ 2)) := by
    rw [← e3, ← integral_sub hig hi2]
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (hi.const_mul _) (Filter.Eventually.of_forall hdif)).trans ?_)
    rw [integral_const_mul]
    have h7 : (2 : ℝ) ^ Fintype.card W ≤ 2 ^ n₀ := pow_le_pow_right₀ (by norm_num) hWn
    refine (mul_le_mul_of_nonneg_left (hb.trans h7) (by positivity)).trans (le_of_eq (by ring))
  have h7 : |∑ u : W, S u u - (Fintype.card W : ℝ)| ≤ n₀ * δ := by
    have e4 : ∑ u : W, S u u - (Fintype.card W : ℝ) = ∑ u : W, (S u u - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ => hδ u).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hWn) hδ0
  calc _ = |((∫ x : W → ℝ, PRF1P.pdens S x * g x) - ∑ u : W, S u u) + (∑ u : W, S u u - (Fintype.card W : ℝ))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h6 h7)

theorem obs_gauss {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {c₁ c₂ K ν : ℝ} (hc : CovClass d cb C c₁ c₂ K ν) (h1 : 0 < c₁) (h2 : 0 < c₂) {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : 4 * κ * c₂ ≤ 3 / 4) {n₀ : ℕ} (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {r P δ : ℝ} (hr : 0 < r) (hP : 0 ≤ P) (q : Q)
    (hδ0 : 0 ≤ δ) (hδ : ∀ u, |C u u - 1| ≤ δ) :
    ‖gE C (Fo cb r P q) - ((labs cb {q}).card : ℂ)‖ ≤ κ⁻¹ * 2 ^ n₀ * Real.exp (-(κ * (P / r) ^ 2)) + n₀ * δ := by
  set W := labs cb ({q} : Finset Q) with hW
  have hWn : W.card ≤ n₀ := (OnP.labs_card cb n₀ hn₀ {q}).trans (by simp)
  have hCP : C.PosDef := OnP.pd_of_cov h1 hc
  set S : Matrix W W ℝ := C.submatrix (Subtype.val : W → L) (Subtype.val : W → L) with hS
  have hSs : S.IsSymm := by rw [hS, Matrix.IsSymm, Matrix.transpose_submatrix, hc.symm.eq]
  have hfl : ∀ y : W → ℝ, c₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y) := fun y => by
    obtain ⟨y', e1, e2⟩ := TrP.quad_ext C (Subtype.val : W → L) Subtype.val_injective y
    rw [← e1, ← e2]; exact hc.floor y'
  have hcl : ∀ y : W → ℝ, y ⬝ᵥ (S *ᵥ y) ≤ c₂ * (y ⬝ᵥ y) := fun y => by
    obtain ⟨y', e1, e2⟩ := TrP.quad_ext C (Subtype.val : W → L) Subtype.val_injective y
    rw [← e1, ← e2]; exact hc.ceil y'
  have hP' : S.PosDef := TrP.pd_of_floor hSs h1 hfl
  -- the function on the labels of the cube
  set g : (W → ℝ) → ℝ := fun x => if ∀ u : W, |r * x u| ≤ P then ∑ u, x u ^ 2 else 0 with hg
  have hset : MeasurableSet {x : W → ℝ | ∀ u : W, |r * x u| ≤ P} := by
    have e : {x : W → ℝ | ∀ u : W, |r * x u| ≤ P} = ⋂ u, {x : W → ℝ | |r * x u| ≤ P} := by ext x; simp
    rw [e]
    exact (isClosed_iInter fun u => isClosed_le (by fun_prop) continuous_const).measurableSet
  have hgm : Measurable g := Measurable.ite hset (by fun_prop) measurable_const
  have hgB : (fun x => (g x : ℂ)) ∈ TrP.BM W := by
    refine ⟨Complex.measurable_ofReal.comp hgm, ∑ _u : W, (P / r) ^ 2, fun x => ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp only [hg]; split_ifs with hb
    · rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun u _ => ?_
      have h3 := hb u
      rw [abs_mul, abs_of_pos hr] at h3
      rw [← sq_abs (x u)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rw [le_div_iff₀ hr]; linarith) 2
    · rw [abs_zero]; positivity
  have e1 : ∀ y : L → ℝ, Fo cb r P q y = ((g fun u : W => y u : ℝ) : ℂ) := fun y => by
    unfold Fo Sq
    have hb : bx r W P y ↔ ∀ u : W, |r * y u| ≤ P := by unfold bx; exact ⟨fun h u => h u u.2, fun h u hu => h ⟨u, hu⟩⟩
    simp only [hg, ← hW, hb]
    split_ifs
    · rw [← Finset.sum_coe_sort W]
    · simp
  have e2 : gE C (Fo cb r P q) = ((∫ x : W → ℝ, @PRF1P.pdens W _ (fun a b => Classical.propDecidable (a = b)) S x * g x : ℝ) : ℂ) := by
    have h3 := TrP.gE_marg_sub W C hCP (fun x => (g x : ℂ)) hgB
    have h4 : gE C (Fo cb r P q) = gE C (fun x => (fun x : W → ℝ => (g x : ℂ)) fun v : W => x v) := congrArg (gE C) (funext e1)
    rw [h4, h3]
    unfold gE
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    push_cast; rfl
  have h8 := obs_gauss_aux hSs h1 h2 hfl hcl hκ hκ1 (n₀ := n₀) (le_of_eq_of_le (Fintype.card_coe W) hWn) hr hP hδ0 (fun u => hδ u) g hg hgm
  rw [Fintype.card_coe] at h8
  rw [e2, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h8

end

end StepP
end PaperLean

/-! Part M: the bound at a fixed mass -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

/-- the conclusion of the one-point theorem for fixed constants (`η = 1`). -/
def OPat (c₁ c₂ K ν A γ : ℝ) (n₀ : ℕ) (κ₀ ε₀ C₀ : ℝ) : Prop :=
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q) (C : Matrix L L ℝ), Cubes Q d →
      (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) → CovClass d cb C c₁ c₂ K ν →
      ∀ s : Sys Q, s.Lip d A γ → ∀ (P : Type) [Fintype P] (x : PData s L P) (o : P) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → x.OK d cb C o 1 κ₀ γ ε →
        (∀ ω, x.Z C o ω ≠ 0) ∧ ∀ q₀ ∈ x.sp o,
          s.NB q₀ (x.Ex C o) (C₀ * x.a o * Real.exp (κ₀ * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ))) ∧
          s.NB q₀ (fun ω => x.Ex C o ω - gE C fun y => x.F o y ω) (C₀ * ε * x.a o * Real.exp (κ₀ * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)))

theorem op_at (h : OnePoint) (c₁ c₂ K ν A γ : ℝ) (n₀ : ℕ) (h1 : 0 < c₁) (h2 : c₁ ≤ c₂) (h3 : 0 ≤ K) (h4 : 0 < ν) (h5 : 1 ≤ A) (h6 : 0 ≤ γ) (h7 : 8 * γ ≤ ν) :
    ∃ κ₀ ε₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < ε₀ ∧ 0 < C₀ ∧ OPat c₁ c₂ K ν A γ n₀ κ₀ ε₀ C₀ := h c₁ c₂ K ν 1 A γ n₀ h1 h2 h3 h4 one_pos le_rfl h5 h6 h7

variable {Q L : Type} [Fintype Q] [Fintype L]

theorem Fo_SI {s : Sys Q} (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (r : ℝ) (q₀ : Q) (y : L → ℝ)
    (ω : s.Om) : Fo cb r P q₀ y * SI x r y ω = Sq cb q₀ y * SI x r y ω := by
  unfold Fo
  split_ifs with hb
  · rfl
  · unfold bx at hb
    push Not at hb
    obtain ⟨u, hu, h1⟩ := hb
    have hz : ∀ T, x.X (cb u) T (fun u => r * y u) ω = 0 := fun T => hx.X_zero (cb u) T _ ω ⟨u, mem_labs1.2 rfl, h1⟩
    have e2 : ∏ q, ∑ T, x.X q T (fun u => r * y u) ω = 0 := Finset.prod_eq_zero (Finset.mem_univ (cb u)) (by simp [hz])
    unfold SI
    rw [e2]; ring

theorem prod_nc {R : Type} [CommMonoid R] {α : Type} [Fintype α] (f : Option α → R) :
    ∏ i ∈ @Finset.erase (Option α) (fun a b => Classical.propDecidable (a = b)) univ none, f i = ∏ a, f (some a) :=
  @prod_none R _ α _ (fun a b => Classical.propDecidable (a = b)) f

/-- the constant of the bound. -/
def K5 (cH CH κ₀ e1 C1 : ℝ) (n₀ : ℕ) : ℝ :=
  (2 * C1 + C1 * e1) * ((cH / 16)⁻¹ * 2 ^ n₀ * Real.exp κ₀) + (cH / 16)⁻¹ * 2 ^ n₀ * e1 + n₀ * (CH + cH⁻¹)

set_option maxHeartbeats 1600000 in
theorem bound_t {s : Sys Q} [Nonempty s.Om] (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ ν₁ γ A₀ κ₀ e1 C1 P₀ P ε : ℝ} (hd : Cubes Q d) {n₀ : ℕ}
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) (hs : s.Lip d A₀ γ) (hcH : 0 < cH) (hcH1 : cH ≤ 1) (hCH : 1 ≤ CH) (hγ : 0 < γ)
    (hcov : ∀ t : ℝ, 0 ≤ t → CovClass d cb (Ct x.H t) CH⁻¹ cH⁻¹ (2 / cH) ν₁) (hOP : OPat CH⁻¹ cH⁻¹ (2 / cH) ν₁ A₀ γ n₀ κ₀ e1 C1) (hκ₀ : 0 < κ₀) (he1 : 0 < e1)
    (hC1 : 0 < C1) (hx : x.OK d cb cH CH ν₀ γ (κ₀ + n₀ + 1) P₀ P ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε2 : 2 * n₀ * ε ≤ 1) (hε3 : 12 * n₀ * ε ≤ e1 / 3)
    (hε4 : Real.sqrt ε * (2 * (n₀ * TrP.Ssh (3 * γ))) ≤ cH / 16)
    (hε5 : Real.sqrt ε * (2 * (n₀ * (2 ^ (n₀ * 2) * Real.exp (κ₀ * 2) * (n₀ * TrP.Ssh γ)))) ≤ e1 / 3)
    (hP1 : 1 ≤ P₀) (hP2 : 2 / (cH / 16) ≤ P₀) (hP3 : 4 / (cH / 16 * P₀) * (2 ^ n₀ * Real.exp κ₀) ≤ e1 / 3) (hPP : P₀ ≤ P)
    {t : ℝ} (ht : 0 ≤ t) {w : ℝ} (hw : 1 ≤ w) (hwt : w ^ 4 = 1 + t) :
    (∀ ω, gE (Ct x.H t) (fun y => SI x (w ^ 2)⁻¹ y ω) ≠ 0) ∧ ∀ q₀, s.NB q₀ (fun ω => gE (Ct x.H t) (fun y => Sq cb q₀ y * SI x (w ^ 2)⁻¹ y ω) /
      gE (Ct x.H t) (fun y => SI x (w ^ 2)⁻¹ y ω) - ((labs cb {q₀}).card : ℂ)) (K5 cH CH κ₀ e1 C1 n₀ / w) := by
  have hn₀' := fun q => (hn₀ q).1
  have hw0 : 0 < w := by linarith
  have hP0 : 0 < P₀ := by linarith
  have hP00 : 0 < P := lt_of_lt_of_le hP0 hPP
  set κ' : ℝ := cH / 16 with hκ'
  have hκ'0 : 0 < κ' := by positivity
  have hc := hcov t ht
  set C := Ct x.H t with hC
  set r : ℝ := (w ^ 2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hκc : 4 * (3 * κ') * cH⁻¹ ≤ 3 / 4 := le_of_eq (by rw [hκ']; field_simp; norm_num)
  have hwin := s_win hκ'0 hP1 hP2 hw
  have hexw : Real.exp (-(κ' * (P₀ * w) ^ 2)) * w ≤ 4 / (κ' * P₀) := by
    refine le_trans ?_ hwin
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith [Real.one_le_exp hP0.le]
  have hex : Real.exp (-(κ' * (P₀ * w) ^ 2)) ≤ 4 / (κ' * P₀) / w := by rw [le_div_iff₀ hw0]; exact hexw
  -- the result for one cube
  have main : ∀ q₀, (∀ ω, gE C (fun y => SI x r y ω) ≠ 0) ∧ s.NB q₀ (fun ω => gE C (fun y => Sq cb q₀ y * SI x r y ω) / gE C (fun y => SI x r y ω) -
      ((labs cb {q₀}).card : ℂ)) (K5 cH CH κ₀ e1 C1 n₀ / w) := by
    intro q₀
    obtain ⟨p, hp, ⟨o1, o2, o3, o4⟩, hpe, hpA, hpq, hF, hT, hFa⟩ := family x hd hn₀' hx hγ (by linarith [Nat.cast_nonneg (α := ℝ) n₀]) hε0 hε1 hε2 hP0 hPP hκ'0 hw q₀
    -- first application
    have hth : ∀ u, ∑ i, (p i).θ u ≤ 3 * κ' := fun u => by
      rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have a1 : (p none).θ u ≤ κ' := by rw [o4]; dsimp only; split_ifs <;> linarith
      have a2 : ∑ e : L × L, (p (some (.inl e))).θ u ≤ κ' := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) ((th_pair hd hn₀' (ε := ε) hγ u).trans hε4)
        rw [(hpe e).2.2.2]; rfl
      have a3 : ∑ A : {A : Finset Q // A.Nonempty}, (p (some (.inr (.inl A)))).θ u = 0 := Finset.sum_eq_zero fun A _ => by rw [(hpA A).2.2.2]
      have a4 : ∑ q : Q, (p (some (.inr (.inr q)))).θ u = κ' := by
        rw [Finset.sum_congr rfl fun q _ => by rw [(hpq q).2.2.2]]; simp
      rw [a3, a4]; linarith
    have hsum : ∀ q, ∑ i ∈ univ.filter (fun i => i ≠ none ∧ q ∈ (p i).sp), (p i).a * 2 ^ (n₀ * (p i).sp.card) *
        Real.exp (κ₀ * ((p i).sp.card : ℝ) + 2 * γ * ((p i).len : ℝ)) ≤ e1 := fun q => by
      rw [Finset.sum_filter, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, reduceCtorEq, not_false_eq_true, true_and, zero_add]
      have a2 : ∑ e : L × L, (if q ∈ (p (some (.inl e))).sp then (p (some (.inl e))).a * 2 ^ (n₀ * (p (some (.inl e))).sp.card) *
          Real.exp (κ₀ * ((p (some (.inl e))).sp.card : ℝ) + 2 * γ * ((p (some (.inl e))).len : ℝ)) else 0) ≤ e1 / 3 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) ((s_pair hd hn₀' (ε := ε) hγ hκ₀.le q).trans hε5)
        rw [(hpe e).1, (hpe e).2.1, (hpe e).2.2.1]; rfl
      have a3 : ∑ A : {A : Finset Q // A.Nonempty}, (if q ∈ (p (some (.inr (.inl A)))).sp then (p (some (.inr (.inl A)))).a *
          2 ^ (n₀ * (p (some (.inr (.inl A)))).sp.card) * Real.exp (κ₀ * ((p (some (.inr (.inl A)))).sp.card : ℝ) +
            2 * γ * ((p (some (.inr (.inl A)))).len : ℝ)) else 0) ≤ e1 / 3 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun A _ => ?_)) ((s_set n₀ hκ₀.le hP00.le hx q).trans hε3)
        rw [(hpA A).1, (hpA A).2.1, (hpA A).2.2.1]
      have a4 : ∑ q' : Q, (if q ∈ (p (some (.inr (.inr q')))).sp then (p (some (.inr (.inr q')))).a *
          2 ^ (n₀ * (p (some (.inr (.inr q')))).sp.card) * Real.exp (κ₀ * ((p (some (.inr (.inr q')))).sp.card : ℝ) +
            2 * γ * ((p (some (.inr (.inr q')))).len : ℝ)) else 0) ≤ e1 / 3 := by
        have e : ∀ q' : Q, (if q ∈ (p (some (.inr (.inr q')))).sp then (p (some (.inr (.inr q')))).a *
          2 ^ (n₀ * (p (some (.inr (.inr q')))).sp.card) * Real.exp (κ₀ * ((p (some (.inr (.inr q')))).sp.card : ℝ) +
            2 * γ * ((p (some (.inr (.inr q')))).len : ℝ)) else 0) =
            if q = q' then (1 + w * Real.exp P₀) * Real.exp (-(κ' * (P₀ * w) ^ 2)) * (2 ^ n₀ * Real.exp κ₀) else 0 := fun q' => by
          rw [(hpq q').1, (hpq q').2.1, (hpq q').2.2.1]
          simp only [Finset.mem_singleton, Finset.card_singleton, mul_one, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, mul_assoc]
        rw [Finset.sum_congr rfl fun q' _ => e q', Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ q)]
        exact (mul_le_mul_of_nonneg_right hwin (by positivity)).trans hP3
      linarith
    have hok := toPD_ok (n₀ := n₀) (κ₀ := κ₀) (γ := γ) (ε := e1) hp hc (by positivity) (by positivity) (by positivity) hκc hn₀' hth none (fun q => by convert hsum q)
    obtain ⟨hZ, hN⟩ := hOP Q L d cb C hd hn₀ hc (xs s w hw) (xs_lip s w hw hs) _ (toPD n₀ p) none e1 he1.le le_rfl hok
    obtain ⟨hN1, -⟩ := hN q₀ (by show q₀ ∈ (p none).sp; rw [o1]; exact Finset.mem_singleton_self _)
    have hsw := nb_switch hN1
    have eo : (toPD n₀ p).a none * Real.exp (κ₀ * (((toPD n₀ p).sp none).card : ℝ) + 2 * γ * (((toPD n₀ p).len none : ℕ) : ℝ)) = κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀ := by
      show (p none).a * 2 ^ (n₀ * (p none).sp.card) * Real.exp (κ₀ * ((p none).sp.card : ℝ) + 2 * γ * ((p none).len : ℝ)) = _
      rw [o1, o2, o3]; simp
    -- the values of the two switches
    have eZ : ∀ ω, (toPD n₀ p).Z C none (mkx s w hw ω true) = gE C (fun y => SI x r y ω) := fun ω => by
      unfold PData.Z
      congr 1; funext y
      rw [prod_nc]; exact hT y ω
    have eN : ∀ ω, (toPD n₀ p).N C none (mkx s w hw ω true) = gE C (fun y => Sq cb q₀ y * SI x r y ω) := fun ω => by
      unfold PData.N
      congr 1; funext y
      rw [prod_nc, ← Fo_SI x hx]
      exact congrArg₂ (· * ·) (hF y _) (hT y ω)
    have eZ0 : ∀ ω, (toPD n₀ p).Z C none (mkx s w hw ω false) = gE C (sm cb r (P₀ / w)) := fun ω => by
      unfold PData.Z
      congr 1; funext y
      rw [prod_nc]; exact hFa y ω
    have eN0 : ∀ ω, (toPD n₀ p).N C none (mkx s w hw ω false) = gE C (fun y => Fo cb r P q₀ y * sm cb r (P₀ / w) y) := fun ω => by
      unfold PData.N
      congr 1; funext y
      rw [prod_nc]
      exact congrArg₂ (· * ·) (hF y _) (hFa y ω)
    -- second application
    have hsmall := fun q : Q => pc_small (xs s w hw) d cb q (κ := κ') (r := r) (B := P₀ / w) hκ'0.le hr0 (by positivity)
    choose ps q1 q2 q3 q4 q5 q6 using hsmall
    have hmr : P₀ / w / r = P₀ * w := by rw [hr]; field_simp
    set p2 : Option Q → Pc1 (xs s w hw) L := fun i => match i with
      | none => p none
      | some q => ps q with hp2
    set ε2 : ℝ := Real.exp (-(κ' * (P₀ * w) ^ 2)) * (2 ^ n₀ * Real.exp κ₀) with hε2'
    have hε2w : ε2 ≤ e1 / 3 / w := by
      rw [hε2']
      refine (mul_le_mul_of_nonneg_right hex (by positivity)).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hP3 hw0.le
    have hth2 : ∀ u, ∑ i, (p2 i).θ u ≤ 3 * κ' := fun u => by
      rw [Fintype.sum_option]
      have a1 : (p2 none).θ u ≤ κ' := by show (p none).θ u ≤ κ'; rw [o4]; dsimp only; split_ifs <;> linarith
      have a4 : ∑ q : Q, (p2 (some q)).θ u = κ' := by
        rw [Finset.sum_congr rfl fun q _ => show (p2 (some q)).θ u = if cb u = q then κ' else 0 by show (ps q).θ u = _; rw [q6 q]]; simp
      rw [a4]; linarith
    have hsum2 : ∀ q, ∑ i ∈ univ.filter (fun i => i ≠ none ∧ q ∈ (p2 i).sp), (p2 i).a * 2 ^ (n₀ * (p2 i).sp.card) *
        Real.exp (κ₀ * ((p2 i).sp.card : ℝ) + 2 * γ * ((p2 i).len : ℝ)) ≤ ε2 := fun q => by
      rw [Finset.sum_filter, Fintype.sum_option]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, reduceCtorEq, not_false_eq_true, true_and, zero_add]
      have e : ∀ q' : Q, (if q ∈ (p2 (some q')).sp then (p2 (some q')).a * 2 ^ (n₀ * (p2 (some q')).sp.card) *
          Real.exp (κ₀ * ((p2 (some q')).sp.card : ℝ) + 2 * γ * ((p2 (some q')).len : ℝ)) else 0) = if q = q' then ε2 else 0 := fun q' => by
        show (if q ∈ (ps q').sp then (ps q').a * 2 ^ (n₀ * (ps q').sp.card) * Real.exp (κ₀ * ((ps q').sp.card : ℝ) + 2 * γ * ((ps q').len : ℝ)) else 0) = _
        rw [q2, q3, q5, hmr]
        simp only [Finset.mem_singleton, Finset.card_singleton, mul_one, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, mul_assoc, hε2']
      rw [Finset.sum_congr rfl fun q' _ => e q', Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ q)]
    have hp2ok : ∀ i, (p2 i).OK d cb := by
      rintro (_ | q)
      · exact hp none
      · exact q1 q
    have hok2 := toPD_ok (n₀ := n₀) (κ₀ := κ₀) (γ := γ) (ε := ε2) hp2ok hc (by positivity) (by positivity) (by positivity) hκc hn₀' hth2 none (fun q => by convert hsum2 q)
    have hε2e : ε2 ≤ e1 := by
      refine hε2w.trans ((div_le_self (by positivity) hw).trans (by linarith))
    obtain ⟨hZ2, hN2⟩ := hOP Q L d cb C hd hn₀ hc (xs s w hw) (xs_lip s w hw hs) _ (toPD n₀ p2) none ε2 (by positivity) hε2e hok2
    obtain ⟨-, hN2'⟩ := hN2 q₀ (by show q₀ ∈ (p none).sp; rw [o1]; exact Finset.mem_singleton_self _)
    have e2prod : ∀ y ω', ∏ i ∈ @Finset.erase (Option Q) (fun a b => Classical.propDecidable (a = b)) univ none, (1 + (toPD n₀ p2).F i y ω') = sm cb r (P₀ / w) y := fun y ω' => by
      rw [prod_nc]
      refine Finset.prod_congr rfl fun q _ => ?_
      show 1 + (ps q).F y ω' = _
      rw [q4]; split_ifs <;> simp
    have eZ2 : ∀ ω', (toPD n₀ p2).Z C none ω' = gE C (sm cb r (P₀ / w)) := fun ω' => by
      unfold PData.Z
      congr 1; funext y; exact e2prod y ω'
    have eN2 : ∀ ω', (toPD n₀ p2).N C none ω' = gE C (fun y => Fo cb r P q₀ y * sm cb r (P₀ / w) y) := fun ω' => by
      unfold PData.N
      congr 1; funext y; exact congrArg₂ (· * ·) (hF y _) (e2prod y ω')
    refine ⟨fun ω => by rw [← eZ]; exact hZ _, ?_⟩
    obtain ⟨ω₀⟩ := ‹Nonempty s.Om›
    -- the number at the switch 0
    set z : ℂ := gE C (fun y => Fo cb r P q₀ y * sm cb r (P₀ / w) y) / gE C (sm cb r (P₀ / w)) with hz
    have h5 : ‖z - gE C (Fo cb r P q₀)‖ ≤ C1 * ε2 * (κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀) := by
      have h6 := hN2'.norm_le (mkx s w hw ω₀ true)
      have e6 : (toPD n₀ p2).a none * Real.exp (κ₀ * (((toPD n₀ p2).sp none).card : ℝ) + 2 * γ * (((toPD n₀ p2).len none : ℕ) : ℝ)) = κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀ := eo
      rw [mul_assoc _ ((toPD n₀ p2).a none), e6] at h6
      unfold PData.Ex at h6
      rw [eZ2, eN2] at h6
      refine le_trans (le_of_eq ?_) h6
      congr 2
      congr 1; funext y; exact (hF y _).symm
    have h7 : ‖gE C (Fo cb r P q₀) - ((labs cb {q₀}).card : ℂ)‖ ≤ κ'⁻¹ * 2 ^ n₀ * Real.exp (-(κ' * (P / r) ^ 2)) + n₀ * ((CH + cH⁻¹) / (1 + t)) :=
      obs_gauss hc (by positivity) (by positivity) hκ'0 (by linarith [hκc, show 0 ≤ κ' * cH⁻¹ by positivity]) hn₀' hr0 hP00.le q₀ (by positivity)
        fun u => Ct_diag hx.symm hcH hcH1 hCH hx.floor hx.ceil ht u
    have h8 : Real.exp (-(κ' * (P / r) ^ 2)) ≤ e1 / w := by
      have a1 : P₀ * w ≤ P / r := by
        have : P / r = P * w ^ 2 := by rw [hr]; field_simp
        rw [this]
        have : w ≤ w ^ 2 := by nlinarith
        exact mul_le_mul hPP this hw0.le hP00.le
      have a2 : Real.exp (-(κ' * (P / r) ^ 2)) ≤ Real.exp (-(κ' * (P₀ * w) ^ 2)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a1 2) hκ'0.le
        linarith
      have a3 : Real.exp (-(κ' * (P₀ * w) ^ 2)) ≤ ε2 := by
        rw [hε2']
        refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
        have := one_le_pow₀ (n := n₀) (show (1 : ℝ) ≤ 2 by norm_num)
        have := Real.one_le_exp hκ₀.le
        nlinarith
      refine a2.trans (a3.trans (hε2w.trans (div_le_div_of_nonneg_right (by linarith) hw0.le)))
    have h9 : (CH + cH⁻¹) / (1 + t) ≤ (CH + cH⁻¹) / w := by
      refine div_le_div_of_nonneg_left (by positivity) hw0 ?_
      rw [← hwt]; exact le_self_pow₀ hw (by norm_num)
    have h10 : ‖z - ((labs cb {q₀}).card : ℂ)‖ ≤ (C1 * e1 * (κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀) + κ'⁻¹ * 2 ^ n₀ * e1 + n₀ * (CH + cH⁻¹)) / w := by
      have a1 : z - ((labs cb {q₀}).card : ℂ) = (z - gE C (Fo cb r P q₀)) + (gE C (Fo cb r P q₀) - ((labs cb {q₀}).card : ℂ)) := by ring
      rw [a1]
      refine (norm_add_le _ _).trans ((add_le_add h5 h7).trans ?_)
      have b1 : C1 * ε2 * (κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀) ≤ C1 * (e1 / w) * (κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀) := by
        have : ε2 ≤ e1 / w := hε2w.trans (div_le_div_of_nonneg_right (by linarith) hw0.le)
        gcongr
      have b2 : κ'⁻¹ * 2 ^ n₀ * Real.exp (-(κ' * (P / r) ^ 2)) ≤ κ'⁻¹ * 2 ^ n₀ * (e1 / w) := mul_le_mul_of_nonneg_left h8 (by positivity)
      have b3 : (n₀ : ℝ) * ((CH + cH⁻¹) / (1 + t)) ≤ n₀ * ((CH + cH⁻¹) / w) := mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg _)
      refine (add_le_add b1 (add_le_add b2 b3)).trans (le_of_eq ?_)
      ring
    have h11 := hsw.add ((Sys.NB.const (s := s) q₀ (z - ((labs cb {q₀}).card : ℂ))).mono h10)
    refine (h11.congr fun ω => ?_).mono (le_of_eq ?_)
    · unfold PData.Ex
      rw [eZ, eN, eZ0, eN0, ← hz]; ring
    · rw [mul_assoc C1, eo, K5]; ring
  constructor
  · intro ω
    by_cases hQ : Nonempty Q
    · exact (main hQ.some).1 ω
    · -- no labels
      have : IsEmpty Q := not_nonempty_iff.1 hQ
      have : IsEmpty L := ⟨fun u => IsEmpty.false (cb u)⟩
      have e : ∀ y, SI x r y ω = 1 := fun y => by
        have hV : ∀ A : Finset Q, ∀ T, x.V A T (fun u => r * y u) ω = 0 := fun A T => by
          have h := hx.V_le A T (fun u => r * y u) ω fun u _ => isEmptyElim u
          have : labs cb A = ∅ := by ext u; exact isEmptyElim u
          rw [this, Finset.sum_empty, mul_zero] at h
          exact norm_le_zero_iff.1 h
        unfold SI; simp [hV]
      simp only [e]
      rw [OnP.gE_one (OnP.pd_of_cov (by positivity) hc)]
      exact one_ne_zero
  · exact fun q₀ => (main q₀).2

end

end StepP
end PaperLean

/-! Part N: the integrand: bounds, measurability, scaling -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

theorem act_mass {s : Sys Q} (x : SDat s L) (t : ℝ) (y : L → ℝ) (ω : s.Om) :
    x.act t y ω = x.act 0 y ω + ((t / 2 * (y ⬝ᵥ y) : ℝ) : ℂ) := by
  unfold SDat.act
  have e : ∀ u u', (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω + if u = u' then (t : ℂ) else 0) * ((y u * y u' : ℝ) : ℂ) =
      (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω + if u = u' then ((0 : ℝ) : ℂ) else 0) * ((y u * y u' : ℝ) : ℂ) +
        if u = u' then (t : ℂ) * ((y u * y u' : ℝ) : ℂ) else 0 := fun u u' => by split_ifs <;> push_cast <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have e2 : ∑ u, (t : ℂ) * ((y u * y u : ℝ) : ℂ) = (t : ℂ) * ((y ⬝ᵥ y : ℝ) : ℂ) := by
    rw [← Finset.mul_sum]; unfold dotProduct; push_cast; rfl
  rw [e2]; push_cast; ring

theorem wgt_mass {s : Sys Q} (x : SDat s L) (t : ℝ) (y : L → ℝ) (ω : s.Om) :
    x.wgt t y ω = x.wgt 0 y ω * ((Real.exp (-(t / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ) := by
  unfold SDat.wgt
  rw [act_mass, neg_add, Complex.exp_add, ← mul_assoc]
  congr 1
  push_cast; rfl

/-- the product of the scaled integrand -/
theorem wgt_scale {s : Sys Q} (x : SDat s L) {t w : ℝ} (hw : 0 < w) (hwt : w ^ 4 = 1 + t) (z : L → ℝ) (ω : s.Om) :
    x.wgt t (fun u => (w ^ 2)⁻¹ * z u) ω = ((Real.exp (-(1 / 2) * (z ⬝ᵥ (Bt x.H t *ᵥ z))) : ℝ) : ℂ) * SI x (w ^ 2)⁻¹ z ω := by
  set r : ℝ := (w ^ 2)⁻¹ with hr
  have hr2 : r ^ 2 = (1 + t)⁻¹ := by rw [← hwt, hr]; field_simp
  unfold SDat.wgt SI
  rw [mul_left_comm, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  rw [act_mass]
  unfold SDat.act
  rw [Bt_quad, ← hr2]
  have e1 : z ⬝ᵥ (x.H *ᵥ z) = ∑ u, ∑ u', x.H u u' * (z u * z u') := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have e2 : (fun u => r * z u) ⬝ᵥ (fun u => r * z u) = r ^ 2 * (z ⬝ᵥ z) := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  have e3 : ∀ u u', (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω + if u = u' then ((0 : ℝ) : ℂ) else 0) * ((r * z u * (r * z u') : ℝ) : ℂ) =
      (r : ℂ) ^ 2 * ((x.H u u' * (z u * z u') : ℝ) : ℂ) + (∑ T, x.H1 T u u' ω) * ((r * z u * (r * z u') : ℝ) : ℂ) := fun u u' => by
    split_ifs <;> push_cast <;> ring
  simp only [e3, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1, e2]
  push_cast
  ring

theorem wgt_meas {s : Sys Q} (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (t : ℝ) (ω : s.Om) :
    Measurable fun y => x.wgt t y ω := by
  unfold SDat.wgt SDat.act
  refine (Finset.measurable_fun_prod _ fun q _ => Finset.measurable_fun_sum _ fun T _ => hx.X_meas q T ω).mul (Complex.measurable_exp.comp ?_)
  refine (Measurable.add ?_ (Finset.measurable_fun_sum _ fun A _ => Finset.measurable_fun_sum _ fun T _ => hx.V_meas A T ω)).neg
  exact Continuous.measurable (by fun_prop)

theorem wgt_zero {s : Sys Q} (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (t : ℝ) (ω : s.Om)
    (y : L → ℝ) (h : ¬ ∀ u, |y u| ≤ P) : x.wgt t y ω = 0 := by
  push Not at h
  obtain ⟨u, hu⟩ := h
  unfold SDat.wgt
  rw [Finset.prod_eq_zero (Finset.mem_univ (cb u)), zero_mul]
  exact Finset.sum_eq_zero fun T _ => hx.X_zero (cb u) T y ω ⟨u, mem_labs1.2 rfl, hu⟩

/-- a bound that does not depend on the parameters and on the mass. -/
theorem wgt_bound {s : Sys Q} (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (hP : 0 ≤ P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ), 0 ≤ t → ∀ y ω, ‖x.wgt t y ω‖ ≤ if ∀ u, |y u| ≤ P then B else 0 := by
  set A : ℝ := 1 / 2 * ∑ u, ∑ u', (|x.H u u'| + ∑ T, x.h1 T u u') * (P * P) + ∑ A, ∑ T, x.v A T * ∑ _u ∈ labs cb A, P with hA
  refine ⟨Real.exp P₀ ^ Fintype.card Q * Real.exp A, by positivity, fun t ht y ω => ?_⟩
  split_ifs with hb
  · have h0 : ‖x.wgt 0 y ω‖ ≤ Real.exp P₀ ^ Fintype.card Q * Real.exp A := by
      unfold SDat.wgt
      rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · rw [norm_prod]
        refine (Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => (?_ : _ ≤ Real.exp P₀)).trans (by rw [Finset.prod_const, Finset.card_univ])
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => (hx.X_le q T y ω).trans ?_)).trans (hx.X_weight q)
        exact le_mul_of_one_le_left (hx.xb_nonneg q T) (s.one_le q T)
      · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_neg]
        unfold SDat.act
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
          rw [this]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : ‖((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω + if u = u' then ((0 : ℝ) : ℂ) else 0‖ ≤ |x.H u u'| + ∑ T, x.h1 T u u' := by
            have e : (if u = u' then ((0 : ℝ) : ℂ) else 0) = 0 := by split_ifs <;> simp
            rw [e, add_zero]
            refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs]) ?_)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => hx.H1_le T u u' ω)
          exact mul_le_mul h1 (mul_le_mul (hb u) (hb u') (abs_nonneg _) hP) (by positivity) ((norm_nonneg _).trans h1)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_))
          refine (hx.V_le A T y ω fun u _ => hb u).trans (mul_le_mul_of_nonneg_left ?_ (hx.v_nonneg A T))
          exact Finset.sum_le_sum fun u _ => hb u
    rw [wgt_mass, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans h0
    have := dot_self_nonneg y
    have : 0 ≤ t / 2 * (y ⬝ᵥ y) := by positivity
    linarith
  · rw [wgt_zero x hx t ω y hb, norm_zero]

theorem box_int {P : ℝ} (B : ℝ) : Integrable fun y : L → ℝ => if ∀ u, |y u| ≤ P then B else 0 := by
  have hs : {y : L → ℝ | ∀ u, |y u| ≤ P} = Set.Icc (fun _ => -P) (fun _ => P) := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le, ← forall_and]
  have hm : MeasurableSet {y : L → ℝ | ∀ u, |y u| ≤ P} := by rw [hs]; exact measurableSet_Icc
  have hf : volume {y : L → ℝ | ∀ u, |y u| ≤ P} < ⊤ := by rw [hs]; exact isCompact_Icc.measure_lt_top
  have h : Integrable (Set.indicator {y : L → ℝ | ∀ u, |y u| ≤ P} fun _ => B) := (integrable_indicator_iff hm).2 (integrableOn_const hf.ne)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

/-- **the integrals with the mass `t` in the scaled variable.** -/
theorem scale {s : Sys Q} (x : SDat s L) (cb : L → Q) {t : ℝ} (hP : (Bt x.H t).PosDef) {w : ℝ} (hw : 0 < w) (hwt : w ^ 4 = 1 + t) :
    ∃ k : ℝ, 0 < k ∧ (∀ ω, x.Z t ω = (k : ℂ) * gE (Ct x.H t) fun z => SI x (w ^ 2)⁻¹ z ω) ∧
      ∀ ω q, ∫ y : L → ℝ, ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ) * x.wgt t y ω =
        (k : ℂ) * (((1 + t)⁻¹ : ℝ) : ℂ) * gE (Ct x.H t) fun z => Sq cb q z * SI x (w ^ 2)⁻¹ z ω := by
  set r : ℝ := (w ^ 2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = (1 + t)⁻¹ := by rw [← hwt, hr]; field_simp
  have hu : IsUnit (Bt x.H t).det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hCP : (Ct x.H t).PosDef := hP.inv
  set c0 : ℝ := (2 * Real.pi) ^ (-(Fintype.card L : ℝ) / 2) * (Ct x.H t).det ^ (-(1 : ℝ) / 2) with hc0
  have hc00 : 0 < c0 := mul_pos (by positivity) (Real.rpow_pos_of_pos hCP.det_pos _)
  have hpd : ∀ z : L → ℝ, PRF1P.pdens (Ct x.H t) z = c0 * Real.exp (-(1 / 2) * (z ⬝ᵥ (Bt x.H t *ᵥ z))) := fun z => by
    unfold PRF1P.pdens
    rw [show (Ct x.H t)⁻¹ = Bt x.H t from Matrix.nonsing_inv_nonsing_inv _ hu]
  have key : ∀ (G : (L → ℝ) → ℂ) (ω : s.Om), ∫ y : L → ℝ, G y * x.wgt t y ω =
      ((r ^ Fintype.card L * c0⁻¹ : ℝ) : ℂ) * gE (Ct x.H t) fun z => G (fun u => r * z u) * SI x r z ω := fun G ω => by
    have h1 := Measure.integral_comp_smul (volume : Measure (L → ℝ)) (fun y : L → ℝ => G y * x.wgt t y ω) r
    rw [Module.finrank_fintype_fun_eq_card, abs_of_pos (inv_pos.2 (pow_pos hr0 _))] at h1
    have h2 : ∫ y : L → ℝ, G y * x.wgt t y ω = ((r ^ Fintype.card L : ℝ) : ℂ) * ∫ z : L → ℝ, G (r • z) * x.wgt t (r • z) ω := by
      have h3 : (r ^ Fintype.card L : ℝ) ≠ 0 := by positivity
      rw [h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h3, Complex.ofReal_one, one_mul]
    rw [h2]
    unfold gE
    rw [Complex.ofReal_mul, mul_assoc]
    refine congrArg _ ?_
    refine Eq.trans ?_ (integral_const_mul (((c0⁻¹ : ℝ) : ℂ)) fun z : L → ℝ => ((PRF1P.pdens (Ct x.H t) z : ℝ) : ℂ) * (G (fun u => r * z u) * SI x r z ω))
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show G (fun u => r * z u) * x.wgt t (fun u => r * z u) ω = _
    dsimp only
    rw [wgt_scale x hw hwt, hpd, ← hr]
    have : (c0 : ℂ) ≠ 0 := by exact_mod_cast hc00.ne'
    push_cast
    field_simp
  refine ⟨r ^ Fintype.card L * c0⁻¹, by positivity, fun ω => ?_, fun ω q => ?_⟩
  · have := key (fun _ => 1) ω
    simp only [one_mul] at this
    exact this
  · rw [key (fun y => ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ)) ω, mul_assoc _ (((1 + t)⁻¹ : ℝ) : ℂ)]
    congr 1
    unfold gE
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have e : ∑ u ∈ labs cb {q}, (r * z u) ^ 2 = (1 + t)⁻¹ * ∑ u ∈ labs cb {q}, z u ^ 2 := by
      rw [← hr2, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    dsimp only
    rw [e]; unfold Sq; push_cast; ring

end

end StepP
end PaperLean

/-! Part O: the dependence on the mass, and the limit of large mass -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

theorem sq_box {P : ℝ} {y : L → ℝ} (hb : ∀ u, |y u| ≤ P) : y ⬝ᵥ y ≤ Fintype.card L * P ^ 2 := by
  calc y ⬝ᵥ y ≤ ∑ _u : L, P ^ 2 := Finset.sum_le_sum fun u _ => by rw [← sq, ← sq_abs (y u)]; exact pow_le_pow_left₀ (abs_nonneg _) (hb u) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- the derivative in the mass. -/
theorem mass_deriv (W : (L → ℝ) → ℂ) (hW : Measurable W) {B P : ℝ} (hWb : ∀ y, ‖W y‖ ≤ if ∀ u, |y u| ≤ P then B else 0) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y : L → ℝ, W y * ((Real.exp (-(t / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ))
      (-(1 / 2) * ∫ y : L → ℝ, ((y ⬝ᵥ y : ℝ) : ℂ) * (W y * ((Real.exp (-(t₀ / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ))) t₀ := by
  set n : ℝ := Fintype.card L * P ^ 2 with hn
  have hn0 : 0 ≤ n := by positivity
  set E : ℝ := Real.exp ((|t₀| + 1) / 2 * n) with hE
  have hexp : ∀ t ∈ Metric.ball t₀ 1, ∀ y : L → ℝ, (∀ u, |y u| ≤ P) → Real.exp (-(t / 2 * (y ⬝ᵥ y))) ≤ E := fun t ht y hb => by
    apply Real.exp_le_exp.2
    have h1 := sq_box hb
    have h0 := dot_self_nonneg y
    have h2 : -t ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h3 := (abs_lt.1 ht).1
      have h4 := neg_abs_le t₀
      linarith
    have h3 : -t * (y ⬝ᵥ y) ≤ (|t₀| + 1) * n := by
      refine (mul_le_mul_of_nonneg_right h2 h0).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    linarith
  have hsq : Measurable fun y : L → ℝ => y ⬝ᵥ y := Continuous.measurable (by unfold dotProduct; fun_prop)
  have hmeas : ∀ t : ℝ, Measurable fun y : L → ℝ => W y * ((Real.exp (-(t / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ) := fun t =>
    hW.mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hsq.const_mul _).neg))
  have hB' : ∀ y, ‖W y‖ ≤ if ∀ u, |y u| ≤ P then |B| else 0 := fun y => (hWb y).trans (by split_ifs <;> [exact le_abs_self B; exact le_rfl])
  have hbd : ∀ t ∈ Metric.ball t₀ 1, ∀ y, ‖W y * ((Real.exp (-(t / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ)‖ ≤ if ∀ u, |y u| ≤ P then |B| * E else 0 := fun t ht y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hB' y
    split_ifs with hb
    · rw [ite_eq_left hb] at h1
      exact mul_le_mul h1 (hexp t ht y hb) (Real.exp_pos _).le (abs_nonneg _)
    · rw [ite_eq_right hb] at h1
      rw [norm_le_zero_iff.1 h1, norm_zero, zero_mul]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (L → ℝ))) (𝕜 := ℝ) (x₀ := t₀) (s := Metric.ball t₀ 1)
    (F := fun t y => W y * ((Real.exp (-(t / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ))
    (F' := fun t y => ((-(1 / 2 * (y ⬝ᵥ y)) : ℝ) : ℂ) * (W y * ((Real.exp (-(t / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ)))
    (bound := fun y => if ∀ u, |y u| ≤ P then 1 / 2 * n * (|B| * E) else 0) (Metric.ball_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable)
    ((box_int (|B| * E)).mono' (hmeas t₀).aestronglyMeasurable (Filter.Eventually.of_forall (hbd t₀ (Metric.mem_ball_self one_pos))))
    ((Complex.measurable_ofReal.comp (hsq.const_mul _).neg).mul (hmeas t₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y t ht => by
      have h1 := hbd t ht y
      rw [norm_mul]
      split_ifs with hb
      · rw [ite_eq_left hb] at h1
        refine mul_le_mul ?_ h1 (norm_nonneg _) (by positivity)
        rw [Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (dot_self_nonneg y))]
        exact mul_le_mul_of_nonneg_left (sq_box hb) (by norm_num)
      · rw [ite_eq_right hb] at h1
        rw [norm_le_zero_iff.1 h1, norm_zero, mul_zero])
    (box_int _)
    (Filter.Eventually.of_forall fun y t _ => by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(t / 2 * (y ⬝ᵥ y)))) (Real.exp (-(t / 2 * (y ⬝ᵥ y))) * -(1 / 2 * (y ⬝ᵥ y))) t := by
        have h2 : HasDerivAt (fun t : ℝ => -(t / 2 * (y ⬝ᵥ y))) (-(1 / 2 * (y ⬝ᵥ y))) t := (((hasDerivAt_id t).div_const 2).mul_const (y ⬝ᵥ y)).neg
        exact h2.exp
      refine (h1.ofReal_comp.const_mul (W y)).congr_deriv ?_
      push_cast; ring)
  refine key.2.congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  push_cast; ring

/-- the total Gaussian integral. -/
theorem gauss_total : ∫ z : L → ℝ, Real.exp (-(1 / 2 * (z ⬝ᵥ z))) = (2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) := by
  have h := PRF1P.pdens_integral_P1AS5 (1 : Matrix L L ℝ) Matrix.PosDef.one
  have e : ∀ z : L → ℝ, PRF1P.pdens (1 : Matrix L L ℝ) z = (2 * Real.pi) ^ (-(Fintype.card L : ℝ) / 2) * Real.exp (-(1 / 2 * (z ⬝ᵥ z))) := fun z => by
    unfold PRF1P.pdens; simp
  simp only [e] at h
  rw [integral_const_mul] at h
  have h2 : (2 * Real.pi) ^ (-(Fintype.card L : ℝ) / 2) = ((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity)]
  rw [h2] at h
  have h3 : (2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) ≠ 0 := by positivity
  rw [inv_mul_eq_one₀ h3] at h
  exact h.symm

theorem gauss_quarter : Integrable fun z : L → ℝ => Real.exp (-(1 / 4 * (z ⬝ᵥ z))) := by
  have hP : ((2 : ℝ) • (1 : Matrix L L ℝ)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  have h := TrP.pdens_integrable _ hP
  have e : ∀ z : L → ℝ, PRF1P.pdens ((2 : ℝ) • (1 : Matrix L L ℝ)) z =
      ((2 * Real.pi) ^ (-(Fintype.card L : ℝ) / 2) * ((2 : ℝ) • (1 : Matrix L L ℝ)).det ^ (-(1 : ℝ) / 2)) * Real.exp (-(1 / 4 * (z ⬝ᵥ z))) := fun z => by
    unfold PRF1P.pdens
    rw [TrP.smul_one_inv (by norm_num)]; congr 2; ring
  have hc : (2 * Real.pi) ^ (-(Fintype.card L : ℝ) / 2) * ((2 : ℝ) • (1 : Matrix L L ℝ)).det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    (mul_pos (by positivity) (Real.rpow_pos_of_pos hP.det_pos _)).ne'
  have h2 : Integrable fun z : L → ℝ => ((2 * Real.pi) ^ (-(Fintype.card L : ℝ) / 2) * ((2 : ℝ) • (1 : Matrix L L ℝ)).det ^ (-(1 : ℝ) / 2)) *
      Real.exp (-(1 / 4 * (z ⬝ᵥ z))) := h.congr (Filter.Eventually.of_forall e)
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) _).1 h2

/-- the integrand tends to 1 when the field tends to zero. -/
theorem wgt_one {s : Sys Q} (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (hP0 : 0 < P₀) (hPP : P₀ ≤ P)
    (ω : s.Om) (z : L → ℝ) {ι : Type} (F : Filter ι) (r : ι → ℝ) (hr : Filter.Tendsto r F (nhds 0)) :
    Filter.Tendsto (fun i => x.wgt 0 (r i • z) ω) F (nhds 1) := by
  have hu : ∀ u, Filter.Tendsto (fun i => r i * z u) F (nhds 0) := fun u => by simpa using hr.mul_const (z u)
  have hsm : ∀ᶠ i in F, ∀ u, |r i * z u| ≤ P₀ := by
    rw [Filter.eventually_all]
    intro u
    have h1 : Filter.Tendsto (fun i => |r i * z u|) F (nhds 0) := by simpa using (hu u).abs
    exact h1.eventually (Iic_mem_nhds hP0)
  have hV : ∀ A T, Filter.Tendsto (fun i => x.V A T (r i • z) ω) F (nhds 0) := fun A T => by
    have h1 : Filter.Tendsto (fun i => x.v A T * ∑ u ∈ labs cb A, |r i * z u|) F (nhds 0) := by
      have h2 : Filter.Tendsto (fun i => ∑ u ∈ labs cb A, |r i * z u|) F (nhds (∑ u ∈ labs cb A, 0)) :=
        tendsto_finsetSum _ fun u _ => by simpa using (hu u).abs
      simpa using h2.const_mul (x.v A T)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hsm] with i hi
    exact hx.V_le A T (r i • z) ω fun u _ => (hi u).trans hPP
  have hact : Filter.Tendsto (fun i => x.act 0 (r i • z) ω) F (nhds 0) := by
    unfold SDat.act
    have h1 : Filter.Tendsto (fun i => 1 / 2 * ∑ u, ∑ u', (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω + if u = u' then ((0 : ℝ) : ℂ) else 0) *
        (((r i • z) u * (r i • z) u' : ℝ) : ℂ)) F (nhds (1 / 2 * ∑ u : L, ∑ u' : L, (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω + if u = u' then ((0 : ℝ) : ℂ) else 0) *
        ((0 * 0 : ℝ) : ℂ))) :=
      (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun u' _ => ((Complex.continuous_ofReal.tendsto _).comp ((hu u).mul (hu u'))).const_mul _).const_mul _
    have h2 : Filter.Tendsto (fun i => ∑ A, ∑ T, x.V A T (r i • z) ω) F (nhds (∑ A : Finset Q, ∑ T : Finset s.I, 0)) :=
      tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun T _ => hV A T
    simpa using h1.add h2
  have hexp : Filter.Tendsto (fun i => Complex.exp (-x.act 0 (r i • z) ω)) F (nhds 1) := by
    have := (Complex.continuous_exp.tendsto _).comp hact.neg
    rw [neg_zero, Complex.exp_zero] at this
    exact this
  refine hexp.congr' ?_
  filter_upwards [hsm] with i hi
  unfold SDat.wgt
  have h1 : ∏ q, ∑ T, x.X q T (r i • z) ω = 1 := Finset.prod_eq_one fun q _ => by
    have : ∀ T, x.X q T (r i • z) ω = if T = ∅ then 1 else 0 := fun T => hx.X_one q T _ ω fun u _ => hi u
    simp [this]
  rw [h1, one_mul]

/-- **the limit of large mass.** -/
theorem large_mass {s : Sys Q} (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (hP0 : 0 < P₀)
    (hPP : P₀ ≤ P) (ω : s.Om) :
    Filter.Tendsto (fun t : ℝ => (((1 + t) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * x.Z t ω) Filter.atTop (nhds (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ)) := by
  obtain ⟨B, hB0, hB⟩ := wgt_bound x hx (hP0.le.trans hPP)
  set r : ℝ → ℝ := fun t => (Real.sqrt (1 + t))⁻¹ with hr
  have hr0 : Filter.Tendsto r Filter.atTop (nhds 0) :=
    (Real.tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)).inv_tendsto_atTop
  have e1 : ∀ t : ℝ, 1 ≤ t → ∫ z : L → ℝ, x.wgt t (r t • z) ω = (((1 + t) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * x.Z t ω := fun t ht => by
    have hs : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
    have h1 := Measure.integral_comp_smul (volume : Measure (L → ℝ)) (fun y : L → ℝ => x.wgt t y ω) (r t)
    have h3 : |((r t) ^ Fintype.card L)⁻¹| = (1 + t) ^ ((Fintype.card L : ℝ) / 2) := by
      rw [abs_of_pos (by simp only [hr]; positivity)]
      simp only [hr]
      rw [inv_pow, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    rw [Module.finrank_fintype_fun_eq_card, h3, Complex.real_smul] at h1
    exact h1
  have e2 : (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) = ∫ z : L → ℝ, ((Real.exp (-(1 / 2 * (z ⬝ᵥ z))) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, gauss_total]
  rw [e2]
  have hrt : ∀ t : ℝ, 1 ≤ t → ∀ z : L → ℝ, t / 2 * ((r t • z) ⬝ᵥ (r t • z)) = t / (1 + t) * (1 / 2 * (z ⬝ᵥ z)) := fun t ht z => by
    have h2 : r t * r t = (1 + t)⁻¹ := by simp only [hr]; rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc (r t), h2]; ring
  refine Filter.Tendsto.congr' (f₁ := fun t : ℝ => ∫ z : L → ℝ, x.wgt t (r t • z) ω) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht using e1 t ht
  refine tendsto_integral_filter_of_dominated_convergence (fun z => B * Real.exp (-(1 / 4 * (z ⬝ᵥ z)))) ?_ ?_ (gauss_quarter.const_mul B) ?_
  · exact Filter.Eventually.of_forall fun t => ((wgt_meas x hx t ω).comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    refine Filter.Eventually.of_forall fun z => ?_
    rw [wgt_mass, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hrt t ht]
    refine mul_le_mul ((hB 0 le_rfl _ ω).trans (by split_ifs <;> [exact le_rfl; exact hB0])) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hB0
    have h1 : 1 / 2 ≤ t / (1 + t) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 / 2 * (z ⬝ᵥ z) from mul_nonneg (by norm_num) (dot_self_nonneg z))
    linarith
  · refine Filter.Eventually.of_forall fun z => ?_
    have h1 := wgt_one x hx hP0 hPP ω z Filter.atTop r hr0
    have h2 : Filter.Tendsto (fun t : ℝ => t / (1 + t)) Filter.atTop (nhds 1) := by
      have h3 : Filter.Tendsto (fun t : ℝ => 1 - (1 + t)⁻¹) Filter.atTop (nhds (1 - 0)) :=
        ((Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id).inv_tendsto_atTop).const_sub 1
      rw [sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have : (1 + t) ≠ 0 := by linarith
      field_simp; ring
    have h3 : Filter.Tendsto (fun t : ℝ => ((Real.exp (-(t / (1 + t) * (1 / 2 * (z ⬝ᵥ z)))) : ℝ) : ℂ)) Filter.atTop
        (nhds ((Real.exp (-(1 * (1 / 2 * (z ⬝ᵥ z)))) : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).tendsto _).comp (h2.mul_const _)
    have h4 := h1.mul h3
    rw [one_mul, one_mul] at h4
    refine h4.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [wgt_mass x t, hrt t ht]

end

end StepP
end PaperLean

/-! Part P: the integral is the exponential of the sum of the densities -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the numerator -/
def Mq {s : Sys Q} (x : SDat s L) (cb : L → Q) (q : Q) (t : ℝ) (ω : s.Om) : ℂ := ∫ y : L → ℝ, ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ) * x.wgt t y ω

theorem sum_labs (cb : L → Q) (f : L → ℝ) : ∑ q, ∑ u ∈ labs cb {q}, f u = ∑ u, f u := by
  have e : ∀ q, labs cb {q} = univ.filter fun u => cb u = q := fun q => by ext u; simp [labs]
  simp only [e]
  exact Finset.sum_fiberwise univ cb f

theorem sum_card (cb : L → Q) : ∑ q, ((labs cb {q}).card : ℝ) = Fintype.card L := by
  have := sum_labs cb fun _ => (1 : ℝ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
  exact this

theorem Sq_bound {cb : L → Q} {P B : ℝ} (hB : 0 ≤ B) (q : Q) {W : (L → ℝ) → ℂ} (hWb : ∀ y, ‖W y‖ ≤ if ∀ u, |y u| ≤ P then B else 0) (y : L → ℝ) :
    ‖((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ) * W y‖ ≤ if ∀ u, |y u| ≤ P then Fintype.card L * P ^ 2 * B else 0 := by
  have h1 := hWb y
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  split_ifs with hb
  · rw [ite_eq_left hb] at h1
    refine mul_le_mul ?_ h1 (norm_nonneg _) (by positivity)
    refine le_trans ?_ (sq_box hb)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => sq_nonneg _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun u _ => by rw [sq]
  · rw [ite_eq_right hb] at h1
    rw [norm_le_zero_iff.1 h1, norm_zero, mul_zero]

section One

variable {s : Sys Q} (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε)

include hx

theorem Sq_meas (q : Q) (t : ℝ) (ω : s.Om) : Measurable fun y : L → ℝ => ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ) * x.wgt t y ω :=
  (Complex.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).mul (wgt_meas x hx t ω)

theorem wgt_int (hP : 0 ≤ P) {t : ℝ} (ht : 0 ≤ t) (ω : s.Om) : Integrable fun y => x.wgt t y ω := by
  obtain ⟨B, hB0, hB⟩ := wgt_bound x hx hP
  exact (box_int B).mono' (wgt_meas x hx t ω).aestronglyMeasurable (Filter.Eventually.of_forall fun y => hB t ht y ω)

theorem Z_deriv (hP : 0 ≤ P) (t : ℝ) (ω : s.Om) : HasDerivAt (fun t => x.Z t ω) (-(1 / 2) * ∫ y : L → ℝ, ((y ⬝ᵥ y : ℝ) : ℂ) * x.wgt t y ω) t := by
  obtain ⟨B, hB0, hB⟩ := wgt_bound x hx hP
  have h := mass_deriv (fun y => x.wgt 0 y ω) (wgt_meas x hx 0 ω) (fun y => hB 0 le_rfl y ω) t
  simp only [← wgt_mass] at h
  exact h

theorem Mq_cont (hP : 0 ≤ P) (q : Q) (ω : s.Om) : Continuous fun t => Mq x cb q t ω := by
  obtain ⟨B, hB0, hB⟩ := wgt_bound x hx hP
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h := mass_deriv (fun y => ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ) * x.wgt 0 y ω) (Sq_meas x hx q 0 ω) (Sq_bound (cb := cb) hB0 q fun y => hB 0 le_rfl y ω) t
  simp only [mul_assoc, ← wgt_mass] at h
  exact h.continuousAt

theorem Mq_sum (hP : 0 ≤ P) {t : ℝ} (ht : 0 ≤ t) (ω : s.Om) : ∑ q, Mq x cb q t ω = ∫ y : L → ℝ, ((y ⬝ᵥ y : ℝ) : ℂ) * x.wgt t y ω := by
  obtain ⟨B, hB0, hB⟩ := wgt_bound x hx hP
  unfold Mq
  rw [← integral_finsetSum _ fun q _ => (box_int _).mono' (Sq_meas x hx q t ω).aestronglyMeasurable
    (Filter.Eventually.of_forall (Sq_bound (cb := cb) hB0 q fun y => hB t ht y ω))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_labs]
  congr 2
  exact Finset.sum_congr rfl fun u _ => by rw [sq]

theorem sq_cont (hP : 0 ≤ P) (ω : s.Om) (hZ : ∀ t : ℝ, 0 ≤ t → x.Z t ω ≠ 0) (q : Q) : ContinuousOn (fun t => x.sq cb q t ω) (Set.Ici 0) := by
  have h1 : Continuous fun t => x.Z t ω := continuous_iff_continuousAt.2 fun t => (Z_deriv x hx hP t ω).continuousAt
  exact (Mq_cont x hx hP q ω).continuousOn.div h1.continuousOn fun t ht => hZ t ht

theorem inte_cont (hP : 0 ≤ P) (ω : s.Om) (hZ : ∀ t : ℝ, 0 ≤ t → x.Z t ω ≠ 0) (q : Q) :
    ContinuousOn (fun t : ℝ => ((((labs cb {q}).card : ℝ) / (1 + t) : ℝ) : ℂ) - x.sq cb q t ω) (Set.Ici 0) := by
  refine ContinuousOn.sub (Complex.continuous_ofReal.comp_continuousOn ?_) (sq_cont x hx hP ω hZ q)
  exact continuousOn_const.div (by fun_prop) fun t ht => by have : (0 : ℝ) ≤ t := ht; linarith

/-- **the formula.** -/
theorem formula (hP0 : 0 < P₀) (hPP : P₀ ≤ P) (ω : s.Om) (hZ : ∀ t : ℝ, 0 ≤ t → x.Z t ω ≠ 0)
    (hi : ∀ q, IntegrableOn (fun t : ℝ => ((((labs cb {q}).card : ℝ) / (1 + t) : ℝ) : ℂ) - x.sq cb q t ω) (Set.Ioi 0)) :
    x.Z 0 ω = (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-∑ q, x.dens cb q ω) := by
  have hP : 0 ≤ P := hP0.le.trans hPP
  set N : ℝ := (Fintype.card L : ℝ) with hN
  set g : ℝ → ℂ := fun t => ∑ q, 1 / 2 * ((((((labs cb {q}).card : ℝ) / (1 + t) : ℝ) : ℂ)) - x.sq cb q t ω) with hg
  have hgc : ContinuousOn g (Set.Ici 0) := continuousOn_finset_sum _ fun q _ => continuousOn_const.mul (inte_cont x hx hP ω hZ q)
  have hgi : IntegrableOn g (Set.Ioi 0) := integrable_finsetSum _ fun q _ => (hi q).const_mul _
  have hgd : ∫ t in Set.Ioi (0 : ℝ), g t = ∑ q, x.dens cb q ω := by
    simp only [hg]
    rw [integral_finsetSum _ fun q _ => (hi q).const_mul _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul]; rfl
  have hgv : ∀ t : ℝ, 0 ≤ t → g t = 1 / 2 * (((N / (1 + t) : ℝ) : ℂ) - (∫ y : L → ℝ, ((y ⬝ᵥ y : ℝ) : ℂ) * x.wgt t y ω) / x.Z t ω) := fun t ht => by
    simp only [hg]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Mq_sum x hx hP ht ω, Finset.sum_div]
    congr 2
    rw [hN, ← sum_card cb, Finset.sum_div]; push_cast; rfl
  -- a continuous extension
  set g' : ℝ → ℂ := fun t => g (max t 0) with hg'
  have hgc' : Continuous g' := hgc.comp_continuous (by fun_prop) fun t => Set.mem_Ici.2 (le_max_right t 0)
  have hgg : ∀ t, 0 ≤ t → g' t = g t := fun t ht => by simp only [hg']; rw [max_eq_left ht]
  set Φ : ℝ → ℂ := fun t => (((1 + t) ^ (N / 2) : ℝ) : ℂ) * x.Z t ω with hΦ
  set G : ℝ → ℂ := fun t => Φ t * Complex.exp (-∫ τ in (0 : ℝ)..t, g' τ) with hG
  have hΦd : ∀ t, 0 ≤ t → HasDerivAt Φ (Φ t * g t) t := fun t ht => by
    have h1t : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ (N / 2)) (N / 2 * (1 + t) ^ (N / 2 - 1)) t := by
      have := ((hasDerivAt_id t).const_add 1).rpow_const (p := N / 2) (Or.inl h1t.ne')
      refine this.congr_deriv ?_
      simp
    refine (h1.ofReal_comp.mul (Z_deriv x hx hP t ω)).congr_deriv ?_
    rw [hgv t ht]
    have h2 : (1 + t) ^ (N / 2 - 1) = (1 + t) ^ (N / 2) / (1 + t) := by rw [Real.rpow_sub h1t, Real.rpow_one]
    rw [h2]
    have hZt := hZ t ht
    have h3 : ((1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    simp only [hΦ]
    push_cast at h3 ⊢
    field_simp
    ring
  have hGd : ∀ t, 0 ≤ t → HasDerivAt G 0 t := fun t ht => by
    have h1 : HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, g' τ) (g' t) t := intervalIntegral.integral_hasDerivAt_right (hgc'.intervalIntegrable _ _)
      (hgc'.stronglyMeasurableAtFilter _ _) hgc'.continuousAt
    refine ((hΦd t ht).mul (h1.neg.cexp)).congr_deriv ?_
    rw [hgg t ht]; ring
  have hGc : ∀ T : ℝ, 0 ≤ T → G T = G 0 := fun T hT =>
    constant_of_has_deriv_right_zero (a := 0) (b := T) (fun t ht => (hGd t ht.1).continuousAt.continuousWithinAt) (fun t ht => (hGd t ht.1).hasDerivWithinAt) T
      (Set.right_mem_Icc.2 hT)
  have hG0 : G 0 = x.Z 0 ω := by simp [hG, hΦ]
  have hlim : Filter.Tendsto G Filter.atTop (nhds ((((2 * Real.pi) ^ (N / 2) : ℝ) : ℂ) * Complex.exp (-∑ q, x.dens cb q ω))) := by
    refine (large_mass x hx hP0 hPP ω).mul ((Complex.continuous_exp.tendsto _).comp (Filter.Tendsto.neg ?_))
    rw [← hgd]
    refine (intervalIntegral_tendsto_integral_Ioi 0 hgi Filter.tendsto_id).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [id, Set.uIcc_of_le hT] at ht
    exact (hgg t ht.1).symm
  refine tendsto_nhds_unique (f := G) (l := Filter.atTop) ?_ hlim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  rw [hGc T hT, hG0]

end One

end

end StepP
end PaperLean

/-! Part Q: continuity and holomorphy along a curve of parameters; the covariance of the densities -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

/-- the integral of a bounded family of holomorphic functions is holomorphic. -/
theorem holo_int {α : Type} [MeasurableSpace α] (μ : Measure α) (U : Set ℂ) (hU : IsOpen U) (G : ℂ → α → ℂ) (b : α → ℝ) (hb : Integrable b μ)
    (hm : ∀ r ∈ U, AEStronglyMeasurable (G r) μ) (hG : ∀ r ∈ U, ∀ᵐ a ∂μ, ‖G r a‖ ≤ b a) (hd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun r => G r a) U)
    (hG' : ∀ᵐ a ∂μ, ∀ r ∈ U, ‖G r a‖ ≤ b a) :
    DifferentiableOn ℂ (fun r => ∫ a, G r a ∂μ) U := by
  intro r₀ hr₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU r₀ hr₀
  have hsub : ∀ r ∈ Metric.ball r₀ (ρ / 2), Metric.closedBall r (ρ / 4) ⊆ U := fun r hr z hz => hball (by
    rw [Metric.mem_ball] at hr ⊢
    rw [Metric.mem_closedBall] at hz
    linarith [dist_triangle z r r₀])
  have hin : ∀ r ∈ Metric.ball r₀ (ρ / 2), r ∈ U := fun r hr => hsub r hr (Metric.mem_closedBall_self (by positivity))
  -- the derivative is measurable
  have hdm : AEStronglyMeasurable (fun a => deriv (fun r => G r a) r₀) μ := by
    have hseq : ∀ᶠ n : ℕ in Filter.atTop, r₀ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ U := by
      have h1 : Filter.Tendsto (fun n : ℕ => r₀ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (nhds (r₀ + ((0 : ℝ) : ℂ))) :=
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [Complex.ofReal_zero, add_zero] at h1
      exact h1.eventually (hU.mem_nhds hr₀)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hseq
    refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop) (f := fun (n : ℕ) a =>
      (((1 / (((n + n₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ))⁻¹ * (G (r₀ + ((1 / (((n + n₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ)) a - G r₀ a)) (fun n => ?_) ?_
    · exact ((hm _ (hn₀ _ (Nat.le_add_left _ _))).sub (hm r₀ hr₀)).const_mul _
    · filter_upwards [hd] with a ha
      have h1 : HasDerivAt (fun r => G r a) (deriv (fun r => G r a) r₀) r₀ := (ha.differentiableAt (hU.mem_nhds hr₀)).hasDerivAt
      have h2 := h1.tendsto_slope_zero
      have h3 : Filter.Tendsto (fun n : ℕ => ((1 / (((n + n₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
        · have h4 := (Complex.continuous_ofReal.tendsto 0).comp ((Filter.tendsto_add_atTop_iff_nat n₀).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          rw [Complex.ofReal_zero] at h4
          exact h4
        · show ((1 / (((n + n₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ) ≠ 0
          have : (1 / (((n + n₀ : ℕ) : ℝ) + 1) : ℝ) ≠ 0 := by positivity
          exact_mod_cast this
      have h5 := h2.comp h3
      refine h5.congr fun n => ?_
      simp only [Function.comp_apply, smul_eq_mul]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ) (x₀ := r₀) (s := Metric.ball r₀ (ρ / 2)) (F := G)
    (F' := fun r a => deriv (fun r => G r a) r) (bound := fun a => b a / (ρ / 4)) (Metric.ball_mem_nhds r₀ (by positivity))
    (by filter_upwards [hU.mem_nhds hr₀] with r hr using hm r hr) (hb.mono' (hm r₀ hr₀) (hG r₀ hr₀)) hdm
    (by
      filter_upwards [hd, hG'] with a ha hb' r hr
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun z hz => hb' z (hsub r hr (Metric.sphere_subset_closedBall hz))
      exact (ha.mono (hsub r hr)).diffContOnCl_ball subset_rfl)
    (hb.div_const _)
    (by
      filter_upwards [hd] with a ha r hr
      exact (ha.differentiableAt (hU.mem_nhds (hin r hr))).hasDerivAt)
  exact key.2.differentiableAt.differentiableWithinAt

end

end StepP
end PaperLean

/-! Part R: the theorem on the integral of one step -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

/-- the bound of the integrand at the mass `t`. -/
def bdt (K : ℝ) (t : ℝ) : ℝ := K * (1 + t) ^ (-(5 / 4 : ℝ))

theorem bdt_int (K : ℝ) : IntegrableOn (bdt K) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) (Set.Ioi 1) := integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have h2 : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(5 / 4 : ℝ))) (Set.Ioi 0) := by
    have h3 := ((measurePreserving_add_left (volume : Measure ℝ) 1).integrableOn_comp_preimage (measurableEmbedding_addLeft (1 : ℝ))).2 h1
    have e : (fun t : ℝ => 1 + t) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by ext t; simp
    rw [e] at h3
    exact h3
  exact h2.const_mul K

theorem bdt_anti {K : ℝ} (hK : 0 ≤ K) : AntitoneOn (bdt K) (Set.Ici 0) := fun a ha b _ hab => by
  have h0 : (0 : ℝ) ≤ a := ha
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) hK

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the integrand of the density -/
def itg {s : Sys Q} (x : SDat s L) (cb : L → Q) (q : Q) (t : ℝ) (ω : s.Om) : ℂ := ((((labs cb {q}).card : ℝ) / (1 + t) : ℝ) : ℂ) - x.sq cb q t ω

/-- from the bound in the scaled variable to the bound of the integrand -/
theorem nb_itg {s : Sys Q} (x : SDat s L) (cb : L → Q) (q : Q) {t w K : ℝ} (ht : 0 ≤ t) (hw : 1 ≤ w) (hwt : w = (1 + t) ^ (1 / 4 : ℝ)) (hw4 : w ^ 4 = 1 + t)
    (hP : (Bt x.H t).PosDef)
    (hZ : ∀ ω, gE (Ct x.H t) (fun y => SI x (w ^ 2)⁻¹ y ω) ≠ 0)
    (hN : s.NB q (fun ω => gE (Ct x.H t) (fun y => Sq cb q y * SI x (w ^ 2)⁻¹ y ω) / gE (Ct x.H t) (fun y => SI x (w ^ 2)⁻¹ y ω) - ((labs cb {q}).card : ℂ)) (K / w)) :
    (∀ ω, x.Z t ω ≠ 0) ∧ s.NB q (itg x cb q t) (bdt K t) := by
  have h1t : 0 < 1 + t := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨k, hk, hk1, hk2⟩ := scale x cb hP hw0 hw4
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun ω => by rw [hk1]; exact mul_ne_zero hkc (hZ ω), ?_⟩
  refine ((hN.const_mul (((-(1 + t)⁻¹ : ℝ)) : ℂ)).congr fun ω => ?_).mono (le_of_eq ?_)
  · unfold itg SDat.sq
    rw [hk2, hk1]
    have hz := hZ ω
    have h2 : ((1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    push_cast at h2 ⊢
    field_simp
    ring
  · rw [Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1t), bdt]
    have h3 : (1 + t) ^ (-(5 / 4 : ℝ)) = (1 + t)⁻¹ * w⁻¹ := by
      rw [hwt, ← Real.rpow_neg_one, ← Real.rpow_neg h1t.le, ← Real.rpow_add h1t]; congr 1; norm_num
    rw [h3]; ring

section Curve

variable {s : Sys Q} (x : SDat s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε)

include hx

theorem curve_cont (hP : 0 ≤ P) (hZ : ∀ t : ℝ, 0 ≤ t → ∀ ω, x.Z t ω ≠ 0) (q : Q) {b : ℝ → ℝ} (hb : IntegrableOn b (Set.Ioi 0))
    (hB : ∀ t : ℝ, 0 ≤ t → ∀ ω, ‖itg x cb q t ω‖ ≤ b t) (S : Set ℝ) (om : ℝ → s.Om) (hc : ∀ t : ℝ, 0 ≤ t → ∀ y, ContinuousOn (fun r => x.wgt t y (om r)) S) :
    ContinuousOn (fun r => x.dens cb q (om r)) S := by
  obtain ⟨B, hB0, hBd⟩ := wgt_bound x hx hP
  have h1 : ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun r => x.Z t (om r)) S := fun t ht =>
    continuousOn_of_dominated (fun r _ => (wgt_meas x hx t (om r)).aestronglyMeasurable) (fun r _ => Filter.Eventually.of_forall fun y => hBd t ht y (om r))
      (box_int B) (Filter.Eventually.of_forall fun y => hc t ht y)
  have h2 : ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun r => Mq x cb q t (om r)) S := fun t ht =>
    continuousOn_of_dominated (fun r _ => (Sq_meas x hx q t (om r)).aestronglyMeasurable)
      (fun r _ => Filter.Eventually.of_forall (Sq_bound (cb := cb) hB0 q fun y => hBd t ht y (om r))) (box_int _)
      (Filter.Eventually.of_forall fun y => continuousOn_const.mul (hc t ht y))
  have h3 : ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun r => itg x cb q t (om r)) S := fun t ht =>
    continuousOn_const.sub ((h2 t ht).div (h1 t ht) fun r _ => hZ t ht (om r))
  refine continuousOn_const.mul (continuousOn_of_dominated (F := fun r t => itg x cb q t (om r)) (bound := b) (fun r _ => ?_) (fun r _ => ?_) hb ?_)
  · exact ((inte_cont x hx hP (om r) (fun t ht => hZ t ht _) q).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => hB t (le_of_lt ht) _)
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => h3 t (le_of_lt ht))

theorem curve_holo (hP : 0 ≤ P) (hZ : ∀ t : ℝ, 0 ≤ t → ∀ ω, x.Z t ω ≠ 0) (q : Q) {b : ℝ → ℝ} (hb : IntegrableOn b (Set.Ioi 0))
    (hB : ∀ t : ℝ, 0 ≤ t → ∀ ω, ‖itg x cb q t ω‖ ≤ b t) (U : Set ℂ) (om : ℂ → s.Om) (hU : IsOpen U)
    (hc : ∀ t : ℝ, 0 ≤ t → ∀ y, DifferentiableOn ℂ (fun r => x.wgt t y (om r)) U) :
    DifferentiableOn ℂ (fun r => x.dens cb q (om r)) U := by
  obtain ⟨B, hB0, hBd⟩ := wgt_bound x hx hP
  have h1 : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun r => x.Z t (om r)) U := fun t ht =>
    holo_int volume U hU (fun r y => x.wgt t y (om r)) _ (box_int B) (fun r _ => (wgt_meas x hx t (om r)).aestronglyMeasurable)
      (fun r _ => Filter.Eventually.of_forall fun y => hBd t ht y (om r)) (Filter.Eventually.of_forall fun y => hc t ht y)
      (Filter.Eventually.of_forall fun y r _ => hBd t ht y (om r))
  have h2 : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun r => Mq x cb q t (om r)) U := fun t ht =>
    holo_int volume U hU (fun r (y : L → ℝ) => ((∑ u ∈ labs cb {q}, y u ^ 2 : ℝ) : ℂ) * x.wgt t y (om r)) _ (box_int (Fintype.card L * P ^ 2 * B))
      (fun r _ => (Sq_meas x hx q t (om r)).aestronglyMeasurable)
      (fun r _ => Filter.Eventually.of_forall (Sq_bound (cb := cb) hB0 q fun y => hBd t ht y (om r)))
      (Filter.Eventually.of_forall fun y => (hc t ht y).const_mul _)
      (Filter.Eventually.of_forall fun y r _ => Sq_bound (cb := cb) hB0 q (fun y => hBd t ht y (om r)) y)
  have h3 : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun r => itg x cb q t (om r)) U := fun t ht =>
    ((h2 t ht).fun_div (h1 t ht) fun r _ => hZ t ht (om r)).const_sub _
  refine (holo_int (volume.restrict (Set.Ioi 0)) U hU (fun r t => itg x cb q t (om r)) b hb (fun r _ => ?_) (fun r _ => ?_) ?_ ?_).const_mul _
  · exact ((inte_cont x hx hP (om r) (fun t ht => hZ t ht _) q).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => hB t (le_of_lt ht) _)
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => h3 t (le_of_lt ht))
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht r _ => hB t (le_of_lt ht) _)

end Curve

/-- the choice of the size of the perturbation. -/
theorem choose_eps (a b e : ℝ) (n₀ : ℕ) {κ' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < e) (hκ : 0 < κ') : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
    ε ≤ 1 ∧ 2 * n₀ * ε ≤ 1 ∧ 12 * n₀ * ε ≤ e ∧ Real.sqrt ε * a ≤ κ' ∧ Real.sqrt ε * b ≤ e := by
  have hn : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  set δ : ℝ := min 1 (min (κ' / (a + 1)) (e / (b + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨min (δ ^ 2) (min (1 / (2 * n₀ + 1)) (e / (12 * n₀ + 1))), lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun ε hε0 hε => ?_⟩
  have h1 : ε ≤ δ ^ 2 := hε.trans (min_le_left _ _)
  have h2 : ε ≤ 1 / (2 * n₀ + 1) := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ε ≤ e / (12 * n₀ + 1) := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4 : Real.sqrt ε ≤ δ := Real.sqrt_le_iff.2 ⟨hδ0.le, h1⟩
  have h5 : δ ≤ 1 := min_le_left _ _
  have h6 : δ ≤ κ' / (a + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have h7 : δ ≤ e / (b + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2 h3 h6 h7
  have hs := Real.sqrt_nonneg ε
  refine ⟨h1.trans (pow_le_one₀ hδ0.le h5), by nlinarith, by nlinarith, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right h4 ha).trans ?_; nlinarith
  · refine (mul_le_mul_of_nonneg_right h4 hb).trans ?_; nlinarith

end

end StepP

theorem stepIntegralW : StepIntegralW := by
  intro cH CH ν₀ n₀ hcH hcH1 hCH hν₀
  obtain ⟨ν₁, hν₁, hcov⟩ := StepP.cov_class cH CH ν₀ n₀ hcH hcH1 hCH hν₀
  refine ⟨ν₁, hν₁, fun A₀ γ hA hγ h8 => ?_⟩
  obtain ⟨κ₀, e1, C1, hκ₀, he1, hC1, hOP⟩ := StepP.op_at (onePoint truncBound truncLinear) CH⁻¹ cH⁻¹ (2 / cH) ν₁ A₀ γ n₀ (by positivity)
    (inv_anti₀ hcH (hcH1.trans hCH)) (by positivity) hν₁ hA hγ.le h8
  have hκ' : 0 < cH / 16 := by positivity
  have hS3 := TrP.Ssh_nonneg (3 * γ)
  have hS1 := TrP.Ssh_nonneg γ
  obtain ⟨ε₀, hε₀, hch⟩ := StepP.choose_eps (2 * (n₀ * TrP.Ssh (3 * γ))) (2 * (n₀ * (2 ^ (n₀ * 2) * Real.exp (κ₀ * 2) * (n₀ * TrP.Ssh γ)))) (e1 / 3) n₀ (κ' := cH / 16)
    (by positivity) (by positivity) (by positivity) hκ'
  set K : ℝ := StepP.K5 cH CH κ₀ e1 C1 n₀ with hK
  have hK0 : 0 ≤ K := by rw [hK]; unfold StepP.K5; positivity
  set I : ℝ := ∫ t in Set.Ioi (0 : ℝ), StepP.bdt K t with hI
  have hb0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ StepP.bdt K t := fun t ht => mul_nonneg hK0 (Real.rpow_nonneg (by linarith) _)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht => hb0 t (le_of_lt ht)
  set Pm : ℝ := max 1 (max (2 / (cH / 16)) (4 / (cH / 16) * (2 ^ n₀ * Real.exp κ₀) / (e1 / 3))) with hPm
  refine ⟨κ₀ + n₀ + 1, ε₀, Pm, 1 / 2 * (StepP.bdt K 0 + I) + 1, by positivity, hε₀, lt_of_lt_of_le one_pos (le_max_left _ _), by
    have := hb0 0 le_rfl; positivity, ?_⟩
  intro Q L _ _ d cb hd hn₀ s hs x P₀ P ε hP₀ hPP hε0 hε hx
  have hP1 : 1 ≤ P₀ := (le_max_left _ _).trans hP₀
  have hP00 : 0 < P₀ := by linarith
  have hP2 : 2 / (cH / 16) ≤ P₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hP₀
  have hP3 : 4 / (cH / 16 * P₀) * (2 ^ n₀ * Real.exp κ₀) ≤ e1 / 3 := by
    have h1 : 4 / (cH / 16) * (2 ^ n₀ * Real.exp κ₀) / (e1 / 3) ≤ P₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hP₀
    rw [div_le_iff₀ (by positivity)] at h1
    rw [← div_div, div_mul_eq_mul_div, div_le_iff₀ hP00]
    linarith
  have hP : 0 ≤ P := hP00.le.trans hPP
  obtain ⟨hε1, hε2, hε3, hε4, hε5⟩ := hch ε hε0 hε
  by_cases hne : Nonempty s.Om
  swap
  · have : IsEmpty s.Om := not_nonempty_iff.1 hne
    refine ⟨fun t _ ω => isEmptyElim ω, fun q ω => isEmptyElim ω, fun ω => isEmptyElim ω, fun q => ?_, fun q S om _ => isEmptyElim (om 0), fun q U om _ _ => isEmptyElim (om 0)⟩
    refine ⟨fun _ _ => 0, fun _ => 0, fun T => ⟨le_rfl, fun _ _ _ => rfl⟩, fun T ω => isEmptyElim ω, fun ω => isEmptyElim ω, ?_⟩
    have := hb0 0 le_rfl
    simp only [mul_zero, Finset.sum_const_zero]
    positivity
  have hcov' : ∀ t : ℝ, 0 ≤ t → CovClass d cb (StepP.Ct x.H t) CH⁻¹ cH⁻¹ (2 / cH) ν₁ :=
    hcov Q L d cb hd (fun q => (hn₀ q).1) x.H hx.symm hx.floor hx.ceil hx.decay
  -- the bound at every mass
  have hall : ∀ t : ℝ, 0 ≤ t → (∀ ω, x.Z t ω ≠ 0) ∧ ∀ q, s.NB q (StepP.itg x cb q t) (StepP.bdt K t) := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    set w : ℝ := (1 + t) ^ (1 / 4 : ℝ) with hw
    have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
    have hw4 : w ^ 4 = 1 + t := by rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h1t.le]; norm_num
    obtain ⟨h1, h2⟩ := StepP.bound_t x hd hn₀ hs hcH hcH1 hCH hγ hcov' hOP hκ₀ he1 hC1 hx hε0 hε1 hε2 hε3 hε4 hε5 hP1 hP2 hP3 hPP ht hw1 hw4
    have hPD : (StepP.Bt x.H t).PosDef := TrP.pd_of_floor (StepP.Bt_symm hx.symm t) (a := (cH + t) / (1 + t)) (by positivity) (StepP.Bt_floor hx.floor ht)
    constructor
    · intro ω
      by_cases hQ : Nonempty Q
      · exact (StepP.nb_itg x cb hQ.some ht hw1 hw hw4 hPD h1 (h2 hQ.some)).1 ω
      · obtain ⟨k, hk, hk1, -⟩ := StepP.scale x cb hPD (by linarith) hw4
        rw [hk1]; exact mul_ne_zero (by exact_mod_cast hk.ne') (h1 ω)
    · exact fun q => (StepP.nb_itg x cb q ht hw1 hw hw4 hPD h1 (h2 q)).2
  have hZ : ∀ t : ℝ, 0 ≤ t → ∀ ω, x.Z t ω ≠ 0 := fun t ht => (hall t ht).1
  have hint := fun q => StepP.nb_int (q := q) (StepP.itg x cb q) (StepP.bdt K) hb0 (StepP.bdt_anti hK0) (StepP.bdt_int K) (fun t ht => (hall t ht).2 q)
    fun ω => StepP.inte_cont x hx hP ω (fun t ht => hZ t ht ω) q
  have hbn : ∀ q (t : ℝ), 0 ≤ t → ∀ ω, ‖StepP.itg x cb q t ω‖ ≤ StepP.bdt K t := fun q t ht ω => ((hall t ht).2 q).norm_le ω
  refine ⟨fun t ht ω => ⟨StepP.wgt_int x hx hP ht ω, hZ t ht ω⟩, fun q ω => (hint q).1 ω, fun ω => ?_, fun q => ?_, fun q S om hc => ?_, fun q U om hU hc => ?_⟩
  · exact StepP.formula x hx hP00 hPP ω (fun t ht => hZ t ht ω) fun q => (hint q).1 ω
  · refine (((hint q).2.const_mul (1 / 2 : ℂ)).congr fun ω => rfl).mono ?_
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [e]; linarith
  · exact StepP.curve_cont x hx hP hZ q (StepP.bdt_int K) (hbn q) S om hc
  · exact StepP.curve_holo x hx hP hZ q (StepP.bdt_int K) (hbn q) U om hU hc

end PaperLean

/-! Part S: the densities are canonical -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StepP

noncomputable section

/-- a linear map that preserves the Euclidean norm preserves the Lebesgue measure. -/
theorem iso_int {L L' : Type} [Fintype L] [Fintype L'] (R : (L → ℝ) ≃ₗ[ℝ] (L' → ℝ)) (hR : ∀ y, R y ⬝ᵥ R y = y ⬝ᵥ y) (F : (L' → ℝ) → ℂ) :
    ∫ y : L' → ℝ, F y = ∫ y : L → ℝ, F (R y) := by
  let e : EuclideanSpace ℝ L ≃ₗ[ℝ] EuclideanSpace ℝ L' := ((WithLp.linearEquiv 2 ℝ (L → ℝ)).trans R).trans (WithLp.linearEquiv 2 ℝ (L' → ℝ)).symm
  have hn : ∀ y : EuclideanSpace ℝ L, ‖e y‖ = ‖y‖ := fun y => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have h := hR y.ofLp
    simp only [dotProduct, ← sq] at h
    simp only [Real.norm_eq_abs, sq_abs]
    exact h
  let e' : EuclideanSpace ℝ L ≃ₗᵢ[ℝ] EuclideanSpace ℝ L' := ⟨e, hn⟩
  have h1 : MeasurePreserving (R : (L → ℝ) → (L' → ℝ)) volume volume :=
    ((PiLp.volume_preserving_ofLp L').comp e'.measurePreserving).comp (PiLp.volume_preserving_toLp L)
  have h2 : MeasurableEmbedding (R : (L → ℝ) → (L' → ℝ)) := R.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  exact (h1.integral_comp h2 F).symm

end

end StepP

theorem densCov : DensCov := by
  intro Q L Q' L' _ _ _ _ cb cb' s s' x x' ω ω' R q q' hR hS hc hw
  have hwt : ∀ t y, x'.wgt t (R y) ω' = x.wgt t y ω := fun t y => by rw [StepP.wgt_mass x', StepP.wgt_mass x, hw, hR]
  have hsq : ∀ t, x'.sq cb' q' t ω' = x.sq cb q t ω := fun t => by
    unfold SDat.sq SDat.Z
    rw [StepP.iso_int R hR, StepP.iso_int R hR]
    simp only [hwt, hS]
  unfold SDat.dens
  simp only [hsq, hc]

end PaperLean

#print axioms PaperLean.stepIntegralW
#print axioms PaperLean.densCov
