import PaperCnvA
import PaperCnvC
import PaperInterProof
import PaperVacZProof
import PaperLastA
import PaperAsm

/-!
# Convergence (`ConvT`), part D: one component, the theorem
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace CvP

open NewLeanP5 ShipGas KeP

section Zero

variable {R : ℕ} [NeZero R] {K : Comps R}

/-- `g(J, A)` vanishes if the labels vanish over a cube of `A`. -/
theorem gg_zero (L : Local K) (J : Finset K.C) (A : Finset (Cube R)) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) (h : ∃ z ∈ A, ∀ u ∈ lab {z}, x u = 0) : Sec6.gg L J A x w = 0 := by
  obtain ⟨z, hz, hx⟩ := h
  rw [Sec6.gg_eq]
  have h1 : ∀ K' : Finset K.C, Sec6.alt A (fun A' => L.tot K' (onC (K.WW K' ∪ A') x) w) = 0 := fun K' => by
    have h0 : ∀ B : Finset (Cube R), onC (K.WW K' ∪ insert z B) x = onC (K.WW K' ∪ B) x := by
      intro B
      funext u
      unfold onC
      by_cases hu : own u = z
      · have h1 : x u = 0 := hx u (by simp [lab, hu])
        simp [h1]
      · simp [Finset.mem_union, Finset.mem_insert, hu]
    rw [← Finset.insert_erase hz, Sec6.alt_insert (Finset.notMem_erase z A), Sec6.alt_congr (g := fun A' => L.tot K' (onC (K.WW K' ∪ A') x) w), sub_self]
    intro B _
    show L.tot K' (onC (K.WW K' ∪ insert z B) x) w = _
    rw [h0 B]
  rw [Sec6.alt_congr (g := fun _ => 0) fun K' _ => h1 K']
  simp [Sec6.alt]

end Zero

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

theorem Etw_nn [LamR] (S : Fam g) (W : Wd M) (y₀ : Yy (side M 0)) : 0 ≤ P.Etw S W y₀ := by
  unfold RPar.Etw
  rw [LaP.Fh_top]
  refine add_nonneg (sum_nonneg fun q _ => ?_) (sum_nonneg fun h _ => sum_nonneg fun y _ => sq_nonneg _)
  show 0 ≤ 1 / 2 * _ + lamR * P.p.e₀ ^ 2 * _ + 1 / 2 * _
  have h1 : ∀ (f : Fin 3 → ℝ), 0 ≤ ∑ μ : Fin 3, f μ ^ 2 := fun f => sum_nonneg fun _ _ => sq_nonneg _
  refine add_nonneg (add_nonneg (mul_nonneg (by norm_num) (h1 _)) (mul_nonneg (by positivity) (sq_nonneg _))) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))

/-- the true curvature is at least as large as the principal one. -/
theorem ftr_ge [LamR] (c : Str g.p) (y : Yy (side M 0)) (w : HV n c) (e0 : 0 < P.p.e₀) (q : Pl (5 * side M n)) : 0 ≤ P.ftr n c y w q ^ 2 - P.fpr n c y w q ^ 2 := by
  unfold RPar.ftr
  set f := P.fpr n c y w q with hf
  have h2 : |f| ≤ Real.pi / P.p.e₀ := by
    rw [hf]; unfold RPar.fpr
    rw [abs_div, abs_of_pos e0]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) e0.le
  have h4 := abs_le.1 h2
  have h5 : 0 < Real.pi / P.p.e₀ := div_pos Real.pi_pos e0
  by_cases h : q ∈ Pfc n c
  · rw [dif_pos h]
    have e2 : 2 * Real.pi / P.p.e₀ = 2 * (Real.pi / P.p.e₀) := by ring
    rw [e2]
    set t := Real.pi / P.p.e₀ with ht
    rcases Int.lt_trichotomy (w.2 ⟨q, h⟩) 0 with h6 | h6 | h6
    · have h7 : ((w.2 ⟨q, h⟩ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show w.2 ⟨q, h⟩ ≤ -1 by omega)
      set l : ℝ := ((w.2 ⟨q, h⟩ : ℤ) : ℝ)
      have h8 : 2 * t * l * (2 * f + 2 * t * l) = 4 * t * (l * (f + t * l)) := by ring
      have h9 : f + t * l ≤ 0 := by nlinarith
      have h10 : 0 ≤ l * (f + t * l) := mul_nonneg_of_nonpos_of_nonpos (by linarith) h9
      have h11 : (f + 2 * t * l) ^ 2 - f ^ 2 = 2 * t * l * (2 * f + 2 * t * l) := by ring
      rw [h11, h8]; positivity
    · rw [h6]; simp
    · have h7 : 1 ≤ ((w.2 ⟨q, h⟩ : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ w.2 ⟨q, h⟩ by omega)
      set l : ℝ := ((w.2 ⟨q, h⟩ : ℤ) : ℝ)
      have h8 : 2 * t * l * (2 * f + 2 * t * l) = 4 * t * (l * (f + t * l)) := by ring
      have h9 : 0 ≤ f + t * l := by nlinarith
      have h10 : 0 ≤ l * (f + t * l) := mul_nonneg (by linarith) h9
      have h11 : (f + 2 * t * l) ^ 2 - f ^ 2 = 2 * t * l * (2 * f + 2 * t * l) := by ring
      rw [h11, h8]; positivity
  · rw [dif_neg h, mul_zero, add_zero, sub_self]

/-- the labels of a component: `x` on the retained labels over its cubes, `0` elsewhere. -/
def yc (c : Str g.p) (x : A0Var M → ℝ) (u : A0Var M) : ℝ := if own u ∈ c.WW g ∧ own u ∉ c.RN g.N g.bx g.ρf then x u else 0

/-- the quadratic form on bounded labels. -/
theorem quad_bd {ι : Type} [Fintype ι] (H : Matrix ι ι ℝ) (y : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hy : ∀ u, |y u| ≤ B) : 1 / 2 * (y ⬝ᵥ (H.mulVec y)) ≤ 1 / 2 * ∑ u, ∑ v, |H u v| * B ^ 2 := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [dotProduct, Matrix.mulVec]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  calc |y u| * (|H u v| * |y v|) = |H u v| * (|y u| * |y v|) := by ring
    _ ≤ |H u v| * (B * B) := mul_le_mul_of_nonneg_left (mul_le_mul (hy u) (hy v) (abs_nonneg _) hB) (abs_nonneg _)
    _ = _ := by ring

end CvP

end

end PaperLean
