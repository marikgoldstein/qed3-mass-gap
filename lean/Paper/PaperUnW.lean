import PaperUnG

/-!
# The weighted energy estimate `WEn`

`LitG.wEn : WEn` : the solution of `-Δu + a ∑ k_i ⟨k_i, u⟩ = g + ∑ D_ν* g_ν` (weak form), the right side over one unit cube `y`, decays in `L²` with its gradient,
with constants that depend on the constant `c` of the Poincare hypothesis only: `δ₀ = 2/(7 (c + 1))`, `c₀ = 9072 (c + 1)²`.

PROOF (Agmon). `w x = exp (δ 5^(-(N-h)) dT x x₀)`, `x₀` a fine site over `y`, `dT` the distance of the FINE torus, `δ = 1/(7 (c + 1))`.
* `WEnP.lhs_low` : the weak form with the test function `w² u`. For a bond `D u · D (w² u) = (D (w u))² - u₀ u₁ (D w)²` and `(D w)² ≤ 2 δ² w₀ w₁`; for an average
  `⟨k,u⟩⟨k,w² u⟩ = ⟨k,w u⟩² + ½ ∑∑ k k' u u' (w - w')²` and `(w - w')² ≤ 18 δ² w w'` on the support of `k`. The loss is `24 δ² ‖w u‖²`.
* `WEnP.rhs_up` : on `y` and its right neighbours `w ≤ 3`.
* `WEnP.energy` : with the Poincare hypothesis for `w u`: `‖w u‖² + ‖D (w u)‖² ≤ 252 (c + 1)² (‖g‖² + ∑ ‖g_ν‖²)`. `WEnP.local_en` : back to `u` on a set where `w ≥ m`.
* `WEnP.dT_prj_low` : `5^(N-h) (dT (prj x) (prj x') - 1) < dT x x'`, so that `w ≥ exp (δ (dT z y - 1))` on the cube `z` (`WEnP.wgt_low`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace WEnP

/-! ## the estimate on a finite abelian group, with a weight -/

section Abs
variable {V ι : Type} [AddCommGroup V] [Fintype V] [Fintype ι]

/-- a difference quotient. -/
def DD (s : ℝ) (e : V) (f : V → ℝ) (x : V) : ℝ := s * (f (x + e) - f x)

theorem sum_shift (e : V) (f : V → ℝ) : ∑ x, f (x + e) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight e) f

theorem bond_low {s u0 u1 w0 w1 q : ℝ} (hw0 : 0 < w0) (hw1 : 0 < w1) (hq : 0 ≤ q) (h : (s * (w1 - w0)) ^ 2 ≤ 2 * q * (w0 * w1)) :
    (s * (w1 * u1 - w0 * u0)) ^ 2 - q * ((w0 * u0) ^ 2 + (w1 * u1) ^ 2) ≤ (s * (u1 - u0)) * (s * (w1 ^ 2 * u1 - w0 ^ 2 * u0)) := by
  have e : (s * (u1 - u0)) * (s * (w1 ^ 2 * u1 - w0 ^ 2 * u0)) = (s * (w1 * u1 - w0 * u0)) ^ 2 - u0 * u1 * (s * (w1 - w0)) ^ 2 := by ring
  have h1 : u0 * u1 * (s * (w1 - w0)) ^ 2 ≤ |u0 * u1| * (2 * q * (w0 * w1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  have h2 : |u0 * u1| * (2 * q * (w0 * w1)) = q * (2 * (|w0 * u0| * |w1 * u1|)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hw0, abs_of_pos hw1]; ring
  have h3 : 2 * (|w0 * u0| * |w1 * u1|) ≤ (w0 * u0) ^ 2 + (w1 * u1) ^ 2 := by
    rw [← sq_abs (w0 * u0), ← sq_abs (w1 * u1)]; nlinarith [sq_nonneg (|w0 * u0| - |w1 * u1|)]
  have h4 := mul_le_mul_of_nonneg_left h3 hq
  rw [e]; linarith

theorem grad_low {s q : ℝ} (hq : 0 ≤ q) {w : V → ℝ} (hw : ∀ x, 0 < w x) (e : V) (h : ∀ x, DD s e w x ^ 2 ≤ 2 * q * (w x * w (x + e))) (u : V → ℝ) :
    ∑ x, DD s e (fun x => w x * u x) x ^ 2 - 2 * q * ∑ x, (w x * u x) ^ 2 ≤ ∑ x, DD s e u x * DD s e (fun x => w x ^ 2 * u x) x := by
  have h1 : ∑ x, (DD s e (fun x => w x * u x) x ^ 2 - q * ((w x * u x) ^ 2 + (w (x + e) * u (x + e)) ^ 2)) ≤ ∑ x, DD s e u x * DD s e (fun x => w x ^ 2 * u x) x :=
    Finset.sum_le_sum fun x _ => bond_low (hw x) (hw (x + e)) hq (h x)
  have h2 := sum_shift e fun x => (w x * u x) ^ 2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h2] at h1
  linarith

theorem avg_low {W q : ℝ} (hq : 0 ≤ q) (hW : 0 ≤ W) {w : V → ℝ} (hw : ∀ x, 0 < w x) {k : V → ℝ} (hk : ∀ x, 0 ≤ k x) (hk1 : W * ∑ x, k x ≤ 1)
    (h : ∀ x x', k x ≠ 0 → k x' ≠ 0 → (w x - w x') ^ 2 ≤ 18 * q * (w x * w x')) (u : V → ℝ) :
    (W * ∑ x, k x * (w x * u x)) ^ 2 - 9 * q * (W * ∑ x, k x * (w x * u x) ^ 2) ≤ (W * ∑ x, k x * u x) * (W * ∑ x, k x * (w x ^ 2 * u x)) := by
  have e1 : ∑ x, ∑ x', k x * k x' * (u x * u x') * (w x - w x') ^ 2 =
      2 * ((∑ x, k x * u x) * (∑ x, k x * (w x ^ 2 * u x)) - (∑ x, k x * (w x * u x)) ^ 2) := by
    have a1 : ∑ x, ∑ x', (k x * (w x ^ 2 * u x)) * (k x' * u x') = (∑ x, k x * (w x ^ 2 * u x)) * (∑ x, k x * u x) := (Finset.sum_mul_sum _ _ _ _).symm
    have a2 : ∑ x, ∑ x', (k x * u x) * (k x' * (w x' ^ 2 * u x')) = (∑ x, k x * u x) * (∑ x, k x * (w x ^ 2 * u x)) := (Finset.sum_mul_sum _ _ _ _).symm
    have a3 : ∑ x, ∑ x', (k x * (w x * u x)) * (k x' * (w x' * u x')) = (∑ x, k x * (w x * u x)) * (∑ x, k x * (w x * u x)) := (Finset.sum_mul_sum _ _ _ _).symm
    have : ∑ x, ∑ x', k x * k x' * (u x * u x') * (w x - w x') ^ 2 =
        ∑ x, ∑ x', (k x * (w x ^ 2 * u x)) * (k x' * u x') + ∑ x, ∑ x', (k x * u x) * (k x' * (w x' ^ 2 * u x')) - 2 * ∑ x, ∑ x', (k x * (w x * u x)) * (k x' * (w x' * u x')) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x' _ => by ring
    rw [this, a1, a2, a3]; ring
  have e2 : ∑ x, ∑ x', k x * k x' * ((w x * u x) ^ 2 + (w x' * u x') ^ 2) = 2 * ((∑ x, k x) * ∑ x, k x * (w x * u x) ^ 2) := by
    have a1 : ∑ x, ∑ x', (k x * (w x * u x) ^ 2) * k x' = (∑ x, k x * (w x * u x) ^ 2) * ∑ x, k x := (Finset.sum_mul_sum _ _ _ _).symm
    have a2 : ∑ x, ∑ x', k x * (k x' * (w x' * u x') ^ 2) = (∑ x, k x) * ∑ x, k x * (w x * u x) ^ 2 := (Finset.sum_mul_sum _ _ _ _).symm
    have : ∑ x, ∑ x', k x * k x' * ((w x * u x) ^ 2 + (w x' * u x') ^ 2) = ∑ x, ∑ x', (k x * (w x * u x) ^ 2) * k x' + ∑ x, ∑ x', k x * (k x' * (w x' * u x') ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x' _ => by ring
    rw [this, a1, a2]; ring
  have h1 : ∑ x, ∑ x', -(9 * q) * (k x * k x' * ((w x * u x) ^ 2 + (w x' * u x') ^ 2)) ≤ ∑ x, ∑ x', k x * k x' * (u x * u x') * (w x - w x') ^ 2 := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
    by_cases h0 : k x = 0
    · rw [h0]; simp
    by_cases h0' : k x' = 0
    · rw [h0']; simp
    have b0 : 0 ≤ k x * k x' := mul_nonneg (hk x) (hk x')
    have b1 : -(|u x * u x'| * (w x - w x') ^ 2) ≤ (u x * u x') * (w x - w x') ^ 2 := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le (u x * u x')) (sq_nonneg (w x - w x')); linarith
    have b2 : |u x * u x'| * (w x - w x') ^ 2 ≤ |u x * u x'| * (18 * q * (w x * w x')) := mul_le_mul_of_nonneg_left (h x x' h0 h0') (abs_nonneg _)
    have b3 : |u x * u x'| * (18 * q * (w x * w x')) = 9 * q * (2 * (|w x * u x| * |w x' * u x'|)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hw x), abs_of_pos (hw x')]; ring
    have b4 : 2 * (|w x * u x| * |w x' * u x'|) ≤ (w x * u x) ^ 2 + (w x' * u x') ^ 2 := by
      rw [← sq_abs (w x * u x), ← sq_abs (w x' * u x')]; nlinarith [sq_nonneg (|w x * u x| - |w x' * u x'|)]
    have b5 := mul_le_mul_of_nonneg_left b4 (by linarith : 0 ≤ 9 * q)
    have b6 : -(9 * q * ((w x * u x) ^ 2 + (w x' * u x') ^ 2)) ≤ (u x * u x') * (w x - w x') ^ 2 := by linarith
    have b7 := mul_le_mul_of_nonneg_left b6 b0
    linarith
  simp only [← Finset.mul_sum] at h1
  rw [e1, e2] at h1
  have c1 : 0 ≤ W * ∑ x, k x * (w x * u x) ^ 2 := mul_nonneg hW (Finset.sum_nonneg fun x _ => mul_nonneg (hk x) (sq_nonneg _))
  have c2 := mul_le_mul_of_nonneg_right hk1 (mul_nonneg (by linarith : 0 ≤ 9 * q) c1)
  have c3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg W)
  nlinarith [c2, c3]

theorem amgm {K r : ℝ} (hr : 0 < r) (h : 4 * K * r = 1) (a b : ℝ) : a * b ≤ K * a ^ 2 + r * b ^ 2 := by
  have h1 : 0 ≤ r * (2 * K * a - b) ^ 2 := by positivity
  have h2 : r * (2 * K * a - b) ^ 2 = (4 * K * r) * (K * a ^ 2 - a * b) + r * b ^ 2 := by ring
  rw [h2, h] at h1; linarith

/-- the weighted average terms, summed. -/
theorem avgs_low {W q : ℝ} (hq : 0 ≤ q) (hW : 0 ≤ W) {w : V → ℝ} (hw : ∀ x, 0 < w x) {k : ι → V → ℝ} (hk : ∀ i x, 0 ≤ k i x) (hk0 : ∀ x, ∑ i, k i x ≤ 1)
    (hk1 : ∀ i, W * ∑ x, k i x ≤ 1) (h : ∀ i x x', k i x ≠ 0 → k i x' ≠ 0 → (w x - w x') ^ 2 ≤ 18 * q * (w x * w x')) (u : V → ℝ) :
    ∑ i, (W * ∑ x, k i x * (w x * u x)) ^ 2 - 9 * q * (W * ∑ x, (w x * u x) ^ 2) ≤ ∑ i, (W * ∑ x, k i x * u x) * (W * ∑ x, k i x * (w x ^ 2 * u x)) := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => avg_low hq hW hw (hk i) (hk1 i) (h i) u
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h1
  have h2 : ∑ x, ∑ i, k i x * (w x * u x) ^ 2 ≤ ∑ x, (w x * u x) ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (hk0 x) (sq_nonneg _)).trans (by rw [one_mul])
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hW) (by linarith : 0 ≤ 9 * q)
  linarith

/-- the right side at one point. -/
theorem rhs_pt {s q K r w0 w1 u0 u1 g0 : ℝ} (hq : q ≤ 1 / 2) (hr : 0 < r) (hKr : 4 * K * r = 1) (hw0 : 0 < w0) (hw1 : 0 < w1)
    (h : (s * (w1 - w0)) ^ 2 ≤ 2 * q * (w0 * w1)) (h0 : g0 = 0 ∨ w0 ≤ 3 ∧ w1 ≤ 3) :
    g0 * (s * (w1 ^ 2 * u1 - w0 ^ 2 * u0)) ≤ K * g0 ^ 2 + r * (18 * (s * (w1 * u1 - w0 * u0)) ^ 2 + 18 * (w0 * u0) ^ 2) := by
  rcases h0 with rfl | ⟨a0, a1⟩
  · have : 0 ≤ r * (18 * (s * (w1 * u1 - w0 * u0)) ^ 2 + 18 * (w0 * u0) ^ 2) := by positivity
    simpa using this
  refine (amgm hr hKr _ _).trans ?_
  have e : s * (w1 ^ 2 * u1 - w0 ^ 2 * u0) = w1 * (s * (w1 * u1 - w0 * u0)) + (w0 * u0) * (s * (w1 - w0)) := by ring
  have b0 : w0 * w1 ≤ 9 := by nlinarith
  have b1 : (s * (w1 - w0)) ^ 2 ≤ 9 := by nlinarith [mul_pos hw0 hw1]
  have b2 : w1 ^ 2 ≤ 9 := by nlinarith
  have b3 : (s * (w1 ^ 2 * u1 - w0 ^ 2 * u0)) ^ 2 ≤ 18 * (s * (w1 * u1 - w0 * u0)) ^ 2 + 18 * (w0 * u0) ^ 2 := by
    rw [e]
    have c1 := mul_le_mul_of_nonneg_right b2 (sq_nonneg (s * (w1 * u1 - w0 * u0)))
    have c2 := mul_le_mul_of_nonneg_right b1 (sq_nonneg (w0 * u0))
    nlinarith [sq_nonneg (w1 * (s * (w1 * u1 - w0 * u0)) - (w0 * u0) * (s * (w1 - w0)))]
  have := mul_le_mul_of_nonneg_left b3 hr.le
  linarith

theorem rhs_pt0 {K r w0 u0 g0 : ℝ} (hr : 0 < r) (hKr : 4 * K * r = 1) (hw0 : 0 < w0) (h0 : g0 = 0 ∨ w0 ≤ 3) :
    g0 * (w0 ^ 2 * u0) ≤ K * g0 ^ 2 + r * (9 * (w0 * u0) ^ 2) := by
  rcases h0 with rfl | a0
  · have : 0 ≤ r * (9 * (w0 * u0) ^ 2) := by positivity
    simpa using this
  refine (amgm hr hKr _ _).trans ?_
  have b2 : w0 ^ 2 ≤ 9 := by nlinarith
  have b3 : (w0 ^ 2 * u0) ^ 2 ≤ 9 * (w0 * u0) ^ 2 := by
    have := mul_le_mul_of_nonneg_right b2 (sq_nonneg (w0 * u0)); nlinarith
  have := mul_le_mul_of_nonneg_left b3 hr.le
  linarith

/-- the difference quotient of `u` at one point from that of `w u`. -/
theorem back_pt {s q w0 w1 u0 u1 m : ℝ} (hq : q ≤ 1 / 12) (hw0 : 0 < w0) (hw1 : 0 < w1)
    (h : (s * (w1 - w0)) ^ 2 ≤ 2 * q * (w0 * w1)) (hs : 1 ≤ s) (hm : 0 ≤ m) (hm0 : m ≤ w0) :
    m ^ 2 * (s * (u1 - u0)) ^ 2 ≤ 2 * (s * (w1 * u1 - w0 * u0)) ^ 2 + (w1 * u1) ^ 2 := by
  have p := mul_pos hw0 hw1
  have a1 : (w1 - w0) ^ 2 ≤ (s * (w1 - w0)) ^ 2 := by
    rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs)
  have a2 : w0 ≤ 3 * w1 := by nlinarith
  have a3 : (s * (w1 - w0)) ^ 2 ≤ 1 / 2 * w1 ^ 2 := by nlinarith
  have a4 : m ^ 2 ≤ w0 ^ 2 := by nlinarith
  have e : w0 * (s * (u1 - u0)) = s * (w1 * u1 - w0 * u0) - u1 * (s * (w1 - w0)) := by ring
  have a5 : m ^ 2 * (s * (u1 - u0)) ^ 2 ≤ (w0 * (s * (u1 - u0))) ^ 2 := by
    rw [mul_pow w0]; exact mul_le_mul_of_nonneg_right a4 (sq_nonneg _)
  have a6 := mul_le_mul_of_nonneg_right a3 (sq_nonneg u1)
  rw [e] at a5
  nlinarith [sq_nonneg (s * (w1 * u1 - w0 * u0) + u1 * (s * (w1 - w0)))]

end Abs

section Abs
variable {V ι : Type} [AddCommGroup V] [Fintype V] [Fintype ι]

/-- the left side: the energy of `w u` from the weak form with the test function `w² u`. -/
theorem lhs_low {W s q a : ℝ} (hq : 0 ≤ q) (hW : 0 ≤ W) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {w : V → ℝ} (hw : ∀ x, 0 < w x) (E : Fin 3 → V)
    (hE : ∀ ν x, DD s (E ν) w x ^ 2 ≤ 2 * q * (w x * w (x + E ν))) {k : ι → V → ℝ} (hk : ∀ i x, 0 ≤ k i x) (hk0 : ∀ x, ∑ i, k i x ≤ 1)
    (hk1 : ∀ i, W * ∑ x, k i x ≤ 1) (h : ∀ i x x', k i x ≠ 0 → k i x' ≠ 0 → (w x - w x') ^ 2 ≤ 18 * q * (w x * w x')) (u : V → ℝ) :
    ∑ ν, W * ∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2 + ∑ i, (W * ∑ x, k i x * (w x * u x)) ^ 2 - 24 * q * (W * ∑ x, (w x * u x) ^ 2) ≤
      W * ∑ x, ∑ ν, DD s (E ν) u x * DD s (E ν) (fun x => w x ^ 2 * u x) x + a * ∑ i, (W * ∑ x, k i x * u x) * (W * ∑ x, k i x * (w x ^ 2 * u x)) := by
  have h1 := Finset.sum_le_sum fun ν (_ : ν ∈ (univ : Finset (Fin 3))) => mul_le_mul_of_nonneg_left (grad_low hq hw (E ν) (hE ν) u) hW
  have e1 : W * ∑ x, ∑ ν, DD s (E ν) u x * DD s (E ν) (fun x => w x ^ 2 * u x) x = ∑ ν, W * ∑ x, DD s (E ν) u x * DD s (E ν) (fun x => w x ^ 2 * u x) x := by
    rw [Finset.sum_comm, Finset.mul_sum]
  have e2 : ∑ ν : Fin 3, W * (∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2 - 2 * q * ∑ x, (w x * u x) ^ 2) =
      ∑ ν, W * ∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2 - 6 * q * (W * ∑ x, (w x * u x) ^ 2) := by
    simp only [Fin.sum_univ_three]; ring
  rw [e2] at h1
  have h2 := avgs_low hq hW hw hk hk0 hk1 h u
  have n1 : 0 ≤ ∑ i, (W * ∑ x, k i x * (w x * u x)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have n2 : 0 ≤ W * ∑ x, (w x * u x) ^ 2 := mul_nonneg hW (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ a)
  have h4 : 0 ≤ (a - 1) * ∑ i, (W * ∑ x, k i x * (w x * u x)) ^ 2 := mul_nonneg (by linarith) n1
  have h5 : 0 ≤ (2 - a) * (q * (W * ∑ x, (w x * u x) ^ 2)) := mul_nonneg (by linarith) (mul_nonneg hq n2)
  rw [e1]
  linarith

/-- the right side. -/
theorem rhs_up {W s q K r : ℝ} (hq : q ≤ 1 / 2) (hr : 0 < r) (hKr : 4 * K * r = 1) (hW : 0 ≤ W) {w : V → ℝ} (hw : ∀ x, 0 < w x) (E : Fin 3 → V)
    (hE : ∀ ν x, DD s (E ν) w x ^ 2 ≤ 2 * q * (w x * w (x + E ν))) (g : V → ℝ) (gν : Fin 3 → V → ℝ)
    (hg : ∀ x, (g x = 0 ∧ ∀ ν, gν ν x = 0) ∨ (w x ≤ 3 ∧ ∀ ν, w (x + E ν) ≤ 3)) (u : V → ℝ) :
    W * ∑ x, (g x * (w x ^ 2 * u x) + ∑ ν, gν ν x * DD s (E ν) (fun x => w x ^ 2 * u x) x) ≤
      K * (W * ∑ x, g x ^ 2 + ∑ ν, W * ∑ x, gν ν x ^ 2) + r * (63 * (W * ∑ x, (w x * u x) ^ 2) + 18 * ∑ ν, W * ∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2) := by
  have h1 : ∑ x, (g x * (w x ^ 2 * u x) + ∑ ν, gν ν x * DD s (E ν) (fun x => w x ^ 2 * u x) x) ≤
      ∑ x, ((K * g x ^ 2 + r * (9 * (w x * u x) ^ 2)) + ∑ ν, (K * gν ν x ^ 2 + r * (18 * DD s (E ν) (fun x => w x * u x) x ^ 2 + 18 * (w x * u x) ^ 2))) := by
    refine Finset.sum_le_sum fun x _ => add_le_add ?_ (Finset.sum_le_sum fun ν _ => ?_)
    · exact rhs_pt0 hr hKr (hw x) ((hg x).imp (fun h => h.1) fun h => h.1)
    · exact rhs_pt hq hr hKr (hw x) (hw _) (hE ν x) ((hg x).imp (fun h => h.2 ν) fun h => ⟨h.1, h.2 ν⟩)
  refine (mul_le_mul_of_nonneg_left h1 hW).trans (le_of_eq ?_)
  simp only [Fin.sum_univ_three, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **the weighted estimate.** -/
theorem energy {W s q a c : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hqc : 48 * q * c ≤ 1) (hW : 0 ≤ W) (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    {w : V → ℝ} (hw : ∀ x, 0 < w x) (E : Fin 3 → V)
    (hE : ∀ ν x, DD s (E ν) w x ^ 2 ≤ 2 * q * (w x * w (x + E ν))) {k : ι → V → ℝ} (hk : ∀ i x, 0 ≤ k i x) (hk0 : ∀ x, ∑ i, k i x ≤ 1)
    (hk1 : ∀ i, W * ∑ x, k i x ≤ 1) (h : ∀ i x x', k i x ≠ 0 → k i x' ≠ 0 → (w x - w x') ^ 2 ≤ 18 * q * (w x * w x'))
    (hP : ∀ f : V → ℝ, W * ∑ x, f x ^ 2 ≤ c * (∑ ν, W * ∑ x, DD s (E ν) f x ^ 2 + ∑ i, (W * ∑ x, k i x * f x) ^ 2))
    (u g : V → ℝ) (gν : Fin 3 → V → ℝ) (hg : ∀ x, (g x = 0 ∧ ∀ ν, gν ν x = 0) ∨ (w x ≤ 3 ∧ ∀ ν, w (x + E ν) ≤ 3))
    (hu : ∀ f : V → ℝ, W * ∑ x, ∑ ν, DD s (E ν) u x * DD s (E ν) f x + a * ∑ i, (W * ∑ x, k i x * u x) * (W * ∑ x, k i x * f x) =
      W * ∑ x, (g x * f x + ∑ ν, gν ν x * DD s (E ν) f x)) :
    W * ∑ x, (w x * u x) ^ 2 + ∑ ν, W * ∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2 ≤ 252 * (c + 1) ^ 2 * (W * ∑ x, g x ^ 2 + ∑ ν, W * ∑ x, gν ν x ^ 2) := by
  have h1 := lhs_low hq hW ha1 ha2 hw E hE hk hk0 hk1 h u
  have hKr : 4 * (63 * (c + 1)) * (1 / (252 * (c + 1))) = 1 := by field_simp; norm_num
  have h2 := rhs_up hq2 (by positivity) hKr hW hw E hE g gν hg u
  rw [hu fun x => w x ^ 2 * u x] at h1
  have h3 := hP fun x => w x * u x
  have n1 : 0 ≤ ∑ i, (W * ∑ x, k i x * (w x * u x)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have n2 : 0 ≤ ∑ ν, W * ∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2 := Finset.sum_nonneg fun ν _ => mul_nonneg hW (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have n3 : 0 ≤ W * ∑ x, (w x * u x) ^ 2 := mul_nonneg hW (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have h4 := h1.trans h2
  revert h3 h4 n1 n2 n3
  generalize W * ∑ x, (w x * u x) ^ 2 = N2
  generalize ∑ ν, W * ∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2 = D2
  generalize ∑ i, (W * ∑ x, k i x * (w x * u x)) ^ 2 = P2
  generalize W * ∑ x, g x ^ 2 + ∑ ν, W * ∑ x, gν ν x ^ 2 = G
  intro h3 n1 n2 n3 h4
  have b1 : 24 * q * N2 ≤ 1 / 2 * (D2 + P2) := by
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 24 * q)
    have h6 := mul_le_mul_of_nonneg_right hqc (add_nonneg n2 n1)
    linarith
  have b2 : N2 + D2 ≤ (c + 1) * (D2 + P2) := by nlinarith
  have b3 : 1 / (252 * (c + 1)) * (63 * N2 + 18 * D2) ≤ 1 / 4 * (D2 + P2) := by
    have c1 : 63 * N2 + 18 * D2 ≤ 63 * ((c + 1) * (D2 + P2)) := by linarith
    refine (mul_le_mul_of_nonneg_left c1 (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have b4 : 1 / 4 * (D2 + P2) ≤ 63 * (c + 1) * G := by linarith
  have b5 := mul_le_mul_of_nonneg_left b4 (by linarith : 0 ≤ 4 * (c + 1))
  linarith

/-- the estimate over a set `Z` on which the weight is at least `m`. -/
theorem local_en {W s q a c m : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hq2 : q ≤ 1 / 12) (hqc : 48 * q * c ≤ 1) (hW : 0 ≤ W) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hs : 1 ≤ s) (hm : 0 ≤ m)
    {w : V → ℝ} (hw : ∀ x, 0 < w x) (E : Fin 3 → V)
    (hE : ∀ ν x, DD s (E ν) w x ^ 2 ≤ 2 * q * (w x * w (x + E ν))) {k : ι → V → ℝ} (hk : ∀ i x, 0 ≤ k i x) (hk0 : ∀ x, ∑ i, k i x ≤ 1)
    (hk1 : ∀ i, W * ∑ x, k i x ≤ 1) (h : ∀ i x x', k i x ≠ 0 → k i x' ≠ 0 → (w x - w x') ^ 2 ≤ 18 * q * (w x * w x'))
    (hP : ∀ f : V → ℝ, W * ∑ x, f x ^ 2 ≤ c * (∑ ν, W * ∑ x, DD s (E ν) f x ^ 2 + ∑ i, (W * ∑ x, k i x * f x) ^ 2))
    (u g : V → ℝ) (gν : Fin 3 → V → ℝ) (hg : ∀ x, (g x = 0 ∧ ∀ ν, gν ν x = 0) ∨ (w x ≤ 3 ∧ ∀ ν, w (x + E ν) ≤ 3))
    (hu : ∀ f : V → ℝ, W * ∑ x, ∑ ν, DD s (E ν) u x * DD s (E ν) f x + a * ∑ i, (W * ∑ x, k i x * u x) * (W * ∑ x, k i x * f x) =
      W * ∑ x, (g x * f x + ∑ ν, gν ν x * DD s (E ν) f x)) (Z : Finset V) (hZ : ∀ x ∈ Z, m ≤ w x) :
    m ^ 2 * (W * ∑ x ∈ Z, u x ^ 2 + ∑ ν, W * ∑ x ∈ Z, DD s (E ν) u x ^ 2) ≤ 1008 * (c + 1) ^ 2 * (W * ∑ x, g x ^ 2 + ∑ ν, W * ∑ x, gν ν x ^ 2) := by
  have h1 := energy hc hq (by linarith) hqc hW ha1 ha2 hw E hE hk hk0 hk1 h hP u g gν hg hu
  have h2 : m ^ 2 * ∑ x ∈ Z, u x ^ 2 ≤ ∑ x, (w x * u x) ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z) fun x _ _ => sq_nonneg (w x * u x))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm (hZ x hx) 2) (sq_nonneg _)
  have h3 : ∀ ν, m ^ 2 * ∑ x ∈ Z, DD s (E ν) u x ^ 2 ≤ 2 * ∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2 + ∑ x, (w x * u x) ^ 2 := by
    intro ν
    rw [← sum_shift (E ν) fun x => (w x * u x) ^ 2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z) fun x _ _ => ?_)
    · exact back_pt hq2 (hw x) (hw (x + E ν)) (hE ν x) hs hm (hZ x hx)
    · positivity
  have h4 := mul_le_mul_of_nonneg_left h2 hW
  have h5 := Finset.sum_le_sum fun ν (_ : ν ∈ (univ : Finset (Fin 3))) => mul_le_mul_of_nonneg_left (h3 ν) hW
  have n2 : 0 ≤ ∑ ν, W * ∑ x, DD s (E ν) (fun x => w x * u x) x ^ 2 := Finset.sum_nonneg fun ν _ => mul_nonneg hW (Finset.sum_nonneg fun x _ => sq_nonneg _)
  simp only [Fin.sum_univ_three] at h5 h1 n2 ⊢
  linarith

end Abs

section Geo
open MiP NewLeanP5


/-! ## the weight -/

theorem exp_diff {a b τ : ℝ} (h : |a - b| ≤ τ) (hτ : τ ≤ 1) : (Real.exp a - Real.exp b) ^ 2 ≤ 2 * τ ^ 2 * (Real.exp a * Real.exp b) := by
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := a - b) (h.trans hτ))).2
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(a - b)) (by rw [abs_neg]; exact h.trans hτ))).2
  have h3 : (a - b) ^ 2 ≤ τ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h4 : Real.exp (a - b) + Real.exp (-(a - b)) - 2 ≤ 2 * τ ^ 2 := by nlinarith
  have p : 0 < Real.exp a * Real.exp b := by positivity
  have e1 : Real.exp a * Real.exp b * Real.exp (a - b) = Real.exp a ^ 2 := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp a * Real.exp b * Real.exp (-(a - b)) = Real.exp b ^ 2 := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h5 := mul_le_mul_of_nonneg_left h4 p.le
  have e3 : Real.exp a * Real.exp b * (Real.exp (a - b) + Real.exp (-(a - b)) - 2) = (Real.exp a - Real.exp b) ^ 2 := by
    rw [mul_sub, mul_add, e1, e2]; ring
  rw [e3] at h5; linarith

/-! ## the distances of the unit cubes from below -/

theorem dT_bl_low {n : ℕ} [NeZero n] (x x' : Si (5 * n)) : 5 * dT (bl x) (bl x') ≤ dT x x' + 4 := by
  suffices h : dT (bl x) (bl x') ≤ (dT x x' + 4) / 5 by omega
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨k, hk, e⟩ := cd_ex (x i) (x' i)
  have h1 := cd_le x x' i
  have ho := (off x i).isLt
  have ho' := (off x' i).isLt
  have hx : ∀ z : Si (5 * n), z i = ((5 * (bl z i).val + (off z i : ℕ) : ℕ) : ZMod (5 * n)) := fun z => by
    conv_lhs => rw [← AvP.pt_bl_off z]
    rfl
  have h2 : ((k - (5 * ((bl x i).val : ℤ) + ((off x i : ℕ) : ℤ)) + (5 * ((bl x' i).val : ℤ) + ((off x' i : ℕ) : ℤ)) : ℤ) : ZMod (5 * n)) = 0 := by
    push_cast; rw [hk]
    conv_lhs => rw [hx x, hx x']
    push_cast; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨m, hm⟩ := h2
  push_cast at hm
  have h3 : cd (bl x i) (bl x' i) ≤ (((bl x i).val : ℤ) - ((bl x' i).val : ℤ) + (n : ℤ) * m).natAbs := by
    refine cd_cast _ ?_
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
  have h4 : 5 * (((bl x i).val : ℤ) - ((bl x' i).val : ℤ) + (n : ℤ) * m) = k - ((off x i : ℕ) : ℤ) + ((off x' i : ℕ) : ℤ) := by linear_combination (-1 : ℤ) * hm
  refine h3.trans ?_
  generalize ((bl x i).val : ℤ) - ((bl x' i).val : ℤ) + (n : ℤ) * m = j at h4
  omega

variable {M N : ℕ} [NeZero M]

theorem dT_prj_low {i : ℕ} (hi : i ≤ N) (x x' : Si (side M N)) : 5 ^ (N - i) * dT (prj N i x) (prj N i x') + 1 ≤ dT x x' + 5 ^ (N - i) := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [prj_self, prj_self]; simp
  | succ k ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    have hiN : i < N := by omega
    have h2 : 5 * dT (prj N i x) (prj N i x') ≤ dT (prj N (i + 1) x) (prj N (i + 1) x') + 4 := by
      rw [prj_lt hiN, prj_lt hiN]; exact dT_bl_low (n := side M i) _ _
    have h3 := Nat.mul_le_mul_left (5 ^ k) h2
    rw [pow_succ]
    linarith

/-- the weight: the exponential of the distance to `x₀` in units of the height `h`. -/
def wgt (N h : ℕ) {M : ℕ} (δ : ℝ) (x₀ x : Si (side M N)) : ℝ := Real.exp (δ * (lu N h * (dT x x₀ : ℝ)))

variable {h : ℕ} {δ : ℝ}

theorem wgt_pos (x₀ x : Si (side M N)) : 0 < wgt N h δ x₀ x := Real.exp_pos _

theorem dT_diff (x x' x₀ : Si (side M N)) : |(dT x x₀ : ℝ) - (dT x' x₀ : ℝ)| ≤ (dT x x' : ℝ) := by
  have h1 : (dT x x₀ : ℝ) ≤ (dT x x' : ℝ) + (dT x' x₀ : ℝ) := by exact_mod_cast dT_tri x x' x₀
  have h2 : (dT x' x₀ : ℝ) ≤ (dT x x' : ℝ) + (dT x x₀ : ℝ) := by rw [dT_comm x x']; exact_mod_cast dT_tri x' x x₀
  rw [abs_le]; constructor <;> linarith

theorem wgt_diff (hδ : 0 ≤ δ) (x x' x₀ : Si (side M N)) {D : ℝ} (hD : lu N h * (dT x x' : ℝ) ≤ D) (hD1 : δ * D ≤ 1) :
    (wgt N h δ x₀ x - wgt N h δ x₀ x') ^ 2 ≤ 2 * (δ * D) ^ 2 * (wgt N h δ x₀ x * wgt N h δ x₀ x') := by
  refine exp_diff ?_ hD1
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hδ, abs_of_pos lu_pos]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (dT_diff x x' x₀) lu_pos.le).trans hD) hδ

theorem wgt_bond (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (x₀ x : Si (side M N)) (ν : Fin 3) :
    ((5 : ℝ) ^ (N - h) * (wgt N h δ x₀ (x + ev _ ν) - wgt N h δ x₀ x)) ^ 2 ≤ 2 * δ ^ 2 * (wgt N h δ x₀ x * wgt N h δ x₀ (x + ev _ ν)) := by
  have h1 : lu N h * (dT x (x + ev _ ν) : ℝ) ≤ lu N h := mul_le_of_le_one_right lu_pos.le (by exact_mod_cast dT_ev1 x ν)
  have h2 := wgt_diff hδ x (x + ev _ ν) x₀ h1 (by have := lu_le (N := N) (h := h); have := lu_pos (N := N) (h := h); nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ((5 : ℝ) ^ (N - h)))
  have e : (5 : ℝ) ^ (N - h) * lu N h = 1 := by rw [mul_comm]; exact lu_mul
  calc _ = ((5 : ℝ) ^ (N - h)) ^ 2 * (wgt N h δ x₀ x - wgt N h δ x₀ (x + ev _ ν)) ^ 2 := by ring
    _ ≤ _ := h3
    _ = 2 * (δ * ((5 : ℝ) ^ (N - h) * lu N h)) ^ 2 * (wgt N h δ x₀ x * wgt N h δ x₀ (x + ev _ ν)) := by ring
    _ = _ := by rw [e, mul_one]

theorem wgt_cubes (hh : h ≤ N) (hδ : 0 ≤ δ) (hδ1 : 3 * δ ≤ 1) (x₀ x x' : Si (side M N)) (y : Si (side M h)) (hx : dT y (prj N h x) ≤ 1) (hx' : dT y (prj N h x') ≤ 1) :
    (wgt N h δ x₀ x - wgt N h δ x₀ x') ^ 2 ≤ 18 * δ ^ 2 * (wgt N h δ x₀ x * wgt N h δ x₀ x') := by
  have h1 : dT x x' + 1 ≤ 5 ^ (N - h) * 3 := by
    refine (dT_prj hh x x').trans (Nat.mul_le_mul_left _ ?_)
    have := dT_tri (prj N h x) y (prj N h x')
    rw [dT_comm (prj N h x) y] at this; omega
  have h2 : (dT x x' : ℝ) ≤ 5 ^ (N - h) * 3 := by
    have : (dT x x' : ℝ) + 1 ≤ 5 ^ (N - h) * 3 := by exact_mod_cast h1
    linarith
  have h3 : lu N h * (dT x x' : ℝ) ≤ 3 := by
    refine (mul_le_mul_of_nonneg_left h2 lu_pos.le).trans (le_of_eq ?_)
    rw [← mul_assoc, lu_mul, one_mul]
  refine (wgt_diff hδ x x' x₀ h3 (by linarith)).trans (le_of_eq (by ring))

theorem wgt_up (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {x₀ x : Si (side M N)} (hx : dT x x₀ ≤ 5 ^ (N - h)) : wgt N h δ x₀ x ≤ 3 := by
  have h2 : (dT x x₀ : ℝ) ≤ 5 ^ (N - h) := by exact_mod_cast hx
  have h3 : lu N h * (dT x x₀ : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h2 lu_pos.le).trans (le_of_eq lu_mul)
  refine (Real.exp_le_exp.2 (?_ : _ ≤ (1 : ℝ))).trans exp1_le
  nlinarith [lu_pos (N := N) (h := h), (Nat.cast_nonneg (dT x x₀) : (0 : ℝ) ≤ _)]

theorem wgt_low (hh : h ≤ N) (hδ : 0 ≤ δ) (x₀ x : Si (side M N)) : Real.exp (δ * ((dT (prj N h x) (prj N h x₀) : ℝ) - 1)) ≤ wgt N h δ x₀ x := by
  have h1 : (5 : ℝ) ^ (N - h) * (dT (prj N h x) (prj N h x₀) : ℝ) + 1 ≤ (dT x x₀ : ℝ) + 5 ^ (N - h) := by exact_mod_cast dT_prj_low hh x x₀
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hδ)
  have h2 : (5 : ℝ) ^ (N - h) * ((dT (prj N h x) (prj N h x₀) : ℝ) - 1) ≤ (dT x x₀ : ℝ) := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 lu_pos.le)
  rw [← mul_assoc, lu_mul, one_mul]

end Geo

end WEnP

namespace LitG
open WEnP MiP

/-- **the weighted energy estimate.** -/
theorem wEn : WEn := by
  intro c hc
  have hc1 : 0 < c + 1 := by linarith
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = 1 / (7 * (c + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδe]; positivity
  have hδ7 : δ ≤ 1 / 7 := by
    rw [hδe]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδm : δ * (c + 1) = 1 / 7 := by rw [hδe]; field_simp
  have hq : δ ^ 2 ≤ 1 / 12 := by nlinarith
  have hqc : 48 * δ ^ 2 * c ≤ 1 := by
    have h1 : δ ^ 2 * c ≤ δ ^ 2 * (c + 1) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have h2 : δ ^ 2 * (c + 1) ^ 2 = 1 / 49 := by rw [← mul_pow, hδm]; norm_num
    linarith
  refine ⟨2 * δ, 9072 * (c + 1) ^ 2, by positivity, by positivity, ?_⟩
  intro M N h _ hh ι _ cb k a ha1 ha2 hk hk0 hk1 hks hP u g gν y hg hu z
  obtain ⟨x₀, hx₀⟩ := fib_ne (N := N) hh y
  have hW : 0 ≤ wt N h := by unfold wt; positivity
  have hs : (1 : ℝ) ≤ 5 ^ (N - h) := one_le_pow₀ (by norm_num)
  have key := local_en (W := wt N h) (s := (5 : ℝ) ^ (N - h)) (q := δ ^ 2) (m := Real.exp (δ * ((NewLeanP5.dT z y : ℝ) - 1))) hc (sq_nonneg _) hq hqc hW ha1 ha2 hs
    (Real.exp_pos _).le (w := wgt N h δ x₀) (fun x => wgt_pos x₀ x) (fun ν => ev _ ν) (fun ν x => wgt_bond hδ.le (by linarith) x₀ x ν) hk hk0 hk1
    (fun i x x' h1 h2 => wgt_cubes hh hδ.le (by linarith) x₀ x x' (cb i) (hks i x h1) (hks i x' h2)) hP u g gν ?_ hu
    (univ.filter fun x : Si (side M N) => prj N h x = z) ?_
  · have e1 : Real.exp (δ * ((NewLeanP5.dT z y : ℝ) - 1)) ^ 2 = Real.exp (2 * δ * (NewLeanP5.dT z y : ℝ) - 2 * δ) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1] at key
    have h3 : Real.exp (2 * δ) ≤ 9 := by
      have : Real.exp (2 * δ) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      have := exp1_le; linarith
    have nG : 0 ≤ nS N h g + ∑ ν, nS N h (gν ν) :=
      add_nonneg (mul_nonneg hW (Finset.sum_nonneg fun x _ => sq_nonneg _)) (Finset.sum_nonneg fun ν _ => mul_nonneg hW (Finset.sum_nonneg fun x _ => sq_nonneg _))
    have h4 := mul_le_mul_of_nonneg_left key (Real.exp_pos (2 * δ - 2 * δ * (NewLeanP5.dT z y : ℝ))).le
    rw [← mul_assoc, ← Real.exp_add, show 2 * δ - 2 * δ * (NewLeanP5.dT z y : ℝ) + (2 * δ * (NewLeanP5.dT z y : ℝ) - 2 * δ) = 0 by ring, Real.exp_zero, one_mul,
      show 2 * δ - 2 * δ * (NewLeanP5.dT z y : ℝ) = 2 * δ + -(2 * δ) * (NewLeanP5.dT z y : ℝ) by ring, Real.exp_add] at h4
    refine le_trans h4 ?_
    show Real.exp (2 * δ) * Real.exp (-(2 * δ) * (NewLeanP5.dT z y : ℝ)) * (1008 * (c + 1) ^ 2 * (nS N h g + ∑ ν, nS N h (gν ν))) ≤ _
    have h5 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (Real.exp_pos (-(2 * δ) * (NewLeanP5.dT z y : ℝ))).le (mul_nonneg (by positivity : 0 ≤ 1008 * (c + 1) ^ 2) nG))
    linarith
  · intro x
    by_cases hx : prj N h x = y
    · right
      have h1 : NewLeanP5.dT x x₀ + 1 ≤ 5 ^ (N - h) := by
        have := dT_prj hh x x₀
        rwa [hx, hx₀, dT_self, zero_add, mul_one] at this
      refine ⟨wgt_up hδ.le (by linarith) (by omega), fun ν => wgt_up hδ.le (by linarith) ?_⟩
      have h2 := dT_tri (x + ev _ ν) x x₀
      have h3 := dT_ev1 x ν
      rw [dT_comm] at h3
      omega
    · exact Or.inl (hg x hx)
  · intro x hx
    have hx' : prj N h x = z := (Finset.mem_filter.1 hx).2
    have := wgt_low (δ := δ) hh hδ.le x₀ x
    rwa [hx', hx₀] at this

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.wEn
