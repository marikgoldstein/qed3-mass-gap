import HxA
import PaperToolProof

/-! # HExOf, part B: norms over blocks and their decay; matrices with decay -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

open ToP (Ssh shell Ssh_nonneg)

section Dec
variable {Q : Type} [Fintype Q] {d : Q → Q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {w : ℝ} {π : ι → Q}

/-- the `L²` norm of `f` over the block `z`. -/
def bn (w : ℝ) (π : ι → Q) (f : ι → ℝ) (z : Q) : ℝ := Real.sqrt (w * ∑ x ∈ univ.filter (fun x => π x = z), f x ^ 2)

theorem bn0 (f : ι → ℝ) (z : Q) : 0 ≤ bn w π f z := Real.sqrt_nonneg _
theorem bn_sq (hw : 0 ≤ w) (f : ι → ℝ) (z : Q) : bn w π f z ^ 2 = w * ∑ x ∈ univ.filter (fun x => π x = z), f x ^ 2 :=
  Real.sq_sqrt (mul_nonneg hw (sum_nonneg fun _ _ => sq_nonneg _))

/-- Cauchy-Schwarz over one block. -/
theorem in1 (hw : 0 ≤ w) (f g : ι → ℝ) (z : Q) : |w * ∑ x ∈ univ.filter (fun x => π x = z), f x * g x| ≤ bn w π f z * bn w π g z := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (bn0 _ _) (bn0 _ _))
  rw [mul_pow, mul_pow, bn_sq hw, bn_sq hw]
  have := sum_mul_sq_le_sq_mul_sq (univ.filter fun x => π x = z) f g
  calc _ ≤ w ^ 2 * ((∑ x ∈ univ.filter (fun x => π x = z), f x ^ 2) * ∑ x ∈ univ.filter (fun x => π x = z), g x ^ 2) := by gcongr
    _ = _ := by ring

theorem inn (hw : 0 ≤ w) (f g : ι → ℝ) : |w * ∑ x, f x * g x| ≤ ∑ z, bn w π f z * bn w π g z := by
  rw [← sum_fiberwise (s := univ) (g := π) (f := fun x => f x * g x), mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => in1 hw f g z)

theorem bn_add (hw : 0 ≤ w) (f g : ι → ℝ) (z : Q) : bn w π (fun x => f x + g x) z ≤ bn w π f z + bn w π g z := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (bn0 _ _) (bn0 _ _), ?_⟩
  have h1 : w * ∑ x ∈ univ.filter (fun x => π x = z), (f x + g x) ^ 2 =
      bn w π f z ^ 2 + 2 * (w * ∑ x ∈ univ.filter (fun x => π x = z), f x * g x) + bn w π g z ^ 2 := by
    rw [bn_sq hw, bn_sq hw]
    simp only [add_sq, sum_add_distrib, mul_add, mul_assoc, ← mul_sum]; ring
  rw [h1]
  have := (le_abs_self _).trans (in1 (π := π) hw f g z)
  nlinarith

theorem bn_mul (hw : 0 ≤ w) (c : ℝ) (f : ι → ℝ) (z : Q) : bn w π (fun x => c * f x) z = |c| * bn w π f z := by
  have h1 : bn w π (fun x => c * f x) z ^ 2 = (|c| * bn w π f z) ^ 2 := by
    rw [mul_pow, bn_sq hw, bn_sq hw, sq_abs]; simp only [mul_pow, ← mul_sum]; ring
  exact (pow_left_inj₀ (bn0 _ _) (mul_nonneg (abs_nonneg _) (bn0 _ _)) two_ne_zero).1 h1

theorem bn_zero (z : Q) : bn w π (fun _ : ι => 0) z = 0 := by simp [bn]

theorem bn_sum (hw : 0 ≤ w) (s : Finset κ) (F : κ → ι → ℝ) (z : Q) : bn w π (fun x => ∑ k ∈ s, F k x) z ≤ ∑ k ∈ s, bn w π (F k) z := by
  induction s using Finset.induction_on with
  | empty => simp [bn]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (bn_add hw _ _ z).trans (add_le_add le_rfl ih)

/-- decay away from the block `y`. -/
def Dc (d : Q → Q → ℕ) (w : ℝ) (π : ι → Q) (C δ : ℝ) (f : ι → ℝ) (y : Q) : Prop := ∀ z, bn w π f z ≤ C * Real.exp (-δ * (d z y : ℝ))

theorem Dc.mono {C C' δ δ' : ℝ} {f : ι → ℝ} {y : Q} (h : Dc d w π C δ f y) (h1 : C ≤ C') (h2 : δ' ≤ δ) (h0 : 0 ≤ C) : Dc d w π C' δ' f y := fun z =>
  (h z).trans (ex_mono h2 h1 h0 (Nat.cast_nonneg _))

/-- two decaying factors. -/
theorem ex2 (hQ : Cubes Q d) {δ : ℝ} (hδ : 0 < δ) (y y' : Q) : ∑ z, Real.exp (-δ * (d z y : ℝ)) * Real.exp (-δ * (d z y' : ℝ)) ≤ Ssh (δ / 2) * Real.exp (-(δ / 2) * (d y y' : ℝ)) := by
  calc _ ≤ ∑ z, Real.exp (-(δ / 2) * (d y z : ℝ)) * Real.exp (-(δ / 2) * (d y y' : ℝ)) := sum_le_sum fun z _ => by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : (d y y' : ℝ) ≤ (d y z : ℝ) + (d z y' : ℝ) := by exact_mod_cast hQ.tri y z y'
        have h2 : (d z y : ℝ) = (d y z : ℝ) := by rw [hQ.symm]
        have h3 : (0 : ℝ) ≤ (d z y' : ℝ) := Nat.cast_nonneg _
        rw [h2]; nlinarith
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (shell hQ (by positivity) y) (Real.exp_pos _).le

/-- the scalar product of two decaying fields. -/
theorem Dc.inn (hQ : Cubes Q d) (hw : 0 ≤ w) {C C' δ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') {f g : ι → ℝ} {y y' : Q} (hf : Dc d w π C δ f y) (hg : Dc d w π C' δ g y') :
    |w * ∑ x, f x * g x| ≤ C * C' * Ssh (δ / 2) * Real.exp (-(δ / 2) * (d y y' : ℝ)) := by
  refine (LitG.inn (π := π) hw f g).trans ?_
  calc _ ≤ ∑ z, C * C' * (Real.exp (-δ * (d z y : ℝ)) * Real.exp (-δ * (d z y' : ℝ))) := sum_le_sum fun z _ =>
        (mul_le_mul (hf z) (hg z) (bn0 _ _) (by positivity)).trans (le_of_eq (by ring))
    _ ≤ C * C' * (Ssh (δ / 2) * Real.exp (-(δ / 2) * (d y y' : ℝ))) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ex2 hQ hδ y y') (by positivity)
    _ = _ := by ring

/-- a sum over labels, at most `n₀` per block. -/
theorem lab {n₀ : ℕ} (cb : κ → Q) (hn : ∀ q, (univ.filter fun k => cb k = q).card ≤ n₀) (f : Q → ℝ) (hf : ∀ q, 0 ≤ f q) : ∑ k, f (cb k) ≤ n₀ * ∑ q, f q := by
  rw [← sum_fiberwise (s := univ) (g := cb), mul_sum]
  refine sum_le_sum fun q _ => ?_
  calc _ = ∑ k ∈ univ.filter (fun k => cb k = q), f q := sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
    _ = ((univ.filter fun k => cb k = q).card : ℝ) * f q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn q) (hf q)

/-- the product of two matrices with decay. -/
theorem mm (hQ : Cubes Q d) {n₀ : ℕ} (cb : κ → Q) (hn : ∀ q, (univ.filter fun k => cb k = q).card ≤ n₀) {C C' δ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') {a b : κ → ℝ} {y y' : Q}
    (ha : ∀ k, |a k| ≤ C * Real.exp (-δ * (d (cb k) y : ℝ))) (hb : ∀ k, |b k| ≤ C' * Real.exp (-δ * (d (cb k) y' : ℝ))) :
    ∑ k, |a k| * |b k| ≤ C * C' * (n₀ * Ssh (δ / 2)) * Real.exp (-(δ / 2) * (d y y' : ℝ)) := by
  calc _ ≤ ∑ k, C * C' * (Real.exp (-δ * (d (cb k) y : ℝ)) * Real.exp (-δ * (d (cb k) y' : ℝ))) := sum_le_sum fun k _ =>
        (mul_le_mul (ha k) (hb k) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    _ ≤ C * C' * (n₀ * ∑ q, Real.exp (-δ * (d q y : ℝ)) * Real.exp (-δ * (d q y' : ℝ))) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (lab cb hn (fun q => Real.exp (-δ * (d q y : ℝ)) * Real.exp (-δ * (d q y' : ℝ))) fun q => by positivity) (by positivity)
    _ ≤ C * C' * (n₀ * (Ssh (δ / 2) * Real.exp (-(δ / 2) * (d y y' : ℝ)))) := by gcongr; exact ex2 hQ hδ y y'
    _ = _ := by ring

theorem mm' (hQ : Cubes Q d) {n₀ : ℕ} (cb : κ → Q) (hn : ∀ q, (univ.filter fun k => cb k = q).card ≤ n₀) {C C' δ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') {a b : κ → ℝ} {y y' : Q}
    (ha : ∀ k, |a k| ≤ C * Real.exp (-δ * (d (cb k) y : ℝ))) (hb : ∀ k, |b k| ≤ C' * Real.exp (-δ * (d (cb k) y' : ℝ))) :
    |∑ k, a k * b k| ≤ C * C' * (n₀ * Ssh (δ / 2)) * Real.exp (-(δ / 2) * (d y y' : ℝ)) :=
  (abs_sum_le_sum_abs _ _).trans ((le_of_eq (sum_congr rfl fun k _ => abs_mul _ _)).trans (mm hQ cb hn hδ hC hC' ha hb))

/-- decaying coefficients of decaying fields. -/
theorem Dc.lin (hQ : Cubes Q d) (hw : 0 ≤ w) {n₀ : ℕ} (cb : κ → Q) (hn : ∀ q, (univ.filter fun k => cb k = q).card ≤ n₀) {C C' δ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') {a : κ → ℝ} {F : κ → ι → ℝ} {y : Q}
    (ha : ∀ k, |a k| ≤ C * Real.exp (-δ * (d (cb k) y : ℝ))) (hF : ∀ k, Dc d w π C' δ (F k) (cb k)) :
    Dc d w π (C * C' * (n₀ * Ssh (δ / 2))) (δ / 2) (fun x => ∑ k, a k * F k x) y := fun z => by
  refine (bn_sum hw univ (fun k x => a k * F k x) z).trans ?_
  have h1 := mm hQ cb hn hδ hC' hC (a := fun k => bn w π (F k) z) (b := a) (y := z) (y' := y) (fun k => by rw [abs_of_nonneg (bn0 _ _), hQ.symm]; exact hF k z) ha
  calc _ = ∑ k, |bn w π (F k) z| * |a k| := sum_congr rfl fun k _ => by rw [bn_mul hw, abs_of_nonneg (bn0 _ _), mul_comm]
    _ ≤ _ := h1.trans (le_of_eq (by ring))

/-- the ceiling of a matrix with decay. -/
theorem ceil (hQ : Cubes Q d) {n₀ : ℕ} (cb : κ → Q) (hn : ∀ q, (univ.filter fun k => cb k = q).card ≤ n₀) {C δ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {B : κ → κ → ℝ}
    (hB : ∀ k k', |B k k'| ≤ C * Real.exp (-δ * (d (cb k) (cb k') : ℝ))) (x : κ → ℝ) : ∑ k, ∑ k', x k * B k k' * x k' ≤ C * (n₀ * Ssh δ) * ∑ k, x k ^ 2 := by
  have h1 : ∀ k, ∑ k', |B k k'| ≤ C * (n₀ * Ssh δ) := fun k => by
    calc _ ≤ ∑ k', C * Real.exp (-δ * (d (cb k) (cb k') : ℝ)) := sum_le_sum fun k' _ => hB k k'
      _ ≤ _ := by
        rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hC
        exact (lab cb hn (fun q => Real.exp (-δ * (d (cb k) q : ℝ))) fun q => (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (shell hQ hδ _) (Nat.cast_nonneg _))
  have h2 : ∀ k', ∑ k, |B k k'| ≤ C * (n₀ * Ssh δ) := fun k' => by
    calc _ ≤ ∑ k, C * Real.exp (-δ * (d (cb k') (cb k) : ℝ)) := sum_le_sum fun k _ => by rw [hQ.symm (cb k')]; exact hB k k'
      _ ≤ _ := by
        rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hC
        exact (lab cb hn (fun q => Real.exp (-δ * (d (cb k') q : ℝ))) fun q => (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (shell hQ hδ _) (Nat.cast_nonneg _))
  calc _ ≤ ∑ k, ∑ k', (|B k k'| * x k ^ 2 / 2 + |B k k'| * x k' ^ 2 / 2) := sum_le_sum fun k _ => sum_le_sum fun k' _ => by
        have h3 : x k * B k k' * x k' ≤ |B k k'| * (|x k| * |x k'|) := (le_abs_self _).trans (le_of_eq (by rw [abs_mul, abs_mul]; ring))
        have h4 : |x k| * |x k'| ≤ x k ^ 2 / 2 + x k' ^ 2 / 2 := by nlinarith [sq_nonneg (|x k| - |x k'|), sq_abs (x k), sq_abs (x k')]
        exact h3.trans ((mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (le_of_eq (by ring)))
    _ = (∑ k, (∑ k', |B k k'|) * x k ^ 2) / 2 + (∑ k', (∑ k, |B k k'|) * x k' ^ 2) / 2 := by
        simp only [sum_add_distrib, sum_mul, sum_div]; rw [add_right_inj]; exact sum_comm
    _ ≤ (∑ k, C * (n₀ * Ssh δ) * x k ^ 2) / 2 + (∑ k', C * (n₀ * Ssh δ) * x k' ^ 2) / 2 := by
        gcongr with k _ k' _
        · exact h1 k
        · exact h2 k'
    _ = _ := by rw [← mul_sum]; ring

/-- a value of a decaying field, in the square form. -/
theorem Dc.of_sq (hw : 0 ≤ w) {C δ : ℝ} (hC : 0 ≤ C) {f : ι → ℝ} {y : Q} (h : ∀ z, w * ∑ x ∈ univ.filter (fun x => π x = z), f x ^ 2 ≤ C * Real.exp (-δ * (d z y : ℝ))) :
    Dc d w π (Real.sqrt C) (δ / 2) f y := fun z => by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (h z).trans (le_of_eq ?_)⟩
  rw [mul_pow, Real.sq_sqrt hC, ← Real.exp_nat_mul]; congr 2; push_cast; ring

end Dec

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.ceil
#print axioms PaperLean.LitG.Dc.lin
#print axioms PaperLean.LitG.Dc.of_sq
