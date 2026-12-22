import PaperCndF
import PaperMinProof
import PaperAvProof
import PaperUnitProof
import PaperCenProof
import PaperSchProof
import PaperComProof
import PaperFlowProof

/-!
# Cutoffs imply windows: `cutWin : CutWin` (no hypotheses)

Parts: A, B links and fields of a step in the axial gauge, the average of the links of a face, the next lattice; C the conditions of the next lattice (`WiP.next`); D the folded radial data near the base site; E, F the comparison of two critical configurations with a weight, the constant configuration;
G **the common estimate `WiP.cen`**: if the conditions of the lattice of height `h` hold in the ball of the centre, the centre over the block is nearly constant; H the assembly.
-/

/-!
# Links of a step in the axial gauge: sizes of the links from the plaquettes, the average of the links of a face (steps 2, 3 of `CutWin`)
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)

/-! ## the size of a link -/

/-- the distance of a link to 1. -/
def sz (w : Circle) : ℝ := ‖(w : ℂ) - 1‖

theorem sz_nn (w : Circle) : 0 ≤ sz w := norm_nonneg _
theorem sz_one : sz 1 = 0 := by simp [sz]
theorem sz_mul (v w : Circle) : sz (v * w) ≤ sz v + sz w := by
  unfold sz
  have e : ((v * w : Circle) : ℂ) - 1 = (v : ℂ) * ((w : ℂ) - 1) + ((v : ℂ) - 1) := by rw [Circle.coe_mul]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Circle.norm_coe, one_mul]; linarith
theorem sz_inv (w : Circle) : sz w⁻¹ = sz w := by
  unfold sz
  have e : ((w⁻¹ : Circle) : ℂ) - 1 = -(((w⁻¹ : Circle) : ℂ) * ((w : ℂ) - 1)) := by
    rw [mul_sub, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]; ring
  rw [e, norm_neg, norm_mul, Circle.norm_coe, one_mul]
theorem sz_le_of {v w : Circle} {a b : ℝ} (h1 : sz (v * w⁻¹) ≤ a) (h2 : sz w ≤ b) : sz v ≤ a + b := by
  have := sz_mul (v * w⁻¹) w
  rw [inv_mul_cancel_right] at this; linarith
theorem sz_tri {u v w : Circle} {a b : ℝ} (h1 : sz (u * v⁻¹) ≤ a) (h2 : sz (v * w⁻¹) ≤ b) : sz (u * w⁻¹) ≤ a + b := by
  have := sz_mul (u * v⁻¹) (v * w⁻¹)
  have e : u * v⁻¹ * (v * w⁻¹) = u * w⁻¹ := by rw [mul_assoc, inv_mul_cancel_left]
  rw [e] at this; linarith
theorem sz_comm (u v : Circle) : sz (u * v⁻¹) = sz (v * u⁻¹) := by rw [← sz_inv (u * v⁻¹), mul_inv_rev, inv_inv]

theorem coe_exp_arg (w : Circle) : (w : ℂ) = Complex.exp (Complex.I * (Complex.arg (w : ℂ) : ℝ)) := by
  have h := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [mul_comm]; exact h.symm

theorem sz_arg (w : Circle) : sz w ≤ |Complex.arg (w : ℂ)| := by
  unfold sz
  conv_lhs => rw [coe_exp_arg w]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have := Real.abs_sin_le_abs (x := Complex.arg (w : ℂ) / 2)
  rw [abs_div, abs_two] at this; linarith

theorem arg_sz (w : Circle) : |Complex.arg (w : ℂ)| ≤ 2 * sz w := by
  have h1 : sz w = 2 * |Real.sin (Complex.arg (w : ℂ) / 2)| := by
    unfold sz
    conv_lhs => rw [coe_exp_arg w]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  set θ := Complex.arg (w : ℂ) with hθ
  have h2 : |θ| ≤ Real.pi := Complex.abs_arg_le_pi _
  have h3 : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h] at h2 ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
    · rw [abs_of_nonpos h] at h2 ⊢
      rw [neg_div, Real.sin_neg]
      exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos]))
  have h4 := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
  have h5 : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
  rw [h5] at h4
  have h6 : |θ| / 4 ≤ |θ| / Real.pi := div_le_div_of_nonneg_left (abs_nonneg _) Real.pi_pos Real.pi_le_four
  rw [h1, h3]; linarith

theorem sz_exp (a : ℝ) : sz (Circle.exp a) ≤ |a| := by
  unfold sz
  rw [Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have := Real.abs_sin_le_abs (x := a / 2)
  rw [abs_div, abs_two] at this; linarith

theorem sz_mul_norm (w : Circle) (z : ℂ) : ‖(w : ℂ) * z - z‖ = sz w * ‖z‖ := by
  unfold sz; rw [← norm_mul]; congr 1; ring

/-- products of links that are close one by one. -/
theorem sz_prod {ι : Type} (J : Finset ι) (f g : ι → Circle) {a : ι → ℝ} (h : ∀ j ∈ J, sz (f j * (g j)⁻¹) ≤ a j) : sz ((∏ j ∈ J, f j) * (∏ j ∈ J, g j)⁻¹) ≤ ∑ j ∈ J, a j := by
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  induction J using Finset.induction_on with
  | empty => simp [sz_one]
  | insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (sz_mul _ _).trans (add_le_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-! ## plaquettes -/

section
variable {n : ℕ} [NeZero n]

/-- two parallel links of a plaquette. -/
theorem pl_step (u : Bo n → Circle) (x : Si n) {μ ν : Fin 3} (hne : μ ≠ ν) {Ω : ℝ} (h : ∀ d : HiggsIF.Dir2, sz (CeP.plC u (x, d)) ≤ Ω) :
    sz (u (x + ev n μ, ν) * (u (x, ν))⁻¹) ≤ Ω + sz (u (x, μ)) + sz (u (x + ev n ν, μ)) := by
  rcases lt_or_gt_of_ne hne with hl | hl
  · have h1 := h ⟨(μ, ν), hl⟩
    have e : u (x + ev n μ, ν) * (u (x, ν))⁻¹ = CeP.plC u (x, ⟨(μ, ν), hl⟩) * (u (x, μ))⁻¹ * u (x + ev n ν, μ) := by
      apply Circle.ext
      simp only [CeP.plC, Circle.coe_mul, Circle.coe_inv]
      have := Circle.coe_ne_zero (u (x, μ)); have := Circle.coe_ne_zero (u (x + ev n ν, μ))
      field_simp
    rw [e]
    have h2 := sz_mul (CeP.plC u (x, ⟨(μ, ν), hl⟩) * (u (x, μ))⁻¹) (u (x + ev n ν, μ))
    have h3 := sz_mul (CeP.plC u (x, ⟨(μ, ν), hl⟩)) (u (x, μ))⁻¹
    rw [sz_inv] at h3
    linarith
  · have h1 := h ⟨(ν, μ), hl⟩
    have e : u (x + ev n μ, ν) * (u (x, ν))⁻¹ = (CeP.plC u (x, ⟨(ν, μ), hl⟩))⁻¹ * u (x + ev n ν, μ) * (u (x, μ))⁻¹ := by
      apply Circle.ext
      simp only [CeP.plC, Circle.coe_mul, Circle.coe_inv]
      have := Circle.coe_ne_zero (u (x, μ)); have := Circle.coe_ne_zero (u (x + ev n ν, μ)); have := Circle.coe_ne_zero (u (x, ν)); have := Circle.coe_ne_zero (u (x + ev n μ, ν))
      field_simp
    rw [e]
    have h2 := sz_mul ((CeP.plC u (x, ⟨(ν, μ), hl⟩))⁻¹ * u (x + ev n ν, μ)) (u (x, μ))⁻¹
    have h3 := sz_mul (CeP.plC u (x, ⟨(ν, μ), hl⟩))⁻¹ (u (x + ev n ν, μ))
    rw [sz_inv] at h2 h3
    linarith

/-- a plaquette of links that are close to other links. -/
theorem pl_near (u v : Fin 4 → Circle) {a : ℝ} (h : ∀ i, sz (u i * (v i)⁻¹) ≤ a) : sz (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) ≤ sz (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹) + 4 * a := by
  have e : u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹ = v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ * (u 0 * (v 0)⁻¹) * (u 1 * (v 1)⁻¹) * (u 2 * (v 2)⁻¹)⁻¹ * (u 3 * (v 3)⁻¹)⁻¹ := by
    apply Circle.ext
    simp only [Circle.coe_mul, Circle.coe_inv]
    have := fun i => Circle.coe_ne_zero (v i); have := fun i => Circle.coe_ne_zero (u i)
    field_simp
  rw [e]
  have h1 := sz_mul (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ * (u 0 * (v 0)⁻¹) * (u 1 * (v 1)⁻¹) * (u 2 * (v 2)⁻¹)⁻¹) (u 3 * (v 3)⁻¹)⁻¹
  have h2 := sz_mul (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ * (u 0 * (v 0)⁻¹) * (u 1 * (v 1)⁻¹)) (u 2 * (v 2)⁻¹)⁻¹
  have h3 := sz_mul (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ * (u 0 * (v 0)⁻¹)) (u 1 * (v 1)⁻¹)
  have h4 := sz_mul (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹) (u 0 * (v 0)⁻¹)
  rw [sz_inv] at h1 h2
  linarith [h 0, h 1, h 2, h 3]

end

/-! ## links in a block -/

section
variable {n : ℕ} [NeZero n]

theorem step1 (y : Si n) (r : Offs) (μ : Fin 3) (h : (r μ : ℕ) < 4) : pt y r + ev (5 * n) μ = pt y (Function.update r μ ⟨r μ + 1, by omega⟩) := by
  have := AvP.pt_step y r μ 1 (by omega)
  rwa [one_smul] at this

/-- a walk along one direction in a block: a function that changes by at most `a` in every step changes by at most `4 a`. -/
theorem walk1 (F : Offs → Offs → Prop) (μ : Fin 3) (r : Offs) (G : Offs → ℝ) {a B : ℝ} (ha : 0 ≤ a) (h0 : G (Function.update r μ 0) ≤ B)
    (h : ∀ r' : Offs, (∀ i, i ≠ μ → r' i = r i) → ∀ hr : (r' μ : ℕ) < 4, G (Function.update r' μ ⟨r' μ + 1, by omega⟩) ≤ G r' + a) : G r ≤ B + 4 * a := by
  have key : ∀ m : ℕ, ∀ hm : m < 5, G (Function.update r μ ⟨m, hm⟩) ≤ B + m * a := by
    intro m
    induction m with
    | zero => intro hm; simpa using h0
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h (Function.update r μ ⟨m, by omega⟩) (fun i hi => Function.update_of_ne hi _ _) (by simp only [Function.update_self]; omega)
      simp only [Function.update_self, Function.update_idem] at h2
      push_cast; linarith
  have h1 := key (r μ) (r μ).isLt
  have e : Function.update r μ ⟨(r μ : ℕ), (r μ).isLt⟩ = r := Function.update_eq_self μ r
  rw [e] at h1
  have h2 : ((r μ : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (r μ : ℕ) ≤ 4)
  nlinarith

theorem tree1 {u : Bo (5 * n) → Circle} (hu : ∀ b ∈ treeB n, u b = 1) (y : Si n) (r : Offs) (μ : Fin 3) (h : (r μ : ℕ) < 4) (h0 : ∀ i, i < μ → (r i : ℕ) = 0) : u (pt y r, μ) = 1 :=
  hu _ ⟨by simp only [AvP.off_pt]; omega, fun i hi => by simp only [AvP.off_pt]; exact h0 i hi⟩

/-- **links inside a block** in the axial gauge: at most 8 times the largest plaquette. -/
theorem inner {u : Bo (5 * n) → Circle} (hu : ∀ b ∈ treeB n, u b = 1) (y : Si n) {Ω : ℝ} (hΩ : 0 ≤ Ω) (hp : ∀ x d, bl x = y → sz (CeP.plC u (x, d)) ≤ Ω) (r : Offs) (μ : Fin 3) (hr : (r μ : ℕ) < 4) :
    sz (u (pt y r, μ)) ≤ 8 * Ω := by
  have hq : ∀ (r : Offs) (d : HiggsIF.Dir2), sz (CeP.plC u (pt y r, d)) ≤ Ω := fun r d => hp _ d (AvP.bl_pt y r)
  -- one step in the direction 0
  have s0 : ∀ (r : Offs) (ν : Fin 3), ν ≠ 0 → (r ν : ℕ) < 4 → ∀ h : (r 0 : ℕ) < 4, sz (u (pt y (Function.update r 0 ⟨r 0 + 1, by omega⟩), ν)) ≤ sz (u (pt y r, ν)) + Ω := by
    intro r ν hν hrν h
    have h1 := pl_step u (pt y r) hν.symm (hq r)
    rw [step1 y r 0 h, step1 y r ν hrν, tree1 hu y r 0 h (fun i hi => absurd hi (by omega)),
      tree1 hu y _ 0 (by rw [Function.update_of_ne hν.symm]; exact h) (fun i hi => absurd hi (by omega)), sz_one] at h1
    have := sz_le_of h1 le_rfl
    linarith
  have s1 : ∀ (r : Offs), (r 0 : ℕ) = 0 → (r 2 : ℕ) < 4 → ∀ h : (r 1 : ℕ) < 4, sz (u (pt y (Function.update r 1 ⟨r 1 + 1, by omega⟩), 2)) ≤ sz (u (pt y r, 2)) + Ω := by
    intro r h0 h2 h
    have h1 := pl_step u (pt y r) (show (1 : Fin 3) ≠ 2 by decide) (hq r)
    have c1 : ∀ i : Fin 3, i < 1 → (r i : ℕ) = 0 := fun i hi => by
      have : i = 0 := by omega
      subst this; exact h0
    have c2 : ∀ i : Fin 3, i < 1 → (Function.update r 2 ⟨r 2 + 1, by omega⟩ i : ℕ) = 0 := fun i hi => by
      have : i = 0 := by omega
      subst this; rw [Function.update_of_ne (by decide)]; exact h0
    rw [step1 y r 1 h, step1 y r 2 h2, tree1 hu y r 1 h c1, tree1 hu y _ 1 (by rw [Function.update_of_ne (by decide)]; exact h) c2, sz_one] at h1
    have := sz_le_of h1 le_rfl
    linarith
  fin_cases μ
  · rw [show u (pt y r, (⟨0, by omega⟩ : Fin 3)) = 1 from tree1 hu y r 0 hr (fun i hi => absurd hi (by omega)), sz_one]; positivity
  · have h1 : sz (u (pt y (Function.update r 0 0), 1)) ≤ 0 := by
      rw [tree1 hu y _ 1 (by rw [Function.update_of_ne (by decide)]; exact hr) (fun i hi => by
        have : i = 0 := by omega
        subst this; simp), sz_one]
    have h2 := walk1 (fun _ _ => True) 0 r (fun r => sz (u (pt y r, 1))) hΩ h1 fun r' hr' h => s0 r' 1 (by decide) (by rw [hr' 1 (by decide)]; exact hr) h
    show sz (u (pt y r, 1)) ≤ _
    linarith
  · have hr2 : (r 2 : ℕ) < 4 := hr
    have h1 : sz (u (pt y (Function.update (Function.update r 0 0) 1 0), 2)) ≤ 0 := by
      rw [tree1 hu y _ 2 (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hr2) (fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [Function.update_of_ne (by decide)]; simp
        · simp), sz_one]
    have h2 := walk1 (fun _ _ => True) 1 (Function.update r 0 0) (fun r => sz (u (pt y r, 2))) hΩ h1 fun r' hr' h =>
      s1 r' (by rw [hr' 0 (by decide)]; simp) (by rw [hr' 2 (by decide), Function.update_of_ne (by decide)]; exact hr2) h
    have h3 := walk1 (fun _ _ => True) 0 r (fun r => sz (u (pt y r, 2))) hΩ h2 fun r' hr' h => s0 r' 2 (by decide) (by rw [hr' 2 (by decide)]; exact hr2) h
    show sz (u (pt y r, 2)) ≤ _
    linarith

/-- the offset of the reference bond. -/
def ro (μ : Fin 3) : Offs := fun i => if i = μ then 4 else 0
theorem refB_pt (y : Si n) (r : Offs) (μ : Fin 3) : refB (pt y r, μ) = (pt y (ro μ), μ) := by
  unfold refB ro; simp only [AvP.bl_pt]

/-- a face bond ends in the next block. -/
theorem step2 (y : Si n) (r : Offs) (μ : Fin 3) (h : (r μ : ℕ) = 4) : pt y r + ev (5 * n) μ = pt (y + ev n μ) (Function.update r μ 0) := by
  have := AvP.pt_step' y r μ 1 (by omega) (by omega)
  rw [one_smul] at this
  rw [this]; congr 2
  exact Fin.ext (by show (r μ : ℕ) + 1 - 5 = 0; omega)

/-- **links across a face**, relative to the reference bond. -/
theorem face {u : Bo (5 * n) → Circle} (y : Si n) (μ : Fin 3) {Ω A : ℝ} (hΩ : 0 ≤ Ω) (hA : 0 ≤ A) (hp : ∀ x d, bl x = y → sz (CeP.plC u (x, d)) ≤ Ω)
    (h1 : ∀ (r : Offs) ν, (r ν : ℕ) < 4 → sz (u (pt y r, ν)) ≤ A) (h2 : ∀ (r : Offs) ν, (r ν : ℕ) < 4 → sz (u (pt (y + ev n μ) r, ν)) ≤ A) (r : Offs) (hr : (r μ : ℕ) = 4) :
    sz (u (pt y r, μ) * (u (pt y (ro μ), μ))⁻¹) ≤ 8 * (Ω + 2 * A) := by
  set c := u (pt y (ro μ), μ) with hc
  have s1 : ∀ (r : Offs) (ν : Fin 3), ν ≠ μ → (r μ : ℕ) = 4 → ∀ h : (r ν : ℕ) < 4, sz (u (pt y (Function.update r ν ⟨r ν + 1, by omega⟩), μ) * c⁻¹) ≤ sz (u (pt y r, μ) * c⁻¹) + (Ω + 2 * A) := by
    intro r ν hν hrμ h
    have h3 := pl_step u (pt y r) hν (fun d => hp _ d (AvP.bl_pt y r))
    rw [step1 y r ν h, step2 y r μ hrμ] at h3
    have h4 := h1 r ν h
    have h5 := h2 (Function.update r μ 0) ν (by rw [Function.update_of_ne hν]; exact h)
    have h6 := sz_tri h3 (le_refl (sz (u (pt y r, μ) * c⁻¹)))
    linarith
  obtain ⟨ν₁, ν₂, n1, n2, n3⟩ : ∃ ν₁ ν₂ : Fin 3, ν₁ ≠ μ ∧ ν₂ ≠ μ ∧ ∀ i, i ≠ μ → i = ν₁ ∨ i = ν₂ := by
    fin_cases μ
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have e0 : Function.update (Function.update r ν₁ 0) ν₂ 0 = ro μ := by
    funext i
    unfold ro
    by_cases hi : i = μ
    · subst hi
      rw [Function.update_of_ne n2.symm, Function.update_of_ne n1.symm, if_pos rfl]
      exact Fin.ext hr
    · rw [if_neg hi]
      rcases n3 i hi with rfl | rfl
      · by_cases h : i = ν₂
        · subst h; simp
        · rw [Function.update_of_ne h]; simp
      · simp
  have hΩA : 0 ≤ Ω + 2 * A := by positivity
  have h3 := walk1 (fun _ _ => True) ν₂ (Function.update r ν₁ 0) (fun r => sz (u (pt y r, μ) * c⁻¹)) (B := 0) hΩA (by
      show sz (u (pt y (Function.update (Function.update r ν₁ 0) ν₂ 0), μ) * c⁻¹) ≤ 0
      rw [e0, mul_inv_cancel, sz_one]) fun r' hr' h => s1 r' ν₂ n2 (by rw [hr' μ n2.symm, Function.update_of_ne n1.symm]; exact hr) h
  have h4 := walk1 (fun _ _ => True) ν₁ r (fun r => sz (u (pt y r, μ) * c⁻¹)) hΩA h3 fun r' hr' h => s1 r' ν₁ n1 (by rw [hr' μ n1.symm]; exact hr) h
  have : sz (u (pt y r, μ) * c⁻¹) ≤ _ := h4
  linarith

end

/-! ## the average of the links of a face -/

section
variable {n : ℕ} [NeZero n]

theorem norm_lnb {w : ℂ} (hw : ‖w‖ = 1) : ‖lnb w‖ = |w.arg| := by
  unfold lnb
  split_ifs with h
  · rw [hw, Real.log_one, h, Complex.ofReal_zero, zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [Complex.log, hw, Real.log_one, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- `|exp w - 1| ≤ |w|` for imaginary `w`. -/
theorem exp_im {w : ℂ} (hw : w.re = 0) : ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  have e : w = Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hw]
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have := Real.abs_sin_le_abs (x := w.im / 2)
  rw [abs_div, abs_two] at this; linarith

/-- the run of 5 links as an element of the circle. -/
def runC (u : Bo (5 * n) → Circle) (x : Si (5 * n)) (μ : Fin 3) : Circle := ∏ j ∈ range 5, u (x + j • ev (5 * n) μ, μ)
theorem runC_coe (u : Bo (5 * n) → Circle) (x : Si (5 * n)) (μ : Fin 3) : (runC u x μ : ℂ) = run (cl u) x μ 5 := by
  unfold runC run cl
  exact map_prod Circle.coeHom (fun j => u (x + j • ev (5 * n) μ, μ)) (range 5)

/-- a run of 5 links across a face is close to the reference link of the face. -/
theorem run_ref {u : Bo (5 * n) → Circle} (y : Si n) (μ : Fin 3) {A B : ℝ} (hA : 0 ≤ A) (h1 : ∀ (r : Offs) ν, (r ν : ℕ) < 4 → sz (u (pt y r, ν)) ≤ A)
    (h2 : ∀ (r : Offs) ν, (r ν : ℕ) < 4 → sz (u (pt (y + ev n μ) r, ν)) ≤ A) (h3 : ∀ r : Offs, (r μ : ℕ) = 4 → sz (u (pt y r, μ) * (u (pt y (ro μ), μ))⁻¹) ≤ B) (r : Offs) :
    sz (runC u (pt y r) μ * (u (pt y (ro μ), μ))⁻¹) ≤ 5 * A + B := by
  set c := u (pt y (ro μ), μ) with hc
  have hB : 0 ≤ B := (sz_nn _).trans (h3 (ro μ) (by simp [ro]))
  have hr := (r μ).isLt
  have h4 := sz_prod (range 5) (fun j => u (pt y r + j • ev (5 * n) μ, μ)) (fun j => if j = 4 - (r μ : ℕ) then c else 1) (a := fun j => A + if j = 4 - (r μ : ℕ) then B else 0) fun j hj => by
    have hj := Finset.mem_range.1 hj
    rcases lt_trichotomy ((r μ : ℕ) + j) 4 with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), inv_one, mul_one, add_zero, AvP.pt_step y r μ j (by omega)]
      exact h1 _ _ (by simp only [Function.update_self]; exact h)
    · rw [if_pos (by omega), if_pos (by omega), AvP.pt_step y r μ j (by omega)]
      have := h3 (Function.update r μ ⟨r μ + j, by omega⟩) (by simp only [Function.update_self]; exact h)
      linarith
    · rw [if_neg (by omega), if_neg (by omega), inv_one, mul_one, add_zero, AvP.pt_step' y r μ j (by omega) (by omega)]
      exact h2 _ _ (by simp only [Function.update_self]; omega)
  have e1 : (∏ j ∈ range 5, if j = 4 - (r μ : ℕ) then c else 1) = c := by
    rw [Finset.prod_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
  have e2 : (∑ j ∈ range 5, (A + if j = 4 - (r μ : ℕ) then B else 0)) = 5 * A + B := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]; simp
  rw [e1, e2] at h4
  exact h4

/-- **the average of the links of a face** is close to every link across the face. -/
theorem avu_ref {u : Bo (5 * n) → Circle} (hu : Axial (cl u)) (y : Si n) (μ : Fin 3) {A B : ℝ} (hA : 0 ≤ A) (h1 : ∀ (r : Offs) ν, (r ν : ℕ) < 4 → sz (u (pt y r, ν)) ≤ A)
    (h2 : ∀ (r : Offs) ν, (r ν : ℕ) < 4 → sz (u (pt (y + ev n μ) r, ν)) ≤ A) (h3 : ∀ r : Offs, (r μ : ℕ) = 4 → sz (u (pt y r, μ) * (u (pt y (ro μ), μ))⁻¹) ≤ B) (r : Offs) (hr : (r μ : ℕ) = 4) :
    sz (u (pt y r, μ) * (avuC u (y, μ))⁻¹) ≤ 25 * A + 6 * B := by
  set c := u (pt y (ro μ), μ) with hc
  have hrun := run_ref y μ hA h1 h2 h3
  -- the loops
  have hl : ∀ t : Offs, loop (cl u) (y, μ) t = ((runC u (pt y t) μ * (runC u (corner y) μ)⁻¹ : Circle) : ℂ) := fun t => by
    unfold loop
    rw [hu, hu, Circle.coe_mul, Circle.coe_inv, runC_coe, runC_coe]; simp
  have hl2 : ∀ t : Offs, ‖lnb (loop (cl u) (y, μ) t)‖ ≤ 4 * (5 * A + B) := fun t => by
    rw [norm_lnb (by rw [hl]; exact Circle.norm_coe _), hl]
    refine (arg_sz _).trans ?_
    have h4 := sz_tri (hrun t) (le_of_eq_of_le (sz_comm _ _) (hrun fun _ => 0))
    have : sz (runC u (pt y t) μ * (runC u (corner y) μ)⁻¹) ≤ _ := h4
    linarith
  set m : ℂ := (1 / 125 : ℂ) * ∑ t : Offs, lnb (loop (cl u) (y, μ) t) with hm
  have hm1 : ‖m‖ ≤ 4 * (5 * A + B) := by
    rw [hm, norm_mul]
    have h4 : ‖∑ t : Offs, lnb (loop (cl u) (y, μ) t)‖ ≤ 125 * (4 * (5 * A + B)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ => hl2 t).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ]
      have : Fintype.card Offs = 125 := by simp [Offs]
      rw [this, nsmul_eq_mul]; norm_num
    have h5 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
    rw [h5]; linarith
  have hm0 : m.re = 0 := by
    rw [hm, show (1 / 125 : ℂ) = ((1 / 125 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum, Finset.sum_eq_zero fun t _ => AvP.lnb_re (by rw [hl]; exact Circle.norm_coe _), mul_zero]
  have e1 : ((avuC u (y, μ) * (runC u (corner y) μ)⁻¹ : Circle) : ℂ) = Complex.exp m := by
    rw [Circle.coe_mul, Circle.coe_inv, AvP.avuC_coe, runC_coe]
    have := Circle.coe_ne_zero (runC u (corner y) μ)
    rw [runC_coe] at this
    unfold avu
    rw [← hm, mul_comm (run _ _ _ _), mul_assoc]
    show Complex.exp m * (run (cl u) (corner y) μ 5 * (run (cl u) (corner y) μ 5)⁻¹) = _
    rw [mul_inv_cancel₀ this, mul_one]
  have h6 : sz (avuC u (y, μ) * (runC u (corner y) μ)⁻¹) ≤ 4 * (5 * A + B) := by
    unfold sz; rw [e1]; exact (exp_im hm0).trans hm1
  have h7 := sz_tri h6 (hrun fun _ => 0)
  rw [sz_comm] at h7
  have h8 := sz_tri (h3 r hr) h7
  linarith

end

end

end WiP
end PaperLean

/-!
# The next lattice from good blocks (step 3 of `CutWin`), in the axial gauge
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)

theorem s5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
theorem s5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
theorem s5_le : Real.sqrt 5 ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
theorem s5_ge : 2 ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)

section
variable {n : ℕ} [NeZero n]

/-- a block where the conditions hold with the bounds `Ω` (plaquettes) and `t`. -/
structure Gd (u : Bo (5 * n) → Circle) (z : Si (5 * n) → ℂ) (ψ : Si n → ℂ) (Ω t : ℝ) (y : Si n) : Prop where
  pl : ∀ x d, bl x = y → sz (CeP.plC u (x, d)) ≤ Ω
  bd : ∀ x μ, bl x = y → ‖(u (x, μ) : ℂ) * z (x + ev _ μ) - z x‖ ≤ t
  av : ‖ψ y - avz (cl u) z y‖ ≤ t

variable {u : Bo (5 * n) → Circle} {z : Si (5 * n) → ℂ} {ψ : Si n → ℂ} {Ω t : ℝ}

theorem axl (hu : ∀ b ∈ treeB n, u b = 1) : Axial (cl u) := (AvP.axial_iff _).2 fun b hb => by simp [cl, hu b hb]

/-- the field in a block is nearly constant. -/
theorem sc_const (hu : ∀ b ∈ treeB n, u b = 1) {y : Si n} (ht : 0 ≤ t) (hb : ∀ x μ, bl x = y → ‖(u (x, μ) : ℂ) * z (x + ev _ μ) - z x‖ ≤ t) (r : Offs) : ‖z (pt y r) - z (corner y)‖ ≤ 12 * t := by
  set c := z (corner y) with hc
  have s : ∀ (r : Offs) (μ : Fin 3), (∀ i, i < μ → (r i : ℕ) = 0) → ∀ h : (r μ : ℕ) < 4, ‖z (pt y (Function.update r μ ⟨r μ + 1, by omega⟩)) - c‖ ≤ ‖z (pt y r) - c‖ + t := by
    intro r μ h0 h
    have h1 := hb (pt y r) μ (AvP.bl_pt y r)
    rw [tree1 hu y r μ h h0, Circle.coe_one, one_mul, step1 y r μ h] at h1
    have e : z (pt y (Function.update r μ ⟨r μ + 1, by omega⟩)) - c = (z (pt y r) - c) + (z (pt y (Function.update r μ ⟨r μ + 1, by omega⟩)) - z (pt y r)) := by ring
    rw [e]; exact (norm_add_le _ _).trans (by linarith)
  have e0 : Function.update (Function.update (Function.update r 0 0) 1 0) 2 0 = fun _ => 0 := by funext i; fin_cases i <;> rfl
  have h2 := walk1 (fun _ _ => True) 2 (Function.update (Function.update r 0 0) 1 0) (fun r => ‖z (pt y r) - c‖) (B := 0) ht (by
    show ‖z (pt y (Function.update (Function.update (Function.update r 0 0) 1 0) 2 0)) - c‖ ≤ 0
    rw [e0, hc]; unfold corner; rw [sub_self, norm_zero]) fun r' hr' h => s r' 2 (fun i hi => by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · rw [hr' 0 (by decide), Function.update_of_ne (by decide)]; simp
      · rw [hr' 1 (by decide)]; simp) h
  have h1 := walk1 (fun _ _ => True) 1 (Function.update r 0 0) (fun r => ‖z (pt y r) - c‖) ht h2 fun r' hr' h => s r' 1 (fun i hi => by
      have : i = 0 := by omega
      subst this; rw [hr' 0 (by decide)]; simp) h
  have h0 := walk1 (fun _ _ => True) 0 r (fun r => ‖z (pt y r) - c‖) ht h1 fun r' hr' h => s r' 0 (fun i hi => absurd hi (by omega)) h
  have : ‖z (pt y r) - c‖ ≤ _ := h0
  linarith

/-- the average of a nearly constant field. -/
theorem avz_near (hu : ∀ b ∈ treeB n, u b = 1) {y : Si n} {c : ℂ} {a : ℝ} (h : ∀ r, ‖z (pt y r) - c‖ ≤ a) : ‖avz (cl u) z y - (Real.sqrt 5 : ℂ) * c‖ ≤ Real.sqrt 5 * a := by
  have hc : (univ : Finset Offs).card = 125 := by rw [Finset.card_univ]; simp [Offs]
  have e : avz (cl u) z y - (Real.sqrt 5 : ℂ) * c = ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ∑ t : Offs, (z (pt y t) - c) := by
    unfold avz
    simp only [axl hu y, one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul]; push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by have := s5_pos; positivity)]
  have h1 : ‖∑ t : Offs, (z (pt y t) - c)‖ ≤ 125 * a := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ => h t).trans (le_of_eq ?_))
    rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num
  have := mul_le_mul_of_nonneg_left h1 (div_nonneg s5_pos.le (by norm_num : (0 : ℝ) ≤ 125))
  calc _ ≤ _ := this
    _ = _ := by ring

/-- the new field against the field in the block. -/
theorem Gd.near (hu : ∀ b ∈ treeB n, u b = 1) (ht : 0 ≤ t) {y : Si n} (H : Gd u z ψ Ω t y) (r : Offs) : ‖ψ y - (Real.sqrt 5 : ℂ) * z (pt y r)‖ ≤ 60 * t := by
  have h1 : ∀ r', ‖z (pt y r') - z (pt y r)‖ ≤ 24 * t := fun r' => by
    have h2 := sc_const hu ht H.bd r'; have h3 := sc_const hu ht H.bd r
    have e : z (pt y r') - z (pt y r) = (z (pt y r') - z (corner y)) - (z (pt y r) - z (corner y)) := by ring
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  have h2 := avz_near hu h1
  have e : ψ y - (Real.sqrt 5 : ℂ) * z (pt y r) = (ψ y - avz (cl u) z y) + (avz (cl u) z y - (Real.sqrt 5 : ℂ) * z (pt y r)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add H.av h2).trans ?_)
  nlinarith [s5_le]

theorem Gd.near' (hu : ∀ b ∈ treeB n, u b = 1) (ht : 0 ≤ t) {y : Si n} (H : Gd u z ψ Ω t y) (r : Offs) : ‖z (pt y r) - ((Real.sqrt 5)⁻¹ : ℝ) * ψ y‖ ≤ 30 * t := by
  have h1 := H.near hu ht r
  have h5 := s5_pos
  have e : z (pt y r) - ((Real.sqrt 5)⁻¹ : ℝ) * ψ y = -((Real.sqrt 5)⁻¹ : ℝ) * (ψ y - (Real.sqrt 5 : ℂ) * z (pt y r)) := by
    have : (Real.sqrt 5 : ℂ) ≠ 0 := by exact_mod_cast h5.ne'
    push_cast; field_simp; ring
  rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ h5]
  nlinarith [s5_ge]

theorem Gd.inner (hu : ∀ b ∈ treeB n, u b = 1) (hΩ : 0 ≤ Ω) {y : Si n} (H : Gd u z ψ Ω t y) (r : Offs) (μ : Fin 3) (hr : (r μ : ℕ) < 4) : sz (u (pt y r, μ)) ≤ 8 * Ω :=
  WiP.inner hu y hΩ H.pl r μ hr

theorem Gd.face (hu : ∀ b ∈ treeB n, u b = 1) (hΩ : 0 ≤ Ω) {y : Si n} {μ : Fin 3} (H : Gd u z ψ Ω t y) (H' : Gd u z ψ Ω t (y + ev n μ)) (r : Offs) (hr : (r μ : ℕ) = 4) :
    sz (u (pt y r, μ) * (u (pt y (ro μ), μ))⁻¹) ≤ 136 * Ω := by
  have := WiP.face (u := u) y μ hΩ (A := 8 * Ω) (by positivity) H.pl (H.inner hu hΩ) (H'.inner hu hΩ) r hr
  linarith

theorem Gd.avu (hu : ∀ b ∈ treeB n, u b = 1) (hΩ : 0 ≤ Ω) {y : Si n} {μ : Fin 3} (H : Gd u z ψ Ω t y) (H' : Gd u z ψ Ω t (y + ev n μ)) (r : Offs) (hr : (r μ : ℕ) = 4) :
    sz (u (pt y r, μ) * (avuC u (y, μ))⁻¹) ≤ 1016 * Ω := by
  have := avu_ref (axl hu) y μ (A := 8 * Ω) (B := 136 * Ω) (by positivity) (H.inner hu hΩ) (H'.inner hu hΩ) (fun r hr => H.face hu hΩ H' r hr) r hr
  linarith

/-- the offset with two coordinates 4. -/
def rr (μ ν : Fin 3) : Offs := fun i => if i = μ ∨ i = ν then 4 else 0

/-- **a coarse plaquette** is close to the fine plaquette at its inner corner. -/
theorem co_pl {v : Bo n → Circle} {a : ℝ} (y : Si n) (d : HiggsIF.Dir2) (h : ∀ (y' : Si n) (μ : Fin 3), ((y' = y ∨ y' = y + ev n d.1.2) ∧ μ = d.1.1 ∨ (y' = y ∨ y' = y + ev n d.1.1) ∧ μ = d.1.2) → ∀ r : Offs, (r μ : ℕ) = 4 → sz (u (pt y' r, μ) * (v (y', μ))⁻¹) ≤ a) :
    sz (CeP.plC v (y, d) * (CeP.plC u (pt y (rr d.1.1 d.1.2), d))⁻¹) ≤ 4 * a := by
  obtain ⟨⟨μ, ν⟩, hd⟩ := d
  have hd' : μ < ν := hd
  simp only at h
  have hne := ne_of_lt hd'
  have r1 : (rr μ ν μ : ℕ) = 4 := by simp [rr]
  have r2 : (rr μ ν ν : ℕ) = 4 := by simp [rr]
  have h1 := h y μ (Or.inl ⟨Or.inl rfl, rfl⟩) (rr μ ν) r1
  have h2 := h (y + ev n μ) ν (Or.inr ⟨Or.inr rfl, rfl⟩) (Function.update (rr μ ν) μ 0) (by rw [Function.update_of_ne hne.symm]; exact r2)
  have h3 := h (y + ev n ν) μ (Or.inl ⟨Or.inr rfl, rfl⟩) (Function.update (rr μ ν) ν 0) (by rw [Function.update_of_ne hne]; exact r1)
  have h4 := h y ν (Or.inr ⟨Or.inl rfl, rfl⟩) (rr μ ν) r2
  rw [← step2 y (rr μ ν) μ r1] at h2
  rw [← step2 y (rr μ ν) ν r2] at h3
  have e : CeP.plC v (y, ⟨(μ, ν), hd⟩) * (CeP.plC u (pt y (rr μ ν), ⟨(μ, ν), hd⟩))⁻¹ =
      (u (pt y (rr μ ν), μ) * (v (y, μ))⁻¹)⁻¹ * (u (pt y (rr μ ν) + ev _ μ, ν) * (v (y + ev n μ, ν))⁻¹)⁻¹ * (u (pt y (rr μ ν) + ev _ ν, μ) * (v (y + ev n ν, μ))⁻¹) * (u (pt y (rr μ ν), ν) * (v (y, ν))⁻¹) := by
    apply Circle.ext
    simp only [CeP.plC, Circle.coe_mul, Circle.coe_inv]
    have := fun b => Circle.coe_ne_zero (v b); have := fun b => Circle.coe_ne_zero (u b)
    field_simp
  show sz (CeP.plC v (y, ⟨(μ, ν), hd⟩) * (CeP.plC u (pt y (rr μ ν), ⟨(μ, ν), hd⟩))⁻¹) ≤ _
  rw [e]
  refine (sz_mul _ _).trans ?_
  refine (add_le_add ((sz_mul _ _).trans (add_le_add (sz_mul _ _) le_rfl)) le_rfl).trans ?_
  rw [sz_inv, sz_inv]; linarith

theorem Gd.co (hu : ∀ b ∈ treeB n, u b = 1) (hΩ : 0 ≤ Ω) (y : Si n) (d : HiggsIF.Dir2) (h0 : Gd u z ψ Ω t y) (h1 : Gd u z ψ Ω t (y + ev n d.1.1)) (h2 : Gd u z ψ Ω t (y + ev n d.1.2)) (h3 : Gd u z ψ Ω t (y + ev n d.1.1 + ev n d.1.2)) :
    sz (CeP.plC (avuC u) (y, d)) ≤ 4100 * Ω := by
  have h4 := co_pl (u := u) (v := avuC u) (a := 1016 * Ω) y d (by
    rintro y' μ (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) r hr
    · exact h0.avu hu hΩ h1 r hr
    · exact h2.avu hu hΩ (by rw [add_right_comm]; exact h3) r hr
    · exact h0.avu hu hΩ h2 r hr
    · exact h1.avu hu hΩ h3 r hr)
  have := sz_le_of h4 (h0.pl _ d (AvP.bl_pt _ _))
  linarith

/-- **a coarse bond**. -/
theorem Gd.cb (hu : ∀ b ∈ treeB n, u b = 1) (hΩ : 0 ≤ Ω) (ht : 0 ≤ t) (y : Si n) (μ : Fin 3) (h0 : Gd u z ψ Ω t y) (h1 : Gd u z ψ Ω t (y + ev n μ)) {Z : ℝ} (hZ : ∀ r, ‖z (pt (y + ev n μ) r)‖ ≤ Z) :
    ‖(avuC u (y, μ) : ℂ) * ψ (y + ev n μ) - ψ y‖ ≤ 123 * t + 2286 * (Ω * Z) := by
  have hr : (ro μ μ : ℕ) = 4 := by simp [ro]
  have h2 := h0.bd (pt y (ro μ)) μ (AvP.bl_pt _ _)
  have h3 := h0.avu hu hΩ h1 (ro μ) hr
  have h4 := h0.near hu ht (ro μ)
  rw [step2 y (ro μ) μ hr] at h2
  have h5 := h1.near hu ht (Function.update (ro μ) μ 0)
  have h6 := hZ (Function.update (ro μ) μ 0)
  set x' := pt (y + ev n μ) (Function.update (ro μ) μ 0)
  set x := pt y (ro μ)
  set v := avuC u (y, μ)
  have e : (v : ℂ) * ψ (y + ev n μ) - ψ y = (v : ℂ) * (ψ (y + ev n μ) - (Real.sqrt 5 : ℂ) * z x') - (ψ y - (Real.sqrt 5 : ℂ) * z x) + (Real.sqrt 5 : ℂ) * (((u (x, μ) : ℂ) * z x' - z x) - (v : ℂ) * (((u (x, μ) * v⁻¹ : Circle) : ℂ) * z x' - z x')) := by
    have : (v : ℂ) * (((u (x, μ) * v⁻¹ : Circle) : ℂ) * z x' - z x') = (u (x, μ) : ℂ) * z x' - v * z x' := by
      rw [Circle.coe_mul, Circle.coe_inv]
      have := Circle.coe_ne_zero v
      field_simp
    rw [this]; ring
  rw [e]
  have h7 : ‖(v : ℂ) * (ψ (y + ev n μ) - (Real.sqrt 5 : ℂ) * z x')‖ ≤ 60 * t := by rw [norm_mul, Circle.norm_coe, one_mul]; exact h5
  have h8 : ‖(v : ℂ) * (((u (x, μ) * v⁻¹ : Circle) : ℂ) * z x' - z x')‖ ≤ 1016 * Ω * Z := by
    rw [norm_mul, Circle.norm_coe, one_mul, sz_mul_norm]
    exact mul_le_mul h3 h6 (norm_nonneg _) (by positivity)
  have h9 : ‖(Real.sqrt 5 : ℂ) * (((u (x, μ) : ℂ) * z x' - z x) - (v : ℂ) * (((u (x, μ) * v⁻¹ : Circle) : ℂ) * z x' - z x'))‖ ≤ 9 / 4 * (t + 1016 * Ω * Z) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s5_pos]
    exact mul_le_mul s5_le ((norm_sub_le _ _).trans (add_le_add h2 h8)) (norm_nonneg _) (by norm_num)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h7 h4)) h9).trans ?_)
  linarith

end

end

end WiP
end PaperLean

/-!
# The conditions of the next lattice (step 3 of `CutWin`)
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)

/-! ## numbers -/

theorem site_e {e X t a : ℝ} (he : 0 < e) (hX : 0 ≤ X) (ht : 0 ≤ t) (H : if Real.sqrt e ≤ X then X * |a - X / e| ≤ t else Real.sqrt e * a ≤ t) : e * a ≤ X + Real.sqrt e * t := by
  have h1 : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  have h2 : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
  split_ifs at H with h
  · have hX' : 0 < X := h1.trans_le h
    have h3 : X * (a - X / e) ≤ t := (mul_le_mul_of_nonneg_left (le_abs_self _) hX).trans H
    have h4 : e * (X * (a - X / e)) ≤ e * t := mul_le_mul_of_nonneg_left h3 he.le
    have h5 : e * (X * (a - X / e)) = X * (e * a - X) := by field_simp
    rw [h5] at h4
    have h6 : X * (e * a - X) ≤ X * (Real.sqrt e * t) := by
      refine h4.trans ?_
      calc e * t = Real.sqrt e * (Real.sqrt e * t) := by rw [← mul_assoc, h2]
        _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    linarith [le_of_mul_le_mul_left h6 hX']
  · have := mul_le_mul_of_nonneg_left H h1.le
    rw [← mul_assoc, h2] at this; linarith

theorem sq5 {e : ℝ} (he : 0 ≤ e) : Real.sqrt (Real.sqrt 5 * e) ≤ 3 / 2 * Real.sqrt e := by
  rw [Real.sqrt_mul s5_pos.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by norm_num)]
  exact s5_le.trans (by norm_num)

theorem site_up {e X t a b : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hX : 0 ≤ X) (hX1 : 5 * X ≤ 1) (ht : 1 ≤ t) (ha : 0 ≤ a) (hb : |b - Real.sqrt 5 * a| ≤ 60 * t)
    (H : if Real.sqrt e ≤ X then X * |a - X / e| ≤ t else Real.sqrt e * a ≤ t) :
    if Real.sqrt (Real.sqrt 5 * e) ≤ 5 * X then 5 * X * |b - 5 * X / (Real.sqrt 5 * e)| ≤ 100 * t else Real.sqrt (Real.sqrt 5 * e) * b ≤ 100 * t := by
  have h1 : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  have h2 : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
  have h3 : Real.sqrt e ≤ 1 := Real.sqrt_le_one.mpr he1
  have h4 := sq5 he.le
  have h5 := s5_pos
  have h6 := s5_le
  have e1 : 5 * X / (Real.sqrt 5 * e) = Real.sqrt 5 * (X / e) := by
    have := s5_sq
    field_simp
    nlinarith
  rw [e1]
  have h7 : |b - Real.sqrt 5 * (X / e)| ≤ 60 * t + Real.sqrt 5 * |a - X / e| := by
    have : b - Real.sqrt 5 * (X / e) = (b - Real.sqrt 5 * a) + Real.sqrt 5 * (a - X / e) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos h5]; linarith
  have hb' : b ≤ 60 * t + Real.sqrt 5 * a := by linarith [(abs_le.1 hb).2]
  by_cases h : Real.sqrt e ≤ X
  · rw [if_pos h] at H
    have hn : Real.sqrt (Real.sqrt 5 * e) ≤ 5 * X := by linarith
    rw [if_pos hn]
    calc 5 * X * |b - Real.sqrt 5 * (X / e)| ≤ 5 * X * (60 * t + Real.sqrt 5 * |a - X / e|) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 5 * X * (60 * t) + 5 * Real.sqrt 5 * (X * |a - X / e|) := by ring
      _ ≤ 1 * (60 * t) + 5 * (9 / 4) * t := add_le_add (mul_le_mul_of_nonneg_right hX1 (by positivity)) (mul_le_mul (by linarith) H (by positivity) (by norm_num))
      _ ≤ 100 * t := by linarith
  · rw [if_neg h] at H
    have h' : X ≤ Real.sqrt e := (not_le.1 h).le
    split_ifs with hn
    · have h8 : X * (X / e) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one he, ← h2]; exact mul_le_mul h' h' hX h1.le
      have h9 : X * |a - X / e| ≤ t + 1 := by
        have : |a - X / e| ≤ a + X / e := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg ha, abs_of_nonneg (by positivity)]
        calc X * |a - X / e| ≤ X * (a + X / e) := mul_le_mul_of_nonneg_left this hX
          _ = X * a + X * (X / e) := by ring
          _ ≤ t + 1 := add_le_add ((mul_le_mul_of_nonneg_right h' ha).trans H) h8
      calc 5 * X * |b - Real.sqrt 5 * (X / e)| ≤ 5 * X * (60 * t + Real.sqrt 5 * |a - X / e|) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = 5 * X * (60 * t) + 5 * Real.sqrt 5 * (X * |a - X / e|) := by ring
        _ ≤ 1 * (60 * t) + 5 * (9 / 4) * (t + 1) := add_le_add (mul_le_mul_of_nonneg_right hX1 (by positivity)) (mul_le_mul (by linarith) h9 (by positivity) (by norm_num))
        _ ≤ 100 * t := by linarith
    · calc Real.sqrt (Real.sqrt 5 * e) * b ≤ Real.sqrt (Real.sqrt 5 * e) * (60 * t + Real.sqrt 5 * a) := mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)
        _ ≤ 3 / 2 * Real.sqrt e * (60 * t + Real.sqrt 5 * a) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 90 * (Real.sqrt e * t) + 3 / 2 * Real.sqrt 5 * (Real.sqrt e * a) := by ring
        _ ≤ 90 * (1 * t) + 3 / 2 * (9 / 4) * t := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by linarith)) (by norm_num)) (mul_le_mul (by linarith) H (by positivity) (by norm_num))
        _ ≤ 100 * t := by linarith

/-! ## the constants of two heights -/

section
variable {M N : ℕ} [NeZero M] {h : ℕ}

theorem eh_up (p : Par M N) (hh : h < N) : p.eh h = Real.sqrt 5 * p.eh (h + 1) := by
  unfold Par.eh; rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ]; ring
theorem xh_up (p : Par M N) (hh : h < N) : p.xh h = 5 * p.xh (h + 1) := by
  unfold Par.xh; rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ]; ring
theorem eh_pos (p : Par M N) (he : 0 < p.e₀) (i : ℕ) : 0 < p.eh i := mul_pos he (pow_pos s5_pos _)
theorem xh_nn (p : Par M N) (hx : 0 ≤ p.x₀) (i : ℕ) : 0 ≤ p.xh i := mul_nonneg hx (pow_nonneg (by norm_num) _)

/-- the axial configuration. -/
theorem axY_tree {n : ℕ} [NeZero n] (Y : Yy (5 * n)) : ∀ b ∈ treeB n, (axY Y).2 b = 1 := fun _ hb => AvP.axC_tree Y.2 hb
theorem axY_avu {n : ℕ} [NeZero n] (Y : Yy (5 * n)) : avuC (axY Y).2 = avuC Y.2 := by
  have h1 := AvP.avuC_guC (axgC Y.2) Y.2
  refine h1.trans ?_
  have h2 : ∀ y : Si n, axgC Y.2 (corner y) = 1 := fun y => AvP.axC_corner Y.2 y
  funext b
  simp only [guC, h2, one_mul, inv_one, mul_one]

/-- the block `y` is good for the axial configuration if the conditions hold at the elements that start there. -/
theorem gd_of {n : ℕ} [NeZero n] {Y : Yy (5 * n)} {ψ : Si n → ℂ} {e t : ℝ} (he : 0 < e) {y : Si n} (h1 : ∀ x d, bl x = y → cndP e t Y (x, d)) (h2 : ∀ x μ, bl x = y → cndB t Y (x, μ)) (h3 : cndY t Y ψ y) :
    Gd (axY Y).2 (axY Y).1 ψ (e * t) t y where
  pl x d hx := by
    have h4 := (ScP.cndP_gY e t (axgC Y.2) Y (x, d)).2 (h1 x d hx)
    unfold cndP at h4
    rw [div_le_iff₀ he, CeP.plC_coe] at h4
    exact (sz_arg _).trans (h4.trans (le_of_eq (mul_comm t e)))
  bd x μ hx := (ScP.cndB_gY t (axgC Y.2) Y (x, μ)).2 (h2 x μ hx)
  av := by
    have h4 := ScP.avz_gY (axgC Y.2) Y y
    have h5 : axgC Y.2 (corner y) = 1 := AvP.axC_corner Y.2 y
    rw [h5, Circle.coe_one, one_mul] at h4
    have h6 : avz (cl (axY Y).2) (axY Y).1 y = avz (cl Y.2) Y.1 y := h4
    rw [h6]; exact h3

/-- **the conditions of the next lattice** on a set `S` of good blocks. -/
theorem next (p : Par M N) (hh : h < N) (he : 0 < p.e₀) (hx : 0 ≤ p.x₀) {t : ℝ} (ht : 1 ≤ t) (hs : Real.sqrt (p.eh (h + 1)) * t ≤ 1) (hX : p.xh h ≤ 1) (Y : Yy (5 * side M h)) (ψ : Si (side M h) → ℂ) (S : Si (side M h) → Prop)
    (H : ∀ y, S y → Gd (axY Y).2 (axY Y).1 ψ (p.eh (h + 1) * t) t y) (HX : ∀ x : Si (side M (h + 1)), S (bl (n := side M h) x) → p.cndX (h + 1) t Y x) :
    (∀ y, S y → p.cndX h (5000 * t) (ψ, avuC Y.2) y) ∧ (∀ b : Bo (side M h), S b.1 → S (b.1 + ev _ b.2) → cndB (5000 * t) (ψ, avuC Y.2) b) ∧
      ∀ q : Pl (side M h), S q.1 → S (q.1 + ev _ q.2.1.1) → S (q.1 + ev _ q.2.1.2) → S (q.1 + ev _ q.2.1.1 + ev _ q.2.1.2) → cndP (p.eh h) (5000 * t) (ψ, avuC Y.2) q := by
  have he' := eh_pos p he (h + 1)
  have hX0 := xh_nn p hx (h + 1)
  have hX1 := xh_up p hh
  have hE := eh_up p hh
  set e := p.eh (h + 1) with hedef
  set X := p.xh (h + 1) with hXdef
  have h1 : 0 < Real.sqrt e := Real.sqrt_pos.2 he'
  have h2 : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he'.le
  have h3 : Real.sqrt e ≤ 1 := (le_mul_of_one_le_right h1.le ht).trans hs
  have he1 : e ≤ 1 := by rw [← h2]; exact mul_le_one₀ h3 h1.le h3
  have hΩ : 0 ≤ e * t := by positivity
  have hu := axY_tree Y
  have hn : ∀ x, ‖(axY Y).1 x‖ = ‖Y.1 x‖ := fun x => ScP.norm_gY (axgC Y.2) Y x
  have hS : ∀ y, S y → ∀ r, (if Real.sqrt e ≤ X then X * |‖(axY Y).1 (pt y r)‖ - X / e| ≤ t else Real.sqrt e * ‖(axY Y).1 (pt y r)‖ ≤ t) := fun y hy r => by
    have h4 := HX (pt y r) (by rw [show bl (n := side M h) (pt y r) = y from AvP.bl_pt y r]; exact hy)
    rw [hn]; exact h4
  refine ⟨fun y hy => ?_, fun b hb hb' => ?_, fun q q0 q1 q2 q3 => ?_⟩
  · have h4 := (H y hy).near hu (by linarith) fun _ => 0
    have h5 : |‖ψ y‖ - Real.sqrt 5 * ‖(axY Y).1 (pt y fun _ => 0)‖| ≤ 60 * t := by
      refine le_trans ?_ h4
      have := abs_norm_sub_norm_le (ψ y) ((Real.sqrt 5 : ℂ) * (axY Y).1 (pt y fun _ => 0))
      rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s5_pos] at this
    have h6 := site_up he' he1 hX0 (by rw [← hX1]; exact hX) ht (norm_nonneg _) h5 (hS y hy _)
    unfold Par.cndX
    rw [hE, hX1]
    show if Real.sqrt (Real.sqrt 5 * e) ≤ 5 * X then 5 * X * |‖ψ y‖ - 5 * X / (Real.sqrt 5 * e)| ≤ _ else Real.sqrt (Real.sqrt 5 * e) * ‖ψ y‖ ≤ _
    split_ifs at h6 ⊢ <;> linarith
  · obtain ⟨y, μ⟩ := b
    have hZ : ∀ r, ‖(axY Y).1 (pt (y + ev _ μ) r)‖ ≤ 2 / e := fun r => by
      rw [le_div_iff₀ he', mul_comm]
      have := site_e he' hX0 (by linarith) (hS _ hb' r)
      linarith
    have h4 := (H y hb).cb hu hΩ (by linarith) y μ (H _ hb') hZ
    rw [axY_avu] at h4
    have h5 : e * t * (2 / e) = 2 * t := by field_simp
    rw [h5] at h4
    show ‖(avuC Y.2 (y, μ) : ℂ) * ψ (y + ev _ μ) - ψ y‖ ≤ _
    linarith
  · have h4 := (H _ q0).co hu hΩ q.1 q.2 (H _ q1) (H _ q2) (H _ q3)
    rw [axY_avu] at h4
    unfold cndP
    rw [div_le_iff₀ (by rw [hE]; exact mul_pos s5_pos he'), hE, CeP.plC_coe]
    refine (arg_sz _).trans ?_
    have h5 : 2 * (e * t) ≤ Real.sqrt 5 * (e * t) := mul_le_mul_of_nonneg_right s5_ge hΩ
    have h6 : sz (CeP.plC (avuC Y.2) q) ≤ 4100 * (e * t) := h4
    show 2 * sz (CeP.plC (avuC Y.2) q) ≤ _
    nlinarith

end

end

end WiP
end PaperLean

/-!
# The folded radial data near the base site (step 5 of `CutWin`, first part)
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)

section
variable {n : ℕ} [NeZero n]

/-- the angle of a folded link: 0, or the angle of a link of the ball whose ends are the images of the ends of the bond. -/
theorem foldA_loc {s : ℕ} (hn : 4 * s + 4 ≤ n) (hs : 1 ≤ s) (y₀ : Si n) (v : Bo n → Circle) (b : Bo n) {r : ℕ} (h1 : dT (fold s y₀ b.1) y₀ ≤ r) (h2 : dT (fold s y₀ (b.1 + ev n b.2)) y₀ ≤ r) {A : ℝ} (hA : 0 ≤ A)
    (H : ∀ b' : Bo n, dT b'.1 y₀ ≤ r → dT (b'.1 + ev n b'.2) y₀ ≤ r → |Complex.arg (v b' : ℂ)| ≤ A) : |foldA s y₀ v b| ≤ A := by
  obtain ⟨x, μ⟩ := b
  simp only at h1 h2
  by_cases h3 : foldZ n s (x μ + 1 - y₀ μ) = foldZ n s (x μ - y₀ μ) + 1
  · have e : foldA s y₀ v (x, μ) = Complex.arg (v (fold s y₀ x, μ)) := by simp only [foldA]; rw [if_pos h3]
    rw [e]
    refine H _ h1 ?_
    show dT (fold s y₀ x + ev n μ) y₀ ≤ r
    rw [CeP.fold_fwd y₀ x μ h3]; exact h2
  by_cases h4 : foldZ n s (x μ - y₀ μ) = foldZ n s (x μ + 1 - y₀ μ) + 1
  · have e : foldA s y₀ v (x, μ) = -Complex.arg (v (fold s y₀ (x + ev n μ), μ)) := by simp only [foldA]; rw [if_neg h3, if_pos h4]
    rw [e, abs_neg]
    refine H _ h2 ?_
    show dT (fold s y₀ (x + ev n μ) + ev n μ) y₀ ≤ r
    rw [CeP.fold_bwd y₀ x μ h4]; exact h1
  · have e : foldA s y₀ v (x, μ) = 0 := by simp only [foldA]; rw [if_neg h3, if_neg h4]
    rw [e, abs_zero]; exact hA

/-- a complex function along a walk in a ball. -/
theorem walkC {f : Si n → ℂ} {q : Si n} {r : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ y μ, dT y q ≤ r → dT (y + ev n μ) q ≤ r → ‖f (y + ev n μ) - f y‖ ≤ a) {y : Si n} (hy : dT y q ≤ r) : ‖f y - f q‖ ≤ 6 * r * a := by
  have h1 := CoP.walk (f := fun y => (f y).re) ha (fun y μ h1 h2 => by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (h y μ h1 h2)) hy
  have h2 := CoP.walk (f := fun y => (f y).im) ha (fun y μ h1 h2 => by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (h y μ h1 h2)) hy
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]; linarith

/-- the links in the radial gauge at the distance `d`. -/
theorem rad_link {s : ℕ} (hn : 4 * s + 4 ≤ n) (v : Bo n → Circle) (y₀ : Si n) {Ω : ℝ} (hΩ : 0 ≤ Ω) (h1 : 2 * (s : ℝ) * Ω ≤ 1)
    (hp : ∀ p : Pl n, (∀ i j : Fin 2, dT (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) y₀ ≤ s) → |Complex.arg (plaqU (cl v) p)| ≤ Ω) {d : ℕ} (hd : d ≤ s) (b : Bo n) (hb : dT b.1 y₀ ≤ d) (hb' : dT (b.1 + ev n b.2) y₀ ≤ d) :
    |Complex.arg (guC (radG v y₀) v b)| ≤ 2 * d * Ω := by
  have hd' : (d : ℝ) ≤ s := by exact_mod_cast hd
  exact (radLaw n v y₀).2.2 d Ω (by omega) hΩ ((mul_le_mul_of_nonneg_right (by linarith) hΩ).trans h1) (fun p h => hp p fun i j => (h i j).trans hd) b hb hb'

/-- the field in the radial gauge near the base site. -/
theorem rad_field {s : ℕ} (hn : 4 * s + 4 ≤ n) (y : Yy n) (y₀ : Si n) {Ω t : ℝ} (hΩ : 0 ≤ Ω) (ht : 0 ≤ t) (h1 : 2 * (s : ℝ) * Ω ≤ 1)
    (hp : ∀ p : Pl n, (∀ i j : Fin 2, dT (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) y₀ ≤ s) → |Complex.arg (plaqU (cl y.2) p)| ≤ Ω)
    (hz : ∀ x, dT x y₀ ≤ s → Ω * ‖y.1 x‖ ≤ 2 * t) (hb : ∀ b : Bo n, dT b.1 y₀ ≤ s → dT (b.1 + ev n b.2) y₀ ≤ s → cndB t y b) {x : Si n} (hx : dT x y₀ ≤ s) :
    ‖((radG y.2 y₀ x : Circle) : ℂ) * y.1 x - y.1 y₀‖ ≤ 30 * (dT x y₀ : ℝ) ^ 2 * t := by
  set d := dT x y₀ with hd
  let φ : Si n → ℂ := fun x => ((radG y.2 y₀ x : Circle) : ℂ) * y.1 x
  have h2 : ∀ (z : Si n) μ, dT z y₀ ≤ d → dT (z + ev n μ) y₀ ≤ d → ‖φ (z + ev n μ) - φ z‖ ≤ (1 + 4 * d) * t := fun z μ z1 z2 => by
    have h3 := rad_link hn y.2 y₀ hΩ h1 hp hx (z, μ) z1 z2
    have h4 := (ScP.cndB_gY t (radG y.2 y₀) y (z, μ)).2 (hb (z, μ) (z1.trans hx) (z2.trans hx))
    have h4' : ‖(guC (radG y.2 y₀) y.2 (z, μ) : ℂ) * φ (z + ev n μ) - φ z‖ ≤ t := h4
    have h5 := sz_mul_norm (guC (radG y.2 y₀) y.2 (z, μ)) (φ (z + ev n μ))
    have h6 : ‖φ (z + ev n μ)‖ = ‖y.1 (z + ev n μ)‖ := by show ‖((radG y.2 y₀ (z + ev n μ) : Circle) : ℂ) * y.1 (z + ev n μ)‖ = _; rw [norm_mul, Circle.norm_coe, one_mul]
    have h7 : sz (guC (radG y.2 y₀) y.2 (z, μ)) * ‖φ (z + ev n μ)‖ ≤ 2 * d * (2 * t) := by
      rw [h6]
      calc _ ≤ 2 * d * Ω * ‖y.1 (z + ev n μ)‖ := mul_le_mul_of_nonneg_right ((sz_arg _).trans h3) (norm_nonneg _)
        _ = 2 * d * (Ω * ‖y.1 (z + ev n μ)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hz _ (z2.trans hx)) (by positivity)
    have e : φ (z + ev n μ) - φ z = ((guC (radG y.2 y₀) y.2 (z, μ) : ℂ) * φ (z + ev n μ) - φ z) - ((guC (radG y.2 y₀) y.2 (z, μ) : ℂ) * φ (z + ev n μ) - φ (z + ev n μ)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [h5]; linarith
  have h3 := walkC (f := φ) (r := d) (by positivity) h2 (y := x) le_rfl
  have e0 : φ y₀ = y.1 y₀ := by show ((radG y.2 y₀ y₀ : Circle) : ℂ) * y.1 y₀ = _; rw [CeP.radG_self, Circle.coe_one, one_mul]
  rw [e0] at h3
  refine h3.trans ?_
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · rw [h0]; simp
  · have h0' : (1 : ℝ) ≤ d := by exact_mod_cast h0
    have h4 : 6 * (d : ℝ) * ((1 + 4 * d) * t) = (6 * d + 24 * (d : ℝ) ^ 2) * t := by ring
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ ht
    nlinarith

end

/-! ## the data in units of the finest lattice -/

section
variable {M N : ℕ} [NeZero M] {h : ℕ}

theorem eps_eq (p : Par M N) (h : ℕ) : p.eps h = p.eh h * (1 / 5 : ℝ) ^ (N - h) := by
  unfold Par.eps Par.eh
  rw [mul_assoc, ← mul_pow]
  congr 2
  have := s5_pos; have := s5_sq
  field_simp; nlinarith

theorem fold_self {n : ℕ} [NeZero n] {s : ℕ} (hn : 4 * s + 4 ≤ n) (y₀ : Si n) : fold s y₀ y₀ = y₀ := CeP.fold_id hn y₀ y₀ (by rw [MiP.dT_self]; exact Nat.zero_le _)

theorem fold_near {n : ℕ} [NeZero n] {s : ℕ} (hn : 4 * s + 4 ≤ n) (y₀ x : Si n) : dT (fold s y₀ x) y₀ ≤ dT x y₀ := by
  have := CeP.fold_lip hn y₀ x y₀
  rwa [fold_self hn] at this

/-- **the folded data near the base site**: the scalar data differ from the value at the base site by the square of the distance, the angles grow linearly. -/
theorem dat_near (p : Par M N) (he : 0 < p.e₀) {s : ℕ} (hs : 1 ≤ s) (hn : 4 * s + 4 ≤ side M h) (y : Yy (side M h)) (y₀ : Si (side M h)) {t : ℝ} (ht : 0 ≤ t) (h1 : 2 * (s : ℝ) * (p.eh h * t) ≤ 1)
    (hp : ∀ q : Pl (side M h), (∀ i j : Fin 2, dT (q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2) y₀ ≤ s) → cndP (p.eh h) t y q)
    (hz : ∀ x, dT x y₀ ≤ s → p.eh h * ‖y.1 x‖ ≤ 2) (hb : ∀ b : Bo (side M h), dT b.1 y₀ ≤ s → dT (b.1 + ev _ b.2) y₀ ≤ s → cndB t y b) :
    p.fz h s y y₀ y₀ = (p.eps h : ℂ) * y.1 y₀ ∧ (∀ x, ‖p.fz h s y y₀ x - p.fz h s y y₀ y₀‖ ≤ 30 * (dT x y₀ : ℝ) ^ 2 * (p.eh h * t) * (1 / 5 : ℝ) ^ (N - h)) ∧
      (∀ b, ‖p.fa h s y y₀ b‖ ≤ 2 * (dT b.1 y₀ + 1 : ℝ) * (p.eh h * t) * (1 / 5 : ℝ) ^ (N - h)) ∧ ∀ b, ‖p.fa h s y y₀ b‖ ≤ 2 * (s : ℝ) * (p.eh h * t) * (1 / 5 : ℝ) ^ (N - h) := by
  have hE := eh_pos p he h
  have hu : 0 < (1 / 5 : ℝ) ^ (N - h) := by positivity
  have hΩ : 0 ≤ p.eh h * t := by positivity
  have hp' : ∀ q : Pl (side M h), (∀ i j : Fin 2, dT (q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2) y₀ ≤ s) → |Complex.arg (plaqU (cl y.2) q)| ≤ p.eh h * t := fun q hq => by
    have := hp q hq
    unfold cndP at this
    rw [div_le_iff₀ hE] at this; linarith
  have e0 : p.fz h s y y₀ y₀ = (p.eps h : ℂ) * y.1 y₀ := by unfold Par.fz; rw [fold_self hn, CeP.radG_self, Circle.coe_one, mul_one]
  have ha : ∀ (b : Bo (side M h)) (r : ℕ), r ≤ s → dT (fold s y₀ b.1) y₀ ≤ r → dT (fold s y₀ (b.1 + ev _ b.2)) y₀ ≤ r → ‖p.fa h s y y₀ b‖ ≤ 2 * (r : ℝ) * (p.eh h * t) * (1 / 5 : ℝ) ^ (N - h) := fun b r hr r1 r2 => by
    have h3 := foldA_loc hn hs y₀ (guC (radG y.2 y₀) y.2) b r1 r2 (A := 2 * r * (p.eh h * t)) (by positivity) fun b' b1 b2 => rad_link hn y.2 y₀ hΩ h1 hp' hr b' b1 b2
    unfold Par.fa
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hu, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 hu.le
  refine ⟨e0, fun x => ?_, fun b => ?_, fun b => ha b s le_rfl (CeP.fold_ball hn _ _) (CeP.fold_ball hn _ _)⟩
  · have h2 := rad_field hn y y₀ hΩ ht h1 hp' (fun x hx => by have := mul_le_mul_of_nonneg_right (hz x hx) ht; linarith) hb (CeP.fold_ball hn y₀ x)
    have h3 : (dT (fold s y₀ x) y₀ : ℝ) ≤ dT x y₀ := by exact_mod_cast fold_near hn y₀ x
    have e1 : p.fz h s y y₀ x - p.fz h s y y₀ y₀ = (p.eps h : ℂ) * (((radG y.2 y₀ (fold s y₀ x) : Circle) : ℂ) * y.1 (fold s y₀ x) - y.1 y₀) := by rw [e0]; unfold Par.fz; ring
    have hep : 0 ≤ p.eps h := by rw [eps_eq]; positivity
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hep]
    calc p.eps h * _ ≤ p.eps h * (30 * (dT x y₀ : ℝ) ^ 2 * t) := mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) hep
      _ = _ := by rw [eps_eq]; ring
  · have h2 : dT (fold s y₀ b.1) y₀ ≤ dT b.1 y₀ + 1 := (fold_near hn y₀ _).trans (Nat.le_succ _)
    have h3 : dT (fold s y₀ (b.1 + ev _ b.2)) y₀ ≤ dT b.1 y₀ + 1 := (fold_near hn y₀ _).trans (by
      have h4 := MiP.dT_tri (b.1 + ev _ b.2) b.1 y₀
      have h5 := MiP.dT_ev1 b.1 b.2
      rw [MiP.dT_comm] at h5; omega)
    by_cases hr : dT b.1 y₀ + 1 ≤ s
    · have := ha b _ hr h2 h3
      push_cast at this; exact this
    · have h4 := ha b s le_rfl (CeP.fold_ball hn _ _) (CeP.fold_ball hn _ _)
      refine h4.trans ?_
      have h5 : (s : ℝ) ≤ dT b.1 y₀ + 1 := by exact_mod_cast (not_le.1 hr).le
      gcongr

end

end

end WiP
end PaperLean

/-!
# Two critical configurations whose data are close near a site (step 5 of `CutWin`, second part), the comparison with a constant configuration
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)
open CoP (CrF oneW tg mix_NB mix_diff ex_fam uq)

section
variable [LamR]
variable {M N i : ℕ} [NeZero M] {δ Mc g x₀ : ℝ} {k : MinC}

/-- **the comparison with a weight**: the data differ by `κ' exp(g · distance)`, the distance from the point `y₀`; a function of the configuration near `y₀` differs by the order of `κ'`. -/
theorem cmp (hF1 : MinF1 δ Mc g k) (hg : 0 < g) (hM : 2 * k.M₁ ∣ M) (hi : i ≤ N) (K : GKer M N δ Mc) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - i) ≤ k.c₂)
    {τ κ' : ℝ} (hτ : 0 < τ) (hτ2 : 3 * τ ≤ k.c₂) (hκ : 0 < κ') (hκ2 : κ' ≤ τ) (y₀ : Si (side M N)) {G₁ G₂ : FF M N} (c1 : CrF K i x₀ G₁) (c2 : CrF K i x₀ G₂)
    (b1 : FBd N i (SysPt _) (fun _ => G₁) k.c₀) (b2 : FBd N i (SysPt _) (fun _ => G₂) k.c₀)
    (d1 : ∀ x, ‖G₁.dat i x₀ x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i) ∧ ‖G₁.dat' i x₀ x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i) ∧ ∀ μ, ‖Qb N i G₁.α (x, μ)‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i))
    (d2 : ∀ x, ‖G₂.dat i x₀ x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i) ∧ ‖G₂.dat' i x₀ x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i) ∧ ∀ μ, ‖Qb N i G₂.α (x, μ)‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i))
    (hd : ∀ x, ‖G₁.dat i x₀ (prj N i x) - G₂.dat i x₀ (prj N i x)‖ ≤ κ' * (1 / 5 : ℝ) ^ (N - i) * Real.exp (g * (1 / 5 : ℝ) ^ (N - i) * (dT x y₀ : ℝ)) ∧
      ‖G₁.dat' i x₀ (prj N i x) - G₂.dat' i x₀ (prj N i x)‖ ≤ κ' * (1 / 5 : ℝ) ^ (N - i) * Real.exp (g * (1 / 5 : ℝ) ^ (N - i) * (dT x y₀ : ℝ)) ∧
      ∀ μ, ‖Qb N i G₁.α (prj N i x, μ) - Qb N i G₂.α (prj N i x, μ)‖ ≤ κ' * (1 / 5 : ℝ) ^ (N - i) * Real.exp (g * (1 / 5 : ℝ) ^ (N - i) * (dT x y₀ : ℝ)))
    {Φ : FF M N → ℂ} {B' : ℝ} {x' : Si (side M N)} (hΦ : ∀ s' : Sys (Si (side M N)), SysH N i g s' → ∀ G : s'.Om → FF M N, (∀ ω, CrF K i x₀ (G ω)) → FBd N i s' G (k.Cm * (3 * τ)) → s'.NB x' (fun ω => Φ (G ω)) B') :
    ‖Φ G₁ - Φ G₂‖ ≤ 2 * B' * (κ' / τ) * Real.exp (g * (1 / 5 : ℝ) ^ (N - i) * (dT x' y₀ : ℝ)) := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - i) := by positivity
  set u : ℝ := (1 / 5 : ℝ) ^ (N - i) with hudef
  set W : Si (side M N) → ℝ := fun x => max 1 (τ / κ' * Real.exp (-(g * u) * (dT x y₀ : ℝ))) with hW
  have hE : 0 < τ / κ' := by positivity
  have hW1 : ∀ x, 1 ≤ W x := fun x => le_max_left _ _
  have hWl : ∀ x x', W x ≤ Real.exp (g * u * (dT x x' : ℝ)) * W x' := fun x x' => by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (hW1 x')
    · have h1 : (dT x' y₀ : ℝ) ≤ dT x x' + dT x y₀ := by
        have := MiP.dT_tri x' x y₀; rw [MiP.dT_comm x' x] at this; exact_mod_cast this
      calc τ / κ' * Real.exp (-(g * u) * (dT x y₀ : ℝ)) ≤ τ / κ' * (Real.exp (g * u * (dT x x' : ℝ)) * Real.exp (-(g * u) * (dT x' y₀ : ℝ))) := by
            rw [← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hE.le
            have : 0 ≤ g * u := by positivity
            nlinarith
        _ = Real.exp (g * u * (dT x x' : ℝ)) * (τ / κ' * Real.exp (-(g * u) * (dT x' y₀ : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
  let s : Sys (Si (side M N)) := SysPt _
  set S := s.prod (oneW W hW1).swi with hSdef
  have hS : SysH N i g S := by
    have h0 : SysH N i 0 s := MiP.sysPt_H le_rfl
    have h1 := (prodNB s (oneW W hW1).swi y₀).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one h0 (CoP.oneW_lip (hW := hW1) (γ := g * u) (by positivity) hWl)
    rw [one_mul, zero_mul, zero_add] at h1
    exact h1
  have key : ∀ (x : Si (side M N)) (f₁ f₂ : ℂ), ‖f₁‖ ≤ τ * u → ‖f₂‖ ≤ τ * u → ‖f₁ - f₂‖ ≤ κ' * u * Real.exp (g * u * (dT x y₀ : ℝ)) → S.NB x (fun ω => if tg ω then f₁ else f₂) (3 * τ * u) := fun x f₁ f₂ h1 h2 h3 => by
    have h4 : s.NB x (fun _ => f₁ - f₂) ‖f₁ - f₂‖ := Sys.NB.const x _
    have h5 : s.NB x (fun _ => f₂) (τ * u) := (Sys.NB.const x _).mono h2
    refine (mix_NB (hW := hW1) (F := fun _ => f₁) (G := fun _ => f₂) h5 h4).mono ?_
    have h6 : W x * ‖f₁ - f₂‖ ≤ 2 * τ * u := by
      rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
      refine max_le ?_ ?_
      · rw [one_mul]; exact (norm_sub_le _ _).trans (by linarith)
      · calc τ / κ' * Real.exp (-(g * u) * (dT x y₀ : ℝ)) * ‖f₁ - f₂‖ ≤ τ / κ' * Real.exp (-(g * u) * (dT x y₀ : ℝ)) * (κ' * u * Real.exp (g * u * (dT x y₀ : ℝ))) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = τ * u * (Real.exp (-(g * u) * (dT x y₀ : ℝ)) * Real.exp (g * u * (dT x y₀ : ℝ))) := by field_simp
          _ = τ * u := by rw [← Real.exp_add]; simp
          _ ≤ _ := by nlinarith [mul_pos hτ hu]
    linarith
  have hD : DBd N i S (fun ω => if tg ω then G₁.dat i x₀ else G₂.dat i x₀) (fun ω => if tg ω then G₁.dat' i x₀ else G₂.dat' i x₀) (fun ω => if tg ω then Qb N i G₁.α else Qb N i G₂.α) (3 * τ) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
    · exact (key x _ _ (d1 _).1 (d2 _).1 (hd x).1).congr fun ω => by split_ifs <;> rfl
    · exact (key x _ _ (d1 _).2.1 (d2 _).2.1 (hd x).2.1).congr fun ω => by split_ifs <;> rfl
    · exact (key x _ _ ((d1 _).2.2 μ) ((d2 _).2.2 μ) ((hd x).2.2 μ)).congr fun ω => by split_ifs <;> rfl
  obtain ⟨G, g1, g2, g3⟩ := ex_fam hF1 hM hi K hx0 hx hS (by positivity : 0 ≤ 3 * τ) hτ2 hD
  have hG0 : k.Cm * (3 * τ) ≤ k.c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hτ2 (zero_le_one.trans k.Cm_le)
    have h2 := k.small.1; have h3 := k.c₀_pos; linarith
  have eT : ∀ ω : s.Om, G₁ = G (pairO ω fun _ => true) := fun ω =>
    uq hF1 hM hi hx0 hx c1 (g1 _) (g3 (pairO ω fun _ => true)) b1 (TaP.fbd_pt (MiP.FBd.mono' g2 hG0) _)
  have eF : ∀ ω : s.Om, G₂ = G (pairO ω fun _ => false) := fun ω =>
    uq hF1 hM hi hx0 hx c2 (g1 _) (g3 (pairO ω fun _ => false)) b2 (TaP.fbd_pt (MiP.FBd.mono' g2 hG0) _)
  have h0 := hΦ S hS G g1 g2
  have hB : 0 ≤ B' := h0.nonneg
  have h1 := (mix_diff (hW := hW1) h0).norm_le fun i => i.elim
  rw [← eT, ← eF] at h1
  refine h1.trans ?_
  have hWx : τ / κ' * Real.exp (-(g * u) * (dT x' y₀ : ℝ)) ≤ W x' := le_max_right _ _
  rw [div_le_iff₀ (zero_lt_one.trans_le (hW1 x'))]
  calc 2 * B' = 2 * B' * (κ' / τ) * Real.exp (g * u * (dT x' y₀ : ℝ)) * (τ / κ' * Real.exp (-(g * u) * (dT x' y₀ : ℝ))) := by
        have : Real.exp (g * u * (dT x' y₀ : ℝ)) * Real.exp (-(g * u) * (dT x' y₀ : ℝ)) = 1 := by rw [← Real.exp_add]; simp
        calc 2 * B' = 2 * B' * ((κ' / τ) * (τ / κ')) * (Real.exp (g * u * (dT x' y₀ : ℝ)) * Real.exp (-(g * u) * (dT x' y₀ : ℝ))) := by rw [this]; field_simp
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hWx (by positivity)

end

/-! ## the constant configuration -/

/-- the constant solution against its data. -/
theorem cst_sol {β ρ x₀ : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hx : 0 ≤ x₀) (h1 : β * x₀ ^ 2 ≤ 1 / 2) : ∃ r : ℝ, 0 ≤ r ∧ r + β * (r ^ 2 - x₀ ^ 2) * r = ρ ∧ r ≤ max ρ x₀ ∧ |(r ^ 2 - x₀ ^ 2) * r| ≤ 2 * |(ρ ^ 2 - x₀ ^ 2) * ρ| := by
  have hc : Continuous fun r : ℝ => r + β * (r ^ 2 - x₀ ^ 2) * r := by fun_prop
  rcases le_total x₀ ρ with h | h
  · obtain ⟨r, ⟨r1, r2⟩, h2⟩ := intermediate_value_Icc h hc.continuousOn (show ρ ∈ Set.Icc _ _ from ⟨by simpa using h, by
      have : 0 ≤ β * (ρ ^ 2 - x₀ ^ 2) * ρ := mul_nonneg (mul_nonneg hβ (by nlinarith)) hρ
      show ρ ≤ ρ + β * (ρ ^ 2 - x₀ ^ 2) * ρ
      linarith⟩)
    have hr : 0 ≤ r := hx.trans r1
    have a1 : 0 ≤ r ^ 2 - x₀ ^ 2 := by nlinarith
    have a2 : r ^ 2 - x₀ ^ 2 ≤ ρ ^ 2 - x₀ ^ 2 := by nlinarith
    refine ⟨r, hr, h2, r2.trans (le_max_left _ _), ?_⟩
    rw [abs_of_nonneg (mul_nonneg a1 hr), abs_of_nonneg (mul_nonneg (a1.trans a2) hρ)]
    have := mul_le_mul a2 r2 hr (a1.trans a2)
    have := mul_nonneg (a1.trans a2) hρ
    linarith
  · obtain ⟨r, ⟨r1, r2⟩, h2⟩ := intermediate_value_Icc h hc.continuousOn (show ρ ∈ Set.Icc _ _ from ⟨by
      have : β * (ρ ^ 2 - x₀ ^ 2) * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ (by nlinarith)) hρ
      show ρ + β * (ρ ^ 2 - x₀ ^ 2) * ρ ≤ ρ
      linarith, by simpa using h⟩)
    have hr : 0 ≤ r := hρ.trans r1
    have h2' : r + β * (r ^ 2 - x₀ ^ 2) * r = ρ := h2
    have h3 : r ≤ 2 * ρ := by
      have : β * (r ^ 2 - x₀ ^ 2) * r = -(β * x₀ ^ 2) * r + β * r ^ 2 * r := by ring
      have h4 : 0 ≤ β * r ^ 2 * r := by positivity
      nlinarith
    have a1 : 0 ≤ x₀ ^ 2 - r ^ 2 := by nlinarith
    have a2 : x₀ ^ 2 - r ^ 2 ≤ x₀ ^ 2 - ρ ^ 2 := by nlinarith
    refine ⟨r, hr, h2, r2.trans (le_max_right _ _), ?_⟩
    have e1 : |(r ^ 2 - x₀ ^ 2) * r| = (x₀ ^ 2 - r ^ 2) * r := by rw [abs_mul, abs_of_nonneg hr, abs_sub_comm, abs_of_nonneg a1]
    have e2 : |(ρ ^ 2 - x₀ ^ 2) * ρ| = (x₀ ^ 2 - ρ ^ 2) * ρ := by rw [abs_mul, abs_of_nonneg hρ, abs_sub_comm, abs_of_nonneg (a1.trans a2)]
    rw [e1, e2]
    have := mul_le_mul a2 h3 hr (a1.trans a2)
    linarith

/-- the size of the potential force, without the factor `4 lamR`, at a site that satisfies its condition. -/
theorem force_le {e X t U : ℝ} (he : 0 < e) (hX : 0 ≤ X) (hX1 : X ≤ 1) (ht : 1 ≤ t) (hU : 0 ≤ U) (H : if Real.sqrt e ≤ X then X * |U / e - X / e| ≤ t else Real.sqrt e * (U / e) ≤ t) (hs : Real.sqrt e * t ≤ 1) :
    |(U ^ 2 - X ^ 2) * U| ≤ 6 * (e * t) * (1 + Real.sqrt e * t ^ 2) := by
  have h1 : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  have h2 : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
  set q := Real.sqrt e with hq
  have ht0 : 0 < t := by linarith
  split_ifs at H with h
  · have hX' : 0 < X := h1.trans_le h
    have h3 : X * |U - X| ≤ e * t := by
      have : |U / e - X / e| = |U - X| / e := by rw [← sub_div, abs_div, abs_of_pos he]
      rw [this, ← mul_div_assoc, div_le_iff₀ he] at H; linarith
    set w := e * t / X with hw
    have hw0 : 0 ≤ w := by positivity
    have h4 : |U - X| ≤ w := by rw [hw, le_div_iff₀ hX']; linarith
    have hwX : w * X = e * t := by rw [hw]; field_simp
    have h5 : w ≤ q * t := by
      rw [hw, div_le_iff₀ hX', ← h2]
      calc q * q * t = q * t * q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    have h6 : U ≤ X + w := by linarith [(abs_le.1 h4).2]
    have e1 : |(U ^ 2 - X ^ 2) * U| = |U - X| * ((U + X) * U) := by
      rw [show (U ^ 2 - X ^ 2) * U = (U - X) * ((U + X) * U) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (U + X) * U)]
    rw [e1]
    calc |U - X| * ((U + X) * U) ≤ w * ((2 * X + w) * (X + w)) := mul_le_mul h4 (mul_le_mul (by linarith) h6 hU (by positivity)) (by positivity) hw0
      _ = w * X * (2 * X + 3 * w) + w * w * w := by ring
      _ ≤ e * t * (2 * 1 + 3 * 1) + e * t * (q * t ^ 2) := by
          rw [hwX]
          refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_
          calc w * w * w ≤ q * t * (q * t) * (q * t) := mul_le_mul (mul_le_mul h5 h5 hw0 (by positivity)) h5 hw0 (by positivity)
            _ = q * q * t * (q * t ^ 2) := by ring
            _ = _ := by rw [h2]
      _ ≤ _ := by nlinarith [mul_pos he ht0, mul_nonneg (mul_pos he ht0).le (by positivity : 0 ≤ q * t ^ 2)]
  · have h' : X ≤ q := (not_le.1 h).le
    have h3 : U ≤ q * t := by
      rw [← mul_div_assoc, div_le_iff₀ he, ← h2] at H
      have : q * U ≤ q * (q * t) := by linarith
      exact le_of_mul_le_mul_left this h1
    have h4 : |U ^ 2 - X ^ 2| ≤ 2 * (e * t ^ 2) := by
      have a1 : U ^ 2 ≤ e * t ^ 2 := by
        calc U ^ 2 ≤ (q * t) ^ 2 := pow_le_pow_left₀ hU h3 2
          _ = e * t ^ 2 := by rw [mul_pow, sq q, h2]
      have a2 : X ^ 2 ≤ e * t ^ 2 := by
        calc X ^ 2 ≤ (q * t) ^ 2 := pow_le_pow_left₀ hX (h'.trans (le_mul_of_one_le_right h1.le ht)) 2
          _ = e * t ^ 2 := by rw [mul_pow, sq q, h2]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg U, sq_nonneg X]
    rw [abs_mul, abs_of_nonneg hU]
    calc |U ^ 2 - X ^ 2| * U ≤ 2 * (e * t ^ 2) * (q * t) := mul_le_mul h4 h3 hU (by positivity)
      _ = 2 * (e * t) * (q * t ^ 2) := by ring
      _ ≤ _ := by nlinarith [mul_pos he ht0, mul_nonneg (mul_pos he ht0).le (by positivity : 0 ≤ q * t ^ 2)]

end

end WiP
end PaperLean

/-!
# The centre over a block is nearly constant if the conditions hold in the ball of the centre (step 5 of `CutWin`; used also for `HeldOK`)
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)
open CoP (CrF)

/-- the distance against the exponential weight. -/
theorem dist_exp {g D a : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hD : 0 ≤ D) (ha : D ≤ a + 1) : 30 * D ^ 2 ≤ 200 / g ^ 2 * Real.exp (g * a) ∧ 2 * (D + 1) ≤ 200 / g ^ 2 * Real.exp (g * a) := by
  have e1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.le).trans (by norm_num)
  have hp := Real.exp_pos (g * a)
  have h1 : (g * D) ^ 2 ≤ 6 * Real.exp (g * a) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hg.le hD)
    have h3 : Real.exp (g * D) ≤ Real.exp (g * a) * 3 := by
      calc Real.exp (g * D) ≤ Real.exp (g * a + 1) := Real.exp_le_exp.2 (by nlinarith)
        _ = Real.exp (g * a) * Real.exp 1 := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hp.le
    nlinarith [mul_nonneg hg.le hD]
  have h4 : g * (D + 1) ≤ 9 * Real.exp (g * a) := by
    have h2 := Real.add_one_le_exp (g * (D + 1))
    have h3 : Real.exp (g * (D + 1)) ≤ Real.exp (g * a) * 9 := by
      calc Real.exp (g * (D + 1)) ≤ Real.exp (g * a + (1 + 1)) := Real.exp_le_exp.2 (by nlinarith)
        _ = Real.exp (g * a) * (Real.exp 1 * Real.exp 1) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos 1]) hp.le
    linarith
  have hg2 : 0 < g ^ 2 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hg2]; nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hg2]; nlinarith

section
variable {M N h : ℕ} [NeZero M] {δ Mc x₀ : ℝ}

theorem bt_bd (hh : h ≤ N) : 0 ≤ FlP.bt N h ∧ FlP.bt N h ≤ 25 ^ (N - h) := by
  rcases Nat.eq_zero_or_pos (N - h) with h0 | h0
  · have : N = h := by omega
    subst this
    rw [FlP.bt_top]; exact ⟨le_rfl, by positivity⟩
  · have h1 := FlP.pin_ge h0
    unfold FlP.bt
    refine ⟨div_nonneg (by positivity) (by linarith), div_le_self (by positivity) (by linarith)⟩

/-- **the constant configuration** with the scalar datum `ζ₀`: its data of the next finer height differ from `ζ₀` by the potential force. -/
theorem cst_cfg [LamR] (K : GKer M N δ Mc) (hh : h < N) (hx0 : 0 ≤ x₀) (hx : lamHi * (x₀ * 5 ^ (N - h)) ≤ 1) (ζ₀ : ℂ) : ∃ G : FF M N, Crit K h x₀ G (fun _ => ζ₀) (fun _ => (starRingEnd ℂ) ζ₀) 0 ∧ G.α = 0 ∧
    (∀ cD : ℝ, 0 ≤ cD → ‖ζ₀‖ ≤ cD * (1 / 5 : ℝ) ^ (N - h) → x₀ ≤ cD * (1 / 5 : ℝ) ^ (N - h) → FBd N h (SysPt _) (fun _ => G) cD) ∧
    ∀ x, ‖G.dat (h + 1) x₀ x - ζ₀‖ ≤ lamHi * (25 ^ (N - h) * |(‖ζ₀‖ ^ 2 - x₀ ^ 2) * ‖ζ₀‖|) := by
  obtain ⟨b1, b2⟩ := bt_bd (N := N) hh.le
  obtain ⟨b3, b4⟩ := bt_bd (N := N) (h := h + 1) hh
  have b5 : (25 : ℝ) ^ (N - (h + 1)) ≤ 25 ^ (N - h) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h25 : (25 : ℝ) ^ (N - h) = (5 ^ (N - h)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hβx : 4 * lamR * FlP.bt N h * x₀ ^ 2 ≤ 1 / 2 := by
    have h1 : FlP.bt N h * x₀ ^ 2 ≤ 25 ^ (N - h) * x₀ ^ 2 := mul_le_mul_of_nonneg_right b2 (sq_nonneg _)
    have h2 : (25 : ℝ) ^ (N - h) * x₀ ^ 2 = (x₀ * 5 ^ (N - h)) ^ 2 := by rw [h25]; ring
    have h3 : 8 * lamR * (x₀ * 5 ^ (N - h)) ^ 2 ≤ 1 := by
      have a1 : 8 * lamR ≤ lamHi ^ 2 := le_lamHi.trans (by nlinarith [one_le_lamHi])
      have a2 : (lamHi * (x₀ * 5 ^ (N - h))) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hx
      rw [mul_pow] at a2
      exact (mul_le_mul_of_nonneg_right a1 (sq_nonneg _)).trans a2
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity : (0 : ℝ) ≤ 4 * lamR)
    linarith
  obtain ⟨r, r0, r1, r2, r3⟩ := cst_sol (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * lamR) b1) (norm_nonneg ζ₀) hx0 hβx
  -- the phase
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ ζ₀ = c * (‖ζ₀‖ : ℂ) := ⟨Complex.exp (Complex.arg ζ₀ * Complex.I), Complex.norm_exp_ofReal_mul_I _, by rw [mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I ζ₀).symm⟩
  have hc3 : c * (starRingEnd ℂ) c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; norm_num
  have hc4 : ‖(starRingEnd ℂ) c‖ = 1 := by rw [RCLike.norm_conj]; exact hc1
  have hdc : FlP.dc N h x₀ (r : ℂ) = (‖ζ₀‖ : ℂ) := by
    rw [← r1]; unfold FlP.dc; push_cast; ring
  have H := CeP.crit_c hc3 (FlP.crit_const K hh.le x₀ (r : ℂ))
  rw [hdc] at H
  have e1 : (fun _ : Si (side M h) => c * (‖ζ₀‖ : ℂ)) = fun _ => ζ₀ := by funext _; exact hc2.symm
  have e2 : (fun _ : Si (side M h) => (starRingEnd ℂ) c * (‖ζ₀‖ : ℂ)) = fun _ => (starRingEnd ℂ) ζ₀ := by
    funext _; conv_rhs => rw [hc2]
    rw [map_mul, Complex.conj_ofReal]
  rw [e1, e2] at H
  refine ⟨CeP.phF c ((starRingEnd ℂ) c) (FlP.Fc M N r), H, rfl, fun cD hcD h1 h2 => CeP.fbd_c hc1 hc4 (FlP.fbd_const hcD ?_ _), fun x => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r0]; exact r2.trans (max_le h1 h2)
  · have e3 : (CeP.phF c ((starRingEnd ℂ) c) (FlP.Fc M N r)).dat (h + 1) x₀ x = c * FlP.dc N (h + 1) x₀ r := by
      rw [← (FlP.dat_const (M := M) (N := N) (h := h + 1) hh x₀ (r : ℂ) x).1]
      exact CeP.dat_c hc3 _ _ _ x
    have e4 : c * FlP.dc N (h + 1) x₀ (r : ℂ) - ζ₀ = c * ((4 * lamR * (FlP.bt N (h + 1) - FlP.bt N h) * ((r ^ 2 - x₀ ^ 2) * r) : ℝ) : ℂ) := by
      conv_lhs => rw [hc2, ← hdc]
      unfold FlP.dc; push_cast; ring
    rw [e3, e4, norm_mul, hc1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h3 : |4 * lamR * (FlP.bt N (h + 1) - FlP.bt N h)| ≤ lamHi * 25 ^ (N - h) / 2 := by
      have a1 : |FlP.bt N (h + 1) - FlP.bt N h| ≤ 25 ^ (N - h) := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * lamR)]
      have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 4 * lamR)
      have a3 := mul_le_mul_of_nonneg_right le_lamHi (by positivity : (0 : ℝ) ≤ 25 ^ (N - h))
      linarith
    calc _ ≤ lamHi * 25 ^ (N - h) / 2 * (2 * |(‖ζ₀‖ ^ 2 - x₀ ^ 2) * ‖ζ₀‖|) := mul_le_mul h3 r3 (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem crF_of [LamR] {K : GKer M N δ Mc} (hh : h ≤ N) {F : FF M N} {ζ ζ' : Sc M h} {a : Bf M h} (H : Crit K h x₀ F ζ ζ' a) : CrF K h x₀ F ∧ F.dat h x₀ = ζ ∧ F.dat' h x₀ = ζ' ∧ Qb N h F.α = a := by
  obtain ⟨e1, e2, -⟩ := datEq δ Mc M N h hh K x₀ F _ _ _ H
  refine ⟨?_, e1, e2, H.avg⟩
  unfold CrF
  rw [e1, e2, H.avg]; exact H

end

end

end WiP
end PaperLean

/-!
# The common estimate, first part: the comparison of the centre with a constant configuration
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)
open CoP (CrF)

/-- the numbers of the estimate `cen`. -/
theorem cen_num {e e' t X s c₇ c₂ cw g : ℝ} (he' : 0 < e') (hE : e = Real.sqrt 5 * e') (ht : 1 ≤ t) (hs : 1 ≤ s) (hc : 0 < c₇) (hc2 : c₇ ≤ c₂) (hc1 : c₂ ≤ 1) (hg : 0 < g) (hg1 : g ≤ 1) (hcw : cw = g / 40)
    (h1 : (s + 1) * Real.sqrt e' * t ≤ cw * c₇) (h2 : X ≤ cw * c₇) :
    Real.sqrt e * t ≤ c₇ / 20 ∧ X + Real.sqrt e * t ≤ c₇ / 4 ∧ X ≤ 1 ∧ 2 * s * (e * t) ≤ c₇ / 4 ∧ 200 / g ^ 2 * (e * t) ≤ c₂ / 3 := by
  have a1 : 0 < Real.sqrt e' := Real.sqrt_pos.2 he'
  have a2 : Real.sqrt e' * Real.sqrt e' = e' := Real.mul_self_sqrt he'.le
  have a3 := sq5 he'.le
  rw [← hE] at a3
  set q := Real.sqrt e' with hq
  have b1 : q * t ≤ cw * c₇ := by nlinarith [mul_pos a1 (by linarith : 0 < t)]
  have b2 : s * q * t ≤ cw * c₇ := by nlinarith [mul_pos a1 (by linarith : 0 < t)]
  have b3 : q ≤ cw * c₇ := (le_mul_of_one_le_right a1.le ht).trans b1
  have hcw0 : 0 < cw := by rw [hcw]; positivity
  have hcw1 : cw ≤ 1 / 40 := by rw [hcw]; linarith
  have b4 : cw * c₇ ≤ c₇ / 40 := by nlinarith
  have b5 : cw * c₇ ≤ cw := by nlinarith
  have b6 : e ≤ 9 / 4 * e' := by rw [hE]; exact mul_le_mul_of_nonneg_right s5_le he'.le
  have b7 : e * t ≤ 9 / 4 * (cw * (cw * c₇)) := by
    calc e * t ≤ 9 / 4 * e' * t := mul_le_mul_of_nonneg_right b6 (by linarith)
      _ = 9 / 4 * (q * (q * t)) := by rw [← a2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (b3.trans b5) b1 (by positivity) hcw0.le) (by norm_num)
  refine ⟨?_, ?_, by linarith, ?_, ?_⟩
  · calc Real.sqrt e * t ≤ 3 / 2 * q * t := mul_le_mul_of_nonneg_right a3 (by linarith)
      _ ≤ _ := by nlinarith
  · have : Real.sqrt e * t ≤ 3 / 2 * q * t := mul_le_mul_of_nonneg_right a3 (by linarith)
    nlinarith
  · calc 2 * s * (e * t) ≤ 2 * s * (9 / 4 * e' * t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b6 (by linarith)) (by linarith)
      _ = 9 / 2 * (q * (s * q * t)) := by rw [← a2]; ring
      _ ≤ 9 / 2 * (cw * (cw * c₇)) := mul_le_mul_of_nonneg_left (mul_le_mul (b3.trans b5) b2 (by positivity) hcw0.le) (by norm_num)
      _ ≤ 9 / 2 * (1 / 40 * (c₇ / 40)) := mul_le_mul_of_nonneg_left (mul_le_mul hcw1 b4 (by positivity) (by norm_num)) (by norm_num)
      _ ≤ _ := by linarith
  · have hg2 : 0 < g ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hg2]
    calc 200 * (e * t) ≤ 200 * (9 / 4 * (cw * (cw * c₇))) := mul_le_mul_of_nonneg_left b7 (by norm_num)
      _ = 450 / 1600 * c₇ * g ^ 2 := by rw [hcw]; ring
      _ ≤ _ := by nlinarith


/-- two configurations are close near `y₀`: a function of the configuration with the bound `B` for all families of critical configurations differs by the fraction `ρ` of `B`. -/
def Cls [LamR] {M N : ℕ} [NeZero M] {δ Mc : ℝ} (K : GKer M N δ Mc) (h : ℕ) (x₀ g c : ℝ) (y₀ : Si (side M h)) (G₁ G₂ : FF M N) (ρ : ℝ) : Prop :=
  ∀ (Φ : FF M N → ℂ) (B : ℝ) (x : Si (side M N)) (r : ℕ), dT (prj N h x) y₀ ≤ r →
    (∀ s' : Sys (Si (side M N)), SysH N h g s' → ∀ G : s'.Om → FF M N, (∀ ω, CrF K h x₀ (G ω)) → FBd N h s' G c → s'.NB x (fun ω => Φ (G ω)) B) → ‖Φ G₁ - Φ G₂‖ ≤ 2 * B * ρ * 3 ^ (r + 1)

section
variable [LamR]
variable {M N h : ℕ} [NeZero M] {δ Mc x₀ g : ℝ} {k : MinC}

/-- distances of fine points and of their sites. -/
theorem near_exp (hg : 0 < g) (hg1 : g ≤ 1) (hh : h ≤ N) {xs : Si (side M N)} (x : Si (side M N)) (r : ℕ) (hr : dT (prj N h x) (prj N h xs) ≤ r) : Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ)) ≤ 3 ^ (r + 1) := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - h) := by positivity
  have hu5 : (1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  have h3 := MiP.dT_prj hh x xs
  have h4 : (dT x xs : ℝ) ≤ 5 ^ (N - h) * ((r : ℝ) + 1) := by
    have h5 : dT x xs ≤ 5 ^ (N - h) * (r + 1) := by
      have := Nat.mul_le_mul_left (5 ^ (N - h)) (show dT (prj N h x) (prj N h xs) + 1 ≤ r + 1 by omega); omega
    exact_mod_cast h5
  have h5 : g * (1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
    calc g * (1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ) ≤ 1 * (1 / 5 : ℝ) ^ (N - h) * (5 ^ (N - h) * ((r : ℝ) + 1)) := mul_le_mul (mul_le_mul_of_nonneg_right hg1 hu.le) h4 (Nat.cast_nonneg _) (by positivity)
      _ = ((1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h)) * (r + 1) := by ring
      _ = _ := by rw [hu5]; push_cast; ring
  exact (Real.exp_le_exp.2 h5).trans (MiP.expn_le _)

theorem dist_u (hh : h ≤ N) (x xs : Si (side M N)) : (dT (prj N h x) (prj N h xs) : ℝ) ≤ (1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ) + 1 := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - h) := by positivity
  have hu5 : (1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  have h3 := TaP.dT_prj_low hh x xs
  have h4 : (5 : ℝ) ^ (N - h) * (dT (prj N h x) (prj N h xs) : ℝ) + 1 ≤ dT x xs + 5 ^ (N - h) := by exact_mod_cast h3
  have h5 := mul_le_mul_of_nonneg_left h4 hu.le
  have h6 : (1 / 5 : ℝ) ^ (N - h) * ((5 : ℝ) ^ (N - h) * (dT (prj N h x) (prj N h xs) : ℝ) + 1) = (dT (prj N h x) (prj N h xs) : ℝ) + (1 / 5 : ℝ) ^ (N - h) := by rw [mul_add, ← mul_assoc, hu5]; ring
  have h7 : (1 / 5 : ℝ) ^ (N - h) * ((dT x xs : ℝ) + 5 ^ (N - h)) = (1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ) + 1 := by rw [mul_add, hu5]
  rw [h6, h7] at h5; linarith

/-- **the solution with data that are constant up to the square of the distance, against the constant solution.** -/
theorem cls_of (hF1 : MinF1 δ Mc g k) (hg : 0 < g) (hg1 : g ≤ 1) (hM : 2 * k.M₁ ∣ M) (hh : h < N) (K : GKer M N δ Mc) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - h) ≤ k.c₂) (hx3 : x₀ * 5 ^ (N - h) ≤ k.c₂ / 3) (y₀ : Si (side M h))
    (z : Sc M h) (a : Bf M h) {Ω : ℝ} (hΩ : 0 < Ω) (hΩ2 : 200 / g ^ 2 * Ω ≤ k.c₂ / 3) (hz : ∀ x, ‖z x‖ ≤ k.c₂ / 3 * (1 / 5 : ℝ) ^ (N - h)) (ha : ∀ b, ‖a b‖ ≤ k.c₂ / 3 * (1 / 5 : ℝ) ^ (N - h))
    (hz1 : ∀ x, ‖z x - z y₀‖ ≤ 30 * (dT x y₀ : ℝ) ^ 2 * Ω * (1 / 5 : ℝ) ^ (N - h)) (ha1 : ∀ b, ‖a b‖ ≤ 2 * ((dT b.1 y₀ : ℝ) + 1) * Ω * (1 / 5 : ℝ) ^ (N - h)) :
    ∃ G₂ : FF M N, G₂.α = 0 ∧ (∀ x, ‖G₂.dat (h + 1) x₀ x - z y₀‖ ≤ lamHi * (25 ^ (N - h) * |(‖z y₀‖ ^ 2 - x₀ ^ 2) * ‖z y₀‖|)) ∧
      Cls K h x₀ g (k.Cm * k.c₂) y₀ (solv K h x₀ k.c₀ z (CeP.cj z) a) G₂ (200 / g ^ 2 * Ω / (k.c₂ / 3)) := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - h) := by positivity
  have hu5 : (1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  have hc2 := k.c₂_pos
  have hc21 : k.c₂ ≤ 1 := k.c₂_le.trans k.c₀_le
  have hτ0 : 0 < k.c₂ / 3 := by positivity
  obtain ⟨s1, s2, s3⟩ := CeP.solv_small hg hF1 hM hh.le K hx0 hx hτ0.le (by linarith) (z, a) ⟨hz, ha⟩
  simp only at s1 s2
  set G₁ := solv K h x₀ k.c₀ z (CeP.cj z) a with hG₁
  obtain ⟨c1, c1a, c1b, c1c⟩ := crF_of hh.le s1
  obtain ⟨G₂, g1, g2, g3, g4⟩ := cst_cfg K hh hx0 (by have := k.lam_le₂ hx; linarith) (z y₀)
  obtain ⟨c2, c2a, c2b, c2c⟩ := crF_of hh.le g1
  have hx2 : x₀ ≤ k.c₂ / 3 * (1 / 5 : ℝ) ^ (N - h) := by
    have : x₀ = x₀ * 5 ^ (N - h) * (1 / 5 : ℝ) ^ (N - h) := by rw [mul_assoc, mul_comm (5 ^ (N - h)), hu5, mul_one]
    rw [this]; exact mul_le_mul_of_nonneg_right hx3 hu.le
  have hc0 := k.c₂_le
  have b2 := g3 k.c₀ k.c₀_pos.le ((hz y₀).trans (mul_le_mul_of_nonneg_right (by linarith) hu.le)) (hx2.trans (mul_le_mul_of_nonneg_right (by linarith) hu.le))
  have b1 := MiP.FBd.mono' s2 s3
  obtain ⟨xs, hxs⟩ := MiP.fib_ne hh.le y₀
  refine ⟨G₂, g2, g4, fun Φ B x r hr hΦ => ?_⟩
  have hκ0 : 0 < 200 / g ^ 2 * Ω := by positivity
  have hexp : ∀ x : Si (side M N), Real.exp (g * ((1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ))) = Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ)) := fun x => by rw [mul_assoc]
  have hdz : ∀ x : Si (side M N), ‖z (prj N h x) - z y₀‖ ≤ 200 / g ^ 2 * Ω * (1 / 5 : ℝ) ^ (N - h) * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ)) := fun x => by
    have h3 := dist_u hh.le x xs
    rw [hxs] at h3
    have h4 := (dist_exp hg hg1 (Nat.cast_nonneg _) h3).1
    rw [hexp] at h4
    refine (hz1 _).trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hΩ.le) hu.le
    refine this.trans (le_of_eq (by ring))
  have hda : ∀ (x : Si (side M N)) μ, ‖a (prj N h x, μ)‖ ≤ 200 / g ^ 2 * Ω * (1 / 5 : ℝ) ^ (N - h) * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x xs : ℝ)) := fun x μ => by
    have h3 := dist_u hh.le x xs
    rw [hxs] at h3
    have h4 := (dist_exp hg hg1 (Nat.cast_nonneg _) h3).2
    rw [hexp] at h4
    refine (ha1 _).trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hΩ.le) hu.le
    refine this.trans (le_of_eq (by ring))
  have h3 := cmp (Φ := Φ) (B' := B) (x' := x) hF1 hg hM hh.le K hx0 hx hτ0 (by linarith) hκ0 hΩ2 xs c1 c2 b1 b2
    (fun x => by
      rw [c1a, c1b, c1c]
      exact ⟨hz x, by show ‖(starRingEnd ℂ) _‖ ≤ _; rw [RCLike.norm_conj]; exact hz x, fun μ => ha _⟩)
    (fun x => by
      rw [c2a, c2b, c2c]
      exact ⟨hz _, by rw [RCLike.norm_conj]; exact hz _, fun μ => by rw [Pi.zero_apply, norm_zero]; exact mul_nonneg hτ0.le hu.le⟩)
    (fun x => by
      rw [c1a, c1b, c1c, c2a, c2b, c2c]
      refine ⟨hdz x, ?_, fun μ => by rw [Pi.zero_apply, sub_zero]; exact hda x μ⟩
      show ‖(starRingEnd ℂ) (z (prj N h x)) - (starRingEnd ℂ) (z y₀)‖ ≤ _
      rw [← map_sub, RCLike.norm_conj]; exact hdz x)
    (fun s' hs' G hG hGb => hΦ s' hs' G hG (MiP.FBd.mono' hGb (le_of_eq (by ring))))
  have hCc : k.c₂ / 3 ≤ k.Cm * k.c₂ := by
    have := mul_le_mul_of_nonneg_right k.Cm_le hc2.le
    linarith
  have hB : 0 ≤ B := by
    have := hΦ (SysPt _) (MiP.sysPt_H hg.le) (fun _ => G₂) (fun _ => c2) (g3 _ (hτ0.le.trans hCc) ((hz y₀).trans (mul_le_mul_of_nonneg_right hCc hu.le)) (hx2.trans (mul_le_mul_of_nonneg_right hCc hu.le)))
    exact this.nonneg
  refine h3.trans (mul_le_mul_of_nonneg_left (near_exp hg hg1 hh.le x r (by rw [hxs]; exact hr)) ?_)
  positivity

end

end

end WiP
end PaperLean

/-!
# The common estimate: the centre over a block is nearly constant
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)
open CoP (CrF)

section
variable {M N h : ℕ} [NeZero M] {δ Mc x₀ g : ℝ}

/-- the scalar label. -/
theorem cls_dat [LamR] {K : GKer M N δ Mc} (hg : 0 < g) (hg1 : g ≤ 1) (hh : h < N) {Cd c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 25) (hCd : 0 ≤ Cd)
    (HCd : ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, CrF K h x₀ (F ω)) → FBd N h s F c → ∀ x : Si (side M N), s.NB x (fun ω => (F ω).dat (h + 1) x₀ (prj N (h + 1) x)) (Cd * c * (1 / 5 : ℝ) ^ (N - h)))
    {y₀ : Si (side M h)} {G₁ G₂ : FF M N} {ρ : ℝ} (hρ : 0 ≤ ρ) (H : Cls K h x₀ g c y₀ G₁ G₂ ρ) (h2 : G₂.α = 0) (x : Si (side M (h + 1))) (hx : bl (n := side M h) x = y₀) :
    ‖Complex.exp (Complex.I * phs N h G₁.α x) * G₁.dat (h + 1) x₀ x - G₂.dat (h + 1) x₀ x‖ ≤ 54 * Cd * ρ * (1 / 5 : ℝ) ^ (N - h) := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - h) := by positivity
  obtain ⟨x', hx'⟩ := MiP.fib_ne (show h + 1 ≤ N from hh) x
  have hxp : prj N h x' = y₀ := by rw [MiP.prj_lt hh, hx']; exact hx
  have h3 := H (fun F => Complex.exp (Complex.I * phs N h F.α (prj N (h + 1) x')) * F.dat (h + 1) x₀ (prj N (h + 1) x')) (9 * (Cd * 1 * (1 / 5 : ℝ) ^ (N - h))) x' 0 (by rw [hxp, MiP.dT_self]) fun s' hs' G hG hGb => by
    have h4 := CoP.phs_bd hs' hg.le hg1 hh hc hGb x'
    refine ((MiP.imul h4).exp.mul (HCd s' hs' G hG hGb x')).mono ?_
    have h6 : Real.exp (44 * c) ≤ 9 := by
      calc _ ≤ Real.exp ((2 : ℕ) : ℝ) := Real.exp_le_exp.2 (by push_cast; linarith)
        _ ≤ 3 ^ 2 := MiP.expn_le 2
        _ = 9 := by norm_num
    refine mul_le_mul h6 ?_ (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCd) hu.le
  have h6 : ‖Complex.exp (Complex.I * phs N h G₁.α (prj N (h + 1) x')) * G₁.dat (h + 1) x₀ (prj N (h + 1) x') - Complex.exp (Complex.I * phs N h G₂.α (prj N (h + 1) x')) * G₂.dat (h + 1) x₀ (prj N (h + 1) x')‖ ≤ _ := h3
  rw [hx', h2, VaP.phs_zero hh, mul_zero, Complex.exp_zero, one_mul] at h6
  exact h6.trans (le_of_eq (by ring))

/-- the angles. -/
theorem cls_ang [LamR] {K : GKer M N δ Mc} (hg : 0 < g) (hg1 : g ≤ 1) (hh : h < N) {Cd c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 25) (hCd : 1 ≤ Cd)
    (HCd : ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, CrF K h x₀ (F ω)) → FBd N h s F c → ∀ (x : Si (side M N)) μ, s.NB x (fun ω => Qb N (h + 1) (F ω).α (prj N (h + 1) x, μ)) (Cd * c * (1 / 5 : ℝ) ^ (N - h)))
    {y₀ : Si (side M h)} {G₁ G₂ : FF M N} {ρ : ℝ} (hρ : 0 ≤ ρ) (H : Cls K h x₀ g c y₀ G₁ G₂ ρ) (h2 : G₂.α = 0) (b : Bo (side M (h + 1))) (hb : bl (n := side M h) b.1 = y₀) :
    |axA N h G₁.α b| ≤ 50 * Cd * ρ := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - h) := by positivity
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd
  obtain ⟨x', hx'⟩ := MiP.fib_ne (show h + 1 ≤ N from hh) b.1
  obtain ⟨x'', hx''⟩ := MiP.fib_ne (show h + 1 ≤ N from hh) (b.1 + ev _ b.2)
  have hxp : dT (prj N h x') y₀ ≤ 0 := by
    have : prj N h x' = y₀ := by rw [MiP.prj_lt hh, hx']; exact hb
    rw [this, MiP.dT_self]
  have hxq : dT (prj N h x'') y₀ ≤ 1 := by
    rw [MiP.prj_lt hh, hx'', ← hb]
    have h3 : dT (MiP.bls h (b.1 + ev _ b.2)) (bl (n := side M h) b.1) * 5 ≤ 1 + 4 := by
      have h4 := TaP.dT_bl_low (n := side M h) (b.1 + ev _ b.2) b.1
      have h5 := MiP.dT_ev1 b.1 b.2
      rw [MiP.dT_comm] at h5
      have h6 : 5 * dT (bl (n := side M h) (b.1 + ev _ b.2)) (bl (n := side M h) b.1) ≤ 1 + 4 := h4.trans (Nat.add_le_add_right h5 4)
      rw [mul_comm]; exact h6
    omega
  have p1 := H (fun F => phs N h F.α (prj N (h + 1) x')) 2 x' 0 hxp fun s' hs' G hG hGb => (CoP.phs_bd hs' hg.le hg1 hh hc hGb x').mono (by linarith)
  have p2 := H (fun F => phs N h F.α (prj N (h + 1) x'')) 2 x'' 1 hxq fun s' hs' G hG hGb => (CoP.phs_bd hs' hg.le hg1 hh hc hGb x'').mono (by linarith)
  have p3 := H (fun F => Qb N (h + 1) F.α (prj N (h + 1) x', b.2)) (Cd * 1 * (1 / 5 : ℝ) ^ (N - h)) x' 0 hxp fun s' hs' G hG hGb =>
    (HCd s' hs' G hG hGb x' b.2).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCd0) hu.le)
  simp only [h2, VaP.phs_zero hh, VaP.Qb_zero (show h + 1 ≤ N from hh), Pi.zero_apply, sub_zero, hx', hx''] at p1 p2 p3
  have r4 : ‖(5 : ℂ) ^ (N - (h + 1)) * Qb N (h + 1) G₁.α b‖ ≤ 2 * Cd * ρ := by
    rw [norm_mul, norm_pow]
    have h5 : ‖(5 : ℂ)‖ = 5 := by norm_num
    have h6 : (5 : ℝ) ^ (N - (h + 1)) * (1 / 5 : ℝ) ^ (N - h) = 1 / 5 := by
      rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    rw [h5]
    calc (5 : ℝ) ^ (N - (h + 1)) * _ ≤ 5 ^ (N - (h + 1)) * (2 * (Cd * 1 * (1 / 5 : ℝ) ^ (N - h)) * ρ * 3 ^ (0 + 1)) := mul_le_mul_of_nonneg_left p3 (by positivity)
      _ = 6 * Cd * ρ * ((5 : ℝ) ^ (N - (h + 1)) * (1 / 5 : ℝ) ^ (N - h)) := by ring
      _ ≤ _ := by rw [h6]; nlinarith [mul_nonneg hCd0 hρ]
  unfold axA
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_))
  have h7 : ρ ≤ Cd * ρ := le_mul_of_one_le_left hρ hCd
  have q1 : ‖phs N h G₁.α b.1‖ ≤ 12 * ρ := p1.trans (le_of_eq (by ring))
  have q2 : ‖phs N h G₁.α (b.1 + ev _ b.2)‖ ≤ 36 * ρ := p2.trans (le_of_eq (by ring))
  have e5 : 50 * Cd * ρ = 50 * (Cd * ρ) := by ring
  have e6 : 2 * Cd * ρ = 2 * (Cd * ρ) := by ring
  rw [e6] at r4
  rw [e5]
  refine (add_le_add (add_le_add r4 q1) q2).trans ?_
  linarith

end

/-- **the common estimate.** If the conditions of the lattice of height `h` hold with the threshold `t` in the ball of radius `s` around `y₀`, then the data are regular there and over the block of `y₀` the centre is nearly constant. -/
theorem cen [LamR] {δ Mc g : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < g) (hg1 : g ≤ 1) (hF1 : MinF1 δ Mc g k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M N h s : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (c₇ t : ℝ), p.CenOK δ Mc k h s c₇ → 1 ≤ t →
    ((s : ℝ) + 1) * Real.sqrt (p.eh (h + 1)) * t ≤ g / 40 * c₇ → p.xh h ≤ g / 40 * c₇ → ∀ (y : Yy (side M h)) (y₀ : Si (side M h)),
    (∀ x, dT x y₀ ≤ s → p.cndX h t y x) → (∀ b : Bo (side M h), dT b.1 y₀ ≤ s → dT (b.1 + ev _ b.2) y₀ ≤ s → cndB t y b) →
    (∀ q : Pl (side M h), (∀ i j : Fin 2, dT (q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2) y₀ ≤ s) → cndP (p.eh h) t y q) →
      p.Rgl h s c₇ y y₀ ∧ (∀ x : Si (side M (h + 1)), bl (n := side M h) x = y₀ → ‖p.zc h s c₇ y x - ((Real.sqrt 5)⁻¹ : ℝ) * y.1 y₀‖ ≤ C * t * (1 + Real.sqrt (p.eh (h + 1)) * t ^ 2)) ∧
      ∀ b : frB (side M h), bl b.1.1 = y₀ → |p.tc h s c₇ y b| ≤ C * (p.eh (h + 1) * t) := by
  obtain ⟨Cd, hCd, HCd⟩ := CoP.dat_bd (gM := g) hδ hMc hg hg1 k
  have hc2 := k.c₂_pos
  have hc21 : k.c₂ ≤ 1 := k.c₂_le.trans k.c₀_le
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd
  have hCf : 0 ≤ Cd * (200 / g ^ 2) / k.c₂ := by positivity
  refine ⟨1000 * (Cd * (200 / g ^ 2) / k.c₂) + 20 * lamHi, by linarith [one_le_lamHi], ?_⟩
  intro M N h s _ hh p c₇ t hp ht h1 h2 y y₀ hX hB hP
  obtain ⟨hδ', hMc', hc₀, he, hx, hx', hM, hs, hn, hc, hc'⟩ := hp
  subst hδ'; subst hMc'
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hE := eh_up p hh
  have he' := eh_pos p he (h + 1)
  have heh := eh_pos p he h
  obtain ⟨n1, n2, n3, n4, n5⟩ := cen_num (X := p.xh h) he' hE ht hs1 hc hc' hc21 hg hg1 rfl h1 h2
  have hu : 0 < (1 / 5 : ℝ) ^ (N - h) := by positivity
  have hu5 : (1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  have ht0 : 0 < t := by linarith
  have hXn := xh_nn p hx h
  have hΩ : 0 < p.eh h * t := mul_pos heh ht0
  have hsz : ∀ x, dT x y₀ ≤ s → p.eh h * ‖y.1 x‖ ≤ c₇ / 4 := fun x hxs => (site_e heh hXn ht0.le (hX x hxs)).trans n2
  have hc71 : c₇ ≤ 1 := hc'.trans hc21
  obtain ⟨d0, d1, d2, d3⟩ := dat_near p he hs hn y y₀ ht0.le (by linarith) hP (fun x hxs => (hsz x hxs).trans (by linarith)) hB
  have hy0 : dT y₀ y₀ ≤ s := by rw [MiP.dT_self]; exact Nat.zero_le _
  have hep : p.eps h = p.eh h * (1 / 5 : ℝ) ^ (N - h) := eps_eq p h
  have hepn : 0 ≤ p.eps h := by rw [hep]; exact mul_nonneg heh.le hu.le
  have hζn : ‖p.fz h s y y₀ y₀‖ = p.eh h * ‖y.1 y₀‖ * (1 / 5 : ℝ) ^ (N - h) := by rw [d0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hepn, hep]; ring
  have z1 : ∀ x, ‖p.fz h s y y₀ x‖ ≤ c₇ / 4 * (1 / 5 : ℝ) ^ (N - h) := fun x => by
    have e1 : ‖p.fz h s y y₀ x‖ = p.eh h * ‖y.1 (fold s y₀ x)‖ * (1 / 5 : ℝ) ^ (N - h) := by
      unfold Par.fz; rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hepn, hep]; ring
    rw [e1]; exact mul_le_mul_of_nonneg_right (hsz _ (CeP.fold_ball hn _ _)) hu.le
  have a1 : ∀ b, ‖p.fa h s y y₀ b‖ ≤ c₇ / 4 * (1 / 5 : ℝ) ^ (N - h) := fun b => (d3 b).trans (mul_le_mul_of_nonneg_right n4 hu.le)
  have hR : p.Rgl h s c₇ y y₀ := ⟨fun x => (z1 x).trans (mul_le_mul_of_nonneg_right (by linarith) hu.le), fun b => (a1 b).trans (mul_le_mul_of_nonneg_right (by linarith) hu.le)⟩
  refine ⟨hR, ?_⟩
  have hτc : c₇ / 4 ≤ k.c₂ / 3 := by linarith
  have hx3 : p.x₀ * 5 ^ (N - h) ≤ k.c₂ / 3 := h2.trans (by nlinarith)
  obtain ⟨G₂, g2, g4, g5⟩ := cls_of hF1 hg hg1 hM hh p.K hx hx' hx3 y₀ (p.fz h s y y₀) (p.fa h s y y₀) hΩ n5 (fun x => (z1 x).trans (mul_le_mul_of_nonneg_right hτc hu.le)) (fun b => (a1 b).trans (mul_le_mul_of_nonneg_right hτc hu.le)) d1 d2
  have e1 : p.cF h s y y₀ = solv p.K h p.x₀ k.c₀ (p.fz h s y y₀) (CeP.cj (p.fz h s y y₀)) (p.fa h s y y₀) := by unfold Par.cF; rw [hc₀]; rfl
  rw [← e1] at g5
  have hcs0 : 0 ≤ k.Cm * k.c₂ := mul_nonneg (zero_le_one.trans k.Cm_le) hc2.le
  have hcs : k.Cm * k.c₂ ≤ 1 / 25 := by have := k.small.1; have := k.c₀_le; linarith
  have hcsc : k.Cm * k.c₂ ≤ k.c₀ := by have := k.small.1; have := k.c₀_pos; linarith
  set ρ := 200 / g ^ 2 * (p.eh h * t) / (k.c₂ / 3) with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hρe : Cd * ρ = 3 * (Cd * (200 / g ^ 2) / k.c₂) * (p.eh h * t) := by rw [hρdef]; field_simp
  have heu : 0 < p.ep h := by unfold Par.ep; exact mul_pos he (pow_pos (inv_pos.2 s5_pos) _)
  have hepq : p.eps h = (Real.sqrt 5)⁻¹ * p.ep h := by
    unfold Par.eps Par.ep; rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ]; ring
  constructor
  · intro x hxb
    have h5 := cls_dat hg hg1 hh hcs0 hcs hCd0 (fun s' hs' F hF hFb x => (HCd M N h hh.le p.K p.x₀ hx hx' s' hs' F _ hcs0 hcsc hF hFb (h + 1) (by omega) hh x 0).1) hρ g5 g2 x hxb
    have h6 : ‖G₂.dat (h + 1) p.x₀ x - p.fz h s y y₀ y₀‖ ≤ lamHi * (6 * (p.eh h * t) * (1 + Real.sqrt (p.eh h) * t ^ 2) * (1 / 5 : ℝ) ^ (N - h)) := by
      refine (g4 x).trans (mul_le_mul_of_nonneg_left ?_ lamHi_pos.le)
      have h7 := force_le (U := p.eh h * ‖y.1 y₀‖) heh hXn n3 ht (mul_nonneg heh.le (norm_nonneg _)) (by
        have h8 := hX y₀ hy0
        have h9 : p.eh h * ‖y.1 y₀‖ / p.eh h = ‖y.1 y₀‖ := mul_div_cancel_left₀ _ heh.ne'
        rw [h9]; exact h8) (by linarith)
      have h25 : (25 : ℝ) ^ (N - h) * ((1 / 5 : ℝ) ^ (N - h)) ^ 2 = 1 := by rw [← pow_mul, mul_comm (N - h) 2, pow_mul, ← mul_pow]; norm_num
      have hx2 : p.x₀ = p.xh h * (1 / 5 : ℝ) ^ (N - h) := by unfold Par.xh; rw [mul_assoc, mul_comm (5 ^ (N - h)), hu5, mul_one]
      have h9 : (‖p.fz h s y y₀ y₀‖ ^ 2 - p.x₀ ^ 2) * ‖p.fz h s y y₀ y₀‖ = (((p.eh h * ‖y.1 y₀‖) ^ 2 - p.xh h ^ 2) * (p.eh h * ‖y.1 y₀‖)) * ((1 / 5 : ℝ) ^ (N - h)) ^ 3 := by
        rw [hζn]; conv_lhs => rw [hx2]
        ring
      rw [h9, abs_mul, abs_of_pos (pow_pos hu 3)]
      calc _ = |((p.eh h * ‖y.1 y₀‖) ^ 2 - p.xh h ^ 2) * (p.eh h * ‖y.1 y₀‖)| * (1 / 5 : ℝ) ^ (N - h) * ((25 : ℝ) ^ (N - h) * ((1 / 5 : ℝ) ^ (N - h)) ^ 2) := by ring
        _ = |((p.eh h * ‖y.1 y₀‖) ^ 2 - p.xh h ^ 2) * (p.eh h * ‖y.1 y₀‖)| * (1 / 5 : ℝ) ^ (N - h) := by rw [h25, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right h7 hu.le
    have h7 : p.zc h s c₇ y x = ((p.ep h)⁻¹ : ℝ) * (Complex.exp (Complex.I * phs N h (p.cF h s y y₀).α x) * (p.cF h s y y₀).dat (h + 1) p.x₀ x) := by
      rw [CeP.zc_eq, hxb, if_pos hR]; unfold CeP.zf; rw [mul_assoc]
    have h8 : (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * y.1 y₀ = ((p.ep h)⁻¹ : ℝ) * p.fz h s y y₀ y₀ := by
      rw [d0, hepq, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2; rw [mul_comm, mul_assoc, mul_inv_cancel₀ heu.ne', mul_one]
    rw [h7, h8, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 heu), inv_mul_le_iff₀ heu]
    have h9 := (norm_add_le (Complex.exp (Complex.I * phs N h (p.cF h s y y₀).α x) * (p.cF h s y y₀).dat (h + 1) p.x₀ x - G₂.dat (h + 1) p.x₀ x) (G₂.dat (h + 1) p.x₀ x - p.fz h s y y₀ y₀)).trans (add_le_add h5 h6)
    rw [sub_add_sub_cancel] at h9
    refine h9.trans ?_
    have h10 : p.eh h * (1 / 5 : ℝ) ^ (N - h) = (Real.sqrt 5)⁻¹ * p.ep h := by rw [← hep, hepq]
    have h11 : Real.sqrt (p.eh h) ≤ 3 / 2 * Real.sqrt (p.eh (h + 1)) := by rw [hE]; exact sq5 he'.le
    clear_value ρ
    set A := Real.sqrt (p.eh (h + 1)) * t ^ 2 with hA
    have hA0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have h12 : Real.sqrt (p.eh h) * t ^ 2 ≤ 3 / 2 * A := by rw [hA, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
    set Q := Cd * (200 / g ^ 2) / k.c₂ with hQ
    have h13 : 54 * Cd * ρ * (1 / 5 : ℝ) ^ (N - h) = 162 * Q * t * (p.eh h * (1 / 5 : ℝ) ^ (N - h)) := by rw [mul_assoc 54, hρe]; ring
    have h14 : lamHi * (6 * (p.eh h * t) * (1 + Real.sqrt (p.eh h) * t ^ 2) * (1 / 5 : ℝ) ^ (N - h)) = lamHi * (6 * t * (1 + Real.sqrt (p.eh h) * t ^ 2)) * (p.eh h * (1 / 5 : ℝ) ^ (N - h)) := by ring
    rw [h13, h14, ← add_mul, h10]
    have hQt := mul_nonneg hCf ht0.le
    have h15 : 162 * Q * t + lamHi * (6 * t * (1 + Real.sqrt (p.eh h) * t ^ 2)) ≤ (1000 * Q + 20 * lamHi) * t * (1 + A) := by
      have h16 : 6 * t * (1 + Real.sqrt (p.eh h) * t ^ 2) ≤ 6 * t * (1 + 3 / 2 * A) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h17 := mul_nonneg hQt hA0
      have h18 := mul_nonneg ht0.le hA0
      have e3 : (1000 * Q + 20 * lamHi) * t * (1 + A) = 1000 * (Q * t) + 20 * (lamHi * t) + 1000 * (Q * t * A) + 20 * (lamHi * (t * A)) := by ring
      have e4 : 6 * t * (1 + 3 / 2 * A) = 6 * t + 9 * (t * A) := by ring
      have h22 := mul_nonneg lamHi_pos.le ht0.le
      have h23 := mul_nonneg lamHi_pos.le h18
      rw [e3]; rw [e4] at h16
      have h24 := mul_le_mul_of_nonneg_left h16 lamHi_pos.le
      linarith
    have h19 : (Real.sqrt 5)⁻¹ * p.ep h ≤ p.ep h := mul_le_of_le_one_left heu.le (inv_le_one_of_one_le₀ (by linarith [s5_ge]))
    have h20 : 0 ≤ (Real.sqrt 5)⁻¹ * p.ep h := mul_nonneg (inv_nonneg.2 s5_pos.le) heu.le
    have h21 : 0 ≤ (1000 * Q + 20 * lamHi) * t * (1 + A) := mul_nonneg (mul_nonneg (by linarith [lamHi_pos]) ht0.le) (by linarith)
    calc _ ≤ (1000 * Q + 20 * lamHi) * t * (1 + A) * ((Real.sqrt 5)⁻¹ * p.ep h) := mul_le_mul_of_nonneg_right h15 h20
      _ ≤ (1000 * Q + 20 * lamHi) * t * (1 + A) * p.ep h := mul_le_mul_of_nonneg_left h19 h21
      _ = _ := by ring
  · intro b hbb
    have key := cls_ang hg hg1 hh hcs0 hcs hCd (fun s' hs' F hF hFb x μ => (HCd M N h hh.le p.K p.x₀ hx hx' s' hs' F _ hcs0 hcsc hF hFb (h + 1) (by omega) hh x μ).2.2) hρ g5 g2
    rw [CeP.tc_eq, hbb, if_pos hR]
    unfold CeP.tf
    have h3 := key b.1 hbb
    have h4 := key (refB b.1) (by unfold refB; rw [hbb]; exact AvP.bl_pt _ _)
    have h50 : 0 ≤ 50 * Cd * ρ := mul_nonneg (by linarith) hρ
    have h5 : |axA N h (p.cF h s y y₀).α b.1 - (if (off b.1.1 b.1.2 : ℕ) = 4 then axA N h (p.cF h s y y₀).α (refB b.1) else 0)| ≤ 100 * (Cd * ρ) := by
      refine (abs_sub _ _).trans ?_
      split_ifs
      · linarith
      · rw [abs_zero]; linarith
    refine h5.trans ?_
    rw [hρe]
    set Q := Cd * (200 / g ^ 2) / k.c₂ with hQ
    have h7 : p.eh h * t ≤ 9 / 4 * (p.eh (h + 1) * t) := by rw [hE, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s5_le he'.le) ht0.le
    have h8 := mul_pos he' ht0
    have h9 := mul_nonneg hCf h8.le
    calc 100 * (3 * Q * (p.eh h * t)) ≤ 100 * (3 * Q * (9 / 4 * (p.eh (h + 1) * t))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (by linarith)) (by norm_num)
      _ = 675 * (Q * (p.eh (h + 1) * t)) := by ring
      _ ≤ _ := by have h10 := mul_nonneg lamHi_pos.le h8.le; linarith

end

end WiP
end PaperLean

/-!
# Cutoffs imply windows
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace WiP

noncomputable section

open NewLeanP5 (dT)

section
variable {M N : ℕ} [NeZero M]

theorem cndX_mono (p : Par M N) (i : ℕ) {t t' : ℝ} (h : t ≤ t') {Y : Yy (side M i)} {x : Si (side M i)} (H : p.cndX i t Y x) : p.cndX i t' Y x := by
  unfold Par.cndX at H ⊢
  split_ifs at H ⊢ <;> exact H.trans h
theorem cndB_mono {n : ℕ} {t t' : ℝ} (h : t ≤ t') {Y : Yy n} {b : Bo n} (H : cndB t Y b) : cndB t' Y b := le_trans H h
theorem cndP_mono {n : ℕ} {e t t' : ℝ} (h : t ≤ t') {Y : Yy n} {q : Pl n} (H : cndP e t Y q) : cndP e t' Y q := le_trans H h

/-- the four corners of a plaquette. -/
theorem crn4 {n : ℕ} {q : Pl n} {S : Si n → Prop} (H : ∀ i j : Fin 2, S (q.1 + (i : ℕ) • ev n q.2.1.1 + (j : ℕ) • ev n q.2.1.2)) : S q.1 ∧ S (q.1 + ev n q.2.1.1) ∧ S (q.1 + ev n q.2.1.2) ∧ S (q.1 + ev n q.2.1.1 + ev n q.2.1.2) := by
  have h0 := H 0 0; have h1 := H 1 0; have h2 := H 0 1; have h3 := H 1 1
  simp only [Fin.val_zero, Fin.val_one, zero_smul, one_smul, add_zero] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- the relative angles of the axial links over a good block. -/
theorem rel_le {n : ℕ} [NeZero n] {u : Bo (5 * n) → Circle} {z : Si (5 * n) → ℂ} {ψ : Si n → ℂ} {Ω t : ℝ} (hu : ∀ b ∈ treeB n, u b = 1) (hΩ : 0 ≤ Ω) (b : frB n) (H : Gd u z ψ Ω t (bl b.1.1)) (H' : Gd u z ψ Ω t (bl b.1.1 + ev n b.1.2)) :
    |rel u b| ≤ 272 * Ω := by
  obtain ⟨⟨x, μ⟩, hb⟩ := b
  simp only at H H'
  have hx := AvP.pt_bl_off x
  unfold rel
  simp only
  split_ifs with h4
  · have h1 := H.face hu hΩ H' (off x) h4
    rw [hx] at h1
    have e : refB (x, μ) = (pt (bl x) (ro μ), μ) := rfl
    rw [e]
    exact (arg_sz _).trans (by linarith)
  · have h1 := H.inner hu hΩ (off x) μ (by have := (off x μ).isLt; omega)
    rw [hx] at h1
    exact (arg_sz _).trans (by linarith)

/-- the elements near the block of `y₀`. -/
theorem good_near {h s : ℕ} (p : Par M N) (he : 0 < p.e₀) {t : ℝ} {Y : Yy (side M (h + 1))} {ψ : Si (side M h) → ℂ} {y₀ : Si (side M h)}
    (H : ∀ e : El (side M h), (∃ x ∈ ste e, ∃ r : Offs, dT x (pt y₀ r) ≤ 5 * (s + 2)) → p.cnd h t Y ψ e) (y : Si (side M h)) (hy : dT y y₀ ≤ s + 1) :
    Gd (axY (n := side M h) Y).2 (axY (n := side M h) Y).1 ψ (p.eh (h + 1) * t) t y ∧ ∀ x : Si (side M (h + 1)), bl (n := side M h) x = y → p.cndX (h + 1) t Y x := by
  have h1 : ∀ x : Si (5 * side M h), bl x = y → ∃ r : Offs, dT x (pt y₀ r) ≤ 5 * (s + 2) := fun x hx => ⟨off x, by
    have h2 := MiP.dT_bl x (pt y₀ (off x))
    rw [AvP.bl_pt, hx] at h2; omega⟩
  refine ⟨gd_of (eh_pos p he _) (fun x d hx => ?_) (fun x μ hx => ?_) ?_, fun x hx => ?_⟩
  · exact H (Sum.inr (Sum.inr (Sum.inr (x, d)))) ⟨x, mem_insert_self _ _, h1 x hx⟩
  · exact H (Sum.inr (Sum.inr (Sum.inl (x, μ)))) ⟨x, mem_insert_self _ _, h1 x hx⟩
  · exact H (Sum.inr (Sum.inl y)) ⟨pt y fun _ => 0, ScP.mem_flt.2 ⟨mem_univ _, AvP.bl_pt _ _⟩, h1 _ (AvP.bl_pt _ _)⟩
  · exact H (Sum.inl x) ⟨x, mem_singleton_self _, h1 x hx⟩

end

end

end WiP

/-- **Cutoffs imply windows.** -/
theorem cutWin [LamR] : CutWin := by
  intro δ Mc g k hδ hMc hg hg1 hF1
  obtain ⟨C, hC, HC⟩ := WiP.cen hδ hMc hg hg1 hF1
  refine ⟨200000000000 * C, g / 200000, by linarith, by positivity, ?_⟩
  intro M N h s _ hh p c₇ t hp ht h1 h2 h3 Y ψ y₀ H
  have he := hp.e_pos
  have he' := WiP.eh_pos p he (h + 1)
  have ht0 : (0 : ℝ) < t := by linarith
  have hc := hp.c_pos
  have hc1 : c₇ ≤ 1 := hp.c_le.trans (k.c₂_le.trans k.c₀_le)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hq : 0 ≤ Real.sqrt (p.eh (h + 1)) := Real.sqrt_nonneg _
  have hgc : g / 200000 * c₇ ≤ 1 := by nlinarith
  have k1 : Real.sqrt (p.eh (h + 1)) * t ≤ 1 := by nlinarith [mul_nonneg hq ht0.le, mul_nonneg hs0 (mul_nonneg hq ht0.le)]
  have G := WiP.good_near (s := s) p he H
  obtain ⟨n1, n2, n3⟩ := WiP.next p hh he hp.x_nonneg ht k1 (h3.trans hgc) Y ψ (fun y => NewLeanP5.dT y y₀ ≤ s + 1) (fun y hy => (G y hy).1) (fun x hx => (G _ hx).2 x rfl)
  have h5 : (1 : ℝ) ≤ 5000 * t := by linarith
  have h6 : ((s : ℝ) + 1) * Real.sqrt (p.eh (h + 1)) * (5000 * t) ≤ g / 40 * c₇ := by
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5000)
    calc _ = 5000 * (((s : ℝ) + 1) * Real.sqrt (p.eh (h + 1)) * t) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h7 : p.xh h ≤ g / 40 * c₇ := h3.trans (mul_le_mul_of_nonneg_right (by linarith) hc.le)
  obtain ⟨c1, c2, c3⟩ := HC M N h s hh p c₇ (5000 * t) hp h5 h6 h7 (ψ, avuC (n := side M h) Y.2) y₀ (fun x hx => n1 x (hx.trans (Nat.le_succ _))) (fun b b1 b2 => n2 b (b1.trans (Nat.le_succ _)) (b2.trans (Nat.le_succ _)))
    (fun q hq => by
      obtain ⟨q0, q1, q2, q3⟩ := WiP.crn4 (S := fun x => NewLeanP5.dT x y₀ ≤ s + 1) fun i j => (hq i j).trans (Nat.le_succ _)
      exact n3 q q0 q1 q2 q3)
  have hCt : 5000 * t ≤ 200000000000 * C * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have hu := WiP.axY_tree (n := side M h) Y
  have hΩ : 0 ≤ p.eh (h + 1) * t := by positivity
  refine ⟨c1, fun x hx => ⟨?_, fun b hb => ?_⟩, fun y hy => ?_, fun b b1 b2 => ?_, fun q hq => ?_⟩
  · have g0 := (G y₀ (by rw [MiP.dT_self]; exact Nat.zero_le _)).1
    have a1 := g0.near' hu ht0.le (off (n := side M h) x)
    have a2 := c2 x hx
    have e1 : pt y₀ (off (n := side M h) x) = x := by rw [← hx]; exact AvP.pt_bl_off _
    rw [e1] at a1
    have a3 : C * (5000 * t) * (1 + Real.sqrt (p.eh (h + 1)) * (5000 * t) ^ 2) ≤ 150000000000 * C * t := by
      have a4 : 1 + Real.sqrt (p.eh (h + 1)) * (5000 * t) ^ 2 ≤ 30000000 := by
        have : Real.sqrt (p.eh (h + 1)) * (5000 * t) ^ 2 = 25000000 * (Real.sqrt (p.eh (h + 1)) * t ^ 2) := by ring
        rw [this]; linarith
      calc _ ≤ C * (5000 * t) * 30000000 := mul_le_mul_of_nonneg_left a4 (by positivity)
        _ = _ := by ring
    have a5 : ‖(axY (n := side M h) Y).1 x - p.zc h s c₇ (ψ, avuC (n := side M h) Y.2) x‖ ≤ 30 * t + 150000000000 * C * t := by
      have e2 : (axY (n := side M h) Y).1 x - p.zc h s c₇ (ψ, avuC (n := side M h) Y.2) x = ((axY (n := side M h) Y).1 x - ((Real.sqrt 5)⁻¹ : ℝ) * ψ y₀) - (p.zc h s c₇ (ψ, avuC (n := side M h) Y.2) x - ((Real.sqrt 5)⁻¹ : ℝ) * ψ y₀) := by ring
      rw [e2]
      exact (norm_sub_le _ _).trans (add_le_add a1 (a2.trans a3))
    refine a5.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hC ht0.le]
  · have hb' : bl (n := side M h) b.1.1 = y₀ := by rw [hb]; exact hx
    have hb0 : NewLeanP5.dT (bl (n := side M h) b.1.1) y₀ ≤ s + 1 := by rw [hb', MiP.dT_self]; exact Nat.zero_le _
    have hb1 : NewLeanP5.dT (bl (n := side M h) b.1.1 + ev _ b.1.2) y₀ ≤ s + 1 := by
      rw [hb', MiP.dT_comm]; exact (MiP.dT_ev1 _ _).trans (Nat.le_add_left _ _)
    have a1 := WiP.rel_le hu hΩ b (G _ hb0).1 (G _ hb1).1
    have a2 := c3 b hb'
    refine (abs_sub _ _).trans ((add_le_add a1 a2).trans ?_)
    have a3 := mul_le_mul_of_nonneg_right hC hΩ
    calc 272 * (p.eh (h + 1) * t) + C * (p.eh (h + 1) * (5000 * t)) = 272 * (1 * (p.eh (h + 1) * t)) + 5000 * (C * (p.eh (h + 1) * t)) := by ring
      _ ≤ 200000000000 * (C * (p.eh (h + 1) * t)) := by nlinarith
      _ = _ := by ring
  · exact WiP.cndX_mono p h hCt (n1 y (hy.trans (Nat.le_add_left _ _)))
  · exact WiP.cndB_mono hCt (n2 b (b1.trans (Nat.le_add_left _ _)) (b2.trans (Nat.le_add_left _ _)))
  · obtain ⟨q0, q1, q2, q3⟩ := WiP.crn4 (S := fun x => NewLeanP5.dT x y₀ ≤ s + 1) fun i j => (hq i j).trans (Nat.le_add_left _ _)
    exact WiP.cndP_mono hCt (n3 q q0 q1 q2 q3)

end PaperLean

#print axioms PaperLean.cutWin

