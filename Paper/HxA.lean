import PaperUnG
import PaperAlgProof

/-! # HExOf, part A: calculus on the fine torus -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

section Calc
variable {n : ℕ} [NeZero n]

theorem sh (e : Si n) (f : Si n → ℝ) : ∑ x, f (x + e) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight e) f
theorem sh' (e : Si n) (f : Si n → ℝ) : ∑ x, f (x - e) = ∑ x, f x := Equiv.sum_comp (Equiv.subRight e) f

/-- the crossed terms: two summations by parts. -/
theorem cross (a b : Si n → ℝ) (e e' : Si n) : ∑ x, (a (x + e) - a x) * (b (x + e') - b x) = ∑ x, (a (x - e') - a x) * (b (x - e) - b x) := by
  have h1 : ∑ x, a (x + e) * b (x + e') = ∑ x, a (x - e') * b (x - e) := by
    rw [← sh (e + e') fun x => a (x - e') * b (x - e)]
    exact sum_congr rfl fun x _ => by rw [show x + (e + e') - e' = x + e by abel, show x + (e + e') - e = x + e' by abel]
  have h2 : ∑ x, a (x + e) * b x = ∑ x, a x * b (x - e) := by
    rw [← sh e fun x => a x * b (x - e)]
    exact sum_congr rfl fun x _ => by rw [add_sub_cancel_right]
  have h3 : ∑ x, a x * b (x + e') = ∑ x, a (x - e') * b x := by
    rw [← sh e' fun x => a (x - e') * b x]
    exact sum_congr rfl fun x _ => by rw [add_sub_cancel_right]
  have e1 : ∀ x, (a (x + e) - a x) * (b (x + e') - b x) = a (x + e) * b (x + e') - a (x + e) * b x - a x * b (x + e') + a x * b x := fun x => by ring
  have e2 : ∀ x, (a (x - e') - a x) * (b (x - e) - b x) = a (x - e') * b (x - e) - a (x - e') * b x - a x * b (x - e) + a x * b x := fun x => by ring
  simp only [e1, e2, sum_add_distrib, sum_sub_distrib, h1, h2, h3]
  ring

theorem diag (a b : Si n → ℝ) (e : Si n) : ∑ x, (a (x - e) - a x) * (b (x - e) - b x) = ∑ x, (a (x + e) - a x) * (b (x + e) - b x) := by
  rw [← sh e fun x => (a (x - e) - a x) * (b (x - e) - b x)]
  exact sum_congr rfl fun x _ => by rw [add_sub_cancel_right]; ring

end Calc

section Fine
variable {M N : ℕ} [NeZero M] {h : ℕ}

theorem sum_dir2 (f : HiggsIF.Dir2 → ℝ) : ∑ d, f d = f ⟨(0, 1), by decide⟩ + f ⟨(0, 2), by decide⟩ + f ⟨(1, 2), by decide⟩ := by
  have : (univ : Finset HiggsIF.Dir2) = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

/-- **the identity (I)**, polarised: `⟨∇A, ∇B⟩ = ⟨dA, dB⟩ + ⟨d*A, d*B⟩`. -/
theorem ident (A B : Bo (side M N) → ℝ) : ∑ b, ∑ ν, DnB h ν A b * DnB h ν B b = ∑ p, curr h A p * curr h B p + ∑ x, divr h A x * divr h B x := by
  have k1 : ∑ b, ∑ ν, DnB h ν A b * DnB h ν B b = ((5 : ℝ) ^ (N - h)) ^ 2 * ∑ μ, ∑ ν, ∑ x, (A (x + ev _ ν, μ) - A (x, μ)) * (B (x + ev _ ν, μ) - B (x, μ)) := by
    rw [Fintype.sum_prod_type_right, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by unfold DnB; ring
  have k2 : ∑ x, divr h A x * divr h B x = ((5 : ℝ) ^ (N - h)) ^ 2 * ∑ μ, ∑ ν, ∑ x, (A (x - ev _ μ, μ) - A (x, μ)) * (B (x - ev _ ν, ν) - B (x, ν)) := by
    have : ∀ x, divr h A x * divr h B x = ((5 : ℝ) ^ (N - h)) ^ 2 * ∑ μ, ∑ ν, (A (x - ev _ μ, μ) - A (x, μ)) * (B (x - ev _ ν, ν) - B (x, ν)) := fun x => by
      unfold divr; rw [← sum_mul_sum]; ring
    simp only [this]
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun μ _ => sum_comm
  have k3 : ∑ p, curr h A p * curr h B p = ((5 : ℝ) ^ (N - h)) ^ 2 * ∑ d : HiggsIF.Dir2, ∑ x, ((A (x + ev _ d.1.1, d.1.2) - A (x, d.1.2)) - (A (x + ev _ d.1.2, d.1.1) - A (x, d.1.1))) *
      ((B (x + ev _ d.1.1, d.1.2) - B (x, d.1.2)) - (B (x + ev _ d.1.2, d.1.1) - B (x, d.1.1))) := by
    rw [Fintype.sum_prod_type_right, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by unfold curr; ring
  rw [k1, k2, k3, ← mul_add]
  congr 1
  -- name the sums
  have c : ∀ μ ν : Fin 3, ∑ x, (A (x - ev _ μ, μ) - A (x, μ)) * (B (x - ev _ ν, ν) - B (x, ν)) = ∑ x, (A (x + ev _ ν, μ) - A (x, μ)) * (B (x + ev _ μ, ν) - B (x, ν)) := fun μ ν =>
    (cross (fun x => A (x, μ)) (fun x => B (x, ν)) (ev _ ν) (ev _ μ)).symm
  have e : ∀ μ ν : Fin 3, ∑ x, ((A (x + ev _ μ, ν) - A (x, ν)) - (A (x + ev _ ν, μ) - A (x, μ))) * ((B (x + ev _ μ, ν) - B (x, ν)) - (B (x + ev _ ν, μ) - B (x, μ))) =
      ∑ x, (A (x + ev _ μ, ν) - A (x, ν)) * (B (x + ev _ μ, ν) - B (x, ν)) - ∑ x, (A (x + ev _ μ, ν) - A (x, ν)) * (B (x + ev _ ν, μ) - B (x, μ)) -
        ∑ x, (A (x + ev _ ν, μ) - A (x, μ)) * (B (x + ev _ μ, ν) - B (x, ν)) + ∑ x, (A (x + ev _ ν, μ) - A (x, μ)) * (B (x + ev _ ν, μ) - B (x, μ)) := fun μ ν => by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  simp only [c, sum_dir2, e, Fin.sum_univ_three]
  ring

/-- `d* d = Δ`, `d d = 0`, the adjoint of `d`. -/
def gr1 (h : ℕ) (f : Si (side M N) → ℝ) (b : Bo (side M N)) : ℝ := Dn h b.2 f b.1

theorem divr_gr (f : Si (side M N) → ℝ) : divr h (gr1 h f) = lapS h f := funext fun x => by
  unfold divr gr1 lapS Dn
  have h5 : (25 : ℝ) ^ (N - h) = 5 ^ (N - h) * 5 ^ (N - h) := by rw [← mul_pow]; norm_num
  rw [h5, mul_assoc, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [sub_add_cancel]; ring

theorem curr_gr (f : Si (side M N) → ℝ) : curr h (gr1 h f) = 0 := funext fun p => by
  unfold curr gr1 Dn
  simp only [Pi.zero_apply]
  rw [show p.1 + ev _ p.2.1.1 + ev _ p.2.1.2 = p.1 + ev _ p.2.1.2 + ev _ p.2.1.1 by abel]; ring

theorem adj (A : Bo (side M N) → ℝ) (f : Si (side M N) → ℝ) : ∑ x, divr h A x * f x = ∑ b, A b * gr1 h f b := by
  rw [Fintype.sum_prod_type_right]
  have h1 : ∀ x, divr h A x * f x = ∑ μ, (5 : ℝ) ^ (N - h) * (A (x - ev _ μ, μ) * f x - A (x, μ) * f x) := fun x => by
    unfold divr; rw [mul_sum, sum_mul]; exact sum_congr rfl fun μ _ => by ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  rw [← mul_sum, sum_sub_distrib, ← sh (ev _ μ) fun x => A (x - ev _ μ, μ) * f x, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold gr1 Dn; rw [add_sub_cancel_right]; ring

theorem lap_symm (f g : Si (side M N) → ℝ) : ∑ x, lapS h f x * g x = ∑ x, f x * lapS h g x := by
  rw [← divr_gr f, adj]
  have := adj (h := h) (gr1 h g) f
  rw [divr_gr] at this
  calc _ = ∑ b, gr1 h g b * gr1 h f b := sum_congr rfl fun b _ => mul_comm _ _
    _ = _ := by rw [← this]; exact sum_congr rfl fun x _ => mul_comm _ _

/-- the block mean against a function of the unit lattice. -/
theorem mn_adj (f : Si (side M N) → ℝ) (l : Si (side M h) → ℝ) : wt N h * ∑ x, l (prj N h x) * f x = ∑ y, l y * mnS h f y := by
  have h1 := (sum_fiberwise (s := univ) (g := fun x : Si (side M N) => prj N h x) (f := fun x => l (prj N h x) * f x)).symm
  rw [h1, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h2 : ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), l (prj N h x) * f x = l y * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have h3 : prj N h x = y := (mem_filter.1 hx).2
    rw [h3]
  rw [h2]; unfold mnS wt; ring

end Fine

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.ident
#print axioms PaperLean.LitG.lap_symm
#print axioms PaperLean.LitG.mn_adj
