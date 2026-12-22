import PaperUnG

/-!
# The decay of `Y` and of the solutions of `(-Δ + Q*Q) A = u` from the weighted energy estimate

`LitG.yDecOf : WEn → PoiM → YDec` (the averages are the block means, `a = pin (N - h)`) and `LitG.tentDOf : WEn → PoiT → QbF → TentD`
(for each component `μ` the averages with the tents, `a = 1`). Both choose the family of averages in `WEn` and check the weak form; the first one by summation by parts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DecP
open MiP LitG

section Parts
variable {V : Type} [AddCommGroup V] [Fintype V]

theorem parts1 (e : V) (Y f : V → ℝ) : ∑ x, (2 * Y x - Y (x + e) - Y (x - e)) * f x = ∑ x, (Y (x + e) - Y x) * (f (x + e) - f x) := by
  have h1 : ∑ x, Y (x + e) * f (x + e) = ∑ x, Y x * f x := Equiv.sum_comp (Equiv.addRight e) fun x => Y x * f x
  have h2 : ∑ x, Y x * f (x + e) = ∑ x, Y (x - e) * f x := by
    rw [← Equiv.sum_comp (Equiv.addRight e) fun x => Y (x - e) * f x]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have e1 : ∑ x, (2 * Y x - Y (x + e) - Y (x - e)) * f x = 2 * ∑ x, Y x * f x - ∑ x, Y (x + e) * f x - ∑ x, Y (x - e) * f x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, (Y (x + e) - Y x) * (f (x + e) - f x) = ∑ x, Y (x + e) * f (x + e) - ∑ x, Y (x + e) * f x - ∑ x, Y x * f (x + e) + ∑ x, Y x * f x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2, h1, h2]; ring

end Parts

variable {M N h : ℕ} [NeZero M]

theorem wt_nonneg : 0 ≤ wt N h := by unfold wt; positivity
theorem wt_card : wt N h * 125 ^ (N - h) = 1 := by unfold wt; rw [← mul_pow]; norm_num

/-- summation by parts. -/
theorem lap_parts (Y f : Si (side M N) → ℝ) : ∑ x, lapS h Y x * f x = ∑ x, ∑ ν, Dn h ν Y x * Dn h ν f x := by
  rw [Finset.sum_comm]
  have h1 : ∀ ν : Fin 3, ∑ x, Dn h ν Y x * Dn h ν f x = (25 : ℝ) ^ (N - h) * ∑ x, (2 * Y x - Y (x + ev _ ν) - Y (x - ev _ ν)) * f x := by
    intro ν
    rw [parts1, lu25, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by unfold Dn; ring
  rw [Finset.sum_congr rfl fun ν _ => h1 ν, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold lapS
  rw [← Finset.sum_mul, mul_assoc]

/-- the kernel of the block mean. -/
def kb (N h : ℕ) (y : Si (side M h)) (x : Si (side M N)) : ℝ := if prj N h x = y then 1 else 0

theorem kb_mean (f : Si (side M N) → ℝ) (y : Si (side M h)) : wt N h * ∑ x, kb N h y x * f x = mnS h f y := by
  unfold mnS wt kb
  rw [Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

theorem kb_one (hh : h ≤ N) (y : Si (side M h)) : wt N h * ∑ x, kb N h y x = 1 := by
  have h1 : ∑ x, kb N h y x = ((MiP.fib N h y).card : ℝ) := by
    unfold kb MiP.fib
    rw [Finset.sum_boole]
  rw [h1, card_fib hh]; push_cast; exact wt_card

theorem kb_sum (x : Si (side M N)) : ∑ y : Si (side M h), kb N h y x = 1 := by
  unfold kb; simp

/-- the mean term of the weak form. -/
theorem mean_parts (Y f : Si (side M N) → ℝ) : wt N h * ∑ x, mnS h Y (prj N h x) * f x = ∑ y : Si (side M h), mnS h Y y * mnS h f y := by
  rw [sum_fibers h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∑ x ∈ MiP.fib N h y, mnS h Y (prj N h x) * f x = mnS h Y y * ∑ x ∈ MiP.fib N h y, f x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx => by rw [mem_fib.1 hx]
  rw [h1]
  have h2 : mnS h f y = wt N h * ∑ x ∈ MiP.fib N h y, f x := rfl
  rw [h2]; ring

/-- a function as a bond field with one component. -/
def cmp1 {n : ℕ} (μ : Fin 3) (f : Si n → ℝ) (b : Bo n) : ℝ := if b.2 = μ then f b.1 else 0

end DecP

namespace LitG
open MiP DecP

/-- **the decay of the functions `Y e_y`.** -/
theorem yDecOf : YDecOf := by
  rintro hw ⟨c, hc, hP⟩
  obtain ⟨δ₀, c₀, hδ, hc₀, key⟩ := hw c hc
  refine ⟨δ₀, c₀, hδ, hc₀, ?_⟩
  intro M N h _ hh y Y hY z
  have hp := pin_bd (κ := N - h) (by omega)
  have k1 := key M N h hh.le (Si (side M h)) id (kb N h) (pin (N - h)) hp.1 hp.2 (fun i x => by unfold kb; split_ifs <;> norm_num) (fun x => (kb_sum x).le)
    (fun i => (kb_one hh.le i).le) (fun i x hx => by
      have : prj N h x = i := by by_contra h1; exact hx (by simp [kb, h1])
      rw [this]; simp [dT_self]) (fun f => by simp only [kb_mean]; exact hP M N h hh.le f) Y (kb N h y) (fun _ _ => 0) y
    (fun x hx => ⟨by simp [kb, hx], fun _ => rfl⟩) (fun f => ?_) z
  · refine k1.trans (le_of_eq ?_)
    have e1 : nS N h (kb (M := M) N h y) = 1 := by
      unfold nS
      rw [← kb_one hh.le y]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by unfold kb; split_ifs <;> norm_num
    have e2 : nS N h (fun _ : Si (side M N) => (0 : ℝ)) = 0 := by unfold nS; simp
    rw [e1, e2]; simp
  · simp only [kb_mean, zero_mul, Finset.sum_const_zero, add_zero]
    have e3 : pin (N - h) * (wt N h * ∑ x, mnS h Y (prj N h x) * f x) = wt N h * ∑ x, pin (N - h) * (mnS h Y (prj N h x) * f x) := by
      rw [← Finset.mul_sum]; ring
    rw [← kb_mean f y, ← lap_parts, ← mean_parts, e3, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← add_mul, hY x, kb]

/-- **the decay of the solutions for bond fields.** -/
theorem tentDOf : TentDOf := by
  rintro hw ⟨c, hc, hP⟩ hQ
  obtain ⟨δ₀, c₀, hδ, hc₀, key⟩ := hw c hc
  refine ⟨δ₀, c₀, hδ, hc₀, ?_⟩
  intro M N h _ hh A u y hu hA z
  obtain ⟨q1, q2, q3⟩ := hQ M N h hh.le
  have hone : ∀ (μ : Fin 3) (i : Si (side M h)), wt N h * ∑ x : Si (side M N), tent h μ i x = 1 := by
    intro μ i
    have h1 := q1 (fun _ => 1) i μ
    rw [q2] at h1
    simp only [mul_one] at h1
    rw [← h1]
    have h2 : (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rw [← mul_pow]; norm_num
    rw [h2]
    have h3 := card_fib hh.le i
    unfold MiP.fib at h3
    rw [Finset.sum_const, h3, nsmul_eq_mul, mul_one]; push_cast; exact wt_card
  have main : ∀ μ : Fin 3, nQ h (fun x => A (x, μ)) z ≤ c₀ * Real.exp (-δ₀ * (NewLeanP5.dT z y : ℝ)) * nS N h (fun x => u (x, μ)) := by
    intro μ
    have k1 := key M N h hh.le (Si (side M h)) id (tent h μ) 1 le_rfl (by norm_num) (fun i x => ((q3 μ x).1 i).1) (fun x => (q3 μ x).2.le)
      (fun i => (hone μ i).le) (fun i x hx => by
        rcases ((q3 μ x).1 i).2.2 hx with h1 | h1
        · rw [h1]; simp [dT_self]
        · rw [h1]; exact dT_ev1 i μ) (fun f => hP M N h hh.le μ f) (fun x => A (x, μ)) (fun x => u (x, μ)) (fun _ _ => 0) y
      (fun x hx => ⟨hu (x, μ) hx, fun _ => rfl⟩) (fun f => ?_) z
    · have n1 : 0 ≤ ∑ ν, nQ h (Dn h ν fun x => A (x, μ)) z := Finset.sum_nonneg fun ν _ => mul_nonneg wt_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _)
      have e2 : nS N h (fun _ : Si (side M N) => (0 : ℝ)) = 0 := by unfold nS; simp
      rw [e2] at k1
      simp only [Finset.sum_const_zero, add_zero] at k1
      linarith
    · have h1 := hA (cmp1 μ f)
      have e1 : ∑ b : Bo (side M N), ∑ ν, DnB h ν A b * DnB h ν (cmp1 μ f) b = ∑ x, ∑ ν, Dn h ν (fun x => A (x, μ)) x * Dn h ν f x := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single μ]
        · refine Finset.sum_congr rfl fun ν _ => ?_
          simp [DnB, Dn, cmp1]
        · intro μ' _ hμ
          refine Finset.sum_eq_zero fun ν _ => ?_
          simp [DnB, cmp1, hμ]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have e2 : ∑ e : Bo (side M h), Qr h A e * Qr h (cmp1 μ f) e = ∑ i, (wt N h * ∑ x, tent h μ i x * A (x, μ)) * (wt N h * ∑ x, tent h μ i x * f x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single μ]
        · rw [q1, q1]; simp [cmp1]
        · intro μ' _ hμ
          rw [q1 (cmp1 μ f)]; simp [cmp1, hμ]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have e3 : ∑ b : Bo (side M N), u b * cmp1 μ f b = ∑ x, u (x, μ) * f x := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [cmp1]
      rw [e1, e2, e3] at h1
      simp only [zero_mul, Finset.sum_const_zero, add_zero, one_mul]
      exact h1
  have s1 : wt N h * ∑ b ∈ univ.filter (fun b : Bo (side M N) => prj N h b.1 = z), A b ^ 2 = ∑ μ, nQ h (fun x => A (x, μ)) z := by
    unfold nQ
    rw [← Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun μ _ => (Finset.sum_filter _ _).symm
  have s2 : nS N h u = ∑ μ, nS N h (fun x => u (x, μ)) := by
    unfold nS
    rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  rw [s1, s2, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ => main μ

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.yDecOf
#print axioms PaperLean.LitG.tentDOf
