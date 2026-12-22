import HxS

/-! # HExOf, the pointwise step `Ptw`

From the `L²` decay of `A` and `f` and the decay of `ω` and `J` to the pointwise decay of `A` and of its difference quotients.
The only analytic tool is `Unc.ScTool`, used with `μ = 0` (`tool`): first for `f`, with `lapS f = ω∘prj - pin * (mnS f)∘prj`, then for every
component `A_μ`, with `lapS A_μ = Q*J - Q*QA + D_μ f`. `Qs_bd`, `Qr_bd`: the averages `Q*` and `Q` keep the decay. The rate does not change (`δ' = δ`), `M₁` is that of `ScTool`. -/

set_option autoImplicit false
set_option linter.deprecated false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

open NewLeanP5 (dT)

namespace PtwP

section Lat
variable {M N : ℕ} [NeZero M] {h : ℕ}

/-- the decay factor at a cube within 2. -/
theorem ex_near {δ : ℝ} (hδ : 0 < δ) {z z' : Si (side M h)} (y₀ : Si (side M h)) (hz : dT z z' ≤ 2) :
    Real.exp (-δ * (dT z y₀ : ℝ)) ≤ Real.exp (2 * δ) * Real.exp (-δ * (dT z' y₀ : ℝ)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := MiP.dT_tri z' z y₀
  rw [MiP.dT_comm z' z] at h1
  have h2 : (dT z' y₀ : ℝ) ≤ 2 + (dT z y₀ : ℝ) := by exact_mod_cast h1.trans (Nat.add_le_add_right hz _)
  nlinarith

theorem l2q_bn (φ : Si (side M N) → ℝ) (z : Si (side M h)) : Unc.l2q h φ z = bn (wt N h) (prj N h) φ z := by
  rw [bn_val]; rfl

/-- one component of a bond field. -/
theorem l2q_co (A : Bo (side M N) → ℝ) (μ : Fin 3) (z : Si (side M h)) : Unc.l2q h (fun x => A (x, μ)) z ≤ bn (wt N h) (pB N h) A z := by
  rw [l2q_bn, bn_val, bn_val]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (wt_pos N h).le)
  rw [sum_pB (fun b => A b ^ 2) z]
  exact single_le_sum (f := fun μ : Fin 3 => ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = z), A (x, μ) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ μ)

/-- the mean of the absolute value over a block. -/
theorem mean_abs (hh : h ≤ N) (φ : Si (side M N) → ℝ) (z : Si (side M h)) : wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = z), |φ x| ≤ Unc.l2q h φ z := by
  have h1 := (le_abs_self _).trans (Unc.mean_le hh (fun x => |φ x|) z)
  have h2 : Unc.l2q h (fun x => |φ x|) z = Unc.l2q h φ z := by unfold Unc.l2q; simp only [sq_abs]
  rw [h2] at h1
  refine le_trans (le_of_eq ?_) h1
  unfold wt; congr!

/-- the average of a bond field against the block norms. -/
theorem Qr_bd (q : QbF) (hh : h ≤ N) (A : Bo (side M N) → ℝ) (y : Si (side M h)) (μ : Fin 3) :
    |Qr h A (y, μ)| ≤ bn (wt N h) (pB N h) A y + bn (wt N h) (pB N h) A (y + ev _ μ) := by
  have hw := (wt_pos N h).le
  have t := fun x => ((q M N h hh).2.2 μ x).1 y
  rw [Qr_eq q hh, abs_mul, abs_of_nonneg hw]
  have a1 : |∑ x : Si (side M N), tent h μ y x * A (x, μ)| ≤ ∑ x : Si (side M N), ((if prj N h x = y then |A (x, μ)| else 0) + if prj N h x = y + ev _ μ then |A (x, μ)| else 0) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    have a0 := abs_nonneg (A (x, μ))
    rw [abs_mul, abs_of_nonneg (t x).1]
    by_cases h0 : tent h μ y x = 0
    · rw [h0, zero_mul]; split_ifs <;> positivity
    · have h3 : tent h μ y x * |A (x, μ)| ≤ |A (x, μ)| := mul_le_of_le_one_left a0 (t x).2.1
      rcases (t x).2.2 h0 with h2 | h2
      · rw [if_pos h2]; split_ifs <;> linarith
      · rw [if_pos h2]; split_ifs <;> linarith
  rw [sum_add_distrib, ← sum_filter, ← sum_filter] at a1
  refine (mul_le_mul_of_nonneg_left a1 hw).trans ?_
  rw [mul_add]
  exact add_le_add ((mean_abs hh (fun x => A (x, μ)) y).trans (l2q_co A μ y)) ((mean_abs hh (fun x => A (x, μ)) _).trans (l2q_co A μ _))

/-- `Q*` keeps the decay. -/
theorem Qs_bd (q : QbF) (hh : h ≤ N) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (B : Bo (side M h) → ℝ) (y₀ : Si (side M h)) (hB : ∀ e, |B e| ≤ K * Real.exp (-δ * (dT e.1 y₀ : ℝ))) (b : Bo (side M N)) :
    |Qs h B b| ≤ K * Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h b.1) y₀ : ℝ)) := by
  obtain ⟨t, t1⟩ := (q M N h hh).2.2 b.2 b.1
  unfold Qs
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ y : Si (side M h), tent h b.2 y b.1 * (K * Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h b.1) y₀ : ℝ))) := sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (t y).1]
        by_cases h0 : tent h b.2 y b.1 = 0
        · rw [h0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ((hB (y, b.2)).trans ?_) (t y).1
          have h2 : dT y (prj N h b.1) ≤ 2 := by
            rcases (t y).2.2 h0 with h2 | h2
            · rw [h2, MiP.dT_self]; omega
            · rw [h2]; exact (MiP.dT_ev1 _ _).trans (by omega)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ex_near hδ y₀ h2) hK
    _ = _ := by rw [← sum_mul, t1, one_mul]

/-- `ScTool` for `μ = 0` and decaying data. -/
theorem tool {C₁ : ℝ} (H : ∀ (φ : Si (side M N) → ℝ) (x₀ : Si (side M N)) (K G : ℝ), (∀ q : Si (side M h), dT q (prj N h x₀) ≤ 2 → Unc.l2q h φ q ≤ K) →
      (∀ x, dT (prj N h x) (prj N h x₀) ≤ 2 → |Unc.opS N h 0 φ x| ≤ G) → |φ x₀| ≤ C₁ * (K + G) ∧ ∀ ν, (5 : ℝ) ^ (N - h) * |φ (x₀ + ev _ ν) - φ x₀| ≤ C₁ * (K + G))
    {δ K G : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hG : 0 ≤ G) (φ : Si (side M N) → ℝ) (y₀ : Si (side M h)) (h1 : ∀ z, Unc.l2q h φ z ≤ K * Real.exp (-δ * (dT z y₀ : ℝ)))
    (h2 : ∀ x, |lapS h φ x| ≤ G * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ))) (x : Si (side M N)) :
    |φ x| ≤ C₁ * (K + G) * Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)) ∧
      ∀ ν, (5 : ℝ) ^ (N - h) * |φ (x + ev _ ν) - φ x| ≤ C₁ * (K + G) * Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)) := by
  have h3 : ∀ x, Unc.opS N h 0 φ x = lapS h φ x := fun x => by unfold Unc.opS lapS; rw [zero_mul, add_zero]
  have h4 := H φ x (K * (Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)))) (G * (Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ))))
    (fun z hz => (h1 z).trans (mul_le_mul_of_nonneg_left (ex_near hδ y₀ hz) hK))
    (fun x' hx' => by rw [h3]; exact (h2 x').trans (mul_le_mul_of_nonneg_left (ex_near hδ y₀ hx') hG))
  have h5 : C₁ * (K * (Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ))) + G * (Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)))) =
      C₁ * (K + G) * Real.exp (2 * δ) * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)) := by ring
  rwa [h5] at h4

/-- the right side of the equation for `f`. -/
theorem lap_f (hh : h < N) {δ C : ℝ} {om : Si (side M h) → ℝ} {f : Si (side M N) → ℝ} {y₀ : Si (side M h)} (e1 : ∀ x, opF h f x = om (prj N h x))
    (hf : ∀ z, Unc.l2q h f z ≤ C * Real.exp (-δ * (dT z y₀ : ℝ))) (ho : ∀ y, |om y| ≤ C * Real.exp (-δ * (dT y y₀ : ℝ))) (x : Si (side M N)) :
    |lapS h f x| ≤ 3 * C * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)) := by
  obtain ⟨p1, p2⟩ := pin_pos hh
  have a1 : lapS h f x = om (prj N h x) - pin (N - h) * mnS h f (prj N h x) := by have := e1 x; unfold opF at this; linarith
  have a2 : |mnS h f (prj N h x)| ≤ C * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)) := by
    refine le_trans (le_of_eq ?_) ((Unc.mean_le hh.le f (prj N h x)).trans (hf _))
    unfold mnS; congr!
  rw [a1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ pin (N - h))]
  have a3 := mul_le_mul p2 a2 (abs_nonneg _) (by norm_num)
  have a4 := ho (prj N h x)
  linarith

/-- the right side of the equation for one component of `A`. -/
theorem lap_A (q : QbF) (hh : h < N) {δ C D : ℝ} (hδ : 0 < δ) (hC : 0 < C) {A : Bo (side M N) → ℝ} {J : Bo (side M h) → ℝ} {f : Si (side M N) → ℝ} {y₀ : Si (side M h)}
    (e2 : ∀ b, opB h A b = Qs h J b + gr1 h f b) (hA : DB M N h C δ A y₀) (hJ : ∀ e, |J e| ≤ C * Real.exp (-δ * (dT e.1 y₀ : ℝ)))
    (hf : ∀ (x : Si (side M N)) ν, (5 : ℝ) ^ (N - h) * |f (x + ev _ ν) - f x| ≤ D * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ))) (μ : Fin 3) (x : Si (side M N)) :
    |lapS h (fun x => A (x, μ)) x| ≤ (C * Real.exp (2 * δ) + C * (1 + Real.exp (2 * δ)) * Real.exp (2 * δ) + D) * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)) := by
  have a1 : lapS h (fun x => A (x, μ)) x = Qs h J (x, μ) - Qs h (Qr h A) (x, μ) + gr1 h f (x, μ) := by have := e2 (x, μ); unfold opB at this; simp only [] at this; linarith
  have a2 := Qs_bd q hh.le hδ hC.le J y₀ hJ (x, μ)
  have a3 : ∀ e : Bo (side M h), |Qr h A e| ≤ C * (1 + Real.exp (2 * δ)) * Real.exp (-δ * (dT e.1 y₀ : ℝ)) := fun e => by
    refine (Qr_bd q hh.le A e.1 e.2).trans ?_
    have b1 := hA e.1
    have b2 := hA (e.1 + ev _ e.2)
    have b3 : dT (e.1 + ev _ e.2) e.1 ≤ 2 := by rw [MiP.dT_comm]; exact (MiP.dT_ev1 _ _).trans (by omega)
    have b4 := mul_le_mul_of_nonneg_left (ex_near hδ y₀ b3) hC.le
    calc _ ≤ C * Real.exp (-δ * (dT e.1 y₀ : ℝ)) + C * (Real.exp (2 * δ) * Real.exp (-δ * (dT e.1 y₀ : ℝ))) := add_le_add b1 (b2.trans b4)
      _ = _ := by ring
  have a4 := Qs_bd q hh.le hδ (by positivity) (Qr h A) y₀ a3 (x, μ)
  have a5 : |gr1 h f (x, μ)| ≤ D * Real.exp (-δ * (dT (prj N h x) y₀ : ℝ)) := by
    refine le_trans (le_of_eq ?_) (hf x μ)
    unfold gr1 Dn
    rw [abs_mul, abs_of_nonneg (by positivity)]
  rw [a1]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add a2 a4) a5).trans (le_of_eq ?_)
  ring

end Lat

end PtwP

/-- **the pointwise step.** -/
theorem ptw : Ptw := by
  intro hS q δ C hδ hC
  obtain ⟨M₁, C₁, hM, hC₁, H⟩ := hS
  -- the constant of the gradient of `f`
  obtain ⟨D, hD, hD'⟩ : ∃ D : ℝ, 0 < D ∧ D = C₁ * (C + 3 * C) * Real.exp (2 * δ) := ⟨_, by positivity, rfl⟩
  obtain ⟨G, hG, hG'⟩ : ∃ G : ℝ, 0 < G ∧ G = C * Real.exp (2 * δ) + C * (1 + Real.exp (2 * δ)) * Real.exp (2 * δ) + D := ⟨_, by positivity, rfl⟩
  refine ⟨M₁, δ, C₁ * (C + G) * Real.exp (2 * δ), hM, hδ, by positivity, ?_⟩
  intro M N h _ hdiv hh A J om f y₀ e1 e2 hA hf ho hJ b
  have H' := H M N h hdiv hh.le 0 le_rfl
  have k1 : ∀ z, Unc.l2q h f z ≤ C * Real.exp (-δ * (dT z y₀ : ℝ)) := fun z => by rw [PtwP.l2q_bn]; exact hf z
  have k2 := PtwP.tool H' hδ hC.le (by positivity) f y₀ k1 (PtwP.lap_f hh e1 k1 ho)
  rw [← hD'] at k2
  have k3 := fun μ => PtwP.lap_A q hh hδ hC e2 hA hJ (fun x => (k2 x).2) μ
  rw [← hG'] at k3
  exact PtwP.tool H' hδ hC.le hG.le (fun x => A (x, b.2)) y₀ (fun z => (PtwP.l2q_co A b.2 z).trans (hA z)) (k3 b.2) b.1

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.ptw
