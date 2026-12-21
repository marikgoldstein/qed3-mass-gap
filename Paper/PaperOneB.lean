import PaperOneA
import PaperUnitProof

/-!
# The density of one structure, assembly, part B: finiteness for almost every configuration
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace OsP

section Mass

variable {n : ℕ} [NeZero n]

theorem ms_invE {F : Yy (5 * n) → ℝ≥0∞} (hF : Measurable F) (hi : GInv F) : @Measurable _ _ (RpP.mInv n) _ fun p : Yy (5 * n) × Yy n => F p.1 := by
  intro B hB
  refine ⟨(hF.comp measurable_fst) hB, fun lam _ Y Y' => ?_⟩
  have h1 : F (gY lam Y) = F Y := hi lam Y
  simp only [Set.mem_preimage, h1]

/-- the kernel has mass 1: the integral of an invariant function is not changed by one step. -/
theorem mass {F : Yy (5 * n) → ℝ≥0∞} (hF : Measurable F) (hi : GInv F) :
    ∫⁻ y, ∫⁻ Y, F (eff y Y) * ENNReal.ofReal (kr (eff y Y) y) ∂(volY (5 * n)) ∂(volY n) = ∫⁻ Y, F Y ∂(volY (5 * n)) := by
  have hF1 : Measurable fun p : Yy (5 * n) × Yy n => F p.1 := hF.comp measurable_fst
  have h1 : ∫⁻ p, F p.1 ∂(RpP.nu1 n) = ∫⁻ p, F p.1 ∂(RpP.nu2 n) := by
    rw [← lintegral_trim RpP.mInv_le (ms_invE hF hi), ← lintegral_trim RpP.mInv_le (ms_invE hF hi), RpP.nu_eq]
  have e1 : ∫⁻ p, F p.1 ∂(RpP.nu1 n) = ∫⁻ Y, F Y ∂(volY (5 * n)) := by
    unfold RpP.nu1
    rw [lintegral_map hF1 RpP.ms_f1, lintegral_withDensity_eq_lintegral_mul (g := fun p : Yy (5 * n) × (Si n → ℂ) => F (RpP.f1 p).1) _ RpP.ms_k1.ennreal_ofReal (hF1.comp RpP.ms_f1)]
    have m1 : Measurable fun p : Yy (5 * n) × (Si n → ℂ) => ENNReal.ofReal (RpP.k1 p) * F p.1 := RpP.ms_k1.ennreal_ofReal.mul (hF.comp measurable_fst)
    refine (lintegral_prod (fun p : Yy (5 * n) × (Si n → ℂ) => ENNReal.ofReal (RpP.k1 p) * F p.1) m1.aemeasurable).trans ?_
    refine lintegral_congr fun Y => ?_
    show ∫⁻ ψ : Si n → ℂ, ENNReal.ofReal (kerD (cl Y.2) Y.1 ψ) * F Y = F Y
    rw [lintegral_mul_const _ (RpP.ms_ker Y).ennreal_ofReal, (kerMass n).1, one_mul]
  have e2 : ∫⁻ p, F p.1 ∂(RpP.nu2 n) = ∫⁻ y, ∫⁻ Y, F (eff y Y) * ENNReal.ofReal (kr (eff y Y) y) ∂(volY (5 * n)) ∂(volY n) := by
    unfold RpP.nu2
    rw [lintegral_map hF1 RpP.ms_f2, lintegral_withDensity_eq_lintegral_mul (g := fun p : Yy n × Yy (5 * n) => F (RpP.f2 p).1) _ RpP.ms_k2.ennreal_ofReal (hF1.comp RpP.ms_f2)]
    have m1 : Measurable fun p : Yy n × Yy (5 * n) => ENNReal.ofReal (RpP.k2 p) * F (RpP.f2 p).1 := RpP.ms_k2.ennreal_ofReal.mul (hF1.comp RpP.ms_f2)
    refine (lintegral_prod (fun p : Yy n × Yy (5 * n) => ENNReal.ofReal (RpP.k2 p) * F (RpP.f2 p).1) m1.aemeasurable).trans ?_
    refine lintegral_congr fun y => lintegral_congr fun Y => ?_
    show ENNReal.ofReal (kerD (cl (eff y Y).2) Y.1 y.1) * F (eff y Y) = F (eff y Y) * ENNReal.ofReal (kerD (cl (eff y Y).2) (eff y Y).1 y.1)
    rw [mul_comm]; rfl
  rw [← e1, h1, e2]

/-- the fine configuration over a transformed coarse one. -/
theorem eff_gY (lam : Si n → Circle) (y : Yy n) (Y : Yy (5 * n)) : eff (gY lam y) (RpP.rotY (fun x => lam (bl x)) Y) = gY (fun x => lam (bl x)) (eff y Y) := by
  refine Prod.ext rfl ?_
  exact AvP.fib_guC lam y.2 Y.2

theorem kr_gY (lam : Si n → Circle) (Z : Yy (5 * n)) (y : Yy n) : kr (gY (fun x => lam (bl x)) Z) (gY lam y) = kr Z y := (coarseCov n lam).2.2 Z.2 Z.1 y.1

end Mass

section Fin

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {Θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℝ≥0∞}

theorem inv_Ad (hΘ : ∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => Θ i p.1 p.2) (hc : ∀ i (lam : Si (side M i) → Circle) Z y, Θ i (gY (fun x => lam (bl x)) Z) (gY lam y) = Θ i Z y) : ∀ k i, GInv (Ad Θ k i) := by
  intro k
  induction k with
  | zero => intro i lam y; rfl
  | succ k ih =>
    intro i lam y
    show ∫⁻ Y : Yy (5 * side M i), Ad Θ k (i + 1) (eff (gY lam y) Y) * (Θ i (eff (gY lam y) Y) (gY lam y) * ENNReal.ofReal (kr (eff (gY lam y) Y) (gY lam y))) ∂(volY (5 * side M i)) =
      ∫⁻ Y : Yy (5 * side M i), Ad Θ k (i + 1) (eff y Y) * (Θ i (eff y Y) y * ENNReal.ofReal (kr (eff y Y) y)) ∂(volY (5 * side M i))
    have m1 : Measurable fun Z : Yy (5 * side M i) => (Ad Θ k (i + 1) : Yy (5 * side M i) → ℝ≥0∞) Z := ms_Ad hΘ k (i + 1)
    have m2 : Measurable fun Z : Yy (5 * side M i) => Θ i Z (gY lam y) := by
      have h1 := (hΘ i).comp (measurable_prodMk_right (y := gY lam y)); exact h1
    have m3 : Measurable fun Z : Yy (5 * side M i) => kr (n := side M i) Z (gY lam y) := by
      have h1 := (ms_kr (n := side M i)).comp (measurable_prodMk_right (y := gY lam y)); exact h1
    have m4 := (m1.mul (m2.mul m3.ennreal_ofReal)).comp (ms_effy (n := side M i) (gY lam y))
    refine ((RpP.mp_rot (n := side M i) fun x => lam (bl x)).lintegral_comp m4).symm.trans (lintegral_congr fun Y => ?_)
    show Ad Θ k (i + 1) (eff (gY lam y) (RpP.rotY (fun x => lam (bl x)) Y)) * (Θ i (eff (gY lam y) (RpP.rotY (fun x => lam (bl x)) Y)) (gY lam y) * ENNReal.ofReal (kr (eff (gY lam y) (RpP.rotY (fun x => lam (bl x)) Y)) (gY lam y))) = _
    rw [eff_gY, hc, kr_gY]
    congr 1
    exact ih (i + 1) (fun x => lam (bl (n := side M i) x)) (eff y Y)

/-- the integral of the absolute density is finite. -/
theorem fin_Ad {n : ℕ} (hΘ : ∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => Θ i p.1 p.2) (hc : ∀ i (lam : Si (side M i) → Circle) Z y, Θ i (gY (fun x => lam (bl x)) Z) (gY lam y) = Θ i Z y)
    (h1 : ∀ i, i < n → ∀ Z y, Θ i Z y ≤ 1) (F0 : Yy (5 * side M n) → ℝ≥0∞) (hF : Measurable F0) (hFi : GInv F0) (h2 : ∀ Z y, Θ n Z y ≤ F0 Z) :
    ∀ k i, i + k = n → ∫⁻ y, Ad Θ (k + 1) i y ∂(volY (side M i)) ≤ ∫⁻ Y, F0 Y ∂(volY (5 * side M n)) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have e : i = n := by omega
    subst e
    rw [← mass hF hFi]
    refine lintegral_mono fun y => lintegral_mono fun Y => ?_
    show 1 * (Θ i (eff y Y) y * ENNReal.ofReal (kr (eff y Y) y)) ≤ _
    rw [one_mul]
    exact mul_le_mul_left (h2 _ _) _
  | succ k ih =>
    intro i hi
    refine le_trans ?_ (ih (i + 1) (by omega))
    have m1 : Measurable fun Z : Yy (5 * side M i) => (Ad Θ (k + 1) (i + 1) : Yy (5 * side M i) → ℝ≥0∞) Z := ms_Ad hΘ (k + 1) (i + 1)
    have i1 : GInv (fun Z : Yy (5 * side M i) => (Ad Θ (k + 1) (i + 1) : Yy (5 * side M i) → ℝ≥0∞) Z) := inv_Ad hΘ hc (k + 1) (i + 1)
    refine le_trans ?_ (le_of_eq (mass m1 i1))
    refine lintegral_mono fun y => lintegral_mono fun Y => ?_
    show Ad Θ (k + 1) (i + 1) (eff y Y) * (Θ i (eff y Y) y * ENNReal.ofReal (kr (eff y Y) y)) ≤ Ad Θ (k + 1) (i + 1) (eff y Y) * ENNReal.ofReal (kr (eff y Y) y)
    refine mul_le_mul_right ?_ _
    exact (mul_le_mul_left (h1 i (by omega) _ _) _).trans (le_of_eq (one_mul _))

/-- a finite integral over the configurations of the unit lattice: finite at almost all labels. -/
theorem ae_lab {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) (A : Yy M → ℝ≥0∞) (hA : Measurable A) (hi : GInv A) (hfin : ∫⁻ Y, A Y ∂(volY M) ≠ ⊤) :
    ∀ᵐ x ∂((volume : Measure (NewLeanP5.A0Var M → ℝ)).restrict (rangeL (n := M) e ρ)), A (conf e ρ x) ≠ ⊤ := by
  have h1 := (unitGauge M e ρ he hρ).1 A hA hi
  have hm : Measurable fun x : NewLeanP5.A0Var M → ℝ => ENNReal.ofReal (labD e ρ x) * A (conf e ρ x) := (UnP.meas_labD e ρ).ennreal_ofReal.mul (hA.comp (UnP.meas_conf e ρ))
  have h2 := ae_lt_top hm (h1 ▸ hfin)
  filter_upwards [h2, ae_restrict_mem (UnP.meas_rangeL e ρ)] with x hx hr hT
  rw [hT, ENNReal.mul_top] at hx
  · exact lt_irrefl _ hx
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    refine prod_pos fun y _ => mul_pos (by unfold J0; positivity) ?_
    have h3 := hr.1 y
    have h4 : 1 + x (Sum.inl y) / ρ = (ρ + x (Sum.inl y)) / ρ := by field_simp
    rw [h4]
    exact div_pos (by linarith) hρ

end Fin

end OsP

end

end PaperLean
