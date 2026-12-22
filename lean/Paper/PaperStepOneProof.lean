import PaperSer
import PaperStepWProof
import PaperNetProof
import PaperPolyProof
import PaperTayProof
import PaperSerProof
import PaperVacProof
import PaperElpProof
import PaperEngProof
import PaperAlgProof
import PaperMinProof
import PaperToolProof

/-!
# Proof of `StepOne`: the densities of one renormalization step without removed regions are local functions with an absolute bound

`stepOne (h : Osgood) : StepOne`. The only hypothesis is `Osgood` (separately holomorphic and locally bounded functions are holomorphic, module `PaperVaci`); it is used in the clause `hol` only.

* Parts 1, 2: a power series along a ray (orders 0, 1, 2 with a remainder), the coefficients of order 2 from the limit of second order; the system with one parameter; one more label of weight 1.
* Parts 3 to 6: the exponent of the step without interactions at one cube, `ff` (energy at the cube, and the exponent of the kernel of the block at its corner), for the data `t * (data of F)` displaced by the labels, as a power series in the labels AND in the number `t`, `|t| ≤ T ~ 1/cD`
  (`tayT`). At `t = 1` it is the exponent around `F`, at `t = 0` the exponent around the zero configuration; the coefficients differ by the factor `2/T ~ cD` (`coefE`).
* Part 7: the displaced configurations for labels in the windows (`dspW`). Parts 8 to 11: the order 1 vanishes in the sum over the cubes (`firstOrd`), the order 2 is the vacuum form up to `cD` in the norms (`vacForm`, `ord2_NB`); corners of the cubes; windows.
* Part 12: `core`: `SeriesStep` and `StepIntegralW` give the norms of the densities, and continuity and holomorphy along curves of parameters. The coefficients of the energy of the orders 0 and 1 are dropped before `SeriesStep` is applied with the coupling `e / cD`; so its constant does not depend on `cD`,
  and `cD` can be chosen small against it.
* Parts 13 to 16: reality, holomorphy (`Osgood`), continuity in a parameter. Parts 17 to 24: invariance under orthogonal changes of the labels; charge conjugation; gauge transformations (`gaugeSol`); translations (the gauge kernels `H`, `C` are translation covariant because they are unique, `HH_sh`, `Cc_sh`, `DD_sh`).
* Part 25: `stepOne`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

/-! ## Part 1: power series along a ray -/

section ray

variable {L : Type} [Fintype L]

/-- the complex monomial. -/
def cm (y : L → ℂ) (α : L → ℕ) : ℂ := ∏ u, y u ^ α u

theorem cm_smul (r : ℂ) (y : L → ℂ) (α : L → ℕ) : cm (fun u => r * y u) α = r ^ SeP.dg α * cm y α := by
  unfold cm SeP.dg
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem cm_zero (y : L → ℂ) : cm y 0 = 1 := by simp [cm]
theorem cm_add (y : L → ℂ) (α β : L → ℕ) : cm y (α + β) = cm y α * cm y β := by
  unfold cm; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun u _ => pow_add _ _ _
theorem cm_single (y : L → ℂ) (u : L) : cm y (Pi.single u 1) = y u := by
  unfold cm
  rw [Finset.prod_eq_single u (fun v _ hv => by rw [Pi.single_eq_of_ne hv, pow_zero]) fun h => absurd (Finset.mem_univ u) h, Pi.single_eq_same, pow_one]
theorem cm_ex1 (y : L → ℂ) (u : L) : cm y (ex1 u) = y u := cm_single y u
theorem cm_ex2 (y : L → ℂ) (u u' : L) : cm y (ex2 u u') = y u * y u' := by rw [ex2, cm_add, cm_single, cm_single]

/-- the terms of order 0, 1, 2 of a power series along a ray, with a remainder of order 3. -/
theorem ray3 {C : (L → ℕ) → ℂ} {Φ : (L → ℂ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (H : ∀ v : L → ℂ, (∀ u, ‖v u‖ < ρ) → HasSum (fun α => C α * ∏ u, v u ^ α u) (Φ v)) (y : L → ℂ) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 ≤ K ∧ ∀ r : ℂ, ‖r‖ ≤ r₀ →
      ‖Φ (fun u => r * y u) - (C 0 + r * ∑ u, C (ex1 u) * y u + r ^ 2 * (1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * C (ex2 u u') * (y u * y u')))‖ ≤ K * ‖r‖ ^ 3 := by
  obtain ⟨r₀, hr₀, hr⟩ := VaP.small_ray y hρ
  have hsm : ∀ r : ℂ, ‖r‖ < r₀ → HasSum (fun α => C α * (r ^ SeP.dg α * cm y α)) (Φ fun u => r * y u) := fun r h => by
    refine (H _ fun u => (norm_le_pi_norm (fun u => r * y u) u).trans_lt (hr r h)).congr_fun fun α => ?_
    rw [← cm_smul]; rfl
  set r₁ : ℝ := r₀ / 2 with hr₁
  have hr1 : 0 < r₁ := by positivity
  have h1 := hsm (r₁ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr1.le, hr₁]; linarith)
  have hS := h1.summable.norm
  refine ⟨r₁, (∑' α, ‖C α * ((r₁ : ℂ) ^ SeP.dg α * cm y α)‖) / r₁ ^ 3, hr1, by positivity, fun r hr' => ?_⟩
  have h2 := hsm r (by linarith)
  have h3 := SeP.low_sum (fun α => C α * (r ^ SeP.dg α * cm y α))
  have h4 : HasSum (fun α : L → ℕ => if α = 0 then C 0 else 0) (C 0) := by
    simpa using hasSum_ite_eq (0 : L → ℕ) (C 0)
  have h5 := h2.sub (h4.add h3)
  have e1 : ∑ u, (fun α => C α * (r ^ SeP.dg α * cm y α)) (ex1 u) = r * ∑ u, C (ex1 u) * y u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    show C (ex1 u) * (r ^ SeP.dg (ex1 u) * cm y (ex1 u)) = _
    rw [SeP.dg_ex1, cm_ex1]; ring
  have e2 : 1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * (fun α => C α * (r ^ SeP.dg α * cm y α)) (ex2 u u') = r ^ 2 * (1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * C (ex2 u u') * (y u * y u')) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    show 1 / 2 * ((if u = u' then (2 : ℂ) else 1) * (C (ex2 u u') * (r ^ SeP.dg (ex2 u u') * cm y (ex2 u u')))) = _
    rw [SeP.dg_ex2, cm_ex2]; ring
  rw [e1, e2, ← add_assoc] at h5
  have hb : ∀ α : L → ℕ, ‖C α * (r ^ SeP.dg α * cm y α) - ((if α = 0 then C 0 else 0) + if α = 0 then 0 else if 3 ≤ SeP.dg α then 0 else C α * (r ^ SeP.dg α * cm y α))‖ ≤
      ‖C α * ((r₁ : ℂ) ^ SeP.dg α * cm y α)‖ * (‖r‖ / r₁) ^ 3 := fun α => by
    have hn : 0 ≤ ‖C α * ((r₁ : ℂ) ^ SeP.dg α * cm y α)‖ * (‖r‖ / r₁) ^ 3 := by positivity
    by_cases h0 : α = 0
    · subst h0
      have e0 : C 0 * (r ^ SeP.dg (0 : L → ℕ) * cm y 0) - ((if (0 : L → ℕ) = 0 then C 0 else 0) + if (0 : L → ℕ) = 0 then 0 else if 3 ≤ SeP.dg (0 : L → ℕ) then 0 else C 0 * (r ^ SeP.dg (0 : L → ℕ) * cm y 0)) = 0 := by
        rw [ite_eq_left rfl, ite_eq_left rfl, cm_zero]; simp [SeP.dg]
      rw [e0, norm_zero]; exact hn
    · rw [ite_eq_right h0, ite_eq_right h0, zero_add]
      by_cases h3 : 3 ≤ SeP.dg α
      · rw [ite_eq_left h3, sub_zero, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr1.le]
        have h6 : (‖r‖ / r₁) ^ SeP.dg α ≤ (‖r‖ / r₁) ^ 3 := pow_le_pow_of_le_one (by positivity) ((div_le_one hr1).2 hr') h3
        have h7 : ‖r‖ ^ SeP.dg α = r₁ ^ SeP.dg α * (‖r‖ / r₁) ^ SeP.dg α := by rw [← mul_pow]; congr 1; field_simp
        rw [h7]
        calc _ = ‖C α‖ * (r₁ ^ SeP.dg α * ‖cm y α‖) * (‖r‖ / r₁) ^ SeP.dg α := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
      · rw [ite_eq_right h3, sub_self, norm_zero]; exact hn
  have h6 := (h5.norm_le_of_bounded (hS.hasSum.mul_right ((‖r‖ / r₁) ^ 3)) hb)
  refine h6.trans (le_of_eq ?_)
  rw [div_pow]; ring

/-- the derivative along a label. -/
theorem ray_one {C : (L → ℕ) → ℂ} {Φ : (L → ℂ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (H : ∀ v : L → ℂ, (∀ u, ‖v u‖ < ρ) → HasSum (fun α => C α * ∏ u, v u ^ α u) (Φ v)) (u : L)
    (hd : HasDerivAt (fun r : ℂ => Φ fun u' => r * (Pi.single u 1 : L → ℂ) u') 0 0) : C (ex1 u) = 0 := by
  obtain ⟨r₀, K, hr₀, hK, h⟩ := ray3 hρ H (Pi.single u 1)
  set p₁ := ∑ u', C (ex1 u') * (Pi.single u 1 : L → ℂ) u' with hp₁
  have e : p₁ = C (ex1 u) := by
    rw [hp₁, Finset.sum_eq_single u (fun v _ hv => by rw [Pi.single_eq_of_ne hv, mul_zero]) fun h => absurd (Finset.mem_univ u) h, Pi.single_eq_same, mul_one]
  set p₂ : ℂ := 1 / 2 * ∑ v, ∑ v', (if v = v' then (2 : ℂ) else 1) * C (ex2 v v') * ((Pi.single u 1 : L → ℂ) v * (Pi.single u 1 : L → ℂ) v')
  have h0 := h 0 (by rw [norm_zero]; exact hr₀.le)
  have h1 : HasDerivAt (fun r : ℂ => Φ fun u' => r * (Pi.single u 1 : L → ℂ) u') p₁ 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have h2 : Φ (fun u' => 0 * (Pi.single u 1 : L → ℂ) u') = C 0 := by
      have h3 : C 0 + 0 * p₁ + 0 ^ 2 * p₂ = C 0 := by ring
      have h4 : K * ‖(0 : ℂ)‖ ^ 3 = 0 := by rw [norm_zero]; ring
      rw [h3, h4] at h0
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))
    have h3 : (fun r : ℂ => Φ (fun u' => r * (Pi.single u 1 : L → ℂ) u') - Φ (fun u' => 0 * (Pi.single u 1 : L → ℂ) u') - (r - 0) • p₁) =O[nhds 0] fun r : ℂ => r ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (K * r₀ + ‖p₂‖) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with r hr
      have hr' : ‖r‖ ≤ r₀ := (mem_ball_zero_iff.1 hr).le
      have h4 := h r hr'
      rw [h2, sub_zero, smul_eq_mul, norm_pow]
      have h5 : Φ (fun u' => r * (Pi.single u 1 : L → ℂ) u') - C 0 - r * p₁ = (Φ (fun u' => r * (Pi.single u 1 : L → ℂ) u') - (C 0 + r * p₁ + r ^ 2 * p₂)) + r ^ 2 * p₂ := by ring
      rw [h5]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, add_mul]
      refine add_le_add (h4.trans ?_) (le_of_eq (mul_comm _ _))
      calc K * ‖r‖ ^ 3 = K * ‖r‖ * ‖r‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hK) (by positivity)
    refine h3.trans_isLittleO ?_
    have h6 : (fun r : ℂ => r ^ 2) =o[nhds 0] fun r : ℂ => r := by
      simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℂ) (m := 1) (n := 2) (by norm_num)
    simpa using h6
  rw [← e]; exact h1.unique hd

/-- the limit of second order. -/
theorem ray_two {C : (L → ℕ) → ℂ} {Φ : (L → ℂ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (H : ∀ v : L → ℂ, (∀ u, ‖v u‖ < ρ) → HasSum (fun α => C α * ∏ u, v u ^ α u) (Φ v)) (h1 : ∀ u, C (ex1 u) = 0)
    (y : L → ℂ) {l : ℂ} (hl : Filter.Tendsto (fun r : ℂ => (Φ (fun u => r * y u) - Φ 0) / r ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds l)) :
    l = 1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * C (ex2 u u') * (y u * y u') := by
  obtain ⟨r₀, K, hr₀, hK, h⟩ := ray3 hρ H y
  set p₂ : ℂ := 1 / 2 * ∑ v, ∑ v', (if v = v' then (2 : ℂ) else 1) * C (ex2 v v') * (y v * y v')
  have hp : ∑ u, C (ex1 u) * y u = 0 := Finset.sum_eq_zero fun u _ => by rw [h1, zero_mul]
  rw [hp] at h
  have h0 := h 0 (by rw [norm_zero]; exact hr₀.le)
  have h2 : Φ 0 = C 0 := by
    have h6 : C 0 + 0 * 0 + 0 ^ 2 * p₂ = C 0 := by ring
    have h4 : K * ‖(0 : ℂ)‖ ^ 3 = 0 := by rw [norm_zero]; ring
    rw [h6, h4] at h0
    have h3 := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))
    rw [← h3]; congr 1; funext u; simp
  refine tendsto_nhds_unique hl ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 : Filter.Tendsto (fun r : ℂ => K * ‖r‖) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have : Filter.Tendsto (fun r : ℂ => K * ‖r‖) (nhds 0) (nhds (K * ‖(0 : ℂ)‖)) := (continuous_const.mul continuous_norm).tendsto 0
    rw [norm_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun r => norm_nonneg _) ?_ h4
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr₀), self_mem_nhdsWithin] with r hr hr0
  have hr0' : r ≠ 0 := hr0
  have hr' : ‖r‖ ≤ r₀ := (mem_ball_zero_iff.1 hr).le
  have h5 := h r hr'
  have h6 : (Φ (fun u => r * y u) - Φ 0) / r ^ 2 - p₂ = (Φ (fun u => r * y u) - (C 0 + r * 0 + r ^ 2 * p₂)) / r ^ 2 := by
    rw [h2]; field_simp; ring
  rw [h6, norm_div, norm_pow, div_le_iff₀ (by positivity)]
  refine h5.trans (le_of_eq ?_); ring

/-- the coefficients of order 2 of a series whose limit of second order is the quadratic form `H / 2`. -/
theorem coef_two {C : (L → ℕ) → ℂ} {Φ : (L → ℂ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (H : ∀ v : L → ℂ, (∀ u, ‖v u‖ < ρ) → HasSum (fun α => C α * ∏ u, v u ^ α u) (Φ v)) (h1 : ∀ u, C (ex1 u) = 0)
    {A : Matrix L L ℝ} (hA : A.IsSymm) (hl : ∀ y : L → ℂ, Filter.Tendsto (fun r : ℂ => (Φ (fun u => r * y u) - Φ 0) / r ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2 * ∑ u, y u * ∑ u', (A u u' : ℂ) * y u')))
    (u u' : L) : (if u = u' then (2 : ℂ) else 1) * C (ex2 u u') = (A u u' : ℂ) := by
  set B : L → L → ℂ := fun u u' => (if u = u' then (2 : ℂ) else 1) * C (ex2 u u') with hB
  have hBs : ∀ u u', B u u' = B u' u := fun u u' => by
    rw [hB]; dsimp only
    rw [SeP.ex2_comm u u']
    congr 1
    exact if_congr eq_comm rfl rfl
  have key : ∀ y : L → ℂ, ∑ u, y u * ∑ u', (A u u' : ℂ) * y u' = ∑ u, y u * ∑ u', B u u' * y u' := fun y => by
    have := ray_two hρ H h1 y (hl y)
    have h2 := mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) this
    rw [h2]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [hB]; ring
  have ev : ∀ (E : L → L → ℂ) (a b : L) (s : ℂ), ∑ u, (Pi.single a 1 + s • Pi.single b 1 : L → ℂ) u * ∑ u', E u u' * (Pi.single a 1 + s • Pi.single b 1 : L → ℂ) u' = E a a + s * E a b + s * E b a + s ^ 2 * E b b := by
    intro E a b s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hd : ∀ a, (A a a : ℂ) = B a a := fun a => by
    have := key (Pi.single a 1 + (0 : ℂ) • Pi.single a 1)
    rw [ev (fun u u' => (A u u' : ℂ)), ev B] at this
    simpa using this
  have h3 := key (Pi.single u 1 + (1 : ℂ) • Pi.single u' 1)
  rw [ev (fun u u' => (A u u' : ℂ)), ev B, hd u, hd u', hBs u' u] at h3
  have h4 : A u' u = A u u' := by
    have := congrFun (congrFun hA u) u'
    exact this
  rw [h4] at h3
  have h5 : (2 : ℂ) * B u u' = 2 * (A u u' : ℂ) := by linear_combination -h3
  exact mul_left_cancel₀ (by norm_num) h5

end ray

/-! ## Part 2: systems -/

/-- a function on a system reads the parameters of another system. -/
theorem pull {Q : Type} {s s' : Sys Q} {q : Q} (e : s.I ↪ s'.I) (r : s'.Om → s.Om) (hr : ∀ ω ω' (T : Finset s.I), (∀ i ∈ T.map e, ω i = ω' i) → ∀ i ∈ T, r ω i = r ω' i)
    (hw : ∀ T : Finset s.I, s'.wt q (T.map e) ≤ s.wt q T) {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : s'.NB q (fun ω => F (r ω)) B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have key := Sys.NB.sum (s := s') (q := q) (Finset.univ : Finset (Finset s.I)) (F := fun T ω => f T (r ω)) (B := fun T => s'.wt q (T.map e) * b T) fun T _ =>
      Sys.NB.of_reads q (T.map e) (h1 T).1 (fun ω ω' hω => (h1 T).2 _ _ (hr ω ω' T hω)) fun ω => h2 T _
  refine (key.congr fun ω => h3 _).mono (le_trans ?_ h4)
  exact Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hw T) (h1 T).1

/-- the system with one parameter, all weights 1. -/
def SysO (Q D : Type) : Sys Q := ⟨Unit, inferInstance, fun _ => D, fun _ _ => 1, fun _ => rfl, fun _ _ => le_refl 1, fun _ _ _ _ => le_refl 1, fun _ _ _ => by norm_num⟩

theorem sysO_NB {Q D : Type} (q : Q) {F : (SysO Q D).Om → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ ω, ‖F ω‖ ≤ B) : (SysO Q D).NB q F B := by
  have h1 := Sys.NB.of_reads (s := SysO Q D) q univ hB (fun ω ω' hω => congrArg F (funext fun i => hω i (Finset.mem_univ i))) h
  have h2 : (SysO Q D).wt q univ = 1 := rfl
  rwa [h2, one_mul] at h1

theorem sysO_H {M N : ℕ} (h : ℕ) {g : ℝ} (hg : 0 ≤ g) (D : Type) : SysH N h g (SysO (Si (side M N)) D) := by
  intro q q' T
  show (1 : ℝ) ≤ 1 * Real.exp _ * 1
  rw [one_mul, mul_one]
  exact Real.one_le_exp (by positivity)

theorem sysO_FBd {M N h : ℕ} {D : Type} {F : (SysO (Si (side M N)) D).Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (H : ∀ ω, FBd N h (SysPt _) (fun _ => F ω) c) : FBd N h (SysO _ D) F c := by
  have p1 : 0 ≤ c * (1 / 5 : ℝ) ^ (N - h) := by positivity
  have p2 : 0 ≤ c * (1 / 25 : ℝ) ^ (N - h) := by positivity
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  exact ⟨fun x => sysO_NB x p1 fun ω => ((H ω).ψ_le x).norm_le ω₀, fun x => sysO_NB x p1 fun ω => ((H ω).ψ'_le x).norm_le ω₀, fun b => sysO_NB _ p2 fun ω => ((H ω).dψ_le b).norm_le ω₀,
    fun b => sysO_NB _ p2 fun ω => ((H ω).dψ'_le b).norm_le ω₀, fun b => sysO_NB _ p1 fun ω => ((H ω).α_le b).norm_le ω₀, fun b ν => sysO_NB _ p2 fun ω => ((H ω).dα_le b ν).norm_le ω₀⟩

/-- the weights of the labels, with one more label of weight 1. -/
def wT {Q L : Type} [Fintype L] (w : Wts Q L) : Wts Q (L ⊕ Unit) where
  wt q T := w.wt q (lft T)
  wt_empty q := by
    have : lft (∅ : Finset (L ⊕ Unit)) = ∅ := by ext i; simp [lft]
    rw [this, w.wt_empty]
  one_le q T := w.one_le q _
  wt_mono q S T h := w.wt_mono q _ _ (lft_mono h)
  wt_union q S T := by
    refine le_trans (le_of_eq ?_) (w.wt_union q (lft S) (lft T))
    congr 1; ext i; simp [lft]

/-- the labels, the additional parameter. -/
def lab {Q L : Type} [Fintype L] {w : Wts Q L} (ω : (wT w).discs.Om) : w.discs.Om := fun u => ω (Sum.inl u)

theorem lab_pull {Q L : Type} [Fintype L] {w : Wts Q L} {q : Q} {F : w.discs.Om → ℂ} {B : ℝ} (h : w.discs.NB q F B) : (wT w).discs.NB q (fun ω => F (lab ω)) B := by
  refine pull (s := w.discs) (s' := (wT w).discs) (⟨Sum.inl, Sum.inl_injective⟩ : L ↪ L ⊕ Unit) lab (fun ω ω' T hω i hi => hω (Sum.inl i) (Finset.mem_map_of_mem _ hi)) (fun T => ?_) h
  show w.wt q (lft (T.map _)) ≤ w.wt q T
  refine w.wt_mono _ _ _ fun i hi => ?_
  simp only [lft, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have h1 : Sum.inl i ∈ T.map (⟨Sum.inl, Sum.inl_injective⟩ : L ↪ L ⊕ Unit) := hi
  obtain ⟨j, hj, e⟩ := Finset.mem_map.1 h1
  have e' : j = i := Sum.inl_injective e
  rwa [← e']

theorem par_NB {Q L : Type} [Fintype L] {w : Wts Q L} (q : Q) : (wT w).discs.NB q (fun ω => (show Disc from ω (Sum.inr ())).1) 1 := by
  refine (Sys.NB.of_reads (s := (wT w).discs) q ({Sum.inr ()} : Finset (L ⊕ Unit)) zero_le_one (fun ω ω' h => ?_) fun ω => (show Disc from ω (Sum.inr ())).2).mono ?_
  · show (show Disc from ω (Sum.inr ())).1 = (show Disc from ω' (Sum.inr ())).1
    rw [h _ (Finset.mem_singleton_self _)]
  · show w.wt q (lft {Sum.inr ()}) * 1 ≤ 1
    have : lft ({Sum.inr ()} : Finset (L ⊕ Unit)) = ∅ := by ext i; simp [lft]
    rw [this, w.wt_empty, one_mul]

theorem wT_lip {Q L : Type} [Fintype L] {w : Wts Q L} {d : Q → Q → ℕ} {A γ : ℝ} (h : w.discs.Lip d A γ) : (wT w).discs.Lip d A γ := fun q q' T => h q q' (lft T)

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)

variable {M N h : ℕ} [NeZero M]

/-! ## Part 3: energy and kernel at one cube -/

/-- the energy at a cube of the height `h+1`, with the exponent of the kernel of the block at its corner. -/
def EE [LamR] (p : Par M N) (h : ℕ) (G : FF M N) (α : Bf M N) (ζ₁ ζ₁' : Sc M (h + 1)) (ζ ζ' : Sc M h) (q : Si (side M (h + 1))) : ℂ :=
  ((p.e₀ ^ 2)⁻¹ : ℝ) * (mE (h + 1) p.x₀ G q + if off (n := side M h) q = 0 then kerE N h α ζ₁ ζ₁' ζ ζ' (bl (n := side M h) q) else 0)

theorem EE_sum [LamR] (p : Par M N) (G : FF M N) (α : Bf M N) (ζ₁ ζ₁' : Sc M (h + 1)) (ζ ζ' : Sc M h) :
    ∑ q, EE p h G α ζ₁ ζ₁' ζ ζ' q = ((p.e₀ ^ 2)⁻¹ : ℝ) * (∑ q, mE (h + 1) p.x₀ G q + ∑ z, kerE N h α ζ₁ ζ₁' ζ ζ' z) := by
  unfold EE
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 2
  refine (EnG.sum_blocks (n := side M h) (fun q => if off (n := side M h) q = 0 then kerE N h α ζ₁ ζ₁' ζ ζ' (bl (n := side M h) q) else 0)).trans ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [AvP.off_pt, AvP.bl_pt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- the data of a family. -/
theorem dbd_of [LamR] {s : Sys (Si (side M N))} {g : ℝ} (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hh : h ≤ N) {δ Mc x₀ : ℝ} (K : GKer M N δ Mc) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hcL : 70000 * (lamHi * c) ≤ 1)
    (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - h) ≤ c) (hF : ∀ ω, Crit K h x₀ (F ω) ((F ω).dat h x₀) ((F ω).dat' h x₀) (Qb N h (F ω).α)) (hFb : FBd N h s F c) :
    DBd N h s (fun ω => (F ω).dat h x₀) (fun ω => (F ω).dat' h x₀) (fun ω => Qb N h (F ω).α) (2100 * c) := by
  have hcl0 := mul_nonneg lamHi_pos.le hc
  have hcl1 := le_mul_of_one_le_left hc one_le_lamHi
  have h1 := MiP.of_fbd hs hg hg1 hh hc (by linarith) hFb
  have h2 := MiP.dat_NB hs hg hg1 hh K (v := fun ω => MiP.ofF (F ω)) (d := fun ω => ((F ω).dat h x₀, (F ω).dat' h x₀, Qb N h (F ω).α)) (by positivity) (by linarith) hx0 (by linarith) h1 hF
  exact MiP.dbd_iff.2 (h2.mono MiP.nD_scl (le_of_eq (by ring)))

theorem dbd_mono {i : ℕ} {s : Sys (Si (side M N))} {ζ ζ' : s.Om → Sc M i} {a : s.Om → Bf M i} {τ τ' : ℝ} (H : DBd N i s ζ ζ' a τ) (hτ : τ ≤ τ') : DBd N i s ζ ζ' a τ' := by
  have h1 : τ * (1 / 5 : ℝ) ^ (N - i) ≤ τ' * (1 / 5 : ℝ) ^ (N - i) := mul_le_mul_of_nonneg_right hτ (by positivity)
  exact ⟨fun x => (H.ζ_le x).mono h1, fun x => (H.ζ'_le x).mono h1, fun x μ => (H.a_le x μ).mono h1⟩

/-- the residual of the kernel in the norms. -/
theorem rsd_NB {S : Sys (Si (side M N))} {x : Si (side M N)} {z : Si (side M h)} {α : S.Om → Bf M N} {ζ₁ : S.Om → Sc M (h + 1)} {ζ : S.Om → Sc M h} {a b c : ℝ} (ha : 0 ≤ a)
    (hα : ∀ e : Bo (side M (h + 1)), MiP.bls h e.1 = z → S.NB x (fun ω => Qb N (h + 1) (α ω) e) a) (ha1 : 5 ^ (N - (h + 1)) * (24 * a) ≤ 1)
    (h1 : ∀ t : Offs, S.NB x (fun ω => ζ₁ ω (pt (n := side M h) z t)) b) (h2 : S.NB x (fun ω => ζ ω z) c) :
    S.NB x (fun ω => rsd N h (α ω) (ζ₁ ω) (ζ ω) z) (c + 3 * b) := by
  have h3 : ∀ t : Offs, S.NB x (fun ω => Complex.exp (Complex.I * phs N h (α ω) (pt (n := side M h) z t))) 3 := fun t => by
    refine MiP.expb (B := 5 ^ (N - (h + 1)) * (24 * a)) (MiP.imul ?_) ha1
    have h4 := (MiP.twS_NB (i := h) (x := x) (c := fun ω => Qb N (h + 1) (α ω)) (z := pt (n := side M h) z t) ha fun e he => hα e (by rw [he]; exact AvP.bl_pt (n := side M h) z t)).const_mul ((5 : ℂ) ^ (N - (h + 1)))
    refine h4.mono (le_of_eq ?_)
    rw [norm_pow]; norm_num
  have h5 := (Sys.NB.sum (s := S) (q := x) (univ : Finset Offs) fun t _ => (h3 t).mul (h1 t)).const_mul (1 / 125 : ℂ)
  refine (h2.sub h5).mono (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e1 : (Fintype.card Offs : ℝ) = 125 := by simp [Offs]
  have e2 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
  rw [e1, e2]; ring

theorem phs_smul (hh : h < N) (t : ℂ) (α : Bf M N) (x : Si (side M (h + 1))) : phs N h (t • α) x = t * phs N h α x := by
  unfold phs
  have h1 : Qb N (h + 1) (t • α) = fun b => t * Qb N (h + 1) α b := by
    rw [← AlP.QbL_apply (Nat.succ_le_of_lt hh), map_smul, AlP.QbL_apply]; rfl
  rw [h1]
  have h2 := AlP.tw_cmul (n := side M h) t (Qb N (h + 1) α) x
  have h3 : ∀ a b c : ℂ, b = t * c → a * b = t * (a * c) := fun a b c e => by rw [e]; ring
  exact h3 _ _ _ h2

theorem Qb_smul {i : ℕ} (hi : i ≤ N) (t : ℂ) (α : Bf M N) (b : Bo (side M i)) : Qb N i (t • α) b = t * Qb N i α b := by
  rw [← AlP.QbL_apply hi, map_smul, AlP.QbL_apply]; rfl

section diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem phs_diff (hh : h < N) {α : E → Bf M N} (hα : Differentiable ℂ α) (x : Si (side M (h + 1))) : Differentiable ℂ fun e => phs N h (α e) x := by
  have hc : ∀ b, Differentiable ℂ fun e => Qb N (h + 1) (α e) b := fun b => MiP.Qb_diff (Nat.succ_le_of_lt hh) hα b
  have h1 : Differentiable ℂ fun e => MiP.twS h (Qb N (h + 1) (α e)) x := by
    simp only [MiP.twS_eq]
    exact (MiP.trS_diff hc _ _).sub ((Differentiable.fun_sum fun t _ => MiP.trS_diff hc _ _).const_mul _)
  exact h1.const_mul _

theorem rsd_diff (hh : h < N) {α : E → Bf M N} (hα : Differentiable ℂ α) {ζ₁ : E → Sc M (h + 1)} (h1 : ∀ x, Differentiable ℂ fun e => ζ₁ e x) {ζ : E → Sc M h} (h2 : ∀ x, Differentiable ℂ fun e => ζ e x) (z : Si (side M h)) :
    Differentiable ℂ fun e => rsd N h (α e) (ζ₁ e) (ζ e) z :=
  (h2 z).sub ((Differentiable.fun_sum fun _ _ => ((phs_diff hh hα _).const_mul Complex.I).cexp.mul (h1 _)).const_mul _)

theorem kerE_diff (hh : h < N) {α : E → Bf M N} (hα : Differentiable ℂ α) {ζ₁ ζ₁' : E → Sc M (h + 1)} (h1 : ∀ x, Differentiable ℂ fun e => ζ₁ e x) (h1' : ∀ x, Differentiable ℂ fun e => ζ₁' e x)
    {ζ ζ' : E → Sc M h} (h2 : ∀ x, Differentiable ℂ fun e => ζ e x) (h2' : ∀ x, Differentiable ℂ fun e => ζ' e x) (z : Si (side M h)) :
    Differentiable ℂ fun e => kerE N h (α e) (ζ₁ e) (ζ₁' e) (ζ e) (ζ' e) z :=
  ((rsd_diff hh hα h1 h2 z).mul (rsd_diff hh (α := fun e => -α e) hα.neg h1' h2' z)).const_mul _

end diff

/-! ## Part 4: the family with one more parameter `t`: the data are `t` times the data of `F` plus the displacement -/

theorem ek_pos (p : Par M N) (h : ℕ) (he : 0 < p.e₀) : 0 < p.ek h := by unfold Par.ek; positivity
theorem ek_sq (p : Par M N) (h : ℕ) : p.ek h ^ 2 = p.e₀ ^ 2 * 5 ^ (N - (h + 1)) := by
  unfold Par.ek
  rw [mul_pow, ← pow_mul, mul_comm (N - (h + 1)) 2, pow_mul, Real.sq_sqrt (by norm_num)]

/-- the inverse square of the coupling. -/
theorem ek_inv (p : Par M N) (h : ℕ) : (p.e₀ ^ 2)⁻¹ * (1 / 5 : ℝ) ^ (N - (h + 1)) = 1 / p.ek h ^ 2 := by
  rw [ek_sq, one_div_pow, one_div, one_div, mul_inv]

/-- the data for the value `t` and the labels `v`. -/
def dZt [LamR] (p : Par M N) (h : ℕ) (F : FF M N) (t : ℂ) (v : Lb (side M h) → ℂ) : Sc M (h + 1) := fun x => t * F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) v x
def dZt' [LamR] (p : Par M N) (h : ℕ) (F : FF M N) (t : ℂ) (v : Lb (side M h) → ℂ) : Sc M (h + 1) := fun x => t * F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) v x
def dBt (p : Par M N) (h : ℕ) (F : FF M N) (t : ℂ) (v : Lb (side M h) → ℂ) : Bf M (h + 1) := fun b => t * Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) v b
def dspt [LamR] (p : Par M N) (h : ℕ) (F : FF M N) (t : ℂ) (v : Lb (side M h) → ℂ) : FF M N := solv p.K (h + 1) p.x₀ p.c₀ (dZt p h F t v) (dZt' p h F t v) (dBt p h F t v)
/-- the exponent at one cube. -/
def ff [LamR] (p : Par M N) (h : ℕ) (F : FF M N) (t : ℂ) (v : Lb (side M h) → ℂ) (q : Si (side M (h + 1))) : ℂ :=
  EE p h (dspt p h F t v) (t • F.α) (dZt p h F t v) (dZt' p h F t v) (fun z => t * F.dat h p.x₀ z) (fun z => t * F.dat' h p.x₀ z) q

theorem dspt_one [LamR] (p : Par M N) (F : FF M N) (v : Lb (side M h) → ℂ) : dspt p h F 1 v = p.dsp h F v := by
  unfold dspt dZt dZt' dBt Par.dsp; simp only [one_mul]

theorem dspt_zero [LamR] (p : Par M N) (hh : h < N) (F : FF M N) (v : Lb (side M h) → ℂ) : dspt p h F 0 v = p.dsp h ⟨0, 0, 0⟩ v := by
  have h1 := VaP.dat_zero p (Nat.succ_le_of_lt hh)
  have h2 : Qb N (h + 1) (⟨0, 0, 0⟩ : FF M N).α = 0 := VaP.Qb_zero (Nat.succ_le_of_lt hh)
  unfold dspt dZt dZt' dBt Par.dsp
  simp only [zero_mul]
  rw [h1.1, h1.2, h2]; rfl

/-- the system of the parameters, of the labels, of `t`. -/
abbrev SS3 (s : Sys (Si (side M N))) (hh : h < N) (gL : ℝ) (hgL : 0 ≤ gL) : Sys (Si (side M N)) :=
  s.prod (wT (TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL)).discs

variable [LamR]
variable {s : Sys (Si (side M N))} {g gM gL : ℝ} {k : MinC}

theorem ss3_H (hs : SysH N h g s) (hh : h < N) (hgL : 0 ≤ gL) (hsum : g / 5 + gL ≤ gM) : SysH N (h + 1) gM (SS3 s hh gL hgL) := by
  have h1 : (wT (TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL)).discs.Lip dT 1 (gL * (1 / 5 : ℝ) ^ (N - (h + 1))) := wT_lip (netWts_lip _ _ _ _ _ _)
  have h2 := (prodNB s _ (MiP.lft (M := M) hh.le fun _ => 0)).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one hs h1
  rw [one_mul] at h2
  refine TaP.lip_mono h2 ?_
  have e : N - h = (N - (h + 1)) + 1 := by omega
  calc g * (1 / 5 : ℝ) ^ (N - h) + gL * (1 / 5 : ℝ) ^ (N - (h + 1)) = (g / 5 + gL) * (1 / 5 : ℝ) ^ (N - (h + 1)) := by rw [e, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)

/-- the values of `t` and of the labels. -/
def tv {s : Sys (Si (side M N))} {hh : h < N} {gL : ℝ} {hgL : 0 ≤ gL} (T : ℝ) (ω : (SS3 s hh gL hgL).Om) : ℂ := (T : ℂ) * (show Disc from sndO ω (Sum.inr ())).1
def lv {s : Sys (Si (side M N))} {hh : h < N} {gL : ℝ} {hgL : 0 ≤ gL} (R : ℝ) (ω : (SS3 s hh gL hgL).Om) : Lb (side M h) → ℂ := fun u => (R : ℂ) * (show Disc from sndO ω (Sum.inl u)).1

theorem tv_NB {hh : h < N} {hgL : 0 ≤ gL} {T : ℝ} (hT : 0 ≤ T) (x : Si (side M N)) : (SS3 s hh gL hgL).NB x (fun ω => tv T ω) T := by
  refine ((NeP.snd_NB (s := s) (par_NB (w := TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL) x)).const_mul (T : ℂ)).mono (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg hT, mul_one]

/-- the data of the family with the parameter `t`. -/
theorem dbd_t (p : Par M N) (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀) (hgL : 0 ≤ gL) (hgL1 : gL ≤ 1) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hcL : 70000 * (lamHi * c) ≤ 1)
    (hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ c) (hF : ∀ ω, p.CritF (h + 1) (F ω)) (hFb : FBd N (h + 1) s F c) {T ρ τ₁ : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hTc : T * (2100 * c) ≤ τ₁) (hρ1 : 12 * 3 ^ 9 * ρ ≤ τ₁) :
    DBd N (h + 1) (SS3 s hh gL hgL) (fun ω => dZt p h (F (fstO ω)) (tv T ω) (lv (2 * ρ / p.ek h) ω)) (fun ω => dZt' p h (F (fstO ω)) (tv T ω) (lv (2 * ρ / p.ek h) ω))
      (fun ω => dBt p h (F (fstO ω)) (tv T ω) (lv (2 * ρ / p.ek h) ω)) (2 * τ₁) ∧
    DBd N (h + 1) (SS3 s hh gL hgL) (fun ω x => tv T ω * (F (fstO ω)).dat (h + 1) p.x₀ x) (fun ω x => tv T ω * (F (fstO ω)).dat' (h + 1) p.x₀ x)
      (fun ω b => tv T ω * Qb N (h + 1) (F (fstO ω)).α b) τ₁ := by
  have hs' : SysH N (h + 1) g s := TaP.lip_mono hs (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hg)
  have h1 := dbd_of hs' hg hg1 (Nat.succ_le_of_lt hh) p.K hc hcL hx0 hx hF hFb
  have h2 := TaP.dbd_step (h := h) p he hh hρ hgL hgL1 hρ1
  have e1 : T * (2100 * c * (1 / 5 : ℝ) ^ (N - (h + 1))) ≤ τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hTc (by positivity)
  have e2 : τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) + τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) = 2 * τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by ring
  have a1 := fun x => ((tv_NB (s := s) (hh := hh) (hgL := hgL) hT x).mul (NeP.fst_NB (h1.ζ_le x))).mono e1
  have a2 := fun x => ((tv_NB (s := s) (hh := hh) (hgL := hgL) hT x).mul (NeP.fst_NB (h1.ζ'_le x))).mono e1
  have a3 := fun x μ => ((tv_NB (s := s) (hh := hh) (hgL := hgL) hT x).mul (NeP.fst_NB (h1.a_le x μ))).mono e1
  refine ⟨⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩, ⟨a1, a2, a3⟩⟩
  · exact ((a1 x).add (NeP.snd_NB (s := s) (lab_pull (h2.ζ_le x)))).mono (le_of_eq e2)
  · exact ((a2 x).add (NeP.snd_NB (s := s) (lab_pull (h2.ζ'_le x)))).mono (le_of_eq e2)
  · exact ((a3 x μ).add (NeP.snd_NB (s := s) (lab_pull (h2.a_le x μ)))).mono (le_of_eq e2)

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {s : Sys (Si (side M N))} {g gM gL : ℝ} {k : MinC}

/-! ## Part 5: the exponent at one cube is a power series in the labels and in `t` -/

/-- the solutions for the data of the family. -/
theorem famT (p : Par M N) (hc₀ : p.c₀ = k.c₀) (hgM1 : gM ≤ 1) (f1 : MinF1 p.δ p.Mc gM k) (hd : 2 * k.M₁ ∣ M) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀)
    (hs : SysH N h g s) (hg : 0 ≤ g) (hgL : 0 ≤ gL) (hsum : g / 5 + gL ≤ gM) {F : s.Om → FF M N} {cD : ℝ} (hcD0 : 0 ≤ cD) (hcD1 : 70000 * cD ≤ 1) (hcD2 : cD ≤ k.c₂) (hx : p.x₀ * 5 ^ (N - h) ≤ cD)
    (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F cD) {cE : ℝ} (hcE : cE ≤ k.c₂) {T ρ τ₁ : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hTc : T * (2100 * cD) ≤ τ₁) (hρ1 : 12 * 3 ^ 9 * ρ ≤ τ₁)
    (hτ : k.Cm * (2 * τ₁) ≤ cE) (hτ2 : 2 * τ₁ ≤ k.c₂) (hg1 : g ≤ 1) :
    ∃ G : (SS3 s hh gL hgL).Om → FF M N, (∀ ω, dspt p h (F (fstO ω)) (tv T ω) (lv (2 * ρ / p.ek h) ω) = G ω) ∧
      (∀ ω, Crit p.K (h + 1) p.x₀ (G ω) (dZt p h (F (fstO ω)) (tv T ω) (lv (2 * ρ / p.ek h) ω)) (dZt' p h (F (fstO ω)) (tv T ω) (lv (2 * ρ / p.ek h) ω)) (dBt p h (F (fstO ω)) (tv T ω) (lv (2 * ρ / p.ek h) ω))) ∧
      FBd N (h + 1) (SS3 s hh gL hgL) G cE := by
  have hh' : h + 1 ≤ N := hh
  have hgL1 : gL ≤ 1 := by linarith
  have hτ0 : 0 ≤ τ₁ := le_trans (by positivity) hρ1
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ cD := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hx
  have hF' : ∀ ω, p.CritF (h + 1) (F ω) := fun ω => (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ (hF ω)).2.2 (h + 1) (Nat.le_succ h) hh
  have h1 := (dbd_t (gL := gL) p hs hg hg1 hh he hx0 hgL hgL1 hcD0 (by have a1 := k.lam_le₂ hcD2; have a2 := mul_nonneg lamHi_pos.le hcD0; linarith) hxx hF' (MiP.FBd.mono' (TaP.fbd_up hcD0 hh hFb) (by linarith)) hT hρ hTc hρ1).1
  obtain ⟨G, g1, g2, -⟩ := (f1 M N (h + 1) hd hh' p.K p.x₀ hx0 (hxx.trans hcD2)).1 _ (ss3_H hs hh hgL hsum) _ _ _ (2 * τ₁) (by linarith) hτ2 h1
  refine ⟨G, fun ω => ?_, g1, MiP.FBd.mono' g2 hτ⟩
  unfold dspt
  rw [hc₀]
  exact TaP.solv_eq f1 hd hh' p.K hx0 (hxx.trans hcD2) (g1 ω) (MiP.FBd.mono' (TaP.fbd_pt g2 ω) (hτ.trans (hcE.trans k.c₂_le)))

/-- the values of the discs. -/
theorem hpt (hh : h < N) (hgL : 0 ≤ gL) {R T : ℝ} (hR : 0 < R) (y : Lb (side M h) ⊕ Unit → ℂ) (hy : ∀ i, ‖y i‖ ≤ R) (ω : s.Om) :
    ∃ ω' : (SS3 s hh gL hgL).Om, fstO ω' = ω ∧ lv R ω' = (fun u => y (Sum.inl u)) ∧ tv T ω' = ((T / R : ℝ) : ℂ) * y (Sum.inr ()) := by
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨pairO (s' := (wT (TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL)).discs) ω fun i : Lb (side M h) ⊕ Unit => (⟨y i / R, by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]; exact (div_le_one hR).2 (hy i)⟩ : Disc), rfl, funext fun u => ?_, ?_⟩
  · show (R : ℂ) * (y (Sum.inl u) / R) = y (Sum.inl u)
    field_simp
  · show (T : ℂ) * (y (Sum.inr ()) / R) = _
    push_cast; field_simp

theorem lin_inl {n : ℕ} [NeZero n] : Differentiable ℂ (fun (y : Lb n ⊕ Unit → ℂ) (u : Lb n) => y (Sum.inl u)) := differentiable_pi.2 fun u => differentiable_apply (Sum.inl u)
theorem lin_dZ {n : ℕ} [NeZero n] (ε : ℝ) (x : Si (5 * n)) : Differentiable ℂ fun y : Lb n ⊕ Unit → ℂ => dsZ ε (fun u => y (Sum.inl u)) x :=
  (VaP.lin_diff (VaP.dZ ε x)).comp (f := fun (y : Lb n ⊕ Unit → ℂ) (u : Lb n) => y (Sum.inl u)) lin_inl
theorem lin_dZ' {n : ℕ} [NeZero n] (ε : ℝ) (x : Si (5 * n)) : Differentiable ℂ fun y : Lb n ⊕ Unit → ℂ => dsZ' ε (fun u => y (Sum.inl u)) x :=
  (VaP.lin_diff (VaP.dZ' ε x)).comp (f := fun (y : Lb n ⊕ Unit → ℂ) (u : Lb n) => y (Sum.inl u)) lin_inl
theorem lin_dB {n : ℕ} [NeZero n] (ε : ℝ) (b : Bo (5 * n)) : Differentiable ℂ fun y : Lb n ⊕ Unit → ℂ => dsB ε (fun u => y (Sum.inl u)) b :=
  (VaP.lin_diff (VaP.dB ε b)).comp (f := fun (y : Lb n ⊕ Unit → ℂ) (u : Lb n) => y (Sum.inl u)) lin_inl

set_option maxHeartbeats 4000000 in
/-- **the power series of the exponent at one cube**, in the labels and in `t`. -/
theorem tayT (p : Par M N) (hc₀ : p.c₀ = k.c₀) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (f1 : MinF1 p.δ p.Mc gM k) (ho : MinHol p.δ p.Mc k) (hd : 2 * k.M₁ ∣ M) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀)
    (hs : SysH N h g s) (hg : 0 ≤ g) (hgL : 0 ≤ gL) (hsum : g / 5 + gL ≤ gM) {F : s.Om → FF M N} {cD : ℝ} (hcD0 : 0 ≤ cD) (hcD1 : 70000 * cD ≤ 1) (hcD2 : cD ≤ k.c₂) (hx : p.x₀ * 5 ^ (N - h) ≤ cD)
    (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F cD) {cE CE : ℝ} (hcE : cE ≤ k.c₂) (hL : Loc p gM cE (h + 1) (fun q F => mE (h + 1) p.x₀ F q) (CE * (1 / 5 : ℝ) ^ (N - (h + 1))))
    {T ρ τ₁ : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hTc : T * (2100 * cD) ≤ τ₁) (hρ1 : 12 * 3 ^ 9 * ρ ≤ τ₁)
    (hτ : k.Cm * (2 * τ₁) ≤ cE) (hτ2 : 2 * τ₁ ≤ k.c₂) (hτ3 : 6000 * τ₁ ≤ 1) (hg1 : g ≤ 1) (q : Si (side M (h + 1))) :
    ∃ c : (Lb (side M h) ⊕ Unit → ℕ) → s.Om → ℂ, (∀ x, prj N (h + 1) x = q → ∀ α, s.NB x (c α) (2 ^ (univ.filter fun u => α u ≠ 0).card * ((CE + 5) / p.ek h ^ 2) /
        ((ρ / p.ek h) ^ (∑ u, α u) * (wT (TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL)).wt x (univ.filter fun u => α u ≠ 0)))) ∧
      ∀ y : Lb (side M h) ⊕ Unit → ℂ, (∀ u, ‖y u‖ < ρ / p.ek h) → ∀ ω, HasSum (fun α => c α ω * ∏ u, y u ^ α u)
        (ff p h (F ω) (((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * y (Sum.inr ())) (fun u => y (Sum.inl u)) q) := by
  have hh' : h + 1 ≤ N := hh
  have hek := ek_pos p h he
  have hτ0 : 0 ≤ τ₁ := le_trans (by positivity) hρ1
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ cD := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hx
  have hxk := hxx.trans hcD2
  have hgL1 : gL ≤ 1 := by linarith
  have hF' : ∀ ω, p.CritF (h + 1) (F ω) := fun ω => (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ (hF ω)).2.2 (h + 1) (Nat.le_succ h) hh
  obtain ⟨hD1, hD2⟩ := dbd_t (gL := gL) p hs hg hg1 hh he hx0 hgL hgL1 hcD0 (by have a1 := k.lam_le₂ hcD2; have a2 := mul_nonneg lamHi_pos.le hcD0; linarith) hxx hF' (MiP.FBd.mono' (TaP.fbd_up hcD0 hh hFb) (by linarith)) hT hρ hTc hρ1
  obtain ⟨G, g1, g2, g3⟩ := famT (gL := gL) p hc₀ hgM1 f1 hd hh he hx0 hs hg hgL hsum hcD0 hcD1 hcD2 hx hF hFb hcE hT hρ hTc hρ1 hτ hτ2 hg1
  have hS := ss3_H (s := s) hs hh hgL hsum
  set w := wT (TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL) with hw
  have hR : 0 < 2 * ρ / p.ek h := by positivity
  set R : ℝ := 2 * ρ / p.ek h with hRd
  have hCr : ∀ ω, p.CritF (h + 1) (G ω) := fun ω => (datEq _ _ M N (h + 1) hh' p.K p.x₀ _ _ _ _ (g2 ω)).2.2 (h + 1) le_rfl hh'
  set l : ℝ := (1 / 5 : ℝ) ^ (N - (h + 1)) with hl
  have hl0 : 0 < l := by positivity
  have hl5 : (5 : ℝ) ^ (N - (h + 1)) * l = 1 := by rw [hl, ← mul_pow]; norm_num
  have hNh : N - h = (N - (h + 1)) + 1 := by omega
  -- the value at the discs of radius `R`
  have hbd : ∀ x, prj N (h + 1) x = q → (s.prod w.discs).NB x (fun ω => ff p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω) q) ((CE + 5) / p.ek h ^ 2) := fun x hxq => by
    have e1 : (s.prod w.discs).NB x (fun ω => mE (h + 1) p.x₀ (dspt p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω)) q) (CE * l) := by
      refine (hL.bd _ hS G hCr g3 x).congr fun ω => ?_
      rw [g1 ω, hxq]
    have e2 : (s.prod w.discs).NB x (fun ω => if off (n := side M h) q = 0 then kerE N h (tv (s := s) (hh := hh) (hgL := hgL) T ω • (F (fstO ω)).α) (dZt p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω))
        (dZt' p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω)) (fun z => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat h p.x₀ z) (fun z => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat' h p.x₀ z) (bl (n := side M h) q) else 0) (5 * l) := by
      by_cases ho : off (n := side M h) q = 0
      · simp only [ite_eq_left ho]
        set z := bl (n := side M h) q with hz
        have hxz : prj N h x = z := by rw [MiP.prj_lt hh, hxq]; rfl
        have hmv : ∀ (x' : Si (side M N)) {f : (s.prod w.discs).Om → ℂ} {B : ℝ}, prj N h x' = z → (s.prod w.discs).NB x' f B → (s.prod w.discs).NB x f (3 ^ 5 * B) := fun x' f B hx' hf => by
          refine MiP.mv hS hgM.le hgM1 5 ?_ hf
          have h2 := MiP.dT_fib hh.le (x := x) (x' := x') (hx'.trans hxz.symm)
          rw [hNh, pow_succ] at h2; omega
        have hq5 : 24 * (3 ^ 5 * (τ₁ * l)) * 5 ^ (N - (h + 1)) ≤ 1 := by
          calc _ = 5832 * τ₁ * (5 ^ (N - (h + 1)) * l) := by ring
            _ ≤ 1 := by rw [hl5]; linarith
        have c1 : ∀ e : Bo (side M (h + 1)), MiP.bls h e.1 = z → (s.prod w.discs).NB x (fun ω => Qb N (h + 1) (tv (s := s) (hh := hh) (hgL := hgL) T ω • (F (fstO ω)).α) e) (3 ^ 5 * (τ₁ * l)) := fun e hez => by
          obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hh' e.1
          have h2 := hD2.a_le x' e.2
          rw [hx'] at h2
          exact (hmv x' (by rw [MiP.prj_lt hh, hx']; exact hez) h2).congr fun ω => Qb_smul hh' _ _ _
        have c2 : ∀ t : Offs, (s.prod w.discs).NB x (fun ω => dZt p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω) (pt (n := side M h) z t)) (3 ^ 5 * (2 * τ₁ * l)) := fun t => by
          obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hh' (pt (n := side M h) z t)
          have h2 := hD1.ζ_le x'
          rw [hx'] at h2
          exact hmv x' (by rw [MiP.prj_lt hh, hx']; exact AvP.bl_pt (n := side M h) z t) h2
        have c2' : ∀ t : Offs, (s.prod w.discs).NB x (fun ω => dZt' p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω) (pt (n := side M h) z t)) (3 ^ 5 * (2 * τ₁ * l)) := fun t => by
          obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hh' (pt (n := side M h) z t)
          have h2 := hD1.ζ'_le x'
          rw [hx'] at h2
          exact hmv x' (by rw [MiP.prj_lt hh, hx']; exact AvP.bl_pt (n := side M h) z t) h2
        have h3 := dbd_of hs hg hg1 hh.le p.K hcD0 (by have a1 := k.lam_le₂ hcD2; have a2 := mul_nonneg lamHi_pos.le hcD0; linarith) hx0 hx hF hFb
        have e4 : T * (2100 * cD * (1 / 5 : ℝ) ^ (N - h)) ≤ τ₁ * l := by
          have : (1 / 5 : ℝ) ^ (N - h) ≤ l := by rw [hNh, pow_succ]; linarith
          calc _ = T * (2100 * cD) * (1 / 5 : ℝ) ^ (N - h) := by ring
            _ ≤ τ₁ * l := mul_le_mul hTc this (by positivity) hτ0
        have c3 : (s.prod w.discs).NB x (fun ω => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat h p.x₀ z) (τ₁ * l) := by
          have h2 := h3.ζ_le x
          rw [hxz] at h2
          exact ((tv_NB (s := s) (hh := hh) (hgL := hgL) hT x).mul (NeP.fst_NB h2)).mono e4
        have c3' : (s.prod w.discs).NB x (fun ω => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat' h p.x₀ z) (τ₁ * l) := by
          have h2 := h3.ζ'_le x
          rw [hxz] at h2
          exact ((tv_NB (s := s) (hh := hh) (hgL := hgL) hT x).mul (NeP.fst_NB h2)).mono e4
        have hq6 : 5 ^ (N - (h + 1)) * (24 * (3 ^ 5 * (τ₁ * l))) ≤ 1 := by linarith
        have hq7 : 0 ≤ 3 ^ 5 * (τ₁ * l) := by positivity
        have r1 := rsd_NB (S := s.prod w.discs) (h := h) (ζ := fun ω z => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat h p.x₀ z) hq7 c1 hq6 c2 c3
        have r2 := rsd_NB (S := s.prod w.discs) (h := h) (α := fun ω => -(tv (s := s) (hh := hh) (hgL := hgL) T ω • (F (fstO ω)).α)) (ζ := fun ω z => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat' h p.x₀ z) hq7
          (fun e hez => (c1 e hez).neg.congr fun ω => by rw [AlP.Qb_neg hh']; rfl) hq6 c2' c3'
        have h6 : τ₁ * l + 3 * (3 ^ 5 * (2 * τ₁ * l)) ≤ l := by nlinarith
        have h7 := ((r1.mono h6).mul (r2.mono h6)).const_mul ((5 : ℂ) ^ (N - h))
        refine h7.mono (le_of_eq ?_)
        rw [norm_pow, hNh, pow_succ]
        have : ‖(5 : ℂ)‖ = 5 := by norm_num
        rw [this]
        calc _ = 5 * l * (5 ^ (N - (h + 1)) * l) := by ring
          _ = _ := by rw [hl5, mul_one]
      · simp only [ite_eq_right ho]
        exact (Sys.NB.const x (0 : ℂ)).mono (by rw [norm_zero]; positivity)
    refine ((e1.add e2).const_mul ((p.e₀ ^ 2)⁻¹ : ℝ)).mono (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := ek_inv p h
    calc _ = ((p.e₀ ^ 2)⁻¹ * l) * (CE + 5) := by ring
      _ = _ := by rw [this]; ring
  -- holomorphy
  have hhol : ∀ ω, DifferentiableOn ℂ (fun y : Lb (side M h) ⊕ Unit → ℂ => ff p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (fun u => y (Sum.inl u)) q) (Metric.ball 0 R) := fun ω => by
    have dt : Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => ((T / R : ℝ) : ℂ) * y (Sum.inr ()) := (differentiable_apply (Sum.inr ())).const_mul _
    have d1 : ∀ x, Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => dZt p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (fun u => y (Sum.inl u)) x := fun x => (dt.mul_const _).add (lin_dZ (n := side M h) _ x)
    have d2 : ∀ x, Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => dZt' p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (fun u => y (Sum.inl u)) x := fun x => (dt.mul_const _).add (lin_dZ' (n := side M h) _ x)
    have d3 : ∀ b, Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => dBt p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (fun u => y (Sum.inl u)) b := fun b => (dt.mul_const _).add (lin_dB (n := side M h) _ b)
    refine DifferentiableOn.const_mul (DifferentiableOn.add ?_ ?_) _
    · let L := Lb (side M h) ⊕ Unit
      let e := Fintype.equivFin L
      let A : (Fin (Fintype.card L) → ℂ) →ₗ[ℂ] (L → ℂ) := LinearMap.funLeft ℂ ℂ e
      let A' : (L → ℂ) →ₗ[ℂ] (Fin (Fintype.card L) → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
      have hAd : Differentiable ℂ A := (LinearMap.toContinuousLinearMap A).differentiable
      have hAd' : Differentiable ℂ A' := (LinearMap.toContinuousLinearMap A').differentiable
      have hAA : ∀ v, A (A' v) = v := fun v => funext fun u => by
        show v (e.symm (e u)) = v u
        rw [e.symm_apply_apply]
      let Φ : (L → ℂ) → FF M N := fun y => dspt p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (fun u => y (Sum.inl u))
      let U : Set (Fin (Fintype.card L) → ℂ) := A ⁻¹' Metric.ball 0 R
      have hU : IsOpen U := Metric.isOpen_ball.preimage hAd.continuous
      have h1 : ∀ z ∈ U, Crit p.K (h + 1) p.x₀ (Φ (A z)) (dZt p h (F ω) (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) (fun u => A z (Sum.inl u))) (dZt' p h (F ω) (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) (fun u => A z (Sum.inl u)))
          (dBt p h (F ω) (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) (fun u => A z (Sum.inl u))) ∧ p.CritF (h + 1) (Φ (A z)) ∧ FBd N (h + 1) (SysPt _) (fun _ => Φ (A z)) cE := fun z hz => by
        have hz' : ∀ u, ‖A z u‖ ≤ R := fun u => (norm_le_pi_norm (A z) u).trans (mem_ball_zero_iff.1 hz).le
        obtain ⟨ω', a1, a2, a3⟩ := hpt (s := s) (T := T) hh hgL hR (A z) hz' ω
        have a4 := g1 ω'
        have a5 := g2 ω'
        rw [a1, a2, a3] at a4 a5
        have a6 : Φ (A z) = G ω' := a4
        rw [a6]
        exact ⟨a5, hCr ω', TaP.fbd_pt g3 ω'⟩
      have h2 := ho M N (h + 1) hd hh' p.K p.x₀ hx0 hxk _ U (fun z => Φ (A z)) _ _ _ hU (fun z hz => ⟨(h1 z hz).1, MiP.FBd.mono' (h1 z hz).2.2 (by
          have := k.small.1; have := k.Cm_le; have := k.c₂_pos; have := k.c₀_pos; nlinarith)⟩)
        (fun y => ⟨((d1 y).comp hAd).differentiableOn, ((d2 y).comp hAd).differentiableOn⟩) (fun b => ((d3 b).comp hAd).differentiableOn)
      have h3 := hL.hol _ U (fun z => Φ (A z)) hU (fun z hz => (h1 z hz).2) h2.1 h2.2 q
      have h4 := h3.comp (s := Metric.ball 0 R) hAd'.differentiableOn fun v hv => by
        show A (A' v) ∈ Metric.ball 0 R
        rwa [hAA]
      refine h4.congr fun v _ => ?_
      show mE (h + 1) p.x₀ (Φ v) q = mE (h + 1) p.x₀ (Φ (A (A' v))) q
      rw [hAA]
    · by_cases ho : off (n := side M h) q = 0
      · simp only [ite_eq_left ho]
        have d4 : Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => (((T / R : ℝ) : ℂ) * y (Sum.inr ())) • (F ω).α := differentiable_pi.2 fun b => dt.mul_const _
        exact (kerE_diff hh d4 d1 d2 (fun x => dt.mul_const _) (fun x => dt.mul_const _) _).differentiableOn
      · simp only [ite_eq_right ho]
        exact differentiableOn_const _
  -- the discs of half the radius
  have hR2 : R / 2 = ρ / p.ek h := by rw [hRd]; ring
  have hbd2 : ∀ x, prj N (h + 1) x = q → (s.prod w.discs).NB x (fun ω => (fun (y : Lb (side M h) ⊕ Unit → ℂ) ω => ff p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (fun u => y (Sum.inl u)) q) (discV w (R / 2) ω) (fstO ω)) ((CE + 5) / p.ek h ^ 2) := fun x hxq => by
    refine (TaP.NB_sub (hbd x hxq) fun i => match i with
      | Sum.inl i => fun t => t
      | Sum.inr u => fun t => (⟨(show Disc from t).1 / 2, by
          have := (show Disc from t).2
          rw [norm_div]; have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]; linarith⟩ : Disc)).congr fun ω => ?_
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    show ff p h (F (fstO ω)) (((T / R : ℝ) : ℂ) * (((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω (Sum.inr ())).1)) (fun u => ((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω (Sum.inl u)).1) q =
      ff p h (F (fstO ω)) ((T : ℂ) * ((show Disc from sndO ω (Sum.inr ())).1 / 2)) (fun u => (R : ℂ) * ((show Disc from sndO ω (Sum.inl u)).1 / 2)) q
    congr 1
    · push_cast; field_simp
    · funext u; push_cast; ring
  obtain ⟨x₁, hx₁⟩ := MiP.fib_ne (M := M) hh' q
  obtain ⟨c, -, hcb, hcs⟩ := TaP.taylorNBx s w R (R / 2) _ (by linarith) (by linarith) (fun y ω => ff p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (fun u => y (Sum.inl u)) q) hhol x₁ (hbd2 x₁ hx₁)
  rw [hR2] at hcs
  refine ⟨c, fun x hxq α => ?_, hcs⟩
  have h9 := hcb x (hbd2 x hxq) α
  rwa [hR2] at h9

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)

/-! ## Part 6: from the series in the labels and `t` to the series in the labels at `t = 1` and `t = 0` -/

section split

variable {L : Type} [Fintype L]

/-- the exponents of the labels and the exponent of `t`. -/
def eE (L : Type) : (L → ℕ) × ℕ ≃ (L ⊕ Unit → ℕ) where
  toFun a := Sum.elim a.1 fun _ => a.2
  invFun β := (fun u => β (Sum.inl u), β (Sum.inr ()))
  left_inv _ := rfl
  right_inv β := by funext i; rcases i with i | i <;> rfl

theorem eE_inl (α : L → ℕ) (m : ℕ) (u : L) : eE L (α, m) (Sum.inl u) = α u := rfl
theorem eE_inr (α : L → ℕ) (m : ℕ) (u : Unit) : eE L (α, m) (Sum.inr u) = m := rfl

theorem eE_sum (α : L → ℕ) (m : ℕ) : ∑ i, eE L (α, m) i = ∑ u, α u + m := by
  rw [Fintype.sum_sum_type]
  simp only [eE_inl, eE_inr, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
theorem eE_lft (α : L → ℕ) (m : ℕ) : lft (univ.filter fun i => eE L (α, m) i ≠ 0) = univ.filter fun u => α u ≠ 0 := by
  ext u
  simp only [lft, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl
theorem eE_card (α : L → ℕ) (m : ℕ) : (univ.filter fun i => eE L (α, m) i ≠ 0).card ≤ (univ.filter fun u => α u ≠ 0).card + 1 := by
  have h1 : (univ.filter fun i => eE L (α, m) i ≠ 0) ⊆ (univ.filter fun u => α u ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr ()} := by
    intro i hi
    rcases i with u | u
    · refine Finset.mem_union_left _ (Finset.mem_map_of_mem _ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · exact Finset.mem_union_right _ (Finset.mem_singleton.2 rfl)
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_map, Finset.card_singleton]

/-- the coefficients for one value of `t`. -/
def cT {Ω : Type} (c : (L ⊕ Unit → ℕ) → Ω → ℂ) (r : ℂ) (α : L → ℕ) (ω : Ω) : ℂ := ∑' m : ℕ, c (eE L (α, m)) ω * r ^ m

theorem cT_sum {c : (L ⊕ Unit → ℕ) → ℂ} {v : L → ℂ} {r a : ℂ} (h : HasSum (fun α => c α * ∏ u, (Sum.elim v (fun _ => r) : L ⊕ Unit → ℂ) u ^ α u) a) :
    HasSum (fun α : L → ℕ => (∑' m : ℕ, c (eE L (α, m)) * r ^ m) * ∏ u, v u ^ α u) a := by
  have h1 := (Equiv.hasSum_iff (eE L)).2 h
  have e : ∀ (α : L → ℕ) (m : ℕ), ∏ u, (Sum.elim v (fun _ => r) : L ⊕ Unit → ℂ) u ^ eE L (α, m) u = (∏ u, v u ^ α u) * r ^ m := fun α m => by
    rw [Fintype.prod_sum_type]
    simp only [eE_inl, eE_inr, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one]
  refine (h1.prod_fiberwise fun α => (h1.summable.prod_factor α).hasSum).congr_fun fun α => ?_
  show _ = ∑' m : ℕ, c (eE L (α, m)) * ∏ u, (Sum.elim v (fun _ => r) : L ⊕ Unit → ℂ) u ^ eE L (α, m) u
  rw [← tsum_mul_right]
  refine tsum_congr fun m => ?_
  rw [e]; ring

theorem cT_zero {Ω : Type} (c : (L ⊕ Unit → ℕ) → Ω → ℂ) (α : L → ℕ) (ω : Ω) : cT c 0 α ω = c (eE L (α, 0)) ω := by
  unfold cT
  rw [tsum_eq_single 0 fun m hm => by rw [zero_pow hm, mul_zero], pow_zero, mul_one]

/-- the norms of the coefficients at one value of `t`, and of the difference to the value at `t = 0`. -/
theorem cT_NB {Q : Type} {s : Sys Q} {q : Q} {c : (L ⊕ Unit → ℕ) → s.Om → ℂ} {α : L → ℕ} {K θ : ℝ} {r : ℂ} (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (H : ∀ m : ℕ, s.NB q (fun ω => c (eE L (α, m)) ω * r ^ m) (K * θ ^ m)) :
    s.NB q (cT c r α) (2 * K) ∧ s.NB q (fun ω => cT c r α ω - cT c 0 α ω) (2 * K * θ) := by
  have hg : Summable fun m : ℕ => θ ^ m := summable_geometric_of_lt_one hθ (by linarith)
  have hs : ∑' m : ℕ, θ ^ m ≤ 2 := by
    rw [tsum_geometric_of_lt_one hθ (by linarith)]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  constructor
  · refine (Sys.NB.tsum H (hg.mul_left K)).mono ?_
    rw [tsum_mul_left]; nlinarith
  · have h1 := Sys.NB.tsum (s := s) (q := q) (F := fun m ω => c (eE L (α, m + 1)) ω * r ^ (m + 1)) (B := fun m => K * θ * θ ^ m) (fun m => (H (m + 1)).mono (le_of_eq (by ring))) (hg.mul_left (K * θ))
    refine (h1.congr fun ω => ?_).mono ?_
    · have h2 : Summable fun m : ℕ => c (eE L (α, m)) ω * r ^ m := Summable.of_norm_bounded (hg.mul_left K) fun m => (H m).norm_le ω
      rw [cT_zero]
      unfold cT
      rw [h2.tsum_eq_zero_add, pow_zero, mul_one]; ring
    · rw [tsum_mul_left]
      have : 0 ≤ K * θ := by positivity
      nlinarith

end split

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {s : Sys (Si (side M N))} {g gM gL : ℝ} {k : MinC}

/-- **the coefficients of the exponent**: around the family (`cE`) and around zero (`c₀`), with their difference. -/
theorem coefE (p : Par M N) (hc₀ : p.c₀ = k.c₀) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (f1 : MinF1 p.δ p.Mc gM k) (ho : MinHol p.δ p.Mc k) (hd : 2 * k.M₁ ∣ M) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀)
    (hs : SysH N h g s) (hg : 0 ≤ g) (hgL : 0 ≤ gL) (hsum : g / 5 + gL ≤ gM) {F : s.Om → FF M N} {cD : ℝ} (hcD0 : 0 ≤ cD) (hcD1 : 70000 * cD ≤ 1) (hcD2 : cD ≤ k.c₂) (hx : p.x₀ * 5 ^ (N - h) ≤ cD)
    (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F cD) {cE CE : ℝ} (hcE : cE ≤ k.c₂) (hCE : 0 ≤ CE) (hL : Loc p gM cE (h + 1) (fun q F => mE (h + 1) p.x₀ F q) (CE * (1 / 5 : ℝ) ^ (N - (h + 1))))
    {T ρ τ₁ : ℝ} (hT : 4 ≤ T) (hρ : 0 < ρ) (hTc : T * (2100 * cD) ≤ τ₁) (hρ1 : 12 * 3 ^ 9 * ρ ≤ τ₁)
    (hτ : k.Cm * (2 * τ₁) ≤ cE) (hτ2 : 2 * τ₁ ≤ k.c₂) (hτ3 : 6000 * τ₁ ≤ 1) (hg1 : g ≤ 1) :
    ∃ cE' c₀ : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ,
      (∀ x α, s.NB x (cE' (prj N (h + 1) x) α) (4 * ((CE + 5) / p.ek h ^ 2) * 54 ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
      (∀ x α, s.NB x (fun ω => cE' (prj N (h + 1) x) α ω - c₀ (prj N (h + 1) x) α ω) (4 * ((CE + 5) / p.ek h ^ 2) * 54 ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)) * (2 / T))) ∧
      ∀ (v : Lb (side M h) → ℂ), (∀ u, ‖v u‖ < ρ / p.ek h) → ∀ q ω, HasSum (fun α : Lb (side M h) → ℕ => cE' q α ω * ∏ u, v u ^ α u) (ff p h (F ω) 1 v q) ∧
        HasSum (fun α : Lb (side M h) → ℕ => c₀ q α ω * ∏ u, v u ^ α u) (ff p h (F ω) 0 v q) := by
  have hek := ek_pos p h he
  have hT0 : 0 < T := by linarith
  choose c hcb hcs using fun q => tayT (gL := gL) p hc₀ hgM hgM1 f1 ho hd hh he hx0 hs hg hgL hsum hcD0 hcD1 hcD2 hx hF hFb hcE hL hT0.le hρ hTc hρ1 hτ hτ2 hτ3 hg1 q
  have hrr : 0 < ρ / p.ek h := by positivity
  set r : ℂ := ((2 * ρ / p.ek h / T : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = (ρ / p.ek h) * (2 / T) := by rw [hr, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
  have key : ∀ x α, s.NB x (cT (c (prj N (h + 1) x)) r α) (2 * (2 * ((CE + 5) / p.ek h ^ 2) * 54 ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
      s.NB x (fun ω => cT (c (prj N (h + 1) x)) r α ω - cT (c (prj N (h + 1) x)) 0 α ω) (2 * (2 * ((CE + 5) / p.ek h ^ 2) * 54 ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ))) * (2 / T)) := fun x α => by
    refine cT_NB (by positivity) (by positivity) (by rw [div_le_iff₀ hT0]; linarith) fun m => ?_
    have h1 := (hcb (prj N (h + 1) x) x rfl (eE _ (α, m))).const_mul (r ^ m)
    refine (h1.congr fun ω => mul_comm _ _).mono ?_
    rw [eE_sum, norm_pow, hrn]
    set S : Finset (Lb (side M h)) := univ.filter fun u => α u ≠ 0 with hS
    set W := TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL with hW
    have e1 : (wT W).wt x (univ.filter fun u => eE _ (α, m) u ≠ 0) = W.wt x S := by
      show W.wt x (lft _) = _
      rw [eE_lft]
    rw [e1]
    have hW0 : 0 < W.wt x S := zero_lt_one.trans_le (W.one_le x S)
    have hlow : Real.exp (gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) ≤ 27 ^ S.card * W.wt x S := TaP.lbW_low (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL (by linarith) x S
    have hinv : (W.wt x S)⁻¹ ≤ 27 ^ S.card * Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hW0 (Real.exp_pos _), one_mul]
      exact hlow
    have h2 : (2 : ℝ) ^ (univ.filter fun u => eE _ (α, m) u ≠ 0).card ≤ 2 ^ (S.card + 1) := pow_le_pow_right₀ (by norm_num) (eE_card α m)
    have h3 : (p.ek h / ρ) = (ρ / p.ek h)⁻¹ := (inv_div _ _).symm
    set A : ℝ := (CE + 5) / p.ek h ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    set b : ℝ := ρ / p.ek h with hb
    rw [h3]
    calc (b * (2 / T)) ^ m * (2 ^ (univ.filter fun u => eE _ (α, m) u ≠ 0).card * A / (b ^ (∑ u, α u + m) * W.wt x S))
        = 2 ^ (univ.filter fun u => eE _ (α, m) u ≠ 0).card * (A * (b⁻¹) ^ (∑ u, α u) * (2 / T) ^ m) * (W.wt x S)⁻¹ := by rw [mul_pow, pow_add, inv_pow]; field_simp
      _ ≤ 2 ^ (S.card + 1) * (A * (b⁻¹) ^ (∑ u, α u) * (2 / T) ^ m) * (27 ^ S.card * Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hinv (by positivity) (by positivity)
      _ = _ := by rw [show (54 : ℝ) = 2 * 27 by norm_num, mul_pow, pow_succ]; ring
  refine ⟨fun q => cT (c q) r, fun q => cT (c q) 0, fun x α => ((key x α).1).mono (le_of_eq (by ring)), fun x α => ((key x α).2).mono (le_of_eq (by ring)), fun v hv q ω => ⟨?_, ?_⟩⟩
  · have h1 := hcs q (Sum.elim v fun _ => r) (fun i => by
      rcases i with u | u
      · exact hv u
      · show ‖r‖ < _
        rw [hrn]
        have : 2 / T < 1 := by rw [div_lt_one hT0]; linarith
        nlinarith) ω
    have e1 : ((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * (Sum.elim v (fun _ => r) : Lb (side M h) ⊕ Unit → ℂ) (Sum.inr ()) = 1 := by
      show ((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * r = 1
      rw [hr, ← Complex.ofReal_mul]
      have : T / (2 * ρ / p.ek h) * (2 * ρ / p.ek h / T) = 1 := by field_simp
      rw [this, Complex.ofReal_one]
    rw [e1] at h1
    exact cT_sum (c := fun α => c q α ω) h1
  · have h1 := hcs q (Sum.elim v fun _ => 0) (fun i => by
      rcases i with u | u
      · exact hv u
      · show ‖(0 : ℂ)‖ < _
        rw [norm_zero]; exact hrr) ω
    have e1 : ((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * (Sum.elim v (fun _ => (0 : ℂ)) : Lb (side M h) ⊕ Unit → ℂ) (Sum.inr ()) = 0 := mul_zero _
    rw [e1] at h1
    exact cT_sum (c := fun α => c q α ω) h1

/-! ## Part 7: the displaced configurations for labels in a window -/

/-- the displaced configuration, for labels of size `a / e`. -/
theorem dspW {gM : ℝ} (hgM : 0 ≤ gM) (p : Par M N) (hc₀ : p.c₀ = k.c₀) (f1 : MinF1 p.δ p.Mc gM k) (f3 : MinF3 p.δ p.Mc gM k) (hd : 2 * k.M₁ ∣ M) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀)
    {F : FF M N} {cD : ℝ} (hcD0 : 0 ≤ cD) (hcD2 : cD ≤ k.c₂) (hx : p.x₀ * 5 ^ (N - h) ≤ cD) (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) {a : ℝ} (ha : 0 ≤ a) (ha1 : 12 * k.Cm * a ≤ cD) (ha2 : 6 * a ≤ k.c₁)
    (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ ≤ a / p.ek h) :
    Crit p.K (h + 1) p.x₀ (p.dsp h F v) (dZt p h F 1 v) (dZt' p h F 1 v) (dBt p h F 1 v) ∧ FBd N (h + 1) (SysPt _) (fun _ => p.dsp h F v) cD ∧ (F.Real → (∀ u, (v u).im = 0) → (p.dsp h F v).Real) := by
  have hh' : h + 1 ≤ N := hh
  have hek := ek_pos p h he
  have hε := VaP.ep_pos p h he
  have hk0 := k.c₀_pos
  have hkc : k.c₂ ≤ k.c₀ / 25 := le_trans (by have := k.Cm_le; have := k.c₂_pos; nlinarith) k.small.1
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂ := ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hx).trans hcD2
  have hF' : p.CritF (h + 1) F := (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ hF).2.2 (h + 1) (Nat.le_succ h) hh
  have hFb' := TaP.fbd_up hcD0 hh hFb
  have hn : ‖v‖ ≤ a / p.ek h := (pi_norm_le_iff_of_nonneg (by positivity)).2 hv
  have e5 : 6 * p.ep h * ‖v‖ ≤ 6 * a * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
    have h1 := TaP.ep_size (h := h) p he (a / 2)
    have h2 : p.ep h * (a / p.ek h) = a * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
      rw [show 2 * (a / 2) = a by ring] at h1; exact h1
    have h3 := mul_le_mul_of_nonneg_left hn hε.le
    rw [h2] at h3; linarith
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  obtain ⟨F', c1, c2, -, c4⟩ := ((f3 M N (h + 1) hd hh' p.K p.x₀ hx0 hxx (SysPt _) (VaP.sysH_pt _ hgM) (fun _ => F) (fun _ => F.dat (h + 1) p.x₀) (fun _ => F.dat' (h + 1) p.x₀) (fun _ => Qb N (h + 1) F.α)
      (fun _ => hF') (MiP.FBd.mono' hFb' (by linarith))).2) (fun _ => fun x => dsZ (n := side M h) (p.ep h) v x) (fun _ => fun x => dsZ' (n := side M h) (p.ep h) v x) (fun _ => fun b => dsB (n := side M h) (p.ep h) v b) (6 * a) (by positivity) ha2
      ⟨fun x => VaP.nb_pt _ _ _ fun _ => (VaP.dsZ_le hε.le v _).trans e5, fun x => VaP.nb_pt _ _ _ fun _ => (VaP.dsZ'_le hε.le v _).trans e5,
        fun x μ => VaP.nb_pt _ _ _ fun _ => (VaP.dsB_le hε.le v _).trans e5⟩
  have c5 := MiP.FBd.mono' (MiP.FBd.addCl hFb' c2) (by linarith : cD / 2 + k.Cm * (6 * a) ≤ cD)
  have e1 : p.dsp h F v = F' ω₀ := by
    unfold Par.dsp
    rw [hc₀]
    exact VaP.solv_eq f1 hd hh' p.K hx0 hxx (c1 ω₀) (MiP.FBd.mono' (TaP.fbd_pt c5 ω₀) (by linarith))
  have e2 : dZt p h F 1 v = fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) v x := by unfold dZt; simp only [one_mul]
  have e3 : dZt' p h F 1 v = fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) v x := by unfold dZt'; simp only [one_mul]
  have e4 : dBt p h F 1 v = fun b => Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) v b := by unfold dBt; simp only [one_mul]
  rw [e1, e2, e3, e4]
  refine ⟨c1 ω₀, TaP.fbd_pt c5 ω₀, fun hR hv' => c4 ω₀ hR ⟨fun x => ?_, fun b => ?_⟩⟩
  · show dsZ' (n := side M h) (p.ep h) v x = (starRingEnd ℂ) (dsZ (n := side M h) (p.ep h) v x)
    simp only [dsZ, dsZ', map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, VaP.conj_im (hv' _)]
    ring
  · show (dsB (n := side M h) (p.ep h) v b).im = 0
    unfold dsB
    rw [Complex.im_ofReal_mul, VaP.extB_im (n := side M h) _ (fun c => hv' _) b, mul_zero]

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {s : Sys (Si (side M N))} {g gM gL : ℝ} {k : MinC}

/-! ## Part 8: the exponent of the step as a sum over the cubes; the orders 1 and 2 -/

theorem stepOK_mono {δ Mc cD cD' : ℝ} {p : Par M N} {P₀ : ℝ} (H : p.StepOK δ Mc k cD h P₀) (hc : cD ≤ cD') : p.StepOK δ Mc k cD' h P₀ :=
  ⟨H.hδ, H.hMc, H.hc₀, H.e_pos, H.x_nonneg, H.x_le.trans hc, H.div, H.win⟩

/-- the exponent of the step is the sum of its parts at the cubes. -/
theorem actS_ff (p : Par M N) (hh : h < N) (W : Si (side M (h + 1)) → FF M N → ℂ) (F : FF M N) (v : Lb (side M h) → ℂ)
    (hc : Crit p.K (h + 1) p.x₀ (p.dsp h F v) (dZt p h F 1 v) (dZt' p h F 1 v) (dBt p h F 1 v)) :
    p.actS h W F v = ∑ q, ff p h F 1 v q + ∑ q, W q (p.dsp h F v) := by
  obtain ⟨d1, d2, _⟩ := datEq p.δ p.Mc M N (h + 1) hh p.K p.x₀ _ _ _ _ hc
  unfold Par.actS ff
  rw [EE_sum, dspt_one, d1, d2]
  simp only [one_smul, one_mul]

theorem ff_zero (p : Par M N) (hh : h < N) (F : FF M N) (v : Lb (side M h) → ℂ) (q : Si (side M (h + 1))) : ff p h F 0 v q = ff p h ⟨0, 0, 0⟩ 1 v q := by
  have h1 := VaP.dat_zero p (Nat.succ_le_of_lt hh)
  have h2 := VaP.dat_zero p hh.le
  have h3 : Qb N (h + 1) (⟨0, 0, 0⟩ : FF M N).α = 0 := VaP.Qb_zero (Nat.succ_le_of_lt hh)
  unfold ff
  rw [dspt_zero p hh, dspt_one]
  unfold dZt dZt'
  simp only [zero_mul, zero_smul, one_mul, one_smul, h1.1, h1.2, h2.1, h2.2, Pi.zero_apply]

/-- the terms of order 1 vanish in the sum over the cubes. -/
theorem ord1 (p : Par M N) (hh : h < N) {F : FF M N} {c : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ) → Crit p.K (h + 1) p.x₀ (p.dsp h F v) (dZt p h F 1 v) (dZt' p h F 1 v) (dBt p h F 1 v))
    (hs : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ) → ∀ q, HasSum (fun α => c q α * ∏ u, v u ^ α u) (ff p h F 1 v q))
    (hd : ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) F fun u => r * y u) 0 0) (u : Lb (side M h)) : ∑ q, c q (ex1 u) = 0 := by
  refine ray_one (C := fun α => ∑ q, c q α) (Φ := p.actS h (fun _ _ => 0) F) hρ (fun v hv => ?_) u (hd _)
  rw [actS_ff p hh _ F v (hc v hv), Finset.sum_const_zero, add_zero]
  refine (hasSum_sum fun q _ => hs v hv q).congr_fun fun α => ?_
  rw [Finset.sum_mul]

/-- the terms of order 2 at the zero configuration are the vacuum form. -/
theorem ord2 (p : Par M N) (hh : h < N) {c : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ) → Crit p.K (h + 1) p.x₀ (p.dsp h ⟨0, 0, 0⟩ v) (dZt p h ⟨0, 0, 0⟩ 1 v) (dZt' p h ⟨0, 0, 0⟩ 1 v) (dBt p h ⟨0, 0, 0⟩ 1 v))
    (hs : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ) → ∀ q, HasSum (fun α => c q α * ∏ u, v u ^ α u) (ff p h ⟨0, 0, 0⟩ 1 v q))
    (hd : ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ fun u => r * y u) 0 0)
    {H : Matrix (Lb (side M h)) (Lb (side M h)) ℝ} (hH : H.IsSymm)
    (hl : ∀ y : Lb (side M h) → ℂ, Filter.Tendsto (fun r : ℂ => (p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (fun u => r * y u) - p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ 0) / r ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds (1 / 2 * ∑ u, y u * ∑ u', (H u u' : ℂ) * y u'))) (u u' : Lb (side M h)) : (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, c q (ex2 u u') = (H u u' : ℂ) :=
  coef_two (C := fun α => ∑ q, c q α) (Φ := p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩) hρ (fun v hv => by
    rw [actS_ff p hh _ _ v (hc v hv), Finset.sum_const_zero, add_zero]
    refine (hasSum_sum fun q _ => hs v hv q).congr_fun fun α => ?_
    rw [Finset.sum_mul]) (ord1 p hh hρ hc hs hd) hH hl u u'

/-- a power series without its value at zero, summed over finitely many places; the terms of order 1 may be dropped if they cancel. -/
theorem ser_drop {Q L : Type} [Fintype Q] [Fintype L] {a b : Q → (L → ℕ) → ℂ} {A B : (L → ℂ) → Q → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (ha : ∀ v : L → ℂ, (∀ u, ‖v u‖ < ρ) → ∀ q, HasSum (fun α => a q α * ∏ u, v u ^ α u) (A v q))
    (hb : ∀ v : L → ℂ, (∀ u, ‖v u‖ < ρ') → ∀ q, HasSum (fun α => b q α * ∏ u, v u ^ α u) (B v q)) (h1 : ∀ u, ∑ q, a q (ex1 u) = 0) (v : L → ℂ) (hv : ∀ u, ‖v u‖ < ρ) (hv' : ∀ u, ‖v u‖ < ρ') :
    ∑ q, ∑' α : L → ℕ, (if α = 0 then 0 else ((if 2 ≤ SeP.dg α then a q α else 0) + b q α) * ∏ u, v u ^ α u) = (∑ q, A v q + ∑ q, B v q) - (∑ q, A 0 q + ∑ q, B 0 q) := by
  have z0 : ∀ {c : Q → (L → ℕ) → ℂ} {C : (L → ℂ) → Q → ℂ} {r : ℝ}, 0 < r → (∀ v : L → ℂ, (∀ u, ‖v u‖ < r) → ∀ q, HasSum (fun α => c q α * ∏ u, v u ^ α u) (C v q)) → ∀ q, c q 0 = C 0 q := fun {c C r} hr hc q => by
    have h2 := hc 0 (fun u => by rw [Pi.zero_apply, norm_zero]; exact hr) q
    have h3 := hasSum_single (f := fun α : L → ℕ => c q α * ∏ u, (0 : L → ℂ) u ^ α u) 0 fun α hα => by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hα
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (by rw [Pi.zero_apply, zero_pow hu]), mul_zero]
    have h4 := h3.unique h2
    simpa using h4
  have hsub : ∀ {c : Q → (L → ℕ) → ℂ} {C : (L → ℂ) → Q → ℂ} {r : ℝ}, 0 < r → (∀ v : L → ℂ, (∀ u, ‖v u‖ < r) → ∀ q, HasSum (fun α => c q α * ∏ u, v u ^ α u) (C v q)) → (∀ u, ‖v u‖ < r) → ∀ q,
      HasSum (fun α : L → ℕ => if α = 0 then 0 else c q α * ∏ u, v u ^ α u) (C v q - C 0 q) := fun {c C r} hr hc hv q => by
    have h2 : HasSum (fun α : L → ℕ => if α = 0 then C 0 q else 0) (C 0 q) := by simpa using hasSum_ite_eq (0 : L → ℕ) (C 0 q)
    refine ((hc v hv q).sub h2).congr_fun fun α => ?_
    by_cases h : α = 0
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, z0 hr hc q]; simp
    · rw [ite_eq_right h, ite_eq_right h, sub_zero]
  have hA := hsub hρ ha hv
  have hB := hsub hρ' hb hv'
  have hA' : ∀ q, Summable fun α : L → ℕ => if α = 0 then 0 else (if 2 ≤ SeP.dg α then a q α else 0) * ∏ u, v u ^ α u := fun q => by
    refine Summable.of_norm_bounded (hA q).summable.norm fun α => ?_
    by_cases h : α = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases h2 : 2 ≤ SeP.dg α
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2, zero_mul, norm_zero]; exact norm_nonneg _
  have e1 : ∀ q, ∑' α : L → ℕ, (if α = 0 then 0 else ((if 2 ≤ SeP.dg α then a q α else 0) + b q α) * ∏ u, v u ^ α u) =
      ∑' α : L → ℕ, (if α = 0 then 0 else (if 2 ≤ SeP.dg α then a q α else 0) * ∏ u, v u ^ α u) + (B v q - B 0 q) := fun q => by
    rw [← (hB q).tsum_eq, ← (hA' q).tsum_add (hB q).summable]
    refine tsum_congr fun α => ?_
    by_cases h : α = 0
    · simp only [ite_eq_left h, add_zero]
    · simp only [ite_eq_right h, add_mul]
  have e2 : ∑ q, ∑' α : L → ℕ, (if α = 0 then 0 else (if 2 ≤ SeP.dg α then a q α else 0) * ∏ u, v u ^ α u) = ∑ q, (A v q - A 0 q) := by
    rw [← Summable.tsum_finsetSum fun q _ => hA' q, ← (hasSum_sum fun q (_ : q ∈ univ) => hA q).tsum_eq]
    refine tsum_congr fun α => ?_
    by_cases h : α = 0
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, ← Finset.sum_mul]
      congr 1
      by_cases h2 : 2 ≤ SeP.dg α
      · simp only [ite_eq_left h2]
      · simp only [ite_eq_right h2, Finset.sum_const_zero]
        rcases SeP.low h (by omega) with ⟨u, rfl⟩ | ⟨u, u', rfl⟩
        · exact (h1 u).symm
        · rw [SeP.dg_ex2] at h2; exact absurd le_rfl h2
  simp only [e1]
  rw [Finset.sum_add_distrib, e2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring

/-! ## Part 9: the sites of the finest lattice at the corners of the cubes -/

theorem prj_zero : ∀ i, i ≤ N → prj N i (0 : Si (side M N)) = 0 := by
  refine AlP.down (MiP.prj_self 0) fun i hi ih => ?_
  rw [MiP.prj_lt hi, ih]
  show bl (n := side M i) 0 = 0
  funext j; simp [bl]

theorem prj_upv {i : ℕ} (hi : i ≤ N) (v : Si (side M i)) : prj N i (upv N i v) = v := by
  conv_rhs => rw [ElP.vec_eq v]
  have e : ∀ (j : ℕ) (μ : Fin 3), upv N i (j • ev (side M i) μ) = (j * 5 ^ (N - i)) • ev (side M N) μ := fun j μ => by
    induction j with
    | zero => rw [zero_smul, ElP.upv_zero, zero_mul, zero_smul]
    | succ j ih => rw [succ_nsmul, ElP.upv_add hi, ih, ElP.upv_ev hi, ← add_smul]; congr 1; ring
  conv_lhs => rw [ElP.vec_eq v, ElP.upv_add hi, ElP.upv_add hi, e, e, e, MiP.prj_adds hi, MiP.prj_adds hi, ← zero_add (((v 0).val * 5 ^ (N - i)) • ev (side M N) 0), MiP.prj_adds hi, prj_zero i hi, zero_add]

theorem dT_upv {i : ℕ} (hi : i ≤ N) (v v' : Si (side M i)) : dT (upv N i v) (upv N i v') ≤ 5 ^ (N - i) * dT v v' := by
  refine Finset.sup_le fun j _ => ?_
  obtain ⟨k, h1, h2⟩ := MiP.cd_ex (v j) (v' j)
  have h3 : (5 ^ (N - i) * k : ℤ) = 5 ^ (N - i) * k := rfl
  have key : ((5 ^ (N - i) * k : ℤ) : ZMod (side M N)) = upv N i v j - upv N i v' j := by
    have h4 : ((k - ((v j).val - (v' j).val : ℤ) : ℤ) : ZMod (side M i)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h1, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
    have h5 : (k : ℤ) = ((v j).val - (v' j).val : ℤ) + side M i * m := by linarith
    have h6 : (5 ^ (N - i) * k : ℤ) = 5 ^ (N - i) * (v j).val - 5 ^ (N - i) * (v' j).val + (side M N : ℤ) * m := by
      rw [h5, ElP.side_mul hi]; push_cast; ring
    rw [h6]
    simp only [upv]
    push_cast
    rw [ZMod.natCast_self]; ring
  refine (MiP.cd_cast _ key).trans ?_
  rw [Int.natAbs_mul, h2, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ (MiP.cd_le v v' j)

/-- the system seen from the corners. -/
theorem comap_lip (hs : SysH N h g s) (hg : 0 ≤ g) (hh : h < N) : (s.comap (upv N (h + 1))).Lip dT 1 (g / 5) := by
  intro q q' T
  refine (hs (upv N (h + 1) q) (upv N (h + 1) q') T).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (s.one_le _ _)))
  rw [one_mul, one_mul]
  refine Real.exp_le_exp.2 ?_
  have h1 : (dT (upv N (h + 1) q) (upv N (h + 1) q') : ℝ) ≤ 5 ^ (N - (h + 1)) * (dT q q' : ℝ) := by exact_mod_cast dT_upv (N := N) hh q q'
  have h2 : (1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - (h + 1)) = 1 / 5 := by
    rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ, mul_right_comm, ← mul_pow]; norm_num
  calc g * (1 / 5 : ℝ) ^ (N - h) * (dT (upv N (h + 1) q) (upv N (h + 1) q') : ℝ) ≤ g * (1 / 5 : ℝ) ^ (N - h) * (5 ^ (N - (h + 1)) * (dT q q' : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = g * ((1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - (h + 1))) * (dT q q' : ℝ) := by ring
    _ = _ := by rw [h2]; ring

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {s : Sys (Si (side M N))} {g gM gL : ℝ} {k : MinC}

/-! ## Part 10: the windows -/

theorem mem_labL {n : ℕ} [NeZero n] {q : Si (5 * n)} {u : Lb n} : u ∈ labs (cbL (n := n)) {q} ↔ cbL u = q := by simp [labs]

theorem win_reads (p : Par M N) (q : Si (side M (h + 1))) : ReadsL (labs (cbL (n := side M h)) {q}) (p.win h q) := by
  intro y y' H
  unfold Par.win
  rw [H (Sum.inl (q, 0)) (mem_labL.2 rfl), H (Sum.inl (q, 1)) (mem_labL.2 rfl)]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : b.1.1 = q
  · rw [ite_eq_left hb, ite_eq_left hb, H (Sum.inr b) (mem_labL.2 hb)]
  · rw [ite_eq_right hb, ite_eq_right hb]

theorem win_meas {p : Par M N} {P₀ : ℝ} (H : IsWin (p.chi h) P₀) (q : Si (side M (h + 1))) : Measurable (p.win h q) := by
  unfold Par.win
  refine Measurable.mul (H.meas.comp (Real.continuous_sqrt.measurable.comp (((measurable_pi_apply _).pow_const 2).add ((measurable_pi_apply _).pow_const 2)))) (Finset.measurable_prod _ fun b _ => ?_)
  by_cases hb : b.1.1 = q
  · simp only [ite_eq_left hb]; exact H.meas.comp (continuous_abs.measurable.comp (measurable_pi_apply _))
  · simp only [ite_eq_right hb]; exact measurable_const

theorem win_range {p : Par M N} {P₀ : ℝ} (H : IsWin (p.chi h) P₀) (q : Si (side M (h + 1))) (y : Lb (side M h) → ℝ) : 0 ≤ p.win h q y ∧ p.win h q y ≤ 1 := by
  unfold Par.win
  have h1 : ∀ (b : frB (side M h)) (d : Decidable (b.1.1 = q)), 0 ≤ (@ite ℝ (b.1.1 = q) d (p.chi h |y (Sum.inr b)|) 1) ∧ (@ite ℝ (b.1.1 = q) d (p.chi h |y (Sum.inr b)|) 1) ≤ 1 := fun b d => by
    by_cases hb : b.1.1 = q
    · rw [ite_eq_left hb]; exact H.range _
    · rw [ite_eq_right hb]; exact ⟨zero_le_one, le_rfl⟩
  have h2 := Finset.prod_nonneg (s := univ) fun (b : frB (side M h)) _ => (h1 b (Classical.propDecidable _)).1
  have h3 := Finset.prod_le_one₀ (s := univ) (fun (b : frB (side M h)) _ => (h1 b (Classical.propDecidable _)).1) fun b _ => (h1 b (Classical.propDecidable _)).2
  refine ⟨mul_nonneg (H.range _).1 h2, ?_⟩
  calc _ ≤ 1 * 1 := mul_le_mul (H.range _).2 h3 h2 zero_le_one
    _ = 1 := one_mul 1

theorem win_one {p : Par M N} {P₀ : ℝ} (hP : 0 ≤ P₀) (H : IsWin (p.chi h) P₀) (q : Si (side M (h + 1))) (y : Lb (side M h) → ℝ) (hy : ∀ u ∈ labs (cbL (n := side M h)) {q}, |y u| ≤ P₀ / Real.sqrt 2) : p.win h q y = 1 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h21 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hle : P₀ / Real.sqrt 2 ≤ P₀ := div_le_self hP h21
  have hsq : (P₀ / Real.sqrt 2) ^ 2 = P₀ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  unfold Par.win
  have a0 := hy (Sum.inl (q, 0)) (mem_labL.2 rfl)
  have a1 := hy (Sum.inl (q, 1)) (mem_labL.2 rfl)
  have b0 := pow_le_pow_left₀ (abs_nonneg _) a0 2
  have b1 := pow_le_pow_left₀ (abs_nonneg _) a1 2
  rw [sq_abs, hsq] at b0 b1
  rw [H.one _ (by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left hP]
    linarith), one_mul]
  refine Finset.prod_eq_one fun b _ => ?_
  by_cases hb : b.1.1 = q
  · rw [ite_eq_left hb]
    exact H.one _ (by rw [abs_abs]; exact (hy (Sum.inr b) (mem_labL.2 hb)).trans hle)
  · rw [ite_eq_right hb]

theorem win_zero {p : Par M N} {P₀ : ℝ} (H : IsWin (p.chi h) P₀) (q : Si (side M (h + 1))) (y : Lb (side M h) → ℝ) (hy : ∃ u ∈ labs (cbL (n := side M h)) {q}, 2 * P₀ < |y u|) : p.win h q y = 0 := by
  obtain ⟨u, hu, h1⟩ := hy
  rw [mem_labL] at hu
  unfold Par.win
  rcases u with ⟨x, i⟩ | b
  · have hx : x = q := hu
    subst hx
    rw [H.zero _ (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine h1.le.trans (Real.le_sqrt_of_sq_le ?_)
      rw [sq_abs]
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)), zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ b) (by rw [ite_eq_left (show b.1.1 = q from hu)]; exact H.zero _ (by rw [abs_abs]; exact h1.le)), mul_zero]

/-- where the product of the windows does not vanish, all labels are at most `2 P₀`. -/
theorem win_supp {p : Par M N} {P₀ : ℝ} (H : IsWin (p.chi h) P₀) (y : Lb (side M h) → ℝ) (hy : (∏ x, p.win h x y : ℝ) ≠ 0) (u : Lb (side M h)) : |y u| ≤ 2 * P₀ := by
  by_contra hc
  exact hy (Finset.prod_eq_zero (Finset.mem_univ (cbL u)) (win_zero H _ y ⟨u, mem_labL.2 rfl, not_le.1 hc⟩))

/-! ## Part 11: the difference of the terms of order 2 -/

theorem ex2_ne {L : Type} (a b : L) : ex2 a b a ≠ 0 := by
  unfold ex2
  rw [Pi.add_apply, Pi.single_eq_same]; omega

theorem ord2_NB (hLip : (s.comap (upv N (h + 1))).Lip dT 1 (g / 5)) (hh : h < N) (hgL : 0 < gL) (hggL : g / 5 ≤ gL / 4) {c' c₀ : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ} {A r θ : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hθ : 0 ≤ θ)
    (H : ∀ x α, s.NB x (fun ω => c' (prj N (h + 1) x) α ω - c₀ (prj N (h + 1) x) α ω) (A * 54 ^ (univ.filter fun u => α u ≠ 0).card * r ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)) * θ)) (u u' : Lb (side M h)) :
    (s.comap (upv N (h + 1))).NB (cbL u) (fun ω => (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, (c' q (ex2 u u') ω - c₀ q (ex2 u u') ω))
      (2 * (A * 54 ^ 2 * r ^ 2 * θ * ToP.Ssh (gL / 4)) * Real.exp (-(gL / 4) * (dT (cbL u) (cbL u') : ℝ))) := by
  have hQ : Cubes (Si (side M (h + 1))) dT := MiP.cubesT
  set K : ℝ := A * 54 ^ 2 * r ^ 2 * θ with hK
  have hK0 : 0 ≤ K := by positivity
  have hdg : ∑ v, ex2 u u' v = 2 := SeP.dg_ex2 u u'
  set S : Finset (Lb (side M h)) := univ.filter fun v => ex2 u u' v ≠ 0 with hS
  have hcard : S.card ≤ 2 := (SeP.sp_le (ex2 u u')).trans (le_of_eq hdg)
  have mu : ∀ a b : Lb (side M h), a ∈ (univ.filter fun v => ex2 a b v ≠ 0) := fun a b => by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ex2_ne a b⟩
  have m1 : u ∈ S := mu u u'
  have m2 : u' ∈ S := by rw [hS, SeP.ex2_comm]; exact mu u' u
  have hone : ∀ q, (s.comap (upv N (h + 1))).NB (cbL u) (fun ω => c' q (ex2 u u') ω - c₀ q (ex2 u u') ω) (K * Real.exp (-(gL / 4) * (dT (cbL u) (cbL u') : ℝ)) * Real.exp (-(gL / 4) * (dT (cbL u) q : ℝ))) := fun q => by
    have h1 := H (upv N (h + 1) q) (ex2 u u')
    rw [prj_upv hh, hdg, ← hS] at h1
    have h2 : (s.comap (upv N (h + 1))).NB q (fun ω => c' q (ex2 u u') ω - c₀ q (ex2 u u') ω) (A * 54 ^ S.card * r ^ 2 * Real.exp (-gL * (netL (n := side M h) q S : ℝ)) * θ) := h1
    refine (h2.move hLip (cbL u) q zero_le_one).mono ?_
    rw [one_mul]
    obtain ⟨z, hz, l1⟩ := netLow dT (fun u : Lb (side M h) => {cbL u}) hQ (fun _ => Finset.singleton_nonempty _) q S u m1
    obtain ⟨z', hz', l2⟩ := netLow dT (fun u : Lb (side M h) => {cbL u}) hQ (fun _ => Finset.singleton_nonempty _) q S u' m2
    rw [Finset.mem_singleton.1 hz] at l1
    rw [Finset.mem_singleton.1 hz'] at l2
    have l3 := hQ.tri (cbL u) q (cbL u')
    have l4 := hQ.symm (cbL u) q
    have n1 : (dT (cbL u) q : ℝ) ≤ (netL (n := side M h) q S : ℝ) := by rw [l4]; exact_mod_cast l1
    have n2 : (dT (cbL u) (cbL u') : ℝ) ≤ 2 * (netL (n := side M h) q S : ℝ) := by
      have : dT (cbL u) (cbL u') ≤ 2 * netL (n := side M h) q S := by unfold netL; omega
      exact_mod_cast this
    have e1 : (54 : ℝ) ^ S.card ≤ 54 ^ 2 := pow_le_pow_right₀ (by norm_num) hcard
    have e2 : Real.exp (g / 5 * (dT (cbL u) q : ℝ)) * Real.exp (-gL * (netL (n := side M h) q S : ℝ)) ≤ Real.exp (-(gL / 4) * (dT (cbL u) (cbL u') : ℝ)) * Real.exp (-(gL / 4) * (dT (cbL u) q : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have a1 := mul_le_mul_of_nonneg_right hggL (Nat.cast_nonneg (α := ℝ) (dT (cbL u) q))
      have a2 := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ gL / 2)
      have a3 := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ gL / 4)
      linarith
    calc _ = (A * 54 ^ S.card * r ^ 2 * θ) * (Real.exp (g / 5 * (dT (cbL u) q : ℝ)) * Real.exp (-gL * (netL (n := side M h) q S : ℝ))) := by ring
      _ ≤ K * (Real.exp (-(gL / 4) * (dT (cbL u) (cbL u') : ℝ)) * Real.exp (-(gL / 4) * (dT (cbL u) q : ℝ))) := by
          refine mul_le_mul ?_ e2 (by positivity) hK0
          rw [hK]; gcongr
      _ = _ := by ring
  have h3 := (Sys.NB.sum (s := s.comap (upv N (h + 1))) (q := cbL u) univ fun q _ => hone q).const_mul (@ite ℂ (u = u') (Classical.propDecidable _) 2 1)
  refine h3.mono ?_
  rw [← Finset.mul_sum]
  have h4 := ToP.shell hQ (by positivity : 0 < gL / 4) (cbL u)
  have h5 : ‖@ite ℂ (u = u') (Classical.propDecidable _) 2 1‖ ≤ 2 := by split_ifs <;> norm_num
  have h6 : 0 ≤ K * Real.exp (-(gL / 4) * (dT (cbL u) (cbL u') : ℝ)) := by positivity
  calc _ ≤ 2 * (K * Real.exp (-(gL / 4) * (dT (cbL u) (cbL u') : ℝ)) * ToP.Ssh (gL / 4)) :=
        mul_le_mul h5 (mul_le_mul_of_nonneg_left h4 h6) (mul_nonneg h6 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)) (by norm_num)
    _ = _ := by ring

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

/-! ## Part 12: the densities of one step for a family of configurations and of interactions -/

/-- the numbers at one step: `ek` the coupling, `P₀` the window, `B` the bound of the interactions, against the constants. -/
theorem small_nums {cD ε₁ C₂ ε₀ C₁ ρ Cm c₁ P₀ B ek : ℝ} (hcD : 0 < cD) (hC₂ : 0 < C₂) (hC₁ : 0 < C₁) (hCm : 0 < Cm) (hek : 0 < ek) (hP : 1 ≤ P₀) (hB : 0 ≤ B) (h : (P₀ ^ 3 + B * P₀) * ek ≤ ε₁)
    (e1 : ε₁ ≤ cD / (2 * C₂)) (e2 : ε₁ ≤ cD * ε₀ / (16 * C₂)) (e3 : ε₁ ≤ cD / (4 * C₁)) (e4 : ε₁ ≤ ρ / 4) (e5 : ε₁ ≤ cD / (24 * Cm)) (e6 : ε₁ ≤ c₁ / 12) :
    C₂ * (2 * P₀) * (ek / cD) ≤ 1 ∧ C₂ * (((2 * P₀) ^ 3 + B * (2 * P₀)) * (ek / cD)) ≤ ε₀ / 2 ∧ 2 * P₀ < cD / C₁ / ek ∧ 2 * P₀ < ρ / ek ∧ 12 * Cm * (2 * P₀ * ek) ≤ cD ∧ 6 * (2 * P₀ * ek) ≤ c₁ := by
  have hP3 : P₀ ≤ P₀ ^ 3 := by nlinarith [mul_pos (by linarith : 0 < P₀) (by linarith : 0 < P₀)]
  have h0 : 0 < P₀ * ek := mul_pos (by linarith) hek
  have hP0 : 0 ≤ P₀ := by linarith
  have hBP : 0 ≤ B * P₀ * ek := by positivity
  have h1 : P₀ * ek ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right hP3 hek.le
    nlinarith
  rw [le_div_iff₀ (by positivity)] at e1 e2 e3 e5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc', div_le_one hcD]
    nlinarith [mul_le_mul_of_nonneg_left h1 hC₂.le]
  · rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hcD]
    have h2 : ((2 * P₀) ^ 3 + B * (2 * P₀)) * ek ≤ 8 * ε₁ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hC₂.le]
  · rw [lt_div_iff₀ hek, lt_div_iff₀ hC₁]
    nlinarith [mul_le_mul_of_nonneg_left h1 hC₁.le]
  · rw [lt_div_iff₀ hek]; nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h1 hCm.le]
  · linarith

set_option maxHeartbeats 1000000 in
/-- **the densities of one step**: norms, and continuity and holomorphy along curves of parameters on which the integrand is continuous or holomorphic at every point. -/
theorem core [LamR] {δ Mc gM : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (f1 : MinF1 δ Mc gM k) (f3 : MinF3 δ Mc gM k) (ho : MinHol δ Mc k) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ g₁ : ℝ, 0 < g₁ ∧ 64 * g₁ ≤ gM ∧ ∀ g : ℝ, 0 < g → g ≤ g₁ → ∃ cs : ℝ, 0 < cs ∧ cs ≤ k.c₂ ∧ 70000 * cs ≤ 1 ∧ ∀ cD : ℝ, 0 < cD → cD ≤ cs → ∃ ε₁ Pm C₀ : ℝ, 0 < ε₁ ∧ 1 ≤ Pm ∧ 0 < C₀ ∧
      ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ : ℝ), p.StepOK δ Mc k cD h P₀ → Pm ≤ P₀ → ∀ B : ℝ, 0 ≤ B → (P₀ ^ 3 + B * P₀) * p.ek h ≤ ε₁ →
        (1 ≤ P₀ ∧ 12 * k.Cm * (2 * P₀ * p.ek h) ≤ cD ∧ 6 * (2 * P₀ * p.ek h) ≤ k.c₁) ∧
        ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF h (F ω)) → FBd N h s F cD →
          ∀ (Wf : s.Om → Si (side M (h + 1)) → FF M N → ℂ) (cW : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ),
            (∀ x α, s.NB x (cW (prj N (h + 1) x) α) (B * C₁ ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / (cD / C₁)) ^ (∑ u, α u) *
              Real.exp (-(4 * (g / 5)) * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)))) →
            (∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < cD / C₁ / p.ek h) → ∀ q ω, HasSum (fun α => cW q α ω * ∏ u, v u ^ α u) (Wf ω q (p.dsp h (F ω) v))) →
              (∀ q, (s.comap (upv N (h + 1))).NB q (fun ω => densF (cbL (n := side M h)) (p.wgF h (Wf ω) (F ω)) q) C₀) ∧
              (∀ q (S : Set ℝ) (om : ℝ → s.Om), (∀ y, ContinuousOn (fun r => p.wgF h (Wf (om r)) (F (om r)) y) S) → ContinuousOn (fun r => densF (cbL (n := side M h)) (p.wgF h (Wf (om r)) (F (om r))) q) S) ∧
              ∀ q (U : Set ℂ) (om : ℂ → s.Om), IsOpen U → (∀ y, DifferentiableOn ℂ (fun r => p.wgF h (Wf (om r)) (F (om r)) y) U) → DifferentiableOn ℂ (fun r => densF (cbL (n := side M h)) (p.wgF h (Wf (om r)) (F (om r))) q) U := by
  obtain ⟨cH, CH, ν₀, csV, hcH, hcH1, hCH, hν₀, hcsV, hcsV2, hV⟩ := vacForm δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨ν₁, hν₁, hSI⟩ := stepIntegralW cH CH ν₀ 5 hcH hcH1 hCH hν₀
  obtain ⟨CE, cE, hCE, hcE, hcE2, hEL⟩ := engLoc δ Mc gM k hδ hMc hgM hgM1 f1
  have hCm := k.Cm_le
  have hCm0 : 0 < k.Cm := by linarith
  have hc2 := k.c₂_pos
  have hc1 := k.c₁_pos
  have hc0 := k.c₀_pos
  have hkc : k.c₂ ≤ k.c₀ / 25 := le_trans (by nlinarith) k.small.1
  obtain ⟨τ₁, hτd⟩ : ∃ τ₁, τ₁ = min (cE / (2 * k.Cm)) (min (k.c₂ / 2) (1 / 6000)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ₁ := by rw [hτd]; exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hτ1 : k.Cm * (2 * τ₁) ≤ cE := by
    have : τ₁ ≤ cE / (2 * k.Cm) := hτd.le.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hτ2 : 2 * τ₁ ≤ k.c₂ := by
    have : τ₁ ≤ k.c₂ / 2 := hτd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hτ3 : 6000 * τ₁ ≤ 1 := by
    have : τ₁ ≤ 1 / 6000 := hτd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = τ₁ / (12 * 3 ^ 9) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; positivity
  have hρ1 : 12 * 3 ^ 9 * ρ ≤ τ₁ := by rw [hρd]; exact le_of_eq (by field_simp)
  obtain ⟨A₄, hA₄⟩ : ∃ A₄ : ℝ, A₄ = 4 * (CE + 5) := ⟨_, rfl⟩
  have hA₄0 : 0 < A₄ := by rw [hA₄]; linarith
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = C₁ + A₄ + 54 + 1 / ρ := ⟨_, rfl⟩
  have hρi : 0 < 1 / ρ := by positivity
  have hC10 : 0 < C₁ := by linarith
  have hCs1 : 1 ≤ Cs := by linarith
  refine ⟨min (gM / 64) (5 * ν₁ / 8), lt_min (by positivity) (by positivity), by have := min_le_left (gM / 64) (5 * ν₁ / 8); linarith, fun g hg hgg => ?_⟩
  have hg64 : g ≤ gM / 64 := hgg.trans (min_le_left _ _)
  have hg58 : g ≤ 5 * ν₁ / 8 := hgg.trans (min_le_right _ _)
  have hγ : 0 < g / 5 := by positivity
  obtain ⟨κ₁, ε₀, Pm', C₀, hκ₁, hε₀, hPm', hC₀, hSI⟩ := hSI 1 (g / 5) le_rfl hγ (by linarith)
  obtain ⟨C₂, hC₂, hSer⟩ := seriesStep steinerRed cH CH ν₀ Cs (g / 5) κ₁ 5 hcH hCH hν₀ hCs1 hγ hκ₁
  have hC20 : 0 < C₂ := by linarith
  have hSs : 0 ≤ ToP.Ssh (gM / 2 / 4) := ToP.Ssh_nonneg _
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 2 * (A₄ * 54 ^ 2 * (1 / ρ) ^ 2 * (4200 / τ₁) * ToP.Ssh (gM / 2 / 4)) := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨cs, hcsd⟩ : ∃ cs : ℝ, cs = min csV (min cE (min k.c₂ (min (1 / 70000) (min (τ₁ / 8400) (ε₀ / (2 * C₂ * (K₂ + 1))))))) := ⟨_, rfl⟩
  have hcs0 : 0 < cs := by
    rw [hcsd]; exact lt_min hcsV (lt_min hcE (lt_min hc2 (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))))
  have s1 : cs ≤ csV := hcsd.le.trans (min_le_left _ _)
  have s1' := hcsd.le.trans (min_le_right _ _)
  have s2 : cs ≤ cE := s1'.trans (min_le_left _ _)
  have s2' := s1'.trans (min_le_right _ _)
  have s3 : cs ≤ k.c₂ := s2'.trans (min_le_left _ _)
  have s3' := s2'.trans (min_le_right _ _)
  have s4 : cs ≤ 1 / 70000 := s3'.trans (min_le_left _ _)
  have s4' := s3'.trans (min_le_right _ _)
  have s5 : cs ≤ τ₁ / 8400 := s4'.trans (min_le_left _ _)
  have s6 : cs ≤ ε₀ / (2 * C₂ * (K₂ + 1)) := s4'.trans (min_le_right _ _)
  refine ⟨cs, hcs0, s3, by linarith, fun cD hcD hcDs => ?_⟩
  have hcD1 : 70000 * cD ≤ 1 := by linarith
  have hcD2 : cD ≤ k.c₂ := hcDs.trans s3
  have hε2 : C₂ * (K₂ * cD) ≤ ε₀ / 2 := by
    have h1 := hcDs.trans s6
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ cD * C₂ := by positivity
    nlinarith
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = τ₁ / (2100 * cD) := ⟨_, rfl⟩
  have hTc : T * (2100 * cD) ≤ τ₁ := by rw [hTd]; exact le_of_eq (by field_simp)
  have hT4 : 4 ≤ T := by rw [hTd, le_div_iff₀ (by positivity)]; linarith
  have hT2 : 2 / T = 4200 / τ₁ * cD := by rw [hTd]; field_simp; norm_num
  obtain ⟨ε₁, hε₁d⟩ : ∃ ε₁ : ℝ, ε₁ = min (cD / (2 * C₂)) (min (cD * ε₀ / (16 * C₂)) (min (cD / (4 * C₁)) (min (ρ / 4) (min (cD / (24 * k.Cm)) (k.c₁ / 12))))) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by
    rw [hε₁d]; exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have t1 := hε₁d.le.trans (min_le_left _ _)
  have t1' := hε₁d.le.trans (min_le_right _ _)
  have t2 := t1'.trans (min_le_left _ _)
  have t2' := t1'.trans (min_le_right _ _)
  have t3 := t2'.trans (min_le_left _ _)
  have t3' := t2'.trans (min_le_right _ _)
  have t4 := t3'.trans (min_le_left _ _)
  have t4' := t3'.trans (min_le_right _ _)
  have t5 := t4'.trans (min_le_left _ _)
  have t6 := t4'.trans (min_le_right _ _)
  refine ⟨ε₁, 2 * (1 + Pm'), C₀, hε₁, by linarith, hC₀, ?_⟩
  intro M N h _ hh p P₀ hp hPm B hB hsm
  have hek := ek_pos p h hp.e_pos
  have hP1 : 1 ≤ P₀ := by linarith
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := small_nums hcD hC20 hC10 hCm0 hek hP1 hB hsm t1 t2 t3 t4 t5 t6
  refine ⟨⟨hP1, n5, n6⟩, ?_⟩
  intro s hs F hF hFb Wf cW hW1 hW2
  have hh' : h + 1 ≤ N := hh
  have hpδ := hp.hδ
  have hpM := hp.hMc
  have hx0 := hp.x_nonneg
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ cE := ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hp.x_le).trans (hcDs.trans s2)
  have hL := hEL cE hcE le_rfl M N (h + 1) hp.div hh' p hpδ hpM hp.hc₀ hx0 hxx
  have f1' : MinF1 p.δ p.Mc gM k := by rw [hpδ, hpM]; exact f1
  have f3' : MinF3 p.δ p.Mc gM k := by rw [hpδ, hpM]; exact f3
  have ho' : MinHol p.δ p.Mc k := by rw [hpδ, hpM]; exact ho
  have hg1 : g ≤ 1 := by linarith
  obtain ⟨cc, c₀, hc1', hc2', hc3'⟩ := coefE (gL := gM / 2) p hp.hc₀ hgM hgM1 f1' ho' hp.div hh hp.e_pos hx0 hs hg.le (by positivity) (by linarith) hcD.le hcD1 hcD2 hp.x_le hF hFb hcE2 (by linarith) hL hT4 hρ hTc hρ1 hτ1 hτ2 hτ3 hg1
  rw [show (4 : ℝ) * ((CE + 5) / p.ek h ^ 2) = A₄ / p.ek h ^ 2 by rw [hA₄]; ring] at hc1' hc2'
  have hpr : p.ek h / ρ = (1 / ρ) * p.ek h := by ring
  -- the vacuum form
  have hp2 : p.StepOK δ Mc k k.c₂ h P₀ := stepOK_mono hp hcD2
  obtain ⟨H, hH1, hH2, hH3, hH4, hH5⟩ := hV M N h hh p P₀ (stepOK_mono hp (hcDs.trans s1))
  -- the labels in the window
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = min ρ (min (cD / (12 * k.Cm)) (k.c₁ / 6)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [had]; exact lt_min hρ (lt_min (by positivity) (by positivity))
  have ha1 : a ≤ ρ := had.le.trans (min_le_left _ _)
  have ha2 : 12 * k.Cm * a ≤ cD := by
    have := had.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have ha3 : 6 * a ≤ k.c₁ := by have := had.le.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hak : 0 < a / p.ek h := by positivity
  have hak1 : a / p.ek h ≤ ρ / p.ek h := div_le_div_of_nonneg_right ha1 hek.le
  have hcr : ∀ ω, ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < a / p.ek h) → Crit p.K (h + 1) p.x₀ (p.dsp h (F ω) v) (dZt p h (F ω) 1 v) (dZt' p h (F ω) 1 v) (dBt p h (F ω) 1 v) := fun ω v hv =>
    (dspW hgM.le p hp.hc₀ f1' f3' hp.div hh hp.e_pos hx0 hcD.le hcD2 hp.x_le (hF ω) (TaP.fbd_pt hFb ω) ha0.le ha2 ha3 v fun u => (hv u).le).1
  have hcr0 : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < a / p.ek h) → Crit p.K (h + 1) p.x₀ (p.dsp h ⟨0, 0, 0⟩ v) (dZt p h ⟨0, 0, 0⟩ 1 v) (dZt' p h ⟨0, 0, 0⟩ 1 v) (dBt p h ⟨0, 0, 0⟩ 1 v) := fun v hv =>
    (dspW hgM.le p hp.hc₀ f1' f3' hp.div hh hp.e_pos hx0 hcD.le hcD2 hp.x_le (VaP.crit0 p hh.le) (VaP.fbd_zero h hcD.le) ha0.le ha2 ha3 v fun u => (hv u).le).1
  have hfo : ∀ ω, ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) (F ω) fun u => r * y u) 0 0 := fun ω =>
    firstOrd δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho M N h hh p P₀ hp2 (F ω) (hF ω) (MiP.FBd.mono' (TaP.fbd_pt hFb ω) (by linarith))
  have hfo0 : ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ fun u => r * y u) 0 0 :=
    firstOrd δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho M N h hh p P₀ hp2 _ (VaP.crit0 p hh.le) (VaP.fbd_zero h (by positivity))
  have ho1 : ∀ u ω, ∑ q, cc q (ex1 u) ω = 0 := fun u ω =>
    ord1 (c := fun q α => cc q α ω) p hh hak (hcr ω) (fun v hv q => (hc3' v (fun u => (hv u).trans_le hak1) q ω).1) (hfo ω) u
  have ho2 : ∀ u u' ω, (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, c₀ q (ex2 u u') ω = (H u u' : ℂ) := fun u u' ω =>
    ord2 (c := fun q α => c₀ q α ω) p hh hak hcr0 (fun v hv q => by have := (hc3' v (fun u => (hv u).trans_le hak1) q ω).2; rwa [ff_zero p hh] at this) hfo0 hH1 hH5 u u'
  -- the data of the step integral
  have hLip := comap_lip hs hg.le hh
  have hQ : Cubes (Si (side M (h + 1))) dT := MiP.cubesT
  have hcb : ∀ q : Si (side M (h + 1)), (univ.filter fun u : Lb (side M h) => cbL u = q).card ≤ 5 ∧ ∃ u : Lb (side M h), cbL u = q := fun q => ⟨((flucCoord (side M h)).2.2.2.2 q).2, Sum.inl (q, 0), rfl⟩
  have he' : 0 < p.ek h / cD := by positivity
  have hlam : p.ek h ≤ p.ek h / cD := by rw [le_div_iff₀ hcD]; exact mul_le_of_le_one_right hek.le (by linarith)
  have h2s : 0 < Real.sqrt 2 := by positivity
  have h2s' : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hPs : 1 + Pm' ≤ P₀ / Real.sqrt 2 := by
    rw [le_div_iff₀ h2s]
    have h1 : (1 + Pm') * Real.sqrt 2 ≤ (1 + Pm') * 2 := mul_le_mul_of_nonneg_left h2s' (by linarith)
    linarith
  have hPs2 : P₀ / Real.sqrt 2 ≤ 2 * P₀ := by
    rw [div_le_iff₀ h2s]
    have h1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have h2 : 2 * P₀ * 1 ≤ 2 * P₀ * Real.sqrt 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hE : CoefB (s.comap (upv N (h + 1))) dT (cbL (n := side M h)) (fun q α ω => if 2 ≤ SeP.dg α then cc q α ω else 0) (Cs / (p.ek h / cD) ^ 2) Cs (Cs * (p.ek h / cD)) (gM / 2) := by
    refine ⟨fun q α => ?_⟩
    by_cases h2 : 2 ≤ SeP.dg α
    · simp only [ite_eq_left h2]
      have h1 := hc1' (upv N (h + 1) q) α
      rw [prj_upv hh'] at h1
      refine Sys.NB.mono (s := s.comap (upv N (h + 1))) (q := q) h1 (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      set S : Finset (Lb (side M h)) := univ.filter fun u => α u ≠ 0
      have b1 : (54 : ℝ) ^ S.card ≤ Cs ^ S.card := pow_le_pow_left₀ (by norm_num) (by linarith) _
      have b2 : A₄ / p.ek h ^ 2 * (p.ek h / ρ) ^ (∑ u, α u) ≤ Cs / (p.ek h / cD) ^ 2 * (Cs * (p.ek h / cD)) ^ (∑ u, α u) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
        have hm' : ∑ u, α u = 2 + m := hm
        rw [hm', pow_add, pow_add]
        have c1 : A₄ / p.ek h ^ 2 * (p.ek h / ρ) ^ 2 = A₄ * (1 / ρ) ^ 2 := by field_simp
        have c2 : Cs / (p.ek h / cD) ^ 2 * (Cs * (p.ek h / cD)) ^ 2 = Cs * Cs ^ 2 := by field_simp
        have c3 : p.ek h / ρ ≤ Cs * (p.ek h / cD) := by
          rw [hpr]; exact mul_le_mul (by linarith) hlam hek.le (by linarith)
        rw [← mul_assoc, ← mul_assoc, c1, c2]
        exact mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ hρi.le (by linarith) 2) (by positivity) (by linarith)) (pow_le_pow_left₀ (by positivity) c3 m) (by positivity) (by positivity)
      calc _ = (A₄ / p.ek h ^ 2 * (p.ek h / ρ) ^ (∑ u, α u)) * 54 ^ S.card := by ring
        _ ≤ (Cs / (p.ek h / cD) ^ 2 * (Cs * (p.ek h / cD)) ^ (∑ u, α u)) * Cs ^ S.card := mul_le_mul b2 b1 (by positivity) (by positivity)
        _ = _ := by ring
    · simp only [ite_eq_right h2]
      refine (Sys.NB.const (s := s.comap (upv N (h + 1))) q (0 : ℂ)).mono ?_
      rw [norm_zero]; positivity
  have hWb : CoefB (s.comap (upv N (h + 1))) dT (cbL (n := side M h)) cW B Cs (Cs * (p.ek h / cD)) (4 * (g / 5)) := by
    refine ⟨fun q α => ?_⟩
    have h1 := hW1 (upv N (h + 1) q) α
    rw [prj_upv hh'] at h1
    refine Sys.NB.mono (s := s.comap (upv N (h + 1))) (q := q) h1 (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have b1 : p.ek h / (cD / C₁) ≤ Cs * (p.ek h / cD) := by
      rw [show p.ek h / (cD / C₁) = C₁ * (p.ek h / cD) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) he'.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hB) (pow_le_pow_left₀ (by positivity) b1 _) (by positivity) (by positivity)
  have hsec : ∀ u u' : Lb (side M h), (s.comap (upv N (h + 1))).NB (cbL u) (fun ω => (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, (if 2 ≤ SeP.dg (ex2 u u') then cc q (ex2 u u') ω else 0) - (H u u' : ℂ))
      (K₂ * cD * Real.exp (-(8 * (g / 5)) * (dT (cbL u) (cbL u') : ℝ))) := fun u u' => by
    have h1 := ord2_NB (gL := gM / 2) hLip hh (by positivity) (by linarith) (by positivity) (by positivity) (by positivity) hc2' u u'
    refine (h1.congr fun ω => ?_).mono ?_
    · rw [← ho2 u u' ω, SeP.dg_ex2]
      simp only [le_refl, ite_true]
      rw [Finset.sum_sub_distrib, mul_sub]
    · have e1 : 2 * (A₄ / p.ek h ^ 2 * 54 ^ 2 * (p.ek h / ρ) ^ 2 * (2 / T) * ToP.Ssh (gM / 2 / 4)) = K₂ * cD := by
        rw [hK₂, hT2]; field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  obtain ⟨x, hx1, hx2⟩ := hSer (Si (side M (h + 1))) (Lb (side M h)) dT cbL hQ (fun q => ⟨(le_of_eq (by congr!)).trans (hcb q).1, (hcb q).2⟩) (s.comap (upv N (h + 1))) hLip H (fun q α ω => if 2 ≤ SeP.dg α then cc q α ω else 0) cW (gM / 2) (p.ek h / cD) B (K₂ * cD)
    (P₀ / Real.sqrt 2) (2 * P₀) (p.win h) (by linarith) he' hB (by positivity) (by linarith) hPs2 n1 hH1 hH2 hH3 hH4 hE hWb (fun u ω => Finset.sum_eq_zero fun q _ => by
      rw [ite_eq_right]; rw [SeP.dg_ex1]; norm_num) hsec (fun q => ⟨win_reads p q, win_meas hp.win q⟩) (fun q y => win_range hp.win q y) (fun q y hy => win_one (by linarith) hp.win q y hy) (fun q y hy => win_zero hp.win q y hy)
  have hwg : ∀ y ω, x.wgt 0 y ω = p.wgF h (Wf ω) (F ω) y := fun y ω => by
    rw [hx2 y ω]
    unfold Par.wgF
    by_cases hw : (∏ q, p.win h q y : ℝ) = 0
    · rw [hw]; simp
    · congr 3
      have hy := win_supp hp.win y hw
      have hv : ∀ u, ‖((y u : ℝ) : ℂ)‖ ≤ 2 * P₀ := fun u => by rw [Complex.norm_real]; exact hy u
      have h1 := ser_drop (a := fun q α => cc q α ω) (b := fun q α => cW q α ω) (A := fun v q => ff p h (F ω) 1 v q) (B := fun v q => Wf ω q (p.dsp h (F ω) v)) (ρ := ρ / p.ek h) (ρ' := cD / C₁ / p.ek h) (by positivity) (by positivity)
        (fun v hv q => (hc3' v hv q ω).1) (fun v hv q => hW2 v hv q ω) (fun u => ho1 u ω) (fun u => ((y u : ℝ) : ℂ)) (fun u => (hv u).trans_lt n4) (fun u => (hv u).trans_lt n3)
      have hv2 : ∀ u, ‖((y u : ℝ) : ℂ)‖ ≤ (2 * P₀ * p.ek h) / p.ek h := fun u => (hv u).trans (le_of_eq (by field_simp))
      have a1 := actS_ff p hh (Wf ω) (F ω) (fun u => ((y u : ℝ) : ℂ)) (dspW hgM.le p hp.hc₀ f1' f3' hp.div hh hp.e_pos hx0 hcD.le hcD2 hp.x_le (hF ω) (TaP.fbd_pt hFb ω) (by positivity) n5 n6 _ hv2).1
      have a2 := actS_ff p hh (Wf ω) (F ω) 0 (hcr ω 0 fun u => by rw [Pi.zero_apply, norm_zero]; exact hak)
      rw [a1, a2, ← h1]
      refine Finset.sum_congr rfl fun q _ => tsum_congr fun α => ?_
      by_cases h0 : α = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]; push_cast; rfl
  have hdn : ∀ q ω, x.dens cbL q ω = densF (cbL (n := side M h)) (p.wgF h (Wf ω) (F ω)) q := fun q ω => by
    rw [densEq (s.comap (upv N (h + 1))) x cbL q ω]
    congr 1; funext y; exact hwg y ω
  have hε3 : C₂ * (K₂ * cD + ((2 * P₀) ^ 3 + B * (2 * P₀)) * (p.ek h / cD)) ≤ ε₀ := by rw [mul_add]; linarith
  have hε4 : 0 ≤ C₂ * (K₂ * cD + ((2 * P₀) ^ 3 + B * (2 * P₀)) * (p.ek h / cD)) := by
    have : 0 ≤ P₀ := by linarith
    positivity
  obtain ⟨-, -, -, r1, r2, r3⟩ := hSI (Si (side M (h + 1))) (Lb (side M h)) dT cbL hQ (fun q => ⟨(le_of_eq (by congr!)).trans (hcb q).1, (hcb q).2⟩) (s.comap (upv N (h + 1))) hLip x (P₀ / Real.sqrt 2) (2 * P₀) _ (by linarith) hPs2 hε4 hε3 hx1
  refine ⟨fun q => (r1 q).congr fun ω => (hdn q ω).symm, fun q S om hc => ?_, fun q U om hU hc => ?_⟩
  · refine (r2 q S om fun t _ y => ?_).congr fun r _ => (hdn q (om r)).symm
    exact ((hc y).mul (continuousOn_const (c := ((Real.exp (-(t / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ)))).congr fun r _ => (StepP.wgt_mass x t y (om r)).trans (congrArg (· * _) (hwg y (om r)))
  · refine (r3 q U om hU fun t _ y => ?_).congr fun r _ => (hdn q (om r)).symm
    exact ((hc y).mul_const ((Real.exp (-(t / 2 * (y ⬝ᵥ y))) : ℝ) : ℂ)).congr fun r _ => (StepP.wgt_mass x t y (om r)).trans (congrArg (· * _) (hwg y (om r)))

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {gM : ℝ} {k : MinC}

/-! ## Part 13: the hypotheses at one step for numbers; the integrand where the windows do not vanish -/

/-- what is used at one step: the constants, the domain, the window. -/
structure Stp (p : Par M N) (k : MinC) (gM : ℝ) (h : ℕ) (cD P₀ : ℝ) : Prop where
  hh : h < N
  hgM : 0 ≤ gM
  hc₀ : p.c₀ = k.c₀
  f1 : MinF1 p.δ p.Mc gM k
  f3 : MinF3 p.δ p.Mc gM k
  ho : MinHol p.δ p.Mc k
  hd : 2 * k.M₁ ∣ M
  he : 0 < p.e₀
  hx0 : 0 ≤ p.x₀
  hcD0 : 0 < cD
  hcD2 : cD ≤ k.c₂
  hx : p.x₀ * 5 ^ (N - h) ≤ cD
  hP : 1 ≤ P₀
  hw : IsWin (p.chi h) P₀
  n1 : 12 * k.Cm * (2 * P₀ * p.ek h) ≤ cD
  n2 : 6 * (2 * P₀ * p.ek h) ≤ k.c₁

variable {p : Par M N} {cD P₀ : ℝ}

/-- the displaced configurations where the windows do not vanish. -/
theorem Stp.dsp (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ ≤ 2 * P₀) :
    Crit p.K (h + 1) p.x₀ (p.dsp h F v) (dZt p h F 1 v) (dZt' p h F 1 v) (dBt p h F 1 v) ∧ p.CritF (h + 1) (p.dsp h F v) ∧ FBd N (h + 1) (SysPt _) (fun _ => p.dsp h F v) cD ∧ (F.Real → (∀ u, (v u).im = 0) → (p.dsp h F v).Real) := by
  have hek := ek_pos p h H.he
  have hP := H.hP
  obtain ⟨a1, a2, a3⟩ := dspW H.hgM p H.hc₀ H.f1 H.f3 H.hd H.hh H.he H.hx0 H.hcD0.le H.hcD2 H.hx hF hFb (a := 2 * P₀ * p.ek h) (by positivity) H.n1 H.n2 v fun u => (hv u).trans (le_of_eq (by field_simp))
  exact ⟨a1, (datEq _ _ M N (h + 1) H.hh p.K p.x₀ _ _ _ _ a1).2.2 (h + 1) le_rfl H.hh, a2, a3⟩

/-- the integrand is determined by the values where the windows do not vanish. -/
theorem wgF_cases (H : IsWin (p.chi h) P₀) (y : Lb (side M h) → ℝ) : (∏ q, p.win h q y : ℝ) = 0 ∨ ∀ u, ‖((y u : ℝ) : ℂ)‖ ≤ 2 * P₀ := by
  by_cases hw : (∏ q, p.win h q y : ℝ) = 0
  · exact Or.inl hw
  · exact Or.inr fun u => by rw [Complex.norm_real]; exact win_supp H y hw u

theorem Stp.act (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (W : Si (side M (h + 1)) → FF M N → ℂ) (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ ≤ 2 * P₀) :
    p.actS h W F v = ∑ q, ff p h F 1 v q + ∑ q, W q (p.dsp h F v) := actS_ff p H.hh W F v (H.dsp hF hFb v hv).1

theorem zero_le (hP : 1 ≤ P₀) : ∀ u : Lb (side M h), ‖(0 : Lb (side M h) → ℂ) u‖ ≤ 2 * P₀ := fun u => by rw [Pi.zero_apply, norm_zero]; linarith

/-! ## Part 14: reality -/

theorem densF_real {Q L : Type} [Fintype L] (cb : L → Q) {w : (L → ℝ) → ℂ} (hw : ∀ y, (w y).im = 0) (q : Q) : (densF cb w q).im = 0 := by
  have h1 : w = fun y => (((w y).re : ℝ) : ℂ) := funext fun y => Complex.ext (by simp) (by simp [hw y])
  have h2 : ∀ r : (L → ℝ) → ℝ, densF cb (fun y => ((r y : ℝ) : ℂ)) q = ((1 / 2 * ∫ t in Set.Ioi (0 : ℝ), ((univ.filter fun u => cb u = q).card : ℝ) / (1 + t) -
      (∫ y : L → ℝ, (∑ u ∈ univ.filter (fun u => cb u = q), y u ^ 2) * (r y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)))) / ∫ y : L → ℝ, r y * Real.exp (-(t / 2 * ∑ u, y u ^ 2)) : ℝ) : ℂ) := fun r => by
    unfold densF
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    simp only [integral_complex_ofReal]
    simp only [← Complex.ofReal_div, ← Complex.ofReal_sub]
    simp only [integral_complex_ofReal]
    push_cast; rfl
  rw [h1, h2]
  exact Complex.ofReal_im _

theorem dat_real {F : FF M N} (hR : F.Real) {i : ℕ} (x₀ : ℝ) (y : Si (side M i)) : F.dat' i x₀ y = (starRingEnd ℂ) (F.dat i x₀ y) := by
  have hα : MiP.cj F.α = F.α := funext fun b => Complex.conj_eq_iff_im.2 (hR.2 b)
  have hψ : MiP.cj F.ψ = F.ψ' := funext fun x => (hR.1 x).symm
  have hψ' : MiP.cj F.ψ' = F.ψ := by rw [← hψ, MiP.cj_cj]
  show PaperLean.dat N i x₀ (-F.α) F.ψ' F.ψ y = (starRingEnd ℂ) (PaperLean.dat N i x₀ F.α F.ψ F.ψ' y)
  rw [ElP.dat_cj, hα, hψ, hψ']

theorem phs_cj (hh : h < N) (α : Bf M N) (x : Si (side M (h + 1))) : phs N h (MiP.cj α) x = (starRingEnd ℂ) (phs N h α x) := by
  have h1 : MiP.twS h (Qb N (h + 1) (MiP.cj α)) x = (starRingEnd ℂ) (MiP.twS h (Qb N (h + 1) α) x) := by rw [MiP.Qb_cj hh, MiP.twS_cj]
  have h2 : ∀ a b : ℂ, b = (starRingEnd ℂ) a → (5 : ℂ) ^ (N - (h + 1)) * b = (starRingEnd ℂ) ((5 : ℂ) ^ (N - (h + 1)) * a) := fun a b e => by rw [map_mul, map_pow, MiP.cj_ofNat, e]
  exact h2 _ _ h1

theorem kerE_real (hh : h < N) {α : Bf M N} (hα : ∀ b, (α b).im = 0) {ζ₁ ζ₁' : Sc M (h + 1)} (h1 : ∀ x, ζ₁' x = (starRingEnd ℂ) (ζ₁ x)) {ζ ζ' : Sc M h} (h2 : ∀ x, ζ' x = (starRingEnd ℂ) (ζ x)) (z : Si (side M h)) :
    (kerE N h α ζ₁ ζ₁' ζ ζ' z).im = 0 := by
  have hα' : MiP.cj α = α := funext fun b => Complex.conj_eq_iff_im.2 (hα b)
  have h3 : rsd N h (-α) ζ₁' ζ' z = (starRingEnd ℂ) (rsd N h α ζ₁ ζ z) := by
    unfold rsd
    rw [map_sub, map_mul, map_sum, h2, map_div₀, map_one, MiP.cj_ofNat]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, h1, MiP.cj_exp, AlP.phs_neg hh, ← phs_cj hh, hα']
    congr 2; ring
  unfold kerE
  rw [h3, Complex.mul_conj]
  rw [show (5 : ℂ) ^ (N - h) = ((5 ^ (N - h) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul]
  exact Complex.ofReal_im _

theorem Stp.real (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (hR : F.Real) {W : Si (side M (h + 1)) → FF M N → ℂ}
    (hW : ∀ G : FF M N, p.CritF (h + 1) G → FBd N (h + 1) (SysPt _) (fun _ => G) cD → G.Real → ∀ q, (W q G).im = 0) (q : Si (side M (h + 1))) : (densF (cbL (n := side M h)) (p.wgF h W F) q).im = 0 := by
  have hact : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ ≤ 2 * P₀) → (∀ u, (v u).im = 0) → (p.actS h W F v).im = 0 := fun v hv hv' => by
    obtain ⟨a1, a2, a3, a4⟩ := H.dsp hF hFb v hv
    have a5 := a4 hR hv'
    have hd1 : ∀ x, dZt' p h F 1 v x = (starRingEnd ℂ) (dZt p h F 1 v x) := fun x => by
      unfold dZt dZt' dsZ dsZ'
      rw [dat_real hR]
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, VaP.conj_im (hv' _), map_one]
      ring
    rw [H.act hF hFb W v hv, Complex.add_im, Complex.im_sum, Complex.im_sum]
    rw [Finset.sum_eq_zero fun q _ => ?_, Finset.sum_eq_zero fun q _ => hW _ a2 a3 a5 q, add_zero]
    unfold ff EE
    rw [Complex.im_ofReal_mul, Complex.add_im, dspt_one, ElP.mE_eq H.hh a2, ElP.enC_real a5, zero_add]
    by_cases ho : off (n := side M h) q = 0
    · rw [ite_eq_left ho, one_smul, kerE_real H.hh hR.2 hd1 (fun z => by rw [one_mul, one_mul]; exact dat_real hR _ z), mul_zero]
    · rw [ite_eq_right ho, Complex.zero_im, mul_zero]
  refine densF_real _ (fun y => ?_) q
  unfold Par.wgF
  rcases wgF_cases H.hw y with hw | hv
  · rw [hw]; simp
  · have h1 : (-(p.actS h W F (fun u => ((y u : ℝ) : ℂ)) - p.actS h W F 0)).im = 0 := by
      rw [Complex.neg_im, Complex.sub_im, hact _ hv (fun u => Complex.ofReal_im _), hact 0 (zero_le H.hP) (fun u => rfl), sub_zero, neg_zero]
    rw [Complex.im_ofReal_mul, Complex.exp_im, h1, Real.sin_zero, mul_zero, mul_zero]

/-! ## Part 15: holomorphy of the integrand -/

/-- the data of a configuration, displaced, as functions of the configuration. -/
theorem dt_diff (hh : h < N) (p : Par M N) (v : Lb (side M h) → ℂ) :
    (∀ x, Differentiable ℂ fun w : MiP.Vc M N => dZt p h (MiP.toF w) 1 v x) ∧ (∀ x, Differentiable ℂ fun w : MiP.Vc M N => dZt' p h (MiP.toF w) 1 v x) ∧ (∀ b, Differentiable ℂ fun w : MiP.Vc M N => dBt p h (MiP.toF w) 1 v b) := by
  have hα : Differentiable ℂ fun v : MiP.Vc M N => v.2.2 := by fun_prop
  have hα' : Differentiable ℂ fun v : MiP.Vc M N => -v.2.2 := by fun_prop
  have hψ : Differentiable ℂ fun v : MiP.Vc M N => v.1 := by fun_prop
  have hψ' : Differentiable ℂ fun v : MiP.Vc M N => v.2.1 := by fun_prop
  exact ⟨fun x => ((ElP.dat_diff (h := h + 1) p.x₀ hα hψ hψ' x).const_mul 1).add_const _, fun x => ((ElP.dat_diff (h := h + 1) p.x₀ hα' hψ' hψ x).const_mul 1).add_const _,
    fun b => ((MiP.Qb_diff (Nat.succ_le_of_lt hh) hα b).const_mul 1).add_const _⟩

theorem ke_diff (hh : h < N) (p : Par M N) (v : Lb (side M h) → ℂ) (z : Si (side M h)) :
    Differentiable ℂ fun w : MiP.Vc M N => kerE N h ((1 : ℂ) • (MiP.toF w).α) (dZt p h (MiP.toF w) 1 v) (dZt' p h (MiP.toF w) 1 v) (fun z => 1 * (MiP.toF w).dat h p.x₀ z) (fun z => 1 * (MiP.toF w).dat' h p.x₀ z) z := by
  have hα : Differentiable ℂ fun v : MiP.Vc M N => v.2.2 := by fun_prop
  have hα' : Differentiable ℂ fun v : MiP.Vc M N => -v.2.2 := by fun_prop
  have hψ : Differentiable ℂ fun v : MiP.Vc M N => v.1 := by fun_prop
  have hψ' : Differentiable ℂ fun v : MiP.Vc M N => v.2.1 := by fun_prop
  have d4 : ∀ x, Differentiable ℂ fun w : MiP.Vc M N => 1 * (MiP.toF w).dat h p.x₀ x := fun x => (ElP.dat_diff p.x₀ hα hψ hψ' x).const_mul 1
  have d5 : ∀ x, Differentiable ℂ fun w : MiP.Vc M N => 1 * (MiP.toF w).dat' h p.x₀ x := fun x => (ElP.dat_diff p.x₀ hα' hψ' hψ x).const_mul 1
  have d6 : Differentiable ℂ fun w : MiP.Vc M N => (1 : ℂ) • (MiP.toF w).α := hα.const_smul (1 : ℂ)
  obtain ⟨d1, d2, -⟩ := dt_diff hh p v
  exact kerE_diff hh d6 d1 d2 d4 d5 z

theorem ff_hol (hh : h < N) (p : Par M N) {n : ℕ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → FF M N} (hv : DifferentiableOn ℂ (fun z => MiP.ofF (F z)) U) (v : Lb (side M h) → ℂ)
    (hE : ∀ q, DifferentiableOn ℂ (fun z => mE (h + 1) p.x₀ (p.dsp h (F z) v) q) U) (q : Si (side M (h + 1))) : DifferentiableOn ℂ (fun z => ff p h (F z) 1 v q) U := by
  have a1 : DifferentiableOn ℂ (fun z => mE (h + 1) p.x₀ (dspt p h (F z) 1 v) q) U := (hE q).congr fun z _ => by rw [dspt_one]
  have a2 : DifferentiableOn ℂ (fun z => if off (n := side M h) q = 0 then kerE N h ((1 : ℂ) • (F z).α) (dZt p h (F z) 1 v) (dZt' p h (F z) 1 v) (fun x => 1 * (F z).dat h p.x₀ x) (fun x => 1 * (F z).dat' h p.x₀ x) (bl (n := side M h) q) else 0) U := by
    by_cases ho : off (n := side M h) q = 0
    · simp only [ite_eq_left ho]
      have a3 := (ke_diff hh p v (bl (n := side M h) q)).comp_differentiableOn hv
      exact a3
    · simp only [ite_eq_right ho]
      exact differentiableOn_const _
  exact (a1.fun_add a2).const_mul _

theorem dt_hol (hh : h < N) (p : Par M N) {n : ℕ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → FF M N} (hv : DifferentiableOn ℂ (fun z => MiP.ofF (F z)) U) (v : Lb (side M h) → ℂ) :
    (∀ x, DifferentiableOn ℂ (fun z => dZt p h (F z) 1 v x) U ∧ DifferentiableOn ℂ (fun z => dZt' p h (F z) 1 v x) U) ∧ (∀ b, DifferentiableOn ℂ (fun z => dBt p h (F z) 1 v b) U) := by
  obtain ⟨d1, d2, d3⟩ := dt_diff hh p v
  refine ⟨fun x => ⟨?_, ?_⟩, fun b => ?_⟩
  · have a1 := (d1 x).comp_differentiableOn hv
    exact a1
  · have a1 := (d2 x).comp_differentiableOn hv
    exact a1
  · have a1 := (d3 b).comp_differentiableOn hv
    exact a1

theorem ofF_hol {n : ℕ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → FF M N}
    (h1 : ∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) (h2 : ∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U) : DifferentiableOn ℂ (fun z => MiP.ofF (F z)) U :=
  (differentiableOn_pi.2 fun x => (h1 x).1).prodMk ((differentiableOn_pi.2 fun x => (h1 x).2).prodMk (differentiableOn_pi.2 h2))

/-- the displaced configurations depend holomorphically on the configuration. -/
theorem Stp.dsp_hol (H : Stp p k gM h cD P₀) {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {F : (Fin n → ℂ) → FF M N} (hF : ∀ z ∈ U, p.CritF h (F z) ∧ FBd N h (SysPt _) (fun _ => F z) cD)
    (hv : DifferentiableOn ℂ (fun z => MiP.ofF (F z)) U) (v : Lb (side M h) → ℂ) (hv' : ∀ u, ‖v u‖ ≤ 2 * P₀) :
    (∀ x, DifferentiableOn ℂ (fun z => (p.dsp h (F z) v).ψ x) U ∧ DifferentiableOn ℂ (fun z => (p.dsp h (F z) v).ψ' x) U) ∧ ∀ b, DifferentiableOn ℂ (fun z => (p.dsp h (F z) v).α b) U := by
  have hh' : h + 1 ≤ N := H.hh
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂ := ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) H.hx0).trans H.hx).trans H.hcD2
  have hkc : k.c₂ ≤ k.c₀ / 25 := le_trans (by have := k.Cm_le; have := k.c₂_pos; nlinarith) k.small.1
  have hk0 := k.c₀_pos
  have hcc : cD ≤ k.c₀ / 2 := by have := H.hcD2; linarith
  have hG := fun z hz => H.dsp (hF z hz).1 (hF z hz).2 v hv'
  obtain ⟨d1, d2⟩ := dt_hol H.hh p hv v
  have hG' : ∀ z ∈ U, Crit p.K (h + 1) p.x₀ (p.dsp h (F z) v) (dZt p h (F z) 1 v) (dZt' p h (F z) 1 v) (dBt p h (F z) 1 v) ∧ FBd N (h + 1) (SysPt _) (fun _ => p.dsp h (F z) v) (k.c₀ / 2) := fun z hz => ⟨(hG z hz).1, MiP.FBd.mono' (hG z hz).2.2.1 hcc⟩
  exact H.ho M N (h + 1) H.hd hh' p.K p.x₀ H.hx0 hxx n U (fun z => p.dsp h (F z) v) (fun z => dZt p h (F z) 1 v) (fun z => dZt' p h (F z) 1 v) (fun z => dBt p h (F z) 1 v) hU hG' d1 d2

theorem Stp.act_hol (H : Stp p k gM h cD P₀) {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {F : (Fin n → ℂ) → FF M N} (hF : ∀ z ∈ U, p.CritF h (F z) ∧ FBd N h (SysPt _) (fun _ => F z) cD)
    (hv : DifferentiableOn ℂ (fun z => MiP.ofF (F z)) U) {W : Si (side M (h + 1)) → FF M N → ℂ}
    (hW : ∀ G : (Fin n → ℂ) → FF M N, (∀ z ∈ U, p.CritF (h + 1) (G z) ∧ FBd N (h + 1) (SysPt _) (fun _ => G z) cD) →
      (∀ x, DifferentiableOn ℂ (fun z => (G z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (G z).ψ' x) U) → (∀ b, DifferentiableOn ℂ (fun z => (G z).α b) U) → ∀ q, DifferentiableOn ℂ (fun z => W q (G z)) U)
    (v : Lb (side M h) → ℂ) (hv' : ∀ u, ‖v u‖ ≤ 2 * P₀) : DifferentiableOn ℂ (fun z => p.actS h W (F z) v) U := by
  have hG := fun z hz => H.dsp (hF z hz).1 (hF z hz).2 v hv'
  obtain ⟨g1, g2⟩ := H.dsp_hol hU hF hv v hv'
  have hG2 : ∀ z ∈ U, ElP.Cr p.K (h + 1) p.x₀ (p.dsp h (F z) v) := fun z hz => (hG z hz).2.1
  have a1 : DifferentiableOn ℂ (fun z => ∑ q, ff p h (F z) 1 v q) U := DifferentiableOn.fun_sum fun q _ => ff_hol H.hh p hv v (fun q => ElP.mE_hol H.hh hG2 g1 g2 q) q
  have a2 : DifferentiableOn ℂ (fun z => ∑ q, W q (p.dsp h (F z) v)) U := DifferentiableOn.fun_sum fun q _ => hW (fun z => p.dsp h (F z) v) (fun z hz => ⟨(hG z hz).2.1, (hG z hz).2.2.1⟩) g1 g2 q
  exact (a1.fun_add a2).congr fun z hz => H.act (hF z hz).1 (hF z hz).2 W v hv'

theorem Stp.hol (H : Stp p k gM h cD P₀) {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {F : (Fin n → ℂ) → FF M N} (hF : ∀ z ∈ U, p.CritF h (F z) ∧ FBd N h (SysPt _) (fun _ => F z) cD)
    (h1 : ∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) (h2 : ∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U) {W : Si (side M (h + 1)) → FF M N → ℂ}
    (hW : ∀ G : (Fin n → ℂ) → FF M N, (∀ z ∈ U, p.CritF (h + 1) (G z) ∧ FBd N (h + 1) (SysPt _) (fun _ => G z) cD) →
      (∀ x, DifferentiableOn ℂ (fun z => (G z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (G z).ψ' x) U) → (∀ b, DifferentiableOn ℂ (fun z => (G z).α b) U) → ∀ q, DifferentiableOn ℂ (fun z => W q (G z)) U)
    (y : Lb (side M h) → ℝ) : DifferentiableOn ℂ (fun z => p.wgF h W (F z) y) U := by
  have hact := H.act_hol hU hF (ofF_hol h1 h2) hW
  unfold Par.wgF
  rcases wgF_cases H.hw y with hw | hv'
  · rw [hw]; simp only [Complex.ofReal_zero, zero_mul]; exact differentiableOn_const _
  · exact (((hact _ hv').fun_sub (hact 0 (zero_le H.hP))).fun_neg.cexp).const_mul _

/-- continuity of the integrand in a parameter of the interactions. -/
theorem Stp.cont (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) {S : Set ℝ} {W : ℝ → Si (side M (h + 1)) → FF M N → ℂ}
    (hW : ∀ (G : FF M N) q, p.CritF (h + 1) G → FBd N (h + 1) (SysPt _) (fun _ => G) cD → ContinuousOn (fun r => W r q G) S) (y : Lb (side M h) → ℝ) : ContinuousOn (fun r => p.wgF h (W r) F y) S := by
  have hact : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ ≤ 2 * P₀) → ContinuousOn (fun r => p.actS h (W r) F v) S := fun v hv => by
    obtain ⟨-, a2, a3, -⟩ := H.dsp hF hFb v hv
    simp only [H.act hF hFb _ v hv]
    exact continuousOn_const.add (continuousOn_finsetSum _ fun q _ => hW _ q a2 a3)
  unfold Par.wgF
  rcases wgF_cases H.hw y with hw | hv'
  · rw [hw]; simp only [Complex.ofReal_zero, zero_mul]; exact continuousOn_const
  · exact continuousOn_const.mul ((hact _ hv').sub (hact 0 (zero_le H.hP))).neg.cexp

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {gM : ℝ} {k : MinC}

/-! ## Part 16: norms, holomorphy and continuity of the densities -/

/-- the conclusion of `core` at one step. -/
def CorP (p : Par M N) (h : ℕ) (g cD C₁ B C₀ : ℝ) : Prop :=
  ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF h (F ω)) → FBd N h s F cD →
    ∀ (Wf : s.Om → Si (side M (h + 1)) → FF M N → ℂ) (cW : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ),
      (∀ x α, s.NB x (cW (prj N (h + 1) x) α) (B * C₁ ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / (cD / C₁)) ^ (∑ u, α u) *
        Real.exp (-(4 * (g / 5)) * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)))) →
      (∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < cD / C₁ / p.ek h) → ∀ q ω, HasSum (fun α => cW q α ω * ∏ u, v u ^ α u) (Wf ω q (p.dsp h (F ω) v))) →
        (∀ q, (s.comap (upv N (h + 1))).NB q (fun ω => densF (cbL (n := side M h)) (p.wgF h (Wf ω) (F ω)) q) C₀) ∧
        (∀ q (S : Set ℝ) (om : ℝ → s.Om), (∀ y, ContinuousOn (fun r => p.wgF h (Wf (om r)) (F (om r)) y) S) → ContinuousOn (fun r => densF (cbL (n := side M h)) (p.wgF h (Wf (om r)) (F (om r))) q) S) ∧
        ∀ q (U : Set ℂ) (om : ℂ → s.Om), IsOpen U → (∀ y, DifferentiableOn ℂ (fun r => p.wgF h (Wf (om r)) (F (om r)) y) U) → DifferentiableOn ℂ (fun r => densF (cbL (n := side M h)) (p.wgF h (Wf (om r)) (F (om r))) q) U

/-- the Taylor coefficients of the interactions. -/
def TayP (p : Par M N) (h : ℕ) (g cD C₁ B : ℝ) (W : Si (side M (h + 1)) → FF M N → ℂ) : Prop :=
  ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF h (F ω)) → FBd N h s F cD →
    ∃ cW : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ,
      (∀ x α, s.NB x (cW (prj N (h + 1) x) α) (B * C₁ ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / (cD / C₁)) ^ (∑ u, α u) *
        Real.exp (-(4 * (g / 5)) * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
      (∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < cD / C₁ / p.ek h) → ∀ q ω, HasSum (fun α => cW q α ω * ∏ u, v u ^ α u) (W q (p.dsp h (F ω) v)))

variable {p : Par M N} {g cD C₁ B C₀ P₀ : ℝ} {W : Si (side M (h + 1)) → FF M N → ℂ}

/-- the norms. -/
theorem SS_bd (hh : h < N) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hC : CorP p h g cD C₁ B C₀) (hT : TayP p h g cD C₁ B W) (s : Sys (Si (side M N))) (hs : SysH N h g s) (F : s.Om → FF M N) (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F cD) (x : Si (side M N)) :
    s.NB x (fun ω => p.SS h W (prj N h x) (F ω)) (375 * C₀) := by
  obtain ⟨cW, h1, h2⟩ := hT s hs F hF hFb
  obtain ⟨h3, -, -⟩ := hC s hs F hF hFb (fun _ => W) cW h1 h2
  have h4 : ∀ t : Offs, s.NB x (fun ω => densF (cbL (n := side M h)) (p.wgF h W (F ω)) (pt (n := side M h) (prj N h x) t)) (3 * C₀) := fun t => by
    have h5 : s.NB (upv N (h + 1) (pt (n := side M h) (prj N h x) t)) (fun ω => densF (cbL (n := side M h)) (p.wgF h W (F ω)) (pt (n := side M h) (prj N h x) t)) C₀ := h3 (pt (n := side M h) (prj N h x) t)
    refine MiP.mvb hs hg hg1 hh.le ?_ h5
    rw [MiP.prj_lt hh, prj_upv hh]
    exact AvP.bl_pt (n := side M h) _ _
  refine (Sys.NB.sum (s := s) (q := x) (univ : Finset Offs) fun t _ => h4 t).mono (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e1 : (Fintype.card Offs : ℝ) = 125 := by simp [Offs]
  rw [e1]; ring

/-- a bound for numbers. -/
theorem SS_le (hh : h < N) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hC : CorP p h g cD C₁ B C₀) (hT : TayP p h g cD C₁ B W) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (q : Si (side M h)) :
    ‖p.SS h W q F‖ ≤ 375 * C₀ := by
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) hh.le q
  have h1 := SS_bd hh hg hg1 hC hT (SysPt _) (VaP.sysH_pt h hg) (fun _ => F) (fun _ => hF) hFb x
  rw [hx] at h1
  exact h1.norm_le fun i => i.elim

/-- holomorphy. -/
theorem SS_hol (hO : Osgood) (H : Stp p k gM h cD P₀) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hC : CorP p h g cD C₁ B C₀) (hT : TayP p h g cD C₁ B W) (n : ℕ) (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → FF M N) (hU : IsOpen U)
    (hF : ∀ z ∈ U, p.CritF h (F z) ∧ FBd N h (SysPt _) (fun _ => F z) cD) (h1 : ∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) (h2 : ∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U)
    (hW : ∀ G : (Fin n → ℂ) → FF M N, (∀ z ∈ U, p.CritF (h + 1) (G z) ∧ FBd N (h + 1) (SysPt _) (fun _ => G z) cD) →
      (∀ x, DifferentiableOn ℂ (fun z => (G z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (G z).ψ' x) U) → (∀ b, DifferentiableOn ℂ (fun z => (G z).α b) U) → ∀ q, DifferentiableOn ℂ (fun z => W q (G z)) U)
    (q : Si (side M h)) : DifferentiableOn ℂ (fun z => p.SS h W q (F z)) U := by
  refine hO n U _ hU (fun z hz => ?_) fun z hz i => ?_
  · obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hU z hz
    exact ⟨r, hr, 375 * C₀, fun w hw => SS_le H.hh hg hg1 hC hT (hF w (hr' hw)).1 (hF w (hr' hw)).2 q⟩
  · let D : Type := {w : Fin n → ℂ // w ∈ U}
    let Fm : (SysO (Si (side M N)) D).Om → FF M N := fun ω => F (show D from ω ()).1
    let om : ℂ → (SysO (Si (side M N)) D).Om := fun r _ => if hr : Function.update z i r ∈ U then (⟨_, hr⟩ : D) else (⟨z, hz⟩ : D)
    have hup : Differentiable ℂ fun r : ℂ => Function.update z i r := differentiable_pi.2 fun j => by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact differentiable_id
      · simp only [Function.update_of_ne hj]; exact differentiable_const _
    let U' : Set ℂ := (fun r : ℂ => Function.update z i r) ⁻¹' U
    have hU' : IsOpen U' := hU.preimage hup.continuous
    have hom : ∀ r ∈ U', Fm (om r) = F (Function.update z i r) := fun r hr => by
      show F (show D from om r ()).1 = _
      have hr' : Function.update z i r ∈ U := hr
      have : om r () = (⟨_, hr'⟩ : D) := dite_eq_left hr'
      rw [this]
    have hs := sysO_H (M := M) (N := N) h hg D
    have hFm : ∀ ω, p.CritF h (Fm ω) := fun ω => (hF _ (show D from ω ()).2).1
    have hFb : FBd N h (SysO (Si (side M N)) D) Fm cD := sysO_FBd H.hcD0.le fun ω => (hF _ (show D from ω ()).2).2
    obtain ⟨cW, c1, c2⟩ := hT _ hs Fm hFm hFb
    obtain ⟨-, -, h3⟩ := hC _ hs Fm hFm hFb (fun _ => W) cW c1 c2
    have h4 : ∀ q', DifferentiableOn ℂ (fun r => densF (cbL (n := side M h)) (p.wgF h W (F (Function.update z i r))) q') U' := fun q' => by
      refine (h3 q' U' om hU' fun y => ?_).congr fun r hr => ?_
      · have h5 := (H.hol hU hF h1 h2 hW y).comp hup.differentiableOn (s := U') fun r hr => hr
        refine h5.congr fun r hr => ?_
        show p.wgF h W (Fm (om r)) y = p.wgF h W (F (Function.update z i r)) y
        rw [hom r hr]
      · show _ = densF _ (p.wgF h W (Fm (om r))) q'
        rw [hom r hr]
    have h6 : DifferentiableOn ℂ (fun r => p.SS h W q (F (Function.update z i r))) U' := DifferentiableOn.fun_sum fun t _ => h4 _
    exact h6.differentiableAt (hU'.mem_nhds (by show Function.update z i (z i) ∈ U; rwa [Function.update_eq_self]))

/-- continuity in a parameter of the interactions. -/
theorem SS_cont (H : Stp p k gM h cD P₀) (hg : 0 ≤ g) (hC : CorP p h g cD C₁ B C₀) (hB : 0 ≤ B) (hC₁ : 0 < C₁) {S : Set ℝ} {W : ℝ → Si (side M (h + 1)) → FF M N → ℂ} (hT : ∀ r ∈ S, TayP p h g cD C₁ B (W r))
    (hW : ∀ (G : FF M N) q, p.CritF (h + 1) G → FBd N (h + 1) (SysPt _) (fun _ => G) cD → ContinuousOn (fun r => W r q G) S) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (q : Si (side M h)) :
    ContinuousOn (fun r => p.SS h (W r) q F) S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · exact continuousOn_empty _
  have hek := ek_pos p h H.he
  have hcD := H.hcD0
  let D : Type := {r : ℝ // r ∈ S}
  let s := SysO (Si (side M N)) D
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  choose c c1 c2 using fun r : D => hT r.1 r.2 (SysPt _) (VaP.sysH_pt h hg) (fun _ => F) (fun _ => hF) hFb
  let om : ℝ → s.Om := fun r _ => if hr : r ∈ S then (⟨r, hr⟩ : D) else (⟨r₀, hr₀⟩ : D)
  have hom : ∀ r ∈ S, (show D from om r ()).1 = r := fun r hr => by
    have : om r () = (⟨r, hr⟩ : D) := dite_eq_left hr
    rw [this]
  obtain ⟨-, h3, -⟩ := hC s (sysO_H h hg D) (fun _ => F) (fun _ => hF) (sysO_FBd hcD.le fun _ => hFb) (fun ω => W (show D from ω ()).1) (fun q α ω => c (show D from ω ()) q α ω₀)
    (fun x α => sysO_NB x (by positivity) fun ω => (c1 (show D from ω ()) x α).norm_le ω₀) (fun v hv q ω => c2 (show D from ω ()) v hv q ω₀)
  refine continuousOn_finsetSum _ fun t _ => ?_
  refine (h3 (pt (n := side M h) q t) S om fun y => ?_).congr fun r hr => ?_
  · refine (H.cont hF hFb hW y).congr fun r hr => ?_
    show p.wgF h (W (show D from om r ()).1) F y = _
    rw [hom r hr]
  · show _ = densF _ (p.wgF h (W (show D from om r ()).1) F) _
    rw [hom r hr]

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {gM : ℝ} {k : MinC}
variable {p : Par M N} {g cD C₁ B C₀ P₀ : ℝ} {W : Si (side M (h + 1)) → FF M N → ℂ}

/-! ## Part 17: the densities under orthogonal changes of the labels -/

theorem densF_iso {Q L Q' L' : Type} [Fintype L] [Fintype L'] {cb : L → Q} {cb' : L' → Q'} (R : (L → ℝ) ≃ₗ[ℝ] (L' → ℝ)) (hR : ∀ y, ∑ u, R y u ^ 2 = ∑ u, y u ^ 2) {q : Q} {q' : Q'}
    (hS : ∀ y, ∑ u ∈ univ.filter (fun u => cb' u = q'), R y u ^ 2 = ∑ u ∈ univ.filter (fun u => cb u = q), y u ^ 2) (hc : (univ.filter fun u => cb' u = q').card = (univ.filter fun u => cb u = q).card)
    {w : (L → ℝ) → ℂ} {w' : (L' → ℝ) → ℂ} (hw : ∀ y, w' (R y) = w y) : densF cb' w' q' = densF cb w q := by
  have hR' : ∀ y, R y ⬝ᵥ R y = y ⬝ᵥ y := fun y => by
    have := hR y
    simp only [pow_two] at this
    exact this
  unfold densF
  simp only [StepP.iso_int R hR', hw, hR, hS, hc]

/-- the covariance of the densities of a step. -/
theorem cov (hP : 1 ≤ P₀) (hw : IsWin (p.chi h) P₀) {F F' : FF M N} (R : (Lb (side M h) → ℝ) ≃ₗ[ℝ] (Lb (side M h) → ℝ)) (hR : ∀ y, ∑ u, R y u ^ 2 = ∑ u, y u ^ 2) (hwin : ∀ y, (∏ q, p.win h q (R y) : ℝ) = ∏ q, p.win h q y)
    (hact : ∀ y : Lb (side M h) → ℝ, (∀ u, ‖((y u : ℝ) : ℂ)‖ ≤ 2 * P₀) → (∀ u, ‖((R y u : ℝ) : ℂ)‖ ≤ 2 * P₀) → p.actS h W F' (fun u => ((R y u : ℝ) : ℂ)) = p.actS h W F (fun u => ((y u : ℝ) : ℂ))) {q q' : Si (side M (h + 1))}
    (hS : ∀ y, ∑ u ∈ univ.filter (fun u : Lb (side M h) => cbL u = q'), R y u ^ 2 = ∑ u ∈ univ.filter (fun u : Lb (side M h) => cbL u = q), y u ^ 2)
    (hc : (univ.filter fun u : Lb (side M h) => cbL u = q').card = (univ.filter fun u : Lb (side M h) => cbL u = q).card) :
    densF (cbL (n := side M h)) (p.wgF h W F') q' = densF (cbL (n := side M h)) (p.wgF h W F) q := by
  refine densF_iso R hR (fun y => by convert hS y) (by convert hc) fun y => ?_
  unfold Par.wgF
  rw [hwin]
  rcases wgF_cases hw y with h0 | h1
  · rw [h0]; simp
  · rcases wgF_cases hw (R y) with h2 | h2
    · rw [hwin] at h2; rw [h2]; simp
    · have h3 := hact 0 (fun u => by simp; linarith) (fun u => by rw [map_zero]; simp; linarith)
      have e0 : (fun u => (((0 : Lb (side M h) → ℝ) u : ℝ) : ℂ)) = (0 : Lb (side M h) → ℂ) := by funext u; simp
      have e1 : (fun u => ((R (0 : Lb (side M h) → ℝ) u : ℝ) : ℂ)) = (0 : Lb (side M h) → ℂ) := by rw [map_zero]; exact e0
      rw [e0, e1] at h3
      rw [hact y h1 h2, h3]

/-! ## Part 18: charge conjugation -/

theorem HH_neg {δ Mc : ℝ} (K : GKer M N δ Mc) (i : ℕ) (B : Bf M i) (b : Bo (side M N)) : K.HH i (-B) b = -K.HH i B b := by
  simp only [GKer.HH, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
theorem DD_neg {δ Mc : ℝ} (K : GKer M N δ Mc) (i : ℕ) (J : Bf M N) (b : Bo (side M N)) : K.DD i (-J) b = -K.DD i J b := by
  simp only [GKer.DD, GKer.HH, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem curJ_conj {i : ℕ} (hi : i ≤ N) (F : FF M N) (ζ ζ' : Sc M i) : curJ i F.conj ζ' ζ = -curJ i F ζ ζ' := by
  funext e
  have e1 : ∀ a : ℂ, Complex.exp (Complex.I * -a) = Complex.exp (-Complex.I * a) := MiP.exn
  have e2 : ∀ a : ℂ, Complex.exp (-Complex.I * -a) = Complex.exp (Complex.I * a) := MiP.exn'
  have h1 : ∑ x, th N i (Pi.single e 1) x * ((ζ (prj N i x) - mea N i F.α F.ψ (prj N i x)) * Complex.exp (-Complex.I * th N i F.α x) * F.ψ' x - (ζ' (prj N i x) - mea N i (-F.α) F.ψ' (prj N i x)) * Complex.exp (Complex.I * th N i F.α x) * F.ψ x) =
      -∑ x, th N i (Pi.single e 1) x * ((ζ' (prj N i x) - mea N i (-F.α) F.ψ' (prj N i x)) * Complex.exp (Complex.I * th N i F.α x) * F.ψ x - (ζ (prj N i x) - mea N i F.α F.ψ (prj N i x)) * Complex.exp (-Complex.I * th N i F.α x) * F.ψ' x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [Pi.neg_apply]
  unfold curJ
  simp only [FF.conj, neg_neg, Pi.neg_apply, AlP.th_neg hi, e1, e2]
  rw [h1]; ring

theorem crit_conj {δ Mc : ℝ} {K : GKer M N δ Mc} {i : ℕ} (hi : i ≤ N) {x₀ : ℝ} {F : FF M N} {ζ ζ' : Sc M i} {a : Bf M i} (H : Crit K i x₀ F ζ ζ' a) : Crit K i x₀ F.conj ζ' ζ (-a) where
  avg := by show Qb N i (-F.α) = -a; rw [AlP.Qb_neg hi, H.avg]
  top e x := ⟨(H.top e x).2, (H.top e x).1⟩
  sca e x := ⟨(H.sca e x).2, by show eqS i x₀ (- -F.α) F.ψ F.ψ' ζ x = 0; rw [neg_neg]; exact (H.sca e x).1⟩
  lnd b := by
    rw [curJ_conj hi, HH_neg, DD_neg]
    show -F.α b = _
    rw [H.lnd b]; ring

theorem fbd_conj {i : ℕ} {F : FF M N} {c : ℝ} (H : FBd N i (SysPt _) (fun _ => F) c) : FBd N i (SysPt _) (fun _ => F.conj) c :=
  ⟨H.ψ'_le, H.ψ_le, H.dψ'_le, fun b => by have := H.dψ_le b; show (SysPt _).NB b.1 (fun _ => dif (- -F.α) F.ψ b) _; rw [neg_neg]; exact this, fun b => (H.α_le b).neg, fun b ν => (H.dα_le b ν).neg.congr fun _ => by show -F.α _ - -F.α _ = -(F.α _ - F.α _); ring⟩

/-- a change of the signs of the labels. -/
def sgE {L : Type} (σ : L → ℝ) (hσ : ∀ u, σ u * σ u = 1) : (L → ℝ) ≃ₗ[ℝ] (L → ℝ) :=
  LinearEquiv.ofInvolutive { toFun := fun y u => σ u * y u, map_add' := fun y y' => by funext u; exact mul_add _ _ _, map_smul' := fun r y => by funext u; show σ u * (r * y u) = r * (σ u * y u); ring }
    fun y => by funext u; show σ u * (σ u * y u) = y u; rw [← mul_assoc, hσ, one_mul]

theorem sgE_apply {L : Type} (σ : L → ℝ) (hσ : ∀ u, σ u * σ u = 1) (y : L → ℝ) (u : L) : sgE σ hσ y u = σ u * y u := rfl

/-- the signs of charge conjugation. -/
def sC {n : ℕ} : Lb n → ℝ
  | Sum.inl (_, i) => if i = 0 then 1 else -1
  | Sum.inr _ => -1

theorem sC_sq {n : ℕ} (u : Lb n) : sC u * sC u = 1 := by
  rcases u with ⟨x, i⟩ | b
  · show (if i = 0 then (1 : ℝ) else -1) * (if i = 0 then (1 : ℝ) else -1) = 1
    split_ifs <;> norm_num
  · show (-1 : ℝ) * -1 = 1; norm_num

theorem sC_abs {n : ℕ} (u : Lb n) : |sC u| = 1 := by
  have := sC_sq u
  rw [← abs_mul_abs_self] at this
  nlinarith [abs_nonneg (sC u)]

/-- the data of the conjugate configuration, displaced by the changed labels. -/
theorem dZ_conj (F : FF M N) (v : Lb (side M h) → ℂ) :
    dZt p h F.conj 1 (fun u => (sC u : ℂ) * v u) = dZt' p h F 1 v ∧ dZt' p h F.conj 1 (fun u => (sC u : ℂ) * v u) = dZt p h F 1 v := by
  have h0 : ∀ x : Si (5 * side M h), ((sC (Sum.inl (x, 0) : Lb (side M h)) : ℝ) : ℂ) = 1 := fun x => by simp [sC]
  have h1 : ∀ x : Si (5 * side M h), ((sC (Sum.inl (x, 1) : Lb (side M h)) : ℝ) : ℂ) = -1 := fun x => by simp [sC]
  constructor
  · funext x
    unfold dZt dZt' dsZ dsZ'
    show 1 * F.conj.dat (h + 1) p.x₀ x + (p.ep h : ℂ) * (((sC (Sum.inl (x, 0) : Lb (side M h)) : ℝ) : ℂ) * v (Sum.inl (x, 0)) + Complex.I * (((sC (Sum.inl (x, 1) : Lb (side M h)) : ℝ) : ℂ) * v (Sum.inl (x, 1)))) = _
    rw [h0 x, h1 x, ElP.dat_conj]; ring
  · funext x
    unfold dZt dZt' dsZ dsZ'
    show 1 * F.conj.dat' (h + 1) p.x₀ x + (p.ep h : ℂ) * (((sC (Sum.inl (x, 0) : Lb (side M h)) : ℝ) : ℂ) * v (Sum.inl (x, 0)) - Complex.I * (((sC (Sum.inl (x, 1) : Lb (side M h)) : ℝ) : ℂ) * v (Sum.inl (x, 1)))) = _
    rw [h0 x, h1 x, ElP.dat'_conj]; ring

theorem dB_conj (hh : h < N) (F : FF M N) (v : Lb (side M h) → ℂ) : dBt p h F.conj 1 (fun u => (sC u : ℂ) * v u) = -dBt p h F 1 v := by
  funext b
  rw [Pi.neg_apply]
  unfold dBt dsB
  have e1 : (fun b : frB (side M h) => ((sC (Sum.inr b : Lb (side M h)) : ℝ) : ℂ) * v (Sum.inr b)) = fun b => (-1 : ℂ) * v (Sum.inr b) := by funext b; simp [sC]
  have e2 : Qb N (h + 1) F.conj.α b = -Qb N (h + 1) F.α b := by show Qb N (h + 1) (-F.α) b = _; rw [AlP.Qb_neg hh]; rfl
  rw [e1, VaP.extB_smul (n := side M h), e2]; ring

theorem kerE_conj (ζ₁ ζ₁' : Sc M (h + 1)) (ζ ζ' : Sc M h) (α : Bf M N) (z : Si (side M h)) : kerE N h (-α) ζ₁' ζ₁ ζ' ζ z = kerE N h α ζ₁ ζ₁' ζ ζ' z := by
  unfold kerE; rw [neg_neg, mul_comm (rsd N h (-α) ζ₁' ζ' z)]

theorem hv_conj {v : Lb (side M h) → ℂ} (hv : ∀ u, ‖v u‖ ≤ 2 * P₀) : ∀ u, ‖(sC u : ℂ) * v u‖ ≤ 2 * P₀ := fun u => by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sC_abs, one_mul]; exact hv u

theorem critF_conj (hh : h ≤ N) {F : FF M N} (hF : p.CritF h F) : p.CritF h F.conj := by
  have h1 := crit_conj hh hF
  have e : Qb N h F.conj.α = -Qb N h F.α := AlP.Qb_neg hh _
  unfold Par.CritF
  rw [ElP.dat_conj, ElP.dat'_conj, e]; exact h1

/-- two displaced configurations with the same data are equal. -/
theorem Stp.uniq (H : Stp p k gM h cD P₀) {G G' : FF M N} {ζ ζ' : Sc M (h + 1)} {a : Bf M (h + 1)} (h1 : Crit p.K (h + 1) p.x₀ G ζ ζ' a) (h2 : Crit p.K (h + 1) p.x₀ G' ζ ζ' a)
    (b1 : FBd N (h + 1) (SysPt _) (fun _ => G) cD) (b2 : FBd N (h + 1) (SysPt _) (fun _ => G') cD) : G = G' := by
  have hh := H.hh
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂ := ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) H.hx0).trans H.hx).trans H.hcD2
  have hcc : cD ≤ k.c₀ := H.hcD2.trans k.c₂_le
  exact (H.f1 M N (h + 1) H.hd hh p.K p.x₀ H.hx0 hxx).2 _ _ _ _ _ h1 h2 (MiP.FBd.mono' b1 hcc) (MiP.FBd.mono' b2 hcc)

theorem dsp_conj (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ ≤ 2 * P₀) :
    p.dsp h F.conj (fun u => (sC u : ℂ) * v u) = (p.dsp h F v).conj := by
  obtain ⟨a1, -, a3, -⟩ := H.dsp hF hFb v hv
  obtain ⟨b1, -, b3, -⟩ := H.dsp (critF_conj H.hh.le hF) (fbd_conj hFb) _ (hv_conj hv)
  rw [(dZ_conj F v).1, (dZ_conj F v).2, dB_conj H.hh] at b1
  exact H.uniq b1 (crit_conj H.hh a1) b3 (fbd_conj a3)

theorem EE_congr {G G' : FF M N} {α α' : Bf M N} {ζ₁ ζ₁' ξ₁ ξ₁' : Sc M (h + 1)} {ζ ζ' ξ ξ' : Sc M h} {q q' : Si (side M (h + 1))} (h1 : mE (h + 1) p.x₀ G' q' = mE (h + 1) p.x₀ G q) (h2 : off (n := side M h) q' = off (n := side M h) q)
    (h3 : kerE N h α' ξ₁ ξ₁' ξ ξ' (bl (n := side M h) q') = kerE N h α ζ₁ ζ₁' ζ ζ' (bl (n := side M h) q)) : EE p h G' α' ξ₁ ξ₁' ξ ξ' q' = EE p h G α ζ₁ ζ₁' ζ ζ' q := by
  unfold EE; rw [h1, h2, h3]

theorem ff_conj {F : FF M N} {v : Lb (side M h) → ℂ} (key : p.dsp h F.conj (fun u => (sC u : ℂ) * v u) = (p.dsp h F v).conj) (q : Si (side M (h + 1))) :
    ff p h F.conj 1 (fun u => (sC u : ℂ) * v u) q = ff p h F 1 v q := by
  refine EE_congr ?_ rfl ?_
  · rw [dspt_one, dspt_one, key, ElP.mE_conj]
  · rw [(dZ_conj F v).1, (dZ_conj F v).2, one_smul, one_smul]
    simp only [one_mul, ElP.dat_conj, ElP.dat'_conj]
    exact kerE_conj _ _ _ _ _ _

theorem act_conj (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (hW : ∀ G : FF M N, p.CritF (h + 1) G → FBd N (h + 1) (SysPt _) (fun _ => G) cD → ∀ q, W q G.conj = W q G)
    (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ ≤ 2 * P₀) : p.actS h W F.conj (fun u => (sC u : ℂ) * v u) = p.actS h W F v := by
  obtain ⟨-, a2, a3, -⟩ := H.dsp hF hFb v hv
  have key := dsp_conj H hF hFb v hv
  rw [H.act (critF_conj H.hh.le hF) (fbd_conj hFb) W _ (hv_conj hv), H.act hF hFb W v hv, key]
  have e1 : ∑ q, ff p h F.conj 1 (fun u => (sC u : ℂ) * v u) q = ∑ q, ff p h F 1 v q := Finset.sum_congr rfl fun q _ => ff_conj key q
  have e2 : ∑ q, W q (p.dsp h F v).conj = ∑ q, W q (p.dsp h F v) := Finset.sum_congr rfl fun q _ => hW _ a2 a3 q
  rw [e1, e2]

theorem win_congr {q q' : Si (side M (h + 1))} {y y' : Lb (side M h) → ℝ} (h1 : y' (Sum.inl (q', 0)) ^ 2 + y' (Sum.inl (q', 1)) ^ 2 = y (Sum.inl (q, 0)) ^ 2 + y (Sum.inl (q, 1)) ^ 2) (e : frB (side M h) ≃ frB (side M h))
    (he : ∀ b, (e b).1.1 = q' ↔ b.1.1 = q) (h2 : ∀ b, |y' (Sum.inr (e b))| = |y (Sum.inr b)|) : p.win h q' y' = p.win h q y := by
  unfold Par.win
  rw [h1]
  congr 1
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [h2]
  by_cases hb : b.1.1 = q
  · rw [ite_eq_left hb, ite_eq_left ((he b).2 hb)]
  · rw [ite_eq_right hb, ite_eq_right fun h => hb ((he b).1 h)]

theorem dens_conj (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (hW : ∀ G : FF M N, p.CritF (h + 1) G → FBd N (h + 1) (SysPt _) (fun _ => G) cD → ∀ q, W q G.conj = W q G)
    (q : Si (side M (h + 1))) : densF (cbL (n := side M h)) (p.wgF h W F.conj) q = densF (cbL (n := side M h)) (p.wgF h W F) q := by
  have hsq : ∀ (y : Lb (side M h) → ℝ) u, sgE sC sC_sq y u ^ 2 = y u ^ 2 := fun y u => by rw [sgE_apply, mul_pow, pow_two (sC u), sC_sq, one_mul]
  have hab : ∀ (y : Lb (side M h) → ℝ) u, |sgE sC sC_sq y u| = |y u| := fun y u => by rw [sgE_apply, abs_mul, sC_abs, one_mul]
  refine cov H.hP H.hw (sgE sC sC_sq) (fun y => Finset.sum_congr rfl fun u _ => hsq y u) (fun y => Finset.prod_congr rfl fun x _ => ?_) (fun y hy _ => ?_) (fun y => Finset.sum_congr rfl fun u _ => hsq y u) rfl
  · exact win_congr (by rw [hsq, hsq]) (Equiv.refl _) (fun b => Iff.rfl) fun b => hab y _
  · have := act_conj H hF hFb hW (fun u => ((y u : ℝ) : ℂ)) hy
    rw [← this]
    congr 1; funext u
    rw [sgE_apply, Complex.ofReal_mul]

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {gM : ℝ} {k : MinC}
variable {p : Par M N} {g cD C₁ B C₀ P₀ : ℝ} {W : Si (side M (h + 1)) → FF M N → ℂ}

/-! ## Part 19: gauge transformations of the data and of the kernel -/

theorem dat_gt {i : ℕ} (hi : i ≤ N) (x₀ : ℝ) (α : Bf M N) (ψ ψ' l : Sc M N) (y : Si (side M i)) :
    PaperLean.dat N i x₀ (α + AlP.gr l) (ElP.gsc l ψ) (ElP.gsc (-l) ψ') y = Complex.exp (-Complex.I * AlP.Mn N i l y) * PaperLean.dat N i x₀ α ψ ψ' y := by
  unfold PaperLean.dat
  rw [← ElP.mea_gt hi]
  congr 1
  funext x
  rw [ElP.lapA_gt, ElP.gsc_neg]
  unfold ElP.gsc
  linear_combination ((25 : ℝ) ^ (N - i) / pin (N - i) : ℝ) * (4 * (lamR : ℂ) * (ψ' x * ψ x) * (Complex.exp (-Complex.I * l x) * ψ x)) * ElP.e3 (l x)

theorem dat_gtr {i : ℕ} (hi : i ≤ N) (x₀ : ℝ) (F : FF M N) (l : Sc M N) (y : Si (side M i)) :
    (ElP.gtr F l).dat i x₀ y = Complex.exp (-Complex.I * AlP.Mn N i l y) * F.dat i x₀ y ∧ (ElP.gtr F l).dat' i x₀ y = Complex.exp (Complex.I * AlP.Mn N i l y) * F.dat' i x₀ y := by
  refine ⟨dat_gt hi x₀ F.α F.ψ F.ψ' l y, ?_⟩
  have h1 := dat_gt hi x₀ (-F.α) F.ψ' F.ψ (-l) y
  rw [neg_neg, ← ElP.neg_gr, ElP.Mn_neg hi] at h1
  refine h1.trans ?_
  congr 2
  rw [Pi.neg_apply]; ring

theorem phs_gt (hh : h < N) (α : Bf M N) (l : Sc M N) (x : Si (side M (h + 1))) :
    phs N h (α + AlP.gr l) x = phs N h α x + (AlP.Mn N (h + 1) l x - AlP.Mn N h l (bl (n := side M h) x)) := by
  obtain ⟨x', rfl⟩ := MiP.fib_ne (M := M) (Nat.succ_le_of_lt hh) x
  have h1 := AlP.th_lt hh α x'
  have h2 := AlP.th_lt hh (α + AlP.gr l) x'
  rw [ElP.th_gt hh.le, ElP.th_gt hh, h1, AlP.prj_lt hh] at h2
  linear_combination -h2

theorem rsd_gt (hh : h < N) (α : Bf M N) (l : Sc M N) (ζ₁ : Sc M (h + 1)) (ζ : Sc M h) (z : Si (side M h)) :
    rsd N h (α + AlP.gr l) (fun x => Complex.exp (-Complex.I * AlP.Mn N (h + 1) l x) * ζ₁ x) (fun z => Complex.exp (-Complex.I * AlP.Mn N h l z) * ζ z) z = Complex.exp (-Complex.I * AlP.Mn N h l z) * rsd N h α ζ₁ ζ z := by
  unfold rsd
  have h1 : ∀ t : Offs, Complex.exp (Complex.I * phs N h (α + AlP.gr l) (pt (n := side M h) z t)) * (Complex.exp (-Complex.I * AlP.Mn N (h + 1) l (pt (n := side M h) z t)) * ζ₁ (pt (n := side M h) z t)) =
      Complex.exp (-Complex.I * AlP.Mn N h l z) * (Complex.exp (Complex.I * phs N h α (pt (n := side M h) z t)) * ζ₁ (pt (n := side M h) z t)) := fun t => by
    rw [phs_gt hh, AvP.bl_pt (n := side M h), ← mul_assoc, ← mul_assoc, ElP.e1]
  simp only [h1]
  rw [← Finset.mul_sum]; ring

theorem kerE_gt (hh : h < N) (α : Bf M N) (l : Sc M N) (ζ₁ ζ₁' : Sc M (h + 1)) (ζ ζ' : Sc M h) (z : Si (side M h)) :
    kerE N h (α + AlP.gr l) (fun x => Complex.exp (-Complex.I * AlP.Mn N (h + 1) l x) * ζ₁ x) (fun x => Complex.exp (Complex.I * AlP.Mn N (h + 1) l x) * ζ₁' x) (fun z => Complex.exp (-Complex.I * AlP.Mn N h l z) * ζ z)
      (fun z => Complex.exp (Complex.I * AlP.Mn N h l z) * ζ' z) z = kerE N h α ζ₁ ζ₁' ζ ζ' z := by
  unfold kerE
  rw [rsd_gt hh, ElP.neg_gr]
  have h1 := rsd_gt hh (-α) (-l) ζ₁' ζ' z
  have e : ∀ a : ℂ, -Complex.I * -a = Complex.I * a := fun a => by ring
  simp only [ElP.Mn_neg hh.le, ElP.Mn_neg (Nat.succ_le_of_lt hh), Pi.neg_apply, e] at h1
  rw [h1, ElP.e6]

/-! ## Part 20: rotations of the scalar labels -/

section rot

variable {n : ℕ} [NeZero n]

/-- the scalar labels at `x` rotated by the angle `-λ x`, for complex and for real labels. -/
def rotC (lam : Si (5 * n) → ℝ) (v : Lb n → ℂ) : Lb n → ℂ
  | Sum.inl (x, i) => if i = 0 then (Real.cos (lam x) : ℂ) * v (Sum.inl (x, 0)) + (Real.sin (lam x) : ℂ) * v (Sum.inl (x, 1)) else (Real.cos (lam x) : ℂ) * v (Sum.inl (x, 1)) - (Real.sin (lam x) : ℂ) * v (Sum.inl (x, 0))
  | Sum.inr b => v (Sum.inr b)
def rotR (lam : Si (5 * n) → ℝ) (v : Lb n → ℝ) : Lb n → ℝ
  | Sum.inl (x, i) => if i = 0 then Real.cos (lam x) * v (Sum.inl (x, 0)) + Real.sin (lam x) * v (Sum.inl (x, 1)) else Real.cos (lam x) * v (Sum.inl (x, 1)) - Real.sin (lam x) * v (Sum.inl (x, 0))
  | Sum.inr b => v (Sum.inr b)

theorem rotR0 (lam : Si (5 * n) → ℝ) (v : Lb n → ℝ) (x : Si (5 * n)) : rotR lam v (Sum.inl (x, 0)) = Real.cos (lam x) * v (Sum.inl (x, 0)) + Real.sin (lam x) * v (Sum.inl (x, 1)) := by simp [rotR]
theorem rotR1 (lam : Si (5 * n) → ℝ) (v : Lb n → ℝ) (x : Si (5 * n)) : rotR lam v (Sum.inl (x, 1)) = Real.cos (lam x) * v (Sum.inl (x, 1)) - Real.sin (lam x) * v (Sum.inl (x, 0)) := by simp [rotR]
theorem rotC0 (lam : Si (5 * n) → ℝ) (v : Lb n → ℂ) (x : Si (5 * n)) : rotC lam v (Sum.inl (x, 0)) = (Real.cos (lam x) : ℂ) * v (Sum.inl (x, 0)) + (Real.sin (lam x) : ℂ) * v (Sum.inl (x, 1)) := by simp [rotC]
theorem rotC1 (lam : Si (5 * n) → ℝ) (v : Lb n → ℂ) (x : Si (5 * n)) : rotC lam v (Sum.inl (x, 1)) = (Real.cos (lam x) : ℂ) * v (Sum.inl (x, 1)) - (Real.sin (lam x) : ℂ) * v (Sum.inl (x, 0)) := by simp [rotC]

theorem rot_cast (lam : Si (5 * n) → ℝ) (v : Lb n → ℝ) (u : Lb n) : ((rotR lam v u : ℝ) : ℂ) = rotC lam (fun u => ((v u : ℝ) : ℂ)) u := by
  rcases u with ⟨x, i⟩ | b
  · fin_cases i
    · show ((rotR lam v (Sum.inl (x, 0)) : ℝ) : ℂ) = rotC lam _ (Sum.inl (x, 0))
      rw [rotR0, rotC0]; push_cast; ring
    · show ((rotR lam v (Sum.inl (x, 1)) : ℝ) : ℂ) = rotC lam _ (Sum.inl (x, 1))
      rw [rotR1, rotC1]; push_cast; ring
  · rfl

theorem rot_inv (lam mu : Si (5 * n) → ℝ) (hm : ∀ x, mu x = -lam x) (v : Lb n → ℝ) : rotR mu (rotR lam v) = v := by
  funext u
  rcases u with ⟨x, i⟩ | b
  · have h := Real.sin_sq_add_cos_sq (lam x)
    fin_cases i
    · show rotR mu (rotR lam v) (Sum.inl (x, 0)) = v (Sum.inl (x, 0))
      rw [rotR0, rotR0, rotR1, hm, Real.cos_neg, Real.sin_neg]; linear_combination v (Sum.inl (x, 0)) * h
    · show rotR mu (rotR lam v) (Sum.inl (x, 1)) = v (Sum.inl (x, 1))
      rw [rotR1, rotR0, rotR1, hm, Real.cos_neg, Real.sin_neg]; linear_combination v (Sum.inl (x, 1)) * h
  · rfl

def rotE (lam : Si (5 * n) → ℝ) : (Lb n → ℝ) ≃ₗ[ℝ] (Lb n → ℝ) where
  toFun := rotR lam
  invFun := rotR fun x => -lam x
  left_inv := rot_inv lam _ fun _ => rfl
  right_inv := rot_inv _ lam fun _ => (neg_neg _).symm
  map_add' v w := by
    funext u
    rcases u with ⟨x, i⟩ | b
    · fin_cases i
      · show rotR lam (v + w) (Sum.inl (x, 0)) = rotR lam v (Sum.inl (x, 0)) + rotR lam w (Sum.inl (x, 0))
        simp only [rotR0, Pi.add_apply]; ring
      · show rotR lam (v + w) (Sum.inl (x, 1)) = rotR lam v (Sum.inl (x, 1)) + rotR lam w (Sum.inl (x, 1))
        simp only [rotR1, Pi.add_apply]; ring
    · rfl
  map_smul' r w := by
    funext u
    rcases u with ⟨x, i⟩ | b
    · fin_cases i
      · show rotR lam (r • w) (Sum.inl (x, 0)) = r * rotR lam w (Sum.inl (x, 0))
        simp only [rotR0, Pi.smul_apply, smul_eq_mul]; ring
      · show rotR lam (r • w) (Sum.inl (x, 1)) = r * rotR lam w (Sum.inl (x, 1))
        simp only [rotR1, Pi.smul_apply, smul_eq_mul]; ring
    · rfl

theorem rotE_apply (lam : Si (5 * n) → ℝ) (v : Lb n → ℝ) : rotE lam v = rotR lam v := rfl

theorem rot_two (lam : Si (5 * n) → ℝ) (v : Lb n → ℝ) (x : Si (5 * n)) : rotR lam v (Sum.inl (x, 0)) ^ 2 + rotR lam v (Sum.inl (x, 1)) ^ 2 = v (Sum.inl (x, 0)) ^ 2 + v (Sum.inl (x, 1)) ^ 2 := by
  rw [rotR0, rotR1]; linear_combination (v (Sum.inl (x, 0)) ^ 2 + v (Sum.inl (x, 1)) ^ 2) * Real.sin_sq_add_cos_sq (lam x)

/-- the sum of the squares over the labels of every set of cubes. -/
theorem rot_sum (lam : Si (5 * n) → ℝ) (c : Si (5 * n) → ℝ) (v : Lb n → ℝ) : ∑ u : Lb n, c (cbL u) * rotR lam v u ^ 2 = ∑ u : Lb n, c (cbL u) * v u ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  show c x * _ + c x * _ = c x * _ + c x * _
  rw [← mul_add, ← mul_add, rot_two]

theorem sum_filt (q : Si (5 * n)) (v : Lb n → ℝ) : ∑ u ∈ univ.filter (fun u : Lb n => cbL u = q), v u ^ 2 = ∑ u : Lb n, (if cbL u = q then (1 : ℝ) else 0) * v u ^ 2 := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

end rot

/-! ## Part 21: the densities under gauge transformations -/

theorem exp_cs (a : ℝ) : Complex.exp (-Complex.I * a) = (Real.cos a : ℂ) - Complex.I * (Real.sin a : ℂ) ∧ Complex.exp (Complex.I * a) = (Real.cos a : ℂ) + Complex.I * (Real.sin a : ℂ) := by
  constructor
  · rw [show -Complex.I * (a : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  · rw [show Complex.I * (a : ℂ) = (a : ℂ) * Complex.I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- the data of the transformed configuration, displaced by the rotated labels. -/
theorem dZ_rot (hh : h < N) (F : FF M N) (l : Sc M N) (lam : Si (side M (h + 1)) → ℝ) (hl : ∀ x, AlP.Mn N (h + 1) l x = (lam x : ℂ)) (v : Lb (side M h) → ℂ) :
    (∀ x, dZt p h (ElP.gtr F l) 1 (rotC (n := side M h) lam v) x = Complex.exp (-Complex.I * lam x) * dZt p h F 1 v x) ∧ (∀ x, dZt' p h (ElP.gtr F l) 1 (rotC (n := side M h) lam v) x = Complex.exp (Complex.I * lam x) * dZt' p h F 1 v x) ∧
    ∀ b, dBt p h (ElP.gtr F l) 1 (rotC (n := side M h) lam v) b = dBt p h F 1 v b + ((1 / 5 : ℝ) ^ (N - (h + 1)) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ) := by
  have hh' : h + 1 ≤ N := hh
  refine ⟨fun x => ?_, fun x => ?_, fun b => ?_⟩
  · unfold dZt dsZ
    rw [(dat_gtr hh' p.x₀ F l x).1, hl, rotC0 (n := side M h), rotC1 (n := side M h), (exp_cs (lam x)).1]
    linear_combination (p.ep h : ℂ) * ((Real.sin (lam x) : ℂ) * v (Sum.inl (x, 1))) * Complex.I_sq
  · unfold dZt' dsZ'
    rw [(dat_gtr hh' p.x₀ F l x).2, hl, rotC0 (n := side M h), rotC1 (n := side M h), (exp_cs (lam x)).2]
    linear_combination (p.ep h : ℂ) * ((Real.sin (lam x) : ℂ) * v (Sum.inl (x, 1))) * Complex.I_sq
  · have e1 : Qb N (h + 1) (ElP.gtr F l).α b = Qb N (h + 1) F.α b + (1 / 5 : ℂ) ^ (N - (h + 1)) * AlP.gr (AlP.Mn N (h + 1) l) b := by
      show Qb N (h + 1) (F.α + AlP.gr l) b = _
      rw [← AlP.QbL_apply hh', map_add, AlP.QbL_apply, AlP.QbL_apply, AlP.Qb_gr l _ hh']; rfl
    have e2 : AlP.gr (AlP.Mn N (h + 1) l) b = ((lam (b.1 + ev _ b.2) - lam b.1 : ℝ) : ℂ) := by unfold AlP.gr; rw [hl, hl]; push_cast; rfl
    have e3 : dsB (n := side M h) (p.ep h) (rotC (n := side M h) lam v) b = dsB (n := side M h) (p.ep h) v b := rfl
    unfold dBt
    rw [e1, e2, e3]; push_cast; ring

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {gM : ℝ} {k : MinC}
variable {p : Par M N} {g cD C₁ B C₀ P₀ : ℝ} {W : Si (side M (h + 1)) → FF M N → ℂ}

/-- invariance of a function of the height `l` under gauge transformations (the clause of `Loc`). -/
def GInv (p : Par M N) (cD : ℝ) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) : Prop := ∀ (F F' : FF M N) (lam : Si (side M l) → ℝ), p.CritF l F → p.CritF l F' → FBd N l (SysPt _) (fun _ => F) cD → FBd N l (SysPt _) (fun _ => F') cD →
    (∀ y, F'.dat l p.x₀ y = Complex.exp (-Complex.I * lam y) * F.dat l p.x₀ y ∧ F'.dat' l p.x₀ y = Complex.exp (Complex.I * lam y) * F.dat' l p.x₀ y) →
    (∀ b, Qb N l F'.α b = Qb N l F.α b + ((1 / 5 : ℝ) ^ (N - l) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) → ∀ q, f q F' = f q F

theorem ker_rot (hh : h < N) (F : FF M N) (l : Sc M N) (lam : Si (side M (h + 1)) → ℝ) (hl : ∀ x, AlP.Mn N (h + 1) l x = (lam x : ℂ)) (v : Lb (side M h) → ℂ) (z : Si (side M h)) :
    kerE N h ((1 : ℂ) • (ElP.gtr F l).α) (dZt p h (ElP.gtr F l) 1 (rotC (n := side M h) lam v)) (dZt' p h (ElP.gtr F l) 1 (rotC (n := side M h) lam v)) (fun z => 1 * (ElP.gtr F l).dat h p.x₀ z) (fun z => 1 * (ElP.gtr F l).dat' h p.x₀ z) z =
      kerE N h ((1 : ℂ) • F.α) (dZt p h F 1 v) (dZt' p h F 1 v) (fun z => 1 * F.dat h p.x₀ z) (fun z => 1 * F.dat' h p.x₀ z) z := by
  obtain ⟨d1, d2, -⟩ := dZ_rot (p := p) hh F l lam hl v
  have e1 : dZt p h (ElP.gtr F l) 1 (rotC (n := side M h) lam v) = fun x => Complex.exp (-Complex.I * AlP.Mn N (h + 1) l x) * dZt p h F 1 v x := funext fun x => by rw [d1, hl]
  have e2 : dZt' p h (ElP.gtr F l) 1 (rotC (n := side M h) lam v) = fun x => Complex.exp (Complex.I * AlP.Mn N (h + 1) l x) * dZt' p h F 1 v x := funext fun x => by rw [d2, hl]
  have e3 : (fun z => 1 * (ElP.gtr F l).dat h p.x₀ z) = fun z => Complex.exp (-Complex.I * AlP.Mn N h l z) * (1 * F.dat h p.x₀ z) := funext fun z => by rw [(dat_gtr hh.le p.x₀ F l z).1]; ring
  have e4 : (fun z => 1 * (ElP.gtr F l).dat' h p.x₀ z) = fun z => Complex.exp (Complex.I * AlP.Mn N h l z) * (1 * F.dat' h p.x₀ z) := funext fun z => by rw [(dat_gtr hh.le p.x₀ F l z).2]; ring
  have e5 : (ElP.gtr F l).α = F.α + AlP.gr l := rfl
  rw [e1, e2, e3, e4, one_smul, one_smul, e5]
  exact kerE_gt hh _ l _ _ _ _ z

theorem act_gauge (H : Stp p k gM h cD P₀) {F F' : FF M N} (hF : p.CritF h F) (hF' : p.CritF h F') (hFb : FBd N h (SysPt _) (fun _ => F) cD) (hFb' : FBd N h (SysPt _) (fun _ => F') cD) {l : Sc M N} (hFl : F' = ElP.gtr F l)
    (lam : Si (side M (h + 1)) → ℝ) (hl : ∀ x, AlP.Mn N (h + 1) l x = (lam x : ℂ)) (hE : GInv p cD (h + 1) (fun q G => mE (h + 1) p.x₀ G q)) (hW : GInv p cD (h + 1) W)
    (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ ≤ 2 * P₀) (hv' : ∀ u, ‖rotC (n := side M h) lam v u‖ ≤ 2 * P₀) : p.actS h W F' (rotC (n := side M h) lam v) = p.actS h W F v := by
  have hh := H.hh
  obtain ⟨a1, a2, a3, -⟩ := H.dsp hF hFb v hv
  obtain ⟨b1, b2, b3, -⟩ := H.dsp hF' hFb' _ hv'
  obtain ⟨d1, d2, d3⟩ := dZ_rot (p := p) hh F l lam hl v
  obtain ⟨a4, a5, -⟩ := datEq p.δ p.Mc M N (h + 1) hh p.K p.x₀ _ _ _ _ a1
  obtain ⟨b4, b5, -⟩ := datEq p.δ p.Mc M N (h + 1) hh p.K p.x₀ _ _ _ _ b1
  have c1 : ∀ y, (p.dsp h F' (rotC (n := side M h) lam v)).dat (h + 1) p.x₀ y = Complex.exp (-Complex.I * lam y) * (p.dsp h F v).dat (h + 1) p.x₀ y ∧ (p.dsp h F' (rotC (n := side M h) lam v)).dat' (h + 1) p.x₀ y = Complex.exp (Complex.I * lam y) * (p.dsp h F v).dat' (h + 1) p.x₀ y := fun y => by
    rw [a4, a5, b4, b5, hFl]; exact ⟨d1 y, d2 y⟩
  have c2 : ∀ b, Qb N (h + 1) (p.dsp h F' (rotC (n := side M h) lam v)).α b = Qb N (h + 1) (p.dsp h F v).α b + ((1 / 5 : ℝ) ^ (N - (h + 1)) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ) := fun b => by
    rw [a1.avg, b1.avg, hFl]; exact d3 b
  rw [H.act hF' hFb' W _ hv', H.act hF hFb W v hv]
  have e1 : ∑ q, ff p h F' 1 (rotC (n := side M h) lam v) q = ∑ q, ff p h F 1 v q := Finset.sum_congr rfl fun q _ => by
    refine EE_congr ?_ rfl ?_
    · rw [dspt_one, dspt_one]; exact hE _ _ lam a2 b2 a3 b3 c1 c2 q
    · rw [hFl]; exact ker_rot hh F l lam hl v _
  have e2 : ∑ q, W q (p.dsp h F' (rotC (n := side M h) lam v)) = ∑ q, W q (p.dsp h F v) := Finset.sum_congr rfl fun q _ => hW _ _ lam a2 b2 a3 b3 c1 c2 q
  rw [e1, e2]

theorem dens_gauge (H : Stp p k gM h cD P₀) {F F' : FF M N} (hF : p.CritF h F) (hF' : p.CritF h F') (hFb : FBd N h (SysPt _) (fun _ => F) cD) (hFb' : FBd N h (SysPt _) (fun _ => F') cD) {l : Sc M N} (hFl : F' = ElP.gtr F l)
    (lam : Si (side M (h + 1)) → ℝ) (hl : ∀ x, AlP.Mn N (h + 1) l x = (lam x : ℂ)) (hE : GInv p cD (h + 1) (fun q G => mE (h + 1) p.x₀ G q)) (hW : GInv p cD (h + 1) W) (q : Si (side M (h + 1))) :
    densF (cbL (n := side M h)) (p.wgF h W F') q = densF (cbL (n := side M h)) (p.wgF h W F) q := by
  refine cov H.hP H.hw (rotE (n := side M h) lam) (fun y => ?_) (fun y => Finset.prod_congr rfl fun x _ => ?_) (fun y hy hy' => ?_) (fun y => ?_) rfl
  · have := rot_sum (n := side M h) lam (fun _ => 1) y
    simp only [one_mul] at this
    exact this
  · exact win_congr (rot_two (n := side M h) lam y x) (Equiv.refl _) (fun b => Iff.rfl) fun b => rfl
  · simp only [rotE_apply, rot_cast] at hy' ⊢
    exact act_gauge H hF hF' hFb hFb' hFl lam hl hE hW _ hy hy'
  · have h1 := rot_sum (n := side M h) lam (fun x => if x = q then 1 else 0) y
    have h2 := sum_filt (n := side M h) q (rotR lam y)
    have h3 := sum_filt (n := side M h) q y
    convert h2.trans (h1.trans h3.symm) using 1
    rfl

/-- **gauge invariance of the densities of a step**. -/
theorem SS_gauge (H : Stp p k gM h cD P₀) {cg : ℝ}
    (hG : ∃ Lam : (Si (side M h) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ),
      (∀ lam b, p.K.HH h (fun b => ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) b = ((Lam lam (b.1 + ev _ b.2) - Lam lam b.1 : ℝ) : ℂ)) ∧
      (∀ lam y, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), Lam lam x = 125 ^ (N - h) * lam y) ∧
      (2 * k.M₁ ∣ M → ∀ (x₀ c : ℝ), 0 ≤ x₀ → 0 ≤ c → c ≤ cg → x₀ * 5 ^ (N - h) ≤ c → ∀ (lam : Si (side M h) → ℝ) (F F' : FF M N),
        Crit p.K h x₀ F (F.dat h x₀) (F.dat' h x₀) (Qb N h F.α) → Crit p.K h x₀ F' (F'.dat h x₀) (F'.dat' h x₀) (Qb N h F'.α) → FBd N h (SysPt _) (fun _ => F) c → FBd N h (SysPt _) (fun _ => F') c →
        (∀ y, F'.dat h x₀ y = Complex.exp (-Complex.I * lam y) * F.dat h x₀ y ∧ F'.dat' h x₀ y = Complex.exp (Complex.I * lam y) * F.dat' h x₀ y) →
        (∀ b, Qb N h F'.α b = Qb N h F.α b + ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) →
          (∀ x, F'.ψ x = Complex.exp (-Complex.I * Lam lam x) * F.ψ x) ∧ (∀ x, F'.ψ' x = Complex.exp (Complex.I * Lam lam x) * F.ψ' x) ∧
          ∀ b, F'.α b = F.α b + (Lam lam (b.1 + ev _ b.2) - Lam lam b.1 : ℝ)))
    (hcg : cD ≤ cg) (hE : GInv p cD (h + 1) (fun q G => mE (h + 1) p.x₀ G q)) (hW : GInv p cD (h + 1) W) : GInv p cD h (p.SS h W) := by
  intro F F' lam hF hF' hFb hFb' hd ha q
  obtain ⟨Lam, -, -, h3⟩ := hG
  obtain ⟨g1, g2, g3⟩ := h3 H.hd p.x₀ cD H.hx0 H.hcD0.le hcg H.hx lam F F' hF hF' hFb hFb' hd ha
  set l : Sc M N := fun x => (Lam lam x : ℂ) with hl
  have hFl : F' = ElP.gtr F l := by
    refine FF.ext (funext fun x => g1 x) (funext fun x => ?_) (funext fun b => ?_)
    · rw [g2]; exact (ElP.gsc_neg l F.ψ' x).symm
    · rw [g3]; show _ = F.α b + (l (b.1 + ev _ b.2) - l b.1); rw [hl]; push_cast; rfl
  have h5 : ∀ x, AlP.Mn N (h + 1) l x = (((1 / 125 : ℝ) ^ (N - (h + 1)) * ∑ x' ∈ univ.filter (fun x' : Si (side M N) => prj N (h + 1) x' = x), Lam lam x' : ℝ) : ℂ) := fun x => by
    rw [AlP.Mn_eq l _ H.hh]; push_cast; rfl
  exact Finset.sum_congr rfl fun t _ => dens_gauge H hF hF' hFb hFb' hFl _ h5 hE hW _

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

variable {M N h : ℕ} [NeZero M]

/-! ## Part 22: translations of the gauge kernels and of the critical equations -/

section shift

variable {n : ℕ} [NeZero n]

/-- a bond field, translated by `w`. -/
def shB (w : Si n) (A : Bo n → ℂ) : Bo n → ℂ := fun b => A (b.1 - w, b.2)
theorem shB_add (w : Si n) (A : Bo n → ℂ) (x : Si n) (μ : Fin 3) : shB w A (x + w, μ) = A (x, μ) := by unfold shB; rw [add_sub_cancel_right]
theorem shB_inv (w : Si n) (A : Bo n → ℂ) : shB w (fun b => A (b.1 + w, b.2)) = A := by funext b; unfold shB; dsimp only; rw [sub_add_cancel]

theorem sum_bo_sh (w : Si n) (f : Bo n → ℂ) : ∑ b, f b = ∑ b : Bo n, f (b.1 + w, b.2) := (Equiv.sum_comp ((Equiv.addRight w).prodCongr (Equiv.refl (Fin 3))) f).symm
theorem sum_pl_sh (w : Si n) (f : Pl n → ℂ) : ∑ p, f p = ∑ p : Pl n, f (p.1 + w, p.2) := (Equiv.sum_comp ((Equiv.addRight w).prodCongr (Equiv.refl HiggsIF.Dir2)) f).symm
theorem sum_si_sh (w : Si n) (f : Si n → ℂ) : ∑ x, f x = ∑ x : Si n, f (x + w) := (Equiv.sum_comp (Equiv.addRight w) f).symm

theorem dvg_sh (w : Si n) (A : Bo n → ℂ) (x : Si n) : dvg (shB w A) (x + w) = dvg A x := by
  unfold dvg
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [show x + w - ev n μ = x - ev n μ + w by abel, shB_add, shB_add]

end shift

section kernels

variable {δ Mc : ℝ} {ν : Fin 3}

/-- the fine translation, the translation of the height `i`. -/
abbrev wF (N h : ℕ) (ν : Fin 3) : Si (side M N) := 5 ^ (N - h) • ev _ ν
abbrev wI (h i : ℕ) (ν : Fin 3) : Si (side M i) := 5 ^ (i - h) • ev _ ν

theorem lan_sh {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) {A : Bf M N} {a : Bf M i} (H : IsLan N i A a) : IsLan N i (shB (wF N h ν) A) (shB (wI h i ν) a) where
  avg := by
    funext b
    have h1 := ElP.Qb_tr' (N := N) (ν := ν) (α := A) (β := shB (wF N h ν) A) (fun x μ => shB_add _ _ x μ) hhi hi (b.1 - wI h i ν) b.2
    rw [sub_add_cancel, H.avg] at h1
    exact h1
  mini β hβ := by
    have h1 : Qb N i (fun b => β (b.1 + wF N h ν, b.2)) = 0 := by
      funext b
      have h2 := ElP.Qb_tr' (N := N) (ν := ν) (α := fun b => β (b.1 + wF N h ν, b.2)) (β := β) (fun x μ => rfl) hhi hi b.1 b.2
      rw [hβ] at h2
      exact h2.symm
    rw [sum_pl_sh (wF N h ν), ← H.mini _ h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ElP.cur_tr (α := A) (β := shB (wF N h ν) A) (fun x μ => shB_add _ _ x μ), ElP.cur_tr (α := fun b => β (b.1 + wF N h ν, b.2)) (β := β) (fun x μ => rfl)]
  gauge lam hlam := by
    have h1 : ∀ y : Si (side M i), ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N i x = y), lam (x + wF N h ν) = 0 := fun y => by
      have h2 := MiP.fib_add hi y (5 ^ (i - h)) ν lam
      rw [ElP.pw2 hhi hi] at h2
      exact h2.symm.trans (hlam _)
    rw [sum_si_sh (wF N h ν), ← H.gauge _ h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dvg_sh, ElP.lapA_tr (α := 0) (β := 0) (φ := fun x => lam (x + wF N h ν)) (φ' := lam) (fun x μ => rfl) (fun x => rfl)]

theorem HH_sh (K : GKer M N δ Mc) {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (a : Bf M i) : K.HH i (shB (wI h i ν) a) = shB (wF N h ν) (K.HH i a) := by
  have h1 := AlP.lan_sub hi (AlP.lan_HH K hi (shB (wI h i ν) a)) (lan_sh (h := h) (ν := ν) hhi hi (AlP.lan_HH K hi a))
  rw [sub_self] at h1
  exact sub_eq_zero.1 (AlP.lan_uniq K hi _ h1)

theorem qbar_sh {j : ℕ} (hj : h ≤ j) (B : Bf M (j + 1)) (c : Bo (side M j)) : qbar (n := side M j) (fun b : Bo (side M (j + 1)) => B (b.1 + wI (M := M) h (j + 1) ν, b.2)) c = qbar (n := side M j) B (c.1 + 5 ^ (j - h) • ev _ ν, c.2) := by
  unfold qbar
  refine congrArg _ (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => congrArg B (Prod.ext ?_ rfl))
  have h1 := ElP.pts_adds j c.1 t ν (5 ^ (j - h))
  rw [ElP.pw1 hj] at h1
  have key : ∀ a b c w : Si (5 * side M j), b = a + w → a + c + w = b + c := fun a b c w e => by rw [e, add_right_comm]
  exact key _ _ _ _ h1

theorem off_sh {j : ℕ} (hj : h ≤ j) (x : Si (side M (j + 1))) : off (n := side M j) (x + wI (M := M) h (j + 1) ν) = off (n := side M j) x := by
  have h1 := ElP.ofs_adds j x ν (5 ^ (j - h))
  rw [ElP.pw1 hj] at h1; exact h1

theorem off_sh' {j : ℕ} (hj : h ≤ j) (x : Si (side M (j + 1))) : off (n := side M j) (x - wI (M := M) h (j + 1) ν) = off (n := side M j) x := by
  have h1 := off_sh (ν := ν) hj (x - wI (M := M) h (j + 1) ν)
  rw [sub_add_cancel] at h1; exact h1.symm

theorem Sp_sh {j : ℕ} (hj : h ≤ j) {A : Bf M (j + 1)} (H : AlP.Sp (n := side M j) A) : AlP.Sp (n := side M j) (shB (wI (M := M) h (j + 1) ν) A) ∧ AlP.Sp (n := side M j) (fun b : Bo (side M (j + 1)) => A (b.1 + wI (M := M) h (j + 1) ν, b.2)) := by
  constructor
  · constructor
    · funext c
      have h2 : qbar (n := side M j) (fun b : Bo (side M (j + 1)) => shB (wI (M := M) h (j + 1) ν) A (b.1 + wI (M := M) h (j + 1) ν, b.2)) = qbar (n := side M j) A := by congr 1; funext b; exact shB_add _ _ _ _
      have h4 := qbar_sh (ν := ν) hj (shB (wI (M := M) h (j + 1) ν) A) (c.1 - 5 ^ (j - h) • ev _ ν, c.2)
      rw [h2, H.1] at h4
      dsimp only at h4
      rw [sub_add_cancel] at h4
      exact h4.symm
    · intro (b : Bo (side M (j + 1))) hb
      refine H.2 _ ?_
      obtain ⟨t1, t2⟩ := hb
      have h1 := off_sh' (ν := ν) hj b.1
      refine ⟨?_, fun i hi => ?_⟩
      · show (off (n := side M j) (b.1 - wI (M := M) h (j + 1) ν) b.2 : ℕ) ≤ 3
        rw [h1]; exact t1
      · show (off (n := side M j) (b.1 - wI (M := M) h (j + 1) ν) i : ℕ) = 0
        rw [h1]; exact t2 i hi
  · constructor
    · funext c; rw [qbar_sh (ν := ν) hj, H.1]; rfl
    · intro (b : Bo (side M (j + 1))) hb
      refine H.2 _ ?_
      obtain ⟨t1, t2⟩ := hb
      have h1 := off_sh (ν := ν) hj b.1
      refine ⟨?_, fun i hi => ?_⟩
      · show (off (n := side M j) (b.1 + wI (M := M) h (j + 1) ν) b.2 : ℕ) ≤ 3
        rw [h1]; exact t1
      · show (off (n := side M j) (b.1 + wI (M := M) h (j + 1) ν) i : ℕ) = 0
        rw [h1]; exact t2 i hi

theorem prL_sh (w : Si (side M N)) (A B : Bf M N) : AlP.prL (shB w A) (shB w B) = AlP.prL A B := by
  rw [AlP.prL_apply, AlP.prL_apply, sum_pl_sh w]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ElP.cur_tr (α := A) (β := shB w A) (fun x μ => shB_add _ _ x μ), ElP.cur_tr (α := B) (β := shB w B) (fun x μ => shB_add _ _ x μ)]

theorem prL_sub (A A' B : Bf M N) : AlP.prL (A - A') B = AlP.prL A B - AlP.prL A' B := by rw [AlP.prL_comm, map_sub, AlP.prL_comm, AlP.prL_comm B A']

theorem Cc_sh (K : GKer M N δ Mc) {j : ℕ} (hhj : h ≤ j) (hj : j < N) (y : Si (side M (j + 1))) (μ : Fin 3) : AlP.Cc K (j + 1) (y + wI h (j + 1) ν, μ) = shB (wI h (j + 1) ν) (AlP.Cc K (j + 1) (y, μ)) := by
  set w := wI (M := M) h (j + 1) ν with hw
  have hj' : j + 1 ≤ N := hj
  have hhj' : h ≤ j + 1 := by omega
  set c : ℂ := (1 / 5 : ℂ) ^ (N - (j + 1)) with hc
  set X : Bf M (j + 1) := AlP.Cc K (j + 1) (y + w, μ) - shB w (AlP.Cc K (j + 1) (y, μ)) with hX
  have hS1 := AlP.Cc_sp K hj (y + w, μ)
  have hS2 := (Sp_sh (h := h) (ν := ν) hhj (AlP.Cc_sp K hj (y, μ))).1
  have hXS : AlP.Sp (n := side M j) X := by
    refine ⟨?_, fun b hb => ?_⟩
    · have h1 := (AlP.qbarL (side M j)).map_sub (AlP.Cc K (j + 1) (y + w, μ)) (shB w (AlP.Cc K (j + 1) (y, μ)))
      have h2 : AlP.qbarL (side M j) (AlP.Cc K (j + 1) (y + w, μ)) = 0 := hS1.1
      have h3 : AlP.qbarL (side M j) (shB w (AlP.Cc K (j + 1) (y, μ))) = 0 := hS2.1
      rw [h2, h3, sub_zero] at h1; exact h1
    · show AlP.Cc K (j + 1) (y + w, μ) b - shB w (AlP.Cc K (j + 1) (y, μ)) b = 0
      rw [hS1.2 b hb, hS2.2 b hb, sub_zero]
  have hHX : K.HH (j + 1) X = K.HH (j + 1) (AlP.Cc K (j + 1) (y + w, μ)) - K.HH (j + 1) (shB w (AlP.Cc K (j + 1) (y, μ))) := (AlP.HHL K (j + 1)).map_sub _ _
  have hort : ∀ Y : Bf M (j + 1), AlP.Sp (n := side M j) Y → c * AlP.prL (K.HH (j + 1) X) (K.HH (j + 1) Y) = 0 := fun Y hY => by
    have h1 := AlP.C_inv' K hj hY (y + w, μ)
    have h2 := AlP.C_inv' K hj (Sp_sh (h := h) (ν := ν) hhj hY).2 (y, μ)
    have h3 : K.HH (j + 1) Y = shB (wF N h ν) (K.HH (j + 1) fun b => Y (b.1 + w, b.2)) := by rw [← HH_sh K hhj' hj', shB_inv]
    have h4 : AlP.prL (K.HH (j + 1) (shB w (AlP.Cc K (j + 1) (y, μ)))) (K.HH (j + 1) Y) = AlP.prL (K.HH (j + 1) (AlP.Cc K (j + 1) (y, μ))) (K.HH (j + 1) fun b => Y (b.1 + w, b.2)) := by
      rw [h3, HH_sh K hhj' hj', prL_sh]
    rw [hHX, prL_sub, mul_sub, h1, h4, h2]
    first | done | exact sub_self _
  have h0 : X = 0 := by
    funext e
    have h1 := AlP.C_inv' K hj hXS e
    rw [AlP.prL_comm, hort _ (AlP.Cc_sp K hj e)] at h1
    exact h1.symm
  exact sub_eq_zero.1 h0

theorem DD_sh (K : GKer M N δ Mc) {i : ℕ} (hhi : h ≤ i) (J : Bf M N) : K.DD i (shB (wF N h ν) J) = shB (wF N h ν) (K.DD i J) := by
  have h1 : ∀ j, i ≤ j → j < N → K.HH (j + 1) (AlP.SS K j (shB (wF N h ν) J)) = shB (wF N h ν) (K.HH (j + 1) (AlP.SS K j J)) := fun j hj hjN => by
    have hhj' : h ≤ j + 1 := by omega
    rw [← HH_sh K hhj' hjN]
    congr 1
    funext e
    have e1 : e = ((e.1 - wI h (j + 1) ν) + wI h (j + 1) ν, e.2) := by rw [sub_add_cancel]
    rw [e1, shB_add, AlP.SS_pair, AlP.SS_pair, Cc_sh K (by omega) hjN, HH_sh K hhj' hjN, sum_bo_sh (wF N h ν)]
    exact Finset.sum_congr rfl fun b _ => by rw [shB_add, shB_add]
  rw [AlP.DD_eq, AlP.DD_eq]
  funext b
  show _ = (∑ j ∈ Ico i N, (1 / 5 : ℂ) ^ (N - (j + 1)) • K.HH (j + 1) (AlP.SS K j J)) (b.1 - wF N h ν, b.2)
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 := Finset.mem_Ico.1 hj
  rw [h1 j h2.1 h2.2]; rfl

theorem curJ_sh {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) {F G : FF M N} {ζ ζ' ξ ξ' : Sc M i} (g1 : ∀ x, G.ψ (x + wF N h ν) = F.ψ x) (g2 : ∀ x, G.ψ' (x + wF N h ν) = F.ψ' x) (g3 : ∀ x μ, G.α (x + wF N h ν, μ) = F.α (x, μ))
    (z1 : ∀ y, ξ (y + wI h i ν) = ζ y) (z2 : ∀ y, ξ' (y + wI h i ν) = ζ' y) : curJ i G ξ ξ' = shB (wF N h ν) (curJ i F ζ ζ') := by
  have g4 : ∀ x μ, (-G.α) (x + wF N h ν, μ) = (-F.α) (x, μ) := fun x μ => by rw [Pi.neg_apply, g3]; rfl
  have key : ∀ (x : Si (side M N)) (μ : Fin 3), curJ i G ξ ξ' (x + wF N h ν, μ) = curJ i F ζ ζ' (x, μ) := fun x μ => by
    unfold curJ
    have hs : ∀ (x'' : Si (side M N)) (μ' : Fin 3), (Pi.single (x + wF N h ν, μ) 1 : Bf M N) (x'' + wF N h ν, μ') = (Pi.single (x, μ) 1 : Bf M N) (x'', μ') := fun x'' μ' => by
      rw [Pi.single_apply, Pi.single_apply]
      refine if_congr ?_ rfl rfl
      rw [Prod.mk.injEq, Prod.mk.injEq, add_left_inj]
    rw [sum_si_sh (wF N h ν) (fun x' => th N i (Pi.single (x + wF N h ν, μ) 1) x' * _)]
    dsimp only
    rw [g1, g2, g3, add_right_comm x (wF N h ν), g1, g2]
    congr 2
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [ElP.th_tr hs hhi, ElP.prj_tr hhi hi, z1, z2, ElP.th_tr g3 hhi, ElP.mea_tr g3 g1 hhi hi, ElP.mea_tr g4 g2 hhi hi, g1, g2]
  funext e
  have e1 : e = ((e.1 - wF N h ν) + wF N h ν, e.2) := by rw [sub_add_cancel]
  rw [e1, key, shB_add]

theorem crit_sh [LamR] {K : GKer M N δ Mc} {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) {x₀ : ℝ} {F : FF M N} {ζ ζ' : Sc M i} {a : Bf M i} (H : Crit K i x₀ F ζ ζ' a) :
    Crit K i x₀ (F.shift (wF N h ν)) (fun y => ζ (y - wI h i ν)) (fun y => ζ' (y - wI h i ν)) (shB (wI h i ν) a) := by
  set G := F.shift (wF N h ν) with hG
  have g1 : ∀ x, G.ψ (x + wF N h ν) = F.ψ x := fun x => by show F.ψ (x + _ - _) = _; rw [add_sub_cancel_right]
  have g2 : ∀ x, G.ψ' (x + wF N h ν) = F.ψ' x := fun x => by show F.ψ' (x + _ - _) = _; rw [add_sub_cancel_right]
  have g3 : ∀ x μ, G.α (x + wF N h ν, μ) = F.α (x, μ) := fun x μ => by show F.α (x + _ - _, μ) = _; rw [add_sub_cancel_right]
  have g4 : ∀ x μ, (-G.α) (x + wF N h ν, μ) = (-F.α) (x, μ) := fun x μ => by rw [Pi.neg_apply, g3]; rfl
  have z1 : ∀ y, (fun y => ζ (y - wI h i ν)) (y + wI h i ν) = ζ y := fun y => by dsimp only; rw [add_sub_cancel_right]
  have z2 : ∀ y, (fun y => ζ' (y - wI h i ν)) (y + wI h i ν) = ζ' y := fun y => by dsimp only; rw [add_sub_cancel_right]
  have hex : ∀ x : Si (side M N), ∃ x', x = x' + wF N h ν := fun x => ⟨x - wF N h ν, (sub_add_cancel _ _).symm⟩
  refine ⟨?_, fun e x => ?_, fun e x => ?_, fun b => ?_⟩
  · funext b
    have h1 := ElP.Qb_tr' g3 hhi hi (b.1 - wI h i ν) b.2
    rw [sub_add_cancel, H.avg] at h1; exact h1
  · obtain ⟨x', rfl⟩ := hex x
    rw [ElP.prj_tr hhi hi, g1, g2]
    exact ⟨(z1 _).trans (H.top e x').1, (z2 _).trans (H.top e x').2⟩
  · obtain ⟨x', rfl⟩ := hex x
    have h1 := H.sca e x'
    refine ⟨?_, ?_⟩
    · rw [← h1.1]
      unfold eqS
      rw [ElP.lapA_tr g3 g1, ElP.th_tr g3 hhi, ElP.prj_tr hhi hi, ElP.mea_tr g3 g1 hhi hi, z1, g1, g2]
    · rw [← h1.2]
      unfold eqS
      rw [ElP.lapA_tr g4 g2, ElP.th_tr g4 hhi, ElP.prj_tr hhi hi, ElP.mea_tr g4 g2 hhi hi, z2, g1, g2]
  · rw [curJ_sh hhi hi g1 g2 g3 z1 z2, HH_sh K hhi hi, DD_sh K hhi]
    exact H.lnd (b.1 - wF N h ν, b.2)

end kernels

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace OnS

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT cd)

/-! ## Part 23: translations of the labels -/

section labels

variable {n : ℕ} [NeZero n]

/-- a vector of the lattice of the labels that comes from a vector of the lattice of the blocks. -/
structure Blk (w : Si (5 * n)) (v : Si n) : Prop where
  o : ∀ x, off (x + w) = off x
  b : ∀ x, bl (x + w) = bl x + v
  p : ∀ y t, pt (y + v) t = pt y t + w

variable {w : Si (5 * n)} {v : Si n}

theorem Blk.o' (H : Blk w v) (x : Si (5 * n)) : off (x - w) = off x := by have := H.o (x - w); rw [sub_add_cancel] at this; exact this.symm

theorem Blk.free (H : Blk w v) (x : Si (5 * n)) (μ : Fin 3) : ((x + w, μ) ∉ treeB n ∧ (x + w, μ) ∉ fcB n) ↔ ((x, μ) ∉ treeB n ∧ (x, μ) ∉ fcB n) := by
  simp only [treeB, fcB, Set.mem_ofPred_eq, H.o]
theorem Blk.free' (H : Blk w v) (x : Si (5 * n)) (μ : Fin 3) : ((x - w, μ) ∉ treeB n ∧ (x - w, μ) ∉ fcB n) ↔ ((x, μ) ∉ treeB n ∧ (x, μ) ∉ fcB n) := by
  simp only [treeB, fcB, Set.mem_ofPred_eq, H.o']

def fsh (H : Blk w v) : frB n ≃ frB n where
  toFun b := ⟨(b.1.1 + w, b.1.2), (H.free _ _).2 b.2⟩
  invFun b := ⟨(b.1.1 - w, b.1.2), (H.free' _ _).2 b.2⟩
  left_inv _ := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)

/-- the translation of the labels. -/
def tau (H : Blk w v) : Lb n ≃ Lb n := Equiv.sumCongr ((Equiv.addRight w).prodCongr (Equiv.refl (Fin 2))) (fsh H)

theorem tau_cb (H : Blk w v) (u : Lb n) : cbL (tau H u) = cbL u + w := by
  rcases u with ⟨x, i⟩ | b <;> rfl

theorem tau_inl (H : Blk w v) (x : Si (5 * n)) (i : Fin 2) : (tau H).symm (Sum.inl (x + w, i)) = Sum.inl (x, i) := (Equiv.symm_apply_eq _).2 rfl
theorem tau_inr (H : Blk w v) (b : frB n) : (tau H).symm (Sum.inr (fsh H b)) = Sum.inr b := (Equiv.symm_apply_eq _).2 rfl

theorem dsZ_tau (H : Blk w v) (ε : ℝ) (y : Lb n → ℂ) (x : Si (5 * n)) : dsZ ε (fun u => y ((tau H).symm u)) (x + w) = dsZ ε y x ∧ dsZ' ε (fun u => y ((tau H).symm u)) (x + w) = dsZ' ε y x := by
  unfold dsZ dsZ'; simp only [tau_inl, and_self]

theorem ext0_tau (H : Blk w v) (y : Lb n → ℂ) (x : Si (5 * n)) (μ : Fin 3) : EnG.ext0 (fun b => y ((tau H).symm (Sum.inr b))) (x + w, μ) = EnG.ext0 (fun b => y (Sum.inr b)) (x, μ) := by
  unfold EnG.ext0
  by_cases hf : (x, μ) ∉ treeB n ∧ (x, μ) ∉ fcB n
  · rw [dite_eq_left hf, dite_eq_left ((H.free x μ).2 hf)]
    exact congrArg y (tau_inr H ⟨(x, μ), hf⟩)
  · rw [dite_eq_right hf, dite_eq_right fun h => hf ((H.free x μ).1 h)]

theorem dsB_tau (H : Blk w v) (ε : ℝ) (y : Lb n → ℂ) (x : Si (5 * n)) (μ : Fin 3) : dsB ε (fun u => y ((tau H).symm u)) (x + w, μ) = dsB ε y (x, μ) := by
  have h1 : qbar (EnG.ext0 fun b => y ((tau H).symm (Sum.inr b))) (bl x + v, μ) = qbar (EnG.ext0 fun b => y (Sum.inr b)) (bl x, μ) := by
    unfold qbar
    refine congrArg _ (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_)
    show EnG.ext0 _ (pt (bl x + v) t + s • ev _ μ, μ) = EnG.ext0 _ (pt (bl x) t + s • ev _ μ, μ)
    rw [H.p, add_right_comm]; exact ext0_tau H y _ μ
  unfold dsB
  rw [EnG.extB_eq, EnG.extB_eq, ext0_tau H]
  congr 3
  unfold EnG.faceF
  dsimp only
  rw [H.o, H.b, h1]

/-- the translation as a linear map. -/
def tauE (H : Blk w v) : (Lb n → ℝ) ≃ₗ[ℝ] (Lb n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ (tau H).symm
theorem tauE_apply (H : Blk w v) (y : Lb n → ℝ) (u : Lb n) : tauE H y u = y ((tau H).symm u) := rfl

theorem tau_filt (H : Blk w v) (q : Si (5 * n)) (u : Lb n) : cbL u = q ↔ cbL (tau H u) = q + w := by rw [tau_cb, add_left_inj]

end labels

/-! ## Part 24: the densities under translations -/

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {gM : ℝ} {k : MinC}
variable {p : Par M N} {g cD C₁ B C₀ P₀ : ℝ} {W : Si (side M (h + 1)) → FF M N → ℂ} {ν : Fin 3}

theorem blkI (M h : ℕ) [NeZero M] (ν : Fin 3) : Blk (n := side M h) (wI (M := M) h (h + 1) ν) (wI (M := M) h h ν) where
  o := off_sh le_rfl
  b x := by
    have h1 := ElP.bls_adds h x ν (5 ^ (h - h))
    rw [ElP.pw1 le_rfl] at h1; exact h1
  p y t := by
    have h1 := ElP.pts_adds h y t ν (5 ^ (h - h))
    rw [ElP.pw1 le_rfl] at h1; exact h1

theorem upv_wI {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) : upv N i (wI (M := M) h i ν) = wF N h ν := by
  have e : ∀ j : ℕ, upv N i (j • ev (side M i) ν) = (j * 5 ^ (N - i)) • ev (side M N) ν := fun j => by
    induction j with
    | zero => rw [zero_smul, ElP.upv_zero, zero_mul, zero_smul]
    | succ j ih => rw [succ_nsmul, ElP.upv_add hi, ih, ElP.upv_ev hi, ← add_smul]; congr 1; ring
  rw [e, ElP.pw2 hhi hi]

theorem fbd_sh {i : ℕ} {F : FF M N} {c : ℝ} (w : Si (side M N)) (H : FBd N i (SysPt _) (fun _ => F) c) : FBd N i (SysPt _) (fun _ => F.shift w) c := by
  have e : ∀ (x : Si (side M N)) (μ : Fin 3), x + ev _ μ - w = x - w + ev _ μ := fun x μ => by abel
  refine ⟨fun x => H.ψ_le (x - w), fun x => H.ψ'_le (x - w), fun b => ?_, fun b => ?_, fun b => H.α_le (b.1 - w, b.2), fun b μ => ?_⟩
  · refine Sys.NB.congr (s := SysPt _) (H.dψ_le (b.1 - w, b.2)) fun _ => ?_
    show Complex.exp (Complex.I * F.α (b.1 - w, b.2)) * F.ψ (b.1 + ev _ b.2 - w) - F.ψ (b.1 - w) = Complex.exp (Complex.I * F.α (b.1 - w, b.2)) * F.ψ (b.1 - w + ev _ b.2) - F.ψ (b.1 - w)
    rw [e]
  · refine Sys.NB.congr (s := SysPt _) (H.dψ'_le (b.1 - w, b.2)) fun _ => ?_
    show Complex.exp (Complex.I * -F.α (b.1 - w, b.2)) * F.ψ' (b.1 + ev _ b.2 - w) - F.ψ' (b.1 - w) = Complex.exp (Complex.I * -F.α (b.1 - w, b.2)) * F.ψ' (b.1 - w + ev _ b.2) - F.ψ' (b.1 - w)
    rw [e]
  · refine Sys.NB.congr (s := SysPt _) (H.dα_le (b.1 - w, b.2) μ) fun _ => ?_
    show F.α (b.1 + ev _ μ - w, b.2) - F.α (b.1 - w, b.2) = F.α (b.1 - w + ev _ μ, b.2) - F.α (b.1 - w, b.2)
    rw [e]

theorem critF_sh (hh : h ≤ N) {F : FF M N} (hF : p.CritF h F) : p.CritF h (F.shift (wF N h ν)) :=
  (datEq _ _ M N h hh p.K p.x₀ _ _ _ _ (crit_sh le_rfl hh hF)).2.2 h le_rfl hh

/-- the data of the translated configuration. -/
theorem dat_sh {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x₀ : ℝ) (F : FF M N) (y : Si (side M i)) :
    (F.shift (wF N h ν)).dat i x₀ (y + wI h i ν) = F.dat i x₀ y ∧ (F.shift (wF N h ν)).dat' i x₀ (y + wI h i ν) = F.dat' i x₀ y := by
  have g1 : ∀ x, (F.shift (wF N h ν)).ψ (x + wF N h ν) = F.ψ x := fun x => by show F.ψ (x + _ - _) = _; rw [add_sub_cancel_right]
  have g2 : ∀ x, (F.shift (wF N h ν)).ψ' (x + wF N h ν) = F.ψ' x := fun x => by show F.ψ' (x + _ - _) = _; rw [add_sub_cancel_right]
  have g3 : ∀ x μ, (F.shift (wF N h ν)).α (x + wF N h ν, μ) = F.α (x, μ) := fun x μ => by show F.α (x + _ - _, μ) = _; rw [add_sub_cancel_right]
  have g4 : ∀ x μ, (-(F.shift (wF N h ν)).α) (x + wF N h ν, μ) = (-F.α) (x, μ) := fun x μ => by rw [Pi.neg_apply, g3]; rfl
  exact ⟨ElP.dat_tr g3 g1 g2 x₀ hhi hi y, ElP.dat_tr g4 g2 g1 x₀ hhi hi y⟩

theorem dZ_sh (hh : h < N) (F : FF M N) (y : Lb (side M h) → ℂ) :
    (∀ x : Si (side M (h + 1)), dZt p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) (x + wI h (h + 1) ν) = dZt p h F 1 y x) ∧
    (∀ x : Si (side M (h + 1)), dZt' p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) (x + wI h (h + 1) ν) = dZt' p h F 1 y x) ∧
    ∀ (x : Si (side M (h + 1))) (μ : Fin 3), dBt p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) (x + wI h (h + 1) ν, μ) = dBt p h F 1 y (x, μ) := by
  have hh' : h + 1 ≤ N := hh
  refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
  · unfold dZt
    rw [(dat_sh (ν := ν) (Nat.le_succ h) hh' p.x₀ F x).1]
    exact congrArg (1 * F.dat (h + 1) p.x₀ x + ·) (dsZ_tau (blkI M h ν) (p.ep h) y x).1
  · unfold dZt'
    rw [(dat_sh (ν := ν) (Nat.le_succ h) hh' p.x₀ F x).2]
    exact congrArg (1 * F.dat' (h + 1) p.x₀ x + ·) (dsZ_tau (blkI M h ν) (p.ep h) y x).2
  · have g3 : ∀ x μ, (F.shift (wF N h ν)).α (x + wF N h ν, μ) = F.α (x, μ) := fun x μ => by show F.α (x + _ - _, μ) = _; rw [add_sub_cancel_right]
    unfold dBt
    rw [ElP.Qb_tr' g3 (Nat.le_succ h) hh' x μ]
    exact congrArg (1 * Qb N (h + 1) F.α (x, μ) + ·) (dsB_tau (blkI M h ν) (p.ep h) y x μ)

theorem dsp_sh (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (y : Lb (side M h) → ℂ) (hy : ∀ u, ‖y u‖ ≤ 2 * P₀) :
    p.dsp h (F.shift (wF N h ν)) (fun u => y ((tau (blkI M h ν)).symm u)) = (p.dsp h F y).shift (wF N h ν) := by
  obtain ⟨a1, -, a3, -⟩ := H.dsp hF hFb y hy
  obtain ⟨b1, -, b3, -⟩ := H.dsp (critF_sh (ν := ν) H.hh.le hF) (fbd_sh (wF N h ν) hFb) (fun u => y ((tau (blkI M h ν)).symm u)) fun u => hy _
  obtain ⟨d1, d2, d3⟩ := dZ_sh (p := p) (ν := ν) H.hh F y
  have c1 := crit_sh (ν := ν) (Nat.le_succ h) H.hh a1
  have e1 : (fun x => dZt p h F 1 y (x - wI h (h + 1) ν)) = dZt p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) := funext fun x => by rw [← d1, sub_add_cancel]
  have e2 : (fun x => dZt' p h F 1 y (x - wI h (h + 1) ν)) = dZt' p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) := funext fun x => by rw [← d2, sub_add_cancel]
  have e3 : shB (wI h (h + 1) ν) (dBt p h F 1 y) = dBt p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) := funext fun b => by unfold shB; rw [← d3, sub_add_cancel]
  rw [e1, e2, e3] at c1
  exact H.uniq b1 c1 b3 (fbd_sh _ a3)

theorem ff_sh (hh : h < N) {F : FF M N} {y : Lb (side M h) → ℂ} (key : p.dsp h (F.shift (wF N h ν)) (fun u => y ((tau (blkI M h ν)).symm u)) = (p.dsp h F y).shift (wF N h ν)) (q : Si (side M (h + 1))) :
    ff p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) (q + wI h (h + 1) ν) = ff p h F 1 y q := by
  have hh' : h + 1 ≤ N := hh
  obtain ⟨d1, d2, d3⟩ := dZ_sh (p := p) (ν := ν) hh F y
  have g3 : ∀ x μ, (F.shift (wF N h ν)).α (x + wF N h ν, μ) = F.α (x, μ) := fun x μ => by show F.α (x + _ - _, μ) = _; rw [add_sub_cancel_right]
  have g4 : ∀ x μ, (-(F.shift (wF N h ν)).α) (x + wF N h ν, μ) = (-F.α) (x, μ) := fun x μ => by rw [Pi.neg_apply, g3]; rfl
  refine EE_congr ?_ ((blkI M h ν).o q) ?_
  · rw [dspt_one, dspt_one, key, ← upv_wI (ν := ν) (Nat.le_succ h) hh']
    exact ElP.mE_tr hh' p.x₀ _ _ q
  · have hb : bl (n := side M h) (q + wI h (h + 1) ν) = bl (n := side M h) q + wI h h ν := (blkI M h ν).b q
    rw [hb, one_smul, one_smul]
    unfold kerE
    have r1 := ElP.rsd_tr (ν := ν) g3 (le_refl h) hh (ζ := fun z => 1 * F.dat h p.x₀ z) (ζ' := fun z => 1 * (F.shift (wF N h ν)).dat h p.x₀ z) (ξ := dZt p h F 1 y) (ξ' := dZt p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)))
      (fun z => by rw [(dat_sh (ν := ν) (le_refl h) hh.le p.x₀ F z).1]) d1 (bl (n := side M h) q)
    have r2 := ElP.rsd_tr (ν := ν) g4 (le_refl h) hh (ζ := fun z => 1 * F.dat' h p.x₀ z) (ζ' := fun z => 1 * (F.shift (wF N h ν)).dat' h p.x₀ z) (ξ := dZt' p h F 1 y) (ξ' := dZt' p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)))
      (fun z => by rw [(dat_sh (ν := ν) (le_refl h) hh.le p.x₀ F z).2]) d2 (bl (n := side M h) q)
    rw [r1, r2]

/-- invariance of a function of the height `l` under translations (the clause of `Loc`). -/
def TInv (p : Par M N) (cD : ℝ) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) : Prop :=
  ∀ (F : FF M N) (v : Si (side M l)), p.CritF l F → FBd N l (SysPt _) (fun _ => F) cD → ∀ q, f (q + v) (F.shift (upv N l v)) = f q F

theorem act_sh (H : Stp p k gM h cD P₀) (hW : TInv p cD (h + 1) W) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (y : Lb (side M h) → ℂ) (hy : ∀ u, ‖y u‖ ≤ 2 * P₀) :
    p.actS h W (F.shift (wF N h ν)) (fun u => y ((tau (blkI M h ν)).symm u)) = p.actS h W F y := by
  obtain ⟨-, a2, a3, -⟩ := H.dsp hF hFb y hy
  have key := dsp_sh (ν := ν) H hF hFb y hy
  rw [H.act (critF_sh (ν := ν) H.hh.le hF) (fbd_sh (wF N h ν) hFb) W _ fun u => hy _, H.act hF hFb W y hy, sum_si_sh (wI h (h + 1) ν) (fun q => ff p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) q),
    sum_si_sh (wI h (h + 1) ν) (fun q => W q (p.dsp h (F.shift (wF N h ν)) (fun u => y ((tau (blkI M h ν)).symm u)))), key]
  have e1 : ∑ q, ff p h (F.shift (wF N h ν)) 1 (fun u => y ((tau (blkI M h ν)).symm u)) (q + wI h (h + 1) ν) = ∑ q, ff p h F 1 y q := Finset.sum_congr rfl fun q _ => ff_sh H.hh key q
  have e2 : ∑ q, W (q + wI h (h + 1) ν) ((p.dsp h F y).shift (wF N h ν)) = ∑ q, W q (p.dsp h F y) := Finset.sum_congr rfl fun q _ => by
    rw [← upv_wI (ν := ν) (Nat.le_succ h) H.hh]; exact hW _ _ a2 a3 q
  rw [e1, e2]

theorem dens_sh (H : Stp p k gM h cD P₀) (hW : TInv p cD (h + 1) W) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (q : Si (side M (h + 1))) :
    densF (cbL (n := side M h)) (p.wgF h W (F.shift (wF N h ν))) (q + wI h (h + 1) ν) = densF (cbL (n := side M h)) (p.wgF h W F) q := by
  refine cov H.hP H.hw (tauE (blkI M h ν)) (fun y => ?_) (fun y => ?_) (fun y hy _ => ?_) (fun y => ?_) ?_
  · exact Equiv.sum_comp (tau (blkI M h ν)).symm fun u => y u ^ 2
  · rw [← Equiv.prod_comp (Equiv.addRight (wI (M := M) h (h + 1) ν)) (fun q => p.win h q (tauE (blkI M h ν) y))]
    refine Finset.prod_congr rfl fun q _ => ?_
    refine win_congr ?_ (fsh (blkI M h ν)) (fun b => ?_) fun b => ?_
    · show tauE (blkI M h ν) y (Sum.inl (q + wI h (h + 1) ν, 0)) ^ 2 + tauE (blkI M h ν) y (Sum.inl (q + wI h (h + 1) ν, 1)) ^ 2 = _
      rw [tauE_apply, tauE_apply, tau_inl (blkI M h ν) q 0, tau_inl (blkI M h ν) q 1]
    · exact @add_left_inj (Si (5 * side M h)) _ _ (wI (M := M) h (h + 1) ν) b.1.1 q
    · rw [tauE_apply, tau_inr]
  · exact act_sh H hW hF hFb (fun u => ((y u : ℝ) : ℂ)) hy
  · refine Finset.sum_equiv (tau (blkI M h ν)).symm (fun u => ?_) fun u _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := tau_filt (blkI M h ν) q ((tau (blkI M h ν)).symm u)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  · symm
    refine Finset.card_equiv (tau (blkI M h ν)) fun u => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact tau_filt (blkI M h ν) q u

/-- **translation invariance of the densities of a step**. -/
theorem SS_tr (H : Stp p k gM h cD P₀) (hW : TInv p cD (h + 1) W) : TInv p cD h (p.SS h W) := by
  have hh := H.hh.le
  have hone : ∀ (ν : Fin 3) (F : FF M N), p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD →
      p.CritF h (F.shift (upv N h (ev _ ν))) ∧ FBd N h (SysPt _) (fun _ => F.shift (upv N h (ev _ ν))) cD ∧ ∀ q, p.SS h W (q + ev _ ν) (F.shift (upv N h (ev _ ν))) = p.SS h W q F := fun ν F hF hFb => by
    have e0 : wI (M := M) h h ν = ev _ ν := by show 5 ^ (h - h) • ev _ ν = _; rw [Nat.sub_self, pow_zero, one_smul]
    have e1 : upv N h (ev (side M h) ν) = wF N h ν := by rw [← e0]; exact upv_wI le_rfl hh
    rw [e1]
    refine ⟨critF_sh hh hF, fbd_sh _ hFb, fun q => Finset.sum_congr rfl fun t _ => ?_⟩
    have e2 := (blkI M h ν).p q t
    rw [e0] at e2
    rw [e2]
    exact dens_sh H hW hF hFb _
  let P : Si (side M h) → Prop := fun v => ∀ F : FF M N, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → p.CritF h (F.shift (upv N h v)) ∧ FBd N h (SysPt _) (fun _ => F.shift (upv N h v)) cD ∧ ∀ q, p.SS h W (q + v) (F.shift (upv N h v)) = p.SS h W q F
  have hadd : ∀ v w, P v → P w → P (v + w) := fun v w hv hw F hF hFb => by
    obtain ⟨a1, a2, a3⟩ := hv F hF hFb
    obtain ⟨b1, b2, b3⟩ := hw _ a1 a2
    rw [ElP.upv_add hh, ElP.shift_add]
    exact ⟨b1, b2, fun q => by rw [← add_assoc, b3, a3]⟩
  have hzero : P 0 := fun F hF hFb => by
    have e : F.shift (upv N h (0 : Si (side M h))) = F := by
      rw [ElP.upv_zero]
      refine FF.ext (funext fun x => ?_) (funext fun x => ?_) (funext fun b => ?_)
      · show F.ψ (x - 0) = F.ψ x; rw [sub_zero]
      · show F.ψ' (x - 0) = F.ψ' x; rw [sub_zero]
      · show F.α (b.1 - 0, b.2) = F.α b; rw [sub_zero]
    rw [e]
    exact ⟨hF, hFb, fun q => by rw [add_zero]⟩
  have hsm : ∀ ν (j : ℕ), P (j • ev _ ν) := fun ν j => by
    induction j with
    | zero => rw [zero_nsmul]; exact hzero
    | succ j ih => rw [succ_nsmul]; exact hadd _ _ ih (hone ν)
  have hall : ∀ v, P v := fun v => by
    rw [ElP.vec_eq v]
    exact hadd _ _ (hadd _ _ (hsm 0 _) (hsm 1 _)) (hsm 2 _)
  exact fun F v hF hFb q => (hall v F hF hFb).2.2 q

end

end OnS

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-! ## Part 25: one step without regions -/

open OnS in
/-- **One step without regions.** -/
theorem stepOne [LamR] (h : Osgood) : StepOne := by
  intro δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨C₁, hC₁, hT⟩ := stepTay δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨g₁, hg₁, hg₁64, hcore⟩ := core hδ hMc hgM hgM1 f1 f3 ho hC₁
  obtain ⟨cg, hcg, hcg2, hGS⟩ := gaugeSol δ Mc gM k hδ hMc hgM hgM1 f1
  obtain ⟨CE, cE, hCE, hcE, hcE2, hEL⟩ := engLoc δ Mc gM k hδ hMc hgM hgM1 f1
  have hC10 : 0 < C₁ := by linarith
  refine ⟨g₁, hg₁, hg₁64, fun g hg hgg => ?_⟩
  have hggM : g ≤ gM := by linarith
  have hg1 : g ≤ 1 := by linarith
  obtain ⟨cs, hcs, hcs2, -, hcD⟩ := hcore g hg hgg
  refine ⟨min cs (min cg cE), lt_min hcs (lt_min hcg hcE), (min_le_left _ _).trans hcs2, fun cD hcD0 hcDs => ?_⟩
  have u1 : cD ≤ cs := hcDs.trans (min_le_left _ _)
  have u2 : cD ≤ cg := hcDs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have u3 : cD ≤ cE := hcDs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have u4 : cD ≤ k.c₂ := u1.trans hcs2
  obtain ⟨ε₁, Pm, C₀, hε₁, hPm, hC₀, hmain⟩ := hcD cD hcD0 u1
  refine ⟨ε₁, Pm, 375 * C₀ + 1, hε₁, hPm, by linarith, ?_⟩
  intro M N h' _ hh p P₀ hp hPP
  have f1' : MinF1 p.δ p.Mc gM k := by rw [hp.hδ, hp.hMc]; exact f1
  have f3' : MinF3 p.δ p.Mc gM k := by rw [hp.hδ, hp.hMc]; exact f3
  have ho' : MinHol p.δ p.Mc k := by rw [hp.hδ, hp.hMc]; exact ho
  have hSt : ∀ B : ℝ, 0 ≤ B → (P₀ ^ 3 + B * P₀) * p.ek h' ≤ ε₁ → Stp p k gM h' cD P₀ ∧ CorP p h' g cD C₁ B C₀ := fun B hB hsm => by
    obtain ⟨⟨n1, n2, n3⟩, hC⟩ := hmain M N h' hh p P₀ hp hPP B hB hsm
    exact ⟨⟨hh, hgM.le, hp.hc₀, f1', f3', ho', hp.div, hp.e_pos, hp.x_nonneg, hcD0, u4, hp.x_le, n1, hp.win, n2, n3⟩, hC⟩
  have hTay : ∀ (W : Si (side M (h' + 1)) → FF M N → ℂ) (B : ℝ), Loc p g cD (h' + 1) W B → TayP p h' g cD C₁ B W := fun W B hW s hs F hF hFb => by
    obtain ⟨c, -, c2, c3⟩ := hT M N h' hh p P₀ (stepOK_mono hp u4) g cD B (cD / C₁) g (4 * (g / 5)) W hg hggM hcD0 u4 hg.le (by positivity) (by linarith) (by positivity) (le_of_eq (by field_simp)) hW s hs F hF hFb
    exact ⟨c, c2, c3⟩
  have hxx : p.x₀ * 5 ^ (N - (h' + 1)) ≤ cD := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hp.x_nonneg).trans hp.x_le
  have hL := hEL cD hcD0 u3 M N (h' + 1) hp.div hh p hp.hδ hp.hMc hp.hc₀ hp.x_nonneg hxx
  constructor
  · intro W B hB hsm hW
    obtain ⟨hS, hC⟩ := hSt B hB hsm
    have hTW := hTay W B hW
    refine ⟨fun s hs F hF hFb x => (SS_bd hh hg.le hg1 hC hTW s hs F hF hFb x).mono (by linarith), fun n U F hU hF h1 h2 q => SS_hol h hS hg.le hg1 hC hTW n U F hU hF h1 h2 (fun G hG g1 g2 q => hW.hol n U G hU hG g1 g2 q) q, ?_, ?_, ?_, ?_⟩
    · have hGK := hGS M N h' hh.le
      rw [← hp.hδ, ← hp.hMc] at hGK
      exact SS_gauge hS (hGK p.K) u2 hL.gauge hW.gauge
    · exact fun F hF hFb q => Finset.sum_congr rfl fun t _ => dens_conj hS hF hFb hW.conj _
    · exact SS_tr hS hW.trans
    · intro F hF hFb hR q
      unfold Par.SS
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun t _ => hS.real hF hFb hR hW.real _
  · intro S W B hB hsm hW hWc F q hF hFb
    obtain ⟨hS, hC⟩ := hSt B hB hsm
    exact SS_cont hS hg.le hC hB hC10 (fun r hr => hTay (W r) B (hW r hr)) hWc hF hFb q

end

end PaperLean

#print axioms PaperLean.stepOne
