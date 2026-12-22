import PaperNTs

/-!
# A4 of `PaperNTs`: one free label (`FreeLabel`)

1. `prod_free`: factors `1 + b 1_(B u)`, each independent of the other labels of `T`, are integrated one label after the other.
2. `one_free`: a density on a window `|t| ≤ P` that changes at most by the factor `e²` over the distance `1/L` has over a set inside an interval of
   length `2 s` at most the integral `2 e² s L` times its integral.
3. `quad_change`, `res_change`, `tie_change`: when one label outside the components moves by at most `1/(1 + P Λ₁)`, the quadratic part changes at most
   by 1, the residues by `4 δ`, the ties by `8 δ`, with `δ ≤ 1/32` (`Sec8.exists_tau`, with the decay `κ'/16`).
4. `dens_change`, `dnn_change`: so the density changes at most by the factor `e²`; `freeLabel`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NTFree

/-- factors that are free one coordinate at a time: integrate the coordinates of `T` one after the other. -/
theorem prod_free {O W : Type} [Fintype O] [DecidableEq O] [MeasureSpace W] [SFinite (volume : Measure W)]
    (h : (O → ℝ) × W → ℝ≥0∞) (hh : Measurable h) (B : O → Set ((O → ℝ) × W)) (hB : ∀ u, MeasurableSet (B u)) (b C : ℝ≥0∞) (T : Finset O)
    (hind : ∀ u ∈ T, ∀ u' ∈ T, u' ≠ u → ∀ (p : (O → ℝ) × W) (t : ℝ), (Function.update p.1 u' t, p.2) ∈ B u ↔ p ∈ B u)
    (hone : ∀ u ∈ T, ∀ p : (O → ℝ) × W, ∫⁻ t, h (Function.update p.1 u t, p.2) * (1 + if (Function.update p.1 u t, p.2) ∈ B u then b else 0) ≤
      C * ∫⁻ t, h (Function.update p.1 u t, p.2)) :
    ∫⁻ p, h p * ∏ u ∈ T, (1 + if p ∈ B u then b else 0) ≤ C ^ T.card * ∫⁻ p, h p := by
  have hfm : ∀ u, Measurable fun p : (O → ℝ) × W => (1 + if p ∈ B u then b else 0 : ℝ≥0∞) := fun u =>
    Measurable.const_add (Measurable.ite (hB u) measurable_const measurable_const) 1
  have hpm : ∀ S : Finset O, Measurable fun p : (O → ℝ) × W => ∏ u ∈ S, (1 + if p ∈ B u then b else 0 : ℝ≥0∞) := fun S =>
    Finset.measurable_fun_prod _ fun u _ => hfm u
  induction T using Finset.induction_on with
  | empty => simp
  | insert u T hu ih =>
    have ih' := ih (fun v hv v' hv' => hind v (mem_insert_of_mem hv) v' (mem_insert_of_mem hv')) (fun v hv => hone v (mem_insert_of_mem hv))
    rw [card_insert_of_notMem hu, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_right ih' C)
    have m0 : Measurable fun p : (O → ℝ) × W => h p * ∏ v ∈ T, (1 + if p ∈ B v then b else 0 : ℝ≥0∞) := hh.mul (hpm _)
    rw [← lintegral_const_mul _ m0]
    have m1 : Measurable fun p : (O → ℝ) × W => h p * ∏ v ∈ insert u T, (1 + if p ∈ B v then b else 0 : ℝ≥0∞) := hh.mul (hpm _)
    have m2 : Measurable fun p : (O → ℝ) × W => C * (h p * ∏ v ∈ T, (1 + if p ∈ B v then b else 0 : ℝ≥0∞)) := (hh.mul (hpm T)).const_mul _
    rw [show (volume : Measure ((O → ℝ) × W)) = (volume : Measure (O → ℝ)).prod volume from rfl, lintegral_prod_symm _ m1.aemeasurable, lintegral_prod_symm _ m2.aemeasurable]
    refine lintegral_mono fun w => ?_
    refine lintegral_le_of_lmarginal_le (μ := fun _ : O => (volume : Measure ℝ)) {u} (m1.comp measurable_prodMk_right) (m2.comp measurable_prodMk_right) fun x => ?_
    rw [lmarginal_singleton, lmarginal_singleton]
    have e : ∀ t, ∏ v ∈ T, (1 + if (Function.update x u t, w) ∈ B v then b else 0 : ℝ≥0∞) = ∏ v ∈ T, (1 + if (x, w) ∈ B v then b else 0 : ℝ≥0∞) := fun t => by
      refine prod_congr rfl fun v hv => ?_
      have h1 := hind v (mem_insert_of_mem hv) u (mem_insert_self _ _) (fun h2 => hu (h2 ▸ hv)) (x, w) t
      simp only at h1
      simp only [h1]
    simp only [Function.comp_def, prod_insert hu, e]
    have h1 := hone u (mem_insert_self _ _) (x, w)
    simp only at h1
    have m3 : Measurable fun t : ℝ => ((Function.update x u t, w) : (O → ℝ) × W) := (measurable_update x).prodMk measurable_const
    calc ∫⁻ t, h (Function.update x u t, w) * ((1 + if (Function.update x u t, w) ∈ B u then b else 0) * ∏ v ∈ T, (1 + if (x, w) ∈ B v then b else 0))
        = (∫⁻ t, h (Function.update x u t, w) * (1 + if (Function.update x u t, w) ∈ B u then b else 0)) * ∏ v ∈ T, (1 + if (x, w) ∈ B v then b else 0) := by
          have m4 : Measurable fun t : ℝ => h (Function.update x u t, w) * (1 + if (Function.update x u t, w) ∈ B u then b else 0 : ℝ≥0∞) := (hh.mul (hfm u)).comp m3
          rw [← lintegral_mul_const _ m4]
          exact lintegral_congr fun t => by simp only [mul_assoc]
      _ ≤ (C * ∫⁻ t, h (Function.update x u t, w)) * ∏ v ∈ T, (1 + if (x, w) ∈ B v then b else 0) := mul_le_mul_left h1 _
      _ = ∫⁻ t, C * (h (Function.update x u t, w) * ∏ v ∈ T, (1 + if (x, w) ∈ B v then b else 0)) := by
          have m4 : Measurable fun t : ℝ => h (Function.update x u t, w) := hh.comp m3
          have m5 : Measurable fun t : ℝ => h (Function.update x u t, w) * ∏ v ∈ T, (1 + if (x, w) ∈ B v then b else 0 : ℝ≥0∞) := m4.mul_const _
          rw [lintegral_const_mul _ m5, lintegral_mul_const _ m4, mul_assoc]

/-- a density on a window that changes at most by the factor `e²` over the distance `1/L`: the integral over a set inside an interval. -/
theorem one_free {P L s β : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hs : 0 < s) (hβ : 0 ≤ β) (h : ℝ → ℝ≥0∞) (hh : Measurable h)
    (hw : ∀ t, h t ≠ 0 → |t| ≤ P) (hr : ∀ t t', |t| ≤ P → |t'| ≤ P → |t - t'| ≤ 1 / L → h t ≤ ENNReal.ofReal (Real.exp 2) * h t')
    (B : Set ℝ) (a : ℝ) (ha : ∀ t, |t| ≤ P → t ∈ B → |t - a| ≤ s) :
    ∫⁻ t, h t * (1 + if t ∈ B then ENNReal.ofReal β else 0) ≤ ENNReal.ofReal (1 + 16 * β * s * L) * ∫⁻ t, h t := by
  have hL0 : 0 < L := by linarith
  -- the density at a point is at most the constant times the integral
  have h1 : ∀ t, h t ≤ ENNReal.ofReal (Real.exp 2 * L) * ∫⁻ t', h t' := by
    intro t
    by_cases ht : h t = 0
    · rw [ht]; exact zero_le
    have htP := hw t ht
    obtain ⟨c, h2, h3⟩ : ∃ c : ℝ, (∀ x ∈ Set.Icc c (c + 1 / L), |x| ≤ P) ∧ ∀ x ∈ Set.Icc c (c + 1 / L), |t - x| ≤ 1 / L := by
      have hi : 0 < 1 / L := by positivity
      have hi1 : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
      rw [abs_le] at htP
      by_cases h0 : 0 ≤ t
      · refine ⟨t - 1 / L, fun x hx => abs_le.2 ⟨?_, ?_⟩, fun x hx => abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [hx.1, hx.2]
      · push Not at h0
        refine ⟨t, fun x hx => abs_le.2 ⟨?_, ?_⟩, fun x hx => abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [hx.1, hx.2]
    have h4 : h t * ENNReal.ofReal (1 / L) ≤ ENNReal.ofReal (Real.exp 2) * ∫⁻ t', h t' := by
      calc h t * ENNReal.ofReal (1 / L) = ∫⁻ _ in Set.Icc c (c + 1 / L), h t := by
            rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
        _ ≤ ∫⁻ x in Set.Icc c (c + 1 / L), ENNReal.ofReal (Real.exp 2) * h x := setLIntegral_mono' measurableSet_Icc fun x hx => hr t x htP (h2 x hx) (h3 x hx)
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp 2) * h x := setLIntegral_le_lintegral _ _
        _ = _ := lintegral_const_mul _ hh
    have h5 : ENNReal.ofReal (1 / L) * ENNReal.ofReal L = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hL0.ne', ENNReal.ofReal_one]
    calc h t = h t * ENNReal.ofReal (1 / L) * ENNReal.ofReal L := by rw [mul_assoc, h5, mul_one]
      _ ≤ ENNReal.ofReal (Real.exp 2) * (∫⁻ t', h t') * ENNReal.ofReal L := mul_le_mul_left h4 _
      _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
  -- the integral over the set
  have h2 : ∫⁻ t, h t * (if t ∈ B then ENNReal.ofReal β else 0) ≤ ENNReal.ofReal (16 * β * s * L) * ∫⁻ t, h t := by
    calc ∫⁻ t, h t * (if t ∈ B then ENNReal.ofReal β else 0)
        ≤ ∫⁻ t, (Set.Icc (a - s) (a + s)).indicator (fun _ => ENNReal.ofReal (Real.exp 2 * L) * (∫⁻ t', h t') * ENNReal.ofReal β) t := by
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ B
          · by_cases h0 : h t = 0
            · simp [h0]
            have h3 := abs_le.1 (ha t (hw t h0) ht)
            rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨by linarith, by linarith⟩)]
            simp only [ht, if_true]
            exact mul_le_mul_left (h1 t) _
          · simp [ht]
      _ = ENNReal.ofReal (Real.exp 2 * L) * (∫⁻ t', h t') * ENNReal.ofReal β * ENNReal.ofReal (2 * s) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]; congr 2; ring
      _ = ENNReal.ofReal (Real.exp 2 * L * β * (2 * s)) * ∫⁻ t', h t' := by
          rw [ENNReal.ofReal_mul (p := Real.exp 2 * L * β) (by positivity), ENNReal.ofReal_mul (p := Real.exp 2 * L) (by positivity)]; ring
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h3 : Real.exp 2 ≤ 8 := by
            have h4 := Real.exp_one_lt_d9
            have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [h5]; nlinarith [Real.exp_pos 1]
          have h4 : 0 ≤ L * β * (2 * s) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  calc ∫⁻ t, h t * (1 + if t ∈ B then ENNReal.ofReal β else 0) = (∫⁻ t, h t) + ∫⁻ t, h t * (if t ∈ B then ENNReal.ofReal β else 0) := by
        rw [← lintegral_add_left hh]
        exact lintegral_congr fun t => by rw [mul_add, mul_one]
    _ ≤ (∫⁻ t, h t) + ENNReal.ofReal (16 * β * s * L) * ∫⁻ t, h t := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

section Dens

open Sec8

variable {R : ℕ} [NeZero R] {K : Comps R}

/-- the quadratic form when one label moves. -/
theorem quad_change {Q : Matrix (A0Var R) (A0Var R) ℝ} (hQ : Q.IsSymm) {P Λ₁ : ℝ} (hP : 0 ≤ P) (u : A0Var R) (hΛ : ∑ v, |Q u v| ≤ Λ₁) (x x' : A0Var R → ℝ)
    (h : ∀ v, v ≠ u → x v = x' v) (hx : ∀ v, |x v| ≤ P) (hx' : ∀ v, |x' v| ≤ P) :
    |1 / 2 * (x ⬝ᵥ (Q *ᵥ x)) - 1 / 2 * (x' ⬝ᵥ (Q *ᵥ x'))| ≤ |x u - x' u| * (P * Λ₁) := by
  have h1 : x ⬝ᵥ (Q *ᵥ x) - x' ⬝ᵥ (Q *ᵥ x') = (x - x') ⬝ᵥ (Q *ᵥ (x + x')) := by
    have h2 : x' ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ x') := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
    rw [mulVec_add, sub_dotProduct, dotProduct_add, dotProduct_add, h2]
    ring
  have h3 : (x - x') ⬝ᵥ (Q *ᵥ (x + x')) = (x u - x' u) * ∑ v, Q u v * (x v + x' v) := by
    unfold dotProduct
    rw [Finset.sum_eq_single u (fun v _ hv => by rw [Pi.sub_apply, h v hv, sub_self, zero_mul]) (fun hu => absurd (mem_univ u) hu)]
    rfl
  have h4 : |∑ v, Q u v * (x v + x' v)| ≤ Λ₁ * (2 * P) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun v _ => ?_) ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right hΛ (by positivity))))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [hx v, hx' v])) (abs_nonneg _)
  rw [← mul_sub, h1, h3, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * (|x u - x' u| * |∑ v, Q u v * (x v + x' v)|) ≤ 1 / 2 * (|x u - x' u| * (Λ₁ * (2 * P))) := by gcongr
    _ = _ := by ring

/-- the residues when one label moves. -/
theorem res_change (E : Expo K) {θ κ' κ₀ δ C : ℝ} (hθ : 0 ≤ θ) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ ≤ κ' / 16) (hκ' : 0 < κ') (h1 : θ * Real.exp κ₀ ≤ δ)
    (hC : ∀ x : Cube R, ∑ y, Real.exp (-(κ' / 4) * (dT x y : ℝ)) ≤ C) (hδC : δ * C ≤ 1 / 2)
    (hres : ∀ A, A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ E.P) → |E.gR A x| ≤ θ ^ A.card * Real.exp (-κ' * (treeLen A : ℝ)))
    (S : Finset (Cube R)) (u : A0Var R) (x x' : A0Var R → ℝ) (h : ∀ v, v ≠ u → x v = x' v) (hx : ∀ v, |x v| ≤ E.P) (hx' : ∀ v, |x' v| ≤ E.P) :
    |∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A S, E.gR A x - ∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A S, E.gR A x'| ≤ 4 * δ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (res_sum hθ hκ hκ' h1 hC hδC (own u)))
  have hz : ∀ A : Finset (Cube R), own u ∉ A → E.gR A x - E.gR A x' = 0 := fun A hA => by
    rw [E.gR_reads A x x' fun v hv => h v fun hv' => hA (by subst hv'; simpa [lab] using hv), sub_self]
  rw [← sum_filter_add_sum_filter_not _ (fun A : Finset (Cube R) => own u ∈ A), sum_eq_zero (s := filter (fun A => ¬ own u ∈ A) _) (fun A hA => by rw [hz A (mem_filter.1 hA).2, abs_zero]), add_zero, filter_filter]
  refine (Finset.sum_le_sum fun A hA => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2.2⟩) fun A _ _ => mul_nonneg (aRes_nonneg hθ A) (Real.exp_pos _).le)
  have hA' := (mem_filter.1 hA).2.1.1
  have h2 : aRes θ κ' A ≤ aRes θ κ' A * Real.exp (κ₀ * ((A.card : ℝ) + (treeLen A : ℝ))) := le_mul_of_one_le_right (aRes_nonneg hθ A) (Real.one_le_exp (by positivity))
  refine le_trans ((abs_sub _ _).trans (add_le_add (hres A hA' x fun v _ => hx v) (hres A hA' x' fun v _ => hx' v))) (le_trans (le_of_eq ?_) h2)
  unfold aRes; ring

/-- the ties when one label outside the components moves. -/
theorem tie_change (E : Expo K) {θ κ' κ₀ δ Cq r C : ℝ} (hθ : 0 ≤ θ) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ ≤ κ' / 16) (hκ' : 0 < κ') (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 1 ≤ Cq)
    (hr : 0 ≤ r) (h1 : θ * Real.exp κ₀ ≤ δ * (δ / (Cq * Real.exp κ₀))) (h2 : Cq * Real.exp κ₀ * Real.exp (-(κ' * r / 16)) ≤ δ)
    (hC : ∀ x : Cube R, ∑ y, Real.exp (-(κ' / 4) * (dT x y : ℝ)) ≤ C) (hδC : 2 * δ * C ≤ 1 / 2) {σ : Finset K.C} (hσ : K.Sep σ)
    (hfar : ∀ c c', K.sep c c' → ∀ z ∈ K.W c, ∀ y ∈ K.W c', r ≤ (dT z y : ℝ))
    (htie : ∀ q A, K.IsTie σ q A → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ u ∈ lab A, |x u| ≤ E.P) →
      |E.gT q A (K.hit σ q) x w| ≤ Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)))
    (u : A0Var R) (hu : own u ∉ K.WW σ) (x x' : A0Var R → ℝ) (w : ∀ c, K.Om c) (h : ∀ v, v ≠ u → x v = x' v) (hx : ∀ v, |x v| ≤ E.P) (hx' : ∀ v, |x' v| ≤ E.P)
    (hP : ∀ c ∈ σ, E.Phi c x (w c) ≠ 0) (hP' : ∀ c ∈ σ, E.Phi c x' (w c) ≠ 0) :
    |∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, E.gT p.1 p.2 (K.hit σ p.1) x w -
      ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, E.gT p.1 p.2 (K.hit σ p.1) x' w| ≤ 8 * δ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (tie_sum hθ hκ₀ hκ hκ' hδ0 hδ1 hCq hr h1 h2 hC hδC (own u)))
  have hz : ∀ p : Finset (Cube R) × Finset (Cube R), own u ∉ p.2 → E.gT p.1 p.2 (K.hit σ p.1) x w - E.gT p.1 p.2 (K.hit σ p.1) x' w = 0 := fun p hp => by
    rw [E.gT_reads p.1 p.2 (K.hit σ p.1) x x' w w (fun v hv => h v fun hv' => ?_) (fun _ _ => rfl), sub_self]
    subst hv'
    have h3 : own v ∈ K.WW (K.hit σ p.1) ∪ p.2 := by simpa [lab] using (mem_sdiff.1 hv).1
    rcases mem_union.1 h3 with h4 | h4
    · obtain ⟨c, hc, h5⟩ := mem_biUnion.1 h4
      exact hu (mem_biUnion.2 ⟨c, (mem_filter.1 hc).1, h5⟩)
    · exact hp h4
  rw [← sum_filter_of_ne (p := fun p : Finset (Cube R) × Finset (Cube R) => own u ∈ p.2) (fun p _ hp => by_contra fun hp' => hp (by rw [hz p hp', abs_zero])), filter_filter]
  refine (Finset.sum_le_sum fun p hp => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.2 ⟨mem_univ _, ?_⟩) fun p _ _ => mul_nonneg (aTie_nonneg hθ (by linarith) p.1 p.2) (Real.exp_pos _).le)
  · have hT := (mem_filter.1 hp).2.1
    have h3 : aTie θ κ' Cq r p.1 p.2 ≤ aTie θ κ' Cq r p.1 p.2 * Real.exp (κ₀ * (((p.1 ∪ p.2).card : ℝ) + (treeLen (p.1 ∪ p.2) : ℝ))) :=
      le_mul_of_one_le_right (aTie_nonneg hθ (by linarith) p.1 p.2) (Real.one_le_exp (by positivity))
    refine le_trans ((abs_sub _ _).trans (add_le_add (htie p.1 p.2 hT x w hP fun v _ => hx v) (htie p.1 p.2 hT x' w hP' fun v _ => hx' v))) (le_trans (le_of_eq ?_) h3)
    unfold aTie
    rw [if_pos (tie_far hσ hT hfar)]; ring
  · have h3 := (mem_filter.1 hp).2
    exact ⟨⟨h3.1.1, h3.1.2.1⟩, mem_union_right _ h3.2⟩

/-- the density at two points of the window that differ in one label outside the components. -/
theorem dens_change (E : Expo K) {δ P Λ₁ : ℝ} {σ : Finset K.C} (hδ : δ ≤ 1 / 12) (hP0 : 0 ≤ E.P) (hPP : E.P = P) (u : A0Var R) (hu : own u ∉ K.WW σ) (hs : E.Hs.IsSymm)
    (hΛ : ∑ v, |E.Hs u v| ≤ Λ₁) (w : ∀ c, K.Om c)
    (h1 : ∀ x x' : A0Var R → ℝ, (∀ v, v ≠ u → x v = x' v) → (∀ v, |x v| ≤ E.P) → (∀ v, |x' v| ≤ E.P) →
      |∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A (K.WW σ), E.gR A x - ∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A (K.WW σ), E.gR A x'| ≤ 4 * δ)
    (h2 : ∀ x x' : A0Var R → ℝ, (∀ v, v ≠ u → x v = x' v) → (∀ v, |x v| ≤ E.P) → (∀ v, |x' v| ≤ E.P) →
      (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ c ∈ σ, E.Phi c x' (w c) ≠ 0) →
      |∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, E.gT p.1 p.2 (K.hit σ p.1) x w -
        ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, E.gT p.1 p.2 (K.hit σ p.1) x' w| ≤ 8 * δ)
    (x x' : A0Var R → ℝ) (h : ∀ v, v ≠ u → x v = x' v) (hx : E.dens σ x w ≠ 0 → ∀ v, |x v| ≤ E.P) (hx' : |x' u| ≤ E.P) (hd : |x u - x' u| ≤ 1 / (1 + P * Λ₁)) :
    ‖E.dens σ x w‖ ≤ Real.exp 2 * ‖E.dens σ x' w‖ := by
  by_cases h0 : E.dens σ x w = 0
  · rw [h0, norm_zero]; positivity
  subst hPP
  have hx := hx h0
  have hx2 : ∀ v, |x' v| ≤ E.P := fun v => by
    by_cases hv : v = u
    · rw [hv]; exact hx'
    · rw [← h v hv]; exact hx v
  have hr : ∀ c ∈ σ, ∀ v ∈ lab (K.W c) \ K.H c, x v = x' v := fun c hc v hv => h v fun hv' => by
    subst hv'
    exact hu (mem_biUnion.2 ⟨c, hc, by simpa [lab] using (mem_sdiff.1 hv).1⟩)
  have hPhi : ∀ c ∈ σ, E.Phi c x (w c) = E.Phi c x' (w c) := fun c hc => E.Phi_reads c _ x x' (hr c hc)
  have hgS : ∀ c ∈ σ, E.gS c x (w c) = E.gS c x' (w c) := fun c hc => E.gS_reads c _ x x' (hr c hc)
  have hchi : ∀ y : A0Var R → ℝ, (∀ v, |y v| ≤ E.P) → ∏ v ∈ univ \ lab (K.WW σ), E.chi y v = 1 := fun y hy => prod_eq_one fun v _ => if_pos (hy v)
  have hne : ∀ c ∈ σ, E.Phi c x (w c) ≠ 0 := by
    unfold Expo.dens at h0
    exact prod_ne_zero_iff.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have hq := quad_change hs hP0 u hΛ x x' h hx hx2
  have hΛ0 : 0 ≤ Λ₁ := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hΛ
  have hq1 : |x u - x' u| * (E.P * Λ₁) ≤ 1 := by
    have h5 : 0 ≤ E.P * Λ₁ := mul_nonneg hP0 hΛ0
    refine (mul_le_mul_of_nonneg_right hd h5).trans ?_
    rw [one_div, inv_mul_le_iff₀ (by linarith)]
    linarith
  have h3 := h1 x x' h hx hx2
  have h4 := h2 x x' h hx hx2 hne fun c hc => by rw [← hPhi c hc]; exact hne c hc
  have hact : -E.act σ x w ≤ 2 + -E.act σ x' w := by
    unfold Expo.act
    rw [Finset.sum_congr rfl hgS]
    have a1 := (abs_le.1 (hq.trans hq1)).1
    have a2 := (abs_le.1 h3).1
    have a3 := (abs_le.1 h4).1
    linarith
  have hn : ∀ r : ℝ, ‖((Real.exp r : ℝ) : ℂ)‖ = Real.exp r := fun r => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold Expo.dens
  rw [hchi x hx, hchi x' hx2, Finset.prod_congr rfl hPhi, norm_mul, norm_mul, norm_mul, norm_mul, hn, hn]
  calc ‖∏ c ∈ σ, E.Phi c x' (w c)‖ * ‖((1 : ℝ) : ℂ)‖ * Real.exp (-E.act σ x w) ≤ ‖∏ c ∈ σ, E.Phi c x' (w c)‖ * ‖((1 : ℝ) : ℂ)‖ * (Real.exp 2 * Real.exp (-E.act σ x' w)) := by
        rw [← Real.exp_add]
        gcongr
    _ = _ := by ring

theorem ext_self (O : Finset (A0Var R)) (y : ↥O → ℝ) (u : ↥O) (t : ℝ) : PRF1P.ext O (Function.update y u t) u = t := by
  unfold PRF1P.ext; rw [dif_pos u.2]; exact Function.update_self _ _ _

theorem ext_ne (O : Finset (A0Var R)) (y : ↥O → ℝ) (u : ↥O) (t t' : ℝ) (v : A0Var R) (hv : v ≠ u.1) :
    PRF1P.ext O (Function.update y u t) v = PRF1P.ext O (Function.update y u t') v := by
  unfold PRF1P.ext
  split_ifs with h
  · have h1 : (⟨v, h⟩ : ↥O) ≠ u := fun h2 => hv (congrArg Subtype.val h2)
    rw [Function.update_of_ne h1, Function.update_of_ne h1]
  · rfl

theorem ext_out (σ : Finset K.C) (x : ↥(univ \ K.HH σ) → ℝ) : ∀ u ∈ K.HH σ, PRF1P.ext (univ \ K.HH σ) x u = 0 :=
  fun _ hu => dif_neg fun h => (mem_sdiff.1 h).2 hu

theorem dnn_meas (E : Expo K) (σ : Finset K.C) : Measurable (E.dnn σ) := by
  have h : Measurable fun p : (↥(univ \ K.HH σ) → ℝ) × (∀ c : σ, K.Om c) => (PRF1P.ext (univ \ K.HH σ) p.1, p.2) :=
    ((ext_meas (univ \ K.HH σ)).comp measurable_fst).prodMk measurable_snd
  have h2 := (IsP.dens_meas E σ).comp h
  simp only [Function.comp_def] at h2
  exact h2

/-- the density as a function of one label. -/
theorem dnn_change (E : Expo K) {κ' Cq δ τ C θ Λ₁ : ℝ} (hκ' : 0 < κ') (hCq : 1 ≤ Cq) (d0 : 0 < δ) (d1 : δ ≤ 1 / 12) (dC : 2 * δ * C ≤ 1 / 2) (τ0 : 0 < τ)
    (t1 : θ * Real.exp (κ' / 16) ≤ δ * (δ / (Cq * Real.exp (κ' / 16)))) (t2 : Cq * Real.exp (κ' / 16) * Real.exp (-(κ' * (1 / τ) / 16)) ≤ δ)
    (hC : ∀ x : Cube R, ∑ y, Real.exp (-(κ' / 4) * (dT x y : ℝ)) ≤ C) (hP0 : 0 ≤ E.P) (hθ0 : 0 ≤ θ) (hs : E.Hs.IsSymm)
    (hfar : ∀ c c', K.sep c c' → ∀ z ∈ K.W c, ∀ y ∈ K.W c', 1 / τ ≤ (dT z y : ℝ))
    (hres : ∀ A, A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ E.P) → |E.gR A x| ≤ θ ^ A.card * Real.exp (-κ' * (treeLen A : ℝ)))
    {σ : Finset K.C} (hσ : K.Sep σ)
    (htie : ∀ q A, K.IsTie σ q A → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ u ∈ lab A, |x u| ≤ E.P) →
      |E.gT q A (K.hit σ q) x w| ≤ Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)))
    (u : ↥(univ \ K.HH σ)) (hu : own u.1 ∉ K.WW σ) (hΛ : ∑ v, |E.Hs u v| ≤ Λ₁) (p : Pnt K σ) (t t' : ℝ) (ht' : |t'| ≤ E.P) (hd : |t - t'| ≤ 1 / (1 + E.P * Λ₁)) :
    ‖E.dnn σ (Function.update p.1 u t, p.2)‖ₑ ≤ ENNReal.ofReal (Real.exp 2) * ‖E.dnn σ (Function.update p.1 u t', p.2)‖ₑ := by
  have hκ₀ : 0 ≤ κ' / 16 := by positivity
  have t3 : θ * Real.exp (κ' / 16) ≤ δ := by
    refine t1.trans (mul_le_of_le_one_right d0.le ?_)
    have h1 : 1 ≤ Cq * Real.exp (κ' / 16) := one_le_mul_of_one_le_of_one_le hCq (Real.one_le_exp hκ₀)
    rw [div_le_one (by linarith)]
    linarith
  have key : ‖E.dens σ (PRF1P.ext (univ \ K.HH σ) (Function.update p.1 u t)) (K.extw σ p.2)‖ ≤ Real.exp 2 * ‖E.dens σ (PRF1P.ext (univ \ K.HH σ) (Function.update p.1 u t')) (K.extw σ p.2)‖ := by
    refine dens_change E (δ := δ) (P := E.P) (Λ₁ := Λ₁) d1 hP0 rfl u.1 hu hs hΛ _ (fun x x' h hx hx' => ?_) (fun x x' h hx hx' h1 h2 => ?_) _ _ (ext_ne _ p.1 u t t')
      (fun h v => IsP.dens_win E _ (ext_out σ _) hP0 _ h v) (by rw [ext_self]; exact ht') (by rw [ext_self, ext_self]; exact hd)
    · exact res_change E hθ0 hκ₀ le_rfl hκ' t3 hC (by nlinarith) hres (K.WW σ) u.1 x x' h hx hx'
    · exact tie_change E hθ0 hκ₀ le_rfl hκ' d0 (by linarith) hCq (by positivity) t1 t2 hC dC hσ hfar htie u.1 hu x x' _ h hx hx' h1 h2
  have h1 := ENNReal.ofReal_le_ofReal key
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm_eq_enorm, ofReal_norm_eq_enorm] at h1
  exact h1

end Dens

end NTFree

open NTFree in
/-- **A4.** -/
theorem freeLabel : FreeLabel := by
  intro κ' Cq hκ' hCq
  obtain ⟨C, hC0, hC⟩ := Sec8.lattice_sum (by positivity : 0 < κ' / 4)
  obtain ⟨δ, τ, d0, d1, dC, dε, τ0, τ1, _, t1, t2, _⟩ := Sec8.exists_tau (κ' := κ') (Cq := Cq) (κ₀ := κ' / 16) (ε := 1 / 4) (C := C) (ζ := 1) hκ' hCq (by norm_num) hC0 one_pos
  refine ⟨τ, τ0, ?_⟩
  intro R _ K E μ Λ Kd ν κ₀ η cm hB Λ₁ hΛ σ hσ T hT B hBm s hs hind hint β hβ
  obtain ⟨θ, hθ0, hθτ, hres, htie⟩ := hB.small
  have hr1 : 1 ≤ 1 / τ := by rw [le_div_iff₀ τ0]; linarith
  have hP1 : 1 ≤ E.P := hr1.trans hB.P_large
  have hP0 : 0 ≤ E.P := by linarith
  have t1' : θ * Real.exp (κ' / 16) ≤ δ * (δ / (Cq * Real.exp (κ' / 16))) := (mul_le_mul_of_nonneg_right hθτ (Real.exp_pos _).le).trans t1
  have hO : ∀ u ∈ T, u ∈ univ \ K.HH σ := fun u hu => mem_sdiff.2 ⟨mem_univ _, fun h => hT u hu (by simpa [lab] using Sec8.HH_sub σ h)⟩
  have hone : ∀ u : ↥(univ \ K.HH σ), u.1 ∈ T → ∀ p : Pnt K σ,
      ∫⁻ t, ‖E.dnn σ (Function.update p.1 u t, p.2)‖ₑ * (1 + if (Function.update p.1 u t, p.2) ∈ B u then ENNReal.ofReal β else 0) ≤
        ENNReal.ofReal (1 + 16 * β * s * (1 + E.P * Λ₁)) * ∫⁻ t, ‖E.dnn σ (Function.update p.1 u t, p.2)‖ₑ := by
    intro u hu p
    obtain ⟨a, ha⟩ := hint u.1 hu u.2 p
    have hΛ0 : 0 ≤ Λ₁ := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hΛ u)
    refine one_free (P := E.P) (L := 1 + E.P * Λ₁) (by nlinarith) hP1 hs hβ (fun t => ‖E.dnn σ (Function.update p.1 u t, p.2)‖ₑ) ?_ (fun t ht => ?_) (fun t t' ht ht' hd => ?_)
      {t | (Function.update p.1 u t, p.2) ∈ B u} a fun t ht h => ha t ht h
    · exact ((dnn_meas E σ).enorm).comp ((measurable_update p.1).prodMk measurable_const)
    · have h1 : E.dnn σ (Function.update p.1 u t, p.2) ≠ 0 := fun h => ht (by rw [h, enorm_zero])
      have h2 := IsP.dens_win E _ (ext_out σ _) hP0 _ h1 u.1
      rwa [ext_self] at h2
    · exact dnn_change E hκ' hCq d0 (by linarith) dC τ0 t1' t2 (hC R) hP0 hθ0 hB.symm hB.sep_far hres hσ (fun q A => htie σ q A hσ) u (hT _ hu) (hΛ _) p t t' ht' hd
  have key := prod_free (h := fun p : Pnt K σ => ‖E.dnn σ p‖ₑ) (dnn_meas E σ).enorm (fun u : ↥(univ \ K.HH σ) => B u.1) (fun u => hBm _) (ENNReal.ofReal β) (ENNReal.ofReal (1 + 16 * β * s * (1 + E.P * Λ₁)))
    (T.subtype fun u => u ∈ univ \ K.HH σ) (fun u hu u' hu' hne p t => hind u (mem_subtype.1 hu) u' (mem_subtype.1 hu') (fun h => hne (Subtype.ext h)) u'.2 p t) fun u hu p => hone u (mem_subtype.1 hu) p
  have e1 : (T.subtype fun u => u ∈ univ \ K.HH σ).card = T.card := by
    rw [card_subtype, filter_true_of_mem hO]
  rw [e1] at key
  refine le_trans (le_of_eq ?_) key
  refine lintegral_congr fun p => ?_
  rw [prod_subtype_of_mem (fun u => (1 + if p ∈ B u then ENNReal.ofReal β else 0 : ℝ≥0∞)) hO]

end

end PaperLean

#print axioms PaperLean.freeLabel
