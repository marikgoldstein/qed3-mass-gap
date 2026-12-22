import PaperNGlow
import PaperNtUnit
import PaperNtGas

/-!
# `SchwarzLog` and `BulkW` of `PaperNGlow`: components change little

`schwarzLog` (`C = 8`): on `|w| < W` the polynomial `S` has no zero, so `S = S(0) exp h` with `h` holomorphic, `h(0) = 0` (`NGbulk.exists_log`, a primitive of
`S'/S`); `Re h ≤ 2 m`; Borel-Caratheodory at `|w| = 1` gives `|h(1)| ≤ 4 m/(W - 1) ≤ 8 m/W`.
`bulkW`: every factor `Φ_c` is multiplied by a complex number `w`, `|w| ≤ W ≤ exp(κ₀ s₀/4)` (`NGbulk.scl`). The price of a component is multiplied by `|w|`, so the
bounds hold with `κ₀/2` in place of `κ₀` (`scl_bounds`), also after `Expo.abst` with `β ≤ κ₀/8` (`abst_bounds'`), and `unitBulk` (with `gasBulk`) holds for all these `w`
with one constant `Z0`. The sum over the families is `Z0 S(w)`, `S` a polynomial, `S(0) Z0` the integral of the empty family; then `schwarzLog`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGbulk

/-- a polynomial without zeros on a ball is `S(0) exp h` there, `h` holomorphic, `h(0) = 0`. -/
theorem exists_log (S : Polynomial ℂ) {W : ℝ} (hW : 0 < W) (h0 : ∀ w ∈ Metric.ball (0 : ℂ) W, S.eval w ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 W) ∧ h 0 = 0 ∧ ∀ w ∈ Metric.ball (0 : ℂ) W, S.eval w = S.eval 0 * Complex.exp (h w) := by
  have hd : DifferentiableOn ℂ (fun w => S.derivative.eval w / S.eval w) (Metric.ball 0 W) :=
    S.derivative.differentiable.differentiableOn.div S.differentiable.differentiableOn h0
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) W := Metric.mem_ball_self hW
  have hF : ∀ w ∈ Metric.ball (0 : ℂ) W, HasDerivAt (fun w => S.eval w * Complex.exp (-(g w - g 0))) 0 w := fun w hw => by
    have h1 := (S.hasDerivAt w).mul (((hg w hw).sub_const (g 0)).neg.cexp)
    convert! h1 using 1
    have := h0 w hw
    field_simp
    ring
  have hc : ∀ w ∈ Metric.ball (0 : ℂ) W, S.eval w * Complex.exp (-(g w - g 0)) = S.eval 0 * Complex.exp (-(g 0 - g 0)) := fun w hw =>
    (convex_ball (0 : ℂ) W).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun w => S.eval w * Complex.exp (-(g w - g 0)))
      (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
        rw [(hF x hx).hasFDerivAt.fderiv]
        ext
        simp) hw hz
  refine ⟨fun w => g w - g 0, fun w hw => ((hg w hw).sub_const _).differentiableAt.differentiableWithinAt, sub_self _, fun w hw => ?_⟩
  have h1 := hc w hw
  rw [sub_self, neg_zero, Complex.exp_zero, mul_one] at h1
  rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- **one complex variable**, with `C = 8`. -/
theorem schwarzLog8 (S : Polynomial ℂ) (m W : ℝ) (hm : 0 ≤ m) (hW : 2 ≤ W)
    (H : ∀ w : ℂ, ‖w‖ ≤ W → Real.exp (-m) ≤ ‖S.eval w‖ ∧ ‖S.eval w‖ ≤ Real.exp m) :
    |Real.log ‖S.eval 1‖ - Real.log ‖S.eval 0‖| ≤ 8 * m / W := by
  have hW0 : 0 < W := by linarith
  have hp : ∀ w : ℂ, ‖w‖ ≤ W → 0 < ‖S.eval w‖ := fun w hw => (Real.exp_pos _).trans_le (H w hw).1
  have hl : ∀ w : ℂ, ‖w‖ ≤ W → -m ≤ Real.log ‖S.eval w‖ ∧ Real.log ‖S.eval w‖ ≤ m := fun w hw =>
    ⟨(Real.le_log_iff_exp_le (hp w hw)).2 (H w hw).1, (Real.log_le_iff_le_exp (hp w hw)).2 (H w hw).2⟩
  have h1W : ‖(1 : ℂ)‖ ≤ W := by rw [norm_one]; linarith
  have h0W : ‖(0 : ℂ)‖ ≤ W := by rw [norm_zero]; linarith
  rcases hm.eq_or_lt with rfl | hm0
  · have a1 := hl 1 h1W
    have a0 := hl 0 h0W
    have e1 : Real.log ‖S.eval 1‖ = 0 := le_antisymm a1.2 (by simpa using a1.1)
    have e0 : Real.log ‖S.eval 0‖ = 0 := le_antisymm a0.2 (by simpa using a0.1)
    rw [e1, e0]
    simp
  obtain ⟨h, hd, h0, hS⟩ := exists_log S hW0 fun w hw => norm_pos_iff.1 (hp w (mem_ball_zero_iff.1 hw).le)
  have hre : ∀ w ∈ Metric.ball (0 : ℂ) W, Real.log ‖S.eval w‖ = Real.log ‖S.eval 0‖ + (h w).re := fun w hw => by
    rw [hS w hw, norm_mul, Complex.norm_exp, Real.log_mul (hp 0 h0W).ne' (Real.exp_pos _).ne', Real.log_exp]
  have h1b : (1 : ℂ) ∈ Metric.ball (0 : ℂ) W := by rw [mem_ball_zero_iff, norm_one]; linarith
  have hB := Complex.borelCaratheodory_zero (M := 2 * m) (by linarith) hd (fun w hw => by
    show (h w).re ≤ 2 * m
    have b1 := (hl w (mem_ball_zero_iff.1 hw).le).2
    have b2 := (hl 0 h0W).1
    have b3 := hre w hw
    linarith) hW0 h1b h0
  rw [norm_one, mul_one] at hB
  rw [hre 1 h1b, add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans (hB.trans ?_)
  rw [div_le_div_iff₀ (by linarith) hW0]
  nlinarith

end NGbulk

namespace NGloc

/-- **SchwarzLog.** -/
theorem schwarzLog : SchwarzLog := ⟨8, by norm_num, NGbulk.schwarzLog8⟩

end NGloc

namespace NGbulk

variable {R : ℕ} [NeZero R] {K : Comps R}

/-- the exponent with every `Φ_c` multiplied by the complex number `w`. -/
def scl (E : Expo K) (w : ℂ) : Expo K :=
  { E with
    Phi := fun c x o => w * E.Phi c x o
    Phi_reads := fun c o x x' h => by simp only [E.Phi_reads c o x x' h]
    Phi_meas := fun c => measurable_const.mul (E.Phi_meas c)
    Phi_win := fun c x o h u hu => E.Phi_win c x o (fun h0 => h (by simp [h0])) u hu }

theorem scl_norm (E : Expo K) (w : ℂ) (c : K.C) (x : A0Var R → ℝ) (o : K.Om c) : ‖(scl E w).Phi c x o‖ = ‖w‖ * ‖E.Phi c x o‖ := norm_mul _ _

theorem scl_ne {E : Expo K} {w : ℂ} {c : K.C} {x : A0Var R → ℝ} {o : K.Om c} (h : (scl E w).Phi c x o ≠ 0) : E.Phi c x o ≠ 0 := right_ne_zero_of_mul h

theorem scl_fc (E : Expo K) (w : ℂ) (c : K.C) (x : A0Var R → ℝ) : (scl E w).fc c x = ‖w‖ * E.fc c x := by
  unfold Expo.fc
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  show ‖(scl E w).Phi c x o‖ * Real.exp (-E.gS c x o) = _
  rw [scl_norm]
  ring

theorem scl_conv {E : Expo K} (w : ℂ) (h : E.Conv) : (scl E w).Conv where
  comp c := by
    obtain ⟨m, hm, hb⟩ := h.comp c
    refine ⟨fun o => ‖w‖ * m o, hm.const_mul _, fun x o => ?_⟩
    rw [scl_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb x o) (norm_nonneg _)
  res := h.res
  tie σ q A hσ hT := by
    obtain ⟨B, hB⟩ := h.tie σ q A hσ hT
    exact ⟨B, fun x o h1 h2 => hB x o (fun c hc => scl_ne (h1 c hc)) h2⟩

/-- the clause `comps` of `Expo.Bounds` when the functions of the components are multiplied by numbers `a c ≥ 0` that the decay pays. -/
theorem comps_mul {E E' : Expo K} (hHs : E'.Hs = E.Hs) {κ₀ κ₁ η τ : ℝ} {cm : Fin 2 → ℝ} (a : K.C → ℝ) (ha : ∀ c, 0 ≤ a c) (hη : 0 < η)
    (hfc : ∀ c x, E'.fc c x = a c * E.fc c x)
    (hp : ∀ (c : K.C) (L : ℕ), a c * Real.exp (κ₁ * (((K.S c).card : ℝ) + (L : ℝ))) ≤ Real.exp (κ₀ * (((K.S c).card : ℝ) + (L : ℝ))))
    (h : ∃ (pc : K.C → ℝ) (len : K.C → ℕ), (∀ c, 0 ≤ pc c) ∧
    (∀ σ, K.Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 * η →
      pinMass E.Hs (lab (K.WW σ)) (K.HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤ ∏ c ∈ σ, ((∏ i ∈ K.mark c, cm i) * pc c)) ∧
    (∀ c, ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 ≤ len c ∧ ∀ z ∈ K.S c, ∀ y ∈ K.S c,
      Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y) ∧
    (∀ z : Cube R, ∑ c with z ∈ K.S c, pc c * (1 + 2 * η) ^ (2 * (K.W c).card) *
      Real.exp (κ₀ * (((K.S c).card : ℝ) + (len c : ℝ))) ≤ τ)) :
    ∃ (pc : K.C → ℝ) (len : K.C → ℕ), (∀ c, 0 ≤ pc c) ∧
    (∀ σ, K.Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 * η →
      pinMass E'.Hs (lab (K.WW σ)) (K.HH σ) lam (fun x => ∏ c ∈ σ, E'.fc c x) ≤ ∏ c ∈ σ, ((∏ i ∈ K.mark c, cm i) * pc c)) ∧
    (∀ c, ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 ≤ len c ∧ ∀ z ∈ K.S c, ∀ y ∈ K.S c,
      Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y) ∧
    (∀ z : Cube R, ∑ c with z ∈ K.S c, pc c * (1 + 2 * η) ^ (2 * (K.W c).card) *
      Real.exp (κ₁ * (((K.S c).card : ℝ) + (len c : ℝ))) ≤ τ) := by
  obtain ⟨pc, len, b1, b2, b3, b4⟩ := h
  refine ⟨fun c => a c * pc c, len, fun c => mul_nonneg (ha c) (b1 c), fun σ hσ l hl1 hl2 => ?_, b3, fun z => ?_⟩
  · have e1 : (fun x => ∏ c ∈ σ, E'.fc c x) = fun x => (∏ c ∈ σ, a c) * ∏ c ∈ σ, E.fc c x := funext fun x => by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun c _ => hfc c x
    have e2 : ∏ c ∈ σ, ((∏ i ∈ K.mark c, cm i) * (a c * pc c)) = (∏ c ∈ σ, a c) * ∏ c ∈ σ, ((∏ i ∈ K.mark c, cm i) * pc c) := by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun c _ => by ring
    rw [e1, e2, hHs, NTUnit.pinMass_const]
    exact mul_le_mul_of_nonneg_left (b2 σ hσ l hl1 hl2) (prod_nonneg fun c _ => ha c)
  · refine le_trans (Finset.sum_le_sum fun c _ => ?_) (b4 z)
    have e4 : 0 ≤ pc c * (1 + 2 * η) ^ (2 * (K.W c).card) := mul_nonneg (b1 c) (by positivity)
    calc a c * pc c * (1 + 2 * η) ^ (2 * (K.W c).card) * Real.exp (κ₁ * (((K.S c).card : ℝ) + (len c : ℝ)))
        = pc c * (1 + 2 * η) ^ (2 * (K.W c).card) * (a c * Real.exp (κ₁ * (((K.S c).card : ℝ) + (len c : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp c (len c)) e4

/-- the bounds of `scl E w`, with `κ₁` in place of `κ₀`, when `|w| exp(κ₁ (|S c| + L)) ≤ exp(κ₀ (|S c| + L))`. -/
theorem scl_bounds {E : Expo K} {w : ℂ} {μ Λ Kd ν κ' Cq κ₀ κ₁ η τ : ℝ} {cm : Fin 2 → ℝ} (hη : 0 < η)
    (hp : ∀ (c : K.C) (L : ℕ), ‖w‖ * Real.exp (κ₁ * (((K.S c).card : ℝ) + (L : ℝ))) ≤ Real.exp (κ₀ * (((K.S c).card : ℝ) + (L : ℝ))))
    (h : E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm) : (scl E w).Bounds μ Λ Kd ν κ' Cq κ₁ η τ cm where
  symm := h.symm
  floor := h.floor
  ceil := h.ceil
  decay := h.decay
  P_large := h.P_large
  sep_far := h.sep_far
  small := by
    obtain ⟨θ, a1, a2, a3, a4⟩ := h.small
    exact ⟨θ, a1, a2, a3, fun σ q A hσ hT x o h1 h2 => a4 σ q A hσ hT x o (fun c hc => scl_ne (h1 c hc)) h2⟩
  cm_nonneg := h.cm_nonneg
  comps := comps_mul (E := E) (E' := scl E w) rfl (fun _ => ‖w‖) (fun _ => norm_nonneg _) hη (scl_fc E w) hp h.comps

/-- the same for `E.abst β`. -/
theorem abst_bounds' {E : Expo K} {β μ Λ Kd ν κ' Cq κ₀ κ₁ η τ : ℝ} {cm : Fin 2 → ℝ} (hη : 0 < η)
    (hp : ∀ (c : K.C) (L : ℕ), Real.exp (β * ((K.W c).card : ℝ)) * Real.exp (κ₁ * (((K.S c).card : ℝ) + (L : ℝ))) ≤ Real.exp (κ₀ * (((K.S c).card : ℝ) + (L : ℝ))))
    (h : E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm) : (E.abst β).Bounds μ Λ Kd ν κ' Cq κ₁ η τ cm where
  symm := h.symm
  floor := h.floor
  ceil := h.ceil
  decay := h.decay
  P_large := h.P_large
  sep_far := h.sep_far
  small := by
    obtain ⟨θ, a1, a2, a3, a4⟩ := h.small
    exact ⟨θ, a1, a2, a3, fun σ q A hσ hT x o h1 h2 => a4 σ q A hσ hT x o (fun c hc => NTUnit.abst_ne (h1 c hc)) h2⟩
  cm_nonneg := h.cm_nonneg
  comps := comps_mul (E := E) (E' := E.abst β) rfl (fun c => Real.exp (β * ((K.W c).card : ℝ))) (fun _ => (Real.exp_pos _).le) hη (NTUnit.abst_fc E β) hp h.comps

/-- the integral of a family is multiplied by `w^|σ|`. -/
theorem scl_intStr (E : Expo K) (w : ℂ) (σ : Finset K.C) : (scl E w).intStr σ = w ^ σ.card * E.intStr σ := by
  have hd : ∀ x o, (scl E w).dens σ x o = w ^ σ.card * E.dens σ x o := fun x o => by
    show (∏ c ∈ σ, w * E.Phi c x (o c)) * ((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) * (Real.exp (-E.act σ x o) : ℂ) =
      w ^ σ.card * ((∏ c ∈ σ, E.Phi c x (o c)) * ((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) * (Real.exp (-E.act σ x o) : ℂ))
    rw [prod_mul_distrib, prod_const]
    ring
  unfold Expo.intStr
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∫ o : (∀ c : σ, K.Om c), (scl E w).dens σ (PRF1P.ext (univ \ K.HH σ) x) (K.extw σ o) =
    w ^ σ.card * ∫ o : (∀ c : σ, K.Om c), E.dens σ (PRF1P.ext (univ \ K.HH σ) x) (K.extw σ o)
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun o => hd _ _)

/-- the empty family does not see the factors of the components. -/
theorem abst_intStr_empty (E : Expo K) (β : ℝ) : (E.abst β).intStr ∅ = E.intStr ∅ := by
  have hd : ∀ x o, (E.abst β).dens ∅ x o = E.dens ∅ x o := fun x o => by
    unfold Expo.dens
    rw [prod_empty, prod_empty]
    rfl
  unfold Expo.intStr
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun o => hd _ _)

/-- the integral of the empty family is a real number `≥ 0`. -/
theorem intStr_empty_real (E : Expo K) : ∃ r : ℝ, 0 ≤ r ∧ E.intStr ∅ = (r : ℂ) := by
  have hd : ∀ x o, E.dens ∅ x o = (((∏ u ∈ univ \ lab (K.WW ∅), E.chi x u) * Real.exp (-E.act ∅ x o) : ℝ) : ℂ) := fun x o => by
    unfold Expo.dens
    rw [prod_empty, one_mul, Complex.ofReal_mul]
  refine ⟨∫ x : (↥(univ \ K.HH ∅) → ℝ), ∫ o : (∀ c : (∅ : Finset K.C), K.Om c), (∏ u ∈ univ \ lab (K.WW ∅), E.chi (PRF1P.ext (univ \ K.HH ∅) x) u) *
      Real.exp (-E.act ∅ (PRF1P.ext (univ \ K.HH ∅) x) (K.extw ∅ o)), ?_, ?_⟩
  · refine integral_nonneg fun x => integral_nonneg fun o => mul_nonneg (prod_nonneg fun u _ => ?_) (Real.exp_pos _).le
    unfold Expo.chi
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · unfold Expo.intStr
    simp only [hd]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact integral_complex_ofReal

theorem empty_mem_fam : (∅ : Finset K.C) ∈ K.fam ∅ := by
  unfold Comps.fam
  rw [mem_filter]
  exact ⟨mem_univ _, fun c hc => absurd hc (notMem_empty c), biUnion_empty⟩

/-- the polynomial of the sum over the families, normalised by `Z`. -/
def pol (E : Expo K) (Z : ℝ) : Polynomial ℂ := ∑ σ ∈ K.fam ∅, Polynomial.C (E.intStr σ / (Z : ℂ)) * Polynomial.X ^ σ.card

theorem pol_eval (E : Expo K) (Z : ℝ) (w : ℂ) : (pol E Z).eval w = (∑ σ ∈ K.fam ∅, (scl E w).intStr σ) / (Z : ℂ) := by
  unfold pol
  rw [Polynomial.eval_finsetSum, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [scl_intStr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem pol_one (E : Expo K) (Z : ℝ) : (pol E Z).eval 1 = (∑ σ ∈ K.fam ∅, E.intStr σ) / (Z : ℂ) := by
  rw [pol_eval]
  congr 1
  exact sum_congr rfl fun σ _ => by rw [scl_intStr, one_pow, one_mul]

theorem pol_zero (E : Expo K) (Z : ℝ) : (pol E Z).eval 0 = E.intStr ∅ / (Z : ℂ) := by
  rw [pol_eval]
  congr 1
  rw [sum_eq_single_of_mem ∅ empty_mem_fam fun σ _ hσ => by rw [scl_intStr, zero_pow (card_ne_zero.2 (nonempty_iff_ne_empty.2 hσ)), zero_mul]]
  rw [scl_intStr, card_empty, pow_zero, one_mul]

/-- **the step from the bounds for all `|w| ≤ W` to the empty family.** -/
theorem near_empty (E : Expo K) {Z m W : ℝ} (hZ : 0 < Z) (hm : 0 ≤ m) (hW : 2 ≤ W)
    (H : ∀ w : ℂ, ‖w‖ ≤ W → Real.exp (-m) * Z ≤ ‖∑ σ ∈ K.fam ∅, (scl E w).intStr σ‖ ∧ ‖∑ σ ∈ K.fam ∅, (scl E w).intStr σ‖ ≤ Real.exp m * Z) :
    E.intStr ∅ ≠ 0 ∧ |Real.log ‖∑ σ ∈ K.fam ∅, E.intStr σ‖ - Real.log ‖E.intStr ∅‖| ≤ 8 * m / W := by
  have hn : ∀ z : ℂ, ‖z / (Z : ℂ)‖ = ‖z‖ / Z := fun z => by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  have hS : ∀ w : ℂ, ‖w‖ ≤ W → Real.exp (-m) ≤ ‖(pol E Z).eval w‖ ∧ ‖(pol E Z).eval w‖ ≤ Real.exp m := fun w hw => by
    rw [pol_eval, hn, le_div_iff₀ hZ, div_le_iff₀ hZ]
    exact H w hw
  have h1 := schwarzLog8 (pol E Z) m W hm hW hS
  have p1 := (Real.exp_pos _).trans_le (hS 1 (by rw [norm_one]; linarith)).1
  have p0 := (Real.exp_pos _).trans_le (hS 0 (by rw [norm_zero]; linarith)).1
  rw [pol_one, hn] at p1 h1
  rw [pol_zero, hn] at p0 h1
  have q1 : 0 < ‖∑ σ ∈ K.fam ∅, E.intStr σ‖ := by
    have := mul_pos p1 hZ
    rwa [div_mul_cancel₀ _ hZ.ne'] at this
  have q0 : 0 < ‖E.intStr ∅‖ := by
    have := mul_pos p0 hZ
    rwa [div_mul_cancel₀ _ hZ.ne'] at this
  refine ⟨norm_pos_iff.1 q0, ?_⟩
  rw [Real.log_div q1.ne' hZ.ne', Real.log_div q0.ne' hZ.ne', sub_sub_sub_cancel_right] at h1
  exact h1

/-- the price of `|w| ≤ W ≤ exp(κ₀ s₀/4)`, `|S c| ≥ s₀`. -/
theorem price_w {κ₀ κ₁ κ₂ W s L : ℝ} {s₀ : ℕ} {w : ℂ} (h1 : κ₁ + κ₀ / 4 ≤ κ₂) (hκ : 0 ≤ κ₀) (hs : (s₀ : ℝ) ≤ s) (hL : 0 ≤ L) (hw : ‖w‖ ≤ W) (hW : W ≤ Real.exp (κ₀ * s₀ / 4)) :
    ‖w‖ * Real.exp (κ₁ * (s + L)) ≤ Real.exp (κ₂ * (s + L)) := by
  have hs0 : (0 : ℝ) ≤ (s₀ : ℝ) := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_right (hw.trans hW) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have a1 : κ₀ * s₀ ≤ κ₀ * s := mul_le_mul_of_nonneg_left hs hκ
  have a2 : (κ₁ + κ₀ / 4) * (s + L) ≤ κ₂ * (s + L) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have a3 : 0 ≤ κ₀ * L := mul_nonneg hκ hL
  linarith

/-- the price of `exp(β |W c|)`, `β ≤ κ₀/8`. -/
theorem price_β {κ₀ β v s L : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ κ₀ / 8) (hv : v ≤ s) (hv0 : 0 ≤ v) (hL : 0 ≤ L) :
    Real.exp (β * v) * Real.exp (7 / 8 * κ₀ * (s + L)) ≤ Real.exp (κ₀ * (s + L)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hk : 0 ≤ κ₀ / 8 := hβ0.trans hβ
  have a1 : β * v ≤ κ₀ / 8 * s := mul_le_mul hβ hv hv0 hk
  have a2 : 0 ≤ κ₀ / 8 * L := mul_nonneg hk hL
  linarith

end NGbulk

namespace NGloc

open NGbulk

/-- **BulkW.** -/
theorem bulkW : BulkW := by
  intro μ Λ Kd ν κ' Cq κ₀ η hc
  have hc2 : Cls μ Λ ν κ' Cq (κ₀ / 2) η := { hc with κ₀_pos := half_pos hc.κ₀_pos, κ₀_le := (half_le_self hc.κ₀_pos.le).trans hc.κ₀_le }
  obtain ⟨τ, hτ, hU⟩ := unitBulk gasBulk (Kd := Kd) hc2
  have hκ := hc.κ₀_pos
  refine ⟨τ, 8 * (κ₀ / 2 / 1000000), hτ, by positivity, fun R _ K E cm hC hB s₀ W hs hW2 hW => ?_⟩
  have hm : 0 ≤ κ₀ / 2 / 1000000 * (R : ℝ) ^ 3 := by positivity
  have hs' : ∀ c, (s₀ : ℝ) ≤ ((K.S c).card : ℝ) := fun c => by exact_mod_cast hs c
  have hWS : ∀ c, ((K.W c).card : ℝ) ≤ ((K.S c).card : ℝ) := fun c => by exact_mod_cast card_le_card (K.W_sub c)
  have eC : 8 * (κ₀ / 2 / 1000000) * (R : ℝ) ^ 3 / W = 8 * (κ₀ / 2 / 1000000 * (R : ℝ) ^ 3) / W := by ring
  rw [eC]
  -- the bounds for all `w`, for the signed densities
  have H1 : ∀ w : ℂ, ‖w‖ ≤ W → (scl E w).Bounds μ Λ Kd ν κ' Cq (κ₀ / 2) η τ cm := fun w hw =>
    scl_bounds hc.η_pos (fun c L => price_w (by linarith) hκ.le (hs' c) (Nat.cast_nonneg _) hw hW) hB
  have U1 := fun (w : ℂ) (hw : ‖w‖ ≤ W) => hU R K (scl E w) cm (scl_conv w hC) (H1 w hw)
  have hZ : 0 < E.Z0 := (U1 0 (by rw [norm_zero]; linarith)).1
  have N1 := near_empty E hZ hm hW2 fun w hw => (U1 w hw).2
  refine ⟨?_, N1.2, fun β hβ0 hβ => ?_⟩
  · obtain ⟨r, hr, er⟩ := intStr_empty_real E
    have hne := N1.1
    rw [er] at hne ⊢
    rw [Complex.ofReal_re]
    exact lt_of_le_of_ne hr fun h => hne (by rw [← h, Complex.ofReal_zero])
  · -- the same for the absolute values
    have B2 : (E.abst β).Bounds μ Λ Kd ν κ' Cq (7 / 8 * κ₀) η τ cm :=
      abst_bounds' hc.η_pos (fun c L => price_β hβ0 hβ (hWS c) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB
    have H2 : ∀ w : ℂ, ‖w‖ ≤ W → (scl (E.abst β) w).Bounds μ Λ Kd ν κ' Cq (κ₀ / 2) η τ cm := fun w hw =>
      scl_bounds hc.η_pos (fun c L => price_w (by linarith) hκ.le (hs' c) (Nat.cast_nonneg _) hw hW) B2
    have U2 := fun (w : ℂ) (hw : ‖w‖ ≤ W) => hU R K (scl (E.abst β) w) cm (scl_conv w (NTUnit.abst_conv β hC)) (H2 w hw)
    have N2 := (near_empty (E.abst β) (Z := E.Z0) hZ hm hW2 fun w hw => (U2 w hw).2).2
    rwa [abst_intStr_empty] at N2

end NGloc

end

end PaperLean

#print axioms PaperLean.NGloc.schwarzLog
#print axioms PaperLean.NGloc.bulkW
