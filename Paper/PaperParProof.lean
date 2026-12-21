import PaperPar
import PaperStartProof

/-!
# Partial return from the unitary gauge: proof of `PartUnit`

1. The gauge function `λ = (phase of ψ)⁻¹` on `D`, `1` outside, maps `confD ψ v` to the configuration `cfR (|ψ| - ρ) v'`, `v'` = `v` times fixed elements of the circle. 2. The Haar measure is invariant. 3. Polar coordinates at every site of `D`, and the Haar measure as image of the angles. 4. The index sets.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace PaP

theorem phC_mul (w : ℂ) : (phC w : ℂ) * (‖w‖ : ℂ) = w := by
  by_cases h : w = 0
  · subst h; simp
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h1 : ‖w / (‖w‖ : ℂ)‖ = 1 := by rw [norm_div, Complex.norm_real, norm_norm, div_self hn]
    have h2 : (phC w : ℂ) = w / (‖w‖ : ℂ) := by
      exact AvP.toC_coe h1
    rw [h2]
    exact div_mul_cancel₀ w (Complex.ofReal_ne_zero.2 hn)

theorem phC_inv_mul (w : ℂ) : (((phC w)⁻¹ : Circle) : ℂ) * w = (‖w‖ : ℂ) := by
  rw [Circle.coe_inv, inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _), phC_mul]

variable {n : ℕ} [NeZero n] (e ρ : ℝ) (x : NewLeanP5.A0Var n → ℝ) (D : Finset (Si n))

abbrev Bd : Type := {b : Bo n // b.1 ∈ D}

/-- the configuration with real fields `ρ + r` on `D` and links `v` that start in `D`. -/
def cfR (r : ↥D → ℝ) (v : Bd D → Circle) : Yy n :=
  (fun y => if h : y ∈ D then ((ρ + r ⟨y, h⟩ : ℝ) : ℂ) else (conf e ρ x).1 y, fun b => if h : b.1 ∈ D then v ⟨b, h⟩ else (conf e ρ x).2 b)

def lamD (ψ : ↥D → ℂ) (y : Si n) : Circle := if h : y ∈ D then (phC (ψ ⟨y, h⟩))⁻¹ else 1

theorem gauge (ψ : ↥D → ℂ) (v : Bd D → Circle) :
    gY (lamD D ψ) (confD e ρ x D ψ v) = cfR e ρ x D (fun y => ‖ψ y‖ - ρ) fun b => (lamD D ψ b.1.1 * (lamD D ψ (b.1.1 + ev n b.1.2))⁻¹) * v b := by
  refine Prod.ext (funext fun y => ?_) (funext fun b => ?_)
  · show (lamD D ψ y : ℂ) * (if h : y ∈ D then ψ ⟨y, h⟩ else (conf e ρ x).1 y) = if h : y ∈ D then ((ρ + (‖ψ ⟨y, h⟩‖ - ρ) : ℝ) : ℂ) else (conf e ρ x).1 y
    by_cases h : y ∈ D
    · rw [dif_pos h, dif_pos h, lamD, dif_pos h, phC_inv_mul]
      congr 1; ring
    · rw [dif_neg h, dif_neg h, lamD, dif_neg h, Circle.coe_one, one_mul]
  · show lamD D ψ b.1 * (if h : b.1 ∈ D then v ⟨b, h⟩ else if h' : b.1 + ev n b.2 ∈ D then (conf e ρ x).2 b * (phC (ψ ⟨_, h'⟩))⁻¹ else (conf e ρ x).2 b) * (lamD D ψ (b.1 + ev n b.2))⁻¹ =
      if h : b.1 ∈ D then (lamD D ψ b.1 * (lamD D ψ (b.1 + ev n b.2))⁻¹) * v ⟨b, h⟩ else (conf e ρ x).2 b
    by_cases h : b.1 ∈ D
    · rw [dif_pos h, dif_pos h, mul_right_comm]
    · rw [dif_neg h, dif_neg h]
      have h1 : lamD D ψ b.1 = 1 := by rw [lamD, dif_neg h]
      rw [h1, one_mul]
      by_cases h' : b.1 + ev n b.2 ∈ D
      · rw [dif_pos h', lamD, dif_pos h', inv_inv, inv_mul_cancel_right]
      · rw [dif_neg h', lamD, dif_neg h', inv_one, mul_one]

theorem meas_cfR : Measurable fun p : (↥D → ℝ) × (Bd D → Circle) => cfR e ρ x D p.1 p.2 := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun y => ?_) (measurable_pi_iff.mpr fun b => ?_)
  · by_cases h : y ∈ D
    · simp only [dif_pos h]
      exact Complex.measurable_ofReal.comp (((measurable_pi_apply _).comp measurable_fst).const_add _)
    · simp only [dif_neg h]; exact measurable_const
  · by_cases h : b.1 ∈ D
    · simp only [dif_pos h]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dif_neg h]; exact measurable_const

variable (G : Yy n → ℝ≥0∞)

/-- the integral over the links does not see the phases. -/
theorem link_int (hG : Measurable G) (hi : GInv G) (ψ : ↥D → ℂ) :
    ∫⁻ v : (Bd D → Circle), G (confD e ρ x D ψ v) ∂(Measure.pi fun _ => haarC) = ∫⁻ v : (Bd D → Circle), G (cfR e ρ x D (fun y => ‖ψ y‖ - ρ) v) ∂(Measure.pi fun _ => haarC) := by
  have hm0 : Measurable fun v : (Bd D → Circle) => cfR e ρ x D (fun y => ‖ψ y‖ - ρ) v :=
    (meas_cfR e ρ x D).comp (g := fun p : (↥D → ℝ) × (Bd D → Circle) => cfR e ρ x D p.1 p.2) (f := fun v => ((fun y => ‖ψ y‖ - ρ : ↥D → ℝ), v)) (measurable_const.prodMk measurable_id)
  have hm : Measurable fun v : (Bd D → Circle) => G (cfR e ρ x D (fun y => ‖ψ y‖ - ρ) v) := hG.comp hm0
  rw [← (AvP.mp_mul fun b : Bd D => lamD D ψ b.1.1 * (lamD D ψ (b.1.1 + ev n b.1.2))⁻¹).lintegral_comp hm]
  refine lintegral_congr fun v => ?_
  rw [← gauge e ρ x D ψ v]
  exact (hi _ _).symm

/-- polar coordinates at the sites of `D`. -/
theorem polar (H : (↥D → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ψ : (↥D → ℂ), H (fun y => ‖ψ y‖ - ρ) = ∫⁻ r in Set.univ.pi fun _ : ↥D => Set.Ioi (-ρ), (∏ y, ENNReal.ofReal (2 * Real.pi * (ρ + r y))) * H r := by
  have hs : SigmaFinite (((volume : Measure ℝ).restrict (Set.Ici (-ρ))).withDensity fun r => ENNReal.ofReal (2 * Real.pi * (ρ + r))) := SigmaFinite.withDensity_ofReal _
  have hm : Measurable fun z : ℂ => ‖z‖ - ρ := by fun_prop
  have h := measurePreserving_pi (fun _ : ↥D => (volume : Measure ℂ)) (fun _ : ↥D => ((volume : Measure ℝ).restrict (Set.Ici (-ρ))).withDensity fun r => ENNReal.ofReal (2 * Real.pi * (ρ + r)))
    (f := fun _ z => ‖z‖ - ρ) fun _ => ⟨hm, StP.map_norm ρ⟩
  have h1 := h.lintegral_comp hH
  rw [StP.pi_wd _ (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (Finset.measurable_prod _ fun y _ => by fun_prop) hH] at h1
  rw [volume_pi]
  refine h1.trans ?_
  rw [← restrict_Ioi_eq_restrict_Ici, ← Measure.restrict_pi_pi, ← volume_pi]
  rfl

/-- the angles of the links. -/
theorem angles (he : 0 < e) (H : (Bd D → Circle) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ B in Set.univ.pi fun _ : Bd D => Set.Ioc (-(Real.pi / e)) (Real.pi / e), H (fun b => Circle.exp (e * B b)) = ENNReal.ofReal (2 * Real.pi / e) ^ Fintype.card (Bd D) * ∫⁻ v, H v ∂(Measure.pi fun _ => haarC) := by
  have hs : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi / e) • haarC) := haarC.smul_finite ENNReal.ofReal_ne_top
  have hm : Measurable fun B : ℝ => Circle.exp (e * B) := Circle.exp.continuous.measurable.comp (measurable_const_mul _)
  have h := measurePreserving_pi (fun _ : Bd D => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / e)) (Real.pi / e))) (fun _ : Bd D => ENNReal.ofReal (2 * Real.pi / e) • haarC)
    (f := fun _ B => Circle.exp (e * B)) fun _ => ⟨hm, StP.map_exp he⟩
  have h1 := h.lintegral_comp hH
  rw [StP.pi_sm _ ENNReal.ofReal_ne_top, lintegral_smul_measure, smul_eq_mul] at h1
  rw [← h1, volume_pi, Measure.restrict_pi_pi]

theorem card_Bd : Fintype.card (Bd D) = 3 * Fintype.card ↥D := by
  have h : Bd D ≃ ↥D × Fin 3 := ⟨fun b => (⟨b.1.1, b.2⟩, b.1.2), fun p => ⟨(p.1.1, p.2), p.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr h, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- the labels over `D` are the site labels and the bond labels. -/
def ix : ↥D ⊕ Bd D ≃ {u : NewLeanP5.A0Var n // NewLeanP5.own u ∈ D} where
  toFun := Sum.elim (fun y => ⟨Sum.inl y.1, y.2⟩) fun b => ⟨Sum.inr b.1, b.2⟩
  invFun := fun u => match u with
    | ⟨Sum.inl y, h⟩ => Sum.inl ⟨y, h⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
  left_inv := by rintro (y | b) <;> rfl
  right_inv := by rintro ⟨y | b, h⟩ <;> rfl

def jn : ((↥D → ℝ) × (Bd D → ℝ)) ≃ᵐ ({u : NewLeanP5.A0Var n // NewLeanP5.own u ∈ D} → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : ↥D ⊕ Bd D => ℝ).symm.trans (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (ix D))

theorem jn_l (q : (↥D → ℝ) × (Bd D → ℝ)) (y : Si n) (h : y ∈ D) : jn D q ⟨Sum.inl y, h⟩ = q.1 ⟨y, h⟩ := by
  have h1 := Equiv.piCongrLeft_apply_apply (fun _ : {u : NewLeanP5.A0Var n // NewLeanP5.own u ∈ D} => ℝ) (ix D) ((MeasurableEquiv.sumPiEquivProdPi fun _ : ↥D ⊕ Bd D => ℝ).symm q) (Sum.inl ⟨y, h⟩)
  exact h1

theorem jn_r (q : (↥D → ℝ) × (Bd D → ℝ)) (b : Bo n) (h : b.1 ∈ D) : jn D q ⟨Sum.inr b, h⟩ = q.2 ⟨b, h⟩ := by
  have h1 := Equiv.piCongrLeft_apply_apply (fun _ : {u : NewLeanP5.A0Var n // NewLeanP5.own u ∈ D} => ℝ) (ix D) ((MeasurableEquiv.sumPiEquivProdPi fun _ : ↥D ⊕ Bd D => ℝ).symm q) (Sum.inr ⟨b, h⟩)
  exact h1

theorem mp_jn : MeasurePreserving (jn D) (volume.prod volume) volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (ix D)).comp (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ↥D ⊕ Bd D => ℝ)

end PaP

theorem partUnit : PartUnit := by
  intro n _ e ρ he hρ D G hG hi x X
  let S : Set ({u : NewLeanP5.A0Var n // NewLeanP5.own u ∈ D} → ℝ) := {z | (∀ y, y ∈ D → -ρ < X z (Sum.inl y)) ∧ ∀ b : Bo n, b.1 ∈ D → -(Real.pi / e) < X z (Sum.inr b) ∧ X z (Sum.inr b) ≤ Real.pi / e}
  let A : Set (↥D → ℝ) := Set.univ.pi fun _ : ↥D => Set.Ioi (-ρ)
  let B : Set (PaP.Bd D → ℝ) := Set.univ.pi fun _ : PaP.Bd D => Set.Ioc (-(Real.pi / e)) (Real.pi / e)
  have hXl : ∀ q (y : Si n) (h : y ∈ D), X (PaP.jn D q) (Sum.inl y) = q.1 ⟨y, h⟩ := fun q y h => by
    show (if h : y ∈ D then PaP.jn D q ⟨Sum.inl y, h⟩ else x (Sum.inl y)) = _
    rw [dif_pos h, PaP.jn_l]
  have hXr : ∀ q (b : Bo n) (h : b.1 ∈ D), X (PaP.jn D q) (Sum.inr b) = q.2 ⟨b, h⟩ := fun q b h => by
    show (if h : b.1 ∈ D then PaP.jn D q ⟨Sum.inr b, h⟩ else x (Sum.inr b)) = _
    rw [dif_pos h, PaP.jn_r]
  have hconf : ∀ q, conf e ρ (X (PaP.jn D q)) = PaP.cfR e ρ x D q.1 fun b => Circle.exp (e * q.2 b) := by
    intro q
    refine Prod.ext (funext fun y => ?_) (funext fun b => ?_)
    · show ((ρ + X (PaP.jn D q) (Sum.inl y) : ℝ) : ℂ) = if h : y ∈ D then ((ρ + q.1 ⟨y, h⟩ : ℝ) : ℂ) else ((ρ + x (Sum.inl y) : ℝ) : ℂ)
      by_cases h : y ∈ D
      · rw [dif_pos h, hXl q y h]
      · rw [dif_neg h, show X (PaP.jn D q) (Sum.inl y) = x (Sum.inl y) from dif_neg h]
    · show Circle.exp (e * X (PaP.jn D q) (Sum.inr b)) = if h : b.1 ∈ D then Circle.exp (e * q.2 ⟨b, h⟩) else Circle.exp (e * x (Sum.inr b))
      by_cases h : b.1 ∈ D
      · rw [dif_pos h, hXr q b h]
      · rw [dif_neg h, show X (PaP.jn D q) (Sum.inr b) = x (Sum.inr b) from dif_neg h]
  have hS : PaP.jn D ⁻¹' S = A ×ˢ B := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun y _ => ?_, fun b _ => ?_⟩
      · have := h1 y.1 y.2; rw [hXl q y.1 y.2] at this; exact this
      · have := h2 b.1 b.2; rw [hXr q b.1 b.2] at this; exact this
    · rintro ⟨h1, h2⟩
      refine ⟨fun y hy => ?_, fun b hb => ?_⟩
      · rw [hXl q y hy]; exact h1 ⟨y, hy⟩ (Set.mem_univ _)
      · rw [hXr q b hb]; exact h2 ⟨b, hb⟩ (Set.mem_univ _)
  have hprod : ∀ q : (↥D → ℝ) × (PaP.Bd D → ℝ), ∏ y ∈ D, (J0 e ρ * (1 + X (PaP.jn D q) (Sum.inl y) / ρ)) = ∏ y : ↥D, (J0 e ρ * (1 + q.1 y / ρ)) := by
    intro q
    rw [← Finset.prod_coe_sort D fun y => J0 e ρ * (1 + X (PaP.jn D q) (Sum.inl y) / ρ)]
    exact Finset.prod_congr rfl fun y _ => by rw [hXl q y.1 y.2]
  show ∫⁻ z in S, ENNReal.ofReal (∏ y ∈ D, (J0 e ρ * (1 + X z (Sum.inl y) / ρ))) * G (conf e ρ (X z)) = _
  -- the right side
  have hF : Measurable fun r : ↥D → ℝ => ∫⁻ v : (PaP.Bd D → Circle), G (PaP.cfR e ρ x D r v) ∂(Measure.pi fun _ => haarC) := (hG.comp (PaP.meas_cfR e ρ x D)).lintegral_prod_right'
  have hR : ∫⁻ ψ : (↥D → ℂ), ∫⁻ v : (PaP.Bd D → Circle), G (confD e ρ x D ψ v) ∂(Measure.pi fun _ => haarC) =
      ∫⁻ r in A, (∏ y, ENNReal.ofReal (2 * Real.pi * (ρ + r y))) * ∫⁻ v : (PaP.Bd D → Circle), G (PaP.cfR e ρ x D r v) ∂(Measure.pi fun _ => haarC) := by
    rw [lintegral_congr fun ψ => PaP.link_int e ρ x D G hG hi ψ]
    exact PaP.polar ρ D _ hF
  refine Eq.trans ?_ hR.symm
  -- the left side
  rw [← (PaP.mp_jn D).setLIntegral_comp_preimage_emb (PaP.jn D).measurableEmbedding, hS, ← Measure.prod_restrict]
  have hmA : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hm1 : Measurable fun q : (↥D → ℝ) × (PaP.Bd D → ℝ) => ENNReal.ofReal (∏ y : ↥D, (J0 e ρ * (1 + q.1 y / ρ))) * G (PaP.cfR e ρ x D q.1 fun b => Circle.exp (e * q.2 b)) := by
    have h5 : Measurable fun q : (↥D → ℝ) × (PaP.Bd D → ℝ) => (fun b => Circle.exp (e * q.2 b) : PaP.Bd D → Circle) :=
      measurable_pi_iff.mpr fun b => Circle.exp.continuous.measurable.comp (((measurable_pi_apply b).comp measurable_snd).const_mul _)
    have h6 : Measurable fun q : (↥D → ℝ) × (PaP.Bd D → ℝ) => PaP.cfR e ρ x D q.1 fun b => Circle.exp (e * q.2 b) := (PaP.meas_cfR e ρ x D).comp (measurable_fst.prodMk h5)
    refine Measurable.mul (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun y _ => ?_)) (hG.comp h6)
    exact ((((measurable_pi_apply y).comp measurable_fst).div_const _).const_add _).const_mul _
  rw [lintegral_congr fun q => by rw [hprod q, hconf q], lintegral_prod _ hm1.aemeasurable]
  refine setLIntegral_congr_fun hmA fun r hr => ?_
  have hr' : ∀ y : ↥D, 0 < ρ + r y := fun y => by have h1 : -ρ < r y := hr y (Set.mem_univ y); linarith
  have hmr0 : Measurable fun v : (PaP.Bd D → Circle) => PaP.cfR e ρ x D r v := (PaP.meas_cfR e ρ x D).comp (measurable_const.prodMk measurable_id)
  have hmr : Measurable fun v : (PaP.Bd D → Circle) => G (PaP.cfR e ρ x D r v) := hG.comp hmr0
  have h0 : (0 : ℝ) ≤ 2 * Real.pi / e := by positivity
  show ∫⁻ B' in B, ENNReal.ofReal (∏ y : ↥D, (J0 e ρ * (1 + r y / ρ))) * G (PaP.cfR e ρ x D r fun b => Circle.exp (e * B' b)) = _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, PaP.angles e D he (fun v => G (PaP.cfR e ρ x D r v)) hmr, ← mul_assoc]
  congr 1
  rw [PaP.card_Bd, ← ENNReal.ofReal_pow h0, mul_comm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_prod_of_nonneg fun y _ => mul_nonneg (by positivity) (hr' y).le]
  congr 1
  rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y _ => ?_
  unfold J0
  have hp := Real.pi_pos.ne'
  field_simp

end

end PaperLean

#print axioms PaperLean.partUnit
