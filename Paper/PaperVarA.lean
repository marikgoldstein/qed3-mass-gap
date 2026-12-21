import PaperStartProof
import PaperCooProof

/-!
# One step in held and live labels: the change of variables, for abstract index types
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace SvP

section Abs

variable {S B : Type} [Fintype S] [Fintype B] (H : Finset S) (base : B → S) (cb : (S × Fin 2) ⊕ B → S)

abbrev LL' : Type := {u : (S × Fin 2) ⊕ B // cb u ∉ H} → ℝ
def exl (v : LL' H cb) (u : (S × Fin 2) ⊕ B) : ℝ := if e : cb u ∉ H then v ⟨u, e⟩ else 0

/-- the uniform probability measure on the angles, and the measures of the angles of a step in held and live labels. -/
def bet : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)
def nub (e : ℝ) (b : B) : Measure ℝ := if base b ∈ H then bet else ENNReal.ofReal e⁻¹ • volume

/-- the scalars and angles from held variables and live labels. -/
def Psi (zc : S → ℂ) (tc : B → ℝ) (e : ℝ) (p : (({x : S // x ∈ H} → ℂ) × ({b : B // base b ∈ H} → ℝ)) × LL' H cb) : (S → ℂ) × (B → ℝ) :=
  (fun x => if h : x ∈ H then p.1.1 ⟨x, h⟩ else zc x + ((exl H cb p.2 (Sum.inl (x, 0)) : ℂ) + Complex.I * (exl H cb p.2 (Sum.inl (x, 1)) : ℂ)),
   fun b => if h : base b ∈ H then p.1.2 ⟨b, h⟩ else tc b + e * exl H cb p.2 (Sum.inr b))

instance sf_bet : IsFiniteMeasure bet := by
  have h : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem sf_sm (c : ℝ) : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℝ)) := by
  rw [← withDensity_const]
  exact SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top

instance sf_nub (e : ℝ) (b : B) : SigmaFinite (nub H base e b) := by
  unfold nub
  split_ifs
  · infer_instance
  · exact sf_sm _

/-- an affine change of a real variable. -/
theorem mp_aff {e : ℝ} (he : 0 < e) (t : ℝ) : MeasurePreserving (fun x : ℝ => t + e * x) volume (ENNReal.ofReal e⁻¹ • volume) := by
  have h1 : MeasurePreserving (fun x : ℝ => e * x) volume (ENNReal.ofReal e⁻¹ • volume) := by
    refine ⟨measurable_const_mul e, ?_⟩
    rw [Real.map_volume_mul_left he.ne', abs_of_pos (inv_pos.2 he)]
  have h2 : MeasurePreserving (fun x : ℝ => t + x) (ENNReal.ofReal e⁻¹ • volume) (ENNReal.ofReal e⁻¹ • volume) := by
    refine ⟨measurable_const_add t, ?_⟩
    rw [Measure.map_smul, (measurePreserving_add_left (volume : Measure ℝ) t).map_eq]
    exact (measurable_const_add t).aemeasurable
  exact h2.comp h1

variable (hcb1 : ∀ x i, cb (Sum.inl (x, i)) = x) (hcb2 : ∀ b, cb (Sum.inr b) = base b)

/-- the live labels: real and imaginary parts of the live sites, live angles. -/
def ix : ({x : S // x ∉ H} ⊕ {x : S // x ∉ H}) ⊕ {b : B // base b ∉ H} → {u : (S × Fin 2) ⊕ B // cb u ∉ H}
  | Sum.inl (Sum.inl x) => ⟨Sum.inl (x.1, 0), by rw [hcb1]; exact x.2⟩
  | Sum.inl (Sum.inr x) => ⟨Sum.inl (x.1, 1), by rw [hcb1]; exact x.2⟩
  | Sum.inr b => ⟨Sum.inr b.1, by rw [hcb2]; exact b.2⟩

theorem ix_bij : Function.Bijective (ix H base cb hcb1 hcb2) := by
  constructor
  · rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | ⟨b, hb⟩) ((⟨x', hx'⟩ | ⟨x', hx'⟩) | ⟨b', hb'⟩) h <;> simp [ix] at h ⊢ <;> exact h
  · rintro ⟨u, hu⟩
    rcases u with ⟨x, i⟩ | b
    · have hx : x ∉ H := by rw [hcb1] at hu; exact hu
      fin_cases i
      · exact ⟨Sum.inl (Sum.inl ⟨x, hx⟩), rfl⟩
      · exact ⟨Sum.inl (Sum.inr ⟨x, hx⟩), rfl⟩
    · have hb : base b ∉ H := by rw [hcb2] at hu; exact hu
      exact ⟨Sum.inr ⟨b, hb⟩, rfl⟩

/-- the live labels as complex numbers at the live sites and real numbers at the live bonds. -/
def T1 (v : LL' H cb) : ({x : S // x ∉ H} → ℂ) × ({b : B // base b ∉ H} → ℝ) :=
  (fun x => ⟨v (ix H base cb hcb1 hcb2 (Sum.inl (Sum.inl x))), v (ix H base cb hcb1 hcb2 (Sum.inl (Sum.inr x)))⟩, fun b => v (ix H base cb hcb1 hcb2 (Sum.inr b)))

theorem mp_T1 : MeasurePreserving (T1 H base cb hcb1 hcb2) volume ((volume : Measure ({x : S // x ∉ H} → ℂ)).prod (volume : Measure ({b : B // base b ∉ H} → ℝ))) := by
  let e := Equiv.ofBijective _ (ix_bij H base cb hcb1 hcb2)
  have c1 := (volume_measurePreserving_piCongrLeft (fun _ : {u : (S × Fin 2) ⊕ B // cb u ∉ H} => ℝ) e).symm
  have c2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : ({x : S // x ∉ H} ⊕ {x : S // x ∉ H}) ⊕ {b : B // base b ∉ H} => ℝ)
  have c3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : {x : S // x ∉ H} ⊕ {x : S // x ∉ H} => ℝ)
  have c4 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ {x : S // x ∉ H}).symm
  have c5 := volume_preserving_pi (fun _ : {x : S // x ∉ H} => Complex.volume_preserving_equiv_real_prod.symm)
  have c6 := (c5.comp (c4.comp c3)).prod (MeasurePreserving.id (volume : Measure ({b : B // base b ∉ H} → ℝ)))
  exact c6.comp (c2.comp c1)

/-- the regrouping of four variables. -/
theorem mp_four {A1 A2 B1 B2 : Type} [MeasurableSpace A1] [MeasurableSpace A2] [MeasurableSpace B1] [MeasurableSpace B2] (a1 : Measure A1) (a2 : Measure A2) (b1 : Measure B1) (b2 : Measure B2) [SigmaFinite a1] [SigmaFinite a2] [SigmaFinite b1] [SigmaFinite b2] :
    MeasurePreserving (fun p : (A1 × A2) × (B1 × B2) => (((p.1.1, p.2.1), (p.1.2, p.2.2)) : (A1 × B1) × (A2 × B2))) ((a1.prod a2).prod (b1.prod b2)) ((a1.prod b1).prod (a2.prod b2)) := by
  have h1 := measurePreserving_prodAssoc a1 a2 (b1.prod b2)
  have h2 := (MeasurePreserving.id a1).prod (measurePreserving_prodAssoc a2 b1 b2).symm
  have h3 := (MeasurePreserving.id a1).prod ((Measure.measurePreserving_swap (μ := a2) (ν := b1)).prod (MeasurePreserving.id b2))
  have h4 := (MeasurePreserving.id a1).prod (measurePreserving_prodAssoc b1 a2 b2)
  have h5 := (measurePreserving_prodAssoc a1 b1 (a2.prod b2)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- the live scalars and angles with their centres. -/
def T2 (zc : S → ℂ) (tc : B → ℝ) (e : ℝ) (q : ({x : S // x ∉ H} → ℂ) × ({b : B // base b ∉ H} → ℝ)) : ({x : S // x ∉ H} → ℂ) × ({b : B // base b ∉ H} → ℝ) := (fun x => zc x.1 + q.1 x, fun b => tc b.1 + e * q.2 b)

theorem mp_T2 (zc : S → ℂ) (tc : B → ℝ) {e : ℝ} (he : 0 < e) : MeasurePreserving (T2 H base zc tc e) ((volume : Measure ({x : S // x ∉ H} → ℂ)).prod (volume : Measure ({b : B // base b ∉ H} → ℝ)))
    ((volume : Measure ({x : S // x ∉ H} → ℂ)).prod (Measure.pi fun _ : {b : B // base b ∉ H} => ENNReal.ofReal e⁻¹ • (volume : Measure ℝ))) := by
  have h1 := volume_preserving_pi (fun x : {x : S // x ∉ H} => measurePreserving_add_left (volume : Measure ℂ) (zc x.1))
  have := sf_sm e⁻¹
  have h2 := measurePreserving_pi (fun _ : {b : B // base b ∉ H} => (volume : Measure ℝ)) (fun _ : {b : B // base b ∉ H} => ENNReal.ofReal e⁻¹ • (volume : Measure ℝ)) (fun b : {b : B // base b ∉ H} => mp_aff he (tc b.1))
  exact h1.prod h2

include hcb1 hcb2 in
/-- **the change of variables**: scalars and angles of a step from the held variables and the live labels. -/
theorem mp_Psi (zc : S → ℂ) (tc : B → ℝ) {e : ℝ} (he : 0 < e) : MeasurePreserving (Psi H base cb zc tc e)
    (((volume : Measure ({x : S // x ∈ H} → ℂ)).prod (Measure.pi fun _ : {b : B // base b ∈ H} => bet)).prod (volume : Measure (LL' H cb))) ((volume : Measure (S → ℂ)).prod (Measure.pi (nub H base e))) := by
  have := sf_sm e⁻¹
  have h1 := (MeasurePreserving.id ((volume : Measure ({x : S // x ∈ H} → ℂ)).prod (Measure.pi fun _ : {b : B // base b ∈ H} => bet))).prod ((mp_T2 H base zc tc he).comp (mp_T1 H base cb hcb1 hcb2))
  have h2 := mp_four (volume : Measure ({x : S // x ∈ H} → ℂ)) (Measure.pi fun _ : {b : B // base b ∈ H} => bet) (volume : Measure ({x : S // x ∉ H} → ℂ)) (Measure.pi fun _ : {b : B // base b ∉ H} => ENNReal.ofReal e⁻¹ • (volume : Measure ℝ))
  have h3 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S => ℂ) (fun x => x ∈ H)).symm ((volume : Measure ({x : S // x ∈ H} → ℂ)).prod (volume : Measure ({x : S // x ∉ H} → ℂ))) (volume : Measure (S → ℂ)) := by
    have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : S => (volume : Measure ℂ)) (fun x => x ∈ H)).symm
    convert h using 2
    rw [volume_pi]
    congr!
  have h4 := (measurePreserving_piEquivPiSubtypeProd (nub H base e) (fun b => base b ∈ H)).symm
  have e1 : (Measure.pi fun i : Subtype fun b => base b ∈ H => nub H base e i) = Measure.pi fun _ : {b : B // base b ∈ H} => bet := by
    congr 1; funext i; exact if_pos i.2
  have e2 : (Measure.pi fun i : {b : B // ¬ base b ∈ H} => nub H base e i) = Measure.pi fun _ : {b : B // base b ∉ H} => ENNReal.ofReal e⁻¹ • (volume : Measure ℝ) := by
    congr 1; funext i; exact if_neg i.2
  rw [e1, e2] at h4
  have h5 := (h3.prod h4).comp (h2.comp h1)
  refine (congrArg (fun F => MeasurePreserving F _ _) ?_).mp h5
  funext p
  refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
  · show (if h : x ∈ H then p.1.1 ⟨x, h⟩ else (T2 H base zc tc e (T1 H base cb hcb1 hcb2 p.2)).1 ⟨x, h⟩) = if h : x ∈ H then p.1.1 ⟨x, h⟩ else _
    by_cases h : x ∈ H
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
      have k1 : exl H cb p.2 (Sum.inl (x, 0)) = p.2 (ix H base cb hcb1 hcb2 (Sum.inl (Sum.inl ⟨x, h⟩))) := dif_pos (by rw [hcb1]; exact h)
      have k2 : exl H cb p.2 (Sum.inl (x, 1)) = p.2 (ix H base cb hcb1 hcb2 (Sum.inl (Sum.inr ⟨x, h⟩))) := dif_pos (by rw [hcb1]; exact h)
      rw [k1, k2]
      show zc x + (⟨_, _⟩ : ℂ) = _
      rw [Complex.mk_eq_add_mul_I, mul_comm Complex.I]
  · show (if h : base b ∈ H then p.1.2 ⟨b, h⟩ else (T2 H base zc tc e (T1 H base cb hcb1 hcb2 p.2)).2 ⟨b, h⟩) = if h : base b ∈ H then p.1.2 ⟨b, h⟩ else _
    by_cases h : base b ∈ H
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
      have k1 : exl H cb p.2 (Sum.inr b) = p.2 (ix H base cb hcb1 hcb2 (Sum.inr ⟨b, h⟩)) := dif_pos (by rw [hcb2]; exact h)
      rw [k1]
      rfl

/-! ## the measure of the angles -/

/-- a product of scaled measures. -/
theorem pi_sc (c : B → ℝ≥0∞) (μ : B → Measure ℝ) [∀ b, SigmaFinite (μ b)] [∀ b, SigmaFinite (c b • μ b)] : Measure.pi (fun b => c b • μ b) = (∏ b, c b) • Measure.pi μ := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← prod_mul_distrib]
  rfl

/-- **the integral over the angles in held and live labels**, for functions that vanish where a live angle leaves the box. -/
theorem lint_nub {e : ℝ} (he : 0 < e) (g : (S → ℂ) × (B → ℝ) → ℝ≥0∞) (hg : Measurable g) (hs : ∀ p, g p ≠ 0 → ∀ b, base b ∉ H → p.2 b ∈ Set.Ioc (-Real.pi) Real.pi) :
    ENNReal.ofReal (e / (2 * Real.pi)) ^ (univ.filter fun b => base b ∉ H).card * ∫⁻ p, g p ∂((volume : Measure (S → ℂ)).prod (Measure.pi (nub H base e))) = ∫⁻ p, g p ∂((volume : Measure (S → ℂ)).prod (Measure.pi fun _ : B => bet)) := by
  have hpi := Real.pi_pos
  let s : B → Set ℝ := fun b => if base b ∈ H then Set.univ else Set.Ioc (-Real.pi) Real.pi
  let c : B → ℝ≥0∞ := fun b => if base b ∈ H then 1 else ENNReal.ofReal (2 * Real.pi / e)
  have hsm : ∀ b, MeasurableSet (s b) := fun b => by show MeasurableSet (if _ then _ else _); split_ifs; exacts [MeasurableSet.univ, measurableSet_Ioc]
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hsm
  have h1 : (Measure.pi (nub H base e)).restrict (Set.univ.pi s) = Measure.pi fun b => c b • bet := by
    rw [Measure.restrict_pi_pi]
    congr 1
    funext b
    show (if base b ∈ H then bet else ENNReal.ofReal e⁻¹ • volume).restrict (if base b ∈ H then Set.univ else Set.Ioc (-Real.pi) Real.pi) = (if base b ∈ H then (1 : ℝ≥0∞) else ENNReal.ofReal (2 * Real.pi / e)) • bet
    split_ifs
    · rw [Measure.restrict_univ, one_smul]
    · unfold bet
      rw [Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
  have hcs : ∀ b, SigmaFinite (c b • bet) := fun b => by
    have : IsFiniteMeasure (c b • bet) := Measure.smul_finite _ (by show (if _ then _ else _) ≠ _; split_ifs; exacts [ENNReal.one_ne_top, ENNReal.ofReal_ne_top])
    infer_instance
  have h2 : ∏ b, c b = ENNReal.ofReal (2 * Real.pi / e) ^ (univ.filter fun b => base b ∉ H).card := by
    show ∏ b, (if base b ∈ H then (1 : ℝ≥0∞) else ENNReal.ofReal (2 * Real.pi / e)) = _
    rw [prod_ite, prod_const_one, one_mul, prod_const]
  have h3 : ∫⁻ p, g p ∂((volume : Measure (S → ℂ)).prod (Measure.pi (nub H base e))) = ∫⁻ p in Set.univ ×ˢ (Set.univ.pi s), g p ∂((volume : Measure (S → ℂ)).prod (Measure.pi (nub H base e))) := by
    rw [← lintegral_indicator (MeasurableSet.univ.prod hbox)]
    refine lintegral_congr fun p => ?_
    by_cases h0 : g p = 0
    · rw [Set.indicator_apply]; split_ifs
      · rfl
      · exact h0
    · rw [Set.indicator_of_mem]
      refine ⟨Set.mem_univ _, fun b _ => ?_⟩
      show p.2 b ∈ (if base b ∈ H then Set.univ else Set.Ioc (-Real.pi) Real.pi)
      split_ifs with h
      · exact Set.mem_univ _
      · exact hs p h0 b h
  rw [h3, ← Measure.prod_restrict, Measure.restrict_univ, h1, pi_sc c (fun _ => bet), Measure.prod_smul_right, lintegral_smul_measure, h2, smul_eq_mul, ← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
  have h4 : e / (2 * Real.pi) * (2 * Real.pi / e) = 1 := by field_simp
  rw [h4, ENNReal.ofReal_one, one_pow, one_mul]

end Abs

end SvP

end

end PaperLean
