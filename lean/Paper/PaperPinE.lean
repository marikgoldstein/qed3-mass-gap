import PaperPinD

/-!
# The pinned mass of a family (`ThmC0`), part E: the chain of integrals
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace TcP

open NewLeanP5 ShipGas

theorem reg76_meas {V1 V2 V3 : Type} [Fintype V1] [Fintype V2] [Fintype V3] [DecidableEq V1] [DecidableEq V2] [DecidableEq V3] (O : Finset (V1 ⊕ V2 ⊕ V3)) (P B' : ℝ) : MeasurableSet (reg76 O P B') := by
  have : reg76 O P B' = (⋂ a ∈ O, {q : V1 ⊕ V2 ⊕ V3 → ℝ | |q a| ≤ P}) ∩ ⋂ a : V3, {q | |q (Sum.inr (Sum.inr a))| ≤ B'} := by
    ext q; simp [reg76]
  rw [this]
  refine MeasurableSet.inter (Finset.measurableSet_biInter _ fun a _ => ?_) (MeasurableSet.iInter fun a => ?_)
  · exact measurableSet_le (measurable_pi_apply a).abs measurable_const
  · exact measurableSet_le (measurable_pi_apply _).abs measurable_const

section Fc

variable {R : ℕ} [NeZero R] {K : Comps R}

/-- the function of one component before the integration over its removed variables. -/
def gf (E : Expo K) (c : K.C) (x : A0Var R → ℝ) (w : K.Om c) : ℝ := ‖E.Phi c x w‖ * Real.exp (-E.gS c x w)

theorem gf_nn (E : Expo K) (c : K.C) (x : A0Var R → ℝ) (w : K.Om c) : 0 ≤ gf E c x w := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem gf_int (E : Expo K) (hC : E.Conv) (c : K.C) (x : A0Var R → ℝ) : Integrable (gf E c x) := by
  obtain ⟨m, hm, hb⟩ := hC.comp c
  refine hm.mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · have h1 := (E.Phi_meas c).comp (measurable_prodMk_left (x := x))
    have h2 := (E.gS_meas c).comp (measurable_prodMk_left (x := x))
    exact (h1.norm.mul (Real.measurable_exp.comp h2.neg)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (gf_nn E c x w)]; exact hb x w

/-- the product of the functions of the components as one integral. -/
theorem fc_lint (E : Expo K) (hC : E.Conv) (σ : Finset K.C) (x : A0Var R → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a * ∏ c ∈ σ, E.fc c x) = ∫⁻ w : (∀ c : ↥σ, K.Om c), ENNReal.ofReal (a * ∏ c ∈ σ, gf E c x (K.extw σ w c)) := by
  have h1 : ∏ c ∈ σ, E.fc c x = ∫ w : (∀ c : ↥σ, K.Om c), ∏ c : ↥σ, gf E c.1 x (w c) := by
    rw [← prod_coe_sort σ]
    exact (integral_fintype_prod_volume_eq_prod (fun c : ↥σ => gf E c.1 x)).symm
  have h2 : Integrable fun w : (∀ c : ↥σ, K.Om c) => ∏ c : ↥σ, gf E c.1 x (w c) := Integrable.fintype_prod_dep (μ := fun c : ↥σ => (volume : Measure (K.Om c))) fun c => gf_int E hC c.1 x
  have h3 : ∀ w : (∀ c : ↥σ, K.Om c), ∏ c ∈ σ, gf E c x (K.extw σ w c) = ∏ c : ↥σ, gf E c.1 x (w c) := fun w => by
    rw [← prod_coe_sort σ]
    exact prod_congr rfl fun c _ => by rw [extw_mem w c.2]
  rw [h1, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (h2.const_mul a) (Filter.Eventually.of_forall fun w => mul_nonneg ha (prod_nonneg fun c _ => gf_nn E c.1 x _))]
  exact lintegral_congr fun w => by rw [h3]

end Fc

section Chain

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

theorem Yq_eT (hσ : (P.cmp n sR hB).Sep σ) (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (c : ↥σ) (u : {u : A0Var M // u ∈ lab (c.1.1.RN g.N g.bx g.ρf)}) : Yq q u.1 = q (eT hσ (Sum.inr ⟨c, u⟩)) := by
  have h2 : (rr σ (eT hσ (Sum.inr ⟨c, u⟩))).1 = u.1 := by
    show (rr σ ((rr σ).symm (eI hσ (Sum.inr ⟨c, u⟩)))).1 = u.1
    rw [(rr σ).apply_symm_apply]; rfl
  rw [← h2, Yq_rr]

/-- the integrand in all variables. -/
def FFd [LamR] (E : Expo (P.cmp n sR hB)) (σ : Finset (P.cmp n sR hB).C) (lam : ℝ) (p : (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, (P.cmp n sR hB).Om c.1)) : ℝ :=
  PRF1P.pdens (lam • (P.HsF⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(Lw σ) ↥(Lw σ) ℝ)) (fun u => PRF1P.ext (Lw σ \ (P.cmp n sR hB).HH σ) p.1 u.1) * ∏ c ∈ σ, gf E c (PRF1P.ext (Lw σ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2 c)

/-- its bound. -/
def Bnd [LamR] (P : RPar g) (n sR : ℕ) (hB : GeomB g sR) (σ : Finset (P.cmp n sR hB).C) (K lam c1 : ℝ) (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (v : ∀ c : ↥σ, HV n c.1.1) : ℝ≥0∞ :=
  (reg76 (O3 σ) P.Pw (Real.pi / P.p.eh 0)).indicator (fun q => ENNReal.ofReal c1 * ENNReal.ofReal (coe3 P n sR hB σ lam q) * kE K q v) q

theorem FF_meas [LamR] (E : Expo (P.cmp n sR hB)) (lam : ℝ) : Measurable (FFd E σ lam) := by
  have hx : Measurable fun p : (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, (P.cmp n sR hB).Om c.1) => PRF1P.ext (Lw σ \ (P.cmp n sR hB).HH σ) p.1 := (ext_meas _).comp measurable_fst
  unfold FFd
  refine Measurable.mul ?_ (Finset.measurable_prod _ fun c _ => ?_)
  · have h1 : Measurable fun y : ↥(Lw σ) → ℝ => PRF1P.pdens (lam • (P.HsF⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(Lw σ) ↥(Lw σ) ℝ)) y := by
      have h2 : Measurable fun y : ↥(Lw σ) → ℝ => y ⬝ᵥ ((lam • (P.HsF⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(Lw σ) ↥(Lw σ) ℝ))⁻¹ *ᵥ y) := by
        unfold dotProduct mulVec dotProduct
        fun_prop
      unfold PRF1P.pdens
      exact (Real.measurable_exp.comp (h2.const_mul _)).const_mul _
    exact h1.comp (measurable_pi_iff.2 fun u => (measurable_pi_apply u.1).comp hx)
  · have hw : Measurable fun p : (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, (P.cmp n sR hB).Om c.1) => (PRF1P.ext (Lw σ \ (P.cmp n sR hB).HH σ) p.1, (P.cmp n sR hB).extw σ p.2 c) :=
      hx.prodMk ((measurable_pi_iff.1 (extw_meas σ) c).comp measurable_snd)
    exact ((E.Phi_meas c).comp hw).norm.mul (Real.measurable_exp.comp ((E.gS_meas c).comp hw).neg)

/-- the integrand at one point in the original variables. -/
theorem FF_pt [LamR] (hσ : (P.cmp n sR hB).Sep σ) {κ' Ck γ CX B0 : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hs : P.HsF.PosDef) (hx0 : 0 < P.p.xh 0) (he : 0 < P.p.eh 0) (hsq : Real.sqrt (P.p.eh 0) ≤ P.p.xh 0)
    (hPB : P.Pw ≤ Real.pi / P.p.eh 0) (hnum : 2 * K * P.pk 1 * P.p.eh 0 ≤ Real.pi * P.p.xh 0) (hCX : 0 ≤ CX) {lam : ℝ} (hl : 1 ≤ lam)
    (hpt : ∀ (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c), (∀ u, u ∉ lab ((P.cmp n sR hB).WW σ) ∨ u ∈ (P.cmp n sR hB).HH σ → x u = 0) → (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ c ∈ σ, (w c).2 ∈ P.rgR c.1) →
      ∏ c ∈ σ, (‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c))) ≤ CX * Real.exp (1 / 2 * ((fun u : ↥(Lw σ) => x u) ⬝ᵥ (Qw P.HsF (Lw σ) *ᵥ fun u : ↥(Lw σ) => x u)) - gainF P n σ x + B0) * kepF P n σ x w K)
    (p : (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, HV n c.1.1 × RLb (g := g) c.1.1)) (hq : ∀ c ∈ σ, ∀ u : {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)}, okR P u.1 (Yq (Tg (eT hσ) p).1 u.1)) :
    ENNReal.ofReal (FFd E σ lam p) ≤ Bnd P n sR hB σ K lam (CX * Real.exp (B0 - G00 P n sR hB σ)) (Tg (eT hσ) p).1 (Tg (eT hσ) p).2 := by
  have h4 := one_pt hσ (X := X) hE hs hx0 he hsq hPB hnum hCX hl hpt (Tg (eT hσ) p).1 (Tg (eT hσ) p).2 hq
  rw [xq_T hσ p, wQ_T hσ p] at h4
  exact h4

theorem Bnd_int [LamR] (K lam : ℝ) (c1 : ℝ) (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) : ∫⁻ v, Bnd P n sR hB σ K lam c1 q v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) =
    (reg76 (O3 σ) P.Pw (Real.pi / P.p.eh 0)).indicator (fun q => ENNReal.ofReal c1 * (ENNReal.ofReal (coe3 P n sR hB σ lam q) * ∫⁻ v, kE K q v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1))) q := by
  unfold Bnd
  by_cases hr : q ∈ reg76 (O3 σ) P.Pw (Real.pi / P.p.eh 0)
  · simp only [Set.indicator_of_mem hr]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), mul_assoc]
  · simp only [Set.indicator_of_notMem hr, lintegral_zero]

/-- the ranges of the removed labels in the three parts. -/
def RH3 (hσ : (P.cmp n sR hB).Sep σ) : Set (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) := {y | ∀ c : ↥σ, (fun k : {u : A0Var M // u ∈ lab (c.1.1.RN g.N g.bx g.ρf)} => y (eT hσ (Sum.inr ⟨c, k⟩))) ∈ P.rgR c.1.1}

theorem RH3_meas (hσ : (P.cmp n sR hB).Sep σ) : MeasurableSet (RH3 hσ) := by
  have h : RH3 hσ = ⋂ c : ↥σ, (fun y : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ => fun k : {u : A0Var M // u ∈ lab (c.1.1.RN g.N g.bx g.ρf)} => y (eT hσ (Sum.inr ⟨c, k⟩))) ⁻¹' P.rgR c.1.1 := by ext y; simp [RH3]
  rw [h]
  exact MeasurableSet.iInter fun c => (measurable_pi_iff.2 fun u => measurable_pi_apply _) (IsP.rgR_meas c.1.1)

theorem mp_T (hσ : (P.cmp n sR hB).Sep σ) : MeasurePreserving (Tg (eT hσ) (H := fun c : ↥σ => HV n c.1.1)) ((volume : Measure (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ)).prod (volume : Measure (∀ c : ↥σ, (P.cmp n sR hB).Om c.1)))
    (((volume : Measure (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ)).restrict (RH3 hσ)).prod (Measure.pi fun c : ↥σ => mHV n c.1.1)) :=
  mp_Tg (eT hσ) (H := fun c : ↥σ => HV n c.1.1) (fun c => mHV n c.1.1) (fun c => P.rgR c.1.1) fun c => IsP.rgR_meas c.1.1

/-- **the chain of integrals.** -/
theorem pin_le [LamR] (hσ : (P.cmp n sR hB).Sep σ) {κ' Ck γ CX B0 B R76 : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hC : E.Conv) (hs : P.HsF.PosDef) (hx0 : 0 < P.p.xh 0) (he : 0 < P.p.eh 0)
    (hsq : Real.sqrt (P.p.eh 0) ≤ P.p.xh 0) (hPB : P.Pw ≤ Real.pi / P.p.eh 0) (hnum : 2 * K * P.pk 1 * P.p.eh 0 ≤ Real.pi * P.p.xh 0) (hCX : 0 ≤ CX) (hR : 0 ≤ R76) {lam : ℝ} (hl : 1 ≤ lam)
    (hpt : ∀ (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c), (∀ u, u ∉ lab ((P.cmp n sR hB).WW σ) ∨ u ∈ (P.cmp n sR hB).HH σ → x u = 0) → (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ c ∈ σ, (w c).2 ∈ P.rgR c.1) →
      ∏ c ∈ σ, (‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c))) ≤ CX * Real.exp (1 / 2 * ((fun u : ↥(Lw σ) => x u) ⬝ᵥ (Qw P.HsF (Lw σ) *ᵥ fun u : ↥(Lw σ) => x u)) - gainF P n σ x + B0) * kepF P n σ x w K)
    (hK : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K)
    (hint : ∀ (x : A0Var M → ℝ) (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1), ∫⁻ v : (∀ c : ↥σ, HV (g := g) n c.1.1), (∫⁻ q₂ : (∀ c : ↥σ, ↥(Dc σ c.1) → ℝ),
      ENNReal.ofReal (if ∀ (c : ↥σ) (u : ↥(Dc σ c.1)), (∀ y, u.1.1 = Sum.inl y → -P.rho < q₂ c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q₂ c u ∧ q₂ c u ≤ Real.pi / P.p.eh 0 then
        kepF P n σ x (fun c => if hc : c ∈ σ then (v ⟨c, hc⟩, fun u => if hu : u ∈ Dc σ c then q₂ ⟨c, hc⟩ ⟨u, hu⟩ else z c u) else (Classical.arbitrary _, z c)) K else 0)) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ ENNReal.ofReal (Real.exp B))
    (h76 : ∀ f : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) → ℝ≥0∞, Measurable f → (∀ q1 q3, ∫⁻ q2 : V2 σ → ℝ, f (comb3 q1 q2 q3) ≤ 1) → ∫⁻ q in reg76 (O3 σ) P.Pw (Real.pi / P.p.eh 0), ENNReal.ofReal (coe3 P n sR hB σ lam q) * f q ≤ ENNReal.ofReal R76) :
    pinMass E.Hs (lab ((P.cmp n sR hB).WW σ)) ((P.cmp n sR hB).HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤ CX * Real.exp (B0 - G00 P n sR hB σ) * Real.exp B * R76 := by
  have hl0 : 0 < lam := by linarith
  have hdet : 0 < (Qw P.HsF (Lw σ)).det := (Qw_pos (W := Lw σ) hs).inv.det_pos
  have hpd0 : ∀ y, 0 ≤ PRF1P.pdens (lam • (P.HsF⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(Lw σ) ↥(Lw σ) ℝ)) y := fun y => by rw [pdens_eq hs hl0]; positivity
  have hfc : ∀ c x, 0 ≤ E.fc c x := fun c x => integral_nonneg fun w => gf_nn E c x w
  unfold pinMass PRF1P.pexp
  rw [hE.Hs]
  refine int_le (fun r => mul_nonneg (hpd0 _) (prod_nonneg fun c _ => hfc c _)) (by positivity) ?_
  -- all variables together
  have hFm := FF_meas (σ := σ) E lam
  have s1 : ∫⁻ r : (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ), ENNReal.ofReal ((PRF1P.pdens (lam • (P.HsF⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(Lw σ) ↥(Lw σ) ℝ)) fun u => if h : u.1 ∈ Lw σ \ (P.cmp n sR hB).HH σ then r ⟨u.1, h⟩ else 0) *
      ∏ c ∈ σ, E.fc c (PRF1P.ext (Lw σ \ (P.cmp n sR hB).HH σ) r)) = ∫⁻ p, ENNReal.ofReal (FFd E σ lam p) ∂((volume : Measure (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ)).prod (volume : Measure (∀ c : ↥σ, (P.cmp n sR hB).Om c.1))) := by
    rw [lintegral_prod _ hFm.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun r => fc_lint E hC σ _ (hpd0 _)
  rw [s1]
  -- in the three parts and the held variables
  have hFs : Measurable fun z : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) => ENNReal.ofReal (FFd E σ lam ((Tg (eT hσ)).symm z)) := (hFm.comp (Tg (eT hσ)).symm.measurable).ennreal_ofReal
  have s2 : ∫⁻ p, ENNReal.ofReal (FFd E σ lam p) ∂((volume : Measure (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ)).prod (volume : Measure (∀ c : ↥σ, (P.cmp n sR hB).Om c.1))) =
      ∫⁻ q in RH3 hσ, ∫⁻ v, ENNReal.ofReal (FFd E σ lam ((Tg (eT hσ)).symm (q, v))) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) := by
    rw [← lintegral_prod _ hFs.aemeasurable, ← (mp_T hσ).lintegral_comp_emb (Tg (eT hσ)).measurableEmbedding]
    exact lintegral_congr fun p => congrArg (fun t => ENNReal.ofReal (FFd E σ lam t)) ((Tg (eT hσ)).symm_apply_apply p).symm
  rw [s2]
  have hkm := ms_kE (σ := σ) hK
  -- pointwise
  have s3 : ∀ q ∈ RH3 hσ, ∫⁻ v, ENNReal.ofReal (FFd E σ lam ((Tg (eT hσ)).symm (q, v))) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤
      ∫⁻ v, Bnd P n sR hB σ K lam (CX * Real.exp (B0 - G00 P n sR hB σ)) q v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) := by
    intro q hq
    refine lintegral_mono fun v => ?_
    have h2 : Tg (eT hσ) ((Tg (eT hσ)).symm (q, v)) = (q, v) := (Tg (eT hσ)).apply_symm_apply (q, v)
    have h4 := FF_pt hσ (X := X) hE hs hx0 he hsq hPB hnum hCX hl hpt ((Tg (eT hσ)).symm (q, v)) fun c hc u => by
      rw [h2]
      show okR P u.1 (Yq q u.1)
      rw [Yq_eT hσ q ⟨c, hc⟩ u]
      exact hq ⟨c, hc⟩ u
    rw [h2] at h4
    exact h4
  refine (setLIntegral_mono' (RH3_meas hσ) s3).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  simp only [Bnd_int]
  rw [lintegral_indicator (reg76_meas _ _ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Lemma 9.6
  have hf0 : Measurable fun q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ => ∫⁻ v, kE K q v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) := hkm.lintegral_prod_right'
  have hexp : ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (-B)) = 1 := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have h1 := h76 (fun q => ENNReal.ofReal (Real.exp (-B)) * ∫⁻ v, kE K q v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1)) (hf0.const_mul _) fun q1 q3 => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (Real.exp (-B)) * ENNReal.ofReal (Real.exp B) := mul_le_mul_right (kE_int hσ hK hint q1 q3) _
      _ = 1 := by rw [mul_comm]; exact hexp
  have h2 : ∫⁻ q in reg76 (O3 σ) P.Pw (Real.pi / P.p.eh 0), ENNReal.ofReal (coe3 P n sR hB σ lam q) * ∫⁻ v, kE K q v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) =
      ENNReal.ofReal (Real.exp B) * ∫⁻ q in reg76 (O3 σ) P.Pw (Real.pi / P.p.eh 0), ENNReal.ofReal (coe3 P n sR hB σ lam q) * (ENNReal.ofReal (Real.exp (-B)) * ∫⁻ v, kE K q v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun q => ?_
    calc _ = (ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (-B))) * (ENNReal.ofReal (coe3 P n sR hB σ lam q) * ∫⁻ v, kE K q v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1)) := by rw [hexp, one_mul]
      _ = _ := by ring
  rw [h2]
  calc _ ≤ ENNReal.ofReal (CX * Real.exp (B0 - G00 P n sR hB σ)) * (ENNReal.ofReal (Real.exp B) * ENNReal.ofReal R76) := mul_le_mul_right (mul_le_mul_right h1 _) _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end Chain

end TcP

end

end PaperLean
