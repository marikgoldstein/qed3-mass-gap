import PaperPinB

/-!
# The pinned mass of a family (`ThmC0`), part C: what is kept, integrated over the held variables and the removed labels of the deep sites
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace TcP

open NewLeanP5 ShipGas

section Kep

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C}

/-- the retained labels, the removed variables, from the labels in three parts and the held variables. -/
def xq (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (u : A0Var M) : ℝ := if u ∈ Lw σ \ (P.cmp n sR hB).HH σ then Yq q u else 0
def wQ (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (v : ∀ c : ↥σ, HV n c.1.1) (c : (P.cmp n sR hB).C) : (P.cmp n sR hB).Om c := if hc : c ∈ σ then (v ⟨c, hc⟩, fun u => Yq q u.1) else Classical.arbitrary _

theorem xq_in (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) {u : A0Var M} (hu : u ∈ Lw σ \ (P.cmp n sR hB).HH σ) : xq q u = Yq q u := if_pos hu
theorem xq_out (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) {u : A0Var M} (hu : u ∉ Lw σ \ (P.cmp n sR hB).HH σ) : xq q u = 0 := if_neg hu
theorem wQ_in (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (v : ∀ c : ↥σ, HV n c.1.1) {c : (P.cmp n sR hB).C} (hc : c ∈ σ) : wQ q v c = (v ⟨c, hc⟩, fun u => Yq q u.1) := dif_pos hc
theorem wQ_out (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (v : ∀ c : ↥σ, HV n c.1.1) {c : (P.cmp n sR hB).C} (hc : c ∉ σ) : wQ q v c = Classical.arbitrary _ := dif_neg hc
theorem ext_in {U : Type} [DecidableEq U] (O : Finset U) (r : ↥O → ℝ) {u : U} (hu : u ∈ O) : PRF1P.ext O r u = r ⟨u, hu⟩ := dif_pos hu
theorem ext_out {U : Type} [DecidableEq U] (O : Finset U) (r : ↥O → ℝ) {u : U} (hu : u ∉ O) : PRF1P.ext O r u = 0 := dif_neg hu

theorem xq_T (hσ : (P.cmp n sR hB).Sep σ) (p : (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, HV n c.1.1 × RLb (g := g) c.1.1)) : xq (Tg (eT hσ) p).1 = PRF1P.ext (Lw σ \ (P.cmp n sR hB).HH σ) p.1 := by
  funext u
  by_cases hu : u ∈ Lw σ \ (P.cmp n sR hB).HH σ
  · rw [xq_in _ hu, Tg_1, T_ret hσ _ _ u hu, ext_in _ _ hu]
  · rw [xq_out _ hu, ext_out _ _ hu]

theorem wQ_T (hσ : (P.cmp n sR hB).Sep σ) (p : (↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, HV n c.1.1 × RLb (g := g) c.1.1)) : wQ (Tg (eT hσ) p).1 (Tg (eT hσ) p).2 = (P.cmp n sR hB).extw σ p.2 := by
  funext c
  by_cases hc : c ∈ σ
  · rw [wQ_in _ _ hc, extw_mem p.2 hc]
    refine Prod.ext rfl (funext fun u => ?_)
    exact T_rem hσ p.1 (fun c => (p.2 c).2) ⟨c, hc⟩ u
  · rw [wQ_out _ _ hc]
    refine Eq.symm ?_
    exact dif_neg hc

/-- what is kept in terms of the family, its held labels, its configuration, its labels, the curvature with integers. -/
def kepG [LamR] (P : RPar g) (n : ℕ) (S : Fam g) (K : ℝ) (W : Wd M) (y₀ : Yy (side M 0)) (z : A0Var M → ℝ) (t : ℝ) : ℝ :=
  (∏ h ∈ range g.N, ∏ y₁ ∈ RR S h, Real.pi⁻¹ * Real.exp (-(1 / 2) * kerX (P.tow S W y₀ h) (P.tow S W y₀ (h + 1)) y₁)) *
    Real.exp (-∑ q ∈ HO S n, (lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.tow S W y₀ (n + 1)).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 - K * P.p.e₀ ^ 2 * ‖(P.tow S W y₀ (n + 1)).1 q‖ ^ 2)) *
    Real.exp (-t) * (if P.OKw K S W g.N 0 y₀ ∧ P.OKz K S y₀ then 1 else 0) * ∏ q ∈ RNf S, (1 + z (Sum.inl q) / P.rho)

theorem kepF_eq [LamR] (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (K : ℝ) : kepF P n σ x w K =
    kepG P n (famS P n σ) K (heldF P n σ w) (cfgF P n σ x w) (labF P n σ x w) (∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2 / 4) := rfl

/-- what is kept reads the removed variables of the components of the family only. -/
theorem kep_congr [LamR] (x : A0Var M → ℝ) (w w' : ∀ c, (P.cmp n sR hB).Om c) (h : ∀ c ∈ σ, w c = w' c) (K : ℝ) : kepF P n σ x w K = kepF P n σ x w' K := by
  have h1 : heldF P n σ w = heldF P n σ w' := by
    funext i
    refine Prod.ext (funext fun y => ?_) (funext fun b => ?_)
    · exact sum_congr rfl fun c hc => by rw [h c hc]
    · exact sum_congr rfl fun c hc => by rw [h c hc]
  have h2 : labF P n σ x w = labF P n σ x w' := by
    funext u
    unfold labF
    exact congrArg _ (sum_congr rfl fun c hc => by rw [h c hc])
  have h3 : cfgF P n σ x w = cfgF P n σ x w' := congrArg (conf (n := M) (P.p.eh 0) P.rho) h2
  have h4 : ∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2 / 4 = ∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ x w') (w' c).1 q ^ 2 / 4 := by
    refine sum_congr rfl fun c hc => ?_
    rw [h c hc, h3]
  rw [kepF_eq, kepF_eq, h4, h1, h2, h3]

/-- the ranges of a label. -/
def okR (P : RPar g) (u : A0Var M) (t : ℝ) : Prop := (∀ y, u = Sum.inl y → -P.rho < t) ∧ ∀ b, u = Sum.inr b → -(Real.pi / P.p.eh 0) < t ∧ t ≤ Real.pi / P.p.eh 0

/-- what is kept, where the removed labels of the deep sites lie in their ranges. -/
def kE [LamR] (K : ℝ) (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (v : ∀ c : ↥σ, HV n c.1.1) : ℝ≥0∞ := ENNReal.ofReal (if ∀ a : V2 σ, okR P a.1 (q (Sum.inr (Sum.inl a))) then kepF P n σ (xq q) (wQ q v) K else 0)

theorem ms_okR (u : A0Var M) {α : Type} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) : MeasurableSet {a | okR P u (f a)} := by
  unfold okR
  rcases hu : u with y | b
  · refine (congrArg MeasurableSet ?_).mpr (measurableSet_lt measurable_const hf : MeasurableSet {a | -P.rho < f a})
    ext a
    exact ⟨fun h => h.1 y rfl, fun h => ⟨fun _ _ => h, fun b hb => (by cases hb)⟩⟩
  · refine (congrArg MeasurableSet ?_).mpr ((measurableSet_lt measurable_const hf).inter (measurableSet_le hf measurable_const) : MeasurableSet ({a | -(Real.pi / P.p.eh 0) < f a} ∩ {a | f a ≤ Real.pi / P.p.eh 0}))
    ext a
    exact ⟨fun h => h.2 b rfl, fun h => ⟨fun y hy => (by cases hy), fun _ _ => h⟩⟩

theorem ms_Yq (u : A0Var M) : Measurable fun q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ => Yq q u := by
  unfold Yq
  by_cases h : u ∈ Lw σ
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

theorem ms_xw : Measurable fun p : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) => ((xq p.1, wQ p.1 p.2) : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun u => ?_) (measurable_pi_iff.2 fun c => ?_)
  · by_cases h : u ∈ Lw σ \ (P.cmp n sR hB).HH σ
    · have h1 : (fun p : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) => xq p.1 u) = fun p => Yq p.1 u := funext fun p => xq_in p.1 h
      exact (congrArg Measurable h1).mpr ((ms_Yq u).comp measurable_fst)
    · have h1 : (fun p : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) => xq p.1 u) = fun _ => 0 := funext fun p => xq_out p.1 h
      exact (congrArg Measurable h1).mpr measurable_const
  · by_cases hc : c ∈ σ
    · have h1 : (fun p : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) => wQ p.1 p.2 c) = fun p => (p.2 ⟨c, hc⟩, fun u => Yq p.1 u.1) := funext fun p => wQ_in p.1 p.2 hc
      refine (congrArg Measurable h1).mpr ?_
      exact Measurable.prodMk ((measurable_pi_apply (⟨c, hc⟩ : ↥σ)).comp measurable_snd) (measurable_pi_iff.2 fun u => (ms_Yq u.1).comp measurable_fst)
    · have h1 : (fun p : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) => wQ p.1 p.2 c) = fun _ => Classical.arbitrary _ := funext fun p => wQ_out p.1 p.2 hc
      exact (congrArg Measurable h1).mpr measurable_const

theorem ms_kE [LamR] {K : ℝ} (hK : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K) : Measurable fun p : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) => kE K p.1 p.2 := by
  unfold kE
  refine (Measurable.ite ?_ (hK.comp ms_xw) measurable_const).ennreal_ofReal
  have h : {p : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) | ∀ a : V2 σ, okR P a.1 (p.1 (Sum.inr (Sum.inl a)))} = ⋂ a : V2 σ, {p | okR P a.1 (p.1 (Sum.inr (Sum.inl a)))} := by ext p; simp
  rw [h]
  exact MeasurableSet.iInter fun a => ms_okR a.1 ((measurable_pi_apply (Sum.inr (Sum.inl a) : V1 σ ⊕ V2 σ ⊕ V3 σ)).comp measurable_fst)

/-! ### the removed labels of the deep sites, component by component -/

/-- the removed labels of a component at the deep sites. -/
abbrev Dc (σ : Finset (P.cmp n sR hB).C) (c : (P.cmp n sR hB).C) : Set {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)} := {u | own u.1 ∈ dpS (famS P n σ) 0}

/-- the removed labels at the deep sites are the pairs of a component and such a label of it. -/
def eD (hσ : (P.cmp n sR hB).Sep σ) : (Σ c : ↥σ, ↥(Dc σ c.1)) ≃ V2 σ := Equiv.ofBijective (fun p => ⟨p.2.1.1, (IsP.mem_HH _).2 ⟨p.1.1, p.1.2, (IsP.mem_lab _ _).1 p.2.1.2⟩, p.2.2⟩) ⟨by
  rintro ⟨c, ⟨u, hu⟩, hd⟩ ⟨c', ⟨u', hu'⟩, hd'⟩ h
  have h' : u = u' := congrArg Subtype.val h
  subst h'
  obtain rfl := IsP.ht3 hσ c c' u hu hu'
  rfl, fun a => by
  obtain ⟨c, hc, h1⟩ := (IsP.mem_HH _).1 a.2.1
  exact ⟨⟨⟨c, hc⟩, ⟨a.1, (IsP.mem_lab _ _).2 h1⟩, a.2.2⟩, rfl⟩⟩

theorem mp_eD (hσ : (P.cmp n sR hB).Sep σ) [∀ c : ↥σ, Fintype ↥(Dc σ c.1)] : MeasurePreserving (fun q : (∀ c : ↥σ, ↥(Dc σ c.1) → ℝ) => MeasurableEquiv.piCongrLeft (fun _ : V2 σ => ℝ) (eD hσ) (HvP.flE q)) volume volume := by
  have s1 := HvP.mp_flE (κ := fun c : ↥σ => ↥(Dc σ c.1)) (volume : Measure ℝ)
  have s2 := volume_measurePreserving_piCongrLeft (fun _ : V2 σ => ℝ) (eD hσ)
  exact s2.comp s1

theorem eD_apply (hσ : (P.cmp n sR hB).Sep σ) (q : ∀ c : ↥σ, ↥(Dc σ c.1) → ℝ) (c : ↥σ) (k : ↥(Dc σ c.1)) : MeasurableEquiv.piCongrLeft (fun _ : V2 σ => ℝ) (eD hσ) (HvP.flE q) (eD hσ ⟨c, k⟩) = q c k :=
  Equiv.piCongrLeft_apply_apply (fun _ : V2 σ => ℝ) (eD hσ) (HvP.flE q) ⟨c, k⟩

/-- the labels off the second part do not depend on it. -/
theorem Yq_off (q1 : V1 σ → ℝ) (q2 q2' : V2 σ → ℝ) (q3 : V3 σ → ℝ) {u : A0Var M} (hu : ¬ (u ∈ (P.cmp n sR hB).HH σ ∧ own u ∈ dpS (famS P n σ) 0)) : Yq (comb3 q1 q2 q3) u = Yq (comb3 q1 q2' q3) u := by
  unfold Yq
  by_cases h : u ∈ Lw σ
  · rw [dif_pos h, dif_pos h]
    obtain ⟨a, ha⟩ := (rr σ).surjective ⟨u, h⟩
    rw [← ha, (rr σ).symm_apply_apply]
    rcases a with a | a | a
    · rfl
    · refine absurd ?_ hu
      have h1 : a.1 = u := congrArg Subtype.val ha
      rw [← h1]; exact a.2
    · rfl
  · rw [dif_neg h, dif_neg h]

theorem Yq_2 (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (a : V2 σ) : Yq q a.1 = q (Sum.inr (Sum.inl a)) := Yq_rr q (Sum.inr (Sum.inl a))

/-- **what is kept, integrated over the held variables and the removed labels of the deep sites**, for given other labels. -/
theorem kE_int [LamR] (hσ : (P.cmp n sR hB).Sep σ) {K B : ℝ} (hK : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K)
    (hint : ∀ (x : A0Var M → ℝ) (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1), ∫⁻ v : (∀ c : ↥σ, HV (g := g) n c.1.1), (∫⁻ q₂ : (∀ c : ↥σ, ↥(Dc σ c.1) → ℝ),
      ENNReal.ofReal (if ∀ (c : ↥σ) (u : ↥(Dc σ c.1)), (∀ y, u.1.1 = Sum.inl y → -P.rho < q₂ c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q₂ c u ∧ q₂ c u ≤ Real.pi / P.p.eh 0 then
        kepF P n σ x (fun c => if hc : c ∈ σ then (v ⟨c, hc⟩, fun u => if hu : u ∈ Dc σ c then q₂ ⟨c, hc⟩ ⟨u, hu⟩ else z c u) else (Classical.arbitrary _, z c)) K else 0)) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ ENNReal.ofReal B)
    (q1 : V1 σ → ℝ) (q3 : V3 σ → ℝ) : ∫⁻ q2 : V2 σ → ℝ, ∫⁻ v : (∀ c : ↥σ, HV n c.1.1), kE K (comb3 q1 q2 q3) v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ ENNReal.ofReal B := by
  have hc3 : Measurable fun q2 : V2 σ → ℝ => comb3 q1 q2 q3 := by
    refine measurable_pi_iff.2 fun a => ?_
    rcases a with a | a | a
    · exact measurable_const
    · exact measurable_pi_apply a
    · exact measurable_const
  have hm : Measurable fun p : (V2 σ → ℝ) × (∀ c : ↥σ, HV n c.1.1) => kE K (comb3 q1 p.1 q3) p.2 := (ms_kE hK).comp ((hc3.comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine le_trans (le_of_eq (lintegral_congr fun v => ?_)) (hint (xq (comb3 q1 (fun _ => 0) q3)) fun c u => Yq (comb3 q1 (fun _ => 0) q3) u.1)
  have hm2 : Measurable fun q2 : V2 σ → ℝ => kE K (comb3 q1 q2 q3) v := hm.comp measurable_prodMk_right
  rw [← (mp_eD hσ).lintegral_comp hm2]
  refine lintegral_congr fun q₂ => ?_
  unfold kE
  refine congrArg ENNReal.ofReal (if_congr ?_ ?_ rfl)
  · constructor
    · intro h c u
      have h1 := h (eD hσ ⟨c, u⟩)
      have h2 : comb3 q1 (MeasurableEquiv.piCongrLeft (fun _ : V2 σ => ℝ) (eD hσ) (HvP.flE q₂)) q3 (Sum.inr (Sum.inl (eD hσ ⟨c, u⟩))) = q₂ c u := eD_apply hσ q₂ c u
      rw [h2] at h1
      exact h1
    · intro h a
      obtain ⟨⟨c, u⟩, rfl⟩ := (eD hσ).surjective a
      have h2 : comb3 q1 (MeasurableEquiv.piCongrLeft (fun _ : V2 σ => ℝ) (eD hσ) (HvP.flE q₂)) q3 (Sum.inr (Sum.inl (eD hσ ⟨c, u⟩))) = q₂ c u := eD_apply hσ q₂ c u
      rw [h2]
      exact h c u
  · have h1 : xq (comb3 q1 (MeasurableEquiv.piCongrLeft (fun _ : V2 σ => ℝ) (eD hσ) (HvP.flE q₂)) q3) = xq (comb3 q1 (fun _ => 0) q3) := by
      funext u
      by_cases hu : u ∈ Lw σ \ (P.cmp n sR hB).HH σ
      · rw [xq_in _ hu, xq_in _ hu]
        exact Yq_off q1 _ _ q3 fun h => (mem_sdiff.1 hu).2 h.1
      · rw [xq_out _ hu, xq_out _ hu]
    rw [h1]
    refine kep_congr _ _ _ (fun c hc => ?_) K
    rw [wQ_in _ _ hc]
    refine Eq.trans ?_ (dif_pos hc).symm
    refine Prod.ext rfl (funext fun u => ?_)
    show Yq _ u.1 = if hu : u ∈ Dc σ c then q₂ ⟨c, hc⟩ ⟨u, hu⟩ else _
    by_cases hu : u ∈ Dc σ c
    · rw [dif_pos hu]
      have h2 := Yq_2 (comb3 q1 (MeasurableEquiv.piCongrLeft (fun _ : V2 σ => ℝ) (eD hσ) (HvP.flE q₂)) q3) (eD hσ ⟨⟨c, hc⟩, ⟨u, hu⟩⟩)
      exact h2.trans (eD_apply hσ q₂ ⟨c, hc⟩ ⟨u, hu⟩)
    · rw [dif_neg hu]
      exact Yq_off q1 _ _ q3 fun h => hu h.2

end Kep

end TcP

end

end PaperLean
