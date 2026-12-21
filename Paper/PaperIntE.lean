import PaperIntD

/-!
# The sum over the families of components: `IntSum`, part E: the regrouping of labels and removed variables
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace IsP

section Reg

variable {A γ : Type} [Fintype A] [Fintype γ] {O : Finset A} {T : γ → Finset A} (h1 : ∀ u, u ∉ O → ∃ c, u ∈ T c) (h2 : ∀ c, ∀ u ∈ T c, u ∉ O) (h3 : ∀ c c' u, u ∈ T c → u ∈ T c' → c = c')

/-- the labels: the retained ones and those of the parts. -/
def eAb : (↥O) ⊕ (Σ c, {u // u ∈ T c}) ≃ A := Equiv.ofBijective (Sum.elim (fun u => u.1) fun p => p.2.1) ⟨by
  rintro (⟨u, hu⟩ | ⟨c, u, hu⟩) (⟨u', hu'⟩ | ⟨c', u', hu'⟩) h
  · have : u = u' := h
    subst this; rfl
  · have : u = u' := h
    subst this; exact absurd hu (h2 c' u hu')
  · have : u = u' := h
    subst this; exact absurd hu' (h2 c u hu)
  · have : u = u' := h
    subst this
    obtain rfl := h3 c c' u hu hu'
    rfl, fun u => by
  by_cases hu : u ∈ O
  · exact ⟨Sum.inl ⟨u, hu⟩, rfl⟩
  · obtain ⟨c, hc⟩ := h1 u hu
    exact ⟨Sum.inr ⟨c, u, hc⟩, rfl⟩⟩

def T3b : (↥O → ℝ) × (∀ c, {u // u ∈ T c} → ℝ) ≃ᵐ (A → ℝ) :=
  ((MeasurableEquiv.refl (↥O → ℝ)).prodCongr (HvP.flE (κ := fun c => {u // u ∈ T c}) (α := ℝ))).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (↥O) ⊕ (Σ c, {u // u ∈ T c}) => ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) (eAb h1 h2 h3)))

theorem T3b_O (p : (↥O → ℝ) × (∀ c, {u // u ∈ T c} → ℝ)) (u : ↥O) : T3b h1 h2 h3 p u.1 = p.1 u := by
  have h := Equiv.piCongrLeft_apply_apply (fun _ : A => ℝ) (eAb h1 h2 h3) ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (↥O) ⊕ (Σ c, {u // u ∈ T c}) => ℝ)).symm (p.1, HvP.flE p.2)) (Sum.inl u)
  exact h

theorem T3b_T (p : (↥O → ℝ) × (∀ c, {u // u ∈ T c} → ℝ)) (c : γ) (u : {u // u ∈ T c}) : T3b h1 h2 h3 p u.1 = p.2 c u := by
  have h := Equiv.piCongrLeft_apply_apply (fun _ : A => ℝ) (eAb h1 h2 h3) ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (↥O) ⊕ (Σ c, {u // u ∈ T c}) => ℝ)).symm (p.1, HvP.flE p.2)) (Sum.inr ⟨c, u⟩)
  exact h

theorem mp_T3b : MeasurePreserving (T3b h1 h2 h3) ((volume : Measure (↥O → ℝ)).prod (Measure.pi fun c => (volume : Measure ({u // u ∈ T c} → ℝ)))) volume := by
  have s1 := (MeasurePreserving.id (volume : Measure (↥O → ℝ))).prod (HvP.mp_flE (κ := fun c => {u // u ∈ T c}) (volume : Measure ℝ))
  have s2 := (volume_measurePreserving_sumPiEquivProdPi (fun _ : (↥O) ⊕ (Σ c, {u // u ∈ T c}) => ℝ)).symm
  have s3 := volume_measurePreserving_piCongrLeft (fun _ : A => ℝ) (eAb h1 h2 h3)
  exact s3.comp (s2.comp s1)

variable {H : γ → Type} [∀ c, MeasurableSpace (H c)] (μ : ∀ c, Measure (H c)) [∀ c, SigmaFinite (μ c)] (rg : ∀ c, Set ({u // u ∈ T c} → ℝ)) (hrg : ∀ c, MeasurableSet (rg c))

/-- all labels and the held variables, from the retained labels and the removed variables. -/
def Tb : (↥O → ℝ) × (∀ c, H c × ({u // u ∈ T c} → ℝ)) ≃ᵐ (A → ℝ) × (∀ c, H c) :=
  ((MeasurableEquiv.refl (↥O → ℝ)).prodCongr ((HvP.ppE H fun c => {u // u ∈ T c} → ℝ).trans MeasurableEquiv.prodComm)).trans
    (MeasurableEquiv.prodAssoc.symm.trans ((T3b h1 h2 h3).prodCongr (MeasurableEquiv.refl (∀ c, H c))))

theorem Tb_apply (r : ↥O → ℝ) (w : ∀ c, H c × ({u // u ∈ T c} → ℝ)) : Tb h1 h2 h3 (r, w) = (T3b h1 h2 h3 (r, fun c => (w c).2), fun c => (w c).1) := rfl

include hrg in
theorem mp_Tb : MeasurePreserving (Tb (H := H) h1 h2 h3) ((volume : Measure (↥O → ℝ)).prod (Measure.pi fun c => (μ c).prod (volume.restrict (rg c))))
    (((volume : Measure (A → ℝ)).restrict {y | ∀ c, (fun u : {u // u ∈ T c} => y u.1) ∈ rg c}).prod (Measure.pi μ)) := by
  have e1 : (Measure.pi fun c => (volume : Measure ({u // u ∈ T c} → ℝ)).restrict (rg c)) = (Measure.pi fun c => (volume : Measure ({u // u ∈ T c} → ℝ))).restrict (Set.univ.pi rg) := (Measure.restrict_pi_pi _ _).symm
  have hs : MeasurableSet (Set.univ.pi rg) := MeasurableSet.univ_pi hrg
  -- the labels
  have k1 : MeasurableSet {y : A → ℝ | ∀ c, (fun u : {u // u ∈ T c} => y u.1) ∈ rg c} := by
    have h : {y : A → ℝ | ∀ c, (fun u : {u // u ∈ T c} => y u.1) ∈ rg c} = ⋂ c, (fun y : A → ℝ => fun u : {u // u ∈ T c} => y u.1) ⁻¹' rg c := by ext y; simp
    rw [h]
    exact MeasurableSet.iInter fun c => (measurable_pi_iff.2 fun u => measurable_pi_apply u.1) (hrg c)
  have k2 : (T3b h1 h2 h3) ⁻¹' {y : A → ℝ | ∀ c, (fun u : {u // u ∈ T c} => y u.1) ∈ rg c} = Set.univ ×ˢ Set.univ.pi rg := by
    ext p
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi, true_implies]
    refine forall_congr' fun c => ?_
    have h : (fun u : {u // u ∈ T c} => T3b h1 h2 h3 p u.1) = p.2 c := funext fun u => T3b_T h1 h2 h3 p c u
    rw [h]
  have k3 := (mp_T3b h1 h2 h3).restrict_preimage k1
  rw [k2, ← Measure.prod_restrict, Measure.restrict_univ, ← e1] at k3
  have s1 := (MeasurePreserving.id (volume : Measure (↥O → ℝ))).prod ((Measure.measurePreserving_swap (μ := Measure.pi μ) (ν := Measure.pi fun c => (volume : Measure ({u // u ∈ T c} → ℝ)).restrict (rg c))).comp
    (HvP.mp_ppE H (fun c => {u // u ∈ T c} → ℝ) μ (fun c => (volume : Measure ({u // u ∈ T c} → ℝ)).restrict (rg c))))
  have s2 := (measurePreserving_prodAssoc (volume : Measure (↥O → ℝ)) (Measure.pi fun c => (volume : Measure ({u // u ∈ T c} → ℝ)).restrict (rg c)) (Measure.pi μ)).symm
  have s3 := k3.prod (MeasurePreserving.id (Measure.pi μ))
  exact s3.comp (s2.comp s1)

end Reg

end IsP

end

end PaperLean
