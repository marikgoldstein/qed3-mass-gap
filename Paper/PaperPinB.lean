import PaperPinA

/-!
# The pinned mass of a family (`ThmC0`), part B: the labels in three parts, regrouping
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace TcP

section Reg

variable {A I γ : Type} [Fintype A] [Fintype I] [Fintype γ] {κ : γ → Type} [∀ c, Fintype (κ c)] (e : I ⊕ (Σ c, κ c) ≃ A)

/-- labels from two groups. -/
def T3g : (I → ℝ) × (∀ c, κ c → ℝ) ≃ᵐ (A → ℝ) :=
  ((MeasurableEquiv.refl (I → ℝ)).prodCongr (HvP.flE (κ := κ) (α := ℝ))).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ (Σ c, κ c) => ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) e))

theorem T3g_l (p : (I → ℝ) × (∀ c, κ c → ℝ)) (i : I) : T3g e p (e (Sum.inl i)) = p.1 i :=
  Equiv.piCongrLeft_apply_apply (fun _ : A => ℝ) e ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ (Σ c, κ c) => ℝ)).symm (p.1, HvP.flE p.2)) (Sum.inl i)

theorem T3g_r (p : (I → ℝ) × (∀ c, κ c → ℝ)) (c : γ) (k : κ c) : T3g e p (e (Sum.inr ⟨c, k⟩)) = p.2 c k :=
  Equiv.piCongrLeft_apply_apply (fun _ : A => ℝ) e ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ (Σ c, κ c) => ℝ)).symm (p.1, HvP.flE p.2)) (Sum.inr ⟨c, k⟩)

theorem mp_T3g : MeasurePreserving (T3g e) ((volume : Measure (I → ℝ)).prod (Measure.pi fun c => (volume : Measure (κ c → ℝ)))) volume := by
  have s1 := (MeasurePreserving.id (volume : Measure (I → ℝ))).prod (HvP.mp_flE (κ := κ) (volume : Measure ℝ))
  have s2 := (volume_measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ (Σ c, κ c) => ℝ)).symm
  have s3 := volume_measurePreserving_piCongrLeft (fun _ : A => ℝ) e
  exact s3.comp (s2.comp s1)

variable {H : γ → Type} [∀ c, MeasurableSpace (H c)] (μ : ∀ c, Measure (H c)) [∀ c, SigmaFinite (μ c)] (rg : ∀ c, Set (κ c → ℝ)) (hrg : ∀ c, MeasurableSet (rg c))

def Tg : (I → ℝ) × (∀ c, H c × (κ c → ℝ)) ≃ᵐ (A → ℝ) × (∀ c, H c) :=
  ((MeasurableEquiv.refl (I → ℝ)).prodCongr ((HvP.ppE H fun c => κ c → ℝ).trans MeasurableEquiv.prodComm)).trans
    (MeasurableEquiv.prodAssoc.symm.trans ((T3g e).prodCongr (MeasurableEquiv.refl (∀ c, H c))))

theorem Tg_1 (p : (I → ℝ) × (∀ c, H c × (κ c → ℝ))) : (Tg e p).1 = T3g e (p.1, fun c => (p.2 c).2) := rfl
theorem Tg_2 (p : (I → ℝ) × (∀ c, H c × (κ c → ℝ))) (c : γ) : (Tg e p).2 c = (p.2 c).1 := rfl

include hrg in
theorem mp_Tg : MeasurePreserving (Tg (H := H) e) ((volume : Measure (I → ℝ)).prod (Measure.pi fun c => (μ c).prod (volume.restrict (rg c))))
    (((volume : Measure (A → ℝ)).restrict {y | ∀ c, (fun k : κ c => y (e (Sum.inr ⟨c, k⟩))) ∈ rg c}).prod (Measure.pi μ)) := by
  have e1 : (Measure.pi fun c => (volume : Measure (κ c → ℝ)).restrict (rg c)) = (Measure.pi fun c => (volume : Measure (κ c → ℝ))).restrict (Set.univ.pi rg) := (Measure.restrict_pi_pi _ _).symm
  have k1 : MeasurableSet {y : A → ℝ | ∀ c, (fun k : κ c => y (e (Sum.inr ⟨c, k⟩))) ∈ rg c} := by
    have h : {y : A → ℝ | ∀ c, (fun k : κ c => y (e (Sum.inr ⟨c, k⟩))) ∈ rg c} = ⋂ c, (fun y : A → ℝ => fun k : κ c => y (e (Sum.inr ⟨c, k⟩))) ⁻¹' rg c := by ext y; simp
    rw [h]
    exact MeasurableSet.iInter fun c => (measurable_pi_iff.2 fun u => measurable_pi_apply _) (hrg c)
  have k2 : (T3g e) ⁻¹' {y : A → ℝ | ∀ c, (fun k : κ c => y (e (Sum.inr ⟨c, k⟩))) ∈ rg c} = Set.univ ×ˢ Set.univ.pi rg := by
    ext p
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi, true_implies]
    refine forall_congr' fun c => ?_
    have h : (fun k : κ c => T3g e p (e (Sum.inr ⟨c, k⟩))) = p.2 c := funext fun k => T3g_r e p c k
    rw [h]
  have k3 := (mp_T3g e).restrict_preimage k1
  rw [k2, ← Measure.prod_restrict, Measure.restrict_univ, ← e1] at k3
  have s1 := (MeasurePreserving.id (volume : Measure (I → ℝ))).prod ((Measure.measurePreserving_swap (μ := Measure.pi μ) (ν := Measure.pi fun c => (volume : Measure (κ c → ℝ)).restrict (rg c))).comp
    (HvP.mp_ppE H (fun c => κ c → ℝ) μ (fun c => (volume : Measure (κ c → ℝ)).restrict (rg c))))
  have s2 := (measurePreserving_prodAssoc (volume : Measure (I → ℝ)) (Measure.pi fun c => (volume : Measure (κ c → ℝ)).restrict (rg c)) (Measure.pi μ)).symm
  have s3 := k3.prod (MeasurePreserving.id (Measure.pi μ))
  exact s3.comp (s2.comp s1)

end Reg

/-! ## the labels near a family in three parts -/

section Three

open NewLeanP5 ShipGas IsP

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} (σ : Finset (P.cmp n sR hB).C)

abbrev Lw : Finset (A0Var M) := lab ((P.cmp n sR hB).WW σ)

/-- retained labels with energy; removed labels at deep sites; the rest. -/
abbrev V1 : Type := {u : A0Var M // u ∈ V1f P n σ}
abbrev V2 : Type := {u : A0Var M // u ∈ (P.cmp n sR hB).HH σ ∧ own u ∈ dpS (famS P n σ) 0}
abbrev V3 : Type := {u : A0Var M // u ∈ Lw σ ∧ u ∉ V1f P n σ ∧ ¬ (u ∈ (P.cmp n sR hB).HH σ ∧ own u ∈ dpS (famS P n σ) 0)}

noncomputable instance : Fintype (V2 σ) := Fintype.ofFinite _
noncomputable instance : Fintype (V3 σ) := Fintype.ofFinite _

theorem HH_sub : (P.cmp n sR hB).HH σ ⊆ Lw σ := fun u hu => by
  obtain ⟨c, hc, h⟩ := (IsP.mem_HH u).1 hu
  exact (IsP.mem_lab _ u).2 ((IsP.mem_WW _).2 ⟨c, hc, Rc_sub c h⟩)

theorem mem_V1f (u : A0Var M) : u ∈ V1f P n σ ↔ u ∈ Lw σ ∧ u ∉ (P.cmp n sR hB).HH σ ∧ ∀ b, u = Sum.inr b → (b.1 + ev M b.2 : Si M) ∉ RR (famS P n σ) 0 := by
  unfold V1f
  rw [ScP.mem_flt]
  exact and_iff_right (mem_univ _)

/-- the three parts together. -/
def rr : V1 σ ⊕ V2 σ ⊕ V3 σ ≃ ↥(Lw σ) :=
  Equiv.ofBijective (Sum.elim (fun u => ⟨u.1, ((mem_V1f σ u.1).1 u.2).1⟩) (Sum.elim (fun u => ⟨u.1, HH_sub σ u.2.1⟩) fun u => ⟨u.1, u.2.1⟩)) ⟨by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩) (⟨u', hu'⟩ | ⟨u', hu'⟩ | ⟨u', hu'⟩) h <;> (have h' : u = u' := congrArg Subtype.val h) <;> subst h'
    · rfl
    · exact absurd hu'.1 ((mem_V1f σ u).1 hu).2.1
    · exact absurd hu hu'.2.1
    · exact absurd hu.1 ((mem_V1f σ u).1 hu').2.1
    · rfl
    · exact absurd hu hu'.2.2
    · exact absurd hu' hu.2.1
    · exact absurd hu' hu.2.2
    · rfl, fun u => by
    by_cases h1 : u.1 ∈ V1f P n σ
    · exact ⟨Sum.inl ⟨u.1, h1⟩, rfl⟩
    · by_cases h2 : u.1 ∈ (P.cmp n sR hB).HH σ ∧ own u.1 ∈ dpS (famS P n σ) 0
      · exact ⟨Sum.inr (Sum.inl ⟨u.1, h2⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨u.1, u.2, h1, h2⟩), rfl⟩⟩

theorem rr_1 (u : V1 σ) : ((rr σ (Sum.inl u)).1 : A0Var M) = u.1 := rfl
theorem rr_2 (u : V2 σ) : ((rr σ (Sum.inr (Sum.inl u))).1 : A0Var M) = u.1 := rfl
theorem rr_3 (u : V3 σ) : ((rr σ (Sum.inr (Sum.inr u))).1 : A0Var M) = u.1 := rfl

variable {σ} (hσ : (P.cmp n sR hB).Sep σ)

/-- retained labels and removed labels of the components. -/
def eI : ↥(Lw σ \ (P.cmp n sR hB).HH σ) ⊕ (Σ c : ↥σ, {u : A0Var M // u ∈ lab (c.1.1.RN g.N g.bx g.ρf)}) ≃ ↥(Lw σ) :=
  Equiv.ofBijective (Sum.elim (fun u => ⟨u.1, (mem_sdiff.1 u.2).1⟩) fun p => ⟨p.2.1, HH_sub σ ((IsP.mem_HH _).2 ⟨p.1.1, p.1.2, (IsP.mem_lab _ _).1 p.2.2⟩)⟩) ⟨by
    rintro (⟨u, hu⟩ | ⟨c, u, hu⟩) (⟨u', hu'⟩ | ⟨c', u', hu'⟩) h <;> (have h' : u = u' := congrArg Subtype.val h) <;> subst h'
    · rfl
    · exact absurd ((IsP.mem_HH _).2 ⟨c'.1, c'.2, (IsP.mem_lab _ _).1 hu'⟩) (mem_sdiff.1 hu).2
    · exact absurd ((IsP.mem_HH _).2 ⟨c.1, c.2, (IsP.mem_lab _ _).1 hu⟩) (mem_sdiff.1 hu').2
    · obtain rfl := ht3 hσ c c' u hu hu'
      rfl, fun u => by
    by_cases h1 : u.1 ∈ (P.cmp n sR hB).HH σ
    · obtain ⟨c, hc, h2⟩ := (IsP.mem_HH _).1 h1
      exact ⟨Sum.inr ⟨⟨c, hc⟩, u.1, (IsP.mem_lab _ _).2 h2⟩, rfl⟩
    · exact ⟨Sum.inl ⟨u.1, mem_sdiff.2 ⟨u.2, h1⟩⟩, rfl⟩⟩

/-- the index sets of the pinned mass and of Lemma 9.6. -/
def eT : ↥(Lw σ \ (P.cmp n sR hB).HH σ) ⊕ (Σ c : ↥σ, {u : A0Var M // u ∈ lab (c.1.1.RN g.N g.bx g.ρf)}) ≃ V1 σ ⊕ V2 σ ⊕ V3 σ := (eI hσ).trans (rr σ).symm

/-- all labels near the family, 0 elsewhere, from the labels in three parts. -/
def Yq (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (u : A0Var M) : ℝ := if h : u ∈ Lw σ then q ((rr σ).symm ⟨u, h⟩) else 0

theorem Yq_rr (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (a : V1 σ ⊕ V2 σ ⊕ V3 σ) : Yq q (rr σ a).1 = q a := by
  unfold Yq
  rw [dif_pos (rr σ a).2]
  exact congrArg q ((rr σ).symm_apply_apply a)

/-- the retained labels. -/
theorem T_ret (r : ↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ) (w : ∀ c : ↥σ, {u : A0Var M // u ∈ lab (c.1.1.RN g.N g.bx g.ρf)} → ℝ) (u : A0Var M) (hu : u ∈ Lw σ \ (P.cmp n sR hB).HH σ) : Yq (T3g (eT hσ) (r, w)) u = r ⟨u, hu⟩ := by
  have h1 := T3g_l (eT hσ) (r, w) ⟨u, hu⟩
  have h2 : (rr σ (eT hσ (Sum.inl ⟨u, hu⟩))).1 = u := by
    show (rr σ ((rr σ).symm (eI hσ (Sum.inl ⟨u, hu⟩)))).1 = u
    rw [(rr σ).apply_symm_apply]; rfl
  have h3 := Yq_rr (T3g (eT hσ) (r, w)) (eT hσ (Sum.inl ⟨u, hu⟩))
  rw [h2, h1] at h3
  exact h3

/-- the removed labels. -/
theorem T_rem (r : ↥(Lw σ \ (P.cmp n sR hB).HH σ) → ℝ) (w : ∀ c : ↥σ, {u : A0Var M // u ∈ lab (c.1.1.RN g.N g.bx g.ρf)} → ℝ) (c : ↥σ) (u : {u : A0Var M // u ∈ lab (c.1.1.RN g.N g.bx g.ρf)}) : Yq (T3g (eT hσ) (r, w)) u.1 = w c u := by
  have h1 := T3g_r (eT hσ) (r, w) c u
  have h2 : (rr σ (eT hσ (Sum.inr ⟨c, u⟩))).1 = u.1 := by
    show (rr σ ((rr σ).symm (eI hσ (Sum.inr ⟨c, u⟩)))).1 = u.1
    rw [(rr σ).apply_symm_apply]; rfl
  have h3 := Yq_rr (T3g (eT hσ) (r, w)) (eT hσ (Sum.inr ⟨c, u⟩))
  rw [h2, h1] at h3
  exact h3

end Three

end TcP

end

end PaperLean
