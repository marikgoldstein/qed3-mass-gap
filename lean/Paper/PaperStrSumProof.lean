import PaperCmpD

/-!
# The sum over structures is the sum over families of components: proof of `StrSum`

`famSum` : the form for the components `cmpK`, with the family `σ.image Subtype.val` of structures.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace SsP

variable {M κ : ℕ} [NeZero M]

theorem lab_biUnion {α : Type} (s : Finset α) (f : α → Finset (NewLeanP5.Cube M)) : ShipGas.lab (s.biUnion f) = s.biUnion fun x => ShipGas.lab (f x) := by
  ext u
  simp only [ShipGas.lab, mem_filter, mem_univ, true_and, mem_biUnion]

variable {g : Geom M κ} {sR : ℕ} {K : Comps M} {e : K.C ≃ CmpT g}

theorem inj (e : K.C ≃ CmpT g) : Function.Injective fun c => (e c).1 := fun _ _ h => e.injective (Subtype.ext h)

theorem sep_iff (h : IsCmp g sR K e) (σ : Finset K.C) : K.Sep σ ↔ IsFam g (σ.image fun c => (e c).1) := by
  constructor
  · intro hs
    refine ⟨fun s hs' => ?_, fun s hs' t ht hne => ?_⟩
    · obtain ⟨c, _, rfl⟩ := mem_image.1 hs'
      exact (e c).2
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hs'
      obtain ⟨c', hc', rfl⟩ := mem_image.1 ht
      exact (h.sep c c').1 (hs c hc c' hc' fun h' => hne (by rw [h']))
  · intro hs c hc c' hc' hne
    exact (h.sep c c').2 (hs.2 _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hc') fun h' => hne (inj e h'))

theorem mks_eq (h : IsCmp g sR K e) (σ : Finset K.C) : (strOf e σ).mks = σ.biUnion K.mark := by
  show (σ.image fun c => (e c).1).biUnion Str.mks = _
  rw [image_biUnion]
  exact biUnion_congr rfl fun c _ => (h.mark c).symm

theorem bij (h : IsCmp g sR K e) (B : Finset (Fin 2)) : Set.BijOn (strOf e) (↑(K.fam B) : Set (Finset K.C)) {s : Str g.p | s.Valid g.N g.bx ∧ s.mks = B} := by
  have hb := (structBij M κ g).2.1
  have hf : ∀ σ, σ ∈ K.fam B ↔ K.Sep σ ∧ σ.biUnion K.mark = B := fun σ => by simp [Comps.fam]
  refine ⟨fun σ hσ => ?_, fun σ hσ σ' hσ' hh => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := (hf σ).1 (mem_coe.1 hσ)
    exact ⟨hb.mapsTo ((sep_iff h σ).1 h1), by rw [mks_eq h, h2]⟩
  · obtain ⟨h1, _⟩ := (hf σ).1 (mem_coe.1 hσ)
    obtain ⟨h1', _⟩ := (hf σ').1 (mem_coe.1 hσ')
    exact image_injective (inj e) (hb.injOn ((sep_iff h σ).1 h1) ((sep_iff h σ').1 h1') hh)
  · obtain ⟨τ, hτ, hτs⟩ := hb.surjOn hs.1
    have h1 : (univ.filter fun c => (e c).1 ∈ τ).image (fun c => (e c).1) = τ := by
      ext t
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc
      · intro ht
        have hτ' : IsFam g τ := hτ
        let c0 : CmpT g := ⟨t, hτ'.1 t ht⟩
        have h2 : (e (e.symm c0)).1 = t := by rw [e.apply_symm_apply]
        exact ⟨e.symm c0, by rw [h2]; exact ht, h2⟩
    refine ⟨univ.filter fun c => (e c).1 ∈ τ, mem_coe.2 ((hf _).2 ⟨?_, ?_⟩), ?_⟩
    · rw [sep_iff h, h1]; exact hτ
    · rw [← mks_eq h]
      show (Str.joinF ((univ.filter fun c => (e c).1 ∈ τ).image fun c => (e c).1)).mks = B
      rw [h1, hτs]; exact hs.2
    · show Str.joinF ((univ.filter fun c => (e c).1 ∈ τ).image fun c => (e c).1) = s
      rw [h1, hτs]

end SsP

theorem strSum : StrSum := by
  intro M κ _ g sR hB K e h
  refine ⟨fun B f => ?_, fun σ hσ => ?_⟩
  · rw [← finsum_mem_coe_finset]
    exact (finsum_mem_eq_of_bijOn (strOf e) (SsP.bij h B) fun σ _ => rfl).symm
  · have hF := (SsP.sep_iff h σ).1 hσ
    have hb := structBij M κ g
    obtain ⟨h1, h2, h3⟩ := hb.2.2 _ hF
    refine ⟨hb.2.1.mapsTo hF, SsP.mks_eq h σ, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · show (Str.joinF _).WW g = σ.biUnion K.W
      rw [h3, image_biUnion]
      exact biUnion_congr rfl fun c _ => (h.W c).symm
    · show (σ.image fun c => (e c).1).biUnion Str.fl = _
      rw [image_biUnion]
    · show ShipGas.lab ((Str.joinF _).RN g.N g.bx g.ρf) = σ.biUnion K.H
      rw [h2, image_biUnion, SsP.lab_biUnion]
      exact biUnion_congr rfl fun c _ => (h.H c).symm
    · show (Str.joinF _).R g.N g.bx i = _
      rw [h1 i hi, image_biUnion]
    · have h4 := (structStep M κ g _ hF i hi).1
      show hold (g.p i) ((Str.joinF _).R g.N g.bx (i + 1)) ((Str.joinF _).t i) = _
      rw [h4, image_biUnion]

/-- the components `cmpK` satisfy `IsCmp`. -/
theorem isCmp_cmpK {M κ : ℕ} [NeZero M] (g : Geom M κ) (O : OmS g) (sR : ℕ) (hB : GeomB g sR) : IsCmp g sR (cmpK g O sR hB) (Equiv.refl _) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

/-- **separated families of components are the families of Lemma 5.1.** -/
theorem sep_isFam {M κ : ℕ} [NeZero M] (g : Geom M κ) (O : OmS g) (sR : ℕ) (hB : GeomB g sR) (σ : Finset (cmpK g O sR hB).C) :
    (cmpK g O sR hB).Sep σ ↔ IsFam g (σ.image Subtype.val) := SsP.sep_iff (isCmp_cmpK g O sR hB) σ

/-- **the sum over the valid structures with the marks `B` is the sum over the families of components with these marks.** -/
theorem famSum {M κ : ℕ} [NeZero M] (g : Geom M κ) (O : OmS g) (sR : ℕ) (hB : GeomB g sR) (B : Finset (Fin 2)) (f : Str g.p → ℂ) :
    ∑ᶠ s ∈ {s : Str g.p | s.Valid g.N g.bx ∧ s.mks = B}, f s = ∑ σ ∈ (cmpK g O sR hB).fam B, f (Str.joinF (σ.image Subtype.val)) :=
  (strSum M κ g sR hB _ _ (isCmp_cmpK g O sR hB)).1 B f

/-- **the regions of a separated family are the unions.** -/
theorem famUn {M κ : ℕ} [NeZero M] (g : Geom M κ) (O : OmS g) (sR : ℕ) (hB : GeomB g sR) (σ : Finset (cmpK g O sR hB).C) (hσ : (cmpK g O sR hB).Sep σ) :
    let J := Str.joinF (σ.image Subtype.val)
    J.Valid g.N g.bx ∧ J.mks = σ.biUnion (cmpK g O sR hB).mark ∧ J.WW g = (cmpK g O sR hB).WW σ ∧ J.fl = σ.biUnion (fun c => c.1.fl) ∧
      ShipGas.lab (J.RN g.N g.bx g.ρf) = (cmpK g O sR hB).HH σ ∧ (∀ h, h ≤ g.N → J.R g.N g.bx h = σ.biUnion fun c => c.1.R g.N g.bx h) ∧
      ∀ h, h < g.N → hold (g.p h) (J.R g.N g.bx (h + 1)) (J.t h) = σ.biUnion fun c => hold (g.p h) (c.1.R g.N g.bx (h + 1)) (c.1.t h) :=
  (strSum M κ g sR hB _ _ (isCmp_cmpK g O sR hB)).2 σ hσ

end

end PaperLean

#print axioms PaperLean.strSum
#print axioms PaperLean.famSum
#print axioms PaperLean.famUn
