import PaperOnen
import PaperIter
import PaperGeoProof
import PaperFactProof

/-!
# The held variables of a family are the held variables of its components: `HelVar`
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace HvP

/-! ## functions on pairs of indices -/

section Flat

variable {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]

/-- a family of functions as one function on the pairs. -/
def flE : (∀ i, κ i → α) ≃ᵐ ((Σ i, κ i) → α) where
  toEquiv := ⟨fun q p => q p.1 p.2, fun f i k => f ⟨i, k⟩, fun _ => rfl, fun _ => rfl⟩
  measurable_toFun := measurable_pi_iff.2 fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => measurable_pi_apply (⟨i, k⟩ : Σ i, κ i)

theorem mp_flE : MeasurePreserving (flE (κ := κ) (α := α)) (Measure.pi fun i => Measure.pi fun _ : κ i => μ) (Measure.pi fun _ : (Σ i, κ i) => μ) := by
  refine ⟨(flE (κ := κ) (α := α)).measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have h1 : (flE (κ := κ) (α := α)) ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun k => s ⟨i, k⟩ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i k => h ⟨i, k⟩, fun h p => h p.1 p.2⟩
  rw [h1, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_sigma]

end Flat

/-! ## one kind of variables -/

section One

variable {ι γ : Type} [Fintype ι] [Fintype γ] {X : ι → Type} {Y : γ → ι → Type} [∀ h, Fintype (X h)] [∀ c h, Fintype (Y c h)] (e : ∀ h, (Σ c, Y c h) ≃ X h) {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]

/-- the indices of the components, regrouped. -/
def ixE : (Σ c, Σ h, Y c h) ≃ Σ h, X h where
  toFun p := ⟨p.2.1, e p.2.1 ⟨p.1, p.2.2⟩⟩
  invFun p := ⟨((e p.1).symm p.2).1, p.1, ((e p.1).symm p.2).2⟩
  left_inv p := by
    obtain ⟨c, h, y⟩ := p
    show (⟨((e h).symm (e h ⟨c, y⟩)).1, h, ((e h).symm (e h ⟨c, y⟩)).2⟩ : Σ c, Σ h, Y c h) = _
    rw [Equiv.symm_apply_apply]
  right_inv p := by
    obtain ⟨h, x⟩ := p
    show (⟨h, e h ((e h).symm x)⟩ : Σ h, X h) = _
    rw [Equiv.apply_symm_apply]

/-- restriction to the components. -/
def r1 (q : ∀ h, X h → α) (c : γ) (h : ι) (y : Y c h) : α := q h (e h ⟨c, y⟩)

theorem mp_r1 : MeasurePreserving (r1 (α := α) e) (Measure.pi fun h => Measure.pi fun _ : X h => μ) (Measure.pi fun c => Measure.pi fun h => Measure.pi fun _ : Y c h => μ) := by
  have h1 := mp_flE (κ := X) μ
  have h2 := (measurePreserving_piCongrLeft (fun _ : (Σ h, X h) => μ) (ixE e)).symm
  have h3 := (mp_flE (κ := fun c : γ => Σ h, Y c h) μ).symm
  have h4 := measurePreserving_pi (fun c : γ => Measure.pi fun _ : (Σ h, Y c h) => μ) (fun c => Measure.pi fun h => Measure.pi fun _ : Y c h => μ) (fun c => (mp_flE (κ := fun h => Y c h) μ).symm)
  exact h4.comp (h3.comp (h2.comp h1))

end One

/-! ## both kinds, with the integers -/

section Two

/-- `mp_piProd` as an equivalence. -/
def ppE {ι : Type} (A B : ι → Type) [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] : (∀ i, A i × B i) ≃ᵐ (∀ i, A i) × (∀ i, B i) where
  toEquiv := ⟨fun t => (fun i => (t i).1, fun i => (t i).2), fun q i => (q.1 i, q.2 i), fun _ => rfl, fun _ => rfl⟩
  measurable_toFun := (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

theorem mp_ppE {ι : Type} [Fintype ι] (A B : ι → Type) [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] (α : ∀ i, Measure (A i)) (β : ∀ i, Measure (B i)) [∀ i, SigmaFinite (α i)] [∀ i, SigmaFinite (β i)] :
    MeasurePreserving (ppE A B) (Measure.pi fun i => (α i).prod (β i)) ((Measure.pi α).prod (Measure.pi β)) := OsP.mp_piProd A B α β

variable {ι γ : Type} [Fintype ι] [Fintype γ] {X1 X2 : ι → Type} {Y1 Y2 : γ → ι → Type} [∀ h, Fintype (X1 h)] [∀ h, Fintype (X2 h)] [∀ c h, Fintype (Y1 c h)] [∀ c h, Fintype (Y2 c h)] (e1 : ∀ h, (Σ c, Y1 c h) ≃ X1 h) (e2 : ∀ h, (Σ c, Y2 c h) ≃ X2 h)
  {A1 A2 : Type} [MeasurableSpace A1] [MeasurableSpace A2] (μ1 : Measure A1) (μ2 : Measure A2) [SigmaFinite μ1] [SigmaFinite μ2] {L : γ → Type} [∀ c, MeasurableSpace (L c)] (ν : ∀ c, Measure (L c)) [∀ c, SigmaFinite (ν c)]

/-- the variables of the components from the variables of the family. -/
def rst (t : (∀ h, (X1 h → A1) × (X2 h → A2)) × ∀ c, L c) (c : γ) : (∀ h, (Y1 c h → A1) × (Y2 c h → A2)) × L c :=
  (fun h => (fun y => (t.1 h).1 (e1 h ⟨c, y⟩), fun y => (t.1 h).2 (e2 h ⟨c, y⟩)), t.2 c)

def rstE : ((∀ h, (X1 h → A1) × (X2 h → A2)) × ∀ c, L c) ≃ᵐ (∀ c, (∀ h, (Y1 c h → A1) × (Y2 c h → A2)) × L c) where
  toEquiv := ⟨rst e1 e2, fun w => (fun h => (fun x => ((w ((e1 h).symm x).1).1 h).1 ((e1 h).symm x).2, fun x => ((w ((e2 h).symm x).1).1 h).2 ((e2 h).symm x).2), fun c => (w c).2),
    fun t => by
      refine Prod.ext (funext fun h => Prod.ext (funext fun x => ?_) (funext fun x => ?_)) rfl
      · show (t.1 h).1 (e1 h ((e1 h).symm x)) = _; rw [Equiv.apply_symm_apply]
      · show (t.1 h).2 (e2 h ((e2 h).symm x)) = _; rw [Equiv.apply_symm_apply],
    fun w => by
      refine funext fun c => Prod.ext (funext fun h => Prod.ext (funext fun y => ?_) (funext fun y => ?_)) rfl
      · show (fun p : Σ c, Y1 c h => ((w p.1).1 h).1 p.2) ((e1 h).symm (e1 h ⟨c, y⟩)) = _; rw [Equiv.symm_apply_apply]
      · show (fun p : Σ c, Y2 c h => ((w p.1).1 h).2 p.2) ((e2 h).symm (e2 h ⟨c, y⟩)) = _; rw [Equiv.symm_apply_apply]⟩
  measurable_toFun := by
    refine measurable_pi_iff.2 fun c => Measurable.prodMk (measurable_pi_iff.2 fun h => Measurable.prodMk (measurable_pi_iff.2 fun y => ?_) (measurable_pi_iff.2 fun y => ?_)) ?_
    · exact (measurable_pi_apply (e1 h ⟨c, y⟩)).comp (measurable_fst.comp ((measurable_pi_apply h).comp measurable_fst))
    · exact (measurable_pi_apply (e2 h ⟨c, y⟩)).comp (measurable_snd.comp ((measurable_pi_apply h).comp measurable_fst))
    · exact (measurable_pi_apply c).comp measurable_snd
  measurable_invFun := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun h => Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun x => ?_)) (measurable_pi_iff.2 fun c => measurable_snd.comp (measurable_pi_apply c))
    · exact (measurable_pi_apply ((e1 h).symm x).2).comp (measurable_fst.comp ((measurable_pi_apply h).comp (measurable_fst.comp (measurable_pi_apply ((e1 h).symm x).1))))
    · exact (measurable_pi_apply ((e2 h).symm x).2).comp (measurable_snd.comp ((measurable_pi_apply h).comp (measurable_fst.comp (measurable_pi_apply ((e2 h).symm x).1))))

theorem mp_rst : MeasurePreserving (rstE (A1 := A1) (A2 := A2) (L := L) e1 e2) ((Measure.pi fun h => (Measure.pi fun _ : X1 h => μ1).prod (Measure.pi fun _ : X2 h => μ2)).prod (Measure.pi ν))
    (Measure.pi fun c => (Measure.pi fun h => (Measure.pi fun _ : Y1 c h => μ1).prod (Measure.pi fun _ : Y2 c h => μ2)).prod (ν c)) := by
  have s1 := mp_ppE (fun h => X1 h → A1) (fun h => X2 h → A2) (fun h => Measure.pi fun _ : X1 h => μ1) (fun h => Measure.pi fun _ : X2 h => μ2)
  have s2 := (mp_r1 e1 μ1).prod (mp_r1 e2 μ2)
  have s3 := (mp_ppE (fun c : γ => ∀ h, Y1 c h → A1) (fun c => ∀ h, Y2 c h → A2) (fun c => Measure.pi fun h => Measure.pi fun _ : Y1 c h => μ1) (fun c => Measure.pi fun h => Measure.pi fun _ : Y2 c h => μ2)).symm
  have s4 := measurePreserving_pi (fun c : γ => (Measure.pi fun h => Measure.pi fun _ : Y1 c h => μ1).prod (Measure.pi fun h => Measure.pi fun _ : Y2 c h => μ2)) (fun c => Measure.pi fun h => (Measure.pi fun _ : Y1 c h => μ1).prod (Measure.pi fun _ : Y2 c h => μ2))
    (fun c => (mp_ppE (fun h => Y1 c h → A1) (fun h => Y2 c h → A2) (fun h => Measure.pi fun _ : Y1 c h => μ1) (fun h => Measure.pi fun _ : Y2 c h => μ2)).symm)
  have s5 := (s4.comp (s3.comp (s2.comp s1))).prod (MeasurePreserving.id (Measure.pi ν))
  have s6 := (mp_ppE (fun c : γ => ∀ h, (Y1 c h → A1) × (Y2 c h → A2)) L (fun c => Measure.pi fun h => (Measure.pi fun _ : Y1 c h => μ1).prod (Measure.pi fun _ : Y2 c h => μ2)) ν).symm
  exact s6.comp s5

theorem rstE_1 (w : ∀ c, (∀ h, (Y1 c h → A1) × (Y2 c h → A2)) × L c) (c : γ) (h : ι) (y : Y1 c h) : (((rstE e1 e2).symm w).1 h).1 (e1 h ⟨c, y⟩) = ((w c).1 h).1 y := by
  have h1 := congrFun ((rstE e1 e2).apply_symm_apply w) c
  exact congrArg (fun t : (∀ h, (Y1 c h → A1) × (Y2 c h → A2)) × L c => (t.1 h).1 y) h1
theorem rstE_2 (w : ∀ c, (∀ h, (Y1 c h → A1) × (Y2 c h → A2)) × L c) (c : γ) (h : ι) (y : Y2 c h) : (((rstE e1 e2).symm w).1 h).2 (e2 h ⟨c, y⟩) = ((w c).1 h).2 y := by
  have h1 := congrFun ((rstE e1 e2).apply_symm_apply w) c
  exact congrArg (fun t : (∀ h, (Y1 c h → A1) × (Y2 c h → A2)) × L c => (t.1 h).2 y) h1
theorem rstE_3 (w : ∀ c, (∀ h, (Y1 c h → A1) × (Y2 c h → A2)) × L c) (c : γ) : ((rstE e1 e2).symm w).2 c = (w c).2 := rfl
theorem rstE_4 (w : ∀ c, (∀ h, (Y1 c h → A1) × (Y2 c h → A2)) × L c) (l : ∀ c, L c) : (rstE e1 e2).symm (fun c => ((w c).1, l c)) = (((rstE e1 e2).symm w).1, l) := rfl

end Two

/-- the product of counting measures on countable types is the counting measure. -/
theorem pi_cnt {ι : Type} [Fintype ι] {L : ι → Type} [∀ i, MeasurableSpace (L i)] [∀ i, Countable (L i)] [∀ i, MeasurableSingletonClass (L i)] : (Measure.pi fun i => (Measure.count : Measure (L i))) = Measure.count := by
  refine Measure.ext_of_singleton fun f => ?_
  rw [Measure.pi_singleton, Measure.count_singleton]
  exact prod_eq_one fun i _ => Measure.count_singleton _

/-! ## the held variables of a family -/

section Fam

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {n : ℕ} {σ : Fam g} (hN : g.N = n + 1) (hσ : IsFam g σ)

include hN hσ

theorem in_one {h : Fin (n + 1)} {x : Si (side M ((h : ℕ) + 1))} (hx : x ∈ HO σ h) : ∃ c : ↥σ, x ∈ HO {c.1} h := by
  rw [GeP.HO_union hσ (show (h : ℕ) < g.N by omega)] at hx
  obtain ⟨c, hc, h1⟩ := mem_biUnion.1 hx
  exact ⟨⟨c, hc⟩, h1⟩

theorem one_only {h : Fin (n + 1)} {x : Si (side M ((h : ℕ) + 1))} {c c' : ↥σ} (hx : x ∈ HO {c.1} h) (hx' : x ∈ HO {c'.1} h) : c = c' := by
  by_contra hn
  exact FsP.HO_disj hσ (show (h : ℕ) < g.N by omega) c.2 c'.2 (fun e => hn (Subtype.ext e)) hx hx'

/-- the held sites of a family are the pairs of a component and a held site of it. -/
def ex (h : Fin (n + 1)) : (Σ c : ↥σ, {x : Si (side M ((h : ℕ) + 1)) // x ∈ HO {c.1} h}) ≃ {x : Si (side M ((h : ℕ) + 1)) // x ∈ HO σ h} :=
  Equiv.ofBijective (fun p => ⟨p.2.1, FsP.HO1_sub hσ (show (h : ℕ) < g.N by omega) p.1 p.2.2⟩) ⟨by
    rintro ⟨c, x, hx⟩ ⟨c', x', hx'⟩ h1
    have h2 : x = x' := congrArg Subtype.val h1
    subst h2
    obtain rfl := one_only hN hσ hx hx'
    rfl, by
    rintro ⟨x, hx⟩
    obtain ⟨c, h1⟩ := in_one hN hσ hx
    exact ⟨⟨c, x, h1⟩, rfl⟩⟩

def eb (h : Fin (n + 1)) : (Σ c : ↥σ, {b : frB (side M h) // b.1.1 ∈ HO {c.1} h}) ≃ {b : frB (side M h) // b.1.1 ∈ HO σ h} :=
  Equiv.ofBijective (fun p => ⟨p.2.1, FsP.HO1_sub hσ (show (h : ℕ) < g.N by omega) p.1 p.2.2⟩) ⟨by
    rintro ⟨c, x, hx⟩ ⟨c', x', hx'⟩ h1
    have h2 : x = x' := congrArg Subtype.val h1
    subst h2
    obtain rfl := one_only hN hσ hx hx'
    rfl, by
    rintro ⟨x, hx⟩
    obtain ⟨c, h1⟩ := in_one hN hσ hx
    exact ⟨⟨c, x, h1⟩, rfl⟩⟩

end Fam

end HvP

/-- **the held variables of the components are the held variables of the family.** -/
theorem helVar : HelVar := by
  intro M κ _ g n hN σ hσ
  have hun : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi)⁻¹ • ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    have h : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  let F := HvP.rstE (A1 := ℂ) (A2 := ℝ) (L := fun c : ↥σ => {q : Pl (5 * side M n) // q ∈ Pfc n c.1} → ℤ) (HvP.ex hN hσ) (HvP.eb hN hσ)
  have hF := HvP.mp_rst (HvP.ex hN hσ) (HvP.eb hN hσ) (volume : Measure ℂ) (ENNReal.ofReal (2 * Real.pi)⁻¹ • ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)))
    (fun c : ↥σ => (Measure.pi fun _ : {q : Pl (5 * side M n) // q ∈ Pfc n c.1} => (Measure.count : Measure ℤ)))
  have hc : (Measure.pi fun c : ↥σ => (Measure.pi fun _ : {q : Pl (5 * side M n) // q ∈ Pfc n c.1} => (Measure.count : Measure ℤ))) = Measure.count := by
    simp only [HvP.pi_cnt]
  rw [hc] at hF
  refine ⟨F.symm, hF.symm F, fun w c => ?_, fun w l => ?_, fun w h => ?_⟩
  · exact HvP.rstE_3 (HvP.ex hN hσ) (HvP.eb hN hσ) w c
  · exact HvP.rstE_4 (HvP.ex hN hσ) (HvP.eb hN hσ) w l
  · have hh : (h : ℕ) < g.N := by omega
    have h1 : ∀ c : ↥σ, ∀ x (hx : x ∈ HO {c.1} h), ((F.symm w).1 h).1 ⟨x, FsP.HO1_sub hσ hh c hx⟩ = ((w c).1 h).1 ⟨x, hx⟩ := fun c x hx => HvP.rstE_1 (HvP.ex hN hσ) (HvP.eb hN hσ) w c h ⟨x, hx⟩
    have h2 : ∀ c : ↥σ, ∀ b (hx : b.1.1 ∈ HO {c.1} h), ((F.symm w).1 h).2 ⟨b, FsP.HO1_sub hσ hh c hx⟩ = ((w c).1 h).2 ⟨b, hx⟩ := fun c b hx => HvP.rstE_2 (HvP.ex hN hσ) (HvP.eb hN hσ) w c h ⟨b, hx⟩
    refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
    · by_cases hx : x ∈ HO σ h
      · obtain ⟨c, h3⟩ := HvP.in_one hN hσ hx
        rw [FsP.glu_fst hσ hh c h3]
        refine (dif_pos hx).trans ((h1 c x h3).trans ?_)
        symm
        show dite _ _ _ = _
        rw [dif_pos ⟨h.2, h3⟩]
      · refine (dif_neg hx).trans (sum_eq_zero fun c _ => dif_neg fun h' => hx (FsP.HO1_sub hσ hh c h'.2)).symm
    · by_cases hx : b.1.1 ∈ HO σ h
      · obtain ⟨c, h3⟩ := HvP.in_one hN hσ hx
        rw [FsP.glu_snd hσ hh c h3]
        refine (dif_pos hx).trans ((h2 c b h3).trans ?_)
        symm
        show dite _ _ _ = _
        rw [dif_pos ⟨h.2, h3⟩]
      · refine (dif_neg hx).trans (sum_eq_zero fun c _ => dif_neg fun h' => hx (FsP.HO1_sub hσ hh c h'.2)).symm

end

end PaperLean

#print axioms PaperLean.helVar
