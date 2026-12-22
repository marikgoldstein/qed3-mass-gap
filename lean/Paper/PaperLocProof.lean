import PaperHeldUse
import PaperStepC1Proof
import PaperRegAllG
import PaperPriA
import PaperGoodProof

/-!
# The bounds of the local terms of the unit lattice (T7, L15): `locHyp : RegAllN -> StartF -> LocHyp`

`LocHyp` (Paper/PaperExpG.lean) has three clauses: `IsAdm` for `admF`, `Local.Hyp` at the window `PL` with `C0 = 4 Ct`, `theta = tht`, `c0 = gamma/4000`, `kappa = 1`, and: nonvanishing factors imply `admF`.
 * `IsAdm`: `win` is the 4th clause of `admF`; `congr` by the locality of the conditions (`okw_near`, `okz_near`, `okw_held`); `mono` by `StartF` with the smaller family present, the others as switches that are off (A4); `empty` is empty. (Part A)
 * last clause: `heldRd` with the observables 1. (Part A)
 * `sumk`: one term of the first kind and at most one of the second kind at a cube. (Part M)
 * `value`: a cube outside all sets `W` is far from the removed cubes: `IndC1` at the height 0 (third clause), the critical configuration of the labels on the whole torus as a reference (`ref0`, `Nu.val`), and the remainder of order 3 of its energy (`tay_main`). (Parts E to I)
 * `mixed`: for a term of the first kind: near a region that is present everything varied is at distance `>= r` (first two bounds of `IndC1`); far from it, with a region among the differences, only the differences to the hole-free functions depend on the regions (third clause); far from it and without regions the whole term is bounded, and the numbers `a = K^2 Ct / tht` of the switches give `tht^|A|`.
   For a term of the second kind: `IndC3` (labels), `IndC3b` (regions), summed over the cubes `q1` over `q` and over the heights. (Parts B, C, D, I to M)
 * numbers: Part Q; order of the constants: Part R.
-/

section PartA

/-! # Part A: the held data of a subfamily; the clauses of `IsAdm`; the last clause of `LocHyp` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR}

/-! ## the conditions of the held data read the held labels -/

theorem cn_held [LamR] {h : ℕ} {σ : Fam g} (y : Yy (side M h)) {w w' : Wd M} (l : Lb (side M h) → ℝ)
    (H : ∀ x ∈ HO σ h, (w h).1 x = (w' h).1 x ∧ ∀ b : frB (side M h), b.1.1 = x → (w h).2 b = (w' h).2 b) : P.cn h σ y w l = P.cn h σ y w' l := by
  unfold RPar.cn Par.cnf
  refine Prod.ext (funext fun x => ?_) (congrArg (fib y.2) (congrArg lnk (funext fun b => ?_)))
  · by_cases hx : x ∈ HO σ h
    · simp only [if_pos hx]; exact (H x hx).1
    · simp only [if_neg hx]
  · by_cases hx : b.1.1 ∈ HO σ h
    · simp only [if_pos hx]; exact (H _ hx).2 b rfl
    · simp only [if_neg hx]

theorem okw_held [LamR] {σ : Fam g} {w w' : Wd M} : ∀ (m h : ℕ), h + m = g.N → HeldEq h σ w w' → ∀ y, P.OKw K σ w m h y → P.OKw K σ w' m h y
  | 0, _, _, _, _, _ => trivial
  | m + 1, h, hm, H, y, hO => by
    have e : P.cn h σ y w 0 = P.cn h σ y w' 0 := cn_held y 0 (H h le_rfl (by omega))
    unfold RPar.OKw at hO ⊢
    simp only [e] at hO
    exact ⟨hO.1, hO.2.1, hO.2.2.1, okw_held m (h + 1) (by omega) (fun i hi => H i (by omega)) _ hO.2.2.2⟩

theorem okw_empty [LamR] (w : Wd M) : ∀ (m h : ℕ), h + m = g.N → ∀ y, P.OKw K (∅ : Fam g) w m h y
  | 0, _, _, _ => trivial
  | m + 1, h, hm, y => by
    have hh : h < g.N := by omega
    have hHO : HO (∅ : Fam g) h = ∅ := by rw [GeP.HO_union (σ := (∅ : Fam g)) ⟨fun s hs => absurd hs (notMem_empty s), fun s hs => absurd hs (notMem_empty s)⟩ hh, biUnion_empty]
    unfold RPar.OKw
    refine ⟨fun x hx => absurd hx (by rw [hHO]; exact notMem_empty x), fun x hx => ?_, fun e he => ?_, okw_empty w m (h + 1) (by omega) _⟩
    · have h1 := ((famUnion M κ g (∅ : Fam g) ⟨fun s hs => absurd hs (notMem_empty s), fun s hs => absurd hs (notMem_empty s)⟩).2 h hh).2.2.2.2
      rw [h1, biUnion_empty] at hx
      exact absurd hx (notMem_empty x)
    · obtain ⟨z, hz⟩ := ste_ne e
      exact absurd (he hz) (by rw [hHO]; exact notMem_empty z)

/-! ## the conditions of the unit lattice near the regions -/

/-- the removed and failed cubes of a family, as sites of the unit lattice. -/
def R0 (σ : Fam g) : Finset (Si (side M 0)) := σ.biUnion fun c => ovR 0 c

theorem cdc_agr {i : ℕ} {t : ℝ} {Y Y' : Yy (side M i)} {e : EC (side M i)} (H : ∀ z ∈ crn e, agr Y Y' z) (h : P.cdc i t Y e) : P.cdc i t Y' e := by
  rcases e with x | b | q
  · have h1 := (H x (mem_singleton_self _)).1
    replace h : P.p.cndX i t Y x := h
    show P.p.cndX i t Y' x
    unfold Par.cndX at h ⊢
    rwa [h1] at h
  · have h1 := H b.1 (mem_insert_self _ _)
    have h2 := (H (b.1 + ev _ b.2) (mem_insert_of_mem (mem_singleton_self _))).1
    replace h : ‖covD (cl Y.2) Y.1 b‖ ≤ t := h
    show ‖covD (cl Y'.2) Y'.1 b‖ ≤ t
    have e1 : covD (cl Y.2) Y.1 b = covD (cl Y'.2) Y'.1 b := by
      show ((Y.2 b : Circle) : ℂ) * Y.1 (b.1 + ev _ b.2) - Y.1 b.1 = ((Y'.2 b : Circle) : ℂ) * Y'.1 (b.1 + ev _ b.2) - Y'.1 b.1
      rw [h2, h1.1, show Y.2 b = Y'.2 b from h1.2 b.2]
    rwa [e1] at h
  · have h0 := (H q.1 (by simp [crn])).2 q.2.1.1
    have h1 := (H q.1 (by simp [crn])).2 q.2.1.2
    have h2 := (H (q.1 + ev _ q.2.1.1) (by simp [crn])).2 q.2.1.2
    have h3 := (H (q.1 + ev _ q.2.1.2) (by simp [crn])).2 q.2.1.1
    replace h : |Complex.arg (plaqU (cl Y.2) q)| / P.p.eh i ≤ t := h
    show |Complex.arg (plaqU (cl Y'.2) q)| / P.p.eh i ≤ t
    have e1 : plaqU (cl Y.2) q = plaqU (cl Y'.2) q := by
      unfold plaqU cl
      simp only [h0, h1, h2, h3]
    rwa [e1] at h

/-- the conditions near the regions, element by element. -/
theorem okz_iff {σ : Fam g} {y : Yy (side M 0)} : P.OKz K σ y ↔ ∀ e : EC (side M 0), (∃ z ∈ crn e, z ∈ R0 σ) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e := by
  constructor
  · intro H e he hd
    obtain ⟨z, h1, h2⟩ := he
    rcases e with x | b | q
    · rw [mem_singleton.1 h1] at h2
      exact H.1 x h2 (disjoint_singleton_left.1 hd)
    · refine H.2.1 b ?_ (disjoint_left.1 hd (mem_insert_self _ _)) (disjoint_left.1 hd (mem_insert_of_mem (mem_singleton_self _)))
      rcases mem_insert.1 h1 with rfl | h1
      · exact Or.inl h2
      · rw [mem_singleton.1 h1] at h2; exact Or.inr h2
    · have hcr : ∀ i j : Fin 2, q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2 ∈ crn (Sum.inr (Sum.inr q) : EC (side M 0)) := fun i j => by
        fin_cases i <;> fin_cases j <;> simp [crn]
      refine H.2.2 q ?_ fun i j => disjoint_left.1 hd (hcr i j)
      rcases mem_insert.1 h1 with rfl | h1
      · exact ⟨0, 0, by simpa [R0] using h2⟩
      rcases mem_insert.1 h1 with rfl | h1
      · exact ⟨1, 0, by simpa [R0] using h2⟩
      rcases mem_insert.1 h1 with rfl | h1
      · exact ⟨0, 1, by simpa [R0] using h2⟩
      · rw [mem_singleton.1 h1] at h2
        exact ⟨1, 1, by simpa [R0] using h2⟩
  · intro key
    refine ⟨fun x hx hd => ?_, fun b hb h1 h2 => ?_, fun q ⟨i, j, hq⟩ hd => ?_⟩
    · exact key (Sum.inl x) ⟨x, mem_singleton_self _, hx⟩ (disjoint_singleton_left.2 hd)
    · refine key (Sum.inr (Sum.inl b)) ?_ (disjoint_left.2 fun z hz => ?_)
      · rcases hb with hb | hb
        · exact ⟨_, mem_insert_self _ _, hb⟩
        · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), hb⟩
      · rcases mem_insert.1 hz with rfl | h5
        · exact h1
        · rw [mem_singleton.1 h5]; exact h2
    · obtain ⟨d0, d1, d2, d3⟩ := WiP.crn4 (S := fun x => x ∉ dpS σ 0) hd
      have hcr : ∀ i j : Fin 2, q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2 ∈ crn (Sum.inr (Sum.inr q) : EC (side M 0)) := fun i j => by
        fin_cases i <;> fin_cases j <;> simp [crn]
      refine key (Sum.inr (Sum.inr q)) ⟨_, hcr i j, hq⟩ (disjoint_left.2 fun z hz => ?_)
      rcases mem_insert.1 hz with rfl | hz
      · exact d0
      rcases mem_insert.1 hz with rfl | hz
      · exact d1
      rcases mem_insert.1 hz with rfl | hz
      · exact d2
      · rw [mem_singleton.1 hz]; exact d3


theorem crn_four {m : ℕ} [NeZero m] {e : EC m} {z z' : Si m} (h : z ∈ crn e) (h' : z' ∈ crn e) : dT z z' ≤ 4 := by
  obtain ⟨p, hp⟩ := FsP.crn_near e
  exact (MiP.dT_tri z p z').trans (add_le_add (hp z h) ((MiP.dT_comm p z').trans_le (hp z' h')))

/-! ## families and subfamilies -/

section Fam

variable {σ σ' : Finset (P.cmp n sR hB).C}

theorem sep_mono (h : (P.cmp n sR hB).Sep σ) (hs : σ' ⊆ σ) : (P.cmp n sR hB).Sep σ' := fun c hc c' hc' hn => h c (hs hc) c' (hs hc') hn

theorem mem_famS {c : Str g.p} : c ∈ famS P n σ ↔ ∃ c' ∈ σ, c'.1 = c := by unfold famS; exact mem_image
theorem famS_union : famS P n (σ ∪ σ') = famS P n σ ∪ famS P n σ' := by
  ext c
  rw [mem_union, mem_famS, mem_famS, mem_famS]
  constructor
  · rintro ⟨c', h, rfl⟩
    exact (mem_union.1 h).imp (fun h => ⟨c', h, rfl⟩) fun h => ⟨c', h, rfl⟩
  · rintro (⟨c', h, rfl⟩ | ⟨c', h, rfl⟩)
    · exact ⟨c', mem_union_left _ h, rfl⟩
    · exact ⟨c', mem_union_right _ h, rfl⟩
theorem famS_empty : famS P n (∅ : Finset (P.cmp n sR hB).C) = ∅ := image_empty _
theorem famS_dis (h : Disjoint σ σ') : Disjoint (famS P n σ) (famS P n σ') := disjoint_left.2 fun c hc hc' => by
  obtain ⟨c₁, h1, rfl⟩ := mem_image.1 hc
  obtain ⟨c₂, h2, h3⟩ := mem_image.1 hc'
  exact disjoint_left.1 h h1 (by rwa [← Subtype.ext h3])

theorem mem_R0 {z : Si (side M 0)} : z ∈ R0 (famS P n σ) ↔ ∃ c ∈ σ, (z : Si M) ∈ c.1.RN g.N g.bx g.ρf := by
  unfold R0
  rw [mem_biUnion]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨c', hc', rfl⟩ := mem_famS.1 hc
    exact ⟨c', hc', (FsP.mem_ovR0 _ _).1 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c.1, mem_famS.2 ⟨c, hc, rfl⟩, (FsP.mem_ovR0 _ _).2 h⟩

theorem mem_HH' (u : A0Var M) : u ∈ (P.cmp n sR hB).HH σ ↔ (own u : Si (side M 0)) ∈ R0 (famS P n σ) := (IsP.mem_HH u).trans mem_R0.symm

/-- the held labels of a family at the held sites of one component. -/
theorem heldF_one (hσ : (P.cmp n sR hB).Sep σ) (w : ∀ c, (P.cmp n sR hB).Om c) {c : (P.cmp n sR hB).C} (hc : c ∈ σ) {h : ℕ} (hh : h < g.N) {x : Si (side M (h + 1))} (hx : x ∈ HO (g := g) {c.1} h) :
    (heldF P n σ w h).1 x = (gluc n c.1 (w c).1 h).1 x ∧ ∀ b : frB (side M h), b.1.1 = x → (heldF P n σ w h).2 b = (gluc n c.1 (w c).1 h).2 b := by
  constructor
  · show ∑ c' ∈ σ, (gluc n c'.1 (w c').1 h).1 x = _
    refine sum_eq_single_of_mem c hc fun c' hc' hn => ?_
    exact dif_neg fun e => IsP.HO_dis hσ hh hc' hc hn e.2 hx
  · intro b hb
    show ∑ c' ∈ σ, (gluc n c'.1 (w c').1 h).2 b = _
    refine sum_eq_single_of_mem c hc fun c' hc' hn => ?_
    exact dif_neg fun e => IsP.HO_dis hσ hh hc' hc hn e.2 (by rw [hb]; exact hx)

theorem heldF_sub (hσ : (P.cmp n sR hB).Sep σ) (hs : σ' ⊆ σ) {w w' : ∀ c, (P.cmp n sR hB).Om c} (hw : ∀ c ∈ σ', w c = w' c) : HeldEq 0 (famS P n σ') (heldF P n σ w) (heldF P n σ' w') := by
  intro i _ hi x hx
  rw [IsP.HO_S (sep_mono hσ hs) hi] at hx
  obtain ⟨c, hc, hx⟩ := mem_biUnion.1 hx
  obtain ⟨a1, a2⟩ := heldF_one hσ w (hs hc) hi hx
  obtain ⟨b1, b2⟩ := heldF_one (sep_mono hσ hs) w' hc hi hx
  rw [hw c hc] at a1 a2
  exact ⟨a1.trans b1.symm, fun b hb => (a2 b hb).trans (b2 b hb).symm⟩

/-- two configurations of labels agree at a site. -/
theorem conf_agr {e ρ : ℝ} {z z' : A0Var M → ℝ} {q : Si (side M 0)} (h : ∀ u : A0Var M, own u = q → z u = z' u) : agr (conf e ρ z : Yy (side M 0)) (conf e ρ z') q :=
  ⟨by show ((ρ + z (Sum.inl q) : ℝ) : ℂ) = ((ρ + z' (Sum.inl q) : ℝ) : ℂ); rw [h (Sum.inl q) rfl], fun μ => by
    show Circle.exp (e * z (Sum.inr (q, μ))) = Circle.exp (e * z' (Sum.inr (q, μ))); rw [h (Sum.inr (q, μ)) rfl]⟩

/-- the labels of two families over the cubes near the smaller one. -/
theorem labF_near (hσ : (P.cmp n sR hB).Sep σ) (hs : σ' ⊆ σ) {x x' : A0Var M → ℝ} {w w' : ∀ c, (P.cmp n sR hB).Om c} (hw : ∀ c ∈ σ', w c = w' c) (hx : ∀ u ∈ lab ((P.cmp n sR hB).WW σ') \ (P.cmp n sR hB).HH σ', x u = x' u)
    {u : A0Var M} (hu : own u ∈ (P.cmp n sR hB).WW σ') : labF P n σ x w u = labF P n σ' x' w' u := by
  obtain ⟨c, hc, h1⟩ := (IsP.mem_WW _).1 hu
  rw [← IsP.zcl_eq hσ x w (hs hc) h1, ← IsP.zcl_eq (sep_mono hσ hs) x' w' hc h1]
  unfold IsP.zcl
  rw [hw c hc]
  by_cases h2 : u ∈ lab (c.1.RN g.N g.bx g.ρf)
  · rw [dif_pos h2, dif_pos h2]
  · rw [dif_neg h2, dif_neg h2]
    split_ifs with h3
    · refine hx u (mem_sdiff.2 ⟨(IsP.mem_lab _ u).2 hu, fun h4 => h2 ?_⟩)
      obtain ⟨c', hc', h5⟩ := (IsP.mem_HH u).1 h4
      rw [IsP.W_one (sep_mono hσ hs) hc hc' h1 (IsP.Rc_sub c' h5)]
      exact (IsP.mem_lab _ u).2 h5
    · rfl

/-- sites near the removed cubes lie in the sets `𝒲`. -/
theorem near_W {r : ℕ} (hr : r ≤ g.ρw) {q z : Si (side M 0)} (hz : z ∈ R0 (famS P n σ)) (hd : dT q z ≤ r) : (q : Si M) ∈ (P.cmp n sR hB).WW σ := by
  obtain ⟨c, hc, h1⟩ := mem_R0.1 hz
  exact (IsP.mem_WW _).2 ⟨c, hc, (SbP.mem_enl _ _ _).2 ⟨z, h1, hd.trans hr⟩⟩

theorem RR_R0 (hσ : (P.cmp n sR hB).Sep σ) {z : Si (side M 0)} (hz : z ∈ RR (famS P n σ) 0) : z ∈ R0 (famS P n σ) := by
  rw [IsP.RR_S hσ (Nat.zero_le _)] at hz
  obtain ⟨c, hc, h1⟩ := mem_biUnion.1 hz
  exact mem_R0.2 ⟨c, hc, IsP.RR0_sub c h1⟩

/-- the deep sites of a family near one of its components are the deep sites of that component. -/
theorem dp_sub [LamR] (hN : 0 < g.N) (hw : g.ρw = 4 * g.r) (hσ : (P.cmp n sR hB).Sep σ) (hs : σ' ⊆ σ) {e : EC (side M 0)} (he : ∃ z ∈ crn e, z ∈ R0 (famS P n σ')) (hd : Disjoint (crn e) (dpS (famS P n σ') 0)) : Disjoint (crn e) (dpS (famS P n σ) 0) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  have e1 : ∀ S : Fam g, dpS S 0 = deepS S 0 := fun S => if_pos hN
  rw [e1] at hz'
  obtain ⟨c, hc, h1⟩ := (FsP.Dps_fam (IsP.isF hσ) hN z).1 hz'
  obtain ⟨c', hc', rfl⟩ := mem_famS.1 hc
  obtain ⟨z', h2, h3⟩ := he
  obtain ⟨c'', hc'', h4⟩ := mem_R0.1 h3
  by_cases h5 : c' = c''
  · subst h5
    refine disjoint_left.1 hd hz ?_
    rw [e1]
    exact (FsP.Dps_fam (IsP.isF (sep_mono hσ hs)) hN z).2 ⟨c'.1, mem_famS.2 ⟨c', hc'', rfl⟩, h1⟩
  · refine FsP.crn_one (IsP.isF hσ) hw hc (mem_famS.2 ⟨c'', hs hc'', rfl⟩) (fun h => h5 (Subtype.ext h)) hz h2 ?_ ((FsP.mem_ovR0 _ _).2 h4)
    exact C1P.RR_ovR c'.1 (Nat.zero_le _) (FsP.Dps_sub c'.1 hN h1)


/-! ## `IsAdm` -/

/-- the claim of `StartF` for given parameters. -/
def StP [LamR] (A : RBase) (K cR Ct : ℝ) (P : RPar g) : Prop := ∀ (K₁ J : Fam g), IsFam g (K₁ ∪ J) → Disjoint K₁ J → ∀ (w : Wd M) (z : A0Var M → ℝ),
  (∀ u, u ∉ (K₁ ∪ J).biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ P.PL Ct) → P.OKw K (K₁ ∪ J) w g.N 0 (conf (P.p.eh 0) P.rho z) → P.OKz K (K₁ ∪ J) (conf (P.p.eh 0) P.rho z) →
    (P.Adm K cR 1 0 (SysPt _) (K₁ ∪ J) ∅ w (fun _ _ => conf (P.p.eh 0) P.rho z) ∧ P.RefU K 0 (K₁ ∪ J) (conf (P.p.eh 0) P.rho z)) ∧
    ∀ Z : Finset (Cube M), (∀ c ∈ K₁ ∪ J, Disjoint Z (c.WW g)) → ∀ (a : ↥Z → ℝ) (ha : ∀ q, 1 ≤ a q) (hr : 0 ≤ A.γ / 3), (∀ (q : ↥Z) u, own u = q.1 → a q * |z u| ≤ (Real.sqrt (P.p.eh 0))⁻¹) →
      P.Adm K cR 1 0 (swL 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a (A.γ / 3) (fun q => ovC_ne q.1) ha hr).swi K₁ J w
        fun b k => conf (P.p.eh 0) P.rho fun u => if (∃ c : ↥J, k c = false ∧ u ∈ lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ own u = q.1 then 0 else z u

theorem startF_eq [LamR] : StartF = TPre fun A K cR Ct _ _ => fun {_ _} _ {_} P => StP A K cR Ct P := rfl

/-- the geometry at the unit lattice, the start. -/
structure Bs [LamR] (P : RPar g) (A : RBase) (K cR Ct : ℝ) (k : MinC) (gM cs : ℝ) : Prop where
  N0 : 0 < g.N
  G : AdS.Gd P k gM cs
  rw4 : g.ρw = 4 * g.r
  r0 : P.rh 0 = g.r
  st : StP A K cR Ct P
  PL0 : 0 ≤ P.PL Ct

variable [LamR]
variable {A : RBase} {cR Ct : ℝ} {k : MinC} {gM cs : ℝ}

/-- the conditions of a family for other labels far away. -/
theorem okw_near (B : Bs P A K cR Ct k gM cs) {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ) {w : Wd M} {y y' : Yy (side M 0)} (H : ∀ q : Si (side M 0), (q : Si M) ∈ (P.cmp n sR hB).WW σ → agr y y' q)
    (h : P.OKw K (famS P n σ) w g.N 0 y) : P.OKw K (famS P n σ) w g.N 0 y' := by
  refine AdS.OKw_loc B.G K (famS P n σ) w g.N 0 (Nat.zero_add _) y y' (fun q ⟨z, hz, hd⟩ => H q ?_) h
  exact near_W (by rw [B.rw4, ← B.r0]) (RR_R0 hσ hz) hd

theorem okz_near (B : Bs P A K cR Ct k gM cs) {σ σ' : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ) (hs : σ' ⊆ σ) {y y' : Yy (side M 0)} (H : ∀ q : Si (side M 0), (q : Si M) ∈ (P.cmp n sR hB).WW σ' → agr y y' q)
    (h : P.OKz K (famS P n σ) y) : P.OKz K (famS P n σ') y' := by
  rw [okz_iff] at h ⊢
  intro e he hd
  obtain ⟨z, h1, h2⟩ := he
  refine cdc_agr (fun z' hz' => H z' ?_) (h e ⟨z, h1, ?_⟩ (dp_sub B.N0 B.rw4 hσ hs ⟨z, h1, h2⟩ hd))
  · exact near_W (by rw [B.rw4]; have := g.r_pos; omega) h2 (crn_four hz' h1)
  · obtain ⟨c, hc, h3⟩ := mem_R0.1 h2
    exact mem_R0.2 ⟨c, hs hc, h3⟩

theorem agr_symm {m : ℕ} {y y' : Yy m} {q : Si m} (h : agr y y' q) : agr y' y q := ⟨h.1.symm, fun μ => (h.2 μ).symm⟩

theorem lab_far (σ : Finset (P.cmp n sR hB).C) {u : A0Var M} : u ∉ (famS P n σ).biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) ↔ u ∉ (P.cmp n sR hB).HH σ := by
  refine not_congr ?_
  rw [IsP.mem_HH, mem_biUnion]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨c', hc', rfl⟩ := mem_famS.1 hc
    exact ⟨c', hc', (IsP.mem_lab _ u).1 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c.1, mem_famS.2 ⟨c, hc, rfl⟩, (IsP.mem_lab _ u).2 h⟩

theorem admF_mono (B : Bs P A K cR Ct k gM cs) (hγ : 0 < A.γ) {σ σ' : Finset (P.cmp n sR hB).C} (hs : σ' ⊆ σ) {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c} (h : admF P n K (P.PL Ct) σ x w) : admF P n K (P.PL Ct) σ' x w := by
  obtain ⟨hσ, h1, h2, h3⟩ := h
  have hσ' := sep_mono hσ hs
  -- the labels off the sets `𝒲` are put to 0
  set x₀ : A0Var M → ℝ := onC ((P.cmp n sR hB).WW σ) x with hx₀
  have hag : ∀ q : Si (side M 0), (q : Si M) ∈ (P.cmp n sR hB).WW σ → agr (cfgF P n σ x w) (cfgF P n σ x₀ w) q := fun q hq => conf_agr fun u hu =>
    labF_near hσ Subset.rfl (fun _ _ => rfl) (fun v hv => (if_pos ((IsP.mem_lab _ v).1 (mem_sdiff.1 hv).1)).symm) (show own u ∈ _ from hu ▸ hq)
  have hU : famS P n σ' ∪ famS P n (σ \ σ') = famS P n σ := by rw [← famS_union, union_sdiff_of_subset hs]
  have hz : ∀ u, u ∉ (famS P n σ' ∪ famS P n (σ \ σ')).biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) → |labF P n σ x₀ w u| ≤ P.PL Ct := fun u hu => by
    rw [hU, lab_far] at hu
    rw [IsP.labF_out _ _ hu, hx₀]
    unfold onC
    split_ifs with h4
    · exact h3 u (mem_sdiff.2 ⟨(IsP.mem_lab _ u).2 h4, hu⟩)
    · rw [abs_zero]; exact B.PL0
  have H := (B.st (famS P n σ') (famS P n (σ \ σ')) (by rw [hU]; exact IsP.isF hσ) (famS_dis disjoint_sdiff) (heldF P n σ w) (labF P n σ x₀ w) hz (by rw [hU]; exact okw_near B hσ hag h1) (by rw [hU]; exact okz_near B hσ Subset.rfl hag h2)).2
    ∅ (fun c _ => disjoint_empty_left _) (fun _ => 1) (fun _ => le_rfl) (by positivity) (fun q => absurd q.2 (notMem_empty _))
  have h4 := H.A4 (fun _ => true) fun _ => false
  rw [TyR.stK_off] at h4
  have h5 : P.OKw K (famS P n σ') (heldF P n σ' w) g.N 0 (cfgF P n σ' x w) := by
    refine okw_near B hσ' (fun q hq => conf_agr fun u hu => ?_) (okw_held g.N 0 (Nat.zero_add _) (heldF_sub hσ hs fun _ _ => rfl) _ h4)
    have hu' : own u ∈ (P.cmp n sR hB).WW σ' := hu ▸ hq
    rw [if_neg]
    · refine labF_near hσ hs (fun _ _ => rfl) (fun v hv => if_pos ?_) hu'
      obtain ⟨c, hc, h6⟩ := (IsP.mem_WW _).1 ((IsP.mem_lab _ v).1 (mem_sdiff.1 hv).1)
      exact (IsP.mem_WW _).2 ⟨c, hs hc, h6⟩
    · rintro (⟨c, -, h6⟩ | ⟨q, -, -⟩)
      · obtain ⟨c', hc', h7⟩ := mem_famS.1 c.2
        obtain ⟨c'', hc'', h8⟩ := (IsP.mem_WW _).1 hu'
        rw [← h7] at h6
        have h9 := IsP.W_one hσ (mem_sdiff.1 hc').1 (hs hc'') (IsP.Rc_sub c' ((IsP.mem_lab _ u).1 h6)) h8
        subst h9
        exact (mem_sdiff.1 hc').2 hc''
      · exact absurd q.2 (notMem_empty _)
  refine ⟨hσ', h5, okz_near B hσ hs (fun q hq => conf_agr fun u hu => labF_near hσ hs (fun _ _ => rfl) (fun _ _ => rfl) (show own u ∈ _ from hu ▸ hq)) h2, fun u hu => h3 u ?_⟩
  obtain ⟨h6, h7⟩ := mem_sdiff.1 hu
  obtain ⟨c, hc, h8⟩ := (IsP.mem_WW _).1 ((IsP.mem_lab _ u).1 h6)
  refine mem_sdiff.2 ⟨(IsP.mem_lab _ u).2 ((IsP.mem_WW _).2 ⟨c, hs hc, h8⟩), fun h9 => h7 ?_⟩
  obtain ⟨c', hc', h10⟩ := (IsP.mem_HH u).1 h9
  have h11 := IsP.W_one hσ hc' (hs hc) (IsP.Rc_sub c' h10) h8
  subst h11
  exact (IsP.mem_HH u).2 ⟨c', hc, h10⟩

theorem isAdm (B : Bs P A K cR Ct k gM cs) (hγ : 0 < A.γ) : IsAdm (P.cmp n sR hB) (P.PL Ct) (admF P n K (P.PL Ct)) where
  win := fun σ x w h => h.2.2.2
  congr := fun σ x x' w w' hx hw h => by
    obtain ⟨hσ, h1, h2, h3⟩ := h
    have hag : ∀ q : Si (side M 0), (q : Si M) ∈ (P.cmp n sR hB).WW σ → agr (cfgF P n σ x w) (cfgF P n σ x' w') q := fun q hq => conf_agr fun u hu =>
      labF_near hσ Subset.rfl hw hx (show own u ∈ _ from hu ▸ hq)
    exact ⟨hσ, okw_near B hσ hag (okw_held g.N 0 (Nat.zero_add _) (heldF_sub hσ Subset.rfl hw) _ h1), okz_near B hσ Subset.rfl hag h2, fun u hu => by rw [← hx u hu]; exact h3 u hu⟩
  mono := fun σ σ' x w hs h => admF_mono B hγ hs h
  empty := fun x w => by
    refine ⟨fun c hc => absurd hc (notMem_empty c), ?_, ?_, fun u hu => ?_⟩
    · rw [famS_empty]; exact okw_empty _ g.N 0 (Nat.zero_add _) _
    · rw [okz_iff, famS_empty]
      rintro e ⟨z, -, h⟩ -
      unfold R0 at h
      rw [biUnion_empty] at h
      exact absurd h (notMem_empty z)
    · obtain ⟨c, hc, -⟩ := (IsP.mem_WW _).1 ((IsP.mem_lab _ u).1 (mem_sdiff.1 hu).1)
      exact absurd hc (notMem_empty c)


/-! ## the last clause: nonvanishing factors imply admissible data -/

variable {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

theorem Rgc_one {c : Str g.p} {y : Yy (side M 0)} {w : HV n c} (h : P.Rgc n c y w K X ≠ 0) : P.Rgc n c y w K (fun _ _ => 1) ≠ 0 := by
  unfold RPar.Rgc at h ⊢
  have h1 := right_ne_zero_of_mul h
  refine mul_ne_zero ?_ h1
  rw [prod_const_one]
  exact one_ne_zero

theorem chU_le {Pw : ℝ} {z : A0Var M → ℝ} {u : A0Var M} (h : chU Pw z u ≠ 0) : |z u| ≤ Pw := by
  unfold chU at h
  by_contra h2
  exact h (if_neg h2)

theorem adm_last (B : Bs P A K cR Ct k gM cs) (hQ : IsP.Nums P K) (hs0 : P.s 0 + 6 ≤ g.ρw) (hN : g.N = n + 1) (hPL : P.Pw ≤ P.PL Ct)
    (hH : ∀ X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ, (∀ i, Measurable (X i)) →
      (∀ σ : Fam g, IsFam g σ → ∀ (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1),
        (∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e) →
        (∀ c : ↥σ, P.Rgc n c.1 y (w c) K X ≠ 0) → P.OKw K σ (glu n σ w) g.N 0 y ∧ P.OKz K σ y) ∧
      ∀ c : Str g.p, IsComp g c → ((∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F') →
          ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X) ∧
        Measurable fun z : Yy (side M 0) × HV n c => P.Rgc n c z.1 z.2 K X)
    {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ) {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c} (hΦ : ∀ c ∈ σ, PhiF P n K P.Pw X c x (w c) ≠ 0) : admF P n K (P.PL Ct) σ x w := by
  obtain ⟨h1, h2⟩ := hH (fun _ _ => 1) fun _ => measurable_const
  have hS := IsP.isF hσ
  -- the region factors with the observables 1
  have hR : ∀ c ∈ σ, P.Rgc n c.1 (cfgF P n σ x w) (w c).1 K (fun _ _ => 1) ≠ 0 := fun c hc => by
    have h3 := hΦ c hc
    rw [IsP.Phi_eq] at h3
    have h4 := Rgc_one (left_ne_zero_of_mul h3)
    rwa [IsP.Rgc_z hσ x w (fun c hc => (h2 c hc).1 fun _ _ _ _ => rfl) hQ.s_le hc] at h4
  -- the windows
  have hwin : ∀ u ∈ lab ((P.cmp n sR hB).WW σ) \ (P.cmp n sR hB).HH σ, |x u| ≤ P.Pw := fun u hu => by
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hu
    obtain ⟨c, hc, h5⟩ := (IsP.mem_WW _).1 ((IsP.mem_lab _ u).1 h3)
    have h6 := hΦ c hc
    rw [IsP.Phi_eq] at h6
    have h7 := right_ne_zero_of_mul h6
    have h8 : IsP.phR P n sR hB c (IsP.zcl c x (w c)) ≠ 0 := fun h => h7 (by rw [h, Complex.ofReal_zero])
    unfold IsP.phR at h8
    have h9 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h8)))
    have h10 := chU_le (prod_ne_zero_iff.1 h9 u (mem_sdiff.2 ⟨(IsP.mem_lab _ u).2 h5, fun h => h4 ((IsP.mem_HH u).2 ⟨c, hc, mem_union_right _ (SbP.sub_enl _ _ (mem_image_of_mem _ h))⟩)⟩))
    rwa [IsP.zcl_eq hσ x w hc h5, IsP.labF_out x w h4] at h10
  -- the held variables as a family over the structures
  let v : ∀ c : ↥σ, HV n c.1.1 := fun c => (w c.1).1
  have hgl : glu n (famS P n σ) (IsP.eV σ v) = heldF P n σ w := IsP.glu_eV v w fun c => rfl
  have hR' : ∀ c : ↥(famS P n σ), P.Rgc n c.1 (cfgF P n σ x w) (IsP.eV σ v c) K (fun _ _ => 1) ≠ 0 := fun c => by
    obtain ⟨c', rfl⟩ := (IsP.eS σ).surjective c
    rw [IsP.eV_apply]
    exact hR c'.1 c'.2
  have key := h1 (famS P n σ) hS (cfgF P n σ x w) (IsP.eV σ v) (fun e he hd => ?_) hR'
  · rw [hgl] at key
    exact ⟨hσ, key.1, key.2, fun u hu => (hwin u hu).trans hPL⟩
  · by_cases hc : ∃ c ∈ famS P n σ, ¬ Disjoint (crn e) (ovR 0 c)
    · obtain ⟨c, hc, h3⟩ := hc
      have h4 := hR' ⟨c, hc⟩
      rw [Rgc_eq] at h4
      have h5 := right_ne_zero_of_mul h4
      have h6 : P.uC c (cfgF P n σ x w) K ≠ 0 := fun h7 => h5 (by rw [h7, mul_zero, Complex.ofReal_zero])
      unfold RPar.uC at h6
      have h8 := (ite_ne_right_iff.1 h6).1
      refine h8 e (disjoint_left.2 fun q hq hq' => disjoint_left.1 hd hq ?_) h3
      have h9 : dpS (famS P n σ) 0 = deepS (famS P n σ) 0 := if_pos B.N0
      rw [h9]
      exact (FsP.Dps_fam hS B.N0 q).2 ⟨c, hc, hq'⟩
    · push Not at hc
      let z' : A0Var M → ℝ := fun u => if (own u : Si (side M 0)) ∈ crn e then labF P n σ x w u else 0
      have hz' : ∀ u : A0Var M, |z' u| ≤ P.Pw := fun u => by
        show |if (own u : Si (side M 0)) ∈ crn e then labF P n σ x w u else 0| ≤ _
        split_ifs with h3
        · obtain ⟨z, h4, c, h5, y, h6, h7⟩ := he
          have h8 : u ∉ (P.cmp n sR hB).HH σ := fun h9 => by
            obtain ⟨c', hc', h10⟩ := mem_R0.1 ((mem_HH' u).1 h9)
            exact disjoint_left.1 (hc c'.1 (mem_famS.2 ⟨c', hc', rfl⟩)) h3 ((FsP.mem_ovR0 _ _).2 h10)
          rw [IsP.labF_out x w h8]
          refine hwin u (mem_sdiff.2 ⟨(IsP.mem_lab _ u).2 ?_, h8⟩)
          refine near_W hs0 (mem_biUnion.2 ⟨c, h5, h6⟩) ?_
          refine (MiP.dT_tri (own u : Si (side M 0)) z y).trans ?_
          have h12 := crn_four h3 h4
          omega
        · rw [abs_zero]; linarith [hQ.Pw_one]
      refine cdc_agr (Y := conf (P.p.eh 0) P.rho z') (fun q hq => conf_agr fun u hu => if_pos (hu ▸ hq)) ?_
      refine FsP.small_cdc hQ.e_pos hQ.Pw_one hQ.Pw_le hQ.sm hQ.sq z' (fun q => ?_) e fun q hq => ⟨hz' _, fun μ => hz' _⟩
      have h3 := (abs_le.1 (hz' (Sum.inl q))).1
      linarith [hQ.Pw_r]

end Fam

end LhP

end

end PaperLean

end PartA

section PartB

/-! # Part B: networks on the finest lattice and on the unit lattice -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

section net

variable {M N : ℕ} [NeZero M] {I : Type}

/-- joined by a set of edges. -/
def Jn {Q : Type} (E : Finset (Q × Q)) : Q → Q → Prop := Relation.ReflTransGen fun s t => (s, t) ∈ E ∨ (t, s) ∈ E

theorem Jn.mono {Q : Type} {E E' : Finset (Q × Q)} (h : E ⊆ E') {a b : Q} (H : Jn E a b) : Jn E' a b := reach_mono h H

theorem up_ex [LamR] (q : Cube M) : ∃ x : Si (side M N), up M N x = q := by
  have h := PrP.card_up (M := M) ({q} : Finset (Si M)) N
  have h1 : (univ.filter fun y : Si (side M N) => up M N y ∈ ({q} : Finset (Si M))).Nonempty := by
    rw [← card_pos, h, card_singleton]; positivity
  obtain ⟨x, hx⟩ := h1
  exact ⟨x, mem_singleton.1 (mem_filter.1 hx).2⟩

/-- **from a tour of the finest lattice to a graph of the unit lattice.** -/
theorem tour_graph {pl : I → Finset (Si (side M N))} {tg : I → Finset (Cube M)} {D : ℕ} (ht : ∀ i, ∀ z ∈ pl i, ∃ p ∈ tg i, dT (up M N z) p ≤ D) {x y : Si (side M N)} {S : Finset I} {L : ℕ} (h : NeP.Tour dT pl x S L y) :
    ∃ (f : I → Cube M) (E : Finset (Cube M × Cube M)), (∀ i ∈ S, f i ∈ tg i ∧ Jn E (up M N x) (f i)) ∧ 5 ^ N * ∑ e ∈ E, dT e.1 e.2 ≤ L + S.card * (5 ^ N * (1 + D)) := by
  induction h with
  | nil h => exact ⟨fun _ => fun _ => 0, ∅, fun i hi => absurd hi (notMem_empty i), by simp⟩
  | @cons q z y i S L L' h1 h2 h3 h4 ih =>
    obtain ⟨f, E, hf, hE⟩ := ih
    obtain ⟨p, hp, hd⟩ := ht i z h2
    refine ⟨Function.update f i p, insert (up M N q, up M N z) (insert (up M N z, p) E), fun j hj => ?_, ?_⟩
    · have s1 : Jn (insert (up M N q, up M N z) (insert (up M N z, p) E)) (up M N q) (up M N z) := Relation.ReflTransGen.single (Or.inl (mem_insert_self _ _))
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact ⟨hp, s1.trans (Relation.ReflTransGen.single (Or.inl (mem_insert_of_mem (mem_insert_self _ _))))⟩
      · rw [Function.update_of_ne hji]
        obtain ⟨a1, a2⟩ := hf j ((mem_insert.1 hj).resolve_left hji)
        exact ⟨a1, s1.trans (a2.mono ((subset_insert _ _).trans (subset_insert _ _)))⟩
    · have e1 : ∀ (e : Cube M × Cube M) (F : Finset (Cube M × Cube M)), ∑ e' ∈ insert e F, dT e'.1 e'.2 ≤ dT e.1 e.2 + ∑ e' ∈ F, dT e'.1 e'.2 := fun e F => by
        by_cases he : e ∈ F
        · rw [insert_eq_of_mem he]; exact Nat.le_add_left _ _
        · rw [sum_insert he]
      have e2 := (e1 (up M N q, up M N z) (insert (up M N z, p) E)).trans (Nat.add_le_add_left (e1 (up M N z, p) E) _)
      have e3 := GeP.dT_unit N q z
      have e4 := Nat.mul_le_mul_left (5 ^ N) e2
      have e5 := Nat.mul_le_mul_left (5 ^ N) hd
      rw [card_insert_of_notMem h1]
      have e6 : 5 ^ N * (dT (up M N q) (up M N z) + (dT (up M N z) p + ∑ e' ∈ E, dT e'.1 e'.2)) = 5 ^ N * dT (up M N q) (up M N z) + (5 ^ N * dT (up M N z) p + 5 ^ N * ∑ e' ∈ E, dT e'.1 e'.2) := by ring
      have e7 : (S.card + 1) * (5 ^ N * (1 + D)) = S.card * (5 ^ N * (1 + D)) + (5 ^ N + 5 ^ N * D) := by ring
      refine e4.trans ?_
      show 5 ^ N * (dT (up M N q) (up M N z) + (dT (up M N z) p + ∑ e' ∈ E, dT e'.1 e'.2)) ≤ _
      rw [e6, e7]
      omega

/-- a tour through places that are far from each other. -/
theorem tour_far {pl : I → Finset (Si (side M N))} {R : ℕ} (hR : ∀ i j, i ≠ j → ∀ z ∈ pl i, ∀ z' ∈ pl j, R ≤ dT z z') {x y : Si (side M N)} {S : Finset I} {L : ℕ} (h : NeP.Tour dT pl x S L y) :
    (∀ i, i ∉ S → x ∈ pl i → S.card * R ≤ L) ∧ (S.card - 1) * R ≤ L := by
  induction h with
  | nil h => simp
  | @cons q z y i S L L' h1 h2 h3 h4 ih =>
    have a1 := ih.1 i h1 h2
    rw [card_insert_of_notMem h1, Nat.add_sub_cancel]
    refine ⟨fun j hj hq => ?_, by omega⟩
    have hji : j ≠ i := fun e => hj (e ▸ mem_insert_self _ _)
    have a2 := hR j i hji q hq z h2
    have e1 : (S.card + 1) * R = S.card * R + R := by ring
    omega

theorem dT_scale {x x' : Si (side M N)} {r : ℕ} (h : r < dT (up M N x) (up M N x')) : 5 ^ N * r ≤ dT x x' := by
  have h1 := GeP.dT_unit N x x'
  have h2 : 5 ^ N * (r + 1) ≤ 5 ^ N * dT (up M N x) (up M N x') := Nat.mul_le_mul_left (5 ^ N) h
  have h3 : 5 ^ N * (r + 1) = 5 ^ N * r + 5 ^ N := by ring
  omega

end net

/-! ## the network of the statement -/

section len

variable {M N : ℕ} [NeZero M]

theorem netLen_le {q : Cube M} {Q : Finset (Cube M)} {E : Finset (Cube M × Cube M)} (h : ∀ z ∈ Q, Jn E q z) : netLen {q} Q ≤ ∑ e ∈ E, dT e.1 e.2 :=
  Nat.sInf_le ⟨E, rfl, fun z hz => ⟨q, mem_singleton_self q, by
    have h1 := h z hz
    clear hz
    unfold Jn at h1
    induction h1 with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (hs.imp (fun h => h) fun h => Or.inl h)⟩⟩

/-- **the network of the statement against the two networks of the systems.** `A` : cubes; `J` : sets `W c` around sets `Rm c`. -/
theorem netLen_two {ι C : Type} {pA : ι → Finset (Si (side M N))} {cA : ι → Cube M} (hA : ∀ i, ∀ z ∈ pA i, up M N z = cA i) (hA' : ∀ i, (pA i).Nonempty)
    {pJ : C → Finset (Si (side M N))} {Rm : C → Finset (Cube M)} {D : ℕ} (hJ : ∀ c, ∀ z ∈ pJ c, ∃ p ∈ Rm c, dT (up M N z) p ≤ D) (hJ' : ∀ c, (pJ c).Nonempty) (x : Si (side M N)) (S : Finset ι) (T : Finset C) :
    ∃ f : C → Cube M, (∀ c ∈ T, f c ∈ Rm c) ∧ 5 ^ N * netLen {up M N x} (S.image cA ∪ T.image f) ≤ 2 * netp dT pA x S + S.card * 5 ^ N + (2 * netp dT pJ x T + T.card * (5 ^ N * (1 + D))) := by
  have hC := MiP.cubesT (n := side M N)
  obtain ⟨f₁, E₁, a1, a2⟩ := tour_graph (tg := fun i => {cA i}) (D := 0) (fun i z hz => ⟨cA i, mem_singleton_self _, by rw [hA i z hz, MiP.dT_self]⟩) (NeP.netp_tour hC hA' x S)
  obtain ⟨f, E, b1, b2⟩ := tour_graph hJ (NeP.netp_tour hC hJ' x T)
  refine ⟨f, fun c hc => (b1 c hc).1, ?_⟩
  have h1 : netLen {up M N x} (S.image cA ∪ T.image f) ≤ ∑ e ∈ E₁ ∪ E, dT e.1 e.2 := netLen_le fun z hz => by
    rcases mem_union.1 hz with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      have := a1 i hi
      rw [mem_singleton.1 this.1] at this
      exact this.2.mono subset_union_left
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
      exact (b1 c hc).2.mono subset_union_right
  have h2 : ∑ e ∈ E₁ ∪ E, dT e.1 e.2 ≤ ∑ e ∈ E₁, dT e.1 e.2 + ∑ e ∈ E, dT e.1 e.2 := by
    have := sum_union_inter (s₁ := E₁) (s₂ := E) (f := fun e : Cube M × Cube M => dT e.1 e.2)
    omega
  have h3 := Nat.mul_le_mul_left (5 ^ N) (h1.trans h2)
  rw [mul_add] at h3
  have h4 : S.card * (5 ^ N * (1 + 0)) = S.card * 5 ^ N := by ring
  rw [h4] at a2
  omega

end len

end LhP

end

end PaperLean

end PartB

section PartC

/-! # Part C: the mixed difference of a function with a norm -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

theorem csd {α : Type} (inst : DecidableEq α) {S T : Finset α} (h : S ⊆ T) : (@SDiff.sdiff _ (@Finset.instSDiff α inst) T S).card = T.card - S.card := @card_sdiff_of_subset α S T inst h

/-- the mixed difference of a function of two families of switches. -/
def mxd {α β : Type} (A : Finset α) (J : Finset β) (Φ : Finset α → Finset β → ℝ) : ℝ :=
  ∑ K' ∈ J.powerset, ∑ A' ∈ A.powerset, (-1) ^ ((J \ K').card + (A \ A').card) * Φ A' K'

section alg

variable {α β : Type} {A : Finset α} {J : Finset β}

theorem mxd_congr {Φ Ψ : Finset α → Finset β → ℝ} (h : ∀ A' ⊆ A, ∀ K' ⊆ J, Φ A' K' = Ψ A' K') : mxd A J Φ = mxd A J Ψ :=
  sum_congr rfl fun K' hK => sum_congr rfl fun A' hA => by rw [h A' (mem_powerset.1 hA) K' (mem_powerset.1 hK)]

theorem mxd_add (Φ Ψ : Finset α → Finset β → ℝ) : mxd A J (fun a k => Φ a k + Ψ a k) = mxd A J Φ + mxd A J Ψ := by
  unfold mxd
  simp only [mul_add, sum_add_distrib]

theorem mxd_const_mul (c : ℝ) (Φ : Finset α → Finset β → ℝ) : mxd A J (fun a k => c * Φ a k) = c * mxd A J Φ := by
  unfold mxd
  rw [mul_sum]
  refine sum_congr rfl fun K' _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun A' _ => by ring

theorem mxd_zero : mxd A J (fun _ _ => 0) = 0 := by unfold mxd; simp

theorem mxd_sum {ι : Type} (s : Finset ι) (Φ : ι → Finset α → Finset β → ℝ) : mxd A J (fun a k => ∑ i ∈ s, Φ i a k) = ∑ i ∈ s, mxd A J (Φ i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact mxd_zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [mxd_add, ih]

/-- the alternating sum of 1 over the subsets of a nonempty set. -/
theorem alt_one {γ : Type} {T : Finset γ} (hT : T.Nonempty) : ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T \ S).card = 0 := by
  have h := sum_powerset_neg_one_pow_card_of_nonempty hT
  have h1 : ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card = 0 := by exact_mod_cast h
  rw [← h1]
  refine sum_bij' (fun S _ => T \ S) (fun S _ => T \ S) (fun S _ => mem_powerset.2 sdiff_subset) (fun S _ => mem_powerset.2 sdiff_subset)
    (fun S hS => Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)) (fun S hS => Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)) fun S _ => rfl

theorem mxd_noJ (hJ : J.Nonempty) (Φ : Finset α → ℝ) : mxd A J (fun a _ => Φ a) = 0 := by
  unfold mxd
  rw [sum_comm]
  refine sum_eq_zero fun A' _ => ?_
  have : ∀ K' ∈ J.powerset, (-1 : ℝ) ^ ((J \ K').card + (A \ A').card) * Φ A' = (-1) ^ (J \ K').card * ((-1) ^ (A \ A').card * Φ A') := fun K' _ => by rw [pow_add]; ring
  rw [sum_congr rfl this, ← sum_mul, alt_one hJ, zero_mul]

theorem mxd_noA (hA : A.Nonempty) (Φ : Finset β → ℝ) : mxd A J (fun _ k => Φ k) = 0 := by
  unfold mxd
  refine sum_eq_zero fun K' _ => ?_
  have : ∀ A' ∈ A.powerset, (-1 : ℝ) ^ ((J \ K').card + (A \ A').card) * Φ K' = (-1) ^ (A \ A').card * ((-1) ^ (J \ K').card * Φ K') := fun A' _ => by rw [pow_add]; ring
  rw [sum_congr rfl this, ← sum_mul, alt_one hA, zero_mul]

end alg

section nb

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

/-- the switches of a set of cubes, of a family of components. -/
def bA (A : Finset (Cube M)) (A' : Finset (Cube M)) : ↥A → Bool := fun q => decide (q.1 ∈ A')
def kJ (J K' : Finset (P.cmp n sR hB).C) : ↥(famS P n J) → Bool := fun c => decide (∃ c' ∈ K', c'.1 = c.1)

variable {A : Finset (Cube M)} {J : Finset (P.cmp n sR hB).C}

theorem card_A {A' : Finset (Cube M)} (h : A' ⊆ A) : ((univ : Finset ↥A).filter fun q => q.1 ∈ A').card = A'.card := by
  refine (card_bij' (fun q _ => q.1) (fun q hq => ⟨q, h hq⟩) (fun q hq => (mem_filter.1 hq).2) (fun q hq => mem_filter.2 ⟨mem_univ _, hq⟩) (fun _ _ => rfl) fun _ _ => rfl)

theorem card_J {K' : Finset (P.cmp n sR hB).C} (h : K' ⊆ J) : ((univ : Finset ↥(famS P n J)).filter fun c => ∃ c' ∈ K', c'.1 = c.1).card = K'.card := by
  refine (card_bij (fun (c' : (P.cmp n sR hB).C) (hc : c' ∈ K') => (⟨c'.1, mem_famS.2 ⟨c', h hc, rfl⟩⟩ : ↥(famS P n J))) (fun c hc => mem_filter.2 ⟨mem_univ _, c, hc, rfl⟩) (fun c _ c' _ e => Subtype.ext (show c.1 = c'.1 from congrArg (fun z : ↥(famS P n J) => z.1) e)) fun c hc => ?_).symm
  obtain ⟨c', hc', e⟩ := (mem_filter.1 hc).2
  exact ⟨c', hc', Subtype.ext e⟩

/-- the set of switches of a pair. -/
def emb2 (A : Finset (Cube M)) (J K' : Finset (P.cmp n sR hB).C) (A' : Finset (Cube M)) : Finset (↥A ⊕ ↥(famS P n J)) :=
  ((univ : Finset ↥A).filter fun q => q.1 ∈ A').disjSum ((univ : Finset ↥(famS P n J)).filter fun c => ∃ c' ∈ K', c'.1 = c.1)

theorem emb2_l {K' : Finset (P.cmp n sR hB).C} {A' : Finset (Cube M)} (q : ↥A) : Sum.inl q ∈ emb2 A J K' A' ↔ q.1 ∈ A' := by unfold emb2; simp
theorem emb2_r {K' : Finset (P.cmp n sR hB).C} {A' : Finset (Cube M)} (c : ↥(famS P n J)) : Sum.inr c ∈ emb2 A J K' A' ↔ ∃ c' ∈ K', c'.1 = c.1 := by unfold emb2; simp

theorem emb2_card {K' : Finset (P.cmp n sR hB).C} {A' : Finset (Cube M)} (hK : K' ⊆ J) (hA : A' ⊆ A) : (emb2 A J K' A').card = A'.card + K'.card := by
  unfold emb2
  rw [card_disjSum, card_A hA, card_J hK]

theorem mxd_all (G : Finset (↥A ⊕ ↥(famS P n J)) → ℝ) :
    ∑ S ∈ (univ : Finset (↥A ⊕ ↥(famS P n J))).powerset, (-1 : ℝ) ^ ((univ : Finset (↥A ⊕ ↥(famS P n J))).card - S.card) * G S = mxd A J fun A' K' => G (emb2 A J K' A') := by
  unfold mxd
  refine Eq.trans ?_ (sum_product' J.powerset A.powerset _)
  symm
  refine sum_bij (fun p _ => emb2 A J p.1 p.2) (fun p _ => mem_powerset.2 (subset_univ _)) (fun p hp p' hp' e => ?_) (fun S _ => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨h1', h2'⟩ := mem_product.1 hp'
    rw [mem_powerset] at h1 h2 h1' h2'
    refine Prod.ext (Finset.ext fun c => ?_) (Finset.ext fun q => ?_)
    · have key : ∀ (K K' : Finset (P.cmp n sR hB).C) (B B' : Finset (Cube M)), K ⊆ J → emb2 A J K B = emb2 A J K' B' → c ∈ K → c ∈ K' := fun K K' B B' hK e hc => by
        have h3 : Sum.inr (⟨c.1, mem_famS.2 ⟨c, hK hc, rfl⟩⟩ : ↥(famS P n J)) ∈ emb2 A J K' B' := by rw [← e]; exact (emb2_r _).2 ⟨c, hc, rfl⟩
        obtain ⟨c', hc', e'⟩ := (emb2_r _).1 h3
        rwa [← Subtype.ext e']
      exact ⟨key _ _ _ _ h1 e, key _ _ _ _ h1' e.symm⟩
    · have key : ∀ (K K' : Finset (P.cmp n sR hB).C) (B B' : Finset (Cube M)), B ⊆ A → emb2 A J K B = emb2 A J K' B' → q ∈ B → q ∈ B' := fun K K' B B' hK e hc => by
        have h3 : Sum.inl (⟨q, hK hc⟩ : ↥A) ∈ emb2 A J K' B' := by rw [← e]; exact (emb2_l _).2 hc
        exact (emb2_l _).1 h3
      exact ⟨key _ _ _ _ h2 e, key _ _ _ _ h2' e.symm⟩
  · refine ⟨(J.filter fun c => ∃ h : c.1 ∈ famS P n J, Sum.inr ⟨c.1, h⟩ ∈ S, A.filter fun q => ∃ h : q ∈ A, Sum.inl ⟨q, h⟩ ∈ S), mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), mem_powerset.2 (filter_subset _ _)⟩, Finset.ext fun z => ?_⟩
    rcases z with q | c
    · rw [emb2_l, mem_filter]
      exact ⟨fun h => h.2.2, fun h => ⟨q.2, q.2, h⟩⟩
    · rw [emb2_r]
      constructor
      · rintro ⟨c', h, e⟩
        obtain ⟨-, h1, h2⟩ := mem_filter.1 h
        have : (⟨c'.1, h1⟩ : ↥(famS P n J)) = c := Subtype.ext e
        rwa [this] at h2
      · intro h
        obtain ⟨c', hc', e⟩ := mem_famS.1 c.2
        refine ⟨c', mem_filter.2 ⟨hc', by rw [e]; exact c.2, ?_⟩, e⟩
        have : ∀ h1, (⟨c'.1, h1⟩ : ↥(famS P n J)) = c := fun _ => Subtype.ext e
        rw [this]; exact h
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_powerset] at h1 h2
    have e1 : (univ : Finset (↥A ⊕ ↥(famS P n J))).card = A.card + J.card := by
      have h3 := emb2_card (A := A) (J := J) (Subset.refl J) (Subset.refl A)
      rw [← h3]
      refine congrArg card (Finset.ext fun z => ⟨fun _ => ?_, fun _ => mem_univ _⟩)
      rcases z with q | c
      · exact (emb2_l q).2 q.2
      · exact (emb2_r c).2 (by obtain ⟨c', hc', e⟩ := mem_famS.1 c.2; exact ⟨c', hc', e⟩)
    rw [emb2_card h1 h2, e1, csd _ h1, csd _ h2]
    have h3 := card_le_card h1
    have h4 := card_le_card h2
    congr 2
    omega

/-- **mixed differences of a function with a norm.** -/
theorem mxd_NB {sA : Wts (Si (side M g.N)) ↥A} {i : ℕ} {r : ℝ} {hr : 0 ≤ r} {x : Si (side M g.N)} {Φ : (↥A → Bool) → (↥(famS P n J) → Bool) → ℝ} {B : ℝ}
    (H : (sysJ i sA.swi (famS P n J) r hr).NB x (fun ω => ((Φ (fun q => (ordO ω q : Bool)) (kapO ω) : ℝ) : ℂ)) B) :
    |mxd A J fun A' K' => Φ (bA A A') (kJ J K')| * (sA.wt x univ * (regW i (famS P n J) r hr).wt x univ) ≤ 2 ^ (A.card + J.card) * B := by
  let ω₀ : (sysJ i sA.swi (famS P n J) r hr).Om := pairO (s := sA.swi) (s' := (regW i (famS P n J) r hr).swi) (fun _ => (false : Bool)) fun _ => (false : Bool)
  let ω₁ : (sysJ i sA.swi (famS P n J) r hr).Om := pairO (s := sA.swi) (s' := (regW i (famS P n J) r hr).swi) (fun _ => (true : Bool)) fun _ => (true : Bool)
  have h := H.mixed (univ : Finset (↥A ⊕ ↥(famS P n J))) ω₀ ω₁
  let G : Finset (↥A ⊕ ↥(famS P n J)) → ℝ := fun S => Φ (fun q => decide (Sum.inl q ∈ S)) fun c => decide (Sum.inr c ∈ S)
  have e1 : ∀ (S : Finset (↥A ⊕ ↥(famS P n J))) (ω : (sysJ i sA.swi (famS P n J) r hr).Om), (∀ j : ↥A ⊕ ↥(famS P n J), j ∈ S → ω j = ω₁ j) → (∀ j : ↥A ⊕ ↥(famS P n J), j ∉ S → ω j = ω₀ j) →
      ((Φ (fun q => (ordO ω q : Bool)) (kapO ω) : ℝ) : ℂ) = ((G S : ℝ) : ℂ) := fun S ω h1 h2 => by
    refine congrArg (fun t : ℝ => (t : ℂ)) (congrArg₂ Φ (funext fun q => ?_) (funext fun c => ?_))
    · by_cases h : Sum.inl q ∈ S
      · exact (h1 _ h).trans (decide_eq_true h).symm
      · exact (h2 _ h).trans (decide_eq_false h).symm
    · by_cases h : Sum.inr c ∈ S
      · exact (h1 _ h).trans (decide_eq_true h).symm
      · exact (h2 _ h).trans (decide_eq_false h).symm
  have e2 : (mxd A J fun A' K' => Φ (bA A A') (kJ J K')) = mxd A J fun A' K' => G (emb2 A J K' A') := by
    refine congrArg (mxd A J) (funext fun A' => funext fun K' => congrArg₂ Φ (funext fun q => ?_) (funext fun c => ?_))
    · exact decide_eq_decide.2 (emb2_l q).symm
    · exact decide_eq_decide.2 (emb2_r c).symm
  have e3 : (univ : Finset (↥A ⊕ ↥(famS P n J))).card = A.card + J.card := by
    rw [card_univ, Fintype.card_sum, Fintype.card_coe]
    congr 1
    have := card_J (P := P) (n := n) (sR := sR) (hB := hB) (J := J) (Subset.refl J)
    rw [← this, ← card_univ]
    exact congrArg card (Finset.ext fun c => ⟨fun _ => mem_filter.2 ⟨mem_univ _, by obtain ⟨c', hc', e⟩ := mem_famS.1 c.2; exact ⟨c', hc', e⟩⟩, fun _ => mem_univ _⟩)
  have e4 : (sysJ i sA.swi (famS P n J) r hr).wt x (univ : Finset (↥A ⊕ ↥(famS P n J))) = sA.wt x univ * (regW i (famS P n J) r hr).wt x univ := by
    have h1 : lft (univ : Finset (↥A ⊕ ↥(famS P n J))) = univ := Finset.ext fun q => ⟨fun _ => mem_univ _, fun _ => NeP.mem_lft.2 (mem_univ _)⟩
    have h2 : rgt (univ : Finset (↥A ⊕ ↥(famS P n J))) = univ := Finset.ext fun q => ⟨fun _ => mem_univ _, fun _ => NeP.mem_rgt.2 (mem_univ _)⟩
    exact congrArg₂ (fun a b : ℝ => a * b) (congrArg (sA.wt x) h1) (congrArg ((regW i (famS P n J) r hr).wt x) h2)
  rw [e2, ← mxd_all]
  rw [e4] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (congrArg (fun m : ℕ => (2 : ℝ) ^ m * B) e3)))
  congr 1
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  exact congrArg _ (e1 S _ (fun j hj => if_pos hj) fun j hj => if_neg hj).symm

end nb

end LhP

end

end PaperLean

end PartC

section PartD

/-! # Part D: the terms as functions of the switches -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

/-- the labels with the switches: `z` where everything is present. -/
def zS (J : Fam g) (A : Finset (Cube M)) (z : A0Var M → ℝ) (b : ↥A → Bool) (k : ↥J → Bool) : A0Var M → ℝ :=
  fun u => if (∃ c : ↥J, k c = false ∧ u ∈ lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥A, b q = false ∧ own u = q.1 then 0 else z u
def yS (P : RPar g) (J : Fam g) (A : Finset (Cube M)) (z : A0Var M → ℝ) (b : ↥A → Bool) (k : ↥J → Bool) : Yy (side M 0) := conf (P.p.eh 0) P.rho (zS J A z b k)

/-- the retained labels with the switches of the cubes. -/
def xS (H : Finset (A0Var M)) (A : Finset (Cube M)) (x : A0Var M → ℝ) (b : ↥A → Bool) : A0Var M → ℝ :=
  fun u => if u ∈ H ∨ ∃ q : ↥A, b q = false ∧ own u = q.1 then 0 else x u

variable {K₁ J K' : Finset (P.cmp n sR hB).C} {A A' : Finset (Cube M)}

theorem stK_eq [LamR] (hK : K' ⊆ J) : famS P n (K₁ ∪ K') = stK (famS P n K₁) (famS P n J) (kJ J K') := by
  ext c
  rw [AdS.mem_stK, mem_famS]
  constructor
  · rintro ⟨c', h, rfl⟩
    rcases mem_union.1 h with h | h
    · exact Or.inl (mem_famS.2 ⟨c', h, rfl⟩)
    · exact Or.inr ⟨⟨c'.1, mem_famS.2 ⟨c', hK h, rfl⟩⟩, decide_eq_true ⟨c', h, rfl⟩, rfl⟩
  · rintro (h | ⟨c', h, rfl⟩)
    · obtain ⟨c', h1, rfl⟩ := mem_famS.1 h
      exact ⟨c', mem_union_left _ h1, rfl⟩
    · obtain ⟨c'', h1, h2⟩ := of_decide_eq_true h
      exact ⟨c'', mem_union_right _ h1, h2⟩

/-- the set of the statement: the labels that are put to 0. -/
def offS (J K' : Finset (P.cmp n sR hB).C) (A A' : Finset (Cube M)) (q : Cube M) : Prop := (∃ c ∈ J, c ∉ K' ∧ q ∈ c.1.RN g.N g.bx g.ρf) ∨ (q ∈ A ∧ q ∉ A')

variable (hσ : (P.cmp n sR hB).Sep (K₁ ∪ J)) (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J)))
include hσ hdis hAd

/-- the labels of the family `K₁ ∪ K'` in terms of the switches. -/
theorem labF_sw (hK : K' ⊆ J) {x x' : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c} (hx : ∀ u, x' u = if offS J K' A A' (own u) then 0 else x u) :
    labF P n (K₁ ∪ K') x' w = zS (famS P n J) A (labF P n (K₁ ∪ J) x w) (bA A A') (kJ J K') := by
  have hs : K₁ ∪ K' ⊆ K₁ ∪ J := union_subset_union_right hK
  have hσ' := sep_mono hσ hs
  funext u
  unfold zS
  have hc1 : (∃ c : ↥(famS P n J), kJ J K' c = false ∧ u ∈ lab (c.1.RN g.N g.bx g.ρf)) ↔ ∃ c ∈ J, c ∉ K' ∧ own u ∈ c.1.RN g.N g.bx g.ρf := by
    constructor
    · rintro ⟨c, h1, h2⟩
      obtain ⟨c', h3, h4⟩ := mem_famS.1 c.2
      refine ⟨c', h3, fun h => of_decide_eq_false h1 ⟨c', h, h4⟩, ?_⟩
      rw [h4]; exact (IsP.mem_lab _ u).1 h2
    · rintro ⟨c, h1, h2, h3⟩
      exact ⟨⟨c.1, mem_famS.2 ⟨c, h1, rfl⟩⟩, decide_eq_false fun ⟨c', h4, h5⟩ => h2 (by rwa [← Subtype.ext h5]), (IsP.mem_lab _ u).2 h3⟩
  have hc2 : (∃ q : ↥A, bA A A' q = false ∧ own u = q.1) ↔ own u ∈ A ∧ own u ∉ A' := by
    constructor
    · rintro ⟨q, h1, h2⟩
      rw [h2]; exact ⟨q.2, of_decide_eq_false h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨own u, h1⟩, decide_eq_false h2, rfl⟩
  refine Eq.trans ?_ (if_congr (or_congr hc1 hc2) rfl rfl).symm
  have hof : (if offS J K' A A' (own u) then 0 else labF P n (K₁ ∪ J) x w u) = if (∃ c ∈ J, c ∉ K' ∧ own u ∈ c.1.RN g.N g.bx g.ρf) ∨ (own u ∈ A ∧ own u ∉ A') then 0 else labF P n (K₁ ∪ J) x w u := if_congr Iff.rfl rfl rfl
  refine Eq.trans ?_ hof
  by_cases h : u ∈ (P.cmp n sR hB).HH (K₁ ∪ K')
  · obtain ⟨c, hc, h1⟩ := (IsP.mem_HH u).1 h
    have h2 : u ∈ lab (c.1.RN g.N g.bx g.ρf) := (IsP.mem_lab _ u).2 h1
    have h3 : own u ∈ c.1.WW g := IsP.Rc_sub c h1
    rw [IsP.labF_in hσ' x' w hc h2, if_neg, IsP.labF_in hσ x w (hs hc) h2]
    rintro (⟨c', h4, h5, h6⟩ | ⟨h4, -⟩)
    · have h7 := IsP.W_one hσ (hs hc) (mem_union_right _ h4) h3 (IsP.Rc_sub c' h6)
      subst h7
      rcases mem_union.1 hc with h8 | h8
      · exact disjoint_left.1 hdis h8 h4
      · exact h5 h8
    · exact disjoint_left.1 hAd h4 ((IsP.mem_WW _).2 ⟨c, hs hc, h3⟩)
  · rw [IsP.labF_out x' w h, hx]
    by_cases h1 : offS J K' A A' (own u)
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      refine (IsP.labF_out x w fun h2 => ?_).symm
      obtain ⟨c, hc, h3⟩ := (IsP.mem_HH u).1 h2
      rcases mem_union.1 hc with h4 | h4
      · exact h ((IsP.mem_HH u).2 ⟨c, mem_union_left _ h4, h3⟩)
      · by_cases h5 : c ∈ K'
        · exact h ((IsP.mem_HH u).2 ⟨c, mem_union_right _ h5, h3⟩)
        · exact h1 (Or.inl ⟨c, h4, h5, h3⟩)

theorem xS_eq (hK : K' ⊆ J) {x x' : A0Var M → ℝ} (hx : ∀ u, x' u = if offS J K' A A' (own u) then 0 else x u) (u : A0Var M) :
    (if u ∈ (P.cmp n sR hB).HH (K₁ ∪ K') then 0 else x' u) = xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x (bA A A') u := by
  unfold xS
  have hc2 : (∃ q : ↥A, bA A A' q = false ∧ own u = q.1) ↔ own u ∈ A ∧ own u ∉ A' := by
    constructor
    · rintro ⟨q, h1, h2⟩
      rw [h2]; exact ⟨q.2, of_decide_eq_false h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨own u, h1⟩, decide_eq_false h2, rfl⟩
  refine Eq.trans ?_ (if_congr (or_congr Iff.rfl hc2) rfl rfl).symm
  by_cases h : u ∈ (P.cmp n sR hB).HH (K₁ ∪ J)
  · rw [if_pos (Or.inl h)]
    split_ifs with h1
    · rfl
    · rw [hx, if_pos]
      obtain ⟨c, hc, h3⟩ := (IsP.mem_HH u).1 h
      rcases mem_union.1 hc with h4 | h4
      · exact absurd ((IsP.mem_HH u).2 ⟨c, mem_union_left _ h4, h3⟩) h1
      · exact Or.inl ⟨c, h4, fun h5 => h1 ((IsP.mem_HH u).2 ⟨c, mem_union_right _ h5, h3⟩), h3⟩
  · have h1 : u ∉ (P.cmp n sR hB).HH (K₁ ∪ K') := fun h1 => by
      obtain ⟨c, hc, h3⟩ := (IsP.mem_HH u).1 h1
      exact h ((IsP.mem_HH u).2 ⟨c, union_subset_union_right hK hc, h3⟩)
    rw [if_neg h1, hx]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro (⟨c, h4, h5, h6⟩ | h4)
      · exact absurd ((IsP.mem_HH u).2 ⟨c, mem_union_right _ h4, h6⟩) h
      · exact Or.inr h4
    · rintro (h4 | h4)
      · exact absurd h4 h
      · exact Or.inr h4

/-- the terms of the first kind as functions of the switches. -/
def PhA [LamR] (P : RPar g) (n sR : ℕ) (hB : GeomB g sR) (K₁ J : Finset (P.cmp n sR hB).C) (A : Finset (Cube M)) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (q : Cube M) (b : ↥A → Bool) (k : ↥(famS P n J) → Bool) : ℝ :=
  (if (q : Si (side M 0)) ∈ RR (famS P n K₁) 0 then 0 else (P.Fh 0).mS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q +
      (P.Fh 0).WS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q - P.v0 q)
    - P.Qq q (xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b) - if q ∈ K₁.biUnion (fun c => c.1.RN g.N g.bx g.ρf) then 0 else Real.log (1 + xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b (Sum.inl q) / P.rho)

theorem VaF_sw [LamR] (hreg : LaP.RdE (P.Fh 0)) (hK : K' ⊆ J) {x x' : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c} (hx : ∀ u, x' u = if offS J K' A A' (own u) then 0 else x u) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) :
    VaF P n q (K₁ ∪ K') x' w = PhA P n sR hB K₁ J A x w q (bA A A') (kJ J K') := by
  have hs : K₁ ∪ K' ⊆ K₁ ∪ J := union_subset_union_right hK
  have hσ' := sep_mono hσ hs
  have e1 : cfgF P n (K₁ ∪ K') x' w = yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (bA A A') (kJ J K') := congrArg (conf (n := M) (P.p.eh 0) P.rho) (labF_sw hσ hdis hAd hK hx)
  have e2 := hreg (famS P n (K₁ ∪ K')) (IsP.isF hσ') (cfgF P n (K₁ ∪ K') x' w) (heldF P n (K₁ ∪ J) w) (heldF P n (K₁ ∪ K') w) (heldF_sub hσ hs fun _ _ => rfl)
  have e3 : (q : Si (side M 0)) ∈ RR (famS P n (K₁ ∪ K')) 0 ↔ (q : Si (side M 0)) ∈ RR (famS P n K₁) 0 := by
    rw [IsP.RR_S hσ' (Nat.zero_le _), IsP.RR_S (sep_mono hσ subset_union_left) (Nat.zero_le _)]
    constructor
    · intro h0
      obtain ⟨c, hc, h⟩ := mem_biUnion.1 h0
      exact mem_biUnion.2 ⟨c, (mem_union.1 hc).resolve_right fun h1 => hq c (hK h1) (IsP.Rc_sub c (IsP.RR0_sub c h)), h⟩
    · intro h0
      obtain ⟨c, hc, h⟩ := mem_biUnion.1 h0
      exact mem_biUnion.2 ⟨c, mem_union_left _ hc, h⟩
  have e4 : q ∈ (K₁ ∪ K').biUnion (fun c => c.1.RN g.N g.bx g.ρf) ↔ q ∈ K₁.biUnion (fun c => c.1.RN g.N g.bx g.ρf) := by
    rw [mem_biUnion, mem_biUnion]
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨c, (mem_union.1 hc).resolve_right fun h1 => hq c (hK h1) (IsP.Rc_sub c h), h⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c, mem_union_left _ hc, h⟩
  unfold VaF PhA
  rw [← stK_eq hK, ← e1, e2.1, e2.2.1]
  refine congrArg₂ (fun a b : ℝ => a - b) (congrArg₂ (fun a b : ℝ => a - b) (if_congr e3 rfl rfl) (congrArg (P.Qq q) (funext fun u => xS_eq hσ hdis hAd hK hx u))) ?_
  by_cases h : q ∈ K₁.biUnion (fun c => c.1.RN g.N g.bx g.ρf)
  · rw [if_pos h, if_pos (e4.2 h)]
  · rw [if_neg h, if_neg fun h1 => h (e4.1 h1), ← xS_eq hσ hdis hAd hK hx, if_neg]
    intro h1
    obtain ⟨c, hc, h2⟩ := (IsP.mem_HH _).1 h1
    exact h (e4.1 (mem_biUnion.2 ⟨c, hc, h2⟩))

/-- the terms of the second kind as functions of the switches. -/
def PhB [LamR] (P : RPar g) (n sR : ℕ) (hB : GeomB g sR) (K₁ J : Finset (P.cmp n sR hB).C) (A : Finset (Cube M)) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (i : ℕ) (q₁ : Si (side M (i + 1))) (b : ↥A → Bool) (k : ↥(famS P n J) → Bool) : ℝ :=
  (P.Fh 0).tS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) i q₁

theorem VbF_sw [LamR] (hreg : LaP.RdE (P.Fh 0)) (hK : K' ⊆ J) {x x' : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c} (hx : ∀ u, x' u = if offS J K' A A' (own u) then 0 else x u) {c : (P.cmp n sR hB).C} (hc : c ∈ K₁) {q : Cube M} (hq : q ∈ c.1.RN g.N g.bx g.ρf) :
    VbF P n c q (K₁ ∪ K') x' w = ∑ i ∈ range g.N, ∑ q₁ ∈ (HO (g := g) {c.1} i \ RR {c.1} (i + 1)).filter (fun q₁ => up M (i + 1) q₁ = q), PhB P n sR hB K₁ J A x w i q₁ (bA A A') (kJ J K') := by
  have hs : K₁ ∪ K' ⊆ K₁ ∪ J := union_subset_union_right hK
  have hσ' := sep_mono hσ hs
  have e1 : cfgF P n (K₁ ∪ K') x' w = yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (bA A A') (kJ J K') := congrArg (conf (n := M) (P.p.eh 0) P.rho) (labF_sw hσ hdis hAd hK hx)
  have e2 := hreg (famS P n (K₁ ∪ K')) (IsP.isF hσ') (cfgF P n (K₁ ∪ K') x' w) (heldF P n (K₁ ∪ J) w) (heldF P n (K₁ ∪ K') w) (heldF_sub hσ hs fun _ _ => rfl)
  unfold VbF PhB
  rw [if_pos ⟨mem_union_left _ hc, hq⟩, ← stK_eq hK, ← e1, e2.2.2]

end LhP

end

end PaperLean

end PartD

section PartE

/-! # Part E: the energy of the labels of the unit lattice minus its second order part -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

/-! ## real calculus: second derivative along a line -/

section cal
variable {L : Type} [Fintype L]

/-- the second derivative in a direction as a double sum. -/
theorem quad_sum (g : (L → ℝ) → ℝ) (x : L → ℝ) : ∑ u, ∑ v, dv2 g u v * (x u * x v) = fderiv ℝ (fderiv ℝ g) 0 x x := by
  have hx : x = ∑ u, x u • (Pi.single u (1 : ℝ) : L → ℝ) := by
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have h1 : ∀ B : (L → ℝ) →L[ℝ] (L → ℝ) →L[ℝ] ℝ, B x x = ∑ u, ∑ v, x u * (x v * B (Pi.single u 1) (Pi.single v 1)) := fun B => by
    have h2 : ∀ y, B x y = ∑ u, x u * B (Pi.single u 1) y := fun y => by
      conv_lhs => rw [hx]
      rw [map_sum, ContinuousLinearMap.sum_apply]
      refine sum_congr rfl fun u _ => ?_
      rw [map_smul]; rfl
    rw [h2]
    refine sum_congr rfl fun u _ => ?_
    have h3 : B (Pi.single u 1) x = ∑ v, x v * B (Pi.single u 1) (Pi.single v 1) := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [map_smul]; rfl
    rw [h3, mul_sum]
  rw [h1]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold dv2
  ring

/-- the real part of a holomorphic function of real labels: values, first and second derivative along a line. -/
theorem line2 {f : (L → ℂ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) {c : ℝ} {g : (L → ℝ) → ℝ} (hg : ∀ z : L → ℝ, g z = (f fun u => (z u : ℂ)).re * c) (x : L → ℝ) :
    let h : ℂ → ℂ := fun y => f fun u => y * (x u : ℂ)
    fderiv ℝ (fderiv ℝ g) 0 x x = (deriv (deriv h) 0).re * c ∧ HasDerivAt (fun t : ℝ => g (t • x)) ((deriv h 0).re * c) 0 := by
  intro h
  -- the real function
  let ι : (L → ℝ) →L[ℝ] (L → ℂ) := ContinuousLinearMap.pi fun u => Complex.ofRealCLM.comp (ContinuousLinearMap.proj u)
  have hι : ∀ z : L → ℝ, ι z = fun u => (z u : ℂ) := fun z => rfl
  have hopen : IsOpen (ι ⁻¹' Metric.ball 0 ρ) := Metric.isOpen_ball.preimage ι.continuous
  have h0 : (0 : L → ℝ) ∈ ι ⁻¹' Metric.ball 0 ρ := by
    show ι 0 ∈ Metric.ball 0 ρ
    rw [map_zero]; exact Metric.mem_ball_self hρ
  have hf2 : ContDiffOn ℝ 2 f (Metric.ball 0 ρ) := (LaP.hol_smooth Metric.isOpen_ball hf 2).restrict_scalars ℝ
  have hg2 : ContDiffOn ℝ 2 g (ι ⁻¹' Metric.ball 0 ρ) := by
    have h1 : ContDiffOn ℝ 2 (fun z => (f (ι z)).re * c) (ι ⁻¹' Metric.ball 0 ρ) :=
      (Complex.reCLM.contDiff.comp_contDiffOn (hf2.comp ι.contDiff.contDiffOn fun z hz => hz)).mul contDiffOn_const
    exact h1.congr fun z _ => hg z
  have hg0 : ContDiffAt ℝ 2 g 0 := hg2.contDiffAt (hopen.mem_nhds h0)
  -- the complex function on the line
  have hU : ∃ r : ℝ, 0 < r ∧ ∀ y : ℂ, ‖y‖ < r → (fun u => y * (x u : ℂ)) ∈ Metric.ball (0 : L → ℂ) ρ := by
    refine ⟨ρ / (‖ι x‖ + 1), by positivity, fun y hy => ?_⟩
    rw [mem_ball_zero_iff]
    have h1 : (fun u => y * (x u : ℂ)) = y • ι x := rfl
    rw [h1, norm_smul]
    rw [lt_div_iff₀ (by positivity)] at hy
    nlinarith [norm_nonneg y, norm_nonneg (ι x)]
  obtain ⟨r, hr, hrb⟩ := hU
  have hh : DifferentiableOn ℂ h (Metric.ball 0 r) := by
    refine hf.comp ?_ fun y hy => hrb y (mem_ball_zero_iff.1 hy)
    exact (differentiable_pi.2 fun u => differentiable_id.mul_const _).differentiableOn
  have hh' : DifferentiableOn ℂ (deriv h) (Metric.ball 0 r) := hh.deriv Metric.isOpen_ball
  have hgh : ∀ t : ℝ, g (t • x) = (h (t : ℂ)).re * c := fun t => by
    rw [hg]
    refine congrArg (fun z : L → ℂ => (f z).re * c) (funext fun u => ?_)
    show ((t * x u : ℝ) : ℂ) = _
    push_cast; rfl
  have d1 : ∀ t : ℝ, |t| < r → HasDerivAt (fun t : ℝ => g (t • x)) ((deriv h (t : ℂ)).re * c) t := fun t ht => by
    have h1 : HasDerivAt h (deriv h (t : ℂ)) (t : ℂ) := ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by rwa [Complex.norm_real, Real.norm_eq_abs])))).hasDerivAt)
    have h2 := (h1.real_of_complex).mul_const c
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hgh)
  have d0 : HasDerivAt (fun t : ℝ => (deriv h (t : ℂ)).re * c) ((deriv (deriv h) 0).re * c) 0 := by
    have h1 : HasDerivAt (deriv h) (deriv (deriv h) ((0 : ℝ) : ℂ)) ((0 : ℝ) : ℂ) := ((hh'.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by simpa using hr)))).hasDerivAt)
    have h2 := (h1.real_of_complex).mul_const c
    simpa using h2
  -- the derivatives of the real function on the line
  have hcont : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
  have ev : ∀ᶠ t : ℝ in nhds 0, |t| < r ∧ t • x ∈ ι ⁻¹' Metric.ball 0 ρ := by
    refine Filter.Eventually.and ?_ ?_
    · have : ∀ᶠ t : ℝ in nhds 0, t ∈ Metric.ball (0 : ℝ) r := Metric.ball_mem_nhds 0 hr
      exact this.mono fun t ht => by rwa [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    · refine hcont.continuousAt.eventually_mem (hopen.mem_nhds ?_)
      show (0 : ℝ) • x ∈ _
      rw [zero_smul]; exact h0
  have d2 : ∀ᶠ t : ℝ in nhds 0, (deriv h (t : ℂ)).re * c = fderiv ℝ g (t • x) x := ev.mono fun t ht => by
    have h1 : DifferentiableAt ℝ g (t • x) := (hg2.contDiffAt (hopen.mem_nhds ht.2)).differentiableAt (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => t • x) x t := by simpa using (hasDerivAt_id t).smul_const x
    exact (d1 t ht.1).unique (h1.hasFDerivAt.comp_hasDerivAt t h2)
  refine ⟨?_, ?_⟩
  · have h1 : DifferentiableAt ℝ (fderiv ℝ g) 0 := (hg0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => t • x) x 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ g (t • x)) (fderiv ℝ (fderiv ℝ g) 0 x) 0 := by
      have h4 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) ((0 : ℝ) • x) := by rw [zero_smul]; exact h1.hasFDerivAt
      exact h4.comp_hasDerivAt 0 h2
    have h5 : HasDerivAt (fun t : ℝ => fderiv ℝ g (t • x) x) (fderiv ℝ (fderiv ℝ g) 0 x x) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)
    exact h5.unique (d0.congr_of_eventuallyEq (d2.mono fun t ht => ht.symm))
  · have := d1 0 (by simpa using hr)
    simpa using this

/-- a nonnegative function that vanishes at 0 has no first order. -/
theorem first0 {φ : ℝ → ℝ} {d : ℝ} (h : HasDerivAt φ d 0) (h0 : φ 0 = 0) (hn : ∀ᶠ t in nhds 0, 0 ≤ φ t) : d = 0 := by
  refine IsLocalMin.hasDerivAt_eq_zero ?_ h
  exact hn.mono fun t ht => by rw [h0]; exact ht

end cal

end LhP

end

end PaperLean

end PartE

section PartF

/-! # Part F: the energy of the labels: positivity, the vacuum, the remainder of order 3 in the norms -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

section field

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cD Ce : ℝ}

theorem mulconj_re (z : ℂ) : 0 ≤ (z * (starRingEnd ℂ) z).re := by rw [Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg z

theorem sq_re {z : ℂ} (h : z.im = 0) : 0 ≤ (z ^ 2).re := by
  rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl (by rw [h, Complex.ofReal_im]), ← Complex.ofReal_pow, Complex.ofReal_re]; positivity

/-- **the energy of a real critical configuration is not negative.** -/
theorem mE_nn {h : ℕ} (hh : h ≤ N) {F : FF M N} (hF : p.CritF h F) (hR : F.Real) (q : Si (side M h)) : 0 ≤ (mE h p.x₀ F q).re := by
  have hα : MiP.cj F.α = F.α := funext fun b => Complex.conj_eq_iff_im.2 (hR.2 b)
  have hψ : MiP.cj F.ψ = F.ψ' := funext fun x => (hR.1 x).symm
  have f1 : ∀ b, dif (-F.α) F.ψ' b = (starRingEnd ℂ) (dif F.α F.ψ b) := fun b => by rw [ElP.dif_cj, hα, hψ]
  have m1 : mea N h (-F.α) F.ψ' q = (starRingEnd ℂ) (mea N h F.α F.ψ q) := by rw [MiP.mea_cj, hα, hψ]
  have d1 : F.dat' h p.x₀ q = (starRingEnd ℂ) (F.dat h p.x₀ q) := AdS.dat_real hR q
  rw [ElP.mE_eq hh hF]
  unfold enC
  have e1 : ∀ x, 0 ≤ (enD p.x₀ F x).re := fun x => by
    unfold enD
    simp only [f1]
    have c1 : (F.ψ' x * F.ψ x - (p.x₀ : ℂ) ^ 2).im = 0 := by
      rw [hR.1 x, mul_comm, Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_im]
    have c2 : ∀ r : Pl (side M N), (cur F.α r).im = 0 := fun r => by unfold cur; simp [hR.2]
    have t1 : 0 ≤ (∑ μ : Fin 3, dif F.α F.ψ (x, μ) * (starRingEnd ℂ) (dif F.α F.ψ (x, μ))).re := by
      rw [Complex.re_sum]; exact sum_nonneg fun μ _ => mulconj_re _
    have t2 := sq_re c1
    have t3 : 0 ≤ (∑ r ∈ univ.filter (fun r : Pl (side M N) => r.1 = x), cur F.α r ^ 2).re := by
      rw [Complex.re_sum]; exact sum_nonneg fun r _ => sq_re (c2 r)
    have h2 : ∀ z : ℂ, (1 / 2 * z).re = 1 / 2 * z.re := fun z => by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    have h8 : ∀ z : ℂ, ((lamR : ℂ) * z).re = lamR * z.re := fun z => Complex.re_ofReal_mul _ _
    rw [Complex.add_re, Complex.add_re, h2, h8, h2]
    have t4 := mul_nonneg lamR_pos.le t2
    linarith
  rw [Complex.add_re, Complex.re_sum]
  refine add_nonneg (sum_nonneg fun x _ => e1 x) ?_
  rw [Complex.re_ofReal_mul]
  refine mul_nonneg ?_ ?_
  · have : 0 ≤ pin (N - h) := by
      unfold pin
      refine div_nonneg (by norm_num) (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)))
    positivity
  · rw [d1, m1, ← map_sub]; exact mulconj_re _

/-- the energy of the vacuum vanishes. -/
theorem mE_vac {h : ℕ} (hh : h ≤ N) (q : Si (side M h)) : mE h p.x₀ p.vac q = 0 := by
  rw [ElP.mE_eq hh (FlP.vac_crit p hh)]
  unfold enC
  have e1 : ∀ x, enD p.x₀ p.vac x = 0 := fun x => by
    unfold enD
    have h1 : ∀ b, dif p.vac.α p.vac.ψ b = 0 := fun b => by
      show dif (0 : Bf M N) (fun _ => (p.x₀ : ℂ)) b = 0
      unfold dif; simp
    have h2 : ∀ r, cur p.vac.α r = 0 := fun r => by
      show cur (0 : Bf M N) r = 0
      unfold cur; simp
    have h3 : p.vac.ψ' x * p.vac.ψ x - (p.x₀ : ℂ) ^ 2 = 0 := by
      show (p.x₀ : ℂ) * (p.x₀ : ℂ) - _ = 0; ring
    simp only [h1, h2, h3]; simp
  have h1 : p.vac.dat h p.x₀ q - mea N h p.vac.α p.vac.ψ q = 0 := by
    rw [(FlP.vac_dat p hh q).1]
    show (p.x₀ : ℂ) - mea N h (0 : Bf M N) (fun _ => (p.x₀ : ℂ)) q = 0
    rw [FlP.mea_const hh, sub_self]
  rw [h1, zero_mul, mul_zero, add_zero]
  exact sum_eq_zero fun x _ => e1 x

/-! ## the configuration of complex labels -/

/-- the labels as displacements of the data of the vacuum. -/
def lz (M N : ℕ) [NeZero M] (e : ℝ) : (A0Var M → ℂ) →ₗ[ℂ] Sc M 0 where
  toFun := fun v s => ((e * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * v (Sum.inl s)
  map_add' := fun v w => funext fun s => mul_add _ _ _
  map_smul' := fun c v => funext fun s => by show _ * (c * v _) = c * (_ * v _); ring
def la (M N : ℕ) [NeZero M] (e : ℝ) : (A0Var M → ℂ) →ₗ[ℂ] Bf M 0 where
  toFun := fun v b => ((e * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * v (Sum.inr b)
  map_add' := fun v w => funext fun s => mul_add _ _ _
  map_smul' := fun c v => funext fun s => by show _ * (c * v _) = c * (_ * v _); ring

def x0c (p : Par M N) : Sc M 0 := fun _ => (p.x₀ : ℂ)

def Fv (p : Par M N) (e : ℝ) (v : A0Var M → ℂ) : FF M N := ShQ.sv p 0 (x0c p + lz M N e v) (x0c p + lz M N e v) ((0 : Bf M 0) + la M N e v)

theorem lab_NBd {S : Sys (Si (side M N))} {e V : ℝ} (he : 0 ≤ e) (hx0 : 0 ≤ p.x₀) {v : S.Om → A0Var M → ℂ} (hv : ∀ (u : A0Var M) (x : Si (side M N)), prj N 0 x = own u → S.NB x (fun ω => v ω u) V) :
    DBd N 0 S (fun ω => x0c p + lz M N e (v ω)) (fun ω => x0c p + lz M N e (v ω)) (fun ω => (0 : Bf M 0) + la M N e (v ω)) (p.x₀ * 5 ^ (N - 0) + e * V) := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - 0) := by positivity
  have e1 : p.x₀ * 5 ^ (N - 0) * (1 / 5 : ℝ) ^ (N - 0) = p.x₀ := by rw [mul_assoc, ← mul_pow]; norm_num
  have key : ∀ (u : A0Var M) (x : Si (side M N)), prj N 0 x = own u → S.NB x (fun ω => ((e * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * v ω u) (e * V * (1 / 5 : ℝ) ^ (N - 0)) := fun u x hx =>
    ((hv u x hx).const_mul _).mono (le_of_eq (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring))
  have k1 : ∀ x, S.NB x (fun ω => (x0c p + lz M N e (v ω)) (prj N 0 x)) ((p.x₀ * 5 ^ (N - 0) + e * V) * (1 / 5 : ℝ) ^ (N - 0)) := fun x => by
    refine (((Sys.NB.const (s := S) x (p.x₀ : ℂ)).add (key (Sum.inl (prj N 0 x)) x rfl)).congr fun ω => rfl).mono (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg hx0, add_mul, e1]
  refine ⟨k1, k1, fun x μ => ?_⟩
  refine ((key (Sum.inr (prj N 0 x, μ)) x rfl).congr fun ω => ?_).mono ?_
  · show (0 : ℂ) + _ = _; rw [zero_add]; rfl
  · have : 0 ≤ p.x₀ * 5 ^ (N - 0) * (1 / 5 : ℝ) ^ (N - 0) := by positivity
    rw [add_mul]; linarith

/-- the critical configurations of a family of labels. -/
theorem Fv_fam (B : ShQ.Ba p k gM 0) {S : Sys (Si (side M N))} (hS : SysH N 0 gM S) {e V : ℝ} (he : 0 ≤ e) (hV : 0 ≤ V) (hτ : p.x₀ * 5 ^ (N - 0) + e * V ≤ k.c₂) {v : S.Om → A0Var M → ℂ}
    (hv : ∀ (u : A0Var M) (x : Si (side M N)), prj N 0 x = own u → S.NB x (fun ω => v ω u) V) :
    (∀ ω, p.CritF 0 (Fv p e (v ω))) ∧ (∀ ω, (Fv p e (v ω)).dat 0 p.x₀ = x0c p + lz M N e (v ω) ∧ (Fv p e (v ω)).dat' 0 p.x₀ = x0c p + lz M N e (v ω) ∧ Qb N 0 (Fv p e (v ω)).α = (0 : Bf M 0) + la M N e (v ω)) ∧
      FBd N 0 S (fun ω => Fv p e (v ω)) (k.Cm * (p.x₀ * 5 ^ (N - 0) + e * V)) :=
  ShQ.famD B hS (by have := B.hx; positivity) hτ (lab_NBd he B.hx hv)

theorem Fv_pt (B : ShQ.Ba p k gM 0) {e V : ℝ} (he : 0 ≤ e) (hV : 0 ≤ V) (hτ : p.x₀ * 5 ^ (N - 0) + e * V ≤ k.c₂) {v : A0Var M → ℂ} (hv : ∀ u, ‖v u‖ ≤ V) :
    p.CritF 0 (Fv p e v) ∧ ((Fv p e v).dat 0 p.x₀ = x0c p + lz M N e v ∧ (Fv p e v).dat' 0 p.x₀ = x0c p + lz M N e v ∧ Qb N 0 (Fv p e v).α = (0 : Bf M 0) + la M N e v) ∧
      FBd N 0 (SysPt _) (fun _ => Fv p e v) (k.Cm * (p.x₀ * 5 ^ (N - 0) + e * V)) := by
  have hS : SysH N 0 gM (SysPt (Si (side M N))) := MiP.sysPt_H (by have := B.hg; positivity)
  obtain ⟨a1, a2, a3⟩ := Fv_fam B hS he hV hτ (v := fun _ : (SysPt (Si (side M N))).Om => v) fun u x hx => (Sys.NB.const x (v u)).mono (hv u)
  exact ⟨a1 fun i => i.elim, a2 fun i => i.elim, a3⟩

/-- without labels the configuration is the vacuum. -/
theorem Fv_zero (B : ShQ.Ba p k gM 0) (e : ℝ) : Fv p e 0 = p.vac := by
  have h1 := C1P.sv_self B (FlP.vac_crit p B.hi) (FlP.vac_fbd p B.hx (B.hx'.trans k.c₂_le) (SysPt _))
  rw [← h1]
  unfold Fv
  have e1 : p.vac.dat 0 p.x₀ = x0c p + lz M N e 0 := funext fun s => by
    rw [map_zero, add_zero]; exact (FlP.vac_dat p B.hi s).1
  have e2 : p.vac.dat' 0 p.x₀ = x0c p + lz M N e 0 := funext fun s => by
    rw [map_zero, add_zero]; exact (FlP.vac_dat p B.hi s).2
  have e3 : Qb N 0 p.vac.α = (0 : Bf M 0) + la M N e 0 := by
    rw [map_zero, add_zero]
    exact VaP.Qb_zero B.hi
  rw [e1, e2, e3]

/-- real labels give real configurations. -/
theorem Fv_real (B : ShQ.Ba p k gM 0) {e V : ℝ} (he : 0 ≤ e) (hV : 0 ≤ V) (hτ : p.x₀ * 5 ^ (N - 0) + e * V ≤ k.c₂) {v : A0Var M → ℝ} (hv : ∀ u, |v u| ≤ V) : (Fv p e fun u => (v u : ℂ)).Real := by
  have hS : SysH N 0 gM (SysPt (Si (side M N))) := MiP.sysPt_H (by have := B.hg; positivity)
  have hvc : ∀ u, ‖((v u : ℝ) : ℂ)‖ ≤ V := fun u => by rw [Complex.norm_real]; exact hv u
  have hD := lab_NBd (S := SysPt (Si (side M N))) (p := p) (V := V) he B.hx (v := fun _ => fun u => (v u : ℂ)) fun u x hx => (Sys.NB.const x _).mono (hvc u)
  have h0 : 0 ≤ p.x₀ * 5 ^ (N - 0) + e * V := by have := B.hx; positivity
  obtain ⟨F, f1, f2, f3⟩ := (B.F1 M N 0 B.div B.hi p.K p.x₀ B.hx B.hx').1 _ hS _ _ _ _ h0 hτ hD
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have hc := ShQ.cm_c0 k hτ
  have hc0 := k.c₀_pos
  have e1 : Fv p e (fun u => (v u : ℂ)) = F ω₀ := by
    unfold Fv ShQ.sv; rw [B.hc₀]
    exact TaP.solv_eq B.F1 B.div B.hi p.K B.hx B.hx' (f1 ω₀) (MiP.FBd.mono' (TaP.fbd_pt f2 ω₀) (by linarith))
  rw [e1]
  refine f3 ω₀ ⟨fun s => ?_, fun b => ?_⟩
  · show (p.x₀ : ℂ) + ((e * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * ((v (Sum.inl s) : ℝ) : ℂ) = (starRingEnd ℂ) ((p.x₀ : ℂ) + ((e * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * ((v (Sum.inl s) : ℝ) : ℂ))
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
  · show ((0 : ℂ) + ((e * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * ((v (Sum.inr b) : ℝ) : ℂ)).im = 0
    rw [zero_add, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- the energy at a cube as a holomorphic function of the labels. -/
theorem en_hol (B : ShQ.Ba p k gM 0) (hE : Loc p gM cD 0 (fun q F => mE 0 p.x₀ F q) (Ce * (1 / 5 : ℝ) ^ (N - 0))) {e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hτ : p.x₀ * 5 ^ (N - 0) + e * R ≤ k.c₂) (hτ' : k.Cm * (p.x₀ * 5 ^ (N - 0) + e * R) ≤ cD) (q : Cube M) :
    DifferentiableOn ℂ (fun v => mE 0 p.x₀ (Fv p e v) q) (Metric.ball 0 R) := by
  refine ShQ.hol_D B hE (x0c p) (x0c p) (0 : Bf M 0) (lz M N e) (lz M N e) (la M N e) (R := R) (τ := p.x₀ * 5 ^ (N - 0) + e * R) (by have := B.hx; positivity) hτ hτ' (fun v hv => ?_) q
  have h := lab_NBd (S := SysPt (Si (side M N))) (p := p) (e := e) (V := R) he B.hx (v := fun _ => v) fun u x hx => (Sys.NB.const x (v u)).mono (hv u).le
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  refine ⟨fun x => ?_, fun x => ?_, fun b => ?_⟩
  · have h1 := (h.ζ_le (MiP.lft B.hi x)).norm_le ω₀; rwa [MiP.prj_lft] at h1
  · have h1 := (h.ζ_le (MiP.lft B.hi x)).norm_le ω₀; rwa [MiP.prj_lft] at h1
  · have h1 := (h.a_le (MiP.lft B.hi b.1) b.2).norm_le ω₀; rwa [MiP.prj_lft] at h1

/-- the energy of real labels in units of `e₀²`, its form of second order. -/
def enR (p : Par M N) (e : ℝ) (q : Cube M) (z : A0Var M → ℝ) : ℝ := (mE 0 p.x₀ (Fv p e fun u => (z u : ℂ)) q).re / p.e₀ ^ 2
def qdR (p : Par M N) (e : ℝ) (q : Cube M) (z : A0Var M → ℝ) : ℝ := 1 / 2 * ∑ u, ∑ v, dv2 (enR p e q) u v * (z u * z v)

theorem enR_two (B : ShQ.Ba p k gM 0) (hE : Loc p gM cD 0 (fun q F => mE 0 p.x₀ F q) (Ce * (1 / 5 : ℝ) ^ (N - 0))) {e R : ℝ} (he : 0 ≤ e) (hR : 0 < R) (hτ : p.x₀ * 5 ^ (N - 0) + e * R ≤ k.c₂) (hτ' : k.Cm * (p.x₀ * 5 ^ (N - 0) + e * R) ≤ cD) (q : Cube M) (x : A0Var M → ℝ) :
    let h : ℂ → ℂ := fun y => mE 0 p.x₀ (Fv p e fun u => y * (x u : ℂ)) q
    h 0 = 0 ∧ (deriv h 0).re / p.e₀ ^ 2 = 0 ∧ (deriv (deriv h) 0).re / p.e₀ ^ 2 = 2 * qdR p e q x := by
  intro h
  have h1 := en_hol B hE he hR.le hτ hτ' q
  obtain ⟨a1, a2⟩ := line2 hR h1 (c := (p.e₀ ^ 2)⁻¹) (g := enR p e q) (fun z => div_eq_mul_inv _ _) x
  have a0 : h 0 = 0 := by
    show mE 0 p.x₀ (Fv p e fun u => 0 * (x u : ℂ)) q = 0
    have : (fun u => 0 * (x u : ℂ)) = (0 : A0Var M → ℂ) := funext fun u => by rw [zero_mul]; rfl
    rw [this, Fv_zero B]
    exact mE_vac B.hi q
  refine ⟨a0, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine first0 a2 ?_ ?_
    · show (mE 0 p.x₀ (Fv p e fun u => (((0 : ℝ) • x) u : ℂ)) q).re / p.e₀ ^ 2 = 0
      have : (fun u => (((0 : ℝ) • x) u : ℂ)) = (0 : A0Var M → ℂ) := funext fun u => by simp
      rw [this, Fv_zero B, mE_vac B.hi q]; simp
    · have hc : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
      have h2 : ∀ᶠ t : ℝ in nhds 0, t • x ∈ Metric.ball (0 : A0Var M → ℝ) R := hc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by rw [zero_smul]; exact Metric.mem_ball_self hR))
      refine h2.mono fun t ht => ?_
      have h3 : ∀ u, |(t • x) u| ≤ R := fun u => ((norm_le_pi_norm (t • x) u).trans_lt (mem_ball_zero_iff.1 ht)).le
      refine div_nonneg (mE_nn B.hi (Fv_pt B he hR.le hτ fun u => ?_).1 (Fv_real B he hR.le hτ h3) q) (by positivity)
      rw [Complex.norm_real]; exact h3 u
  · unfold qdR
    rw [quad_sum, a1, div_eq_mul_inv]; ring

/-- **the energy minus its second order part, and the second order part, in the norms.** `V` : the norm of a label; `T` : how much larger the labels may be. -/
theorem tay_main (B : ShQ.Ba p k gM 0) (hE : Loc p gM cD 0 (fun q F => mE 0 p.x₀ F q) (Ce * (1 / 5 : ℝ) ^ (N - 0))) (hee : 0 < p.e₀) {S : Sys (Si (side M N))} (hS : SysH N 0 gM S) {e V T : ℝ} (he : 0 ≤ e) (hV : 0 < V) (hT : 2 ≤ T)
    (hτ : p.x₀ * 5 ^ (N - 0) + e * (2 * T * V) ≤ k.c₂) (hτ' : k.Cm * (p.x₀ * 5 ^ (N - 0) + e * (2 * T * V)) ≤ cD) {v : S.Om → A0Var M → ℝ}
    (hv : ∀ (u : A0Var M) (x : Si (side M N)), prj N 0 x = own u → S.NB x (fun ω => (v ω u : ℂ)) V) {q : Cube M} {x : Si (side M N)} (hx : prj N 0 x = q) :
    S.NB x (fun ω => ((enR p e q (v ω) - qdR p e q (v ω) : ℝ) : ℂ)) (4 * (1 / T) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (N - 0)) / p.e₀ ^ 2) ∧
      S.NB x (fun ω => ((qdR p e q (v ω) : ℝ) : ℂ)) (2 * (1 / T) ^ 2 * (Ce * (1 / 5 : ℝ) ^ (N - 0)) / p.e₀ ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hx0 := B.hx
  set BB : ℝ := Ce * (1 / 5 : ℝ) ^ (N - 0) with hBB
  -- the function of one complex parameter
  let F : ℂ → S.Om → ℂ := fun y ω => mE 0 p.x₀ (Fv p e fun u => y * (v ω u : ℂ)) q
  have hvp : ∀ ω u, ‖((v ω u : ℝ) : ℂ)‖ ≤ V := fun ω u => (hv u (MiP.lft B.hi (own u)) (MiP.prj_lft _ _)).norm_le ω
  have hRV : 0 < 2 * T * V := by positivity
  have hF : ∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 (2 * T)) := fun ω => by
    refine (en_hol B hE he hRV.le hτ hτ' q).comp (differentiable_pi.2 fun u => differentiable_id.mul_const _).differentiableOn fun y hy => ?_
    rw [mem_ball_zero_iff] at hy ⊢
    refine (pi_norm_lt_iff hRV).2 fun u => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hvp ω u) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hy hV)
  have hW : ∀ _ : Si (side M N), (1 : ℝ) ≤ 1 := fun _ => le_rfl
  have hS' : SysH N 0 gM (S.prod (IrP.D1 (fun _ => 1) hW)) := by
    have h1 := (prodNB S (IrP.D1 (fun _ => 1) hW) x).2.2.2.1 dT 1 1 (gM * (1 / 5 : ℝ) ^ (N - 0)) 0 zero_le_one zero_le_one hS (IrP.D1_lip le_rfl fun a b => by simp)
    rw [mul_one, add_zero] at h1
    exact h1
  have hB : (S.prod (IrP.D1 (fun _ => 1) hW)).NB x (fun ω => F ((T : ℂ) * IrP.dz ω) (fstO ω)) BB := by
    have hTV : 0 ≤ T * V := by positivity
    have h2 : p.x₀ * 5 ^ (N - 0) + e * (T * V) ≤ p.x₀ * 5 ^ (N - 0) + e * (2 * T * V) := by
      have : e * (T * V) ≤ e * (2 * T * V) := mul_le_mul_of_nonneg_left (by nlinarith) he
      linarith
    obtain ⟨b1, -, b3⟩ := Fv_fam B hS' he hTV (h2.trans hτ) (v := fun ω u => (T : ℂ) * IrP.dz ω * (v (fstO ω) u : ℂ)) fun u x' hx' => by
      refine ((((IrP.dz_NB (hW := hW) x').const_mul (T : ℂ))).mul (NeP.fst_NB (hv u x' hx'))).mono (le_of_eq ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg hT0.le, mul_one]
    have h3 := hE.bd _ hS' _ b1 (MiP.FBd.mono' b3 ((mul_le_mul_of_nonneg_left h2 (zero_le_one.trans k.Cm_le)).trans hτ')) x
    rw [hx] at h3
    exact h3
  have hθ : 0 ≤ 1 / T := by positivity
  have hθ1 : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
  have r1 := IrP.rem1 x hT0 (by linarith : T < 2 * T) hF hB hθ hθ1 (y := 1) (by rw [norm_one, one_div, inv_mul_cancel₀ hT0.ne']) (m := 3) (by norm_num)
  have r2 := (IrP.tay1 x hT0 (by linarith : T < 2 * T) hF hB).1 2 (by norm_num)
  have ht := fun ω => enR_two B hE he hRV hτ hτ' q (v ω)
  have e1 : ∀ ω, F 1 ω = mE 0 p.x₀ (Fv p e fun u => (v ω u : ℂ)) q := fun ω => by
    show mE 0 p.x₀ (Fv p e fun u => 1 * (v ω u : ℂ)) q = _
    simp only [one_mul]
  have i2 : ∀ ω, iteratedDeriv 2 (fun y => F y ω) 0 = deriv (deriv fun y => F y ω) 0 := fun ω => by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hre : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z => by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  refine ⟨((C1P.nb_div hee r1).congr fun ω => ?_).mono (le_of_eq (by rw [div_one])), ((C1P.nb_div hee r2).congr fun ω => ?_).mono (le_of_eq (by rw [mul_one]; field_simp))⟩
  · obtain ⟨c0, c1, c2⟩ := ht ω
    refine congrArg (fun t : ℝ => (t : ℂ)) ?_
    rw [e1]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, one_pow, mul_one, i2, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, div_one, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    rw [Complex.sub_re, Complex.add_re, Complex.add_re, hre, sub_div, add_div, add_div]
    replace c0 : F 0 ω = 0 := c0
    replace c1 : (deriv (fun y => F y ω) 0).re / p.e₀ ^ 2 = 0 := c1
    replace c2 : (deriv (deriv fun y => F y ω) 0).re / p.e₀ ^ 2 = 2 * qdR p e q (v ω) := c2
    rw [c0, c1, div_right_comm, c2, Complex.zero_re, zero_div]
    unfold enR
    ring
  · obtain ⟨c0, c1, c2⟩ := ht ω
    refine congrArg (fun t : ℝ => (t : ℂ)) ?_
    rw [i2]
    replace c2 : (deriv (deriv fun y => F y ω) 0).re / p.e₀ ^ 2 = 2 * qdR p e q (v ω) := c2
    simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    rw [hre, div_right_comm, c2]; ring

end field

end LhP

end

end PaperLean

end PartF

section PartG

/-! # Part G: the labels of the unit lattice as a reference; norms of the labels with switches -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

/-! ## the reference of the labels -/

theorem cur_lab [LamR] {k : MinC} {gM : ℝ} (B : ShQ.Ba P.p k gM 0) (F3 : MinF3 P.p.δ P.p.Mc gM k) {e V : ℝ} (he : 0 ≤ e) (hV : 0 ≤ V) (hx5 : P.p.x₀ * 5 ^ (g.N - 0) ≤ k.c₀ / 5) (h1 : e * V ≤ k.c₁) (hτ : P.p.x₀ * 5 ^ (g.N - 0) + e * V ≤ k.c₂) {v : A0Var M → ℂ} (hv : ∀ u, ‖v u‖ ≤ V)
    (r : Pl (side M g.N)) : ‖cur (Fv P.p e v).α r‖ ≤ 2 * (k.Cm * (e * V)) * (1 / 25 : ℝ) ^ (g.N - 0) := by
  have hS : SysH g.N 0 gM (SysPt (Si (side M g.N))) := MiP.sysPt_H (by have := B.hg; positivity)
  have hvac := FlP.vac_crit P.p B.hi
  have hc : Crit P.p.K 0 P.p.x₀ P.p.vac (x0c P.p) (x0c P.p) (0 : Bf M 0) := by
    have h : Crit P.p.K 0 P.p.x₀ P.p.vac (P.p.vac.dat 0 P.p.x₀) (P.p.vac.dat' 0 P.p.x₀) (Qb g.N 0 P.p.vac.α) := hvac
    rw [show P.p.vac.dat 0 P.p.x₀ = x0c P.p from funext fun s => (FlP.vac_dat P.p B.hi s).1, show P.p.vac.dat' 0 P.p.x₀ = x0c P.p from funext fun s => (FlP.vac_dat P.p B.hi s).2,
      show Qb g.N 0 P.p.vac.α = (0 : Bf M 0) from VaP.Qb_zero B.hi] at h
    exact h
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - 0) := by positivity
  have hD : DBd g.N 0 (SysPt (Si (side M g.N))) (fun _ => lz M g.N e v) (fun _ => lz M g.N e v) (fun _ => la M g.N e v) (e * V) := by
    have key : ∀ u x, (SysPt (Si (side M g.N))).NB x (fun _ => ((e * (1 / 5 : ℝ) ^ (g.N - 0) : ℝ) : ℂ) * v u) (e * V * (1 / 5 : ℝ) ^ (g.N - 0)) := fun u x => by
      refine (Sys.NB.const x _).mono ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc e * (1 / 5 : ℝ) ^ (g.N - 0) * ‖v u‖ ≤ e * (1 / 5 : ℝ) ^ (g.N - 0) * V := mul_le_mul_of_nonneg_left (hv u) (by positivity)
        _ = _ := by ring
    exact ⟨fun x => key (Sum.inl (prj g.N 0 x)) x, fun x => key (Sum.inl (prj g.N 0 x)) x, fun x μ => key (Sum.inr (prj g.N 0 x, μ)) x⟩
  obtain ⟨F', a1, a2, a3, -⟩ := (F3 M g.N 0 B.div B.hi P.p.K P.p.x₀ B.hx B.hx' _ hS (fun _ => P.p.vac) (fun _ => x0c P.p) (fun _ => x0c P.p) (fun _ => (0 : Bf M 0)) (fun _ => hc) (FlP.vac_fbd P.p B.hx hx5 _)).2 _ _ _ (e * V) (by positivity) h1 hD
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  have hsm := k.small.2
  have hCm := k.Cm_le
  have hc0 := k.c₀_pos
  have e1 : Fv P.p e v = F' ω₀ := by
    unfold Fv ShQ.sv; rw [B.hc₀]
    refine TaP.solv_eq B.F1 B.div B.hi P.p.K B.hx B.hx' (a1 ω₀) (MiP.FBd.mono' (TaP.fbd_pt a3 ω₀) ?_)
    have h6 : k.Cm * (e * V) ≤ k.Cm * k.c₁ := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have h7 : FCl g.N 0 (SysPt _) (fun _ => F' ω₀) (fun _ => P.p.vac) (k.Cm * (e * V)) := by
    have : ∀ ω : (SysPt (Si (side M g.N))).Om, F' ω = F' ω₀ := fun ω => congrArg F' (funext fun i => i.elim)
    exact ⟨fun x => (a2.ψ_le x).congr fun ω => by rw [this ω], fun x => (a2.ψ'_le x).congr fun ω => by rw [this ω], fun x => (a2.dψ_le x).congr fun ω => by rw [this ω], fun x => (a2.dψ'_le x).congr fun ω => by rw [this ω],
      fun x => (a2.α_le x).congr fun ω => by rw [this ω], fun x ν => (a2.dα_le x ν).congr fun ω => by rw [this ω]⟩
  rw [e1]
  have h8 := AdS.cur_fcl h7 r
  have h9 : cur P.p.vac.α r = 0 := by
    show cur (0 : Bf M g.N) r = 0
    unfold cur; simp
  rwa [h9, norm_zero, zero_add] at h8

theorem eps_rho (he : 0 < P.p.eh 0) : P.p.eps 0 * P.rho = P.p.x₀ := by
  rw [WiP.eps_eq]
  unfold RPar.rho Par.xh
  have : (5 : ℝ) ^ (g.N - 0) * (1 / 5 : ℝ) ^ (g.N - 0) = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination P.p.x₀ * this

/-- the labels near `q` give a reference with the gauge function 0. -/
theorem isRef_lab [LamR] {k : MinC} {gM : ℝ} (B : ShQ.Ba P.p k gM 0) (hee : 0 < P.p.eh 0) {V : ℝ} (hV : 0 ≤ V) (hτ : P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * V ≤ k.c₂) {z z' : A0Var M → ℝ} (hz : ∀ u, |z u| ≤ V) {q : Si (side M 0)} {R : ℕ}
    (hzz : ∀ u : A0Var M, dT (own u : Si (side M 0)) q ≤ R → z u = z' u) : P.IsRef 0 (Fv P.p (P.p.eh 0) fun u => (z u : ℂ)) (conf (P.p.eh 0) P.rho z') (fun _ => 0) q R := by
  have hzc : ∀ u, ‖((z u : ℝ) : ℂ)‖ ≤ V := fun u => by rw [Complex.norm_real]; exact hz u
  obtain ⟨a1, ⟨a2, -, a4⟩, -⟩ := Fv_pt B hee.le hV hτ hzc
  refine ⟨a1, Fv_real B hee.le hV hτ hz, fun x hx => ?_, fun b hb _ => ?_⟩
  · rw [a2]
    show (P.p.x₀ : ℂ) + ((P.p.eh 0 * (1 / 5 : ℝ) ^ (g.N - 0) : ℝ) : ℂ) * ((z (Sum.inl x) : ℝ) : ℂ) = (P.p.eps 0 : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * ((P.rho + z' (Sum.inl x) : ℝ) : ℂ)
    rw [hzz (Sum.inl x) hx, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_mul (P.p.eps 0), mul_add, eps_rho hee, WiP.eps_eq]
    push_cast; ring
  · rw [a4]
    show Complex.exp (Complex.I * (5 ^ (g.N - 0) * ((0 : ℂ) + ((P.p.eh 0 * (1 / 5 : ℝ) ^ (g.N - 0) : ℝ) : ℂ) * ((z (Sum.inr b) : ℝ) : ℂ)))) =
      Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * ((Circle.exp (P.p.eh 0 * z' (Sum.inr b)) : Circle) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))
    rw [hzz (Sum.inr b) hb, Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero, mul_one, one_mul, Circle.coe_exp]
    congr 1
    have : (5 : ℂ) ^ (g.N - 0) * (1 / 5 : ℂ) ^ (g.N - 0) = 1 := by rw [← mul_pow]; norm_num
    push_cast
    linear_combination Complex.I * (P.p.eh 0 : ℂ) * (z' (Sum.inr b) : ℂ) * this

theorem crt_eq [LamR] (hee : 0 < P.p.eh 0) (x : A0Var M → ℝ) : P.crt0 x = Fv P.p (P.p.eh 0) fun u => (x u : ℂ) := by
  unfold RPar.crt0 Fv ShQ.sv
  have e1 : (fun y : Si (side M 0) => ((P.p.eps 0 * (P.rho + x (Sum.inl y)) : ℝ) : ℂ)) = x0c P.p + lz M g.N (P.p.eh 0) fun u => (x u : ℂ) := funext fun s => by
    show ((P.p.eps 0 * (P.rho + x (Sum.inl s)) : ℝ) : ℂ) = (P.p.x₀ : ℂ) + ((P.p.eh 0 * (1 / 5 : ℝ) ^ (g.N - 0) : ℝ) : ℂ) * ((x (Sum.inl s) : ℝ) : ℂ)
    rw [mul_add, eps_rho hee, WiP.eps_eq]; push_cast; ring
  have e2 : (fun b : Bo (side M 0) => (((1 / 5 : ℝ) ^ g.N * (P.p.eh 0 * x (Sum.inr b)) : ℝ) : ℂ)) = (0 : Bf M 0) + la M g.N (P.p.eh 0) fun u => (x u : ℂ) := funext fun b => by
    show (((1 / 5 : ℝ) ^ g.N * (P.p.eh 0 * x (Sum.inr b)) : ℝ) : ℂ) = (0 : ℂ) + ((P.p.eh 0 * (1 / 5 : ℝ) ^ (g.N - 0) : ℝ) : ℂ) * ((x (Sum.inr b) : ℝ) : ℂ)
    rw [Nat.sub_zero]; push_cast; ring
  exact congrArg₂ (fun (a : Sc M 0) (b : Bf M 0) => solv P.p.K 0 P.p.x₀ P.p.c₀ a a b) e1 e2

theorem en0_eq [LamR] (hee : 0 < P.p.eh 0) (q : Cube M) : (fun z => P.en0 z q) = enR P.p (P.p.eh 0) q := funext fun z => by
  unfold RPar.en0 enR
  rw [crt_eq hee]
theorem Qq_eq [LamR] (hee : 0 < P.p.eh 0) (q : Cube M) (x : A0Var M → ℝ) : P.Qq q x = qdR P.p (P.p.eh 0) q x := by
  unfold RPar.Qq qdR
  rw [en0_eq hee]

/-! ## the norms of the labels with switches -/

variable {A : Finset (Cube M)} {a : ℝ} {ρ : ℝ}

/-- the places of the switches of the cubes. -/
def plA (g : Geom M κ) (A : Finset (Cube M)) (q : ↥A) : Finset (Si (side M g.N)) := if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ
theorem plA_ne (q : ↥A) : (plA g A q).Nonempty := ovC_ne q.1

theorem mem_plA [LamR] (q : ↥A) (x : Si (side M g.N)) : x ∈ plA g A q ↔ up M g.N x = q.1 := by
  have h : (ovC (g := g) q.1).Nonempty := by
    obtain ⟨x, hx⟩ := up_ex (N := g.N) q.1
    exact ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  unfold plA
  rw [if_pos h]
  unfold ovC
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

/-- the system of the switches of the cubes of `A`, all with the number `a`. -/
def sA (g : Geom M κ) (A : Finset (Cube M)) (a ρ : ℝ) (ha : 1 ≤ a) (hρ : 0 ≤ ρ) : Wts (Si (side M g.N)) ↥A := swL 0 (plA g A) (fun _ => a) ρ plA_ne (fun _ => ha) hρ

variable {ha : 1 ≤ a} {hρ : 0 ≤ ρ}

theorem sA_one [LamR] {q : ↥A} {x : Si (side M g.N)} (hx : up M g.N x = q.1) : (sA g A a ρ ha hρ).wt x {q} = a := by
  show (∏ i ∈ ({q} : Finset ↥A), a) * Real.exp (ρ * (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT (plA g A) x {q} : ℝ)) = a
  have h : netp dT (plA g A) x {q} = 0 := by
    refine Nat.le_zero.1 (Nat.sInf_le ⟨∅, sum_empty, fun i hi => ⟨x, ?_, Relation.ReflTransGen.refl⟩⟩)
    rw [mem_singleton.1 hi]; exact (mem_plA q x).2 hx
  rw [h, prod_singleton]; simp

theorem xS_congr {H : Finset (A0Var M)} {x : A0Var M → ℝ} {u : A0Var M} {b b' : ↥A → Bool} (h : ∀ h : own u ∈ A, b ⟨own u, h⟩ = b' ⟨own u, h⟩) : xS H A x b u = xS H A x b' u := by
  unfold xS
  refine if_congr (or_congr Iff.rfl ⟨?_, ?_⟩) rfl rfl
  · rintro ⟨q, h1, h2⟩
    have h3 : own u ∈ A := h2 ▸ q.2
    have h4 : (⟨own u, h3⟩ : ↥A) = q := Subtype.ext h2
    exact ⟨q, by rw [← h4, ← h h3, h4]; exact h1, h2⟩
  · rintro ⟨q, h1, h2⟩
    have h3 : own u ∈ A := h2 ▸ q.2
    have h4 : (⟨own u, h3⟩ : ↥A) = q := Subtype.ext h2
    exact ⟨q, by rw [← h4, h h3, h4]; exact h1, h2⟩

/-- a function of one label with switches: at the points over its cube it costs the number `a`. -/
theorem sw_one [LamR] {H : Finset (A0Var M)} {x : A0Var M → ℝ} {u : A0Var M} {p : Si (side M g.N)} (hp : up M g.N p = own u) (φ : ℝ → ℝ) {m : ℝ} (hm : |φ 0| ≤ m ∧ |φ (x u)| ≤ m) :
    ((sA g A a ρ ha hρ).swi).NB p (fun b => ((φ (xS H A x (fun q => (b q : Bool)) u) : ℝ) : ℂ)) (a * m) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hm.1
  have hb : ∀ b : ↥A → Bool, ‖((φ (xS H A x b u) : ℝ) : ℂ)‖ ≤ m := fun b => by
    rw [Complex.norm_real, Real.norm_eq_abs]; unfold xS
    split_ifs
    · exact hm.1
    · exact hm.2
  by_cases h : own u ∈ A
  · refine (Sys.NB.of_reads (s := (sA g A a ρ ha hρ).swi) p {(⟨own u, h⟩ : ↥A)} hm0 (fun b b' hbb => ?_) fun b => hb b).mono (le_of_eq ?_)
    · exact congrArg (fun t : ℝ => ((φ t : ℝ) : ℂ)) (xS_congr fun h' => hbb _ (mem_singleton_self _))
    · exact congrArg (· * m) (sA_one (ha := ha) (hρ := hρ) (q := ⟨own u, h⟩) hp)
  · refine ((Sys.NB.of_reads (s := (sA g A a ρ ha hρ).swi) p ∅ hm0 (fun b b' _ => ?_) fun b => hb b)).mono ?_
    · exact congrArg (fun t : ℝ => ((φ t : ℝ) : ℂ)) (xS_congr fun h' => absurd h' h)
    · rw [Sys.wt_empty, one_mul]; exact le_mul_of_one_le_left hm0 ha

theorem sA_H : SysH g.N 0 ρ ((sA g A a ρ ha hρ).swi) := netWts_lip (fun _ : ↥A => a) (ρ * (1 / 5 : ℝ) ^ (g.N - 0)) plA_ne (fun _ => ha) (mul_nonneg hρ (by positivity)) fun _ => Bool

end LhP

end

end PaperLean

end PartG

section PartH

/-! # Part H: the admissible families of the labels, and what the induction statement gives at the height 0 -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas
open AdS (Rf)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A₀ : RBase} {K cR Ct : ℝ} {n sR : ℕ} {hB : GeomB g sR}

theorem ite_any {p p' : Prop} (i : Decidable p) (i' : Decidable p') (h : p ↔ p') (a : ℝ) : @ite ℝ p i 0 a = @ite ℝ p' i' 0 a := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg fun h' => hp (h.2 h')]

/-- the number of the switches of the labels. -/
def RPar.aa (P : RPar g) (K Ct : ℝ) : ℝ := K ^ 2 * Ct * (P.tht Ct)⁻¹
/-- the size of the terms that were compared. -/
def RPar.ep0 (P : RPar g) (A₀ : RBase) (K : ℝ) : ℝ := Real.exp (-(A₀.γ / 200) * (K * P.LL 0))

/-- all facts at the height 0. -/
structure F0 (P : RPar g) (A₀ : RBase) (K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T : ℝ) : Prop where
  E : C1P.En P A₀ K cR Cd Cp c₁ cb cD Cc Ce
  B : Bs P A₀ K cR Ct A₀.k A₀.gM cs
  ind : P.RegInd A₀ K cR 0
  a1 : 1 ≤ RPar.aa P K Ct
  aV : RPar.aa P K Ct * P.PL Ct ≤ (Real.sqrt (P.p.eh 0))⁻¹
  e0 : 0 < P.p.eh 0
  PL1 : 1 ≤ P.PL Ct
  T2 : 2 ≤ T
  t1 : P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * (2 * T * (RPar.aa P K Ct * P.PL Ct)) ≤ A₀.k.c₂
  t2 : A₀.k.Cm * (P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * (2 * T * (RPar.aa P K Ct * P.PL Ct))) ≤ cD
  t3 : A₀.k.Cm * (P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * (RPar.aa P K Ct * P.PL Ct)) ≤ cR
  t4 : 4 * (1 / T) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) / P.p.e₀ ^ 2 ≤ CT
  t5 : 2 * (1 / T) ^ 2 * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) / P.p.e₀ ^ 2 ≤ Real.exp (3 * P.LL 0)
  c1 : P.p.x₀ * 5 ^ (g.N - 0) ≤ A₀.k.c₀ / 5
  c2 : P.p.eh 0 * P.PL Ct ≤ A₀.k.c₁
  c3 : 2 * (A₀.k.Cm * (P.p.eh 0 * P.PL Ct)) ≤ P.Omg K 0
  c4 : Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) * Real.exp (-(A₀.gM / 2) * (P.rh 0 / 8 : ℕ)) / P.p.e₀ ^ 2 ≤ 1
  r0 : 0 < P.rho
  r1 : P.PL Ct / P.rho ≤ 1 / 2
  r2 : RPar.aa P K Ct * (2 * (P.PL Ct / P.rho)) ≤ 1

variable {Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ}

namespace F0
variable (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T)
include H

theorem γ0 : 0 < A₀.γ := H.E.N.ok.γ_pos
theorem γ1 : 64 * A₀.γ ≤ A₀.gM := H.E.N.ok.γ_le
theorem gM1 : A₀.gM ≤ 1 := H.E.N.ok.gM_le
theorem γ3 : 0 ≤ A₀.γ / 3 := by have := H.γ0; positivity
theorem γ20 : 0 ≤ A₀.γ / 20 := by have := H.γ0; positivity
theorem PL0 : 0 ≤ P.PL Ct := zero_le_one.trans H.PL1
theorem V0 : 0 < RPar.aa P K Ct * P.PL Ct := mul_pos (zero_lt_one.trans_le H.a1) (zero_lt_one.trans_le H.PL1)
theorem PLV : P.PL Ct ≤ RPar.aa P K Ct * P.PL Ct := le_mul_of_one_le_left H.PL0 H.a1

/-- the switches of the labels of the cubes of `A`. -/
abbrev _root_.PaperLean.LhP.SA (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (A : Finset (Cube M)) : Wts (Si (side M g.N)) ↥A := sA g A (RPar.aa P K Ct) (A₀.γ / 3) H.a1 H.γ3

theorem ba0 : ShQ.Ba P.p A₀.k A₀.gM 0 := H.E.N.ba (Nat.zero_le _)

theorem F3' : MinF3 P.p.δ P.p.Mc A₀.gM A₀.k := by rw [H.E.N.good.hδ, H.E.N.good.hMc]; exact H.E.N.ok.F3

theorem sys (A : Finset (Cube M)) : SysH g.N 0 A₀.gM (SA H A).swi := CoP.sys_mono sA_H (by have := H.γ0; have := H.γ1; linarith)

theorem admSys (A : Finset (Cube M)) (J : Fam g) : AdmSys A₀.γ 0 (SA H A).swi J (A₀.γ / 20) H.γ20 := by
  refine ⟨le_rfl, ?_⟩
  have h1 : (SA H A).swi.Lip dT 1 (A₀.γ / 3 * (1 / 5 : ℝ) ^ (g.N - 0)) := sA_H
  have h2 : (regW 0 J (A₀.γ / 20) H.γ20).swi.Lip dT 1 (A₀.γ / 20 * (1 / 5 : ℝ) ^ (g.N - 0)) := netWts_lip _ _ (fun c : ↥J => plW_ne c.1) (fun _ => le_refl 1) (mul_nonneg H.γ20 (by positivity)) fun _ => Bool
  have h3 := (prodNB (SA H A).swi (regW 0 J (A₀.γ / 20) H.γ20).swi (fun _ => 0)).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one h1 h2
  have h4 : SysH g.N 0 (A₀.γ / 3 + A₀.γ / 20) (sysJ 0 (SA H A).swi J (A₀.γ / 20) H.γ20) := by
    have e : (A₀.γ / 3 + A₀.γ / 20) * (1 / 5 : ℝ) ^ (g.N - 0) = A₀.γ / 3 * (1 / 5 : ℝ) ^ (g.N - 0) + A₀.γ / 20 * (1 / 5 : ℝ) ^ (g.N - 0) := by ring
    unfold SysH
    rw [e]
    rw [mul_one] at h3
    exact h3
  exact CoP.sys_mono h4 (by have := H.γ0; linarith)

variable {K₁ J : Finset (P.cmp n sR hB).C} {A : Finset (Cube M)} {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c}

theorem lab_le (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {u : A0Var M} (hu : u ∉ (P.cmp n sR hB).HH (K₁ ∪ J)) : |labF P n (K₁ ∪ J) x w u| ≤ P.PL Ct := by
  rw [IsP.labF_out x w hu]; exact hx u

/-- **the labels with switches are admissible.** -/
theorem adm (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) :
    P.Adm K cR 1 0 (SA H A).swi (famS P n K₁) (famS P n J) (heldF P n (K₁ ∪ J) w) fun b k => yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (b q : Bool)) k := by
  obtain ⟨hσ, h1, h2, h3⟩ := h
  have hF := IsP.isF hσ
  have hU : famS P n K₁ ∪ famS P n J = famS P n (K₁ ∪ J) := famS_union.symm
  have := (H.B.st (famS P n K₁) (famS P n J) (by rw [hU]; exact hF) (famS_dis hdis) (heldF P n (K₁ ∪ J) w) (labF P n (K₁ ∪ J) x w)
    (fun u hu => by rw [hU, lab_far] at hu; exact H.lab_le ⟨hσ, h1, h2, h3⟩ hx hu) (by rw [hU]; exact h1) (by rw [hU]; exact h2)).2 A (fun c hc => by
      rw [hU] at hc
      obtain ⟨c', hc', rfl⟩ := mem_famS.1 hc
      exact hAd.mono_right fun q hq => (IsP.mem_WW _).2 ⟨c', hc', hq⟩) (fun _ => RPar.aa P K Ct) (fun _ => H.a1) H.γ3 (fun q u hu => ?_)
  · refine Eq.mp (congrArg (P.Adm K cR 1 0 (SA H A).swi (famS P n K₁) (famS P n J) (heldF P n (K₁ ∪ J) w)) (funext fun b => funext fun k => ?_)) this
    exact congrArg (conf (n := M) (P.p.eh 0) P.rho) (funext fun u => ite_any _ _ Iff.rfl _)
  · have hu' : u ∉ (P.cmp n sR hB).HH (K₁ ∪ J) := fun h4 => by
      obtain ⟨c, hc, h5⟩ := (IsP.mem_HH u).1 h4
      exact disjoint_left.1 hAd q.2 ((IsP.mem_WW _).2 ⟨c, hc, by rw [← hu]; exact IsP.Rc_sub c h5⟩)
    exact (mul_le_mul_of_nonneg_left (H.lab_le ⟨hσ, h1, h2, h3⟩ hx hu') (zero_le_one.trans H.a1)).trans H.aV

/-! ## the height 0 of the induction statement -/

omit H in
theorem q_ovW {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) : ∀ c ∈ famS P n J, (q : Si (side M 0)) ∉ ovW 0 c := fun c hc h => by
  obtain ⟨c', hc', rfl⟩ := mem_famS.1 hc
  exact hq c' hc' (VeP.mem_ovW.1 h)

/-- **the bounds of energy and interaction**, at a cube that is not removed. -/
theorem ind1 (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g)
    (hR : (q : Si (side M 0)) ∉ RR (famS P n K₁) 0) {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    (sysJ 0 (SA H A).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => (((P.Fh 0).WS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q : ℝ) : ℂ)) K ∧
    (sysJ 0 (SA H A).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => (((P.Fh 0).mS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q : ℝ) : ℂ)) (Real.exp (3 * P.LL 0)) ∧
    ((∀ z ∈ RR (famS P n K₁) 0, P.rh 0 ≤ dT (q : Si (side M 0)) z) →
      (sysJ 0 (SA H A).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => (((P.Fh 0).mS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q -
        P.eLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) q : ℝ) : ℂ)) (RPar.ep0 P A₀ K) ∧
      (sysJ 0 (SA H A).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => (((P.Fh 0).WS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q -
        P.wLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) q : ℝ) : ℂ)) (RPar.ep0 P A₀ K)) := by
  have hF := IsP.isF h.1
  have hU : famS P n K₁ ∪ famS P n J = famS P n (K₁ ∪ J) := famS_union.symm
  have hG := H.E.N.good
  have hrh : ∀ i, 1 ≤ P.rh i := fun i => by
    have h0 := H.E.N.rh100 0 (Nat.zero_le _)
    exact le_trans (by omega : 1 ≤ P.rh 0) (monotone_nat_of_le_succ hG.rh_mono (Nat.zero_le i))
  exact H.ind.C1 (famS P n K₁) (famS P n J) (heldF P n (K₁ ∪ J) w) (SA H A).swi (A₀.γ / 20) H.γ20 _ (by rw [hU]; exact hF) (famS_dis hdis) (H.admSys A _) (H.adm hdis hAd h hx) q hR (q_ovW hq)
    (C1P.miss0 hG hrh H.B.N0 hR) p hp

/-! ## the reference of the labels near a cube that is far from the regions -/

omit H in
theorem dT_self' {m : ℕ} [NeZero m] (z : Si m) : dT z z = 0 := MiP.dT_self z

/-- near `q` there is no removed label. -/
theorem far_lab (hσ : (P.cmp n sR hB).Sep (K₁ ∪ J)) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) (hfar : ∀ z ∈ R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z) {u : A0Var M} (hu : dT (own u : Si (side M 0)) (q : Si (side M 0)) ≤ P.rh 0) :
    u ∉ (P.cmp n sR hB).HH (K₁ ∪ J) := fun h => by
  obtain ⟨c, hc, h1⟩ := (IsP.mem_HH u).1 h
  rcases mem_union.1 hc with h2 | h2
  · have h3 := hfar (own u) (mem_R0.2 ⟨c, h2, h1⟩)
    have h4 : dT (q : Si (side M 0)) (own u) ≤ P.rh 0 := (MiP.dT_comm _ _).trans_le hu
    exact absurd h3 (not_lt.2 h4)
  · refine hq c h2 ((SbP.mem_enl _ _ _).2 ⟨own u, h1, ?_⟩)
    have h3 : dT (q : Si (side M 0)) (own u) ≤ P.rh 0 := (MiP.dT_comm _ _).trans_le hu
    rw [H.B.rw4, ← H.B.r0]
    exact h3.trans (by omega)

omit H in
theorem zS_xS {z : A0Var M → ℝ} {S : Finset (A0Var M)} {J' : Fam g} {b : ↥A → Bool} {k : ↥J' → Bool} {u : A0Var M} (hS : u ∉ S) (hJ : ∀ c ∈ J', u ∉ lab (c.RN g.N g.bx g.ρf)) (hz : z u = x u) : xS S A x b u = zS J' A z b k u := by
  unfold xS zS
  rw [hz]
  refine ite_any _ _ ?_ _
  constructor
  · rintro (h | h)
    · exact absurd h hS
    · exact Or.inr h
  · rintro (⟨c, -, h⟩ | h)
    · exact absurd h (hJ _ c.2)
    · exact Or.inr h

omit H in
/-- the critical configuration of the retained labels, as a family over the switches. -/
def FF0 (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (S : Finset (A0Var M)) (A : Finset (Cube M)) (x : A0Var M → ℝ) (b : (SA H A).swi.Om) : FF M g.N := Fv P.p (P.p.eh 0) fun u => ((xS S A x (fun q => (b q : Bool)) u : ℝ) : ℂ)

theorem xS_le (hx : ∀ u, |x u| ≤ P.PL Ct) (S : Finset (A0Var M)) (b : ↥A → Bool) (u : A0Var M) : |xS S A x b u| ≤ P.PL Ct := by
  unfold xS
  split_ifs
  · rw [abs_zero]; exact H.PL0
  · exact hx u

theorem xS_NB (hx : ∀ u, |x u| ≤ P.PL Ct) (S : Finset (A0Var M)) (u : A0Var M) (p : Si (side M g.N)) (hp : prj g.N 0 p = own u) :
    (SA H A).swi.NB p (fun b => ((xS S A x (fun q => (b q : Bool)) u : ℝ) : ℂ)) (RPar.aa P K Ct * P.PL Ct) := by
  have hp' : up M g.N p = own u := by rw [← ShQ.up_prj (Nat.zero_le _) p, hp]; rfl
  exact sw_one hp' (fun t => t) ⟨by rw [abs_zero]; exact H.PL0, hx u⟩

theorem Rf0 (hx : ∀ u, |x u| ≤ P.PL Ct) (S : Finset (A0Var M)) : Rf P.p 0 (SA H A).swi (FF0 H S A x) cR := by
  have hV := H.V0
  have h1 : P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * (RPar.aa P K Ct * P.PL Ct) ≤ A₀.k.c₂ := by
    refine le_trans ?_ H.t1
    have h2 : RPar.aa P K Ct * P.PL Ct ≤ 2 * T * (RPar.aa P K Ct * P.PL Ct) := by nlinarith [H.T2]
    have := mul_le_mul_of_nonneg_left h2 H.e0.le
    linarith
  obtain ⟨a1, -, a3⟩ := Fv_fam H.ba0 (H.sys A) H.e0.le hV.le h1 (v := fun (b : (SA H A).swi.Om) u => ((xS S A x (fun q => (b q : Bool)) u : ℝ) : ℂ)) fun u p hp => H.xS_NB hx S u p hp
  exact ⟨a1, fun b => Fv_real H.ba0 H.e0.le hV.le h1 fun u => (H.xS_le hx S _ u).trans H.PLV, MiP.FBd.mono' a3 H.t3⟩

theorem cur0 (hx : ∀ u, |x u| ≤ P.PL Ct) (S : Finset (A0Var M)) (b : (SA H A).swi.Om) (r : Pl (side M g.N)) : ‖cur (FF0 H S A x b).α r‖ ≤ P.Omg K 0 * (1 / 25 : ℝ) ^ (g.N - 0) := by
  have h1 : P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * P.PL Ct ≤ A₀.k.c₂ := by
    refine le_trans ?_ H.t1
    have h2 : P.PL Ct ≤ 2 * T * (RPar.aa P K Ct * P.PL Ct) := H.PLV.trans (by nlinarith [H.T2, H.V0])
    have := mul_le_mul_of_nonneg_left h2 H.e0.le
    linarith
  exact (cur_lab H.ba0 H.F3' H.e0.le H.PL0 H.c1 H.c2 h1 (v := fun u => ((xS S A x (fun q => (b q : Bool)) u : ℝ) : ℂ)) (fun u => by rw [Complex.norm_real]; exact H.xS_le hx S _ u) r).trans (mul_le_mul_of_nonneg_right H.c3 (by positivity))

/-- the reference of the labels is a reference of the configurations of all states. -/
theorem ref0 (hσ : (P.cmp n sR hB).Sep (K₁ ∪ J)) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) (hfar : ∀ z ∈ R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z) (b : (SA H A).swi.Om) (k : ↥(famS P n J) → Bool) :
    P.IsRef 0 (FF0 H ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (b q : Bool)) k) (fun _ => 0) (q : Si (side M 0)) (P.rh 0) := by
  have h1 : P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * P.PL Ct ≤ A₀.k.c₂ := by
    refine le_trans ?_ H.t1
    have h2 : P.PL Ct ≤ 2 * T * (RPar.aa P K Ct * P.PL Ct) := H.PLV.trans (by nlinarith [H.T2, H.V0])
    have := mul_le_mul_of_nonneg_left h2 H.e0.le
    linarith
  refine isRef_lab H.ba0 H.e0 H.PL0 h1 (H.xS_le hx _ _) fun u hu => ?_
  have h2 := H.far_lab hσ hq hfar hu
  refine zS_xS h2 (fun c hc h3 => h2 ?_) (IsP.labF_out x w h2)
  obtain ⟨c', hc', rfl⟩ := mem_famS.1 hc
  exact (IsP.mem_HH u).2 ⟨c', mem_union_right _ hc', (IsP.mem_lab _ u).1 h3⟩

/-- the hole-free functions do not depend on the states of the regions; the energy is near the energy of the retained labels. -/
theorem hf0 (hσ : (P.cmp n sR hB).Sep (K₁ ∪ J)) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) (hfar : ∀ z ∈ R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z) :
    (∀ (b : ↥A → Bool) (k : ↥(famS P n J) → Bool), P.eLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) q = P.eLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b fun _ => false) q ∧
      P.wLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) q = P.wLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b fun _ => false) q) ∧
    ∀ (k : ↥(famS P n J) → Bool) (p : Si (side M g.N)), prj g.N 0 p = (q : Si (side M 0)) → (SA H A).swi.NB p (fun b => ((enR P.p (P.p.eh 0) q (xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x fun q => (b q : Bool)) - P.eLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (b q : Bool)) k) q : ℝ) : ℂ)) 1 := by
  have hγ := H.γ0
  have hγ1 := H.γ1
  have hR := H.Rf0 (A := A) hx ((P.cmp n sR hB).HH (K₁ ∪ J))
  have hc : ∀ b (r : Pl (side M g.N)), dT (prj g.N 0 r.1) (q : Si (side M 0)) ≤ P.rh 0 / 2 → ‖cur (FF0 H ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b).α r‖ ≤ P.Omg K 0 * (1 / 25 : ℝ) ^ (g.N - 0) := fun b r _ => H.cur0 hx _ b r
  have hE := (H.E.X.cE 0 (Nat.zero_le _)).loc
  have hW := (H.E.X.cW 0 (Nat.zero_le _)).loc
  have hSγ : SysH g.N 0 A₀.γ (SA H A).swi := CoP.sys_mono sA_H (by linarith)
  have v1 := fun k => H.E.N.val (Nat.zero_le _) H.E.N.ok.gM_pos le_rfl hE (H.sys A) hR hc (fun b => H.ref0 (w := w) hσ hx hq hfar b k)
  have v2 := fun k => H.E.N.val (Nat.zero_le _) hγ (by linarith) hW hSγ hR hc (fun b => H.ref0 (w := w) hσ hx hq hfar b k)
  refine ⟨fun b k => ⟨?_, ?_⟩, fun k p hp => ?_⟩
  · exact congrArg (fun z : ℂ => z.re / P.p.e₀ ^ 2) (((v1 k).1 b).trans ((v1 fun _ => false).1 b).symm)
  · exact congrArg Complex.re (((v2 k).1 b).trans ((v2 fun _ => false).1 b).symm)
  · have h1 := (v1 k).2.2 (A₀.gM / 2) (by linarith) (by linarith) (CoP.sys_mono sA_H (by linarith)) p hp
    refine ((C1P.nb_div H.E.N.good.e_pos h1).congr fun b => ?_).mono H.c4
    refine congrArg (fun t : ℝ => (t : ℂ)) ?_
    rw [Complex.sub_re, sub_div]
    rfl

end F0

end LhP

end

end PaperLean

end PartH

section PartI

/-! # Part I: the norms of the terms of the first kind, case by case -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas
open AdS (Rf)

theorem log_le {t : ℝ} (h : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  have h1 := abs_le.1 h
  have hp : 0 < 1 + t := by linarith [h1.1]
  rw [abs_le]
  constructor
  · have h2 := Real.one_sub_inv_le_log_of_pos hp
    have h3 : -(2 * |t|) ≤ 1 - (1 + t)⁻¹ := by
      have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
      rw [e, le_div_iff₀ hp]
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; nlinarith
      · rw [abs_of_nonpos ht]; nlinarith [h1.1]
    linarith
  · have h2 := Real.log_le_sub_one_of_pos hp
    have := le_abs_self t
    have := abs_nonneg t
    linarith

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A₀ : RBase} {K cR Ct : ℝ} {n sR : ℕ} {hB : GeomB g sR} {Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ}

namespace F0
variable (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T)
include H

variable {K₁ J : Finset (P.cmp n sR hB).C} {A : Finset (Cube M)} {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c}

theorem ep1 : RPar.ep0 P A₀ K ≤ 1 := by
  unfold RPar.ep0
  refine Real.exp_le_one_iff.2 ?_
  have h1 := H.γ0
  have h2 := H.E.N.K1
  have h3 := GeP.LL_ge H.E.N.good (Nat.zero_le g.N)
  have : 0 ≤ A₀.γ / 200 * (K * P.LL 0) := by positivity
  linarith

/-- a function of the labels only, in the product system. -/
theorem lift {J' : Fam g} {p : Si (side M g.N)} {F : (SA H A).swi.Om → ℂ} {B : ℝ} (h : (SA H A).swi.NB p F B) : (sysJ 0 (SA H A).swi J' (A₀.γ / 20) H.γ20).NB p (fun ω => F (ordO ω)) B := NeP.fst_NB h

theorem log_NB (hx : ∀ u, |x u| ≤ P.PL Ct) (S : Finset (A0Var M)) {q : Cube M} {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    (SA H A).swi.NB p (fun b => ((Real.log (1 + xS S A x (fun q => (b q : Bool)) (Sum.inl q) / P.rho) : ℝ) : ℂ)) 1 := by
  have hp' : up M g.N p = own (Sum.inl q : A0Var M) := by rw [← ShQ.up_prj (Nat.zero_le _) p, hp]; rfl
  refine (sw_one hp' (fun t => Real.log (1 + t / P.rho)) (m := 2 * (P.PL Ct / P.rho)) ⟨?_, ?_⟩).mono H.r2
  · have h1 : 0 ≤ P.PL Ct / P.rho := div_nonneg H.PL0 H.r0.le
    simp only [zero_div, add_zero, Real.log_one, abs_zero]; positivity
  · have h1 : |x (Sum.inl q) / P.rho| ≤ P.PL Ct / P.rho := by
      rw [abs_div, abs_of_pos H.r0]
      exact div_le_div_of_nonneg_right (hx _) H.r0.le
    exact (log_le (h1.trans H.r1)).trans (by linarith)

/-- the second order part of the energy, and the rest, in the norms. -/
theorem en_NB (hx : ∀ u, |x u| ≤ P.PL Ct) (S : Finset (A0Var M)) {q : Cube M} {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    (SA H A).swi.NB p (fun b => ((enR P.p (P.p.eh 0) q (xS S A x fun q => (b q : Bool)) - P.Qq q (xS S A x fun q => (b q : Bool)) : ℝ) : ℂ)) CT ∧
      (SA H A).swi.NB p (fun b => ((P.Qq q (xS S A x fun q => (b q : Bool)) : ℝ) : ℂ)) (Real.exp (3 * P.LL 0)) := by
  have hE := (H.E.X.cE 0 (Nat.zero_le _)).loc
  obtain ⟨h1, h2⟩ := tay_main H.ba0 hE H.E.N.good.e_pos (H.sys A) H.e0.le H.V0 H.T2 H.t1 H.t2 (v := fun (b : (SA H A).swi.Om) => xS S A x fun q => (b q : Bool)) (fun u p hp => H.xS_NB hx S u p hp) hp
  refine ⟨(h1.congr fun b => ?_).mono H.t4, (h2.congr fun b => ?_).mono H.t5⟩
  · rw [Qq_eq H.e0]
  · rw [Qq_eq H.e0]

/-- the first two bounds together, and the second order part: the crude bound. -/
theorem crude (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) (hKL : K ≤ Real.exp (3 * P.LL 0))
    {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    (sysJ 0 (SA H A).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => (((if (q : Si (side M 0)) ∈ RR (famS P n K₁) 0 then 0 else (P.Fh 0).mS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q +
      (P.Fh 0).WS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q) - P.Qq q (xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x fun q => (ordO ω q : Bool)) : ℝ) : ℂ)) (3 * Real.exp (3 * P.LL 0)) := by
  have h2 := H.lift (J' := famS P n J) (H.en_NB (A := A) hx ((P.cmp n sR hB).HH (K₁ ∪ J)) hp).2
  have he := Real.exp_pos (3 * P.LL 0)
  by_cases hR : (q : Si (side M 0)) ∈ RR (famS P n K₁) 0
  · refine (h2.neg.congr fun ω => ?_).mono (by linarith)
    rw [if_pos hR, zero_sub, Complex.ofReal_neg]
  · obtain ⟨a1, a2, -⟩ := H.ind1 hdis hAd h hx hq hR hp
    refine (((a2.add a1).sub h2).congr fun ω => ?_).mono (by linarith)
    rw [if_neg hR, Complex.ofReal_sub, Complex.ofReal_add]

/-- the differences to the hole-free functions, far from the regions that are present. -/
theorem fine (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g)
    (hfar : ∀ z ∈ R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z) {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    (q : Si (side M 0)) ∉ RR (famS P n K₁) 0 ∧ q ∉ K₁.biUnion (fun c => c.1.RN g.N g.bx g.ρf) ∧
    (sysJ 0 (SA H A).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => (((P.Fh 0).mS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q -
        P.eLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) q : ℝ) : ℂ)) (RPar.ep0 P A₀ K) ∧
      (sysJ 0 (SA H A).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => (((P.Fh 0).WS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q -
        P.wLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) q : ℝ) : ℂ)) (RPar.ep0 P A₀ K) ∧
      (sysJ 0 (SA H A).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => (((P.Fh 0).WS (stK (famS P n K₁) (famS P n J) (kapO ω)) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (ordO ω q : Bool)) (kapO ω)) (heldF P n (K₁ ∪ J) w) q : ℝ) : ℂ)) K := by
  have hσ₁ : (P.cmp n sR hB).Sep K₁ := sep_mono h.1 subset_union_left
  have h0 : (q : Si (side M 0)) ∉ R0 (famS P n K₁) := fun h3 => by
    have := hfar _ h3
    rw [MiP.dT_self] at this
    exact Nat.not_lt_zero _ this
  have hR : (q : Si (side M 0)) ∉ RR (famS P n K₁) 0 := fun h3 => h0 (RR_R0 hσ₁ h3)
  obtain ⟨a1, -, a3⟩ := H.ind1 hdis hAd h hx hq hR hp
  obtain ⟨b1, b2⟩ := a3 fun z hz => (hfar z (RR_R0 hσ₁ hz)).le
  refine ⟨hR, fun h3 => h0 ?_, b1, b2, a1⟩
  obtain ⟨c, hc, h4⟩ := mem_biUnion.1 h3
  exact mem_R0.2 ⟨c, hc, h4⟩

/-- the value of the functions at the vacuum. -/
theorem v0_le (w : ∀ c, (P.cmp n sR hB).Om c) (q : Cube M) : |P.v0 q| ≤ K + 2 := by
  have hx : ∀ u : A0Var M, |(0 : A0Var M → ℝ) u| ≤ P.PL Ct := fun u => by simpa using H.PL0
  have ha : admF P n K (P.PL Ct) (∅ ∪ ∅ : Finset (P.cmp n sR hB).C) 0 w := by rw [union_empty]; exact (isAdm H.B H.γ0).empty _ _
  have hd : Disjoint (∅ : Finset (P.cmp n sR hB).C) ∅ := disjoint_empty_left _
  have hA : Disjoint (∅ : Finset (Cube M)) ((P.cmp n sR hB).WW (∅ ∪ ∅)) := disjoint_empty_left _
  have hq : ∀ c ∈ (∅ : Finset (P.cmp n sR hB).C), q ∉ c.1.WW g := fun c hc => absurd hc (notMem_empty c)
  have hfar : ∀ z ∈ R0 (famS P n (∅ : Finset (P.cmp n sR hB).C)), P.rh 0 < dT (q : Si (side M 0)) z := fun z hz => by
    obtain ⟨c, hc, -⟩ := mem_R0.1 hz
    exact absurd hc (notMem_empty c)
  have hp := MiP.prj_lft H.ba0.hi (q : Si (side M 0))
  obtain ⟨-, -, f1, -, f3⟩ := H.fine hd hA ha hx hq hfar hp
  obtain ⟨-, f4⟩ := H.hf0 (w := w) (A := ∅) ha.1 hx hq hfar
  let b₀ : (SA H (∅ : Finset (Cube M))).swi.Om := fun _ => (true : Bool)
  let ω₀ : (sysJ 0 (SA H (∅ : Finset (Cube M))).swi (famS P n (∅ : Finset (P.cmp n sR hB).C)) (A₀.γ / 20) H.γ20).Om := pairO (s := (SA H (∅ : Finset (Cube M))).swi) (s' := (regW 0 (famS P n (∅ : Finset (P.cmp n sR hB).C)) (A₀.γ / 20) H.γ20).swi) b₀ fun _ => (false : Bool)
  have g1 := f1.norm_le ω₀
  have g3 := f3.norm_le ω₀
  have g4 := (f4 (kapO ω₀) _ hp).norm_le b₀
  rw [Complex.norm_real, Real.norm_eq_abs] at g1 g3 g4
  have e0 : ∀ S : Finset (A0Var M), xS S (∅ : Finset (Cube M)) (0 : A0Var M → ℝ) (fun q => (b₀ q : Bool)) = 0 := fun S => funext fun u => by unfold xS; split_ifs <;> rfl
  have e1 : enR P.p (P.p.eh 0) q (xS ((P.cmp n sR hB).HH (∅ ∪ ∅)) (∅ : Finset (Cube M)) (0 : A0Var M → ℝ) fun q => (b₀ q : Bool)) = 0 := by
    rw [e0]
    unfold enR
    have : (fun u => (((0 : A0Var M → ℝ) u : ℝ) : ℂ)) = (0 : A0Var M → ℂ) := funext fun u => by simp
    rw [this, Fv_zero H.ba0, mE_vac (Nat.zero_le _) q]; simp
  rw [e1] at g4
  have e2 : yS P (famS P n (∅ : Finset (P.cmp n sR hB).C)) (∅ : Finset (Cube M)) (labF P n (∅ ∪ ∅) (0 : A0Var M → ℝ) w) (fun q => (ordO ω₀ q : Bool)) (kapO ω₀) = P.vac0 := by
    refine congrArg (conf (n := M) (P.p.eh 0) P.rho) (funext fun u => ?_)
    unfold zS
    have h1 : labF P n (∅ ∪ ∅) (0 : A0Var M → ℝ) w u = 0 := by
      refine IsP.labF_out (P := P) (n := n) (hB := hB) (σ := ∅ ∪ ∅) (0 : A0Var M → ℝ) w fun h2 => ?_
      obtain ⟨c, hc, -⟩ := (IsP.mem_HH _).1 h2
      exact absurd hc (by rw [union_empty]; exact notMem_empty c)
    rw [h1]; split_ifs <;> rfl
  have e3 : stK (famS P n (∅ : Finset (P.cmp n sR hB).C)) (famS P n (∅ : Finset (P.cmp n sR hB).C)) (kapO ω₀) = (∅ : Fam g) := by
    ext c
    rw [AdS.mem_stK]
    constructor
    · rintro (h | ⟨c', -, -⟩)
      · obtain ⟨c', hc', -⟩ := mem_famS.1 h
        exact absurd hc' (notMem_empty c')
      · obtain ⟨c'', hc'', -⟩ := mem_famS.1 c'.2
        exact absurd hc'' (notMem_empty c'')
    · exact fun h => absurd h (notMem_empty c)
  have e4 := LaP.Fh_rd P (Nat.zero_le g.N) (∅ : Fam g) ⟨fun s hs => absurd hs (notMem_empty s), fun s hs => absurd hs (notMem_empty s)⟩ P.vac0 (heldF P n (∅ ∪ ∅ : Finset (P.cmp n sR hB).C) w) (fun _ => 0) (fun i _ hi x hx => by
    exfalso
    have hHO : HO (∅ : Fam g) i = ∅ := by rw [GeP.HO_union (σ := (∅ : Fam g)) ⟨fun s hs => absurd hs (notMem_empty s), fun s hs => absurd hs (notMem_empty s)⟩ hi, biUnion_empty]
    rw [hHO] at hx; exact notMem_empty x hx)
  have g4' : |0 - P.eLh 0 (yS P (famS P n (∅ : Finset (P.cmp n sR hB).C)) (∅ : Finset (Cube M)) (labF P n (∅ ∪ ∅) (0 : A0Var M → ℝ) w) (fun q => (ordO ω₀ q : Bool)) (kapO ω₀)) q| ≤ 1 := g4
  rw [e2] at g1 g3 g4'
  rw [e3, e4.1] at g1
  rw [e3, e4.2.1] at g3
  unfold RPar.v0
  have h5 := H.ep1
  rw [abs_le] at g1 g3 g4' ⊢
  constructor <;> linarith [g1.1, g1.2, g3.1, g3.2, g4'.1, g4'.2]

/-! ## mixed differences, case by case -/

omit H in
theorem mxd_indep {Φ Ψ : (↥A → Bool) → (↥(famS P n J) → Bool) → ℝ} (h0 : J.Nonempty ∨ A.Nonempty) (hG : ∃ G : (↥A → Bool) → ℝ, (∀ b k, Φ b k = Ψ b k + G b) ∧ (J.Nonempty ∨ ∃ c, ∀ b, G b = c)) :
    (mxd A J fun A' K' => Φ (bA A A') (kJ J K')) = mxd A J fun A' K' => Ψ (bA A A') (kJ J K') := by
  obtain ⟨G, h1, h2⟩ := hG
  have e : (fun (A' : Finset (Cube M)) (K' : Finset (P.cmp n sR hB).C) => Φ (bA A A') (kJ J K')) = fun A' K' => Ψ (bA A A') (kJ J K') + G (bA A A') := funext fun A' => funext fun K' => h1 _ _
  rw [e, mxd_add]
  rcases h2 with h2 | ⟨c, h2⟩
  · rw [mxd_noJ h2 fun A' => G (bA A A'), add_zero]
  · have : (fun (A' : Finset (Cube M)) (_ : Finset (P.cmp n sR hB).C) => G (bA A A')) = fun _ _ => c := funext fun A' => funext fun K' => h2 _
    rw [this]
    rcases h0 with h0 | h0
    · rw [mxd_noJ h0 fun _ => c, add_zero]
    · rw [mxd_noA h0 fun _ => c, add_zero]

/-- near a region that is present. -/
theorem mxd_near (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) (hKL : K ≤ Real.exp (3 * P.LL 0))
    (h0 : J.Nonempty ∨ A.Nonempty) (hqA : q ∉ A) {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    |mxd A J fun A' K' => PhA P n sR hB K₁ J A x w q (bA A A') (kJ J K')| * ((SA H A).wt p univ * (regW 0 (famS P n J) (A₀.γ / 20) H.γ20).wt p univ) ≤ 2 ^ (A.card + J.card) * (3 * Real.exp (3 * P.LL 0)) := by
  have hc := H.crude hdis hAd h hx hq hKL hp
  have key := mxd_NB (Φ := fun b k => (if (q : Si (side M 0)) ∈ RR (famS P n K₁) 0 then 0 else (P.Fh 0).mS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q + (P.Fh 0).WS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q) - P.Qq q (xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b)) hc
  refine le_trans (le_of_eq ?_) key
  congr 2
  refine mxd_indep (Φ := PhA P n sR hB K₁ J A x w q) (Ψ := fun b k => (if (q : Si (side M 0)) ∈ RR (famS P n K₁) 0 then 0 else (P.Fh 0).mS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q + (P.Fh 0).WS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q) - P.Qq q (xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b)) h0 ⟨fun _ => -(if (q : Si (side M 0)) ∈ RR (famS P n K₁) 0 then 0 else P.v0 q) - if q ∈ K₁.biUnion (fun c => c.1.RN g.N g.bx g.ρf) then 0 else Real.log (1 + xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x (fun _ => true) (Sum.inl q) / P.rho), fun b k => ?_, Or.inr ⟨_, fun b => rfl⟩⟩
  unfold PhA
  rw [xS_congr (b := b) (b' := fun _ => true) (u := Sum.inl q) fun h' => absurd h' hqA]
  split_ifs <;> ring

/-- far from the regions that are present, with a difference over a region. -/
theorem mxd_farJ (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g)
    (hfar : ∀ z ∈ R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z) (h0 : J.Nonempty) {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    |mxd A J fun A' K' => PhA P n sR hB K₁ J A x w q (bA A A') (kJ J K')| * ((SA H A).wt p univ * (regW 0 (famS P n J) (A₀.γ / 20) H.γ20).wt p univ) ≤ 2 ^ (A.card + J.card) * (2 * RPar.ep0 P A₀ K) := by
  obtain ⟨hR, hN, f1, f2, -⟩ := H.fine hdis hAd h hx hq hfar hp
  obtain ⟨g1, -⟩ := H.hf0 (w := w) (A := A) h.1 hx hq hfar
  have hc := ((f1.add f2).congr fun ω => by rw [← Complex.ofReal_add]).mono (le_of_eq (two_mul _).symm)
  have key := mxd_NB (Φ := fun b k => ((P.Fh 0).mS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q - P.eLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) q) + ((P.Fh 0).WS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q - P.wLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) q)) hc
  refine le_trans (le_of_eq ?_) key
  congr 2
  refine mxd_indep (Φ := PhA P n sR hB K₁ J A x w q) (Ψ := fun b k => ((P.Fh 0).mS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q - P.eLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) q) + ((P.Fh 0).WS (stK (famS P n K₁) (famS P n J) k) (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) (heldF P n (K₁ ∪ J) w) q - P.wLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) q)) (Or.inl h0) ⟨fun b => P.eLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b fun _ => false) q + P.wLh 0 (yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b fun _ => false) q - P.v0 q
    - P.Qq q (xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b) - Real.log (1 + xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b (Sum.inl q) / P.rho), fun b k => ?_, Or.inl h0⟩
  unfold PhA
  beta_reduce
  rw [if_neg hR, if_neg hN, (g1 b k).1, (g1 b k).2]
  ring

/-- far from the regions, without regions among the differences: the whole term is bounded. -/
theorem nb_far0 (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ ∅))) (h : admF P n K (P.PL Ct) (K₁ ∪ ∅) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M}
    (hfar : ∀ z ∈ R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z) {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    |mxd A (∅ : Finset (P.cmp n sR hB).C) fun A' K' => PhA P n sR hB K₁ ∅ A x w q (bA A A') (kJ ∅ K')| * (SA H A).wt p univ ≤ 2 ^ A.card * (2 * K + CT + 5) := by
  have hq : ∀ c ∈ (∅ : Finset (P.cmp n sR hB).C), q ∉ c.1.WW g := fun c hc => absurd hc (notMem_empty c)
  obtain ⟨hR, hN, f1, -, f3⟩ := H.fine (disjoint_empty_right _) hAd h hx hq hfar hp
  obtain ⟨g1, g2⟩ := H.hf0 (w := w) (A := A) h.1 hx hq hfar
  have l1 := H.lift (J' := famS P n (∅ : Finset (P.cmp n sR hB).C)) (H.log_NB (A := A) hx ((P.cmp n sR hB).HH (K₁ ∪ ∅)) hp)
  have l2 := H.lift (J' := famS P n (∅ : Finset (P.cmp n sR hB).C)) (H.en_NB (A := A) hx ((P.cmp n sR hB).HH (K₁ ∪ ∅)) hp).1
  have l3 := H.lift (J' := famS P n (∅ : Finset (P.cmp n sR hB).C)) (g2 (fun _ => false) p hp)
  have l4 := (Sys.NB.const (s := sysJ 0 (SA H A).swi (famS P n (∅ : Finset (P.cmp n sR hB).C)) (A₀.γ / 20) H.γ20) p ((P.v0 q : ℝ) : ℂ)).mono (show ‖((P.v0 q : ℝ) : ℂ)‖ ≤ K + 2 by rw [Complex.norm_real]; exact H.v0_le w q)
  have hsum := ((((f1.sub l3).add l2).add f3).sub l4).sub l1
  have hB2 : RPar.ep0 P A₀ K + 1 + CT + K + (K + 2) + 1 ≤ 2 * K + CT + 5 := by linarith [H.ep1]
  have key := mxd_NB (Φ := PhA P n sR hB K₁ ∅ A x w q) ((hsum.congr fun ω => ?_).mono hB2)
  · have e1 : (regW 0 (famS P n (∅ : Finset (P.cmp n sR hB).C)) (A₀.γ / 20) H.γ20).wt p univ = 1 := by
      have : (univ : Finset ↥(famS P n (∅ : Finset (P.cmp n sR hB).C))) = ∅ := by
        refine eq_empty_of_forall_notMem fun c _ => ?_
        obtain ⟨c', hc', -⟩ := mem_famS.1 c.2
        exact notMem_empty c' hc'
      rw [this]; exact Wts.wt_empty _ _
    rw [e1, mul_one, card_empty, add_zero] at key
    exact key
  · have hc := (g1 (fun q => (ordO ω q : Bool)) (kapO ω)).1
    unfold PhA
    rw [if_neg hR, if_neg hN]
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_add]
    rw [hc]
    refine congrArg (fun t : ℝ => (t : ℂ)) ?_
    ring

end F0

end LhP

end

end PaperLean

end PartI

section PartJ

/-! # Part J: the terms of the second kind -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas
open AdS (Rf)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A₀ : RBase} {K cR Ct : ℝ} {n sR : ℕ} {hB : GeomB g sR} {Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ}

/-- an admissible family with a trivial factor in front. -/
theorem adm_pt {t : ℝ} {h : ℕ} {s : Sys (Si (side M g.N))} {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (H : P.Adm K cR t h s K₁ J w Y) :
    P.Adm K cR t h ((SysPt (Si (side M g.N))).prod s) K₁ J w fun ω k => Y (sndO ω) k where
  A1 := fun ω => H.A1 (sndO ω)
  A2 := fun ω ω' => H.A2 (sndO ω) (sndO ω')
  A3 := fun k q hq => by
    obtain ⟨lam, F, h1, h2, h3⟩ := H.A3 k q hq
    exact ⟨lam, fun ω => F (sndO ω), ⟨fun x => NeP.snd_NB (h1.ψ_le x), fun x => NeP.snd_NB (h1.ψ'_le x), fun x => NeP.snd_NB (h1.dψ_le x), fun x => NeP.snd_NB (h1.dψ'_le x), fun x => NeP.snd_NB (h1.α_le x), fun x ν => NeP.snd_NB (h1.dα_le x ν)⟩,
      fun ω => h2 (sndO ω), fun ω => h3 (sndO ω)⟩
  A4 := fun ω => H.A4 (sndO ω)

section emb
variable {S : Sys (Si (side M g.N))} {J : Fam g} {r : ℝ} {hr : 0 ≤ r} {i : ℕ}

def emP (I Jt : Type) : ((Empty ⊕ I) ⊕ Jt) ↪ (I ⊕ Jt) := ⟨fun x => match x with
  | Sum.inl (Sum.inr a) => Sum.inl a
  | Sum.inr c => Sum.inr c, fun x y h => by
    rcases x with (x | x) | x
    · exact x.elim
    · rcases y with (y | y) | y
      · exact y.elim
      · rw [Sum.inl.inj h]
      · exact absurd h (by simp)
    · rcases y with (y | y) | y
      · exact y.elim
      · exact absurd h (by simp)
      · rw [Sum.inr.inj h]⟩

theorem emP_lft {I Jt : Type} [Fintype I] [Fintype Jt] (T : Finset ((Empty ⊕ I) ⊕ Jt)) : lft (T.map (emP I Jt)) = rgt (lft T) ∧ rgt (T.map (emP I Jt)) = rgt T := by
  constructor
  · ext a
    rw [NeP.mem_lft, NeP.mem_rgt, NeP.mem_lft, mem_map]
    constructor
    · rintro ⟨x, hx, e⟩
      rcases x with (x | x) | x
      · exact x.elim
      · rw [← show x = a from Sum.inl.inj e]; exact hx
      · exact absurd e (by simp [emP])
    · exact fun h => ⟨_, h, rfl⟩
  · ext a
    rw [NeP.mem_rgt, NeP.mem_rgt, mem_map]
    constructor
    · rintro ⟨x, hx, e⟩
      rcases x with (x | x) | x
      · exact x.elim
      · exact absurd e (by simp [emP])
      · rw [← show x = a from Sum.inr.inj e]; exact hx
    · exact fun h => ⟨_, h, rfl⟩

/-- without the trivial factor. -/
theorem nb_pt {x : Si (side M g.N)} {Φ : S.Om → (↥J → Bool) → ℂ} {B : ℝ} (H : (sysJ i ((SysPt (Si (side M g.N))).prod S) J r hr).NB x (fun ω => Φ (sndO (ordO ω)) (kapO ω)) B) : (sysJ i S J r hr).NB x (fun ω => Φ (ordO ω) (kapO ω)) B := by
  let e : ((Empty ⊕ S.I) ⊕ ↥J) ↪ (S.I ⊕ ↥J) := emP S.I ↥J
  let ρ : (sysJ i S J r hr).Om → (sysJ i ((SysPt (Si (side M g.N))).prod S) J r hr).Om := fun ω =>
    pairO (s := (SysPt (Si (side M g.N))).prod S) (s' := (regW i J r hr).swi) (pairO (s := SysPt (Si (side M g.N))) (s' := S) (fun i => i.elim) (ordO ω)) (kapO ω)
  refine VeP.nb_emb (s := sysJ i S J r hr) (s' := sysJ i ((SysPt (Si (side M g.N))).prod S) J r hr) e ρ (fun ω ω' j hj => ?_) (fun T => ?_) H
  · rcases j with (j | j) | j
    · exact j.elim
    · exact hj
    · exact hj
  · obtain ⟨h1, h2⟩ := emP_lft (I := S.I) (Jt := ↥J) T
    show S.wt x (lft (T.map e)) * (regW i J r hr).wt x (rgt (T.map e)) ≤ (1 * S.wt x (rgt (lft T))) * (regW i J r hr).wt x (rgt T)
    rw [h1, h2, one_mul]
    exact le_refl _

end emb

namespace F0
variable (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T)
include H

variable {K₁ J : Finset (P.cmp n sR hB).C} {A : Finset (Cube M)} {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c}

/-- the switches of the labels with the number divided by `K`. -/
abbrev _root_.PaperLean.LhP.SK (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (A : Finset (Cube M)) (hK : 1 ≤ RPar.aa P K Ct / K) : Wts (Si (side M g.N)) ↥A := sA g A (RPar.aa P K Ct / K) (A₀.γ / 3) hK H.γ3

theorem admSys_pt (A : Finset (Cube M)) (J : Fam g) : AdmSys A₀.γ 0 ((SysPt (Si (side M g.N))).prod (SA H A).swi) J (A₀.γ / 20) H.γ20 := by
  refine ⟨le_rfl, ?_⟩
  obtain ⟨-, h⟩ := H.admSys A J
  intro x x' T
  have h1 := h x x' (T.map (emP (SA H A).swi.I ↥J))
  obtain ⟨e1, e2⟩ := emP_lft (I := (SA H A).swi.I) (Jt := ↥J) T
  have key : ∀ y, (sysJ 0 ((SysPt (Si (side M g.N))).prod (SA H A).swi) J (A₀.γ / 20) H.γ20).wt y T = (sysJ 0 (SA H A).swi J (A₀.γ / 20) H.γ20).wt y (T.map (emP (SA H A).swi.I ↥J)) := fun y => by
    show (1 * (SA H A).swi.wt y (rgt (lft T))) * (regW 0 J (A₀.γ / 20) H.γ20).wt y (rgt T) = (SA H A).swi.wt y (lft (T.map (emP (SA H A).swi.I ↥J))) * (regW 0 J (A₀.γ / 20) H.γ20).wt y (rgt (T.map (emP (SA H A).swi.I ↥J)))
    rw [e1, e2, one_mul]
    rfl
  rw [key, key]; exact h1

/-- the terms of the second kind depend very little on the labels. -/
theorem ind3 (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) (hK : 1 ≤ RPar.aa P K Ct / K) {i : ℕ} (hi : i < g.N) {q₁ : Si (side M (i + 1))}
    (hq₁ : q₁ ∈ HO (famS P n K₁) i \ RR (famS P n K₁) (i + 1)) (hq : ∀ c ∈ J, up M (i + 1) q₁ ∉ c.1.WW g) {p : Si (side M g.N)} (hp : prj g.N (i + 1) p = q₁) :
    (sysJ (i + 1) (SK H A hK).swi (famS P n J) (A₀.γ / 20) H.γ20).NB p (fun ω => ((PhB P n sR hB K₁ J A x w i q₁ (fun q => (ordO ω q : Bool)) (kapO ω) - PhB P n sR hB K₁ J A x w i q₁ (fun _ => false) (kapO ω) : ℝ) : ℂ))
      (2 * K * Real.exp (-(3 / 2) * A₀.γ * 5 ^ (i + 1 - 0) * P.rh 0)) := by
  have hF := IsP.isF h.1
  have hU : famS P n K₁ ∪ famS P n J = famS P n (K₁ ∪ J) := famS_union.symm
  have hK0 : 0 < K := lt_of_lt_of_le one_pos H.E.N.K1
  have hqJ : ∀ c ∈ famS P n J, q₁ ∉ ovW (i + 1) c := fun c hc h4 => by
    obtain ⟨c', hc', rfl⟩ := mem_famS.1 hc
    exact hq c' hc' (VeP.mem_ovW.1 h4)
  have key := H.ind.C3 (famS P n K₁) (famS P n J) (heldF P n (K₁ ∪ J) w) (SysPt _) ↥A (plA g A) (fun _ => RPar.aa P K Ct) (A₀.γ / 3) plA_ne (fun _ => H.a1) H.γ3 (A₀.γ / 20) H.γ20 (by rw [hU]; exact hF) (famS_dis hdis)
    (fun _ => by rwa [one_le_div hK0] at hK) (fun _ => hK) (H.admSys_pt A _) (fun ω k => yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) (fun q => (sndO ω q : Bool)) k) (adm_pt (H.adm hdis hAd h hx)) i (Nat.zero_le _) hi q₁ hq₁ hqJ p hp H.γ20
  exact nb_pt (S := (SK H A hK).swi) (Φ := fun b k => ((PhB P n sR hB K₁ J A x w i q₁ (fun q => (b q : Bool)) k - PhB P n sR hB K₁ J A x w i q₁ (fun _ => false) k : ℝ) : ℂ)) key

theorem mxd_B1 (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) (hK : 1 ≤ RPar.aa P K Ct / K) {i : ℕ} (hi : i < g.N) {q₁ : Si (side M (i + 1))}
    (hq₁ : q₁ ∈ HO (famS P n K₁) i \ RR (famS P n K₁) (i + 1)) (hq : ∀ c ∈ J, up M (i + 1) q₁ ∉ c.1.WW g) {p : Si (side M g.N)} (hp : prj g.N (i + 1) p = q₁) (hA : A.Nonempty) :
    |mxd A J fun A' K' => PhB P n sR hB K₁ J A x w i q₁ (bA A A') (kJ J K')| * ((SK H A hK).wt p univ * (regW (i + 1) (famS P n J) (A₀.γ / 20) H.γ20).wt p univ) ≤ 2 ^ (A.card + J.card) * (2 * K * Real.exp (-(3 / 2) * A₀.γ * 5 ^ (i + 1 - 0) * P.rh 0)) := by
  have key := mxd_NB (Φ := fun b k => PhB P n sR hB K₁ J A x w i q₁ b k - PhB P n sR hB K₁ J A x w i q₁ (fun _ => false) k) (H.ind3 hdis hAd h hx hK hi hq₁ hq hp)
  refine le_trans (le_of_eq ?_) key
  congr 2
  have e : (fun (A' : Finset (Cube M)) (K' : Finset (P.cmp n sR hB).C) => PhB P n sR hB K₁ J A x w i q₁ (bA A A') (kJ J K')) =
      fun A' K' => (PhB P n sR hB K₁ J A x w i q₁ (bA A A') (kJ J K') - PhB P n sR hB K₁ J A x w i q₁ (fun _ => false) (kJ J K')) + PhB P n sR hB K₁ J A x w i q₁ (fun _ => false) (kJ J K') := funext fun A' => funext fun K' => by ring
  rw [e, mxd_add, mxd_noA hA fun K' => PhB P n sR hB K₁ J A x w i q₁ (fun _ => false) (kJ J K'), add_zero]

/-- the terms of the second kind and the states of the regions. -/
theorem mxd_B2 (hdis : Disjoint K₁ J) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {i : ℕ} (hi : i < g.N) {q₁ : Si (side M (i + 1))}
    (hq₁ : q₁ ∈ HO (famS P n K₁) i \ RR (famS P n K₁) (i + 1)) (hq : ∀ c ∈ J, up M (i + 1) q₁ ∉ c.1.WW g) {p : Si (side M g.N)} (hp : prj g.N (i + 1) p = q₁) (hJ : J.Nonempty) :
    |mxd (∅ : Finset (Cube M)) J fun A' K' => PhB P n sR hB K₁ J ∅ x w i q₁ (bA ∅ A') (kJ J K')| * (regW (i + 1) (famS P n J) (A₀.γ / 20) H.γ20).wt p univ ≤ 2 ^ J.card * (3 * Real.exp (3 * P.LL (i + 1))) := by
  have hF := IsP.isF h.1
  have hU : famS P n K₁ ∪ famS P n J = famS P n (K₁ ∪ J) := famS_union.symm
  have hqJ : ∀ c ∈ famS P n J, q₁ ∉ ovW (i + 1) c := fun c hc h4 => by
    obtain ⟨c', hc', rfl⟩ := mem_famS.1 hc
    exact hq c' hc' (VeP.mem_ovW.1 h4)
  have hA : Disjoint (∅ : Finset (Cube M)) ((P.cmp n sR hB).WW (K₁ ∪ J)) := disjoint_empty_left _
  have h1 := H.ind.C3b (famS P n K₁) (famS P n J) (heldF P n (K₁ ∪ J) w) (SA H (∅ : Finset (Cube M))).swi (A₀.γ / 20) H.γ20 (by rw [hU]; exact hF) (famS_dis hdis) (H.admSys ∅ _) _ (H.adm hdis hA h hx) i (Nat.zero_le _) hi q₁ hq₁ hqJ p hp H.γ20
  let c₀ : ℝ := (P.Fh 0).tS (famS P n K₁) (yS P (famS P n J) (∅ : Finset (Cube M)) (labF P n (K₁ ∪ J) x w) (fun _ => true) fun _ => false) (heldF P n (K₁ ∪ J) w) i q₁
  have hb : ∀ b : ↥(∅ : Finset (Cube M)) → Bool, b = fun _ => true := fun b => funext fun q => absurd q.2 (notMem_empty _)
  have key := mxd_NB (A := (∅ : Finset (Cube M))) (Φ := fun b k => PhB P n sR hB K₁ J ∅ x w i q₁ b k - c₀) (h1.congr fun ω => ?_)
  · have e1 : (SA H (∅ : Finset (Cube M))).wt p univ = 1 := by
      have : (univ : Finset ↥(∅ : Finset (Cube M))) = ∅ := eq_empty_of_forall_notMem fun c _ => notMem_empty _ c.2
      rw [this]; exact Wts.wt_empty _ _
    rw [e1, one_mul, card_empty, zero_add] at key
    refine le_trans (le_of_eq ?_) key
    congr 2
    have e : (fun (A' : Finset (Cube M)) (K' : Finset (P.cmp n sR hB).C) => PhB P n sR hB K₁ J ∅ x w i q₁ (bA ∅ A') (kJ J K')) =
        fun A' K' => (PhB P n sR hB K₁ J ∅ x w i q₁ (bA ∅ A') (kJ J K') - c₀) + c₀ := funext fun A' => funext fun K' => by ring
    rw [e, mxd_add, mxd_noJ hJ fun _ => c₀, add_zero]
  · refine congrArg (fun t : ℝ => (t : ℂ)) ?_
    exact congrArg (fun t : ℝ => PhB P n sR hB K₁ J ∅ x w i q₁ (fun q => (ordO ω q : Bool)) (kapO ω) - t)
      (congrArg (fun b : ↥(∅ : Finset (Cube M)) → Bool => (P.Fh 0).tS (famS P n K₁) (yS P (famS P n J) (∅ : Finset (Cube M)) (labF P n (K₁ ∪ J) x w) b fun _ => false) (heldF P n (K₁ ∪ J) w) i q₁) (hb fun q => (ordO ω q : Bool)).symm)

end F0

end LhP

end

end PaperLean

end PartJ

section PartK

/-! # Part K: from the weights of the systems to the network of the statement -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

/-! ## an inequality -/

theorem fin_ineq {aa jj : ℕ} {m a θ Ct γ XA XJ RJ r nl U Q : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hC : 1 ≤ Ct) (hθ : 0 < θ) (ha : 4 ≤ a * θ) (hU0 : 0 ≤ U)
    (h : m * (a ^ aa * Real.exp (γ / 3 * XA) * Real.exp (RJ * XJ)) ≤ 2 ^ (aa + jj) * U) (hnl : nl ≤ 2 * XA + aa + (2 * XJ + jj * (1 + 4 * r)))
    (hQ : U * Real.exp (-(γ / 3) * XA - RJ * XJ + γ / 4000 * (2 * XA + 2 * XJ + 4 * r * jj)) ≤ Q) : m ≤ (4 * Ct) ^ jj * θ ^ aa * Real.exp (-(γ / 4000) * nl) * Q := by
  have ha0 : 0 < a := by
    by_contra h0
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hθ.le
    linarith
  have e1 := Real.exp_pos (γ / 3 * XA)
  have e2 := Real.exp_pos (RJ * XJ)
  have hW : 0 < a ^ aa * Real.exp (γ / 3 * XA) * Real.exp (RJ * XJ) := by positivity
  have h1 : m ≤ 2 ^ (aa + jj) * U * ((a ^ aa)⁻¹ * (Real.exp (-(γ / 3) * XA) * Real.exp (-RJ * XJ))) := by
    rw [← le_div_iff₀ hW] at h
    refine h.trans (le_of_eq ?_)
    rw [show -(γ / 3) * XA = -(γ / 3 * XA) by ring, show -RJ * XJ = -(RJ * XJ) by ring, Real.exp_neg, Real.exp_neg]
    field_simp
  have h2 : (a ^ aa)⁻¹ ≤ θ ^ aa * (1 / 4) ^ aa := by
    rw [← mul_pow, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_le_comm₀ ha0 (by positivity)]
    rw [show (θ * (1 / 4))⁻¹ = 4 / θ by field_simp, div_le_iff₀ hθ]
    exact ha
  have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(γ / 4000)) := by
    have := Real.add_one_le_exp (-(γ / 4000)); linarith
  have h4 : ∀ i : ℕ, (1 / 2 : ℝ) ^ i ≤ Real.exp (-(γ / 4000) * i) := fun i => by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h3 i
  have h5 : Real.exp (-(γ / 4000) * (2 * XA + 2 * XJ + 4 * r * jj)) * ((1 / 2 : ℝ) ^ aa * (1 / 2) ^ jj) ≤ Real.exp (-(γ / 4000) * nl) := by
    calc _ ≤ Real.exp (-(γ / 4000) * (2 * XA + 2 * XJ + 4 * r * jj)) * (Real.exp (-(γ / 4000) * aa) * Real.exp (-(γ / 4000) * jj)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (h4 aa) (h4 jj) (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-(γ / 4000) * (2 * XA + aa + (2 * XJ + jj * (1 + 4 * r)))) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have h6 : (0 : ℝ) < 2 ^ aa := by positivity
  have h7 : (0 : ℝ) < 2 ^ jj := by positivity
  calc m ≤ 2 ^ (aa + jj) * U * ((a ^ aa)⁻¹ * (Real.exp (-(γ / 3) * XA) * Real.exp (-RJ * XJ))) := h1
    _ ≤ 2 ^ (aa + jj) * U * ((θ ^ aa * (1 / 4) ^ aa) * (Real.exp (-(γ / 3) * XA) * Real.exp (-RJ * XJ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
    _ = 4 ^ jj * θ ^ aa * (Real.exp (-(γ / 4000) * (2 * XA + 2 * XJ + 4 * r * jj)) * ((1 / 2 : ℝ) ^ aa * (1 / 2) ^ jj)) * (U * Real.exp (-(γ / 3) * XA - RJ * XJ + γ / 4000 * (2 * XA + 2 * XJ + 4 * r * jj))) := by
        have e3 : Real.exp (-(γ / 3) * XA) * Real.exp (-RJ * XJ) = Real.exp (-(γ / 4000) * (2 * XA + 2 * XJ + 4 * r * jj)) * Real.exp (-(γ / 3) * XA - RJ * XJ + γ / 4000 * (2 * XA + 2 * XJ + 4 * r * jj)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [e3, pow_add, show (1 / 4 : ℝ) ^ aa = (1 / 2) ^ aa * (1 / 2) ^ aa by rw [← mul_pow]; norm_num, show (4 : ℝ) ^ jj = 2 ^ jj * 2 ^ jj by rw [← mul_pow]; norm_num]
        have e4 : (2 : ℝ) ^ aa * (1 / 2) ^ aa = 1 := by rw [← mul_pow]; norm_num
        have e5 : (2 : ℝ) ^ jj * (1 / 2) ^ jj = 1 := by rw [← mul_pow]; norm_num
        linear_combination (2 ^ jj * U * θ ^ aa * (1 / 2) ^ aa * (Real.exp (-(γ / 4000) * (2 * XA + 2 * XJ + 4 * r * jj)) * Real.exp (-(γ / 3) * XA - RJ * XJ + γ / 4000 * (2 * XA + 2 * XJ + 4 * r * jj)))) * e4 -
          (2 ^ jj * U * θ ^ aa * (1 / 2) ^ aa * (Real.exp (-(γ / 4000) * (2 * XA + 2 * XJ + 4 * r * jj)) * Real.exp (-(γ / 3) * XA - RJ * XJ + γ / 4000 * (2 * XA + 2 * XJ + 4 * r * jj)))) * e5
    _ ≤ (4 * Ct) ^ jj * θ ^ aa * Real.exp (-(γ / 4000) * nl) * Q := by
        have e6 : (4 : ℝ) ^ jj ≤ (4 * Ct) ^ jj := pow_le_pow_left₀ (by norm_num) (by linarith) _
        have e7 : 0 ≤ U * Real.exp (-(γ / 3) * XA - RJ * XJ + γ / 4000 * (2 * XA + 2 * XJ + 4 * r * jj)) := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right e6 (by positivity)) h5 (by positivity) (by positivity)) hQ e7 (by positivity)

/-- a choice of one cube in every set, as an element of `transv`. -/
theorem tr_of {M : ℕ} [NeZero M] {C I : Type} [Fintype I] {J : Finset C} {S : C → Finset (Cube M)} {φ : I → C} {f : I → Cube M} (h1 : ∀ i, φ i ∈ J ∧ f i ∈ S (φ i)) (h2 : ∀ c ∈ J, ∃ i, φ i = c) (h3 : ∀ i j, φ i = φ j → i = j)
    (hd : ∀ c ∈ J, ∀ c' ∈ J, ∀ z, z ∈ S c → z ∈ S c' → c = c') : univ.image f ∈ transv S J := by
  unfold transv
  rw [mem_filter]
  refine ⟨mem_univ _, fun z hz => ?_, fun c hc => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hz
    exact mem_biUnion.2 ⟨φ i, (h1 i).1, (h1 i).2⟩
  · obtain ⟨i, rfl⟩ := h2 c hc
    rw [card_eq_one]
    refine ⟨f i, Finset.ext fun z => ?_⟩
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨h4, h5⟩
      obtain ⟨j, -, rfl⟩ := mem_image.1 h4
      exact congrArg f (h3 _ _ (hd _ (h1 j).1 _ hc _ (h1 j).2 h5))
    · rintro rfl
      exact ⟨mem_image_of_mem _ (mem_univ _), (h1 i).2⟩

/-! ## the geometry at a point over a cube -/

section geo

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}
variable {J : Finset (P.cmp n sR hB).C} {A : Finset (Cube M)}

/-- the lengths of the networks in units of the unit lattice. -/
def XA (g : Geom M κ) (A : Finset (Cube M)) (p : Si (side M g.N)) : ℝ := (netp dT (plA g A) p univ : ℝ) * (1 / 5 : ℝ) ^ g.N
def XJ (P : RPar g) (n : ℕ) (J : Finset (P.cmp n sR hB).C) (p : Si (side M g.N)) : ℝ := (netp dT (fun c : ↥(famS P n J) => plW c.1) p univ : ℝ) * (1 / 5 : ℝ) ^ g.N

theorem XA_nn (p : Si (side M g.N)) : 0 ≤ XA g A p := by unfold XA; positivity
theorem XJ_nn (p : Si (side M g.N)) : 0 ≤ XJ P n J p := by unfold XJ; positivity

theorem sA_wt {a ρ : ℝ} {ha : 1 ≤ a} {hρ : 0 ≤ ρ} (p : Si (side M g.N)) : (sA g A a ρ ha hρ).wt p univ = a ^ A.card * Real.exp (ρ * XA g A p) := by
  show (∏ i ∈ (univ : Finset ↥A), a) * Real.exp (ρ * (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT (plA g A) p univ : ℝ)) = _
  rw [prod_const, card_univ, Fintype.card_coe]
  unfold XA
  rw [Nat.sub_zero]
  congr 2; ring

theorem regW_wt {r : ℝ} {hr : 0 ≤ r} {i : ℕ} (hi : i ≤ g.N) (p : Si (side M g.N)) : (regW i (famS P n J) r hr).wt p univ = Real.exp (r * 5 ^ i * XJ P n J p) := by
  show (∏ i ∈ (univ : Finset ↥(famS P n J)), (1 : ℝ)) * Real.exp (r * (1 / 5 : ℝ) ^ (g.N - i) * (netp dT (fun c : ↥(famS P n J) => plW c.1) p univ : ℝ)) = _
  rw [prod_const_one, one_mul]
  unfold XJ
  have : (5 : ℝ) ^ i * (1 / 5 : ℝ) ^ g.N = (1 / 5 : ℝ) ^ (g.N - i) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [← this]
  congr 1; ring

theorem card_fam : (univ : Finset ↥(famS P n J)).card = J.card := by
  have := card_J (P := P) (n := n) (sR := sR) (hB := hB) (J := J) (Subset.refl J)
  rw [← this]
  exact congrArg card (Finset.ext fun c => ⟨fun _ => mem_filter.2 ⟨mem_univ _, by obtain ⟨c', hc', e⟩ := mem_famS.1 c.2; exact ⟨c', hc', e⟩⟩, fun _ => mem_univ _⟩)

/-- a point of the place of a switch of a component lies over its set `𝒲`. -/
theorem mem_plW [LamR] (c : Str g.p) (hc : (c.WW g).Nonempty) (z : Si (side M g.N)) : z ∈ plW c ↔ up M g.N z ∈ c.WW g := by
  have h : (ovW g.N c).Nonempty := by
    obtain ⟨q, hq⟩ := hc
    obtain ⟨x, hx⟩ := up_ex (N := g.N) q
    exact ⟨x, VeP.mem_ovW.2 (by rw [hx]; exact hq)⟩
  unfold plW
  rw [if_pos h]
  exact VeP.mem_ovW

theorem scale_le {a b : ℕ} (h : 5 ^ g.N * a ≤ b) : (a : ℝ) ≤ (b : ℝ) * (1 / 5 : ℝ) ^ g.N := by
  have h1 : (5 : ℝ) ^ g.N * a ≤ b := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ g.N)
  have h3 : (5 : ℝ) ^ g.N * a * (1 / 5 : ℝ) ^ g.N = a := by
    rw [mul_right_comm, ← mul_pow]; norm_num
  linarith

/-- **the network of the statement** is not longer than the two networks. -/
theorem geo_tr [LamR] (hσ : (P.cmp n sR hB).Sep J) (hrw : g.ρw = 4 * g.r) {q : Cube M} {p : Si (side M g.N)} (hp : up M g.N p = q) :
    ∃ tr ∈ transv (fun c : (P.cmp n sR hB).C => c.1.RN g.N g.bx g.ρf) J, (netLen {q} (A ∪ tr) : ℝ) ≤ 2 * XA g A p + (A.card : ℝ) + (2 * XJ P n J p + (J.card : ℝ) * (1 + 4 * (g.r : ℝ))) := by
  have hWne : ∀ c : ↥(famS P n J), (c.1.WW g).Nonempty := fun c => by
    obtain ⟨c', -, h⟩ := mem_famS.1 c.2
    rw [← h]; exact c'.2.2.1
  obtain ⟨f, h1, h2⟩ := netLen_two (N := g.N) (pA := plA g A) (cA := fun q : ↥A => q.1) (fun i z hz => (mem_plA i z).1 hz) plA_ne (pJ := fun c : ↥(famS P n J) => plW c.1) (Rm := fun c => c.1.RN g.N g.bx g.ρf) (D := 4 * g.r)
    (fun c z hz => by
      have h3 := (mem_plW c.1 (hWne c) z).1 hz
      obtain ⟨y, hy, hd⟩ := (SbP.mem_enl _ _ _).1 h3
      exact ⟨y, hy, by rw [← hrw]; exact hd⟩) (fun c => plW_ne c.1) p univ univ
  have e1 : (univ : Finset ↥A).image (fun q : ↥A => q.1) = A := by ext z; simp
  refine ⟨univ.image f, ?_, ?_⟩
  · have hφ : ∀ c : ↥(famS P n J), ∃ c' ∈ J, c'.1 = c.1 := fun c => mem_famS.1 c.2
    choose φ hφ1 hφ2 using hφ
    refine tr_of (φ := φ) (fun c => ⟨hφ1 c, ?_⟩) (fun c hc => ⟨⟨c.1, mem_famS.2 ⟨c, hc, rfl⟩⟩, Subtype.ext (hφ2 _)⟩) (fun c c' e => Subtype.ext (by rw [← hφ2 c, ← hφ2 c', e])) fun c hc c' hc' z hz hz' => IsP.W_one hσ hc hc' (IsP.Rc_sub c hz) (IsP.Rc_sub c' hz')
    have h3 := h1 c (mem_univ _)
    rw [← hφ2 c] at h3
    exact h3
  · rw [e1, hp] at h2
    have hc1 : (univ : Finset ↥A).card = A.card := by rw [card_univ, Fintype.card_coe]
    rw [hc1, card_fam] at h2
    have h3 : (5 : ℝ) ^ g.N * (netLen {q} (A ∪ univ.image f) : ℝ) ≤ 2 * (netp dT (plA g A) p univ : ℝ) + A.card * 5 ^ g.N + (2 * (netp dT (fun c : ↥(famS P n J) => plW c.1) p univ : ℝ) + J.card * (5 ^ g.N * (1 + 4 * (g.r : ℝ)))) := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ g.N)
    have h5 : (5 : ℝ) ^ g.N * (1 / 5 : ℝ) ^ g.N = 1 := by rw [← mul_pow]; norm_num
    unfold XA XJ
    linear_combination h4 - ((netLen {q} (A ∪ univ.image f) : ℝ) - A.card - J.card * (1 + 4 * (g.r : ℝ))) * h5

/-- a network to cubes that are far. -/
theorem XA_far [LamR] (hA : A.Nonempty) {q : Cube M} {p : Si (side M g.N)} (hp : up M g.N p = q) {d : ℕ} (h : ∀ q' ∈ A, d < dT q q') : (d : ℝ) ≤ XA g A p := by
  obtain ⟨q', hq'⟩ := hA
  obtain ⟨z, hz, h1⟩ := netLow dT (plA g A) (MiP.cubesT (n := side M g.N)) plA_ne p univ ⟨q', hq'⟩ (mem_univ _)
  refine scale_le (le_trans (dT_scale (M := M) (N := g.N) (x := p) (x' := z) (r := d) ?_) h1)
  rw [hp, (mem_plA _ _).1 hz]; exact h q' hq'

theorem XJ_far [LamR] (hJ : J.Nonempty) {q : Cube M} {p : Si (side M g.N)} (hp : up M g.N p = q) {d : ℕ} (h : ∀ c ∈ J, ∀ y ∈ c.1.WW g, d < dT q y) : (d : ℝ) ≤ XJ P n J p := by
  obtain ⟨c, hc⟩ := hJ
  obtain ⟨z, hz, h1⟩ := netLow dT (fun c : ↥(famS P n J) => plW c.1) (MiP.cubesT (n := side M g.N)) (fun c => plW_ne c.1) p univ ⟨c.1, mem_famS.2 ⟨c, hc, rfl⟩⟩ (mem_univ _)
  refine scale_le (le_trans (dT_scale (M := M) (N := g.N) (x := p) (x' := z) (r := d) ?_) h1)
  rw [hp]; exact h c hc _ ((mem_plW c.1 c.2.2.1 z).1 hz)

/-- different components are far from each other: many regions need a long network. -/
theorem XJ_many [LamR] (hσ : (P.cmp n sR hB).Sep J) (p : Si (side M g.N)) : ((J.card : ℝ) - 1) * g.r ≤ 2 * XJ P n J p := by
  have hWne : ∀ c : ↥(famS P n J), (c.1.WW g).Nonempty := fun c => by
    obtain ⟨c', -, h⟩ := mem_famS.1 c.2
    rw [← h]; exact c'.2.2.1
  have h1 := (tour_far (R := 5 ^ g.N * g.r) (fun i j hij z hz z' hz' => ?_) (NeP.netp_tour (MiP.cubesT (n := side M g.N)) (pl := fun c : ↥(famS P n J) => plW c.1) (fun c => plW_ne c.1) p univ)).2
  · rw [card_fam] at h1
    have h2 : 5 ^ g.N * ((J.card - 1) * g.r) ≤ 2 * netp dT (fun c : ↥(famS P n J) => plW c.1) p univ := by
      refine le_trans (le_of_eq ?_) h1; ring
    have h3 := scale_le h2
    have h4 : ((J.card : ℝ) - 1) * g.r ≤ (((J.card - 1) * g.r : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rcases Nat.eq_zero_or_pos J.card with h5 | h5
      · rw [h5]; simp
      · rw [Nat.cast_sub h5, Nat.cast_one]
    refine h4.trans (h3.trans (le_of_eq ?_))
    unfold XJ; push_cast; ring
  · refine dT_scale (M := M) (N := g.N) ?_
    obtain ⟨c, hc, h3⟩ := mem_famS.1 i.2
    obtain ⟨c', hc', h4⟩ := mem_famS.1 j.2
    have h5 : c ≠ c' := fun e => hij (Subtype.ext (by rw [← h3, ← h4, e]))
    refine hσ c hc c' hc' h5 _ ?_ _ ?_
    · show up M g.N z ∈ c.1.WW g
      rw [h3]; exact (mem_plW _ (hWne i) z).1 hz
    · show up M g.N z' ∈ c'.1.WW g
      rw [h4]; exact (mem_plW _ (hWne j) z').1 hz'

end geo

end LhP

end

end PaperLean

end PartK

section PartL

/-! # Part L: the mixed differences of the terms -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

/-! ## exponents -/

theorem ex_far {γ xA xJ r KL jj : ℝ} (hγ : 0 < γ) (hA : 0 ≤ xA) (hJ : 0 ≤ xJ) (h1 : r ≤ 5 * KL) (h2 : (jj - 1) * r ≤ 2 * xJ) :
    -(γ / 3) * xA - γ / 20 * xJ + γ / 4000 * (2 * xA + 2 * xJ + 4 * r * jj) ≤ γ / 200 * KL := by
  have h3 : r * jj ≤ 2 * xJ + 5 * KL := by linarith
  have h4 : -(1 / 3) * xA - 1 / 20 * xJ + 1 / 4000 * (2 * xA + 2 * xJ + 4 * (r * jj)) ≤ 1 / 200 * KL := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hγ.le
  linarith

theorem ex_J {γ xA xJ r jj f : ℝ} (hγ : 0 < γ) (hA : 0 ≤ xA) (hf : 1 ≤ f) (h1 : r ≤ xJ) (h2 : (jj - 1) * r ≤ 2 * xJ) (hr : 0 ≤ r) :
    -(γ / 3) * xA - γ / 20 * f * xJ + γ / 4000 * (2 * xA + 2 * xJ + 4 * r * jj) ≤ -(γ / 25) * f * r := by
  have hJ : 0 ≤ xJ := hr.trans h1
  have h3 : r * jj ≤ 3 * xJ := by linarith
  have h6 : xJ ≤ f * xJ := le_mul_of_one_le_left hJ hf
  have h7 : f * r ≤ f * xJ := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : -(1 / 3) * xA - 1 / 20 * (f * xJ) + 1 / 4000 * (2 * xA + 2 * xJ + 4 * (r * jj)) ≤ -(1 / 25) * (f * r) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hγ.le
  linarith

theorem ex_A {γ xA xJ r : ℝ} (hγ : 0 < γ) (hJ : 0 ≤ xJ) (h1 : r ≤ xA) (hr : 0 ≤ r) :
    -(γ / 3) * xA - γ / 20 * xJ + γ / 4000 * (2 * xA + 2 * xJ + 4 * r * 0) ≤ -(γ / 25) * r := by
  have h4 : -(1 / 3) * xA - 1 / 20 * xJ + 1 / 4000 * (2 * xA + 2 * xJ) ≤ -(1 / 25) * r := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hγ.le
  linarith

/-- the numbers of the last step. -/
structure F1 [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (A₀ : RBase) (K Ct CT : ℝ) : Prop where
  γ0 : 0 < A₀.γ
  γ1 : A₀.γ ≤ 1
  K1 : 1 ≤ K
  r1 : K * P.LL 0 ≤ g.r
  r2 : (g.r : ℝ) ≤ 5 * (K * P.LL 0)
  gK : 200 ≤ A₀.γ * K
  L1 : 1 ≤ P.LL 0
  KL : K ≤ Real.exp (3 * P.LL 0)
  Ct4 : 4 ≤ Ct
  CF : 2 * K + CT + 5 ≤ Ct
  th : 0 < P.tht Ct
  th1 : P.tht Ct ≤ K * Ct
  LLi : ∀ i, i < g.N → P.LL (i + 1) = P.LL i + Real.log 5 / 2

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A₀ : RBase} {K cR Ct : ℝ} {n sR : ℕ} {hB : GeomB g sR} {Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ}

namespace F1
variable (N : F1 P A₀ K Ct CT)
include N

theorem aa_th : 4 ≤ RPar.aa P K Ct * P.tht Ct := by
  unfold RPar.aa
  rw [inv_mul_cancel_right₀ N.th.ne']
  nlinarith [N.K1, N.Ct4, mul_self_nonneg (K - 1)]
theorem aaK_th : 4 ≤ RPar.aa P K Ct / K * P.tht Ct := by
  have hK : K ≠ 0 := by have := N.K1; linarith
  have h : RPar.aa P K Ct / K * P.tht Ct = K * Ct := by unfold RPar.aa; have := N.th.ne'; field_simp
  rw [h]; nlinarith [N.K1, N.Ct4]
theorem aaK : 1 ≤ RPar.aa P K Ct / K := by
  have hK : 0 < K := by have := N.K1; linarith
  have h : RPar.aa P K Ct / K = K * Ct / P.tht Ct := by unfold RPar.aa; field_simp
  rw [h, one_le_div N.th]; exact N.th1

theorem LLe {i : ℕ} (hi : i ≤ g.N) : P.LL i = P.LL 0 + i * (Real.log 5 / 2) := by
  induction i with
  | zero => simp
  | succ i ih => rw [N.LLi i hi, ih (by omega)]; push_cast; ring

/-- the size of the terms that were taken out in one step. -/
def _root_.PaperLean.LhP.Qi (P : RPar g) (A₀ : RBase) (i : ℕ) : ℝ := 3 * Real.exp (3 * P.LL (i + 1)) * Real.exp (-(A₀.γ / 25) * 5 ^ (i + 1) * g.r)

theorem Qi_le {i : ℕ} (hi : i < g.N) : 125 ^ (i + 1) * Qi P A₀ i ≤ RPar.ep0 P A₀ K * (1 / 2) ^ (i + 1) := by
  have hγ := N.γ0
  have hl := C1P.log5
  have hL := N.L1
  have hKL : 200 * P.LL 0 ≤ A₀.γ * (K * P.LL 0) := by have := mul_le_mul_of_nonneg_right N.gK (by linarith : 0 ≤ P.LL 0); linarith
  unfold Qi RPar.ep0
  rw [N.LLe (Nat.succ_le_of_lt hi)]
  set m : ℕ := i + 1 with hm
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  have e1 : (125 : ℝ) ^ m = Real.exp (m * (3 * Real.log 5)) := by
    rw [Real.exp_nat_mul, mul_comm (3 : ℝ), show Real.log 5 * 3 = ((3 : ℕ) : ℝ) * Real.log 5 by push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
  have e2 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
  have e3 : Real.exp (-(m : ℝ)) ≤ (1 / 2) ^ m := by
    rw [show -(m : ℝ) = (m : ℝ) * (-1) by ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by have := Real.add_one_le_exp (1 : ℝ); linarith)
  have h5 : 1 + (m : ℝ) * 4 ≤ 5 ^ m := by
    have := one_add_mul_le_pow (a := (4 : ℝ)) (by norm_num) m
    rwa [show (1 : ℝ) + 4 = 5 by norm_num] at this
  have hr0 : (0 : ℝ) ≤ g.r := Nat.cast_nonneg _
  have h6 : (1 + (m : ℝ) * 4) * (A₀.γ * (K * P.LL 0)) ≤ A₀.γ * (5 ^ m * g.r) := by
    calc (1 + (m : ℝ) * 4) * (A₀.γ * (K * P.LL 0)) = A₀.γ * ((1 + (m : ℝ) * 4) * (K * P.LL 0)) := by ring
      _ ≤ A₀.γ * (5 ^ m * g.r) := mul_le_mul_of_nonneg_left (mul_le_mul h5 N.r1 (by have := N.K1; positivity) (by positivity)) hγ.le
  have h7 : (m : ℝ) * (3 * Real.log 5) ≤ 6 * m := by nlinarith [hl.2]
  have h8 : (m : ℝ) * (Real.log 5 / 2) ≤ m := by nlinarith [hl.2]
  have h9 : (m : ℝ) * 200 ≤ m * (A₀.γ * (K * P.LL 0)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc 125 ^ m * (3 * Real.exp (3 * (P.LL 0 + (m : ℝ) * (Real.log 5 / 2))) * Real.exp (-(A₀.γ / 25) * 5 ^ m * g.r))
      ≤ Real.exp (m * (3 * Real.log 5)) * (Real.exp 2 * Real.exp (3 * (P.LL 0 + (m : ℝ) * (Real.log 5 / 2))) * Real.exp (-(A₀.γ / 25) * 5 ^ m * g.r)) := by
        rw [e1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (m * (3 * Real.log 5) + (2 + 3 * (P.LL 0 + (m : ℝ) * (Real.log 5 / 2)) + -(A₀.γ / 25) * 5 ^ m * g.r)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(A₀.γ / 200) * (K * P.LL 0) + -(m : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ Real.exp (-(A₀.γ / 200) * (K * P.LL 0)) * (1 / 2) ^ m := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le

theorem Qi_sum : ∑ i ∈ range g.N, 125 ^ (i + 1) * Qi P A₀ i ≤ RPar.ep0 P A₀ K := by
  have h1 : ∀ m : ℕ, ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
  calc ∑ i ∈ range g.N, 125 ^ (i + 1) * Qi P A₀ i ≤ ∑ i ∈ range g.N, RPar.ep0 P A₀ K * (1 / 2) ^ (i + 1) := sum_le_sum fun i hi => N.Qi_le (mem_range.1 hi)
    _ = RPar.ep0 P A₀ K * (1 - (1 / 2) ^ g.N) := by rw [← mul_sum, h1]
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (by positivity))

end F1

/-! ## the terms of the first kind -/

theorem XJ_empty (p : Si (side M g.N)) : XJ P n (∅ : Finset (P.cmp n sR hB).C) p = 0 := by
  unfold XJ
  have : (univ : Finset ↥(famS P n (∅ : Finset (P.cmp n sR hB).C))) = ∅ := by
    refine eq_empty_of_forall_notMem fun c _ => ?_
    obtain ⟨c', hc', -⟩ := mem_famS.1 c.2
    exact notMem_empty c' hc'
  rw [this, netp_empty]; simp

/-- the right side of the statement, without the size of the term. -/
def Str' (P : RPar g) (A₀ : RBase) (Ct : ℝ) {n sR : ℕ} {hB : GeomB g sR} (J : Finset (P.cmp n sR hB).C) (A : Finset (Cube M)) (q : Cube M) : ℝ :=
  ∑ tr ∈ transv (fun c : (P.cmp n sR hB).C => c.1.RN g.N g.bx g.ρf) J, (4 * Ct) ^ J.card * P.tht Ct ^ A.card * Real.exp (-(A₀.γ / 4000) * (netLen {q} (A ∪ tr) : ℝ))

variable (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (N : F1 P A₀ K Ct CT)
include H N

variable {K₁ J : Finset (P.cmp n sR hB).C} {A : Finset (Cube M)} {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c}

theorem Str_ge {q : Cube M} {tr : Finset (Cube M)} (h : tr ∈ transv (fun c : (P.cmp n sR hB).C => c.1.RN g.N g.bx g.ρf) J) :
    (4 * Ct) ^ J.card * P.tht Ct ^ A.card * Real.exp (-(A₀.γ / 4000) * (netLen {q} (A ∪ tr) : ℝ)) ≤ Str' P A₀ Ct J A q := by
  have h1 := N.Ct4
  have h2 := N.th
  exact single_le_sum (f := fun tr => (4 * Ct) ^ J.card * P.tht Ct ^ A.card * Real.exp (-(A₀.γ / 4000) * (netLen {q} (A ∪ tr) : ℝ))) (fun tr _ => by positivity) h

theorem Str_nn (q : Cube M) : 0 ≤ Str' P A₀ Ct J A q := by
  have h1 := N.Ct4
  have h2 := N.th
  exact sum_nonneg fun tr _ => by positivity

theorem pt_ex (q : Cube M) : ∃ p : Si (side M g.N), up M g.N p = q ∧ prj g.N 0 p = (q : Si (side M 0)) := by
  obtain ⟨p, hp⟩ := up_ex (N := g.N) q
  exact ⟨p, hp, by rw [← ShQ.up_prj (Nat.zero_le _) p] at hp; exact hp⟩

/-- what is varied is far from a cube near a region that is present. -/
theorem vary_far (hσ : (P.cmp n sR hB).Sep (K₁ ∪ J)) (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) {q z : Cube M} {c' : (P.cmp n sR hB).C} (hc' : c' ∈ K₁) (hz : z ∈ c'.1.RN g.N g.bx g.ρf) (hd : dT q z ≤ g.r) :
    q ∈ c'.1.WW g ∧ (∀ q' ∈ A, g.r < dT q q') ∧ ∀ c ∈ J, ∀ y ∈ c.1.WW g, g.r < dT q y := by
  have hrw := H.B.rw4
  have hqW : q ∈ c'.1.WW g := (SbP.mem_enl _ _ _).2 ⟨z, hz, by rw [hrw]; omega⟩
  refine ⟨hqW, fun q' hq' => ?_, fun c hc y hy => ?_⟩
  · by_contra h
    refine disjoint_left.1 hAd hq' ((IsP.mem_WW _).2 ⟨c', mem_union_left _ hc', (SbP.mem_enl _ _ _).2 ⟨z, hz, ?_⟩⟩)
    have h1 := MiP.dT_tri q' q z
    rw [MiP.dT_comm q' q] at h1
    rw [hrw]; omega
  · refine hσ c' (mem_union_left _ hc') c (mem_union_right _ hc) (fun e => disjoint_left.1 hdis hc' (e ▸ hc)) q hqW y hy

/-- **the mixed differences of the terms of the first kind.** -/
theorem mixed_a (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) (h0 : J.Nonempty ∨ A.Nonempty) :
    |mxd A J fun A' K' => PhA P n sR hB K₁ J A x w q (bA A A') (kJ J K')| ≤ Str' P A₀ Ct J A q * Ct := by
  have hγ := N.γ0
  have hC4 := N.Ct4
  have hr0 : (0 : ℝ) ≤ g.r := Nat.cast_nonneg _
  have hσJ : (P.cmp n sR hB).Sep J := sep_mono h.1 subset_union_right
  obtain ⟨p, hp, hp0⟩ := pt_ex H N q
  obtain ⟨tr, htr, hnl⟩ := geo_tr (A := A) hσJ H.B.rw4 hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Str_ge H N (A := A) (q := q) htr) (by linarith))
  have hXA := XA_nn (g := g) (A := A) p
  have hXJ := XJ_nn (P := P) (n := n) (J := J) p
  have hm := XJ_many hσJ p
  have hw1 : (regW 0 (famS P n J) (A₀.γ / 20) H.γ20).wt p univ = Real.exp (A₀.γ / 20 * XJ P n J p) := by rw [regW_wt (Nat.zero_le _), pow_zero, mul_one]
  by_cases hfar : ∀ z ∈ R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z
  · rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst hJ
      have key := H.nb_far0 hAd h hx hfar hp0
      rw [sA_wt] at key
      refine fin_ineq (RJ := 0) (XJ := XJ P n (∅ : Finset (P.cmp n sR hB).C) p) hγ N.γ1 (by linarith) N.th N.aa_th (U := 2 * K + CT + 5) ?_ ?_ hnl ?_
      · have := (abs_nonneg _).trans (H.v0_le w q)
        have h2 := H.t4
        have h3 : 0 ≤ CT := le_trans (by have := (H.en_NB (A := A) hx ∅ hp0).1.nonneg; exact this) le_rfl
        linarith
      · rw [zero_mul, Real.exp_zero, mul_one]; simpa using key
      · refine (mul_le_of_le_one_right ?_ (Real.exp_le_one_iff.2 ?_)).trans N.CF
        · have h2 := (abs_nonneg _).trans (H.v0_le w q)
          have h3 : 0 ≤ CT := (H.en_NB (A := A) hx ∅ hp0).1.nonneg
          linarith
        · rw [XJ_empty, card_empty]
          push_cast
          nlinarith
    · have key := H.mxd_farJ hdis hAd h hx hq hfar hJ hp0
      rw [sA_wt, hw1, ← mul_assoc, ← mul_assoc] at key
      refine fin_ineq (RJ := A₀.γ / 20) hγ N.γ1 (by linarith) N.th N.aa_th (U := 2 * RPar.ep0 P A₀ K) (by unfold RPar.ep0; positivity) (by rw [← mul_assoc, ← mul_assoc]; exact key) hnl ?_
      have h2 := ex_far hγ hXA hXJ N.r2 hm
      unfold RPar.ep0
      rw [mul_assoc, ← Real.exp_add]
      have h3 : Real.exp (-(A₀.γ / 200) * (K * P.LL 0) + (-(A₀.γ / 3) * XA g A p - A₀.γ / 20 * XJ P n J p + A₀.γ / 4000 * (2 * XA g A p + 2 * XJ P n J p + 4 * (g.r : ℝ) * (J.card : ℝ)))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
  · push Not at hfar
    obtain ⟨z, hz, hd⟩ := hfar
    obtain ⟨c', hc', hz'⟩ := mem_R0.1 hz
    rw [H.B.r0] at hd
    obtain ⟨hqW, hfA, hfJ⟩ := vary_far H N h.1 hdis hAd hc' hz' hd
    have hqA : q ∉ A := fun h2 => by have := hfA q h2; rw [MiP.dT_self] at this; exact Nat.not_lt_zero _ this
    have key := H.mxd_near hdis hAd h hx hq N.KL h0 hqA hp0
    rw [sA_wt, hw1, ← mul_assoc, ← mul_assoc] at key
    refine fin_ineq (RJ := A₀.γ / 20) hγ N.γ1 (by linarith) N.th N.aa_th (U := 3 * Real.exp (3 * P.LL 0)) (by positivity) (by rw [← mul_assoc, ← mul_assoc]; exact key) hnl ?_
    have h2 : -(A₀.γ / 3) * XA g A p - A₀.γ / 20 * XJ P n J p + A₀.γ / 4000 * (2 * XA g A p + 2 * XJ P n J p + 4 * (g.r : ℝ) * (J.card : ℝ)) ≤ -(A₀.γ / 25) * g.r := by
      rcases J.eq_empty_or_nonempty with hJ | hJ
      · rw [hJ, card_empty, Nat.cast_zero]
        exact ex_A hγ (by rw [← hJ]; exact hXJ) (XA_far (h0.resolve_left (by rw [hJ]; exact not_nonempty_empty)) hp hfA) hr0
      · have h3 := ex_J (f := 1) hγ hXA le_rfl (XJ_far hJ hp hfJ) hm hr0
        simpa using h3
    rw [mul_assoc, ← Real.exp_add]
    have h3 : 3 * P.LL 0 + (-(A₀.γ / 3) * XA g A p - A₀.γ / 20 * XJ P n J p + A₀.γ / 4000 * (2 * XA g A p + 2 * XJ P n J p + 4 * (g.r : ℝ) * (J.card : ℝ))) ≤ 0 := by
      have h4 := mul_le_mul_of_nonneg_left N.r1 hγ.le
      have h5 := mul_le_mul_of_nonneg_right N.gK (by linarith [N.L1] : 0 ≤ P.LL 0)
      have := N.L1
      linarith
    have h6 := Real.exp_le_one_iff.2 h3
    linarith

/-! ## the value of a term of the first kind -/

theorem value_a (h : admF P n K (P.PL Ct) K₁ x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hfar : ∀ z ∈ R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z) : |VaF P n q K₁ x w| ≤ Ct := by
  have e0 : K₁ ∪ (∅ : Finset (P.cmp n sR hB).C) = K₁ := union_empty _
  have h' : admF P n K (P.PL Ct) (K₁ ∪ ∅) x w := by rw [e0]; exact h
  have hA : Disjoint (∅ : Finset (Cube M)) ((P.cmp n sR hB).WW (K₁ ∪ ∅)) := disjoint_empty_left _
  obtain ⟨p, hp, hp0⟩ := pt_ex H N q
  have key := H.nb_far0 hA h' hx hfar hp0
  have e1 := VaF_sw (P := P) (n := n) (K₁ := K₁) (J := ∅) (K' := ∅) (A := ∅) (A' := ∅) h'.1 (disjoint_empty_right _) hA (LaP.Fh_rd P (Nat.zero_le _)) (Subset.refl _) (x := x) (x' := x) (w := w) (fun u => (if_neg (by
    rintro (⟨c, h1, -⟩ | ⟨h1, -⟩)
    · exact notMem_empty c h1
    · exact notMem_empty _ h1)).symm) (q := q) fun c hc => absurd hc (notMem_empty c)
  rw [e0] at e1
  rw [e1]
  have e2 : (mxd (∅ : Finset (Cube M)) (∅ : Finset (P.cmp n sR hB).C) fun A' K' => PhA P n sR hB K₁ ∅ ∅ x w q (bA ∅ A') (kJ ∅ K')) = PhA P n sR hB K₁ ∅ ∅ x w q (bA ∅ ∅) (kJ ∅ ∅) := by
    unfold mxd; simp
  rw [e2, sA_wt, card_empty, pow_zero, pow_zero, one_mul, one_mul] at key
  have h1 := N.CF
  have h2 : (1 : ℝ) ≤ Real.exp (A₀.γ / 3 * XA g (∅ : Finset (Cube M)) p) := Real.one_le_exp (mul_nonneg H.γ3 (XA_nn p))
  have h3 := abs_nonneg (PhA P n sR hB K₁ ∅ ∅ x w q (bA ∅ ∅) (kJ ∅ ∅))
  nlinarith

/-! ## the terms of the second kind -/

omit H N in
theorem XA_empty (p : Si (side M g.N)) : XA g (∅ : Finset (Cube M)) p = 0 := by
  unfold XA
  have : (univ : Finset ↥(∅ : Finset (Cube M))) = ∅ := eq_empty_of_forall_notMem fun c _ => notMem_empty _ c.2
  rw [this, netp_empty]; simp

theorem LL_mono {i : ℕ} (hi : i < g.N) : P.LL 0 ≤ P.LL (i + 1) := by
  rw [N.LLe (Nat.succ_le_of_lt hi)]
  have := C1P.log5.1
  have : 0 ≤ ((i + 1 : ℕ) : ℝ) * (Real.log 5 / 2) := by positivity
  linarith

theorem term_b (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {c₀ : (P.cmp n sR hB).C} (hc₀ : c₀ ∈ K₁) {q : Cube M} (hq : q ∈ c₀.1.RN g.N g.bx g.ρf)
    (h0 : J.Nonempty ∨ A.Nonempty) {i : ℕ} (hi : i < g.N) {q₁ : Si (side M (i + 1))} (hq₁ : q₁ ∈ HO (g := g) {c₀.1} i \ RR {c₀.1} (i + 1)) (hup : up M (i + 1) q₁ = q) :
    |mxd A J fun A' K' => PhB P n sR hB K₁ J A x w i q₁ (bA A A') (kJ J K')| ≤ Str' P A₀ Ct J A q * Qi P A₀ i := by
  have hγ := N.γ0
  have hC4 := N.Ct4
  have hr0 : (0 : ℝ) ≤ g.r := Nat.cast_nonneg _
  have hK1 := N.K1
  have hσJ : (P.cmp n sR hB).Sep J := sep_mono h.1 subset_union_right
  have hσ₁ : (P.cmp n sR hB).Sep K₁ := sep_mono h.1 subset_union_left
  have hQi : 0 ≤ Qi P A₀ i := by unfold Qi; positivity
  have hp := MiP.prj_lft (show i + 1 ≤ g.N by omega) q₁
  set p := MiP.lft (show i + 1 ≤ g.N by omega) q₁ with hpd
  have hpu : up M g.N p = q := by rw [← ShQ.up_prj (show i + 1 ≤ g.N by omega) p, hp, hup]
  obtain ⟨tr, htr, hnl⟩ := geo_tr (A := A) hσJ H.B.rw4 hpu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Str_ge H N (A := A) (q := q) htr) hQi)
  have hXA := XA_nn (g := g) (A := A) p
  have hXJ := XJ_nn (P := P) (n := n) (J := J) p
  have hm := XJ_many hσJ p
  obtain ⟨hqW, hfA, hfJ⟩ := vary_far H N h.1 hdis hAd hc₀ hq (by rw [MiP.dT_self]; exact Nat.zero_le _)
  have hqJ : ∀ c ∈ J, up M (i + 1) q₁ ∉ c.1.WW g := fun c hc hn => by
    rw [hup] at hn
    have := hfJ c hc q hn
    rw [MiP.dT_self] at this; exact Nat.not_lt_zero _ this
  have hq₁' : q₁ ∈ HO (famS P n K₁) i \ RR (famS P n K₁) (i + 1) := by
    rw [IsP.HR_S hσ₁ hi]; exact mem_biUnion.2 ⟨c₀, hc₀, hq₁⟩
  have h5 : (1 : ℝ) ≤ 5 ^ (i + 1) := one_le_pow₀ (by norm_num)
  have hE : ∀ (hJ : J.Nonempty), -(A₀.γ / 3) * XA g A p - A₀.γ / 20 * 5 ^ (i + 1) * XJ P n J p + A₀.γ / 4000 * (2 * XA g A p + 2 * XJ P n J p + 4 * (g.r : ℝ) * (J.card : ℝ)) ≤ -(A₀.γ / 25) * 5 ^ (i + 1) * g.r := fun hJ =>
    ex_J hγ hXA h5 (XJ_far hJ hpu hfJ) hm hr0
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    have hJ := h0.resolve_right not_nonempty_empty
    have key := H.mxd_B2 hdis h hx hi hq₁' hqJ hp hJ
    rw [regW_wt (show i + 1 ≤ g.N by omega)] at key
    refine fin_ineq (RJ := A₀.γ / 20 * 5 ^ (i + 1)) hγ N.γ1 (by linarith) N.th N.aa_th (U := 3 * Real.exp (3 * P.LL (i + 1))) (by positivity) (by rw [XA_empty, card_empty, pow_zero, mul_zero, Real.exp_zero, one_mul, one_mul, zero_add]; exact key) hnl ?_
    unfold Qi
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hE hJ)) (by positivity)
  · have key := H.mxd_B1 hdis hAd h hx N.aaK hi hq₁' hqJ hp hA
    rw [sA_wt, regW_wt (show i + 1 ≤ g.N by omega), ← mul_assoc, ← mul_assoc] at key
    refine fin_ineq (RJ := A₀.γ / 20 * 5 ^ (i + 1)) hγ N.γ1 (by linarith) N.th N.aaK_th (U := 2 * K * Real.exp (-(3 / 2) * A₀.γ * 5 ^ (i + 1 - 0) * P.rh 0)) (by positivity) (by rw [← mul_assoc, ← mul_assoc]; exact key) hnl ?_
    have hE0 : -(A₀.γ / 3) * XA g A p - A₀.γ / 20 * 5 ^ (i + 1) * XJ P n J p + A₀.γ / 4000 * (2 * XA g A p + 2 * XJ P n J p + 4 * (g.r : ℝ) * (J.card : ℝ)) ≤ 0 := by
      rcases J.eq_empty_or_nonempty with hJ | hJ
      · rw [hJ, card_empty, XJ_empty, Nat.cast_zero]
        have : A₀.γ * XA g A p ≥ 0 := by positivity
        linarith
      · refine (hE hJ).trans ?_
        have : 0 ≤ A₀.γ / 25 * 5 ^ (i + 1) * g.r := by positivity
        linarith
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 hE0)).trans ?_
    unfold Qi
    rw [H.B.r0, Nat.sub_zero]
    have h6 : K ≤ Real.exp (3 * P.LL (i + 1)) := N.KL.trans (Real.exp_le_exp.2 (by linarith [LL_mono H N hi]))
    have h7 : Real.exp (-(3 / 2) * A₀.γ * 5 ^ (i + 1) * g.r) ≤ Real.exp (-(A₀.γ / 25) * 5 ^ (i + 1) * g.r) := Real.exp_le_exp.2 (by
      have : 0 ≤ A₀.γ * 5 ^ (i + 1) * g.r := by positivity
      linarith)
    refine mul_le_mul ?_ h7 (Real.exp_pos _).le (by positivity)
    linarith

/-- **the mixed differences of the terms of the second kind.** -/
theorem mixed_b (hdis : Disjoint K₁ J) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {c₀ : (P.cmp n sR hB).C} (hc₀ : c₀ ∈ K₁) {q : Cube M} (hq : q ∈ c₀.1.RN g.N g.bx g.ρf)
    (h0 : J.Nonempty ∨ A.Nonempty) :
    |mxd A J fun A' K' => ∑ i ∈ range g.N, ∑ q₁ ∈ (HO (g := g) {c₀.1} i \ RR {c₀.1} (i + 1)).filter (fun q₁ => up M (i + 1) q₁ = q), PhB P n sR hB K₁ J A x w i q₁ (bA A A') (kJ J K')| ≤ Str' P A₀ Ct J A q * RPar.ep0 P A₀ K := by
  have hS := Str_nn H N (J := J) (A := A) q
  rw [mxd_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcard : ∀ i, (((HO (g := g) {c₀.1} i \ RR {c₀.1} (i + 1)).filter (fun q₁ => up M (i + 1) q₁ = q)).card : ℝ) ≤ 125 ^ (i + 1) := fun i => by
    have h1 := PrP.card_up (M := M) ({q} : Finset (Si M)) (i + 1)
    rw [card_singleton, mul_one] at h1
    have h2 : ((HO (g := g) {c₀.1} i \ RR {c₀.1} (i + 1)).filter (fun q₁ => up M (i + 1) q₁ = q)).card ≤ 125 ^ (i + 1) := by
      rw [← h1]
      exact card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, mem_singleton.2 (mem_filter.1 hy).2⟩
    exact_mod_cast h2
  calc ∑ i ∈ range g.N, |mxd A J fun A' K' => ∑ q₁ ∈ (HO (g := g) {c₀.1} i \ RR {c₀.1} (i + 1)).filter (fun q₁ => up M (i + 1) q₁ = q), PhB P n sR hB K₁ J A x w i q₁ (bA A A') (kJ J K')|
      ≤ ∑ i ∈ range g.N, Str' P A₀ Ct J A q * (125 ^ (i + 1) * Qi P A₀ i) := sum_le_sum fun i hi => by
        rw [mxd_sum]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q₁ hq₁ => term_b H N hdis hAd h hx hc₀ hq h0 (mem_range.1 hi) (mem_filter.1 hq₁).1 (mem_filter.1 hq₁).2).trans ?_)
        rw [sum_const, nsmul_eq_mul]
        have hQi : 0 ≤ Qi P A₀ i := by unfold Qi; positivity
        calc _ ≤ 125 ^ (i + 1) * (Str' P A₀ Ct J A q * Qi P A₀ i) := mul_le_mul_of_nonneg_right (hcard i) (mul_nonneg hS hQi)
          _ = _ := by ring
    _ = Str' P A₀ Ct J A q * ∑ i ∈ range g.N, 125 ^ (i + 1) * Qi P A₀ i := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left N.Qi_sum hS

end LhP

end

end PaperLean

end PartL

section PartM

/-! # Part M: the clauses of `Local.Hyp` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A₀ : RBase} {K cR Ct : ℝ} {n sR : ℕ} {hB : GeomB g sR} {Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ}
variable {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} {κ' : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)}

/-- the mixed difference of the statement in the form of Part C. -/
theorem mixed_eq (hE : IsExp P n A₀.γ K P.Pw κ' Ct X L E) (t : L.T) {K₁ J : Finset (P.cmp n sR hB).C} {A : Finset (Cube M)} {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c} {F : Finset (Cube M) → Finset (P.cmp n sR hB).C → ℝ}
    (hF : ∀ A' ⊆ A, ∀ K' ⊆ J, ∀ x' : A0Var M → ℝ, (∀ u, x' u = if offS J K' A A' (own u) then 0 else x u) → L.V t (K₁ ∪ K') x' w = F A' K') : L.mixed t K₁ J A x w = mxd A J F := by
  unfold Local.mixed mxd
  refine sum_congr rfl fun K' hK => sum_congr rfl fun A' hA => ?_
  rw [mem_powerset] at hK hA
  have h1 := hF A' hA K' hK (onC (univ \ (L.RR (J \ K') ∪ (A \ A'))) x) fun u => ?_
  · refine congrArg₂ (fun a b : ℝ => a * b) ?_ h1
    rw [csd _ hK, csd _ hA, csd _ hA]
  · unfold onC
    have h2 : own u ∈ (univ \ (L.RR (J \ K') ∪ (A \ A')) : Finset (Cube M)) ↔ ¬ offS J K' A A' (own u) := by
      rw [mem_sdiff, mem_union, mem_sdiff]
      unfold Local.RR offS
      rw [mem_biUnion, hE.Rm]
      simp only [mem_univ, true_and, mem_sdiff, and_assoc]
    by_cases h3 : offS J K' A A' (own u)
    · rw [if_pos h3, if_neg fun h => h2.1 h h3]
    · rw [if_neg h3, if_pos (h2.2 h3)]

variable (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (N : F1 P A₀ K Ct CT)
include H N

/-- a cube outside the sets `𝒲` of a family is far from its removed cubes. -/
theorem out_far {σ : Finset (P.cmp n sR hB).C} {q : Cube M} (h : ∀ c ∈ σ, q ∉ c.1.WW g) : ∀ z ∈ R0 (famS P n σ), P.rh 0 < dT (q : Si (side M 0)) z := fun z hz => by
  obtain ⟨c, hc, h1⟩ := mem_R0.1 hz
  by_contra h2
  refine h c hc ((SbP.mem_enl _ _ _).2 ⟨z, h1, ?_⟩)
  rw [H.B.rw4, ← H.B.r0]
  exact (not_lt.1 h2).trans (by omega)

theorem str_eq (hE : IsExp P n A₀.γ K P.Pw κ' Ct X L E) (J : Finset (P.cmp n sR hB).C) (A : Finset (Cube M)) (q : Cube M) (k : ℝ) :
    ∑ tr ∈ transv L.Rm J, (4 * Ct) ^ J.card * P.tht Ct ^ A.card * Real.exp (-(A₀.γ / 4000) * (netLen {q} (A ∪ tr) : ℝ)) * k = Str' P A₀ Ct J A q * k := by
  rw [← sum_mul]
  unfold Str'
  rw [hE.Rm]

theorem hyp_mixed (hE : IsExp P n A₀.γ K P.Pw κ' Ct X L E) (t : L.T) (σ K₁ J : Finset (P.cmp n sR hB).C) (A : Finset (Cube M)) (hσ : (P.cmp n sR hB).Sep σ) (hs : K₁ ∪ J ⊆ σ) (hdis : Disjoint K₁ J)
    (hX : ∀ c ∈ J, Disjoint (L.X t) ((P.cmp n sR hB).W c)) (hAd : Disjoint A ((P.cmp n sR hB).WW (K₁ ∪ J))) (h0 : J.Nonempty ∨ A.Nonempty) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (hx : ∀ u, |x u| ≤ P.PL Ct)
    (h : admF P n K (P.PL Ct) (K₁ ∪ J) x w) :
    |L.mixed t K₁ J A x w| ≤ ∑ q ∈ transv L.Rm J, (4 * Ct) ^ J.card * P.tht Ct ^ A.card * Real.exp (-(A₀.γ / 4000) * (netLen (L.X t) (A ∪ q) : ℝ)) * L.k σ t := by
  obtain ⟨e, h1, h2⟩ := hE.tm
  have hreg := LaP.Fh_rd P (Nat.zero_le g.N)
  rcases he : e t with q | ⟨c, q⟩
  · obtain ⟨a1, a2, a3⟩ := h1 t q he
    have hq : ∀ c ∈ J, q ∉ c.1.WW g := fun c hc hq => by
      have h3 := hX c hc
      rw [a1] at h3
      exact disjoint_left.1 h3 (mem_singleton_self q) hq
    rw [mixed_eq hE t (F := fun A' K' => PhA P n sR hB K₁ J A x w q (bA A A') (kJ J K')) fun A' hA K' hK x' hx' => by
      rw [a2]; exact VaF_sw h.1 hdis hAd hreg hK hx' hq]
    rw [a1, str_eq H N hE, a3]
    exact mixed_a H N hdis hAd h hx hq h0
  · obtain ⟨a1, a2, a3⟩ := h2 t c q he
    rw [a1, str_eq H N hE, a3]
    by_cases hc : c ∈ K₁ ∧ q ∈ c.1.RN g.N g.bx g.ρf
    · rw [if_pos ⟨hs (mem_union_left _ hc.1), hc.2⟩]
      rw [mixed_eq hE t (F := fun A' K' => ∑ i ∈ range g.N, ∑ q₁ ∈ (HO (g := g) {c.1} i \ RR {c.1} (i + 1)).filter (fun q₁ => up M (i + 1) q₁ = q), PhB P n sR hB K₁ J A x w i q₁ (bA A A') (kJ J K')) fun A' hA K' hK x' hx' => by
        rw [a2]; exact VbF_sw h.1 hdis hAd hreg hK hx' hc.1 hc.2]
      exact mixed_b H N hdis hAd h hx hc.1 hc.2 h0
    · rw [mixed_eq hE t (F := fun _ _ => 0) fun A' hA K' hK x' hx' => by
        rw [a2]
        refine if_neg fun h3 => ?_
        rcases mem_union.1 h3.1 with h4 | h4
        · exact hc ⟨h4, h3.2⟩
        · have h5 := hX c (hK h4)
          rw [a1] at h5
          exact disjoint_left.1 h5 (mem_singleton_self q) (IsP.Rc_sub c h3.2)]
      rw [mxd_zero, abs_zero]
      refine mul_nonneg (Str_nn H N q) ?_
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl

theorem hyp_value (hE : IsExp P n A₀.γ K P.Pw κ' Ct X L E) (t : L.T) (σ σ' : Finset (P.cmp n sR hB).C) (hσ : (P.cmp n sR hB).Sep σ) (hs : σ' ⊆ σ) (hX : ∀ c ∈ σ, ¬ L.X t ⊆ (P.cmp n sR hB).W c)
    (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (hx : ∀ u, |x u| ≤ P.PL Ct) (h : admF P n K (P.PL Ct) σ' x w) : |L.V t σ' x w| ≤ L.k σ t := by
  obtain ⟨e, h1, h2⟩ := hE.tm
  rcases he : e t with q | ⟨c, q⟩
  · obtain ⟨a1, a2, a3⟩ := h1 t q he
    rw [a2, a3]
    refine value_a H N h hx (out_far H N fun c hc hq => hX c (hs hc) ?_)
    rw [a1]; exact singleton_subset_iff.2 hq
  · obtain ⟨a1, a2, a3⟩ := h2 t c q he
    have h3 : L.V t σ' x w = 0 := by
      rw [a2]
      refine if_neg fun h3 => hX c (hs h3.1) ?_
      rw [a1]; exact singleton_subset_iff.2 (IsP.Rc_sub c h3.2)
    rw [h3, abs_zero]; exact L.k_nonneg σ t

omit H N in
theorem treeLen_one (z : Cube M) : treeLen ({z} : Finset (Cube M)) = 0 := by
  refine Nat.le_zero.1 (Nat.sInf_le ⟨∅, sum_empty, fun a ha b hb => ?_⟩)
  rw [mem_singleton.1 ha, mem_singleton.1 hb]

theorem hyp_sumk (hE : IsExp P n A₀.γ K P.Pw κ' Ct X L E) (σ : Finset (P.cmp n sR hB).C) (hσ : (P.cmp n sR hB).Sep σ) (z : Cube M) :
    ∑ t with z ∈ L.X t, L.k σ t * Real.exp (1 * (((L.X t).card : ℝ) + (treeLen (L.X t) : ℝ))) ≤ 4 * Ct := by
  obtain ⟨e, h1, h2⟩ := hE.tm
  have hC := N.Ct4
  rw [sum_filter, ← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have b1 : ∀ q, (if z ∈ L.X (e.symm (Sum.inl q)) then L.k σ (e.symm (Sum.inl q)) * Real.exp (1 * (((L.X (e.symm (Sum.inl q))).card : ℝ) + (treeLen (L.X (e.symm (Sum.inl q))) : ℝ))) else 0) = if q = z then Ct * Real.exp 1 else 0 := fun q => by
    obtain ⟨a1, -, a3⟩ := h1 _ q (e.apply_symm_apply _)
    rw [a1, a3, treeLen_one, card_singleton]
    by_cases hq : q = z
    · rw [if_pos hq, if_pos (mem_singleton.2 hq.symm)]; norm_num
    · rw [if_neg hq, if_neg fun h => hq (mem_singleton.1 h).symm]
  have b2 : ∀ c q, (if z ∈ L.X (e.symm (Sum.inr (c, q))) then L.k σ (e.symm (Sum.inr (c, q))) * Real.exp (1 * (((L.X (e.symm (Sum.inr (c, q)))).card : ℝ) + (treeLen (L.X (e.symm (Sum.inr (c, q)))) : ℝ))) else 0) =
      if q = z then (if c ∈ σ ∧ z ∈ c.1.RN g.N g.bx g.ρf then RPar.ep0 P A₀ K else 0) * Real.exp 1 else 0 := fun c q => by
    obtain ⟨a1, -, a3⟩ := h2 _ c q (e.apply_symm_apply _)
    rw [a1, a3, treeLen_one, card_singleton]
    by_cases hq : q = z
    · subst hq
      have e1 : (1 * (((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ))) = 1 := by norm_num
      rw [if_pos rfl, if_pos (mem_singleton_self _), e1]; rfl
    · rw [if_neg hq, if_neg fun h => hq (mem_singleton.1 h).symm]
  simp only [b1, b2]
  rw [sum_ite_eq' univ z, if_pos (mem_univ _)]
  have b3 : ∀ c : (P.cmp n sR hB).C, ∑ q : Cube M, (if q = z then (if c ∈ σ ∧ z ∈ c.1.RN g.N g.bx g.ρf then RPar.ep0 P A₀ K else 0) * Real.exp 1 else 0) = (if c ∈ σ ∧ z ∈ c.1.RN g.N g.bx g.ρf then RPar.ep0 P A₀ K else 0) * Real.exp 1 := fun c => by
    rw [sum_ite_eq' univ z, if_pos (mem_univ _)]
  rw [sum_congr rfl fun c _ => b3 c, ← sum_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have b4 : (((univ : Finset (P.cmp n sR hB).C).filter fun c => c ∈ σ ∧ z ∈ c.1.RN g.N g.bx g.ρf).card : ℝ) ≤ 1 := by
    have : ((univ : Finset (P.cmp n sR hB).C).filter fun c => c ∈ σ ∧ z ∈ c.1.RN g.N g.bx g.ρf).card ≤ 1 := card_le_one.2 fun c hc c' hc' => by
      obtain ⟨-, d1, d2⟩ := mem_filter.1 hc
      obtain ⟨-, d3, d4⟩ := mem_filter.1 hc'
      exact IsP.W_one hσ d1 d3 (IsP.Rc_sub c d2) (IsP.Rc_sub c' d4)
    exact_mod_cast this
  have b5 := H.ep1
  have b6 : 0 < RPar.ep0 P A₀ K := Real.exp_pos _
  have b7 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have b8 : (((univ : Finset (P.cmp n sR hB).C).filter fun c => c ∈ σ ∧ z ∈ c.1.RN g.N g.bx g.ρf).card : ℝ) * RPar.ep0 P A₀ K ≤ 1 := by
    calc _ ≤ 1 * RPar.ep0 P A₀ K := mul_le_mul_of_nonneg_right b4 b6.le
      _ ≤ 1 := by rw [one_mul]; exact b5
  have b9 := Real.exp_pos (1 : ℝ)
  have b10 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
  nlinarith

theorem hypAll (hE : IsExp P n A₀.γ K P.Pw κ' Ct X L E) : L.Hyp (admF P n K (P.PL Ct)) (P.PL Ct) (4 * Ct) (P.tht Ct) (A₀.γ / 4000) 1 where
  sumk := fun σ hσ z => hyp_sumk H N hE σ hσ z
  value := fun t σ σ' hσ hs hX x w hx h => hyp_value H N hE t σ σ' hσ hs hX x w hx h
  mixed := fun t σ K₁ J A hσ hs hdis hX hAd h0 x w hx h => hyp_mixed H N hE t σ K₁ J A hσ hs hdis hX hAd h0 x w hx h

end LhP

end

end PaperLean

end PartM

section PartQ

/-! # Part Q: the numbers -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

open NewLeanP5 ShipGas

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A₀ : RBase} {K cR Ct : ℝ}

/-- the coupling in units of the unit lattice. -/
theorem e_sq (hee : 0 < P.p.e₀) : (1 / 5 : ℝ) ^ (g.N - 0) / P.p.e₀ ^ 2 = (P.p.eh 0 ^ 2)⁻¹ := by
  unfold Par.eh
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, ← pow_mul, mul_comm (g.N - 0) 2, pow_mul, h5, mul_inv, one_div, inv_pow]
  field_simp

set_option maxHeartbeats 2000000 in
theorem f0_ex {Cd Cp c₁ cb cD Cc Ce cs t₀ δ₀ W : ℝ} (E : C1P.En P A₀ K cR Cd Cp c₁ cb cD Cc Ce) (B : Bs P A₀ K cR Ct A₀.k A₀.gM cs) (ind : P.RegInd A₀ K cR 0) (hCp : 1 ≤ Cp) (hCe : 1 ≤ Ce)
    (hK : 100 ≤ K) (hγK : 2000 ≤ A₀.γ * K) (hcR : 0 < cR) (hδ : 0 < δ₀) (hx : P.p.xh 0 = δ₀) (ht : 0 < t₀) (t1 : δ₀ + t₀ ≤ A₀.k.c₂) (t2 : A₀.k.Cm * (δ₀ + t₀) ≤ cD) (t3 : δ₀ ≤ A₀.k.c₀ / 5) (t4 : A₀.k.Cm * δ₀ ≤ cR / 2)
    (hCt : 4 ≤ Ct) (hCF : 2 * K + 32 * Ce * K ^ 6 / t₀ ^ 3 + 5 ≤ Ct)
    (hL1 : 1 ≤ P.LL 0) (hL2 : K ≤ P.LL 0) (hL3 : 2 * A₀.k.Cm * Ct ≤ P.LL 0) (hW0 : 0 < W) (hW : P.LL 0 ^ 4 * Real.exp (-(1 / 6) * P.LL 0) ≤ W⁻¹)
    (w1 : K ^ 2 ≤ W) (w2 : Ct ≤ W) (w3 : 4 * K ^ 2 / t₀ ≤ W) (w4 : 2 * A₀.k.Cm * K ^ 2 / cR ≤ W) (w5 : Ct / A₀.k.c₁ ≤ W) (w6 : 2 * Ct / δ₀ ≤ W) (w7 : 2 * K ^ 2 / δ₀ ≤ W) (w8 : Cp * Ce ≤ W) (w9 : 8 * Ce * K ^ 4 / t₀ ^ 2 ≤ W) :
    ∃ T : ℝ, F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs (32 * Ce * K ^ 6 / t₀ ^ 3) T ∧ F1 P A₀ K Ct (32 * Ce * K ^ 6 / t₀ ^ 3) := by
  have hG := E.N.good
  have hee := hG.e_pos
  have he := ScP.eh_exp hG 0
  set l := P.LL 0 with hl
  have hγ := E.N.ok.γ_pos
  have hγM := E.N.ok.γ_le
  have hgM := E.N.ok.gM_le
  have hK0 : 0 < K := by linarith
  have hCt0 : 0 < Ct := by linarith
  have hCm := A₀.k.Cm_le
  have hc1 := A₀.k.c₁_pos
  have hl4 : 1 ≤ l ^ 4 := one_le_pow₀ hL1
  -- everything small
  have sm : ∀ (X s : ℝ), 0 ≤ X → X ≤ W → s ≤ -(1 / 6) * l → X * (l ^ 4 * Real.exp s) ≤ 1 := fun X s h0 h1 h2 => by
    have h3 : l ^ 4 * Real.exp s ≤ W⁻¹ := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)).trans hW
    calc X * (l ^ 4 * Real.exp s) ≤ W * W⁻¹ := mul_le_mul h1 h3 (by positivity) hW0.le
      _ = 1 := mul_inv_cancel₀ hW0.ne'
  have sm' : ∀ (X s : ℝ), 0 ≤ X → X ≤ W → s ≤ -(1 / 6) * l → X * Real.exp s ≤ 1 := fun X s h0 h1 h2 =>
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hl4) h0).trans (sm X s h0 h1 h2)
  -- the numbers
  have hPw : P.Pw = l ^ 4 := rfl
  have hPL : P.PL Ct = Ct * l ^ 4 := rfl
  have hPL1 : 1 ≤ P.PL Ct := by rw [hPL]; nlinarith
  have hPL0 : 0 < P.PL Ct := by linarith
  have he3 : P.p.eh 0 ^ (1 / 3 : ℝ) = Real.exp (-(1 / 3) * l) := by rw [he, ← Real.exp_mul]; congr 1; ring
  have hth : P.tht Ct = Ct * Real.exp (-(1 / 3) * l) * P.PL Ct := by unfold RPar.tht; rw [he3]
  have hth0 : 0 < P.tht Ct := by rw [hth]; positivity
  have hth1 : P.tht Ct ≤ Ct := by
    have h1 := sm Ct (-(1 / 3) * l) hCt0.le w2 (by linarith)
    rw [hth, hPL]
    calc Ct * Real.exp (-(1 / 3) * l) * (Ct * l ^ 4) = Ct * (Ct * (l ^ 4 * Real.exp (-(1 / 3) * l))) := by ring
      _ ≤ Ct * 1 := mul_le_mul_of_nonneg_left h1 hCt0.le
      _ = Ct := mul_one _
  have hV : RPar.aa P K Ct * P.PL Ct = K ^ 2 * Real.exp (1 / 3 * l) := by
    unfold RPar.aa
    rw [hth]
    have h1 : Real.exp (1 / 3 * l) = (Real.exp (-(1 / 3) * l))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h2 := (Real.exp_pos (-(1 / 3) * l)).ne'
    have h3 := hCt0.ne'
    have h4 := hPL0.ne'
    rw [h1, mul_inv, mul_inv]
    calc K ^ 2 * Ct * (Ct⁻¹ * (Real.exp (-(1 / 3) * l))⁻¹ * (P.PL Ct)⁻¹) * P.PL Ct = K ^ 2 * (Real.exp (-(1 / 3) * l))⁻¹ * (Ct * Ct⁻¹) * ((P.PL Ct)⁻¹ * P.PL Ct) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h3, inv_mul_cancel₀ h4, mul_one, mul_one]
  have ha1 : 1 ≤ RPar.aa P K Ct := by
    unfold RPar.aa
    rw [← div_eq_mul_inv, one_le_div hth0]
    refine hth1.trans (le_mul_of_one_le_left hCt0.le (by nlinarith))
  have hx5 : P.p.x₀ * 5 ^ (g.N - 0) = δ₀ := hx
  have heV : P.p.eh 0 * (RPar.aa P K Ct * P.PL Ct) = K ^ 2 * Real.exp (-(2 / 3) * l) := by
    rw [hV, he, mul_left_comm, ← Real.exp_add]; congr 2; ring
  set v := K ^ 2 * Real.exp (-(2 / 3) * l) with hv
  have hv0 : 0 < v := by positivity
  have hvt : 4 * v ≤ t₀ := by
    have h1 := sm' (4 * K ^ 2 / t₀) (-(2 / 3) * l) (by positivity) w3 (by linarith)
    rw [div_mul_eq_mul_div, div_le_one ht] at h1
    rw [hv]; linarith
  -- the factor by which the labels may grow
  refine ⟨t₀ / (2 * v), ?_, ?_⟩
  · have hTV : P.p.eh 0 * (2 * (t₀ / (2 * v)) * (RPar.aa P K Ct * P.PL Ct)) = t₀ := by
      rw [show P.p.eh 0 * (2 * (t₀ / (2 * v)) * (RPar.aa P K Ct * P.PL Ct)) = 2 * (t₀ / (2 * v)) * (P.p.eh 0 * (RPar.aa P K Ct * P.PL Ct)) by ring, heV]
      field_simp
    have hu : ∀ X : ℝ, X * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) / P.p.e₀ ^ 2 = X * Ce * Real.exp (2 * l) := fun X => by
      rw [show X * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) / P.p.e₀ ^ 2 = X * Ce * ((1 / 5 : ℝ) ^ (g.N - 0) / P.p.e₀ ^ 2) by ring, e_sq hee, he, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 2; push_cast; ring
    have hT1 : 1 / (t₀ / (2 * v)) = 2 * v / t₀ := by rw [one_div_div]
    have hrho : P.rho = δ₀ * Real.exp l := by
      unfold RPar.rho; rw [hx, he, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    have hrho0 : 0 < P.rho := by rw [hrho]; positivity
    have hPr : P.PL Ct / P.rho = Ct / δ₀ * (l ^ 4 * Real.exp (-1 * l)) := by
      rw [hrho, hPL, neg_one_mul, Real.exp_neg]; field_simp
    have hpk : P.pk 0 = l ^ 8 := rfl
    refine ⟨E, B, ind, ha1, ?_, ScP.eh_pos hG 0, hPL1, ?_, by rw [hx5, hTV]; exact t1, by rw [hx5, hTV]; exact t2, ?_, ?_, ?_, by rw [hx5]; exact t3, ?_, ?_, ?_, hrho0, ?_, ?_⟩
    · -- aV
      rw [hV, he, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]
      have h1 := sm' (K ^ 2) (-(1 / 6) * l) (by positivity) w1 le_rfl
      calc K ^ 2 * Real.exp (1 / 3 * l) = (K ^ 2 * Real.exp (-(1 / 6) * l)) * Real.exp (1 / 2 * l) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 1 * Real.exp (1 / 2 * l) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = _ := by rw [one_mul]; congr 1; ring
    · rw [le_div_iff₀ (by positivity)]; linarith
    · -- t3
      rw [hx5, heV, mul_add]
      have h1 := sm' (2 * A₀.k.Cm * K ^ 2 / cR) (-(2 / 3) * l) (by positivity) w4 (by linarith)
      rw [div_mul_eq_mul_div, div_le_one hcR] at h1
      have h2 : A₀.k.Cm * v ≤ cR / 2 := by rw [hv]; linarith
      linarith
    · -- the remainder of third order
      rw [hu, hT1]
      refine le_of_eq ?_
      have h1 : v ^ 3 * Real.exp (2 * l) = K ^ 6 := by
        rw [hv, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, ← pow_mul]
        have : ((3 : ℕ) : ℝ) * (-(2 / 3) * l) + 2 * l = 0 := by push_cast; ring
        rw [this, Real.exp_zero, mul_one]
      rw [div_pow, mul_pow]
      field_simp
      linear_combination 32 * h1
    · -- the second order part
      rw [hu, hT1]
      have h1 : v ^ 2 * Real.exp (2 * l) = K ^ 4 * Real.exp (2 / 3 * l) := by
        rw [hv, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, ← pow_mul]
        congr 2; push_cast; ring
      have h2 := sm' (8 * Ce * K ^ 4 / t₀ ^ 2) (-(7 / 3) * l) (by positivity) w9 (by linarith)
      calc 2 * (2 * v / t₀) ^ 2 * Ce * Real.exp (2 * l) = 8 * Ce / t₀ ^ 2 * (v ^ 2 * Real.exp (2 * l)) := by rw [div_pow, mul_pow]; ring
        _ = (8 * Ce * K ^ 4 / t₀ ^ 2 * Real.exp (-(7 / 3) * l)) * Real.exp (3 * l) := by
            rw [h1, mul_assoc (8 * Ce * K ^ 4 / t₀ ^ 2), ← Real.exp_add, show -(7 / 3) * l + 3 * l = 2 / 3 * l by ring]; ring
        _ ≤ 1 * Real.exp (3 * l) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = _ := one_mul _
    · -- c2
      have h1 := sm (Ct / A₀.k.c₁) (-1 * l) (by positivity) w5 (by linarith)
      rw [div_mul_eq_mul_div, div_le_one hc1] at h1
      rw [he, hPL]
      calc Real.exp (-l) * (Ct * l ^ 4) = Ct * (l ^ 4 * Real.exp (-1 * l)) := by rw [neg_one_mul]; ring
        _ ≤ _ := h1
    · -- c3
      unfold RPar.Omg
      rw [hpk, hPL]
      have hr := C1P.rh_lo hG hK0.le B.N0 (Nat.zero_le g.N)
      have h0 := (ScP.eh_pos hG 0).le
      have h1 : (1 : ℝ) ≤ K ^ 6 := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ P.rh 0 := le_trans (by nlinarith) hr
      have h3 : 1 ≤ K ^ 6 * P.rh 0 := one_le_mul_of_one_le_of_one_le h1 h2
      have h4 : 2 * A₀.k.Cm * Ct ≤ l ^ 4 := hL3.trans (by
        calc l = l ^ 1 := (pow_one l).symm
          _ ≤ l ^ 4 := pow_le_pow_right₀ hL1 (by norm_num))
      calc 2 * (A₀.k.Cm * (P.p.eh 0 * (Ct * l ^ 4))) = (2 * A₀.k.Cm * Ct) * (P.p.eh 0 * l ^ 4) := by ring
        _ ≤ l ^ 4 * (P.p.eh 0 * l ^ 4) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 1 * (P.p.eh 0 * l ^ 8) := by ring
        _ ≤ (K ^ 6 * P.rh 0) * (P.p.eh 0 * l ^ 8) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
    · -- c4
      have hr := C1P.rh_lo hG hK0.le B.N0 (Nat.zero_le g.N)
      have hr1 := E.N.rh100 0 (Nat.zero_le _)
      have h1 : (P.rh 0 : ℝ) / 16 ≤ ((P.rh 0 / 8 : ℕ) : ℝ) := by
        have h2 : P.rh 0 ≤ 16 * (P.rh 0 / 8) := by omega
        have h3 : (P.rh 0 : ℝ) ≤ 16 * ((P.rh 0 / 8 : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      have h4 : 3 * l ≤ A₀.gM / 2 * ((P.rh 0 / 8 : ℕ) : ℝ) := by
        have h5 : 2000 * l ≤ A₀.γ * (K * l) := by have := mul_le_mul_of_nonneg_right hγK (by linarith : 0 ≤ l); linarith
        have h6 : A₀.γ * (K * l) ≤ A₀.gM * P.rh 0 := mul_le_mul (by linarith) hr (by positivity) (by linarith)
        have h7 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ A₀.gM / 2)
        linarith
      rw [show Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) * Real.exp (-(A₀.gM / 2) * ((P.rh 0 / 8 : ℕ) : ℝ)) / P.p.e₀ ^ 2 = (Cp * Real.exp (-(A₀.gM / 2) * ((P.rh 0 / 8 : ℕ) : ℝ))) * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) / P.p.e₀ ^ 2 by ring, hu]
      calc Cp * Real.exp (-(A₀.gM / 2) * ((P.rh 0 / 8 : ℕ) : ℝ)) * Ce * Real.exp (2 * l) = Cp * Ce * Real.exp (-(A₀.gM / 2) * ((P.rh 0 / 8 : ℕ) : ℝ) + 2 * l) := by rw [Real.exp_add]; ring
        _ ≤ 1 := sm' (Cp * Ce) _ (by positivity) w8 (by linarith)
    · -- r1
      rw [hPr]
      have h1 := sm (2 * Ct / δ₀) (-1 * l) (by positivity) w6 (by linarith)
      have h2 : 2 * (Ct / δ₀ * (l ^ 4 * Real.exp (-1 * l))) = 2 * Ct / δ₀ * (l ^ 4 * Real.exp (-1 * l)) := by ring
      linarith
    · -- r2
      have h1 := sm' (2 * K ^ 2 / δ₀) (-(2 / 3) * l) (by positivity) w7 (by linarith)
      calc RPar.aa P K Ct * (2 * (P.PL Ct / P.rho)) = 2 * (RPar.aa P K Ct * P.PL Ct) / P.rho := by ring
        _ = 2 * K ^ 2 / δ₀ * Real.exp (-(2 / 3) * l) := by
            rw [hV, hrho]
            have h2 : Real.exp (-(2 / 3) * l) * Real.exp l = Real.exp (1 / 3 * l) := by rw [← Real.exp_add]; congr 1; ring
            rw [← h2]; field_simp
        _ ≤ 1 := h1
  · have hr := C1P.rh_lo hG hK0.le B.N0 (Nat.zero_le g.N)
    have hr2 := C1P.rh_hi hG hK0.le B.N0 (Nat.zero_le g.N)
    rw [B.r0] at hr hr2
    refine ⟨hγ, by linarith, by linarith, hr, ?_, by linarith, hL1, ?_, hCt, hCF, hth0, hth1.trans (le_mul_of_one_le_left hCt0.le (by linarith)), fun i hi => C1P.LL_next hG hi⟩
    · have : 0 ≤ K * P.LL 0 := by positivity
      linarith
    · have := Real.add_one_le_exp (3 * P.LL 0); linarith

end LhP

end

end PaperLean

end PartQ

section PartR

/-! # Part R: the assembly -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LhP

/-- all clauses for given parameters. -/
theorem loc_fin [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A₀ : RBase} {K cR Ct η δ₀ : ℝ} {Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ} (H : F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (N : F1 P A₀ K Ct CT)
    (hP : P.Good A₀ K cR η) (h0 : 0 < η) (h1 : η ≤ 1 / 4) (hK : 100 ≤ K) (hδ : 0 < δ₀) (hx : P.p.xh 0 = δ₀) (hl : -2 * Real.log δ₀ ≤ P.LL 0)
    (hH : ∀ n, g.N = n + 1 → ∀ X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ, (∀ i, Measurable (X i)) →
      (∀ σ : Fam g, IsFam g σ → ∀ (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1),
        (∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, NewLeanP5.dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e) →
        (∀ c : ↥σ, P.Rgc n c.1 y (w c) K X ≠ 0) → P.OKw K σ (glu n σ w) g.N 0 y ∧ P.OKz K σ y) ∧
      ∀ c : Str g.p, IsComp g c → ((∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F') →
          ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, NewLeanP5.dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X) ∧
        Measurable fun z : Yy (side M 0) × HV n c => P.Rgc n c z.1 z.2 K X) :
    ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (κ' : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A₀.γ K P.Pw κ' Ct X L E →
      IsAdm (P.cmp n sR hB) (P.PL Ct) (admF P n K (P.PL Ct)) ∧ L.Hyp (admF P n K (P.PL Ct)) (P.PL Ct) (4 * Ct) (P.tht Ct) (A₀.γ / 4000) 1 ∧
        ∀ σ, (P.cmp n sR hB).Sep σ → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → admF P n K (P.PL Ct) σ x w := by
  intro n hN sR hB X κ' L E hE
  have hN0 := H.B.N0
  have hQ := IsP.nums_ok hP h0 h1 hK hδ hx hl hN0
  have hPL : P.Pw ≤ P.PL Ct := by
    unfold RPar.PL
    have h2 := hQ.Pw_one
    have h3 := N.Ct4
    nlinarith
  have hs0 : P.s 0 + 6 ≤ g.ρw := by
    have h2 : P.s 0 = P.rh 1 / 10 - 6 := hP.s_eq 0
    have h3 := H.E.N.rh100 1 hN0
    have h4 := hP.rh_zero.2
    rw [H.B.rw4, h4, h2]; omega
  refine ⟨isAdm H.B H.γ0, hypAll H N hE, fun σ hσ x w hΦ => adm_last H.B hQ hs0 hN hPL (fun X hX => hH n hN X hX) (X := X) hσ fun c hc => ?_⟩
  have h2 := hΦ c hc
  rwa [hE.Phi] at h2

end LhP

/-- **T7, L15.** The bounds of the local terms. -/
theorem locHyp [LamR] (h1 : RegAllN) (h2 : StartF) : LocHyp := by
  refine TPre.use ((RLem.and h1 heldRd).and C1P.bas) h2 fun A hA => ?_
  obtain ⟨B, V, m, τ₁, ρv, hBk, hBg, C⟩ := ShQ.cls A.δ A.Mc A.gM A.k hA.δ_pos hA.Mc_le hA.gM_pos hA.gM_le hA.F1 hA.F3 hA.hol
  obtain ⟨Cp, c₁, hCp, hc1, hc₁, hcm⟩ := C1P.cmpG hA.δ_pos hA.Mc_le hA.gM_pos hA.gM_le hA.F1
  have e3' : A.gM = B.gM := hBg.symm
  have e4' : A.k = B.k := hBk.symm
  obtain ⟨K₄, b4, HF1⟩ := ShQ.fls C A hA rfl rfl e3' e4'
  obtain ⟨cD₀, Cc, Ce, cR₁, η₁, x1, x2, hCe, x4, x5, x6, HX⟩ := LaP.ctx_ex A hA hA.δ_pos hA.Mc_le
  have hγ := hA.γ_pos
  have hCp0 : 0 < Cp := by linarith
  have hCm := A.k.Cm_le
  have hc0 := A.k.c₀_pos
  have hc2 := A.k.c₂_pos
  have hc1' := A.k.c₁_pos
  have hcD0 : 0 < min cD₀ B.cs := lt_min x1 C.cs0
  have hcb0 : 0 < min c₁ (min cD₀ B.cs) / Cp := div_pos (lt_min hc1 hcD0) hCp0
  have hcbC : Cp * (min c₁ (min cD₀ B.cs) / Cp) = min c₁ (min cD₀ B.cs) := by field_simp
  refine ⟨max K₄ (max 100 (2000 / A.γ)), b4.trans (le_max_left _ _), fun K hK => ?_⟩
  have k0 := (le_max_left _ _).trans hK
  have k6 : 100 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k7 : 2000 ≤ A.γ * K := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
    rw [div_le_iff₀ hγ] at this; linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨r₄, c4, HF2⟩ := HF1 K k0
  clear HF1
  obtain ⟨ζ, z0, z1, hz⟩ := C1P.cr_ex (K := K) (S := 0) C.Cd1 C.Cc1 hCm hcb0 hcD0 (by linarith) le_rfl
  refine ⟨min r₄ (min (cR₁ / K) ζ), lt_min c4 (lt_min (by positivity) z0), fun cR h0 hcR => ?_⟩
  have hq := hz cR h0 ((hcR.trans (min_le_right _ _)).trans (min_le_right _ _))
  have y5 : cR ≤ cR₁ / K := (hcR.trans (min_le_right _ _)).trans (min_le_left _ _)
  obtain ⟨ξ, v0, v1, hv⟩ := C1P.eta_ex (K := K) (c5 := 0) (c6 := 0) (c7 := 0) (c8 := 0) hγ (by linarith) hcb0 hcD0 hCm le_rfl le_rfl le_rfl le_rfl
  -- the numbers
  generalize hcDd : min cD₀ B.cs = cD at hcD0 hcb0 hcbC hz hq hv
  generalize hcbd : min c₁ cD / Cp = cb at hcb0 hcbC hz hq hv
  have hcD1 : cD ≤ cD₀ := by rw [← hcDd]; exact min_le_left _ _
  have ht0 : 0 < min (A.k.c₂ / 2) (cD / (2 * A.k.Cm)) := lt_min (by positivity) (by positivity)
  generalize htd : min (A.k.c₂ / 2) (cD / (2 * A.k.Cm)) = t₀ at ht0
  have ht1 : t₀ ≤ A.k.c₂ / 2 := by rw [← htd]; exact min_le_left _ _
  have ht2 : A.k.Cm * t₀ ≤ cD / 2 := by
    have h3 : t₀ ≤ cD / (2 * A.k.Cm) := by rw [← htd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  obtain ⟨η, d4, d5, HF3⟩ := HF2 cR h0 (hcR.trans (min_le_left _ _)) (min (min η₁ ξ) (min (1 / 4) (min (A.k.c₀ / 5) (min t₀ (cR / (2 * A.k.Cm))))))
    (lt_min (lt_min x5 v0) (lt_min (by norm_num) (lt_min (by positivity) (lt_min ht0 (by positivity)))))
  clear HF2
  have o1 : η ≤ η₁ := d5.trans ((min_le_left _ _).trans (min_le_left _ _))
  have o2 : η ≤ ξ := d5.trans ((min_le_left _ _).trans (min_le_right _ _))
  have o3 := d5.trans (min_le_right _ _)
  have o4 : η ≤ 1 / 4 := o3.trans (min_le_left _ _)
  have o5 : η ≤ A.k.c₀ / 5 := o3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have o6 : η ≤ t₀ := o3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have o7 : η ≤ cR / (2 * A.k.Cm) := o3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨η, d4, fun δ₀ hδ hδ' => ⟨max 4 (2 * K + 32 * Ce * K ^ 6 / t₀ ^ 3 + 5), le_max_of_le_left (by norm_num), fun Ct hCt a b _ _ => ?_⟩⟩
  have hCt4 : 4 ≤ Ct := (le_max_left _ _).trans hCt
  have hCe0 : 0 < Ce := by linarith
  have hCt0 : 0 < Ct := by linarith
  -- one number that is larger than all that is needed
  have p1 : 0 ≤ K ^ 2 := by positivity
  have p3 : 0 ≤ 4 * K ^ 2 / t₀ := by positivity
  have p4 : 0 ≤ 2 * A.k.Cm * K ^ 2 / cR := by positivity
  have p5 : 0 ≤ Ct / A.k.c₁ := by positivity
  have p6 : 0 ≤ 2 * Ct / δ₀ := by positivity
  have p7 : 0 ≤ 2 * K ^ 2 / δ₀ := by positivity
  have p8 : 0 ≤ Cp * Ce := by positivity
  have p9 : 0 ≤ 8 * Ce * K ^ 4 / t₀ ^ 2 := by positivity
  obtain ⟨W, hW0, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ : ∃ W : ℝ, 0 < W ∧ K ^ 2 ≤ W ∧ Ct ≤ W ∧ 4 * K ^ 2 / t₀ ≤ W ∧ 2 * A.k.Cm * K ^ 2 / cR ≤ W ∧ Ct / A.k.c₁ ≤ W ∧ 2 * Ct / δ₀ ≤ W ∧ 2 * K ^ 2 / δ₀ ≤ W ∧ Cp * Ce ≤ W ∧ 8 * Ce * K ^ 4 / t₀ ^ 2 ≤ W :=
    ⟨K ^ 2 + Ct + 4 * K ^ 2 / t₀ + 2 * A.k.Cm * K ^ 2 / cR + Ct / A.k.c₁ + 2 * Ct / δ₀ + 2 * K ^ 2 / δ₀ + Cp * Ce + 8 * Ce * K ^ 4 / t₀ ^ 2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨l₁, hl₁⟩ := GoP.small_of 1 W⁻¹ (1 / 6) 4 (inv_pos.2 hW0) (by norm_num)
  refine ⟨max l₁ (max K (max (2 * A.k.Cm * Ct) (-2 * Real.log δ₀))), fun M κ _ g P hP hx hl Hr Hs => ?_⟩
  obtain ⟨⟨hreg, hheld⟩, hbas⟩ := Hr
  intro n hN
  have hN0 : 0 < g.N := by omega
  have l0 := (le_max_right _ _).trans hl
  have l1 : K ≤ P.LL 0 := (le_max_left _ _).trans l0
  have l2 : 2 * A.k.Cm * Ct ≤ P.LL 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans l0
  have l3 : -2 * Real.log δ₀ ≤ P.LL 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans l0
  have l4 := hl₁ (P.LL 0) ((le_max_left _ _).trans hl)
  obtain ⟨ad, rg, sh, kr⟩ := hbas
  have F := HF3 M κ g P hP 0 hN0
  have X := HX K k6 cR h0 y5 η d4 o1 M κ g P hP
  obtain ⟨u1, u2, u3, -⟩ := hv η d4 o2
  obtain ⟨En, -, -⟩ := C1P.env (Cp := Cp) (c₁ := c₁) (cb := cb) (cD := cD) hA C e3' e4' hcm hCp hc₁ d4 (o2.trans v1) hP F X ad sh rg hcD0 hcD1 hcb0 (hcbC.le.trans (min_le_left _ _)) (hcbC.le.trans (min_le_right _ _)) k6 k7 hq.1 hq.2.1 hq.2.2.1 u1 u2 u3
  have hBs : LhP.Bs P A K cR Ct A.k A.gM B.cs := ⟨hN0, by rw [e3', e4']; exact F.al.G, hP.ρw_eq, hP.rh_zero.1.trans hP.rh_zero.2.symm, Hs, by unfold RPar.PL RPar.Pw; positivity⟩
  have hd' : A.k.Cm * δ₀ ≤ cR / 2 := by
    have h3 := hδ'.trans o7
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  have hd'' : A.k.Cm * δ₀ ≤ cD / 2 := (mul_le_mul_of_nonneg_left (hδ'.trans o6) (by linarith)).trans ht2
  obtain ⟨T, H, N⟩ := LhP.f0_ex En hBs (hreg hN0 0 (Nat.zero_le _)) hCp hCe k6 k7 h0 hδ hx ht0 (by linarith [hδ'.trans o6]) (by rw [mul_add]; linarith) (hδ'.trans o5) hd' hCt4 ((le_max_right _ _).trans hCt) (by linarith) l1 l2 hW0
    (le_trans (le_of_eq (by rw [one_mul]; congr 2; ring)) l4) w1 w2 w3 w4 w5 w6 w7 w8 w9
  exact LhP.loc_fin H N hP d4 o4 k6 hδ hx l3 hheld n hN

end

end PaperLean

end PartR

#print axioms PaperLean.locHyp
