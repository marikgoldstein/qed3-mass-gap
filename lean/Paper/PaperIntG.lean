import PaperIntF

/-!
# The sum over the families of components: `IntSum`, part G: the integral of one family is the integral of its structure
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace IsP

open NewLeanP5 ShipGas

section Fam

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}
  {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ)

/-! ### the two index sets of a family -/

/-- components as elements of the family of structures. -/
def eS (σ : Finset (P.cmp n sR hB).C) : ↥σ ≃ ↥(famS P n σ) := Equiv.ofBijective (fun c => ⟨c.1.1, mem_image_of_mem _ c.2⟩) ⟨fun c c' h => by
  have h1 : c.1.1 = c'.1.1 := congrArg (fun q : ↥(famS P n σ) => q.1) h
  exact Subtype.ext (Subtype.ext h1), fun c => by
  obtain ⟨c', hc', h⟩ := mem_image.1 c.2
  exact ⟨⟨c', hc'⟩, Subtype.ext h⟩⟩

/-- held variables of the family of structures from those of the components. -/
def eV (σ : Finset (P.cmp n sR hB).C) : (∀ c : ↥σ, HV n c.1.1) ≃ᵐ (∀ c : ↥(famS P n σ), HV n c.1) := MeasurableEquiv.piCongrLeft (fun c : ↥(famS P n σ) => HV n c.1) (eS σ)

theorem eV_apply (v : ∀ c : ↥σ, HV n c.1.1) (c : ↥σ) : eV σ v (eS σ c) = v c := Equiv.piCongrLeft_apply_apply (fun c : ↥(famS P n σ) => HV n c.1) (eS σ) v c

theorem mp_eV : MeasurePreserving (eV σ) (Measure.pi fun c : ↥σ => mHV n c.1.1) (Measure.pi fun c : ↥(famS P n σ) => mHV n c.1) := measurePreserving_piCongrLeft (fun c : ↥(famS P n σ) => mHV n c.1) (eS σ)

theorem prod_eV [LamR] (y : Yy (side M 0)) (v : ∀ c : ↥σ, HV n c.1.1) : ∏ c : ↥(famS P n σ), P.Rgc n c.1 y (eV σ v c) K X = ∏ c : ↥σ, P.Rgc n c.1.1 y (v c) K X := by
  rw [← (eS σ).prod_comp]
  exact prod_congr rfl fun c _ => by rw [eV_apply]; rfl

theorem glu_eV (v : ∀ c : ↥σ, HV n c.1.1) (w : ∀ c, (P.cmp n sR hB).Om c) (h : ∀ c : ↥σ, (w c.1).1 = v c) : glu n (famS P n σ) (eV σ v) = heldF P n σ w := by
  have h1 : ∀ c : ↥σ, gluc n (eS σ c).1 (eV σ v (eS σ c)) = gluc n c.1.1 (w c.1).1 := fun c => by rw [eV_apply, h c]; rfl
  funext i
  refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
  · show ∑ c : ↥(famS P n σ), (gluc n c.1 (eV σ v c) i).1 x = ∑ c ∈ σ, (gluc n c.1 (w c).1 i).1 x
    rw [← (eS σ).sum_comp, ← sum_coe_sort σ]
    exact sum_congr rfl fun c _ => by rw [h1 c]
  · show ∑ c : ↥(famS P n σ), (gluc n c.1 (eV σ v c) i).2 b = ∑ c ∈ σ, (gluc n c.1 (w c).1 i).2 b
    rw [← (eS σ).sum_comp, ← sum_coe_sort σ]
    exact sum_congr rfl fun c _ => by rw [h1 c]

include hσ in
/-- **the integral of one family.** -/
theorem fam_int [LamR] {κ' Ck γ : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hC : E.Conv) (hN : g.N = n + 1) (hQ : Nums P K) (he : ∀ i, 0 < P.p.eh i)
    (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X)
    (hup : ∀ c ∈ σ, ∀ i, i < g.N → ∀ q₁ ∈ HO (g := g) {c.1} i, up M (i + 1) q₁ ∈ RR (g := g) {c.1} 0)
    (hid : ∀ (z : A0Var M → ℝ), (∀ q, -P.rho < z (Sum.inl q)) → (∀ u, u ∉ (famS P n σ).biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ P.Pw) → ∀ w : ∀ c : ↥(famS P n σ), HV n c.1,
      (∀ c : ↥(famS P n σ), P.Rgc n c.1 (conf (P.p.eh 0) P.rho z) (w c) K X ≠ 0) → P.IdC 0 (famS P n σ) (glu n (famS P n σ) w) (conf (P.p.eh 0) P.rho z))
    (hone : ∀ᵐ x ∂((volume : Measure (A0Var M → ℝ)).restrict (rangeL (n := M) (P.p.eh 0) P.rho)), (∀ u, u ∉ lab ((Str.joinF (famS P n σ)).RN g.N g.bx g.ρf) → |x u| ≤ P.Pw) →
      (P.omW K 0 (Dps (Str.joinF (famS P n σ)) 0) (conf (P.p.eh 0) P.rho x) : ℂ) * P.dnsS K (Str.joinF (famS P n σ)) n (P.fstS K (Str.joinF (famS P n σ)) n fun F => ∏ i ∈ (Str.joinF (famS P n σ)).mks, X i F) (conf (P.p.eh 0) P.rho x) =
        ((c00 P n (famS P n σ) : ℝ) : ℂ) * ∫ w : (∀ c : ↥(famS P n σ), HV n c.1), (∏ c : ↥(famS P n σ), P.Rgc n c.1 (conf (P.p.eh 0) P.rho x) (w c) K X) * ((P.GG (famS P n σ) (glu n (famS P n σ) w) g.N 0 (conf (P.p.eh 0) P.rho x) : ℝ) : ℂ) ∂(Measure.pi fun c : ↥(famS P n σ) => mHV n c.1)) :
    ∫ x in rangeL (n := M) (P.p.eh 0) P.rho, ((labD (P.p.eh 0) P.rho x * (∏ u ∈ (Str.joinF (famS P n σ)).fl, (1 - chU P.Pw x u)) * (∏ u ∈ univ \ (Str.joinF (famS P n σ)).fl, chU P.Pw x u) * P.omW K 0 (Dps (Str.joinF (famS P n σ)) 0) (conf (P.p.eh 0) P.rho x) : ℝ) : ℂ) *
        P.dnsS K (Str.joinF (famS P n σ)) n (P.fstS K (Str.joinF (famS P n σ)) n fun F => ∏ i ∈ (Str.joinF (famS P n σ)).mks, X i F) (conf (P.p.eh 0) P.rho x) = E.intStr σ := by
  have hEP : 0 ≤ E.P := by rw [hE.Pw_eq]; linarith [hQ.Pw_one]
  have hint := dens_int E hC hEP hσ
  have hT := mp_TF (P := P) (n := n) (hB := hB) hσ
  -- the density in terms of all labels and the held variables
  let D : (A0Var M → ℝ) × (∀ c : ↥σ, HV n c.1.1) → ℂ := fun q => E.dens σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) ((TF hσ).symm q).1) ((P.cmp n sR hB).extw σ ((TF hσ).symm q).2)
  have hDT : ∀ p, D (TF hσ p) = E.dens σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2) := fun p => by
    show E.dens σ (PRF1P.ext _ ((TF hσ).symm (TF hσ p)).1) ((P.cmp n sR hB).extw σ ((TF hσ).symm (TF hσ p)).2) = _
    rw [(TF hσ).symm_apply_apply]
  have hDi : Integrable D (((volume : Measure (A0Var M → ℝ)).restrict (RHs σ)).prod (Measure.pi fun c : ↥σ => mHV n c.1.1)) := by
    refine (hT.integrable_comp_emb (TF hσ).measurableEmbedding).1 ?_
    exact hint.congr (Filter.Eventually.of_forall fun p => (hDT p).symm)
  have s1 : E.intStr σ = ∫ y in RHs σ, ∫ v, D (y, v) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) := by
    have h1 : E.intStr σ = ∫ p, E.dens σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2) ∂((volume : Measure (↥(univ \ (P.cmp n sR hB).HH σ) → ℝ)).prod (volume : Measure (∀ c : ↥σ, (P.cmp n sR hB).Om c.1))) := (integral_prod _ hint).symm
    rw [h1, ← integral_prod D hDi, ← hT.integral_comp (TF hσ).measurableEmbedding]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => (hDT p).symm)
  -- the labels, the held variables of a point
  have hlab : ∀ (y : A0Var M → ℝ) (v : ∀ c : ↥σ, HV n c.1.1), labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) ((TF hσ).symm (y, v)).1) ((P.cmp n sR hB).extw σ ((TF hσ).symm (y, v)).2) = y := fun y v => by
    rw [TF_lab hσ, (TF hσ).apply_symm_apply]
  have hheld : ∀ (y : A0Var M → ℝ) (v : ∀ c : ↥σ, HV n c.1.1) (c : ↥σ), ((P.cmp n sR hB).extw σ ((TF hσ).symm (y, v)).2 c.1).1 = v c := fun y v c => by
    refine (congrArg Prod.fst (extw_mem (K := P.cmp n sR hB) ((TF hσ).symm (y, v)).2 c.2)).trans ?_
    have h1 := TF_snd hσ ((TF hσ).symm (y, v)) c
    rw [(TF hσ).apply_symm_apply] at h1
    exact h1.symm
  have hx0 : ∀ q : (A0Var M → ℝ) × (∀ c : ↥σ, HV n c.1.1), ∀ u ∈ (P.cmp n sR hB).HH σ, PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) ((TF hσ).symm q).1 u = 0 := fun q u hu => dif_neg fun h => (mem_sdiff.1 h).2 hu
  -- outside the ranges the density vanishes
  have s2 : ∫ y in RHs σ, ∫ v, D (y, v) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) = ∫ y in rangeL (n := M) (P.p.eh 0) P.rho, ∫ v, D (y, v) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero ?_ range_sub fun y hy => ?_
    · have h : (RHs σ : Set (A0Var M → ℝ)) = ⋂ c : ↥σ, (fun y : A0Var M → ℝ => fun u : {u // u ∈ Tc c} => y u.1) ⁻¹' P.rgR c.1.1 := by ext y; simp [RHs]
      rw [h]
      exact MeasurableSet.iInter fun c => (measurable_pi_iff.2 fun u => measurable_pi_apply u.1) (rgR_meas c.1.1)
    · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
      show D (y, v) = 0
      by_contra h0
      refine hy.2 ?_
      have h1 := dens_win E _ (hx0 (y, v)) hEP _ h0
      have h2 : ∀ u, u ∉ (P.cmp n sR hB).HH σ → |y u| ≤ P.Pw := fun u hu => by
        have h3 := h1 u
        have h5 := labF_out (P := P) (n := n) (hB := hB) (σ := σ) (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) ((TF hσ).symm (y, v)).1) ((P.cmp n sR hB).extw σ ((TF hσ).symm (y, v)).2) hu
        rw [hlab] at h5
        rw [← h5, hE.Pw_eq] at h3
        exact h3
      refine ⟨fun q => ?_, fun b => ?_⟩
      · by_cases hu : (Sum.inl q : A0Var M) ∈ (P.cmp n sR hB).HH σ
        · obtain ⟨c, hc, h4⟩ := (mem_HH _).1 hu
          exact (hy.1 ⟨c, hc⟩ ⟨Sum.inl q, (mem_lab _ _).2 h4⟩).1 q rfl
        · have h5 := (abs_le.1 (h2 _ hu)).1
          linarith [hQ.Pw_r]
      · by_cases hu : (Sum.inr b : A0Var M) ∈ (P.cmp n sR hB).HH σ
        · obtain ⟨c, hc, h4⟩ := (mem_HH _).1 hu
          exact (hy.1 ⟨c, hc⟩ ⟨Sum.inr b, (mem_lab _ _).2 h4⟩).2 b rfl
        · have h5 := abs_le.1 (h2 _ hu)
          exact ⟨by linarith [hQ.Pw_pi, h5.1], by linarith [hQ.Pw_pi, h5.2]⟩
  rw [s1, s2]
  -- the two integrands
  have hRN : ∀ u, u ∈ (famS P n σ).biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) ↔ u ∈ (P.cmp n sR hB).HH σ := fun u => by
    rw [mem_HH]
    constructor
    · intro h
      obtain ⟨c, hc, h1⟩ := mem_biUnion.1 h
      obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
      exact ⟨c', hc', (mem_lab _ u).1 h1⟩
    · rintro ⟨c, hc, h1⟩
      exact mem_biUnion.2 ⟨c.1, mem_image_of_mem _ hc, (mem_lab _ u).2 h1⟩
  have hun := famUn g (P.omS n) sR hB σ hσ
  have hflH : ∀ u ∈ (Str.joinF (famS P n σ)).fl, u ∈ (P.cmp n sR hB).HH σ := fun u hu => by
    rw [famS_fl hσ] at hu
    obtain ⟨c, hc, h1⟩ := mem_biUnion.1 hu
    exact (mem_HH u).2 ⟨c, hc, mem_union_right _ (SbP.sub_enl _ _ (mem_image_of_mem _ h1))⟩
  have hD : ∀ y ∈ rangeL (n := M) (P.p.eh 0) P.rho, ∀ v, D (y, v) = ((labD (P.p.eh 0) P.rho y * cutA P (Str.joinF (famS P n σ)) y * c00 P n (famS P n σ) : ℝ) : ℂ) *
      ((∏ c : ↥(famS P n σ), P.Rgc n c.1 (conf (P.p.eh 0) P.rho y) (eV σ v c) K X) * ((P.GG (famS P n σ) (glu n (famS P n σ) (eV σ v)) g.N 0 (conf (P.p.eh 0) P.rho y) : ℝ) : ℂ)) := by
    intro y hy v
    have hcf : cfgF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) ((TF hσ).symm (y, v)).1) ((P.cmp n sR hB).extw σ ((TF hσ).symm (y, v)).2) = conf (P.p.eh 0) P.rho y := by
      show conf (P.p.eh 0) P.rho (labF P n σ _ _) = _
      exact congrArg (conf (n := M) (P.p.eh 0) P.rho) (hlab y v)
    have hgl := glu_eV v ((P.cmp n sR hB).extw σ ((TF hσ).symm (y, v)).2) (hheld y v)
    have hpr : ∏ c ∈ σ, P.Rgc n c.1 (conf (P.p.eh 0) P.rho y : Yy (side M 0)) ((P.cmp n sR hB).extw σ ((TF hσ).symm (y, v)).2 c).1 K X = ∏ c : ↥(famS P n σ), P.Rgc n c.1 (conf (P.p.eh 0) P.rho y) (eV σ v c) K X := by
      rw [prod_eV, ← prod_coe_sort σ]
      exact prod_congr rfl fun c _ => congrArg (fun t => P.Rgc n c.1.1 (conf (P.p.eh 0) P.rho y : Yy (side M 0)) t K X) (hheld y v c)
    have h1 := pt hσ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) ((TF hσ).symm (y, v)).1) ((P.cmp n sR hB).extw σ ((TF hσ).symm (y, v)).2) hE hN he hQ.r_pos hread hQ.s_le hup (hx0 (y, v))
      (fun q => by
        rw [hlab]
        have h2 := hy.1 q
        have h3 : 0 < (P.rho + y (Sum.inl q)) / P.rho := div_pos (by linarith) hQ.r_pos
        rwa [add_div, div_self hQ.r_pos.ne'] at h3)
      (fun hR hc => by
        rw [hlab] at hc
        rw [hcf] at hR ⊢
        rw [← hgl]
        refine hid y hy.1 (fun u hu => cutA_ne hc fun h4 => hu ((hRN u).2 (hflH u h4))) (eV σ v) fun c => ?_
        obtain ⟨c', rfl⟩ := (eS σ).surjective c
        rw [eV_apply, ← hheld y v c']
        exact hR c'.1 c'.2)
    show E.dens σ _ _ = _
    rw [h1, hlab, hcf]
    refine congrArg₂ (fun a b : ℂ => ((labD (P.p.eh 0) P.rho y * cutA P (Str.joinF (famS P n σ)) y * c00 P n (famS P n σ) : ℝ) : ℂ) * (a * b)) hpr ?_
    rw [hgl]
    rfl
  refine setIntegral_congr_ae (UnP.meas_rangeL _ _) ?_
  filter_upwards [(ae_restrict_iff' (UnP.meas_rangeL (n := M) (P.p.eh 0) P.rho)).1 hone] with y hy hyr
  have hy := hy hyr
  have e1 : ∫ v, D (y, v) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) = ((labD (P.p.eh 0) P.rho y * cutA P (Str.joinF (famS P n σ)) y * c00 P n (famS P n σ) : ℝ) : ℂ) *
      ∫ w : (∀ c : ↥(famS P n σ), HV n c.1), (∏ c : ↥(famS P n σ), P.Rgc n c.1 (conf (P.p.eh 0) P.rho y) (w c) K X) * ((P.GG (famS P n σ) (glu n (famS P n σ) w) g.N 0 (conf (P.p.eh 0) P.rho y) : ℝ) : ℂ) ∂(Measure.pi fun c : ↥(famS P n σ) => mHV n c.1) := by
    rw [← (mp_eV (σ := σ)).integral_comp (eV σ).measurableEmbedding, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => hD y hyr v)
  rw [e1]
  by_cases hc : cutA P (Str.joinF (famS P n σ)) y = 0
  · have h1 : labD (P.p.eh 0) P.rho y * (∏ u ∈ (Str.joinF (famS P n σ)).fl, (1 - chU P.Pw y u)) * (∏ u ∈ univ \ (Str.joinF (famS P n σ)).fl, chU P.Pw y u) * P.omW K 0 (Dps (Str.joinF (famS P n σ)) 0) (conf (P.p.eh 0) P.rho y) = 0 := by
      have h2 : (∏ u ∈ (Str.joinF (famS P n σ)).fl, (1 - chU P.Pw y u)) * (∏ u ∈ univ \ (Str.joinF (famS P n σ)).fl, chU P.Pw y u) = 0 := hc
      rw [mul_assoc (labD _ _ _), h2, mul_zero, zero_mul]
    rw [h1, hc]
    simp
  · have h5 : lab ((Str.joinF (famS P n σ)).RN g.N g.bx g.ρf) = (P.cmp n sR hB).HH σ := hun.2.2.2.2.1
    have h3 := hy fun u hu => cutA_ne hc fun h4 => hu (by rw [h5]; exact hflH u h4)
    have h4 : (((labD (P.p.eh 0) P.rho y * (∏ u ∈ (Str.joinF (famS P n σ)).fl, (1 - chU P.Pw y u)) * (∏ u ∈ univ \ (Str.joinF (famS P n σ)).fl, chU P.Pw y u) * P.omW K 0 (Dps (Str.joinF (famS P n σ)) 0) (conf (P.p.eh 0) P.rho y) : ℝ)) : ℂ) =
        ((labD (P.p.eh 0) P.rho y * cutA P (Str.joinF (famS P n σ)) y : ℝ) : ℂ) * (P.omW K 0 (Dps (Str.joinF (famS P n σ)) 0) (conf (P.p.eh 0) P.rho y) : ℂ) := by
      unfold cutA
      push_cast
      ring
    rw [h4, mul_assoc, h3]
    push_cast
    ring

end Fam

/-! ## the numbers -/

section Num

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η δ₀ : ℝ}

theorem nums_ok (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1 / 4) (hK : 100 ≤ K) (hδ : 0 < δ₀) (hx : P.p.xh 0 = δ₀) (hl : -2 * Real.log δ₀ ≤ P.LL 0) (hN : 1 ≤ g.N) : Nums P K := by
  have h1' : η ≤ 1 := by linarith
  have he := ScP.eh_pos H 0
  have hL0 := ScP.LL_one H h0 h1' (Nat.zero_le g.N)
  have hL1 : P.LL 0 ≤ P.LL 1 := ScP.LL_mono H 0
  have hd : δ₀ ≤ η := hx ▸ H.x_le
  have hs : Real.sqrt (P.p.eh 0) ≤ δ₀ := by
    rw [ScP.eh_exp H 0, Real.sqrt_eq_rpow, ← Real.exp_mul]
    calc Real.exp (-P.LL 0 * (1 / 2)) ≤ Real.exp (Real.log δ₀) := Real.exp_le_exp.2 (by linarith)
      _ = δ₀ := Real.exp_log hδ
  have hq := ScP.sq_small H h0 h1' (Nat.zero_le g.N) (show 4 ≤ 100 by norm_num)
  have hss : Real.sqrt (P.p.eh 0) * Real.sqrt (P.p.eh 0) = P.p.eh 0 := Real.mul_self_sqrt he.le
  have hs0 := Real.sqrt_nonneg (P.p.eh 0)
  have hPw : P.Pw * P.p.eh 0 ≤ 1 / 4 * δ₀ := by
    unfold RPar.Pw
    calc P.LL 0 ^ 4 * P.p.eh 0 = (P.LL 0 ^ 4 * Real.sqrt (P.p.eh 0)) * Real.sqrt (P.p.eh 0) := by rw [mul_assoc, hss]
      _ ≤ (1 / 4) * δ₀ := mul_le_mul (hq.trans h1) hs hs0 (by norm_num)
  have hPw1 : 1 ≤ P.Pw := one_le_pow₀ hL0
  have hr : P.rho * P.p.eh 0 = δ₀ := by unfold RPar.rho; rw [div_mul_cancel₀ _ he.ne', hx]
  refine ⟨he, by unfold RPar.rho; rw [hx]; positivity, hPw1, ?_, ?_, hx.symm ▸ hs, ?_, ?_, ?_⟩
  · unfold RPar.Pw RPar.pk
    have h2 : P.LL 0 ^ 4 ≤ P.LL 1 ^ 8 := (pow_le_pow_left₀ (by linarith) hL1 4).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h3 : 0 ≤ P.LL 1 ^ 8 := by positivity
    nlinarith
  · rw [hx]; linarith
  · by_contra h2
    push Not at h2
    have := mul_le_mul_of_nonneg_right h2 he.le
    linarith
  · rw [lt_div_iff₀ he]
    linarith [Real.pi_gt_three]
  · have h2 := H.s_eq 0
    have h3 := H.ρw_eq
    have h4 := H.rh_zero.2
    have h5 : 100 ≤ P.rh 1 := by
      have h6 := H.rh_low 1 le_rfl hN
      have h7 : (100 : ℝ) ≤ P.rh 1 := le_trans (by nlinarith) h6
      exact_mod_cast h7
    have h8 : P.s 0 = P.rh 1 / 10 - 6 := h2
    rw [h3, h4, h8]
    omega

theorem rh_25 (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) (hK : 100 ≤ K) (hN : 1 ≤ g.N) (h : ℕ) : 25 ≤ P.rh h := by
  have hL := ScP.LL_one H h0 h1 hN
  have h6 := H.rh_low 1 le_rfl hN
  have h7 : (100 : ℝ) ≤ P.rh 1 := le_trans (by nlinarith) h6
  have h8 : 100 ≤ P.rh 1 := by exact_mod_cast h7
  have h9 := H.rh_zero.1
  have h10 : ∀ i, P.rh 0 ≤ P.rh i := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (H.rh_mono i)
  have := h10 h
  omega

end Num

end IsP

end

end PaperLean
