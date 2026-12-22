import PaperIntG
import PaperNTs

/-!
# A function of the averaged links in the exact formula, part 2: the integral of one family

`fam_intU` : the integral of one family with a bounded function of all its labels (removed and retained) under the integral. The proof is the proof of `IsP.fam_int` (PaperIntG) with one more factor.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace IsP

open NewLeanP5 ShipGas

section FamU

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}
  {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ)

include hσ in
/-- **the integral of one family, with a bounded function `u` of all labels** (the proof of `fam_int` with one more factor). -/
theorem fam_intU [LamR] {κ' Ck γ : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hC : E.Conv) (hN : g.N = n + 1) (hQ : Nums P K) (he : ∀ i, 0 < P.p.eh i)
    (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X)
    (hup : ∀ c ∈ σ, ∀ i, i < g.N → ∀ q₁ ∈ HO (g := g) {c.1} i, up M (i + 1) q₁ ∈ RR (g := g) {c.1} 0)
    (hid : ∀ (z : A0Var M → ℝ), (∀ q, -P.rho < z (Sum.inl q)) → (∀ u, u ∉ (famS P n σ).biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ P.Pw) → ∀ w : ∀ c : ↥(famS P n σ), HV n c.1,
      (∀ c : ↥(famS P n σ), P.Rgc n c.1 (conf (P.p.eh 0) P.rho z) (w c) K X ≠ 0) → P.IdC 0 (famS P n σ) (glu n (famS P n σ) w) (conf (P.p.eh 0) P.rho z))
    (hone : ∀ᵐ x ∂((volume : Measure (A0Var M → ℝ)).restrict (rangeL (n := M) (P.p.eh 0) P.rho)), (∀ u, u ∉ lab ((Str.joinF (famS P n σ)).RN g.N g.bx g.ρf) → |x u| ≤ P.Pw) →
      (P.omW K 0 (Dps (Str.joinF (famS P n σ)) 0) (conf (P.p.eh 0) P.rho x) : ℂ) * P.dnsS K (Str.joinF (famS P n σ)) n (P.fstS K (Str.joinF (famS P n σ)) n fun F => ∏ i ∈ (Str.joinF (famS P n σ)).mks, X i F) (conf (P.p.eh 0) P.rho x) =
        ((c00 P n (famS P n σ) : ℝ) : ℂ) * ∫ w : (∀ c : ↥(famS P n σ), HV n c.1), (∏ c : ↥(famS P n σ), P.Rgc n c.1 (conf (P.p.eh 0) P.rho x) (w c) K X) * ((P.GG (famS P n σ) (glu n (famS P n σ) w) g.N 0 (conf (P.p.eh 0) P.rho x) : ℝ) : ℂ) ∂(Measure.pi fun c : ↥(famS P n σ) => mHV n c.1))
    (u₀ : (A0Var M → ℝ) → ℂ) (hu₀ : Measurable u₀) (C₀ : ℝ) (hC₀ : ∀ y, ‖u₀ y‖ ≤ C₀) :
    ∫ x in rangeL (n := M) (P.p.eh 0) P.rho, ((labD (P.p.eh 0) P.rho x * (∏ u ∈ (Str.joinF (famS P n σ)).fl, (1 - chU P.Pw x u)) * (∏ u ∈ univ \ (Str.joinF (famS P n σ)).fl, chU P.Pw x u) * P.omW K 0 (Dps (Str.joinF (famS P n σ)) 0) (conf (P.p.eh 0) P.rho x) : ℝ) : ℂ) *
        P.dnsS K (Str.joinF (famS P n σ)) n (P.fstS K (Str.joinF (famS P n σ)) n fun F => ∏ i ∈ (Str.joinF (famS P n σ)).mks, X i F) (conf (P.p.eh 0) P.rho x) * u₀ x =
      ∫ p, E.dnn σ p * u₀ (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)) := by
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
  have hDu : Integrable (fun q : (A0Var M → ℝ) × (∀ c : ↥σ, HV n c.1.1) => D q * u₀ q.1) (((volume : Measure (A0Var M → ℝ)).restrict (RHs σ)).prod (Measure.pi fun c : ↥σ => mHV n c.1.1)) :=
    hDi.mul_bdd (c := C₀) (hu₀.comp measurable_fst).aestronglyMeasurable (Filter.Eventually.of_forall fun q => hC₀ q.1)
  have s1 : ∫ p, E.dnn σ p * u₀ (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)) = ∫ y in RHs σ, (∫ v, D (y, v) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1)) * u₀ y := by
    have h1 : ∀ p, E.dnn σ p * u₀ (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)) = (fun q => D q * u₀ q.1) (TF hσ p) := fun p =>
      congrArg₂ (fun a b : ℂ => a * b) (hDT p).symm (congrArg u₀ (TF_lab hσ p))
    have h2 : ∫ p, E.dnn σ p * u₀ (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)) = ∫ q, D q * u₀ q.1 ∂(((volume : Measure (A0Var M → ℝ)).restrict (RHs σ)).prod (Measure.pi fun c : ↥σ => mHV n c.1.1)) := by
      rw [← hT.integral_comp (TF hσ).measurableEmbedding]
      exact integral_congr_ae (Filter.Eventually.of_forall h1)
    rw [h2, integral_prod _ hDu]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact integral_mul_const (u₀ y) _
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
  have s2 : ∫ y in RHs σ, (∫ v, D (y, v) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1)) * u₀ y = ∫ y in rangeL (n := M) (P.p.eh 0) P.rho, (∫ v, D (y, v) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1)) * u₀ y := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero ?_ range_sub fun y hy => ?_
    · have h : (RHs σ : Set (A0Var M → ℝ)) = ⋂ c : ↥σ, (fun y : A0Var M → ℝ => fun u : {u // u ∈ Tc c} => y u.1) ⁻¹' P.rgR c.1.1 := by ext y; simp [RHs]
      rw [h]
      exact MeasurableSet.iInter fun c => (measurable_pi_iff.2 fun u => measurable_pi_apply u.1) (rgR_meas c.1.1)
    · refine mul_eq_zero_of_left (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)) _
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
  show _ * _ * u₀ y = (∫ v, D (y, v) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1)) * u₀ y
  refine congrArg (fun z : ℂ => z * u₀ y) ?_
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

end FamU

end IsP

end

end PaperLean

#print axioms PaperLean.IsP.fam_intU
