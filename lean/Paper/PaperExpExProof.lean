import PaperExpG
import PaperKepA
import PaperSixE

/-!
# T6: the local terms and the exponent of the model exist

`expEx : ExpEx` (Paper/PaperExpG.lean), no hypotheses. Helpers in `PaperLean.ExF`: `locM` : the local terms (`VaF`, `VbF`) as a `Local`; `expM` : the exponent as an `Expo`, with the functions `dSing`, `dRes`, `dTie` of Section 8 (any rate `κ'`). The measurability of the functions with regions is `regLaw`, of the region factor `heldRd`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace ExF

open NewLeanP5 ShipGas

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

/-- what is used of the functions with regions: they are measurable. -/
structure Ms [LamR] (P : RPar g) : Prop where
  mS : ∀ (σ : Fam g) q, Measurable fun z : Yy (side M 0) × Wd M => (P.Fh 0).mS σ z.1 z.2 q
  WS : ∀ (σ : Fam g) q, Measurable fun z : Yy (side M 0) × Wd M => (P.Fh 0).WS σ z.1 z.2 q
  tS : ∀ (σ : Fam g) i q, Measurable fun z : Yy (side M 0) × Wd M => (P.Fh 0).tS σ z.1 z.2 i q

variable (σ : Finset (P.cmp n sR hB).C)

theorem heldF_cg {w w' : ∀ c, (P.cmp n sR hB).Om c} (h : ∀ c ∈ σ, w c = w' c) : heldF P n σ w = heldF P n σ w' := by
  funext k
  refine Prod.ext (funext fun x => Finset.sum_congr rfl fun c hc => ?_) (funext fun b => Finset.sum_congr rfl fun c hc => ?_)
  · rw [h c hc]
  · rw [h c hc]

theorem labF_cg {w w' : ∀ c, (P.cmp n sR hB).Om c} {x x' : A0Var M → ℝ} (h : ∀ c ∈ σ, w c = w' c) (hx : ∀ u, u ∉ (P.cmp n sR hB).HH σ → x u = x' u) : labF P n σ x w = labF P n σ x' w' := by
  funext u
  unfold labF
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun c hc => by rw [h c hc])
  split_ifs with hu
  · rfl
  · exact hx u hu

theorem cfgF_cg {w w' : ∀ c, (P.cmp n sR hB).Om c} {x x' : A0Var M → ℝ} (h : ∀ c ∈ σ, w c = w' c) (hx : ∀ u, u ∉ (P.cmp n sR hB).HH σ → x u = x' u) : cfgF P n σ x w = cfgF P n σ x' w' := by
  exact congrArg (fun z : A0Var M → ℝ => (conf (P.p.eh 0) P.rho z : Yy (side M 0))) (labF_cg σ h hx)

theorem VaF_cg [LamR] (q : Cube M) {w w' : ∀ c, (P.cmp n sR hB).Om c} {x x' : A0Var M → ℝ} (h : ∀ c ∈ σ, w c = w' c) (hx : ∀ u, u ∉ (P.cmp n sR hB).HH σ → x u = x' u) : VaF P n q σ x w = VaF P n q σ x' w' := by
  unfold VaF
  rw [cfgF_cg σ h hx, heldF_cg σ h]
  have e1 : (fun u => if u ∈ (P.cmp n sR hB).HH σ then 0 else x u) = fun u => if u ∈ (P.cmp n sR hB).HH σ then 0 else x' u := by
    funext u
    split_ifs with hu
    · rfl
    · exact hx u hu
  rw [e1]
  refine congrArg _ ?_
  split_ifs with hq
  · rfl
  · rw [hx (Sum.inl q) fun hu => hq ?_]
    obtain ⟨c, hc, h1⟩ := (IsP.mem_HH _).1 hu
    exact Finset.mem_biUnion.2 ⟨c, hc, h1⟩

theorem VbF_cg [LamR] (c : (P.cmp n sR hB).C) (q : Cube M) {w w' : ∀ c, (P.cmp n sR hB).Om c} {x x' : A0Var M → ℝ} (h : ∀ c ∈ σ, w c = w' c) (hx : ∀ u, u ∉ (P.cmp n sR hB).HH σ → x u = x' u) : VbF P n c q σ x w = VbF P n c q σ x' w' := by
  unfold VbF
  rw [cfgF_cg σ h hx, heldF_cg σ h]

theorem ms_pair [LamR] : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => ((cfgF P n σ p.1 p.2, heldF P n σ p.2) : Yy (side M 0) × Wd M) :=
  (KeP.ms_cfgF σ).prodMk ((KeP.ms_heldF σ).comp measurable_snd)

theorem VaF_ms [LamR] (H : Ms P) (q : Cube M) : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => VaF P n q σ p.1 p.2 := by
  unfold VaF
  refine (Measurable.sub ?_ ?_).sub ?_
  · split_ifs
    · exact measurable_const
    · exact ((LaP.ms_comp (H.mS (famS P n σ) q) (ms_pair σ) fun p => rfl).add (LaP.ms_comp (H.WS (famS P n σ) q) (ms_pair σ) fun p => rfl)).sub measurable_const
  · have hh : ∀ u, Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => if u ∈ (P.cmp n sR hB).HH σ then (0 : ℝ) else p.1 u := fun u => by
      split_ifs
      · exact measurable_const
      · exact (measurable_pi_apply u).comp measurable_fst
    unfold RPar.Qq
    exact measurable_const.mul (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => measurable_const.mul (Measurable.mul (hh u) (hh v)))
  · split_ifs
    · exact measurable_const
    · exact Real.measurable_log.comp (measurable_const.add (((measurable_pi_apply (Sum.inl q)).comp measurable_fst).div_const _))

theorem VbF_ms [LamR] (H : Ms P) (c : (P.cmp n sR hB).C) (q : Cube M) : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => VbF P n c q σ p.1 p.2 := by
  unfold VbF
  split_ifs
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q₁ _ => LaP.ms_comp (H.tS (famS P n σ) i q₁) (ms_pair σ) fun p => rfl
  · exact measurable_const

variable (P n)

/-- **the local terms of the model.** -/
def locM [LamR] (H : Ms P) (γ K Ck : ℝ) (hC : 0 ≤ Ck) : Local (P.cmp n sR hB) where
  Rm := fun c => c.1.RN g.N g.bx g.ρf
  Rm_sub := fun c => SbP.RN_WW c.1
  H_eq := fun c => rfl
  T := Cube M ⊕ (P.cmp n sR hB).C × Cube M
  fT := inferInstance
  X := fun t => match t with
    | Sum.inl q => {q}
    | Sum.inr cq => {cq.2}
  X_ne := fun t => match t with
    | Sum.inl q => Finset.singleton_nonempty _
    | Sum.inr cq => Finset.singleton_nonempty _
  V := fun t => match t with
    | Sum.inl q => VaF P n q
    | Sum.inr cq => VbF P n cq.1 cq.2
  V_w := fun t σ x w w' h => match t with
    | Sum.inl q => VaF_cg σ q h fun _ _ => rfl
    | Sum.inr cq => VbF_cg σ cq.1 cq.2 h fun _ _ => rfl
  V_x := fun t σ x x' w h => match t with
    | Sum.inl q => VaF_cg σ q (fun _ _ => rfl) h
    | Sum.inr cq => VbF_cg σ cq.1 cq.2 (fun _ _ => rfl) h
  V_meas := fun t σ => match t with
    | Sum.inl q => VaF_ms σ H q
    | Sum.inr cq => VbF_ms σ H cq.1 cq.2
  k := fun σ t => match t with
    | Sum.inl q => Ck
    | Sum.inr cq => if cq.1 ∈ σ ∧ cq.2 ∈ cq.1.1.RN g.N g.bx g.ρf then Real.exp (-(γ / 200) * (K * P.LL 0)) else 0
  k_nonneg := fun σ t => match t with
    | Sum.inl q => hC
    | Sum.inr cq => by
      show 0 ≤ if cq.1 ∈ σ ∧ cq.2 ∈ cq.1.1.RN g.N g.bx g.ρf then Real.exp (-(γ / 200) * (K * P.LL 0)) else 0
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl

variable {P n}

/-- the labels that the region factor reads. -/
theorem ms_zcl (c : (P.cmp n sR hB).C) (u : A0Var M) : Measurable fun p : (A0Var M → ℝ) × (P.cmp n sR hB).Om c => IsP.zcl c p.1 p.2 u := by
  unfold IsP.zcl
  split_ifs with h
  · have h1 : Measurable fun w : (P.cmp n sR hB).Om c => (w : HV n c.1 × RLb (g := g) c.1).2 := measurable_snd
    exact (measurable_pi_apply (⟨u, h⟩ : {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)})).comp (h1.comp measurable_snd)
  · exact (measurable_pi_apply u).comp measurable_fst
  · exact measurable_const

/-- the region factor as a function of the labels that it reads. -/
def PhZ [LamR] (P : RPar g) (K Pw : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (c : Str g.p) (w : HV n c) (z : A0Var M → ℝ) : ℂ :=
  P.Rgc n c (conf (P.p.eh 0) P.rho z) w K X *
    (((∏ u ∈ c.fl, (1 - chU Pw z u)) * (∏ u ∈ lab (c.WW g) \ c.fl, chU Pw z u) * (∏ q ∈ c.RN g.N g.bx g.ρf, (1 + z (Sum.inl q) / P.rho)) *
      (∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c} h, (P.Ch h q)⁻¹) * ∏ q ∈ RR (g := g) {c} 0, Real.exp (P.v0 q) : ℝ) : ℂ)

theorem PhiF_z [LamR] (K Pw : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (c : (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : (P.cmp n sR hB).Om c) : PhiF P n K Pw X c x w = PhZ P K Pw X c.1 w.1 (IsP.zcl c x w) := rfl

theorem zcl_cg (c : (P.cmp n sR hB).C) (w : (P.cmp n sR hB).Om c) {x x' : A0Var M → ℝ} (h : ∀ u ∈ lab ((P.cmp n sR hB).W c) \ (P.cmp n sR hB).H c, x u = x' u) : IsP.zcl c x w = IsP.zcl c x' w := by
  funext u
  unfold IsP.zcl
  split_ifs with h1 h2
  · rfl
  · exact h u (Finset.mem_sdiff.2 ⟨h2, h1⟩)
  · rfl

theorem Phi_ms [LamR] {K Pw : ℝ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} (c : (P.cmp n sR hB).C) (H : Measurable fun z : Yy (side M 0) × HV n c.1 => P.Rgc n c.1 z.1 z.2 K X) :
    Measurable fun p : (A0Var M → ℝ) × (P.cmp n sR hB).Om c => PhiF P n K Pw X c p.1 p.2 := by
  have hz : Measurable fun p : (A0Var M → ℝ) × (P.cmp n sR hB).Om c => IsP.zcl c p.1 p.2 := measurable_pi_iff.2 fun u => ms_zcl c u
  have hy : Measurable fun p : (A0Var M → ℝ) × (P.cmp n sR hB).Om c => (conf (P.p.eh 0) P.rho (IsP.zcl c p.1 p.2) : Yy (side M 0)) := (UnP.meas_conf (P.p.eh 0) P.rho).comp hz
  have h1 : Measurable fun w : (P.cmp n sR hB).Om c => (w : HV n c.1 × RLb (g := g) c.1).1 := measurable_fst
  have hw : Measurable fun p : (A0Var M → ℝ) × (P.cmp n sR hB).Om c => (p.2 : HV n c.1 × RLb (g := g) c.1).1 := h1.comp measurable_snd
  have hc : ∀ u, Measurable fun p : (A0Var M → ℝ) × (P.cmp n sR hB).Om c => chU Pw (IsP.zcl c p.1 p.2) u := fun u => by
    unfold chU
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (ms_zcl c u)) measurable_const) measurable_const measurable_const
  simp only [PhiF_z]
  unfold PhZ
  refine Measurable.mul (LaP.ms_comp H (hy.prodMk hw) fun p => rfl) (Complex.measurable_ofReal.comp ?_)
  refine Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) measurable_const) measurable_const
  · exact Finset.measurable_prod _ fun u _ => measurable_const.sub (hc u)
  · exact Finset.measurable_prod _ fun u _ => hc u
  · exact Finset.measurable_prod _ fun q _ => measurable_const.add ((ms_zcl c (Sum.inl q)).div_const _)

/-- where the region factor does not vanish the retained labels are at most `Pw`. -/
theorem Phi_win [LamR] {K Pw : ℝ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} (c : (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : (P.cmp n sR hB).Om c) (h : PhiF P n K Pw X c x w ≠ 0) :
    ∀ u ∈ lab ((P.cmp n sR hB).W c) \ (P.cmp n sR hB).H c, |x u| ≤ Pw := by
  intro u hu
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hu
  have h1' : u ∈ lab (c.1.WW g) := h1
  have h2' : u ∉ lab (c.1.RN g.N g.bx g.ρf) := h2
  rw [PhiF_z] at h
  unfold PhZ at h
  have h3 := right_ne_zero_of_mul h
  rw [Ne, Complex.ofReal_eq_zero] at h3
  have h4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h3)))
  have h5 : u ∉ c.1.fl := fun hf => h2' ((IsP.mem_lab _ _).2 (Finset.mem_union_right _ (SbP.sub_enl _ _ (Finset.mem_image_of_mem _ hf))))
  have h6 := Finset.prod_ne_zero_iff.1 h4 u (Finset.mem_sdiff.2 ⟨h1', h5⟩)
  unfold chU at h6
  have h7 : |IsP.zcl c x w u| ≤ Pw := by
    by_contra hn
    exact h6 (if_neg hn)
  have e : IsP.zcl c x w u = x u := by
    unfold IsP.zcl
    rw [dif_neg h2', if_pos h1']
  rwa [e] at h7

/-- **the exponent of the model.** -/
def expM [LamR] (K Pw κ' : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (L : Local (P.cmp n sR hB)) (H : ∀ c : (P.cmp n sR hB).C, Measurable fun z : Yy (side M 0) × HV n c.1 => P.Rgc n c.1 z.1 z.2 K X) : Expo (P.cmp n sR hB) where
  Hs := P.HsF
  q0 := P.q0F
  P := Pw
  Phi := PhiF P n K Pw X
  gS := Sec6.dSing L
  gR := Sec6.dRes L
  gT := Sec6.dTie L κ'
  Phi_reads := fun c w x x' h => congrArg (PhZ P K Pw X c.1 w.1) (zcl_cg c w h)
  gS_reads := fun c w x x' h => by
    refine Sec6.gg_reads L (Sec6.Sep_single c) (Finset.disjoint_empty_left _) (fun u hu => h u ?_) fun _ _ => rfl
    simpa [Comps.WW, Comps.HH] using hu
  gR_reads := fun A x x' h => by
    refine Sec6.gg_reads L (Sec6.Sep_empty _) (by rw [Sec6.WW_empty]; exact Finset.disjoint_empty_right _) (fun u hu => h u ?_) fun _ _ => rfl
    simpa [Comps.WW, Comps.HH] using hu
  gT_reads := fun q A J x x' w w' h h' => by
    unfold Sec6.dTie
    split_ifs with h3
    · rw [Sec6.gg_reads L h3.1 h3.2.1 h h']
    · rfl
  Phi_meas := fun c => Phi_ms c (H c)
  gS_meas := fun c => Sec6.dSing_meas L c
  gR_meas := fun A => Sec6.dRes_meas L A
  gT_meas := fun q A J => by
    unfold Sec6.dTie
    split_ifs
    · exact (Sec6.gg_meas L J A).mul_const _
    · exact measurable_const
  Phi_win := fun c x w h => Phi_win c x w h

theorem locM_tot [LamR] (H : Ms P) (γ K Ck : ℝ) (hC : 0 ≤ Ck) (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) :
    (locM P n H γ K Ck hC : Local (P.cmp n sR hB)).tot σ x w = ∑ q, VaF P n q σ x w + ∑ c, ∑ q, VbF P n c q σ x w := by
  unfold Local.tot
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_sum_type _

/-- a claim that follows from a lemma of the form `RLem` for constants `Ct ≥ 1`. -/
theorem tpre_of [LamR] {C₀ : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} {C : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h : RLem C₀)
    (H : ∀ (A : RBase) (K cR Ct a b : ℝ) (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), 1 ≤ Ct → C₀ A K cR P → C A K cR Ct a b P) : TPre C := by
  intro δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  obtain ⟨cH, CH, ν₀, -, -, -, -, γ₁, hγ₁, G1⟩ := h δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  refine ⟨γ₁, hγ₁, fun A hA hAδ hAM hAg hAk hAγ => ?_⟩
  obtain ⟨Cd, K₁, -, hK₁, G2⟩ := G1 A hA hAδ hAM hAg hAk hAγ 1 1 one_pos one_pos
  refine ⟨K₁, hK₁, fun K hK => ?_⟩
  obtain ⟨cR₁, hcR₁, G3⟩ := G2 K hK
  refine ⟨cR₁, hcR₁, fun cR hcR hcR' => ?_⟩
  obtain ⟨η₁, hη₁, G4⟩ := G3 cR hcR hcR'
  exact ⟨η₁, hη₁, fun δ₀ _ _ => ⟨1, le_rfl, fun Ct hCt a b _ _ => ⟨0, fun M κ _ g P hP _ _ => H A K cR Ct a b M κ g P hCt (G4 M κ g P hP)⟩⟩⟩

end ExF

/-- **T6.** -/
theorem expEx [LamR] : ExpEx := by
  refine ExF.tpre_of (RLem.and regLaw heldRd) fun A K cR Ct a b M κ _ g P hCt h => ?_
  obtain ⟨h1, h2⟩ := h
  intro n hN sR hB X hX κ'
  have H : ExF.Ms P := ⟨fun σ q => ((h1 0 (Nat.zero_le _) σ).2.2.1 q).1, fun σ q => ((h1 0 (Nat.zero_le _) σ).2.2.1 q).2, fun σ i q => (h1 0 (Nat.zero_le _) σ).2.2.2 i q⟩
  have H2 : ∀ c : (P.cmp n sR hB).C, Measurable fun z : Yy (side M 0) × HV n c.1 => P.Rgc n c.1 z.1 z.2 K X := fun c => ((h2 n hN X hX.meas).2 c.1 c.2).2
  refine ⟨ExF.locM P n H A.γ K Ct (by linarith), ExF.expM K P.Pw κ' X (ExF.locM P n H A.γ K Ct (by linarith)) H2, ?_⟩
  exact
    { Rm := rfl
      tm := ⟨Equiv.refl _, fun t q ht => by
          have e : t = Sum.inl q := ht
          subst e
          exact ⟨rfl, rfl, fun _ => rfl⟩, fun t c q ht => by
          have e : t = Sum.inr (c, q) := ht
          subst e
          exact ⟨rfl, rfl, fun _ => rfl⟩⟩
      tot := fun σ x w => ExF.locM_tot H A.γ K Ct _ σ x w
      Hs := rfl
      q0 := rfl
      Pw_eq := rfl
      Phi := rfl
      gS := rfl
      gR := rfl
      gT := rfl }

end

end PaperLean

#print axioms PaperLean.expEx
