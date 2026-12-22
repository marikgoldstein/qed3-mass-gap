import ShipBase.B2
import NewLean.Phase0_Glue_ag

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal

namespace NewLeanP5

open HiggsIF HiggsBridge NewLeanGen

open Classical

abbrev Cube (M : ℕ) := Fin 3 → ZMod M

section Geometry

variable {M : ℕ}

def cd (a b : ZMod M) : ℕ := min (a - b).val (b - a).val

def dT (z y : Cube M) : ℕ := Finset.univ.sup fun i => cd (z i) (y i)

variable [NeZero M]

end Geometry

abbrev A0Var (M : ℕ) := Site (ZMod M) ⊕ Bond (ZMod M)

abbrev A0Cfg (M : ℕ) := A0Var M → ℝ

def own {M : ℕ} : A0Var M → Cube M
  | Sum.inl z => z
  | Sum.inr b => b.1

section Fine

abbrev FineSpace (n : ℕ) := (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ) × (Plaq (ZMod n) → ℤ)

variable (n : ℕ) [NeZero n] (c : Coeffs)

end Fine

def IsPosTime (F : Cfg ℤ → ℂ) : Prop :=
  ∃ (P : Finset (Plaq ℤ)) (X : Finset (Site ℤ)), (∀ p ∈ P, 0 ≤ p.1 2) ∧ (∀ x ∈ X, 0 ≤ x 2) ∧
    ∀ ω ω' : Cfg ℤ, (∀ p ∈ P, ω.1 p = ω'.1 p) → (∀ x ∈ X, ω.2 x = ω'.2 x) → F ω = F ω'

abbrev cf [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (N : ℕ) (δm : ℝ) : Coeffs := goalCoeffs δ₀ ℓ N δm hδ

structure A0Letters where
  Rp : ℕ
  εp : ℝ
  γW : ℝ
  mref : ℝ
  Cref : ℝ
  θP : ℝ
  Csig : ℕ → ℝ
  κ4 : ℝ
  C6 : ℕ → ℝ
  ran : ℝ
  thrS : ℝ
  thrB : ℝ
  γΔ : ℝ
  CΔ : ℝ
  CG : ℝ

structure A0Data (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (N M : ℕ) [NeZero M] (δm : ℝ) where

  T : Kernel (FineSpace (M * 5 ^ N)) (A0Cfg M)
  isMarkov : IsMarkovKernel T

  KC : Finset (Cube M) → (A0Var M → ℂ) → ℂ

  ΔA : Matrix (Bond (ZMod M)) (Bond (ZMod M)) ℝ

  H : A0Cfg M → ℝ≥0∞

  G : Finset (Plaq (ZMod M)) → Finset (Cube M) → A0Cfg M → ℝ

  E : Finset (A0Var M) → Finset (Plaq (ZMod M)) → A0Cfg M → ℝ≥0∞

structure A0Family (δ₀ : ℝ) (hδ : 0 < δ₀) (j : ℕ) where

  ℓmin : ℝ

  γlo : ℝ
  mlo : ℝ

  B : ℝ
  cW : ℝ
  cpr : ℝ
  lamW : ℝ
  Lb : ℕ

  χ : ℝ → ℝ

  N₀ : ℝ → ℕ
  M₀ : ℝ → ℕ → ℕ

  Cct : ℝ → ℝ
  δm : ℝ → ℕ → ℕ → ℝ

  L : ℝ → A0Letters

  CW0 : ℝ → ℝ

  data : (ℓ : ℝ) → (N M : ℕ) → [NeZero M] → A0Data δ₀ ℓ hδ N M (δm ℓ N (M * 5 ^ N))

section GeomP6

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem cd_comm_P6 (a b : ZMod M) : cd a b = cd b a := by
  unfold cd; exact min_comm _ _

omit [NeZero M] in
theorem dT_comm_P6 (z y : Cube M) : dT z y = dT y z := by
  unfold dT; congr 1; funext i; exact cd_comm_P6 _ _

end GeomP6

section Chain

variable {δ₀ : ℝ} {hδ : 0 < δ₀} {j : ℕ}

section TranslP4

def translP4 {R : Type*} [CommRing R] (t : Site R) : LatSym R := ⟨1, fun _ => 1, t⟩

lemma pull_translP4 {R : Type*} [CommRing R] (t : Site R) (ω : Cfg R) :
    pull (translP4 t) ω = (fun p => ω.1 (p.1 + t, p.2), fun x => ω.2 (x + t)) := by
  have hact : ∀ y : Site R, (translP4 t).act y = y + t := fun y => by
    funext α; simp [LatSym.act, translP4]; rfl
  refine Prod.ext (funext fun p => ?_) (funext fun x => ?_)
  · obtain ⟨y, ⟨⟨μ, ν⟩, h⟩⟩ := p
    have h' : μ < ν := h
    have hc : ∀ μ, (translP4 t).corner μ = 0 := fun μ => by simp [LatSym.corner, translP4]
    show (((((translP4 t).sgn μ * (translP4 t).sgn ν : ℤˣ) : ℤ) : ℝ))
        * evalAnti ω.1 ((translP4 t).act y + (translP4 t).corner μ + (translP4 t).corner ν)
            ((translP4 t).perm μ) ((translP4 t).perm ν) = _
    rw [hact, hc, hc, add_zero, add_zero]
    simp [translP4, evalAnti, h']
  · show ω.2 ((translP4 t).act x) = ω.2 (x + t)
    rw [hact]

lemma measurable_pull_P4 {R : Type*} [CommRing R] (g : LatSym R) :
    Measurable (pull g : Cfg R → Cfg R) := by
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]; intro p
    refine Measurable.const_mul ?_ _
    unfold evalAnti
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact ((measurable_pi_apply _).comp measurable_fst).neg
    · exact measurable_const
  · rw [measurable_pi_iff]; intro x
    exact (measurable_pi_apply _).comp measurable_snd

lemma withDensity_map_P4 {α : Type*} [MeasurableSpace α] {ν : Measure α} {R : α → α}
    (hR : MeasurePreserving R ν ν) {g : α → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (g ∘ R)).map R = ν.withDensity g := by
  ext A hA
  rw [Measure.map_apply hR.measurable hA, withDensity_apply _ (hR.measurable hA), withDensity_apply _ hA]
  calc ∫⁻ a in R ⁻¹' A, (g ∘ R) a ∂ν = ∫⁻ y in A, g y ∂(ν.map R) :=
        (setLIntegral_map hA hg hR.measurable).symm
    _ = _ := by rw [hR.map_eq]

variable (n : ℕ) [NeZero n] (c : Coeffs) (t : Site (ZMod n))

def RtP4 (q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ)) :
    (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ) :=
  (fun x => q.1 (x + t), fun b => q.2 (b.1 + t, b.2))

def mtP4 (m : Plaq (ZMod n) → ℤ) : Plaq (ZMod n) → ℤ := fun p => m (p.1 + t, p.2)

omit [NeZero n] in
lemma curv_transl_P4 (γ : ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) (p : Plaq (ZMod n)) :
    curv γ (fun b => B (b.1 + t, b.2)) (mtP4 n t m) p = curv γ B m (p.1 + t, p.2) := by
  obtain ⟨x, d⟩ := p
  simp only [curv, dBond, mtP4]
  rw [add_right_comm x (unitVec _ d.1.1) t, add_right_comm x (unitVec _ d.1.2) t]

lemma weight_transl_P4 (ρ : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    weight (ZMod n) c (fun x => ρ (x + t)) (fun b => B (b.1 + t, b.2)) (mtP4 n t m)
      = weight (ZMod n) c ρ B m := by
  unfold weight
  have e1 : ∏ x : Site (ZMod n), siteFactor c (ρ (x + t)) = ∏ x, siteFactor c (ρ x) :=
    Fintype.prod_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  have e2 : ∏ b : Bond (ZMod n), hop c (ρ (b.1 + t)) (ρ (b.1 + unitVec _ b.2 + t)) (B (b.1 + t, b.2))
      = ∏ b : Bond (ZMod n), hop c (ρ b.1) (ρ (b.1 + unitVec _ b.2)) (B b) :=
    Fintype.prod_equiv ((Equiv.addRight t).prodCongr (Equiv.refl _)) _ _
      (fun b => by simp [add_right_comm]; rfl)
  have e3 : ∏ p : Plaq (ZMod n), Real.exp (-(curv c.γ (fun b => B (b.1 + t, b.2)) (mtP4 n t m) p) ^ 2 / 2)
      = ∏ p, Real.exp (-(curv c.γ B m p) ^ 2 / 2) := by
    simp_rw [curv_transl_P4]
    exact Fintype.prod_equiv ((Equiv.addRight t).prodCongr (Equiv.refl _)) _ _ (fun _ => rfl)
  rw [e1, e2, e3]

lemma mp_site_P4 : MeasurePreserving (fun ρ : Site (ZMod n) → ℝ => fun x => ρ (x + t))
    (siteMeasure (ZMod n) c) (siteMeasure (ZMod n) c) :=
  measurePreserving_arrowCongr' (fun _ : Site (ZMod n) => (volume : Measure ℝ).restrict (Set.Ici (-c.ρ0)))
    (fun _ => (volume : Measure ℝ).restrict (Set.Ici (-c.ρ0))) (Equiv.addRight t).symm
    (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)

lemma mp_bond_P4 : MeasurePreserving (fun B : Bond (ZMod n) → ℝ => fun b => B (b.1 + t, b.2))
    (bondMeasure (ZMod n) c) (bondMeasure (ZMod n) c) :=
  measurePreserving_arrowCongr'
    (fun _ : Bond (ZMod n) => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)))
    (fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)))
    ((Equiv.addRight t).prodCongr (Equiv.refl _)).symm
    (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)

lemma mp_Rt_P4 : MeasurePreserving (RtP4 n t) (TorusLibF.nu n c) (TorusLibF.nu n c) :=
  (mp_site_P4 n c t).prod (mp_bond_P4 n c t)

omit [NeZero n] in
lemma isClosedForm_mt_P4 {m : Plaq (ZMod n) → ℤ} (h : IsClosedForm m) : IsClosedForm (mtP4 n t m) := by
  intro x
  have hx := h (x + t)
  simp only [dPlaq, mtP4] at hx ⊢
  rw [add_right_comm x (unitVec _ 0) t, add_right_comm x (unitVec _ 1) t,
    add_right_comm x (unitVec _ 2) t]
  exact hx

lemma muM_map_transl_P4 (m : Plaq (ZMod n) → ℤ) :
    (TorusLibF.muM n c m).map (pull (translP4 t)) = TorusLibF.muM n c (mtP4 n t m) := by
  have hS := measurable_pull_P4 (translP4 t)
  have hR := mp_Rt_P4 n c t
  have hcomp : pull (translP4 t) ∘ TorusLibF.Φ n c m = TorusLibF.Φ n c (mtP4 n t m) ∘ RtP4 n t := by
    funext q
    rw [Function.comp_apply, pull_translP4]
    refine Prod.ext (funext fun p => (curv_transl_P4 n t c.γ q.2 m p).symm) rfl
  have hwd : TorusLibF.wd n c m = TorusLibF.wd n c (mtP4 n t m) ∘ RtP4 n t := by
    funext q
    simp only [TorusLibF.wd, Function.comp_apply, RtP4]
    rw [weight_transl_P4]
  unfold TorusLibF.muM
  rw [Measure.map_map hS (TorusLibF.measurable_Φ n c m), hcomp,
    ← Measure.map_map (TorusLibF.measurable_Φ n c _) hR.measurable, hwd,
    withDensity_map_P4 hR (TorusLibF.measurable_wd n c _)]

theorem muT_map_transl_P4 : (TorusLibF.muT n c).map (pull (translP4 t)) = TorusLibF.muT n c := by
  unfold TorusLibF.muT
  rw [Measure.map_sum (measurable_pull_P4 _).aemeasurable]
  simp_rw [muM_map_transl_P4]
  let e : TorusLibF.CM n ≃ TorusLibF.CM n :=
    ⟨fun m => ⟨mtP4 n t m.1, isClosedForm_mt_P4 n t m.2⟩,
      fun m => ⟨mtP4 n (-t) m.1, isClosedForm_mt_P4 n (-t) m.2⟩,
      fun m => Subtype.ext (funext fun p => by simp [mtP4]),
      fun m => Subtype.ext (funext fun p => by simp [mtP4])⟩
  exact Measure.sum_comp_equiv e (fun m : TorusLibF.CM n => TorusLibF.muM n c m.1)

omit [NeZero n] in
lemma tauF_eq_P4 (s : ℤ) (G : Cfg ℤ → ℂ) (ω : Cfg ℤ) :
    tauF s G ω = G (pull (translP4 (Pi.single 2 s)) ω) := rfl

lemma tauF_tauF_P4 (a b : ℤ) (G : Cfg ℤ → ℂ) : tauF a (tauF b G) = tauF (a + b) G := by
  funext ω
  simp only [tauF_eq_P4]
  congr 1
  rw [pull_translP4, pull_translP4, pull_translP4, Pi.single_add]
  refine Prod.ext (funext fun p => ?_) (funext fun x => ?_)
  · show ω.1 (p.1 + Pi.single 2 b + Pi.single 2 a, p.2) = ω.1 (p.1 + (Pi.single 2 a + Pi.single 2 b), p.2)
    abel_nf
  · show ω.2 (x + Pi.single 2 b + Pi.single 2 a) = ω.2 (x + (Pi.single 2 a + Pi.single 2 b))
    abel_nf

lemma reflZ_add_single_P4 (y : Site ℤ) (s : ℤ) :
    RPD.reflZ 0 (y + Pi.single 2 s) = RPD.reflZ 0 y + Pi.single 2 (-s) := by
  funext i
  by_cases h : i = 2
  · subst h; simp [RPD.reflZ]; ring
  · simp [RPD.reflZ, h]

lemma pull_shift_R0_P4 (s : ℤ) (ω : Cfg ℤ) :
    pull (translP4 (Pi.single 2 s)) (pull R0 ω) = pull R0 (pull (translP4 (Pi.single 2 (-s))) ω) := by
  refine Prod.ext (funext fun p => ?_) (funext fun x => ?_)
  · obtain ⟨y, d⟩ := p
    simp only [pull_translP4]
    rw [pull_R0_fst, pull_R0_fst, reflZ_add_single_P4]
    split_ifs
    · rfl
    · simp only [neg_inj]
      abel_nf
  · simp only [pull_translP4]
    have h1 : (pull R0 ω).2 (x + Pi.single 2 s) = ω.2 (R0.act (x + Pi.single 2 s)) := rfl
    have h2 : (pull R0 (fun p => ω.1 (p.1 + Pi.single 2 (-s), p.2), fun x => ω.2 (x + Pi.single 2 (-s)))).2 x
        = ω.2 (R0.act x + Pi.single 2 (-s)) := rfl
    rw [h1, h2, R0_act, R0_act, reflZ_add_single_P4]

lemma Theta0_tauF_P4 (s : ℤ) (G : Cfg ℤ → ℂ) : Theta0 (tauF s G) = tauF (-s) (Theta0 G) := by
  funext ω
  simp only [Theta0, tauF_eq_P4, pull_shift_R0_P4]

theorem torusExp_tauF_P4 (s : ℤ) (G : Cfg ℤ → ℂ) (hG : Measurable G) (C : ℝ) (hC : ∀ ω, ‖G ω‖ ≤ C) :
    torusExp (ZMod n) c (fun ω => tauF s G (per n ω)) = torusExp (ZMod n) c (fun ω => G (per n ω)) := by
  have hper := NewLeanTop.measurable_per_E n
  have hS := measurable_pull_P4 (translP4 (castSite n (Pi.single 2 s)) : LatSym (ZMod n))
  have h1 : (fun ω => tauF s G (per n ω))
      = fun ω => G (per n (pull (translP4 (castSite n (Pi.single 2 s))) ω)) := by
    funext ω; exact congrArg G (NewLeanTop.pull_per_E n (shiftT s) ω)
  have hHm : Measurable fun ω => G (per n ω) := hG.comp hper
  rw [h1, TorusLibF.torusExp_eq n c (fun ω => G (per n (pull (translP4 (castSite n (Pi.single 2 s))) ω)))
      (TorusLibF.integrable_of_bdd n c _ (hHm.comp hS) ⟨C, fun ω => hC _⟩),
    TorusLibF.torusExp_eq n c _ (TorusLibF.integrable_of_bdd n c _ hHm ⟨C, fun ω => hC _⟩)]
  congr 1
  rw [← integral_map hS.aemeasurable hHm.aestronglyMeasurable, muT_map_transl_P4]

omit [NeZero n] in
lemma measurable_Theta0_P4 {G : Cfg ℤ → ℂ} (hG : Measurable G) : Measurable (Theta0 G) :=
  continuous_star.measurable.comp (hG.comp (measurable_pull_P4 R0))

omit [NeZero n] in
lemma measurable_tauF_P4 (s : ℤ) {G : Cfg ℤ → ℂ} (hG : Measurable G) : Measurable (tauF s G) :=
  hG.comp (measurable_pull_P4 _)

theorem torusCov_shift_P4 (F : Cfg ℤ → ℂ) (hFm : Measurable F) (C : ℝ) (hC : ∀ ω, ‖F ω‖ ≤ C)
    (s₀ s' : ℤ) :
    torusCov c n (Theta0 (tauF s₀ F)) (tauF s' (tauF s₀ F))
      = torusCov c n (Theta0 F) (tauF (s' + 2 * s₀) F) := by
  have hC0 : ∀ ω, ‖Theta0 F ω‖ ≤ C := fun ω => by rw [Theta0, norm_star]; exact hC _
  have hT : Measurable (Theta0 F) := measurable_Theta0_P4 hFm
  have hY : Measurable (tauF (s' + 2 * s₀) F) := measurable_tauF_P4 _ hFm
  have hYb : ∀ ω, ‖tauF (s' + 2 * s₀) F ω‖ ≤ C := fun ω => hC _
  rw [Theta0_tauF_P4, tauF_tauF_P4]
  have e1 : (fun ω => tauF (-s₀) (Theta0 F) (per n ω) * tauF (s' + s₀) F (per n ω))
      = fun ω => tauF (-s₀) (fun η => Theta0 F η * tauF (s' + 2 * s₀) F η) (per n ω) := by
    funext ω
    have : tauF (s' + s₀) F = tauF (-s₀) (tauF (s' + 2 * s₀) F) := by
      rw [tauF_tauF_P4]; congr 1; ring
    rw [this]; rfl
  have e2 : tauF (s' + s₀) F = tauF (-s₀) (tauF (s' + 2 * s₀) F) := by
    rw [tauF_tauF_P4]; congr 1; ring
  unfold torusCov
  rw [e1, e2, torusExp_tauF_P4 n c (-s₀) (fun η => Theta0 F η * tauF (s' + 2 * s₀) F η) (hT.mul hY) (C * C) (fun ω => by
      rw [norm_mul]; exact mul_le_mul (hC0 ω) (hYb ω) (norm_nonneg _) ((norm_nonneg _).trans (hC0 ω))),
    torusExp_tauF_P4 n c _ _ hT C hC0, torusExp_tauF_P4 n c _ _ hY C hYb]

omit [NeZero n] in
lemma isBBL_tauF_P4 (s : ℤ) {F : Cfg ℤ → ℂ} (hF : IsBBL F) : IsBBL (tauF s F) where
  measurable := measurable_tauF_P4 s hF.measurable
  bounded := let ⟨C, hC⟩ := hF.bounded; ⟨C, fun ω => hC _⟩
  isLocal := by
    obtain ⟨P, X, hPX⟩ := hF.isLocal
    refine ⟨P.image (fun p => (p.1 + Pi.single 2 s, p.2)), X.image (· + Pi.single 2 s),
      fun ω ω' h1 h2 => ?_⟩
    simp only [tauF_eq_P4]
    apply hPX
    · intro p hp; rw [pull_translP4, pull_translP4]; exact h1 _ (Finset.mem_image_of_mem _ hp)
    · intro x hx; rw [pull_translP4, pull_translP4]; exact h2 _ (Finset.mem_image_of_mem _ hx)

omit [NeZero n] in
lemma isPosTime_tauF_P4 {F : Cfg ℤ → ℂ} (P : Finset (Plaq ℤ)) (X : Finset (Site ℤ))
    (hPX : ∀ ω ω' : Cfg ℤ, (∀ p ∈ P, ω.1 p = ω'.1 p) → (∀ x ∈ X, ω.2 x = ω'.2 x) → F ω = F ω')
    (s : ℤ) (hP : ∀ p ∈ P, -(p.1 2) ≤ s) (hX : ∀ x ∈ X, -(x 2) ≤ s) : IsPosTime (tauF s F) := by
  refine ⟨P.image (fun p => (p.1 + Pi.single 2 s, p.2)), X.image (· + Pi.single 2 s), ?_, ?_,
    fun ω ω' h1 h2 => ?_⟩
  · intro p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hp
    simp only [Pi.add_apply, Pi.single_eq_same]
    linarith [hP p0 hp0]
  · intro x hx
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    simp only [Pi.add_apply, Pi.single_eq_same]
    linarith [hX x0 hx0]
  · simp only [tauF_eq_P4]
    apply hPX
    · intro p hp; rw [pull_translP4, pull_translP4]; exact h1 _ (Finset.mem_image_of_mem _ hp)
    · intro x hx; rw [pull_translP4, pull_translP4]; exact h2 _ (Finset.mem_image_of_mem _ hx)

lemma torusCov_norm_le_P4 (A B : Cfg ℤ → ℂ) (hA : Measurable A) (hB : Measurable B) (C : ℝ)
    (hAC : ∀ ω, ‖A ω‖ ≤ C) (hBC : ∀ ω, ‖B ω‖ ≤ C) : ‖torusCov c n A B‖ ≤ 2 * C ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hAC 0)
  have hper := NewLeanTop.measurable_per_E n
  unfold torusCov
  have h1 := TorusLib.torusExp_norm_le c n (fun ω => A (per n ω) * B (per n ω)) (C * C)
    ((hA.comp hper).mul (hB.comp hper))
    (fun ω => by rw [norm_mul]; exact mul_le_mul (hAC _) (hBC _) (norm_nonneg _) hC0)
  have h2 := TorusLib.torusExp_norm_le c n (fun ω => A (per n ω)) C (hA.comp hper) (fun ω => hAC _)
  have h3 := TorusLib.torusExp_norm_le c n (fun ω => B (per n ω)) C (hB.comp hper) (fun ω => hBC _)
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ C * C + C * C := add_le_add h1 (by rw [norm_mul]; exact mul_le_mul h2 h3 (norm_nonneg _) hC0)
    _ = 2 * C ^ 2 := by ring

end TranslP4

end Chain

end NewLeanP5

end
