import ShipBase.B2
import NewLean.Phase2_v3_p435_ag

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace TorusSymP4

open HiggsIF

section Alg

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]

def evA (F : Plaq R → A) (y : Site R) (α β : Fin 3) : A :=
  if h : α < β then F (y, ⟨(α, β), h⟩) else if h' : β < α then -F (y, ⟨(β, α), h'⟩) else 0

theorem evalAnti_eq (F : Plaq R → ℝ) : evalAnti F = evA F := rfl

theorem evA_swap (F : Plaq R → A) (y : Site R) (α β : Fin 3) : evA F y β α = -evA F y α β := by
  unfold evA
  by_cases h1 : α < β
  · have h2 : ¬ β < α := fun h => absurd (h1.trans h) (lt_irrefl _)
    simp [h1, h2]
  · by_cases h2 : β < α
    · simp [h1, h2]
    · simp [h1, h2]

def dBA (k : Bond R → A) (p : Plaq R) : A :=
  k (p.1, p.2.1.1) + k (p.1 + unitVec R p.2.1.1, p.2.1.2)
    - k (p.1 + unitVec R p.2.1.2, p.2.1.1) - k (p.1, p.2.1.2)

def dPA (m : Plaq R → A) (x : Site R) : A :=
  (m (x + unitVec R 0, d12) - m (x, d12)) - (m (x + unitVec R 1, d02) - m (x, d02))
    + (m (x + unitVec R 2, d01) - m (x, d01))

def DB (B : Bond R → A) (y : Site R) (α β : Fin 3) : A :=
  B (y, α) + B (y + unitVec R α, β) - B (y + unitVec R β, α) - B (y, β)

theorem evA_dBA (B : Bond R → A) (y : Site R) (α β : Fin 3) (h : α ≠ β) :
    evA (dBA B) y α β = DB B y α β := by
  unfold evA
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp [h1, dBA, DB]
  · have h2 : ¬ α < β := fun h => absurd (h.trans h1) (lt_irrefl _)
    simp only [h2, h1, dite_false, dite_true, dBA, DB]
    abel

def DA (m : Plaq R → A) (x : Site R) (α β γ : Fin 3) : A :=
  (evA m (x + unitVec R α) β γ - evA m x β γ) - (evA m (x + unitVec R β) α γ - evA m x α γ)
    + (evA m (x + unitVec R γ) α β - evA m x α β)

theorem DA_012 (m : Plaq R → A) (x : Site R) : DA m x 0 1 2 = dPA m x := by
  simp [DA, dPA, evA, d01, d02, d12]

theorem DA_swap12 (m : Plaq R → A) (x : Site R) (α β γ : Fin 3) : DA m x β α γ = -DA m x α β γ := by
  simp only [DA, evA_swap m _ β α]; abel

theorem DA_swap23 (m : Plaq R → A) (x : Site R) (α β γ : Fin 3) : DA m x α γ β = -DA m x α β γ := by
  simp only [DA, evA_swap m _ γ β]; abel

theorem DA_perm_zero (m : Plaq R → A) (x : Site R) (α β γ : Fin 3) (h1 : α ≠ β) (h2 : α ≠ γ)
    (h3 : β ≠ γ) : DA m x α β γ = 0 ↔ dPA m x = 0 := by
  rw [← DA_012]
  fin_cases α <;> fin_cases β <;> fin_cases γ <;> simp at h1 h2 h3 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | rfl
    | (rw [DA_swap12 m x 0 1 2]; simp)
    | (rw [DA_swap23 m x 0 1 2]; simp)
    | (rw [DA_swap12 m x 0 2 1, DA_swap23 m x 0 1 2]; simp)
    | (rw [DA_swap23 m x 1 0 2, DA_swap12 m x 0 1 2]; simp)
    | (rw [DA_swap12 m x 1 2 0, DA_swap23 m x 1 0 2, DA_swap12 m x 0 1 2]; simp)

def stp (α : Fin 3) (a : ℤˣ) : Site R := ((a : ℤ) : R) • unitVec R α

def cor (α : Fin 3) (a : ℤˣ) : Site R := if a = 1 then 0 else -unitVec R α

theorem units_cases (a : ℤˣ) : a = 1 ∨ a = -1 := Int.units_eq_one_or a

theorem circ (B : Bond R → A) (z : Site R) (α β : Fin 3) (a b : ℤˣ) :
    (a : ℤ) • B (z + cor α a, α) + (b : ℤ) • B (z + stp α a + cor β b, β)
      - (a : ℤ) • B (z + stp β b + cor α a, α) - (b : ℤ) • B (z + cor β b, β)
      = ((a * b : ℤˣ) : ℤ) • DB B (z + cor α a + cor β b) α β := by
  rcases units_cases a with rfl | rfl <;> rcases units_cases b with rfl | rfl <;>
    simp [cor, stp, DB] <;> abel_nf

theorem cube (m : Plaq R → A) (z : Site R) (α₀ α₁ α₂ : Fin 3) (a₀ a₁ a₂ : ℤˣ) :
    (((a₁ * a₂ : ℤˣ) : ℤ) • evA m (z + stp α₀ a₀ + cor α₁ a₁ + cor α₂ a₂) α₁ α₂
        - ((a₁ * a₂ : ℤˣ) : ℤ) • evA m (z + cor α₁ a₁ + cor α₂ a₂) α₁ α₂)
      - (((a₀ * a₂ : ℤˣ) : ℤ) • evA m (z + stp α₁ a₁ + cor α₀ a₀ + cor α₂ a₂) α₀ α₂
        - ((a₀ * a₂ : ℤˣ) : ℤ) • evA m (z + cor α₀ a₀ + cor α₂ a₂) α₀ α₂)
      + (((a₀ * a₁ : ℤˣ) : ℤ) • evA m (z + stp α₂ a₂ + cor α₀ a₀ + cor α₁ a₁) α₀ α₁
        - ((a₀ * a₁ : ℤˣ) : ℤ) • evA m (z + cor α₀ a₀ + cor α₁ a₁) α₀ α₁)
      = ((a₀ * a₁ * a₂ : ℤˣ) : ℤ) • DA m (z + cor α₀ a₀ + cor α₁ a₁ + cor α₂ a₂) α₀ α₁ α₂ := by
  rcases units_cases a₀ with rfl | rfl <;> rcases units_cases a₁ with rfl | rfl <;>
    rcases units_cases a₂ with rfl | rfl <;> simp [cor, stp, DA] <;> abel_nf

end Alg

section Sym

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] (g : LatSym R)

theorem corner_eq (μ : Fin 3) : g.corner μ = cor (g.perm μ) (g.sgn μ) := rfl

theorem act_add_unitVec (x : Site R) (μ : Fin 3) :
    g.act (x + unitVec R μ) = g.act x + stp (g.perm μ) (g.sgn μ) := by
  funext α
  simp only [LatSym.act, Pi.add_apply, stp, Pi.smul_apply, unitVec, Pi.single_apply,
    Equiv.symm_apply_eq, smul_eq_mul]
  split_ifs with h
  · subst h; simp; ring
  · simp

def Bp (B : Bond R → A) : Bond R → A :=
  fun b => ((g.sgn b.2 : ℤˣ) : ℤ) • B (g.act b.1 + g.corner b.2, g.perm b.2)

def Pp (m : Plaq R → A) : Plaq R → A :=
  fun p => ((g.sgn p.2.1.1 * g.sgn p.2.1.2 : ℤˣ) : ℤ) •
    evA m (g.act p.1 + g.corner p.2.1.1 + g.corner p.2.1.2) (g.perm p.2.1.1) (g.perm p.2.1.2)

theorem dBA_Bp (B : Bond R → A) : dBA (Bp g B) = Pp g (dBA B) := by
  funext p
  obtain ⟨y, ⟨⟨μ, ν⟩, h⟩⟩ := p
  have hne : g.perm μ ≠ g.perm ν := fun he => (ne_of_lt h) (g.perm.injective he)
  simp only [dBA, Bp, Pp, act_add_unitVec, corner_eq]
  rw [evA_dBA _ _ _ _ hne]
  exact circ B (g.act y) _ _ _ _

theorem dPA_Pp (m : Plaq R → A) (y : Site R) :
    dPA (Pp g m) y = ((g.sgn 0 * g.sgn 1 * g.sgn 2 : ℤˣ) : ℤ) •
      DA m (g.act y + g.corner 0 + g.corner 1 + g.corner 2) (g.perm 0) (g.perm 1) (g.perm 2) := by
  simp only [dPA, Pp, act_add_unitVec, corner_eq, d01, d02, d12]
  exact cube m (g.act y) _ _ _ _ _ _

theorem act_surjective : Function.Surjective g.act := by
  intro z
  refine ⟨fun μ => (((g.sgn μ : ℤˣ) : ℤ) : R) * (z (g.perm μ) - g.shift (g.perm μ)), ?_⟩
  funext α
  simp only [LatSym.act, Equiv.apply_symm_apply]
  rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one,
    one_mul, sub_add_cancel]

theorem act_injective : Function.Injective g.act := by
  intro x y h
  funext μ
  have := congrFun h (g.perm μ)
  simp only [LatSym.act, Equiv.symm_apply_apply, add_left_inj] at this
  have h2 := congrArg (fun r => (((g.sgn μ : ℤˣ) : ℤ) : R) * r) this
  simp only [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_mul] at h2
  exact h2

theorem units_smul_eq_zero (u : ℤˣ) {v : A} (h : (u : ℤ) • v = 0) : v = 0 := by
  have : v = (u : ℤ) • ((u : ℤ) • v) := by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [this, h, smul_zero]

theorem closed_Pp_iff (m : Plaq R → A) : (∀ x, dPA (Pp g m) x = 0) ↔ (∀ x, dPA m x = 0) := by
  have h01 : g.perm 0 ≠ g.perm 1 := fun h => by simpa using g.perm.injective h
  have h02 : g.perm 0 ≠ g.perm 2 := fun h => by simpa using g.perm.injective h
  have h12 : g.perm 1 ≠ g.perm 2 := fun h => by simpa using g.perm.injective h
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := act_surjective g (x - g.corner 0 - g.corner 1 - g.corner 2)
    have h1 := h y
    rw [dPA_Pp, hy] at h1
    have h2 := units_smul_eq_zero _ h1
    rw [show x - g.corner 0 - g.corner 1 - g.corner 2 + g.corner 0 + g.corner 1 + g.corner 2 = x by abel]
      at h2
    exact (DA_perm_zero m x _ _ _ h01 h02 h12).1 h2
  · intro h y
    rw [dPA_Pp, (DA_perm_zero m _ _ _ _ h01 h02 h12).2 (h _), smul_zero]

def ord (α β : Fin 3) : Dir2 :=
  if h : α < β then ⟨(α, β), h⟩ else if h' : β < α then ⟨(β, α), h'⟩ else d01

def sgnE (α β : Fin 3) : ℤˣ := if α < β then 1 else -1

omit [CommRing R] in
theorem evA_eq_ord {R : Type*} [CommRing R] (F : Plaq R → A) (y : Site R) (α β : Fin 3) (h : α ≠ β) :
    evA F y α β = ((sgnE α β : ℤˣ) : ℤ) • F (y, ord α β) := by
  unfold evA sgnE ord
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp [h1]
  · have h2 : ¬ α < β := fun h => absurd (h.trans h1) (lt_irrefl _)
    simp [h1, h2]

theorem ord_inj {α β α' β' : Fin 3} (h : α ≠ β) (h' : α' ≠ β') (he : ord α β = ord α' β') :
    (α = α' ∧ β = β') ∨ (α = β' ∧ β = α') := by
  unfold ord at he
  rcases lt_or_gt_of_ne h with h1 | h1 <;> rcases lt_or_gt_of_ne h' with h2 | h2
  · simp only [h1, h2, dite_true, Subtype.mk.injEq, Prod.mk.injEq] at he; exact Or.inl he
  · have h3 : ¬ α' < β' := fun h => absurd (h.trans h2) (lt_irrefl _)
    simp only [h1, h2, h3, dite_true, dite_false, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact Or.inr he
  · have h3 : ¬ α < β := fun h => absurd (h.trans h1) (lt_irrefl _)
    simp only [h1, h2, h3, dite_true, dite_false, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact Or.inr ⟨he.2, he.1⟩
  · have h3 : ¬ α < β := fun h => absurd (h.trans h1) (lt_irrefl _)
    have h4 : ¬ α' < β' := fun h => absurd (h.trans h2) (lt_irrefl _)
    simp only [h1, h2, h3, h4, dite_true, dite_false, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact Or.inl ⟨he.2, he.1⟩

def plaqMap (p : Plaq R) : Plaq R :=
  (g.act p.1 + g.corner p.2.1.1 + g.corner p.2.1.2, ord (g.perm p.2.1.1) (g.perm p.2.1.2))

def sgnP (p : Plaq R) : ℤˣ := g.sgn p.2.1.1 * g.sgn p.2.1.2 * sgnE (g.perm p.2.1.1) (g.perm p.2.1.2)

def bondMap (b : Bond R) : Bond R := (g.act b.1 + g.corner b.2, g.perm b.2)

theorem perm_ne (p : Plaq R) : g.perm p.2.1.1 ≠ g.perm p.2.1.2 := fun he =>
  (ne_of_lt p.2.2) (g.perm.injective he)

theorem Pp_eq (m : Plaq R → A) (p : Plaq R) : Pp g m p = ((sgnP g p : ℤˣ) : ℤ) • m (plaqMap g p) := by
  simp only [Pp, plaqMap, sgnP]
  rw [evA_eq_ord _ _ _ _ (perm_ne g p), smul_smul, ← Units.val_mul]

theorem plaqMap_injective : Function.Injective (plaqMap g) := by
  rintro ⟨y, ⟨⟨μ, ν⟩, h⟩⟩ ⟨y', ⟨⟨μ', ν'⟩, h'⟩⟩ he
  have hμν : μ < ν := h
  have hμν' : μ' < ν' := h'
  simp only [plaqMap, Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  have hne : g.perm μ ≠ g.perm ν := fun e => (ne_of_lt hμν) (g.perm.injective e)
  have hne' : g.perm μ' ≠ g.perm ν' := fun e => (ne_of_lt hμν') (g.perm.injective e)
  rcases ord_inj hne hne' h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1' := g.perm.injective e1
    have e2' := g.perm.injective e2
    subst e1' e2'
    rw [add_left_inj, add_left_inj] at h1
    rw [act_injective g h1]
  · have e1' := g.perm.injective e1
    have e2' := g.perm.injective e2
    subst e1' e2'
    exact absurd (hμν.trans hμν') (lt_irrefl _)

theorem bondMap_injective : Function.Injective (bondMap g) := by
  rintro ⟨x, μ⟩ ⟨x', μ'⟩ he
  simp only [bondMap, Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  have hμ := g.perm.injective h2
  subst hμ
  rw [add_left_inj] at h1
  rw [act_injective g h1]

end Sym

section Torus

variable {n : ℕ} [NeZero n] (c : Coeffs) (g : LatSym (ZMod n))

def actE : Site (ZMod n) ≃ Site (ZMod n) := Equiv.ofBijective g.act ⟨act_injective g, act_surjective g⟩

def bondE : Bond (ZMod n) ≃ Bond (ZMod n) :=
  Equiv.ofBijective (bondMap g) (Finite.injective_iff_bijective.1 (bondMap_injective g))

def plaqE : Plaq (ZMod n) ≃ Plaq (ZMod n) :=
  Equiv.ofBijective (plaqMap g) (Finite.injective_iff_bijective.1 (plaqMap_injective g))

theorem pull_eq (ω : Cfg (ZMod n)) : pull g ω = (Pp g ω.1, fun x => ω.2 (g.act x)) := by
  refine Prod.ext (funext fun p => ?_) rfl
  simp only [pull, Pp, evalAnti_eq, zsmul_eq_mul]

theorem curv_Pp (γ : ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    curv γ (Bp g B) (Pp g m) = Pp g (curv γ B m) := by
  funext p
  have h1 : dBond (Bp g B) p = Pp g (dBond B) p := congrFun (dBA_Bp g B) p
  simp only [curv]
  rw [h1, Pp_eq g (dBond B) p, Pp_eq g m p, Pp_eq g (curv γ B m) p]
  simp only [curv, zsmul_eq_mul, Int.cast_mul, Int.cast_id]
  ring

theorem hop_bond (ρ : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (b : Bond (ZMod n)) :
    hop c (ρ (g.act b.1)) (ρ (g.act (b.1 + unitVec _ b.2))) (Bp g B b)
      = hop c (ρ (bondMap g b).1) (ρ ((bondMap g b).1 + unitVec _ (bondMap g b).2)) (B (bondMap g b)) := by
  obtain ⟨x, μ⟩ := b
  simp only [Bp, bondMap, act_add_unitVec, corner_eq]
  rcases units_cases (g.sgn μ) with h | h <;> rw [h]
  · simp [stp, cor]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [stp, cor, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, hne, ↓reduceIte, neg_add_cancel_right]
    exact HiggsBridge.RPD.hop_symm c _ _ _

theorem weight_Pp (ρ : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    weight (ZMod n) c (fun x => ρ (g.act x)) (Bp g B) (Pp g m) = weight (ZMod n) c ρ B m := by
  unfold weight
  have e1 : ∏ x : Site (ZMod n), siteFactor c (ρ (g.act x)) = ∏ x, siteFactor c (ρ x) :=
    Fintype.prod_equiv (actE g) _ _ (fun _ => rfl)
  have e2 : ∏ b : Bond (ZMod n), hop c (ρ (g.act b.1)) (ρ (g.act (b.1 + unitVec _ b.2))) (Bp g B b)
      = ∏ b : Bond (ZMod n), hop c (ρ b.1) (ρ (b.1 + unitVec _ b.2)) (B b) :=
    Fintype.prod_equiv (bondE g) _ _ (fun b => hop_bond c g ρ B b)
  have e3 : ∏ p : Plaq (ZMod n), Real.exp (-(curv c.γ (Bp g B) (Pp g m) p) ^ 2 / 2)
      = ∏ p, Real.exp (-(curv c.γ B m p) ^ 2 / 2) := by
    rw [curv_Pp]
    refine Fintype.prod_equiv (plaqE g) _ _ (fun p => ?_)
    rw [Pp_eq]
    show Real.exp (-(((sgnP g p : ℤˣ) : ℤ) • curv c.γ B m (plaqMap g p)) ^ 2 / 2)
      = Real.exp (-(curv c.γ B m (plaqMap g p)) ^ 2 / 2)
    rcases units_cases (sgnP g p) with h | h <;> rw [h] <;> simp
  rw [e1, e2, e3]

theorem mp_site : MeasurePreserving (fun ρ : Site (ZMod n) → ℝ => fun x => ρ (g.act x))
    (siteMeasure (ZMod n) c) (siteMeasure (ZMod n) c) :=
  measurePreserving_arrowCongr' (fun _ : Site (ZMod n) => (volume : Measure ℝ).restrict (Set.Ici (-c.ρ0)))
    (fun _ => (volume : Measure ℝ).restrict (Set.Ici (-c.ρ0))) (actE g).symm
    (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)

theorem mp_bond : MeasurePreserving (Bp g : (Bond (ZMod n) → ℝ) → Bond (ZMod n) → ℝ)
    (bondMeasure (ZMod n) c) (bondMeasure (ZMod n) c) := by
  have h1 : MeasurePreserving (fun B : Bond (ZMod n) → ℝ => fun b => B (bondMap g b))
      (bondMeasure (ZMod n) c) (bondMeasure (ZMod n) c) :=
    measurePreserving_arrowCongr'
      (fun _ : Bond (ZMod n) => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)))
      (fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ))) (bondE g).symm
      (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)
  have h2 : MeasurePreserving
      (fun (C : Bond (ZMod n) → ℝ) (b : Bond (ZMod n)) => (((g.sgn b.2 : ℤˣ) : ℤ) : ℝ) * C b)
      (bondMeasure (ZMod n) c) (bondMeasure (ZMod n) c) :=
    measurePreserving_pi
      (fun _ : Bond (ZMod n) => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)))
      (fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)))
      (f := fun b r => (((g.sgn b.2 : ℤˣ) : ℤ) : ℝ) * r) (fun b => by
        rcases units_cases (g.sgn b.2) with h | h <;> rw [h]
        · simp only [Units.val_one, Int.cast_one, one_mul]; exact MeasurePreserving.id _
        · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
          exact HiggsBridge.RPD.mp_neg_Ioc _)
  convert h2.comp h1 using 1
  funext B b
  simp [Bp, bondMap, zsmul_eq_mul]

def Rg (q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ)) : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ) :=
  (fun x => q.1 (g.act x), Bp g q.2)

theorem mp_Rg : MeasurePreserving (Rg g) (TorusLibF.nu n c) (TorusLibF.nu n c) :=
  (mp_site c g).prod (mp_bond c g)

theorem isClosedForm_Pp_iff (m : Plaq (ZMod n) → ℤ) : IsClosedForm (Pp g m) ↔ IsClosedForm m :=
  closed_Pp_iff g m

theorem muM_map_pull (m : Plaq (ZMod n) → ℤ) :
    (TorusLibF.muM n c m).map (pull g) = TorusLibF.muM n c (Pp g m) := by
  have hS := NewLeanP5.measurable_pull_P4 g
  have hR := mp_Rg c g
  have hcomp : pull g ∘ TorusLibF.Φ n c m = TorusLibF.Φ n c (Pp g m) ∘ Rg g := by
    funext q
    rw [Function.comp_apply, pull_eq]
    refine Prod.ext ?_ rfl
    show Pp g (curv c.γ q.2 m) = curv c.γ (Bp g q.2) (Pp g m)
    rw [curv_Pp]
  have hwd : TorusLibF.wd n c m = TorusLibF.wd n c (Pp g m) ∘ Rg g := by
    funext q
    simp only [TorusLibF.wd, Function.comp_apply, Rg]
    rw [weight_Pp]
  unfold TorusLibF.muM
  rw [Measure.map_map hS (TorusLibF.measurable_Φ n c m), hcomp,
    ← Measure.map_map (TorusLibF.measurable_Φ n c _) hR.measurable, hwd,
    NewLeanP5.withDensity_map_P4 hR (TorusLibF.measurable_wd n c _)]

def Qinv (m : Plaq (ZMod n) → ℤ) : Plaq (ZMod n) → ℤ :=
  fun q => ((sgnP g ((plaqE g).symm q) : ℤˣ) : ℤ) • m ((plaqE g).symm q)

theorem units_smul_smul (u : ℤˣ) (k : ℤ) : (u : ℤ) • ((u : ℤ) • k) = k := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

theorem Pp_Qinv (m : Plaq (ZMod n) → ℤ) : Pp g (Qinv g m) = m := by
  funext p
  rw [Pp_eq]
  have : (plaqE g).symm (plaqMap g p) = p := (plaqE g).symm_apply_apply p
  simp only [Qinv, this, units_smul_smul]

theorem Qinv_Pp (m : Plaq (ZMod n) → ℤ) : Qinv g (Pp g m) = m := by
  funext q
  simp only [Qinv, Pp_eq, units_smul_smul]
  exact congrArg m ((plaqE g).apply_symm_apply q)

theorem muT_map_pull : (TorusLibF.muT n c).map (pull g) = TorusLibF.muT n c := by
  unfold TorusLibF.muT
  rw [Measure.map_sum (NewLeanP5.measurable_pull_P4 _).aemeasurable]
  simp_rw [muM_map_pull]
  let e : TorusLibF.CM n ≃ TorusLibF.CM n :=
    ⟨fun m => ⟨Pp g m.1, (isClosedForm_Pp_iff g m.1).2 m.2⟩,
      fun m => ⟨Qinv g m.1, (isClosedForm_Pp_iff g _).1 (by rw [Pp_Qinv]; exact m.2)⟩,
      fun m => Subtype.ext (Qinv_Pp g m.1),
      fun m => Subtype.ext (Pp_Qinv g m.1)⟩
  exact Measure.sum_comp_equiv e (fun m : TorusLibF.CM n => TorusLibF.muM n c m.1)

end Torus

theorem torusSymmetry_proved : HiggsIF.TorusSymmetry := by
  intro c n _ _ g F hF hb
  obtain ⟨C, hC⟩ := hb
  have hS := NewLeanP5.measurable_pull_P4 g
  rw [TorusLibF.torusExp_eq n c (F ∘ pull g)
      (TorusLibF.integrable_of_bdd n c _ (hF.comp hS) ⟨C, fun ω => hC _⟩),
    TorusLibF.torusExp_eq n c F (TorusLibF.integrable_of_bdd n c _ hF ⟨C, hC⟩)]
  congr 1
  rw [show (∫ ω, (F ∘ pull g) ω ∂TorusLibF.muT n c) = ∫ ω, F (pull g ω) ∂TorusLibF.muT n c from rfl,
    ← integral_map hS.aemeasurable hF.aestronglyMeasurable, muT_map_pull]

end TorusSymP4

end
