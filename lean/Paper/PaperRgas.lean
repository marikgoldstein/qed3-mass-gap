import PaperMainNT
/-! What "Theorem A" says as a statement: it is equivalent to a uniform exponential decay of the covariances. No sorry. -/
set_option autoImplicit false
open MeasureTheory Filter Finset Matrix
open scoped Classical
open ShipGas NewLeanP5
open RecB.GenPK80.GTiIface (dVar cubeDist1)
namespace R3
noncomputable section

/-! ## 1. a gas with one piece that has any three prescribed ratios -/

/-- the type with one element: the one piece. -/
inductive Pc : Type
  | x : Pc

instance : Fintype Pc := ⟨{Pc.x}, fun p => by cases p; exact Finset.mem_singleton_self _⟩
instance : Unique Pc := ⟨⟨Pc.x⟩, fun p => by cases p; rfl⟩

section tiny
variable {R : ℕ} [NeZero R]

theorem oneInv : ((1 : Matrix (A0Var R) (A0Var R) ℝ))⁻¹ = 1 := inv_one

theorem gmom_const (c : ℂ) : gmom (1 : Matrix (A0Var R) (A0Var R) ℝ) ∅ (fun _ => c) = c := by
  unfold gmom
  have h1 := PaperLean.integral_ext_full (univ \ (∅ : Finset (A0Var R))) (by simp) fun y => (Real.exp (-(1 / 2) * (y ⬝ᵥ ((1 : Matrix (A0Var R) (A0Var R) ℝ) *ᵥ y))) : ℂ) * c
  have h2 : ∀ x : ↥(univ \ (∅ : Finset (A0Var R))) → ℝ, PRF1P.ext (univ \ (∅ : Finset (A0Var R))) x ⬝ᵥ ((1 : Matrix (A0Var R) (A0Var R) ℝ) *ᵥ PRF1P.ext (univ \ (∅ : Finset (A0Var R))) x) =
      x ⬝ᵥ (((1 : Matrix (A0Var R) (A0Var R) ℝ).submatrix Subtype.val Subtype.val : Matrix ↥(univ \ (∅ : Finset (A0Var R))) ↥(univ \ (∅ : Finset (A0Var R))) ℝ) *ᵥ x) := fun x => (PaperLean.quad_ext _ _ x).symm
  simp only [h2] at h1
  rw [h1]
  have hpd : (1 : Matrix (A0Var R) (A0Var R) ℝ).PosDef := Matrix.PosDef.one
  have h3 := PaperLean.gauss_pos hpd
  rw [integral_mul_const, integral_complex_ofReal, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast h3.ne'

theorem pinMass_const1 (W : Finset (A0Var R)) {lam : ℝ} (hl : 0 < lam) (c : ℝ) : pinMass (1 : Matrix (A0Var R) (A0Var R) ℝ) W ∅ lam (fun _ => c) = c := by
  unfold pinMass PRF1P.pexp
  let e : ↥(W \ (∅ : Finset (A0Var R))) ≃ ↥W := ⟨fun u => ⟨u.1, (Finset.mem_sdiff.1 u.2).1⟩, fun u => ⟨u.1, by simp [u.2]⟩, fun _ => rfl, fun _ => rfl⟩
  have hpd : (lam • (((1 : Matrix (A0Var R) (A0Var R) ℝ)⁻¹).submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ)).PosDef := by
    rw [oneInv, Matrix.submatrix_one _ Subtype.val_injective]
    exact Matrix.PosDef.one.smul hl
  have h1 := PRF1P.pdens_integral_P1AS5 _ hpd
  rw [integral_mul_const]
  suffices h : ∫ x : (↥(W \ (∅ : Finset (A0Var R))) → ℝ), PRF1P.pdens (lam • (((1 : Matrix (A0Var R) (A0Var R) ℝ)⁻¹).submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ)) (fun u : ↥W => if h : u.1 ∈ W \ (∅ : Finset (A0Var R)) then x ⟨u.1, h⟩ else 0) = 1 by
    rw [h, one_mul]
  rw [← h1, ← (volume_measurePreserving_piCongrLeft (fun _ : ↥W => ℝ) e).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show PRF1P.pdens _ _ = PRF1P.pdens _ _
  congr 1
  funext u
  have hu : u.1 ∈ W \ (∅ : Finset (A0Var R)) := by simp [u.2]
  rw [dif_pos hu]
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ↥W => ℝ) e x ⟨u.1, hu⟩).symm

variable (R) in
/-- the cube at the time `d`. -/
def zb (d : ℕ) : Cube R := Pi.single 2 (d : ZMod R)

variable {d : ℕ}

theorem val_d (hR : 2 * d + 1 ≤ R) : ((d : ZMod R)).val = d := ZMod.val_natCast_of_lt (by omega)

theorem min_d (hR : 2 * d + 1 ≤ R) : min ((0 : ZMod R) - (d : ZMod R)).val ((d : ZMod R) - 0).val = d := by
  rw [zero_sub, sub_zero, val_d hR]
  by_cases h : d = 0
  · subst h; simp
  · haveI : NeZero (d : ZMod R) := ⟨fun h0 => h (by rw [← val_d hR, h0, ZMod.val_zero])⟩
    rw [ZMod.val_neg_of_ne_zero, val_d hR]
    omega

theorem dist_zb (hR : 2 * d + 1 ≤ R) : cubeDist1 (0 : Cube R) (zb R d) = d ∧ cubeDist1 (zb R d) (0 : Cube R) = d := by
  have h := min_d hR
  constructor
  · unfold cubeDist1 zb
    rw [Fin.sum_univ_three]
    simpa using h
  · unfold cubeDist1 zb
    rw [Fin.sum_univ_three]
    rw [min_comm] at h
    simpa using h

theorem dT_zb (hR : 2 * d + 1 ≤ R) : dT (0 : Cube R) (zb R d) = d := by
  have h := min_d hR
  unfold dT
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · fin_cases i
    · simp [cd, zb]
    · simp [cd, zb]
    · refine le_of_eq ?_
      simpa [cd, zb] using h
  · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i => cd ((0 : Cube R) i) (zb R d i)) (Finset.mem_univ 2))
    simpa [cd, zb] using h.symm

def sp (R : ℕ) [NeZero R] (d : ℕ) : Fin 2 ⊕ Pc → Finset (Cube R)
  | Sum.inl i => if i = 0 then {0} else {zb R d}
  | Sum.inr _ => {0, zb R d}

def rm (R : ℕ) [NeZero R] : Fin 2 ⊕ Pc → Finset (A0Var R) := fun _ => ∅

def fn (R : ℕ) [NeZero R] (α β ζ : ℂ) (b : Finset (Fin 2 ⊕ Pc)) (_ : A0Var R → ℝ) : ℂ :=
  if b = {Sum.inl 0} then α else if b = {Sum.inl 1} then β else if b = univ then ζ else 0

theorem pins_rm (b : Finset (Fin 2 ⊕ Pc)) : pins (rm R) b = ∅ :=
  Finset.eq_empty_of_forall_notMem fun u hu => by obtain ⟨p, _, h⟩ := Finset.mem_biUnion.1 hu; exact absurd h (Finset.notMem_empty _)

theorem ne_univ0 {X : Finset (Fin 2 ⊕ Pc)} {i : Fin 2} (h : Sum.inl i ∉ X) : X ≠ univ := fun e => h (by rw [e]; exact mem_univ _)

theorem weight_const (D : ℕ) {α β ζ : ℂ} {X : Finset (Fin 2 ⊕ Pc)} (hX : X ≠ ∅) {v : ℂ}
    (h : ∀ x : A0Var R → ℝ, ∏ c ∈ clusters D (sp R d) X, fn R α β ζ c x = v) : cweight D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β ζ) X = v := by
  unfold cweight
  rw [if_neg hX, pins_rm]
  simp only [h]
  exact gmom_const v

theorem mem_cluster (D : ℕ) {X : Finset (Fin 2 ⊕ Pc)} {p : Fin 2 ⊕ Pc} (hp : p ∈ X) : p ∈ cluster D (sp R d) X p :=
  Finset.mem_filter.2 ⟨hp, Relation.ReflTransGen.refl⟩

/-- a set that contains the piece but not both marks has the weight 0. -/
theorem weight_zero (D : ℕ) {α β ζ : ℂ} {X : Finset (Fin 2 ⊕ Pc)} (h2 : Sum.inr Pc.x ∈ X) (hX : X ≠ univ) :
    cweight D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β ζ) X = 0 := by
  refine weight_const D (Finset.ne_empty_of_mem h2) fun x => ?_
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ h2) ?_
  have hm := mem_cluster (R := R) (d := d) D h2
  unfold fn
  have h1 : ∀ i : Fin 2, cluster D (sp R d) X (Sum.inr Pc.x) ≠ {Sum.inl i} := fun i h => by rw [h] at hm; simp at hm
  have h3 : cluster D (sp R d) X (Sum.inr Pc.x) ≠ univ := fun h => by
    refine hX (Finset.eq_univ_of_forall fun p => ?_)
    have : p ∈ cluster D (sp R d) X (Sum.inr Pc.x) := by rw [h]; exact mem_univ _
    exact (Finset.mem_filter.1 this).1
  rw [if_neg (h1 0), if_neg (h1 1), if_neg h3]

theorem weight_mark (D : ℕ) {α β ζ : ℂ} (i : Fin 2) : cweight D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β ζ) {Sum.inl i} = if i = 0 then α else β := by
  refine weight_const D (Finset.singleton_ne_empty _) fun x => ?_
  have h : clusters D (sp R d) ({Sum.inl i} : Finset (Fin 2 ⊕ Pc)) = {{Sum.inl i}} := by
    unfold clusters
    rw [Finset.image_singleton]
    congr 1
    refine Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
    rw [Finset.singleton_subset_iff]
    exact mem_cluster D (Finset.mem_singleton_self _)
  rw [h, Finset.prod_singleton]
  fin_cases i
  · simp [fn]
  · simp [fn]

theorem not_near (hR : 2 * d + 1 ≤ R) {D : ℕ} (hd : D < d) {i i' : Fin 2} (h : i ≠ i') : ¬ near D (sp R d (Sum.inl i)) (sp R d (Sum.inl i')) := by
  rintro ⟨z, hz, y, hy, hzy⟩
  obtain ⟨h1, h2⟩ := dist_zb hR
  fin_cases i <;> fin_cases i' <;> simp [sp] at hz hy h
  · rw [hz, hy, h1] at hzy; omega
  · rw [hz, hy, h2] at hzy; omega

theorem weight_marks (hR : 2 * d + 1 ≤ R) {D : ℕ} (hd : D < d) {α β ζ : ℂ} :
    cweight D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β ζ) {Sum.inl 0, Sum.inl 1} = α * β := by
  refine weight_const D (Finset.insert_ne_empty _ _) fun x => ?_
  set X : Finset (Fin 2 ⊕ Pc) := {Sum.inl 0, Sum.inl 1} with hX
  have hc : ∀ i : Fin 2, cluster D (sp R d) X (Sum.inl i) = {Sum.inl i} := by
    intro i
    refine Finset.Subset.antisymm (fun p hp => ?_) ?_
    · obtain ⟨hpX, hr⟩ := Finset.mem_filter.1 hp
      rw [Finset.mem_singleton]
      induction hr with
      | refl => rfl
      | tail h1 h2 ih =>
        have hb := ih (Finset.mem_filter.2 ⟨h2.1, h1⟩) h2.1
        rw [hb] at h2
        obtain ⟨-, h3, h4⟩ := h2
        rcases Finset.mem_insert.1 h3 with h5 | h5
        · rw [h5] at h4 ⊢
          by_contra hne
          exact not_near hR hd (fun h => hne (by rw [h])) h4
        · rw [Finset.mem_singleton.1 h5] at h4 ⊢
          by_contra hne
          exact not_near hR hd (fun h => hne (by rw [h])) h4
    · rw [Finset.singleton_subset_iff]
      refine mem_cluster D ?_
      fin_cases i <;> simp [hX]
  have h : clusters D (sp R d) X = {{Sum.inl 0}, {Sum.inl 1}} := by
    unfold clusters
    rw [hX, Finset.image_insert, Finset.image_singleton, ← hX, hc, hc]
  have hne : ({Sum.inl 0} : Finset (Fin 2 ⊕ Pc)) ≠ {Sum.inl 1} := by simp
  rw [h, Finset.prod_pair hne]
  simp [fn]

theorem weight_all (D : ℕ) {α β ζ : ℂ} : cweight D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β ζ) univ = ζ := by
  refine weight_const D (Finset.univ_nonempty.ne_empty) fun x => ?_
  have near_mid : ∀ i : Fin 2, nearIn D (sp R d) univ (Sum.inl i) (Sum.inr Pc.x) := by
    intro i
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    have hself : ∀ z : Cube R, cubeDist1 z z ≤ D := fun z => by unfold cubeDist1; simp
    fin_cases i
    · exact ⟨0, by simp [sp], 0, by simp [sp], hself _⟩
    · exact ⟨zb R d, by simp [sp], zb R d, by simp [sp], hself _⟩
  have hc : ∀ p, cluster D (sp R d) (univ : Finset (Fin 2 ⊕ Pc)) p = univ := by
    intro p
    refine Finset.eq_univ_of_forall fun q => Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    have h1 : ∀ p : Fin 2 ⊕ Pc, Relation.ReflTransGen (nearIn D (sp R d) univ) p (Sum.inr Pc.x) := by
      rintro (i | u)
      · exact Relation.ReflTransGen.single (near_mid i)
      · exact Relation.ReflTransGen.refl
    have h2 : ∀ p : Fin 2 ⊕ Pc, Relation.ReflTransGen (nearIn D (sp R d) univ) (Sum.inr Pc.x) p := by
      rintro (i | u)
      · exact Relation.ReflTransGen.single (nearIn_symm _ D _ _ _ (near_mid i))
      · exact Relation.ReflTransGen.refl
    exact (h1 p).trans (h2 q)
  have h : clusters D (sp R d) (univ : Finset (Fin 2 ⊕ Pc)) = {univ} := by
    unfold clusters
    rw [show cluster D (sp R d) (univ : Finset (Fin 2 ⊕ Pc)) = fun _ => univ from funext hc]
    exact Finset.image_const Finset.univ_nonempty _
  rw [h, Finset.prod_singleton]
  unfold fn
  have h1 : ∀ i : Fin 2, (univ : Finset (Fin 2 ⊕ Pc)) ≠ {Sum.inl i} := fun i e => by
    have : Sum.inr Pc.x ∈ ({Sum.inl i} : Finset (Fin 2 ⊕ Pc)) := by rw [← e]; exact mem_univ _
    simp at this
  rw [if_neg (h1 0), if_neg (h1 1), if_pos rfl]

theorem univU : (univ : Finset (Finset Pc)) = {∅, {Pc.x}} := by
  refine (Finset.eq_univ_of_forall fun s => ?_).symm
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases h : Pc.x ∈ s
  · right
    refine Finset.ext fun p => ?_
    cases p; simp [h]
  · left
    refine Finset.ext fun p => ?_
    cases p; simp [h]

/-- **the cheap gas**: any three numbers `α, β, γ` with a small `γ - αβ` are the three ratios of a gas in ANY class with `μ ≤ 1 ≤ K`, with ONE piece, the form `Q = 1`, any joining distance `D < d` and any size `ε`. -/
theorem tiny_gas (hR : 2 * d + 1 ≤ R) {μ K ν κ₀ η ε : ℝ} (hμ : μ ≤ 1) (hK : 1 ≤ K) (hε : 0 < ε) {D : ℕ} (hd : D < d) (α β γ : ℂ) (c : Fin 2 → ℝ)
    (h0 : ‖α‖ ≤ c 0) (h1 : ‖β‖ ≤ c 1) (h2 : ‖γ - α * β‖ ≤ c 0 * c 1 * (ε * Real.exp (-(κ₀ * (2 + d))))) :
    Good μ K ν κ₀ η ε D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β (γ - α * β)) c (fun _ : Pc => ε * Real.exp (-(κ₀ * (2 + d)))) (fun _ => d) ∧
      (∀ i, (sp R d (Sum.inl i)).card ≤ 1) ∧ (∀ z ∈ sp R d (Sum.inl 0), ∀ y ∈ sp R d (Sum.inl 1), d ≤ dT z y) ∧
      ZB D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β (γ - α * β)) ∅ = 1 ∧ ZB D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β (γ - α * β)) {0} = α ∧
      ZB D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β (γ - α * β)) {1} = β ∧ ZB D (1 : Matrix (A0Var R) (A0Var R) ℝ) (sp R d) (rm R) (fn R α β (γ - α * β)) univ = γ := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    fin_cases i
    · exact (norm_nonneg _).trans h0
    · exact (norm_nonneg _).trans h1
  have ha : 0 ≤ ε * Real.exp (-(κ₀ * (2 + d))) := by positivity
  have hne : (0 : Cube R) ≠ zb R d := fun h => by
    have := dT_zb hR
    rw [← h] at this
    have h3 : dT (0 : Cube R) 0 = 0 := by unfold dT; simp [cd]
    omega
  refine ⟨?_, fun i => ?_, fun z hz y hy => ?_, ?_, ?_, ?_, ?_⟩
  · refine { symm := Matrix.isSymm_one, floor := fun y => ?_, ceil := fun y => ?_, decay := fun u v => ?_, supp_ne := ?_, marks_disj := ?_, rem_sub := fun p => Finset.empty_subset _,
             reads := fun b x x' _ => rfl, meas := fun b => measurable_const, bdd := fun b => ⟨‖fn R α β (γ - α * β) b 0‖, fun x => le_rfl⟩, c_nonneg := hc0, a_nonneg := fun _ => ha,
             price := ?_, graph := ?_, sums := ?_ }
    · rw [Matrix.one_mulVec]
      have : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      nlinarith
    · rw [Matrix.one_mulVec]
    · rw [oneInv, Matrix.one_apply]
      split_ifs with h
      · subst h
        rw [RecB.GenPK110.GTiT125.dVar_self]; simpa using hK
      · rw [abs_zero]; positivity
    · rintro (i | u)
      · fin_cases i <;> simp [sp]
      · simp [sp]
    · intro i i' h
      fin_cases i <;> fin_cases i' <;> simp [sp] at h ⊢
      · exact hne
      · exact hne.symm
    · intro X b _ lam hl _
      rw [pins_rm]
      have h3 : (fun x => ‖fn R α β (γ - α * β) b x‖) = fun _ => ‖fn R α β (γ - α * β) b 0‖ := rfl
      rw [h3, pinMass_const1 _ (by linarith)]
      have h4 : 0 ≤ ∏ p ∈ b, wt c (fun _ : Pc => ε * Real.exp (-(κ₀ * (2 + d)))) p := Finset.prod_nonneg fun p _ => by
        rcases p with i | u
        · exact hc0 i
        · exact ha
      unfold fn at *
      split_ifs with b0 b1 b2
      · subst b0; rw [Finset.prod_singleton]; exact h0
      · subst b1; rw [Finset.prod_singleton]; exact h1
      · subst b2
        rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fintype.prod_unique]
        exact h2
      · rwa [norm_zero]
    · intro x
      refine ⟨{(0, zb R d)}, ?_, fun z hz y hy => ?_⟩
      · rw [Finset.sum_singleton]; exact (dT_zb hR).le
      · have e1 : z = 0 ∨ z = zb R d := by simpa [sp] using hz
        have e2 : y = 0 ∨ y = zb R d := by simpa [sp] using hy
        rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (Or.inl (Finset.mem_singleton_self _))
        · exact Relation.ReflTransGen.single (Or.inr (Finset.mem_singleton_self _))
        · exact Relation.ReflTransGen.refl
    · intro z
      have hcard : (sp R d (Sum.inr Pc.x)).card = 2 := Finset.card_pair hne
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => by positivity).trans (le_of_eq ?_)
      rw [Fintype.sum_unique]
      show ε * Real.exp (-(κ₀ * (2 + d))) * Real.exp (κ₀ * (((sp R d (Sum.inr Pc.x)).card : ℝ) + (d : ℝ))) = ε
      rw [hcard, mul_assoc, ← Real.exp_add]
      push_cast
      rw [neg_add_cancel, Real.exp_zero, mul_one]
  · fin_cases i <;> simp [sp]
  · have e1 : z = 0 := by simpa [sp] using hz
    have e2 : y = zb R d := by simpa [sp] using hy
    rw [e1, e2, dT_zb hR]
  · unfold ZB
    rw [univU, Finset.sum_pair (Finset.singleton_ne_empty _).symm]
    have e1 : (∅ : Finset (Fin 2)).disjSum (∅ : Finset Pc) = ∅ := by
      ext p; rcases p with i | ⟨⟩
      · fin_cases i <;> simp
      · simp
    have e2 : (∅ : Finset (Fin 2)).disjSum ({Pc.x} : Finset Pc) = {Sum.inr Pc.x} := by
      ext p; rcases p with i | ⟨⟩
      · fin_cases i <;> simp
      · simp
    rw [e1, e2, weight_zero D (Finset.mem_singleton_self _) (ne_univ0 (i := 0) (by simp)), add_zero]
    unfold cweight; rw [if_pos rfl]
  · unfold ZB
    rw [univU, Finset.sum_pair (Finset.singleton_ne_empty _).symm]
    have e1 : ({0} : Finset (Fin 2)).disjSum (∅ : Finset Pc) = {Sum.inl 0} := by
      ext p; rcases p with i | ⟨⟩
      · fin_cases i <;> simp
      · simp
    have e2 : ({0} : Finset (Fin 2)).disjSum ({Pc.x} : Finset Pc) = {Sum.inl 0, Sum.inr Pc.x} := by
      ext p; rcases p with i | ⟨⟩
      · fin_cases i <;> simp
      · simp
    rw [e1, e2, weight_zero D (X := {Sum.inl 0, Sum.inr Pc.x}) (by simp) (ne_univ0 (i := 1) (by simp)), add_zero, weight_mark]
    simp
  · unfold ZB
    rw [univU, Finset.sum_pair (Finset.singleton_ne_empty _).symm]
    have e1 : ({1} : Finset (Fin 2)).disjSum (∅ : Finset Pc) = {Sum.inl 1} := by
      ext p; rcases p with i | ⟨⟩
      · fin_cases i <;> simp
      · simp
    have e2 : ({1} : Finset (Fin 2)).disjSum ({Pc.x} : Finset Pc) = {Sum.inl 1, Sum.inr Pc.x} := by
      ext p; rcases p with i | ⟨⟩
      · fin_cases i <;> simp
      · simp
    rw [e1, e2, weight_zero D (X := {Sum.inl 1, Sum.inr Pc.x}) (by simp) (ne_univ0 (i := 0) (by simp)), add_zero, weight_mark]
    simp
  · unfold ZB
    rw [univU, Finset.sum_pair (Finset.singleton_ne_empty _).symm]
    have e1 : (univ : Finset (Fin 2)).disjSum (∅ : Finset Pc) = {Sum.inl 0, Sum.inl 1} := by
      ext p; rcases p with i | ⟨⟩
      · fin_cases i <;> simp
      · simp
    have e2 : (univ : Finset (Fin 2)).disjSum ({Pc.x} : Finset Pc) = univ := by
      ext p; rcases p with i | ⟨⟩
      · fin_cases i <;> simp
      · simp
    rw [e1, e2, weight_marks hR hd, weight_all]
    ring

end tiny
/-! ## 2. Theorem A as a statement -/

/-- the covariances of the lattice model decay with the rate `m` per cube of side `δ₀`, uniformly in the lattice spacing: `ShipMain.UniformLatticeGap` with the rate made visible. -/
def RateGap [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ) (m : ℝ) : Prop :=
  ∃ (N₀ : ℕ) (M₀ : ℕ → ℕ) (δm : ℕ → ℕ → ℝ) (C : ℝ), (∀ N n : ℕ, |δm N n| ≤ C / 5 ^ N) ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ F : HiggsIF.Cfg ℤ → ℂ, HiggsIF.IsBBL F → PR31CC.CurvComb F → IsPosTime F →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 0 < q → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], j ∣ M → M₁ ≤ M → M₀ N ≤ M →
        ‖NewLeanGen.torusCov (cf δ₀ ℓ hδ N (δm N (M * 5 ^ N))) (M * 5 ^ N) (NewLeanGen.Theta0 F)
            (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F)‖ ≤ K * Real.exp (-m * ((q : ℝ) * j - 1))

/-- **a uniform decay gives a gas expansion**, in every class with `μ ≤ 1 ≤ K` and `κ₀ ≤ m`, for every joining distance and every size, on the torus of `M³` unit cubes itself (the form `Q = 1`, one piece). -/
theorem gas_of_rate [LamR] {δ₀ : ℝ} {hδ : 0 < δ₀} {ℓ : ℝ} {j : ℕ} {m : ℝ} (h : RateGap δ₀ hδ ℓ j m) {μ K ν κ₀ η ε : ℝ} (hμ : μ ≤ 1) (hK : 1 ≤ K) (hκ : κ₀ ≤ m) (hκ0 : 0 ≤ κ₀) (hε : 0 < ε) (D : ℕ) :
    ShipMain.GasExpansion δ₀ hδ ℓ j μ K ν κ₀ η ε D := by
  obtain ⟨N₀, M₀, δm, C, hC, H⟩ := h
  refine ⟨N₀, M₀, δm, C, hC, fun N hN F hF hCl hPos => ?_⟩
  obtain ⟨KF, hKF, H⟩ := H N hN F hF hCl hPos
  obtain ⟨CF, hCF⟩ := hF.bounded
  let c : Fin 2 → ℝ := fun _ => max (max CF 1) (KF * Real.exp (m + 2 * κ₀) / ε)
  have c1 : CF ≤ max (max CF 1) (KF * Real.exp (m + 2 * κ₀) / ε) := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : 1 ≤ max (max CF 1) (KF * Real.exp (m + 2 * κ₀) / ε) := (le_max_right _ _).trans (le_max_left _ _)
  have c3 : KF * Real.exp (m + 2 * κ₀) / ε ≤ max (max CF 1) (KF * Real.exp (m + 2 * κ₀) / ε) := le_max_right _ _
  refine ⟨c, 1, D, fun q hq => ?_⟩
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hq; omega
  obtain ⟨M₁, HM⟩ := H q hq0
  refine ⟨max M₁ (2 * (q * j) + 1), fun M _ hj hM hM0 => ?_⟩
  have hcov := HM M hj ((le_max_left _ _).trans hM) hM0
  have hR : 2 * (q * j) + 1 ≤ M := (le_max_right _ _).trans hM
  haveI : NeZero (M * 5 ^ N) := ⟨mul_ne_zero (NeZero.ne M) (by positivity)⟩
  have m1 : Measurable fun ω => NewLeanGen.Theta0 F (HiggsIF.per (M * 5 ^ N) ω) := (NewLeanP5.measurable_Theta0_P4 hF.measurable).comp (HiggsBridge.measurable_per_B _)
  have m2 : Measurable fun ω => NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F (HiggsIF.per (M * 5 ^ N) ω) := (NewLeanP5.measurable_tauF_P4 _ hF.measurable).comp (HiggsBridge.measurable_per_B _)
  have b1 : ‖ShipMain.torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (NewLeanGen.Theta0 F)‖ ≤ CF :=
    TorusLib.torusExp_norm_le _ _ _ CF m1 fun ω => by show ‖star (F (HiggsIF.pull NewLeanGen.R0 _))‖ ≤ CF; rw [norm_star]; exact hCF _
  have b2 : ‖ShipMain.torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F)‖ ≤ CF :=
    TorusLib.torusExp_norm_le _ _ _ CF m2 fun ω => hCF _
  have hbound : KF * Real.exp (-m * ((q : ℝ) * j - 1)) ≤ c 0 * c 1 * (ε * Real.exp (-(κ₀ * (2 + (q * j : ℕ))))) := by
    have e1 : KF * Real.exp (m + 2 * κ₀) ≤ c 0 * c 1 * ε := by
      rw [div_le_iff₀ hε] at c3
      refine c3.trans (mul_le_mul_of_nonneg_right ?_ hε.le)
      exact le_mul_of_one_le_left (by linarith [c2]) c2
    have e2 : Real.exp (-m * ((q : ℝ) * j - 1)) ≤ Real.exp (m + 2 * κ₀) * Real.exp (-(κ₀ * (2 + (q * j : ℕ)))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have : 0 ≤ (m - κ₀) * ((q : ℝ) * j) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    calc _ ≤ KF * (Real.exp (m + 2 * κ₀) * Real.exp (-(κ₀ * (2 + (q * j : ℕ))))) := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = KF * Real.exp (m + 2 * κ₀) * Real.exp (-(κ₀ * (2 + (q * j : ℕ)))) := by ring
      _ ≤ c 0 * c 1 * ε * Real.exp (-(κ₀ * (2 + (q * j : ℕ)))) := mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨G, g1, g2, z0, z1, z2, z3⟩ := tiny_gas (R := M) (d := q * j) (ν := ν) (η := η) hR hμ hK hε hq
    (ShipMain.torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (NewLeanGen.Theta0 F))
    (ShipMain.torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F))
    (ShipMain.torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (fun ω => NewLeanGen.Theta0 F ω * NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F ω))
    c (b1.trans c1) (b2.trans c1) (hcov.trans hbound)
  refine ⟨M, inferInstance, Pc, inferInstance, _, _, _, _, _, _, G, g1, fun z hz y hy => (g2 z hz y hy).trans (Nat.le_add_right _ _), ?_, ?_, ?_⟩
  · rw [z0, z1, div_one]
  · rw [z0, z2, div_one]
  · rw [z0, z3, div_one]

/-- the other direction: `ShipMain.uniform_lattice_gap_of_gas_expansion` (same proof) with the rate made visible. -/
theorem rate_of_gas [LamR] {μ K ν κ₀ η : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hκ : 0 < κ₀) (hη : 0 < η) :
    ∃ (D : ℕ) (ε m : ℝ), 0 < ε ∧ 0 < m ∧ ∀ (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ), ShipMain.GasExpansion δ₀ hδ ℓ j μ K ν κ₀ η ε D → RateGap δ₀ hδ ℓ j m := by
  obtain ⟨D, ε, m, A, α, hε, hm, hA, hα, hCE⟩ := ShipGas.cluster_expansion (K := K) hμ hν hκ hη
  refine ⟨D, ε, m, hε, hm, fun δ₀ hδ ℓ j h => ?_⟩
  obtain ⟨N₀, M₀, δm, Cm, hct, hT⟩ := h.out
  refine ⟨N₀, M₀, δm, Cm, hct, ?_⟩
  intro N hN F hF hCl hPos
  obtain ⟨c, v, s, hq⟩ := hT N hN F hF hCl hPos
  set KK : ℝ := (A * Real.exp (α * v) * |c 0|) * (A * Real.exp (α * v) * |c 1|) * Real.exp (m * s) with hKK
  obtain ⟨CF, hCF⟩ := hF.bounded
  set K2 : ℝ := 2 * CF ^ 2 * Real.exp (m * s) with hK2
  refine ⟨max 1 (max KK K2), le_max_left _ _, fun q hq0 => ?_⟩
  by_cases hqs : s < q * j
  swap
  · refine ⟨0, fun M _ _ _ _ => ?_⟩
    refine (NewLeanP5.torusCov_norm_le_P4 _ _ _ _ (NewLeanP5.measurable_Theta0_P4 hF.measurable)
      (NewLeanP5.measurable_tauF_P4 _ hF.measurable) CF (fun ω => ?_) (fun ω => hCF _)).trans ?_
    · show ‖star (F (HiggsIF.pull NewLeanGen.R0 ω))‖ ≤ CF
      rw [norm_star]
      exact hCF _
    · have h1 : ((q : ℝ) * j) ≤ s := by exact_mod_cast not_lt.mp hqs
      have h2 : 1 ≤ Real.exp (m * s) * Real.exp (-m * ((q : ℝ) * j - 1)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc 2 * CF ^ 2 ≤ 2 * CF ^ 2 * (Real.exp (m * s) * Real.exp (-m * ((q : ℝ) * j - 1))) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = K2 * Real.exp (-m * ((q : ℝ) * j - 1)) := by rw [hK2]; ring
        _ ≤ max 1 (max KK K2) * Real.exp (-m * ((q : ℝ) * j - 1)) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  obtain ⟨M₁, hM⟩ := hq q hqs
  refine ⟨M₁, fun M _ hj hM1 hM0 => ?_⟩
  obtain ⟨R, iR, C, iC, Q, supp, rem, φ, a, len, hG, hcard, hdist, e0, e1, e01⟩ := hM M hj hM1 hM0
  have hcov : NewLeanGen.torusCov (cf δ₀ ℓ hδ N (δm N (M * 5 ^ N))) (M * 5 ^ N) (NewLeanGen.Theta0 F)
      (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F) =
        ShipGas.ZB D Q supp rem φ Finset.univ / ShipGas.ZB D Q supp rem φ ∅ -
          ShipGas.ZB D Q supp rem φ {0} / ShipGas.ZB D Q supp rem φ ∅ *
            (ShipGas.ZB D Q supp rem φ {1} / ShipGas.ZB D Q supp rem φ ∅) := by
    rw [← e0, ← e1, ← e01]
    rfl
  rw [hcov]
  refine (hCE R C Q supp rem φ c a len hG (q * j - s) (fun z hz y hy => by have := hdist z hz y hy; omega)).trans ?_
  have hexp : ∀ i, A * Real.exp (α * ((supp (Sum.inl i)).card : ℝ)) * c i ≤ A * Real.exp (α * v) * |c i| := by
    intro i
    have h1 : α * ((supp (Sum.inl i)).card : ℝ) ≤ α * v := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard i) hα
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hA.le) (le_abs_self _) (hG.c_nonneg i) (by positivity)
  have hpos : ∀ i, 0 ≤ A * Real.exp (α * ((supp (Sum.inl i)).card : ℝ)) * c i := fun i =>
    mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le) (hG.c_nonneg i)
  have hd : ((q : ℝ) * j) ≤ ((q * j - s : ℕ) : ℝ) + s := by
    have : q * j ≤ (q * j - s) + s := by omega
    exact_mod_cast this
  have hE : Real.exp (-m * ((q * j - s : ℕ) : ℝ)) ≤ Real.exp (m * s) * Real.exp (-m * ((q : ℝ) * j - 1)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc _ ≤ (A * Real.exp (α * v) * |c 0|) * (A * Real.exp (α * v) * |c 1|) *
        (Real.exp (m * s) * Real.exp (-m * ((q : ℝ) * j - 1))) :=
        mul_le_mul (mul_le_mul (hexp 0) (hexp 1) (hpos 1) (by positivity)) hE (Real.exp_pos _).le (by positivity)
    _ = KK * Real.exp (-m * ((q : ℝ) * j - 1)) := by rw [hKK]; ring
    _ ≤ max 1 (max KK K2) * Real.exp (-m * ((q : ℝ) * j - 1)) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le

/-- **Theorem A as a statement is equivalent to a uniform exponential decay of the covariances**, with a rate that depends on `δ₀` (and on the ratio of the couplings) only. -/
theorem theoremA_iff_rate [LamR] : PaperLean.TheoremA ↔ ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∃ j : ℕ, 0 < j ∧ Even j ∧
    ∃ m : ℝ, 0 < m ∧ ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → RateGap δ₀ hδ ℓ j m := by
  constructor
  · rintro ⟨δbar, h0, h1, H⟩
    refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
    obtain ⟨j, hj, hev, μ, K, ν, κ₀, η, hμ, hν, hκ, hη, hH⟩ := H δ₀ hδ hle
    obtain ⟨D, ε, m, hε, hm, hU⟩ := rate_of_gas (K := K) hμ hν hκ hη
    obtain ⟨ℓmin, hℓ⟩ := hH D ε hε
    exact ⟨j, hj, hev, m, hm, ℓmin, fun ℓ h => hU δ₀ hδ ℓ j (hℓ ℓ h)⟩
  · rintro ⟨δbar, h0, h1, H⟩
    refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
    obtain ⟨j, hj, hev, m, hm, ℓmin, h⟩ := H δ₀ hδ hle
    exact ⟨j, hj, hev, 1, 1, 1, m, 1, one_pos, one_pos, hm, one_pos, fun D ε hε => ⟨ℓmin, fun ℓ hℓ => gas_of_rate (h ℓ hℓ) le_rfl le_rfl le_rfl hm.le hε D⟩⟩

end
end R3

#print axioms R3.tiny_gas
#print axioms R3.gas_of_rate
#print axioms R3.rate_of_gas
#print axioms R3.theoremA_iff_rate
