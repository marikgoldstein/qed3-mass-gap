import ShipBase.B1
import PJ323E.R1_PJ301_v2

/-! PART 1: the frame in which EVERY piece is a factor. Any set of pieces is a configuration, supports may overlap. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
noncomputable section
open scoped Classical Matrix

namespace ShipGas
open NewLeanP5 MeasureTheory RecB.GenPSBP11.GGFrameK2 Finset
open RecB.GenPK80.GTiIface (dVar)
open RecB.GenPSBP3.GGSkel (dInf GGParams)

/-- the four labels of the cubes in T: the site and the three bonds that start there. -/
def lab {R : ℕ} [NeZero R] (T : Finset (Cube R)) : Finset (A0Var R) := univ.filter fun u => own u ∈ T

theorem mem_lab {R : ℕ} [NeZero R] (T : Finset (Cube R)) (u : A0Var R) : u ∈ lab T ↔ own u ∈ T := by
  simp [lab]

theorem lab_nonempty {R : ℕ} [NeZero R] {T : Finset (Cube R)} (h : T.Nonempty) : (lab T).Nonempty := by
  obtain ⟨z, hz⟩ := h
  exact ⟨Sum.inl z, (mem_lab T _).mpr hz⟩

variable {R : ℕ} [NeZero R] {n : ℕ}

/-- weight of a frame piece: a x on the piece x, zero on everything else. -/
def wOf (C : Type) (a : C → ℝ) : (Fin n ⊕ C ⊕ A0Var R ⊕ Empty) ⊕ Empty ⊕ Empty ⊕ A0Var R ⊕ Empty ⊕ Empty → ℝ
  | Sum.inl (Sum.inr (Sum.inl x)) => a x
  | _ => 0

/-- length of a frame piece. -/
def lenF (C : Type) (len : C → ℕ) : (Fin n ⊕ C ⊕ A0Var R ⊕ Empty) ⊕ Empty ⊕ Empty ⊕ A0Var R ⊕ Empty ⊕ Empty → ℕ
  | Sum.inl (Sum.inr (Sum.inl x)) => len x
  | _ => 0

/-- THE FRAME: marks with supports V i, pieces x ∈ C with support S x, weight a x ≥ 0 and length len x. -/
def frF (V : Fin n → Finset (Cube R)) (C : Type) [Fintype C] [DecidableEq C] (S : C → Finset (Cube R)) (a : C → ℝ)
    (len : C → ℕ) (P : GGParams) (H : ℕ) : GGFrameK2 (A0Var R) n where
  F :=
    { G :=
        { base :=
            { d := dVar
              d_symm := RecB.GenPK110.GTiT125.dVar_comm
              d_self := RecB.GenPK110.GTiT125.dVar_self
              Fac := C
              facFin := inferInstance
              facDec := inferInstance
              Core := Empty
              coreFin := inferInstance
              coreDec := inferInstance
              Vr := fun i => lab (V i)
              fsupp := fun x => lab (S x)
              U := ∅
              S := fun e => e.elim
              cellObj := fun e => e.elim
              cell_sub := fun e => e.elim
              keep := fun e => e.elim
              keep_sub := fun e => e.elim
              Om := fun e => e.elim
              Ffun := fun _ _ => 0
              facF := fun _ _ => 0
              Yfun := fun _ _ => 0
              aCore := fun e => e.elim
              mom := fun _ _ => 0 }
          Carr := Empty
          carrFin := inferInstance
          carrDec := inferInstance
          carrSupp := fun e => e.elim
          carrFun := fun e => e.elim
          Tail := Empty
          tailFin := inferInstance
          tailDec := inferInstance
          tailSupp := fun e => e.elim
          tailFun := fun e => e.elim
          tailTree := fun e => e.elim
          Lin := ∅
          linFun := fun _ _ => 0
          Comp := Empty
          compFin := inferInstance
          compDec := inferInstance
          compSupp := fun e => e.elim
          compFun := fun e => e.elim
          Hole := Empty
          holeFin := inferInstance
          holeDec := inferInstance
          holeSupp := fun e => e.elim
          holeFun := fun e => e.elim
          holeCores := fun e => e.elim
          Kc := ∅
          Zs := ∅ }
      carrHat := fun e => e.elim
      tailHat := fun e => e.elim
      tailTS := fun e => e.elim
      tailS := fun e => e.elim
      compHat := fun e => e.elim
      holeHat := fun e => e.elim
      holeTS := fun e => e.elim
      holeS := fun e => e.elim
      holeTH := fun e => e.elim
      holeH := fun e => e.elim
      intE := fun _ => ∅ }
  dI := dInf
  aP := fun Q => wOf C a Q
  wP := fun Q => wOf C a Q * Real.exp (2 * P.mG * ((lenF C len Q : ℕ) : ℝ) + 4 * P.mG * ((H : ℝ) + 1))
  lenP := fun Q => lenF C len Q
  ctx := fun _ => ∅


section facts
variable (V : Fin n → Finset (Cube R)) (C : Type) [Fintype C] [DecidableEq C] (S : C → Finset (Cube R)) (a : C → ℝ)
    (len : C → ℕ) (P : GGParams) (H : ℕ)

/-- the distance of two sets of cubes is that of their labels. -/
theorem disjoint_lab {T T' : Finset (Cube R)} (h : Disjoint T T') : Disjoint (lab T) (lab T') := by
  rw [Finset.disjoint_left] at h ⊢
  intro u hu hu'
  exact h ((mem_lab T u).mp hu) ((mem_lab T' u).mp hu')

/-- PROVED: the metric facts of the frame. -/
theorem frF_metric (hNV : 4 ≤ P.NVar) (hne : ∀ i, (V i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j)) :
    RecB.GenPGG2.MGGeomK2.GeomMetricG (frF V C S a len P H) P := by
  refine ⟨fun i => lab_nonempty (hne i), fun i j hij => disjoint_lab (hdisj i j hij), RecB.GenPK110.GTiT125.dVar_triangle,
    fun μ hμ u => RecB.GenPK110.GTiT125.sum_exp_dVar_le hμ P.NVar hNV u, fun u => ?_, fun u v => ?_, fun u v => ?_, fun u => ?_,
    fun x y z => ?_⟩
  · have := RecB.GenPK110.GTiT125.card_dVar_ball_le P.D₀ P.NVar hNV u
    show ((univ.filter fun v => dVar u v ≤ P.D₀).card : ℝ) ≤ (P.NVar : ℝ) * (2 * (P.D₀ : ℝ) + 1) ^ 3
    exact_mod_cast this
  · exact RecB.GenPK80.GTiIface.dT_le_cubeDist1 _ _
  · exact NewLeanP5.dT_comm_P6 (own u) (own v)
  · exact RecB.GenPK80.GTiIface.dT_self (own u)
  · show NewLeanP5.dT (own x) (own z) ≤ NewLeanP5.dT (own x) (own y) + NewLeanP5.dT (own y) (own z)
    refine Finset.sup_le fun i _ => ?_
    exact (RecB.GenPK12.SpLettersV3b.cd_triangle _ (own y i) _).trans
      (Nat.add_le_add (RecB.GenPMH2.TreeClause.cd_le_dT _ _ i) (RecB.GenPMH2.TreeClause.cd_le_dT _ _ i))

/-- PROVED: the geometry of the frame, from a connecting graph for every support. -/
theorem frF_geom (hNV : 4 ≤ P.NVar) (hne : ∀ i, (V i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hS : ∀ x, (S x).Nonempty)
    (hconn : ∀ x, ∃ E : Finset (A0Var R × A0Var R), ∑ e ∈ E, dInf e.1 e.2 ≤ len x ∧ ∀ u ∈ lab (S x), ∀ v ∈ lab (S x),
      Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) u v) :
    RecB.GenPGG2.HoleTreeK2.GeomG_dIa (frF V C S a len P H) P (fun _ => ∅) := by
  refine ⟨frF_metric V C S a len P H hNV hne hdisj, ?_, ?_, ?_, ?_⟩
  · rintro ((i | x | v | e) | (e | e | v | e | e)) hQ
    · exact absurd trivial hQ
    · exact ⟨lab_nonempty (hS x), hconn x⟩
    · refine ⟨⟨v, Finset.mem_singleton_self v⟩, ∅, le_of_eq (Finset.sum_empty), fun u hu w hw => ?_⟩
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · refine ⟨⟨v, Finset.mem_singleton_self v⟩, ∅, le_of_eq (Finset.sum_empty), fun u hu w hw => ?_⟩
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
    · exact e.elim
    · exact e.elim
  · rintro (Q | (e | e | v | e | e)) hQ
    · exact absurd hQ (fun h => h)
    · exact e.elim
    · exact e.elim
    · rfl
    · exact e.elim
    · exact e.elim
  · rintro (Q | (e | e | v | e | e)) hQ
    · exact absurd hQ (fun h => h)
    · exact e.elim
    · exact e.elim
    · refine ⟨fun u hu w hw => ?_, fun e he => absurd he (Finset.notMem_empty e), Nat.zero_le _⟩
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
    · exact e.elim
    · exact e.elim
  · exact fun e => e.elim

/-- PROVED: no hole pieces, so the covering condition is empty. -/
theorem frF_cover : RecB.GenPBJS1.LeafDIaC.CoreCoverG (frF V C S a len P H) (fun _ => ∅) := fun _ h => Empty.elim h

/-- PROVED: the ball count at the gap. -/
theorem frF_ball (L : PJ78S.SplitLet) (hNV : 4 ≤ P.NVar) : PJ78S.BallS (frF V C S a len P H) P L := by
  intro u
  have := RecB.GenPK110.GTiT125.card_dVar_ball_le L.Dc P.NVar hNV u
  unfold PJ78S.VDc
  exact_mod_cast this

/-- PROVED: the weights at a join relation with hop bound H. -/
theorem frF_weights (ha : ∀ x, 0 ≤ a x) {Dc : ℕ} (Jp : PJ113J.JoinP (frF V C S a len P H) Dc) (hH : Jp.H = H) :
    PJ113J.WeightsJ (frF V C S a len P H) Jp P := by
  intro Q _
  rw [hH]
  refine ⟨?_, le_rfl⟩
  rcases Q with (i | x | v | e) | (e | e | v | e | e)
  · exact le_rfl
  · exact ha x
  · exact le_rfl
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · exact le_rfl
  · exact e.elim
  · exact e.elim

/-- PROVED: a configuration of the frame is any set of marks with any set of pieces. -/
theorem frF_valid (c : (frF V C S a len P H).F.G.ConfigG) :
    (frF V C S a len P H).ValidK2 c ↔ c = ((c.1.1, c.1.2.1, ∅, ∅), ∅, ∅, ∅, ∅, ∅) := by
  constructor
  · intro hv
    obtain ⟨⟨B, s1, s2, Γ⟩, s3, s4, s5, s6, s7⟩ := c
    have h2 : s2 = ∅ := Finset.subset_empty.1 hv.1.1.2.2.1
    have h1 : Γ = ∅ := Finset.ext (fun x => (show Empty from x).elim)
    have h3 : s3 = ∅ := Finset.ext (fun x => (show Empty from x).elim)
    have h4 : s4 = ∅ := Finset.ext (fun x => (show Empty from x).elim)
    have h5 : s5 = ∅ := Finset.subset_empty.1 hv.1.2.1
    have h6 : s6 = ∅ := Finset.ext (fun x => (show Empty from x).elim)
    have h7 : s7 = ∅ := Finset.ext (fun x => (show Empty from x).elim)
    subst h1 h2 h3 h4 h5 h6 h7
    rfl
  · intro h
    rw [h]
    refine ⟨⟨⟨fun Y₁ hY₁ => (Finset.notMem_empty _ hY₁).elim, fun F _ Y hY => (Finset.notMem_empty _ hY).elim,
      Finset.empty_subset _, Finset.disjoint_empty_left _⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩, ?_⟩
    intro Q hQ
    exact absurd hQ (by simp [RecB.Def.K112StepZeroG.GasFrameG.newPieces])

omit [NeZero R] [Fintype C] [DecidableEq C] in
/-- membership in an image, for any decision of equality. -/
theorem mem_img {α β : Type} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β inst f s ↔ ∃ x ∈ s, f x = b := @Finset.mem_image α β inst f s b

omit [NeZero R] [Fintype C] [DecidableEq C] in
/-- membership in a union, for any decision of equality. -/
theorem mem_un {β : Type} {inst : DecidableEq β} {s u : Finset β} {b : β} :
    b ∈ @Union.union (Finset β) (@Finset.instUnion β inst) s u ↔ b ∈ s ∨ b ∈ u := @Finset.mem_union β inst s u b

/-- PROVED: the pieces of the configuration (marks B, pieces Γ). -/
theorem frF_mem (B : Finset (Fin n)) (Γ : Finset C) (A : (frF V C S a len P H).F.G.PieceG) :
    A ∈ (frF V C S a len P H).F.G.piecesG ((B, Γ, ∅, ∅), ∅, ∅, ∅, ∅, ∅) ↔
      (∃ i ∈ B, (Sum.inl (Sum.inl i) : (frF V C S a len P H).F.G.PieceG) = A) ∨
        ∃ x ∈ Γ, (Sum.inl (Sum.inr (Sum.inl x)) : (frF V C S a len P H).F.G.PieceG) = A := by
  unfold RecB.Def.K112StepZeroG.GasFrameG.piecesG RecB.Def.K112StepZeroG.GasFrameG.newPieces RecB.GenPK80.GTiIface.GasFrame.pieces
  constructor
  · intro h
    rcases mem_un.mp h with h | h
    · obtain ⟨A', hA', rfl⟩ := mem_img.mp h
      rcases mem_un.mp hA' with h1 | h1
      · rcases mem_un.mp h1 with h2 | h2
        · rcases mem_un.mp h2 with h3 | h3
          · obtain ⟨i, hi, rfl⟩ := mem_img.mp h3
            exact Or.inl ⟨i, hi, rfl⟩
          · obtain ⟨x, hx, rfl⟩ := mem_img.mp h3
            exact Or.inr ⟨x, hx, rfl⟩
        · obtain ⟨v, hv, -⟩ := mem_img.mp h2
          exact absurd hv (Finset.notMem_empty v)
      · obtain ⟨e, -, -⟩ := mem_img.mp h1
        exact Empty.elim e
    · rcases mem_un.mp h with h | h
      · rcases mem_un.mp h with h | h
        · rcases mem_un.mp h with h | h
          · rcases mem_un.mp h with h | h
            · obtain ⟨e, -, -⟩ := mem_img.mp h
              exact Empty.elim e
            · obtain ⟨e, -, -⟩ := mem_img.mp h
              exact Empty.elim e
          · obtain ⟨v, hv, -⟩ := mem_img.mp h
            exact absurd hv (Finset.notMem_empty v)
        · obtain ⟨e, -, -⟩ := mem_img.mp h
          exact Empty.elim e
      · obtain ⟨e, -, -⟩ := mem_img.mp h
        exact Empty.elim e
  · rintro (⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact mem_un.mpr (Or.inl (mem_img.mpr ⟨Sum.inl i, mem_un.mpr (Or.inl (mem_un.mpr (Or.inl
        (mem_un.mpr (Or.inl (mem_img.mpr ⟨i, hi, rfl⟩)))))), rfl⟩))
    · exact mem_un.mpr (Or.inl (mem_img.mpr ⟨Sum.inr (Sum.inl x), mem_un.mpr (Or.inl (mem_un.mpr (Or.inl
        (mem_un.mpr (Or.inr (mem_img.mpr ⟨x, hx, rfl⟩)))))), rfl⟩))

end facts

/-! ## PART 2: the basic cluster bound (namespace PRF1P) at a Gaussian without renormalization steps -/

/-- the partition formula for two marks. -/
theorem partSum_two (f : Finset (Fin 2) → ℂ) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin 2)), (-1) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℂ) *
      ∏ B ∈ π.parts, f B = f Finset.univ - f {0} * f {1} := by
  have hu : (Finset.univ : Finset (Fin 2)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty]
    exact Finset.univ_nonempty.ne_empty
  let p1 : Finpartition (Finset.univ : Finset (Fin 2)) := Finpartition.indiscrete hu
  let p2 : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  have h1 : p1.parts = {Finset.univ} := rfl
  have h2 : p2.parts = {{0}, {1}} := by
    ext s
    constructor
    · intro hs
      obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.mp hs
      fin_cases a <;> simp
    · intro hs
      rw [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · exact Finpartition.mem_bot_iff.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by simp
  have hne : p1 ≠ p2 := by
    intro h
    have hh : p1.parts.card = p2.parts.card := by rw [h]
    rw [h1, h2, Finset.card_singleton, Finset.card_pair h01] at hh
    omega
  have hall : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) = {p1, p2} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : ∃ s ∈ π.parts, (0 : Fin 2) ∈ s ∧ (1 : Fin 2) ∈ s
    · left
      obtain ⟨s, hs, h0, h1'⟩ := h
      have hsu : s = Finset.univ := by
        ext a
        fin_cases a <;> simp [h0, h1']
      subst hsu
      refine Finpartition.ext ?_
      rw [h1]
      ext r
      rw [Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hne'
        have hd := π.disjoint hr hs hne'
        obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hr
        exact (Finset.disjoint_left.mp hd ha) (Finset.mem_univ a)
      · rintro rfl
        exact hs
    · right
      refine Finpartition.ext ?_
      rw [h2]
      have hx : ∀ s ∈ π.parts, s = {0} ∨ s = {1} := by
        intro s hs
        obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hs
        by_cases h0 : (0 : Fin 2) ∈ s
        · left
          have h1' : (1 : Fin 2) ∉ s := fun hh => h ⟨s, hs, h0, hh⟩
          ext b
          fin_cases b <;> simp [h0, h1']
        · right
          have h1' : (1 : Fin 2) ∈ s := by
            fin_cases a
            · exact absurd ha h0
            · exact ha
          ext b
          fin_cases b <;> simp [h0, h1']
      have hmem : ∀ a : Fin 2, ({a} : Finset (Fin 2)) ∈ π.parts := by
        intro a
        obtain ⟨s, hs, ha⟩ := π.exists_mem (Finset.mem_univ a)
        rcases hx s hs with rfl | rfl
        · have : a = 0 := Finset.mem_singleton.mp ha
          subst this; exact hs
        · have : a = 1 := Finset.mem_singleton.mp ha
          subst this; exact hs
      ext s
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hx s
      · rintro (rfl | rfl)
        · exact hmem 0
        · exact hmem 1
  rw [hall, Finset.sum_pair hne, h1, h2, Finset.card_singleton, Finset.card_pair h01, Finset.prod_singleton,
    Finset.prod_pair h01]
  norm_num
  ring

/-- the only tree on two points is the edge. -/
theorem treeSum_two_le (w : Fin 2 → Fin 2 → ℝ) (hw : 0 ≤ w 0 1) : RecB.GenP1663.BprimeT.treeSum w ≤ w 0 1 := by
  unfold RecB.GenP1663.BprimeT.treeSum
  have hsub : (Finset.univ.filter fun T : SimpleGraph (Fin 2) => T.IsTree) ⊆ {⊤} := by
    intro T hT
    rw [Finset.mem_singleton]
    have hT' : T.IsTree := (Finset.mem_filter.mp hT).2
    have h01 : T.Adj 0 1 := by
      by_contra h
      have hb : T = ⊥ := by
        have h10 : ¬T.Adj 1 0 := fun hh => h hh.symm
        ext a b
        fin_cases a <;> fin_cases b <;> simp [h, h10]
      have hr := hT'.connected.preconnected 0 1
      rw [hb] at hr
      exact absurd (SimpleGraph.reachable_bot.mp hr) (by simp)
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h01, h01.symm]
  have hval : ∀ T : SimpleGraph (Fin 2), T = ⊤ →
      (∏ a : Fin 2, ∏ b : Fin 2, if a < b ∧ T.Adj a b then w a b else 1) = w 0 1 := by
    intro T hT
    have h01 : T.Adj 0 1 := by rw [hT]; simp
    simp [Fin.prod_univ_two, h01]
  calc _ ≤ ∑ T ∈ ({⊤} : Finset (SimpleGraph (Fin 2))), ∏ a : Fin 2, ∏ b : Fin 2, if a < b ∧ T.Adj a b then w a b else 1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun T hT _ => ?_
        rw [Finset.mem_singleton] at hT
        rw [hval T hT]
        exact hw
    _ = w 0 1 := by rw [Finset.sum_singleton]; exact hval _ rfl


section datum

/-- equality of pieces is decided classically, as in the exactness lemmas of the library. -/
local instance (priority := 100000) pieceDec {R : ℕ} [NeZero R] {n : ℕ} (G : GGFrameK2 (A0Var R) n) : DecidableEq G.F.G.PieceG :=
  fun a b => Classical.propDecidable (a = b)

/-- the cubes met by a set of labels, with all their labels. -/
def sat {R : ℕ} [NeZero R] (T : Finset (A0Var R)) : Finset (A0Var R) := univ.filter fun v => ∃ u ∈ T, own u = own v

theorem sub_sat {R : ℕ} [NeZero R] (T : Finset (A0Var R)) : T ⊆ sat T := fun u hu => by
  simp only [sat, mem_filter, mem_univ, true_and]
  exact ⟨u, hu, rfl⟩

/-- the four letters that are free: the floor letter δ, the volume letter a, the rate nu, and the bound on constants. -/
structure Let where
  δ : ℝ
  a : ℝ
  nu : ℝ
  Cg : ℝ

/-- the data of the basic cluster bound for the Gaussian of the form Q with the local functions γ and pinned labels pin: no step of the
    renormalization group (nJ = 0), one-point histories. -/
def datum (G : GGFrameK2 (A0Var R) n) {Dc : ℕ} (Jp : PJ113J.JoinP G Dc) (Q : Matrix (A0Var R) (A0Var R) ℝ)
    (pin : G.F.G.PieceG → Finset (A0Var R)) (γ : Finset G.F.G.PieceG → (A0Var R → ℝ) → ℂ) (l : Let) :
    PRF1P.DataA (A0Var R) (Cube R) G.F.G.PieceG Empty Unit 0 where
  M := Q
  join := Jp.J
  H := pin
  Wp := fun p => sat (G.F.G.psuppG p)
  Wq := fun p => sat (G.F.G.psuppG p)
  pos := own
  dT := fun s s' => (RecB.GenPK80.GTiIface.cubeDist1 s s' : ℝ)
  Xf := fun _ => 0
  rowsM := ∅
  rowsX := fun _ => ∅
  νp := fun _ => Measure.dirac ()
  gam := fun c _ x => γ c x
  Mj := fun j => j.elim0
  Λj := fun j => j.elim0
  own := fun j => j.elim0
  dV := fun j => j.elim0
  sc := fun j => j.elim0
  δ₀ := l.δ
  a := l.a
  nu := l.nu
  M₁ := 1.557e7
  Kp := 2 / l.δ ^ 2 * Real.exp (3 * l.nu)
  Nvar := 4
  alpha := 1
  cg := 1
  Cg := 1
  cM := 1
  Lb := 5
  ωref := fun _ => ()
  admH := Set.univ
  Pdisc := Set.univ
  sZ := 1 / 2
  kapV := fun _ => 1
  thetaV := 1
  δ5 := 1
  cbg := 1
  κCT := 1
  Cgen := l.Cg
  δA := 1
  theta2p := 1
  thetaWp := 1
  cH := 1
  clip := fun x => x
  NV := 1
  pinv := fun _ _ => 0

/-- the same letters without any lattice: every number computed from the letters is read off here. -/
def star (l : Let) : PRF1P.DataA Unit Unit Unit Empty Unit 0 where
  M := 0
  join := fun _ _ => True
  H := fun _ => ∅
  Wp := fun _ => ∅
  Wq := fun _ => ∅
  pos := fun _ => ()
  dT := fun _ _ => 0
  Xf := fun _ => 0
  rowsM := ∅
  rowsX := fun _ => ∅
  νp := fun _ => Measure.dirac ()
  gam := fun _ _ _ => 0
  Mj := fun j => j.elim0
  Λj := fun j => j.elim0
  own := fun j => j.elim0
  dV := fun j => j.elim0
  sc := fun j => j.elim0
  δ₀ := l.δ
  a := l.a
  nu := l.nu
  M₁ := 1.557e7
  Kp := 2 / l.δ ^ 2 * Real.exp (3 * l.nu)
  Nvar := 4
  alpha := 1
  cg := 1
  Cg := 1
  cM := 1
  Lb := 5
  ωref := fun _ => ()
  admH := Set.univ
  Pdisc := Set.univ
  sZ := 1 / 2
  kapV := fun _ => 1
  thetaV := 1
  δ5 := 1
  cbg := 1
  κCT := 1
  Cgen := l.Cg
  δA := 1
  theta2p := 1
  thetaWp := 1
  cH := 1
  clip := fun x => x
  NV := 1
  pinv := fun _ _ => 0

/-- the conditions on the letters. -/
structure Let.OK (l : Let) (μ K ν₀ : ℝ) (Dc : ℕ) : Prop where
  δpos : 0 < l.δ
  δle : l.δ ≤ (10 : ℝ) ^ (-(399 : ℤ))
  apos : 0 < l.a
  ale : l.a ≤ 2e-6
  nupos : 0 < l.nu
  nule : l.nu ≤ l.δ ^ 2 / (6 * 7.70e4)
  floor : l.δ ^ 2 ≤ μ
  bound : K ≤ 2 / l.δ ^ 2
  rate : l.nu ≤ ν₀
  Cgpos : 0 < l.Cg
  gen : (star l).K₁p ≤ l.Cg ∧ (star l).Ckp ≤ l.Cg ∧ (star l).Ginv ≤ l.Cg ∧ (star l).CM ≤ l.Cg
  gen2 : (star l).FK2p ≤ l.Cg
  sens : l.nu ≤ (10 : ℝ) ^ (-(800 : ℤ)) * (star l).κs ^ 2
  sep : (star l).Dsep ≤ Dc

variable (G : GGFrameK2 (A0Var R) n) {Dc : ℕ} (Jp : PJ113J.JoinP G Dc) (Q : Matrix (A0Var R) (A0Var R) ℝ)
    (pin : G.F.G.PieceG → Finset (A0Var R)) (γ : Finset G.F.G.PieceG → (A0Var R → ℝ) → ℂ) (l : Let)

/-- labels of joined-or-not pieces: if two labels of the saturated supports are at distance ≤ Dc the pieces are joined. -/
theorem joined_of_near (hd : ∀ u v, G.F.G.base.d u v = dVar u v) {p q : G.F.G.PieceG} {u v : A0Var R}
    (hu : u ∈ sat (G.F.G.psuppG p)) (hv : v ∈ sat (G.F.G.psuppG q))
    (h : RecB.GenPK80.GTiIface.cubeDist1 (own u) (own v) ≤ Dc) : Jp.J p q := by
  simp only [sat, mem_filter, mem_univ, true_and] at hu hv
  obtain ⟨u', hu', eu⟩ := hu
  obtain ⟨v', hv', ev⟩ := hv
  apply Jp.ofDc
  unfold RecB.Def.K112StepZeroG.GasFrameG.JoinedG RecB.GenPK80.GTiIface.setDist
  have hne : (G.F.G.psuppG p ×ˢ G.F.G.psuppG q).Nonempty := ⟨(u', v'), Finset.mem_product.mpr ⟨hu', hv'⟩⟩
  rw [dif_pos hne]
  refine (Finset.inf'_le (b := (u', v')) (fun p => G.F.G.base.d p.1 p.2) (Finset.mem_product.mpr ⟨hu', hv'⟩)).trans ?_
  show G.F.G.base.d u' v' ≤ Dc
  rw [hd]
  show RecB.GenPK80.GTiIface.cubeDist1 (own u') (own v') ≤ Dc
  rw [eu, ev]
  exact h

theorem rtg_symm {α : Type} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih

/-- pieces of different clusters are not joined. -/
theorem not_joined {X : Finset G.F.G.PieceG} {c c' : Finset G.F.G.PieceG} (hc : c ∈ (datum G Jp Q pin γ l).comp X)
    (hc' : c' ∈ (datum G Jp Q pin γ l).comp X) (hne : c ≠ c') {p q : G.F.G.PieceG} (hp : p ∈ c) (hq : q ∈ c') : ¬ Jp.J p q := by
  intro hJ
  unfold PRF1P.DataA.comp at hc hc'
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hc'
  unfold PRF1P.DataA.compOf at hp hq
  obtain ⟨hpX, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqX, hqr⟩ := Finset.mem_filter.mp hq
  apply hne
  have hs : ∀ a b, (datum G Jp Q pin γ l).joinIn X a b → (datum G Jp Q pin γ l).joinIn X b a :=
    fun a b h => ⟨h.2.1, h.1, Jp.symm a b h.2.2⟩
  have h1 : Relation.ReflTransGen ((datum G Jp Q pin γ l).joinIn X) p0 q0 :=
    (hpr.tail ⟨hpX, hqX, hJ⟩).trans (rtg_symm hs hqr)
  unfold PRF1P.DataA.compOf
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, (rtg_symm hs h1).trans h⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, h1.trans h⟩

/-- PROVED: the conditions of the basic cluster bound hold for the Gaussian without renormalization steps. -/
theorem datum_conds (hd : ∀ u v, G.F.G.base.d u v = dVar u v) (hne : ∀ p, (G.F.G.psuppG p).Nonempty)
    {μ K ν₀ : ℝ} (hl : l.OK μ K ν₀ Dc)
    (hsymm : Q.IsSymm) (hpos : Q.PosDef) (hceil : ∀ y : A0Var R → ℝ, y ⬝ᵥ y ≤ y ⬝ᵥ (Q⁻¹ *ᵥ y))
    (hfloor : ∀ y : A0Var R → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y))
    (hdec : ∀ u v, |Q⁻¹ u v| ≤ K * Real.exp (-ν₀ * (dVar u v : ℝ)))
    (hpin : ∀ p, pin p ⊆ sat (G.F.G.psuppG p))
    (hloc : ∀ c (x x' : A0Var R → ℝ), (∀ u ∈ (datum G Jp Q pin γ l).Oc c, x u = x' u) → γ c x = γ c x')
    (hmeas : ∀ c, Measurable (γ c)) (hbdd : ∀ c, ∃ B : ℝ, ∀ x, ‖γ c x‖ ≤ B) :
    (datum G Jp Q pin γ l).Conds where
  M_symm := hsymm
  M_posdef := hpos
  M₁_val := rfl
  H1 := by
    intro y
    refine le_trans ?_ (hceil y)
    have hy : 0 ≤ y ⬝ᵥ y := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have : (1 / (datum G Jp Q pin γ l).M₁ : ℝ) ≤ 1 := by
      show (1 / 1.557e7 : ℝ) ≤ 1
      norm_num
    nlinarith
  decay := by
    intro u v
    refine (hdec u v).trans ?_
    have h0 : (0 : ℝ) ≤ (dVar u v : ℝ) := Nat.cast_nonneg _
    have h2 : 0 < 2 / l.δ ^ 2 := div_pos two_pos (pow_pos hl.δpos 2)
    show K * Real.exp (-ν₀ * (dVar u v : ℝ)) ≤ 2 / l.δ ^ 2 * Real.exp (3 * l.nu) * Real.exp (-l.nu * (dVar u v : ℝ))
    have e1 : Real.exp (-ν₀ * (dVar u v : ℝ)) ≤ Real.exp (-l.nu * (dVar u v : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [hl.rate])
    have e2 : 1 ≤ Real.exp (3 * l.nu) := Real.one_le_exp (by linarith [hl.nupos])
    calc K * Real.exp (-ν₀ * (dVar u v : ℝ)) ≤ 2 / l.δ ^ 2 * Real.exp (-ν₀ * (dVar u v : ℝ)) :=
          mul_le_mul_of_nonneg_right hl.bound (Real.exp_pos _).le
      _ ≤ 2 / l.δ ^ 2 * Real.exp (-l.nu * (dVar u v : ℝ)) := mul_le_mul_of_nonneg_left e1 h2.le
      _ ≤ 2 / l.δ ^ 2 * Real.exp (3 * l.nu) * Real.exp (-l.nu * (dVar u v : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h2.le e2) (Real.exp_pos _).le
  Kp_def := rfl
  Nvar_cube := by
    intro s
    have h := RecB.GenPK110.GTiT125.card_own_fiber_le s
    have h' : (((univ.filter fun u : A0Var R => own u = s).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h
    refine le_trans (le_of_eq ?_) h'
    congr 2
    ext u
    simp only [Finset.mem_filter]
    rfl
  Nvar_range := by
    show (1 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4
    norm_num
  dT_symm := fun s s' => by
    show (RecB.GenPK80.GTiIface.cubeDist1 s s' : ℝ) = (RecB.GenPK80.GTiIface.cubeDist1 s' s : ℝ)
    rw [RecB.GenPK110.GTiT125.cubeDist1_comm]
  dT_nonneg := fun s s' => Nat.cast_nonneg _
  dT_self := fun s => by
    show (RecB.GenPK80.GTiIface.cubeDist1 s s : ℝ) = 0
    rw [RecB.GenPK110.GTiT125.cubeDist1_self]
    exact Nat.cast_zero
  dT_sum := fun s μ' hμ' => RecB.GenPK110.GTiT125.sum_exp_cubeDist1_le_smu hμ' s
  δ₀_range := ⟨hl.δpos, hl.δle⟩
  a_range := ⟨hl.apos, hl.ale⟩
  nu_range := ⟨hl.nupos, hl.nule⟩
  join_symm := Jp.symm
  H_sub_W := hpin
  Wp_sub_Wq := fun _ => Finset.Subset.refl _
  atoms_disj := by
    intro X c hc c' hc' hcc'
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp hu'
    refine not_joined G Jp Q pin γ l hc hc' hcc' hp hq (joined_of_near G Jp hd hpu hqu ?_)
    rw [RecB.GenPK110.GTiT125.cubeDist1_self]
    exact Nat.zero_le _
  atoms_ne := by
    intro X c hc
    unfold PRF1P.DataA.comp at hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨u, hu⟩ := hne p
    exact ⟨u, Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩, sub_sat _ hu⟩⟩
  cube_var := fun s => ⟨Sum.inl s, rfl⟩
  atoms_sep := by
    intro X c hc c' hc' hcc' u hu v hv
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp hv
    have h1 : ¬ RecB.GenPK80.GTiIface.cubeDist1 (own u) (own v) ≤ Dc := fun h =>
      not_joined G Jp Q pin γ l hc hc' hcc' hp hq (joined_of_near G Jp hd hpu hqu h)
    have h2 : ((Dc : ℕ) : ℝ) < (RecB.GenPK80.GTiIface.cubeDist1 (own u) (own v) : ℝ) := by
      exact_mod_cast not_le.mp h1
    exact lt_of_le_of_lt hl.sep h2
  X_supp := fun c u v h => absurd rfl h
  X_psd := fun c => Matrix.PosSemidef.zero
  X_norm := by
    intro c y
    show y ⬝ᵥ ((0 : Matrix (A0Var R) (A0Var R) ℝ) *ᵥ y) ≤ (12 + l.δ ^ 2) * (y ⬝ᵥ y)
    rw [Matrix.zero_mulVec, dotProduct_zero]
    refine mul_nonneg (by positivity) ?_
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  gam_local := fun c _ x x' h => hloc c x x' h
  gam_meas := fun c => (hmeas c).comp measurable_snd
  gam_bdd_hist := fun c _ => hbdd c
  ν_prob := fun _ => Measure.dirac.isProbabilityMeasure
  gam_hist_local := fun _ _ _ _ _ => rfl
  own_clique := fun j => j.elim0
  Mj_local := fun j => j.elim0
  Mj_meas := fun j => j.elim0
  M_rows := by
    intro y
    have h0 : 0 ≤ y ⬝ᵥ y := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    show l.δ ^ 2 * (y ⬝ᵥ y) + ∑ r ∈ (∅ : Finset (A0Var R → ℝ)), (r ⬝ᵥ y) ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y)
    rw [Finset.sum_empty, add_zero]
    exact (mul_le_mul_of_nonneg_right hl.floor h0).trans (hfloor y)
  X_rows := fun c => (Finset.sum_empty).symm
  rowsX_sub := fun _ => Finset.Subset.refl _
  rowsX_disj := fun _ _ _ _ _ _ => Finset.disjoint_empty_left _
  X2' := fun j => j.elim0
  Mj_symm := fun j => j.elim0
  X1c := fun j => j.elim0
  cM_ge := le_rfl
  kernel_letters := ⟨one_pos, one_pos, one_pos, one_pos, rfl⟩
  dV_symm := fun j => j.elim0
  dV_tri := fun j => j.elim0
  dV_sum := fun j => j.elim0
  dV_self := fun j => j.elim0
  NV_ge := le_rfl
  E_dist := fun _ _ _ _ _ _ j => j.elim0
  E_card := fun j => j.elim0
  sc_pos := fun j => j.elim0
  sc_inj := fun j => j.elim0
  floorA10 := fun j => j.elim0
  Mj_ceil := fun j => j.elim0
  ωref_adm := ⟨0, Set.mem_univ _, Set.mem_univ _⟩
  adm_ref := fun _ _ _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  gam_off := fun _ _ _ _ _ h => absurd ⟨Set.mem_univ _, Set.mem_univ _⟩ h
  Mj_clip := fun j => j.elim0
  Mj_clip_win := fun _ => ⟨0, Set.mem_univ _, fun j => j.elim0⟩
  clip_coord := ⟨fun _ t => t, fun _ => rfl, fun _ _ => rfl⟩
  fP_win := fun x => ⟨x, Set.mem_univ _, fun _ _ => rfl⟩
  gam_offH := fun _ _ _ _ _ h => absurd (Set.mem_univ _) h
  AdmProd := fun _ _ _ _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  pinv_local := fun _ _ _ _ _ _ => rfl
  pinv_meas := fun _ => measurable_const
  sZ_val := rfl
  kapV_pos := fun _ => one_pos
  W_sat := by
    intro X c hc u hu v hv
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
    refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
    have hpu' : u ∈ sat (G.F.G.psuppG p) := hpu
    show v ∈ sat (G.F.G.psuppG p)
    simp only [sat, mem_filter, mem_univ, true_and] at hpu' ⊢
    obtain ⟨w, hw, e⟩ := hpu'
    exact ⟨w, hw, e.trans hv.symm⟩
  Pdisc_cube := fun _ _ _ _ => Set.mem_univ _
  sens := hl.sens
  Cgen_ge := hl.gen
  Cgen_FK2 := hl.gen2
  letters_pos := ⟨one_pos, one_pos, one_pos, one_pos, hl.Cgpos, one_pos⟩
  letters_posE := ⟨one_pos, one_pos, one_pos⟩


/-- the pinned mass of a non-negative function: its integral against the Gaussian density of covariance λ·Q⁻¹ on the labels
    of W, the labels of H fixed at 0. -/
def pinMass (Q : Matrix (A0Var R) (A0Var R) ℝ) (W H : Finset (A0Var R)) (lam : ℝ) (f : (A0Var R → ℝ) → ℝ) : ℝ :=
  PRF1P.pexp W H (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix W W ℝ)) f

/-- the Gaussian moment of a function with the labels of H fixed at 0. -/
def gmom (Q : Matrix (A0Var R) (A0Var R) ℝ) (H : Finset (A0Var R)) (f : (A0Var R → ℝ) → ℂ) : ℂ :=
  ((∫ x : A0Var R → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (Q *ᵥ x))) : ℝ) : ℂ)⁻¹ *
    ∫ x : (↥(univ \ H) → ℝ), (Real.exp (-(1 / 2) * (x ⬝ᵥ (Q.submatrix Subtype.val Subtype.val *ᵥ x))) : ℂ) *
      f (PRF1P.ext (univ \ H) x)

theorem sig_one (c : Finset G.F.G.PieceG) (ω : G.F.G.PieceG → Unit) (x : A0Var R → ℝ) :
    (datum G Jp Q pin γ l).sig c ω x = 1 := by
  unfold PRF1P.DataA.sig
  exact Fin.prod_univ_zero _

theorem ginC_eq (c : Finset G.F.G.PieceG) (ω : G.F.G.PieceG → Unit) (x : A0Var R → ℝ) :
    (datum G Jp Q pin γ l).ginC c ω x = γ c x := by
  have h0 : (datum G Jp Q pin γ l).lamc ω c = fun _ => 0 := by
    funext y
    unfold PRF1P.DataA.lamc
    rw [sig_one, Real.log_one]
  have h1 : (datum G Jp Q pin γ l).ginR c ω x = 1 := by
    unfold PRF1P.DataA.ginR PRF1P.TUBE.gin
    rw [h0]
    have : ∀ Y : Finset (Cube R), PRF1P.TUBE.mobY (datum G Jp Q pin γ l).pos (fun _ => (0 : ℝ)) Y x = 0 := by
      intro Y
      unfold PRF1P.TUBE.mobY
      simp
    simp [this]
  unfold PRF1P.DataA.ginC
  rw [h1, Complex.ofReal_one, mul_one]
  rfl

theorem pinsAt_ext (W H : Finset (A0Var R)) (x : ↥(W \ H) → ℝ) :
    PRF1P.DataA.pinsAt H (fun _ => 0) (PRF1P.ext (W \ H) x) = PRF1P.ext (W \ H) x := by
  funext u
  unfold PRF1P.DataA.pinsAt PRF1P.ext
  by_cases hu : u ∈ H
  · rw [if_pos hu, dif_neg (fun h => (Finset.mem_sdiff.mp h).2 hu)]
  · rw [if_neg hu]

theorem PsiX_eq (X c : Finset G.F.G.PieceG) (ω : G.F.G.PieceG → Unit) :
    (datum G Jp Q pin γ l).ΨX X c ω = pinMass Q ((datum G Jp Q pin γ l).Wcq c) ((datum G Jp Q pin γ l).Hc c)
      ((datum G Jp Q pin γ l).lam2X X) (fun x => ‖γ c x‖) := by
  unfold PRF1P.DataA.ΨX pinMass PRF1P.pexp
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show _ = _
  have e1 : (datum G Jp Q pin γ l).Xf c = 0 := rfl
  have e2 : (datum G Jp Q pin γ l).pinv ω = fun _ => 0 := rfl
  simp only [e1, e2, Matrix.zero_mulVec, dotProduct_zero, mul_zero, Real.exp_zero, one_mul, ginC_eq, pinsAt_ext]
  rfl

theorem datum_act : (datum G Jp Q pin γ l).ActConds := by
  refine ⟨fun c lam _ _ => ?_⟩
  haveI : ∀ p, IsProbabilityMeasure ((datum G Jp Q pin γ l).νp p) := fun _ => Measure.dirac.isProbabilityMeasure
  haveI : IsProbabilityMeasure (datum G Jp Q pin γ l).νH := by
    unfold PRF1P.DataA.νH
    infer_instance
  have e : (fun ω => (datum G Jp Q pin γ l).PsiL lam c fun x => ‖(datum G Jp Q pin γ l).ginC c ω
      (PRF1P.DataA.pinsAt ((datum G Jp Q pin γ l).Hc c) ((datum G Jp Q pin γ l).pinv ω) x)‖) =
      fun _ => (datum G Jp Q pin γ l).PsiL lam c fun x => ‖γ c (PRF1P.DataA.pinsAt ((datum G Jp Q pin γ l).Hc c) (fun _ => 0) x)‖ := by
    funext ω
    simp only [ginC_eq]
    rfl
  rw [e]
  exact integrable_const (μ := (datum G Jp Q pin γ l).νH) _

theorem datum_pres : (datum G Jp Q pin γ l).PresConds (fun j => j.elim0) where
  add := fun _ _ _ j => j.elim0
  supp := fun _ _ _ j => j.elim0
  E_sub := fun _ _ _ j => j.elim0
  disj := fun _ _ _ _ _ _ j => j.elim0
  dist := fun _ _ _ _ _ _ j => j.elim0
  card := fun j => j.elim0

/-- the volume letter pays for the exponents of the basic cluster bound. -/
def Let.Vol (l : Let) : Prop :=
  l.a / 2 * (star l).θ₀ ^ 6 + (star l).εh / 2 + 3.1 * ((star l).κbar * (star l).θ₀ ^ 4) ≤ l.a / 2

/-- **THE CLUSTER BOUND** for a Gaussian with local functions, from the basic cluster bound: the truncated moment of a set X of pieces. -/
theorem rho_le (hC : (datum G Jp Q pin γ l).Conds) (hV : l.Vol) (price : Finset G.F.G.PieceG → ℝ)
    (X : Finset G.F.G.PieceG) (hX : X.Nonempty)
    (hprice : ∀ c ∈ (datum G Jp Q pin γ l).comp X, ∀ lam : ℝ, 1 ≤ lam → lam ≤ (star l).lamTop →
      pinMass Q ((datum G Jp Q pin γ l).Wcq c) ((datum G Jp Q pin γ l).Hc c) lam (fun x => ‖γ c x‖) ≤ price c) :
    ‖(datum G Jp Q pin γ l).rho X‖ ≤
      (∏ c ∈ (datum G Jp Q pin γ l).comp X, Real.exp (l.a / 2 * (((datum G Jp Q pin γ l).Wcq c).card : ℝ)) * price c) *
        (datum G Jp Q pin γ l).treeSum ((datum G Jp Q pin γ l).comp X) := by
  classical
  letI : LinearOrder G.F.G.PieceG := LinearOrder.lift' (Fintype.equivFin G.F.G.PieceG) (Equiv.injective _)
  set Dt := datum G Jp Q pin γ l with hDt
  obtain ⟨h1, h2, h3⟩ := Dt.prime_final_pres hC (datum_act G Jp Q pin γ l) (fun j => j.elim0) _ (datum_pres G Jp Q pin γ l)
  haveI : ∀ p, IsProbabilityMeasure (Dt.νp p) := fun _ => Measure.dirac.isProbabilityMeasure
  haveI : IsProbabilityMeasure Dt.νH := by
    unfold PRF1P.DataA.νH
    infer_instance
  obtain ⟨-, hk1, hhML⟩ := h3 X
  have hlam := Dt.lam_range hC X
  -- the price of one cluster
  have hone : ∀ c ∈ Dt.comp X, 0 ≤ ∫ ω, Dt.ΨX X c ω ∂Dt.νH ∧ ∫ ω, Dt.ΨX X c ω ∂Dt.νH ≤ price c := by
    intro c hc
    have e : (fun ω => Dt.ΨX X c ω) = fun _ => pinMass Q (Dt.Wcq c) (Dt.Hc c) (Dt.lam2X X) (fun x => ‖γ c x‖) := by
      funext ω
      exact PsiX_eq G Jp Q pin γ l X c ω
    have e' : ∫ ω, Dt.ΨX X c ω ∂Dt.νH = pinMass Q (Dt.Wcq c) (Dt.Hc c) (Dt.lam2X X) (fun x => ‖γ c x‖) := by
      rw [e, integral_const]
      simp
    refine ⟨?_, ?_⟩
    · exact integral_nonneg fun ω => Dt.ΨX_nonneg_P1AS8 X c ω
    · rw [e']
      exact hprice c hc _ (hlam.1.trans hlam.2.1) hlam.2.2
  -- the exponent of one cluster
  have hexp : ∀ c ∈ Dt.comp X, Dt.hML X c + Dt.εh / 2 * ((Dt.Wcq c).card : ℝ) + 3.1 * Dt.κ₁X X * ((Dt.Wcq c).card : ℝ) ≤
      l.a / 2 * ((Dt.Wcq c).card : ℝ) := by
    intro c hc
    have h0 : (0 : ℝ) ≤ ((Dt.Wcq c).card : ℝ) := Nat.cast_nonneg _
    have hW : Dt.Wc c = Dt.Wcq c := rfl
    have a1 := hhML c hc
    rw [hW] at a1
    have a2 : 3.1 * Dt.κ₁X X * ((Dt.Wcq c).card : ℝ) ≤ 3.1 * (Dt.κbar * Dt.θ₀ ^ 4) * ((Dt.Wcq c).card : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 (by norm_num)) h0
    have a3 : (l.a / 2 * Dt.θ₀ ^ 6 + Dt.εh / 2 + 3.1 * (Dt.κbar * Dt.θ₀ ^ 4)) * ((Dt.Wcq c).card : ℝ) ≤
        l.a / 2 * ((Dt.Wcq c).card : ℝ) := mul_le_mul_of_nonneg_right hV h0
    have a4 : Dt.a = l.a := rfl
    rw [a4] at a1
    linarith
  have hfac : ∀ c ∈ Dt.comp X, Real.exp (Dt.hML X c + Dt.εh / 2 * ((Dt.Wcq c).card : ℝ)) * Dt.ccX X c ≤
      Real.exp (l.a / 2 * ((Dt.Wcq c).card : ℝ)) * price c := by
    intro c hc
    unfold PRF1P.DataA.ccX
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (hexp c hc)) (hone c hc).2 (hone c hc).1 (Real.exp_pos _).le
  have hfac0 : ∀ c ∈ Dt.comp X, 0 ≤ Real.exp (Dt.hML X c + Dt.εh / 2 * ((Dt.Wcq c).card : ℝ)) * Dt.ccX X c := by
    intro c hc
    unfold PRF1P.DataA.ccX
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hone c hc).1)
  have hT0 := Dt.treeSum_nonneg hC (Dt.comp X)
  by_cases hcard : 2 ≤ (Dt.comp X).card
  · refine (h1 X hcard).trans (mul_le_mul_of_nonneg_right ?_ hT0)
    exact Finset.prod_le_prod₀ hfac0 hfac
  · have hne : (Dt.comp X).Nonempty := by
      unfold PRF1P.DataA.comp
      exact hX.image _
    have hc1 : (Dt.comp X).card = 1 := by
      have := Finset.card_pos.mpr hne
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
    have hcm : c ∈ Dt.comp X := by rw [hc]; exact Finset.mem_singleton_self c
    have hs := h2 X c hc
    rw [hc, PRF1P.DataA.treeSum_single_PJ2, mul_one, Finset.prod_singleton]
    refine hs.trans ?_
    unfold PRF1P.DataA.ccX
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hone c hcm).2 (hone c hcm).1 (Real.exp_pos _).le
    have b1 := hexp c hcm
    have b2 : 0 ≤ Dt.hML X c := by
      unfold PRF1P.DataA.hML
      positivity
    have b3 : 0 ≤ Dt.εh / 2 * ((Dt.Wcq c).card : ℝ) := by
      have : 0 < Dt.εh := Real.exp_pos _
      positivity
    linarith


/-! ## PART 4: the sum over sets of pieces is the partition function of the polymer gas -/

/-- the moment table of the frame: the Gaussian moment of a set of pieces. -/
def Mom : PJ113J.MomA G := fun K _ => (datum G Jp Q pin γ l).m ((datum G Jp Q pin γ l).comp K)

theorem comp_same (Mo : PJ113J.MomA G) (S : Finset G.F.G.PieceG) :
    (CNS26F.datumJ_CNS26 G Jp Mo).comp S = (datum G Jp Q pin γ l).comp S := by
  unfold PJ65G.FrameG.comp PRF1P.DataA.comp
  have : (CNS26F.datumJ_CNS26 G Jp Mo).compOf S = (datum G Jp Q pin γ l).compOf S := by
    funext p
    ext q
    unfold PJ65G.FrameG.compOf PRF1P.DataA.compOf
    simp only [Finset.mem_filter]
    rfl
  rw [this]

theorem mom_local {𝔠 : Finset G.F.G.PieceG} (h𝔠 : 𝔠 ∈ (CNS26F.datumJ_CNS26 G Jp (Mom G Jp Q pin γ l)).K)
    {B : Finset (Finset G.F.G.PieceG)} (hB : B ⊆ (datum G Jp Q pin γ l).comp 𝔠) :
    (CNS26F.datumJ_CNS26 G Jp (Mom G Jp Q pin γ l)).m B = (datum G Jp Q pin γ l).m B := by
  have h := (CNS26F.A2J_proved_CNS26 G Jp (Mom G Jp Q pin γ l) 𝔠 h𝔠 B
    (by rw [comp_same G Jp Q pin γ l]; exact hB)).2
  rw [comp_same G Jp Q pin γ l] at h
  show (datum G Jp Q pin γ l).m ((datum G Jp Q pin γ l).comp (B.biUnion id)) = _
  rw [h]

theorem cumOf_congr {ι : Type} (m m' : Finset ι → ℂ) (I : Finset ι) (h : ∀ B ⊆ I, m B = m' B) :
    PolymerGas.cumOf m I = PolymerGas.cumOf m' I := by
  unfold PolymerGas.cumOf
  refine Finset.sum_congr rfl fun PP hPP => ?_
  congr 1
  refine Finset.prod_congr rfl fun P hP => h P ?_
  exact (PolymerGas.mem_setParts.mp hPP).subset hP

/-- the truncated moment of the frame is that of the basic cluster bound. -/
theorem rhoAJ_eq (X : G.PolyK2) :
    PJ113J.rhoAJ G Jp (Mom G Jp Q pin γ l) X = (datum G Jp Q pin γ l).rho (G.F.G.piecesG X.1) := by
  rw [← CNS26F.rho_piecesJ_CNS26]
  unfold PJ65G.FrameG.rho PRF1P.DataA.rho
  rw [comp_same G Jp Q pin γ l]
  refine cumOf_congr _ _ _ fun B hB => mom_local G Jp Q pin γ l ?_ hB
  exact (CNS26F.mem_K_iff_CNS26 G Jp _ _).mpr ⟨X.1, X.2.1, rfl⟩

theorem m_empty : (datum G Jp Q pin γ l).m ∅ = 1 := by
  unfold PRF1P.DataA.m
  rw [if_pos rfl]

/-- **EXACTNESS**: the coefficient of the marks B in the gas is the sum of the moments of the configurations with marks B. -/
theorem ZBJ_eq (B : Finset (Fin n)) :
    PJ113J.ZBJ G Jp (Mom G Jp Q pin γ l) B =
      ∑ 𝔠 ∈ (CNS26F.datumJ_CNS26 G Jp (Mom G Jp Q pin γ l)).K with
        (CNS26F.datumJ_CNS26 G Jp (Mom G Jp Q pin γ l)).Ic 𝔠 = B, (datum G Jp Q pin γ l).m ((datum G Jp Q pin γ l).comp 𝔠) := by
  set Mo := Mom G Jp Q pin γ l with hMo
  set Fd := CNS26F.datumJ_CNS26 G Jp Mo with hFd
  have hsymm := CNS26F.joinSymmJ_CNS26 G Jp Mo
  have hdisj := CNS26F.disjIJ_CNS26 G Jp Mo
  have hA2 := CNS26F.A2J_proved_CNS26 G Jp Mo
  have hA3 := CNS26F.A3J_of_cell_CNS26 G Jp Mo (CNS26F.cellJ_of_sub_CNS26 G Jp G.F.G.base.cell_sub)
  have hm0 : Fd.m ∅ = 1 := by
    show (datum G Jp Q pin γ l).m ((datum G Jp Q pin γ l).comp ((∅ : Finset (Finset G.F.G.PieceG)).biUnion id)) = 1
    rw [Finset.biUnion_empty]
    have : (datum G Jp Q pin γ l).comp ∅ = ∅ := Finset.image_empty _
    rw [this]
    exact m_empty G Jp Q pin γ l
  -- the generating function
  have h1 : ∀ t : Fin n → ℂ, ∑ 𝔠 ∈ Fd.K, PRF2MP.tPow t (Fd.Ic 𝔠) * Fd.m (Fd.comp 𝔠) = Fd.Zgas t := by
    intro t
    have e1 : ∀ 𝔠 ∈ Fd.K, PRF2MP.tPow t (Fd.Ic 𝔠) * Fd.m (Fd.comp 𝔠) = ∑ π ∈ PolymerGas.setParts (Fd.comp 𝔠),
        ∏ B ∈ π, PRF2MP.tPow t (Fd.Ic (B.biUnion id)) * Fd.rho (B.biUnion id) := by
      intro 𝔠 h𝔠
      have hpart := Fd.step_comp_part hsymm 𝔠
      have hu : (Fd.comp 𝔠).biUnion id = 𝔠 := by
        ext p
        rw [Finset.mem_biUnion]
        exact ⟨fun ⟨c, hc, hpc⟩ => hpart.subset hc hpc, fun hp => hpart.exists_mem hp⟩
      rw [PolymerGas.moment_cumulant Fd.m hm0 (Fd.comp 𝔠), Finset.mul_sum]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hT := Fd.step_tPow hsymm hdisj h𝔠 (Finset.Subset.refl _) hπ t
      rw [hu] at hT
      rw [hT, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun B hB => ?_
      unfold PJ65G.FrameG.rho
      rw [(hA2 𝔠 h𝔠 B ((PolymerGas.mem_setParts.mp hπ).subset hB)).2]
    rw [Finset.sum_congr rfl e1]
    exact Fd.step_bij hsymm (CNS26F.RtSymmJ_CNS26 G Jp Mo) (CNS26F.reflJ_CNS26 G Jp Mo) (CNS26F.RtFreeJ_CNS26 G Jp Mo) hA2 hA3
      (fun X => PRF2MP.tPow t (Fd.Ic X) * Fd.rho X)
  have h2 : (fun B => PJ65G.ZgCoefG_PJ65 Fd B) = fun B => ∑ 𝔠 ∈ Fd.K with Fd.Ic 𝔠 = B, Fd.m (Fd.comp 𝔠) := by
    refine PRF2MP.PJ5.multilin_coeff_eq_PJ5 _ _ fun t => ?_
    have e2 := PJ65G.zgas_multilin_G65 Fd (CNS26F.reflJ_CNS26 G Jp Mo) hdisj hA3 t
    have e3 : ∑ 𝔠 ∈ Fd.K, PRF2MP.tPow t (Fd.Ic 𝔠) * Fd.m (Fd.comp 𝔠) =
        ∑ B : Finset (Fin n), (∏ i ∈ B, t i) * ∑ 𝔠 ∈ Fd.K with Fd.Ic 𝔠 = B, Fd.m (Fd.comp 𝔠) := by
      rw [← Finset.sum_fiberwise Fd.K Fd.Ic]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun 𝔠 h𝔠 => ?_
      rw [(Finset.mem_filter.mp h𝔠).2]
      rfl
    rw [← e3, h1 t]
    exact e2.symm
  rw [← CNS26F.zgcoef_datumJ_CNS26 G Jp Mo B]
  have h3 := congrFun h2 B
  refine h3.trans (Finset.sum_congr rfl fun 𝔠 h𝔠 => ?_)
  rw [comp_same G Jp Q pin γ l Mo]
  exact mom_local G Jp Q pin γ l (Finset.mem_filter.mp h𝔠).1 (Finset.Subset.refl _)


/-! ## PART 5: the plain model. Pieces are marks i or elements x of C, supports are sets of cubes, a cluster is a connected
    component for the relation «distance at most D» -/

variable {C : Type}

/-- two sets of cubes have distance at most D. -/
def near (D : ℕ) (T T' : Finset (Cube R)) : Prop := ∃ z ∈ T, ∃ y ∈ T', RecB.GenPK80.GTiIface.cubeDist1 z y ≤ D

/-- two pieces of X whose supports have distance at most D. -/
def nearIn (D : ℕ) (supp : Fin n ⊕ C → Finset (Cube R)) (X : Finset (Fin n ⊕ C)) (p q : Fin n ⊕ C) : Prop :=
  p ∈ X ∧ q ∈ X ∧ near D (supp p) (supp q)

/-- the cluster of the piece p in the set X: all pieces of X reached from p by steps of length at most D. -/
def cluster (D : ℕ) (supp : Fin n ⊕ C → Finset (Cube R)) (X : Finset (Fin n ⊕ C)) (p : Fin n ⊕ C) : Finset (Fin n ⊕ C) :=
  X.filter fun q => Relation.ReflTransGen (nearIn D supp X) p q

/-- the clusters of a set of pieces. -/
def clusters (D : ℕ) (supp : Fin n ⊕ C → Finset (Cube R)) (X : Finset (Fin n ⊕ C)) : Finset (Finset (Fin n ⊕ C)) :=
  X.image (cluster D supp X)

/-- all labels of the cubes of a set of pieces. -/
def region (supp : Fin n ⊕ C → Finset (Cube R)) (c : Finset (Fin n ⊕ C)) : Finset (A0Var R) := lab (c.biUnion supp)

/-- the labels removed by the pieces of a set. -/
def pins (rem : Fin n ⊕ C → Finset (A0Var R)) (c : Finset (Fin n ⊕ C)) : Finset (A0Var R) := c.biUnion rem

/-- the weight of a set of pieces: the Gaussian moment of the product of the functions of its clusters. -/
def cweight (D : ℕ) (Q : Matrix (A0Var R) (A0Var R) ℝ) (supp : Fin n ⊕ C → Finset (Cube R))
    (rem : Fin n ⊕ C → Finset (A0Var R)) (φ : Finset (Fin n ⊕ C) → (A0Var R → ℝ) → ℂ) (X : Finset (Fin n ⊕ C)) : ℂ :=
  if X = ∅ then 1 else gmom Q (pins rem X) fun x => ∏ c ∈ clusters D supp X, φ c x

/-- Z_B: the sum of the weights of all sets of pieces whose marks are exactly B. -/
def ZB [Fintype C] (D : ℕ) (Q : Matrix (A0Var R) (A0Var R) ℝ) (supp : Fin n ⊕ C → Finset (Cube R))
    (rem : Fin n ⊕ C → Finset (A0Var R)) (φ : Finset (Fin n ⊕ C) → (A0Var R → ℝ) → ℂ) (B : Finset (Fin n)) : ℂ :=
  ∑ Γ : Finset C, cweight D Q supp rem φ (B.disjSum Γ)

section plain
variable [Fintype C] (supp : Fin n ⊕ C → Finset (Cube R)) (rem : Fin n ⊕ C → Finset (A0Var R))
    (φ : Finset (Fin n ⊕ C) → (A0Var R → ℝ) → ℂ) (a : C → ℝ) (len : C → ℕ) (P : GGParams) (D : ℕ)

/-- the frame of the plain model. -/
abbrev frP : GGFrameK2 (A0Var R) n := frF (fun i => supp (Sum.inl i)) C (fun x => supp (Sum.inr x)) a len P D

/-- a plain piece as a piece of the frame. -/
def up : Fin n ⊕ C → (frP supp a len P D).F.G.PieceG
  | Sum.inl i => Sum.inl (Sum.inl i)
  | Sum.inr x => Sum.inl (Sum.inr (Sum.inl x))

theorem up_inj : Function.Injective (up supp a len P D) := by
  rintro (i | x) (i' | x') h
  · have := Sum.inl.inj (Sum.inl.inj h)
    rw [this]
  · exact absurd (Sum.inl.inj h) (by simp)
  · exact absurd (Sum.inl.inj h) (by simp)
  · have := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))
    rw [this]

theorem psupp_up (p : Fin n ⊕ C) : (frP supp a len P D).F.G.psuppG (up supp a len P D p) = lab (supp p) := by
  rcases p with i | x <;> rfl

/-- the pieces of X as pieces of the frame. -/
def upS (X : Finset (Fin n ⊕ C)) : Finset (frP supp a len P D).F.G.PieceG := X.image (up supp a len P D)

/-- the plain pieces inside a set of pieces of the frame. -/
def down (c : Finset (frP supp a len P D).F.G.PieceG) : Finset (Fin n ⊕ C) := univ.filter fun p => up supp a len P D p ∈ c

theorem down_upS (X : Finset (Fin n ⊕ C)) : down supp a len P D (upS supp a len P D X) = X := by
  ext p
  simp only [down, upS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨q, hq, e⟩ => up_inj supp a len P D e ▸ hq, fun h => ⟨p, h, rfl⟩⟩

theorem upS_inj : Function.Injective (upS supp a len P D) := fun X Y h => by
  rw [← down_upS supp a len P D X, h, down_upS]

/-- the joins of the plain model: distance at most D. -/
abbrev JpP : PJ113J.JoinP (frP supp a len P D) D := PJ113J.JoinP.ofDcJoin (frP supp a len P D) D

theorem join_up (hne : ∀ p, (supp p).Nonempty) (p q : Fin n ⊕ C) :
    (JpP supp a len P D).J (up supp a len P D p) (up supp a len P D q) ↔ near D (supp p) (supp q) := by
  show RecB.GenPK80.GTiIface.setDist dVar ((frP supp a len P D).F.G.psuppG (up supp a len P D p))
    ((frP supp a len P D).F.G.psuppG (up supp a len P D q)) ≤ D ↔ _
  rw [psupp_up, psupp_up]
  unfold RecB.GenPK80.GTiIface.setDist
  have hN : (lab (supp p) ×ˢ lab (supp q)).Nonempty := (lab_nonempty (hne p)).product (lab_nonempty (hne q))
  rw [dif_pos hN]
  constructor
  · intro h
    obtain ⟨w, hw, e⟩ := Finset.exists_mem_eq_inf' hN fun p : A0Var R × A0Var R => dVar p.1 p.2
    rw [e] at h
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hw
    exact ⟨own w.1, (mem_lab _ _).mp h1, own w.2, (mem_lab _ _).mp h2, h⟩
  · rintro ⟨z, hz, y, hy, h⟩
    refine (Finset.inf'_le (b := ((Sum.inl z : A0Var R), (Sum.inl y : A0Var R))) (fun p : A0Var R × A0Var R => dVar p.1 p.2)
      (Finset.mem_product.mpr ⟨(mem_lab _ _).mpr hz, (mem_lab _ _).mpr hy⟩)).trans h

/-- the function table of the frame. -/
def φF (c : Finset (frP supp a len P D).F.G.PieceG) (x : A0Var R → ℝ) : ℂ := φ (down supp a len P D c) x

/-- the removed labels of the frame. -/
def remF : (frP supp a len P D).F.G.PieceG → Finset (A0Var R)
  | Sum.inl (Sum.inl i) => rem (Sum.inl i)
  | Sum.inl (Sum.inr (Sum.inl x)) => rem (Sum.inr x)
  | _ => ∅

theorem remF_up (p : Fin n ⊕ C) : remF supp rem a len P D (up supp a len P D p) = rem p := by
  rcases p with i | x <;> rfl

/-- the datum of the plain model. -/
abbrev dP (Q : Matrix (A0Var R) (A0Var R) ℝ) (l : Let) :=
  datum (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l

theorem compOf_up (hne : ∀ p, (supp p).Nonempty) (l : Let) (X : Finset (Fin n ⊕ C)) (p : Fin n ⊕ C) (hp : p ∈ X) :
    (dP supp rem φ a len P D Q l).compOf (upS supp a len P D X) (up supp a len P D p) =
      upS supp a len P D (cluster D supp X p) := by
  have h1 : ∀ q, Relation.ReflTransGen (nearIn D supp X) p q →
      Relation.ReflTransGen ((dP supp rem φ a len P D Q l).joinIn (upS supp a len P D X)) (up supp a len P D p) (up supp a len P D q) := by
    intro q h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ⟨Finset.mem_image_of_mem _ hbc.1, Finset.mem_image_of_mem _ hbc.2.1, ?_⟩
      exact (join_up supp a len P D hne _ _).mpr hbc.2.2
  have h2 : ∀ A, Relation.ReflTransGen ((dP supp rem φ a len P D Q l).joinIn (upS supp a len P D X)) (up supp a len P D p) A →
      ∃ q ∈ X, A = up supp a len P D q ∧ Relation.ReflTransGen (nearIn D supp X) p q := by
    intro A h
    induction h with
    | refl => exact ⟨p, hp, rfl, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      obtain ⟨q, hq, rfl, hr⟩ := ih
      obtain ⟨-, hc, hJ⟩ := hbc
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hc
      exact ⟨q', hq', rfl, hr.tail ⟨hq, hq', (join_up supp a len P D hne _ _).mp hJ⟩⟩
  ext A
  unfold PRF1P.DataA.compOf upS cluster
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨q, hq, rfl, hr⟩ := h2 A h
    exact ⟨q, ⟨hq, hr⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hr⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, h1 q hr⟩

/-- the clusters of the plain model are the components of the datum. -/
theorem comp_up (hne : ∀ p, (supp p).Nonempty) (l : Let) (X : Finset (Fin n ⊕ C)) :
    (dP supp rem φ a len P D Q l).comp (upS supp a len P D X) = (clusters D supp X).image (upS supp a len P D) := by
  unfold PRF1P.DataA.comp clusters
  rw [Finset.image_image]
  conv_lhs => rw [show upS supp a len P D X = X.image (up supp a len P D) from rfl, Finset.image_image]
  refine Finset.image_congr fun p hp => ?_
  exact compOf_up Q supp rem φ a len P D hne l X p hp

theorem Wcq_up (l : Let) (c : Finset (Fin n ⊕ C)) :
    (dP supp rem φ a len P D Q l).Wcq (upS supp a len P D c) = region supp c := by
  unfold PRF1P.DataA.Wcq region
  ext u
  simp only [Finset.mem_biUnion, mem_lab, upS, Finset.mem_image]
  constructor
  · rintro ⟨A, ⟨p, hp, rfl⟩, hu⟩
    have hu' : u ∈ sat ((frP supp a len P D).F.G.psuppG (up supp a len P D p)) := hu
    rw [psupp_up] at hu'
    simp only [sat, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    obtain ⟨w, hw, e⟩ := hu'
    exact ⟨p, hp, e ▸ (mem_lab _ _).mp hw⟩
  · rintro ⟨p, hp, hu⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    show u ∈ sat ((frP supp a len P D).F.G.psuppG (up supp a len P D p))
    rw [psupp_up]
    exact sub_sat _ ((mem_lab _ _).mpr hu)

theorem Hc_up (l : Let) (c : Finset (Fin n ⊕ C)) :
    (dP supp rem φ a len P D Q l).Hc (upS supp a len P D c) = pins rem c := by
  unfold PRF1P.DataA.Hc pins
  ext u
  simp only [Finset.mem_biUnion, upS, Finset.mem_image]
  constructor
  · rintro ⟨A, ⟨p, hp, rfl⟩, hu⟩
    exact ⟨p, hp, by rw [← remF_up supp rem a len P D p]; exact hu⟩
  · rintro ⟨p, hp, hu⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by show u ∈ remF supp rem a len P D (up supp a len P D p); rw [remF_up]; exact hu⟩


theorem clusters_union (X : Finset (Fin n ⊕ C)) : (clusters D supp X).biUnion id = X := by
  ext p
  simp only [clusters, Finset.mem_biUnion, Finset.mem_image, id]
  constructor
  · rintro ⟨c, ⟨q, _, rfl⟩, hp⟩
    exact (Finset.mem_filter.mp hp).1
  · intro hp
    exact ⟨_, ⟨p, hp, rfl⟩, Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩⟩

omit [Fintype C] in
theorem mGXi_gen (G : GGFrameK2 (A0Var R) n) {Dc : ℕ} (Jp : PJ113J.JoinP G Dc) (Q : Matrix (A0Var R) (A0Var R) ℝ)
    (pin : G.F.G.PieceG → Finset (A0Var R)) (γ : Finset G.F.G.PieceG → (A0Var R → ℝ) → ℂ) (l : Let)
    (B : Finset (Finset G.F.G.PieceG)) (hB : B ≠ ∅) (H : Finset (A0Var R)) (hH : (datum G Jp Q pin γ l).HB B = H)
    (ω : G.F.G.PieceG → Unit) (f : (A0Var R → ℝ) → ℂ) (hf : ∀ x, ∏ c ∈ B, γ c x = f x) :
    (datum G Jp Q pin γ l).mGXi B ω = gmom Q H f := by
  subst hH
  have hQB : (datum G Jp Q pin γ l).QB B = Q.submatrix Subtype.val Subtype.val := by
    show (Q - ∑ c ∈ B, (0 : Matrix (A0Var R) (A0Var R) ℝ)).submatrix Subtype.val Subtype.val = _
    rw [Finset.sum_const_zero, sub_zero]
  unfold PRF1P.DataA.mGXi gmom
  refine congrArg₂ (· * ·) rfl (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  show _ = _
  have hXi : (datum G Jp Q pin γ l).Xi B ω (PRF1P.ext ((datum G Jp Q pin γ l).OB B) x) = 1 := by
    unfold PRF1P.DataA.Xi
    rw [if_neg hB]
    unfold PRF1P.DataA.XiS
    exact Fin.prod_univ_zero _
  have hg : ∀ c y, (datum G Jp Q pin γ l).g c ω y = γ c y := by
    intro c y
    unfold PRF1P.DataA.g
    rw [sig_one, Complex.ofReal_one, mul_one]
    rfl
  simp only [hXi, hQB, hg, Complex.ofReal_one, mul_one, hf]
  rfl

/-- the moment of the datum at a set of plain pieces is its weight. -/
theorem m_up (hne : ∀ p, (supp p).Nonempty) (l : Let) (X : Finset (Fin n ⊕ C)) :
    (dP supp rem φ a len P D Q l).m ((dP supp rem φ a len P D Q l).comp (upS supp a len P D X)) = cweight D Q supp rem φ X := by
  by_cases hX : X = ∅
  · subst hX
    have : (dP supp rem φ a len P D Q l).comp (upS supp a len P D ∅) = ∅ := rfl
    rw [this, m_empty]
    unfold cweight
    rw [if_pos rfl]
  · rw [comp_up Q supp rem φ a len P D hne l X]
    have hXn : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    have hcl : (clusters D supp X).Nonempty := hXn.image _
    have hB : (clusters D supp X).image (upS supp a len P D) ≠ ∅ := (hcl.image _).ne_empty
    have hHB : (dP supp rem φ a len P D Q l).HB ((clusters D supp X).image (upS supp a len P D)) = pins rem X := by
      unfold PRF1P.DataA.HB
      rw [Finset.image_biUnion]
      have e1 : ∀ c, (dP supp rem φ a len P D Q l).Hc (upS supp a len P D c) = pins rem c := Hc_up Q supp rem φ a len P D l
      simp only [e1]
      unfold pins
      rw [← Finset.biUnion_biUnion]
      have := clusters_union supp D X
      rw [show (clusters D supp X).biUnion (fun c => c) = X from this]
    have hprod : ∀ x : A0Var R → ℝ, ∏ c ∈ (clusters D supp X).image (upS supp a len P D), φF supp φ a len P D c x =
        ∏ c ∈ clusters D supp X, φ c x := by
      intro x
      rw [Finset.prod_image fun c _ c' _ h => upS_inj supp a len P D h]
      refine Finset.prod_congr rfl fun c _ => ?_
      unfold φF
      rw [down_upS]
    unfold PRF1P.DataA.m
    rw [if_neg hB]
    have hI : (fun ω => (dP supp rem φ a len P D Q l).mGXi ((clusters D supp X).image (upS supp a len P D)) ω) =
        fun _ => cweight D Q supp rem φ X := by
      funext ω
      unfold cweight
      rw [if_neg hX]
      exact mGXi_gen _ _ Q _ _ l _ hB _ hHB ω _ hprod
    haveI : ∀ p, IsProbabilityMeasure ((dP supp rem φ a len P D Q l).νp p) := fun _ => Measure.dirac.isProbabilityMeasure
    haveI : IsProbabilityMeasure (dP supp rem φ a len P D Q l).νH := by
      unfold PRF1P.DataA.νH
      infer_instance
    rw [hI, integral_const]
    simp

theorem pieces_up (B : Finset (Fin n)) (Γ : Finset C) :
    (frP supp a len P D).F.G.piecesG ((B, Γ, ∅, ∅), ∅, ∅, ∅, ∅, ∅) = upS supp a len P D (B.disjSum Γ) := by
  ext A
  rw [frF_mem]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.inl_mem_disjSum.mpr hi, rfl⟩
    · exact Finset.mem_image.mpr ⟨Sum.inr x, Finset.inr_mem_disjSum.mpr hx, rfl⟩
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    rcases p with i | x
    · exact Or.inl ⟨i, Finset.inl_mem_disjSum.mp hp, rfl⟩
    · exact Or.inr ⟨x, Finset.inr_mem_disjSum.mp hp, rfl⟩

/-- the configuration of the frame for the marks B and the pieces Γ. -/
abbrev cfg (B : Finset (Fin n)) (Γ : Finset C) : (frP supp a len P D).F.G.ConfigG := ((B, Γ, ∅, ∅), ∅, ∅, ∅, ∅, ∅)

theorem cfg_valid (B : Finset (Fin n)) (Γ : Finset C) : (frP supp a len P D).ValidK2 (cfg supp a len P D B Γ) :=
  (frF_valid _ C _ a len P D _).mpr rfl

/-- **the coefficient of the marks B in the gas is Z_B of the plain model.** -/
theorem ZBJ_up (hne : ∀ p, (supp p).Nonempty) (l : Let) (B : Finset (Fin n)) :
    PJ113J.ZBJ (frP supp a len P D) (JpP supp a len P D)
      (Mom (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l) B =
      ZB D Q supp rem φ B := by
  rw [ZBJ_eq]
  unfold ZB
  symm
  have hIc : ∀ (B' : Finset (Fin n)) (Γ : Finset C),
      (CNS26F.datumJ_CNS26 (frP supp a len P D) (JpP supp a len P D) (Mom (frP supp a len P D) (JpP supp a len P D) Q
        (remF supp rem a len P D) (φF supp φ a len P D) l)).Ic (upS supp a len P D (B'.disjSum Γ)) = B' := by
    intro B' Γ
    ext i
    unfold PJ65G.FrameG.Ic
    simp only [Finset.mem_biUnion, upS, Finset.mem_image, Finset.mem_disjSum]
    constructor
    · rintro ⟨A, ⟨p, h, rfl⟩, hi⟩
      rcases h with ⟨j, hj, rfl⟩ | ⟨x, hx, rfl⟩
      · have : i ∈ ({j} : Finset (Fin n)) := hi
        rw [Finset.mem_singleton.mp this]
        exact hj
      · exact absurd (show i ∈ (∅ : Finset (Fin n)) from hi) (Finset.notMem_empty i)
    · intro hi
      exact ⟨_, ⟨Sum.inl i, Or.inl ⟨i, hi, rfl⟩, rfl⟩, Finset.mem_singleton_self i⟩
  refine Finset.sum_bij (fun Γ _ => upS supp a len P D (B.disjSum Γ)) ?_ ?_ ?_ ?_
  · intro Γ _
    refine Finset.mem_filter.mpr ⟨?_, hIc B Γ⟩
    exact (CNS26F.mem_K_iff_CNS26 _ _ _ _).mpr ⟨cfg supp a len P D B Γ, cfg_valid supp a len P D B Γ, pieces_up supp a len P D B Γ⟩
  · intro Γ _ Γ' _ h
    have h' := upS_inj supp a len P D h
    ext x
    have : (Sum.inr x : Fin n ⊕ C) ∈ B.disjSum Γ ↔ (Sum.inr x : Fin n ⊕ C) ∈ B.disjSum Γ' := by rw [h']
    simpa only [Finset.inr_mem_disjSum] using this
  · intro 𝔠 h𝔠
    obtain ⟨hK, hI⟩ := Finset.mem_filter.mp h𝔠
    obtain ⟨c, hc, rfl⟩ := (CNS26F.mem_K_iff_CNS26 _ _ _ _).mp hK
    have hshape := (frF_valid _ C _ a len P D c).mp hc
    refine ⟨c.1.2.1, Finset.mem_univ _, ?_⟩
    have e : (frP supp a len P D).F.G.piecesG c = upS supp a len P D (c.1.1.disjSum c.1.2.1) := by
      conv_lhs => rw [hshape]
      exact pieces_up supp a len P D c.1.1 c.1.2.1
    have hB : c.1.1 = B := (hIc c.1.1 c.1.2.1).symm.trans ((congrArg _ e.symm).trans hI)
    rw [← hB]
    exact e.symm
  · intro Γ _
    exact (m_up Q supp rem φ a len P D hne l _).symm


/-! ## PART 6: the bounds of the plain model -/

/-- the price of a piece: c i for the mark i, a x for the piece x. -/
def wt (c : Fin n → ℝ) (a : C → ℝ) : Fin n ⊕ C → ℝ := Sum.elim c a

/-- **THE BOUNDS OF A GAS OF LOCAL FACTORS IN A MASSIVE GAUSSIAN.** μ, K, ν describe the form Q, κ₀ the decay asked of large
    pieces, η the range of the inflation of the covariance in the prices, ε the size of the prices, D the distance at which
    pieces are joined, c the prices of the marks. -/
structure Good (μ K ν κ₀ η ε : ℝ) (D : ℕ) (Q : Matrix (A0Var R) (A0Var R) ℝ) (supp : Fin n ⊕ C → Finset (Cube R))
    (rem : Fin n ⊕ C → Finset (A0Var R)) (φ : Finset (Fin n ⊕ C) → (A0Var R → ℝ) → ℂ) (c : Fin n → ℝ) (a : C → ℝ)
    (len : C → ℕ) : Prop where
  /-- the form is symmetric, between μ and 1, and its inverse decays -/
  symm : Q.IsSymm
  floor : ∀ y : A0Var R → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)
  ceil : ∀ y : A0Var R → ℝ, y ⬝ᵥ (Q *ᵥ y) ≤ y ⬝ᵥ y
  decay : ∀ u v, |Q⁻¹ u v| ≤ K * Real.exp (-ν * (dVar u v : ℝ))
  /-- supports are not empty, the marks have disjoint supports, a piece removes labels of its own support only -/
  supp_ne : ∀ p, (supp p).Nonempty
  marks_disj : ∀ i j, i ≠ j → Disjoint (supp (Sum.inl i)) (supp (Sum.inl j))
  rem_sub : ∀ p, rem p ⊆ lab (supp p)
  /-- the function of a set of pieces reads only the labels over its support that are not removed; measurable and bounded -/
  reads : ∀ b (x x' : A0Var R → ℝ), (∀ u ∈ region supp b \ pins rem b, x u = x' u) → φ b x = φ b x'
  meas : ∀ b, Measurable (φ b)
  bdd : ∀ b, ∃ B : ℝ, ∀ x, ‖φ b x‖ ≤ B
  /-- (A) the price of a cluster is at most the product of the prices of its marks and pieces -/
  c_nonneg : ∀ i, 0 ≤ c i
  a_nonneg : ∀ x, 0 ≤ a x
  price : ∀ X, ∀ b ∈ clusters D supp X, ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + η →
    pinMass Q (region supp b) (pins rem b) lam (fun x => ‖φ b x‖) ≤ ∏ p ∈ b, wt c a p
  /-- a connecting graph for the support of a piece, of total length at most len -/
  graph : ∀ x, ∃ E : Finset (Cube R × Cube R), ∑ e ∈ E, dT e.1 e.2 ≤ len x ∧ ∀ z ∈ supp (Sum.inr x), ∀ y ∈ supp (Sum.inr x),
    Relation.ReflTransGen (fun s t => (s, t) ∈ E ∨ (t, s) ∈ E) z y
  /-- (C) the prices of the pieces at a cube are summable and small -/
  sums : ∀ z : Cube R, ∑ x with z ∈ supp (Sum.inr x), a x * Real.exp (κ₀ * (((supp (Sum.inr x)).card : ℝ) + (len x : ℝ))) ≤ ε

omit [Fintype C] in
theorem near_symm {T T' : Finset (Cube R)} (h : near D T T') : near D T' T := by
  obtain ⟨z, hz, y, hy, h⟩ := h
  exact ⟨y, hy, z, hz, by rw [RecB.GenPK110.GTiT125.cubeDist1_comm]; exact h⟩

omit [Fintype C] in
theorem nearIn_symm (X : Finset (Fin n ⊕ C)) : ∀ p q, nearIn D supp X p q → nearIn D supp X q p :=
  fun _ _ h => ⟨h.2.1, h.1, near_symm D h.2.2⟩

omit [Fintype C] in
/-- two clusters with a common piece, or with pieces at distance at most D, are equal. -/
theorem clusters_eq {X : Finset (Fin n ⊕ C)} {b b' : Finset (Fin n ⊕ C)} (hb : b ∈ clusters D supp X) (hb' : b' ∈ clusters D supp X)
    {p q : Fin n ⊕ C} (hp : p ∈ b) (hq : q ∈ b') (h : near D (supp p) (supp q)) : b = b' := by
  obtain ⟨p0, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨q0, _, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨hpX, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqX, hqr⟩ := Finset.mem_filter.mp hq
  have h1 : Relation.ReflTransGen (nearIn D supp X) p0 q0 :=
    (hpr.tail ⟨hpX, hqX, h⟩).trans (rtg_symm (nearIn_symm supp D X) hqr)
  ext r
  simp only [cluster, Finset.mem_filter]
  exact ⟨fun ⟨hr, h⟩ => ⟨hr, (rtg_symm (nearIn_symm supp D X) h1).trans h⟩, fun ⟨hr, h⟩ => ⟨hr, h1.trans h⟩⟩

omit [Fintype C] in
theorem near_of_common {T T' : Finset (Cube R)} {z : Cube R} (h : z ∈ T) (h' : z ∈ T') : near D T T' :=
  ⟨z, h, z, h', by rw [RecB.GenPK110.GTiT125.cubeDist1_self]; exact Nat.zero_le _⟩

omit [Fintype C] in
theorem clusters_pairwise (hne : ∀ p, (supp p).Nonempty) (X : Finset (Fin n ⊕ C)) :
    ∀ b ∈ clusters D supp X, ∀ b' ∈ clusters D supp X, b ≠ b' → Disjoint b b' := by
  intro b hb b' hb' hbb
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨z, hz⟩ := hne p
  exact hbb (clusters_eq supp D hb hb' hp hp' (near_of_common D hz hz))

omit [Fintype C] in
theorem region_pairwise (X : Finset (Fin n ⊕ C)) :
    ∀ b ∈ clusters D supp X, ∀ b' ∈ clusters D supp X, b ≠ b' → Disjoint (region supp b) (region supp b') := by
  intro b hb b' hb' hbb
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp ((mem_lab _ _).mp hu)
  obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp ((mem_lab _ _).mp hu')
  exact hbb (clusters_eq supp D hb hb' hp hq (near_of_common D hpu hqu))

theorem region_card (X : Finset (Fin n ⊕ C)) : ∑ b ∈ clusters D supp X, (region supp b).card = (region supp X).card := by
  rw [← Finset.card_biUnion (region_pairwise supp D X)]
  congr 1
  ext u
  simp only [Finset.mem_biUnion, region, mem_lab]
  constructor
  · rintro ⟨b, hb, p, hp, hu⟩
    refine ⟨p, ?_, hu⟩
    have : p ∈ (clusters D supp X).biUnion id := Finset.mem_biUnion.mpr ⟨b, hb, hp⟩
    rwa [clusters_union] at this
  · rintro ⟨p, hp, hu⟩
    have : p ∈ (clusters D supp X).biUnion id := by rw [clusters_union]; exact hp
    obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp this
    exact ⟨b, hb, p, hpb, hu⟩

theorem prod_clusters (hne : ∀ p, (supp p).Nonempty) (X : Finset (Fin n ⊕ C)) (f : Fin n ⊕ C → ℝ) :
    ∏ b ∈ clusters D supp X, ∏ p ∈ b, f p = ∏ p ∈ X, f p := by
  conv_rhs => rw [← clusters_union supp D X]
  exact (Finset.prod_biUnion (clusters_pairwise supp D hne X)).symm

/-- every polymer of the frame is a set of marks with a set of pieces. -/
theorem poly_shape (X : (frP supp a len P D).PolyK2) :
    ∃ (B : Finset (Fin n)) (Γ : Finset C), X.1 = cfg supp a len P D B Γ ∧ (B.disjSum Γ).Nonempty := by
  have h := (frF_valid _ C _ a len P D X.1).mp X.2.1
  refine ⟨X.1.1.1, X.1.1.2.1, h, ?_⟩
  have h2 := X.2.2
  rw [h, pieces_up supp a len P D X.1.1.1 X.1.1.2.1] at h2
  exact Finset.image_nonempty.mp h2

theorem WofG_up (Y : Finset (Fin n ⊕ C)) : (frP supp a len P D).F.G.WofG (upS supp a len P D Y) = region supp Y := by
  ext u
  unfold RecB.Def.K112StepZeroG.GasFrameG.WofG region
  simp only [Finset.mem_biUnion, mem_lab, upS, Finset.mem_image]
  constructor
  · rintro ⟨A, ⟨p, hp, rfl⟩, hu⟩
    rw [psupp_up] at hu
    exact ⟨p, hp, (mem_lab _ _).mp hu⟩
  · rintro ⟨p, hp, hu⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by rw [psupp_up]; exact (mem_lab _ _).mpr hu⟩


omit [Fintype C] in
/-- a symmetric form with a positive floor is positive definite. -/
theorem posDef_of_floor {Q : Matrix (A0Var R) (A0Var R) ℝ} {μ : ℝ} (hμ : 0 < μ) (hs : Q.IsSymm)
    (hf : ∀ y : A0Var R → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)) : Q.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · show Q.conjTranspose = Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  · have h0 : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      simp only [dotProduct]
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have : Star.star x = x := funext fun _ => star_trivial _
    rw [this]
    exact lt_of_lt_of_le (mul_pos hμ h0) (hf x)

omit [Fintype C] in
/-- if the form is at most 1 its inverse is at least 1. -/
theorem inv_ge_one {Q : Matrix (A0Var R) (A0Var R) ℝ} (hp : Q.PosDef) (hs : Q.IsSymm)
    (hc : ∀ y : A0Var R → ℝ, y ⬝ᵥ (Q *ᵥ y) ≤ y ⬝ᵥ y) : ∀ y : A0Var R → ℝ, y ⬝ᵥ y ≤ y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
  intro y
  set z := Q⁻¹ *ᵥ y with hz
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hp.isUnit
  have hy : Q *ᵥ z = y := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec]
  have hpsd : 0 ≤ (z - y) ⬝ᵥ (Q *ᵥ (z - y)) := by
    have := hp.posSemidef.dotProduct_mulVec_nonneg (z - y)
    have e : Star.star (z - y) = z - y := funext fun _ => star_trivial _
    rwa [e] at this
  have hsym : y ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ (Q *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq, dotProduct_comm]
  have e1 : (z - y) ⬝ᵥ (Q *ᵥ (z - y)) = z ⬝ᵥ (Q *ᵥ z) - 2 * (y ⬝ᵥ (Q *ᵥ z)) + y ⬝ᵥ (Q *ᵥ y) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← hsym]
    ring
  rw [hy] at e1
  have h3 := hc y
  rw [dotProduct_comm y z]
  rw [e1] at hpsd
  linarith

theorem psupp_ne (hne : ∀ p, (supp p).Nonempty) (A : (frP supp a len P D).F.G.PieceG) :
    ((frP supp a len P D).F.G.psuppG A).Nonempty := by
  rcases A with (i | x | v | e) | (e | e | v | e | e)
  · exact lab_nonempty (hne _)
  · exact lab_nonempty (hne _)
  · exact ⟨v, Finset.mem_singleton_self v⟩
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · exact ⟨v, Finset.mem_singleton_self v⟩
  · exact e.elim
  · exact e.elim

/-- PROVED: the conditions of the basic cluster bound for a good plain gas. -/
theorem plain_conds {μ K ν κ₀ η ε : ℝ} {c : Fin n → ℝ} (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) (l : Let)
    (hl : l.OK μ K ν D) : (dP supp rem φ a len P D Q l).Conds := by
  have hμ : 0 < μ := lt_of_lt_of_le (pow_pos hl.δpos 2) hl.floor
  have hp := posDef_of_floor hμ h.symm h.floor
  have hHc : ∀ b, (dP supp rem φ a len P D Q l).Hc b = pins rem (down supp a len P D b) := by
    intro b
    ext u
    unfold PRF1P.DataA.Hc pins down
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hA, hu⟩
      have hu' : u ∈ remF supp rem a len P D A := hu
      rcases A with (i | x | v | e) | (e | e | v | e | e)
      · exact ⟨Sum.inl i, hA, hu'⟩
      · exact ⟨Sum.inr x, hA, hu'⟩
      · exact absurd hu' (Finset.notMem_empty u)
      · exact e.elim
      · exact e.elim
      · exact e.elim
      · exact absurd hu' (Finset.notMem_empty u)
      · exact e.elim
      · exact e.elim
    · rintro ⟨p, hp, hu⟩
      exact ⟨_, hp, by show u ∈ remF supp rem a len P D (up supp a len P D p); rw [remF_up]; exact hu⟩
  refine datum_conds _ _ Q _ _ l (fun _ _ => rfl) (psupp_ne supp a len P D h.supp_ne) hl h.symm hp
    (inv_ge_one hp h.symm h.ceil) h.floor h.decay ?_ ?_ (fun b => h.meas _) (fun b => h.bdd _)
  · rintro ((i | x | v | e) | (e | e | v | e | e))
    · exact (h.rem_sub (Sum.inl i)).trans (sub_sat _)
    · exact (h.rem_sub (Sum.inr x)).trans (sub_sat _)
    · exact Finset.empty_subset _
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact Finset.empty_subset _
    · exact e.elim
    · exact e.elim
  · intro b x x' hx
    refine h.reads _ x x' fun u hu => hx u ?_
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
    unfold PRF1P.DataA.Oc
    refine Finset.mem_sdiff.mpr ⟨?_, by rw [hHc]; exact hu2⟩
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp ((mem_lab _ _).mp hu1)
    refine Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp hp).2, ?_⟩
    show u ∈ sat ((frP supp a len P D).F.G.psuppG (up supp a len P D p))
    rw [psupp_up]
    exact sub_sat _ ((mem_lab _ _).mpr hpu)


omit [Fintype C] in
/-- the distance of two clusters in the frame is at most the distance of their regions in the datum. -/
theorem dComp_le (G : GGFrameK2 (A0Var R) n) {Dc : ℕ} (Jp : PJ113J.JoinP G Dc) (Q : Matrix (A0Var R) (A0Var R) ℝ)
    (pin : G.F.G.PieceG → Finset (A0Var R)) (γ : Finset G.F.G.PieceG → (A0Var R → ℝ) → ℂ) (l : Let)
    (hd : ∀ u v, G.F.G.base.d u v = dVar u v) (b b' : Finset G.F.G.PieceG) :
    ((RecB.GenPK80.GTiIface.setDist G.F.G.base.d (G.F.G.WofG b) (G.F.G.WofG b') : ℕ) : ℝ) ≤ (datum G Jp Q pin γ l).dWq b b' := by
  unfold PRF1P.DataA.dWq PRF1P.dmin
  split_ifs with hN
  · refine Finset.le_inf' _ _ fun q hq => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    obtain ⟨A, hA, hAu⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨A', hA', hAv⟩ := Finset.mem_biUnion.mp h2
    have hAu' : q.1 ∈ sat (G.F.G.psuppG A) := hAu
    have hAv' : q.2 ∈ sat (G.F.G.psuppG A') := hAv
    simp only [sat, Finset.mem_filter, Finset.mem_univ, true_and] at hAu' hAv'
    obtain ⟨u, hu, eu⟩ := hAu'
    obtain ⟨v, hv, ev⟩ := hAv'
    have hm : (u, v) ∈ G.F.G.WofG b ×ˢ G.F.G.WofG b' :=
      Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hu⟩, Finset.mem_biUnion.mpr ⟨A', hA', hv⟩⟩
    have h3 : RecB.GenPK80.GTiIface.setDist G.F.G.base.d (G.F.G.WofG b) (G.F.G.WofG b') ≤ G.F.G.base.d u v := by
      unfold RecB.GenPK80.GTiIface.setDist
      rw [dif_pos ⟨(u, v), hm⟩]
      exact Finset.inf'_le (fun p : A0Var R × A0Var R => G.F.G.base.d p.1 p.2) hm
    rw [hd] at h3
    show _ ≤ ((RecB.GenPK80.GTiIface.cubeDist1 (own q.1) (own q.2) : ℕ) : ℝ)
    rw [← eu, ← ev]
    exact_mod_cast h3
  · have : RecB.GenPK80.GTiIface.setDist G.F.G.base.d (G.F.G.WofG b) (G.F.G.WofG b') = 0 := by
      unfold RecB.GenPK80.GTiIface.setDist
      rw [dif_neg]
      rintro ⟨q, hq⟩
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
      obtain ⟨A, hA, hAu⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨A', hA', hAv⟩ := Finset.mem_biUnion.mp h2
      exact hN ⟨q, Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, sub_sat _ hAu⟩,
        Finset.mem_biUnion.mpr ⟨A', hA', sub_sat _ hAv⟩⟩⟩
    rw [this, Nat.cast_zero]

omit [Fintype C] in
/-- the tree sums of the datum are at most those of the frame. -/
theorem tree_le (G : GGFrameK2 (A0Var R) n) {Dc : ℕ} (Jp : PJ113J.JoinP G Dc) (Q : Matrix (A0Var R) (A0Var R) ℝ)
    (pin : G.F.G.PieceG → Finset (A0Var R)) (γ : Finset G.F.G.PieceG → (A0Var R → ℝ) → ℂ) (l : Let)
    (hd : ∀ u v, G.F.G.base.d u v = dVar u v) (hnu : 0 ≤ l.nu) (hθ0 : 0 ≤ (star l).θ) (P : GGParams) (Ls : PJ78S.SplitLet)
    (hθ : Ls.θT = (star l).θ) (hν : P.ν = l.nu) (X : G.PolyK2) :
    (datum G Jp Q pin γ l).treeSum ((datum G Jp Q pin γ l).comp (G.F.G.piecesG X.1)) ≤
      RecB.GenP1663.BprimeT.treeSum (PJ113J.aEdgeJ G Jp P Ls X) := by
  have hcomp : (datum G Jp Q pin γ l).comp (G.F.G.piecesG X.1) = PJ113J.compsJ G Jp X.1 := by
    rw [← comp_same G Jp Q pin γ l (Mom G Jp Q pin γ l), CNS26F.comp_piecesJ_CNS26]
  let e : Fin (PJ113J.ncompJ G Jp X) ≃ ↥((datum G Jp Q pin γ l).comp (G.F.G.piecesG X.1)) :=
    (PJ113J.compsJ G Jp X.1).equivFin.symm.trans (Equiv.subtypeEquivRight fun x => by rw [hcomp])
  have he : ∀ j, (e j).1 = PJ113J.compEnumJ G Jp X j := fun j => rfl
  have hθD : (datum G Jp Q pin γ l).θ = (star l).θ := rfl
  refine PRF1P.DataA.treeSum_le_PJ47 _ _ _ e (fun x => ?_) (fun j j' => ?_) (fun j j' hjj => ?_)
  · unfold PRF1P.DataA.tauInvE
    exact inv_nonneg.mpr (mul_nonneg (hθD ▸ hθ0) (Real.exp_pos _).le)
  · unfold PJ113J.aEdgeJ
    exact mul_nonneg (inv_nonneg.mpr (hθ ▸ hθ0)) (Real.exp_pos _).le
  · rw [he, he]
    set b := PJ113J.compEnumJ G Jp X j with hb
    set b' := PJ113J.compEnumJ G Jp X j' with hb'
    have hbb : b ≠ b' := by
      intro h
      apply hjj
      have : (e j).1 = (e j').1 := by rw [he, he]; exact h
      exact e.injective (Subtype.ext this)
    have hdist : ((PJ113J.dCompJ G Jp X j j' : ℕ) : ℝ) ≤ (datum G Jp Q pin γ l).dE {b, b'} := by
      unfold PRF1P.DataA.dE
      have hoff : (({b, b'} : Finset (Finset G.F.G.PieceG))).offDiag.Nonempty :=
        ⟨(b, b'), Finset.mem_offDiag.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hbb⟩⟩
      rw [dif_pos hoff]
      refine Finset.le_inf' _ _ fun q hq => ?_
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hq
      have hc : PJ113J.dCompJ G Jp X j j' = RecB.GenPK80.GTiIface.setDist G.F.G.base.d (G.F.G.WofG b) (G.F.G.WofG b') := rfl
      rw [hc]
      rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) h3
      · rw [h1, h2]
        exact dComp_le G Jp Q pin γ l hd b b'
      · rw [h1, h2, G.F.G.base.setDist_comm]
        exact dComp_le G Jp Q pin γ l hd b' b
      · exact absurd (h1.trans h2.symm) h3
    unfold PRF1P.DataA.tauInvE PJ113J.aEdgeJ
    rw [mul_inv, ← Real.exp_neg, hθD, hθ, hν]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hθ0)
    have : (datum G Jp Q pin γ l).nu = l.nu := rfl
    rw [this]
    nlinarith

/-- **(A) THE ACTIVITY BOUND of the plain gas.** -/
theorem act_le {μ K ν κ₀ η ε : ℝ} {c : Fin n → ℝ} (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) (l : Let)
    (hl : l.OK μ K ν D) (hV : l.Vol) (hlam : (star l).lamTop ≤ 1 + η) (hθ0 : 0 ≤ (star l).θ) (Ls : PJ78S.SplitLet)
    (hθ : Ls.θT = (star l).θ) (hν : P.ν = l.nu) (ha : P.a = l.a) (X : (frP supp a len P D).PolyK2) :
    ‖PJ113J.rhoAJ (frP supp a len P D) (JpP supp a len P D)
        (Mom (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l) X‖ ≤
      (frP supp a len P D).actPreG P c X *
        RecB.GenP1663.BprimeT.treeSum (PJ113J.aEdgeJ (frP supp a len P D) (JpP supp a len P D) P Ls X) := by
  obtain ⟨B, Γ, hX, hYn⟩ := poly_shape supp a len P D X
  set Y : Finset (Fin n ⊕ C) := B.disjSum Γ with hY
  have hpc : (frP supp a len P D).F.G.piecesG X.1 = upS supp a len P D Y := by
    rw [hX]
    exact pieces_up supp a len P D B Γ
  have hC := plain_conds Q supp rem φ a len P D h l hl
  have hcomp := comp_up Q supp rem φ a len P D h.supp_ne l Y
  have hrho := rho_le (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l hC hV
    (fun b => ∏ p ∈ down supp a len P D b, wt c a p) (upS supp a len P D Y) (hYn.image _) (by
      intro b' hb' lam h1 h2
      rw [hcomp] at hb'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      have e1 := Wcq_up Q supp rem φ a len P D l b
      have e2 := Hc_up Q supp rem φ a len P D l b
      rw [e1, e2, down_upS]
      have e3 : (fun x => ‖φF supp φ a len P D (upS supp a len P D b) x‖) = fun x => ‖φ b x‖ := by
        funext x
        unfold φF
        rw [down_upS]
      rw [e3]
      exact h.price Y b hb lam h1 (h2.trans hlam))
  have htree := tree_le (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l
    (fun _ _ => rfl) hl.nupos.le hθ0 P Ls hθ hν X
  rw [rhoAJ_eq, hpc]
  rw [hpc] at htree
  -- the prefactor
  have hpre : (∏ b ∈ (dP supp rem φ a len P D Q l).comp (upS supp a len P D Y),
      Real.exp (l.a / 2 * (((dP supp rem φ a len P D Q l).Wcq b).card : ℝ)) * ∏ p ∈ down supp a len P D b, wt c a p) =
      (frP supp a len P D).actPreG P c X := by
    rw [hcomp, Finset.prod_image fun b _ b' _ h => upS_inj supp a len P D h]
    have e1 : ∀ b ∈ clusters D supp Y, Real.exp (l.a / 2 * (((dP supp rem φ a len P D Q l).Wcq (upS supp a len P D b)).card : ℝ)) *
        ∏ p ∈ down supp a len P D (upS supp a len P D b), wt c a p =
        Real.exp (l.a / 2 * ((region supp b).card : ℝ)) * ∏ p ∈ b, wt c a p := by
      intro b _
      rw [Wcq_up, down_upS]
    rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, prod_clusters supp D h.supp_ne Y, ← Real.exp_sum, ← Finset.mul_sum]
    have e2 : ∑ b ∈ clusters D supp Y, ((region supp b).card : ℝ) = ((region supp Y).card : ℝ) := by
      exact_mod_cast region_card supp D Y
    rw [e2]
    have hκ : P.κbar ^ 2 = l.a / 2 := by
      have : P.κbar = Real.sqrt (P.a / 2) := rfl
      rw [this, ha, Real.sq_sqrt (by linarith [hl.apos])]
    unfold RecB.GenPSBP11.GGFrameK2.GGFrameK2.actPreG
    have hWX : (frP supp a len P D).WX X = region supp Y := by
      unfold RecB.GenPSBP11.GGFrameK2.GGFrameK2.WX
      rw [hpc, WofG_up]
    have hIX : (frP supp a len P D).IX X = B := by
      unfold RecB.GenPSBP11.GGFrameK2.GGFrameK2.IX
      rw [hX]
    have hnon : ∏ A ∈ (frP supp a len P D).nonReg X.1, (frP supp a len P D).aP A = ∏ x ∈ Γ, a x := by
      unfold RecB.GenPSBP11.GGFrameK2.GGFrameK2.nonReg
      rw [hpc, Finset.prod_filter]
      unfold upS
      rw [Finset.prod_image fun p _ q _ h => up_inj supp a len P D h, hY, Finset.prod_disjSum]
      have h1 : ∏ i ∈ B, (if ¬(frP supp a len P D).IsReg (up supp a len P D (Sum.inl i)) then
          (frP supp a len P D).aP (up supp a len P D (Sum.inl i)) else 1) = 1 :=
        Finset.prod_eq_one fun i _ => if_neg (fun h => h trivial)
      have h2 : ∏ x ∈ Γ, (if ¬(frP supp a len P D).IsReg (up supp a len P D (Sum.inr x)) then
          (frP supp a len P D).aP (up supp a len P D (Sum.inr x)) else 1) = ∏ x ∈ Γ, a x :=
        Finset.prod_congr rfl fun x _ => if_pos (fun h => h)
      rw [h1, h2, one_mul]
    rw [hWX, hIX, hnon, hκ, hY, Finset.prod_disjSum]
    show Real.exp _ * ((∏ i ∈ B, c i) * ∏ x ∈ Γ, a x) = _
    ring
  rw [← hpre]
  refine hrho.trans (mul_le_mul_of_nonneg_left htree ?_)
  refine Finset.prod_nonneg fun b _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun p _ => ?_)
  rcases p with i | x
  · exact h.c_nonneg i
  · exact h.a_nonneg x


/-! ## PART 7: the sums, and the decay of the two-point function -/

/-- no listed cells: y = 0, the two cell sums at 2ε₂ and 0. -/
def Kl (P : GGParams) : PJ113J.KLetJ := ⟨0, 2 * P.ε₂, 0, 0⟩

/-- no listed cells. -/
def Cl : PJ113J.CellP (frP supp a len P D) (Cube R) := ⟨own, fun _ => ∅, fun _ => ∅⟩

/-- the splitting letters. -/
abbrev Lsp (l : Let) (D : ℕ) : PJ78S.SplitLet := ⟨(star l).θ, D⟩

/-- the volume constant of a ball of radius D. -/
def Vb (P : GGParams) (D : ℕ) : ℝ := (P.NVar : ℝ) * (2 * (D : ℝ) + 1) ^ 3

/-- THE NUMBERS: all conditions on the letters P, l, D, ε for the class (μ, K, ν, κ₀). -/
structure Num (P : GGParams) (l : Let) (μ K ν κ₀ η ε : ℝ) (D : ℕ) : Prop where
  ok : l.OK μ K ν D
  vol : l.Vol
  lam : (star l).lamTop ≤ 1 + η
  th : 0 < (star l).θ
  nu : P.ν = l.nu
  a : P.a = l.a
  NV : 4 ≤ P.NVar
  numG : RecB.GenPSBP3.GGSkel.NumG P
  numS : PJ78S.NumS P (Lsp l D)
  hop : Real.exp (4 * P.mG * ((D : ℝ) + 1)) ≤ 4 * Real.exp (P.ν / 2 * ((P.D₀ : ℝ) + 1))
  e2 : 0 < P.ε₂
  gam : 0 ≤ PJ175G.γJ_PJ175 P (Lsp l D) (Kl P)
  pay : PJ175G.γJ_PJ175 P (Lsp l D) (Kl P) + Vb P D * (2 * P.ε₂) ≤ P.a
  k1 : 4 * P.a ≤ κ₀
  k2 : 2 * P.mG ≤ κ₀
  eps : Real.exp (4 * P.mG * ((D : ℝ) + 1)) * ε ≤ P.ε₂

omit [Fintype C] in
theorem lab_card (T : Finset (Cube R)) : (lab T).card ≤ 4 * T.card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := own) (fun u hu => (mem_lab T u).mp hu) 4 fun z _ => ?_
  refine le_trans (Finset.card_le_card fun u hu => ?_) (RecB.GenPK110.GTiT125.card_own_fiber_le z)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩

/-- the summand of the three sums. -/
def smd (l : Let) (A : (frP supp a len P D).F.G.PieceG) : ℝ :=
  RecB.GenPSBP7.StepDAbs.wHatA (frP supp a len P D).F.G.psuppG (PJ175G.γJ_PJ175 P (Lsp l D) (Kl P))
    (PJ175G.pwJ_PJ175 (frP supp a len P D) P (Kl P) (Cl supp a len P D)) A *
    Real.exp (Vb P D * (2 * P.ε₂) * (((frP supp a len P D).F.G.psuppG A).card : ℝ))

theorem smd_eq (l : Let) (A : (frP supp a len P D).F.G.PieceG) :
    smd supp a len P D l A = (frP supp a len P D).pieceWG ((frP supp a len P D).rStarG P) A *
      Real.exp ((PJ175G.γJ_PJ175 P (Lsp l D) (Kl P) + Vb P D * (2 * P.ε₂)) *
        (((frP supp a len P D).F.G.psuppG A).card : ℝ)) := by
  unfold smd RecB.GenPSBP7.StepDAbs.wHatA PJ175G.pwJ_PJ175
  have h0 : (Kl P).y * ((((Cl supp a len P D).lcP A).card : ℕ) : ℝ) = 0 := by
    show (0 : ℝ) * _ = 0
    exact zero_mul _
  rw [h0, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add, ← add_mul]

theorem smd_mark {μ K ν κ₀ η ε : ℝ} {l : Let} (hN : Num P l μ K ν κ₀ η ε D) (i : Fin n) :
    0 ≤ smd supp a len P D l (Sum.inl (Sum.inl i)) ∧ smd supp a len P D l (Sum.inl (Sum.inl i)) ≤ P.ε₂ := by
  rw [smd_eq]
  have e : (frP supp a len P D).pieceWG ((frP supp a len P D).rStarG P) (Sum.inl (Sum.inl i)) =
      P.ε₂ * Real.exp (-P.a * (((frP supp a len P D).F.G.psuppG (Sum.inl (Sum.inl i))).card : ℝ)) := rfl
  rw [e]
  set m : ℝ := (((frP supp a len P D).F.G.psuppG (Sum.inl (Sum.inl i))).card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨mul_nonneg (mul_nonneg hN.e2.le (Real.exp_pos _).le) (Real.exp_pos _).le, ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_of_le_one_right hN.e2.le ?_
  rw [← Real.exp_zero]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right hN.pay hm0
  linarith

theorem smd_core {μ K ν κ₀ η ε : ℝ} {l : Let} (hN : Num P l μ K ν κ₀ η ε D) (ha : ∀ x, 0 ≤ a x) (x : C) :
    0 ≤ smd supp a len P D l (Sum.inl (Sum.inr (Sum.inl x))) ∧ smd supp a len P D l (Sum.inl (Sum.inr (Sum.inl x))) ≤
      Real.exp (4 * P.mG * ((D : ℝ) + 1)) *
        (a x * Real.exp (κ₀ * (((supp (Sum.inr x)).card : ℝ) + (len x : ℝ)))) := by
  rw [smd_eq]
  have e : (frP supp a len P D).pieceWG ((frP supp a len P D).rStarG P) (Sum.inl (Sum.inr (Sum.inl x))) =
      a x * Real.exp (2 * P.mG * ((len x : ℕ) : ℝ) + 4 * P.mG * ((D : ℝ) + 1)) := rfl
  have e' : (frP supp a len P D).F.G.psuppG (Sum.inl (Sum.inr (Sum.inl x))) = lab (supp (Sum.inr x)) := rfl
  rw [e, e']
  have h4 : ((lab (supp (Sum.inr x))).card : ℝ) ≤ 4 * ((supp (Sum.inr x)).card : ℝ) := by
    exact_mod_cast lab_card (supp (Sum.inr x))
  have h0 : (0 : ℝ) ≤ ((lab (supp (Sum.inr x))).card : ℝ) := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ ((supp (Sum.inr x)).card : ℝ) := Nat.cast_nonneg _
  have h0'' : (0 : ℝ) ≤ (len x : ℝ) := Nat.cast_nonneg _
  have hapos : 0 ≤ P.a := by rw [hN.a]; exact hN.ok.apos.le
  refine ⟨mul_nonneg (mul_nonneg (ha x) (Real.exp_pos _).le) (Real.exp_pos _).le, ?_⟩
  have eR : Real.exp (4 * P.mG * ((D : ℝ) + 1)) * (a x * Real.exp (κ₀ * (((supp (Sum.inr x)).card : ℝ) + (len x : ℝ)))) =
      a x * Real.exp (4 * P.mG * ((D : ℝ) + 1) + κ₀ * (((supp (Sum.inr x)).card : ℝ) + (len x : ℝ))) := by
    rw [Real.exp_add]
    ring
  rw [mul_assoc, ← Real.exp_add, eR]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (ha x)
  have h1 := mul_le_mul_of_nonneg_right hN.pay h0
  have h2 := mul_le_mul_of_nonneg_left h4 hapos
  have h3 := mul_le_mul_of_nonneg_right hN.k1 h0'
  have h5 := mul_le_mul_of_nonneg_right hN.k2 h0''
  nlinarith

theorem smd_junk (l : Let) (v : A0Var R) : smd supp a len P D l (Sum.inl (Sum.inr (Sum.inr (Sum.inl v)))) = 0 ∧
    smd supp a len P D l (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) = 0 := by
  constructor
  · rw [smd_eq]
    have e : (frP supp a len P D).pieceWG ((frP supp a len P D).rStarG P) (Sum.inl (Sum.inr (Sum.inr (Sum.inl v)))) =
        0 * Real.exp (2 * P.mG * ((0 : ℕ) : ℝ) + 4 * P.mG * ((D : ℝ) + 1)) := rfl
    rw [e, zero_mul, zero_mul]
  · rw [smd_eq]
    have e : (frP supp a len P D).pieceWG ((frP supp a len P D).rStarG P) (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) =
        0 * Real.exp (2 * P.mG * ((0 : ℕ) : ℝ) + 4 * P.mG * ((D : ℝ) + 1)) := rfl
    rw [e, zero_mul, zero_mul]

theorem smd_nonneg {μ K ν κ₀ η ε : ℝ} {l : Let} (hN : Num P l μ K ν κ₀ η ε D) (ha : ∀ x, 0 ≤ a x)
    (A : (frP supp a len P D).F.G.PieceG) : 0 ≤ smd supp a len P D l A := by
  rcases A with (i | x | v | e) | (e | e | v | e | e)
  · exact (smd_mark supp a len P D hN i).1
  · exact (smd_core supp a len P D hN ha x).1
  · rw [(smd_junk supp a len P D l v).1]
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · rw [(smd_junk supp a len P D l v).2]
  · exact e.elim
  · exact e.elim

/-- the sum over the pieces at a cube. -/
theorem sum_cube {μ K ν κ₀ η ε : ℝ} {c : Fin n → ℝ} {l : Let} (hN : Num P l μ K ν κ₀ η ε D)
    (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) (z : Cube R) :
    ∑ A : (frP supp a len P D).F.G.PieceG, (if ∃ v ∈ (frP supp a len P D).F.G.psuppG A, own v = z then smd supp a len P D l A else 0) ≤
      2 * P.ε₂ := by
  have hlab : ∀ T : Finset (Cube R), (∃ v ∈ lab T, own v = z) ↔ z ∈ T := fun T =>
    ⟨fun ⟨v, hv, e⟩ => e ▸ (mem_lab T v).mp hv, fun hz => ⟨Sum.inl z, (mem_lab T _).mpr hz, rfl⟩⟩
  have hsplit : ∑ A : (frP supp a len P D).F.G.PieceG,
      (if ∃ v ∈ (frP supp a len P D).F.G.psuppG A, own v = z then smd supp a len P D l A else 0) =
      ∑ i : Fin n, (if z ∈ supp (Sum.inl i) then smd supp a len P D l (Sum.inl (Sum.inl i)) else 0) +
        ∑ x : C, (if z ∈ supp (Sum.inr x) then smd supp a len P D l (Sum.inl (Sum.inr (Sum.inl x))) else 0) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have j1 : ∑ v : A0Var R, (if ∃ w ∈ (frP supp a len P D).F.G.psuppG (Sum.inl (Sum.inr (Sum.inr (Sum.inl v)))), own w = z then
        smd supp a len P D l (Sum.inl (Sum.inr (Sum.inr (Sum.inl v)))) else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [(smd_junk supp a len P D l v).1, ite_self]
    have j2 : ∑ B : Empty ⊕ Empty ⊕ A0Var R ⊕ Empty ⊕ Empty, (if ∃ w ∈ (frP supp a len P D).F.G.psuppG (Sum.inr B), own w = z then
        smd supp a len P D l (Sum.inr B) else 0) = 0 := by
      refine Finset.sum_eq_zero fun B _ => ?_
      rcases B with e | e | v | e | e
      · exact e.elim
      · exact e.elim
      · have hj := (smd_junk supp a len P D l v).2
        split_ifs
        · exact hj
        · rfl
      · exact e.elim
      · exact e.elim
    have j3 : ∑ B : Empty, (if ∃ w ∈ (frP supp a len P D).F.G.psuppG (Sum.inl (Sum.inr (Sum.inr (Sum.inr B)))), own w = z then
        smd supp a len P D l (Sum.inl (Sum.inr (Sum.inr (Sum.inr B)))) else 0) = 0 := Finset.sum_eq_zero fun B _ => B.elim
    have j4 : ∑ i : Fin n, (if ∃ v ∈ (frP supp a len P D).F.G.psuppG (Sum.inl (Sum.inl i)), own v = z then
        smd supp a len P D l (Sum.inl (Sum.inl i)) else 0) =
        ∑ i : Fin n, (if z ∈ supp (Sum.inl i) then smd supp a len P D l (Sum.inl (Sum.inl i)) else 0) :=
      Finset.sum_congr rfl fun i _ => if_congr (hlab (supp (Sum.inl i))) rfl rfl
    have j5 : ∑ x : C, (if ∃ v ∈ (frP supp a len P D).F.G.psuppG (Sum.inl (Sum.inr (Sum.inl x))), own v = z then
        smd supp a len P D l (Sum.inl (Sum.inr (Sum.inl x))) else 0) =
        ∑ x : C, (if z ∈ supp (Sum.inr x) then smd supp a len P D l (Sum.inl (Sum.inr (Sum.inl x))) else 0) :=
      Finset.sum_congr rfl fun x _ => if_congr (hlab (supp (Sum.inr x))) rfl rfl
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) j4 (congrArg₂ (· + ·) j5 (congrArg₂ (· + ·) j1 j3))) j2).trans ?_
    simp only [add_zero]
  rw [hsplit]
  have hm : ∑ i : Fin n, (if z ∈ supp (Sum.inl i) then smd supp a len P D l (Sum.inl (Sum.inl i)) else 0) ≤ P.ε₂ := by
    by_cases hz : ∃ i, z ∈ supp (Sum.inl i)
    · obtain ⟨i0, hi0⟩ := hz
      rw [Finset.sum_eq_single i0]
      · rw [if_pos hi0]
        exact (smd_mark supp a len P D hN i0).2
      · intro i _ hi
        rw [if_neg]
        exact fun hzi => Finset.disjoint_left.mp (h.marks_disj i i0 hi) hzi hi0
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun i _ => if_neg fun hi => hz ⟨i, hi⟩]
      exact hN.e2.le
  have hx : ∑ x : C, (if z ∈ supp (Sum.inr x) then smd supp a len P D l (Sum.inl (Sum.inr (Sum.inl x))) else 0) ≤ P.ε₂ := by
    refine le_trans ?_ hN.eps
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum fun x _ => (smd_core supp a len P D hN h.a_nonneg x).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.sums z) (Real.exp_pos _).le
  linarith

/-- (C) THE SUMS of the plain gas in the form the gas lemma asks. -/
theorem cstar_plain {μ K ν κ₀ η ε : ℝ} {c : Fin n → ℝ} {l : Let} (hN : Num P l μ K ν κ₀ η ε D)
    (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) :
    PJ113J.CstarJ (frP supp a len P D) (JpP supp a len P D) P (Lsp l D) (Kl P) (Cl supp a len P D) := by
  have hcube := sum_cube Q supp rem φ a len P D hN h
  have hnn := smd_nonneg supp a len P D hN h.a_nonneg
  refine PJ175G.G12J_PJ175 _ _ P (Lsp l D) (Kl P) _ (Vb P D) hN.e2 hN.gam le_rfl ?_ (psupp_ne supp a len P D h.supp_ne) ?_ ⟨?_, ?_, ?_⟩
  · rintro ((i | x | v | e) | (e | e | v | e | e))
    · exact mul_nonneg hN.e2.le (Real.exp_pos _).le
    · exact mul_nonneg (h.a_nonneg x) (Real.exp_pos _).le
    · exact mul_nonneg le_rfl (Real.exp_pos _).le
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact mul_nonneg le_rfl (Real.exp_pos _).le
    · exact e.elim
    · exact e.elim
  · intro u
    have := RecB.GenPK110.GTiT125.card_dVar_ball_le D P.NVar hN.NV u
    show ((univ.filter fun v => dVar u v ≤ D).card : ℝ) ≤ (P.NVar : ℝ) * (2 * (D : ℝ) + 1) ^ 3
    exact_mod_cast this
  · intro w
    refine le_trans ?_ (hcube (own w))
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, (Finset.mem_filter.mp hA).2, rfl⟩)
      fun A _ _ => hnn A
  · intro z
    refine le_trans (le_of_eq ?_) (hcube z)
    rw [← Finset.sum_filter]
    rfl
  · intro z
    refine le_of_eq (Finset.sum_eq_zero fun A hA => ?_)
    exact absurd (Finset.mem_filter.mp hA).2 (Finset.notMem_empty z)


/-- the connecting graph of a support, on labels. -/
theorem graph_lab (T : Finset (Cube R)) (m : ℕ) (E : Finset (Cube R × Cube R)) (hE : ∑ e ∈ E, dT e.1 e.2 ≤ m)
    (hc : ∀ z ∈ T, ∀ y ∈ T, Relation.ReflTransGen (fun s t => (s, t) ∈ E ∨ (t, s) ∈ E) z y) :
    ∃ E' : Finset (A0Var R × A0Var R), ∑ e ∈ E', dInf e.1 e.2 ≤ m ∧ ∀ u ∈ lab T, ∀ v ∈ lab T,
      Relation.ReflTransGen (fun s t => (s, t) ∈ E' ∨ (t, s) ∈ E') u v := by
  let f : Cube R × Cube R → A0Var R × A0Var R := fun e => (Sum.inl e.1, Sum.inl e.2)
  let g : A0Var R → A0Var R × A0Var R := fun u => (Sum.inl (own u), u)
  refine ⟨E.image f ∪ (lab T).image g, ?_, ?_⟩
  · have h1 : ∑ e ∈ E.image f, dInf e.1 e.2 ≤ m := by
      rw [Finset.sum_image]
      · exact hE
      · intro e _ e' _ h
        have h1 := Sum.inl.inj (Prod.ext_iff.mp h).1
        have h2 := Sum.inl.inj (Prod.ext_iff.mp h).2
        exact Prod.ext h1 h2
    have h2 : ∑ e ∈ (lab T).image g, dInf e.1 e.2 = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
      exact RecB.GenPK80.GTiIface.dT_self (own u)
    have hU := Finset.sum_union_inter (s₁ := E.image f) (s₂ := (lab T).image g) (f := fun e => dInf e.1 e.2)
    rw [h2] at hU
    omega
  · intro u hu v hv
    have hu' := (mem_lab T u).mp hu
    have hv' := (mem_lab T v).mp hv
    have h1 : Relation.ReflTransGen (fun s t => (s, t) ∈ E.image f ∪ (lab T).image g ∨ (t, s) ∈ E.image f ∪ (lab T).image g)
        (Sum.inl (own u)) (Sum.inl (own v)) := by
      refine Relation.ReflTransGen.lift (fun z : Cube R => (Sum.inl z : A0Var R)) (fun s t hst => ?_) _ _ (hc _ hu' _ hv')
      rcases hst with h | h
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
    have h2 : Relation.ReflTransGen (fun s t => (s, t) ∈ E.image f ∪ (lab T).image g ∨ (t, s) ∈ E.image f ∪ (lab T).image g)
        u (Sum.inl (own u)) :=
      Relation.ReflTransGen.single (Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)))
    have h3 : Relation.ReflTransGen (fun s t => (s, t) ∈ E.image f ∪ (lab T).image g ∨ (t, s) ∈ E.image f ∪ (lab T).image g)
        (Sum.inl (own v)) v :=
      Relation.ReflTransGen.single (Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)))
    exact (h2.trans h1).trans h3

/-- the logarithmic coefficient of a good gas decays along trees. -/
theorem logCoeff_plain (hn : 2 ≤ n) {μ K ν κ₀ η ε : ℝ} {c : Fin n → ℝ} {l : Let} (hN : Num P l μ K ν κ₀ η ε D)
    (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) :
    ‖PJ113J.logCoeffJ (frP supp a len P D) (JpP supp a len P D)
        (Mom (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l)‖ ≤
      (∏ i, P.C * Real.exp (P.a * ((lab (supp (Sum.inl i))).card : ℝ)) * c i) *
        RecB.GenP1663.BprimeT.treeSum fun i j =>
          Real.exp (-P.mG * (RecB.GenPK80.GTiIface.setDist dInf (lab (supp (Sum.inl i))) (lab (supp (Sum.inl j))) : ℝ)) := by
  have hact := fun X => act_le Q supp rem φ a len P D h l hN.ok hN.vol hN.lam hN.th.le (Lsp l D) rfl hN.nu hN.a X
  have hgeo := frF_geom (fun i => supp (Sum.inl i)) C (fun x => supp (Sum.inr x)) a len P D hN.NV (fun i => h.supp_ne _)
    (fun i j hij => h.marks_disj i j hij) (fun x => h.supp_ne _) (fun x => by
      obtain ⟨E, hE, hc⟩ := h.graph x
      exact graph_lab (supp (Sum.inr x)) (len x) E hE hc)
  have hnumJ : PJ113J.NumJ P (Kl P) (JpP supp a len P D).H := by
    refine ⟨le_rfl, ?_, le_rfl, ?_, hN.hop⟩
    · show 0 ≤ 2 * P.ε₂
      linarith [hN.e2]
    · show ((0 : ℕ) : ℝ) * _ ≤ (0 : ℝ)
      rw [Nat.cast_zero, zero_mul]
  exact PJ149T.G16J_PJ149 (frP supp a len P D) P (Lsp l D) (JpP supp a len P D) _ (Cl supp a len P D) (Kl P) (fun _ => ∅) c hn
    hN.numG hN.numS hnumJ hgeo (frF_ball _ C _ a len P D (Lsp l D) hN.NV) (frF_cover _ C _ a len P D) ⟨fun X _ => hact X, fun X _ => hact X⟩
    (frF_weights _ C _ a len P D h.a_nonneg _ rfl) (cstar_plain Q supp rem φ a len P D hN h)
    ⟨fun _ _ hJ => Or.inl hJ, fun _ => Nat.zero_le _, fun _ _ hq => absurd hq (Finset.notMem_empty _)⟩ h.c_nonneg

end plain


/-- **TWO MARKS**: in a good gas the truncated two-point function decays in the distance of the marks. -/
theorem two_point {C : Type} [Fintype C] (Q : Matrix (A0Var R) (A0Var R) ℝ) (supp : Fin 2 ⊕ C → Finset (Cube R))
    (rem : Fin 2 ⊕ C → Finset (A0Var R)) (φ : Finset (Fin 2 ⊕ C) → (A0Var R → ℝ) → ℂ) (a : C → ℝ) (len : C → ℕ) (P : GGParams)
    (D : ℕ) {μ K ν κ₀ η ε : ℝ} {c : Fin 2 → ℝ} {l : Let} (hN : Num P l μ K ν κ₀ η ε D)
    (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) :
    ‖ZB D Q supp rem φ Finset.univ / ZB D Q supp rem φ ∅ -
        ZB D Q supp rem φ {0} / ZB D Q supp rem φ ∅ * (ZB D Q supp rem φ {1} / ZB D Q supp rem φ ∅)‖ ≤
      (P.C * Real.exp (P.a * ((lab (supp (Sum.inl 0))).card : ℝ)) * c 0) *
        (P.C * Real.exp (P.a * ((lab (supp (Sum.inl 1))).card : ℝ)) * c 1) *
        Real.exp (-P.mG * (RecB.GenPK80.GTiIface.setDist dInf (lab (supp (Sum.inl 0))) (lab (supp (Sum.inl 1))) : ℝ)) := by
  have h1 := logCoeff_plain Q supp rem φ a len P D le_rfl hN h
  have e : PJ113J.logCoeffJ (frP supp a len P D) (JpP supp a len P D)
      (Mom (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l) =
      ZB D Q supp rem φ Finset.univ / ZB D Q supp rem φ ∅ -
        ZB D Q supp rem φ {0} / ZB D Q supp rem φ ∅ * (ZB D Q supp rem φ {1} / ZB D Q supp rem φ ∅) := by
    unfold PJ113J.logCoeffJ
    simp only [ZBJ_up Q supp rem φ a len P D h.supp_ne l]
    exact partSum_two fun B => ZB D Q supp rem φ B / ZB D Q supp rem φ ∅
  rw [e] at h1
  have hC : 0 < P.C := by
    show 0 < 4 * Real.exp (P.ν / 2 * (P.D₀ + 1)) / P.ε₂
    exact div_pos (by positivity) hN.e2
  refine h1.trans ?_
  rw [Fin.prod_univ_two]
  refine mul_le_mul_of_nonneg_left (treeSum_two_le _ (Real.exp_pos _).le) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (h.c_nonneg 0))
    (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (h.c_nonneg 1))

end datum



/-! ## PART 8: the numbers exist for every class -/

section numbers

/-- the letters of the gas lemma. -/
def Pp (δ nu Rp p GΓ : ℝ) : GGParams :=
  { ν := nu, K := 2 / δ ^ 2, M₁ := 1.557e7, Rp := Rp, p := p, η₁ := 0, GΓ := GΓ, cρ := 0, Lab := 1, δF := 0, NVar := 4,
    mG := nu / 1000 }

theorem ten_pow_le (m : ℕ) : (10 : ℝ) ^ m ≤ Real.exp (5 / 2 * m) := by
  have h10 : (10 : ℝ) ≤ Real.exp (5 / 2) := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h6 : (10 : ℝ) ^ 2 ≤ Real.exp (5 / 2) ^ 2 := by
      rw [h5]
      calc (10 : ℝ) ^ 2 ≤ 2.7 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
    exact le_of_sq_le_sq h6 (Real.exp_pos _).le
  calc (10 : ℝ) ^ m ≤ Real.exp (5 / 2) ^ m := pow_le_pow_left₀ (by norm_num) h10 m
    _ = Real.exp (5 / 2 * m) := by rw [← Real.exp_nat_mul]; ring_nf

theorem num_big {t : ℝ} (ht : 1200000 ≤ t) (m : ℕ) (hm : (m : ℝ) = 355000) :
    (10 : ℝ) ^ m * (128 * t + 129) ^ 3 ≤ 256 * Real.exp t := by
  have h1 := ten_pow_le m
  rw [hm] at h1
  have hs : 128 * t + 129 ≤ Real.exp (t / 12) := by
    have := Real.quadratic_le_exp_of_nonneg (x := t / 12) (by linarith)
    nlinarith
  have hs0 : 0 ≤ 128 * t + 129 := by linarith
  have h3 : (128 * t + 129) ^ 3 ≤ Real.exp (t / 4) := by
    calc (128 * t + 129) ^ 3 ≤ Real.exp (t / 12) ^ 3 := pow_le_pow_left₀ hs0 hs 3
      _ = Real.exp (t / 4) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (10 : ℝ) ^ m * (128 * t + 129) ^ 3 ≤ Real.exp (5 / 2 * 355000) * Real.exp (t / 4) :=
        mul_le_mul h1 h3 (pow_nonneg hs0 3) (Real.exp_pos _).le
    _ = Real.exp (5 / 2 * 355000 + t / 4) := (Real.exp_add _ _).symm
    _ ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 256 * Real.exp t := by linarith [Real.exp_pos t]

/-- the constants of the basic cluster bound that do not depend on the free letters. -/
def Cg0 : ℝ :=
  |(star ⟨1, 1, 1, 1⟩).K₁p| + |(star ⟨1, 1, 1, 1⟩).Ckp| + |(star ⟨1, 1, 1, 1⟩).Ginv| + |(star ⟨1, 1, 1, 1⟩).CM| +
    |(star ⟨1, 1, 1, 1⟩).FK2p| + 1

/-- the sensitivity constant of the basic cluster bound at these constants. -/
def ks0 : ℝ := (star ⟨1, 1, 1, Cg0⟩).κs

theorem Cg0_pos : 0 < Cg0 := by unfold Cg0; positivity

theorem ks0_pos : 0 < ks0 := by
  unfold ks0 PRF1P.DataA.κs PRF1P.DataA.cinv PRF1P.DataA.δp PRF1P.DataA.θE PRF1P.DataA.δp star
  have := Cg0_pos
  simp only [lt_min_iff]
  norm_num
  exact this

theorem ks0_le : ks0 ≤ 1 := min_le_left _ _

theorem gen_ok (l : Let) (hl : l.Cg = Cg0) : ((star l).K₁p ≤ l.Cg ∧ (star l).Ckp ≤ l.Cg ∧ (star l).Ginv ≤ l.Cg ∧ (star l).CM ≤ l.Cg) ∧
    (star l).FK2p ≤ l.Cg := by
  have e1 : (star l).K₁p = (star ⟨1, 1, 1, 1⟩).K₁p := rfl
  have e2 : (star l).Ckp = (star ⟨1, 1, 1, 1⟩).Ckp := rfl
  have e3 : (star l).Ginv = (star ⟨1, 1, 1, 1⟩).Ginv := rfl
  have e4 : (star l).CM = (star ⟨1, 1, 1, 1⟩).CM := rfl
  have e5 : (star l).FK2p = (star ⟨1, 1, 1, 1⟩).FK2p := rfl
  rw [e1, e2, e3, e4, e5, hl]
  unfold Cg0
  have a1 := abs_nonneg (star ⟨1, 1, 1, 1⟩).K₁p
  have a2 := abs_nonneg (star ⟨1, 1, 1, 1⟩).Ckp
  have a3 := abs_nonneg (star ⟨1, 1, 1, 1⟩).Ginv
  have a4 := abs_nonneg (star ⟨1, 1, 1, 1⟩).CM
  have a5 := abs_nonneg (star ⟨1, 1, 1, 1⟩).FK2p
  have b1 := le_abs_self (star ⟨1, 1, 1, 1⟩).K₁p
  have b2 := le_abs_self (star ⟨1, 1, 1, 1⟩).Ckp
  have b3 := le_abs_self (star ⟨1, 1, 1, 1⟩).Ginv
  have b4 := le_abs_self (star ⟨1, 1, 1, 1⟩).CM
  have b5 := le_abs_self (star ⟨1, 1, 1, 1⟩).FK2p
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith

theorem ks_eq (l : Let) (hl : l.Cg = Cg0) : (star l).κs = ks0 := by
  have : (star l).κs = (star ⟨1, 1, 1, l.Cg⟩).κs := rfl
  rw [this, hl]
  rfl

theorem theta_eq (δ nu Rp p GΓ Cg : ℝ) :
    (star ⟨δ, (4 * (4 * Rp + 1) ^ 3)⁻¹, nu, Cg⟩).θ₀ = (Pp δ nu Rp p GΓ).θ₀ := by
  show Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) / (1.557e7 * (2 / δ ^ 2 * Real.exp (3 * nu)) * 4 * PRF1P.Ssum (nu / 2)) =
    Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) / (1.557e7 * (2 / δ ^ 2 * Real.exp (3 * nu)) * ((4 : ℕ) : ℝ) *
      RecB.GenPK80.GTiIface.Params.Smu (nu / 2))
  rw [Nat.cast_ofNat]
  rfl

/-- the small letter θ₀: positive, and at most nu³/10⁸. -/
theorem theta_small {δ nu Rp : ℝ} (p GΓ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hnu : 0 < nu) (hRp : 13 ≤ Rp) :
    0 < (Pp δ nu Rp p GΓ).θ₀ ∧ (Pp δ nu Rp p GΓ).θ₀ ≤ nu ^ 3 / 10 ^ 8 ∧
      0 < Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) ∧ Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) ≤ 1 := by
  have hq : 0 < (4 * (4 * Rp + 1) ^ 3)⁻¹ := by positivity
  have hq1 : (4 * (4 * Rp + 1) ^ 3)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have : (1 : ℝ) ≤ (4 * Rp + 1) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have hk0 : 0 < Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) := Real.sqrt_pos.mpr (by linarith)
  have hk1 : Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) ≤ 1 := by
    refine (Real.sqrt_le_sqrt (show (4 * (4 * Rp + 1) ^ 3)⁻¹ / 2 ≤ 1 by linarith)).trans (le_of_eq Real.sqrt_one)
  have hS : (2 / nu) ^ 3 ≤ RecB.GenPK80.GTiIface.Params.Smu (nu / 2) := by
    have h := RecB.GenPK112.GTiLet4.Smu_ge (μ := nu / 2) (by linarith)
    have e : 1 / (nu / 2) = 2 / nu := by field_simp
    rwa [e] at h
  have hKp : 2 ≤ 2 / δ ^ 2 * Real.exp (3 * nu) := by
    have h1 : (2 : ℝ) ≤ 2 / δ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hδ 2)]
      have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
      linarith
    have h2 : 1 ≤ Real.exp (3 * nu) := Real.one_le_exp (by linarith)
    nlinarith
  have e : (Pp δ nu Rp p GΓ).θ₀ = Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) /
      (1.557e7 * (2 / δ ^ 2 * Real.exp (3 * nu)) * 4 * RecB.GenPK80.GTiIface.Params.Smu (nu / 2)) := by
    show Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) / (1.557e7 * (2 / δ ^ 2 * Real.exp (3 * nu)) * ((4 : ℕ) : ℝ) *
      RecB.GenPK80.GTiIface.Params.Smu (nu / 2)) = _
    rw [Nat.cast_ofNat]
  have hcube : (0 : ℝ) < (2 / nu) ^ 3 := by positivity
  have hS0 : 0 < RecB.GenPK80.GTiIface.Params.Smu (nu / 2) := lt_of_lt_of_le hcube hS
  have hden : (10 : ℝ) ^ 8 / nu ^ 3 ≤ 1.557e7 * (2 / δ ^ 2 * Real.exp (3 * nu)) * 4 * RecB.GenPK80.GTiIface.Params.Smu (nu / 2) := by
    have h1 : (1.557e7 : ℝ) * 2 * 4 ≤ 1.557e7 * (2 / δ ^ 2 * Real.exp (3 * nu)) * 4 := by nlinarith
    calc (10 : ℝ) ^ 8 / nu ^ 3 ≤ 1.557e7 * 2 * 4 * (2 / nu) ^ 3 := by
          rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hnu 3)]
          norm_num
      _ ≤ _ := mul_le_mul h1 hS hcube.le (by positivity)
  have hd0 : 0 < (10 : ℝ) ^ 8 / nu ^ 3 := by positivity
  rw [e]
  refine ⟨div_pos hk0 (lt_of_lt_of_le hd0 hden), ?_, hk0, hk1⟩
  calc _ ≤ 1 / ((10 : ℝ) ^ 8 / nu ^ 3) := div_le_div₀ zero_le_one hk1 hd0 hden
    _ = nu ^ 3 / 10 ^ 8 := one_div_div _ _

/-- the letter D₀ lies between 2t/nu + 1 and 2t/nu + 2, t = log(1/θ₀). -/
theorem D0_bounds {δ nu Rp p GΓ : ℝ} (hnu : 0 < nu) (ht : 0 ≤ Real.log (1 / (Pp δ nu Rp p GΓ).θ₀)) :
    2 * Real.log (1 / (Pp δ nu Rp p GΓ).θ₀) / nu + 1 ≤ ((Pp δ nu Rp p GΓ).D₀ : ℝ) ∧
      ((Pp δ nu Rp p GΓ).D₀ : ℝ) ≤ 2 * Real.log (1 / (Pp δ nu Rp p GΓ).θ₀) / nu + 2 := by
  have e : ((Pp δ nu Rp p GΓ).D₀ : ℝ) = (⌈2 * Real.log (1 / (Pp δ nu Rp p GΓ).θ₀) / nu⌉₊ : ℝ) + 1 := by
    show ((⌈2 * Real.log (1 / (Pp δ nu Rp p GΓ).θ₀) / nu⌉₊ + 1 : ℕ) : ℝ) = _
    push_cast
    rfl
  have h0 : 0 ≤ 2 * Real.log (1 / (Pp δ nu Rp p GΓ).θ₀) / nu := by positivity
  rw [e]
  exact ⟨by linarith [Nat.le_ceil (2 * Real.log (1 / (Pp δ nu Rp p GΓ).θ₀) / nu)], by linarith [Nat.ceil_lt_add_one h0]⟩

theorem hop_ok {nu d : ℝ} (h1 : 0 < nu) (h2 : 0 ≤ d) :
    Real.exp (4 * (nu / 1000) * (32 * d + 1)) ≤ 4 * Real.exp (nu / 2 * (d + 1)) := by
  have h0 := mul_nonneg h1.le h2
  have h : Real.exp (4 * (nu / 1000) * (32 * d + 1)) ≤ Real.exp (nu / 2 * (d + 1)) := Real.exp_le_exp.mpr (by nlinarith)
  linarith [Real.exp_pos (nu / 2 * (d + 1))]

theorem lam_ok {x η : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 100) (hη : 4 * x ≤ η) :
    (1 + x) * (1 + 4 * x ^ 2) * (1 + x) / (1 - x) ≤ 1 + η := by
  rw [div_le_iff₀ (by linarith)]
  have h1 : (1 + x) * (1 + 4 * x ^ 2) * (1 + x) ≤ (1 + 4 * x) * (1 - x) := by
    have e : (1 + 4 * x) * (1 - x) - (1 + x) * (1 + 4 * x ^ 2) * (1 + x) = x * (1 - x * (9 + 8 * x + 4 * x ^ 2)) := by ring
    have h2 : x * (9 + 8 * x + 4 * x ^ 2) ≤ 1 := by
      have h3 : 9 + 8 * x + 4 * x ^ 2 ≤ 10 := by nlinarith
      nlinarith
    have h4 : 0 ≤ x * (1 - x * (9 + 8 * x + 4 * x ^ 2)) := mul_nonneg hx0 (by linarith)
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

theorem pay_ok {VC e2 a g q : ℝ} (h1 : g * (3 * e2) ≤ 3 * (a / 8)) (h2 : 2 * VC * e2 ≤ q) (h3 : q ≤ 1 / 100 * a) (ha : 0 < a) :
    3 * VC * e2 + a / 2 + g * (3 * e2) + VC * (2 * e2) ≤ a := by
  have e : VC * e2 ≤ a / 200 := by linarith
  have e' : 3 * VC * e2 + a / 2 + g * (3 * e2) + VC * (2 * e2) = 5 * (VC * e2) + a / 2 + g * (3 * e2) := by ring
  rw [e']
  linarith

set_option maxHeartbeats 12000000 in
/-- **THE NUMBERS EXIST**: for every class (μ, K, ν, κ₀) there are letters, a distance D and a size ε > 0 of the prices. -/
theorem exists_num {μ K ν κ₀ η : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hκ : 0 < κ₀) (hη : 0 < η) :
    ∃ (P : GGParams) (l : Let) (D : ℕ) (ε : ℝ), 0 < ε ∧ Num P l μ K ν κ₀ η ε D := by
  -- the floor letter
  obtain ⟨δ, hδ0, hδ399, hδμ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (10 : ℝ) ^ (-(399 : ℤ)) ∧ δ ^ 2 ≤ μ ∧ K ≤ 2 / δ ^ 2 := by
    have h1 : (0 : ℝ) < (10 : ℝ) ^ (-(399 : ℤ)) := by positivity
    have h2 : 0 < 1 / (|K| + 1) := by positivity
    refine ⟨min ((10 : ℝ) ^ (-(399 : ℤ))) (min μ (1 / (|K| + 1))), lt_min h1 (lt_min hμ h2), min_le_left _ _, ?_, ?_⟩
    all_goals
      set d := min ((10 : ℝ) ^ (-(399 : ℤ))) (min μ (1 / (|K| + 1))) with hd
      have hd0 : 0 < d := lt_min h1 (lt_min hμ h2)
      have hd1 : d ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by
        rw [div_le_one (by positivity)]
        linarith [abs_nonneg K]))
      have hdd : d ^ 2 ≤ d := by nlinarith
    · exact hdd.trans ((min_le_right _ _).trans (min_le_left _ _))
    · have h3 : d ≤ 1 / (|K| + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h4 : d * (|K| + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h3
      rw [le_div_iff₀ (pow_pos hd0 2)]
      have h5 : K ≤ |K| := le_abs_self K
      have h6 : 0 ≤ |K| := abs_nonneg K
      nlinarith [pow_pos hd0 2]
  have hδ1 : δ ≤ 1 := hδ399.trans (by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by norm_num)))
  -- the volume letter
  obtain ⟨Rp, hRp, hRpκ⟩ : ∃ Rp : ℝ, 13 ≤ Rp ∧ 1 / κ₀ ≤ Rp := ⟨max 13 (1 / κ₀), le_max_left _ _, le_max_right _ _⟩
  set a : ℝ := (4 * (4 * Rp + 1) ^ 3)⁻¹ with ha
  have hR3 : (148877 : ℝ) ≤ (4 * Rp + 1) ^ 3 := by
    calc (148877 : ℝ) = 53 ^ 3 := by norm_num
      _ ≤ (4 * Rp + 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have ha0 : 0 < a := by positivity
  have ha2 : a ≤ 2e-6 := by
    rw [ha, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith
  have ha1 : a ≤ 1 := ha2.trans (by norm_num)
  have ha4 : 4 * a ≤ κ₀ := by
    have h1 : 4 * a = ((4 * Rp + 1) ^ 3)⁻¹ := by
      rw [ha, mul_inv]
      ring
    have h2 : 1 / κ₀ ≤ (4 * Rp + 1) ^ 3 := by
      have : (4 * Rp + 1) ≤ (4 * Rp + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    rw [h1, inv_le_comm₀ (by positivity) hκ, ← one_div]
    exact h2
  -- the rate
  obtain ⟨nu, hnu, hnu1, hnuT, hnuν, hnuδ, hnus, hnuκη, hnua⟩ : ∃ nu : ℝ, 0 < nu ∧ nu ≤ 1 ∧ nu ≤ Real.exp (-1200000) ∧ nu ≤ ν ∧
      nu ≤ δ ^ 2 / (6 * 7.70e4) ∧ nu ≤ (10 : ℝ) ^ (-(800 : ℤ)) * ks0 ^ 2 ∧ nu ≤ min κ₀ η ∧ nu ≤ a * ks0 / 256 := by
    have h1 : 0 < δ ^ 2 / (6 * 7.70e4) := by positivity
    have h2 : 0 < (10 : ℝ) ^ (-(800 : ℤ)) * ks0 ^ 2 := mul_pos (by positivity) (pow_pos ks0_pos 2)
    have h3 : 0 < a * ks0 / 256 := div_pos (mul_pos ha0 ks0_pos) (by norm_num)
    refine ⟨min 1 (min (Real.exp (-1200000)) (min ν (min (δ ^ 2 / (6 * 7.70e4)) (min ((10 : ℝ) ^ (-(800 : ℤ)) * ks0 ^ 2)
      (min (min κ₀ η) (a * ks0 / 256)))))), ?_, min_le_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min one_pos (lt_min (Real.exp_pos _) (lt_min hν (lt_min h1 (lt_min h2 (lt_min (lt_min hκ hη) h3)))))
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
  have hnuκ : nu ≤ κ₀ := hnuκη.trans (min_le_left _ _)
  have hnuη : nu ≤ η := hnuκη.trans (min_le_right _ _)
  -- θ₀, t = log (1/θ₀), D₀, ε₂: none of them depends on p and GΓ
  obtain ⟨hθ0, hθs, hk0, hk1⟩ := theta_small (δ := δ) (nu := nu) (Rp := Rp) 1 0 hδ0 hδ1 hnu hRp
  set θ : ℝ := (Pp δ nu Rp 1 0).θ₀ with hθ
  set k : ℝ := Real.sqrt ((4 * (4 * Rp + 1) ^ 3)⁻¹ / 2) with hk
  have hnu3 : nu ^ 3 ≤ nu := by nlinarith [pow_pos hnu 2]
  have hθnu : θ ≤ nu / 10 ^ 8 := hθs.trans (by
    rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10 ^ 8)]
    exact hnu3)
  have hθ1 : θ ≤ 1 := hθnu.trans (by
    rw [div_le_one (by norm_num : (0 : ℝ) < 10 ^ 8)]
    exact hnu1.trans (by norm_num))
  set t : ℝ := Real.log (1 / θ) with ht
  have hexpt : Real.exp t = 1 / θ := Real.exp_log (by positivity)
  have hθt : θ = Real.exp (-t) := by rw [Real.exp_neg, hexpt, one_div, inv_inv]
  have htbig : 1200000 ≤ t := by
    rw [ht, Real.le_log_iff_exp_le (by positivity)]
    have h1 : θ ≤ Real.exp (-1200000) := hθnu.trans ((div_le_self hnu.le (by norm_num)).trans hnuT)
    rw [Real.exp_neg] at h1
    rw [le_div_iff₀ hθ0]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1200000).le
    rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h2
  obtain ⟨hd1, hd2⟩ := D0_bounds (δ := δ) (nu := nu) (Rp := Rp) (p := 1) (GΓ := 0) hnu (by rw [← hθ, ← ht]; linarith)
  rw [← hθ, ← ht] at hd1 hd2
  set d : ℕ := (Pp δ nu Rp 1 0).D₀ with hd
  have hnud : 2 * t ≤ nu * (d : ℝ) := by
    have h1 : 2 * t / nu ≤ (d : ℝ) := by linarith
    rw [div_le_iff₀ hnu] at h1
    linarith
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hdge : 1 / nu ≤ (d : ℝ) := by
    rw [div_le_iff₀ hnu]
    linarith
  -- lattice sums
  set S4 : ℝ := RecB.GenPK80.GTiIface.Params.Smu (nu / 4) with hS4d
  set S8 : ℝ := RecB.GenPK80.GTiIface.Params.Smu (nu / 8) with hS8d
  have hS4 : (4 / nu) ^ 3 ≤ S4 := by
    have h := RecB.GenPK112.GTiLet4.Smu_ge (μ := nu / 4) (by linarith)
    have e : 1 / (nu / 4) = 4 / nu := by field_simp
    rwa [e] at h
  have hS41 : 1 ≤ S4 := RecB.GenPK112.GTiLet4.one_le_Smu (by linarith)
  have hS80 : 0 ≤ S8 := RecB.GenPK110.GTiT125.smu_nonneg _
  have hS8 : S8 ≤ (17 / nu) ^ 3 := by
    have h : S8 ≤ (1 + 2 / (nu / 8)) ^ 3 := (PRF1P.ssumBound_P1G2 (nu / 8) (by linarith)).2.2
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
    have e : 2 / (nu / 8) = 16 / nu := by field_simp; norm_num
    rw [e]
    have h1 : 1 ≤ 1 / nu := by rw [le_div_iff₀ hnu]; linarith
    have h2 : 17 / nu = 1 / nu + 16 / nu := by ring
    rw [h2]
    linarith
  -- the volume constants
  set VD : ℝ := 4 * (2 * (d : ℝ) + 1) ^ 3 with hVD
  set VC : ℝ := 4 * (2 * (32 * (d : ℝ)) + 1) ^ 3 with hVC
  set G : ℝ := θ⁻¹ * 4 * S4 with hG
  have hG0 : 0 < G := by positivity
  have hVD0 : 0 < VD := by positivity
  have hVC0 : 0 < VC := by positivity
  have hVV : VD ≤ VC := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by norm_num)
  set e2 : ℝ := a / (8 * (VD + G)) with he2
  have he20 : 0 < e2 := by positivity
  have hGe : G * e2 ≤ a / 8 := by
    rw [he2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos ha0 hVD0]
  have he21 : e2 ≤ 1 := by
    rw [he2, div_le_one (by positivity)]
    have : 4 ≤ VD := by
      have : (1 : ℝ) ≤ (2 * (d : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 355000 := ⟨_, rfl⟩
  have hten : (10 : ℝ) ^ (-355000 : ℤ) = ((10 : ℝ) ^ m)⁻¹ := by
    rw [show (-355000 : ℤ) = -((m : ℕ) : ℤ) by rw [hm]; rfl, zpow_neg, zpow_natCast]
  have h10m : (100 : ℝ) ≤ (10 : ℝ) ^ m := by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ m := pow_le_pow_right₀ (by norm_num) (by rw [hm]; norm_num)
  have h10m0 : (0 : ℝ) < (10 : ℝ) ^ m := by linarith
  have hVG : (10 : ℝ) ^ m * VC ≤ 4 * G := by
    have hb := num_big htbig m (by rw [hm]; norm_num)
    have h1 : 2 * (32 * (d : ℝ)) + 1 ≤ (128 * t + 129) / nu := by
      rw [le_div_iff₀ hnu]
      have h2 : (d : ℝ) * nu ≤ 2 * t + 2 * nu := by
        have := mul_le_mul_of_nonneg_right hd2 hnu.le
        rw [add_mul, div_mul_cancel₀ _ hnu.ne'] at this
        exact this
      nlinarith
    have h3 : VC ≤ 4 * ((128 * t + 129) / nu) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) (by norm_num)
    have h4 : 256 * Real.exp t / nu ^ 3 ≤ G := by
      have h5 : θ⁻¹ = Real.exp t := by rw [hexpt, one_div]
      rw [hG, h5]
      calc 256 * Real.exp t / nu ^ 3 = Real.exp t * 4 * (4 / nu) ^ 3 := by rw [div_pow]; ring
        _ ≤ Real.exp t * 4 * S4 := mul_le_mul_of_nonneg_left hS4 (by positivity)
    calc (10 : ℝ) ^ m * VC ≤ (10 : ℝ) ^ m * (4 * ((128 * t + 129) / nu) ^ 3) := mul_le_mul_of_nonneg_left h3 h10m0.le
      _ = 4 * ((10 : ℝ) ^ m * (128 * t + 129) ^ 3 / nu ^ 3) := by rw [div_pow]; ring
      _ ≤ 4 * (256 * Real.exp t / nu ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_div_of_nonneg_right hb (pow_pos hnu 3).le
      _ ≤ 4 * G := mul_le_mul_of_nonneg_left h4 (by norm_num)
  have hK1 : 2 * VC * e2 ≤ ((10 : ℝ) ^ m)⁻¹ * a := by
    have h1 : e2 ≤ a / (8 * G) := div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
    calc 2 * VC * e2 ≤ 2 * VC * (a / (8 * G)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((10 : ℝ) ^ m)⁻¹ * a * (((10 : ℝ) ^ m * VC) / (4 * G)) := by field_simp; ring
      _ ≤ ((10 : ℝ) ^ m)⁻¹ * a * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact hVG
      _ = _ := mul_one _
  -- the last two letters
  obtain ⟨p, hp⟩ : ∃ p : ℝ, 101 / 100 * (10 * Real.exp (-(24 / 100) * p ^ 2) * Real.exp (nu / 2 * ((d : ℝ) + 1))) ≤ e2 / 2 := by
    set X : ℝ := 20.2 * Real.exp (nu / 2 * ((d : ℝ) + 1)) / e2 with hX
    have hX0 : 0 < X := by positivity
    refine ⟨1 + 5 * |Real.log X|, ?_⟩
    have h1 : Real.exp (-(24 / 100) * (1 + 5 * |Real.log X|) ^ 2) ≤ X⁻¹ := by
      rw [← Real.exp_log (inv_pos.mpr hX0), Real.log_inv]
      refine Real.exp_le_exp.mpr ?_
      have h2 := le_abs_self (Real.log X)
      have h3 := abs_nonneg (Real.log X)
      nlinarith [sq_nonneg (Real.log X), mul_nonneg h3 h3]
    calc _ ≤ 101 / 100 * (10 * X⁻¹ * Real.exp (nu / 2 * ((d : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.exp_pos _).le
      _ = e2 / 2 := by
          rw [hX]
          have h4 := (Real.exp_pos (nu / 2 * ((d : ℝ) + 1))).ne'
          field_simp
          norm_num
  obtain ⟨T, hT1, hT2⟩ : ∃ T : ℝ, Real.log (684 * Real.exp 1) ≤ T ∧ 432 * Real.exp (-T) ≤ e2 / 2 := by
    refine ⟨max (Real.log (684 * Real.exp 1)) (Real.log (864 / e2)), le_max_left _ _, ?_⟩
    have h1 : Real.exp (-max (Real.log (684 * Real.exp 1)) (Real.log (864 / e2))) ≤ e2 / 864 := by
      calc _ ≤ Real.exp (-Real.log (864 / e2)) := Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        _ = e2 / 864 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  set GΓ : ℝ := T + 540 * a + nu / 2 * (2187 + (d : ℝ) + 1) with hGΓ
  -- the letters read off
  have hP2 : (Pp δ nu Rp p GΓ).ε₂ = e2 := by
    show a / (8 * (((4 : ℕ) : ℝ) * (2 * (d : ℝ) + 1) ^ 3 + θ⁻¹ * ((4 : ℕ) : ℝ) * S4)) = e2
    rw [Nat.cast_ofNat]
  have hPV : (Pp δ nu Rp p GΓ).VD₀ = VD := by
    show ((4 : ℕ) : ℝ) * (2 * (d : ℝ) + 1) ^ 3 = VD
    rw [Nat.cast_ofNat]
  have hPG : (Pp δ nu Rp p GΓ).G = G := by
    show θ⁻¹ * ((4 : ℕ) : ℝ) * S4 = G
    rw [Nat.cast_ofNat]
  have hθs0 : ∀ C' : ℝ, (star ⟨δ, a, nu, C'⟩).θ₀ = θ := fun C' => theta_eq δ nu Rp 1 0 C'
  have hθD : (star ⟨δ, a, nu, Cg0⟩).θ = θ ^ 5 := by
    show (star ⟨δ, a, nu, Cg0⟩).θ₀ ^ 5 = θ ^ 5
    rw [hθs0]
  have hκs : (star ⟨δ, a, nu, Cg0⟩).κbar = k := rfl
  have hDs : (star ⟨δ, a, nu, Cg0⟩).D₀ = (⌈2 * t / nu⌉ : ℝ) + 1 := by
    show ((⌈2 * Real.log (1 / (star ⟨δ, a, nu, Cg0⟩).θ₀) / nu⌉ : ℤ) : ℝ) + 1 = _
    rw [hθs0]
  have hddef : (d : ℝ) = (⌈2 * t / nu⌉₊ : ℝ) + 1 := by
    have : d = ⌈2 * t / nu⌉₊ + 1 := rfl
    rw [this]
    push_cast
    rfl
  have hDsd : (star ⟨δ, a, nu, Cg0⟩).D₀ ≤ (d : ℝ) := by
    rw [hDs, hddef]
    have h1 : ⌈2 * t / nu⌉ ≤ ((⌈2 * t / nu⌉₊ : ℕ) : ℤ) := Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil (2 * t / nu))
    have h2 : ((⌈2 * t / nu⌉ : ℤ) : ℝ) ≤ ((⌈2 * t / nu⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hDsl : 1 / nu ≤ (star ⟨δ, a, nu, Cg0⟩).D₀ := by
    rw [hDs]
    have h1 := Int.le_ceil (2 * t / nu)
    have h2 : 1 / nu ≤ 2 * t / nu := div_le_div_of_nonneg_right (by linarith) hnu.le
    linarith
  have hθk : k * θ ^ 4 ≤ θ := by
    have h1 : θ ^ 4 ≤ θ := by
      calc θ ^ 4 = θ * θ ^ 3 := by ring
        _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0.le hθ1) hθ0.le
        _ = θ := mul_one _
    calc k * θ ^ 4 ≤ 1 * θ ^ 4 := mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ ≤ θ := by rw [one_mul]; exact h1
  have hθa : θ ≤ a / 256 := by
    have h1 : nu ≤ a / 256 := hnua.trans (by
      rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 256)]
      exact mul_le_of_le_one_right ha0.le ks0_le)
    exact hθnu.trans ((div_le_self hnu.le (by norm_num)).trans h1)
  have hε : (star ⟨δ, a, nu, Cg0⟩).εh ≤ a / 8 := by
    show Real.exp (-((star ⟨δ, a, nu, Cg0⟩).κs * (star ⟨δ, a, nu, Cg0⟩).D₀ / 32)) ≤ a / 8
    rw [ks_eq _ rfl]
    have hx0 : 0 < ks0 / (32 * nu) := div_pos ks0_pos (by positivity)
    have h1 : ks0 / (32 * nu) ≤ ks0 * (star ⟨δ, a, nu, Cg0⟩).D₀ / 32 := by
      have := mul_le_mul_of_nonneg_left hDsl ks0_pos.le
      calc ks0 / (32 * nu) = ks0 * (1 / nu) / 32 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right this (by norm_num)
    calc Real.exp (-(ks0 * (star ⟨δ, a, nu, Cg0⟩).D₀ / 32)) ≤ Real.exp (-(ks0 / (32 * nu))) :=
          Real.exp_le_exp.mpr (neg_le_neg h1)
      _ ≤ (ks0 / (32 * nu))⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hx0 (by linarith [Real.add_one_le_exp (ks0 / (32 * nu))])
      _ = 32 * nu / ks0 := inv_div _ _
      _ ≤ a / 8 := by
          rw [div_le_div_iff₀ ks0_pos (by norm_num)]
          have := hnua
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)] at this
          linarith
  have hthe5 : θ ^ 5 = Real.exp (-(5 * t)) := by
    rw [hθt, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hgst : (θ ^ 5)⁻¹ * 4 * S8 * Real.exp (-(nu * (32 * (d : ℝ)) / 8)) ≤ G := by
    have h1 : Real.exp (-(nu * (32 * (d : ℝ)) / 8)) ≤ θ ^ 8 := by
      have h2 : θ ^ 8 = Real.exp (-(8 * t)) := by
        rw [hθt, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h2]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : θ ^ 4 * S8 ≤ 1 := by
      have h4 : θ ^ 4 ≤ θ := by
        calc θ ^ 4 = θ * θ ^ 3 := by ring
          _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0.le hθ1) hθ0.le
          _ = θ := mul_one _
      calc θ ^ 4 * S8 ≤ (nu ^ 3 / 10 ^ 8) * (17 / nu) ^ 3 := mul_le_mul (h4.trans hθs) hS8 hS80 (by positivity)
        _ = 4913 / 10 ^ 8 := by rw [div_pow]; field_simp; norm_num
        _ ≤ 1 := by norm_num
    calc (θ ^ 5)⁻¹ * 4 * S8 * Real.exp (-(nu * (32 * (d : ℝ)) / 8)) ≤ (θ ^ 5)⁻¹ * 4 * S8 * θ ^ 8 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = θ⁻¹ * 4 * (θ ^ 4 * S8) := by field_simp
      _ ≤ θ⁻¹ * 4 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ θ⁻¹ * 4 * S4 := mul_le_mul_of_nonneg_left hS41 (by positivity)
  have hhop : Real.exp (4 * (nu / 1000) * ((((32 * d : ℕ)) : ℝ) + 1)) ≤ 4 * Real.exp (nu / 2 * ((d : ℝ) + 1)) := by
    push_cast
    exact hop_ok hnu hd0
  have hVDc : PJ78S.VDc (Pp δ nu Rp p GΓ) (Lsp ⟨δ, a, nu, Cg0⟩ (32 * d)) = VC := by
    show ((4 : ℕ) : ℝ) * (2 * ((32 * d : ℕ) : ℝ) + 1) ^ 3 = VC
    push_cast
    rfl
  have hGs : PJ78S.Gstar (Pp δ nu Rp p GΓ) (Lsp ⟨δ, a, nu, Cg0⟩ (32 * d)) =
      (θ ^ 5)⁻¹ * 4 * S8 * Real.exp (-(nu * (32 * (d : ℝ)) / 8)) := by
    show ((star ⟨δ, a, nu, Cg0⟩).θ)⁻¹ * ((4 : ℕ) : ℝ) * S8 * Real.exp (-(nu * ((32 * d : ℕ) : ℝ) / 8)) = _
    rw [hθD]
    push_cast
    rfl
  have hκ2 : (Pp δ nu Rp p GΓ).κbar ^ 2 = a / 2 := Real.sq_sqrt (show (0 : ℝ) ≤ a / 2 by positivity)
  have hγ : PJ175G.γJ_PJ175 (Pp δ nu Rp p GΓ) (Lsp ⟨δ, a, nu, Cg0⟩ (32 * d)) (Kl (Pp δ nu Rp p GΓ)) =
      3 * VC * e2 + a / 2 + (θ ^ 5)⁻¹ * 4 * S8 * Real.exp (-(nu * (32 * (d : ℝ)) / 8)) * (3 * e2) := by
    unfold PJ175G.γJ_PJ175 PJ78S.bS
    rw [hVDc, hGs, hκ2, hP2]
    have : (((Kl (Pp δ nu Rp p GΓ)).Ncell : ℕ) : ℝ) * (Kl (Pp δ nu Rp p GΓ)).β3 = 0 := by
      show ((0 : ℕ) : ℝ) * (0 : ℝ) = 0
      norm_num
    rw [this]
    ring
  have hgst0 : 0 ≤ (θ ^ 5)⁻¹ * 4 * S8 * Real.exp (-(nu * (32 * (d : ℝ)) / 8)) := by positivity
  have hinv10 : ((10 : ℝ) ^ m)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h10m
  refine ⟨Pp δ nu Rp p GΓ, ⟨δ, a, nu, Cg0⟩, 32 * d, e2 / Real.exp (4 * (nu / 1000) * (((32 * d : ℕ) : ℝ) + 1)), by positivity, ?_⟩
  refine
    { ok :=
        { δpos := hδ0, δle := hδ399, apos := ha0, ale := ha2, nupos := hnu, nule := hnuδ, floor := hδμ, bound := hδK,
          rate := hnuν, Cgpos := Cg0_pos, gen := (gen_ok _ rfl).1, gen2 := (gen_ok _ rfl).2,
          sens := by rw [ks_eq _ rfl]; exact hnus
          sep := ?_ }
      vol := ?_
      lam := ?_
      th := by rw [hθD]; positivity
      nu := rfl
      a := rfl
      NV := le_rfl
      numG := ⟨⟨hnu, ha0, ?_, hθ0, hθ1, by rw [hP2]; exact he20, by rw [hP2]; exact he21, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
      numS := ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      hop := hhop
      e2 := by rw [hP2]; exact he20
      gam := by rw [hγ]; positivity
      pay := ?_
      k1 := ha4
      k2 := ?_
      eps := ?_ }
  · -- sep
    show 32 * (star ⟨δ, a, nu, Cg0⟩).D₀ ≤ ((32 * d : ℕ) : ℝ)
    push_cast
    linarith
  · -- vol
    show a / 2 * (star ⟨δ, a, nu, Cg0⟩).θ₀ ^ 6 + (star ⟨δ, a, nu, Cg0⟩).εh / 2 +
      3.1 * ((star ⟨δ, a, nu, Cg0⟩).κbar * (star ⟨δ, a, nu, Cg0⟩).θ₀ ^ 4) ≤ a / 2
    rw [hθs0, hκs]
    have h1 : θ ^ 6 ≤ θ := by
      calc θ ^ 6 = θ * θ ^ 5 := by ring
        _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0.le hθ1) hθ0.le
        _ = θ := mul_one _
    have h2 : a / 2 * θ ^ 6 ≤ θ := by
      calc a / 2 * θ ^ 6 ≤ 1 * θ := mul_le_mul (by linarith) h1 (by positivity) zero_le_one
        _ = θ := one_mul _
    linarith
  · -- lam
    show (1 + (star ⟨δ, a, nu, Cg0⟩).κbar * (star ⟨δ, a, nu, Cg0⟩).θ₀ ^ 4) *
      (1 + 4 * ((star ⟨δ, a, nu, Cg0⟩).κbar * (star ⟨δ, a, nu, Cg0⟩).θ₀ ^ 4) ^ 2) *
      (1 + (star ⟨δ, a, nu, Cg0⟩).κbar * (star ⟨δ, a, nu, Cg0⟩).θ₀ ^ 4) /
      (1 - (star ⟨δ, a, nu, Cg0⟩).κbar * (star ⟨δ, a, nu, Cg0⟩).θ₀ ^ 4) ≤ 1 + η
    rw [hθs0, hκs]
    set x : ℝ := k * θ ^ 4 with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 100 := hθk.trans (hθa.trans (by linarith))
    refine lam_ok hx0 hx1 ?_
    have h1 : x ≤ nu / 10 ^ 8 := hθk.trans hθnu
    have h2 : nu / 10 ^ 8 ≤ nu / 4 := div_le_div_of_nonneg_left hnu.le (by norm_num) (by norm_num)
    linarith
  · -- a ≤ 2 * 10^(-6)
    show a ≤ 2 * 10 ^ (-6 : ℤ)
    refine ha2.trans (le_of_eq ?_)
    norm_num
  · -- D₀ number condition
    show 2 * (Pp δ nu Rp p GΓ).VD₀ * (Pp δ nu Rp p GΓ).ε₂ ≤ 10 ^ (-355000 : ℤ) * a
    rw [hPV, hP2, hten]
    exact (mul_le_mul_of_nonneg_right (by linarith) he20.le).trans hK1
  · -- the three small numbers
    show 909 / 100 * (0 * Real.exp (nu / 2 * 0 + nu / 2 * ((d : ℝ) + 1))) +
      101 / 100 * (10 * Real.exp (-(24 / 100) * p ^ 2) * Real.exp (nu / 2 * ((d : ℝ) + 1))) +
      432 * Real.exp (-(GΓ - 0 - Real.log 1 - 540 * a - nu / 2 * (2187 + (d : ℝ) + 1))) ≤ (Pp δ nu Rp p GΓ).ε₂
    rw [hP2, Real.log_one]
    have h1 : GΓ - 0 - 0 - 540 * a - nu / 2 * (2187 + (d : ℝ) + 1) = T := by rw [hGΓ]; ring
    rw [h1]
    linarith
  · -- g2
    show Real.log (684 * Real.exp 1) ≤ GΓ - 0 - Real.log 1 - 540 * a - nu / 2 * (2187 + (d : ℝ) + 1)
    rw [Real.log_one]
    have h1 : GΓ - 0 - 0 - 540 * a - nu / 2 * (2187 + (d : ℝ) + 1) = T := by rw [hGΓ]; ring
    rw [h1]
    exact hT1
  · show 0 < nu / 1000
    positivity
  · show 8 * (nu / 1000) ≤ nu
    linarith
  · show 0 < (star ⟨δ, a, nu, Cg0⟩).θ
    rw [hθD]
    positivity
  · show (star ⟨δ, a, nu, Cg0⟩).θ ≤ 1
    rw [hθD]
    exact pow_le_one₀ hθ0.le hθ1
  · rw [hGs, hPG]
    exact hgst
  · show 1 ≤ (star ⟨δ, a, nu, Cg0⟩).θ * Real.exp (nu * ((32 * d : ℕ) : ℝ) / 2)
    rw [hθD, hthe5, ← Real.exp_add]
    refine Real.one_le_exp ?_
    push_cast
    linarith
  · show d ≤ 32 * d
    omega
  · rw [hVDc, hP2, hten]
    exact hK1
  · exact hhop
  · -- pay
    show PJ175G.γJ_PJ175 (Pp δ nu Rp p GΓ) (Lsp ⟨δ, a, nu, Cg0⟩ (32 * d)) (Kl (Pp δ nu Rp p GΓ)) +
      Vb (Pp δ nu Rp p GΓ) (32 * d) * (2 * (Pp δ nu Rp p GΓ).ε₂) ≤ a
    rw [hγ, hP2]
    have hVb : Vb (Pp δ nu Rp p GΓ) (32 * d) = VC := hVDc
    rw [hVb]
    have h2 : ((10 : ℝ) ^ m)⁻¹ * a ≤ 1 / 100 * a := mul_le_mul_of_nonneg_right hinv10 ha0.le
    refine pay_ok ?_ hK1 h2 ha0
    refine (mul_le_mul_of_nonneg_right hgst (by positivity : (0 : ℝ) ≤ 3 * e2)).trans ?_
    calc G * (3 * e2) = 3 * (G * e2) := by ring
      _ ≤ 3 * (a / 8) := mul_le_mul_of_nonneg_left hGe (by norm_num)
  · show 2 * (nu / 1000) ≤ κ₀
    linarith
  · show Real.exp (4 * (nu / 1000) * (((32 * d : ℕ) : ℝ) + 1)) *
      (e2 / Real.exp (4 * (nu / 1000) * (((32 * d : ℕ) : ℝ) + 1))) ≤ (Pp δ nu Rp p GΓ).ε₂
    rw [hP2, mul_div_cancel₀ _ (Real.exp_pos _).ne']

end numbers


/-! ## PART 9: THE CLUSTER EXPANSION THEOREM, without hidden numbers -/

/-- **THE CLUSTER EXPANSION THEOREM.** For every class (μ, K, ν, κ₀, η) of massive forms there are a distance D, a size ε > 0 of
    the prices, a rate m > 0 and constants A, α such that on every torus, for every good gas of local factors in the Gaussian,
    the truncated two-point function of the marks decays at the rate m in their distance. -/
theorem cluster_expansion {μ K ν κ₀ η : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hκ : 0 < κ₀) (hη : 0 < η) :
    ∃ (D : ℕ) (ε m A α : ℝ), 0 < ε ∧ 0 < m ∧ 0 < A ∧ 0 ≤ α ∧
      ∀ (R : ℕ) [NeZero R] (C : Type) [Fintype C] (Q : Matrix (A0Var R) (A0Var R) ℝ) (supp : Fin 2 ⊕ C → Finset (Cube R))
        (rem : Fin 2 ⊕ C → Finset (A0Var R)) (φ : Finset (Fin 2 ⊕ C) → (A0Var R → ℝ) → ℂ) (c : Fin 2 → ℝ) (a : C → ℝ)
        (len : C → ℕ), Good μ K ν κ₀ η ε D Q supp rem φ c a len →
        ∀ g : ℕ, (∀ z ∈ supp (Sum.inl 0), ∀ y ∈ supp (Sum.inl 1), g ≤ dT z y) →
          ‖ZB D Q supp rem φ Finset.univ / ZB D Q supp rem φ ∅ -
              ZB D Q supp rem φ {0} / ZB D Q supp rem φ ∅ * (ZB D Q supp rem φ {1} / ZB D Q supp rem φ ∅)‖ ≤
            (A * Real.exp (α * ((supp (Sum.inl 0)).card : ℝ)) * c 0) * (A * Real.exp (α * ((supp (Sum.inl 1)).card : ℝ)) * c 1) *
              Real.exp (-m * (g : ℝ)) := by
  obtain ⟨P, l, D, ε, hε, hN⟩ := exists_num (K := K) hμ hν hκ hη
  have hC : 0 < P.C := by
    show 0 < 4 * Real.exp (P.ν / 2 * (P.D₀ + 1)) / P.ε₂
    exact div_pos (by positivity) hN.e2
  have hm : 0 < P.mG := hN.numG.2.1
  have ha : 0 ≤ P.a := by rw [hN.a]; exact hN.ok.apos.le
  refine ⟨D, ε, P.mG, P.C, 4 * P.a, hε, hm, hC, by linarith, ?_⟩
  intro R _ C _ Q supp rem φ c a len h g hg
  refine (two_point Q supp rem φ a len P D hN h).trans ?_
  have hb : ∀ i : Fin 2, P.C * Real.exp (P.a * ((lab (supp (Sum.inl i))).card : ℝ)) * c i ≤
      P.C * Real.exp (4 * P.a * ((supp (Sum.inl i)).card : ℝ)) * c i := by
    intro i
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le) (h.c_nonneg i)
    have h4 : ((lab (supp (Sum.inl i))).card : ℝ) ≤ 4 * ((supp (Sum.inl i)).card : ℝ) := by
      exact_mod_cast lab_card (supp (Sum.inl i))
    nlinarith
  have hb0 : ∀ i : Fin 2, 0 ≤ P.C * Real.exp (P.a * ((lab (supp (Sum.inl i))).card : ℝ)) * c i := fun i =>
    mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (h.c_nonneg i)
  have hd : g ≤ RecB.GenPK80.GTiIface.setDist dInf (lab (supp (Sum.inl 0))) (lab (supp (Sum.inl 1))) := by
    unfold RecB.GenPK80.GTiIface.setDist
    rw [dif_pos ((lab_nonempty (h.supp_ne _)).product (lab_nonempty (h.supp_ne _)))]
    refine Finset.le_inf' _ _ fun q hq => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    exact hg _ ((mem_lab _ _).mp h1) _ ((mem_lab _ _).mp h2)
  have hd' : (g : ℝ) ≤ (RecB.GenPK80.GTiIface.setDist dInf (lab (supp (Sum.inl 0))) (lab (supp (Sum.inl 1))) : ℝ) := by
    exact_mod_cast hd
  refine mul_le_mul (mul_le_mul (hb 0) (hb 1) (hb0 1) ((hb0 0).trans (hb 0))) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_
  · nlinarith
  · exact mul_nonneg ((hb0 0).trans (hb 0)) ((hb0 1).trans (hb 1))

end ShipGas

namespace ShipMain
open NewLeanP5 MeasureTheory ProbabilityTheory

/-- THE UNIFORM LATTICE GAP at the parameters δ₀, ℓ, with time step j blocks.
    On the torus of side M·5^N at lattice spacing 5^(-N) the covariance of a curvature observable F, supported at times ≥ 0,
    with its time reflection decays exponentially in the time shift q·j (in unit blocks), at a rate m that does not depend on
    the lattice spacing. The constant K may depend on N and F, the size M₁ from which the bound holds also on q. -/
structure UniformLatticeGap [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ) : Prop where
  out : ∃ (N₀ : ℕ) (M₀ : ℕ → ℕ) (δm : ℕ → ℕ → ℝ) (C m : ℝ), 0 < m ∧
    (∀ N n : ℕ, |δm N n| ≤ C / 5 ^ N) ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ F : HiggsIF.Cfg ℤ → ℂ, HiggsIF.IsBBL F → PR31CC.CurvComb F → IsPosTime F →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 0 < q → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], j ∣ M → M₁ ≤ M → M₀ N ≤ M →
        ‖NewLeanGen.torusCov (cf δ₀ ℓ hδ N (δm N (M * 5 ^ N))) (M * 5 ^ N) (NewLeanGen.Theta0 F)
            (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F)‖ ≤ K * Real.exp (-m * ((q : ℝ) * j - 1))

/-- the trivial unit-scale data: the unit-scale field is constantly 0 and all kernels vanish. -/
def bareData {δ₀ ℓ : ℝ} {hδ : 0 < δ₀} {N M : ℕ} [NeZero M] {δm : ℝ} : A0Data δ₀ ℓ hδ N M δm where
  T := Kernel.const _ (Measure.dirac 0)
  isMarkov := inferInstance
  KC := fun _ _ => 0
  ΔA := 0
  H := fun _ => 0
  G := fun _ _ _ => 0
  E := fun _ _ _ => 0

/-- letters that carry no information. -/
def plainLetters : A0Letters :=
  { Rp := 0, εp := 0, γW := 0, mref := 0, Cref := 0, θP := 1, Csig := fun _ => 0, κ4 := 1, C6 := fun _ => 0, ran := 0,
    thrS := 0, thrB := 0, γΔ := 0, CΔ := 0, CG := 0 }

/-- the plain family that carries the thresholds and the counterterm. -/
def plainFamily (δ₀ : ℝ) (hδ : 0 < δ₀) (j : ℕ) (N₀ : ℝ → ℕ) (M₀ : ℝ → ℕ → ℕ) (δm : ℝ → ℕ → ℕ → ℝ) :
    A0Family δ₀ hδ j :=
  { ℓmin := 0, γlo := 0, mlo := 0, B := 0, cW := 0, cpr := 0, lamW := 0, Lb := 0, χ := fun _ => 0,
    N₀ := N₀, M₀ := M₀, Cct := fun _ => 0, δm := δm, L := fun _ => plainLetters, CW0 := fun _ => 0,
    data := fun _ _ _ _ => bareData }

/-- THE MAIN THEOREM. A uniform lattice gap for curvature observables ⟹ the continuum limit exists, and every continuum
    limit is reflection positive and has a mass gap. -/
theorem continuum_mass_gap_of_uniform_lattice_gap [LamR] (δbar : ℝ) (h0 : 0 < δbar) (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ))
    (H : ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∃ j : ℕ, 0 < j ∧ Even j ∧ ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
      UniformLatticeGap δ₀ hδ ℓ j) :
    Higgs3dCurv.GoalStatement := by
  have h2 : ∀ δ₀ : ℝ, ∃ (j : ℕ) (ℓmin : ℝ), ∀ (hδ : 0 < δ₀), δ₀ ≤ δbar →
      0 < j ∧ Even j ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ → UniformLatticeGap δ₀ hδ ℓ j := fun δ₀ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar then by
      obtain ⟨j, hj0, hj2, ℓmin, hG⟩ := H δ₀ hr.1 hr.2
      exact ⟨j, ℓmin, fun _ _ => ⟨hj0, hj2, hG⟩⟩
    else ⟨0, 0, fun hδ hle => absurd ⟨hδ, hle⟩ hr⟩
  choose j ℓmin hjℓ using h2
  have h3 : ∀ δ₀ ℓ : ℝ, ∃ (N₀ : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ), ∀ (hδ : 0 < δ₀), δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ →
      0 < m ∧ (∀ N n : ℕ, |δm N n| ≤ C / 5 ^ N) ∧ ∃ Fam : A0Family δ₀ hδ (j δ₀),
        Fam.N₀ ℓ = N₀ ∧ Fam.δm ℓ = δm ∧ PR83CC.D3PosAtCl PR31CC.CurvComb Fam ℓ m := fun δ₀ ℓ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar ∧ ℓmin δ₀ ≤ ℓ then by
      obtain ⟨N₀, M₀, δm, C, m, hm, hct, hD⟩ := ((hjℓ δ₀ hr.1 hr.2.1).2.2 ℓ hr.2.2).out
      exact ⟨N₀, C, m, δm, fun _ _ _ => ⟨hm, hct,
        plainFamily δ₀ hr.1 (j δ₀) (fun _ => N₀) (fun _ => M₀) (fun _ => δm), rfl, rfl, hD⟩⟩
    else ⟨0, 0, 0, fun _ _ => 0, fun hδ hle hℓ => absurd ⟨hδ, hle, hℓ⟩ hr⟩
  choose N₀ C m δm hP using h3
  let D : HiggsBridge.PaperData :=
    { δbar := δbar, ℓmin := ℓmin, N₀ := N₀, j := j, C := C, m := m, δm := δm,
      ω := fun δ₀ ℓ N => NewLeanTop.fsE δ₀ ℓ (j δ₀) N (δm δ₀ ℓ) }
  have hfs := fun (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (hle : δ₀ ≤ δbar) (_hℓ : ℓmin δ₀ ≤ ℓ) (N : ℕ) (_hN : N₀ δ₀ ℓ ≤ N) =>
    And.intro (NewLeanTop.fsE_isState δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ))
      (And.intro
        (NewLeanTop.fsE_latticeInvariant interface_proved δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1
          (δm δ₀ ℓ))
        (NewLeanTop.fsE_cluster δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (δm δ₀ ℓ)))
  have hc : ∀ (δ₀ ℓ : ℝ), 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → HiggsBridge.FineClustering D δ₀ ℓ := by
    intro δ₀ ℓ hδ hle hℓ
    obtain ⟨hm, _, Fam, hFN, hFδm, hD3⟩ := hP δ₀ ℓ hδ hle hℓ
    exact EG13T1.fineClustering_of_D3PosAtCC D δ₀ ℓ hδ Fam (hjℓ δ₀ hδ hle).1 (m δ₀ ℓ) hm hD3 rfl hFN.symm rfl
      (fun N => (congrArg (NewLeanTop.fsE δ₀ ℓ (j δ₀) N) hFδm).symm)
  have P : HiggsBridge.MassGapPaper' D :=
    { regime := ⟨h0, h1, fun δ₀ hδ hle => ⟨(hjℓ δ₀ hδ hle).1, (hjℓ δ₀ hδ hle).2.1⟩⟩
      counterterm := fun δ₀ ℓ hδ hle hℓ => (hP δ₀ ℓ hδ hle hℓ).2.1
      fineState := hfs
      reflectionPositive := fun δ₀ ℓ hδ hle hℓ Z hZ =>
        NewLeanTop.rp_E δ₀ hδ (N₀ δ₀ ℓ) _ (D.ω δ₀ ℓ)
          (fun N hN => (hfs δ₀ ℓ hδ hle hℓ N hN).1)
          (fun N hN a ha =>
            NewLeanTop.levelRP_E δ₀ ℓ hδ (j δ₀) N (hjℓ δ₀ hδ hle).1 (hjℓ δ₀ hδ hle).2.1 (δm δ₀ ℓ) (D.ω δ₀ ℓ N)
              (hfs δ₀ ℓ hδ hle hℓ N hN).2.2 0 (Or.inl rfl) a ha)
          Z hZ
      fineClustering := hc }
  exact NewLeanAG.gapStatement_iff_goalStatement.mp
    (HiggsBridge.higgs3d_gap_of_interface_and_paper' interface_proved P)


/-! ## THE MODEL'S SIDE: a gas expansion of the lattice model, and the theorem -/

/-- the expectation of a function of the curvature and the modulus in the full torus law (all closed integer fields). -/
def torusMean [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (N M : ℕ) [NeZero M] (dm : ℝ) (A : HiggsIF.Cfg ℤ → ℂ) : ℂ :=
  HiggsIF.torusExp (ZMod (M * 5 ^ N)) (cf δ₀ ℓ hδ N dm) fun ω => A (HiggsIF.per (M * 5 ^ N) ω)

/-- **A GAS EXPANSION OF THE LATTICE MODEL** at the parameters δ₀, ℓ, with time step j, in the class (μ, K, ν, κ₀, η), with prices of
    size ε and joining distance D: for every number N ≥ N₀ of scales (lattice spacing 5^(-N)), every curvature observable F at
    times ≥ 0 and every time shift q·j beyond a fixed number s, on every large torus there is ONE good gas of local factors in a massive Gaussian, with
    two marks, whose three ratios are the expectations of Θ₀F, of the shifted F and of their product. The prices c of the marks,
    the size v of their supports and the defect s of their distance may depend on N and F, not on q and not on the torus. -/
structure GasExpansion [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ) (μ K ν κ₀ η ε : ℝ) (D : ℕ) : Prop where
  out : ∃ (N₀ : ℕ) (M₀ : ℕ → ℕ) (δm : ℕ → ℕ → ℝ) (Cm : ℝ), (∀ N n : ℕ, |δm N n| ≤ Cm / 5 ^ N) ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ F : HiggsIF.Cfg ℤ → ℂ, HiggsIF.IsBBL F → PR31CC.CurvComb F → IsPosTime F →
      ∃ (c : Fin 2 → ℝ) (v s : ℕ), ∀ q : ℕ, s < q * j → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], j ∣ M → M₁ ≤ M → M₀ N ≤ M →
        ∃ (R : ℕ) (_ : NeZero R) (C : Type) (_ : Fintype C) (Q : Matrix (A0Var R) (A0Var R) ℝ)
          (supp : Fin 2 ⊕ C → Finset (Cube R)) (rem : Fin 2 ⊕ C → Finset (A0Var R))
          (φ : Finset (Fin 2 ⊕ C) → (A0Var R → ℝ) → ℂ) (a : C → ℝ) (len : C → ℕ),
          ShipGas.Good μ K ν κ₀ η ε D Q supp rem φ c a len ∧ (∀ i, (supp (Sum.inl i)).card ≤ v) ∧
          (∀ z ∈ supp (Sum.inl 0), ∀ y ∈ supp (Sum.inl 1), q * j ≤ dT z y + s) ∧
          torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (NewLeanGen.Theta0 F) =
            ShipGas.ZB D Q supp rem φ {0} / ShipGas.ZB D Q supp rem φ ∅ ∧
          torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F) =
            ShipGas.ZB D Q supp rem φ {1} / ShipGas.ZB D Q supp rem φ ∅ ∧
          torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N))
              (fun ω => NewLeanGen.Theta0 F ω * NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F ω) =
            ShipGas.ZB D Q supp rem φ Finset.univ / ShipGas.ZB D Q supp rem φ ∅

/-- For every class there are D and ε > 0 such that a gas expansion with these numbers gives the uniform lattice gap. -/
theorem uniform_lattice_gap_of_gas_expansion [LamR] {μ K ν κ₀ η : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hκ : 0 < κ₀) (hη : 0 < η) :
    ∃ (D : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ), GasExpansion δ₀ hδ ℓ j μ K ν κ₀ η ε D →
      UniformLatticeGap δ₀ hδ ℓ j := by
  obtain ⟨D, ε, m, A, α, hε, hm, hA, hα, hCE⟩ := ShipGas.cluster_expansion (K := K) hμ hν hκ hη
  refine ⟨D, ε, hε, fun δ₀ hδ ℓ j h => ?_⟩
  obtain ⟨N₀, M₀, δm, Cm, hct, hT⟩ := h.out
  refine ⟨N₀, M₀, δm, Cm, m, hm, hct, ?_⟩
  intro N hN F hF hCl hPos
  obtain ⟨c, v, s, hq⟩ := hT N hN F hF hCl hPos
  set KK : ℝ := (A * Real.exp (α * v) * |c 0|) * (A * Real.exp (α * v) * |c 1|) * Real.exp (m * s) with hKK
  obtain ⟨CF, hCF⟩ := hF.bounded
  set K2 : ℝ := 2 * CF ^ 2 * Real.exp (m * s) with hK2
  refine ⟨max 1 (max KK K2), le_max_left _ _, fun q hq0 => ?_⟩
  by_cases hqs : s < q * j
  swap
  · -- small shifts: the trivial bound
    refine ⟨0, fun M _ _ _ _ => ?_⟩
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

/-- **THE MAIN THEOREM.** If for every small δ₀ the lattice model has, in one class of massive Gaussians, gas expansions with
    prices as small and joining distance as large as one likes once ℓ is large, uniformly in the lattice spacing, then the
    continuum limit exists and every continuum limit has a mass gap (the project's GoalStatement). -/
theorem continuum_mass_gap_of_gas_expansion [LamR] (δbar : ℝ) (h0 : 0 < δbar) (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ))
    (H : ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∃ j : ℕ, 0 < j ∧ Even j ∧ ∃ μ K ν κ₀ η : ℝ, 0 < μ ∧ 0 < ν ∧ 0 < κ₀ ∧ 0 < η ∧
      ∀ (D : ℕ) (ε : ℝ), 0 < ε → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → GasExpansion δ₀ hδ ℓ j μ K ν κ₀ η ε D) :
    Higgs3dCurv.GoalStatement := by
  refine continuum_mass_gap_of_uniform_lattice_gap δbar h0 h1 fun δ₀ hδ hle => ?_
  obtain ⟨j, hj, hev, μ, K, ν, κ₀, η, hμ, hν, hκ, hη, hH⟩ := H δ₀ hδ hle
  obtain ⟨D, ε, hε, hU⟩ := uniform_lattice_gap_of_gas_expansion (K := K) hμ hν hκ hη
  obtain ⟨ℓmin, hℓ⟩ := hH D ε hε
  exact ⟨j, hj, hev, ℓmin, fun ℓ h => hU δ₀ hδ ℓ j (hℓ ℓ h)⟩

end ShipMain

#print axioms ShipGas.cluster_expansion
#print axioms ShipMain.uniform_lattice_gap_of_gas_expansion
#print axioms ShipMain.continuum_mass_gap_of_gas_expansion
