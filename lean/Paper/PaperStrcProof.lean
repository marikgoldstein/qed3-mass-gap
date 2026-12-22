import PaperStrc
import PaperThreeProof

/-!
# Structures of all steps are the finite families of pairwise separated components (Lemma 5.1 for all steps)

Proofs of `StructBij` and `StructStep` of the module `PaperStrc`.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace SbP

/-! ## A. distances on the unit lattice -/

theorem dT_self {n : ℕ} (z : Si n) : NewLeanP5.dT z z = 0 := by
  unfold NewLeanP5.dT
  exact Nat.le_zero.1 (Finset.sup_le fun i _ => by rw [cd_self'])

theorem dT_comm {n : ℕ} (z y : Si n) : NewLeanP5.dT z y = NewLeanP5.dT y z := by
  unfold NewLeanP5.dT
  exact Finset.sup_congr rfl fun i _ => cd_comm' _ _

theorem val_pred {n : ℕ} [NeZero n] (c : ZMod n) (d : ℕ) (h : c.val ≤ d + 1) (hc : c ≠ 0) : (c - 1).val ≤ d := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have : Fact (1 < n) := ⟨h1⟩
    have h2 : (1 : ZMod n).val = 1 := ZMod.val_one n
    have h3 : 1 ≤ c.val := Nat.one_le_iff_ne_zero.2 fun h0 => hc ((ZMod.val_eq_zero c).1 h0)
    rw [ZMod.val_sub (by rw [h2]; exact h3), h2]
    omega
  · have h2 : n = 1 := le_antisymm h1 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
    subst h2
    exact absurd (Subsingleton.elim c 0) hc

/-- one coordinate can be moved by at most one step towards another. -/
theorem cd_step {n : ℕ} [NeZero n] (a b : ZMod n) (d : ℕ) (h : NewLeanP5.cd a b ≤ d + 1) :
    ∃ a', NewLeanP5.cd a' b ≤ d ∧ NewLeanP5.cd a' a ≤ 1 := by
  by_cases h0 : a = b
  · exact ⟨a, by rw [h0, cd_self']; exact Nat.zero_le _, by rw [cd_self']; exact Nat.zero_le _⟩
  · rcases min_le_iff.1 h with h1 | h1
    · refine ⟨a - 1, ?_, ?_⟩
      · refine le_trans (min_le_left _ _) ?_
        have e : a - 1 - b = a - b - 1 := by ring
        rw [e]
        exact val_pred _ d h1 (sub_ne_zero.2 h0)
      · have e := cd_add_one (a - 1)
        rwa [sub_add_cancel] at e
    · refine ⟨a + 1, ?_, ?_⟩
      · refine le_trans (min_le_right _ _) ?_
        have e : b - (a + 1) = b - a - 1 := by ring
        rw [e]
        exact val_pred _ d h1 (sub_ne_zero.2 (Ne.symm h0))
      · rw [cd_comm']
        exact cd_add_one a

theorem dT_step {n : ℕ} [NeZero n] (z y : Si n) (d : ℕ) (h : NewLeanP5.dT z y ≤ d + 1) :
    ∃ z' : Si n, NewLeanP5.dT z' y ≤ d ∧ NewLeanP5.dT z' z ≤ 1 := by
  have h1 : ∀ i, ∃ a', NewLeanP5.cd a' (y i) ≤ d ∧ NewLeanP5.cd a' (z i) ≤ 1 := fun i =>
    cd_step (z i) (y i) d (le_trans (Finset.le_sup (f := fun i => NewLeanP5.cd (z i) (y i)) (mem_univ i)) h)
  choose f hf using h1
  exact ⟨f, Finset.sup_le fun i _ => (hf i).1, Finset.sup_le fun i _ => (hf i).2⟩

variable {M κ : ℕ} [NeZero M]

theorem mem_enl (S : Finset (Si M)) (j : ℕ) (z : Si M) : z ∈ enl S j ↔ ∃ y ∈ S, NewLeanP5.dT z y ≤ j := by
  simp [enl]

theorem enl_union (S T : Finset (Si M)) (j : ℕ) : enl (S ∪ T) j = enl S j ∪ enl T j := by
  ext z
  simp only [mem_enl, mem_union]
  constructor
  · rintro ⟨y, h | h, hy⟩
    · exact Or.inl ⟨y, h, hy⟩
    · exact Or.inr ⟨y, h, hy⟩
  · rintro (⟨y, h, hy⟩ | ⟨y, h, hy⟩)
    · exact ⟨y, Or.inl h, hy⟩
    · exact ⟨y, Or.inr h, hy⟩

theorem sub_enl (S : Finset (Si M)) (j : ℕ) : S ⊆ enl S j := fun z hz =>
  (mem_enl S j z).2 ⟨z, hz, by rw [dT_self]; exact Nat.zero_le _⟩

theorem enl_empty (j : ℕ) : enl (∅ : Finset (Si M)) j = ∅ := by
  ext z; simp [mem_enl]

omit [NeZero M] in
theorem farS_symm {r : ℕ} {S S' : Finset (Si M)} (h : FarS r S S') : FarS r S' S := fun z hz y hy => by
  rw [dT_comm]; exact h y hy z hz

/-- a ball that is covered by two sets which are more than `r ≥ 1` apart, and has its centre in the first, lies in the first. -/
theorem ball_part {r : ℕ} (hr : 1 ≤ r) {C C' : Finset (Si M)} (hF : FarS r C C') (y : Si M) (hy : y ∈ C) :
    ∀ j : ℕ, (∀ z, NewLeanP5.dT z y ≤ j → z ∈ C ∪ C') → ∀ z, NewLeanP5.dT z y ≤ j → z ∈ C := by
  intro j
  induction j with
  | zero =>
    intro hb z hz
    rcases mem_union.1 (hb z hz) with h | h
    · exact h
    · have := hF y hy z h
      rw [dT_comm] at this
      omega
  | succ j ih =>
    intro hb z hz
    obtain ⟨z', h1, h2⟩ := dT_step z y j hz
    have h3 := ih (fun w hw => hb w (Nat.le_succ_of_le hw)) z' h1
    rcases mem_union.1 (hb z hz) with h | h
    · exact h
    · have := hF z' h3 z h
      omega

/-- the part of an enlarged set over one of two separated parts is the enlargement of the part. -/
theorem enl_part {r : ℕ} (hr : 1 ≤ r) {C C' S : Finset (Si M)} (hF : FarS r C C') (j : ℕ) (hS : enl S j ⊆ C ∪ C') :
    enl (S ∩ C) j = enl S j ∩ C := by
  ext z
  rw [mem_inter, mem_enl, mem_enl]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hy
    exact ⟨⟨y, h1, hz⟩, ball_part hr hF y h2 j (fun w hw => hS ((mem_enl S j w).2 ⟨y, h1, hw⟩)) z hz⟩
  · rintro ⟨⟨y, hy, hz⟩, hC⟩
    refine ⟨y, mem_inter.2 ⟨hy, ?_⟩, hz⟩
    rcases mem_union.1 (hS (sub_enl S j hy)) with h | h
    · exact h
    · have h3 := ball_part hr (farS_symm hF) y h j (fun w hw => by rw [union_comm]; exact hS ((mem_enl S j w).2 ⟨y, hy, hw⟩)) z hz
      have := hF z hC z h3
      rw [dT_self] at this
      omega

/-! ## B. the removed sets of a structure and where they lie -/

variable {p : ∀ h, Paving M h κ}

theorem R_lt (s : Str p) (N : ℕ) (bx : Fin 2 → ∀ h, Finset (Si (side M h))) {h : ℕ} (hh : h < N) :
    s.R N bx h = nextR (p h) (s.R N bx (h + 1)) (s.t h) := by
  rw [Str.R, ite_eq_left hh]

theorem R_top (s : Str p) (N : ℕ) (bx : Fin 2 → ∀ h, Finset (Si (side M h))) : s.R N bx N = s.mks.biUnion fun i => bx i N := by
  rw [Str.R, ite_eq_right (lt_irrefl N)]

theorem mem_hold {h : ℕ} (q : Paving M h κ) (Rm : Finset (Si (5 * side M h))) (t : Trip q) (x : Si (5 * side M h)) :
    x ∈ hold q Rm t ↔ q.pav x ∈ (q.geo Rm).rem' t.1 t.2.1 t.2.2 := by
  simp [hold]

theorem mem_nextR {h : ℕ} (q : Paving M h κ) (Rm : Finset (Si (5 * side M h))) (t : Trip q) (y : Si (side M h)) :
    y ∈ nextR q Rm t ↔ ∃ x, q.pav x ∈ (q.geo Rm).rem' t.1 t.2.1 t.2.2 ∧ bl x = y := by
  unfold nextR
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, (mem_hold q Rm t x).1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact Finset.mem_image_of_mem _ ((mem_hold q Rm t x).2 hx)

variable (g : Geom M κ)

/-- abbreviations: the removed set of `s` and the cubes removed in the step `h`. -/
abbrev Rr (s : Str g.p) (h : ℕ) : Finset (Si (side M h)) := s.R g.N g.bx h
abbrev Gg (s : Str g.p) (h : ℕ) : Geo (El (side M h)) (g.p h).Q := (g.p h).geo (s.R g.N g.bx (h + 1))
abbrev Rq (s : Str g.p) (h : ℕ) : Finset (g.p h).Q := (Gg g s h).rem' (s.t h).1 (s.t h).2.1 (s.t h).2.2

variable {g}

theorem R0_mem {s : Str g.p} {h : ℕ} {x : Si (5 * side M h)} (hx : x ∈ s.R g.N g.bx (h + 1)) : (g.p h).pav x ∈ Rq g s h := by
  refine ThP.AA_sub_rem _ _ _ _ (mem_union_left _ ?_)
  exact Finset.mem_image_of_mem _ hx

theorem Rq_R {s : Str g.p} {h : ℕ} (hh : h < g.N) {x : Si (5 * side M h)} (hx : (g.p h).pav x ∈ Rq g s h) : bl x ∈ Rr g s h := by
  show bl x ∈ s.R g.N g.bx h
  rw [R_lt s g.N g.bx hh]
  exact (mem_nextR _ _ _ _).2 ⟨x, hx, rfl⟩

theorem mem_Rr {s : Str g.p} {h : ℕ} (hh : h < g.N) (y : Si (side M h)) :
    y ∈ Rr g s h ↔ ∃ x : Si (5 * side M h), (g.p h).pav x ∈ Rq g s h ∧ bl x = y := by
  show y ∈ s.R g.N g.bx h ↔ _
  rw [R_lt s g.N g.bx hh]
  exact mem_nextR _ _ _ _

/-- the removed sites of the unit lattice. -/
def Rz (s : Str g.p) : Finset (Si M) := s.R g.N g.bx 0

theorem mem_RN (s : Str g.p) (z : Si M) : z ∈ s.RN g.N g.bx g.ρf ↔ z ∈ Rz s ∨ z ∈ enl (s.fl.image NewLeanP5.own) g.ρf := mem_union

theorem R_zero (s : Str g.p) : ∀ h, h ≤ g.N → ∀ x ∈ Rr g s h, up M h x ∈ Rz s := by
  intro h
  induction h with
  | zero => intro _ x hx; exact hx
  | succ h ih =>
    intro hh x hx
    exact ih (Nat.le_of_succ_le hh) (bl x) (Rq_R hh (R0_mem hx))

theorem RN_WW (s : Str g.p) : s.RN g.N g.bx g.ρf ⊆ s.WW g := sub_enl _ _

theorem R_WW (s : Str g.p) {h : ℕ} (hh : h ≤ g.N) {x : Si (side M h)} (hx : x ∈ Rr g s h) : up M h x ∈ s.WW g :=
  RN_WW s (mem_union_left _ (R_zero s h hh x hx))

theorem Rq_WW (s : Str g.p) {h : ℕ} (hh : h < g.N) {x : Si (5 * side M h)} (hx : (g.p h).pav x ∈ Rq g s h) : up M (h + 1) x ∈ s.WW g :=
  R_WW s (Nat.le_of_lt hh) (Rq_R hh hx)

theorem fl_WW (s : Str g.p) {u : NewLeanP5.A0Var M} (hu : u ∈ s.fl) : NewLeanP5.own u ∈ s.WW g :=
  RN_WW s (mem_union_right _ (sub_enl _ _ (Finset.mem_image_of_mem _ hu)))

theorem mks_WW (s : Str g.p) {i : Fin 2} (hi : i ∈ s.mks) {x : Si (side M g.N)} (hx : x ∈ g.bx i g.N) : up M g.N x ∈ s.WW g := by
  refine R_WW s le_rfl ?_
  show x ∈ s.R g.N g.bx g.N
  rw [R_top]
  exact mem_biUnion.2 ⟨i, hi, hx⟩

theorem lt_of_ne {s : Str g.p} (hs : s.Valid g.N g.bx) {h : ℕ} (h0 : s.t h ≠ (∅, ∅, ∅)) : h < g.N := by
  by_contra h1
  exact h0 (hs.2 h (not_lt.1 h1))

theorem V_WW {s : Str g.p} (hs : s.Valid g.N g.bx) {h : ℕ} {e : El (side M h)} (he : e ∈ (s.t h).1) {x : Si (5 * side M h)}
    (hx : x ∈ ste e) : up M (h + 1) x ∈ s.WW g := by
  have hh : h < g.N := lt_of_ne hs fun h0 => by rw [h0] at he; exact absurd he (notMem_empty e)
  exact Rq_WW s hh (ThP.tchV_sub (Gg g s h) _ _ _ he (Finset.mem_image_of_mem _ hx))

theorem L_WW {s : Str g.p} (hs : s.Valid g.N g.bx) {h : ℕ} {e : El (side M h)} (he : e ∈ (s.t h).2.1) {x : Si (5 * side M h)}
    (hx : x ∈ ste e) : up M (h + 1) x ∈ s.WW g := by
  have hh : h < g.N := lt_of_ne hs fun h0 => by rw [h0] at he; exact absurd he (notMem_empty e)
  exact Rq_WW s hh (ThP.tchL_sub (Gg g s h) _ _ _ he (Finset.mem_image_of_mem _ hx))

theorem D_WW {s : Str g.p} (hs : s.Valid g.N g.bx) {h : ℕ} {x : Si (5 * side M h)} (he : (g.p h).pav x ∈ (s.t h).2.2) :
    up M (h + 1) x ∈ s.WW g := by
  have hh : h < g.N := lt_of_ne hs fun h0 => by rw [h0] at he; exact absurd he (notMem_empty _)
  exact Rq_WW s hh (ThP.tst_sub_rem (Gg g s h) _ _ _ ((hs.1 h hh).2.2.2 he))

/-! ## C. two structures -/

theorem isUnion_geo {h : ℕ} (q : Paving M h κ) {R R₁ R₂ : Finset (Si (5 * side M h))} (hR : R = R₁ ∪ R₂) :
    Geo.IsUnion (q.geo R) (q.geo R₁) (q.geo R₂) where
  nb₁ := rfl
  nb₂ := rfl
  tch₁ := rfl
  tch₂ := rfl
  R0 := by
    subst hR
    ext c
    simp only [Paving.geo, Finset.mem_image, mem_union]
    constructor
    · rintro ⟨x, h | h, rfl⟩
      · exact Or.inl ⟨x, h, rfl⟩
      · exact Or.inr ⟨x, h, rfl⟩
    · rintro (⟨x, h, rfl⟩ | ⟨x, h, rfl⟩)
      · exact ⟨x, Or.inl h, rfl⟩
      · exact ⟨x, Or.inr h, rfl⟩
  EE := by
    subst hR
    ext e
    simp only [Paving.geo, mem_filter, mem_univ, true_and, mem_inter, Finset.disjoint_left, mem_union, not_or]
    exact ⟨fun h => ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩, fun h x hx => ⟨h.1 hx, h.2 hx⟩⟩
  meets₁ := by
    intro e he
    simp only [Paving.geo, mem_filter, mem_univ, true_and, Finset.not_disjoint_iff] at he ⊢
    obtain ⟨x, h1, h2⟩ := he
    exact ⟨q.pav x, Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
  meets₂ := by
    intro e he
    simp only [Paving.geo, mem_filter, mem_univ, true_and, Finset.not_disjoint_iff] at he ⊢
    obtain ⟨x, h1, h2⟩ := he
    exact ⟨q.pav x, Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩

/-- sets of cubes over two separated sets are apart. -/
theorem apart_of_far {h : ℕ} (Rm : Finset (Si (5 * side M h))) {C C' : Finset (Si M)} (hF : FarS g.r C C') {A B : Finset (g.p h).Q}
    (hA : ∀ q ∈ A, ∃ x, (g.p h).pav x = q ∧ up M (h + 1) x ∈ C) (hB : ∀ q ∈ B, ∃ x, (g.p h).pav x = q ∧ up M (h + 1) x ∈ C') :
    ((g.p h).geo Rm).Apart A B := by
  intro q hq q' hq'
  obtain ⟨x, rfl, hx⟩ := hA q hq
  obtain ⟨x', rfl, hx'⟩ := hB q' hq'
  have h1 := hF _ hx _ hx'
  constructor
  · intro h2
    exact absurd (le_trans ((g.p h).diam x x' (Or.inl h2)) g.κ_le) (not_le.2 h1)
  · intro h2
    exact absurd (le_trans ((g.p h).diam x x' (Or.inr h2)) g.κ_le) (not_le.2 h1)

theorem apart_two {s s' : Str g.p} (hF : FarS g.r (s.WW g) (s'.WW g)) {h : ℕ} (hh : h < g.N) (Rm : Finset (Si (5 * side M h))) :
    ((g.p h).geo Rm).Apart (Rq g s h) (Rq g s' h) := by
  refine apart_of_far Rm hF (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨x, rfl⟩ := (g.p h).surj q
    exact ⟨x, rfl, Rq_WW s hh hq⟩
  · obtain ⟨x, rfl⟩ := (g.p h).surj q
    exact ⟨x, rfl, Rq_WW s' hh hq⟩

/-- one step of the union of two separated structures. -/
theorem join_step {s s' : Str g.p} (hs : s.Valid g.N g.bx) (hs' : s'.Valid g.N g.bx) (hF : FarS g.r (s.WW g) (s'.WW g)) {h : ℕ} (hh : h < g.N)
    (hR : Rr g (s.join s') (h + 1) = Rr g s (h + 1) ∪ Rr g s' (h + 1)) :
    (Gg g (s.join s') h).IsStr ((s.join s').t h) ∧ Rq g (s.join s') h = Rq g s h ∪ Rq g s' h ∧
      (Gg g (s.join s') h).tst ((s.join s').t h).1 ((s.join s').t h).2.1 ((s.join s').t h).2.2 =
        (Gg g s h).tst (s.t h).1 (s.t h).2.1 (s.t h).2.2 ∪ (Gg g s' h).tst (s'.t h).1 (s'.t h).2.1 (s'.t h).2.2 ∧
      (Gg g (s.join s') h).Low ((s.join s').t h).1 ((s.join s').t h).2.1 =
        (Gg g s h).Low (s.t h).1 (s.t h).2.1 ∪ (Gg g s' h).Low (s'.t h).1 (s'.t h).2.1 :=
  (Geo.locality _ _ (Gg g (s.join s') h) (Gg g s h) (Gg g s' h) (isUnion_geo (g.p h) hR)).1 (s.t h) (s'.t h) (hs.1 h hh) (hs'.1 h hh)
    (apart_two hF hh _)

theorem join_R {s s' : Str g.p} (hs : s.Valid g.N g.bx) (hs' : s'.Valid g.N g.bx) (hF : FarS g.r (s.WW g) (s'.WW g)) :
    ∀ k h, h + k = g.N → Rr g (s.join s') h = Rr g s h ∪ Rr g s' h := by
  intro k
  induction k with
  | zero =>
    intro h hk
    have hN : h = g.N := hk
    subst hN
    show (s.join s').R g.N g.bx g.N = s.R g.N g.bx g.N ∪ s'.R g.N g.bx g.N
    rw [R_top, R_top, R_top]
    ext x
    simp only [Str.join, mem_biUnion, mem_union]
    constructor
    · rintro ⟨i, h | h, hx⟩
      · exact Or.inl ⟨i, h, hx⟩
      · exact Or.inr ⟨i, h, hx⟩
    · rintro (⟨i, h, hx⟩ | ⟨i, h, hx⟩)
      · exact ⟨i, Or.inl h, hx⟩
      · exact ⟨i, Or.inr h, hx⟩
  | succ k ih =>
    intro h hk
    have hh : h < g.N := by omega
    have h1 := (join_step hs hs' hF hh (ih (h + 1) (by omega))).2.1
    ext y
    rw [mem_union, mem_Rr hh, mem_Rr hh, mem_Rr hh]
    have h2 : ∀ x, (g.p h).pav x ∈ Rq g (s.join s') h ↔ (g.p h).pav x ∈ Rq g s h ∨ (g.p h).pav x ∈ Rq g s' h := fun x => by
      rw [h1, mem_union]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (h2 x).1 hx with h3 | h3
      · exact Or.inl ⟨x, h3, rfl⟩
      · exact Or.inr ⟨x, h3, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, (h2 x).2 (Or.inl hx), rfl⟩
      · exact ⟨x, (h2 x).2 (Or.inr hx), rfl⟩

theorem join_R' {s s' : Str g.p} (hs : s.Valid g.N g.bx) (hs' : s'.Valid g.N g.bx) (hF : FarS g.r (s.WW g) (s'.WW g)) {h : ℕ} (hh : h ≤ g.N) :
    Rr g (s.join s') h = Rr g s h ∪ Rr g s' h := join_R hs hs' hF (g.N - h) h (by omega)

theorem join_valid {s s' : Str g.p} (hs : s.Valid g.N g.bx) (hs' : s'.Valid g.N g.bx) (hF : FarS g.r (s.WW g) (s'.WW g)) :
    (s.join s').Valid g.N g.bx := by
  refine ⟨fun h hh => (join_step hs hs' hF hh (join_R' hs hs' hF hh)).1, fun h hh => ?_⟩
  show Geo.join (s.t h) (s'.t h) = _
  rw [hs.2 h hh, hs'.2 h hh]
  simp [Geo.join]

theorem join_RN {s s' : Str g.p} (hs : s.Valid g.N g.bx) (hs' : s'.Valid g.N g.bx) (hF : FarS g.r (s.WW g) (s'.WW g)) :
    (s.join s').RN g.N g.bx g.ρf = s.RN g.N g.bx g.ρf ∪ s'.RN g.N g.bx g.ρf := by
  have h1 : Rz (s.join s') = Rz s ∪ Rz s' := join_R' hs hs' hF (Nat.zero_le _)
  have h2 : ((s.join s').fl.image NewLeanP5.own : Finset (Si M)) = s.fl.image NewLeanP5.own ∪ s'.fl.image NewLeanP5.own := by
    ext z
    simp only [Str.join, Finset.mem_image, mem_union]
    constructor
    · rintro ⟨u, h | h, rfl⟩
      · exact Or.inl ⟨u, h, rfl⟩
      · exact Or.inr ⟨u, h, rfl⟩
    · rintro (⟨u, h, rfl⟩ | ⟨u, h, rfl⟩)
      · exact ⟨u, Or.inl h, rfl⟩
      · exact ⟨u, Or.inr h, rfl⟩
  ext z
  rw [mem_union, mem_RN, mem_RN, mem_RN, h1, h2, enl_union, mem_union, mem_union]
  tauto

theorem join_WW {s s' : Str g.p} (hs : s.Valid g.N g.bx) (hs' : s'.Valid g.N g.bx) (hF : FarS g.r (s.WW g) (s'.WW g)) :
    (s.join s').WW g = s.WW g ∪ s'.WW g := by
  unfold Str.WW
  rw [join_RN hs hs' hF, enl_union]

/-! ## D. finite families -/

theorem str_ext {p : ∀ h, Paving M h κ} {s s' : Str p} (h1 : ∀ h, s.t h = s'.t h) (h2 : s.fl = s'.fl) (h3 : s.mks = s'.mks) : s = s' := by
  obtain ⟨t, f, m⟩ := s
  obtain ⟨t', f', m'⟩ := s'
  have h4 : t = t' := funext h1
  simp only at h2 h3
  rw [h4, h2, h3]

theorem joinF_insert (s : Str g.p) (σ : Finset (Str g.p)) : Str.joinF (insert s σ) = s.join (Str.joinF σ) := by
  refine str_ext (fun h => ?_) ?_ ?_
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext e; simp [Str.joinF, Str.join, Geo.join]
    · ext e; simp [Str.joinF, Str.join, Geo.join]
    · ext e; simp [Str.joinF, Str.join, Geo.join]
  · ext e; simp [Str.joinF, Str.join]
  · ext e; simp [Str.joinF, Str.join]

theorem empty_R : ∀ k h, h + k = g.N → Rr g (Str.joinF ∅) h = ∅ := by
  intro k
  induction k with
  | zero =>
    intro h hk
    have hN : h = g.N := hk
    subst hN
    show (Str.joinF ∅).R g.N g.bx g.N = ∅
    rw [R_top]
    simp [Str.joinF]
  | succ k ih =>
    intro h hk
    have hh : h < g.N := by omega
    ext y
    rw [mem_Rr hh]
    have h1 : Rq g (Str.joinF ∅) h = ∅ := by
      have h0 : (Gg g (Str.joinF ∅) h).R0 = ∅ := by
        show Finset.image _ (Rr g (Str.joinF ∅) (h + 1)) = ∅
        rw [ih (h + 1) (by omega)]
        exact Finset.image_empty _
      have h2 : ∀ j, (Gg g (Str.joinF ∅) h).dil j ∅ = ∅ := fun j => by
        induction j with
        | zero => rfl
        | succ j ij => ext q; simp [Geo.dil, ij]
      have h3 : (Gg g (Str.joinF ∅) h).start ∅ ∅ = ∅ := by
        simp [Geo.start, Geo.AA, Geo.UU, h0, h2]
      have h4 : (Gg g (Str.joinF ∅) h).rem' ∅ ∅ ∅ = (Gg g (Str.joinF ∅) h).start ∅ ∅ ∪ (Gg g (Str.joinF ∅) h).dil 2 ∅ :=
        ThP.rem_eq _ _ _ _ (Finset.empty_subset _)
      have h5 : (Gg g (Str.joinF ∅) h).rem' ∅ ∅ ∅ = ∅ := by rw [h4, h3, h2]; rfl
      exact h5
    simp [h1]

theorem empty_valid : (Str.joinF (∅ : Finset (Str g.p))).Valid g.N g.bx := by
  refine ⟨fun h _ => ⟨?_, ?_, ?_, ?_⟩, fun h _ => ?_⟩
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _
  · intro e he; exact absurd he (notMem_empty e)
  · exact Finset.empty_subset _
  · simp [Str.joinF]

theorem empty_RN : (Str.joinF (∅ : Finset (Str g.p))).RN g.N g.bx g.ρf = ∅ := by
  ext z
  rw [mem_RN]
  have h1 : Rz (g := g) (Str.joinF ∅) = ∅ := empty_R g.N 0 (Nat.zero_add _)
  have h2 : ((Str.joinF (∅ : Finset (Str g.p))).fl.image NewLeanP5.own : Finset (Si M)) = ∅ := by simp [Str.joinF]
  rw [h1, h2, enl_empty]
  simp

theorem isFam_sub {σ τ : Finset (Str g.p)} (h : IsFam g σ) (hτ : τ ⊆ σ) : IsFam g τ :=
  ⟨fun s hs => h.1 s (hτ hs), fun s hs s' hs' hn => h.2 s (hτ hs) s' (hτ hs') hn⟩

/-- the union of a family of separated components. -/
theorem fam_all (σ : Finset (Str g.p)) : IsFam g σ → (Str.joinF σ).Valid g.N g.bx ∧ (∀ h, h ≤ g.N → Rr g (Str.joinF σ) h = σ.biUnion fun s => Rr g s h) ∧
    (Str.joinF σ).RN g.N g.bx g.ρf = σ.biUnion (fun s => s.RN g.N g.bx g.ρf) ∧ (Str.joinF σ).WW g = σ.biUnion fun s => s.WW g := by
  induction σ using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨empty_valid, fun h hh => ?_, ?_, ?_⟩
    · rw [empty_R (g.N - h) h (by omega)]; rfl
    · rw [empty_RN]; rfl
    · unfold Str.WW; rw [empty_RN, enl_empty]; rfl
  | insert s σ hn ih =>
    intro hF
    obtain ⟨h1, h2, h3, h4⟩ := ih (isFam_sub hF (subset_insert s σ))
    have hs : s.Valid g.N g.bx := (hF.1 s (mem_insert_self s σ)).1
    have hA : FarS g.r (s.WW g) ((Str.joinF σ).WW g) := by
      intro z hz y hy
      rw [h4] at hy
      obtain ⟨s', hs', hy'⟩ := mem_biUnion.1 hy
      exact hF.2 s (mem_insert_self s σ) s' (mem_insert_of_mem hs') (fun h => hn (h ▸ hs')) z hz y hy'
    rw [joinF_insert]
    refine ⟨join_valid hs h1 hA, fun h hh => ?_, ?_, ?_⟩
    · rw [join_R' hs h1 hA hh, h2 h hh, biUnion_insert]
    · rw [join_RN hs h1 hA, h3, biUnion_insert]
    · rw [join_WW hs h1 hA, h4, biUnion_insert]

/-- the step sets of a family. -/
theorem fam_step (σ : Finset (Str g.p)) {h : ℕ} (hh : h < g.N) : IsFam g σ →
    Rq g (Str.joinF σ) h = (σ.biUnion fun s => Rq g s h) ∧
    (Gg g (Str.joinF σ) h).tst ((Str.joinF σ).t h).1 ((Str.joinF σ).t h).2.1 ((Str.joinF σ).t h).2.2 =
      (σ.biUnion fun s => (Gg g s h).tst (s.t h).1 (s.t h).2.1 (s.t h).2.2) ∧
    (Gg g (Str.joinF σ) h).Low ((Str.joinF σ).t h).1 ((Str.joinF σ).t h).2.1 = (σ.biUnion fun s => (Gg g s h).Low (s.t h).1 (s.t h).2.1) := by
  induction σ using Finset.induction_on with
  | empty =>
    intro _
    have h0 : Rq g (Str.joinF ∅) h = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨x, rfl⟩ := (g.p h).surj q
      have := Rq_R hh hq
      rw [empty_R (g.N - h) h (by omega)] at this
      exact notMem_empty _ this
    refine ⟨h0, ?_, ?_⟩
    · exact Finset.eq_empty_of_forall_notMem fun q hq => by
        have := ThP.tst_sub_rem _ _ _ _ hq
        rw [show (Gg g (Str.joinF ∅) h).rem' _ _ _ = ∅ from h0] at this
        exact notMem_empty _ this
    · refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨x, hx⟩ := ste_ne e
      have := ThP.tchLow_sub (Gg g (Str.joinF ∅) h) _ _ ((Str.joinF (∅ : Finset (Str g.p))).t h).2.2 he (Finset.mem_image_of_mem _ hx)
      rw [show (Gg g (Str.joinF ∅) h).rem' _ _ _ = ∅ from h0] at this
      exact notMem_empty _ this
  | insert s σ hn ih =>
    intro hF
    have hF' := isFam_sub hF (subset_insert s σ)
    obtain ⟨i1, i2, i3⟩ := ih hF'
    obtain ⟨h1, h2, h3, h4⟩ := fam_all σ hF'
    have hs : s.Valid g.N g.bx := (hF.1 s (mem_insert_self s σ)).1
    have hA : FarS g.r (s.WW g) ((Str.joinF σ).WW g) := by
      intro z hz y hy
      rw [h4] at hy
      obtain ⟨s', hs', hy'⟩ := mem_biUnion.1 hy
      exact hF.2 s (mem_insert_self s σ) s' (mem_insert_of_mem hs') (fun h => hn (h ▸ hs')) z hz y hy'
    rw [joinF_insert]
    obtain ⟨-, j1, j2, j3⟩ := join_step hs h1 hA hh (join_R' hs h1 hA hh)
    refine ⟨?_, ?_, ?_⟩
    · rw [j1, i1, biUnion_insert]
    · rw [j2, i2, biUnion_insert]
    · rw [j3, i3]
      ext e
      simp only [mem_union, mem_biUnion, mem_insert]
      constructor
      · rintro (h | ⟨a, ha, h⟩)
        · exact ⟨s, Or.inl rfl, h⟩
        · exact ⟨a, Or.inr ha, h⟩
      · rintro ⟨a, rfl | ha, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, ha, h⟩

/-! ## E. connected sets; the family is determined by its union -/

omit [NeZero M] in
/-- a connected set covered by two separated sets lies in the one that it meets. -/
theorem conn_part {r : ℕ} {S C C' : Finset (Si M)} (hS : ConnS r S) (hC : S ⊆ C ∪ C') (hF : FarS r C C') {z : Si M} (hz : z ∈ S) (hz' : z ∈ C) :
    S ⊆ C := by
  intro y hy
  have h := hS.2 z hz y hy
  induction h with
  | refl => exact hz'
  | tail _ h1 ih =>
    rcases mem_union.1 (hC h1.2.1) with h2 | h2
    · exact h2
    · exact absurd h1.2.2 (not_le.2 (hF _ (ih h1.1) _ h2))

theorem fam_eq_of_meet {σ : Finset (Str g.p)} (hF : IsFam g σ) {s s' : Str g.p} (hs : s ∈ σ) (hs' : s' ∈ σ) {z : Si M} (hz : z ∈ s.WW g) (hz' : z ∈ s'.WW g) :
    s = s' := by
  by_contra hn
  have := hF.2 s hs s' hs' hn z hz z hz'
  rw [dT_self] at this
  omega

/-- a connected set in the union of the sets `𝒲` of a family lies in the one that it meets. -/
theorem conn_fam {σ : Finset (Str g.p)} (hF : IsFam g σ) {S : Finset (Si M)} (hS : ConnS g.r S) (hC : S ⊆ σ.biUnion fun s => s.WW g)
    {s : Str g.p} (hs : s ∈ σ) {z : Si M} (hz : z ∈ S) (hz' : z ∈ s.WW g) : S ⊆ s.WW g := by
  refine conn_part (C' := (σ.erase s).biUnion fun s => s.WW g) hS (fun y hy => ?_) (fun y hy w hw => ?_) hz hz'
  · obtain ⟨a, ha, h⟩ := mem_biUnion.1 (hC hy)
    by_cases h1 : a = s
    · exact mem_union_left _ (h1 ▸ h)
    · exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_erase.2 ⟨h1, ha⟩, h⟩)
  · obtain ⟨a, ha, h⟩ := mem_biUnion.1 hw
    exact hF.2 s hs a (mem_erase.1 ha).2 (Ne.symm (mem_erase.1 ha).1) y hy w h

theorem member_le {σ σ' : Finset (Str g.p)} (hF : IsFam g σ) (hF' : IsFam g σ') (hJ : Str.joinF σ = Str.joinF σ') {s s' : Str g.p} (hs : s ∈ σ) (hs' : s' ∈ σ')
    (hW : s.WW g = s'.WW g) : (∀ h, (s.t h).1 ⊆ (s'.t h).1 ∧ (s.t h).2.1 ⊆ (s'.t h).2.1 ∧ (s.t h).2.2 ⊆ (s'.t h).2.2) ∧ s.fl ⊆ s'.fl ∧ s.mks ⊆ s'.mks := by
  have hv := (hF.1 s hs).1
  refine ⟨fun h => ⟨fun e he => ?_, fun e he => ?_, fun q hq => ?_⟩, fun u hu => ?_, fun i hi => ?_⟩
  · have h1 : e ∈ ((Str.joinF σ).t h).1 := mem_biUnion.2 ⟨s, hs, he⟩
    rw [hJ] at h1
    obtain ⟨a, ha, h2⟩ := mem_biUnion.1 h1
    obtain ⟨x, hx⟩ := ste_ne e
    rw [fam_eq_of_meet hF' hs' ha (hW ▸ V_WW hv he hx) (V_WW (hF'.1 a ha).1 h2 hx)]
    exact h2
  · have h1 : e ∈ ((Str.joinF σ).t h).2.1 := mem_biUnion.2 ⟨s, hs, he⟩
    rw [hJ] at h1
    obtain ⟨a, ha, h2⟩ := mem_biUnion.1 h1
    obtain ⟨x, hx⟩ := ste_ne e
    rw [fam_eq_of_meet hF' hs' ha (hW ▸ L_WW hv he hx) (L_WW (hF'.1 a ha).1 h2 hx)]
    exact h2
  · have h1 : q ∈ ((Str.joinF σ).t h).2.2 := mem_biUnion.2 ⟨s, hs, hq⟩
    rw [hJ] at h1
    obtain ⟨a, ha, h2⟩ := mem_biUnion.1 h1
    obtain ⟨x, rfl⟩ := (g.p h).surj q
    rw [fam_eq_of_meet hF' hs' ha (hW ▸ D_WW hv hq) (D_WW (hF'.1 a ha).1 h2)]
    exact h2
  · have h1 : u ∈ (Str.joinF σ).fl := mem_biUnion.2 ⟨s, hs, hu⟩
    rw [hJ] at h1
    obtain ⟨a, ha, h2⟩ := mem_biUnion.1 h1
    rw [fam_eq_of_meet hF' hs' ha (hW ▸ fl_WW s hu) (fl_WW a h2)]
    exact h2
  · have h1 : i ∈ (Str.joinF σ).mks := mem_biUnion.2 ⟨s, hs, hi⟩
    rw [hJ] at h1
    obtain ⟨a, ha, h2⟩ := mem_biUnion.1 h1
    obtain ⟨x, hx⟩ := g.bx_ne i
    rw [fam_eq_of_meet hF' hs' ha (hW ▸ mks_WW s hi hx) (mks_WW a h2 hx)]
    exact h2

theorem fam_sub {σ σ' : Finset (Str g.p)} (hF : IsFam g σ) (hF' : IsFam g σ') (hJ : Str.joinF σ = Str.joinF σ') : σ ⊆ σ' := by
  intro s hs
  have hW : (σ.biUnion fun s => s.WW g) = σ'.biUnion fun s => s.WW g := by
    rw [← (fam_all σ hF).2.2.2, ← (fam_all σ' hF').2.2.2, hJ]
  have hsub : s.WW g ⊆ σ'.biUnion fun s => s.WW g := fun z hz => hW ▸ mem_biUnion.2 ⟨s, hs, hz⟩
  obtain ⟨z, hz⟩ := (hF.1 s hs).2.1
  obtain ⟨s', hs', hz'⟩ := mem_biUnion.1 (hsub hz)
  have h1 : s.WW g ⊆ s'.WW g := conn_fam hF' (hF.1 s hs).2 hsub hs' hz hz'
  have hsub' : s'.WW g ⊆ σ.biUnion fun s => s.WW g := fun z hz => hW ▸ mem_biUnion.2 ⟨s', hs', hz⟩
  have h2 : s'.WW g ⊆ s.WW g := conn_fam hF (hF'.1 s' hs').2 hsub' hs hz' hz
  have h3 := Finset.Subset.antisymm h1 h2
  obtain ⟨a1, a2, a3⟩ := member_le hF hF' hJ hs hs' h3
  obtain ⟨b1, b2, b3⟩ := member_le hF' hF hJ.symm hs' hs h3.symm
  have h4 : s = s' := str_ext (fun h => Prod.ext (Finset.Subset.antisymm (a1 h).1 (b1 h).1)
    (Prod.ext (Finset.Subset.antisymm (a1 h).2.1 (b1 h).2.1) (Finset.Subset.antisymm (a1 h).2.2 (b1 h).2.2)))
    (Finset.Subset.antisymm a2 b2) (Finset.Subset.antisymm a3 b3)
  exact h4 ▸ hs'

/-! ## F. a structure over two separated parts is the union of two structures -/

/-- the removed sites over `C`; the removed cubes over `C`. -/
def part (s : Str g.p) (C : Finset (Si M)) (h : ℕ) : Finset (Si (side M h)) := (Rr g s h).filter fun x => up M h x ∈ C
def Cq (s : Str g.p) (C : Finset (Si M)) (h : ℕ) : Finset (g.p h).Q :=
  (Rq g s h).filter fun q => ∃ x, (g.p h).pav x = q ∧ up M (h + 1) x ∈ C

theorem mem_part (s : Str g.p) (C : Finset (Si M)) (h : ℕ) (x : Si (side M h)) : x ∈ part s C h ↔ x ∈ Rr g s h ∧ up M h x ∈ C := mem_filter

theorem mem_Cq (s : Str g.p) (C : Finset (Si M)) (h : ℕ) (q : (g.p h).Q) :
    q ∈ Cq s C h ↔ q ∈ Rq g s h ∧ ∃ x, (g.p h).pav x = q ∧ up M (h + 1) x ∈ C := mem_filter

/-- all sites of a removed cube over `C` lie over `C`. -/
theorem Cq_all {s : Str g.p} {C C' : Finset (Si M)} (hF : FarS g.r C C') (hW : s.WW g = C ∪ C') {h : ℕ} (hh : h < g.N) {x : Si (5 * side M h)}
    (hx : (g.p h).pav x ∈ Cq s C h) : up M (h + 1) x ∈ C := by
  obtain ⟨h1, x', h2, h3⟩ := (mem_Cq s C h _).1 hx
  have h4 := Rq_WW s hh h1
  rw [hW] at h4
  rcases mem_union.1 h4 with h5 | h5
  · exact h5
  · exact absurd (le_trans ((g.p h).diam x' x (Or.inl h2)) g.κ_le) (not_le.2 (hF _ h3 _ h5))

theorem box_part {s : Str g.p} {C C' : Finset (Si M)} (hF : FarS g.r C C') (hW : s.WW g = C ∪ C') {i : Fin 2} (hi : i ∈ s.mks) {x : Si (side M g.N)}
    (hx : x ∈ g.bx i g.N) (hx' : up M g.N x ∈ C) : ∀ y ∈ g.bx i g.N, up M g.N y ∈ C := by
  intro y hy
  refine conn_part (g.bx_conn i) (fun z hz => ?_) hF (Finset.mem_image_of_mem _ hx) hx' (Finset.mem_image_of_mem _ hy)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
  rw [← hW]
  exact mks_WW s hi hw

/-- one of the two parts: its removed sets are the parts of the removed sets. -/
theorem side_R {s s₁ : Str g.p} {C C' : Finset (Si M)} (hF : FarS g.r C C') (hW : s.WW g = C ∪ C')
    (hq : ∀ h, h < g.N → ((g.p h).geo (part s C (h + 1))).rem' (s₁.t h).1 (s₁.t h).2.1 (s₁.t h).2.2 = Cq s C h)
    (hm : s₁.mks = s.mks.filter fun i => ∀ y ∈ g.bx i g.N, up M g.N y ∈ C) : ∀ k h, h + k = g.N → Rr g s₁ h = part s C h := by
  intro k
  induction k with
  | zero =>
    intro h hk
    have hN : h = g.N := hk
    subst hN
    ext x
    rw [mem_part]
    show x ∈ s₁.R g.N g.bx g.N ↔ x ∈ s.R g.N g.bx g.N ∧ _
    rw [R_top, R_top, hm]
    simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h3⟩
      exact ⟨⟨i, h1, h3⟩, h2 x h3⟩
    · rintro ⟨⟨i, h1, h3⟩, h4⟩
      exact ⟨i, ⟨h1, box_part hF hW h1 h3 h4⟩, h3⟩
  | succ k ih =>
    intro h hk
    have hh : h < g.N := by omega
    have h1 : Rq g s₁ h = Cq s C h := by
      have e := ih (h + 1) (by omega)
      show ((g.p h).geo (Rr g s₁ (h + 1))).rem' _ _ _ = _
      rw [e]
      exact hq h hh
    ext y
    rw [mem_part, mem_Rr hh, mem_Rr hh, h1]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ((mem_Cq s C h _).1 hx).1, rfl⟩, Cq_all hF hW hh hx⟩
    · rintro ⟨⟨x, hx, rfl⟩, h2⟩
      exact ⟨x, (mem_Cq s C h _).2 ⟨hx, x, rfl, h2⟩, rfl⟩

theorem side_WW {s s₁ : Str g.p} {C C' : Finset (Si M)} (hF : FarS g.r C C') (hW : s.WW g = C ∪ C')
    (hR : Rr g s₁ 0 = part s C 0) (hf : s₁.fl = s.fl.filter fun u => NewLeanP5.own u ∈ C) : s₁.WW g = C := by
  have h0 : ∀ z, z ∈ Rz s₁ ↔ z ∈ Rz s ∧ z ∈ C := by
    intro z
    have h1 : Rz s₁ = part s C 0 := hR
    rw [h1]
    exact mem_part s C 0 z
  have h1 : (s₁.fl.image NewLeanP5.own : Finset (Si M)) = s.fl.image NewLeanP5.own ∩ C := by
    ext z
    rw [hf, mem_inter, Finset.mem_image, Finset.mem_image]
    simp only [mem_filter]
    constructor
    · rintro ⟨u, ⟨h, h'⟩, rfl⟩; exact ⟨⟨u, h, rfl⟩, h'⟩
    · rintro ⟨⟨u, h, rfl⟩, h'⟩; exact ⟨u, ⟨h, h'⟩, rfl⟩
  have h2 : enl (s.fl.image NewLeanP5.own) g.ρf ⊆ C ∪ C' := by
    rw [← hW]
    exact (fun z hz => RN_WW s (mem_union_right _ hz))
  have h3 : s₁.RN g.N g.bx g.ρf = s.RN g.N g.bx g.ρf ∩ C := by
    ext z
    rw [mem_inter, mem_RN, mem_RN, h0, h1, enl_part g.r_pos hF _ h2, mem_inter]
    tauto
  have h4 : enl (s.RN g.N g.bx g.ρf) g.ρw ⊆ C ∪ C' := by rw [← hW]; exact Finset.Subset.refl _
  unfold Str.WW
  rw [h3, enl_part g.r_pos hF _ h4]
  show s.WW g ∩ C = C
  rw [hW]
  exact inter_eq_right.2 subset_union_left

/-- the splitting of a structure. -/
theorem split {s : Str g.p} (hs : s.Valid g.N g.bx) {C C' : Finset (Si M)} (hF : FarS g.r C C') (hW : s.WW g = C ∪ C') :
    ∃ s₁ s₂ : Str g.p, s₁.Valid g.N g.bx ∧ s₂.Valid g.N g.bx ∧ s₁.join s₂ = s ∧ s₁.WW g = C ∧ s₂.WW g = C' := by
  have hF' := farS_symm hF
  have hW' : s.WW g = C' ∪ C := by rw [hW, union_comm]
  have key : ∀ h, ∃ q : Trip (g.p h) × Trip (g.p h), Geo.join q.1 q.2 = s.t h ∧ (g.N ≤ h → q.1 = (∅, ∅, ∅) ∧ q.2 = (∅, ∅, ∅)) ∧
      (h < g.N → ((g.p h).geo (part s C (h + 1))).IsStr q.1 ∧ ((g.p h).geo (part s C' (h + 1))).IsStr q.2 ∧
        ((g.p h).geo (part s C (h + 1))).rem' q.1.1 q.1.2.1 q.1.2.2 = Cq s C h ∧
        ((g.p h).geo (part s C' (h + 1))).rem' q.2.1 q.2.2.1 q.2.2.2 = Cq s C' h) := by
    intro h
    rcases Nat.lt_or_ge h g.N with hh | hh
    · have hR : Rr g s (h + 1) = part s C (h + 1) ∪ part s C' (h + 1) := by
        ext x
        rw [mem_union, mem_part, mem_part]
        constructor
        · intro hx
          have h1 := R_WW s hh hx
          rw [hW] at h1
          rcases mem_union.1 h1 with h2 | h2
          · exact Or.inl ⟨hx, h2⟩
          · exact Or.inr ⟨hx, h2⟩
        · rintro (h1 | h1) <;> exact h1.1
      have hU := isUnion_geo (g.p h) hR
      have hC : Rq g s h = Cq s C h ∪ Cq s C' h := by
        ext q
        rw [mem_union, mem_Cq, mem_Cq]
        constructor
        · intro hq
          obtain ⟨x, rfl⟩ := (g.p h).surj q
          have h1 := Rq_WW s hh hq
          rw [hW] at h1
          rcases mem_union.1 h1 with h2 | h2
          · exact Or.inl ⟨hq, x, rfl, h2⟩
          · exact Or.inr ⟨hq, x, rfl, h2⟩
        · rintro (h1 | h1) <;> exact h1.1
      have hA : (Gg g s h).Apart (Cq s C h) (Cq s C' h) :=
        apart_of_far _ hF (fun q hq => ((mem_Cq s C h q).1 hq).2) (fun q hq => ((mem_Cq s C' h q).1 hq).2)
      have hR0 : ∀ D : Finset (Si M), ((g.p h).geo (part s D (h + 1))).R0 ⊆ Cq s D h := by
        intro D q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨h1, h2⟩ := (mem_part s D (h + 1) x).1 hx
        exact (mem_Cq s D h _).2 ⟨R0_mem h1, x, rfl, h2⟩
      obtain ⟨q, ⟨q1, q2, q3, q4, q5⟩, -⟩ := (Geo.locality _ _ _ _ _ hU).2 (s.t h) (hs.1 h hh) (Cq s C h) (Cq s C' h) hC hA (hR0 C) (hR0 C')
      exact ⟨q, q3, fun h1 => absurd hh (not_lt.2 h1), fun _ => ⟨q1, q2, q4, q5⟩⟩
    · refine ⟨((∅, ∅, ∅), (∅, ∅, ∅)), ?_, fun _ => ⟨rfl, rfl⟩, fun h1 => absurd h1 (not_lt.2 hh)⟩
      rw [hs.2 h hh]
      simp [Geo.join]
  choose q hq1 hq2 hq3 using key
  let s₁ : Str g.p := ⟨fun h => (q h).1, s.fl.filter fun u => NewLeanP5.own u ∈ C, s.mks.filter fun i => ∀ y ∈ g.bx i g.N, up M g.N y ∈ C⟩
  let s₂ : Str g.p := ⟨fun h => (q h).2, s.fl.filter fun u => NewLeanP5.own u ∈ C', s.mks.filter fun i => ∀ y ∈ g.bx i g.N, up M g.N y ∈ C'⟩
  have r1 : ∀ h, h ≤ g.N → Rr g s₁ h = part s C h := fun h hh =>
    side_R (s₁ := s₁) hF hW (fun h hh => (hq3 h hh).2.2.1) rfl (g.N - h) h (by omega)
  have r2 : ∀ h, h ≤ g.N → Rr g s₂ h = part s C' h := fun h hh =>
    side_R (s₁ := s₂) hF' hW' (fun h hh => (hq3 h hh).2.2.2) rfl (g.N - h) h (by omega)
  refine ⟨s₁, s₂, ⟨fun h hh => ?_, fun h hh => (hq2 h hh).1⟩, ⟨fun h hh => ?_, fun h hh => (hq2 h hh).2⟩, ?_, ?_, ?_⟩
  · show ((g.p h).geo (Rr g s₁ (h + 1))).IsStr _
    rw [r1 (h + 1) hh]
    exact (hq3 h hh).1
  · show ((g.p h).geo (Rr g s₂ (h + 1))).IsStr _
    rw [r2 (h + 1) hh]
    exact (hq3 h hh).2.1
  · refine str_ext (fun h => hq1 h) ?_ ?_
    · ext u
      simp only [Str.join, s₁, s₂, mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hu
        have h1 := fl_WW s hu
        rw [hW] at h1
        rcases mem_union.1 h1 with h2 | h2
        · exact Or.inl ⟨hu, h2⟩
        · exact Or.inr ⟨hu, h2⟩
    · ext i
      simp only [Str.join, s₁, s₂, mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hi
        obtain ⟨x, hx⟩ := g.bx_ne i
        have h1 := mks_WW s hi hx
        rw [hW] at h1
        rcases mem_union.1 h1 with h2 | h2
        · exact Or.inl ⟨hi, box_part hF hW hi hx h2⟩
        · exact Or.inr ⟨hi, box_part hF' hW' hi hx h2⟩
  · exact side_WW (s₁ := s₁) hF hW (r1 0 (Nat.zero_le _)) rfl
  · exact side_WW (s₁ := s₂) hF' hW' (r2 0 (Nat.zero_le _)) rfl

/-! ## G. every structure is the union of its components -/

omit [NeZero M] in
/-- a non-empty set of cubes is the union of a connected set and a set that is more than `r` away and smaller. -/
theorem class_split {r : ℕ} (W : Finset (Si M)) (hW : W.Nonempty) : ∃ C C' : Finset (Si M), W = C ∪ C' ∧ FarS r C C' ∧ ConnS r C ∧ C'.card < W.card := by
  obtain ⟨z, hz⟩ := hW
  let rel : Si M → Si M → Prop := fun u v => u ∈ W ∧ v ∈ W ∧ NewLeanP5.dT u v ≤ r
  let C := W.filter fun y => Relation.ReflTransGen rel z y
  have hC : ∀ y, y ∈ C ↔ y ∈ W ∧ Relation.ReflTransGen rel z y := fun y => mem_filter
  have hzC : z ∈ C := (hC z).2 ⟨hz, Relation.ReflTransGen.refl⟩
  let relC : Si M → Si M → Prop := fun u v => u ∈ C ∧ v ∈ C ∧ NewLeanP5.dT u v ≤ r
  have h1 : ∀ y, Relation.ReflTransGen rel z y → Relation.ReflTransGen relC z y := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail h2 h3 ih => exact ih.tail ⟨(hC _).2 ⟨h3.1, h2⟩, (hC _).2 ⟨h3.2.1, h2.tail h3⟩, h3.2.2⟩
  have h2 : ∀ u v, Relation.ReflTransGen relC u v → Relation.ReflTransGen relC v u := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h3 ih => exact Relation.ReflTransGen.head ⟨h3.2.1, h3.1, by rw [dT_comm]; exact h3.2.2⟩ ih
  refine ⟨C, W \ C, (union_sdiff_of_subset (filter_subset _ _)).symm, ?_, ⟨⟨z, hzC⟩, fun u hu v hv => ?_⟩, ?_⟩
  · intro u hu v hv
    obtain ⟨v1, v2⟩ := mem_sdiff.1 hv
    by_contra h3
    exact v2 ((hC v).2 ⟨v1, ((hC u).1 hu).2.tail ⟨((hC u).1 hu).1, v1, not_lt.1 h3⟩⟩)
  · exact (h2 _ _ (h1 u ((hC u).1 hu).2)).trans (h1 v ((hC v).1 hv).2)
  · exact Finset.card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h hz)).2 hzC⟩

theorem eq_empty {s : Str g.p} (hs : s.Valid g.N g.bx) (hW : s.WW g = ∅) : s = Str.joinF ∅ := by
  have h0 : ∀ z, z ∉ s.WW g := fun z hz => by rw [hW] at hz; exact notMem_empty z hz
  refine str_ext (fun h => Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ ?_
  · refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨x, hx⟩ := ste_ne e
    exact h0 _ (V_WW hs he hx)
  · refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨x, hx⟩ := ste_ne e
    exact h0 _ (L_WW hs he hx)
  · refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨x, rfl⟩ := (g.p h).surj q
    exact h0 _ (D_WW hs hq)
  · exact Finset.eq_empty_of_forall_notMem fun u hu => h0 _ (fl_WW s hu)
  · refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨x, hx⟩ := g.bx_ne i
    exact h0 _ (mks_WW s hi hx)

theorem exists_fam : ∀ (n : ℕ) (s : Str g.p), s.Valid g.N g.bx → (s.WW g).card = n → ∃ σ, IsFam g σ ∧ Str.joinF σ = s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hn
    rcases (s.WW g).eq_empty_or_nonempty with h0 | h0
    · exact ⟨∅, ⟨fun s hs => absurd hs (notMem_empty s), fun s hs => absurd hs (notMem_empty s)⟩, (eq_empty hs h0).symm⟩
    · obtain ⟨C, C', hW, hF, hC, hc⟩ := class_split (r := g.r) (s.WW g) h0
      obtain ⟨s₁, s₂, v1, v2, hj, w1, w2⟩ := split hs hF hW
      obtain ⟨σ, hσ, hσ2⟩ := ih (s₂.WW g).card (by rw [w2, ← hn]; exact hc) s₂ v2 rfl
      have hu : C' = σ.biUnion fun s => s.WW g := by rw [← (fam_all σ hσ).2.2.2, hσ2, w2]
      have hfar : ∀ a ∈ σ, FarS g.r (s₁.WW g) (a.WW g) := by
        intro a ha z hz y hy
        rw [w1] at hz
        exact hF z hz y (by rw [hu]; exact mem_biUnion.2 ⟨a, ha, hy⟩)
      refine ⟨insert s₁ σ, ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, by rw [joinF_insert, hσ2, hj]⟩
      · rcases mem_insert.1 ha with rfl | ha
        · exact ⟨v1, by rw [w1]; exact hC⟩
        · exact hσ.1 a ha
      · rcases mem_insert.1 ha with ha1 | ha1
        · rcases mem_insert.1 hb with hb1 | hb1
          · exact absurd (ha1.trans hb1.symm) hab
          · rw [ha1]; exact hfar b hb1
        · rcases mem_insert.1 hb with hb1 | hb1
          · rw [hb1]; exact farS_symm (hfar a ha1)
          · exact hσ.2 a ha1 b hb1 hab

/-! ## H. finitely many structures -/

theorem valid_finite : {s : Str g.p | s.Valid g.N g.bx}.Finite := by
  let f : Str g.p → (∀ h : Fin g.N, Trip (g.p h)) × Finset (NewLeanP5.A0Var M) × Finset (Fin 2) := fun s => (fun h => s.t h, s.fl, s.mks)
  have i1 : ∀ h : Fin g.N, Finite (Trip (g.p h)) := fun h => inferInstance
  have i2 : Finite (NewLeanP5.A0Var M) := inferInstanceAs (Finite (Si M ⊕ Bo M))
  have i3 : Finite ((∀ h : Fin g.N, Trip (g.p h)) × Finset (NewLeanP5.A0Var M) × Finset (Fin 2)) := inferInstance
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  intro s hs s' hs' h
  have h1 : (fun h : Fin g.N => s.t h) = fun h : Fin g.N => s'.t h := congrArg Prod.fst h
  have h2 : s.fl = s'.fl := congrArg (fun x => x.2.1) h
  have h3 : s.mks = s'.mks := congrArg (fun x => x.2.2) h
  refine str_ext (fun j => ?_) h2 h3
  rcases Nat.lt_or_ge j g.N with hj | hj
  · exact congrFun h1 ⟨j, hj⟩
  · rw [hs.2 j hj, hs'.2 j hj]

end SbP

/-! ## the two statements of the module -/

/-- **Lemma 5.1 for all steps.** -/
theorem structBij : StructBij := by
  intro M κ _ g
  refine ⟨SbP.valid_finite, ⟨fun σ hσ => (SbP.fam_all σ hσ).1, fun σ hσ σ' hσ' hJ => ?_, fun s hs => ?_⟩, fun σ hσ => (SbP.fam_all σ hσ).2⟩
  · exact Finset.Subset.antisymm (SbP.fam_sub hσ hσ' hJ) (SbP.fam_sub hσ' hσ hJ.symm)
  · exact SbP.exists_fam _ s hs rfl

/-- the step sets of a family. -/
theorem structStep : StructStep := by
  intro M κ _ g σ hσ h hh
  obtain ⟨h1, h2, h3⟩ := SbP.fam_step σ hh hσ
  refine ⟨?_, h2, h3, fun s hs s' hs' hn => SbP.apart_two (hσ.2 s hs s' hs' hn) hh _⟩
  ext x
  have h4 : (g.p h).pav x ∈ SbP.Rq g (Str.joinF σ) h ↔ ∃ s ∈ σ, (g.p h).pav x ∈ SbP.Rq g s h := by rw [h1, mem_biUnion]
  refine (SbP.mem_hold _ _ _ x).trans (h4.trans ⟨?_, ?_⟩)
  · rintro ⟨s, hs, hx⟩
    exact mem_biUnion.2 ⟨s, hs, (SbP.mem_hold _ _ _ x).2 hx⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_biUnion.1 hx
    exact ⟨s, hs, (SbP.mem_hold _ _ _ x).1 hx⟩

end

end PaperLean

#print axioms PaperLean.structBij
#print axioms PaperLean.structStep
