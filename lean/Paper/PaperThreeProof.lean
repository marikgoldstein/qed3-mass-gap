import PaperThree

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace ThP

variable {E Q : Type} [Fintype E] [LinearOrder E] [Fintype Q] (g : Geo E Q)

/-! ## A. `dil`, `outer`, `rounds` -/

theorem mem_dil_succ (j : ℕ) (S : Finset Q) (q : Q) :
    q ∈ g.dil (j + 1) S ↔ ∃ q' ∈ g.dil j S, q = q' ∨ g.nb q' q := by
  simp [Geo.dil]

theorem dil_mono (j : ℕ) {S T : Finset Q} (h : S ⊆ T) : g.dil j S ⊆ g.dil j T := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro q hq
    obtain ⟨q', hq', h'⟩ := (mem_dil_succ g j S q).1 hq
    exact (mem_dil_succ g j T q).2 ⟨q', ih hq', h'⟩

theorem dil_union (j : ℕ) (S T : Finset Q) : g.dil j (S ∪ T) = g.dil j S ∪ g.dil j T := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext q
    rw [mem_union, mem_dil_succ, mem_dil_succ, mem_dil_succ, ih]
    constructor
    · rintro ⟨q', hq', h'⟩
      rcases mem_union.1 hq' with h | h
      · exact Or.inl ⟨q', h, h'⟩
      · exact Or.inr ⟨q', h, h'⟩
    · rintro (⟨q', hq', h'⟩ | ⟨q', hq', h'⟩)
      · exact ⟨q', mem_union_left _ hq', h'⟩
      · exact ⟨q', mem_union_right _ hq', h'⟩

theorem dil_succ_sub (j : ℕ) (S : Finset Q) : g.dil j S ⊆ g.dil (j + 1) S :=
  fun q hq => (mem_dil_succ g j S q).2 ⟨q, hq, Or.inl rfl⟩

theorem dil_le {i j : ℕ} (h : i ≤ j) (S : Finset Q) : g.dil i S ⊆ g.dil j S := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ j _ ih => exact ih.trans (dil_succ_sub g j S)

theorem sub_dil (j : ℕ) (S : Finset Q) : S ⊆ g.dil j S := dil_le g (Nat.zero_le j) S

theorem nb_mem_dil {j : ℕ} {S : Finset Q} {q q' : Q} (hq : q ∈ g.dil j S) (h : g.nb q q') : q' ∈ g.dil (j + 1) S :=
  (mem_dil_succ g j S q').2 ⟨q, hq, Or.inr h⟩

theorem mem_outer (R : Finset Q) (q : Q) : q ∈ g.outer R ↔ q ∈ R ∧ ∃ q', q' ∉ R ∧ g.nb q q' := by
  simp [Geo.outer]

theorem outer_sub (R : Finset Q) : g.outer R ⊆ R := fun q hq => ((mem_outer g R q).1 hq).1

/-- a cube of the outermost layer of a set that contains `dil j A` is not in `dil i A`, `i < j`. -/
theorem outer_not_mem {i j : ℕ} (hij : i < j) {A R : Finset Q} (h : g.dil j A ⊆ R) {q : Q} (hq : q ∈ g.outer R) :
    q ∉ g.dil i A := by
  intro hq'
  obtain ⟨_, q', h1, h2⟩ := (mem_outer g R q).1 hq
  exact h1 (h (dil_le g hij A (nb_mem_dil g hq' h2)))

/-- the cubes tested in the next round. -/
def new (p : Finset Q × Finset Q) : Finset Q := g.outer p.1 \ p.2

/-- one round of the third test. -/
def step (D : Finset Q) (p : Finset Q × Finset Q) : Finset Q × Finset Q :=
  (p.1 ∪ g.dil 2 (D ∩ new g p), p.2 ∪ new g p)

theorem rounds_succ (R D : Finset Q) (i : ℕ) : g.rounds R D (i + 1) = step g D (g.rounds R D i) := rfl

theorem rounds_eq (R D : Finset Q) (i : ℕ) : g.rounds R D i = (step g D)^[i] (R, ∅) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [rounds_succ, ih, Function.iterate_succ_apply']

theorem rounds_mono1 (R D : Finset Q) {i j : ℕ} (h : i ≤ j) : (g.rounds R D i).1 ⊆ (g.rounds R D j).1 := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ j _ ih => exact ih.trans subset_union_left

theorem rounds_mono2 (R D : Finset Q) {i j : ℕ} (h : i ≤ j) : (g.rounds R D i).2 ⊆ (g.rounds R D j).2 := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ j _ ih => exact ih.trans subset_union_left

/-- the tested cubes lie in the removed set. -/
theorem rounds_sub (R D : Finset Q) (i : ℕ) : (g.rounds R D i).2 ⊆ (g.rounds R D i).1 := by
  induction i with
  | zero => exact empty_subset _
  | succ i ih =>
    rw [rounds_succ]
    refine union_subset (ih.trans subset_union_left) ?_
    exact (sdiff_subset.trans (outer_sub g _)).trans subset_union_left

theorem start_sub (R D : Finset Q) (i : ℕ) : R ⊆ (g.rounds R D i).1 := rounds_mono1 g R D (Nat.zero_le i)

/-- a tested cube is in the outermost layer of some earlier removed set. -/
theorem rounds_tst_mem (R D : Finset Q) (i : ℕ) {q : Q} (hq : q ∈ (g.rounds R D i).2) :
    ∃ j < i, q ∈ new g (g.rounds R D j) := by
  induction i with
  | zero => exact absurd hq (notMem_empty q)
  | succ i ih =>
    rw [rounds_succ] at hq
    rcases mem_union.1 hq with h | h
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, by omega, h'⟩
    · exact ⟨i, by omega, h⟩

/-- if nothing new is tested, nothing changes any more. -/
theorem step_stable (D : Finset Q) (p : Finset Q × Finset Q) (h : new g p = ∅) : step g D p = p := by
  have h2 : g.dil 2 (∅ : Finset Q) = ∅ := by
    ext q
    simp [Geo.dil]
  simp [step, h, h2]

theorem new_step_empty (D : Finset Q) (p : Finset Q × Finset Q) (h : new g p = ∅) : new g (step g D p) = ∅ := by
  rw [step_stable g D p h, h]

/-- after `i` rounds nothing new is left or at least `i` cubes are tested. -/
theorem rounds_card (R D : Finset Q) (i : ℕ) : new g (g.rounds R D i) = ∅ ∨ i ≤ (g.rounds R D i).2.card := by
  induction i with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ i ih =>
    by_cases h : new g (g.rounds R D i) = ∅
    · left
      rw [rounds_succ]
      exact new_step_empty g D _ h
    · right
      rcases ih with h' | h'
      · exact absurd h' h
      · have hd : Disjoint (g.rounds R D i).2 (new g (g.rounds R D i)) := disjoint_sdiff
        have hc : ((g.rounds R D (i + 1)).2).card = (g.rounds R D i).2.card + (new g (g.rounds R D i)).card := by
          rw [rounds_succ]
          exact card_union_of_disjoint hd
        have h1 : 0 < (new g (g.rounds R D i)).card := card_pos.2 (nonempty_iff_ne_empty.2 h)
        omega

/-- after `card Q + 1` rounds the outermost layer of the removed set is tested. -/
theorem outer_sub_tst (R D : Finset Q) :
    g.outer (g.rounds R D (Fintype.card Q + 1)).1 ⊆ (g.rounds R D (Fintype.card Q + 1)).2 := by
  rcases rounds_card g R D (Fintype.card Q + 1) with h | h
  · exact sdiff_eq_empty_iff_subset.1 h
  · have := card_le_univ (g.rounds R D (Fintype.card Q + 1)).2
    omega

/-- the removed set: the start and two layers around the late origins that were tested. -/
theorem rounds_fst (R D : Finset Q) (i : ℕ) : (g.rounds R D i).1 = R ∪ g.dil 2 (D ∩ (g.rounds R D i).2) := by
  induction i with
  | zero =>
    have h2 : g.dil 2 (∅ : Finset Q) = ∅ := by
      ext q
      simp [Geo.dil]
    change R = R ∪ g.dil 2 (D ∩ ∅)
    simp [h2]
  | succ i ih =>
    rw [rounds_succ]
    change (g.rounds R D i).1 ∪ g.dil 2 (D ∩ new g (g.rounds R D i)) =
      R ∪ g.dil 2 (D ∩ ((g.rounds R D i).2 ∪ new g (g.rounds R D i)))
    rw [inter_union_distrib_left, dil_union, ← union_assoc, ← ih]

/-! ## B. the third test: the sum over the late origins -/

/-- the late origins among already tested cubes play no role. -/
theorem run_congr (n : ℕ) (D D' : Finset Q) (p : Finset Q × Finset Q) (h : ∀ q ∉ p.2, (q ∈ D ↔ q ∈ D')) :
    (step g D)^[n] p = (step g D')^[n] p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hs : step g D p = step g D' p := by
      have h1 : D ∩ new g p = D' ∩ new g p := by
        ext q
        simp only [mem_inter]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(h q (mem_sdiff.1 h2).2).1 h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(h q (mem_sdiff.1 h2).2).2 h1, h2⟩
      simp only [step, h1]
    rw [hs]
    exact ih _ fun q hq => h q fun h' => hq (mem_union_left _ h')

/-- the first round, split off. -/
theorem run_split (n : ℕ) (D D₁ D' : Finset Q) (p : Finset Q × Finset Q) (h1 : D ∩ new g p = D₁)
    (h2 : ∀ q ∉ p.2 ∪ new g p, (q ∈ D ↔ q ∈ D')) : (step g D)^[n + 1] p = (step g D')^[n] (step g D₁ p) := by
  rw [Function.iterate_succ_apply]
  have h3 : step g D p = step g D₁ p := by
    have h4 : D₁ ∩ new g p = D₁ := by
      rw [← h1]
      exact inter_eq_left.2 inter_subset_right
    simp only [step, h1, h4]
  rw [h3]
  exact run_congr g n D D' _ h2

theorem run_mono1 (n : ℕ) (D : Finset Q) (p : Finset Q × Finset Q) : p.1 ⊆ ((step g D)^[n] p).1 := by
  induction n generalizing p with
  | zero => exact Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact subset_union_left.trans (ih (step g D p))

theorem run_mono2 (n : ℕ) (D : Finset Q) (p : Finset Q × Finset Q) : p.2 ⊆ ((step g D)^[n] p).2 := by
  induction n generalizing p with
  | zero => exact Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact subset_union_left.trans (ih (step g D p))

/-- **the third test**: from any state, the factors of all choices of the late origins sum to the windows of the cubes not yet tested. -/
theorem third (N R₀ : Finset Q) (hN : ∀ R, R₀ ⊆ R → g.outer R ⊆ N) (w s : Q → ℝ) (n : ℕ) :
    ∀ p : Finset Q × Finset Q, R₀ ⊆ p.1 →
      ∑ D ∈ univ.filter (fun D : Finset Q => D ⊆ ((step g D)^[n] p).2 \ p.2),
        ((∏ q ∈ N \ ((step g D)^[n] p).2, w q) * (∏ q ∈ (((step g D)^[n] p).2 \ p.2) \ D, s q) * ∏ q ∈ D, (w q - s q)) =
      ∏ q ∈ N \ p.2, w q := by
  induction n with
  | zero =>
    intro p _
    have h : univ.filter (fun D : Finset Q => D ⊆ ((step g D)^[0] p).2 \ p.2) = {∅} := by
      ext D
      simp
    rw [h, sum_singleton]
    simp
  | succ n ih =>
    intro p hp
    have hnewN : new g p ⊆ N := sdiff_subset.trans (hN _ hp)
    have hdisj : Disjoint p.2 (new g p) := disjoint_sdiff
    -- the right side as a double sum
    have hR : ∏ q ∈ N \ p.2, w q = ∑ D₁ ∈ (new g p).powerset, ((∏ q ∈ D₁, (w q - s q)) * ∏ q ∈ new g p \ D₁, s q) *
        ∏ q ∈ N \ (p.2 ∪ new g p), w q := by
      rw [← sum_mul, ← prod_add]
      have h1 : N \ p.2 = new g p ∪ (N \ (p.2 ∪ new g p)) := by
        ext q
        simp only [mem_union, mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h3 : q ∈ new g p
          · exact Or.inl h3
          · exact Or.inr ⟨h1, by tauto⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact ⟨hnewN h, (mem_sdiff.1 h).2⟩
          · exact ⟨h1, by tauto⟩
      have h2 : Disjoint (new g p) (N \ (p.2 ∪ new g p)) := by
        rw [disjoint_left]
        intro q h h'
        exact (mem_sdiff.1 h').2 (mem_union_right _ h)
      rw [h1, prod_union h2]
      congr 1
      exact prod_congr rfl fun q _ => by ring
    rw [hR]
    have hI : ∀ D₁ ∈ (new g p).powerset, ((∏ q ∈ D₁, (w q - s q)) * ∏ q ∈ new g p \ D₁, s q) * ∏ q ∈ N \ (p.2 ∪ new g p), w q =
        ∑ D' ∈ univ.filter (fun D : Finset Q => D ⊆ ((step g D)^[n] (step g D₁ p)).2 \ (p.2 ∪ new g p)),
          ((∏ q ∈ D₁, (w q - s q)) * ∏ q ∈ new g p \ D₁, s q) *
          ((∏ q ∈ N \ ((step g D')^[n] (step g D₁ p)).2, w q) *
            (∏ q ∈ (((step g D')^[n] (step g D₁ p)).2 \ (p.2 ∪ new g p)) \ D', s q) * ∏ q ∈ D', (w q - s q)) := by
      intro D₁ _
      rw [← mul_sum]
      congr 1
      exact (ih (step g D₁ p) (hp.trans subset_union_left)).symm
    rw [sum_congr rfl hI, sum_sigma']
    refine sum_bij' (fun D _ => ⟨D ∩ new g p, D \ new g p⟩) (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · -- the pair is admissible
      intro D hD
      have hD' := (mem_filter.1 hD).2
      have hs := run_split g n D (D ∩ new g p) (D \ new g p) p rfl (fun q hq => by
        have : q ∉ new g p := fun h => hq (mem_union_right _ h)
        simp [this])
      rw [hs] at hD'
      refine mem_sigma.2 ⟨mem_powerset.2 inter_subset_right, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      intro q hq
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hq
      obtain ⟨h3, h4⟩ := mem_sdiff.1 (hD' h1)
      exact mem_sdiff.2 ⟨h3, fun h => (mem_union.1 h).elim h4 h2⟩
    · -- the union is admissible
      rintro ⟨D₁, D'⟩ hx
      obtain ⟨h1, h2⟩ := mem_sigma.1 hx
      have h1' : D₁ ⊆ new g p := mem_powerset.1 h1
      have h2' : D' ⊆ ((step g D')^[n] (step g D₁ p)).2 \ (p.2 ∪ new g p) := (mem_filter.1 h2).2
      have h3 : (D₁ ∪ D') ∩ new g p = D₁ := by
        ext q
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact h
          · exact absurd (mem_union_right _ h') (mem_sdiff.1 (h2' h)).2
        · intro h
          exact ⟨Or.inl h, h1' h⟩
      have hs := run_split g n (D₁ ∪ D') D₁ D' p h3 (fun q hq => by
        have : q ∉ D₁ := fun h => hq (mem_union_right _ (h1' h))
        simp [this])
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change D₁ ∪ D' ⊆ ((step g (D₁ ∪ D'))^[n + 1] p).2 \ p.2
      rw [hs]
      intro q hq
      rcases mem_union.1 hq with h | h
      · refine mem_sdiff.2 ⟨run_mono2 g n D' _ (mem_union_right _ (h1' h)), (mem_sdiff.1 (h1' h)).2⟩
      · obtain ⟨h4, h5⟩ := mem_sdiff.1 (h2' h)
        exact mem_sdiff.2 ⟨h4, fun h => h5 (mem_union_left _ h)⟩
    · intro D _
      change D ∩ new g p ∪ D \ new g p = D
      ext q
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    · rintro ⟨D₁, D'⟩ hx
      obtain ⟨h1, h2⟩ := mem_sigma.1 hx
      have h1' : D₁ ⊆ new g p := mem_powerset.1 h1
      have h2' : D' ⊆ ((step g D')^[n] (step g D₁ p)).2 \ (p.2 ∪ new g p) := (mem_filter.1 h2).2
      have h4 : ∀ q ∈ D', q ∉ new g p := fun q h h' => (mem_sdiff.1 (h2' h)).2 (mem_union_right _ h')
      have h3 : (D₁ ∪ D') ∩ new g p = D₁ := by
        ext q
        have := h4 q
        have := @h1' q
        simp only [mem_inter, mem_union]
        tauto
      have h5 : (D₁ ∪ D') \ new g p = D' := by
        ext q
        have := h4 q
        have := @h1' q
        simp only [mem_sdiff, mem_union]
        tauto
      change (⟨(D₁ ∪ D') ∩ new g p, (D₁ ∪ D') \ new g p⟩ : (_ : Finset Q) × Finset Q) = ⟨D₁, D'⟩
      rw [h3, h5]
    · -- the products
      intro D hD
      have hD' := (mem_filter.1 hD).2
      have hs := run_split g n D (D ∩ new g p) (D \ new g p) p rfl (fun q hq => by
        have : q ∉ new g p := fun h => hq (mem_union_right _ h)
        simp [this])
      rw [hs] at hD' ⊢
      set T := ((step g (D \ new g p))^[n] (step g (D ∩ new g p) p)).2 with hT
      have hTn : p.2 ∪ new g p ⊆ T := run_mono2 g n _ (step g (D ∩ new g p) p)
      have e1 : ∏ q ∈ D, (w q - s q) = (∏ q ∈ D ∩ new g p, (w q - s q)) * ∏ q ∈ D \ new g p, (w q - s q) :=
        (prod_inter_mul_prod_sdiff D (new g p) _).symm
      have e2 : ∏ q ∈ (T \ p.2) \ D, s q = (∏ q ∈ new g p \ (D ∩ new g p), s q) *
          ∏ q ∈ (T \ (p.2 ∪ new g p)) \ (D \ new g p), s q := by
        rw [← prod_union]
        · refine prod_congr ?_ fun _ _ => rfl
          ext q
          have a1 := @hTn q
          have a2 : q ∈ new g p → q ∉ p.2 := fun h => (mem_sdiff.1 h).2
          simp only [mem_union, mem_sdiff, mem_inter] at a1 ⊢
          tauto
        · rw [disjoint_left]
          intro q h h'
          exact (mem_sdiff.1 (mem_sdiff.1 h').1).2 (mem_union_right _ (mem_sdiff.1 h).1)
      rw [e1, e2]
      ring

/-! ## C. the second test: the sum over the leaders -/

/-- the leaders of a set of elements: those that are the last element of the set touching some cube. -/
def lead (S : Finset E) : Finset E := S.filter fun e => ∃ q ∈ g.tch e, ∀ e' ∈ S, q ∈ g.tch e' → e' ≤ e

theorem mem_lead (S : Finset E) (e : E) : e ∈ lead g S ↔ e ∈ S ∧ ∃ q ∈ g.tch e, ∀ e' ∈ S, q ∈ g.tch e' → e' ≤ e := by
  simp [lead]

theorem mem_far (V : Finset E) (e : E) : e ∈ g.Far V ↔ e ∈ g.EE ∧ Disjoint (g.tch e) (g.dil 8 (g.AA V)) := by
  simp [Geo.Far]

theorem mem_UU (L : Finset E) (q : Q) : q ∈ g.UU L ↔ ∃ e ∈ L, q ∈ g.tch e := by
  simp [Geo.UU]

theorem mem_low (V L : Finset E) (e : E) : e ∈ g.Low V L ↔
    (e ∈ g.Far V ∧ e ∉ L) ∧ g.tch e ⊆ g.UU L ∧ ∀ q ∈ g.tch e, ∃ e' ∈ L, q ∈ g.tch e' ∧ e < e' := by
  simp [Geo.Low]

theorem isLead_lead (S : Finset E) : g.IsLead (lead g S) := by
  intro e he
  obtain ⟨_, q, hq, h⟩ := (mem_lead g S e).1 he
  exact ⟨q, hq, fun e' he' => h e' ((mem_lead g S e').1 he').1⟩

/-- the elements of `S` that are no leaders lie in `Low` of the leaders. -/
theorem sdiff_lead_sub (V S : Finset E) (hS : S ⊆ g.Far V) : S \ lead g S ⊆ g.Low V (lead g S) := by
  intro e he
  obtain ⟨h1, h2⟩ := mem_sdiff.1 he
  have key : ∀ q ∈ g.tch e, ∃ e' ∈ lead g S, q ∈ g.tch e' ∧ e < e' := by
    intro q hq
    have hne : (S.filter fun e' => q ∈ g.tch e').Nonempty := ⟨e, mem_filter.2 ⟨h1, hq⟩⟩
    obtain ⟨hm1, hm2⟩ := mem_filter.1 (max'_mem _ hne)
    have hml : (S.filter fun e' => q ∈ g.tch e').max' hne ∈ lead g S :=
      (mem_lead g S _).2 ⟨hm1, q, hm2, fun e' he' hq' => le_max' _ _ (mem_filter.2 ⟨he', hq'⟩)⟩
    refine ⟨_, hml, hm2, lt_of_le_of_ne (le_max' _ _ (mem_filter.2 ⟨h1, hq⟩)) ?_⟩
    intro h
    exact h2 (h ▸ hml)
  refine (mem_low g V _ e).2 ⟨⟨hS h1, h2⟩, ?_, key⟩
  intro q hq
  obtain ⟨e', he', hq', _⟩ := key q hq
  exact (mem_UU g _ q).2 ⟨e', he', hq'⟩

/-- the leaders of `L ∪ T`, `L` a set of leaders and `T ⊆ Low`, are `L`. -/
theorem lead_union (V L T : Finset E) (hL : g.IsLead L) (hT : T ⊆ g.Low V L) : lead g (L ∪ T) = L := by
  ext e
  rw [mem_lead]
  constructor
  · rintro ⟨h1, q, hq, h2⟩
    rcases mem_union.1 h1 with h | h
    · exact h
    · obtain ⟨_, _, h3⟩ := (mem_low g V L e).1 (hT h)
      obtain ⟨e', he', hq', hlt⟩ := h3 q hq
      exact absurd (h2 e' (mem_union_left _ he') hq') (not_le.2 hlt)
  · intro h
    obtain ⟨q, hq, h1⟩ := hL e h
    refine ⟨mem_union_left _ h, q, hq, ?_⟩
    intro e' he' hq'
    rcases mem_union.1 he' with h' | h'
    · exact h1 e' h' hq'
    · obtain ⟨_, _, h3⟩ := (mem_low g V L e').1 (hT h')
      obtain ⟨e'', he'', hq'', hlt⟩ := h3 q hq'
      exact hlt.le.trans (h1 e'' he'' hq'')

theorem low_disj (V L : Finset E) : Disjoint L (g.Low V L) := by
  rw [disjoint_left]
  intro e h h'
  exact ((mem_low g V L e).1 h').1.2 h

theorem low_sub_far (V L : Finset E) : g.Low V L ⊆ g.Far V := fun e h => ((mem_low g V L e).1 h).1.1

omit [Fintype E] [LinearOrder E] in
/-- a product over a set as a sum over its subsets. -/
theorem prod_chi_eq (chi : E → ℝ) (S : Finset E) : ∏ e ∈ S, chi e = ∑ T ∈ S.powerset, ∏ e ∈ T, -(1 - chi e) := by
  rw [← prod_add_one]
  exact prod_congr rfl fun e _ => by ring

/-- **the second test**: the factors of all sets of leaders sum to the cutoffs of the far elements. -/
theorem second (V : Finset E) (chi : E → ℝ) :
    ∑ L ∈ univ.filter (fun L : Finset E => L ⊆ g.Far V ∧ g.IsLead L), (∏ e ∈ L, -(1 - chi e)) * ∏ e ∈ g.Low V L, chi e =
      ∏ e ∈ g.Far V, chi e := by
  rw [prod_chi_eq chi (g.Far V)]
  have h1 : ∀ L ∈ univ.filter (fun L : Finset E => L ⊆ g.Far V ∧ g.IsLead L),
      (∏ e ∈ L, -(1 - chi e)) * ∏ e ∈ g.Low V L, chi e =
        ∑ T ∈ (g.Low V L).powerset, (∏ e ∈ L, -(1 - chi e)) * ∏ e ∈ T, -(1 - chi e) := by
    intro L _
    rw [prod_chi_eq chi (g.Low V L), mul_sum]
  rw [sum_congr rfl h1, sum_sigma']
  refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun S _ => ⟨lead g S, S \ lead g S⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨L, T⟩ hx
    obtain ⟨h2, h3⟩ := mem_sigma.1 hx
    exact mem_powerset.2 (union_subset (mem_filter.1 h2).2.1 ((mem_powerset.1 h3).trans (low_sub_far g V L)))
  · intro S hS
    have hS' := mem_powerset.1 hS
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, (filter_subset _ _).trans hS', isLead_lead g S⟩,
      mem_powerset.2 (sdiff_lead_sub g V S hS')⟩
  · rintro ⟨L, T⟩ hx
    obtain ⟨h2, h3⟩ := mem_sigma.1 hx
    have h4 : lead g (L ∪ T) = L := lead_union g V L T (mem_filter.1 h2).2.2 (mem_powerset.1 h3)
    have h5 : (L ∪ T) \ L = T := by
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint ((low_disj g V L).symm.mono_left (mem_powerset.1 h3))
    change (⟨lead g (L ∪ T), (L ∪ T) \ lead g (L ∪ T)⟩ : (_ : Finset E) × Finset E) = ⟨L, T⟩
    rw [h4, h5]
  · intro S _
    exact union_sdiff_of_subset (filter_subset _ _)
  · rintro ⟨L, T⟩ hx
    obtain ⟨_, h3⟩ := mem_sigma.1 hx
    exact (prod_union ((low_disj g V L).mono_right (mem_powerset.1 h3))).symm

/-! ## D. the first test and the sum of all factors -/

theorem tch_sub_AA (V : Finset E) {e : E} (he : e ∈ V) : g.tch e ⊆ g.AA V :=
  fun _ hq => mem_union_right _ (mem_biUnion.2 ⟨e, he, hq⟩)

theorem far_disj (V : Finset E) : Disjoint V (g.Far V) := by
  rw [disjoint_left]
  intro e h h'
  obtain ⟨q, hq⟩ := g.tch_ne e
  exact disjoint_left.1 ((mem_far g V e).1 h').2 hq (sub_dil g 8 _ (tch_sub_AA g V h hq))

theorem far_sub (V : Finset E) : g.Far V ⊆ g.EE := fun e h => ((mem_far g V e).1 h).1

theorem dil11_start (V L : Finset E) : g.dil 11 (g.AA V) ⊆ g.start V L := subset_union_left

/-- the tested cubes are not in `dil 2 (AA V)`. -/
theorem outer_sub_N (V : Finset E) (R : Finset Q) (hR : g.dil 11 (g.AA V) ⊆ R) : g.outer R ⊆ univ \ g.dil 2 (g.AA V) :=
  fun q hq => mem_sdiff.2 ⟨mem_univ q, outer_not_mem g (by norm_num) hR hq⟩

/-- the sum over the late origins, `V` and `L` fixed. -/
theorem third_at (V L : Finset E) (w s : Q → ℝ) :
    ∑ D ∈ univ.filter (fun D : Finset Q => D ⊆ g.tst V L D),
      ((∏ q ∈ (univ \ g.dil 2 (g.AA V)) \ g.tst V L D, w q) * (∏ q ∈ g.tst V L D \ D, s q) * ∏ q ∈ D, (w q - s q)) =
    ∏ q ∈ univ \ g.dil 2 (g.AA V), w q := by
  have h := third g (univ \ g.dil 2 (g.AA V)) (g.dil 11 (g.AA V)) (outer_sub_N g V) w s (Fintype.card Q + 1)
    (g.start V L, ∅) (dil11_start g V L)
  simp only [← rounds_eq, sdiff_empty] at h
  exact h

/-- the sum over the leaders and the late origins, `V` fixed. -/
theorem inner_sum (x : Geo.Num E Q) (V : Finset E) (hV : V ⊆ g.EE) :
    (∑ L : Finset E, ∑ D : Finset Q, if g.IsStr (V, L, D) then g.Theta x (V, L, D) else 0) =
      (∏ e ∈ V, (1 - x.chi e)) * (∏ e ∈ g.EE \ V, x.chi e) * ((∏ q ∈ univ \ g.dil 2 (g.AA V), x.w V q) * x.W' V) := by
  have h1 : ∀ L : Finset E, (∑ D : Finset Q, if g.IsStr (V, L, D) then g.Theta x (V, L, D) else 0) =
      if L ⊆ g.Far V ∧ g.IsLead L then ((∏ e ∈ L, -(1 - x.chi e)) * ∏ e ∈ g.Low V L, x.chi e) *
        ((∏ e ∈ V, (1 - x.chi e)) * (∏ e ∈ g.EE \ (V ∪ g.Far V), x.chi e) *
          ((∏ q ∈ univ \ g.dil 2 (g.AA V), x.w V q) * x.W' V)) else 0 := by
    intro L
    by_cases hL : L ⊆ g.Far V ∧ g.IsLead L
    · rw [ite_eq_left hL, ← third_at g V L (x.w V) (x.s V), sum_filter, sum_mul, mul_sum, mul_sum]
      refine sum_congr rfl fun D _ => ?_
      by_cases hD : D ⊆ g.tst V L D
      · rw [ite_eq_left hD, ite_eq_left (show g.IsStr (V, L, D) from ⟨hV, hL.1, hL.2, hD⟩)]
        simp only [Geo.Theta]
        ring
      · rw [ite_eq_right hD, ite_eq_right (show ¬ g.IsStr (V, L, D) from fun h => hD h.2.2.2)]
        simp
    · rw [ite_eq_right hL]
      refine sum_eq_zero fun D _ => ?_
      rw [ite_eq_right (show ¬ g.IsStr (V, L, D) from fun h => hL ⟨h.2.1, h.2.2.1⟩)]
  rw [sum_congr rfl fun L _ => h1 L, ← sum_filter, ← sum_mul, second g V x.chi]
  have h2 : ∏ e ∈ g.EE \ V, x.chi e = (∏ e ∈ g.Far V, x.chi e) * ∏ e ∈ g.EE \ (V ∪ g.Far V), x.chi e := by
    rw [← prod_union]
    · refine prod_congr ?_ fun _ _ => rfl
      ext e
      have a1 := @far_sub E Q _ _ _ g V e
      have a2 : e ∈ V → e ∉ g.Far V := fun h => disjoint_left.1 (far_disj g V) h
      simp only [mem_union, mem_sdiff]
      tauto
    · rw [disjoint_left]
      intro e h h'
      exact (mem_sdiff.1 h').2 (mem_union_right _ h)
  rw [h2]
  ring

theorem inner_sum_one (x : Geo.Num E Q) (hx : x.WinOne g) (V : Finset E) (hV : V ⊆ g.EE) :
    (∑ L : Finset E, ∑ D : Finset Q, if g.IsStr (V, L, D) then g.Theta x (V, L, D) else 0) =
      (∏ e ∈ V, (1 - x.chi e)) * ∏ e ∈ g.EE \ V, x.chi e := by
  rw [inner_sum g x V hV]
  by_cases h : ∏ e ∈ g.EE \ V, x.chi e = 0
  · rw [h]
    ring
  · obtain ⟨h1, h2⟩ := hx V hV h
    rw [h2, prod_eq_one fun q hq => h1 q (mem_sdiff.1 hq).2]
    ring

theorem sumOne_at (x : Geo.Num E Q) (hx : x.WinOne g) :
    ∑ s ∈ univ.filter (fun s : Finset E × Finset E × Finset Q => g.IsStr s), g.Theta x s = 1 := by
  rw [sum_filter, Fintype.sum_prod_type]
  have h1 : ∀ V : Finset E, (∑ y : Finset E × Finset Q, if g.IsStr (V, y) then g.Theta x (V, y) else 0) =
      if V ⊆ g.EE then (∏ e ∈ V, (1 - x.chi e)) * ∏ e ∈ g.EE \ V, x.chi e else 0 := by
    intro V
    rw [Fintype.sum_prod_type]
    by_cases hV : V ⊆ g.EE
    · rw [ite_eq_left hV]
      exact inner_sum_one g x hx V hV
    · rw [ite_eq_right hV]
      refine sum_eq_zero fun L _ => sum_eq_zero fun D _ => ?_
      rw [ite_eq_right (show ¬ g.IsStr (V, L, D) from fun h => hV h.1)]
  rw [sum_congr rfl fun V _ => h1 V, ← sum_filter]
  have h2 : univ.filter (fun V : Finset E => V ⊆ g.EE) = g.EE.powerset := by
    ext V
    simp
  rw [h2, ← prod_add]
  exact prod_eq_one fun e _ => by ring

/-! ## E. the edge -/

theorem start_sub_rem (V L : Finset E) (D : Finset Q) : g.start V L ⊆ g.rem' V L D := start_sub g _ D _

theorem tst_sub_rem (V L : Finset E) (D : Finset Q) : g.tst V L D ⊆ g.rem' V L D := rounds_sub g _ D _

theorem rem_eq (V L : Finset E) (D : Finset Q) (hD : D ⊆ g.tst V L D) : g.rem' V L D = g.start V L ∪ g.dil 2 D := by
  have h := rounds_fst g (g.start V L) D (Fintype.card Q + 1)
  have h2 : D ∩ (g.rounds (g.start V L) D (Fintype.card Q + 1)).2 = D := inter_eq_left.2 hD
  rw [h2] at h
  exact h

theorem dil2_sub_rem (V L : Finset E) (D : Finset Q) (hD : D ⊆ g.tst V L D) : g.dil 2 D ⊆ g.rem' V L D := by
  rw [rem_eq g V L D hD]
  exact subset_union_right

theorem dil11_sub_rem (V L : Finset E) (D : Finset Q) : g.dil 11 (g.AA V) ⊆ g.rem' V L D :=
  (dil11_start g V L).trans (start_sub_rem g V L D)

theorem dilU_sub_rem (V L : Finset E) (D : Finset Q) : g.dil 2 (g.UU L) ⊆ g.rem' V L D :=
  subset_union_right.trans (start_sub_rem g V L D)

/-- every cube of the outermost layer of `Rem_k'` is tested and is no late origin. -/
theorem outer_rem (V L : Finset E) (D : Finset Q) (hD : D ⊆ g.tst V L D) : g.outer (g.rem' V L D) ⊆ g.tst V L D \ D := by
  intro q hq
  refine mem_sdiff.2 ⟨outer_sub_tst g (g.start V L) D hq, fun h => ?_⟩
  exact outer_not_mem g (i := 0) (j := 2) (by norm_num) (dil2_sub_rem g V L D hD) hq h

/-- an element that is not far lies within 9 layers. -/
theorem near_sub (V : Finset E) {e : E} (he : e ∈ g.EE) (hf : e ∉ g.Far V) : g.tch e ⊆ g.dil 9 (g.AA V) := by
  have h : ¬ Disjoint (g.tch e) (g.dil 8 (g.AA V)) := fun h => hf ((mem_far g V e).2 ⟨he, h⟩)
  obtain ⟨q, hq, hq'⟩ := not_disjoint_iff.1 h
  intro q' h'
  rcases g.tch_nb e q hq q' h' with h1 | h1
  · rw [← h1]
    exact dil_succ_sub g 8 _ hq'
  · exact nb_mem_dil g hq' h1

theorem UU_sub_rem (V L : Finset E) (D : Finset Q) : g.UU L ⊆ g.rem' V L D := (sub_dil g 2 _).trans (dilU_sub_rem g V L D)

theorem AA_sub_rem (V L : Finset E) (D : Finset Q) : g.AA V ⊆ g.rem' V L D := (sub_dil g 11 _).trans (dil11_sub_rem g V L D)

theorem tchV_sub (V L : Finset E) (D : Finset Q) {e : E} (he : e ∈ V) : g.tch e ⊆ g.rem' V L D :=
  (tch_sub_AA g V he).trans (AA_sub_rem g V L D)

theorem tch_sub_UU (L : Finset E) {e : E} (he : e ∈ L) : g.tch e ⊆ g.UU L :=
  fun q hq => (mem_UU g L q).2 ⟨e, he, hq⟩

theorem tchL_sub (V L : Finset E) (D : Finset Q) {e : E} (he : e ∈ L) : g.tch e ⊆ g.rem' V L D :=
  (tch_sub_UU g L he).trans (UU_sub_rem g V L D)

theorem tchLow_sub (V L : Finset E) (D : Finset Q) {e : E} (he : e ∈ g.Low V L) : g.tch e ⊆ g.rem' V L D :=
  ((mem_low g V L e).1 he).2.1.trans (UU_sub_rem g V L D)

theorem tchNear_sub (V L : Finset E) (D : Finset Q) {e : E} (he : e ∈ g.EE \ (V ∪ g.Far V)) : g.tch e ⊆ g.rem' V L D :=
  (near_sub g V (mem_sdiff.1 he).1 fun h => (mem_sdiff.1 he).2 (mem_union_right _ h)).trans
    ((dil_le g (by norm_num) _).trans (dil11_sub_rem g V L D))

/-- the cubes outside `Rem_k'` are read by the window `w` only. -/
theorem outside_sub (V L : Finset E) (D : Finset Q) :
    univ \ g.rem' V L D ⊆ (univ \ g.dil 2 (g.AA V)) \ g.tst V L D := by
  intro q hq
  have h := (mem_sdiff.1 hq).2
  exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ q, fun h' => h (dil11_sub_rem g V L D (dil_le g (by norm_num) _ h'))⟩,
    fun h' => h (tst_sub_rem g V L D h')⟩

theorem edge_at (x : Geo.Num E Q) (s : Finset E × Finset E × Finset Q) (hs : g.IsStr s) :
    (g.Theta x s ≠ 0 → (∀ q ∈ g.outer (g.rem' s.1 s.2.1 s.2.2), x.s s.1 q ≠ 0) ∧ ∀ q ∉ g.rem' s.1 s.2.1 s.2.2, x.w s.1 q ≠ 0) ∧
    (∀ e ∈ s.1 ∪ (g.EE \ (s.1 ∪ g.Far s.1)) ∪ s.2.1 ∪ g.Low s.1 s.2.1, g.tch e ⊆ g.rem' s.1 s.2.1 s.2.2) ∧
    g.dil 11 (g.AA s.1) ⊆ g.rem' s.1 s.2.1 s.2.2 ∧ g.dil 2 (g.UU s.2.1) ⊆ g.rem' s.1 s.2.1 s.2.2 ∧ g.dil 2 s.2.2 ⊆ g.rem' s.1 s.2.1 s.2.2 ∧
    g.rem' s.1 s.2.1 s.2.2 = g.dil 11 (g.AA s.1) ∪ g.dil 2 (g.UU s.2.1) ∪ g.dil 2 s.2.2 := by
  obtain ⟨V, L, D⟩ := s
  obtain ⟨_, _, _, hD⟩ := hs
  simp only at hD ⊢
  refine ⟨?_, ?_, dil11_sub_rem g V L D, dilU_sub_rem g V L D, dil2_sub_rem g V L D hD, rem_eq g V L D hD⟩
  · intro hne
    simp only [Geo.Theta, ne_eq, mul_eq_zero, not_or] at hne
    obtain ⟨⟨⟨⟨_, hw⟩, hs'⟩, _⟩, _⟩ := hne
    exact ⟨fun q hq => prod_ne_zero_iff.1 hs' q (outer_rem g V L D hD hq),
      fun q hq => prod_ne_zero_iff.1 hw q (outside_sub g V L D (mem_sdiff.2 ⟨mem_univ q, hq⟩))⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · rcases mem_union.1 he with he | he
      · rcases mem_union.1 he with he | he
        · exact tchV_sub g V L D he
        · exact tchNear_sub g V L D he
      · exact tchL_sub g V L D he
    · exact tchLow_sub g V L D he

/-! ## F. the sign -/

theorem mul01 {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : 0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem prod01 {ι : Type} (S : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ ∏ i ∈ S, f i ∧ ∏ i ∈ S, f i ≤ 1 :=
  prod_induction f (fun a => 0 ≤ a ∧ a ≤ 1) (fun _ _ => mul01) ⟨zero_le_one, le_refl 1⟩ fun i _ => h i

omit [Fintype E] [LinearOrder E] in
theorem neg_pow_prod (L : Finset E) (f : E → ℝ) : (-1 : ℝ) ^ L.card * ∏ e ∈ L, -f e = ∏ e ∈ L, f e := by
  rw [prod_neg, ← mul_assoc, ← mul_pow]
  norm_num

theorem sign_at (x : Geo.Num E Q) (hc : ∀ e, 0 ≤ x.chi e ∧ x.chi e ≤ 1) (hw : ∀ V q, 0 ≤ x.s V q ∧ x.s V q ≤ x.w V q ∧ x.w V q ≤ 1)
    (hW : ∀ V, 0 ≤ x.W' V ∧ x.W' V ≤ 1) (s : Finset E × Finset E × Finset Q) :
    0 ≤ (-1) ^ s.2.1.card * g.Theta x s ∧ (-1) ^ s.2.1.card * g.Theta x s ≤ 1 := by
  obtain ⟨V, L, D⟩ := s
  simp only
  have hc' : ∀ e, 0 ≤ 1 - x.chi e ∧ 1 - x.chi e ≤ 1 := fun e => ⟨by linarith [(hc e).2], by linarith [(hc e).1]⟩
  have hs1 : ∀ q, 0 ≤ x.s V q ∧ x.s V q ≤ 1 := fun q => ⟨(hw V q).1, (hw V q).2.1.trans (hw V q).2.2⟩
  have hw1 : ∀ q, 0 ≤ x.w V q ∧ x.w V q ≤ 1 := fun q => ⟨(hw V q).1.trans (hw V q).2.1, (hw V q).2.2⟩
  have hd1 : ∀ q, 0 ≤ x.w V q - x.s V q ∧ x.w V q - x.s V q ≤ 1 :=
    fun q => ⟨by linarith [(hw V q).2.1], by linarith [(hw V q).1, (hw V q).2.2]⟩
  have e1 : (-1) ^ L.card * g.Theta x (V, L, D) =
      (∏ e ∈ V, (1 - x.chi e)) * (∏ e ∈ g.EE \ (V ∪ g.Far V), x.chi e) * (∏ e ∈ L, (1 - x.chi e)) * (∏ e ∈ g.Low V L, x.chi e) *
        (∏ q ∈ (univ \ g.dil 2 (g.AA V)) \ g.tst V L D, x.w V q) * (∏ q ∈ g.tst V L D \ D, x.s V q) *
        (∏ q ∈ D, (x.w V q - x.s V q)) * x.W' V := by
    rw [← neg_pow_prod L fun e => 1 - x.chi e]
    simp only [Geo.Theta]
    ring
  rw [e1]
  exact mul01 (mul01 (mul01 (mul01 (mul01 (mul01 (mul01 (prod01 _ _ hc') (prod01 _ _ hc)) (prod01 _ _ hc')) (prod01 _ _ hc))
    (prod01 _ _ hw1)) (prod01 _ _ hs1)) (prod01 _ _ hd1)) (hW V)

/-! ## G. outside the removed set only the windows are left -/

theorem outside_at (x : Geo.Num E Q) (s : Finset E × Finset E × Finset Q) (hs : g.IsStr s) :
    ∃ F : ℝ, (∀ y : Geo.Num E Q, (∀ e, (g.tch e ⊆ g.rem' s.1 s.2.1 s.2.2) → y.chi e = x.chi e) →
      (∀ q ∈ g.rem' s.1 s.2.1 s.2.2, y.w s.1 q = x.w s.1 q ∧ y.s s.1 q = x.s s.1 q) → y.W' s.1 = x.W' s.1 →
        g.Theta y s = F * ∏ q ∈ univ \ g.rem' s.1 s.2.1 s.2.2, y.w s.1 q) := by
  obtain ⟨V, L, D⟩ := s
  obtain ⟨_, _, _, hD⟩ := hs
  simp only at hD ⊢
  refine ⟨(∏ e ∈ V, (1 - x.chi e)) * (∏ e ∈ g.EE \ (V ∪ g.Far V), x.chi e) * (∏ e ∈ L, -(1 - x.chi e)) *
    (∏ e ∈ g.Low V L, x.chi e) * (∏ q ∈ ((univ \ g.dil 2 (g.AA V)) \ g.tst V L D) \ (univ \ g.rem' V L D), x.w V q) *
    (∏ q ∈ g.tst V L D \ D, x.s V q) * (∏ q ∈ D, (x.w V q - x.s V q)) * x.W' V, ?_⟩
  intro y hy hq hW
  have e1 : ∏ e ∈ V, (1 - y.chi e) = ∏ e ∈ V, (1 - x.chi e) :=
    prod_congr rfl fun e he => by rw [hy e (tchV_sub g V L D he)]
  have e2 : ∏ e ∈ g.EE \ (V ∪ g.Far V), y.chi e = ∏ e ∈ g.EE \ (V ∪ g.Far V), x.chi e :=
    prod_congr rfl fun e he => hy e (tchNear_sub g V L D he)
  have e3 : ∏ e ∈ L, -(1 - y.chi e) = ∏ e ∈ L, -(1 - x.chi e) :=
    prod_congr rfl fun e he => by rw [hy e (tchL_sub g V L D he)]
  have e4 : ∏ e ∈ g.Low V L, y.chi e = ∏ e ∈ g.Low V L, x.chi e :=
    prod_congr rfl fun e he => hy e (tchLow_sub g V L D he)
  have e5 : ∏ q ∈ ((univ \ g.dil 2 (g.AA V)) \ g.tst V L D) \ (univ \ g.rem' V L D), y.w V q =
      ∏ q ∈ ((univ \ g.dil 2 (g.AA V)) \ g.tst V L D) \ (univ \ g.rem' V L D), x.w V q := by
    refine prod_congr rfl fun q h => (hq q ?_).1
    by_contra h'
    exact (mem_sdiff.1 h).2 (mem_sdiff.2 ⟨mem_univ q, h'⟩)
  have e6 : ∏ q ∈ g.tst V L D \ D, y.s V q = ∏ q ∈ g.tst V L D \ D, x.s V q :=
    prod_congr rfl fun q h => (hq q (tst_sub_rem g V L D (mem_sdiff.1 h).1)).2
  have e7 : ∏ q ∈ D, (y.w V q - y.s V q) = ∏ q ∈ D, (x.w V q - x.s V q) :=
    prod_congr rfl fun q h => by
      obtain ⟨h1, h2⟩ := hq q (tst_sub_rem g V L D (hD h))
      rw [h1, h2]
  have e8 : ∏ q ∈ (univ \ g.dil 2 (g.AA V)) \ g.tst V L D, y.w V q =
      (∏ q ∈ ((univ \ g.dil 2 (g.AA V)) \ g.tst V L D) \ (univ \ g.rem' V L D), x.w V q) * ∏ q ∈ univ \ g.rem' V L D, y.w V q := by
    rw [← e5, prod_sdiff (outside_sub g V L D)]
  simp only [Geo.Theta]
  rw [e1, e2, e3, e4, e8, e6, e7, hW]
  ring

/-! ## H. locality: the pieces depend on the neighbours and the touched cubes only -/

section Congr

variable {g} {g₁ : Geo E Q}

theorem dil_congr (h : g₁.nb = g.nb) (j : ℕ) (S : Finset Q) : g₁.dil j S = g.dil j S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext q
    rw [mem_dil_succ, mem_dil_succ, ih, h]

theorem outer_congr (h : g₁.nb = g.nb) (R : Finset Q) : g₁.outer R = g.outer R := by
  ext q
  rw [mem_outer, mem_outer, h]

theorem rounds_congr (h : g₁.nb = g.nb) (R D : Finset Q) (i : ℕ) : g₁.rounds R D i = g.rounds R D i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rounds_succ, rounds_succ, ih]
    simp only [step, new, outer_congr h, dil_congr h]

theorem UU_congr (h : g₁.tch = g.tch) (L : Finset E) : g₁.UU L = g.UU L := by
  simp only [Geo.UU, h]

theorem AA_eq (V : Finset E) : g.AA V = g.R0 ∪ g.UU V := rfl

theorem UU_union (L L' : Finset E) : g.UU (L ∪ L') = g.UU L ∪ g.UU L' := by
  ext q
  simp only [mem_union, mem_UU]
  constructor
  · rintro ⟨e, h | h, h'⟩
    · exact Or.inl ⟨e, h, h'⟩
    · exact Or.inr ⟨e, h, h'⟩
  · rintro (⟨e, h, h'⟩ | ⟨e, h, h'⟩)
    · exact ⟨e, Or.inl h, h'⟩
    · exact ⟨e, Or.inr h, h'⟩

end Congr

/-! ### sets that are apart -/

section Apart

variable {g} {C₁ C₂ : Finset Q}

theorem apart_symm (h : g.Apart C₁ C₂) : g.Apart C₂ C₁ :=
  fun q hq q' hq' => ⟨fun h' => (h q' hq' q hq).1 h'.symm, fun h' => (h q' hq' q hq).2 (g.nb_symm q q' h')⟩

theorem apart_disj (h : g.Apart C₁ C₂) {q : Q} (h1 : q ∈ C₁) (h2 : q ∈ C₂) : False := (h q h1 q h2).1 rfl

theorem elt_part (h : g.Apart C₁ C₂) {e : E} (he : g.tch e ⊆ C₁ ∪ C₂) : g.tch e ⊆ C₁ ∨ g.tch e ⊆ C₂ := by
  obtain ⟨q, hq⟩ := g.tch_ne e
  rcases mem_union.1 (he hq) with h1 | h1
  · left
    intro q' hq'
    rcases mem_union.1 (he hq') with h2 | h2
    · exact h2
    · rcases g.tch_nb e q hq q' hq' with h3 | h3
      · exact absurd h3 (h q h1 q' h2).1
      · exact absurd h3 (h q h1 q' h2).2
  · right
    intro q' hq'
    rcases mem_union.1 (he hq') with h2 | h2
    · rcases g.tch_nb e q hq q' hq' with h3 | h3
      · exact absurd h3.symm (h q' h2 q h1).1
      · exact absurd (g.nb_symm _ _ h3) (h q' h2 q h1).2
    · exact h2

theorem dil_part (h : g.Apart C₁ C₂) {S : Finset Q} (hS : S ⊆ C₁) (j : ℕ) (hj : g.dil j S ⊆ C₁ ∪ C₂) : g.dil j S ⊆ C₁ := by
  induction j with
  | zero => exact hS
  | succ j ih =>
    have ih' := ih ((dil_succ_sub g j S).trans hj)
    intro q hq
    obtain ⟨q', hq', h'⟩ := (mem_dil_succ g j S q).1 hq
    have h1 := ih' hq'
    rcases h' with h' | h'
    · rw [h']
      exact h1
    · rcases mem_union.1 (hj hq) with h2 | h2
      · exact h2
      · exact absurd h' (h q' h1 q h2).2

theorem outer_part_left (h : g.Apart C₁ C₂) {P₁ P₂ : Finset Q} (h1 : P₁ ⊆ C₁) (h2 : P₂ ⊆ C₂) : g.outer P₁ ⊆ g.outer (P₁ ∪ P₂) := by
  intro q hq
  obtain ⟨hq1, q', h3, h4⟩ := (mem_outer g P₁ q).1 hq
  refine (mem_outer g _ q).2 ⟨mem_union_left _ hq1, q', fun h5 => ?_, h4⟩
  rcases mem_union.1 h5 with h6 | h6
  · exact h3 h6
  · exact (h q (h1 hq1) q' (h2 h6)).2 h4

theorem outer_part (h : g.Apart C₁ C₂) {P₁ P₂ : Finset Q} (h1 : P₁ ⊆ C₁) (h2 : P₂ ⊆ C₂) :
    g.outer (P₁ ∪ P₂) = g.outer P₁ ∪ g.outer P₂ := by
  apply Subset.antisymm
  · intro q hq
    obtain ⟨hq1, q', h3, h4⟩ := (mem_outer g _ q).1 hq
    rcases mem_union.1 hq1 with h5 | h5
    · exact mem_union_left _ ((mem_outer g _ q).2 ⟨h5, q', fun h6 => h3 (mem_union_left _ h6), h4⟩)
    · exact mem_union_right _ ((mem_outer g _ q).2 ⟨h5, q', fun h6 => h3 (mem_union_right _ h6), h4⟩)
  · refine union_subset (outer_part_left h h1 h2) ?_
    rw [union_comm]
    exact outer_part_left (apart_symm h) h2 h1

theorem new_part (h : g.Apart C₁ C₂) {P₁ P₂ T₁ T₂ : Finset Q} (h1 : P₁ ⊆ C₁) (h2 : P₂ ⊆ C₂) (h3 : T₁ ⊆ P₁) (h4 : T₂ ⊆ P₂) :
    new g (P₁ ∪ P₂, T₁ ∪ T₂) = new g (P₁, T₁) ∪ new g (P₂, T₂) := by
  simp only [new]
  rw [outer_part h h1 h2]
  ext q
  have a1 : q ∈ g.outer P₁ → q ∉ T₂ := fun h5 h6 => apart_disj h (h1 (outer_sub g _ h5)) (h2 (h4 h6))
  have a2 : q ∈ g.outer P₂ → q ∉ T₁ := fun h5 h6 => apart_disj h (h1 (h3 h6)) (h2 (outer_sub g _ h5))
  simp only [mem_union, mem_sdiff]
  tauto

theorem step_part (h : g.Apart C₁ C₂) {P₁ P₂ T₁ T₂ D₁ D₂ : Finset Q} (h1 : P₁ ⊆ C₁) (h2 : P₂ ⊆ C₂) (h3 : T₁ ⊆ P₁) (h4 : T₂ ⊆ P₂)
    (h5 : D₁ ⊆ C₁) (h6 : D₂ ⊆ C₂) : step g (D₁ ∪ D₂) (P₁ ∪ P₂, T₁ ∪ T₂) =
      ((step g D₁ (P₁, T₁)).1 ∪ (step g D₂ (P₂, T₂)).1, (step g D₁ (P₁, T₁)).2 ∪ (step g D₂ (P₂, T₂)).2) := by
  have hn := new_part h h1 h2 h3 h4
  have n1 : new g (P₁, T₁) ⊆ C₁ := (sdiff_subset.trans (outer_sub g _)).trans h1
  have n2 : new g (P₂, T₂) ⊆ C₂ := (sdiff_subset.trans (outer_sub g _)).trans h2
  have hD : (D₁ ∪ D₂) ∩ (new g (P₁, T₁) ∪ new g (P₂, T₂)) = (D₁ ∩ new g (P₁, T₁)) ∪ (D₂ ∩ new g (P₂, T₂)) := by
    ext q
    have a1 : q ∈ D₁ → q ∉ new g (P₂, T₂) := fun h7 h8 => apart_disj h (h5 h7) (n2 h8)
    have a2 : q ∈ D₂ → q ∉ new g (P₁, T₁) := fun h7 h8 => apart_disj h (n1 h8) (h6 h7)
    simp only [mem_union, mem_inter]
    tauto
  simp only [step]
  rw [hn, hD, dil_union]
  exact Prod.ext (union_union_union_comm _ _ _ _) (union_union_union_comm _ _ _ _)

/-- the rounds of the union are the unions of the rounds, as long as the two sides stay in their parts. -/
theorem rounds_part (h : g.Apart C₁ C₂) {S₁ S₂ D₁ D₂ : Finset Q} (h5 : D₁ ⊆ C₁) (h6 : D₂ ⊆ C₂) (n : ℕ)
    (h1 : (g.rounds S₁ D₁ n).1 ⊆ C₁) (h2 : (g.rounds S₂ D₂ n).1 ⊆ C₂) :
    g.rounds (S₁ ∪ S₂) (D₁ ∪ D₂) n = ((g.rounds S₁ D₁ n).1 ∪ (g.rounds S₂ D₂ n).1, (g.rounds S₁ D₁ n).2 ∪ (g.rounds S₂ D₂ n).2) := by
  induction n with
  | zero => exact Prod.ext rfl (empty_union _).symm
  | succ n ih =>
    have h1' := (rounds_mono1 g S₁ D₁ (Nat.le_succ n)).trans h1
    have h2' := (rounds_mono1 g S₂ D₂ (Nat.le_succ n)).trans h2
    rw [rounds_succ, ih h1' h2', step_part h h1' h2' (rounds_sub g S₁ D₁ n) (rounds_sub g S₂ D₂ n) h5 h6]
    rfl

/-- the two sides stay in their parts if the union stays in the union of the parts. -/
theorem rounds_stay (h : g.Apart C₁ C₂) {S₁ S₂ D₁ D₂ : Finset Q} (hS1 : S₁ ⊆ C₁) (hS2 : S₂ ⊆ C₂) (h5 : D₁ ⊆ C₁) (h6 : D₂ ⊆ C₂) (n : ℕ)
    (h1 : (g.rounds (S₁ ∪ S₂) (D₁ ∪ D₂) n).1 ⊆ C₁ ∪ C₂) : (g.rounds S₁ D₁ n).1 ⊆ C₁ ∧ (g.rounds S₂ D₂ n).1 ⊆ C₂ := by
  induction n with
  | zero => exact ⟨hS1, hS2⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih ((rounds_mono1 g _ _ (Nat.le_succ n)).trans h1)
    have hu := rounds_part h h5 h6 n i1 i2
    rw [rounds_succ, hu, step_part h i1 i2 (rounds_sub g S₁ D₁ n) (rounds_sub g S₂ D₂ n) h5 h6] at h1
    have h1' := union_subset_iff.1 h1
    constructor
    · refine union_subset i1 (dil_part h (inter_subset_left.trans h5) 2 ?_)
      exact subset_union_right.trans h1'.1
    · refine union_subset i2 (dil_part (apart_symm h) (inter_subset_left.trans h6) 2 ?_)
      rw [union_comm C₂ C₁]
      exact subset_union_right.trans h1'.2

end Apart

/-! ### two geometries and their union -/

section Union

variable {g} {g₁ g₂ : Geo E Q} {C₁ C₂ : Finset Q} {V₁ V₂ L₁ L₂ : Finset E} {D₁ D₂ : Finset Q}

theorem isUnion_symm (hU : Geo.IsUnion g g₁ g₂) : Geo.IsUnion g g₂ g₁ where
  nb₁ := hU.nb₂
  nb₂ := hU.nb₁
  tch₁ := hU.tch₂
  tch₂ := hU.tch₁
  R0 := by rw [hU.R0, union_comm]
  EE := by rw [hU.EE, inter_comm]
  meets₁ := hU.meets₂
  meets₂ := hU.meets₁

theorem AA_union (hU : Geo.IsUnion g g₁ g₂) : g.AA (V₁ ∪ V₂) = g₁.AA V₁ ∪ g₂.AA V₂ := by
  rw [AA_eq, AA_eq, AA_eq, UU_congr hU.tch₁, UU_congr hU.tch₂, UU_union, hU.R0]
  exact union_union_union_comm _ _ _ _

theorem start_union (hU : Geo.IsUnion g g₁ g₂) : g.start (V₁ ∪ V₂) (L₁ ∪ L₂) = g₁.start V₁ L₁ ∪ g₂.start V₂ L₂ := by
  simp only [Geo.start]
  rw [AA_union hU, UU_union, dil_union, dil_union, UU_congr hU.tch₁, UU_congr hU.tch₂, dil_congr hU.nb₁, dil_congr hU.nb₁,
    dil_congr hU.nb₂, dil_congr hU.nb₂]
  exact union_union_union_comm _ _ _ _

/-- an element of the first part lies outside both older removed sets. -/
theorem EE_up (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (hR : g₂.R0 ⊆ C₂) {e : E} (he : e ∈ g₁.EE) (h1 : g.tch e ⊆ C₁) :
    e ∈ g.EE := by
  rw [hU.EE]
  refine mem_inter.2 ⟨he, ?_⟩
  by_contra h2
  refine hU.meets₂ e h2 ?_
  rw [disjoint_left]
  exact fun q hq hq' => apart_disj h (h1 hq) (hR hq')

theorem far_up (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (hA : g₂.dil 11 (g₂.AA V₂) ⊆ C₂) {e : E} (he : e ∈ g₁.Far V₁)
    (h1 : g.tch e ⊆ C₁) : e ∈ g.Far (V₁ ∪ V₂) := by
  obtain ⟨h2, h3⟩ := (mem_far g₁ V₁ e).1 he
  have hR : g₂.R0 ⊆ C₂ := (subset_union_left.trans (sub_dil g₂ 11 (g₂.AA V₂))).trans hA
  refine (mem_far g _ e).2 ⟨EE_up hU h hR h2 h1, ?_⟩
  rw [AA_union hU, dil_union, disjoint_union_right]
  rw [hU.tch₁, dil_congr hU.nb₁] at h3
  refine ⟨h3, ?_⟩
  rw [disjoint_left]
  intro q hq hq'
  rw [← dil_congr hU.nb₂] at hq'
  exact apart_disj h (h1 hq) (hA (dil_le g₂ (by norm_num) _ hq'))

theorem far_down (hU : Geo.IsUnion g g₁ g₂) {e : E} (he : e ∈ g.Far (V₁ ∪ V₂)) : e ∈ g₁.Far V₁ := by
  obtain ⟨h2, h3⟩ := (mem_far g _ e).1 he
  rw [hU.EE] at h2
  refine (mem_far g₁ V₁ e).2 ⟨(mem_inter.1 h2).1, ?_⟩
  rw [AA_union hU, dil_union, disjoint_union_right] at h3
  rw [hU.tch₁, dil_congr hU.nb₁]
  exact h3.1

theorem lead_up (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (h1 : g.UU L₁ ⊆ C₁) (h2 : g.UU L₂ ⊆ C₂) (hL : g₁.IsLead L₁) {e : E}
    (he : e ∈ L₁) : ∃ q ∈ g.tch e, ∀ e' ∈ L₁ ∪ L₂, q ∈ g.tch e' → e' ≤ e := by
  obtain ⟨q, hq, h3⟩ := hL e he
  rw [hU.tch₁] at hq h3
  refine ⟨q, hq, fun e' he' hq' => ?_⟩
  rcases mem_union.1 he' with h4 | h4
  · exact h3 e' h4 hq'
  · exact (apart_disj h (h1 (tch_sub_UU g L₁ he hq)) (h2 (tch_sub_UU g L₂ h4 hq'))).elim

theorem lead_down (hU : Geo.IsUnion g g₁ g₂) (hL : g.IsLead (L₁ ∪ L₂)) : g₁.IsLead L₁ := by
  intro e he
  obtain ⟨q, hq, h3⟩ := hL e (mem_union_left _ he)
  rw [hU.tch₁]
  exact ⟨q, hq, fun e' he' => h3 e' (mem_union_left _ he')⟩

theorem low_up (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (hA : g₂.dil 11 (g₂.AA V₂) ⊆ C₂) (h1 : g.UU L₁ ⊆ C₁)
    (h2 : g.UU L₂ ⊆ C₂) : g₁.Low V₁ L₁ ⊆ g.Low (V₁ ∪ V₂) (L₁ ∪ L₂) := by
  intro e he
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := (mem_low g₁ V₁ L₁ e).1 he
  rw [hU.tch₁, UU_congr hU.tch₁] at h5
  rw [hU.tch₁] at h6
  refine (mem_low g _ _ e).2 ⟨⟨far_up hU h hA h3 (h5.trans h1), ?_⟩, ?_, ?_⟩
  · intro h7
    rcases mem_union.1 h7 with h8 | h8
    · exact h4 h8
    · obtain ⟨q, hq⟩ := g.tch_ne e
      exact apart_disj h (h1 (h5 hq)) (h2 (tch_sub_UU g L₂ h8 hq))
  · rw [UU_union]
    exact h5.trans subset_union_left
  · intro q hq
    obtain ⟨e', he', h7⟩ := h6 q hq
    exact ⟨e', mem_union_left _ he', h7⟩

theorem low_down (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (h2 : g.UU L₂ ⊆ C₂) {e : E}
    (he : e ∈ g.Low (V₁ ∪ V₂) (L₁ ∪ L₂)) (h1 : g.tch e ⊆ C₁) : e ∈ g₁.Low V₁ L₁ := by
  obtain ⟨⟨h3, h4⟩, _, h6⟩ := (mem_low g _ _ e).1 he
  have h7 : ∀ q ∈ g.tch e, ∃ e' ∈ L₁, q ∈ g.tch e' ∧ e < e' := by
    intro q hq
    obtain ⟨e', he', hq', hlt⟩ := h6 q hq
    rcases mem_union.1 he' with h8 | h8
    · exact ⟨e', h8, hq', hlt⟩
    · exact (apart_disj h (h1 hq) (h2 (tch_sub_UU g L₂ h8 hq'))).elim
  refine (mem_low g₁ V₁ L₁ e).2 ⟨⟨far_down hU h3, fun h8 => h4 (mem_union_left _ h8)⟩, ?_, ?_⟩
  · rw [hU.tch₁, UU_congr hU.tch₁]
    intro q hq
    obtain ⟨e', he', hq', _⟩ := h7 q hq
    exact tch_sub_UU g L₁ he' hq'
  · rw [hU.tch₁]
    exact h7

theorem low_union (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (hA₁ : g₁.dil 11 (g₁.AA V₁) ⊆ C₁)
    (hA₂ : g₂.dil 11 (g₂.AA V₂) ⊆ C₂) (h1 : g.UU L₁ ⊆ C₁) (h2 : g.UU L₂ ⊆ C₂) :
    g.Low (V₁ ∪ V₂) (L₁ ∪ L₂) = g₁.Low V₁ L₁ ∪ g₂.Low V₂ L₂ := by
  apply Subset.antisymm
  · intro e he
    have h3 : g.tch e ⊆ C₁ ∪ C₂ := by
      have h4 := ((mem_low g _ _ e).1 he).2.1
      rw [UU_union] at h4
      exact h4.trans (union_subset_union h1 h2)
    rcases elt_part h h3 with h4 | h4
    · exact mem_union_left _ (low_down hU h h2 he h4)
    · rw [union_comm V₁ V₂, union_comm L₁ L₂] at he
      exact mem_union_right _ (low_down (isUnion_symm hU) (apart_symm h) h1 he h4)
  · refine union_subset (low_up hU h hA₂ h1 h2) ?_
    rw [union_comm V₁ V₂, union_comm L₁ L₂]
    exact low_up (isUnion_symm hU) (apart_symm h) hA₁ h2 h1

/-- the removed set and the tested cubes of the union. -/
theorem rem_tst_union (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (h5 : D₁ ⊆ C₁) (h6 : D₂ ⊆ C₂)
    (h1 : g₁.rem' V₁ L₁ D₁ ⊆ C₁) (h2 : g₂.rem' V₂ L₂ D₂ ⊆ C₂) :
    g.rem' (V₁ ∪ V₂) (L₁ ∪ L₂) (D₁ ∪ D₂) = g₁.rem' V₁ L₁ D₁ ∪ g₂.rem' V₂ L₂ D₂ ∧
      g.tst (V₁ ∪ V₂) (L₁ ∪ L₂) (D₁ ∪ D₂) = g₁.tst V₁ L₁ D₁ ∪ g₂.tst V₂ L₂ D₂ := by
  simp only [Geo.rem', Geo.tst] at h1 h2 ⊢
  rw [rounds_congr hU.nb₁] at h1 ⊢
  rw [rounds_congr hU.nb₂] at h2 ⊢
  rw [start_union hU, rounds_part h h5 h6 _ h1 h2]
  exact ⟨rfl, rfl⟩

/-- **the union of two structures whose removed sets are apart.** -/
theorem join_at (hU : Geo.IsUnion g g₁ g₂) (hs : g₁.IsStr (V₁, L₁, D₁)) (ht : g₂.IsStr (V₂, L₂, D₂))
    (h : g.Apart (g₁.rem' V₁ L₁ D₁) (g₂.rem' V₂ L₂ D₂)) :
    g.IsStr (V₁ ∪ V₂, L₁ ∪ L₂, D₁ ∪ D₂) ∧
      g.rem' (V₁ ∪ V₂) (L₁ ∪ L₂) (D₁ ∪ D₂) = g₁.rem' V₁ L₁ D₁ ∪ g₂.rem' V₂ L₂ D₂ ∧
      g.tst (V₁ ∪ V₂) (L₁ ∪ L₂) (D₁ ∪ D₂) = g₁.tst V₁ L₁ D₁ ∪ g₂.tst V₂ L₂ D₂ ∧
      g.Low (V₁ ∪ V₂) (L₁ ∪ L₂) = g₁.Low V₁ L₁ ∪ g₂.Low V₂ L₂ := by
  obtain ⟨hV1, hL1, hl1, hD1⟩ := hs
  obtain ⟨hV2, hL2, hl2, hD2⟩ := ht
  simp only at hV1 hL1 hl1 hD1 hV2 hL2 hl2 hD2
  have hU' := isUnion_symm hU
  have h' := apart_symm h
  have hA1 := dil11_sub_rem g₁ V₁ L₁ D₁
  have hA2 := dil11_sub_rem g₂ V₂ L₂ D₂
  have hu1 := UU_sub_rem g₁ V₁ L₁ D₁
  have hu2 := UU_sub_rem g₂ V₂ L₂ D₂
  rw [UU_congr hU.tch₁] at hu1
  rw [UU_congr hU.tch₂] at hu2
  have hR1 : g₁.R0 ⊆ g₁.rem' V₁ L₁ D₁ := subset_union_left.trans (AA_sub_rem g₁ V₁ L₁ D₁)
  have hR2 : g₂.R0 ⊆ g₂.rem' V₂ L₂ D₂ := subset_union_left.trans (AA_sub_rem g₂ V₂ L₂ D₂)
  obtain ⟨e1, e2⟩ := rem_tst_union hU h (hD1.trans (tst_sub_rem g₁ V₁ L₁ D₁)) (hD2.trans (tst_sub_rem g₂ V₂ L₂ D₂))
    (Subset.refl _) (Subset.refl _)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, e1, e2, low_union hU h hA1 hA2 hu1 hu2⟩
  · refine union_subset (fun e he => ?_) fun e he => ?_
    · refine EE_up hU h hR2 (hV1 he) ?_
      rw [← hU.tch₁]
      exact tchV_sub g₁ V₁ L₁ D₁ he
    · refine EE_up hU' h' hR1 (hV2 he) ?_
      rw [← hU.tch₂]
      exact tchV_sub g₂ V₂ L₂ D₂ he
  · refine union_subset (fun e he => ?_) fun e he => ?_
    · exact far_up hU h hA2 (hL1 he) ((tch_sub_UU g L₁ he).trans hu1)
    · change e ∈ g.Far (V₁ ∪ V₂)
      rw [union_comm V₁ V₂]
      exact far_up hU' h' hA1 (hL2 he) ((tch_sub_UU g L₂ he).trans hu2)
  · intro e he
    change e ∈ L₁ ∪ L₂ at he
    change ∃ q ∈ g.tch e, ∀ e' ∈ L₁ ∪ L₂, q ∈ g.tch e' → e' ≤ e
    rcases mem_union.1 he with h3 | h3
    · exact lead_up hU h hu1 hu2 hl1 h3
    · rw [union_comm L₁ L₂]
      exact lead_up hU' h' hu2 hu1 hl2 h3
  · change D₁ ∪ D₂ ⊆ g.tst (V₁ ∪ V₂) (L₁ ∪ L₂) (D₁ ∪ D₂)
    rw [e2]
    exact union_subset_union hD1 hD2

/-! ### the converse: splitting a structure -/

/-- the start of one side stays in its part. -/
theorem start_stay (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (hR : g₁.R0 ⊆ C₁) (hV : ∀ e ∈ V₁, g.tch e ⊆ C₁)
    (hL : ∀ e ∈ L₁, g.tch e ⊆ C₁) (hs : g.start (V₁ ∪ V₂) (L₁ ∪ L₂) ⊆ C₁ ∪ C₂) : g₁.start V₁ L₁ ⊆ C₁ := by
  have hUU : ∀ {M : Finset E}, (∀ e ∈ M, g.tch e ⊆ C₁) → g.UU M ⊆ C₁ := by
    intro M hM q hq
    obtain ⟨e, he, hq'⟩ := (mem_UU g M q).1 hq
    exact hM e he hq'
  have h1 : g₁.start V₁ L₁ ⊆ C₁ ∪ C₂ := by
    rw [start_union hU] at hs
    exact subset_union_left.trans hs
  have h2 : g₁.start V₁ L₁ = g.dil 11 (g₁.AA V₁) ∪ g.dil 2 (g.UU L₁) := by
    simp only [Geo.start]
    rw [dil_congr hU.nb₁, dil_congr hU.nb₁, UU_congr hU.tch₁]
  rw [h2] at h1 ⊢
  obtain ⟨h3, h4⟩ := union_subset_iff.1 h1
  refine union_subset (dil_part h ?_ 11 h3) (dil_part h (hUU hL) 2 h4)
  rw [AA_eq, UU_congr hU.tch₁]
  exact union_subset hR (hUU hV)

/-- **the two halves of a structure whose removed set falls into two parts.** -/
theorem split_at (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (hR1 : g₁.R0 ⊆ C₁) (hR2 : g₂.R0 ⊆ C₂)
    (hV1 : ∀ e ∈ V₁, g.tch e ⊆ C₁) (hV2 : ∀ e ∈ V₂, g.tch e ⊆ C₂) (hL1 : ∀ e ∈ L₁, g.tch e ⊆ C₁) (hL2 : ∀ e ∈ L₂, g.tch e ⊆ C₂)
    (hD1 : D₁ ⊆ C₁) (hD2 : D₂ ⊆ C₂) (hr : g.IsStr (V₁ ∪ V₂, L₁ ∪ L₂, D₁ ∪ D₂))
    (hC : g.rem' (V₁ ∪ V₂) (L₁ ∪ L₂) (D₁ ∪ D₂) = C₁ ∪ C₂) :
    (g₁.IsStr (V₁, L₁, D₁) ∧ g₁.rem' V₁ L₁ D₁ = C₁) ∧ (g₂.IsStr (V₂, L₂, D₂) ∧ g₂.rem' V₂ L₂ D₂ = C₂) := by
  have hU' := isUnion_symm hU
  have h' := apart_symm h
  have hst : g.start (V₁ ∪ V₂) (L₁ ∪ L₂) ⊆ C₁ ∪ C₂ := (start_sub_rem g _ _ (D₁ ∪ D₂)).trans hC.subset
  have s1 : g₁.start V₁ L₁ ⊆ C₁ := start_stay hU h hR1 hV1 hL1 hst
  have s2 : g₂.start V₂ L₂ ⊆ C₂ := by
    refine start_stay (V₂ := V₁) (L₂ := L₁) hU' h' hR2 hV2 hL2 ?_
    rw [union_comm V₂ V₁, union_comm L₂ L₁, union_comm C₂ C₁]
    exact hst
  have hC' := hC.subset
  simp only [Geo.rem'] at hC'
  rw [start_union hU] at hC'
  obtain ⟨r1, r2⟩ := rounds_stay h s1 s2 hD1 hD2 _ hC'
  rw [← rounds_congr hU.nb₁] at r1
  rw [← rounds_congr hU.nb₂] at r2
  have r1' : g₁.rem' V₁ L₁ D₁ ⊆ C₁ := r1
  have r2' : g₂.rem' V₂ L₂ D₂ ⊆ C₂ := r2
  obtain ⟨e1, e2⟩ := rem_tst_union hU h hD1 hD2 r1' r2'
  obtain ⟨hV, hL, hl, hD⟩ := hr
  simp only at hV hL hl hD
  rw [hU.EE] at hV
  rw [e2] at hD
  rw [hC] at e1
  refine ⟨⟨⟨?_, ?_, lead_down hU hl, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun e he => (mem_inter.1 (hV (mem_union_left _ he))).1
  · exact fun e he => far_down hU (hL (mem_union_left _ he))
  · intro q hq
    rcases mem_union.1 (hD (mem_union_left _ hq)) with h3 | h3
    · exact h3
    · exact (apart_disj h (hD1 hq) (r2' (tst_sub_rem g₂ _ _ _ h3))).elim
  · refine Subset.antisymm r1' fun q hq => ?_
    have h3 : q ∈ g₁.rem' V₁ L₁ D₁ ∪ g₂.rem' V₂ L₂ D₂ := e1 ▸ mem_union_left _ hq
    rcases mem_union.1 h3 with h4 | h4
    · exact h4
    · exact (apart_disj h hq (r2' h4)).elim
  · exact fun e he => (mem_inter.1 (hV (mem_union_right _ he))).2
  · intro e he
    have h3 := hL (mem_union_right _ he)
    rw [union_comm V₁ V₂] at h3
    exact far_down hU' h3
  · rw [union_comm L₁ L₂] at hl
    exact lead_down hU' hl
  · intro q hq
    rcases mem_union.1 (hD (mem_union_right _ hq)) with h3 | h3
    · exact (apart_disj h (r1' (tst_sub_rem g₁ _ _ _ h3)) (hD2 hq)).elim
    · exact h3
  · refine Subset.antisymm r2' fun q hq => ?_
    have h3 : q ∈ g₁.rem' V₁ L₁ D₁ ∪ g₂.rem' V₂ L₂ D₂ := e1 ▸ mem_union_right _ hq
    rcases mem_union.1 h3 with h4 | h4
    · exact (apart_disj h (r1' h4) hq).elim
    · exact h4

/-- a set of elements splits in one way only. -/
theorem elt_unique (h : g.Apart C₁ C₂) {V : Finset E} (hV : V₁ ∪ V₂ = V) (h1 : ∀ e ∈ V₁, g.tch e ⊆ C₁) (h2 : ∀ e ∈ V₂, g.tch e ⊆ C₂) :
    V₁ = V.filter (fun e => g.tch e ⊆ C₁) ∧ V₂ = V.filter fun e => g.tch e ⊆ C₂ := by
  have key : ∀ e, g.tch e ⊆ C₁ → g.tch e ⊆ C₂ → False := by
    intro e h3 h4
    obtain ⟨q, hq⟩ := g.tch_ne e
    exact apart_disj h (h3 hq) (h4 hq)
  subst hV
  constructor
  · ext e
    rw [mem_filter, mem_union]
    constructor
    · exact fun he => ⟨Or.inl he, h1 e he⟩
    · rintro ⟨he | he, h3⟩
      · exact he
      · exact (key e h3 (h2 e he)).elim
  · ext e
    rw [mem_filter, mem_union]
    constructor
    · exact fun he => ⟨Or.inr he, h2 e he⟩
    · rintro ⟨he | he, h3⟩
      · exact (key e (h1 e he) h3).elim
      · exact he

theorem cube_unique (h : g.Apart C₁ C₂) {D : Finset Q} (hD : D₁ ∪ D₂ = D) (h1 : D₁ ⊆ C₁) (h2 : D₂ ⊆ C₂) :
    D₁ = D ∩ C₁ ∧ D₂ = D ∩ C₂ := by
  subst hD
  constructor
  · ext q
    have a1 := @h1 q
    have a2 : q ∈ D₂ → q ∉ C₁ := fun h3 h4 => apart_disj h h4 (h2 h3)
    simp only [mem_inter, mem_union]
    tauto
  · ext q
    have a1 := @h2 q
    have a2 : q ∈ D₁ → q ∉ C₂ := fun h3 h4 => apart_disj h (h1 h3) h4
    simp only [mem_inter, mem_union]
    tauto

theorem elt_split (h : g.Apart C₁ C₂) (V : Finset E) (hV : ∀ e ∈ V, g.tch e ⊆ C₁ ∪ C₂) :
    V.filter (fun e => g.tch e ⊆ C₁) ∪ V.filter (fun e => g.tch e ⊆ C₂) = V := by
  ext e
  have := fun he => elt_part h (hV e he)
  simp only [mem_union, mem_filter]
  tauto

theorem unique_at (hU : Geo.IsUnion g g₁ g₂) (h : g.Apart C₁ C₂) (r : Finset E × Finset E × Finset Q)
    (p : (Finset E × Finset E × Finset Q) × (Finset E × Finset E × Finset Q)) (h1 : g₁.IsStr p.1) (h2 : g₂.IsStr p.2)
    (hj : Geo.join p.1 p.2 = r) (hC1 : g₁.rem' p.1.1 p.1.2.1 p.1.2.2 = C₁) (hC2 : g₂.rem' p.2.1 p.2.2.1 p.2.2.2 = C₂) :
    p = ((r.1.filter (fun e => g.tch e ⊆ C₁), r.2.1.filter (fun e => g.tch e ⊆ C₁), r.2.2 ∩ C₁),
      (r.1.filter (fun e => g.tch e ⊆ C₂), r.2.1.filter (fun e => g.tch e ⊆ C₂), r.2.2 ∩ C₂)) := by
  obtain ⟨⟨V₁, L₁, D₁⟩, V₂, L₂, D₂⟩ := p
  obtain ⟨V, L, D⟩ := r
  simp only [Geo.join, Prod.mk.injEq] at hj hC1 hC2 ⊢
  obtain ⟨j1, j2, j3⟩ := hj
  have t1 : ∀ e ∈ V₁, g.tch e ⊆ C₁ := fun e he => by
    rw [← hC1, ← hU.tch₁]
    exact tchV_sub g₁ V₁ L₁ D₁ he
  have t2 : ∀ e ∈ V₂, g.tch e ⊆ C₂ := fun e he => by
    rw [← hC2, ← hU.tch₂]
    exact tchV_sub g₂ V₂ L₂ D₂ he
  have t3 : ∀ e ∈ L₁, g.tch e ⊆ C₁ := fun e he => by
    rw [← hC1, ← hU.tch₁]
    exact tchL_sub g₁ V₁ L₁ D₁ he
  have t4 : ∀ e ∈ L₂, g.tch e ⊆ C₂ := fun e he => by
    rw [← hC2, ← hU.tch₂]
    exact tchL_sub g₂ V₂ L₂ D₂ he
  have t5 : D₁ ⊆ C₁ := hC1 ▸ h1.2.2.2.trans (tst_sub_rem g₁ V₁ L₁ D₁)
  have t6 : D₂ ⊆ C₂ := hC2 ▸ h2.2.2.2.trans (tst_sub_rem g₂ V₂ L₂ D₂)
  obtain ⟨u1, u2⟩ := elt_unique h j1 t1 t2
  obtain ⟨u3, u4⟩ := elt_unique h j2 t3 t4
  obtain ⟨u5, u6⟩ := cube_unique h j3 t5 t6
  exact ⟨⟨u1, u3, u5⟩, u2, u4, u6⟩

theorem locality_at (hU : Geo.IsUnion g g₁ g₂) (r : Finset E × Finset E × Finset Q) (hr : g.IsStr r)
    (hC : g.rem' r.1 r.2.1 r.2.2 = C₁ ∪ C₂) (h : g.Apart C₁ C₂) (hR1 : g₁.R0 ⊆ C₁) (hR2 : g₂.R0 ⊆ C₂) :
    ∃! p : (Finset E × Finset E × Finset Q) × (Finset E × Finset E × Finset Q), g₁.IsStr p.1 ∧ g₂.IsStr p.2 ∧ Geo.join p.1 p.2 = r ∧
      g₁.rem' p.1.1 p.1.2.1 p.1.2.2 = C₁ ∧ g₂.rem' p.2.1 p.2.2.1 p.2.2.2 = C₂ := by
  refine ⟨_, ?_, fun p hp => unique_at hU h r p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2⟩
  obtain ⟨V, L, D⟩ := r
  simp only at hC ⊢
  have eV := elt_split h V fun e he => (tchV_sub g V L D he).trans hC.subset
  have eL := elt_split h L fun e he => (tchL_sub g V L D he).trans hC.subset
  have eD : D ∩ C₁ ∪ D ∩ C₂ = D := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.2 ((hr.2.2.2.trans (tst_sub_rem g V L D)).trans hC.subset)
  have hs := split_at (V₁ := V.filter fun e => g.tch e ⊆ C₁) (V₂ := V.filter fun e => g.tch e ⊆ C₂)
    (L₁ := L.filter fun e => g.tch e ⊆ C₁) (L₂ := L.filter fun e => g.tch e ⊆ C₂) (D₁ := D ∩ C₁) (D₂ := D ∩ C₂) hU h hR1 hR2
    (fun e he => (mem_filter.1 he).2) (fun e he => (mem_filter.1 he).2) (fun e he => (mem_filter.1 he).2)
    (fun e he => (mem_filter.1 he).2) inter_subset_right inter_subset_right (by rw [eV, eL, eD]; exact hr)
    (by rw [eV, eL, eD]; exact hC)
  refine ⟨hs.1.1, hs.2.1, ?_, hs.1.2, hs.2.2⟩
  simp only [Geo.join]
  rw [eV, eL, eD]

end Union

end ThP

/-! ## the five statements of the module -/

theorem Geo.sumOne : Geo.SumOne := fun _ _ _ _ _ g x hx => ThP.sumOne_at g x hx

theorem Geo.signOne : Geo.SignOne := fun _ _ _ _ _ g x hc hw hW s _ => ThP.sign_at g x hc hw hW s

theorem Geo.edge : Geo.Edge := fun _ _ _ _ _ g x s hs => ThP.edge_at g x s hs

theorem Geo.outside : Geo.Outside := fun _ _ _ _ _ g x s hs => ThP.outside_at g x s hs

theorem Geo.locality : Geo.Locality := fun _ _ _ _ _ _ _ _ hU =>
  ⟨fun _ _ hs ht h => ThP.join_at hU hs ht h, fun r hr _ _ hC h hR1 hR2 => ThP.locality_at hU r hr hC h hR1 hR2⟩

end

end PaperLean

#print axioms PaperLean.Geo.sumOne
#print axioms PaperLean.Geo.signOne
#print axioms PaperLean.Geo.edge
#print axioms PaperLean.Geo.outside
#print axioms PaperLean.Geo.locality
