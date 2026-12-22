import PaperThree
import PaperChain
import PaperAvProof

/-!
# Structures of all steps, regions, components (paper, 5.6 and 7.1)

A structure of all steps: for every step a triple (violated elements, leaders, late origins), a set of failed labels of the unit lattice, a set of marks (observable boxes that are removed from the start). The removed sets
of the steps are computed from it. Two structures are SEPARATED if their regions on the unit lattice, enlarged by `ρw`, are more than `r` apart. The statement of this module: the structures are
exactly the finite families of pairwise separated connected structures (components); the removed sets of a family are the unions. This is Lemma 5.1 for all steps.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

theorem cd_self' {n : ℕ} (a : ZMod n) : NewLeanP5.cd a a = 0 := by simp [NewLeanP5.cd]
theorem cd_comm' {n : ℕ} (a b : ZMod n) : NewLeanP5.cd a b = NewLeanP5.cd b a := by simp [NewLeanP5.cd, min_comm]
theorem cd_add_one {n : ℕ} [NeZero n] (a : ZMod n) : NewLeanP5.cd a (a + 1) ≤ 1 := by
  have h : ((a + 1) - a).val ≤ 1 := by
    have : (a + 1) - a = 1 := by ring
    rw [this]
    rcases Nat.lt_or_ge 1 n with h | h
    · have : Fact (1 < n) := ⟨h⟩
      rw [ZMod.val_one]
    · have h1 : n = 1 := le_antisymm h (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
      subst h1
      have h2 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
      rw [h2, ZMod.val_zero]
      exact Nat.zero_le 1
  simp only [NewLeanP5.cd]
  exact le_trans (min_le_right _ _) h

/-- two sites whose coordinates differ by at most one step have distance at most 1. -/
theorem dT_le_one {n : ℕ} [NeZero n] (x x' : Si n) (h : ∀ i, x i = x' i ∨ x' i = x i + 1 ∨ x i = x' i + 1) : NewLeanP5.dT x x' ≤ 1 := by
  unfold NewLeanP5.dT
  refine Finset.sup_le fun i _ => ?_
  rcases h i with h | h | h
  · rw [h, cd_self']; exact Nat.zero_le _
  · rw [h]; exact cd_add_one _
  · rw [h, cd_comm']; exact cd_add_one _

theorem ev_apply {n : ℕ} (μ i : Fin 3) : ev n μ i = if i = μ then 1 else 0 := by
  show (Pi.single μ (1 : ZMod n) : Fin 3 → ZMod n) i = _
  rw [Pi.single_apply]

/-- the cube of the unit lattice under which a site of the height `i` lies. -/
def up (M : ℕ) : ∀ i, Si (side M i) → Si M
  | 0 => fun x => x
  | i + 1 => fun x => up M i (bl x)

/-- the elements of a step: sites, coarse sites, bonds, plaquettes; their sites; an arbitrary linear order. -/
abbrev El (n : ℕ) := Si (5 * n) ⊕ Si n ⊕ Bo (5 * n) ⊕ Pl (5 * n)

def ste {n : ℕ} [NeZero n] : El n → Finset (Si (5 * n))
  | Sum.inl x => {x}
  | Sum.inr (Sum.inl y) => univ.filter fun x => bl x = y
  | Sum.inr (Sum.inr (Sum.inl b)) => {b.1, b.1 + ev (5 * n) b.2}
  | Sum.inr (Sum.inr (Sum.inr p)) => {p.1, p.1 + ev (5 * n) p.2.1.1, p.1 + ev (5 * n) p.2.1.2, p.1 + ev (5 * n) p.2.1.1 + ev (5 * n) p.2.1.2}

theorem ste_ne {n : ℕ} [NeZero n] (e : El n) : (ste e).Nonempty := by
  rcases e with x | y | b | q
  · exact ⟨x, Finset.mem_singleton_self x⟩
  · exact ⟨pt y fun _ => 0, by simpa [ste] using ((blockEquiv n).1 y fun _ => 0).1⟩
  · exact ⟨b.1, by simp [ste]⟩
  · exact ⟨q.1, by simp [ste]⟩

/-- two sites of an element lie in one block or have distance at most 1. -/
theorem ste_near {n : ℕ} [NeZero n] (e : El n) (x x' : Si (5 * n)) (hx : x ∈ ste e) (hx' : x' ∈ ste e) :
    bl x = bl x' ∨ NewLeanP5.dT x x' ≤ 1 := by
  rcases e with z | y | b | q
  · simp only [ste, Finset.mem_singleton] at hx hx'
    left; rw [hx, hx']
  · simp only [ste, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    left; rw [hx, hx']
  · right
    refine dT_le_one x x' fun i => ?_
    simp only [ste, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    by_cases h1 : i = b.2
    · have e1 : ev (5 * n) b.2 i = 1 := by rw [ev_apply, ite_eq_left h1]
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> simp only [Pi.add_apply, e1] <;> simp
    · have e1 : ev (5 * n) b.2 i = 0 := by rw [ev_apply, ite_eq_right h1]
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> simp only [Pi.add_apply, e1] <;> simp
  · right
    refine dT_le_one x x' fun i => ?_
    have hne : q.2.1.1 ≠ q.2.1.2 := ne_of_lt q.2.2
    simp only [ste, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    by_cases h1 : i = q.2.1.1
    · have h2 : i ≠ q.2.1.2 := fun h => hne (h1.symm.trans h)
      have e1 : ev (5 * n) q.2.1.1 i = 1 := by rw [ev_apply, ite_eq_left h1]
      have e2 : ev (5 * n) q.2.1.2 i = 0 := by rw [ev_apply, ite_eq_right h2]
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;> simp only [Pi.add_apply, e1, e2] <;> simp
    · have e1 : ev (5 * n) q.2.1.1 i = 0 := by rw [ev_apply, ite_eq_right h1]
      by_cases h2 : i = q.2.1.2
      · have e2 : ev (5 * n) q.2.1.2 i = 1 := by rw [ev_apply, ite_eq_left h2]
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;> simp only [Pi.add_apply, e1, e2] <;> simp
      · have e2 : ev (5 * n) q.2.1.2 i = 0 := by rw [ev_apply, ite_eq_right h2]
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;> simp only [Pi.add_apply, e1, e2] <;> simp

instance elOrder (n : ℕ) [NeZero n] : LinearOrder (El n) := LinearOrder.lift' (Fintype.equivFin (El n)) (Equiv.injective _)

/-- a paving of the fine lattice of the step `h` (height `h+1`) into cubes: unions of blocks; sites at distance `≤ 1` lie in equal or neighbouring cubes; seen from the unit lattice a cube with its
    neighbours has diameter at most `κ`. -/
structure Paving (M h κ : ℕ) [NeZero M] where
  Q : Type
  fQ : Fintype Q
  pav : Si (5 * side M h) → Q
  surj : Function.Surjective pav
  nb : Q → Q → Prop
  nb_symm : ∀ q q', nb q q' → nb q' q
  blk : ∀ x x', bl x = bl x' → pav x = pav x'
  near : ∀ x x', NewLeanP5.dT x x' ≤ 1 → pav x = pav x' ∨ nb (pav x) (pav x')
  diam : ∀ x x', (pav x = pav x' ∨ nb (pav x) (pav x')) → NewLeanP5.dT (up M (h + 1) x) (up M (h + 1) x') ≤ κ

attribute [instance] Paving.fQ

variable {M κ : ℕ} [NeZero M]

/-- the geometry of a step (module `PaperThree`) with the older removed set `Rm`. -/
def Paving.geo {h : ℕ} (p : Paving M h κ) (Rm : Finset (Si (5 * side M h))) : Geo (El (side M h)) p.Q where
  nb := p.nb
  nb_symm := p.nb_symm
  tch := fun e => (ste e).image p.pav
  tch_ne := fun e => (ste_ne e).image _
  tch_nb := by
    intro e q hq q' hq'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hq'
    rcases ste_near e x x' hx hx' with h | h
    · exact Or.inl (p.blk x x' h)
    · exact p.near x x' h
  R0 := Rm.image p.pav
  EE := univ.filter fun e => Disjoint (ste e) Rm

/-- the triple of a step. -/
abbrev Trip {h : ℕ} (p : Paving M h κ) := Finset (El (side M h)) × Finset (El (side M h)) × Finset p.Q

/-- the sites removed in the step (`Rem_k'`), and their blocks, the removed sites of the next lattice (`Rem_(k+1)`). -/
def hold {h : ℕ} (p : Paving M h κ) (Rm : Finset (Si (5 * side M h))) (t : Trip p) : Finset (Si (5 * side M h)) :=
  univ.filter fun x => p.pav x ∈ (p.geo Rm).rem' t.1 t.2.1 t.2.2
def nextR {h : ℕ} (p : Paving M h κ) (Rm : Finset (Si (5 * side M h))) (t : Trip p) : Finset (Si (side M h)) := (hold p Rm t).image bl

/-- a structure of the steps, with failed labels and marks. Only the steps `h < N` are used; the others are empty (condition `Valid`). -/
structure Str (p : ∀ h, Paving M h κ) where
  t : ∀ h, Trip (p h)
  fl : Finset (NewLeanP5.A0Var M)
  mks : Finset (Fin 2)

variable {p : ∀ h, Paving M h κ}

/-- the removed sites of the lattice of height `h`, computed from the finest lattice (height `N`) downwards; `bx i h` : the box of the observable `i` on the lattice of height `h` (only `h = N` is used). -/
def Str.R (s : Str p) (N : ℕ) (bx : Fin 2 → ∀ h, Finset (Si (side M h))) (h : ℕ) : Finset (Si (side M h)) :=
  if h < N then nextR (p h) (Str.R s N bx (h + 1)) (s.t h) else s.mks.biUnion fun i => bx i h
termination_by N - h

/-- every step carries a structure of that step (module `PaperThree`) for the set removed before; the steps `h ≥ N` are empty. -/
def Str.Valid (s : Str p) (N : ℕ) (bx : Fin 2 → ∀ h, Finset (Si (side M h))) : Prop :=
  (∀ h, h < N → ((p h).geo (s.R N bx (h + 1))).IsStr (s.t h)) ∧ ∀ h, N ≤ h → s.t h = (∅, ∅, ∅)

/-- all cubes of the unit lattice within distance `j` of a set. -/
def enl (S : Finset (Si M)) (j : ℕ) : Finset (Si M) := univ.filter fun z => ∃ y ∈ S, NewLeanP5.dT z y ≤ j

/-- the regions on the unit lattice: the removed sites and the cubes within `ρf` of the failed labels. -/
def Str.RN (s : Str p) (N : ℕ) (bx : Fin 2 → ∀ h, Finset (Si (side M h))) (ρf : ℕ) : Finset (Si M) :=
  s.R N bx 0 ∪ enl (s.fl.image NewLeanP5.own) ρf

/-- two sets of cubes are more than `r` apart. -/
def FarS (r : ℕ) (S S' : Finset (Si M)) : Prop := ∀ z ∈ S, ∀ y ∈ S', r < NewLeanP5.dT z y

/-- a set of cubes is connected in steps of length `≤ r`. -/
def ConnS (r : ℕ) (S : Finset (Si M)) : Prop := S.Nonempty ∧ ∀ z ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT u v ≤ r) z y

/-- the union of two structures, of a finite family of structures. -/
def Str.join (s s' : Str p) : Str p := ⟨fun h => Geo.join (s.t h) (s'.t h), s.fl ∪ s'.fl, s.mks ∪ s'.mks⟩
def Str.joinF (σ : Finset (Str p)) : Str p :=
  ⟨fun h => (σ.biUnion fun s => (s.t h).1, σ.biUnion fun s => (s.t h).2.1, σ.biUnion fun s => (s.t h).2.2), σ.biUnion Str.fl, σ.biUnion Str.mks⟩

/-- the numbers of the module: `N` steps, boxes, radius of a failed label, enlargement `ρw`, separation `r`; the boxes are unions of blocks of all levels in the sense that is needed (`bx i N` is not empty). -/
structure Geom (M κ : ℕ) [NeZero M] where
  N : ℕ
  p : ∀ h, Paving M h κ
  bx : Fin 2 → ∀ h, Finset (Si (side M h))
  bx_ne : ∀ i, (bx i N).Nonempty
  ρf : ℕ
  ρw : ℕ
  r : ℕ
  r_pos : 1 ≤ r
  κ_le : κ ≤ r
  /-- a box is connected on the unit lattice in steps of length `≤ r` -/
  bx_conn : ∀ i, ConnS r ((bx i N).image (up M N))

variable (g : Geom M κ)

/-- the set `𝒲` of a structure; the components: valid structures whose set `𝒲` is connected. -/
def Str.WW (s : Str g.p) : Finset (Si M) := enl (s.RN g.N g.bx g.ρf) g.ρw
def IsComp (s : Str g.p) : Prop := s.Valid g.N g.bx ∧ ConnS g.r (s.WW g)

/-- the families of components that are pairwise separated. -/
def IsFam (σ : Finset (Str g.p)) : Prop := (∀ s ∈ σ, IsComp g s) ∧ ∀ s ∈ σ, ∀ s' ∈ σ, s ≠ s' → FarS g.r (s.WW g) (s'.WW g)

/-- **Lemma 5.1 for all steps.** The valid structures are finitely many; taking unions is a bijection from the families of pairwise separated components onto the valid structures; the removed sets, the regions and the
    sets `𝒲` of a family are the unions. -/
def StructBij : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ),
  {s : Str g.p | s.Valid g.N g.bx}.Finite ∧
  Set.BijOn (Str.joinF (p := g.p)) {σ | IsFam g σ} {s | s.Valid g.N g.bx} ∧
  ∀ σ, IsFam g σ → (∀ h, h ≤ g.N → (Str.joinF σ).R g.N g.bx h = σ.biUnion fun s => s.R g.N g.bx h) ∧ (Str.joinF σ).RN g.N g.bx g.ρf = σ.biUnion (fun s => s.RN g.N g.bx g.ρf) ∧
    (Str.joinF σ).WW g = σ.biUnion fun s => s.WW g

/-- the step sets of a family: the held sites, the tested cubes and the elements with cutoffs are the unions (used when the factor of a structure is written as a product over its components). -/
def StructStep : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (σ : Finset (Str g.p)), IsFam g σ → ∀ h, h < g.N →
  let G := (g.p h).geo ((Str.joinF σ).R g.N g.bx (h + 1))
  let Gs := fun s : Str g.p => (g.p h).geo (s.R g.N g.bx (h + 1))
  let T := (Str.joinF σ).t h
  hold (g.p h) ((Str.joinF σ).R g.N g.bx (h + 1)) T = (σ.biUnion fun s => hold (g.p h) (s.R g.N g.bx (h + 1)) (s.t h)) ∧
  G.tst T.1 T.2.1 T.2.2 = (σ.biUnion fun s => (Gs s).tst (s.t h).1 (s.t h).2.1 (s.t h).2.2) ∧ G.Low T.1 T.2.1 = (σ.biUnion fun s => (Gs s).Low (s.t h).1 (s.t h).2.1) ∧
  ∀ s ∈ σ, ∀ s' ∈ σ, s ≠ s' → G.Apart ((Gs s).rem' (s.t h).1 (s.t h).2.1 (s.t h).2.2) ((Gs s').rem' (s'.t h).1 (s'.t h).2.1 (s'.t h).2.2)

end

end PaperLean
