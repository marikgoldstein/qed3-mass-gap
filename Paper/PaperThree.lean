import ShipMain

/-!
# The three tests of one step (paper, 5.2): the factors of all structures sum to 1

Pure combinatorics. `E` : the elements of a step (sites, coarse sites, bonds, plaquettes) with a fixed linear order; `Q` : the `r_k`-cubes with the
relation «neighbours». A structure of a step is a triple of finite sets: the violated elements `V`, the leaders `L`, the late origins `D`. (The set `U`
of the second test is the set of the cubes touched by the leaders, and the order in which cubes are tested in the third test is determined by `D`.)
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {E Q : Type} [Fintype E] [LinearOrder E] [Fintype Q]

/-- the geometry of a step: neighbouring cubes, the cubes touched by an element, the cubes that meet the older removed set `Rem_k`, the elements
    outside `Rem_k`. -/
structure Geo (E Q : Type) [Fintype E] [LinearOrder E] [Fintype Q] where
  nb : Q → Q → Prop
  nb_symm : ∀ q q', nb q q' → nb q' q
  tch : E → Finset Q
  tch_ne : ∀ e, (tch e).Nonempty
  tch_nb : ∀ e, ∀ q ∈ tch e, ∀ q' ∈ tch e, q = q' ∨ nb q q'
  R0 : Finset Q
  EE : Finset E

namespace Geo

variable (g : Geo E Q)

/-- `j` layers of cubes around `S`. -/
def dil : ℕ → Finset Q → Finset Q
  | 0, S => S
  | j + 1, S => univ.filter fun q => ∃ q' ∈ dil j S, q = q' ∨ g.nb q' q

/-- the cubes that meet `Rem_k` or are touched by a violated element. -/
def AA (V : Finset E) : Finset Q := g.R0 ∪ V.biUnion g.tch

/-- the elements that touch no cube within 8 layers of these cubes; on them the second test is made. -/
def Far (V : Finset E) : Finset E := g.EE.filter fun e => Disjoint (g.tch e) (g.dil 8 (g.AA V))

/-- the cubes touched by the leaders. -/
def UU (L : Finset E) : Finset Q := L.biUnion g.tch

/-- `L` is a set of leaders: every member is the last member of `L` that touches some cube. -/
def IsLead (L : Finset E) : Prop := ∀ e ∈ L, ∃ q ∈ g.tch e, ∀ e' ∈ L, q ∈ g.tch e' → e' ≤ e

/-- the elements that touch only cubes of the leaders and precede the leader of each cube they touch. -/
def Low (V L : Finset E) : Finset E :=
  (g.Far V \ L).filter fun e => g.tch e ⊆ g.UU L ∧ ∀ q ∈ g.tch e, ∃ e' ∈ L, q ∈ g.tch e' ∧ e < e'

/-- the outermost layer of a set of cubes. -/
def outer (R : Finset Q) : Finset Q := R.filter fun q => ∃ q', q' ∉ R ∧ g.nb q q'

/-- the third test: the removed set and the tested cubes after `i` rounds, if the late origins are the tested cubes in `D`. -/
def rounds (R : Finset Q) (D : Finset Q) : ℕ → Finset Q × Finset Q
  | 0 => (R, ∅)
  | i + 1 =>
    let p := rounds R D i
    let new := g.outer p.1 \ p.2
    (p.1 ∪ g.dil 2 (D ∩ new), p.2 ∪ new)

/-- the set in which the third test starts. -/
def start (V L : Finset E) : Finset Q := g.dil 11 (g.AA V) ∪ g.dil 2 (g.UU L)

/-- `Rem_k'` as a set of cubes, and the tested cubes. -/
def rem' (V L : Finset E) (D : Finset Q) : Finset Q := (g.rounds (g.start V L) D (Fintype.card Q + 1)).1
def tst (V L : Finset E) (D : Finset Q) : Finset Q := (g.rounds (g.start V L) D (Fintype.card Q + 1)).2

/-- the structures of the step: violated elements outside `Rem_k`, leaders among the far elements, late origins among the tested cubes. -/
def IsStr (s : Finset E × Finset E × Finset Q) : Prop :=
  s.1 ⊆ g.EE ∧ s.2.1 ⊆ g.Far s.1 ∧ g.IsLead s.2.1 ∧ s.2.2 ⊆ g.tst s.1 s.2.1 s.2.2

/-- the numbers of one configuration: the cutoffs `χ_e`, for every cube the products of the windows `χ'` and `χ^s` over the cube, the window `W'` on
    the new field; they may depend on the set `V` of the violated elements. -/
structure Num (E Q : Type) where
  chi : E → ℝ
  w : Finset E → Q → ℝ
  s : Finset E → Q → ℝ
  W' : Finset E → ℝ

/-- the factor of a structure. -/
def Theta (x : Num E Q) (s : Finset E × Finset E × Finset Q) : ℝ :=
  (∏ e ∈ s.1, (1 - x.chi e)) * (∏ e ∈ g.EE \ (s.1 ∪ g.Far s.1), x.chi e) * (∏ e ∈ s.2.1, -(1 - x.chi e)) * (∏ e ∈ g.Low s.1 s.2.1, x.chi e) *
    (∏ q ∈ (univ \ g.dil 2 (g.AA s.1)) \ g.tst s.1 s.2.1 s.2.2, x.w s.1 q) * (∏ q ∈ g.tst s.1 s.2.1 s.2.2 \ s.2.2, x.s s.1 q) *
    (∏ q ∈ s.2.2, (x.w s.1 q - x.s s.1 q)) * x.W' s.1

/-- the windows are 1 wherever the cutoffs of the not violated elements do not vanish. -/
def Num.WinOne (x : Num E Q) : Prop := ∀ V ⊆ g.EE, (∏ e ∈ g.EE \ V, x.chi e) ≠ 0 → (∀ q ∉ g.dil 2 (g.AA V), x.w V q = 1) ∧ x.W' V = 1

/-- **(5.4) at every point**: the factors of all structures of the step sum to 1. -/
def SumOne : Prop := ∀ (E Q : Type) [Fintype E] [LinearOrder E] [Fintype Q] (g : Geo E Q) (x : Num E Q), x.WinOne g →
  ∑ s ∈ univ.filter (fun s : Finset E × Finset E × Finset Q => g.IsStr s), g.Theta x s = 1

/-- the factor of a structure is a fixed sign times a number in `[0,1]`. -/
def SignOne : Prop := ∀ (E Q : Type) [Fintype E] [LinearOrder E] [Fintype Q] (g : Geo E Q) (x : Num E Q),
  (∀ e, 0 ≤ x.chi e ∧ x.chi e ≤ 1) → (∀ V q, 0 ≤ x.s V q ∧ x.s V q ≤ x.w V q ∧ x.w V q ≤ 1) → (∀ V, 0 ≤ x.W' V ∧ x.W' V ≤ 1) →
    ∀ s, g.IsStr s → 0 ≤ (-1) ^ s.2.1.card * g.Theta x s ∧ (-1) ^ s.2.1.card * g.Theta x s ≤ 1

/-- **the edge** (5.3) and what is left outside: in a structure whose factor is not 0 every cube of the outermost layer of `Rem_k'` has the small window,
    every cube outside `Rem_k'` has the window; and no cutoff of an element that touches a cube outside `Rem_k'` is a factor. Violated elements, leaders and late origins lie in `Rem_k'`, with their layers. -/
def Edge : Prop := ∀ (E Q : Type) [Fintype E] [LinearOrder E] [Fintype Q] (g : Geo E Q) (x : Num E Q) (s : Finset E × Finset E × Finset Q),
  g.IsStr s →
    (g.Theta x s ≠ 0 → (∀ q ∈ g.outer (g.rem' s.1 s.2.1 s.2.2), x.s s.1 q ≠ 0) ∧ ∀ q ∉ g.rem' s.1 s.2.1 s.2.2, x.w s.1 q ≠ 0) ∧
    (∀ e ∈ s.1 ∪ (g.EE \ (s.1 ∪ g.Far s.1)) ∪ s.2.1 ∪ g.Low s.1 s.2.1, g.tch e ⊆ g.rem' s.1 s.2.1 s.2.2) ∧
    g.dil 11 (g.AA s.1) ⊆ g.rem' s.1 s.2.1 s.2.2 ∧ g.dil 2 (g.UU s.2.1) ⊆ g.rem' s.1 s.2.1 s.2.2 ∧ g.dil 2 s.2.2 ⊆ g.rem' s.1 s.2.1 s.2.2 ∧
    g.rem' s.1 s.2.1 s.2.2 = g.dil 11 (g.AA s.1) ∪ g.dil 2 (g.UU s.2.1) ∪ g.dil 2 s.2.2

/-- the factor of a structure does not depend on the numbers `chi`, `w`, `s` at the places that it does not read: it reads `chi` only at elements that
    touch `Rem_k'`, and `w`, `s` outside `dil 2 (AA V)`. (With `Edge`: outside `Rem_k'` it is the product of the windows `w`.) -/
def Outside : Prop := ∀ (E Q : Type) [Fintype E] [LinearOrder E] [Fintype Q] (g : Geo E Q) (x : Num E Q) (s : Finset E × Finset E × Finset Q),
  g.IsStr s → ∃ F : ℝ, (∀ y : Num E Q, (∀ e, (g.tch e ⊆ g.rem' s.1 s.2.1 s.2.2) → y.chi e = x.chi e) →
      (∀ q ∈ g.rem' s.1 s.2.1 s.2.2, y.w s.1 q = x.w s.1 q ∧ y.s s.1 q = x.s s.1 q) → y.W' s.1 = x.W' s.1 →
        g.Theta y s = F * ∏ q ∈ univ \ g.rem' s.1 s.2.1 s.2.2, y.w s.1 q)

/-- the componentwise union of two structures. -/
def join (s t : Finset E × Finset E × Finset Q) : Finset E × Finset E × Finset Q := (s.1 ∪ t.1, s.2.1 ∪ t.2.1, s.2.2 ∪ t.2.2)

/-- two sets of cubes without a common cube and without neighbouring cubes. -/
def Apart (C C' : Finset Q) : Prop := ∀ q ∈ C, ∀ q' ∈ C', q ≠ q' ∧ ¬ g.nb q q'

/-- `g` is the geometry with the older removed sets of `g₁` and `g₂` together: same cubes and elements, `Rem_k` the union, the elements outside both. -/
structure IsUnion (g g₁ g₂ : Geo E Q) : Prop where
  nb₁ : g₁.nb = g.nb
  nb₂ : g₂.nb = g.nb
  tch₁ : g₁.tch = g.tch
  tch₂ : g₂.tch = g.tch
  R0 : g.R0 = g₁.R0 ∪ g₂.R0
  EE : g.EE = g₁.EE ∩ g₂.EE
  meets₁ : ∀ e, e ∉ g₁.EE → ¬ Disjoint (g.tch e) g₁.R0
  meets₂ : ∀ e, e ∉ g₂.EE → ¬ Disjoint (g.tch e) g₂.R0

/-- **Lemma 5.1 for one step.** The removed set, the leaders and the tests of one removed region do not depend on the others: if the removed sets of
    two structures are apart, their union is a structure whose removed set and tested cubes are the unions; and every structure whose removed set falls into two
    parts that are apart (each older removed set in its own part) arises in this way from exactly one pair. -/
def Locality : Prop := ∀ (E Q : Type) [Fintype E] [LinearOrder E] [Fintype Q] (g g₁ g₂ : Geo E Q), IsUnion g g₁ g₂ →
  (∀ s t, g₁.IsStr s → g₂.IsStr t → g.Apart (g₁.rem' s.1 s.2.1 s.2.2) (g₂.rem' t.1 t.2.1 t.2.2) →
    g.IsStr (join s t) ∧
      g.rem' (s.1 ∪ t.1) (s.2.1 ∪ t.2.1) (s.2.2 ∪ t.2.2) = g₁.rem' s.1 s.2.1 s.2.2 ∪ g₂.rem' t.1 t.2.1 t.2.2 ∧
      g.tst (s.1 ∪ t.1) (s.2.1 ∪ t.2.1) (s.2.2 ∪ t.2.2) = g₁.tst s.1 s.2.1 s.2.2 ∪ g₂.tst t.1 t.2.1 t.2.2 ∧
      g.Low (s.1 ∪ t.1) (s.2.1 ∪ t.2.1) = g₁.Low s.1 s.2.1 ∪ g₂.Low t.1 t.2.1) ∧
  ∀ r, g.IsStr r → ∀ C₁ C₂ : Finset Q, g.rem' r.1 r.2.1 r.2.2 = C₁ ∪ C₂ → g.Apart C₁ C₂ → g₁.R0 ⊆ C₁ → g₂.R0 ⊆ C₂ →
    ∃! p : (Finset E × Finset E × Finset Q) × (Finset E × Finset E × Finset Q), g₁.IsStr p.1 ∧ g₂.IsStr p.2 ∧ join p.1 p.2 = r ∧
      g₁.rem' p.1.1 p.1.2.1 p.1.2.2 = C₁ ∧ g₂.rem' p.2.1 p.2.2.1 p.2.2.2 = C₂

end Geo

end

end PaperLean
