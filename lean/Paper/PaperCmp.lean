import PaperS5
import PaperStrc

/-!
# The components of Section 7 from the structures of all steps

A structure of all steps (`Str`, valid) is the same as a family of pairwise separated components (`StructBij`). So the components of the formal gas (`Comps` of `PaperS5`) are the valid structures whose set `𝒲` is connected. This module defines them (`cmpK`), with an arbitrary space of removed variables for every
structure, and states that the sum over the valid structures with given marks is the sum over the families of components with these marks (`StrSum`).
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M]

/-- what the components need besides the geometry of the structures: the images of the boxes are disjoint; the radius `sR` of the enlargement of the supports is at least the separation. -/
structure GeomB (g : Geom M κ) (sR : ℕ) : Prop where
  disj : ∀ i j, i ≠ j → Disjoint ((g.bx i g.N).image (up M g.N)) ((g.bx j g.N).image (up M g.N))
  r_le : g.r ≤ sR

/-- the spaces of the removed variables, one for every structure. -/
structure OmS (g : Geom M κ) where
  Om : Str g.p → Type
  mO : ∀ s, MeasureSpace (Om s)
  sO : ∀ s, SigmaFinite (@volume (Om s) (mO s))
  nO : ∀ s, Nonempty (Om s)

variable (g : Geom M κ) (O : OmS g)

/-- the valid structures are finitely many (first part of `StructBij`); the type of the components. -/
def CmpT : Type := {s : Str g.p // IsComp g s}

/-- **the components at unit scale**: `W` = the set `𝒲`, `S` = the cubes within `sR` of it, `H` = the labels over the regions, the marks, the boxes; «separated» = the sets `𝒲` are more than `r` apart. The proofs of the laws are the content of `CmpLaw`. -/
structure IsCmp (sR : ℕ) (K : Comps M) (e : K.C ≃ CmpT g) : Prop where
  W : ∀ c, K.W c = (e c).1.WW g
  S : ∀ c, K.S c = enl ((e c).1.WW g) sR
  H : ∀ c, K.H c = ShipGas.lab ((e c).1.RN g.N g.bx g.ρf)
  mark : ∀ c, K.mark c = (e c).1.mks
  box : ∀ i, K.box i = (g.bx i g.N).image (up M g.N)
  sep : ∀ c c', K.sep c c' ↔ FarS g.r ((e c).1.WW g) ((e c').1.WW g)

/-- **the components exist**, with the given spaces of removed variables: there is `K : Comps M` with the data of `IsCmp` and an equivalence of measure spaces for the removed variables. -/
def CmpLaw : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (O : OmS g) (sR : ℕ), GeomB g sR →
  ∃ (K : Comps M) (e : K.C ≃ CmpT g), IsCmp g sR K e ∧ ∀ c, ∃ hT : K.Om c = O.Om (e c).1, HEq (K.mO c) (O.mO (e c).1)

/-- the structure of a family of components. -/
def strOf {g : Geom M κ} {K : Comps M} (e : K.C ≃ CmpT g) (σ : Finset K.C) : Str g.p := Str.joinF (σ.image fun c => (e c).1)

/-- **the sum over structures is the sum over families of components.** For every function of the structures and every set `B` of marks. The families of `K.fam B` are the families of pairwise separated components with these marks; their structures are valid, have the marks `B`, and every such structure occurs once; regions, sets `𝒲` and
    failed labels are the unions. -/
def StrSum : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (sR : ℕ), GeomB g sR → ∀ (K : Comps M) (e : K.C ≃ CmpT g), IsCmp g sR K e →
  (∀ (B : Finset (Fin 2)) (f : Str g.p → ℂ), ∑ᶠ s ∈ {s : Str g.p | s.Valid g.N g.bx ∧ s.mks = B}, f s = ∑ σ ∈ K.fam B, f (strOf e σ)) ∧
  ∀ σ, K.Sep σ → (strOf e σ).Valid g.N g.bx ∧ (strOf e σ).mks = σ.biUnion K.mark ∧ (strOf e σ).WW g = K.WW σ ∧ (strOf e σ).fl = σ.biUnion (fun c => (e c).1.fl) ∧
    ShipGas.lab ((strOf e σ).RN g.N g.bx g.ρf) = K.HH σ ∧ (∀ h, h ≤ g.N → (strOf e σ).R g.N g.bx h = σ.biUnion fun c => (e c).1.R g.N g.bx h) ∧
    ∀ h, h < g.N → hold (g.p h) ((strOf e σ).R g.N g.bx (h + 1)) ((strOf e σ).t h) = σ.biUnion fun c => hold (g.p h) ((e c).1.R g.N g.bx (h + 1)) ((e c).1.t h)

end

end PaperLean
