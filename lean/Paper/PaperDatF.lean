import PaperPavF
import PaperShp

/-!
# The data of a component and their footprints (T13)

A structure of all steps is a finite set of data: violated elements, leaders and late origins of the steps, failed labels, boxes. Every datum has a footprint: the sites that are removed because of it alone. The removed sets of a structure are the unions of the footprints of its data, because the removed set of a step is `dil 11` of the older removed set and the violated elements, together with `dil 2` of the
leaders and the late origins, and `dil` and images commute with unions. So a component is a connected finite set of data, and the sum over the components becomes a sum over connected sets (`ShapeSum`).
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M]

variable (g : Geom M κ)

/-- the data of the step from the height `h+1` to `h`: a violated element, a leader, a late origin. -/
def StD (h : ℕ) : Type := El (side M h) ⊕ El (side M h) ⊕ (g.p h).Q
instance (h : ℕ) : Fintype (StD g h) := by unfold StD; infer_instance

/-- the data: a step with a violated element, a leader or a late origin; a failed label; a box. -/
def Dat : Type := (Σ h : Fin g.N, StD g h) ⊕ NewLeanP5.A0Var M ⊕ Fin 2
instance : Fintype (Dat g) := by unfold Dat; infer_instance

/-- the data of a structure. -/
def datS (s : Str g.p) : Finset (Dat g) := univ.filter fun d => match d with
  | Sum.inl ⟨h, Sum.inl e⟩ => e ∈ (s.t h).1
  | Sum.inl ⟨h, Sum.inr (Sum.inl e)⟩ => e ∈ (s.t h).2.1
  | Sum.inl ⟨h, Sum.inr (Sum.inr q)⟩ => q ∈ (s.t h).2.2
  | Sum.inr (Sum.inl u) => u ∈ s.fl
  | Sum.inr (Sum.inr i) => i ∈ s.mks

/-- one step of a footprint, from the sites `S` of the height `h+1`: the sites of the cubes within 11 layers of the cubes that meet `S`. -/
def ftUp (h : ℕ) (S : Finset (Si (side M (h + 1)))) : Finset (Si (side M h)) :=
  (univ.filter fun x : Si (side M (h + 1)) => (g.p h).pav x ∈ ((g.p h).geo (∅ : Finset (Si (side M (h + 1))))).dil 11 (S.image (g.p h).pav)).image (bl (n := side M h))

/-- the footprint of a datum on the lattice of height `h`: at the step where it is born `dil 11` or `dil 2` of the cubes that it touches, below that `ftUp`; nothing above. A failed label has no footprint of this kind. -/
def ft (d : Dat g) : (n : ℕ) → (h : ℕ) → Finset (Si (side M h))
  | 0, h => match d with
    | Sum.inr (Sum.inr i) => g.bx i h
    | _ => ∅
  | n + 1, h => ftUp g h (ft d n (h + 1)) ∪ (match d with
    | Sum.inl ⟨b, t⟩ => if e : (b : ℕ) = h then
        (univ.filter fun x : Si (side M (h + 1)) => (g.p h).pav x ∈ (match (show El (side M h) ⊕ El (side M h) ⊕ (g.p h).Q from (e ▸ t : StD g h)) with
          | Sum.inl e' => ((g.p h).geo (∅ : Finset (Si (side M (h + 1))))).dil 11 ((ste e').image (g.p h).pav)
          | Sum.inr (Sum.inl e') => ((g.p h).geo (∅ : Finset (Si (side M (h + 1))))).dil 2 ((ste e').image (g.p h).pav)
          | Sum.inr (Sum.inr q) => ((g.p h).geo (∅ : Finset (Si (side M (h + 1))))).dil 2 {q})).image (bl (n := side M h)) else ∅
    | _ => ∅)

/-- the footprint on the unit lattice, enlarged by `ρw`; for a failed label the cubes within `ρf` of it. -/
def footD (d : Dat g) : Finset (Si M) := enl (ft g d g.N 0 ∪ (match d with
  | Sum.inr (Sum.inl u) => enl {NewLeanP5.own u} g.ρf
  | _ => ∅)) g.ρw

/-- **the data determine the structure, and the regions are the unions of the footprints.** A component is a connected set of data for the relation «footprints at distance `≤ r`»; every footprint is connected in steps of length `≤ r`. -/
def DatLaw : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ),
  (∀ s s' : Str g.p, s.Valid g.N g.bx → s'.Valid g.N g.bx → datS g s = datS g s' → s = s') ∧
  (∀ s : Str g.p, s.Valid g.N g.bx → (∀ h, h ≤ g.N → s.R g.N g.bx h = (datS g s).biUnion fun d => ft g d (g.N - h) h) ∧ s.WW g = (datS g s).biUnion (footD g)) ∧
  (∀ d, (footD g d).Nonempty ∧ ∀ z ∈ footD g d, ∀ y ∈ footD g d, Relation.ReflTransGen (fun u v => u ∈ footD g d ∧ v ∈ footD g d ∧ NewLeanP5.dT u v ≤ g.r) z y) ∧
  ∀ s : Str g.p, IsComp g s → ConnB (fun d d' => ∃ z ∈ footD g d, ∃ y ∈ footD g d', NewLeanP5.dT z y ≤ g.r) (datS g s)

end

end PaperLean
