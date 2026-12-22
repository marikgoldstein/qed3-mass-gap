import PaperCmp
import PaperStrcProof

/-!
# The components of the unit lattice, as a definition

`cmpK` : the structure `Comps` of Section 7 for the components of Lemma 5.1 (`CmpLaw` with an explicit witness): components are the connected valid structures; `W` is `𝒲`, `S` its enlargement by `sR`, `H` the labels over the removed and failed cubes; two components are separated if their sets `𝒲` are more than `r` apart; the spaces of the removed variables are given (`OmS`).
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M]

theorem cmp_finite (g : Geom M κ) : Finite {s : Str g.p // IsComp g s} := by
  have h : {s : Str g.p | IsComp g s}.Finite := (structBij M κ g).1.subset fun s hs => hs.1
  exact h.to_subtype

/-- **the components at unit scale.** -/
def cmpK (g : Geom M κ) (O : OmS g) (sR : ℕ) (hB : GeomB g sR) : Comps M where
  C := {s : Str g.p // IsComp g s}
  fC := @Fintype.ofFinite _ (cmp_finite g)
  W := fun c => c.1.WW g
  S := fun c => enl (c.1.WW g) sR
  H := fun c => ShipGas.lab (c.1.RN g.N g.bx g.ρf)
  mark := fun c => c.1.mks
  box := fun i => (g.bx i g.N).image (up M g.N)
  sep := fun c c' => FarS g.r (c.1.WW g) (c'.1.WW g)
  Om := fun c => O.Om c.1
  mO := fun c => O.mO c.1
  sO := fun c => O.sO c.1
  nO := fun c => O.nO c.1
  W_ne := fun c => c.2.2.1
  W_sub := fun c => SbP.sub_enl _ _
  H_sub := fun c u hu => by
    simp only [ShipGas.lab, mem_filter, mem_univ, true_and] at hu ⊢
    exact SbP.RN_WW c.1 hu
  box_ne := fun i => (g.bx_ne i).image _
  box_disj := fun i j h => hB.disj i j h
  box_sub := fun c i hi z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact SbP.mks_WW c.1 hi hx
  sep_symm := fun c c' h => SbP.farS_symm h
  sep_disj := fun c c' h => Finset.disjoint_left.2 fun z hz hz' => by
    have := h z hz z hz'
    rw [SbP.dT_self] at this
    exact absurd this (Nat.not_lt_zero _)
  share := fun c c' _ h => by
    simp only [FarS, not_forall, not_lt] at h
    obtain ⟨z, hz, y, hy, hzy⟩ := h
    intro hd
    have h1 : y ∈ enl (c.1.WW g) sR := (SbP.mem_enl _ _ _).2 ⟨z, hz, by rw [SbP.dT_comm]; exact hzy.trans hB.r_le⟩
    exact Finset.disjoint_left.mp hd h1 (SbP.sub_enl _ _ hy)

end

end PaperLean

#print axioms PaperLean.cmpK
