import PaperRegF

/-!
# Pavings by large cubes, and the distances between the sets of a step

`PavM` : the metric properties of a paving of the lattice of height `h+1` into cubes of side about `ρ`. `PavEx` : such pavings exist when the side is large. `GeoDist` : outside the held set one is far from the places where nothing is known (the older removed set, the cubes of the violated elements), and the removed set of the
next height is surrounded by held sites of the next step.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M]

/-- cubes of side about `ρ`: sites at distance `≤ ρ` lie in equal or neighbouring cubes, sites in equal or neighbouring cubes have distance `≤ 2 (ρ + 25)`. -/
structure PavM {h : ℕ} (p : Paving M h κ) (ρ : ℕ) : Prop where
  far : ∀ x x', NewLeanP5.dT x x' ≤ ρ → p.pav x = p.pav x' ∨ p.nb (p.pav x) (p.pav x')
  near : ∀ x x', (p.pav x = p.pav x' ∨ p.nb (p.pav x) (p.pav x')) → NewLeanP5.dT x x' ≤ 2 * (ρ + 25)
  /-- a cube has at most 26 neighbours -/
  card : ∀ q, (univ.filter fun q' => q' = q ∨ p.nb q q').card ≤ 27

/-- **Pavings exist** (Section 5.1): the side of the lattice is a multiple of 25 and at least `ρ (ρ + 25)`, `ρ` a multiple of 25; every direction is divided into intervals of length `ρ` or `ρ + 25`. -/
def PavEx : Prop := ∀ (M h ρ κ : ℕ) [NeZero M], 25 ∣ M → 25 ∣ ρ → 0 < ρ → ρ * (ρ + 25) ≤ side M (h + 1) → 4 * (ρ + 25) ≤ side M (h + 1) → 2 * (ρ + 25) / 5 ^ (h + 1) + 2 ≤ κ → ∃ p : Paving M h κ, PavM p ρ

variable {g : Geom M κ}

/-- the cubes of the step that meet the older removed set or are touched by a violated element, with `j` layers of cubes, as sites. -/
def layA (σ : Fam g) (h j : ℕ) : Finset (Si (side M (h + 1))) :=
  let G := (g.p h).geo (RR σ (h + 1))
  univ.filter fun x => (g.p h).pav x ∈ G.dil j (G.AA ((Str.joinF σ).t h).1)

/-- the coarse sites at which nothing is known on the new field: under the cubes of `layA 1`. -/
def deepS (σ : Fam g) (h : ℕ) : Finset (Si (side M h)) := (layA σ h 1).image (bl (n := side M h))

/-- the sites of the outermost layer of cubes of the held set. -/
def outS (σ : Fam g) (h : ℕ) : Finset (Si (side M (h + 1))) :=
  let G := (g.p h).geo (RR σ (h + 1))
  univ.filter fun x => (g.p h).pav x ∈ G.outer (G.rem' ((Str.joinF σ).t h).1 ((Str.joinF σ).t h).2.1 ((Str.joinF σ).t h).2.2)

/-- **The distances (S1).** `rh h` : the side of the cubes of the lattice of height `h`. For a family of separated components and a step `h < N`: -/
def GeoDist : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (rh : ℕ → ℕ), (∀ h, h < g.N → PavM (g.p h) (rh (h + 1))) → (∀ h, rh h ≤ rh (h + 1)) → (∀ h, 25 ≤ rh h) → ∀ σ : Fam g, IsFam g σ → ∀ h, h < g.N →
  -- the removed set of the height `h` is the image of the held set, which is a union of blocks
  (RR σ h = (HO σ h).image (bl (n := side M h))) ∧ (∀ x x' : Si (side M (h + 1)), bl (n := side M h) x = bl (n := side M h) x' → (x ∈ HO σ h ↔ x' ∈ HO σ h)) ∧ RR σ (h + 1) ⊆ HO σ h ∧
  -- (a) a live site is far from the older removed set, from the cubes of the violated elements
  (∀ x, x ∉ HO σ h → (∀ z ∈ RR σ (h + 1), 11 * rh (h + 1) < NewLeanP5.dT x z) ∧ ∀ j, j ≤ 10 → ∀ z ∈ layA σ h j, (11 - j) * rh (h + 1) < NewLeanP5.dT x z) ∧
  -- (b) a coarse site that is not removed is far from the deep sites
  (∀ y, y ∉ RR σ h → ∀ z ∈ deepS σ h, rh h < NewLeanP5.dT y z) ∧
  -- (c) the balls around removed coarse sites are held in the next step
  (∀ i, h = i + 1 → ∀ y ∈ RR σ (i + 1), ∀ z, NewLeanP5.dT y z ≤ 10 * rh (i + 1) → z ∈ HO σ i) ∧
  -- (c') a held site within the distance `rh` of a live site lies in the two outermost layers and outside `layA 2`
  (∀ x ∈ HO σ h, ∀ z, z ∉ HO σ h → NewLeanP5.dT x z ≤ 2 * rh (h + 1) → x ∉ layA σ h 2) ∧
  -- (d) seen from the unit lattice the held sets of all steps lie under the removed set
  (∀ x ∈ HO σ h, up M (h + 1) x ∈ RR σ 0) ∧
  -- two different components are far from each other at every height
  ∀ c ∈ σ, ∀ c' ∈ σ, c ≠ c' → ∀ x ∈ HO {c} h, ∀ x' ∈ HO {c'} h, 5 ^ (h + 1) * (g.r - 1) ≤ NewLeanP5.dT x x'

/-- **the families of one component and of all**: held sets, removed sets and violated elements of a family are the unions of those of its components. -/
def FamUnion : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (σ : Fam g), IsFam g σ → (∀ h, h ≤ g.N → RR σ h = σ.biUnion fun c => RR {c} h) ∧
  ∀ h, h < g.N → HO σ h = (σ.biUnion fun c => HO {c} h) ∧ ((Str.joinF σ).t h).1 = (σ.biUnion fun c => (c.t h).1) ∧ (∀ j, layA σ h j = σ.biUnion fun c => layA {c} h j) ∧ deepS σ h = (σ.biUnion fun c => deepS {c} h) ∧ outS σ h = σ.biUnion fun c => outS {c} h

end

end PaperLean
