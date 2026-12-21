import PaperS5
import PaperTrunc

/-!
# Sums over the shapes of the components (paper, 9.7 and 10.2), abstract part

A component is a set of data (violated elements, leaders, late origins, failed labels, boxes) that is connected by the relation «the regions of the two data are near each other». The weight of a component is at most the product of the weights of its data. `ClusterSum` : the sum over all connected sets that contain a given datum, under the usual smallness
condition. `ShapeSum` : the form in which it is used, the sum over all connected sets whose region contains a given cube, with the exponential of the volume and of the length of a connecting graph.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- a finite set is connected for a relation. -/
def ConnB {D : Type} (lk : D → D → Prop) (X : Finset D) : Prop := X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (fun u v => u ∈ X ∧ v ∈ X ∧ lk u v) x y

/-- **The sum over connected sets.** `v x ≥ 0` : the size of the datum `x`; if for every `x` the sum of `a y exp(v y)` over the `y` that are linked with `x` is at most `v x`, then the sum of the products `∏ a` over the connected sets that contain `x` is at most `a x exp(v x)`. -/
def ClusterSum : Prop := ∀ (D : Type) [Fintype D] (lk : D → D → Prop) (a v : D → ℝ), (∀ x y, lk x y → lk y x) → (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ v x) → (∀ x, ∑ y ∈ univ.filter (fun y => lk x y), a y * Real.exp (v y) ≤ v x) →
  ∀ x, ∑ X ∈ (univ : Finset (Finset D)).filter (fun X => x ∈ X ∧ ConnB lk X), ∏ y ∈ X, a y ≤ a x * Real.exp (v x)

variable {R : ℕ} [NeZero R]

/-- **The sum over shapes.** Data with regions `foot x` (sets of unit cubes, each connected in steps of length `≤ r`), enlarged regions `sup x ⊇ foot x`, linked when their regions are at distance `≤ r`. If for every cube `z` the sum over the data with `z ∈ sup x` of
    `a x exp((K + 1) |sup x| (r + 1))` is at most `ε / (2 r + 3)³`, `ε ≤ 1`, then the sum over all connected sets `X` of data whose enlarged regions contain `z` of `∏ a * exp(K (|S| + len))`, `S` the union of the enlarged regions, `len` the length of a graph for `S`, is at most `2 ε`; and the graph exists. -/
def ShapeSum : Prop := ∀ (R : ℕ) [NeZero R] (D : Type) [Fintype D] (foot sup : D → Finset (NewLeanP5.Cube R)) (a : D → ℝ) (r : ℕ) (K ε : ℝ), (∀ x, (foot x).Nonempty) → (∀ x, foot x ⊆ sup x) → (∀ x, 0 ≤ a x) → 0 ≤ K → 1 ≤ r → 0 ≤ ε → ε ≤ 1 →
  (∀ x, ∀ z ∈ sup x, ∀ y ∈ sup x, Relation.ReflTransGen (fun u v => u ∈ sup x ∧ v ∈ sup x ∧ NewLeanP5.dT u v ≤ r) z y) →
  (∀ z, ∑ x ∈ univ.filter (fun x => z ∈ sup x), a x * Real.exp ((K + 1) * ((sup x).card : ℝ) * ((r : ℝ) + 1)) ≤ ε / (2 * (r : ℝ) + 3) ^ 3) →
    let lk : D → D → Prop := fun x y => ∃ z ∈ foot x, ∃ w ∈ foot y, NewLeanP5.dT z w ≤ r
    ∃ len : Finset D → ℕ, (∀ X, ConnB lk X → ∃ G : Finset (NewLeanP5.Cube R × NewLeanP5.Cube R), ∑ e ∈ G, NewLeanP5.dT e.1 e.2 ≤ len X ∧ ∀ z ∈ X.biUnion sup, ∀ y ∈ X.biUnion sup, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y) ∧
      ∀ z, ∑ X ∈ (univ : Finset (Finset D)).filter (fun X => ConnB lk X ∧ z ∈ X.biUnion sup), (∏ x ∈ X, a x) * Real.exp (K * (((X.biUnion sup).card : ℝ) + (len X : ℝ))) ≤ 2 * ε

end

end PaperLean
