import ShipMain

/-!
# Lemma 8.3 of the paper (determinants that see several regions): the statement

`V` : the labels, with a distance `d`; `Rg i` : the regions `c_i`; `M z = M0 + ∑ z_i E_i`.
-/

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators

namespace PaperLean

noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- a distance on the labels (two labels may have distance 0: labels at the same cube). -/
structure LabelDist (V : Type) where
  d : V → V → ℝ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

/-- the distance of a label from a region: the infimum of the distances from its labels. -/
def LabelDist.toSet (D : LabelDist V) (x : V) (c : Finset V) : ℝ := ⨅ p : c, D.d x p

/-- the length of a closed path, given as the list of its points: the steps between neighbours and the step back. -/
def LabelDist.closedLen (D : LabelDist V) : List V → ℝ
  | [] => 0
  | x :: l => ((x :: l).zipWith D.d (l ++ [x])).sum

/-- `t(J)`: the length of the shortest closed path through all regions of `J`. -/
def LabelDist.tour (D : LabelDist V) (Rg : I → Finset V) (J : Finset I) : ℝ :=
  sInf {t | ∃ l : List V, (∀ i ∈ J, ∃ x ∈ l, x ∈ Rg i) ∧ D.closedLen l = t}

/-- the matrix `M(z)`. -/
def matZ (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (z : I → ℝ) : Matrix V V ℝ := M0 + ∑ i, z i • E i

/-- `Δ_J`, the mixed difference of `log det` over the presence of the regions of `J`. -/
def DeltaJ (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (J : Finset I) : ℝ :=
  ∑ K ∈ J.powerset, (-1) ^ (J \ K).card * Real.log (matZ M0 E (fun i => if i ∈ K then 1 else 0)).det

/-- **Lemma 8.3**, as a statement. `C₁` depends on `c`, `C`, `κ₁` and the sum `S` of `exp(-κ₁ d/4)` over a row only. -/
def Lemma63 : Prop :=
  ∀ {c C κ₁ S : ℝ}, 0 < c → 0 ≤ C → 0 < κ₁ → 0 ≤ S → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] (D : LabelDist V) (Rg : I → Finset V)
      (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (d₀ : ℝ),
      (∀ x, ∑ y, Real.exp (-(κ₁ / 4) * D.d x y) ≤ S) →
      (∀ i, (Rg i).Nonempty) → (∀ i j, i ≠ j → Disjoint (Rg i) (Rg j)) → 0 ≤ d₀ →
      (∀ i j, i ≠ j → ∀ x ∈ Rg i, ∀ y ∈ Rg j, d₀ ≤ D.d x y) →
      (∀ z : I → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → (matZ M0 E z).IsSymm ∧ ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (matZ M0 E z *ᵥ v)) →
      (∀ z : I → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → ∀ x y, |(matZ M0 E z)⁻¹ x y| ≤ 2 / c * Real.exp (-κ₁ * D.d x y)) →
      (∀ i x y, |E i x y| ≤ C * Real.exp (-κ₁ * (D.d x y + D.toSet x (Rg i) + D.toSet y (Rg i)))) →
      ∀ (i : I) (k : ℕ), 2 ≤ k →
        ∑ J : Finset I with i ∈ J ∧ J.card = k, Real.exp (κ₁ / 2 * D.tour Rg J) * |DeltaJ M0 E J| ≤
          (Rg i).card * C₁ ^ k * Real.exp (-(κ₁ / 4) * d₀ * ((k : ℝ) - 1))

end

end PaperLean
