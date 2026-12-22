import ShipBase.B2
import RecB.GenPK111.G405Gen3
import RecB.GenPK80.GTiSteps4

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

set_option linter.deprecated false

noncomputable section

namespace RecB.GenPK111.G405M

open Finset MeasureTheory

open scoped Classical

open RecB.GenPK80.GTiIface

open RecB.GenPK111.G405

lemma setDist_le_of_mem {V : Type} [Fintype V] [DecidableEq V] (d : V → V → ℕ) {A B : Finset V} {x y : V}
    (hx : x ∈ A) (hy : y ∈ B) : setDist d A B ≤ d x y := by
  unfold setDist
  have hp : (x, y) ∈ A ×ˢ B := Finset.mem_product.2 ⟨hx, hy⟩
  have h : (A ×ˢ B).Nonempty := ⟨(x, y), hp⟩
  rw [dif_pos h]
  exact Finset.inf'_le (fun p : V × V => d p.1 p.2) hp

section Frame

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GasFrame V n)

def cfgOf (s : Finset Fr.Piece) : Fr.Config :=
  (univ.filter (fun i => (Sum.inl i : Fr.Piece) ∈ s),
   univ.filter (fun F => (Sum.inr (Sum.inl F) : Fr.Piece) ∈ s),
   univ.filter (fun u => (Sum.inr (Sum.inr (Sum.inl u)) : Fr.Piece) ∈ s),
   univ.filter (fun Y => (Sum.inr (Sum.inr (Sum.inr Y)) : Fr.Piece) ∈ s))

lemma mem_cfgOf_1 {s : Finset Fr.Piece} {i : Fin n} : i ∈ ((cfgOf Fr) s).1 ↔ Sum.inl i ∈ s := by
  simp [cfgOf]

lemma mem_cfgOf_2 {s : Finset Fr.Piece} {F : Fr.Fac} : F ∈ ((cfgOf Fr) s).2.1 ↔ Sum.inr (Sum.inl F) ∈ s := by
  simp [cfgOf]

lemma mem_cfgOf_3 {s : Finset Fr.Piece} {u : V} : u ∈ ((cfgOf Fr) s).2.2.1 ↔ Sum.inr (Sum.inr (Sum.inl u)) ∈ s := by
  simp [cfgOf]

lemma mem_cfgOf_4 {s : Finset Fr.Piece} {Y : Fr.Core} :
    Y ∈ ((cfgOf Fr) s).2.2.2 ↔ Sum.inr (Sum.inr (Sum.inr Y)) ∈ s := by
  simp [cfgOf]

lemma mem_pieces_1 {c : Fr.Config} {i : Fin n} : (Sum.inl i : Fr.Piece) ∈ Fr.pieces c ↔ i ∈ c.1 := by
  simp [GasFrame.pieces]

lemma mem_pieces_2 {c : Fr.Config} {F : Fr.Fac} : (Sum.inr (Sum.inl F) : Fr.Piece) ∈ Fr.pieces c ↔ F ∈ c.2.1 := by
  simp [GasFrame.pieces]

lemma mem_pieces_3 {c : Fr.Config} {u : V} :
    (Sum.inr (Sum.inr (Sum.inl u)) : Fr.Piece) ∈ Fr.pieces c ↔ u ∈ c.2.2.1 := by
  simp [GasFrame.pieces]

lemma mem_pieces_4 {c : Fr.Config} {Y : Fr.Core} :
    (Sum.inr (Sum.inr (Sum.inr Y)) : Fr.Piece) ∈ Fr.pieces c ↔ Y ∈ c.2.2.2 := by
  simp [GasFrame.pieces]

lemma pieces_cfgOf (s : Finset Fr.Piece) : Fr.pieces ((cfgOf Fr) s) = s := by
  ext P
  rcases P with i | F | u | Y
  · rw [mem_pieces_1, mem_cfgOf_1]
  · rw [mem_pieces_2, mem_cfgOf_2]
  · rw [mem_pieces_3, mem_cfgOf_3]
  · rw [mem_pieces_4, mem_cfgOf_4]

lemma cfgOf_pieces (c : Fr.Config) : (cfgOf Fr) (Fr.pieces c) = c := by
  obtain ⟨I, G, D, Y⟩ := c
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ext i; rw [mem_cfgOf_1, mem_pieces_1]
  · ext F; rw [mem_cfgOf_2, mem_pieces_2]
  · ext u; rw [mem_cfgOf_3, mem_pieces_3]
  · ext y; rw [mem_cfgOf_4, mem_pieces_4]

lemma valid_mono {s s' : Finset Fr.Piece} (hs : s' ⊆ s) (h : Fr.Valid ((cfgOf Fr) s)) : Fr.Valid ((cfgOf Fr) s') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y₁ hY₁ Y₂ hY₂ hne
    exact h1 Y₁ ((mem_cfgOf_4 Fr).2 (hs ((mem_cfgOf_4 Fr).1 hY₁)))
      Y₂ ((mem_cfgOf_4 Fr).2 (hs ((mem_cfgOf_4 Fr).1 hY₂))) hne
  · intro F hF Y hY
    exact h2 F ((mem_cfgOf_2 Fr).2 (hs ((mem_cfgOf_2 Fr).1 hF))) Y ((mem_cfgOf_4 Fr).2 (hs ((mem_cfgOf_4 Fr).1 hY)))
  · intro u hu
    exact h3 ((mem_cfgOf_3 Fr).2 (hs ((mem_cfgOf_3 Fr).1 hu)))
  · rw [Finset.disjoint_left] at h4 ⊢
    intro u hu hu'
    apply h4 ((mem_cfgOf_3 Fr).2 (hs ((mem_cfgOf_3 Fr).1 hu)))
    simp only [mem_union, mem_biUnion] at hu' ⊢
    rcases hu' with ⟨F, hF, huF⟩ | ⟨Y, hY, huY⟩
    · exact Or.inl ⟨F, (mem_cfgOf_2 Fr).2 (hs ((mem_cfgOf_2 Fr).1 hF)), huF⟩
    · exact Or.inr ⟨Y, (mem_cfgOf_4 Fr).2 (hs ((mem_cfgOf_4 Fr).1 hY)), huY⟩

end Frame

end RecB.GenPK111.G405M

end
