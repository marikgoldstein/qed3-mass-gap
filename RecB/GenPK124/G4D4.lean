import ShipBase.B2
import RecB.GenPK80.GTiSteps4

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset PolymerGas

open scoped Classical

namespace RecB.GenPK124.G4D

open RecB.GenPK80.GTiIface

section Num

theorem Smu_nonneg (μ : ℝ) : 0 ≤ Params.Smu μ := tsum_nonneg fun _ => (Real.exp_pos _).le

end Num

section Main

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GasFrame V n)

theorem mem_pieces_inl {I : Finset (Fin n)} {G : Finset Fr.Fac} {D : Finset V} {Y : Finset Fr.Core} {i : Fin n} :
    (Sum.inl i : Fr.Piece) ∈ Fr.pieces (I, G, D, Y) ↔ i ∈ I := by
  simp [GasFrame.pieces]

theorem mem_pieces_fac {I : Finset (Fin n)} {G : Finset Fr.Fac} {D : Finset V} {Y : Finset Fr.Core} {F : Fr.Fac} :
    (Sum.inr (Sum.inl F) : Fr.Piece) ∈ Fr.pieces (I, G, D, Y) ↔ F ∈ G := by
  simp [GasFrame.pieces]

theorem mem_pieces_def {I : Finset (Fin n)} {G : Finset Fr.Fac} {D : Finset V} {Y : Finset Fr.Core} {u : V} :
    (Sum.inr (Sum.inr (Sum.inl u)) : Fr.Piece) ∈ Fr.pieces (I, G, D, Y) ↔ u ∈ D := by
  simp [GasFrame.pieces]

theorem mem_pieces_core {I : Finset (Fin n)} {G : Finset Fr.Fac} {D : Finset V} {Y : Finset Fr.Core} {Z : Fr.Core} :
    (Sum.inr (Sum.inr (Sum.inr Z)) : Fr.Piece) ∈ Fr.pieces (I, G, D, Y) ↔ Z ∈ Y := by
  simp [GasFrame.pieces]

theorem pieces_inj : Function.Injective Fr.pieces := by
  rintro ⟨I, G, D, Y⟩ ⟨I', G', D', Y'⟩ h
  have h1 : I = I' := by
    ext i; rw [← mem_pieces_inl Fr (G := G) (D := D) (Y := Y), ← mem_pieces_inl Fr (G := G') (D := D') (Y := Y'), h]
  have h2 : G = G' := by
    ext F; rw [← mem_pieces_fac Fr (I := I) (D := D) (Y := Y), ← mem_pieces_fac Fr (I := I') (D := D') (Y := Y'), h]
  have h3 : D = D' := by
    ext u; rw [← mem_pieces_def Fr (I := I) (G := G) (Y := Y), ← mem_pieces_def Fr (I := I') (G := G') (Y := Y'), h]
  have h4 : Y = Y' := by
    ext Z; rw [← mem_pieces_core Fr (I := I) (G := G) (D := D), ← mem_pieces_core Fr (I := I') (G := G') (D := D'), h]
  rw [h1, h2, h3, h4]

theorem sum_le_sum_cover {ι κ : Type*} (s : Finset κ) (R : Finset ι) (mem : ι → κ → Prop)
    [∀ i k, Decidable (mem i k)] (f : κ → ℝ) (hf : ∀ k ∈ s, 0 ≤ f k) (hcov : ∀ k ∈ s, ∃ i ∈ R, mem i k) :
    ∑ k ∈ s, f k ≤ ∑ i ∈ R, ∑ k ∈ s.filter (mem i), f k := by
  have : ∀ i ∈ R, ∑ k ∈ s.filter (mem i), f k = ∑ k ∈ s, if mem i k then f k else 0 :=
    fun i _ => sum_filter _ _
  rw [sum_congr rfl this, sum_comm]
  apply sum_le_sum
  intro k hk
  obtain ⟨i, hi, hm⟩ := hcov k hk
  have hnn : ∀ j ∈ R, 0 ≤ (if mem j k then f k else 0) := fun j _ => by
    split_ifs
    · exact hf k hk
    · exact le_refl 0
  calc f k = (if mem i k then f k else 0) := by rw [if_pos hm]
    _ ≤ ∑ j ∈ R, (if mem j k then f k else 0) := single_le_sum hnn hi

end Main

end RecB.GenPK124.G4D

end
