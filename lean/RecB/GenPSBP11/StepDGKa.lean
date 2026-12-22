import ShipBase.B2
import RecB.GenPSBP11.GGFrameK2
import RecB.GenPSBP7.StepDAbs

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPSBP11.StepDGKa

open RecB.GenPK80.GTiIface RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2 RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP7.StepDAbs

open RecB.GenPSBP3.GGSkel (GGParams NumG)

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

section Pieces

variable (G : GasFrameG V n)

lemma mem_piecesG_inl (c : G.ConfigG) (P : G.base.Piece) :
    (Sum.inl P : G.PieceG) ∈ G.piecesG c ↔ P ∈ G.base.pieces c.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_carr (c : G.ConfigG) (Y : G.Carr) :
    (Sum.inr (Sum.inl Y) : G.PieceG) ∈ G.piecesG c ↔ Y ∈ c.2.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_tail (c : G.ConfigG) (T : G.Tail) :
    (Sum.inr (Sum.inr (Sum.inl T)) : G.PieceG) ∈ G.piecesG c ↔ T ∈ c.2.2.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_lin (c : G.ConfigG) (z : V) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) : G.PieceG) ∈ G.piecesG c ↔ z ∈ c.2.2.2.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_comp (c : G.ConfigG) (K : G.Comp) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl K)))) : G.PieceG) ∈ G.piecesG c ↔ K ∈ c.2.2.2.2.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_hole (c : G.ConfigG) (H : G.Hole) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr H)))) : G.PieceG) ∈ G.piecesG c ↔ H ∈ c.2.2.2.2.2 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

theorem piecesG_inj : Function.Injective G.piecesG := by
  rintro ⟨c1, cY, cT, cZ, cK, cH⟩ ⟨c1', cY', cT', cZ', cK', cH'⟩ h
  have h1 : c1 = c1' := by
    apply RecB.GenPK124.G4D.pieces_inj G.base
    ext P
    rw [← mem_piecesG_inl G (c1, cY, cT, cZ, cK, cH) P, ← mem_piecesG_inl G (c1', cY', cT', cZ', cK', cH') P, h]
  have h2 : cY = cY' := by
    ext Y
    rw [← mem_piecesG_carr G (c1, cY, cT, cZ, cK, cH) Y, ← mem_piecesG_carr G (c1', cY', cT', cZ', cK', cH') Y, h]
  have h3 : cT = cT' := by
    ext T
    rw [← mem_piecesG_tail G (c1, cY, cT, cZ, cK, cH) T, ← mem_piecesG_tail G (c1', cY', cT', cZ', cK', cH') T, h]
  have h4 : cZ = cZ' := by
    ext z
    rw [← mem_piecesG_lin G (c1, cY, cT, cZ, cK, cH) z, ← mem_piecesG_lin G (c1', cY', cT', cZ', cK', cH') z, h]
  have h5 : cK = cK' := by
    ext K
    rw [← mem_piecesG_comp G (c1, cY, cT, cZ, cK, cH) K, ← mem_piecesG_comp G (c1', cY', cT', cZ', cK', cH') K, h]
  have h6 : cH = cH' := by
    ext H
    rw [← mem_piecesG_hole G (c1, cY, cT, cZ, cK, cH) H, ← mem_piecesG_hole G (c1', cY', cT', cZ', cK', cH') H, h]
  rw [h1, h2, h3, h4, h5, h6]

end Pieces

lemma hsymK (Fr : GGFrameK2 V n) : ∀ A B : Finset V, setDist Fr.F.G.base.d A B = setDist Fr.F.G.base.d B A :=
  fun A B => Fr.F.G.base.setDist_comm A B

end RecB.GenPSBP11.StepDGKa

end
