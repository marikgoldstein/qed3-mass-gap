import ShipBase.B2
import RecB.GenPK80.GB3v4
import RecB.GenPSBP11.GGFrameK2
import RecB.GenPSBP3.GGFrameK

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open Finset

open scoped Classical

namespace RecB.GenPSBP4.G5K2

open RecB.GenPK80.GTiIface RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2

open RecB.GenPSBP3.GGSkel (GGParams NumG)

open RecB.GenPSBP11.GGFrameK2

open RecB.GenP1663.BprimeT (treeSum)

section FrameK

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK2 V n)

lemma filter_isRegK2 (c : Fr.F.G.ConfigG) :
    (Fr.F.G.piecesG c).filter Fr.IsReg = c.1.1.image (fun i => (Sum.inl (Sum.inl i) : Fr.F.G.PieceG)) := by
  ext Q
  rcases Q with (i | x) | y
  · simp [GGFrameK2.IsReg, GasFrameG.piecesG, GasFrameG.newPieces, RecB.GenPK123.GB3.pieces_eq]
  · simp [GGFrameK2.IsReg]
  · simp [GGFrameK2.IsReg]

lemma prod_pieceWGK2 (r : Fin n → ℝ) (c : Fr.F.G.ConfigG) :
    ∏ Q ∈ Fr.F.G.piecesG c, Fr.pieceWG r Q = (∏ i ∈ c.1.1, r i) * ∏ Q ∈ Fr.nonReg c, Fr.wP Q := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Fr.F.G.piecesG c) Fr.IsReg, filter_isRegK2 Fr c,
    Finset.prod_image (fun i _ j _ h => by simpa using h)]
  congr 1
  refine Finset.prod_congr rfl (fun Q hQ => ?_)
  have hQ' : ¬ Fr.IsReg Q := (Finset.mem_filter.1 hQ).2
  rcases Q with (i | x) | y
  · exact absurd trivial hQ'
  · rfl
  · rfl

end FrameK

end RecB.GenPSBP4.G5K2

end
