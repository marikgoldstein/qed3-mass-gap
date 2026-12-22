import ShipBase.B2
import RecB.GenPSBP4.G2bExactK2
import RecB.GenPSBP4.G5K2

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

set_option linter.deprecated false

noncomputable section

namespace RecB.GenPSBP4.G13K2

open Finset MeasureTheory

open scoped Classical

open RecB.GenPK80.GTiIface

open RecB.GenPK111

open RecB.GenPK111.MCE

open RecB.Def.K112StepZeroG

open RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP3.GGSkel (GGParams NumG)

section Frame

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK2 V n)

lemma reg_mem_piecesG (c : Fr.F.G.ConfigG) (i : Fin n) (hi : i ∈ c.1.1) :
    (Sum.inl (Sum.inl i) : Fr.F.G.PieceG) ∈ Fr.F.G.piecesG c := by
  unfold GasFrameG.piecesG GasFrame.pieces
  simp [hi]

lemma regOnce_iff {k : ℕ} (X : Fin k → Fr.PolyK2) : G4E.deg Fr.IX X = indN univ ↔ Fr.RegOnce X := by
  constructor
  · intro h i
    have hi := congrFun h i
    simp only [G4E.deg, indN, mem_univ, if_true] at hi
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hi
    refine ⟨j, ?_, ?_⟩
    · have : j ∈ univ.filter (fun j => i ∈ Fr.IX (X j)) := by rw [hj]; exact mem_singleton_self j
      exact (mem_filter.1 this).2
    · intro j' hj'
      have : j' ∈ univ.filter (fun j => i ∈ Fr.IX (X j)) := mem_filter.2 ⟨mem_univ _, hj'⟩
      rw [hj] at this
      exact mem_singleton.1 this
  · intro h
    funext i
    simp only [G4E.deg, indN, mem_univ, if_true]
    obtain ⟨j, hj, huniq⟩ := h i
    rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext j'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h' => huniq j' h', fun h' => h' ▸ hj⟩

end Frame

end RecB.GenPSBP4.G13K2

end
