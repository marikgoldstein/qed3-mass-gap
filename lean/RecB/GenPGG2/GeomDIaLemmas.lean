import ShipBase.B2
import RecB.GenPGG2.HoleTreeK2

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

open Finset

namespace RecB.GenPGG2.GeomDIaLemmas

open RecB.GenPSBP11.GGFrameK2

open RecB.GenPSBP3.GGSkel (GGParams)

open RecB.GenPGG2.MGGeomK2

open RecB.GenPGG2.HoleTreeK2

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

theorem tsuppG_sub_psuppG (Fr : GGFrameK2 V n) (ht : Fr.F.G.Hole → Finset V)
    (hsub : ∀ h : Fr.F.G.Hole, ht h ⊆ Fr.F.G.psuppG (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr h))))))
    (Q : Fr.F.G.PieceG) : tsuppG Fr ht Q ⊆ Fr.F.G.psuppG Q := by
  rcases Q with Q | Q
  · exact Finset.Subset.refl _
  · rcases Q with x | t | z | k | h
    · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
    · exact hsub h

theorem psuppG_nonempty_of_dIa (Fr : GGFrameK2 V n) (P : GGParams) (ht : Fr.F.G.Hole → Finset V)
    (h : GeomG_dIa Fr P ht) : ∀ Q : Fr.F.G.PieceG, (Fr.F.G.psuppG Q).Nonempty := by
  obtain ⟨hM, hP, -, -, hsub⟩ := h
  intro Q
  rcases Q with Q | Q
  · rcases Q with i | f | u | Y
    · exact hM.1 i
    · exact ((hP _ (by intro h; exact h)).1).mono (tsuppG_sub_psuppG Fr ht hsub _)
    · exact ((hP _ (by intro h; exact h)).1).mono (tsuppG_sub_psuppG Fr ht hsub _)
    · exact ((hP _ (by intro h; exact h)).1).mono (tsuppG_sub_psuppG Fr ht hsub _)
  · exact ((hP _ (by intro h; exact h)).1).mono (tsuppG_sub_psuppG Fr ht hsub _)

end RecB.GenPGG2.GeomDIaLemmas

end
