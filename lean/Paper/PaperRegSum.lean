import PaperRegAllG
import PaperLawProof
import PaperDensProof
import PaperHolProof
import PaperNearProof
import PaperStepC1Proof
import PaperStepC3Proof

/-!
# The regional part: all statements together (names that do not clash with `PaperRegAllF`)
-/

namespace PaperLean

/-- the densities of a step. -/
theorem densThm [LamR] : DensReg := densReg_two formFl shiftBd gradBd holSide nearCmp

/-- **the induction statement holds at all heights** (`1 ≤ g.N`). -/
theorem regThm [LamR] : RegAllN := regAllN (stepC0 shiftBd densThm) (stepC1 densThm) stepC3

end PaperLean

#print axioms PaperLean.densThm
#print axioms PaperLean.regThm
