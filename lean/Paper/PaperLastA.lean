import PaperRegSum
import PaperStartFProof
import PaperLocProof
import PaperEnlProof

/-!
# The last part, statements put together: the local terms and the energy, without hypotheses
-/

namespace PaperLean

/-- the bounds of the local terms of the unit lattice. -/
theorem locThm [LamR] : LocHyp := locHyp regThm startF

/-- the energy pays for the regions and the labels. -/
theorem enThm [LamR] : EnLow := enLow startF locThm

end PaperLean

#print axioms PaperLean.locThm
#print axioms PaperLean.enThm
