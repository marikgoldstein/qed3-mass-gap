import PaperNGSkel
import PaperNGCmp
import PaperNGBulk
import PaperNGBox
import PaperNGCpl

/-!
# The skeleton after the proofs of the comparison, the bulk statement, the calculus lemmas and the coupling

`goalNG_skel4` : the goal from the two printed inputs and the four pieces that are still open: `CoreOf`, `L3T`, `L5T`, `L7T`.
-/

set_option autoImplicit false

namespace PaperLean

open NGloc in
theorem goalNG_skel4 [LamR] (h4 : L3T) (h5 : L5T) (h9 : CoreOf) (h10 : L7T) (hS : LitScalar) (hG : LitGauge) : GoalNG :=
  goalNG_skel schwarzLog bulkW cmpOf h4 h5 hEntT boxTail boxIBP h9 h10 c1y coupleOf hS hG

end PaperLean

#print axioms PaperLean.goalNG_skel4
