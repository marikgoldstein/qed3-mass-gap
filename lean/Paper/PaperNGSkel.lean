import PaperNGlow

/-!
# The skeleton of the proof that the limit is not Gaussian

Every open piece of the lower layer as a hypothesis; the conclusion is the goal. Nothing else is missing: the check that the pieces of
PaperNGlow fit together and reach `GoalNG`.
-/

set_option autoImplicit false

namespace PaperLean

open NGloc in
/-- `GoalNG` from the two printed inputs and the twelve open pieces of `PaperNGlow`. -/
theorem goalNG_skel [LamR] (h1 : SchwarzLog) (h2 : BulkW) (h3 : CmpOf) (h4 : L3T) (h5 : L5T) (h6 : HEntT) (h7 : BoxTail) (h8 : BoxIBP) (h9 : CoreOf)
    (h10 : L7T) (h11 : C1y) (h12 : CoupleOf) (hS : LitScalar) (hG : LitGauge) : GoalNG :=
  goalNG_of_kapV (kapX0V_of expEx (h3 h1 h2 intSumU locThm convT formH thmCThm priceC) (h9 h4 h5 h6 formH convT h7 h8) h10
    (h12 h11 avgForm mdlMean avgShift)) hS hG

end PaperLean

#print axioms PaperLean.goalNG_skel
