import PaperNGSkel4
import PaperNGLthree
import PaperNGCore
import PaperNGSev

/-!
# The main theorem: a continuum limit that is not empty and not Gaussian

`mainThmNG` : from the two printed inputs, `LitScalar` (Bałaban 1982) and `LitGauge` (Bałaban, Imbrie, Jaffe 1985), and nothing else, the goal
`GoalNG` (PaperNGs): for all small `δ₀` and all large `ℓ` there is a counterterm for which a continuum limit exists, and every continuum limit
is reflection positive, has a mass gap, is not empty and is not Gaussian. `mainThmNT_of_NG` : it contains the earlier theorem `GoalNT`.
-/

set_option autoImplicit false

namespace PaperLean

/-- **the main theorem**: the continuum limit exists, is reflection positive, has a mass gap, is not empty and is not Gaussian. -/
theorem mainThmNG [LamR] (hS : LitScalar) (hG : LitGauge) : GoalNG :=
  goalNG_skel4 NGana.l3T NGana.l5T NGloc.coreOf NGloc.l7T hS hG

/-- the earlier form is contained in it. -/
theorem mainThmNT_of_NG [LamR] (hS : LitScalar) (hG : LitGauge) : GoalNT := goalNT_of_goalNG (mainThmNG hS hG)

end PaperLean

#print axioms PaperLean.mainThmNG
#print axioms PaperLean.mainThmNT_of_NG
