import PaperNtV
import PaperNtLow
import PaperNtThmA

/-!
# The main theorem, with a continuum limit that is not empty

`mainThmNT` : from the two printed inputs of the literature (`LitScalar`, `LitGauge`) the statement `GoalNT`: for all small `δ₀` and all large `ℓ` there is a counterterm of the size `C 5⁻ᴺ` such that a continuum limit exists and every continuum limit is reflection positive, has the mass gap `m/δ₀`, and is not empty (`NonTriv`: for some finite sum `a` of exponentials of the smeared field strength at positive times `S(Θa·a) ≠ S(Θa) S(a)`).
`GoalNT` contains `Higgs3dCurv.GoalStatement` (`goal_of_goalNT`).
-/

namespace PaperLean

/-- **the main theorem with a limit that is not empty.** -/
theorem mainThmNT [LamR] (hS : LitScalar) (hG : LitGauge) : GoalNT := mainNT_of srcLow hS hG

/-- the statement of the first main theorem is a part of it. -/
theorem mainThm_again [LamR] (hS : LitScalar) (hG : LitGauge) : Higgs3dCurv.GoalStatement := goal_of_goalNT (mainThmNT hS hG)

end PaperLean

#print axioms PaperLean.mainThmNT
#print axioms PaperLean.mainThm_again
#print axioms PaperLean.theoremA
