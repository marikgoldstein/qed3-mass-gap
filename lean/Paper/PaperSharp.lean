import PaperRthree
import PaperRgas

/-!
# The sharper form of the main theorem without the clauses on the four-point function

`mainThmSharp` : from the two printed inputs of the literature the statement `R3.GoalSharp`: as `GoalNT`, but the numbers `j`, `m`, `C₁` depend on `δ₀` (and on the ratio of the couplings) only, `|δm| ≤ C₁ e^(-2ℓ) 5⁻ᴺ`, and for EVERY family of infinite volume limits every subsequence has a convergent subsequence, and every limit is invariant under all translations, continuous in time, reflection positive, has the mass gap `m/δ₀`, a finite mass, and is not empty.
What the statements do not say is proved in `PaperRthree` (`R3.goalNT_any_mass`, `R3.goalNT_two_limits`, `R3.gaussian_ok`), what Theorem A says as a statement in `PaperRgas` (`R3.theoremA_iff_rate`).
-/

namespace PaperLean

/-- **the sharper form of `GoalNT`**, the main theorem without the clauses on the four-point function. -/
theorem mainThmSharp [LamR] (hS : LitScalar) (hG : LitGauge) : R3.GoalSharp := R3.goalNT_sharp hS hG

/-- it contains `GoalNT`. -/
theorem mainThmNT_of_sharp [LamR] (hS : LitScalar) (hG : LitGauge) : GoalNT := R3.goalNT_of_sharp (mainThmSharp hS hG)

end PaperLean

#print axioms PaperLean.mainThmSharp
#print axioms PaperLean.mainThmNT_of_sharp
