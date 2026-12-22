import PaperUncond
import PaperSharp
import PaperNtThmA
import PaperMainNT

/-!
# All main results without hypotheses

The results that were proved from the two printed inputs, with the inputs put in (`Unc.litScalar`, `LitG.litGauge`, see `PaperUncond`).
-/

set_option autoImplicit false

namespace PaperLean

/-- **Theorem A of the paper**, the gas expansion of the lattice model, without hypotheses. -/
theorem theoremAU [LamR] : TheoremA := theoremA Unc.litScalar LitG.litGauge

/-- the form with the clause «not empty», without hypotheses. -/
theorem mainThmU_NT [LamR] : GoalNT := mainThmNT Unc.litScalar LitG.litGauge

/-- the sharper form of `GoalNT` (constants of `delta0` and of the ratio only, every family of limits, all translations), without hypotheses. It has no clause on the four-point function. -/
theorem mainThmU_sharp [LamR] : R3.GoalSharp := mainThmSharp Unc.litScalar LitG.litGauge

end PaperLean

#print axioms PaperLean.theoremAU
#print axioms PaperLean.mainThmU_NT
#print axioms PaperLean.mainThmU_sharp
