import PaperRegSum
import PaperHeldUse
import PaperAsm
import PaperPriceProof
import PaperThmC0Proof
import PaperLastA
import PaperKepIntProof
import PaperVacZProof
import PaperInterProof
import PaperFarProof
import PaperExpExProof
import PaperGoodProof
import PaperFlowProof
import PaperPtProof
import PaperFormProof
import PaperObsProof
import PaperConvProof

/-!
# The main theorem of the paper

`mainThm` : from the two printed inputs of the literature (`LitScalar`, `LitGauge`) the statement `Higgs3dCurv.GoalStatement`.
-/

namespace PaperLean

/-- the pointwise bound of the region factors. -/
theorem ptThm [LamR] : PtBd := ptBd enThm interBd farTot formH locThm

/-- Theorem C, before the sum over the shapes. -/
theorem thmCThm [LamR] : ThmC0 := thmC0 ptThm kepInt formH

/-- the integral of the model is the sum of the integrals of the families of components. -/
theorem intThm [LamR] : IntSum := intSumR sumStrAll oneStrAll heldRd regThm startF convT

/-- **the main theorem.** -/
theorem mainThm [LamR] (hS : LitScalar) (hG : LitGauge) : Higgs3dCurv.GoalStatement :=
  massGap hS hG flowHF goodEx obsLaw expEx locThm intThm convT formH thmCThm priceC

end PaperLean

#print axioms PaperLean.ptThm
#print axioms PaperLean.thmCThm
#print axioms PaperLean.intThm
#print axioms PaperLean.mainThm
