import PaperMainSep
import PaperUnA
import PaperUnE
import PaperUnW
import PaperUnD
import PaperUnCo
import PaperUnCx
import HxG
import HxP
import HxL

/-!
# The main theorem without hypotheses

The two printed inputs of `mainThmSep` are proved:
* `Unc.litScalar : LitScalar` ([Ba1] Proposition 2.1 at `A = 0` on the torus): `Unc.scL2`, the `L²` decay, from `Balaban.Green.oneScale_blockDecay` (S. Armstrong, balaban-lean, Apache-2.0), and
  `Unc.scTool`, an interior estimate of the value and the gradient by the maximum principle, uniform in the lattice spacing and in the mass;
* `LitG.litGauge : LitGauge` ([BIJ85] (7.2.2), (7.2.3) with (4.3.1), (4.3.3), (4.4.1), (4.4.2)): the gauge minimisers `H` and the unit lattice kernels `C`. Coercivity `LitG.coerOf`; the decay of `H` from the decay of
  two scalar operators (`LitG.wEn`) and of three matrices on the unit lattice (`combesThomas`); the pointwise bounds from `Unc.scTool`; `C` from the floor of its form on the fluctuation space.

`mainThmU` has no hypotheses.
-/

set_option autoImplicit false

namespace PaperLean

theorem LitG.hExOf : LitG.HExOf := LitG.hExOf_of LitG.l2D LitG.ptw LitG.lan

/-- **the second printed input, proved.** -/
theorem LitG.litGauge : LitGauge :=
  LitG.litGauge_pieces Unc.scTool LitG.El.qbF LitG.El.poiM LitG.El.poiT LitG.wEn LitG.El.bub0 LitG.El.bub1 LitG.floor LitG.yDecOf LitG.tentDOf LitG.coerOf LitG.hExOf LitG.cExOf

/-- **the main theorem, without hypotheses**: the continuum limit exists; every continuum limit is reflection positive, has a mass gap, is not empty, and its truncated four-point function does not vanish, also at separated points. -/
theorem mainThmU [LamR] : R6.GoalInt := mainThmSep Unc.litScalar LitG.litGauge

/-- the earlier forms of the main theorem, without hypotheses. -/
theorem mainThmU_NG [LamR] : GoalNG := mainThmNG Unc.litScalar LitG.litGauge
theorem mainThmU_goal [LamR] : Higgs3dCurv.GoalStatement := mainThm Unc.litScalar LitG.litGauge

end PaperLean

#print axioms PaperLean.Unc.litScalar
#print axioms PaperLean.LitG.litGauge
#print axioms PaperLean.mainThmU
#print axioms PaperLean.mainThmU_NG
#print axioms PaperLean.mainThmU_goal
