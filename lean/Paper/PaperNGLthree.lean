import PaperNGTri
import PaperNGLfive
import PaperNGNear

/-!
# L3T

`l3T_of` with the local terms (`locThm`), the three families (`famT`) and the comparison near the plaquette (`nearT`).
-/

set_option autoImplicit false

namespace PaperLean.NGana

/-- **L3T.** -/
theorem l3T [LamR] : NGloc.L3T := l3T_of locThm famT nearT

end PaperLean.NGana

#print axioms PaperLean.NGana.l3T
