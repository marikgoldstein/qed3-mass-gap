import PaperIndG

/-!
# The induction statement at all heights, for at least one step

`RegAll` of `PaperIndF` contains the case of no step (`N = 0`), where nothing bounds the side `rh 0` from above and the statement at the top is false (prover L50). The last part uses at least one step.
-/

set_option autoImplicit false

namespace PaperLean

/-- **the induction statement at all heights**, for at least one step (replaces `RegAll`). -/
def RegAllN : Prop := RLem fun A K cR => fun {_ _} _ {g} P => 1 ≤ g.N → ∀ h, h ≤ g.N → P.RegInd A K cR h

end PaperLean
