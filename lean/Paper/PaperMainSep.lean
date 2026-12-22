import PaperMainNG
import PaperRsix

/-!
# The main theorem: a continuum limit that differs from every free field at separated points

`kapX0V` : the lattice bound, proved: no open piece is left.
`mainThmSep` : from the two printed inputs, `LitScalar` (Bałaban 1982) and `LitGauge` (Bałaban, Imbrie, Jaffe 1985), and nothing else: for all small `δ₀`
and all large `ℓ` there is a counterterm for which a continuum limit exists, and every continuum limit is reflection positive, has a mass gap, is not
empty, and satisfies
* `R6.Kur` : along some test source the fourth cumulant of the smeared field strength exists and is positive;
* `R6.SepKur` : for some four test sources in four disjoint, consecutive time slabs the truncated four-point function is positive.
The second clause matters: without it a free field plus an independent noise at coinciding points would satisfy all clauses
(`R6.contact_ok`, `R6.contact_not_sep`). `goalNG_of_goalInt` : the theorem contains `GoalNG`.
-/

set_option autoImplicit false

namespace PaperLean

/-- **the lattice bound**: the fourth cumulant of the averaged curvature of a unit plaquette is at least `E₀² / Ct`, uniformly in the lattice spacing and the torus. -/
theorem kapX0V [LamR] : KapX0V :=
  NGloc.kapX0V_of expEx (NGloc.cmpOf NGloc.schwarzLog NGloc.bulkW intSumU locThm convT formH thmCThm priceC)
    (NGloc.coreOf NGana.l3T NGana.l5T NGloc.hEntT formH convT NGloc.boxTail NGloc.boxIBP) NGloc.l7T NGloc.coupleT

/-- **the main theorem**: the continuum limit exists, is reflection positive, has a mass gap, is not empty, and its truncated four-point function is
positive at some four separated places. -/
theorem mainThmSep [LamR] (hS : LitScalar) (hG : LitGauge) : R6.GoalInt := R6.goalInt_of_kapV kapX0V hS hG

/-- it contains `GoalNG`. -/
theorem goalNG_of_goalInt [LamR] (h : R6.GoalInt) : GoalNG :=
  R6.goalWith_mono (Q := fun _ Z => R6.Kur Z ∧ R6.SepKur Z) (Q' := fun _ => NonGauss) (fun _ _ h => R6.nonGauss_of_kur h.1) h

end PaperLean

#print axioms PaperLean.kapX0V
#print axioms PaperLean.mainThmSep
#print axioms PaperLean.goalNG_of_goalInt
