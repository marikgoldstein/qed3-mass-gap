import GGAP.Goal.LamR
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The ratio of the two couplings: `λ = κ e²`, `κ = lamR`

`lamR` is the parameter of the class `LamR` (`GGAP/Goal/LamR.lean`): a fixed positive number. In the length unit in which the bare mass of the vector field is 1, the square of the bare mass of the scalar field is `8 κ`.
* `lamLo = min 1 (8 κ)` stands in front of the lower bounds of the energy of the model (Lemmas 9.1 and 9.2 in `PaperEner`, `PaperEnerProof` are stated for the potential `e²/8`; `EwP.En_le` in `PaperEnlProof` brings in the factor);
* `lamHi = max 1 (8 κ)` stands in front of the fields in the condition `MinC.c₀_lam` of Lemma 6.3, from which the later files take their conditions, and in the choice of the number `cR` (`regTopR` in `PaperLawProof`).
For `κ = 1/8` both are 1. (In the comments of many other files the letter `κ` stands for a height, a number of steps; the ratio is called `lamR` there, except in `PaperRten` and in `GGAP/Goal/`.) The ratio is fixed throughout: where a comment says that a number depends on `δ₀` only, or is absolute, this is for a fixed ratio. The last part teaches the tactic `positivity` that the three numbers are positive.
-/

set_option autoImplicit false

noncomputable section

theorem lamR_pos [LamR] : 0 < lamR := LamR.pos

/-- `min 1 (8 κ)`. -/
def lamLo [LamR] : ℝ := min 1 (8 * lamR)
/-- `max 1 (8 κ)`. -/
def lamHi [LamR] : ℝ := max 1 (8 * lamR)

theorem lamLo_pos [LamR] : 0 < lamLo := lt_min one_pos (mul_pos (by norm_num) lamR_pos)
theorem lamLo_le_one [LamR] : lamLo ≤ 1 := min_le_left _ _
theorem lamLo_le [LamR] : lamLo ≤ 8 * lamR := min_le_right _ _
theorem one_le_lamHi [LamR] : 1 ≤ lamHi := le_max_left _ _
theorem le_lamHi [LamR] : 8 * lamR ≤ lamHi := le_max_right _ _
theorem lamHi_pos [LamR] : 0 < lamHi := one_pos.trans_le one_le_lamHi
theorem lamR_le_lamHi [LamR] : lamR ≤ lamHi := by have := le_lamHi; have := lamR_pos; linarith

end

namespace Mathlib.Meta.Positivity

open Lean Meta Qq

/-- Extension for the tactic `positivity`: the ratio is positive. -/
@[positivity LamR.lamR]
def evalLamR : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@LamR.lamR $i) =>
    assertInstancesCommute
    pure (.positive q(@lamR_pos $i))
  | _, _, _ => throwError "not LamR.lamR"

/-- Extension for the tactic `positivity`: `min 1 (8 κ)` is positive. -/
@[positivity lamLo]
def evalLamLo : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@lamLo $i) =>
    assertInstancesCommute
    pure (.positive q(@lamLo_pos $i))
  | _, _, _ => throwError "not lamLo"

/-- Extension for the tactic `positivity`: `max 1 (8 κ)` is positive. -/
@[positivity lamHi]
def evalLamHi : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@lamHi $i) =>
    assertInstancesCommute
    pure (.positive q(@lamHi_pos $i))
  | _, _, _ => throwError "not lamHi"

end Mathlib.Meta.Positivity
