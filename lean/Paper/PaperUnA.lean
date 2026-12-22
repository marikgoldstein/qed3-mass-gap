import PaperUnSc
import PaperUnL2
import PaperUnG
import PaperEngProof

/-!
# `LitScalar` PROVED, and the floor of the unit lattice form

* `Unc.litScalar : LitScalar` : the first printed input, from `scTool` (maximum principle) and `scL2` (Armstrong's block decay).
* `LitG.floor : Floor` : from `fluc_floor` and `cur_Qb_sum` (PaperEngProof).
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace PaperLean

noncomputable section

/-- **[Ba1] Proposition 2.1 for `A = 0` on the torus**, proved. -/
theorem Unc.litScalar : LitScalar := Unc.litScalar_of Unc.scTool Unc.scL2

theorem LitG.floor : LitG.Floor := by
  refine ⟨1 / 279936000, by norm_num, ?_⟩
  intro M N i _ hi A B _ hAB hq ht
  have h1 := EnG.fluc_floor (n := side M i) B hq ht
  have h2 := EnG.cur_Qb_sum A (N - (i + 1)) (i + 1) rfl hi
  rw [hAB] at h2
  have h3 : ∑ b, ‖B b‖ ^ 2 ≤ 279936000 * ((1 / 5 : ℝ) ^ (N - (i + 1)) * ∑ p, ‖cur A p‖ ^ 2) := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  linarith

end

end PaperLean

#print axioms PaperLean.Unc.litScalar
#print axioms PaperLean.LitG.floor
