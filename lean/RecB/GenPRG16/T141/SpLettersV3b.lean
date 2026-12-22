import ShipBase.B4
import RecB.Def.C17Fl9
import RecB.GenPGG2.HoleTreeK2
import RecB.GenPSBP11.StepDGKa

set_option autoImplicit false

set_option warn.classDefReducibility false

noncomputable section

namespace RecB.GenPK12.SpLettersV3b

open scoped Classical

open NewLeanP5 NewLeanGen HiggsIF HiggsBridge

section TorusMetric

theorem val_sub_cases {M : ℕ} [NeZero M] (x y : ZMod M) :
    (y.val ≤ x.val ∧ (x - y).val = x.val - y.val) ∨
    (x.val < y.val ∧ (x - y).val = M + x.val - y.val) := by
  have hx : x.val < M := x.val_lt
  have hy : y.val < M := y.val_lt
  have hd : (x - y).val < M := (x - y).val_lt
  have hadd : ((x - y).val + y.val) % M = x.val := by
    rw [← ZMod.val_add, sub_add_cancel]
  by_cases hle : (x - y).val + y.val < M
  · rw [Nat.mod_eq_of_lt hle] at hadd
    omega
  · have hge : M ≤ (x - y).val + y.val := Nat.le_of_not_lt hle
    have hlt2 : (x - y).val + y.val - M < M := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hadd
    omega

def cdCanon {M : ℕ} (x y : ZMod M) : ℕ := min (x - y).val (y - x).val

theorem cd_eq_cdCanon {M : ℕ} [NeZero M] (x y : ZMod M) : cd x y = cdCanon x y := by
  unfold cd cdCanon
  try unfold Nat.dist
  dsimp only

theorem cd_triangle {M : ℕ} [NeZero M] (x y z : ZMod M) : cd x z ≤ cd x y + cd y z := by
  rw [cd_eq_cdCanon x z, cd_eq_cdCanon x y, cd_eq_cdCanon y z]
  have hx : x.val < M := x.val_lt
  have hy : y.val < M := y.val_lt
  have hz : z.val < M := z.val_lt
  have h1 := val_sub_cases x y
  have h2 := val_sub_cases y x
  have h3 := val_sub_cases y z
  have h4 := val_sub_cases z y
  have h5 := val_sub_cases x z
  have h6 := val_sub_cases z x
  unfold cdCanon
  omega

end TorusMetric

end RecB.GenPK12.SpLettersV3b

end
