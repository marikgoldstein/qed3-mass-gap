import ShipBase.B2
import RecB.GenPK80.GTiSteps4

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open Finset

open scoped Classical

namespace RecB.GenPK123.GB3

open RecB.GenPK80.GTiIface

open RecB.GenP1663.BprimeT (treeSum)

lemma treeTerm_mul {k : ℕ} (w w' : Fin k → Fin k → ℝ) (T : SimpleGraph (Fin k)) :
    treeTerm w T * treeTerm w' T = treeTerm (fun a b => w a b * w' a b) T := by
  unfold treeTerm
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma treeTerm_nonneg {k : ℕ} {w : Fin k → Fin k → ℝ} (h : ∀ a b, 0 ≤ w a b) (T : SimpleGraph (Fin k)) :
    0 ≤ treeTerm w T := by
  unfold treeTerm
  refine Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => ?_
  split_ifs
  · exact h a b
  · exact zero_le_one

lemma one_le_prod_of {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod₀ h

lemma one_le_treeTerm {k : ℕ} {w : Fin k → Fin k → ℝ} (h : ∀ a b, 1 ≤ w a b) (T : SimpleGraph (Fin k)) :
    1 ≤ treeTerm w T := by
  unfold treeTerm
  refine one_le_prod_of _ _ fun a _ => one_le_prod_of _ _ fun b _ => ?_
  split_ifs
  · exact h a b
  · exact le_refl 1

lemma treeSum_eq {k : ℕ} (w : Fin k → Fin k → ℝ) :
    treeSum w = ∑ T ∈ (univ.filter fun T : SimpleGraph (Fin k) => T.IsTree), treeTerm w T := rfl

section Comps

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GasFrame V n)

lemma pieces_eq (c : Fr.Config) :
    Fr.pieces c = c.1.disjSum (c.2.1.disjSum (c.2.2.1.disjSum c.2.2.2)) := by
  ext x
  rcases x with i | F | u | Y <;> simp [GasFrame.pieces]

end Comps

end RecB.GenPK123.GB3

end
