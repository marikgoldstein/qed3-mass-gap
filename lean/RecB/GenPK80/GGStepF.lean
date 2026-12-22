import ShipBase.B2
import RecB.GenPK124.G4F

set_option autoImplicit false

noncomputable section

open Finset

open scoped Classical

namespace RecB.GenPK80.GGStepF

open RecB.GenPK80.GTiIface (setDist treeTerm)

section A

variable {V : Type} [Fintype V] [DecidableEq V]

theorem setDist_le_mem (d : V → V → ℕ) {A B : Finset V} {u w : V} (hu : u ∈ A) (hw : w ∈ B) :
    setDist d A B ≤ d u w := by
  have hp : (u, w) ∈ A ×ˢ B := mem_product.2 ⟨hu, hw⟩
  have hne : (A ×ˢ B).Nonempty := ⟨_, hp⟩
  unfold setDist
  rw [dif_pos hne]
  exact Finset.inf'_le (fun p : V × V => d p.1 p.2) hp

end A

end RecB.GenPK80.GGStepF

end
