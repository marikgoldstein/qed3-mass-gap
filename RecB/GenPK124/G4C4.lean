import ShipBase.B2
import RecB.GenPK124.G4D4

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset PolymerGas

open scoped Classical

namespace RecB.GenPK124.G4C

open RecB.GenPK80.GTiIface RecB.GenPK124.G4D

open RecB.GenP1663.BprimeT (treeSum)

section RTC

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GasFrame V n)

theorem sum_univ_ite_mem {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (f : α → ℝ) :
    ∑ w, (if w ∈ B then f w else 0) = ∑ w ∈ B, f w := by
  rw [← sum_filter]
  congr 1
  ext w
  simp

theorem treeSum_le_rtp_root {m : ℕ} (w : Fin m → Fin m → ℝ) (hw0 : ∀ a b, 0 ≤ w a b) (hws : ∀ a b, w a b = w b a)
    (j₀ : Fin m) (N : ℕ) (hN : m ≤ N + 1) : treeSum w ≤ rtp w N univ j₀ := by
  cases m with
  | zero => exact j₀.elim0
  | succ m' =>
    rw [RecB.GenP1663.BprimeT.treeSum_eq_tps_P10 w hws]
    have h := tps_le_rtp (Sym2.lift ⟨w, hws⟩)
      (fun e => by induction e using Sym2.ind with | h a b => rw [Sym2.lift_mk]; exact hw0 a b) N univ j₀
      (mem_univ _) (by rw [card_univ, Fintype.card_fin]; exact hN)
    simpa only [Sym2.lift_mk] using h

end RTC

end RecB.GenPK124.G4C

end
