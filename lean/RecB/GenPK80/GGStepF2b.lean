import ShipBase.B2
import RecB.GenPK80.GGStepF
import RecB.GenPSBP3.GGSkel

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset PolymerGas

open scoped Classical

namespace RecB.GenPK80.GGStepF2b

section Model

open RecB.GenPK80.GTiIface RecB.GenPK124.G4D RecB.GenPK124.G4C RecB.GenPK124.G4F

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GasFrame V n)

def nρI (dI : V → V → ℕ) (p q : Fin n ⊕ V) : ℝ := (setDist dI (nS Fr p) (nS Fr q) : ℝ)

theorem nρI_nonneg (dI : V → V → ℕ) (p q : Fin n ⊕ V) : 0 ≤ nρI Fr dI p q := Nat.cast_nonneg _

omit [Fintype V] in
theorem setDistI_single (dI : V → V → ℕ) (x y : V) : setDist dI {x} {y} = dI x y := by
  have h : (({x} : Finset V) ×ˢ ({y} : Finset V)).Nonempty := ⟨(x, y), by simp⟩
  unfold setDist
  rw [dif_pos h]
  simp

theorem nρI_inr (dI : V → V → ℕ) (x y : V) : nρI Fr dI (Sum.inr x) (Sum.inr y) = (dI x y : ℝ) := by
  unfold nρI; show ((setDist dI {x} {y} : ℕ) : ℝ) = _; rw [setDistI_single]

omit [Fintype V] in
theorem setDist_mono_d (d1 d2 : V → V → ℕ) (h : ∀ u v, d1 u v ≤ d2 u v) (A B : Finset V) :
    setDist d1 A B ≤ setDist d2 A B := by
  unfold setDist
  by_cases hne : (A ×ˢ B).Nonempty
  · rw [dif_pos hne, dif_pos hne]
    apply Finset.le_inf'
    intro p hp
    exact le_trans (Finset.inf'_le _ hp) (h p.1 p.2)
  · rw [dif_neg hne, dif_neg hne]

theorem nρI_le_nρ (dI : V → V → ℕ) (hdI : ∀ u v, dI u v ≤ Fr.d u v) (p q : Fin n ⊕ V) :
    nρI Fr dI p q ≤ nρ Fr p q := by
  unfold nρI nρ
  exact_mod_cast setDist_mono_d dI Fr.d hdI _ _

theorem setDistI_tri (dI : V → V → ℕ) (htri : ∀ x y z, dI x z ≤ dI x y + dI y z) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (z : V) :
    setDist dI A B ≤ setDist dI A {z} + setDist dI {z} B := by
  have h1 : (A ×ˢ ({z} : Finset V)).Nonempty := hA.product (singleton_nonempty z)
  have h2 : (({z} : Finset V) ×ˢ B).Nonempty := (singleton_nonempty z).product hB
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' h1 (fun p => dI p.1 p.2)
  obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_inf' h2 (fun p => dI p.1 p.2)
  have hp1 := (mem_product.1 hp).1
  have hp2 : p.2 = z := mem_singleton.1 (mem_product.1 hp).2
  have hq1 : q.1 = z := mem_singleton.1 (mem_product.1 hq).1
  have hq2 := (mem_product.1 hq).2
  have e1 : setDist dI A {z} = dI p.1 z := by unfold setDist; rw [dif_pos h1, hpe, hp2]
  have e2 : setDist dI {z} B = dI z q.2 := by unfold setDist; rw [dif_pos h2, hqe, hq1]
  rw [e1, e2]
  exact le_trans (RecB.GenPK80.GGStepF.setDist_le_mem dI hp1 hq2) (htri _ _ _)

theorem nS_ne (hVne : ∀ i, (Fr.Vr i).Nonempty) (p : Fin n ⊕ V) : (nS Fr p).Nonempty := by
  rcases p with i | x
  · exact hVne i
  · exact singleton_nonempty x

theorem nρI_tri (dI : V → V → ℕ) (htri : ∀ x y z, dI x z ≤ dI x y + dI y z) (hVne : ∀ i, (Fr.Vr i).Nonempty)
    (p y q : Fin n ⊕ V) (hy : ∀ i, y ≠ Sum.inl i) : nρI Fr dI p q ≤ nρI Fr dI p y + nρI Fr dI y q := by
  rcases y with i | z
  · exact absurd rfl (hy i)
  · unfold nρI
    have := setDistI_tri dI htri (nS_ne Fr hVne p) (nS_ne Fr hVne q) z
    show ((setDist dI (nS Fr p) (nS Fr q) : ℕ) : ℝ) ≤
      ((setDist dI (nS Fr p) {z} : ℕ) : ℝ) + ((setDist dI {z} (nS Fr q) : ℕ) : ℝ)
    exact_mod_cast this

theorem nρI_symm (dI : V → V → ℕ) (hs : ∀ u v, dI u v = dI v u) (h0 : ∀ u, dI u u = 0) (p q : Fin n ⊕ V) :
    nρI Fr dI p q = nρI Fr dI q p := by
  unfold nρI
  have h : setDist dI (nS Fr p) (nS Fr q) = setDist dI (nS Fr q) (nS Fr p) :=
    GasFrame.setDist_comm ({ Fr with d := dI, d_symm := hs, d_self := h0 } : GasFrame V n) _ _
  rw [h]

end Model

end RecB.GenPK80.GGStepF2b

end
