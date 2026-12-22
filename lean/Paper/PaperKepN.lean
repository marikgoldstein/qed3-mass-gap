import PaperKepM

/-!
# The integral of what is kept (`KepInt`), part N: the bound as it stands in the statement is the bound of `Ph`
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

open NewLeanP5 ShipGas

attribute [local implicit_reducible] side

section Inst

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C}

theorem ite_any {p p' : Prop} (d : Decidable p) (d' : Decidable p') (a a' b : ℝ) (hp : p ↔ p') (h : a = a') : @ite ℝ p d a b = @ite ℝ p' d' a' b := by
  by_cases h1 : p
  · rw [if_pos h1, if_pos (hp.1 h1), h]
  · rw [if_neg h1, if_neg fun h2 => h1 (hp.2 h2)]

/-- the integrand of the statement is `Ph`. -/
theorem formP [LamR] (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (x : A0Var M → ℝ) (K : ℝ) (v : ∀ c : ↥σ, HV n c.1.1) (q : ∀ c : ↥σ, Dl σ c.1 → ℝ) (d1 : Decidable (∀ (c : ↥σ) (u : Dl σ c.1), (∀ y, u.1.1 = Sum.inl y → -P.rho < q c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q c u ∧ q c u ≤ Real.pi / P.p.eh 0))
    (w : ∀ c, (P.cmp n sR hB).Om c) (hw : w = wd z v q) :
    ENNReal.ofReal (@ite ℝ (∀ (c : ↥σ) (u : Dl σ c.1), (∀ y, u.1.1 = Sum.inl y → -P.rho < q c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q c u ∧ q c u ≤ Real.pi / P.p.eh 0) d1 (kepF P n σ x w K) 0) = Ph P n σ z x K v q := by
  unfold Ph
  rw [hw]
  exact congrArg ENNReal.ofReal (if_congr Iff.rfl rfl rfl)

theorem form [LamR] (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (x : A0Var M → ℝ) (K : ℝ) (B : ℝ≥0∞)
    (h : ∀ I : ∀ c : ↥σ, Fintype (Dl σ c.1), ∫⁻ v : (∀ c : ↥σ, HV n c.1.1), (∫⁻ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), Ph P n σ z x K v q ∂(@volume _ (@MeasureSpace.pi _ _ _ fun c => @MeasureSpace.pi _ (I c) _ _))) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ B) : formS z x K B σ := by
  unfold formS
  dsimp only
  refine le_trans (le_of_eq ?_) (h fun c => inferInstance)
  refine lintegral_congr fun v => ?_
  refine Eq.trans (lintegral_congr (g := fun q : (∀ c : ↥σ, Dl σ c.1 → ℝ) => Ph P n σ z x K v q) fun q => ?_) ?_
  · unfold Ph
    refine congrArg ENNReal.ofReal ?_
    refine ite_any _ _ _ _ _ Iff.rfl ?_
    refine congrArg (fun w => kepF P n σ x w K) ?_
    exact wd_any z v q _ _
  · congr!

end Inst

end KeP

end

end PaperLean
