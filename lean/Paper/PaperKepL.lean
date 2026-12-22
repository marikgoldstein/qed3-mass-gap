import PaperKepI

/-!
# The integral of what is kept (`KepInt`), part K: any listing of the labels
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

/-- the integral does not depend on the instance with which the labels are listed. -/
theorem vol_inst (I J : ∀ c : ↥σ, Fintype (Dl σ c.1)) (F : (∀ c : ↥σ, HV n c.1.1) → (∀ c : ↥σ, Dl σ c.1 → ℝ) → ℝ≥0∞) :
    ∫⁻ v : (∀ c : ↥σ, HV n c.1.1), (∫⁻ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), F v q ∂(@volume _ (@MeasureSpace.pi _ _ _ fun c => @MeasureSpace.pi _ (I c) _ _))) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) =
      ∫⁻ v : (∀ c : ↥σ, HV n c.1.1), (∫⁻ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), F v q ∂(@volume _ (@MeasureSpace.pi _ _ _ fun c => @MeasureSpace.pi _ (J c) _ _))) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) := by
  have e : I = J := Subsingleton.elim _ _
  rw [e]

theorem dite_any {α : Type} {p : Prop} (d d' : Decidable p) (a a' : p → α) (b : α) (h : ∀ hp, a hp = a' hp) : @dite α p d a (fun _ => b) = @dite α p d' a' (fun _ => b) := by
  by_cases hp : p
  · rw [dif_pos hp, dif_pos hp, h hp]
  · rw [dif_neg hp, dif_neg hp]

theorem wd_any (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (v : ∀ c : ↥σ, HV n c.1.1) (q : ∀ c : ↥σ, Dl σ c.1 → ℝ) (d2 : ∀ c : (P.cmp n sR hB).C, Decidable (c ∈ σ)) (d3 : ∀ (c : (P.cmp n sR hB).C) (u : {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)}), Decidable (u ∈ Dl σ c)) :
    (fun c : (P.cmp n sR hB).C => (@dite _ (c ∈ σ) (d2 c) (fun hc => (v ⟨c, hc⟩, fun u => @dite ℝ (u ∈ Dl σ c) (d3 c u) (fun hu => q ⟨c, hc⟩ ⟨u, hu⟩) fun _ => z c u)) fun _ => (Classical.arbitrary _, z c) : (P.cmp n sR hB).Om c)) = wd z v q := by
  funext c
  unfold wd
  refine dite_any (α := (P.cmp n sR hB).Om c) _ _ _ _ _ fun hc => ?_
  exact congrArg (Prod.mk (α := HV n c.1) (β := RLb (g := g) c.1) (v ⟨c, hc⟩)) (funext fun u => dite_any _ _ _ _ _ fun hu => rfl)

end Inst

/-- the core inequality for any listing of the labels. -/
theorem kep_coreI [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} {A : RBase} {K cR η₁ δ₀ Ct l1 l2 l3 : ℝ} (hN : g.N = n + 1) (hσ : (P.cmp n sR hB).Sep σ) (hK : 100 ≤ K) (d2 : 0 < η₁) (d3 : η₁ ≤ 1) (hd : 0 < δ₀)
    (hl1 : ∀ l : ℝ, l1 ≤ l → 2 * K * 256 / δ₀ ^ 2 * l ^ 8 ≤ Real.exp l) (hl2 : ∀ l : ℝ, l2 ≤ l → 1 / δ₀ ^ 2 * l ^ 0 ≤ Real.exp l) (hl3 : ∀ l : ℝ, l3 ≤ l → 1 / δ₀ * l ^ 0 ≤ Real.exp l)
    (hCt : max 1 (Lk K) ≤ Ct) (hG : P.Good A K cR η₁) (hxd : P.p.xh 0 = δ₀) (hl : max l1 (max l2 l3) ≤ P.LL 0) (hms : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K) (x : A0Var M → ℝ) (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (I : ∀ c : ↥σ, Fintype (Dl σ c.1)) :
    ∫⁻ v : (∀ c : ↥σ, HV n c.1.1), (∫⁻ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), Ph P n σ z x K v q ∂(@volume _ (@MeasureSpace.pi _ _ _ fun c => @MeasureSpace.pi _ (I c) _ _))) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ ENNReal.ofReal (Real.exp (Ct ^ 9 * costF P n σ)) := by
  convert kep_core hN hσ hK d2 d3 hd hl1 hl2 hl3 hCt hG hxd hl hms x z

end KeP

end

end PaperLean
