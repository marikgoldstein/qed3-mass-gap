import PaperKepL

/-!
# The integral of what is kept (`KepInt`), part M: the bound as it stands in the statement
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

namespace KeP

section Inst

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C}

/-- the bound as it stands in the statement. -/
def formS [LamR] (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (x : A0Var M → ℝ) (K : ℝ) (B : ℝ≥0∞) (σ : Finset (P.cmp n sR hB).C) : Prop :=
    let D : (c : (P.cmp n sR hB).C) → Set {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)} := fun _ => {u | own u.1 ∈ dpS (famS P n σ) 0}
    ∫⁻ v : (∀ c : ↥σ, HV (g := g) n c.1.1), (∫⁻ q₂ : (∀ c : ↥σ, D c.1 → ℝ),
      ENNReal.ofReal (if ∀ (c : ↥σ) (u : D c.1), (∀ y, u.1.1 = Sum.inl y → -P.rho < q₂ c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q₂ c u ∧ q₂ c u ≤ Real.pi / P.p.eh 0 then
        kepF P n σ x (fun c => if hc : c ∈ σ then (v ⟨c, hc⟩, fun u => if hu : u ∈ D c then q₂ ⟨c, hc⟩ ⟨u, hu⟩ else z c u) else (Classical.arbitrary _, z c)) K else 0)) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ B

end Inst

end KeP

end

end PaperLean
