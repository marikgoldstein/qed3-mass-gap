import HxF

/-! # HExOf from three statements

* `L2D` : the `L²` decay of the minimisers and of their multipliers (part G).
* `Ptw` : the pointwise step. `f = Yω`, `A = HB`.
* `Lan` : the clauses of `IsLan` for `A = S.AJ (S.Jb b')`.
`hExOf_of : L2D → Ptw → Lan → HExOf`, PROVED here. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

open NewLeanP5 (dT)

/-- the `L²` decay of the minimisers and of their multipliers. -/
def L2D : Prop := YDec → TentD → Coer → Bub0 → Bub1 → QbF → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∃ S : Sol M N h, IsUnit S.Tm.det ∧ IsUnit S.Km.det ∧ ∀ b' : Bo (side M h),
  DB M N h C δ (S.AJ (S.Jb b')) b'.1 ∧ DS M N h C δ (S.Yo (S.omJ (S.Jb b'))) b'.1 ∧ (∀ y, |S.omJ (S.Jb b') y| ≤ C * Real.exp (-δ * (dT y b'.1 : ℝ))) ∧ ∀ e, |S.Jb b' e| ≤ C * Real.exp (-δ * (dT e.1 b'.1 : ℝ))

/-- **the pointwise step**: `opF h f = ω` on the blocks, `opB h A = Q*J + df`; `L²` decay of `f` and `A`, decay of `ω` and `J` give the value and the gradient of `A`.
Use `ScTool` (with `μ = 0`) first for `f`: `lapS f = ω∘prj - pin * (mnS f)∘prj`, so `|df|` decays; then for every component `A_μ`: `lapS A_μ = Q*(J - QA) + df`. -/
def Ptw : Prop := Unc.ScTool → QbF → ∀ δ C : ℝ, 0 < δ → 0 < C → ∃ (M₁ : ℕ) (δ' C' : ℝ), 0 < M₁ ∧ 0 < δ' ∧ 0 < C' ∧ ∀ (M N h : ℕ) [NeZero M], 2 * M₁ ∣ M → h < N →
  ∀ (A : Bo (side M N) → ℝ) (J : Bo (side M h) → ℝ) (om : Si (side M h) → ℝ) (f : Si (side M N) → ℝ) (y₀ : Si (side M h)), (∀ x, opF h f x = om (prj N h x)) → (∀ b, opB h A b = Qs h J b + gr1 h f b) →
    DB M N h C δ A y₀ → DS M N h C δ f y₀ → (∀ y, |om y| ≤ C * Real.exp (-δ * (dT y y₀ : ℝ))) → (∀ e, |J e| ≤ C * Real.exp (-δ * (dT e.1 y₀ : ℝ))) →
      ∀ b, |A b| ≤ C' * Real.exp (-δ' * (dT (prj N h b.1) y₀ : ℝ)) ∧ ∀ ν, (5 : ℝ) ^ (N - h) * |A (b.1 + ev _ ν, b.2) - A b| ≤ C' * Real.exp (-δ' * (dT (prj N h b.1) y₀ : ℝ))

/-- **the algebraic clauses**: from `Sol.Qr_Hb` (avg), `Sol.p3` (mini), `Sol.p2` with `Sol.Y_lap` (gauge); the fields of `IsLan` are complex, `A` is real: split `β` and `lam` in real and imaginary part. -/
def Lan : Prop := QbF → ∀ (M N h : ℕ) [NeZero M], h < N → ∀ S : Sol M N h, IsUnit S.Tm.det → IsUnit S.Km.det → ∀ b' : Bo (side M h), IsLan N h (fun b => (S.AJ (S.Jb b') b : ℂ)) (Pi.single b' 1)

theorem hExOf_of (h1 : L2D) (h2 : Ptw) (h3 : Lan) : HExOf := fun hS hY hT hC hB0 hB1 q => by
  obtain ⟨δ, C, a1, a2, H1⟩ := h1 hY hT hC hB0 hB1 q
  obtain ⟨M₁, δ', C', b0, b1, b2, H2⟩ := h2 hS q δ C a1 a2
  refine ⟨M₁, δ', max C' 1, b0, b1, le_max_right _ _, fun M N h _ hdiv hh => ?_⟩
  obtain ⟨S, s1, s2, H⟩ := H1 M N h hh
  have k := fun b' => H2 M N h hdiv hh (S.AJ (S.Jb b')) (S.Jb b') (S.omJ (S.Jb b')) (S.Yo (S.omJ (S.Jb b'))) b'.1 (S.opF_Yo _) (fun b => congrFun (S.p1 _) b) (H b').1 (H b').2.1 (H b').2.2.1 (H b').2.2.2
  have e : ∀ x : ℝ, C' * Real.exp x ≤ max C' 1 * Real.exp x := fun x => mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  exact ⟨fun b b' => S.AJ (S.Jb b') b, h3 q M N h hh S s1 s2, fun b b' => ((k b' b).1).trans (e _), fun b b' ν => ((k b' b).2 ν).trans (e _)⟩

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.hExOf_of
