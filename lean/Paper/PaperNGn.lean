import PaperNGm
import PaperNGLim

/-!
# The limit is not Gaussian: the target of the gas analysis for large tori

`KapX0U` : the bound `KapX0T` of PaperNGm, asked only for tori whose side `M` is at least `exp (LL 0)`. The threshold `n₀` of
`KapX0At` is free, so this is enough: `UniformNGuOf`. `mainNGu_of` : the assembly, with `limNG` (proved) put in.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

/-- **the bound at one point of the construction, for large tori**: `KapX0T` with `exp (LL 0) ≤ M` in place of `3 ≤ M`. -/
def KapX0U [LamR] : Prop := ∃ cT : ℝ, 0 < cT ∧ TPre fun _ _ _ _ _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → GeomB g (40 * g.r) → Even M → Real.exp (P.LL 0) ≤ (M : ℝ) →
  ∀ (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀),
    6 * cT * P.p.xh 0 ^ 2 * P.p.eh 0 ^ 2 ≤
      HiggsIF.torusExp (ZMod (side M (n + 1))) (SuP.cfP P he hx) (fun ω => (∑ p, wXP (n + 1) p * ω.1 p) ^ 4)
        - 3 * (HiggsIF.torusExp (ZMod (side M (n + 1))) (SuP.cfP P he hx) (fun ω => (∑ p, wXP (n + 1) p * ω.1 p) ^ 2)) ^ 2

/-- **the construction with the fourth cumulant**, from the two printed inputs and `KapX0U`: the proof of `uniformNT` with
`n₀ = max (M₀ N) (max 3 ⌈exp ℓ⌉₊) * 5 ^ N`. -/
def UniformNGuOf [LamR] : Prop := LitScalar → LitGauge → KapX0U → ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ UniformNGx δbar

/-- **the main theorem with a limit that is not Gaussian**, from the three open statements and the two printed inputs. -/
theorem mainNGu_of [LamR] (hSrc : SrcNG) (hU : UniformNGuOf) (hKap : KapX0U) (hS : LitScalar) (hG : LitGauge) : GoalNG := by
  obtain ⟨δbar, h0, h1, H⟩ := hU hS hG hKap
  exact goalNGx_of srcCont srcDeriv limNT srcLow limNG hSrc δbar h0 h1 H

end

end PaperLean

#print axioms PaperLean.mainNGu_of
