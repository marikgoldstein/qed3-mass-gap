import PaperThCG

/-!
# The last assembly: parameters, observables, unit scale (T16, T17)

`FlowA` : the flow without regions for a base (`FlowHF` with a smaller rate). `GoodEx` : good parameters exist for all small `δ₀`, large `l`, all numbers of steps and all large tori, with a counterterm that does not depend on the boxes. `ObsLaw` : the three expectations of the formal model are quotients of integrals `int0` with bounded functions of the curvature that read one box each.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- the conclusion of `FlowHF` for the rate, the domain and the bound of a base. -/
def FlowA [LamR] (A : RBase) : Prop := ∃ ε₁ Pm : ℝ, 0 < ε₁ ∧ 1 ≤ Pm ∧ ∀ (M N : ℕ) [NeZero M] (p : Par M N) (P₀ : ℕ → ℝ), (∀ h, h < N → p.StepOK A.δ A.Mc A.k A.cD h (P₀ h) ∧ Pm ≤ P₀ h ∧ P₀ h ^ 3 * p.ek h ≤ ε₁) →
  ∃ μ₀ : ℝ, |μ₀| ≤ A.CW ∧ p.mm μ₀ 0 = 0 ∧ ∀ h, h ≤ N → Loc p A.γ A.cD h (p.WW μ₀ h) A.CW ∧ ‖p.mm μ₀ h‖ ≤ A.CW * 25 ^ (N - h)

/-- **Good parameters exist.** For a base with its flow and with the printed kernels: for every `K ≥ 1`, `cR`, `η`, every small `δ₀` and every large `l` there are numbers `M₀ N` and counterterms `μc N M` such that for all numbers `n+1` of steps, all tori with `M ≥ M₀`, `M` a multiple of `50 M₁`, and all pairs of connected boxes there are a geometry and parameters with `δ₀`, `l`, this counterterm, these boxes, that are good. -/
def GoodEx [LamR] : Prop := ∀ A : RBase, A.OK → (∀ (M N : ℕ) [NeZero M], 2 * A.k.M₁ ∣ M → Nonempty (GKer M N A.δ A.Mc)) → FlowA A → ∀ K cR η : ℝ, 1 ≤ K → 0 < cR → 0 < η → ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ η → δ₀ ≤ A.cD →
  ∃ l₀ : ℝ, ∀ l : ℝ, l₀ ≤ l → ∃ (M₀ : ℕ → ℕ) (μc : ℕ → ℕ → ℝ), ∀ (n M : ℕ) [NeZero M], 50 * A.k.M₁ ∣ M → M₀ (n + 1) ≤ M → |μc (n + 1) M| ≤ A.CW ∧
    ∀ bx : Fin 2 → Finset (Si (side M (n + 1))), (∀ i, (bx i).Nonempty ∧ ConnS 1 ((bx i).image (up M (n + 1)))) →
      ∃ (κ : ℕ) (g : Geom M κ) (P : RPar g), g.N = n + 1 ∧ (∀ i, g.bx i (n + 1) = bx i) ∧ P.Good A K cR η ∧ P.p.xh 0 = δ₀ ∧ P.LL 0 = l ∧ P.μ₀ = μc (n + 1) M ∧ P.p.e₀ = Higgs3dCurv.ef l (n + 1) ∧
        ((∀ z ∈ (bx 0).image (up M (n + 1)), ∀ y ∈ (bx 1).image (up M (n + 1)), z ≠ y) → GeomB g (40 * g.r))

/-- **The observables.** For a curvature observable `F` at times `≥ 0`: bounds `cX`, `v`, `s` that depend on `F` and on the number of steps only; for a time shift by `t > s` unit cubes and every large torus there are two functions of the curvature, bounded by `cX`, each reading the plaquettes of a connected box of at most `v` unit cubes, the two boxes at distance at least `t - s`, such that the three expectations are quotients of integrals `int0`. -/
def ObsLaw [LamR] : Prop := ∀ F : HiggsIF.Cfg ℤ → ℂ, HiggsIF.IsBBL F → PR31CC.CurvComb F → NewLeanP5.IsPosTime F → ∀ n : ℕ, ∃ (cX : ℝ) (v s : ℕ), 0 ≤ cX ∧ 1 ≤ v ∧ ∀ t : ℕ, s < t → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], M₁ ≤ M →
  ∃ (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (bx : Fin 2 → Finset (Si (side M (n + 1)))),
    (∀ i, Measurable (X i)) ∧ (∀ i G, ‖X i G‖ ≤ cX) ∧
    (∀ i G G', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ bx i) → G q = G' q) → X i G = X i G') ∧
    (∀ i, (bx i).Nonempty ∧ ConnS 1 ((bx i).image (up M (n + 1))) ∧ ((bx i).image (up M (n + 1))).card ≤ v) ∧
    (∀ z ∈ (bx 0).image (up M (n + 1)), ∀ y ∈ (bx 1).image (up M (n + 1)), t ≤ NewLeanP5.dT z y + s ∧ z ≠ y) ∧
    ∀ (δ₀ l dm : ℝ) (hδ : 0 < δ₀), let c := NewLeanP5.cf δ₀ l hδ (n + 1) dm
      let I : ((Pl (5 * side M n) → ℝ) → ℂ) → ℂ := int0 (n := 5 * side M n) c.γ c.lam c.ρ0 dm
      ShipMain.torusMean δ₀ hδ l (n + 1) M dm (NewLeanGen.Theta0 F) = I (X 0) / I (fun _ => 1) ∧
      ShipMain.torusMean δ₀ hδ l (n + 1) M dm (NewLeanGen.tauF ((t * 5 ^ (n + 1) : ℕ) : ℤ) F) = I (X 1) / I (fun _ => 1) ∧
      ShipMain.torusMean δ₀ hδ l (n + 1) M dm (fun ω => NewLeanGen.Theta0 F ω * NewLeanGen.tauF ((t * 5 ^ (n + 1) : ℕ) : ℤ) F ω) = I (fun G => X 0 G * X 1 G) / I (fun _ => 1)

end

end PaperLean
