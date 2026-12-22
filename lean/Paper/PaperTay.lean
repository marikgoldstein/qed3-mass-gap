import PaperVaci
import PaperNety

/-!
# Taylor coefficients of local functions in the labels of a step

`SteinerRed` : a shortest network can be taken with few vertices. `StepTay` : for a local function `f` of the height `h+1` and a family `F` that is critical at the height `h`, the functions `v ↦ f q (dsp h F v)` of the labels of the step are power series, and the coefficients are functions of
the parameters of the family with norms that decay in the network from `q` to the labels. The rates of the family and of the labels add.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- **Reduction of a network.** From `q` to the places of the parameters in `S` there is a network `G`, not longer than the shortest one, with a set `A` of vertices that contains `q` and a point of every place, all reached from `q`, with `|G| ≤ |A| ≤ 2|S| + 1`. (Drop cycles, vertices of
    degree 1 that are no end points, and vertices of degree 2 that are no end points.) -/
def SteinerRed : Prop := ∀ {Q I : Type} [Fintype Q] (d : Q → Q → ℕ) (pl : I → Finset Q), Cubes Q d → (∀ i, (pl i).Nonempty) → ∀ (q : Q) (S : Finset I),
  ∃ (G : Finset (Q × Q)) (A : Finset Q), q ∈ A ∧ (∀ i ∈ S, ∃ z ∈ pl i, z ∈ A) ∧ (∀ a ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q a) ∧
    ∑ e ∈ G, d e.1 e.2 ≤ netp d pl q S ∧ G.card ≤ A.card ∧ A.card ≤ 2 * S.card + 1

/-- the length of the network on the lattice of a step between the cube `q` and the cubes of the labels in `S`. -/
def netL {n : ℕ} [NeZero n] (q : Si (5 * n)) (S : Finset (Lb n)) : ℕ := netp NewLeanP5.dT (fun u : Lb n => {cbL u}) q S

/-- **Taylor coefficients.** `gf, cf, B` : rate, domain and bound of the function; `gs` : the rate of the family in units of the height `h` (so `gs/5` in units of the height `h+1`); `gL` : the rate that is left for the labels; `ρ` : the radius of the labels times the coupling. -/
def StepTay [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
  ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ : ℝ), p.StepOK δ Mc k k.c₂ h P₀ → ∀ (gf cf B ρ gs gL : ℝ) (f : Si (side M (h + 1)) → FF M N → ℂ), 0 < gf → gf ≤ gM → 0 < cf → cf ≤ k.c₂ → 0 ≤ gs → 0 ≤ gL → gs / 5 + gL ≤ gf → 0 < ρ → C₁ * ρ ≤ cf →
    Loc p gf cf (h + 1) f B → ∀ s : Sys (Si (side M N)), SysH N h gs s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF h (F ω)) → FBd N h s F cf →
      ∃ c : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ, (∀ q ω, c q (fun _ => 0) ω = f q (F ω)) ∧
        (∀ x α, s.NB x (c (prj N (h + 1) x) α) (B * C₁ ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
        ∀ (v : Lb (side M h) → ℂ), (∀ u, ‖v u‖ < ρ / p.ek h) → ∀ q ω, HasSum (fun α : Lb (side M h) → ℕ => c q α ω * ∏ u, v u ^ α u) (f q (p.dsp h (F ω) v))

end

end PaperLean
