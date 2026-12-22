import PaperNGlow

/-!
# The comparison near the plaquette: the statement `NearT`

`Vq P q x` : the summand of `VsM` at the cube `q`. `xo P σ x` : the labels over the removed cubes of `σ` put to 0. `NearT` : at a cube farther
than `rI` from the sets `𝒲` of a family the local term of the first kind is `Vq` at `xo`, up to `exp(-21 l)`.
-/

set_option autoImplicit false

open Finset Metric Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGana
open NGloc

section Vq
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-- the summand of `VsM` at the cube `q`. -/
def Vq [LamR] (q : Cube M) (x : A0Var M → ℝ) : ℝ := P.en0 x q - P.Qq q x + (P.p.WW P.μ₀ 0 q (P.crt0 x)).re - Real.log (1 + x (Sum.inl q) / P.rho)

theorem VsM_sum [LamR] (x : A0Var M → ℝ) : VsM P x = ∑ q, Vq P q x := rfl

end Vq

/-- the labels over the removed cubes put to `0`. -/
def xo {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) {n sR : ℕ} {hB : GeomB g sR} (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) : A0Var M → ℝ := fun u => if u ∈ (P.cmp n sR hB).HH σ then 0 else x u

/-- **NearT.** At a cube farther than `rI` from the sets `𝒲` of the family the local term of the first kind is the global function, up to `exp(-21 l)`. -/
def NearT [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (hB : GeomB g (40 * g.r)) (σ : Finset (P.cmp n (40 * g.r) hB).C), (P.cmp n (40 * g.r) hB).Sep σ →
  ∀ x w, (∀ u, |x u| ≤ P.Pw) → admF P n K (P.PL Ct) σ x w → ∀ q : Cube M, (∀ y ∈ (P.cmp n (40 * g.r) hB).WW σ, rI P < dT q y) →
    |VaF P n q σ x w + P.v0 q - Vq P q (xo P σ x)| ≤ Real.exp (-(21 * P.LL 0))

end NGana

end

end PaperLean
