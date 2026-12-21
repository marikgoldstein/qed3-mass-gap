import PaperRep
import PaperFirst

/-!
# All steps of the representation, with the window on the new field (paper, 5.2 and (5.4))

The factor of step `k` contains a window on the NEW field at the coarse elements that are not deep. At step `k+1` it is dropped where the cutoffs of step `k+1` imply that it is 1. So the factors of the structures of a step do not sum to 1 but to the window
`om` of the step before: `∑_i θ_i(r; Y, Y') om(nx r i; Y') = om(r; Y)`. This module (which replaces the class `Scheme` of `PaperChain`) states that the representation holds in this form.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

/-- **One step with a window**: the factors sum to a bounded gauge invariant function `om` of the fine configuration instead of 1. -/
def RepStepW : Prop := ∀ (n : ℕ) [NeZero n] (G : Yy (5 * n) → ℂ) (om : Yy (5 * n) → ℝ), Measurable G → Integrable G (volY (5 * n)) → GInv G → Measurable om → (∃ B : ℝ, ∀ Y, |om Y| ≤ B) → GInv om →
  ∀ (ι : Type) [Fintype ι] (θ : ι → Yy (5 * n) → Yy n → ℝ), (∀ i, Fac (θ i)) → (∀ (Y : Yy (5 * n)) (ψ : Si n → ℂ), ∑ i, θ i Y (ψ, avuC Y.2) = om Y) →
    ∫ Y, G Y * (om Y : ℂ) ∂(volY (5 * n)) = ∑ i, ∫ Y', stepOp G (θ i) Y' ∂(volY n)

/-- the structures of all steps above a unit lattice with `M` sites per side. `R h` : the possible histories of the lattice of height `h`, as far as the later steps see them; `T h` : the structures of the step from height `h+1` to height `h`;
    `om h r` : the window on the field of height `h` that the step before has left. -/
structure SchW (M : ℕ) [NeZero M] where
  R : ℕ → Type
  T : ℕ → Type
  fT : ∀ h, Fintype (T h)
  θ : ∀ h, R (h + 1) → T h → Yy (5 * side M h) → Yy (side M h) → ℝ
  nx : ∀ h, R (h + 1) → T h → R h
  om : ∀ h, R h → Yy (side M h) → ℝ
  fac : ∀ h r i, Fac (θ h r i)
  om_meas : ∀ h r, Measurable (om h r)
  om_bdd : ∀ h r, ∃ B : ℝ, ∀ Y, |om h r Y| ≤ B
  om_inv : ∀ h r, GInv (om h r)
  sum : ∀ h r (Y : Yy (5 * side M h)) (ψ : Si (side M h) → ℂ), ∑ i, θ h r i Y (ψ, avuC Y.2) * om h (nx h r i) (ψ, avuC Y.2) = om (h + 1) r Y

attribute [instance] SchW.fT

variable {M : ℕ} [NeZero M] (S : SchW M)

/-- the density of the unit lattice after the steps `h = j-1, ..., 0` with the structures `t h`; the history that the last step leaves. -/
def SchW.dens : (j : ℕ) → S.R j → (Yy (side M j) → ℂ) → (∀ h : ℕ, S.T h) → Yy (side M 0) → ℂ
  | 0, _, G, _ => G
  | j + 1, r, G, t => SchW.dens j (S.nx j r (t j)) (stepOp (n := side M j) G (S.θ j r (t j))) t
def SchW.last : (j : ℕ) → S.R j → (∀ h : ℕ, S.T h) → S.R 0
  | 0, r, _ => r
  | j + 1, r, t => SchW.last j (S.nx j r (t j)) t

/-- **(5.4) for all steps, with the windows.** The sum runs over the structures of the steps `h < j`; `t₀` only fills the places that are not used. -/
def RepHistW : Prop := ∀ (M : ℕ) [NeZero M] (S : SchW M) (t₀ : ∀ h, S.T h) (j : ℕ) (r : S.R j) (G : Yy (side M j) → ℂ), Measurable G → Integrable G (volY (side M j)) → GInv G →
  ∫ Y, G Y * (S.om j r Y : ℂ) ∂(volY (side M j)) =
    ∑ t : (∀ h : Fin j, S.T h), ∫ Y, S.dens j r G (fun h => if hh : h < j then t ⟨h, hh⟩ else t₀ h) Y * (S.om 0 (S.last j r fun h => if hh : h < j then t ⟨h, hh⟩ else t₀ h) Y : ℂ) ∂(volY (side M 0)) ∧
    ∀ t : (∀ h, S.T h), Measurable (S.dens j r G t) ∧ Integrable (S.dens j r G t) (volY (side M 0)) ∧ GInv (S.dens j r G t)

end

end PaperLean
