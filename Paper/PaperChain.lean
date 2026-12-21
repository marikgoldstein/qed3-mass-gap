import PaperRep

/-!
# All steps of the representation

The repetition of `RepStep`: a scheme gives for every step `h` (from the lattice of height `h+1` to the lattice of height `h`) a finite type of structures, their factors, which may depend on the set `r` removed in the steps
before, and the removed set of the next step. The density of level `N` of a history of structures is the iterated `stepOp`; the integrals of all histories sum to the integral of the starting function (5.4).
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

instance sideNZ (n i : ℕ) [NeZero n] : NeZero (side n i) := ⟨by
  induction i with
  | zero => exact NeZero.ne n
  | succ i ih => exact Nat.mul_ne_zero (by norm_num) ih⟩

/-- the structures of all steps above a unit lattice with `M` sites per side. `R h` : the possible removed sets of the lattice of height `h`; `T h` : the structures of the step from height `h+1` to height `h`. -/
structure Scheme (M : ℕ) [NeZero M] where
  R : ℕ → Type
  T : ℕ → Type
  fT : ∀ h, Fintype (T h)
  θ : ∀ h, R (h + 1) → T h → Yy (5 * side M h) → Yy (side M h) → ℝ
  nx : ∀ h, R (h + 1) → T h → R h
  fac : ∀ h r i, Fac (θ h r i)
  one : ∀ h r (Y : Yy (5 * side M h)) (ψ : Si (side M h) → ℂ), ∑ i, θ h r i Y (ψ, avuC Y.2) = 1

attribute [instance] Scheme.fT

variable {M : ℕ} [NeZero M] (S : Scheme M)

/-- the density of the unit lattice after the steps `h = j-1, ..., 0` with the structures `t h`. -/
def Scheme.dens : (j : ℕ) → S.R j → (Yy (side M j) → ℂ) → (∀ h : ℕ, S.T h) → Yy (side M 0) → ℂ
  | 0, _, G, _ => G
  | j + 1, r, G, t => Scheme.dens j (S.nx j r (t j)) (stepOp (n := side M j) G (S.θ j r (t j))) t

/-- the removed set of the unit lattice. -/
def Scheme.last : (j : ℕ) → S.R j → (∀ h : ℕ, S.T h) → S.R 0
  | 0, r, _ => r
  | j + 1, r, t => Scheme.last j (S.nx j r (t j)) t

/-- the sum over all histories of the integrals of the densities, with a further factor `f` that may depend on the last removed set. -/
def Scheme.total : (j : ℕ) → S.R j → (Yy (side M j) → ℂ) → ℂ
  | 0, _, G => ∫ Y, G Y ∂(volY (side M 0))
  | j + 1, r, G => ∑ i : S.T j, Scheme.total j (S.nx j r i) (stepOp (n := side M j) G (S.θ j r i))

/-- **(5.4) for all steps.** -/
def RepAll : Prop := ∀ (M : ℕ) [NeZero M] (S : Scheme M) (j : ℕ) (r : S.R j) (G : Yy (side M j) → ℂ), Measurable G → Integrable G (volY (side M j)) → GInv G →
  ∫ Y, G Y ∂(volY (side M j)) = S.total j r G

/-- the sum over the histories written with functions `t` on `Fin j`, for schemes in which every step has a structure. -/
def RepHist : Prop := ∀ (M : ℕ) [NeZero M] (S : Scheme M) (t₀ : ∀ h, S.T h) (j : ℕ) (r : S.R j) (G : Yy (side M j) → ℂ), Measurable G → Integrable G (volY (side M j)) → GInv G →
  ∫ Y, G Y ∂(volY (side M j)) = ∑ t : (∀ h : Fin j, S.T h), ∫ Y, S.dens j r G (fun h => if hh : h < j then t ⟨h, hh⟩ else t₀ h) Y ∂(volY (side M 0)) ∧
    ∀ t : (∀ h, S.T h), Measurable (S.dens j r G t) ∧ Integrable (S.dens j r G t) (volY (side M 0)) ∧ GInv (S.dens j r G t)

theorem repAll (h : RepStep) : RepAll := by
  intro M _ S j
  induction j with
  | zero => intro r G _ _ _; rfl
  | succ j ih =>
    intro r G hG hI hg
    obtain ⟨h1, h2⟩ := h (side M j) G hG hI hg (S.T j) (S.θ j r) (S.fac j r) (S.one j r)
    refine h2.trans ?_
    show _ = ∑ i : S.T j, S.total j (S.nx j r i) (stepOp (n := side M j) G (S.θ j r i))
    exact Finset.sum_congr rfl fun i _ => ih (S.nx j r i) _ (h1 i).1 (h1 i).2.1 (h1 i).2.2

end

end PaperLean
