import PaperTrunc
import PaperPoly

/-!
# The one-point theorem: a local function in a small perturbation of a massive Gaussian, with parameters

A real Gaussian on finitely many labels (class `CovClass`), multiplied by `∏ (1 + F p)`
over finitely many PIECES `p`. A piece reads the labels over a finite set `sp p` of cubes and the parameters of a system `s`; its size is given by numbers `a p`. If the sizes are
summable and small, then the integral never vanishes, and the expectation of a further local function `F o` (its size `a o` is arbitrary) is, as a function of the
parameters, bounded in the norms of the system at the cubes of `o`, with one constant for the whole class. The densities of one step (Proposition 6.2, Lemma 6.5) are
integrals of such expectations; no other cluster expansion is used.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the labels over a set of cubes. -/
def labs (cb : L → Q) (S : Finset Q) : Finset L := univ.filter fun u => cb u ∈ S

/-- the data of the pieces: support, length of a connecting graph, the function as a sum over the sets of parameters that its parts read, bounds of the parts:
    `|f p T y ω| ≤ β p T * g p y`, and the size `a p`. -/
structure PData (s : Sys Q) (L P : Type) where
  sp : P → Finset Q
  len : P → ℕ
  f : P → Finset s.I → (L → ℝ) → s.Om → ℂ
  β : P → Finset s.I → ℝ
  g : P → (L → ℝ) → ℝ
  a : P → ℝ

/-- the function of a piece. -/
def PData.F {s : Sys Q} {P : Type} (x : PData s L P) (p : P) (y : L → ℝ) (ω : s.Om) : ℂ := ∑ T, x.f p T y ω

/-- the conditions on the pieces; `o` is the piece whose expectation is taken, its size does not enter the sum. -/
structure PData.OK {s : Sys Q} {P : Type} [Fintype P] (x : PData s L P) (d : Q → Q → ℕ) (cb : L → Q) (C : Matrix L L ℝ) (o : P)
    (η κ₀ γ ε : ℝ) : Prop where
  ne : ∀ p, (x.sp p).Nonempty
  graph : ∀ p, ∃ G : Finset (Q × Q), (∀ q ∈ x.sp p, ∀ q' ∈ x.sp p, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q q') ∧
    ∑ e ∈ G, d e.1 e.2 ≤ x.len p ∧ G.card ≤ (x.sp p).card
  β_nonneg : ∀ p T, 0 ≤ x.β p T
  a_nonneg : ∀ p, 0 ≤ x.a p
  g_nonneg : ∀ p y, 0 ≤ x.g p y
  f_reads : ∀ p T y, s.Reads T (x.f p T y)
  f_local : ∀ p T ω, ReadsL (labs cb (x.sp p)) fun y => x.f p T y ω
  f_meas : ∀ p T ω, Measurable fun y => x.f p T y ω
  f_le : ∀ p T y ω, ‖x.f p T y ω‖ ≤ x.β p T * x.g p y
  g_local : ∀ p, ReadsL (labs cb (x.sp p)) (x.g p)
  g_meas : ∀ p, Measurable (x.g p)
  g_bdd : ∀ p, ∃ B : ℝ, ∀ y, x.g p y ≤ B
  /-- the parts of one piece, weighted at one cube of its support -/
  weight : ∀ p, ∃ q ∈ x.sp p, ∑ T, s.wt q T * x.β p T ≤ 1
  /-- the size: the integral of the product of the bounds of any set of pieces against the inflated Gaussian -/
  mass : ∀ b : Finset P, gMass C (labs cb (b.biUnion x.sp)) (1 + η) (fun y => ∏ p ∈ b, x.g p y) ≤ ∏ p ∈ b, x.a p
  /-- summable and small -/
  sums : ∀ q, ∑ p ∈ univ.filter (fun p => p ≠ o ∧ q ∈ x.sp p), x.a p * Real.exp (κ₀ * ((x.sp p).card : ℝ) + 2 * γ * (x.len p : ℝ)) ≤ ε

/-- the integral of the Gaussian with all pieces except `o`; the same with the function `F o`; their quotient. -/
def PData.Z {s : Sys Q} {P : Type} [Fintype P] (x : PData s L P) (C : Matrix L L ℝ) (o : P) (ω : s.Om) : ℂ :=
  gE C fun y => ∏ p ∈ univ.erase o, (1 + x.F p y ω)
def PData.N {s : Sys Q} {P : Type} [Fintype P] (x : PData s L P) (C : Matrix L L ℝ) (o : P) (ω : s.Om) : ℂ :=
  gE C fun y => x.F o y ω * ∏ p ∈ univ.erase o, (1 + x.F p y ω)
def PData.Ex {s : Sys Q} {P : Type} [Fintype P] (x : PData s L P) (C : Matrix L L ℝ) (o : P) (ω : s.Om) : ℂ := x.N C o ω / x.Z C o ω

/-- **The one-point theorem.** -/
def OnePoint : Prop := ∀ (c₁ c₂ K ν η A γ : ℝ) (n₀ : ℕ), 0 < c₁ → c₁ ≤ c₂ → 0 ≤ K → 0 < ν → 0 < η → η ≤ 1 → 1 ≤ A → 0 ≤ γ → 8 * γ ≤ ν →
  ∃ κ₀ ε₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < ε₀ ∧ 0 < C₀ ∧
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q) (C : Matrix L L ℝ), Cubes Q d →
      (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) → CovClass d cb C c₁ c₂ K ν →
      ∀ s : Sys Q, s.Lip d A γ → ∀ (P : Type) [Fintype P] (x : PData s L P) (o : P) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → x.OK d cb C o η κ₀ γ ε →
        (∀ ω, x.Z C o ω ≠ 0) ∧ ∀ q₀ ∈ x.sp o,
          s.NB q₀ (x.Ex C o) (C₀ * x.a o * Real.exp (κ₀ * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ))) ∧
          s.NB q₀ (fun ω => x.Ex C o ω - gE C fun y => x.F o y ω) (C₀ * ε * x.a o * Real.exp (κ₀ * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)))

end

end PaperLean
