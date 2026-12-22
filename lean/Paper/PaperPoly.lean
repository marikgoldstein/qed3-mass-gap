import ShipMain

/-!
# The algebra of one step: functions of finitely many parameters with one norm for every cube

A SYSTEM is a finite set of parameters (complex displacements of the fields at a cube, the presence of a region, a
complex constant field, ...) with a weight `wt q T ≥ 1` for every cube `q` and every set `T` of parameters. A function `F` of the parameters has norm at
most `B` at the cube `q` if it is a sum of functions `f T` that read the parameters in `T` only, with `∑ wt q T * sup |f T| ≤ B`. These are Banach algebras of
functions; the norms at two cubes differ by the factor `A exp(γ d(q,q'))`. Decay of mixed differences in the positions of the parameters is built into the weights.
Second part: the ratio of two partition functions of a polymer system with activities in such an algebra (the Kotecky-Preiss bound, by induction).
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- a finite system of parameters over a set `Q` of cubes. -/
structure Sys (Q : Type) where
  I : Type
  fI : Fintype I
  D : I → Type
  wt : Q → Finset I → ℝ
  wt_empty : ∀ q, wt q ∅ = 1
  one_le : ∀ q T, 1 ≤ wt q T
  wt_mono : ∀ q S T, S ⊆ T → wt q S ≤ wt q T
  wt_union : ∀ q S T, wt q (S ∪ T) ≤ wt q S * wt q T

attribute [instance] Sys.fI

variable {Q : Type}

/-- the values of all parameters. -/
abbrev Sys.Om (s : Sys Q) : Type := ∀ i : s.I, s.D i

/-- the function reads the parameters in `T` only. -/
def Sys.Reads (s : Sys Q) (T : Finset s.I) (f : s.Om → ℂ) : Prop := ∀ ω ω' : s.Om, (∀ i ∈ T, ω i = ω' i) → f ω = f ω'

/-- `F` has norm at most `B` at the cube `q`. -/
def Sys.NB (s : Sys Q) (q : Q) (F : s.Om → ℂ) (B : ℝ) : Prop :=
  ∃ (f : Finset s.I → s.Om → ℂ) (b : Finset s.I → ℝ), (∀ T, 0 ≤ b T ∧ s.Reads T (f T)) ∧ (∀ T ω, ‖f T ω‖ ≤ b T) ∧ (∀ ω, F ω = ∑ T, f T ω) ∧
    ∑ T, s.wt q T * b T ≤ B

/-- the norms at two cubes. -/
def Sys.Lip (s : Sys Q) (d : Q → Q → ℕ) (A γ : ℝ) : Prop := ∀ q q' T, s.wt q T ≤ A * Real.exp (γ * (d q q' : ℝ)) * s.wt q' T

/-- the calculus of the norms. -/
def NBCalc : Prop := ∀ {Q : Type} (s : Sys Q) (q : Q),
  (∀ (F : s.Om → ℂ) (B : ℝ), s.NB q F B → 0 ≤ B ∧ ∀ ω, ‖F ω‖ ≤ B) ∧
  (∀ (F : s.Om → ℂ) (B B' : ℝ), s.NB q F B → B ≤ B' → s.NB q F B') ∧
  (∀ (T : Finset s.I) (F : s.Om → ℂ) (M : ℝ), 0 ≤ M → s.Reads T F → (∀ ω, ‖F ω‖ ≤ M) → s.NB q F (s.wt q T * M)) ∧
  (∀ (F G : s.Om → ℂ) (A B : ℝ), s.NB q F A → s.NB q G B → s.NB q (fun ω => F ω + G ω) (A + B) ∧ s.NB q (fun ω => F ω * G ω) (A * B)) ∧
  (∀ (F : s.Om → ℂ) (c : ℂ) (B : ℝ), s.NB q F B → s.NB q (fun ω => c * F ω) (‖c‖ * B)) ∧
  (∀ {ι : Type} (J : Finset ι) (F : ι → s.Om → ℂ) (B : ι → ℝ), (∀ i ∈ J, s.NB q (F i) (B i)) →
    s.NB q (fun ω => ∑ i ∈ J, F i ω) (∑ i ∈ J, B i) ∧ s.NB q (fun ω => ∏ i ∈ J, F i ω) (∏ i ∈ J, B i)) ∧
  (∀ (F : ℕ → s.Om → ℂ) (B : ℕ → ℝ), (∀ n, s.NB q (F n) (B n)) → Summable B → s.NB q (fun ω => ∑' n, F n ω) (∑' n, B n)) ∧
  (∀ (F : s.Om → ℂ) (B : ℝ), s.NB q F B → s.NB q (fun ω => Complex.exp (F ω)) (Real.exp B) ∧
    s.NB q (fun ω => Complex.exp (F ω) - 1) (Real.exp B - 1)) ∧
  ∀ (F : s.Om → ℂ) (B : ℝ), s.NB q F B → B < 1 → (∀ ω, 1 - F ω ≠ 0) ∧ s.NB q (fun ω => (1 - F ω)⁻¹) (1 - B)⁻¹

/-- the change of the cube, and the bound of mixed differences: for `T` a set of parameters and two values `ω`, `ω'` the alternating sum of `F` over the
    subsets of `T` at which `ω'` stands is at most `2^|T| B / wt q T`. -/
def NBMove : Prop := ∀ {Q : Type} (s : Sys Q),
  (∀ (d : Q → Q → ℕ) (A γ : ℝ), 0 ≤ A → s.Lip d A γ → ∀ q q' (F : s.Om → ℂ) (B : ℝ), s.NB q' F B → s.NB q F (A * Real.exp (γ * (d q q' : ℝ)) * B)) ∧
  ∀ (q : Q) (F : s.Om → ℂ) (B : ℝ), s.NB q F B → ∀ (T : Finset s.I) (ω ω' : s.Om),
    ‖∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * F (fun i => if i ∈ S then ω' i else ω i)‖ * s.wt q T ≤ 2 ^ T.card * B

/-- integrals: if the integrand is a sum of parts that read few parameters and have integrable bounds, the integral has the integrated norm. -/
def NBInt : Prop := ∀ {Q α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (s : Sys Q) (q : Q) (g : Finset s.I → α → s.Om → ℂ)
    (b : Finset s.I → α → ℝ), (∀ T x, s.Reads T (g T x)) → (∀ T ω, MeasureTheory.AEStronglyMeasurable (fun x => g T x ω) μ) →
    (∀ T, MeasureTheory.Integrable (b T) μ) → (∀ T x, 0 ≤ b T x) → (∀ T x ω, ‖g T x ω‖ ≤ b T x) →
      s.NB q (fun ω => ∫ x, ∑ T, g T x ω ∂μ) (∑ T, s.wt q T * ∫ x, b T x ∂μ)

/-! ## polymers with activities in the algebra -/

/-- the partition function of the polymers in `Λ` for the incompatibility relation `inc`: the sum over the sets of pairwise compatible polymers. -/
def polyZ {P Ω : Type} (inc : P → P → Prop) (z : P → Ω → ℂ) (Λ : Finset P) (ω : Ω) : ℂ :=
  ∑ A ∈ Λ.powerset.filter (fun A => ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → ¬ inc X Y), ∏ X ∈ A, z X ω

/-- **The ratio of partition functions.** Every polymer `X` has a finite set `c X` of cubes, a bound `ρ X` of its activity in the norm of each of these cubes, and
    a number `M X`, the cost of bringing functions that sit at the cubes of `c X` to one of them (it is paid once, not once per function). If `X` and `Y` are
    incompatible, then `Y` is near a cube of `X`, and from a cube of `Y` to that cube the norm changes by the factor `t` at most. If for every cube
    `2 ∑_{Y near z} t ρ Y M Y exp(a |c Y|) ≤ a`, then no partition function vanishes, and the partition function without the polymers that are incompatible
    with `X`, divided by the full one, has norm at most `M X exp(a |c X|)` at every cube of `X`. -/
def RatioBound : Prop := ∀ {Q P : Type} [Fintype P] (s : Sys Q) (inc : P → P → Prop) (z : P → s.Om → ℂ) (c : P → Finset Q) (nr : Q → P → Prop)
    (ρ M : P → ℝ) (t a : ℝ),
  (∀ X, inc X X) → (∀ X Y, inc X Y → inc Y X) → (∀ X, 0 ≤ ρ X) → (∀ X, 1 ≤ M X) → 1 ≤ t → 0 ≤ a →
  (∀ X, ∀ q ∈ c X, s.NB q (z X) (ρ X)) →
  (∀ X Y, inc X Y → ∃ q ∈ c X, nr q Y) →
  (∀ q Y, nr q Y → ∃ q' ∈ c Y, ∀ (F : s.Om → ℂ) (B : ℝ), s.NB q' F B → s.NB q F (t * B)) →
  (∀ X, ∀ (H : Q → s.Om → ℂ) (B : Q → ℝ), (∀ q ∈ c X, s.NB q (H q) (B q)) → ∀ q₀ ∈ c X, s.NB q₀ (fun ω => ∏ q ∈ c X, H q ω) (M X * ∏ q ∈ c X, B q)) →
  (∀ Y, t * ρ Y * M Y * Real.exp (a * ((c Y).card : ℝ)) ≤ 1 / 2) →
  (∀ q, 2 * ∑ Y ∈ univ.filter (nr q), t * ρ Y * M Y * Real.exp (a * ((c Y).card : ℝ)) ≤ a) →
    ∀ Λ : Finset P, (∀ ω, polyZ inc z Λ ω ≠ 0) ∧ ∀ X, ∀ q₀ ∈ c X,
      s.NB q₀ (fun ω => polyZ inc z (Λ.filter fun Y => ¬ inc X Y) ω / polyZ inc z Λ ω) (M X * Real.exp (a * ((c X).card : ℝ))) ∧
      s.NB q₀ (fun ω => polyZ inc z (Λ.filter fun Y => ¬ inc X Y) ω / polyZ inc z Λ ω - 1) (M X * (Real.exp (a * ((c X).card : ℝ)) - 1))

/-- **Merging along a graph** (Lemma 0 of the one step theorem). Functions `H q` with norms `B q` at the cubes `q` of a finite set `c`, and a finite set `G` of edges that
    connects the cubes of `c` (it may pass through other cubes): at every cube of `c` the product has norm at most `∏ B q` times one factor `A exp(γ d(e))` for every edge `e` of `G`. -/
def Merge : Prop := ∀ {Q : Type} (s : Sys Q) (d : Q → Q → ℕ) (A γ : ℝ), 1 ≤ A → 0 ≤ γ → s.Lip d A γ → (∀ q q', d q q' = d q' q) →
  ∀ (c : Finset Q) (G : Finset (Q × Q)), (∀ q ∈ c, ∀ q' ∈ c, Relation.ReflTransGen (fun x y => (x, y) ∈ G ∨ (y, x) ∈ G) q q') →
    ∀ (H : Q → s.Om → ℂ) (B : Q → ℝ), (∀ q ∈ c, s.NB q (H q) (B q)) → ∀ q₀ ∈ c,
      s.NB q₀ (fun ω => ∏ q ∈ c, H q ω) ((∏ e ∈ G, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q ∈ c, B q)

/-- the same as a statement on the weights: the weight of a union of sets of parameters at one cube. -/
def MergeW : Prop := ∀ {Q : Type} (s : Sys Q) (d : Q → Q → ℕ) (A γ : ℝ), 1 ≤ A → 0 ≤ γ → s.Lip d A γ → (∀ q q', d q q' = d q' q) →
  ∀ (c : Finset Q) (G : Finset (Q × Q)), (∀ q ∈ c, ∀ q' ∈ c, Relation.ReflTransGen (fun x y => (x, y) ∈ G ∨ (y, x) ∈ G) q q') →
    ∀ (T : Q → Finset s.I), ∀ q₀ ∈ c, s.wt q₀ (c.biUnion T) ≤ (∏ e ∈ G, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q ∈ c, s.wt q (T q)

end

end PaperLean
