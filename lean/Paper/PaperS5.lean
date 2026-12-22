import ShipMain

/-!
# Sections 7 and 10 of the paper: the exact formula, stated in Lean

Everything here is stated straight from Section 7 of the paper.
`Comps`  : 7.1, the components of the removed regions, their sets, labels, marks and removed variables.
`Expo`   : 7.1, the factors Φ_c, the quadratic form, the terms g of formula (7.1).
`act`, `dens`, `fam`, `intStr` : the exponent (7.1), the density of a structure, the structures with marks B, their integral.
`Piece`, `psupp`, `prem`, `phi` : 7.2, the pieces and the function (7.2) of a cluster.
`TheoremB`, `GoodOfBounds` : Theorem B and Section 10, as statements; their proofs are in their own files.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas
open RecB.GenPK80.GTiIface (dVar)

namespace PaperLean

noncomputable section

variable {R : ℕ} [NeZero R]

/-- 7.1: the components at unit scale, on the torus of `R³` unit cubes. -/
structure Comps (R : ℕ) [NeZero R] where
  /-- the components -/
  C : Type
  fC : Fintype C
  /-- `𝒲(c)`, the enlarged set of cubes of `c` -/
  W : C → Finset (Cube R)
  /-- `supp(c)`, which is `𝒲(c)` enlarged by `40 r` -/
  S : C → Finset (Cube R)
  /-- `H_c`, the removed labels -/
  H : C → Finset (A0Var R)
  /-- the marks of `c`: the observable boxes that it contains -/
  mark : C → Finset (Fin 2)
  /-- `Box_a`, `Box_b` -/
  box : Fin 2 → Finset (Cube R)
  /-- «separated» -/
  sep : C → C → Prop
  /-- `w_c`, the removed variables of all levels, with their measure -/
  Om : C → Type
  mO : ∀ c, MeasureSpace (Om c)
  sO : ∀ c, SigmaFinite (volume : Measure (Om c))
  nO : ∀ c, Nonempty (Om c)
  W_ne : ∀ c, (W c).Nonempty
  W_sub : ∀ c, W c ⊆ S c
  H_sub : ∀ c, H c ⊆ lab (W c)
  box_ne : ∀ i, (box i).Nonempty
  box_disj : ∀ i j, i ≠ j → Disjoint (box i) (box j)
  box_sub : ∀ c, ∀ i ∈ mark c, box i ⊆ W c
  sep_symm : ∀ c c', sep c c' → sep c' c
  sep_disj : ∀ c c', sep c c' → Disjoint (W c) (W c')
  /-- two different components that are not separated share a cube of their supports (this is why `supp(c)` is enlarged) -/
  share : ∀ c c', c ≠ c' → ¬ sep c c' → ¬ Disjoint (S c) (S c')

attribute [instance] Comps.fC Comps.mO Comps.sO Comps.nO

/-- a family of separated components. -/
def Comps.Sep (K : Comps R) (σ : Finset K.C) : Prop := ∀ c ∈ σ, ∀ c' ∈ σ, c ≠ c' → K.sep c c'

/-- `𝒲(σ)` and `H(σ)`. -/
def Comps.WW (K : Comps R) (σ : Finset K.C) : Finset (Cube R) := σ.biUnion K.W
def Comps.HH (K : Comps R) (σ : Finset K.C) : Finset (A0Var R) := σ.biUnion K.H

/-- the structures with the marks `B`: families of separated components that contain exactly the boxes of `B`. -/
def Comps.fam (K : Comps R) (B : Finset (Fin 2)) : Finset (Finset K.C) :=
  univ.filter fun σ => K.Sep σ ∧ σ.biUnion K.mark = B

/-- the components of `σ` that contain a cube of `q`. -/
def Comps.hit (K : Comps R) (σ : Finset K.C) (q : Finset (Cube R)) : Finset K.C := σ.filter fun c => ¬ Disjoint (K.W c) q

/-- `(q, A)` is a tie of the structure `σ`: `|q| ≥ 1`, `|q| + |A| ≥ 2`, the cubes of `q` lie in the sets `𝒲` of `|q|` different
    components of `σ`, and `A` lies outside `𝒲(σ)`. -/
def Comps.IsTie (K : Comps R) (σ : Finset K.C) (q A : Finset (Cube R)) : Prop :=
  q.Nonempty ∧ 2 ≤ q.card + A.card ∧ q ⊆ K.WW σ ∧ (K.hit σ q).card = q.card ∧ Disjoint A (K.WW σ)

/-- values of the removed variables of a family, continued by arbitrary values. -/
def Comps.extw (K : Comps R) (σ : Finset K.C) (w : ∀ c : σ, K.Om c) : ∀ c, K.Om c :=
  fun c => if h : c ∈ σ then w ⟨c, h⟩ else Classical.arbitrary _

/-- 7.1: the factors of a structure and the terms of the exponent. -/
structure Expo (K : Comps R) where
  /-- the Hessian of the main part at the vacuum -/
  Hs : Matrix (A0Var R) (A0Var R) ℝ
  /-- the exponent of the empty structure at the vacuum -/
  q0 : ℝ
  /-- the window of the labels -/
  P : ℝ
  /-- `Φ_c` times the observables of the marks of `c` -/
  Phi : ∀ c : K.C, (A0Var R → ℝ) → K.Om c → ℂ
  /-- `g({c}, ∅)` -/
  gS : ∀ c : K.C, (A0Var R → ℝ) → K.Om c → ℝ
  /-- `g(∅, A)` -/
  gR : Finset (Cube R) → (A0Var R → ℝ) → ℝ
  /-- `g(q, A)`, read in the family `J` of the components that contain the cubes of `q` -/
  gT : Finset (Cube R) → Finset (Cube R) → Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → ℝ
  /-- what the functions read -/
  Phi_reads : ∀ c w x x', (∀ u ∈ lab (K.W c) \ K.H c, x u = x' u) → Phi c x w = Phi c x' w
  gS_reads : ∀ c w x x', (∀ u ∈ lab (K.W c) \ K.H c, x u = x' u) → gS c x w = gS c x' w
  gR_reads : ∀ A x x', (∀ u ∈ lab A, x u = x' u) → gR A x = gR A x'
  gT_reads : ∀ q A J x x' w w', (∀ u ∈ lab (K.WW J ∪ A) \ K.HH J, x u = x' u) → (∀ c ∈ J, w c = w' c) →
    gT q A J x w = gT q A J x' w'
  /-- measurable in the labels and the removed variables together -/
  Phi_meas : ∀ c, Measurable fun p : (A0Var R → ℝ) × K.Om c => Phi c p.1 p.2
  gS_meas : ∀ c, Measurable fun p : (A0Var R → ℝ) × K.Om c => gS c p.1 p.2
  gR_meas : ∀ A, Measurable (gR A)
  gT_meas : ∀ q A J, Measurable fun p : (A0Var R → ℝ) × (∀ c, K.Om c) => gT q A J p.1 p.2
  /-- the windows of the retained labels over `𝒲(c)` are factors of `Φ_c` -/
  Phi_win : ∀ c x w, Phi c x w ≠ 0 → ∀ u ∈ lab (K.W c) \ K.H c, |x u| ≤ P

variable {K : Comps R}

/-- `χ_u`. -/
def Expo.chi (E : Expo K) (x : A0Var R → ℝ) (u : A0Var R) : ℝ := if |x u| ≤ E.P then 1 else 0

/-- (7.1): the exponent of the structure `σ`. -/
def Expo.act (E : Expo K) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℝ :=
  E.q0 + 1 / 2 * (x ⬝ᵥ (E.Hs *ᵥ x))
    + ∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A (K.WW σ), E.gR A x
    + ∑ c ∈ σ, E.gS c x (w c)
    + ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, E.gT p.1 p.2 (K.hit σ p.1) x w

/-- 7.1: the density of level `N` of the structure `σ`: `∏ Φ_c · ∏ χ_u · exp(-Act)`, the second product over the labels outside
    all `𝒲(c)`. -/
def Expo.dens (E : Expo K) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℂ :=
  (∏ c ∈ σ, E.Phi c x (w c)) * ((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) * (Real.exp (-E.act σ x w) : ℂ)

/-- the integral of the structure `σ` over the retained labels and the removed variables; the removed labels stand at `0`. -/
def Expo.intStr (E : Expo K) (σ : Finset K.C) : ℂ :=
  ∫ x : (↥(univ \ K.HH σ) → ℝ), ∫ w : (∀ c : σ, K.Om c), E.dens σ (PRF1P.ext (univ \ K.HH σ) x) (K.extw σ w)

/-! ## 7.2 the pieces -/

/-- components, residues, ties, defects. -/
abbrev Piece (K : Comps R) : Type :=
  K.C ⊕ {A : Finset (Cube R) // A.Nonempty} ⊕
    {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card} ⊕ A0Var R

/-- the supports: marks have their boxes. -/
def psupp (K : Comps R) : Fin 2 ⊕ Piece K → Finset (Cube R)
  | Sum.inl i => K.box i
  | Sum.inr (Sum.inl c) => K.S c
  | Sum.inr (Sum.inr (Sum.inl A)) => A.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => p.1.1 ∪ p.1.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => {own u}

/-- a component removes its labels, all other pieces and the marks remove nothing. -/
def prem (K : Comps R) : Fin 2 ⊕ Piece K → Finset (A0Var R)
  | Sum.inr (Sum.inl c) => K.H c
  | _ => ∅

variable (b : Finset (Fin 2 ⊕ Piece K))

/-- the components, residues, ties, defects and marks of a set of pieces. -/
def cps : Finset K.C := univ.filter fun c => Sum.inr (Sum.inl c) ∈ b
def rss : Finset {A : Finset (Cube R) // A.Nonempty} := univ.filter fun A => Sum.inr (Sum.inr (Sum.inl A)) ∈ b
def tis : Finset {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card} :=
  univ.filter fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) ∈ b
def dfs : Finset (A0Var R) := univ.filter fun u => Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) ∈ b
def mks : Finset (Fin 2) := univ.filter fun i => Sum.inl i ∈ b

/-- the body: the union of the supports of the components, residues and ties. -/
def body : Finset (Cube R) :=
  (cps b).biUnion K.S ∪ (rss b).biUnion (fun A => A.1) ∪ (tis b).biUnion (fun p => p.1.1 ∪ p.1.2)

/-- 7.2: a set of pieces is legal. -/
def Legal : Prop :=
  K.Sep (cps b) ∧ mks b = (cps b).biUnion K.mark ∧ (∀ A ∈ rss b, Disjoint A.1 (K.WW (cps b))) ∧
    (∀ p ∈ tis b, K.IsTie (cps b) p.1.1 p.1.2) ∧ ∀ u ∈ dfs b, own u ∉ body b

/-- (7.2): the function of a set of pieces. -/
def Expo.phi (E : Expo K) (b : Finset (Fin 2 ⊕ Piece K)) (x : A0Var R → ℝ) : ℂ :=
  if Legal b then
    ((∏ u ∈ dfs b, (E.chi x u - 1) : ℝ) : ℂ) * ((∏ u ∈ lab (body b) \ lab (K.WW (cps b)), E.chi x u : ℝ) : ℂ) *
      ∫ w : (∀ c : cps b, K.Om c),
        (∏ c : cps b, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ)) *
          ((∏ A ∈ rss b, (Real.exp (-E.gR A.1 x) - 1) : ℝ) : ℂ) *
          ((∏ p ∈ tis b, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit (cps b) p.1.1) x (K.extw (cps b) w)) - 1) : ℝ) : ℂ)
  else 0

/-- what makes all sums and integrals converge: on the windows each factor `Φ_c exp(-g({c},∅))` has an integrable bound, the terms of
    residues are bounded where the labels are in their windows, and the terms of ties where moreover no `Φ_c` vanishes. -/
structure Expo.Conv (E : Expo K) : Prop where
  comp : ∀ c, ∃ m : K.Om c → ℝ, Integrable m ∧ ∀ x w, ‖E.Phi c x w‖ * Real.exp (-E.gS c x w) ≤ m w
  res : ∀ A, A.Nonempty → ∃ B : ℝ, ∀ x, (∀ u ∈ lab A, |x u| ≤ E.P) → |E.gR A x| ≤ B
  tie : ∀ σ q A, K.Sep σ → K.IsTie σ q A → ∃ B : ℝ, ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ u ∈ lab A, |x u| ≤ E.P) →
    |E.gT q A (K.hit σ q) x w| ≤ B

/-- **Theorem B** (Section 7.3), as a statement. For every joining distance `D` the sum over the structures is the partition function of the gas,
    with one constant for all sets `B` of marks. -/
def TheoremB : Prop :=
  ∀ (R : ℕ) [NeZero R] (K : Comps R) (E : Expo K), E.Conv → E.Hs.PosDef → ∀ (D : ℕ) (B : Finset (Fin 2)),
    ∑ σ ∈ K.fam B, E.intStr σ =
      ((Real.exp (-E.q0) * ∫ x : A0Var R → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (E.Hs *ᵥ x))) : ℝ) : ℂ) *
        ZB D E.Hs (psupp K) (prem K) E.phi B


/-! ## Section 10: the conditions of the definition, from Lemma 8.1, Lemma 8.2 and Theorem C -/

/-- the length of the shortest graph that connects the cubes of `A`, the length of an edge being the distance of its two cubes in the
    maximum norm. -/
def treeLen (A : Finset (Cube R)) : ℕ :=
  sInf {n | ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 = n ∧
    ∀ z ∈ A, ∀ y ∈ A, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y}

/-- Section 9: `f_c`, the function of the component alone, integrated over its removed variables. -/
def Expo.fc (E : Expo K) (c : K.C) (x : A0Var R → ℝ) : ℝ := ∫ w : K.Om c, ‖E.Phi c x w‖ * Real.exp (-E.gS c x w)

/-- what Sections 6, 8 and 9 deliver at unit scale. `μ, Λ, Kd, ν` : the form `Hess` (Lemma 6.6 (iii)); `κ'`, `Cq`, `θ` : Lemmas 8.1
    and 8.2; `η`, `cm`, `pc` : Theorem C, the factors of the marks and the price of the rest of a component; `len` : the length of a graph for the
    support of a component; `τ` : everything that has to be small or large for large `ℓ`. -/
structure Expo.Bounds (E : Expo K) (μ Λ Kd ν κ' Cq κ₀ η τ : ℝ) (cm : Fin 2 → ℝ) : Prop where
  /-- Lemma 6.6 (iii) -/
  symm : E.Hs.IsSymm
  floor : ∀ y : A0Var R → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (E.Hs *ᵥ y)
  ceil : ∀ y : A0Var R → ℝ, y ⬝ᵥ (E.Hs *ᵥ y) ≤ Λ * (y ⬝ᵥ y)
  decay : ∀ u v, |E.Hs⁻¹ u v| ≤ Kd * Real.exp (-ν * (dVar u v : ℝ))
  /-- the window is large -/
  P_large : 1 / τ ≤ E.P
  /-- separated components are far from each other -/
  sep_far : ∀ c c', K.sep c c' → ∀ z ∈ K.W c, ∀ y ∈ K.W c', 1 / τ ≤ (dT z y : ℝ)
  /-- Lemmas 8.1 and 8.2, with one small number `θ` -/
  small : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ τ ∧
    (∀ A, A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ E.P) → |E.gR A x| ≤ θ ^ A.card * Real.exp (-κ' * (treeLen A : ℝ))) ∧
    (∀ σ q A, K.Sep σ → K.IsTie σ q A → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ u ∈ lab A, |x u| ≤ E.P) →
      |E.gT q A (K.hit σ q) x w| ≤ Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)))
  /-- Theorem C, and the sum over the shapes of the components (9.7, 10.2) -/
  cm_nonneg : ∀ i, 0 ≤ cm i
  comps : ∃ (pc : K.C → ℝ) (len : K.C → ℕ), (∀ c, 0 ≤ pc c) ∧
    (∀ σ, K.Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 * η →
      pinMass E.Hs (lab (K.WW σ)) (K.HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤ ∏ c ∈ σ, ((∏ i ∈ K.mark c, cm i) * pc c)) ∧
    (∀ c, ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 ≤ len c ∧ ∀ z ∈ K.S c, ∀ y ∈ K.S c,
      Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y) ∧
    (∀ z : Cube R, ∑ c with z ∈ K.S c, pc c * (1 + 2 * η) ^ (2 * (K.W c).card) *
      Real.exp (κ₀ * (((K.S c).card : ℝ) + (len c : ℝ))) ≤ τ)

/-- 10.3: the functions after the rescaling `x → Λ^(1/2) x` of the labels, which makes the form at most `1`; the delta functions of the removed
    labels give the factor. -/
def Expo.phiR (E : Expo K) (Λ : ℝ) (b : Finset (Fin 2 ⊕ Piece K)) (x : A0Var R → ℝ) : ℂ :=
  ((Real.sqrt Λ ^ (pins (prem K) b).card : ℝ) : ℂ) * E.phi b (fun u => (Real.sqrt Λ)⁻¹ * x u)

/-- **Section 10**, as a statement. For every class and every size there is a `τ > 0` such that the bounds with this `τ` make the pieces of 7.2 a
    gas in the sense of Definition 2.1, for every joining distance. -/
def GoodOfBounds : Prop :=
  ∀ {μ Λ Kd ν κ' Cq κ₀ η ε : ℝ}, 0 < μ → μ ≤ Λ → 1 ≤ Λ → 0 < ν → 0 < κ' → 1 ≤ Cq → 0 < κ₀ → κ₀ ≤ κ' / 16 → 0 < η → η ≤ 1 / 2 → 0 < ε →
    ∀ D : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ (R : ℕ) [NeZero R] (K : Comps R) (E : Expo K) (cm : Fin 2 → ℝ), E.Conv →
      E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm →
        ∃ (a : Piece K → ℝ) (len : Piece K → ℕ),
          Good (μ / Λ) (Λ * Kd) ν κ₀ η ε D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) cm a len

/-- a change of variables in the Gaussian moment with removed labels. -/
theorem gmom_rescale (Q : Matrix (A0Var R) (A0Var R) ℝ) {s : ℝ} (hs : 0 < s) (H : Finset (A0Var R)) (f g : (A0Var R → ℝ) → ℂ)
    (hfg : ∀ x, f x = ((s ^ H.card : ℝ) : ℂ) * g (fun u => s⁻¹ * x u)) : gmom ((s ^ 2)⁻¹ • Q) H f = gmom Q H g := by
  have hsn : s ≠ 0 := hs.ne'
  have hq : ∀ {V : Type} [Fintype V] (M : Matrix V V ℝ) (x : V → ℝ),
      x ⬝ᵥ (((s ^ 2)⁻¹ • M) *ᵥ x) = (s⁻¹ • x) ⬝ᵥ (M *ᵥ (s⁻¹ • x)) := by
    intro V _ M x
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    field_simp
  have h1 : ∫ x : A0Var R → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (((s ^ 2)⁻¹ • Q) *ᵥ x))) =
      s ^ Fintype.card (A0Var R) * ∫ x : A0Var R → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (Q *ᵥ x))) := by
    have h := Measure.integral_comp_inv_smul (volume : Measure (A0Var R → ℝ)) (fun x => Real.exp (-(1 / 2) * (x ⬝ᵥ (Q *ᵥ x)))) s
    rw [Module.finrank_fintype_fun_eq_card, abs_of_pos (pow_pos hs _), smul_eq_mul] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hq]
  have h2 : ∫ x : (↥(univ \ H) → ℝ), (Real.exp (-(1 / 2) * (x ⬝ᵥ ((((s ^ 2)⁻¹ • Q).submatrix Subtype.val Subtype.val) *ᵥ x))) : ℂ) *
        f (PRF1P.ext (univ \ H) x) =
      ((s ^ Fintype.card (A0Var R) : ℝ) : ℂ) * ∫ x : (↥(univ \ H) → ℝ),
        (Real.exp (-(1 / 2) * (x ⬝ᵥ ((Q.submatrix Subtype.val Subtype.val) *ᵥ x))) : ℂ) * g (PRF1P.ext (univ \ H) x) := by
    have h := Measure.integral_comp_inv_smul (volume : Measure (↥(univ \ H) → ℝ))
      (fun x => (Real.exp (-(1 / 2) * (x ⬝ᵥ ((Q.submatrix Subtype.val Subtype.val) *ᵥ x))) : ℂ) * g (PRF1P.ext (univ \ H) x)) s
    rw [Module.finrank_fintype_fun_eq_card, abs_of_pos (pow_pos hs _)] at h
    have hc : Fintype.card (A0Var R) = H.card + Fintype.card ↥(univ \ H) := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ]
      have := Finset.card_le_univ H
      omega
    rw [hc, pow_add, Complex.ofReal_mul, mul_assoc, ← Complex.real_smul (x := s ^ Fintype.card ↥(univ \ H)), ← h, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have e1 : (fun u => s⁻¹ * PRF1P.ext (univ \ H) x u) = PRF1P.ext (univ \ H) (s⁻¹ • x) := by
      funext u
      unfold PRF1P.ext
      split_ifs with hu
      · rfl
      · exact mul_zero _
    have e2 : ((s ^ 2)⁻¹ • Q).submatrix (Subtype.val : ↥(univ \ H) → A0Var R) (Subtype.val : ↥(univ \ H) → A0Var R) =
        (s ^ 2)⁻¹ • Q.submatrix (Subtype.val : ↥(univ \ H) → A0Var R) (Subtype.val : ↥(univ \ H) → A0Var R) := rfl
    simp only [hfg, e1, e2, hq]
    ring
  unfold gmom
  rw [h1, h2]
  push_cast
  have h3 : ((s : ℂ) ^ Fintype.card (A0Var R)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hsn)
  rw [mul_inv]
  field_simp

/-- the clusters of `X` are the clusters of its pieces. -/
theorem mem_clusters {n : ℕ} {C : Type} (D : ℕ) (supp : Fin n ⊕ C → Finset (Cube R)) (X c : Finset (Fin n ⊕ C)) :
    c ∈ clusters D supp X ↔ ∃ p ∈ X, cluster D supp X p = c := by
  unfold clusters
  exact @Finset.mem_image _ _ _ _ _ _

/-- pieces of different clusters remove disjoint sets of labels. -/
theorem card_pins_clusters (K : Comps R) (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) :
    ∑ c ∈ clusters D (psupp K) X, (pins (prem K) c).card = (pins (prem K) X).card := by
  have hsub : ∀ p, prem K p ⊆ lab (psupp K p) := by
    intro p
    match p with
    | Sum.inl i => exact Finset.empty_subset _
    | Sum.inr (Sum.inl c) =>
      refine (K.H_sub c).trans fun u hu => ?_
      simp only [lab, mem_filter, mem_univ, true_and] at hu ⊢
      exact K.W_sub c hu
    | Sum.inr (Sum.inr (Sum.inl A)) => exact Finset.empty_subset _
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => exact Finset.empty_subset _
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => exact Finset.empty_subset _
  have hX : pins (prem K) X = (clusters D (psupp K) X).biUnion (pins (prem K)) := by
    ext u
    simp only [pins, mem_biUnion]
    constructor
    · rintro ⟨p, hp, hu⟩
      refine ⟨cluster D (psupp K) X p, ?_, p, Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩, hu⟩
      exact (mem_clusters D _ X _).mpr ⟨p, hp, rfl⟩
    · rintro ⟨c, hc, p, hp, hu⟩
      obtain ⟨p0, _, rfl⟩ := (mem_clusters D _ X _).mp hc
      exact ⟨p, (Finset.mem_filter.mp hp).1, hu⟩
  rw [hX, Finset.card_biUnion]
  intro c hc c' hc' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p', hp', hpu'⟩ := Finset.mem_biUnion.mp hu'
  refine hne (clusters_eq (psupp K) D hc hc' hp hp' ⟨own u, ?_, own u, ?_, ?_⟩)
  · exact (Finset.mem_filter.mp (hsub p hpu)).2
  · exact (Finset.mem_filter.mp (hsub p' hpu')).2
  · simp [RecB.GenPK80.GTiIface.cubeDist1]

/-- the rescaling does not change the partition functions. -/
theorem ZB_rescale (E : Expo K) {Λ : ℝ} (hΛ : 0 < Λ) (_hs : E.Hs.PosDef) (D : ℕ) (B : Finset (Fin 2)) :
    ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) B = ZB D E.Hs (psupp K) (prem K) E.phi B := by
  unfold ZB cweight
  refine Finset.sum_congr rfl fun Γ _ => ?_
  split_ifs with h
  · rfl
  have hs2 : Λ⁻¹ = (Real.sqrt Λ ^ 2)⁻¹ := by rw [Real.sq_sqrt hΛ.le]
  rw [hs2]
  refine gmom_rescale E.Hs (Real.sqrt_pos.mpr hΛ) _ _ _ fun x => ?_
  unfold Expo.phiR
  rw [Finset.prod_mul_distrib, ← card_pins_clusters K D (B.disjSum Γ), ← Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod]


/-! ## Theorem A from the facts at unit scale -/

/-- what Sections 4 to 9 deliver for one pair `δ₀, ℓ`: for every number `N ≥ N₀` of steps, every observable, every time shift and every large
    torus there are components and factors with the bounds of `Expo.Bounds`, such that the three expectations of Theorem A are the
    quotients of the sums over the structures. -/
def UnitScale [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ) (μ Λ Kd ν κ' Cq κ₀ η τ : ℝ) : Prop :=
  ∃ (N₀ : ℕ) (M₀ : ℕ → ℕ) (δm : ℕ → ℕ → ℝ) (Cm : ℝ), (∀ N n : ℕ, |δm N n| ≤ Cm / 5 ^ N) ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ F : HiggsIF.Cfg ℤ → ℂ, HiggsIF.IsBBL F → PR31CC.CurvComb F → IsPosTime F →
      ∃ (cm : Fin 2 → ℝ) (v s : ℕ), ∀ q : ℕ, s < q * j → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], j ∣ M → M₁ ≤ M → M₀ N ≤ M →
        ∃ (K : Comps M) (E : Expo K), E.Conv ∧ E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm ∧
          (∀ i, (K.box i).card ≤ v) ∧ (∀ z ∈ K.box 0, ∀ y ∈ K.box 1, q * j ≤ dT z y + s) ∧
          ShipMain.torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (NewLeanGen.Theta0 F) =
            (∑ σ ∈ K.fam {0}, E.intStr σ) / ∑ σ ∈ K.fam ∅, E.intStr σ ∧
          ShipMain.torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N)) (NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F) =
            (∑ σ ∈ K.fam {1}, E.intStr σ) / ∑ σ ∈ K.fam ∅, E.intStr σ ∧
          ShipMain.torusMean δ₀ hδ ℓ N M (δm N (M * 5 ^ N))
              (fun ω => NewLeanGen.Theta0 F ω * NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) F ω) =
            (∑ σ ∈ K.fam univ, E.intStr σ) / ∑ σ ∈ K.fam ∅, E.intStr σ

/-- a symmetric form with a positive floor is positive definite. -/
theorem posDef_of_floor {Q : Matrix (A0Var R) (A0Var R) ℝ} {μ : ℝ} (hμ : 0 < μ) (hs : Q.IsSymm)
    (hf : ∀ y : A0Var R → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)) : Q.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs) fun y hy => ?_
  have h1 : 0 < y ⬝ᵥ y := by
    have h2 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    refine lt_of_le_of_ne h2 fun h3 => hy ?_
    exact dotProduct_self_eq_zero.mp h3.symm
  have : star y = y := by funext i; simp
  rw [this]
  exact lt_of_lt_of_le (mul_pos hμ h1) (hf y)

/-- the Gaussian integral of a positive definite form is positive. -/
theorem gauss_pos {Q : Matrix (A0Var R) (A0Var R) ℝ} (hQ : Q.PosDef) :
    0 < ∫ x : A0Var R → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (Q *ᵥ x))) := by
  have h1 := PRF1P.pdens_integral_P1AS5 (Q⁻¹) hQ.inv
  have h2 : (Q⁻¹)⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)
  have h3 : (0 : ℝ) ≤ ∫ x : A0Var R → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (Q *ᵥ x))) := integral_nonneg fun _ => (Real.exp_pos _).le
  refine lt_of_le_of_ne h3 fun h4 => ?_
  unfold PRF1P.pdens at h1
  rw [h2, integral_const_mul, ← h4, mul_zero] at h1
  exact zero_ne_one h1

end

end PaperLean
