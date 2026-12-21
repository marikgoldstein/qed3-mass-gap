import PaperS5

/-!
# Section 8 of the paper (residues and ties are small) with the inversion (7.1): objects and statement

The exponent of level `N` is a sum of local terms `V t σ` (the main part without its quadratic form at the vacuum, the interactions `W_X`, the
long trees, the logarithms), one for each `t`, with the support `X t`; `σ` is the structure. (6.14), Lemma 6.5 (iv), (v) and Lemma 6.6 (iv)
bound their mixed differences: `Local.Hyp`. The statement `Section6` is: then the exponent has the form (7.1), and the residues and ties obey
Lemmas 8.1 and 8.2.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

variable {R : ℕ} [NeZero R]

/-- the labels over the cubes of `U` keep their values, all others are put to `0`. -/
def onC (U : Finset (Cube R)) (x : A0Var R → ℝ) : A0Var R → ℝ := fun u => if own u ∈ U then x u else 0

/-- the length of the shortest graph that joins the cubes of `Q` to the set `X`: together with `X`, taken as one point, it is connected. -/
def netLen (X Q : Finset (Cube R)) : ℕ :=
  sInf {n | ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 = n ∧
    ∀ z ∈ Q, ∃ y ∈ X, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G ∨ (s ∈ X ∧ t ∈ X)) y z}

/-- the choices of one cube in each set `S c`, `c ∈ J`, given as the set of the chosen cubes; `S` has pairwise disjoint values on `J`. -/
def transv {C : Type} (S : C → Finset (Cube R)) (J : Finset C) : Finset (Finset (Cube R)) :=
  univ.filter fun q => q ⊆ J.biUnion S ∧ ∀ c ∈ J, (q ∩ S c).card = 1

/-- the local terms of the exponent of level `N`. -/
structure Local (K : Comps R) where
  /-- the cubes over the regions of `c`; `H_c` are the labels over them -/
  Rm : K.C → Finset (Cube R)
  Rm_sub : ∀ c, Rm c ⊆ K.W c
  H_eq : ∀ c, K.H c = lab (Rm c)
  /-- the local terms -/
  T : Type
  fT : Fintype T
  X : T → Finset (Cube R)
  X_ne : ∀ t, (X t).Nonempty
  /-- the value of the term `t` in the structure `σ` -/
  V : T → Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → ℝ
  V_w : ∀ t σ x w w', (∀ c ∈ σ, w c = w' c) → V t σ x w = V t σ x w'
  /-- the labels over the removed cubes are part of the held data, not of `x` -/
  V_x : ∀ t σ x x' w, (∀ u, u ∉ K.HH σ → x u = x' u) → V t σ x w = V t σ x' w
  V_meas : ∀ t σ, Measurable fun p : (A0Var R → ℝ) × (∀ c, K.Om c) => V t σ p.1 p.2
  /-- the size of the term `t` in the structure `σ` and all its subfamilies -/
  k : Finset K.C → T → ℝ
  k_nonneg : ∀ σ t, 0 ≤ k σ t

attribute [instance] Local.fT

variable {K : Comps R}

/-- `R(J)`, the removed cubes of a family. -/
def Local.RR (L : Local K) (J : Finset K.C) : Finset (Cube R) := J.biUnion L.Rm

/-- the mixed difference of the term `t` over the presence of the components of `J` and over the labels of the cubes of `A`, in the presence
    of the components of `K₁`. Where a component of `J` is absent the labels over its removed cubes are `0`; the cubes of `A` that are
    not chosen have labels `0`. -/
def Local.mixed (L : Local K) (t : L.T) (K₁ J : Finset K.C) (A : Finset (Cube R)) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℝ :=
  ∑ K' ∈ J.powerset, ∑ A' ∈ A.powerset, (-1) ^ ((J \ K').card + (A \ A').card) *
    L.V t (K₁ ∪ K') (onC (univ \ (L.RR (J \ K') ∪ (A \ A'))) x) w

/-- the held data and the retained labels of a family are admissible: a condition on the labels over `𝒲(σ)` that are not removed and on the
    removed variables of `σ`; it contains the windows. -/
structure IsAdm (K : Comps R) (P : ℝ) (adm : Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → Prop) : Prop where
  win : ∀ σ x w, adm σ x w → ∀ u ∈ lab (K.WW σ) \ K.HH σ, |x u| ≤ P
  congr : ∀ σ x x' w w', (∀ u ∈ lab (K.WW σ) \ K.HH σ, x u = x' u) → (∀ c ∈ σ, w c = w' c) → adm σ x w → adm σ x' w'
  mono : ∀ σ σ' x w, σ' ⊆ σ → adm σ x w → adm σ' x w
  empty : ∀ x w, adm ∅ x w

/-- the bounds of the local terms. `P` : the window; `θ` : the factor of one label difference ((6.14), (6.15)); `c₀` : the decay in the network;
    `κ` : the weight; `C₀` : all other constants. -/
structure Local.Hyp (L : Local K) (adm : Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → Prop) (P C₀ θ c₀ κ : ℝ) : Prop where
  /-- (6.14): the sizes are summable, with the weight -/
  sumk : ∀ σ, K.Sep σ → ∀ z : Cube R,
    ∑ t with z ∈ L.X t, L.k σ t * Real.exp (κ * (((L.X t).card : ℝ) + (treeLen (L.X t) : ℝ))) ≤ C₀
  /-- Lemma 6.5 (iii): the value of a term that does not lie inside `𝒲(c)` for one component `c`. (Terms inside one `𝒲(c)` may be large: the changes
      of the quadratic form near `c`, the terms linear in `x` from the held data of `c`; they enter `g({c}, ∅)` only.) -/
  value : ∀ (t : L.T) (σ σ' : Finset K.C), K.Sep σ → σ' ⊆ σ → (∀ c ∈ σ, ¬ L.X t ⊆ K.W c) →
    ∀ x w, (∀ u, |x u| ≤ P) → adm σ' x w → |L.V t σ' x w| ≤ L.k σ t
  /-- (6.14), Lemma 6.5 (iv), (v), Lemma 6.6 (iv): mixed differences over regions that the support does not meet and over the labels of cubes; every
      region is reached at one of its cubes -/
  mixed : ∀ (t : L.T) (σ K₁ J : Finset K.C) (A : Finset (Cube R)), K.Sep σ → K₁ ∪ J ⊆ σ → Disjoint K₁ J →
    (∀ c ∈ J, Disjoint (L.X t) (K.W c)) → Disjoint A (K.WW (K₁ ∪ J)) → (J.Nonempty ∨ A.Nonempty) →
    ∀ x w, (∀ u, |x u| ≤ P) → adm (K₁ ∪ J) x w →
      |L.mixed t K₁ J A x w| ≤ ∑ q ∈ transv L.Rm J, C₀ ^ J.card * θ ^ A.card * Real.exp (-c₀ * (netLen (L.X t) (A ∪ q) : ℝ)) * L.k σ t

/-- the exponent of the structure `σ`, without the quadratic form: the sum of the local terms. -/
def Local.tot (L : Local K) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℝ := ∑ t, L.V t σ x w

/-- **Section 8 with the inversion (7.1)**, as a statement. For given constants there are `κ' > 0`, `Cq ≥ 1` such that the exponent of every structure is
    of the form (7.1), with functions that read what (7.1) says, and with the bounds of Lemma 8.1 (residues) and Lemma 8.2 (ties). -/
def Section6 : Prop :=
  ∀ {C₀ c₀ κ : ℝ}, 0 ≤ C₀ → 0 < c₀ → 0 < κ → ∃ κ' Cq : ℝ, 0 < κ' ∧ 1 ≤ Cq ∧
    ∀ (R : ℕ) [NeZero R] (K : Comps R) (L : Local K) (adm : Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → Prop) (P θ : ℝ),
      0 ≤ P → 0 ≤ θ → θ ≤ 1 → IsAdm K P adm → L.Hyp adm P C₀ θ c₀ κ →
        ∃ (gS : ∀ c : K.C, (A0Var R → ℝ) → K.Om c → ℝ) (gR : Finset (Cube R) → (A0Var R → ℝ) → ℝ)
          (gT : Finset (Cube R) → Finset (Cube R) → Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → ℝ),
          -- (7.1)
          (∀ σ, K.Sep σ → ∀ x w, L.tot σ x w = L.tot ∅ (fun _ => 0) w
            + ∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A (K.WW σ), gR A x
            + ∑ c ∈ σ, gS c x (w c)
            + ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, gT p.1 p.2 (K.hit σ p.1) x w) ∧
          -- what the functions read; measurability
          (∀ c w x x', (∀ u ∈ lab (K.W c) \ K.H c, x u = x' u) → gS c x w = gS c x' w) ∧
          (∀ A x x', (∀ u ∈ lab A, x u = x' u) → gR A x = gR A x') ∧
          (∀ q A J x x' w w', (∀ u ∈ lab (K.WW J ∪ A) \ K.HH J, x u = x' u) → (∀ c ∈ J, w c = w' c) → gT q A J x w = gT q A J x' w') ∧
          (∀ c, Measurable fun p : (A0Var R → ℝ) × K.Om c => gS c p.1 p.2) ∧ (∀ A, Measurable (gR A)) ∧
          (∀ q A J, Measurable fun p : (A0Var R → ℝ) × (∀ c, K.Om c) => gT q A J p.1 p.2) ∧
          -- Lemma 8.1
          (∀ A, A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ P) →
            |gR A x| ≤ (Cq * θ) ^ A.card * Real.exp (-κ' * (treeLen A : ℝ))) ∧
          -- Lemma 8.2
          (∀ σ q A, K.Sep σ → K.IsTie σ q A → ∀ x w, adm σ x w → (∀ u ∈ lab A, |x u| ≤ P) →
            |gT q A (K.hit σ q) x w| ≤ Cq ^ q.card * (Cq * θ) ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)))

end

end PaperLean
