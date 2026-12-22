import ShipBase.B2
import GGAP.Goal.GoalStatement

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology

open scoped BigOperators

namespace HiggsIF

structure Coeffs where

  γ : ℝ

  lam : ℝ

  ρ0 : ℝ

  κ : ℝ

  δm : ℝ
  γ_pos : 0 < γ
  lam_pos : 0 < lam
  ρ0_pos : 0 < ρ0
  κ_nonneg : 0 ≤ κ

def eps (a0 : ℝ) (N : ℕ) : ℝ := a0 / 5 ^ N

theorem eps_pos {a0 : ℝ} (h : 0 < a0) (N : ℕ) : 0 < eps a0 N := by
  unfold eps; positivity

abbrev Dir2 := {q : Fin 3 × Fin 3 // q.1 < q.2}

def d01 : Dir2 := ⟨(0, 1), by decide⟩

def d02 : Dir2 := ⟨(0, 2), by decide⟩

def d12 : Dir2 := ⟨(1, 2), by decide⟩

section Lattice

variable (R : Type*) [CommRing R]

abbrev Site := Fin 3 → R

def unitVec (μ : Fin 3) : Site R := Pi.single μ 1

abbrev Bond := Site R × Fin 3

abbrev Plaq := Site R × Dir2

abbrev Cfg := (Plaq R → ℝ) × (Site R → ℝ)

variable {R}

def dBond (B : Bond R → ℝ) (p : Plaq R) : ℝ :=
  B (p.1, p.2.1.1) + B (p.1 + unitVec R p.2.1.1, p.2.1.2)
    - B (p.1 + unitVec R p.2.1.2, p.2.1.1) - B (p.1, p.2.1.2)

def dPlaq (m : Plaq R → ℤ) (x : Site R) : ℤ :=
  (m (x + unitVec R 0, d12) - m (x, d12)) - (m (x + unitVec R 1, d02) - m (x, d02))
    + (m (x + unitVec R 2, d01) - m (x, d01))

def IsClosedForm (m : Plaq R → ℤ) : Prop := ∀ x, dPlaq m x = 0

def dBondInt (k : Bond R → ℤ) (p : Plaq R) : ℤ :=
  k (p.1, p.2.1.1) + k (p.1 + unitVec R p.2.1.1, p.2.1.2)
    - k (p.1 + unitVec R p.2.1.2, p.2.1.1) - k (p.1, p.2.1.2)

def curv (γ : ℝ) (B : Bond R → ℝ) (m : Plaq R → ℤ) (p : Plaq R) : ℝ :=
  dBond B p + 2 * Real.pi / γ * (m p : ℝ)

def siteFactor (c : Coeffs) (r : ℝ) : ℝ :=
  (c.ρ0 + r) * Real.exp (-(c.lam * ((c.ρ0 + r) ^ 2 - c.ρ0 ^ 2) ^ 2))
    * Real.exp (-(1 / 2 * c.δm * (c.ρ0 + r) ^ 2))

def hop (c : Coeffs) (r r' ϑ : ℝ) : ℝ :=
  Real.exp (-(1 / 2 * c.κ *
    ‖Complex.exp (Complex.I * ((c.γ * ϑ : ℝ) : ℂ)) * ((c.ρ0 + r' : ℝ) : ℂ)
        - ((c.ρ0 + r : ℝ) : ℂ)‖ ^ 2))

variable (R) [Fintype R]

def weight (c : Coeffs) (ρt : Site R → ℝ) (B : Bond R → ℝ) (m : Plaq R → ℤ) : ℝ :=
  (∏ x : Site R, siteFactor c (ρt x))
    * (∏ b : Bond R, hop c (ρt b.1) (ρt (b.1 + unitVec R b.2)) (B b))
    * (∏ p : Plaq R, Real.exp (-(curv c.γ B m p) ^ 2 / 2))

def siteMeasure (c : Coeffs) : Measure (Site R → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ici (-c.ρ0))

def bondMeasure (c : Coeffs) : Measure (Bond R → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ))

def torusIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Coeffs) (F : Cfg R → E) : E :=
  ∑' m : {m : Plaq R → ℤ // IsClosedForm m},
    ∫ ρt, (∫ B, weight R c ρt B m.1 • F (curv c.γ B m.1, ρt) ∂(bondMeasure R c)) ∂(siteMeasure R c)

def torusZ (c : Coeffs) : ℝ := torusIntegral R c (fun _ => (1 : ℝ))

def torusExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Coeffs) (F : Cfg R → E) : E :=
  (torusZ R c)⁻¹ • torusIntegral R c F

end Lattice

structure LatSym (R : Type*) [CommRing R] where

  perm : Equiv.Perm (Fin 3)

  sgn : Fin 3 → ℤˣ

  shift : Fin 3 → R

section Symmetry

variable {R : Type*} [CommRing R]

def LatSym.act (g : LatSym R) (x : Site R) : Site R :=
  fun α => (((g.sgn (g.perm.symm α) : ℤˣ) : ℤ) : R) * x (g.perm.symm α) + g.shift α

def LatSym.corner (g : LatSym R) (μ : Fin 3) : Site R :=
  if g.sgn μ = 1 then 0 else -unitVec R (g.perm μ)

def evalAnti (F : Plaq R → ℝ) (y : Site R) (α β : Fin 3) : ℝ :=
  if h : α < β then F (y, ⟨(α, β), h⟩)
  else if h' : β < α then -F (y, ⟨(β, α), h'⟩)
  else 0

def pull (g : LatSym R) (ω : Cfg R) : Cfg R :=
  (fun p =>
      (((g.sgn p.2.1.1 * g.sgn p.2.1.2 : ℤˣ) : ℤ) : ℝ)
        * evalAnti ω.1 (g.act p.1 + g.corner p.2.1.1 + g.corner p.2.1.2)
            (g.perm p.2.1.1) (g.perm p.2.1.2),
    fun x => ω.2 (g.act x))

end Symmetry

def castSite (n : ℕ) (x : Site ℤ) : Site (ZMod n) := fun i => ((x i : ℤ) : ZMod n)

def per (n : ℕ) (ω : Cfg (ZMod n)) : Cfg ℤ :=
  (fun p => ω.1 (castSite n p.1, p.2), fun x => ω.2 (castSite n x))

abbrev E3 := Fin 3 → ℝ

abbrev smoothTop : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

abbrev Ambient := (Fin 3 → Fin 3 → E3 → ℝ) × (E3 → ℝ)

structure IsTestPair (σ : Ambient) : Prop where
  antisymm : ∀ μ ν x, σ.1 μ ν x = -σ.1 ν μ x
  smooth_f : ∀ μ ν, ContDiff ℝ smoothTop (σ.1 μ ν)
  compact_f : ∀ μ ν, HasCompactSupport (σ.1 μ ν)
  smooth_h : ContDiff ℝ smoothTop σ.2
  compact_h : HasCompactSupport σ.2

theorem isTestPair_zero : IsTestPair (0 : Ambient) where
  antisymm := by intro μ ν x; simp
  smooth_f := fun _ _ => contDiff_const
  compact_f := fun _ _ => HasCompactSupport.zero
  smooth_h := contDiff_const
  compact_h := HasCompactSupport.zero

theorem IsTestPair.add {a b : Ambient} (ha : IsTestPair a) (hb : IsTestPair b) :
    IsTestPair (a + b) where
  antisymm := by
    intro μ ν x
    change a.1 μ ν x + b.1 μ ν x = -(a.1 ν μ x + b.1 ν μ x)
    rw [ha.antisymm μ ν x, hb.antisymm μ ν x]; ring
  smooth_f := fun μ ν => (ha.smooth_f μ ν).add (hb.smooth_f μ ν)
  compact_f := fun μ ν => (ha.compact_f μ ν).add (hb.compact_f μ ν)
  smooth_h := ha.smooth_h.add hb.smooth_h
  compact_h := ha.compact_h.add hb.compact_h

theorem IsTestPair.smul (c : ℝ) {a : Ambient} (ha : IsTestPair a) : IsTestPair (c • a) where
  antisymm := by
    intro μ ν x
    change c * a.1 μ ν x = -(c * a.1 ν μ x)
    rw [ha.antisymm μ ν x]; ring
  smooth_f := fun μ ν => contDiff_const.mul (ha.smooth_f μ ν)
  compact_f := fun μ ν => (ha.compact_f μ ν).mul_left
  smooth_h := contDiff_const.mul ha.smooth_h
  compact_h := ha.compact_h.mul_left

def TestPairs : Submodule ℝ Ambient where
  carrier := {σ | IsTestPair σ}
  zero_mem' := isTestPair_zero
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun c _ ha => ha.smul c

abbrev T : Type := ↥TestPairs

theorem T.isTestPair (σ : T) : IsTestPair σ.1 := σ.2

def mkT (σ : Ambient) (h : IsTestPair σ) : T := ⟨σ, h⟩

def transl (v : E3) (σ : T) : T :=
  mkT (fun μ ν ξ => σ.1.1 μ ν (ξ - v), fun ξ => σ.1.2 (ξ - v))
    { antisymm := fun μ ν x => σ.isTestPair.antisymm μ ν (x - v)
      smooth_f := fun μ ν => (σ.isTestPair.smooth_f μ ν).comp (contDiff_id.sub contDiff_const)
      compact_f := fun μ ν => (σ.isTestPair.compact_f μ ν).comp_homeomorph (Homeomorph.subRight v)
      smooth_h := σ.isTestPair.smooth_h.comp (contDiff_id.sub contDiff_const)
      compact_h := σ.isTestPair.compact_h.comp_homeomorph (Homeomorph.subRight v) }

def sgn3 : Fin 3 → ℝ := ![1, 1, -1]

def refl3 (ξ : E3) : E3 := fun i => sgn3 i * ξ i

theorem refl3_refl3 (ξ : E3) : refl3 (refl3 ξ) = ξ := by
  funext i
  fin_cases i <;> simp [refl3, sgn3]

theorem contDiff_refl3 : ContDiff ℝ smoothTop refl3 :=
  contDiff_pi.2 fun i => contDiff_const.mul (contDiff_apply ℝ ℝ i)

def refl3Homeo : E3 ≃ₜ E3 where
  toFun := refl3
  invFun := refl3
  left_inv := refl3_refl3
  right_inv := refl3_refl3
  continuous_toFun := contDiff_refl3.continuous
  continuous_invFun := contDiff_refl3.continuous

def theta (σ : T) : T :=
  mkT (fun μ ν ξ => sgn3 μ * sgn3 ν * σ.1.1 μ ν (refl3 ξ), fun ξ => σ.1.2 (refl3 ξ))
    { antisymm := by
        intro μ ν x
        change sgn3 μ * sgn3 ν * σ.1.1 μ ν (refl3 x) = -(sgn3 ν * sgn3 μ * σ.1.1 ν μ (refl3 x))
        rw [σ.isTestPair.antisymm μ ν (refl3 x)]; ring
      smooth_f := fun μ ν =>
        contDiff_const.mul ((σ.isTestPair.smooth_f μ ν).comp contDiff_refl3)
      compact_f := fun μ ν =>
        ((σ.isTestPair.compact_f μ ν).comp_homeomorph refl3Homeo).mul_left
      smooth_h := σ.isTestPair.smooth_h.comp contDiff_refl3
      compact_h := σ.isTestPair.compact_h.comp_homeomorph refl3Homeo }

def SupportedPos (σ : T) : Prop :=
  (∀ μ ν, tsupport (σ.1.1 μ ν) ⊆ {ξ : E3 | 0 < ξ 2}) ∧ tsupport σ.1.2 ⊆ {ξ : E3 | 0 < ξ 2}

abbrev Alg := AddMonoidAlgebra ℂ T

def basisE (σ : T) : Alg := AddMonoidAlgebra.single σ 1

def translA (v : E3) (a : Alg) : Alg := AddMonoidAlgebra.mapDomain (transl v) a

def tauA (t : ℝ) (a : Alg) : Alg := translA (Pi.single 2 t) a

def ThetaA (a : Alg) : Alg :=
  AddMonoidAlgebra.mapDomain (fun σ => -theta σ)
    (AddMonoidAlgebra.ofCoeff (a.coeff.mapRange (starRingEnd ℂ) (map_zero _)))

def Aplus : Submodule ℂ Alg := Submodule.span ℂ {a | ∃ σ, SupportedPos σ ∧ a = basisE σ}

def Mnorm (a : Alg) : ℝ := a.coeff.sum fun _ z => ‖z‖

def plaqCentre (ε : ℝ) (p : Plaq ℤ) : E3 :=
  fun i => ε * ((p.1 i : ℝ) + if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0)

def sitePos (ε : ℝ) (x : Site ℤ) : E3 := fun i => ε * (x i : ℝ)

def Phi (ε : ℝ) (gd : ℝ → ℝ) (σ : T) (ω : Cfg ℤ) : ℝ :=
  ε ^ (3 / 2 : ℝ) * (∑' p : Plaq ℤ, σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) * ω.1 p)
    + ε ^ 3 * (∑' z : Site ℤ, σ.1.2 (sitePos ε z) * gd (ω.2 z))

def expPhi (ε : ℝ) (gd : ℝ → ℝ) (σ : T) : Cfg ℤ → ℂ :=
  fun ω => Complex.exp (Complex.I * ((Phi ε gd σ ω : ℝ) : ℂ))

def iota (ε : ℝ) (gd : ℝ → ℝ) (a : Alg) : Cfg ℤ → ℂ :=
  a.coeff.sum fun σ z => z • expPhi ε gd σ

def Rnorm (a0 : ℝ) (N0 : ℕ) (σ : T) : ℝ :=
  ⨆ N : {N : ℕ // N0 ≤ N},
    Real.sqrt (eps a0 N ^ 3 * ∑' p : Plaq ℤ, (σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre (eps a0 N) p)) ^ 2)

def Enorm (a0 : ℝ) (N0 : ℕ) (σ : T) : ℝ :=
  ⨆ N : {N : ℕ // N0 ≤ N}, eps a0 N ^ 3 * ∑' z : Site ℤ, |σ.1.2 (sitePos (eps a0 N) z)|

def supNorm (gd : ℝ → ℝ) : ℝ := ⨆ r : ℝ, |gd r|

def pairNorm (a0 : ℝ) (N0 : ℕ) (gd : ℝ → ℝ) (σ : T) : ℝ :=
  Rnorm a0 N0 σ + supNorm gd * Enorm a0 N0 σ

def ConvTest (σs : ℕ → T) (σ : T) : Prop :=
  (∃ K : Set E3, IsCompact K ∧
      ∀ n, (∀ μ ν, tsupport ((σs n).1.1 μ ν) ⊆ K) ∧ tsupport (σs n).1.2 ⊆ K) ∧
    ∀ k : ℕ,
      (∀ μ ν, TendstoUniformly (fun n => iteratedFDeriv ℝ k ((σs n).1.1 μ ν))
          (iteratedFDeriv ℝ k (σ.1.1 μ ν)) atTop) ∧
        TendstoUniformly (fun n => iteratedFDeriv ℝ k (σs n).1.2)
          (iteratedFDeriv ℝ k σ.1.2) atTop

structure IsSeminorm (p : T → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ p σ
  add_le : ∀ σ σ', p (σ + σ') ≤ p σ + p σ'
  smul : ∀ (c : ℝ) (σ : T), p (c • σ) = |c| * p σ

def Admissible (p : T → ℝ) : Prop :=
  ∀ (σs : ℕ → T) (σ : T), ConvTest σs σ → Tendsto (fun n => p (σs n - σ)) atTop (𝓝 0)

def IsLocal (F : Cfg ℤ → ℂ) : Prop :=
  ∃ (P : Finset (Plaq ℤ)) (X : Finset (Site ℤ)), ∀ ω ω' : Cfg ℤ,
    (∀ p ∈ P, ω.1 p = ω'.1 p) → (∀ x ∈ X, ω.2 x = ω'.2 x) → F ω = F ω'

structure IsBBL (F : Cfg ℤ → ℂ) : Prop where
  measurable : Measurable F
  bounded : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C
  isLocal : IsLocal F

def OmegaN (ρ0 : ℝ) : Set (Cfg ℤ) := {ω | ∀ x, -ρ0 ≤ ω.2 x}

structure IsState (ρ0 : ℝ) (ω : (Cfg ℤ → ℂ) → ℂ) : Prop where
  map_add : ∀ F G, IsBBL F → IsBBL G → ω (F + G) = ω F + ω G
  map_smul : ∀ (z : ℂ) F, IsBBL F → ω (z • F) = z * ω F
  map_one : ω (fun _ => 1) = 1
  nonneg : ∀ F, IsBBL F → (∀ x ∈ OmegaN ρ0, ∃ r : ℝ, 0 ≤ r ∧ F x = (r : ℂ)) →
    ∃ r : ℝ, 0 ≤ r ∧ ω F = (r : ℂ)

def LatticeInvariant (ω : (Cfg ℤ → ℂ) → ℂ) : Prop :=
  ∀ (g : LatSym ℤ) (F : Cfg ℤ → ℂ), IsBBL F → ω (F ∘ pull g) = ω F

def GaussianDomination : Prop :=
  ∀ (c : Coeffs) (n : ℕ) [NeZero n], Even n → ∀ a : Plaq (ZMod n) → ℝ,
    torusExp (ZMod n) c (fun ω => Real.exp (∑ p, a p * ω.1 p))
      ≤ Real.exp (1 / 2 * ∑ p, a p ^ 2)

def GaussianMoments : Prop :=
  ∀ (c : Coeffs) (n : ℕ) [NeZero n], Even n → ∀ a : Plaq (ZMod n) → ℝ,
    torusExp (ZMod n) c (fun ω => ∑ p, a p * ω.1 p) = 0 ∧
    torusExp (ZMod n) c (fun ω => (∑ p, a p * ω.1 p) ^ 2) ≤ ∑ p, a p ^ 2 ∧
    ∀ k : ℕ, 1 ≤ k →
      torusExp (ZMod n) c (fun ω => (∑ p, a p * ω.1 p) ^ (2 * k))
        ≤ ((2 * k).factorial : ℝ) * (Real.exp 1 * (∑ p, a p ^ 2) / (2 * k : ℝ)) ^ k

def Fits (ε : ℝ) (n : ℕ) (σ : T) : Prop :=
  ∀ ξ : E3, (∃ i, ε * ((n : ℝ) / 2 - 1) < |ξ i|) → (∀ μ ν, σ.1.1 μ ν ξ = 0) ∧ σ.1.2 ξ = 0

def TorusEstimate : Prop :=
  ∀ (c : Coeffs) (a0 : ℝ) (N0 : ℕ) (gd : ℝ → ℝ), 0 < a0 → Measurable gd →
    (∃ C : ℝ, ∀ r, |gd r| ≤ C) →
    ∀ (σ : T) (N : ℕ), N0 ≤ N → ∀ (n : ℕ) [NeZero n], Even n → Fits (eps a0 N) n σ →
      Real.sqrt (torusExp (ZMod n) c (fun ω => (Phi (eps a0 N) gd σ (per n ω)) ^ 2))
        ≤ pairNorm a0 N0 gd σ

def TorusSymmetry : Prop :=
  ∀ (c : Coeffs) (n : ℕ) [NeZero n], Even n → ∀ (g : LatSym (ZMod n)) (F : Cfg (ZMod n) → ℂ),
    Measurable F → (∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C) →
      torusExp (ZMod n) c (F ∘ pull g) = torusExp (ZMod n) c F

def SeminormFacts : Prop :=
  ∀ (a0 : ℝ) (N0 : ℕ) (gd : ℝ → ℝ), 0 < a0 → (∃ C : ℝ, ∀ r, |gd r| ≤ C) →
    (∀ σ : T, BddAbove (Set.range fun N : {N : ℕ // N0 ≤ N} =>
        Real.sqrt (eps a0 N ^ 3 *
          ∑' p : Plaq ℤ, (σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre (eps a0 N) p)) ^ 2))) ∧
    (∀ σ : T, BddAbove (Set.range fun N : {N : ℕ // N0 ≤ N} =>
        eps a0 N ^ 3 * ∑' z : Site ℤ, |σ.1.2 (sitePos (eps a0 N) z)|)) ∧
    IsSeminorm (pairNorm a0 N0 gd) ∧ Admissible (pairNorm a0 N0 gd)

def HasLimitFunctional (a0 : ℝ) (N0 : ℕ) (gd : ℝ → ℝ) (ω : ℕ → (Cfg ℤ → ℂ) → ℂ) : Prop :=
  ∃ (Nm : ℕ → ℕ) (S : Alg →ₗ[ℂ] ℂ),
    StrictMono Nm ∧ (∀ m, N0 ≤ Nm m) ∧
    (∀ a : Alg, Tendsto (fun m => ω (Nm m) (iota (eps a0 (Nm m)) gd a)) atTop (𝓝 (S a))) ∧
    (∀ (t : ℝ) (a : Alg), S (tauA t a) = S a) ∧
    (∀ a ∈ Aplus, ∀ b ∈ Aplus,
      ContinuousOn (fun t : ℝ => S (ThetaA a * tauA t b)) (Set.Ici 0)) ∧
    (∀ a : Alg, ‖S a‖ ≤ Mnorm a) ∧
    (∀ (v : E3), v 2 = 0 → ∀ a : Alg, S (translA v a) = S a)

def PassageToLimit : Prop :=
  ∀ (a0 : ℝ) (N0 : ℕ) (gd : ℝ → ℝ) (ρ0 : ℕ → ℝ) (ω : ℕ → (Cfg ℤ → ℂ) → ℂ) (p : T → ℝ),
    0 < a0 → Measurable gd → (∃ C : ℝ, ∀ r, |gd r| ≤ C) →
    (∀ N, N0 ≤ N → IsState (ρ0 N) (ω N)) →
    (∀ N, N0 ≤ N → LatticeInvariant (ω N)) →
    (∀ N, N0 ≤ N → ∀ (a : Alg) (k : ℤ),
        ω N (iota (eps a0 N) gd (tauA (eps a0 N * k) a)) = ω N (iota (eps a0 N) gd a)) →
    IsSeminorm p → Admissible p →
    (∀ N, N0 ≤ N → ∀ σ : T,
        (ω N (fun x => ((min |Phi (eps a0 N) gd σ x| 2 : ℝ) : ℂ))).re ≤ p σ) →
    HasLimitFunctional a0 N0 gd ω

structure Interface : Prop where
  gaussianDomination : GaussianDomination
  gaussianMoments : GaussianMoments
  torusEstimate : TorusEstimate
  torusSymmetry : TorusSymmetry
  seminormFacts : SeminormFacts
  passageToLimit : PassageToLimit

end HiggsIF

namespace Higgs3dCurv

def GapStatement [LamR] : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z)

theorem levelLimit_sequence [LamR] (δ₀ ℓ : ℝ) (δm : ℕ → ℕ → ℝ) (j N : ℕ)
    (R : Source → ℝ) (W : Source → ℂ) (D : Set Source)
    (hD : D.Countable) (hDt : ∀ g ∈ D, IsTest g)
    (hdense : ∀ f, IsTest f → ∀ η : ℝ, 0 < η → ∃ g ∈ D, R (f - g) < η)
    (hequi : ∀ f g, IsTest f → IsTest g → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible j N n →
      ‖Zbox δ₀ ℓ (δm N n) N n f - Zbox δ₀ ℓ (δm N n) N n g‖ ≤ R (f - g))
    (hW : ∀ f g, IsTest f → IsTest g → ‖W f - W g‖ ≤ R (f - g))
    (hcluster : ∀ s : Finset Source, (∀ g ∈ s, g ∈ D) → ∀ η : ℝ, 0 < η → ∀ n₀ : ℕ,
      ∃ n, n₀ ≤ n ∧ Admissible j N n ∧ ∀ g ∈ s, ‖Zbox δ₀ ℓ (δm N n) N n g - W g‖ < η) :
    IsLevelLimit δ₀ ℓ δm j N W := by
  classical

  have h0 : IsTest (0 : Source) := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    intro x i j
    simp
  obtain ⟨g0, hg0D, -⟩ := hdense 0 h0 1 one_pos
  obtain ⟨e, he⟩ := hD.exists_eq_range ⟨g0, hg0D⟩
  have heD : ∀ i, e i ∈ D := fun i => he ▸ Set.mem_range_self i

  have hc : ∀ k : ℕ, ∃ n, k ≤ n ∧ Admissible j N n ∧
      ∀ i ≤ k, ‖Zbox δ₀ ℓ (δm N n) N n (e i) - W (e i)‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨n, hkn, hadm, hn⟩ := hcluster ((Finset.range (k + 1)).image e)
      (by
        intro g hg
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
        exact heD i)
      (1 / ((k : ℝ) + 1)) (by positivity) k
    exact ⟨n, hkn, hadm, fun i hi =>
      hn (e i) (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)⟩
  choose nk hnk hadm hclose using hc
  refine ⟨nk, tendsto_atTop_mono hnk tendsto_id, hadm, ?_⟩
  intro f hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hgD, hfg⟩ := hdense f hf (ε / 3) (by positivity)
  rw [he] at hgD
  obtain ⟨i, rfl⟩ := hgD
  obtain ⟨n₀, hn₀⟩ := hequi f (e i) hf (hDt _ (heD i))
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / ε)
  refine ⟨max (max i n₀) K, fun k hk => ?_⟩
  have hik : i ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hn₀k : n₀ ≤ nk k :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk) (hnk k)
  have hKk : K ≤ k := le_trans (le_max_right _ _) hk
  have h1 := hn₀ (nk k) hn₀k (hadm k)
  have h2 := hclose k i hik
  have h3 := hW f (e i) hf (hDt _ (heD i))
  have h4 : 1 / ((k : ℝ) + 1) < ε / 3 := by
    have hKk' : (K : ℝ) ≤ k := by exact_mod_cast hKk
    have h5 : 3 / ε < (k : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h5
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [dist_eq_norm]
  have t1 := norm_sub_le_norm_sub_add_norm_sub (Zbox δ₀ ℓ (δm N (nk k)) N (nk k) f)
    (Zbox δ₀ ℓ (δm N (nk k)) N (nk k) (e i)) (W f)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (Zbox δ₀ ℓ (δm N (nk k)) N (nk k) (e i))
    (W (e i)) (W f)
  rw [norm_sub_rev (W (e i)) (W f)] at t2
  linarith

end Higgs3dCurv

namespace HiggsBridge

def goalCoeffs [LamR] (δ₀ ℓ : ℝ) (N : ℕ) (δm : ℝ) (hδ : 0 < δ₀) : HiggsIF.Coeffs where
  γ := Higgs3dCurv.ef ℓ N
  lam := Higgs3dCurv.lamf ℓ N
  ρ0 := Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)
  κ := 1
  δm := δm
  γ_pos := by unfold Higgs3dCurv.ef; positivity
  lam_pos := by unfold Higgs3dCurv.lamf; have := LamR.pos; positivity
  ρ0_pos := by unfold Higgs3dCurv.rhof2; positivity
  κ_nonneg := zero_le_one

namespace C2aux

open scoped ENNReal

theorem norm_exp_mul_sub_sq (θ a b : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) * (a : ℂ) - (b : ℂ)‖ ^ 2
      = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have := Real.sin_sq_add_cos_sq θ
  nlinarith [this]

theorem weight_shift_eq [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n]
    (ρt : Higgs3dCurv.Site n → ℝ) (B : Higgs3dCurv.Bond n → ℝ) (m : Higgs3dCurv.Plaq n → ℤ) :
    Higgs3dCurv.weight n (Higgs3dCurv.ef ℓ N) (Higgs3dCurv.lamf ℓ N) (Higgs3dCurv.rhof2 δ₀ ℓ N) δm
        (fun x => ρt x + Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) B m
      = HiggsIF.weight (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ) ρt B m := by
  have hsq : Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N) ^ 2 = Higgs3dCurv.rhof2 δ₀ ℓ N :=
    Real.sq_sqrt (by unfold Higgs3dCurv.rhof2; positivity)
  unfold Higgs3dCurv.weight HiggsIF.weight
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro x _
    simp only [Higgs3dCurv.siteWeight, HiggsIF.siteFactor, goalCoeffs]
    rw [hsq, mul_assoc, ← Real.exp_add]
    ring_nf
  · apply Finset.prod_congr rfl
    intro b _
    simp only [Higgs3dCurv.hop, HiggsIF.hop, goalCoeffs, norm_exp_mul_sub_sq]
    simp only [HiggsIF.unitVec, Higgs3dCurv.e]
    ring_nf
  · apply Finset.prod_congr rfl
    intro p _
    have : Higgs3dCurv.curv (Higgs3dCurv.ef ℓ N) B m p
        = HiggsIF.curv (goalCoeffs δ₀ ℓ N δm hδ).γ B m p := rfl
    rw [this]
    ring_nf

theorem setIntegral_box_eq (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) (f : (Higgs3dCurv.Bond n → ℝ) → ℂ) :
    ∫ B in {B : Higgs3dCurv.Bond n → ℝ | ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)}, f B
      = ∫ B, f B ∂(HiggsIF.bondMeasure (ZMod n) c) := by
  have : {B : Higgs3dCurv.Bond n → ℝ | ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)}
      = Set.univ.pi (fun _ => Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) := by
    ext B; simp
  rw [this, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem setIntegral_nonneg_eq (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs)
    (f : (Higgs3dCurv.Site n → ℝ) → ℂ) :
    ∫ ρ in {ρ : Higgs3dCurv.Site n → ℝ | ∀ x, 0 ≤ ρ x}, f ρ
      = ∫ ρt, f (fun x => ρt x + c.ρ0) ∂(HiggsIF.siteMeasure (ZMod n) c) := by
  have hmp : MeasurePreserving (fun ρt : Higgs3dCurv.Site n → ℝ => ρt + fun _ => c.ρ0)
      volume volume :=
    measurePreserving_add_right volume _
  have hemb : MeasurableEmbedding (fun ρt : Higgs3dCurv.Site n → ℝ => ρt + fun _ => c.ρ0) :=
    (MeasurableEquiv.addRight _).measurableEmbedding
  have hpre : (fun ρt : Higgs3dCurv.Site n → ℝ => ρt + fun _ => c.ρ0) ⁻¹' {ρ | ∀ x, 0 ≤ ρ x}
      = Set.univ.pi (fun _ => Set.Ici (-c.ρ0)) := by
    ext ρt
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ici, Pi.add_apply]
    exact forall_congr' fun x => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [← hmp.setIntegral_preimage_emb hemb, hpre]
  unfold HiggsIF.siteMeasure
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  rfl

theorem tsum_indicator_closed (n : ℕ) [NeZero n] (g : (Higgs3dCurv.Plaq n → ℤ) → ℂ) :
    ∑' m : Higgs3dCurv.Plaq n → ℤ, Set.indicator {m | ∀ x, Higgs3dCurv.dm m x = 0} g m
      = ∑' m : {m : HiggsIF.Plaq (ZMod n) → ℤ // HiggsIF.IsClosedForm m}, g m.1 := by
  rw [← tsum_subtype]
  rfl

theorem tsum_pi_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ → ℝ≥0∞) :
    ∑' m : ι → ℤ, ∏ i, f i (m i) ≤ ∏ i, ∑' k, f i k := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ m ∈ s, ∏ i, f i (m i)
      ≤ ∑ m ∈ Fintype.piFinset (fun i => s.image (fun m => m i)), ∏ i, f i (m i) := by
        apply Finset.sum_le_sum_of_subset
        intro m hm
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_image_of_mem _ hm
    _ = ∏ i, ∑ k ∈ s.image (fun m => m i), f i k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' k, f i k := by
        apply Finset.prod_le_prod' fun i _ => ENNReal.sum_le_tsum _

theorem exp_shift_le (A c a : ℝ) (hc : 0 < c) (ha : |a| ≤ A) (k : ℤ) :
    Real.exp (-(a + c * k) ^ 2 / 2)
      ≤ |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * (c ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (2 * Real.pi)) * |(k : ℝ)|)) := by
  rw [pow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  have hpi := Real.pi_pos
  have e1 : -Real.pi * (c ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (2 * Real.pi)) * |(k : ℝ)|)
        = -(c ^ 2 * (k : ℝ) ^ 2) / 2 + A * c * |(k : ℝ)| := by
    field_simp
    ring
  rw [e1]
  have h1 : -(a * (c * k)) ≤ |a| * (c * |(k : ℝ)|) := by
    have : |a * (c * k)| = |a| * (c * |(k : ℝ)|) := by
      rw [abs_mul, abs_mul, abs_of_pos hc]
    rw [← this]; exact neg_le_abs _
  have h2 : |a| * (c * |(k : ℝ)|) ≤ A * (c * |(k : ℝ)|) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  nlinarith [sq_nonneg a]

theorem summable_exp_shift_bound (A c : ℝ) (hc : 0 < c) :
    Summable fun k : ℤ => |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * (c ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (2 * Real.pi)) * |(k : ℝ)|)) := by
  have hT : 0 < c ^ 2 / (2 * Real.pi) := by positivity
  simpa using summable_pow_mul_jacobiTheta₂_term_bound (A * c / (2 * Real.pi)) hT 0

theorem quartic_lower (lam R β t : ℝ) (hlam : 0 < lam) (hR : 0 ≤ R) :
    -(β ^ 2 / (4 * lam) + |β| * R) ≤ lam * (t - R) ^ 2 + β * t := by
  have key : 0 ≤ (2 * lam * (t - R) + β) ^ 2 / (4 * lam) := by positivity
  have e : (2 * lam * (t - R) + β) ^ 2 / (4 * lam)
      = lam * (t - R) ^ 2 + β * (t - R) + β ^ 2 / (4 * lam) := by
    field_simp
    ring
  have h3 : -(|β| * R) ≤ β * R := by
    have := neg_abs_le β
    nlinarith
  linarith

theorem integrable_siteFactor_shape (ρ0 lam δm : ℝ) (hlam : 0 < lam) :
    Integrable (fun r : ℝ => (ρ0 + r) * Real.exp (-(lam * ((ρ0 + r) ^ 2 - ρ0 ^ 2) ^ 2))
      * Real.exp (-(1 / 2 * δm * (ρ0 + r) ^ 2))) := by
  set C : ℝ := (δm / 2 - 1) ^ 2 / (4 * lam) + |δm / 2 - 1| * ρ0 ^ 2 with hC
  have hbase : Integrable (fun x : ℝ => x * Real.exp (-1 * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq one_pos
  have hshift : Integrable (fun r : ℝ => (r + ρ0) * Real.exp (-1 * (r + ρ0) ^ 2)) :=
    hbase.comp_add_right ρ0
  have hdom : Integrable (fun r : ℝ => Real.exp C * ‖(r + ρ0) * Real.exp (-1 * (r + ρ0) ^ 2)‖) :=
    hshift.norm.const_mul _
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    add_comm r ρ0]
  have key : Real.exp (-(lam * ((ρ0 + r) ^ 2 - ρ0 ^ 2) ^ 2)) * Real.exp (-(1 / 2 * δm * (ρ0 + r) ^ 2))
      ≤ Real.exp C * Real.exp (-1 * (ρ0 + r) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := quartic_lower lam (ρ0 ^ 2) (δm / 2 - 1) ((ρ0 + r) ^ 2) hlam (sq_nonneg _)
    rw [← hC] at this
    nlinarith [this]
  calc _ = |ρ0 + r| * (Real.exp (-(lam * ((ρ0 + r) ^ 2 - ρ0 ^ 2) ^ 2))
          * Real.exp (-(1 / 2 * δm * (ρ0 + r) ^ 2))) := by ring
    _ ≤ |ρ0 + r| * (Real.exp C * Real.exp (-1 * (ρ0 + r) ^ 2)) :=
        mul_le_mul_of_nonneg_left key (abs_nonneg _)
    _ = _ := by ring

section Interchange

variable {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs)

def siteF (ρt : HiggsIF.Site (ZMod n) → ℝ) : ℝ := ∏ x, HiggsIF.siteFactor c (ρt x)

def plaqF (B : HiggsIF.Bond (ZMod n) → ℝ) (m : HiggsIF.Plaq (ZMod n) → ℤ) : ℝ :=
  ∏ p : HiggsIF.Plaq (ZMod n), Real.exp (-(HiggsIF.curv c.γ B m p) ^ 2 / 2)

def thetaBound (γ : ℝ) : ℝ :=
  ∑' k : ℤ, |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * ((2 * Real.pi / γ) ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2
          - 2 * ((4 * Real.pi / γ) * (2 * Real.pi / γ) / (2 * Real.pi)) * |(k : ℝ)|))

theorem hop_nonneg (r r' ϑ : ℝ) : 0 ≤ HiggsIF.hop c r r' ϑ := (Real.exp_pos _).le

theorem hop_le_one (r r' ϑ : ℝ) : HiggsIF.hop c r r' ϑ ≤ 1 := by
  unfold HiggsIF.hop
  apply Real.exp_le_one_iff.mpr
  have := c.κ_nonneg
  have : 0 ≤ 1 / 2 * c.κ *
      ‖Complex.exp (Complex.I * ((c.γ * ϑ : ℝ) : ℂ)) * ((c.ρ0 + r' : ℝ) : ℂ)
        - ((c.ρ0 + r : ℝ) : ℂ)‖ ^ 2 := by positivity
  linarith

theorem abs_weight_le (ρt : HiggsIF.Site (ZMod n) → ℝ) (B : HiggsIF.Bond (ZMod n) → ℝ)
    (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    |HiggsIF.weight (ZMod n) c ρt B m| ≤ |siteF c ρt| * plaqF c B m := by
  unfold HiggsIF.weight siteF plaqF
  set H := ∏ b : HiggsIF.Bond (ZMod n),
    HiggsIF.hop c (ρt b.1) (ρt (b.1 + HiggsIF.unitVec (ZMod n) b.2)) (B b) with hH
  have h0 : 0 ≤ H := Finset.prod_nonneg fun b _ => hop_nonneg c _ _ _
  have h1 : H ≤ 1 := Finset.prod_le_one₀ (fun b _ => hop_nonneg c _ _ _) (fun b _ => hop_le_one c _ _ _)
  have h2 : 0 ≤ ∏ p : HiggsIF.Plaq (ZMod n), Real.exp (-(HiggsIF.curv c.γ B m p) ^ 2 / 2) :=
    Finset.prod_nonneg fun p _ => (Real.exp_pos _).le
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h2]
  have h3 := abs_nonneg (∏ x, HiggsIF.siteFactor c (ρt x))
  calc _ ≤ |∏ x, HiggsIF.siteFactor c (ρt x)| * 1
        * ∏ p : HiggsIF.Plaq (ZMod n), Real.exp (-(HiggsIF.curv c.γ B m p) ^ 2 / 2) := by
          gcongr
    _ = _ := by ring

omit [NeZero n] in
theorem abs_dBond_le (B : HiggsIF.Bond (ZMod n) → ℝ)
    (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) (p : HiggsIF.Plaq (ZMod n)) :
    |HiggsIF.dBond B p| ≤ 4 * Real.pi / c.γ := by
  unfold HiggsIF.dBond
  have h1 := hB (p.1, p.2.1.1)
  have h2 := hB (p.1 + HiggsIF.unitVec (ZMod n) p.2.1.1, p.2.1.2)
  have h3 := hB (p.1 + HiggsIF.unitVec (ZMod n) p.2.1.2, p.2.1.1)
  have h4 := hB (p.1, p.2.1.2)
  simp only [Set.mem_Ioc] at h1 h2 h3 h4
  have e : 4 * Real.pi / c.γ = 4 * (Real.pi / c.γ) := by ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem tsum_plaqF_le (B : HiggsIF.Bond (ZMod n) → ℝ)
    (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) :
    ∑' m : HiggsIF.Plaq (ZMod n) → ℤ, ENNReal.ofReal (plaqF c B m)
      ≤ ENNReal.ofReal (thetaBound c.γ) ^ Fintype.card (HiggsIF.Plaq (ZMod n)) := by
  have hγ := c.γ_pos
  calc ∑' m : HiggsIF.Plaq (ZMod n) → ℤ, ENNReal.ofReal (plaqF c B m)
      = ∑' m : HiggsIF.Plaq (ZMod n) → ℤ, ∏ p, ENNReal.ofReal
          (Real.exp (-(HiggsIF.dBond B p + 2 * Real.pi / c.γ * (m p : ℝ)) ^ 2 / 2)) := by
        congr 1; funext m
        unfold plaqF HiggsIF.curv
        rw [ENNReal.ofReal_prod_of_nonneg (fun p _ => (Real.exp_pos _).le)]
    _ ≤ ∏ p, ∑' k : ℤ, ENNReal.ofReal
          (Real.exp (-(HiggsIF.dBond B p + 2 * Real.pi / c.γ * (k : ℝ)) ^ 2 / 2)) :=
        tsum_pi_prod_le (fun p k => ENNReal.ofReal
          (Real.exp (-(HiggsIF.dBond B p + 2 * Real.pi / c.γ * (k : ℝ)) ^ 2 / 2)))
    _ ≤ ∏ p : HiggsIF.Plaq (ZMod n), ENNReal.ofReal (thetaBound c.γ) := by
        apply Finset.prod_le_prod' fun p _ => ?_
        unfold thetaBound
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_exp_shift_bound _ _ (by positivity))]
        exact ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
          (exp_shift_le _ _ _ (by positivity) (abs_dBond_le c B hB p) k)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

theorem bondMeasure_eq_restrict : HiggsIF.bondMeasure (ZMod n) c
    = (volume : Measure (HiggsIF.Bond (ZMod n) → ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

theorem ae_box : ∀ᵐ B ∂(HiggsIF.bondMeasure (ZMod n) c),
    ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ) := by
  rw [bondMeasure_eq_restrict]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with B hB
  simpa using hB

theorem isFiniteMeasure_bondMeasure : IsFiniteMeasure (HiggsIF.bondMeasure (ZMod n) c) := by
  unfold HiggsIF.bondMeasure
  infer_instance

omit [NeZero n] in
theorem continuous_curv (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    Continuous fun B : HiggsIF.Bond (ZMod n) → ℝ => HiggsIF.curv c.γ B m := by
  unfold HiggsIF.curv HiggsIF.dBond
  fun_prop

theorem continuous_plaqF (m : HiggsIF.Plaq (ZMod n) → ℤ) : Continuous fun B => plaqF c B m := by
  unfold plaqF HiggsIF.curv HiggsIF.dBond
  fun_prop

theorem continuous_siteF : Continuous fun ρt : HiggsIF.Site (ZMod n) → ℝ => siteF c ρt := by
  unfold siteF HiggsIF.siteFactor
  fun_prop

theorem continuous_weight (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    Continuous fun q : (HiggsIF.Site (ZMod n) → ℝ) × (HiggsIF.Bond (ZMod n) → ℝ) =>
      HiggsIF.weight (ZMod n) c q.1 q.2 m := by
  unfold HiggsIF.weight HiggsIF.siteFactor HiggsIF.hop HiggsIF.curv HiggsIF.dBond
  fun_prop

end Interchange

section Swap

variable {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs)

theorem integrable_siteF : Integrable (fun ρt => siteF c ρt) (HiggsIF.siteMeasure (ZMod n) c) := by
  unfold siteF HiggsIF.siteMeasure
  exact Integrable.fintype_prod (f := fun _ => HiggsIF.siteFactor c)
    (fun _ => (integrable_siteFactor_shape c.ρ0 c.lam c.δm c.lam_pos).restrict)

theorem tsum_lintegral_plaqF_ne_top :
    ∑' m : {m : HiggsIF.Plaq (ZMod n) → ℤ // HiggsIF.IsClosedForm m},
      ∫⁻ B, ENNReal.ofReal (plaqF c B m.1) ∂(HiggsIF.bondMeasure (ZMod n) c) ≠ ∞ := by
  have := isFiniteMeasure_bondMeasure (n := n) c
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun m => ∫⁻ B, ENNReal.ofReal (plaqF c B m) ∂(HiggsIF.bondMeasure (ZMod n) c)))
  rw [← lintegral_tsum (fun m => (continuous_plaqF c m).measurable.ennreal_ofReal.aemeasurable)]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae ((ae_box c).mono fun B hB => tsum_plaqF_le c B hB))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)

theorem measurable_integrand (G : HiggsIF.Cfg (ZMod n) → ℂ) (hG : Measurable G)
    (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    Measurable fun q : (HiggsIF.Site (ZMod n) → ℝ) × (HiggsIF.Bond (ZMod n) → ℝ) =>
      HiggsIF.weight (ZMod n) c q.1 q.2 m • G (HiggsIF.curv c.γ q.2 m, q.1) :=
  (continuous_weight c m).measurable.smul
    (hG.comp (((continuous_curv c m).measurable.comp measurable_snd).prodMk measurable_fst))

theorem enorm_integrand_le (G : HiggsIF.Cfg (ZMod n) → ℂ) (C : ℝ) (hC : ∀ ω, ‖G ω‖ ≤ C)
    (ρt : HiggsIF.Site (ZMod n) → ℝ) (B : HiggsIF.Bond (ZMod n) → ℝ)
    (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    ‖HiggsIF.weight (ZMod n) c ρt B m • G (HiggsIF.curv c.γ B m, ρt)‖ₑ
      ≤ ENNReal.ofReal C * ‖siteF c ρt‖ₑ * ENNReal.ofReal (plaqF c B m) := by
  rw [enorm_smul]
  have h1 : ‖HiggsIF.weight (ZMod n) c ρt B m‖ₑ ≤ ‖siteF c ρt‖ₑ * ENNReal.ofReal (plaqF c B m) := by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_weight_le c ρt B m)
  have h2 : ‖G (HiggsIF.curv c.γ B m, ρt)‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _)
  calc _ ≤ (‖siteF c ρt‖ₑ * ENNReal.ofReal (plaqF c B m)) * ENNReal.ofReal C := mul_le_mul' h1 h2
    _ = _ := by ring

theorem lintegral_enorm_integrand_le (G : HiggsIF.Cfg (ZMod n) → ℂ) (C : ℝ)
    (hC : ∀ ω, ‖G ω‖ ≤ C) (ρt : HiggsIF.Site (ZMod n) → ℝ) (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    ∫⁻ B, ‖HiggsIF.weight (ZMod n) c ρt B m • G (HiggsIF.curv c.γ B m, ρt)‖ₑ
        ∂(HiggsIF.bondMeasure (ZMod n) c)
      ≤ (ENNReal.ofReal C * ‖siteF c ρt‖ₑ)
          * ∫⁻ B, ENNReal.ofReal (plaqF c B m) ∂(HiggsIF.bondMeasure (ZMod n) c) := by
  rw [← lintegral_const_mul _ (continuous_plaqF c m).measurable.ennreal_ofReal]
  exact lintegral_mono fun B => enorm_integrand_le c G C hC ρt B m

theorem inner_swap (G : HiggsIF.Cfg (ZMod n) → ℂ) (hG : Measurable G) (C : ℝ)
    (hC : ∀ ω, ‖G ω‖ ≤ C) (ρt : HiggsIF.Site (ZMod n) → ℝ) :
    ∫ B, (∑' m : {m : HiggsIF.Plaq (ZMod n) → ℤ // HiggsIF.IsClosedForm m},
        HiggsIF.weight (ZMod n) c ρt B m.1 • G (HiggsIF.curv c.γ B m.1, ρt))
        ∂(HiggsIF.bondMeasure (ZMod n) c)
      = ∑' m : {m : HiggsIF.Plaq (ZMod n) → ℤ // HiggsIF.IsClosedForm m},
          ∫ B, HiggsIF.weight (ZMod n) c ρt B m.1 • G (HiggsIF.curv c.γ B m.1, ρt)
            ∂(HiggsIF.bondMeasure (ZMod n) c) := by
  refine integral_tsum (fun m => ?_) ?_
  · exact ((measurable_integrand c G hG m.1).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · refine ne_top_of_le_ne_top ?_
      (ENNReal.tsum_le_tsum fun m => lintegral_enorm_integrand_le c G C hC ρt m.1)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)
      (tsum_lintegral_plaqF_ne_top c)

theorem outer_swap (G : HiggsIF.Cfg (ZMod n) → ℂ) (hG : Measurable G) (C : ℝ)
    (hC : ∀ ω, ‖G ω‖ ≤ C) :
    ∫ ρt, (∑' m : {m : HiggsIF.Plaq (ZMod n) → ℤ // HiggsIF.IsClosedForm m},
        ∫ B, HiggsIF.weight (ZMod n) c ρt B m.1 • G (HiggsIF.curv c.γ B m.1, ρt)
          ∂(HiggsIF.bondMeasure (ZMod n) c)) ∂(HiggsIF.siteMeasure (ZMod n) c)
      = ∑' m : {m : HiggsIF.Plaq (ZMod n) → ℤ // HiggsIF.IsClosedForm m},
          ∫ ρt, (∫ B, HiggsIF.weight (ZMod n) c ρt B m.1 • G (HiggsIF.curv c.γ B m.1, ρt)
            ∂(HiggsIF.bondMeasure (ZMod n) c)) ∂(HiggsIF.siteMeasure (ZMod n) c) := by
  have : SFinite (HiggsIF.bondMeasure (ZMod n) c) := by
    unfold HiggsIF.bondMeasure; infer_instance
  refine integral_tsum (fun m => ?_) ?_
  · exact (StronglyMeasurable.integral_prod_right'
      (measurable_integrand c G hG m.1).stronglyMeasurable).aestronglyMeasurable
  · have hle : ∀ m : {m : HiggsIF.Plaq (ZMod n) → ℤ // HiggsIF.IsClosedForm m},
        ∫⁻ ρt, ‖∫ B, HiggsIF.weight (ZMod n) c ρt B m.1 • G (HiggsIF.curv c.γ B m.1, ρt)
            ∂(HiggsIF.bondMeasure (ZMod n) c)‖ₑ ∂(HiggsIF.siteMeasure (ZMod n) c)
          ≤ (∫⁻ ρt, ENNReal.ofReal C * ‖siteF c ρt‖ₑ ∂(HiggsIF.siteMeasure (ZMod n) c))
            * ∫⁻ B, ENNReal.ofReal (plaqF c B m.1) ∂(HiggsIF.bondMeasure (ZMod n) c) := by
      intro m
      exact (lintegral_mono fun ρt =>
        (enorm_integral_le_lintegral_enorm _).trans (lintegral_enorm_integrand_le c G C hC ρt m.1)).trans
        (lintegral_mul_const _ ((continuous_siteF c).measurable.enorm.const_mul _)).le
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top ?_ (tsum_lintegral_plaqF_ne_top c)
    rw [lintegral_const_mul _ (continuous_siteF c).measurable.enorm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt (integrable_siteF c).2)

theorem integral_tsum_eq_torusIntegral (G : HiggsIF.Cfg (ZMod n) → ℂ) (hG : Measurable G)
    (hb : ∃ C : ℝ, ∀ ω, ‖G ω‖ ≤ C) :
    ∫ ρt, (∫ B, (∑' m : {m : HiggsIF.Plaq (ZMod n) → ℤ // HiggsIF.IsClosedForm m},
        HiggsIF.weight (ZMod n) c ρt B m.1 • G (HiggsIF.curv c.γ B m.1, ρt))
        ∂(HiggsIF.bondMeasure (ZMod n) c)) ∂(HiggsIF.siteMeasure (ZMod n) c)
      = HiggsIF.torusIntegral (ZMod n) c G := by
  obtain ⟨C, hC⟩ := hb
  unfold HiggsIF.torusIntegral
  rw [← outer_swap c G hG C hC]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ρt => inner_swap c G hG C hC ρt)

theorem torusIntegral_one_complex :
    HiggsIF.torusIntegral (ZMod n) c (fun _ => (1 : ℂ))
      = ((HiggsIF.torusZ (ZMod n) c : ℝ) : ℂ) := by
  unfold HiggsIF.torusZ HiggsIF.torusIntegral
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ρt => ?_)
  simp only
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
  simp [Complex.real_smul]

end Swap

theorem boxIntegral_eq_torusIntegral [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n]
    (G : HiggsIF.Cfg (ZMod n) → ℂ) (hG : Measurable G) (hb : ∃ C : ℝ, ∀ ω, ‖G ω‖ ≤ C) :
    Higgs3dCurv.boxIntegral n (Higgs3dCurv.ef ℓ N) (Higgs3dCurv.lamf ℓ N)
        (Higgs3dCurv.rhof2 δ₀ ℓ N) δm
        (fun ρ B m => G (fun p => Higgs3dCurv.curv (Higgs3dCurv.ef ℓ N) B m p,
                         fun x => ρ x - Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)))
      = HiggsIF.torusIntegral (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ) G := by
  refine Eq.trans ?_ (integral_tsum_eq_torusIntegral (goalCoeffs δ₀ ℓ N δm hδ) G hG hb)
  unfold Higgs3dCurv.boxIntegral
  refine (setIntegral_nonneg_eq n (goalCoeffs δ₀ ℓ N δm hδ) _).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ρt => ?_)
  refine (setIntegral_box_eq n (goalCoeffs δ₀ ℓ N δm hδ) _).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
  refine (tsum_indicator_closed n _).trans ?_
  refine tsum_congr fun m => ?_
  have hw := weight_shift_eq δ₀ ℓ δm hδ N n ρt B m.1
  have hρ : (fun x => ρt x + Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)
      - Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) = ρt := by
    funext x; ring
  show G (fun p => Higgs3dCurv.curv (Higgs3dCurv.ef ℓ N) B m.1 p,
        fun x => ρt x + Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)
          - Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N))
      * ((Higgs3dCurv.weight n (Higgs3dCurv.ef ℓ N) (Higgs3dCurv.lamf ℓ N)
          (Higgs3dCurv.rhof2 δ₀ ℓ N) δm
          (fun x => ρt x + Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) B m.1 : ℝ) : ℂ) = _
  rw [hρ, hw, Complex.real_smul, mul_comm]
  rfl

end C2aux

theorem boxExpect_eq_torusExp [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n]
    (G : HiggsIF.Cfg (ZMod n) → ℂ) (hG : Measurable G) (hb : ∃ C : ℝ, ∀ ω, ‖G ω‖ ≤ C) :
    Higgs3dCurv.boxExpect n (Higgs3dCurv.ef ℓ N) (Higgs3dCurv.lamf ℓ N) (Higgs3dCurv.rhof2 δ₀ ℓ N) δm
        (fun ρ B m => G (fun p => Higgs3dCurv.curv (Higgs3dCurv.ef ℓ N) B m p,
                         fun x => ρ x - Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)))
      = HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ) G := by
  have h1 := C2aux.boxIntegral_eq_torusIntegral δ₀ ℓ δm hδ N n G hG hb
  have h2 := C2aux.boxIntegral_eq_torusIntegral δ₀ ℓ δm hδ N n (fun _ => (1 : ℂ))
    measurable_const ⟨1, fun _ => by simp⟩
  rw [C2aux.torusIntegral_one_complex] at h2
  unfold Higgs3dCurv.boxExpect HiggsIF.torusExp
  rw [h1]
  rw [show Higgs3dCurv.boxIntegral n (Higgs3dCurv.ef ℓ N) (Higgs3dCurv.lamf ℓ N)
      (Higgs3dCurv.rhof2 δ₀ ℓ N) δm (fun _ _ _ => 1) = _ from h2]
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

theorem admissible_even (j N n : ℕ) (hj : Even j) (h : Higgs3dCurv.Admissible j N n) : Even n := by
  obtain ⟨k, -, rfl⟩ := h
  exact (hj.mul_left k).mul_right _

theorem admissible_ne_zero (j N n : ℕ) (hj : 0 < j) (h : Higgs3dCurv.Admissible j N n) : n ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := h
  positivity

def pairOf (f : Higgs3dCurv.Source) : HiggsIF.Ambient := (fun μ ν ξ => f ξ μ ν, fun _ => 0)

theorem isTestPair_pairOf (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f) :
    HiggsIF.IsTestPair (pairOf f) := by
  obtain ⟨hs, hc, ha⟩ := hf
  refine ⟨fun μ ν x => ha x μ ν, fun μ ν => ?_, fun μ ν => ?_, contDiff_const,
    HasCompactSupport.zero⟩
  · exact contDiff_pi.1 (contDiff_pi.1 hs μ) ν
  · exact hc.comp_left (g := fun F : Fin 3 → Fin 3 → ℝ => F μ ν) rfl

def toPair (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f) : HiggsIF.T :=
  HiggsIF.mkT (pairOf f) (isTestPair_pairOf f hf)

def toPairD (f : Higgs3dCurv.Source) : HiggsIF.T :=
  @dite HiggsIF.T (Higgs3dCurv.IsTest f) (Classical.propDecidable _) (fun hf => toPair f hf) (fun _ => 0)

theorem toPairD_of_isTest (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f) :
    toPairD f = toPair f hf := by
  unfold toPairD
  exact dif_pos hf

def srcOf (σ : HiggsIF.T) : Higgs3dCurv.Source := fun ξ μ ν => σ.1.1 μ ν ξ

theorem isTest_srcOf (σ : HiggsIF.T) : Higgs3dCurv.IsTest (srcOf σ) := by
  have hσ := HiggsIF.T.isTestPair σ
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_pi.2 fun μ => contDiff_pi.2 fun ν => hσ.smooth_f μ ν
  · refine HasCompactSupport.intro (K := ⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν)) ?_ ?_
    · exact isCompact_iUnion fun μ => isCompact_iUnion fun ν => (hσ.compact_f μ ν).isCompact
    · intro x hx
      funext μ ν
      simp only [Set.mem_iUnion, not_exists] at hx
      exact image_eq_zero_of_notMem_tsupport (f := σ.1.1 μ ν) (hx μ ν)
  · intro x i j; exact hσ.antisymm i j x

theorem toPair_theta (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f)
    (hθ : Higgs3dCurv.IsTest (Higgs3dCurv.θ f)) :
    toPair (Higgs3dCurv.θ f) hθ = HiggsIF.theta (toPair f hf) := by
  have sgn_eq : ∀ i, Higgs3dCurv.sgn i = HiggsIF.sgn3 i := by
    intro i; fin_cases i <;> simp [Higgs3dCurv.sgn, HiggsIF.sgn3]
  have timeRefl_eq : Higgs3dCurv.timeRefl = HiggsIF.refl3 := by
    funext x i; simp only [Higgs3dCurv.timeRefl, HiggsIF.refl3, sgn_eq]
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext μ ν ξ
    show Higgs3dCurv.sgn μ * Higgs3dCurv.sgn ν * f (Higgs3dCurv.timeRefl ξ) μ ν
      = HiggsIF.sgn3 μ * HiggsIF.sgn3 ν * f (HiggsIF.refl3 ξ) μ ν
    rw [sgn_eq, sgn_eq, timeRefl_eq]
  · rfl

theorem toPair_shift (t : ℝ) (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f)
    (hs : Higgs3dCurv.IsTest (Higgs3dCurv.shift t f)) :
    toPair (Higgs3dCurv.shift t f) hs = HiggsIF.transl (Pi.single 2 t : HiggsIF.E3) (toPair f hf) := by
  have hv : t • (Pi.single 2 1 : Higgs3dCurv.R3) = (Pi.single 2 t : HiggsIF.E3) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext μ ν ξ
    show f (ξ - t • (Pi.single 2 1 : Higgs3dCurv.R3)) μ ν = f (ξ - (Pi.single 2 t : HiggsIF.E3)) μ ν
    rw [hv]
  · rfl

theorem toPair_sub (f g : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f) (hg : Higgs3dCurv.IsTest g)
    (hfg : Higgs3dCurv.IsTest (f - g)) : toPair (f - g) hfg = toPair f hf - toPair g hg := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · funext ξ
    show (0 : ℝ) = 0 - 0
    simp

theorem supportedPos_toPair (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f)
    (hp : Higgs3dCurv.PositiveTime f) : HiggsIF.SupportedPos (toPair f hf) := by
  refine ⟨fun μ ν => ?_, ?_⟩
  · exact (tsupport_comp_subset (g := fun F : Fin 3 → Fin 3 → ℝ => F μ ν) rfl f).trans hp
  · have h0 : tsupport (fun _ : HiggsIF.E3 => (0 : ℝ)) = ∅ := tsupport_zero
    show tsupport (fun _ : HiggsIF.E3 => (0 : ℝ)) ⊆ _
    rw [h0]
    exact Set.empty_subset _

theorem Phi_box_aux_B (ε x δ n : ℝ) (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hx : x * 2 ≤ -n ∨ n < x * 2) : ε * (n / 2 - 1) < |ε * (x + δ)| := by
  rcases hx with hx | hx
  · calc ε * (n / 2 - 1) < ε * (-(x + δ)) := by
          apply mul_lt_mul_of_pos_left _ hε; linarith
      _ = -(ε * (x + δ)) := by ring
      _ ≤ |ε * (x + δ)| := neg_le_abs _
  · calc ε * (n / 2 - 1) < ε * (x + δ) := by
          apply mul_lt_mul_of_pos_left _ hε; linarith
      _ ≤ |ε * (x + δ)| := le_abs_self _

theorem Phi_box_eq_Phi_per (ε ef : ℝ) (hε : 0 < ε) (n : ℕ) [NeZero n] (hn : Even n) (gd : ℝ → ℝ)
    (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f) (hfit : HiggsIF.Fits ε n (toPair f hf))
    (ρt : HiggsIF.Site (ZMod n) → ℝ) (B : Higgs3dCurv.Bond n → ℝ) (m : Higgs3dCurv.Plaq n → ℤ) :
    Higgs3dCurv.Phi n ε ef f B m
      = HiggsIF.Phi ε gd (toPair f hf)
          (HiggsIF.per n (fun p => Higgs3dCurv.curv ef B m p, ρt)) := by
  classical
  have hpair2 : ∀ ξ, (toPair f hf).1.2 ξ = 0 := fun _ => rfl

  let g : Higgs3dCurv.Plaq n → HiggsIF.Plaq ℤ := fun p => (fun i => (p.1 i).valMinAbs, p.2)
  have hginj : Function.Injective g := by
    intro p q hpq
    simp only [g, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    refine Prod.ext ?_ h2
    funext i
    have := congrFun h1 i
    rw [← ZMod.coe_valMinAbs (p.1 i), ← ZMod.coe_valMinAbs (q.1 i), this]
  let F : HiggsIF.Plaq ℤ → ℝ := fun p =>
    (toPair f hf).1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) *
      (HiggsIF.per n (fun p => Higgs3dCurv.curv ef B m p, ρt)).1 p

  have hsupp : Function.support F ⊆ Set.range g := by
    intro q hq
    by_contra hnot
    apply hq
    have hex : ∃ i, ¬ (q.1 i * 2 ∈ Set.Ioc (-(n : ℤ)) n) := by
      by_contra hall
      push Not at hall
      apply hnot
      refine ⟨(fun i => ((q.1 i : ℤ) : ZMod n), q.2), ?_⟩
      refine Prod.ext ?_ rfl
      funext i
      exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, hall i⟩
    obtain ⟨i, hi⟩ := hex
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hi
    have hx : (q.1 i : ℝ) * 2 ≤ -(n : ℝ) ∨ (n : ℝ) < (q.1 i : ℝ) * 2 := by
      rcases hi with hi | hi
      · left; exact_mod_cast hi
      · right; exact_mod_cast hi
    have hout : ε * ((n : ℝ) / 2 - 1) < |HiggsIF.plaqCentre ε q i| := by
      apply Phi_box_aux_B ε _ _ _ hε _ _ hx
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    have hz := (hfit (HiggsIF.plaqCentre ε q) ⟨i, hout⟩).1 q.2.1.1 q.2.1.2
    simp only [F, hz, zero_mul]
  have key : ∑' p : HiggsIF.Plaq ℤ, F p
      = ∑ p : Higgs3dCurv.Plaq n, f (Higgs3dCurv.centre ε p) p.2.1.1 p.2.1.2
          * Higgs3dCurv.curv ef B m p := by
    rw [← hginj.tsum_eq hsupp, tsum_fintype]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hcast : HiggsIF.castSite n (g p).1 = p.1 := by
      funext i
      exact ZMod.coe_valMinAbs (p.1 i)
    have hcent : HiggsIF.plaqCentre ε (g p) = Higgs3dCurv.centre ε p := by
      funext i
      have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
      simp only [HiggsIF.plaqCentre, Higgs3dCurv.centre, g]
      by_cases h1 : i = p.2.1.1
      · have h2 : i ≠ p.2.1.2 := h1 ▸ hne
        rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]
        ring
      · by_cases h2 : i = p.2.1.2
        · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]
          ring
        · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2]
          ring
    show f (HiggsIF.plaqCentre ε (g p)) p.2.1.1 p.2.1.2
        * Higgs3dCurv.curv ef B m (HiggsIF.castSite n (g p).1, p.2) = _
    rw [hcast, hcent]
  have hs : Real.sqrt ε ^ 3 = ε ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  unfold HiggsIF.Phi Higgs3dCurv.Phi
  simp only [hpair2, zero_mul, tsum_zero, mul_zero, add_zero]
  rw [hs]
  congr 1
  exact key.symm

def eltToAlg (a : Higgs3dCurv.Elt) (ha : ∀ i, Higgs3dCurv.IsTest (a.f i)) : HiggsIF.Alg :=
  ∑ i, a.c i • HiggsIF.basisE (toPair (a.f i) (ha i))

theorem sgn_eq_sgn3_A (i : Fin 3) : Higgs3dCurv.sgn i = HiggsIF.sgn3 i := by
  fin_cases i <;> simp [Higgs3dCurv.sgn, HiggsIF.sgn3]

theorem timeRefl_eq_refl3_A : Higgs3dCurv.timeRefl = HiggsIF.refl3 := by
  funext x i; simp only [Higgs3dCurv.timeRefl, HiggsIF.refl3, sgn_eq_sgn3_A]

theorem isTest_theta_A {f : Higgs3dCurv.Source} (hf : Higgs3dCurv.IsTest f) :
    Higgs3dCurv.IsTest (Higgs3dCurv.θ f) := by
  have h : Higgs3dCurv.θ f = srcOf (HiggsIF.theta (toPair f hf)) := by
    funext ξ μ ν
    show Higgs3dCurv.sgn μ * Higgs3dCurv.sgn ν * f (Higgs3dCurv.timeRefl ξ) μ ν
      = HiggsIF.sgn3 μ * HiggsIF.sgn3 ν * f (HiggsIF.refl3 ξ) μ ν
    rw [sgn_eq_sgn3_A, sgn_eq_sgn3_A, timeRefl_eq_refl3_A]
  rw [h]; exact isTest_srcOf _

theorem isTest_shift_A (t : ℝ) {f : Higgs3dCurv.Source} (hf : Higgs3dCurv.IsTest f) :
    Higgs3dCurv.IsTest (Higgs3dCurv.shift t f) := by
  have h : Higgs3dCurv.shift t f
      = srcOf (HiggsIF.transl (Pi.single 2 t : HiggsIF.E3) (toPair f hf)) := by
    funext ξ μ ν
    show f (ξ - t • (Pi.single 2 1 : Higgs3dCurv.R3)) μ ν = f (ξ - (Pi.single 2 t : HiggsIF.E3)) μ ν
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [h]; exact isTest_srcOf _

theorem isTest_neg_A {f : Higgs3dCurv.Source} (hf : Higgs3dCurv.IsTest f) :
    Higgs3dCurv.IsTest (-f) := by
  refine ⟨hf.1.neg, hf.2.1.neg, fun x i j => ?_⟩
  show -(f x i j) = -(-(f x j i))
  rw [hf.2.2 x i j]

theorem isTest_sub_A {f g : Higgs3dCurv.Source} (hf : Higgs3dCurv.IsTest f)
    (hg : Higgs3dCurv.IsTest g) : Higgs3dCurv.IsTest (f - g) := by
  refine ⟨hf.1.sub hg.1, ?_, fun x i j => ?_⟩
  · rw [sub_eq_add_neg]; exact hf.2.1.add hg.2.1.neg
  · show f x i j - g x i j = -(f x j i - g x j i)
    rw [hf.2.2 x i j, hg.2.2 x i j]; ring

theorem toPair_neg_A (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f)
    (hn : Higgs3dCurv.IsTest (-f)) : toPair (-f) hn = -toPair f hf := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · funext ξ
    show (0 : ℝ) = -0
    simp

theorem ThetaA_zero_A : HiggsIF.ThetaA 0 = 0 := by
  unfold HiggsIF.ThetaA
  simp

theorem ThetaA_add_A (x y : HiggsIF.Alg) :
    HiggsIF.ThetaA (x + y) = HiggsIF.ThetaA x + HiggsIF.ThetaA y := by
  unfold HiggsIF.ThetaA
  rw [AddMonoidAlgebra.coeff_add, Finsupp.mapRange_add (map_add _), AddMonoidAlgebra.ofCoeff_add,
    AddMonoidAlgebra.mapDomain_add]

theorem ThetaA_sum_A {ι : Type*} (s : Finset ι) (g : ι → HiggsIF.Alg) :
    HiggsIF.ThetaA (∑ i ∈ s, g i) = ∑ i ∈ s, HiggsIF.ThetaA (g i) :=
  map_sum ({ toFun := HiggsIF.ThetaA, map_zero' := ThetaA_zero_A, map_add' := ThetaA_add_A } :
    HiggsIF.Alg →+ HiggsIF.Alg) g s

theorem ThetaA_single_A (σ : HiggsIF.T) (r : ℂ) :
    HiggsIF.ThetaA (AddMonoidAlgebra.single σ r)
      = AddMonoidAlgebra.single (-HiggsIF.theta σ) (star r) := by
  unfold HiggsIF.ThetaA
  rw [AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single, AddMonoidAlgebra.ofCoeff_single,
    AddMonoidAlgebra.mapDomain_single]
  rfl

theorem tauA_sum_A (t : ℝ) {ι : Type*} (s : Finset ι) (g : ι → HiggsIF.Alg) :
    HiggsIF.tauA t (∑ i ∈ s, g i) = ∑ i ∈ s, HiggsIF.tauA t (g i) :=
  map_sum ({ toFun := HiggsIF.tauA t,
             map_zero' := AddMonoidAlgebra.mapDomain_zero _,
             map_add' := AddMonoidAlgebra.mapDomain_add _ } : HiggsIF.Alg →+ HiggsIF.Alg) g s

theorem tauA_single_A (t : ℝ) (σ : HiggsIF.T) (r : ℂ) :
    HiggsIF.tauA t (AddMonoidAlgebra.single σ r)
      = AddMonoidAlgebra.single (HiggsIF.transl (Pi.single 2 t : HiggsIF.E3) σ) r :=
  AddMonoidAlgebra.mapDomain_single

theorem eltToAlg_eq_A (a : Higgs3dCurv.Elt) (ha : ∀ i, Higgs3dCurv.IsTest (a.f i)) :
    eltToAlg a ha = ∑ i, AddMonoidAlgebra.single (toPair (a.f i) (ha i)) (a.c i) := by
  simp only [eltToAlg, HiggsIF.basisE, AddMonoidAlgebra.smul_single', mul_one]

theorem eltToAlg_mem_Aplus (a : Higgs3dCurv.Elt) (ha : a.IsPos) :
    eltToAlg a (fun i => (ha i).1) ∈ HiggsIF.Aplus := by
  unfold eltToAlg
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_, supportedPos_toPair (a.f i) (ha i).1 (ha i).2, rfl⟩

theorem Sform_eq (Z : Higgs3dCurv.Source → ℂ) (S : HiggsIF.Alg →ₗ[ℂ] ℂ)
    (hS : ∀ (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f), S (HiggsIF.basisE (toPair f hf)) = Z f)
    (a b : Higgs3dCurv.Elt) (ha : ∀ i, Higgs3dCurv.IsTest (a.f i)) (hb : ∀ i, Higgs3dCurv.IsTest (b.f i))
    (t : ℝ) :
    Higgs3dCurv.Sform Z a b = S (HiggsIF.ThetaA (eltToAlg a ha) * eltToAlg b hb) ∧
    Higgs3dCurv.SformShift Z t a b
      = S (HiggsIF.ThetaA (eltToAlg a ha) * HiggsIF.tauA t (eltToAlg b hb)) ∧
    Higgs3dCurv.Sbar Z a = S (HiggsIF.ThetaA (eltToAlg a ha)) ∧
    Higgs3dCurv.Sval Z b = S (eltToAlg b hb) := by
  have hSs : ∀ (σ : HiggsIF.T) (r : ℂ),
      S (AddMonoidAlgebra.single σ r) = r * S (HiggsIF.basisE σ) := by
    intro σ r
    rw [HiggsIF.basisE, ← smul_eq_mul, ← map_smul, AddMonoidAlgebra.smul_single', mul_one]
  have hTA : HiggsIF.ThetaA (eltToAlg a ha)
      = ∑ i, AddMonoidAlgebra.single (-HiggsIF.theta (toPair (a.f i) (ha i))) (star (a.c i)) := by
    rw [eltToAlg_eq_A, ThetaA_sum_A]
    simp only [ThetaA_single_A]
  have hTB : HiggsIF.tauA t (eltToAlg b hb)
      = ∑ j, AddMonoidAlgebra.single
          (toPair (Higgs3dCurv.shift t (b.f j)) (isTest_shift_A t (hb j))) (b.c j) := by
    rw [eltToAlg_eq_A, tauA_sum_A]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tauA_single_A, toPair_shift t (b.f j) (hb j)]
  have hθ : ∀ i, -HiggsIF.theta (toPair (a.f i) (ha i))
      = toPair (-Higgs3dCurv.θ (a.f i)) (isTest_neg_A (isTest_theta_A (ha i))) := by
    intro i
    rw [toPair_neg_A _ (isTest_theta_A (ha i)), toPair_theta _ (ha i)]
  have hsub : ∀ (i : Fin a.len) (g : Higgs3dCurv.Source) (hg : Higgs3dCurv.IsTest g),
      -HiggsIF.theta (toPair (a.f i) (ha i)) + toPair g hg
        = toPair (g - Higgs3dCurv.θ (a.f i)) (isTest_sub_A hg (isTest_theta_A (ha i))) := by
    intro i g hg
    rw [toPair_sub _ _ hg (isTest_theta_A (ha i)), toPair_theta _ (ha i)]
    abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTA, eltToAlg_eq_A b hb, Finset.sum_mul]
    simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, map_sum, hSs]
    unfold Higgs3dCurv.Sform
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsub i (b.f j) (hb j), hS]
  · rw [hTA, hTB, Finset.sum_mul]
    simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, map_sum, hSs]
    unfold Higgs3dCurv.SformShift
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsub i _ (isTest_shift_A t (hb j)), hS]
  · rw [hTA, map_sum]
    simp only [hSs]
    unfold Higgs3dCurv.Sbar
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hθ i, hS]
  · rw [eltToAlg_eq_A b hb, map_sum]
    simp only [hSs, hS]
    rfl

def IsClusterOfTorusMeans [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (δm : ℕ → ℕ → ℝ) (j N : ℕ)
    (ωN : (HiggsIF.Cfg ℤ → ℂ) → ℂ) : Prop :=
  ∀ s : Finset (HiggsIF.Cfg ℤ → ℂ), (∀ F ∈ s, HiggsIF.IsBBL F) → ∀ η : ℝ, 0 < η → ∀ n₀ : ℕ,
    ∃ n : ℕ, n₀ ≤ n ∧ Higgs3dCurv.Admissible j N n ∧ ∀ [NeZero n], ∀ F ∈ s,
      ‖HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N (δm N n) hδ) (fun ω => F (HiggsIF.per n ω))
          - ωN F‖ < η

def timeReflHomeo_B : Higgs3dCurv.R3 ≃ₜ Higgs3dCurv.R3 where
  toFun := Higgs3dCurv.timeRefl
  invFun := Higgs3dCurv.timeRefl
  left_inv := fun x => by
    funext i
    simp only [Higgs3dCurv.timeRefl, Higgs3dCurv.sgn]
    split_ifs <;> ring
  right_inv := fun x => by
    funext i
    simp only [Higgs3dCurv.timeRefl, Higgs3dCurv.sgn]
    split_ifs <;> ring
  continuous_toFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)

theorem contDiff_timeRefl_B : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Higgs3dCurv.timeRefl :=
  contDiff_pi.2 fun i => contDiff_const.mul (contDiff_apply ℝ ℝ i)

theorem isTest_shift_B (t : ℝ) (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f) :
    Higgs3dCurv.IsTest (Higgs3dCurv.shift t f) := by
  refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), ?_, fun x i j => hf.2.2 _ i j⟩
  exact hf.2.1.comp_homeomorph (Homeomorph.subRight (t • (Pi.single 2 1 : Higgs3dCurv.R3)))

theorem isTest_theta_B (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f) :
    Higgs3dCurv.IsTest (Higgs3dCurv.θ f) := by
  refine ⟨?_, ?_, ?_⟩
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiff_const.mul ?_
    exact ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hf.1)).comp
      contDiff_timeRefl_B
  · have h1 : HasCompactSupport (f ∘ timeReflHomeo_B) := hf.2.1.comp_homeomorph _
    have h2 := h1.comp_left (g := fun (M : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) =>
      Higgs3dCurv.sgn i * Higgs3dCurv.sgn j * M i j) (by funext i j; simp)
    exact h2
  · intro x i j
    simp only [Higgs3dCurv.θ]
    rw [hf.2.2 _ i j]
    ring

theorem isTest_sub_B (f g : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f)
    (hg : Higgs3dCurv.IsTest g) : Higgs3dCurv.IsTest (f - g) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, fun x i j => ?_⟩
  simp only [Pi.sub_apply]
  rw [hf.2.2 x i j, hg.2.2 x i j]
  ring

theorem iota_basisE_B (ε : ℝ) (gd : ℝ → ℝ) (σ : HiggsIF.T) :
    HiggsIF.iota ε gd (HiggsIF.basisE σ) = HiggsIF.expPhi ε gd σ := by
  unfold HiggsIF.iota HiggsIF.basisE
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · exact one_smul ℂ _
  · exact zero_smul ℂ _

theorem ThetaA_basisE_B (σ : HiggsIF.T) :
    HiggsIF.ThetaA (HiggsIF.basisE σ) = HiggsIF.basisE (-HiggsIF.theta σ) := by
  unfold HiggsIF.ThetaA HiggsIF.basisE
  rw [AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single, map_one,
    AddMonoidAlgebra.ofCoeff_single, AddMonoidAlgebra.mapDomain_single]

theorem tauA_basisE_B (t : ℝ) (σ : HiggsIF.T) :
    HiggsIF.tauA t (HiggsIF.basisE σ)
      = HiggsIF.basisE (HiggsIF.transl (Pi.single 2 t : HiggsIF.E3) σ) := by
  unfold HiggsIF.tauA HiggsIF.translA HiggsIF.basisE
  rw [AddMonoidAlgebra.mapDomain_single]

theorem basisE_mul_B (σ σ' : HiggsIF.T) :
    HiggsIF.basisE σ * HiggsIF.basisE σ' = HiggsIF.basisE (σ + σ') := by
  unfold HiggsIF.basisE
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

theorem rpow_three_halves_of_nonpos_B {x : ℝ} (hx : x ≤ 0) : x ^ (3 / 2 : ℝ) = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · rw [Real.rpow_def_of_neg hx]
    have : (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
  · rw [hx]
    exact Real.zero_rpow (by norm_num)

theorem Phi_zero_finite_B (ε : ℝ) (σ : HiggsIF.T) :
    ∃ (P : Finset (HiggsIF.Plaq ℤ)) (a : HiggsIF.Plaq ℤ → ℝ),
      ∀ ω : HiggsIF.Cfg ℤ, HiggsIF.Phi ε (fun _ => 0) σ ω = ∑ p ∈ P, a p * ω.1 p := by
  classical
  set a : HiggsIF.Plaq ℤ → ℝ := fun p =>
    ε ^ (3 / 2 : ℝ) * σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) with ha
  have hfin : (Function.support a).Finite := by
    by_cases hε : ε ≤ 0
    · have : Function.support a = ∅ := by
        ext p
        simp [a, rpow_three_halves_of_nonpos_B hε]
      rw [this]
      exact Set.finite_empty
    · push Not at hε

      have hK : IsCompact (⋃ μ : Fin 3, ⋃ ν : Fin 3, tsupport (σ.1.1 μ ν)) :=
        isCompact_iUnion fun μ => isCompact_iUnion fun ν => σ.isTestPair.compact_f μ ν
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
      obtain ⟨M, hM⟩ := exists_nat_gt (C / ε + 1)
      refine (Set.Finite.prod (Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-(M : ℤ)) M)
        (fun _ => Set.finite_Icc _ _)) (Set.finite_univ (α := HiggsIF.Dir2))).subset ?_
      intro p hp
      have hne : σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) ≠ 0 := by
        intro h0
        apply hp
        simp [a, h0]
      have hmem : HiggsIF.plaqCentre ε p ∈ ⋃ μ : Fin 3, ⋃ ν : Fin 3, tsupport (σ.1.1 μ ν) :=
        Set.mem_iUnion.2 ⟨p.2.1.1, Set.mem_iUnion.2 ⟨p.2.1.2, subset_tsupport _ hne⟩⟩
      have hnorm := hC _ hmem
      refine ⟨Set.mem_univ_pi.2 fun i => ?_, Set.mem_univ _⟩
      have hi : ‖HiggsIF.plaqCentre ε p i‖ ≤ C := (norm_le_pi_norm _ i).trans hnorm
      rw [Real.norm_eq_abs, HiggsIF.plaqCentre, abs_le] at hi
      have hδ0 : (0 : ℝ) ≤ (if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0) := by
        split_ifs <;> norm_num
      have hδ1 : (if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0 : ℝ) ≤ 1 / 2 := by
        split_ifs <;> norm_num
      have hCe : C / ε * ε = C := div_mul_cancel₀ C hε.ne'
      have h1 : ((p.1 i : ℤ) : ℝ) ≤ C / ε := by
        by_contra hcon
        push Not at hcon
        have := mul_lt_mul_of_pos_right hcon hε
        nlinarith
      have h2 : -(C / ε) - 1 ≤ ((p.1 i : ℤ) : ℝ) := by
        by_contra hcon
        push Not at hcon
        have := mul_lt_mul_of_pos_right hcon hε
        nlinarith
      constructor
      · have : (-(M : ℝ)) ≤ ((p.1 i : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      · have : ((p.1 i : ℤ) : ℝ) ≤ (M : ℝ) := by linarith
        exact_mod_cast this
  refine ⟨hfin.toFinset, a, fun ω => ?_⟩
  unfold HiggsIF.Phi
  simp only [mul_zero, tsum_zero, add_zero]
  rw [← tsum_mul_left]
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [a]
    ring
  · intro p hp
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp
    simp only [a] at hp
    rw [← mul_assoc, hp, zero_mul]

theorem isBBL_expPhi_B (ε : ℝ) (σ : HiggsIF.T) :
    HiggsIF.IsBBL (HiggsIF.expPhi ε (fun _ => 0) σ) := by
  obtain ⟨P, a, hPa⟩ := Phi_zero_finite_B ε σ
  have hfun : HiggsIF.expPhi ε (fun _ => 0) σ
      = fun ω => Complex.exp (Complex.I * (((∑ p ∈ P, a p * ω.1 p : ℝ)) : ℂ)) := by
    funext ω
    simp only [HiggsIF.expPhi, hPa]
  rw [hfun]
  refine ⟨?_, ⟨1, fun ω => ?_⟩, ⟨P, ∅, fun ω ω' h1 _ => ?_⟩⟩
  · refine Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ?_))
    refine Finset.measurable_sum _ (fun p _ => measurable_const.mul ?_)
    exact (measurable_pi_apply p).comp measurable_fst
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · simp only
    rw [Finset.sum_congr rfl (fun p hp => by rw [h1 p hp])]

theorem isBBL_zero_B : HiggsIF.IsBBL (0 : HiggsIF.Cfg ℤ → ℂ) :=
  ⟨measurable_const, ⟨0, fun _ => by simp⟩, ⟨∅, ∅, fun _ _ _ _ => rfl⟩⟩

theorem isBBL_add_B {F G : HiggsIF.Cfg ℤ → ℂ} (hF : HiggsIF.IsBBL F) (hG : HiggsIF.IsBBL G) :
    HiggsIF.IsBBL (F + G) := by
  classical
  obtain ⟨C₁, hC₁⟩ := hF.bounded
  obtain ⟨C₂, hC₂⟩ := hG.bounded
  obtain ⟨P₁, X₁, h₁⟩ := hF.isLocal
  obtain ⟨P₂, X₂, h₂⟩ := hG.isLocal
  refine ⟨hF.measurable.add hG.measurable, ⟨C₁ + C₂, fun ω => ?_⟩, ⟨P₁ ∪ P₂, X₁ ∪ X₂, ?_⟩⟩
  · exact (norm_add_le _ _).trans (add_le_add (hC₁ ω) (hC₂ ω))
  · intro ω ω' hP hX
    simp only [Pi.add_apply]
    rw [h₁ ω ω' (fun p hp => hP p (Finset.mem_union_left _ hp))
        (fun x hx => hX x (Finset.mem_union_left _ hx)),
      h₂ ω ω' (fun p hp => hP p (Finset.mem_union_right _ hp))
        (fun x hx => hX x (Finset.mem_union_right _ hx))]

theorem isBBL_smul_B (z : ℂ) {F : HiggsIF.Cfg ℤ → ℂ} (hF : HiggsIF.IsBBL F) :
    HiggsIF.IsBBL (z • F) := by
  obtain ⟨C, hC⟩ := hF.bounded
  obtain ⟨P, X, h⟩ := hF.isLocal
  refine ⟨hF.measurable.const_smul z, ⟨‖z‖ * C, fun ω => ?_⟩, ⟨P, X, fun ω ω' hP hX => ?_⟩⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg z)
  · simp only [Pi.smul_apply]
    rw [h ω ω' hP hX]

end HiggsBridge

namespace TorusLibF

open HiggsIF HiggsBridge.C2aux

open scoped ENNReal

variable (n : ℕ) [NeZero n] (c : Coeffs)

abbrev CM := {m : Plaq (ZMod n) → ℤ // IsClosedForm m}

def nu : Measure ((Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ)) :=
  (siteMeasure (ZMod n) c).prod (bondMeasure (ZMod n) c)

def Φ (m : Plaq (ZMod n) → ℤ) (q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ)) : Cfg (ZMod n) :=
  (curv c.γ q.2 m, q.1)

def wd (m : Plaq (ZMod n) → ℤ) (q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (weight (ZMod n) c q.1 q.2 m)

def muM (m : Plaq (ZMod n) → ℤ) : Measure (Cfg (ZMod n)) :=
  ((nu n c).withDensity (wd n c m)).map (Φ n c m)

def muT : Measure (Cfg (ZMod n)) := Measure.sum fun m : CM n => muM n c m.1

instance sigmaFinite_site : SigmaFinite (siteMeasure (ZMod n) c) := by
  unfold siteMeasure; infer_instance

instance isFinite_bond : IsFiniteMeasure (bondMeasure (ZMod n) c) :=
  isFiniteMeasure_bondMeasure c

instance sFinite_bond : SFinite (bondMeasure (ZMod n) c) := by
  unfold bondMeasure; infer_instance

theorem measurable_Φ (m : Plaq (ZMod n) → ℤ) : Measurable (Φ n c m) := by
  unfold Φ
  exact ((continuous_curv c m).measurable.comp measurable_snd).prodMk measurable_fst

theorem measurable_wd (m : Plaq (ZMod n) → ℤ) : Measurable (wd n c m) :=
  (continuous_weight c m).measurable.ennreal_ofReal

theorem siteFactor_pos {r : ℝ} (hr : -c.ρ0 < r) : 0 < siteFactor c r := by
  unfold siteFactor
  have : 0 < c.ρ0 + r := by linarith
  positivity

theorem siteFactor_nonneg {r : ℝ} (hr : -c.ρ0 ≤ r) : 0 ≤ siteFactor c r := by
  unfold siteFactor
  have : 0 ≤ c.ρ0 + r := by linarith
  positivity

theorem weight_pos (ρt : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ)
    (h : ∀ x, -c.ρ0 < ρt x) : 0 < weight (ZMod n) c ρt B m := by
  unfold weight
  refine mul_pos (mul_pos (Finset.prod_pos fun x _ => siteFactor_pos c (h x))
    (Finset.prod_pos fun b _ => Real.exp_pos _)) (Finset.prod_pos fun p _ => Real.exp_pos _)

theorem weight_nonneg (ρt : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ)
    (h : ∀ x, -c.ρ0 ≤ ρt x) : 0 ≤ weight (ZMod n) c ρt B m := by
  unfold weight
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun x _ => siteFactor_nonneg c (h x))
    (Finset.prod_nonneg fun b _ => (Real.exp_pos _).le)) (Finset.prod_nonneg fun p _ => (Real.exp_pos _).le)

theorem siteMeasure_eq_Ioi : siteMeasure (ZMod n) c
    = (volume : Measure (Site (ZMod n) → ℝ)).restrict (Set.univ.pi fun _ => Set.Ioi (-c.ρ0)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  unfold siteMeasure
  congr 1
  funext x
  exact (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm

theorem ae_site_gt : ∀ᵐ ρt ∂(siteMeasure (ZMod n) c), ∀ x, -c.ρ0 < ρt x := by
  rw [siteMeasure_eq_Ioi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with ρt hρ
  simpa using hρ

theorem ae_site_ge : ∀ᵐ ρt ∂(siteMeasure (ZMod n) c), ∀ x, -c.ρ0 ≤ ρt x :=
  (ae_site_gt n c).mono fun ρt h x => (h x).le

theorem ae_nu_gt : ∀ᵐ q ∂(nu n c), ∀ x, -c.ρ0 < q.1 x :=
  (Measure.quasiMeasurePreserving_fst (μ := siteMeasure (ZMod n) c) (ν := bondMeasure (ZMod n) c)).ae
    (ae_site_gt n c)

theorem ae_nu_ge : ∀ᵐ q ∂(nu n c), ∀ x, -c.ρ0 ≤ q.1 x :=
  (ae_nu_gt n c).mono fun q h x => (h x).le

theorem integral_muM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Cfg (ZMod n) → E) (m : Plaq (ZMod n) → ℤ) (hF : Integrable F (muM n c m)) :
    ∫ ω, F ω ∂(muM n c m)
      = ∫ ρt, (∫ B, weight (ZMod n) c ρt B m • F (curv c.γ B m, ρt) ∂(bondMeasure (ZMod n) c))
          ∂(siteMeasure (ZMod n) c) := by
  have hlt : ∀ᵐ q ∂(nu n c), wd n c m q < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hae : ∀ᵐ q ∂(nu n c), (wd n c m q).toReal • F (Φ n c m q)
      = weight (ZMod n) c q.1 q.2 m • F (curv c.γ q.2 m, q.1) := by
    filter_upwards [ae_nu_ge n c] with q hq
    unfold wd Φ
    rw [ENNReal.toReal_ofReal (weight_nonneg n c q.1 q.2 m hq)]
  have h1 := (integrable_map_measure hF.aestronglyMeasurable
    (measurable_Φ n c m).aemeasurable).mp hF
  rw [Function.comp_def, integrable_withDensity_iff_integrable_smul' (measurable_wd n c m) hlt] at h1
  have hI := h1.congr hae
  unfold muM
  rw [integral_map (measurable_Φ n c m).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_wd n c m) hlt,
    integral_congr_ae hae]
  exact integral_prod _ hI

theorem torusIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Cfg (ZMod n) → E) (hF : Integrable F (muT n c)) :
    HiggsIF.torusIntegral (ZMod n) c F = ∫ ω, F ω ∂(muT n c) := by
  unfold HiggsIF.torusIntegral
  rw [muT, integral_sum_measure hF]
  exact tsum_congr fun m => (integral_muM n c F m.1 (hF.mono_measure (Measure.le_sum (fun m : CM n => muM n c m.1) m))).symm

theorem lintegral_muT (g : Cfg (ZMod n) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g ω ∂(muT n c) = ∑' m : CM n, ∫⁻ q, wd n c m.1 q * g (Φ n c m.1 q) ∂(nu n c) := by
  rw [muT, lintegral_sum_measure]
  refine tsum_congr fun m => ?_
  rw [muM, lintegral_map hg (measurable_Φ n c m.1),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_wd n c m.1)
    (g := fun q => g (Φ n c m.1 q)) (hg.comp (measurable_Φ n c m.1))]
  rfl

theorem lintegral_muT_lt_top (g : Cfg (ZMod n) → ℝ≥0∞) (hg : Measurable g)
    (h : (Bond (ZMod n) → ℝ) → (Plaq (ZMod n) → ℤ) → ℝ≥0∞) (hh : ∀ m, Measurable fun B => h B m)
    (hle : ∀ m q, wd n c m q * g (Φ n c m q) ≤ ‖siteF c q.1‖ₑ * h q.2 m)
    (hsum : ∑' m : CM n, ∫⁻ B, h B m.1 ∂(bondMeasure (ZMod n) c) ≠ ∞) :
    ∫⁻ ω, g ω ∂(muT n c) < ∞ := by
  rw [lintegral_muT n c g hg]
  have hs : ∫⁻ ρt, ‖siteF c ρt‖ₑ ∂(siteMeasure (ZMod n) c) ≠ ∞ :=
    (ne_of_lt (integrable_siteF c).2)
  calc ∑' m : CM n, ∫⁻ q, wd n c m.1 q * g (Φ n c m.1 q) ∂(nu n c)
      ≤ ∑' m : CM n, ∫⁻ q, ‖siteF c q.1‖ₑ * h q.2 m.1 ∂(nu n c) :=
        ENNReal.tsum_le_tsum fun m => lintegral_mono fun q => hle m.1 q
    _ = ∑' m : CM n, (∫⁻ ρt, ‖siteF c ρt‖ₑ ∂(siteMeasure (ZMod n) c))
          * ∫⁻ B, h B m.1 ∂(bondMeasure (ZMod n) c) := by
        refine tsum_congr fun m => ?_
        exact lintegral_prod_mul (continuous_siteF c).measurable.enorm.aemeasurable
          (hh m.1).aemeasurable
    _ = (∫⁻ ρt, ‖siteF c ρt‖ₑ ∂(siteMeasure (ZMod n) c))
          * ∑' m : CM n, ∫⁻ B, h B m.1 ∂(bondMeasure (ZMod n) c) := ENNReal.tsum_mul_left
    _ < ∞ := (ENNReal.mul_ne_top hs hsum).lt_top

theorem wd_le (m : Plaq (ZMod n) → ℤ) (q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ)) :
    wd n c m q ≤ ‖siteF c q.1‖ₑ * ENNReal.ofReal (plaqF c q.2 m) := by
  unfold wd
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_weight_le c q.1 q.2 m))

instance isFiniteMeasure_muT : IsFiniteMeasure (muT n c) := by
  constructor
  have := lintegral_muT_lt_top n c (fun _ => 1) measurable_const
    (fun B m => ENNReal.ofReal (plaqF c B m)) (fun m => (continuous_plaqF c m).measurable.ennreal_ofReal)
    (fun m q => by rw [mul_one]; exact wd_le n c m q) (tsum_lintegral_plaqF_ne_top c)
  simpa using this

theorem torusZ_eq : torusZ (ZMod n) c = (muT n c).real Set.univ := by
  unfold torusZ
  rw [torusIntegral_eq n c _ (integrable_const _), integral_const, smul_eq_mul, mul_one]

theorem isClosedForm_zero : IsClosedForm (0 : Plaq (ZMod n) → ℤ) := by
  intro x; simp [dPlaq]

theorem nu_univ_ne_zero : nu n c Set.univ ≠ 0 := by
  have hγ := c.γ_pos
  have hpi := Real.pi_pos
  rw [nu, ← Set.univ_prod_univ, Measure.prod_prod]
  refine mul_ne_zero ?_ ?_
  · unfold siteMeasure
    rw [Measure.pi_univ]
    refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
    rw [Measure.restrict_apply_univ, Real.volume_Ici]
    exact ENNReal.top_ne_zero
  · unfold bondMeasure
    rw [Measure.pi_univ]
    refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    refine ENNReal.ofReal_ne_zero_iff.mpr ?_
    have : 0 < Real.pi / c.γ := div_pos hpi hγ
    linarith

theorem muT_univ_ne_zero : muT n c Set.univ ≠ 0 := by
  intro h0
  have h1 : ∫⁻ _ω, (1 : ℝ≥0∞) ∂(muT n c) = 0 := by rw [lintegral_one, h0]
  rw [lintegral_muT n c _ measurable_const] at h1
  have h2 := ENNReal.tsum_eq_zero.mp h1 ⟨0, isClosedForm_zero n⟩
  simp only [mul_one] at h2
  rw [lintegral_eq_zero_iff (measurable_wd n c 0)] at h2
  have h3 : ∀ᵐ _q ∂(nu n c), False := by
    filter_upwards [h2, ae_nu_gt n c] with q hq hgt
    have hw := weight_pos n c q.1 q.2 0 hgt
    simp only [wd, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hq
    linarith
  apply nu_univ_ne_zero n c
  simpa using ae_iff.mp h3

theorem muT_real_pos : 0 < (muT n c).real Set.univ :=
  ENNReal.toReal_pos (muT_univ_ne_zero n c) (measure_ne_top _ _)

theorem torusExp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Cfg (ZMod n) → E) (hF : Integrable F (muT n c)) :
    torusExp (ZMod n) c F = ((muT n c).real Set.univ)⁻¹ • ∫ ω, F ω ∂(muT n c) := by
  unfold torusExp
  rw [torusIntegral_eq n c F hF, torusZ_eq]

theorem integrable_of_bdd (F : Cfg (ZMod n) → ℂ) (hFm : Measurable F)
    (hFb : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C) : Integrable F (muT n c) := by
  obtain ⟨C, hC⟩ := hFb
  exact Integrable.of_bound hFm.aestronglyMeasurable C (ae_of_all _ hC)

theorem ae_muT (P : Cfg (ZMod n) → Prop) (hP : MeasurableSet {ω | P ω})
    (h : ∀ m : Plaq (ZMod n) → ℤ, ∀ᵐ q ∂(nu n c), P (Φ n c m q)) : ∀ᵐ ω ∂(muT n c), P ω := by
  rw [muT, Measure.ae_sum_iff' hP]
  intro m
  rw [muM, ae_map_iff (measurable_Φ n c m.1).aemeasurable hP]
  exact (withDensity_absolutelyContinuous _ _).ae_le (h m.1)

theorem ae_muT_ge : ∀ᵐ ω ∂(muT n c), ∀ x, -c.ρ0 ≤ ω.2 x := by
  refine ae_muT n c _ ?_ fun m => (ae_nu_ge n c).mono fun q hq => hq
  have : {ω : Cfg (ZMod n) | ∀ x, -c.ρ0 ≤ ω.2 x} = ⋂ x, {ω | -c.ρ0 ≤ ω.2 x} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun x =>
    measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)

def plaqF4 (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : ℝ :=
  ∏ p : Plaq (ZMod n), Real.exp (-(curv c.γ B m p) ^ 2 / 4)

def thetaBound4 (γ : ℝ) : ℝ :=
  ∑' k : ℤ, |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * ((2 * Real.pi / γ) ^ 2 / (4 * Real.pi) * (k : ℝ) ^ 2
          - 2 * ((4 * Real.pi / γ) * (2 * Real.pi / γ) / (4 * Real.pi)) * |(k : ℝ)|))

theorem exp_shift_le4 (A c a : ℝ) (hc : 0 < c) (ha : |a| ≤ A) (k : ℤ) :
    Real.exp (-(a + c * k) ^ 2 / 4)
      ≤ |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * (c ^ 2 / (4 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (4 * Real.pi)) * |(k : ℝ)|)) := by
  rw [pow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  have hpi := Real.pi_pos
  have e1 : -Real.pi * (c ^ 2 / (4 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (4 * Real.pi)) * |(k : ℝ)|)
        = -(c ^ 2 * (k : ℝ) ^ 2) / 4 + A * c * |(k : ℝ)| / 2 := by
    field_simp
    ring
  rw [e1]
  have h1 : -(a * (c * k)) ≤ |a| * (c * |(k : ℝ)|) := by
    have : |a * (c * k)| = |a| * (c * |(k : ℝ)|) := by
      rw [abs_mul, abs_mul, abs_of_pos hc]
    rw [← this]; exact neg_le_abs _
  have h2 : |a| * (c * |(k : ℝ)|) ≤ A * (c * |(k : ℝ)|) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  nlinarith [sq_nonneg a]

theorem summable_exp_shift_bound4 (A c : ℝ) (hc : 0 < c) :
    Summable fun k : ℤ => |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * (c ^ 2 / (4 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (4 * Real.pi)) * |(k : ℝ)|)) := by
  have hT : 0 < c ^ 2 / (4 * Real.pi) := by positivity
  simpa using summable_pow_mul_jacobiTheta₂_term_bound (A * c / (4 * Real.pi)) hT 0

theorem tsum_plaqF4_le (B : Bond (ZMod n) → ℝ)
    (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) :
    ∑' m : Plaq (ZMod n) → ℤ, ENNReal.ofReal (plaqF4 n c B m)
      ≤ ENNReal.ofReal (thetaBound4 c.γ) ^ Fintype.card (Plaq (ZMod n)) := by
  have hγ := c.γ_pos
  calc ∑' m : Plaq (ZMod n) → ℤ, ENNReal.ofReal (plaqF4 n c B m)
      = ∑' m : Plaq (ZMod n) → ℤ, ∏ p, ENNReal.ofReal
          (Real.exp (-(dBond B p + 2 * Real.pi / c.γ * (m p : ℝ)) ^ 2 / 4)) := by
        congr 1; funext m
        unfold plaqF4 curv
        rw [ENNReal.ofReal_prod_of_nonneg (fun p _ => (Real.exp_pos _).le)]
    _ ≤ ∏ p, ∑' k : ℤ, ENNReal.ofReal
          (Real.exp (-(dBond B p + 2 * Real.pi / c.γ * (k : ℝ)) ^ 2 / 4)) :=
        tsum_pi_prod_le (fun p k => ENNReal.ofReal
          (Real.exp (-(dBond B p + 2 * Real.pi / c.γ * (k : ℝ)) ^ 2 / 4)))
    _ ≤ ∏ p : Plaq (ZMod n), ENNReal.ofReal (thetaBound4 c.γ) := by
        apply Finset.prod_le_prod' fun p _ => ?_
        unfold thetaBound4
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_exp_shift_bound4 _ _ (by positivity))]
        exact ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
          (exp_shift_le4 _ _ _ (by positivity) (abs_dBond_le c B hB p) k)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

theorem continuous_plaqF4 (m : Plaq (ZMod n) → ℤ) : Continuous fun B => plaqF4 n c B m := by
  unfold plaqF4 curv dBond
  fun_prop

theorem tsum_lintegral_plaqF4_ne_top :
    ∑' m : CM n, ∫⁻ B, ENNReal.ofReal (plaqF4 n c B m.1) ∂(bondMeasure (ZMod n) c) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun m => ∫⁻ B, ENNReal.ofReal (plaqF4 n c B m) ∂(bondMeasure (ZMod n) c)))
  rw [← lintegral_tsum (fun m => (continuous_plaqF4 n c m).measurable.ennreal_ofReal.aemeasurable)]
  refine ne_top_of_le_ne_top ?_
    (lintegral_mono_ae ((ae_box c).mono fun B hB => tsum_plaqF4_le n c B hB))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)

theorem plaqF_eq_sq (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    plaqF c B m = plaqF4 n c B m * plaqF4 n c B m := by
  unfold plaqF plaqF4
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.exp_add]
  ring_nf

theorem plaqF4_nonneg (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : 0 ≤ plaqF4 n c B m :=
  Finset.prod_nonneg fun p _ => (Real.exp_pos _).le

theorem plaqF4_mul_sq_le (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) (p : Plaq (ZMod n)) :
    plaqF4 n c B m * (curv c.γ B m p) ^ 2 ≤ 4 := by
  set x := curv c.γ B m p
  have hle : plaqF4 n c B m ≤ Real.exp (-x ^ 2 / 4) := by
    unfold plaqF4
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    have h1 : ∏ q ∈ Finset.univ.erase p, Real.exp (-(curv c.γ B m q) ^ 2 / 4) ≤ 1 :=
      Finset.prod_le_one₀ (fun q _ => (Real.exp_pos _).le) (fun q _ => by
        apply Real.exp_le_one_iff.mpr
        have := sq_nonneg (curv c.γ B m q)
        linarith)
    calc Real.exp (-x ^ 2 / 4) * ∏ q ∈ Finset.univ.erase p, Real.exp (-(curv c.γ B m q) ^ 2 / 4)
        ≤ Real.exp (-x ^ 2 / 4) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have hx : x ^ 2 * Real.exp (-x ^ 2 / 4) ≤ 4 := by
    have h2 := Real.add_one_le_exp (x ^ 2 / 4)
    have h3 : Real.exp (-x ^ 2 / 4) * Real.exp (x ^ 2 / 4) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h4 := Real.exp_pos (-x ^ 2 / 4)
    nlinarith [sq_nonneg x]
  calc plaqF4 n c B m * x ^ 2 ≤ Real.exp (-x ^ 2 / 4) * x ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ ≤ 4 := by linarith

theorem plaqF_mul_sq_le (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) (p : Plaq (ZMod n)) :
    plaqF c B m * (curv c.γ B m p) ^ 2 ≤ 4 * plaqF4 n c B m := by
  rw [plaqF_eq_sq, mul_assoc]
  have := plaqF4_mul_sq_le n c B m p
  have h0 := plaqF4_nonneg n c B m
  nlinarith

theorem integrable_sq_coord (p : Plaq (ZMod n)) :
    Integrable (fun ω : Cfg (ZMod n) => (ω.1 p) ^ 2) (muT n c) := by
  have hm : Measurable fun ω : Cfg (ZMod n) => (ω.1 p) ^ 2 :=
    ((measurable_pi_apply p).comp measurable_fst).pow_const 2
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lintegral_muT_lt_top n c (fun ω => ‖(ω.1 p) ^ 2‖ₑ) hm.enorm
    (fun B m => ENNReal.ofReal 4 * ENNReal.ofReal (plaqF4 n c B m))
    (fun m => (continuous_plaqF4 n c m).measurable.ennreal_ofReal.const_mul _) ?_ ?_
  · intro m q
    have hpl : 0 ≤ plaqF c q.2 m := Finset.prod_nonneg fun p _ => (Real.exp_pos _).le
    calc wd n c m q * ‖((Φ n c m q).1 p) ^ 2‖ₑ
        ≤ (‖siteF c q.1‖ₑ * ENNReal.ofReal (plaqF c q.2 m))
            * ENNReal.ofReal ((curv c.γ q.2 m p) ^ 2) := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_left (wd_le n c m q) _
      _ = ‖siteF c q.1‖ₑ * ENNReal.ofReal (plaqF c q.2 m * (curv c.γ q.2 m p) ^ 2) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul hpl]
      _ ≤ ‖siteF c q.1‖ₑ * ENNReal.ofReal (4 * plaqF4 n c q.2 m) := by
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (plaqF_mul_sq_le n c q.2 m p)) _
      _ = ‖siteF c q.1‖ₑ * (ENNReal.ofReal 4 * ENNReal.ofReal (plaqF4 n c q.2 m)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
  · have : ∀ m : CM n, ∫⁻ B, ENNReal.ofReal 4 * ENNReal.ofReal (plaqF4 n c B m.1)
        ∂(bondMeasure (ZMod n) c)
        = ENNReal.ofReal 4 * ∫⁻ B, ENNReal.ofReal (plaqF4 n c B m.1) ∂(bondMeasure (ZMod n) c) :=
      fun m => lintegral_const_mul _ (continuous_plaqF4 n c m.1).measurable.ennreal_ofReal
    rw [tsum_congr this, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tsum_lintegral_plaqF4_ne_top n c)

theorem integrable_lin_sq (a : Plaq (ZMod n) → ℝ) :
    Integrable (fun ω : Cfg (ZMod n) => (∑ p, a p * ω.1 p) ^ 2) (muT n c) := by
  have hm : Measurable fun ω : Cfg (ZMod n) => (∑ p, a p * ω.1 p) ^ 2 :=
    (Finset.measurable_sum _ fun p _ =>
      measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)).pow_const 2
  have hI : Integrable (fun ω : Cfg (ZMod n) => (∑ p, a p ^ 2) * ∑ p, (ω.1 p) ^ 2) (muT n c) :=
    (integrable_finsetSum Finset.univ fun p _ => integrable_sq_coord n c p).const_mul _
  refine hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun p => ω.1 p)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact h

end TorusLibF

namespace TorusLib

open HiggsIF

variable (c : Coeffs) (n : ℕ) [NeZero n]

theorem torusExp_add (F G : Cfg (ZMod n) → ℂ) (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C)
    (hGm : Measurable G) (hGb : ∃ C : ℝ, ∀ ω, ‖G ω‖ ≤ C) :
    torusExp (ZMod n) c (F + G) = torusExp (ZMod n) c F + torusExp (ZMod n) c G := by
  have hF := TorusLibF.integrable_of_bdd n c F hFm hFb
  have hG := TorusLibF.integrable_of_bdd n c G hGm hGb
  rw [TorusLibF.torusExp_eq n c _ (hF.add hG), TorusLibF.torusExp_eq n c F hF,
    TorusLibF.torusExp_eq n c G hG, ← smul_add, ← integral_add hF hG]
  rfl

theorem torusExp_smul (z : ℂ) (F : Cfg (ZMod n) → ℂ) :
    torusExp (ZMod n) c (z • F) = z * torusExp (ZMod n) c F := by
  unfold torusExp HiggsIF.torusIntegral
  have h : ∀ m : {m : Plaq (ZMod n) → ℤ // IsClosedForm m},
      ∫ ρt, (∫ B, weight (ZMod n) c ρt B m.1 • (z • F) (curv c.γ B m.1, ρt) ∂(bondMeasure (ZMod n) c))
        ∂(siteMeasure (ZMod n) c)
      = z * ∫ ρt, (∫ B, weight (ZMod n) c ρt B m.1 • F (curv c.γ B m.1, ρt) ∂(bondMeasure (ZMod n) c))
        ∂(siteMeasure (ZMod n) c) := by
    intro m
    have e : ∀ (ρt : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ),
        weight (ZMod n) c ρt B m.1 • (z • F) (curv c.γ B m.1, ρt)
          = z • (weight (ZMod n) c ρt B m.1 • F (curv c.γ B m.1, ρt)) := fun ρt B => by
      rw [Pi.smul_apply]
      exact smul_comm (weight (ZMod n) c ρt B m.1) z (F (curv c.γ B m.1, ρt))
    simp_rw [e, integral_smul, smul_eq_mul]
  rw [tsum_congr h, tsum_mul_left, Complex.real_smul, Complex.real_smul]
  ring

theorem torusExp_const (z : ℂ) : torusExp (ZMod n) c (fun _ => z) = z := by
  rw [TorusLibF.torusExp_eq n c _ (integrable_const z), integral_const, smul_smul,
    inv_mul_cancel₀ (TorusLibF.muT_real_pos n c).ne', one_smul]

theorem torusExp_norm_le (F : Cfg (ZMod n) → ℂ) (C : ℝ) (hFm : Measurable F) (hC : ∀ ω, ‖F ω‖ ≤ C) :
    ‖torusExp (ZMod n) c F‖ ≤ C := by
  have hZ := TorusLibF.muT_real_pos n c
  rw [TorusLibF.torusExp_eq n c F (TorusLibF.integrable_of_bdd n c F hFm ⟨C, hC⟩), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hZ.le)]
  have h := norm_integral_le_of_norm_le_const (μ := TorusLibF.muT n c) (ae_of_all _ hC)
  calc ((TorusLibF.muT n c).real Set.univ)⁻¹ * ‖∫ ω, F ω ∂(TorusLibF.muT n c)‖
      ≤ ((TorusLibF.muT n c).real Set.univ)⁻¹ * (C * (TorusLibF.muT n c).real Set.univ) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hZ.le)
    _ = C := by field_simp

theorem torusExp_nonneg (F : Cfg (ZMod n) → ℂ) (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C)
    (hpos : ∀ ω : Cfg (ZMod n), (∀ x, -c.ρ0 ≤ ω.2 x) → ∃ r : ℝ, 0 ≤ r ∧ F ω = (r : ℂ)) :
    ∃ r : ℝ, 0 ≤ r ∧ torusExp (ZMod n) c F = (r : ℂ) := by
  have hZ := TorusLibF.muT_real_pos n c
  have hF := TorusLibF.integrable_of_bdd n c F hFm hFb
  have hae : ∀ᵐ ω ∂(TorusLibF.muT n c), F ω = ((F ω).re : ℂ) ∧ 0 ≤ (F ω).re := by
    filter_upwards [TorusLibF.ae_muT_ge n c] with ω hω
    obtain ⟨r, hr, hFr⟩ := hpos ω hω
    rw [hFr]
    simp [hr]
  have h1 : ∫ ω, F ω ∂(TorusLibF.muT n c) = ((∫ ω, (F ω).re ∂(TorusLibF.muT n c) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (hae.mono fun ω h => h.1)
  have h2 : 0 ≤ ∫ ω, (F ω).re ∂(TorusLibF.muT n c) :=
    integral_nonneg_of_ae (hae.mono fun ω h => h.2)
  refine ⟨((TorusLibF.muT n c).real Set.univ)⁻¹ * ∫ ω, (F ω).re ∂(TorusLibF.muT n c),
    mul_nonneg (inv_nonneg.mpr hZ.le) h2, ?_⟩
  rw [TorusLibF.torusExp_eq n c F hF, h1, Complex.real_smul, Complex.ofReal_mul]

theorem torusJensen (G₁ G₂ : Cfg (ZMod n) → ℂ) (a : Plaq (ZMod n) → ℝ)
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) (hb : ∃ C : ℝ, ∀ ω, ‖G₁ ω‖ ≤ C ∧ ‖G₂ ω‖ ≤ C)
    (hle : ∀ ω, ‖G₁ ω - G₂ ω‖ ≤ |∑ p, a p * ω.1 p|) :
    ‖torusExp (ZMod n) c G₁ - torusExp (ZMod n) c G₂‖
      ≤ Real.sqrt (torusExp (ZMod n) c (fun ω => (∑ p, a p * ω.1 p) ^ 2)) := by
  obtain ⟨C, hC⟩ := hb
  set μ := TorusLibF.muT n c with hμ
  set Z := μ.real Set.univ with hZdef
  have hZ : 0 < Z := TorusLibF.muT_real_pos n c
  have hG1 := TorusLibF.integrable_of_bdd n c G₁ h₁ ⟨C, fun ω => (hC ω).1⟩
  have hG2 := TorusLibF.integrable_of_bdd n c G₂ h₂ ⟨C, fun ω => (hC ω).2⟩
  have hXm : Measurable fun ω : Cfg (ZMod n) => ∑ p, a p * ω.1 p :=
    Finset.measurable_sum _ fun p _ => measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)
  have hX2 : Integrable (fun ω : Cfg (ZMod n) => (∑ p, a p * ω.1 p) ^ 2) μ :=
    TorusLibF.integrable_lin_sq n c a
  have hXa : Integrable (fun ω : Cfg (ZMod n) => |∑ p, a p * ω.1 p|) μ := by
    refine ((integrable_const (1 : ℝ)).add hX2).mono' hXm.abs.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have := abs_nonneg (∑ p, a p * ω.1 p)
    have h' := sq_abs (∑ p, a p * ω.1 p)
    show |∑ p, a p * ω.1 p| ≤ 1 + (∑ p, a p * ω.1 p) ^ 2
    nlinarith [sq_nonneg (|∑ p, a p * ω.1 p| - 1)]
  set I := ∫ ω, |∑ p, a p * ω.1 p| ∂μ with hIdef
  set J := ∫ ω, (∑ p, a p * ω.1 p) ^ 2 ∂μ with hJdef
  have hI0 : 0 ≤ I := integral_nonneg fun ω => abs_nonneg _

  have hD : ‖∫ ω, (G₁ ω - G₂ ω) ∂μ‖ ≤ I :=
    (norm_integral_le_integral_norm _).trans (integral_mono (hG1.sub hG2).norm hXa hle)

  have hCS : I ^ 2 ≤ Z * J := by
    set t := I / Z with ht
    have key : ∫ ω, 2 * t * |∑ p, a p * ω.1 p| ∂μ ≤ ∫ ω, ((∑ p, a p * ω.1 p) ^ 2 + t ^ 2) ∂μ := by
      refine integral_mono (hXa.const_mul _) (hX2.add (integrable_const _)) fun ω => ?_
      have h' := sq_abs (∑ p, a p * ω.1 p)
      nlinarith [sq_nonneg (|∑ p, a p * ω.1 p| - t)]
    rw [integral_const_mul, integral_add hX2 (integrable_const _), integral_const, smul_eq_mul] at key
    have htZ : t * Z = I := div_mul_cancel₀ I hZ.ne'
    have hJ' : t ^ 2 * Z ≤ J := by
      rw [← hIdef, ← hJdef, ← hZdef] at key
      nlinarith [key, htZ]
    calc I ^ 2 = Z * (t ^ 2 * Z) := by rw [← htZ]; ring
      _ ≤ Z * J := mul_le_mul_of_nonneg_left hJ' hZ.le
  rw [TorusLibF.torusExp_eq n c G₁ hG1, TorusLibF.torusExp_eq n c G₂ hG2,
    TorusLibF.torusExp_eq n c _ hX2, ← smul_sub, ← integral_sub hG1 hG2, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hZ.le), smul_eq_mul]
  rw [← hμ, ← hZdef, ← hJdef]
  have hpos : 0 ≤ Z⁻¹ * I := mul_nonneg (inv_nonneg.mpr hZ.le) hI0
  calc Z⁻¹ * ‖∫ ω, (G₁ ω - G₂ ω) ∂μ‖ ≤ Z⁻¹ * I := mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hZ.le)
    _ = Real.sqrt ((Z⁻¹ * I) ^ 2) := (Real.sqrt_sq hpos).symm
    _ ≤ Real.sqrt (Z⁻¹ * J) := by
        apply Real.sqrt_le_sqrt
        have hZi : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZ.le
        calc (Z⁻¹ * I) ^ 2 = Z⁻¹ ^ 2 * I ^ 2 := by ring
          _ ≤ Z⁻¹ ^ 2 * (Z * J) := mul_le_mul_of_nonneg_left hCS (by positivity)
          _ = Z⁻¹ * J := by field_simp

end TorusLib

namespace HiggsBridge

def repPlaq_B (n : ℕ) (p : HiggsIF.Plaq (ZMod n)) : HiggsIF.Plaq ℤ :=
  (fun i => (p.1 i).valMinAbs, p.2)

theorem repPlaq_snd_B (n : ℕ) (p : HiggsIF.Plaq (ZMod n)) : (repPlaq_B n p).2 = p.2 := rfl

theorem repPlaq_injective_B (n : ℕ) : Function.Injective (repPlaq_B n) := by
  intro p q hpq
  simp only [repPlaq_B, Prod.mk.injEq] at hpq
  obtain ⟨h1, h2⟩ := hpq
  refine Prod.ext ?_ h2
  funext i
  have := congrFun h1 i
  rw [← ZMod.coe_valMinAbs (p.1 i), ← ZMod.coe_valMinAbs (q.1 i), this]

theorem castSite_repPlaq_B (n : ℕ) (p : HiggsIF.Plaq (ZMod n)) :
    HiggsIF.castSite n (repPlaq_B n p).1 = p.1 := by
  funext i
  exact ZMod.coe_valMinAbs (p.1 i)

theorem support_subset_repPlaq_B (ε : ℝ) (hε : 0 < ε) (n : ℕ) [NeZero n] (F : HiggsIF.Plaq ℤ → ℝ)
    (hF : ∀ q, (∃ i, ε * ((n : ℝ) / 2 - 1) < |HiggsIF.plaqCentre ε q i|) → F q = 0) :
    Function.support F ⊆ Set.range (repPlaq_B n) := by
  intro q hq
  by_contra hnot
  apply hq
  have hex : ∃ i, ¬ (q.1 i * 2 ∈ Set.Ioc (-(n : ℤ)) n) := by
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨(fun i => ((q.1 i : ℤ) : ZMod n), q.2), ?_⟩
    refine Prod.ext ?_ rfl
    funext i
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, hall i⟩
  obtain ⟨i, hi⟩ := hex
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hi
  have hx : (q.1 i : ℝ) * 2 ≤ -(n : ℝ) ∨ (n : ℝ) < (q.1 i : ℝ) * 2 := by
    rcases hi with hi | hi
    · left; exact_mod_cast hi
    · right; exact_mod_cast hi
  apply hF q ⟨i, ?_⟩
  apply Phi_box_aux_B ε _ _ _ hε _ _ hx
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

theorem tsum_plaq_eq_sum_B (ε : ℝ) (hε : 0 < ε) (n : ℕ) [NeZero n] (F : HiggsIF.Plaq ℤ → ℝ)
    (hF : ∀ q, (∃ i, ε * ((n : ℝ) / 2 - 1) < |HiggsIF.plaqCentre ε q i|) → F q = 0) :
    ∑' q, F q = ∑ p : HiggsIF.Plaq (ZMod n), F (repPlaq_B n p) := by
  rw [← (repPlaq_injective_B n).tsum_eq (support_subset_repPlaq_B ε hε n F hF), tsum_fintype]

theorem fitsBound_B (ε : ℝ) (hε : 0 < ε) (σ : HiggsIF.T) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → HiggsIF.Fits ε n σ := by
  have hK : IsCompact ((⋃ μ : Fin 3, ⋃ ν : Fin 3, tsupport (σ.1.1 μ ν)) ∪ tsupport σ.1.2) :=
    (isCompact_iUnion fun μ => isCompact_iUnion fun ν => σ.isTestPair.compact_f μ ν).union
      σ.isTestPair.compact_h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * C / ε + 2)
  refine ⟨n₀, fun n hn ξ hξi => ?_⟩
  obtain ⟨i, hi⟩ := hξi
  have hn' : (2 * C / ε + 2 : ℝ) < n := lt_of_lt_of_le hn₀ (by exact_mod_cast hn)
  have hm := mul_lt_mul_of_pos_right hn' hε
  have hce : 2 * C / ε * ε = 2 * C := div_mul_cancel₀ _ hε.ne'
  have hCn : C < ε * ((n : ℝ) / 2 - 1) := by nlinarith
  have hξ : ξ ∉ (⋃ μ : Fin 3, ⋃ ν : Fin 3, tsupport (σ.1.1 μ ν)) ∪ tsupport σ.1.2 := by
    intro hmem
    have h1 := hC ξ hmem
    have h2 : |ξ i| ≤ ‖ξ‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ξ i
    linarith
  refine ⟨fun μ ν => ?_, ?_⟩
  · by_contra hne
    exact hξ (Or.inl (Set.mem_iUnion.2 ⟨μ, Set.mem_iUnion.2 ⟨ν, subset_tsupport _ hne⟩⟩))
  · by_contra hne
    exact hξ (Or.inr (subset_tsupport _ hne))

def coeffIF_B (ε : ℝ) (σ : HiggsIF.T) (q : HiggsIF.Plaq ℤ) : ℝ :=
  ε ^ (3 / 2 : ℝ) * σ.1.1 q.2.1.1 q.2.1.2 (HiggsIF.plaqCentre ε q)

theorem coeffIF_eq_zero_B (ε : ℝ) (n : ℕ) (σ : HiggsIF.T) (hfit : HiggsIF.Fits ε n σ)
    (q : HiggsIF.Plaq ℤ) (hq : ∃ i, ε * ((n : ℝ) / 2 - 1) < |HiggsIF.plaqCentre ε q i|) :
    coeffIF_B ε σ q = 0 := by
  unfold coeffIF_B
  rw [(hfit _ hq).1, mul_zero]

theorem Phi_per_eq_B (ε : ℝ) (hε : 0 < ε) (n : ℕ) [NeZero n] (σ : HiggsIF.T)
    (hfit : HiggsIF.Fits ε n σ) (ω : HiggsIF.Cfg (ZMod n)) :
    HiggsIF.Phi ε (fun _ => 0) σ (HiggsIF.per n ω)
      = ∑ p : HiggsIF.Plaq (ZMod n), coeffIF_B ε σ (repPlaq_B n p) * ω.1 p := by
  unfold HiggsIF.Phi
  simp only [mul_zero, tsum_zero, add_zero]
  rw [← tsum_mul_left, tsum_plaq_eq_sum_B ε hε n]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [HiggsIF.per, castSite_repPlaq_B, coeffIF_B, repPlaq_snd_B, Prod.mk.eta]
    ring
  · intro q hq
    beta_reduce
    rw [(hfit _ hq).1, zero_mul, mul_zero]

theorem measurable_per_B (n : ℕ) : Measurable (HiggsIF.per n) := by
  unfold HiggsIF.per
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval (fun p => (measurable_pi_apply _).comp measurable_fst)
  · exact Measurable.of_eval (fun x => (measurable_pi_apply _).comp measurable_snd)

theorem measurable_expPhi_per_B (ε : ℝ) (σ : HiggsIF.T) (n : ℕ) :
    Measurable (fun ω => HiggsIF.expPhi ε (fun _ => 0) σ (HiggsIF.per n ω)) :=
  (isBBL_expPhi_B ε σ).measurable.comp (measurable_per_B n)

theorem norm_expPhi_B (ε : ℝ) (gd : ℝ → ℝ) (σ : HiggsIF.T) (ω : HiggsIF.Cfg ℤ) :
    ‖HiggsIF.expPhi ε gd σ ω‖ = 1 := by
  unfold HiggsIF.expPhi
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem Zbox_eq_torusExp_B [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (δm' : ℝ) (N n : ℕ) [NeZero n] (hn : Even n)
    (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f)
    (hfit : HiggsIF.Fits (HiggsIF.eps δ₀ N) n (toPair f hf)) :
    Higgs3dCurv.Zbox δ₀ ℓ δm' N n f
      = HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm' hδ)
          (fun ω => HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPair f hf) (HiggsIF.per n ω)) := by
  have hε : 0 < Higgs3dCurv.eps δ₀ N := HiggsIF.eps_pos hδ N
  unfold Higgs3dCurv.Zbox
  rw [dif_neg (NeZero.ne n)]
  unfold Higgs3dCurv.ZboxNZ
  rw [← boxExpect_eq_torusExp δ₀ ℓ δm' hδ N n _ (measurable_expPhi_per_B _ _ n)
    ⟨1, fun ω => le_of_eq (norm_expPhi_B _ _ _ _)⟩]
  congr 1
  funext ρ B m
  have key := Phi_box_eq_Phi_per (Higgs3dCurv.eps δ₀ N) (Higgs3dCurv.ef ℓ N) hε n hn (fun _ => 0) f hf
    hfit (fun x => ρ x - Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) B m
  rw [key]
  rfl

theorem norm_cexp_sub_le_B (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have h : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))
      = Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))

theorem torus_diff_le_B (H : HiggsIF.Interface) (c : HiggsIF.Coeffs) (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    [NeZero n] (hn : Even n) (σ τ : HiggsIF.T) (hσ : HiggsIF.Fits ε n σ) (hτ : HiggsIF.Fits ε n τ) :
    ‖HiggsIF.torusExp (ZMod n) c (fun ω => HiggsIF.expPhi ε (fun _ => 0) σ (HiggsIF.per n ω))
      - HiggsIF.torusExp (ZMod n) c (fun ω => HiggsIF.expPhi ε (fun _ => 0) τ (HiggsIF.per n ω))‖
      ≤ Real.sqrt (∑' q : HiggsIF.Plaq ℤ, (coeffIF_B ε σ q - coeffIF_B ε τ q) ^ 2) := by
  set a : HiggsIF.Plaq (ZMod n) → ℝ :=
    fun p => coeffIF_B ε σ (repPlaq_B n p) - coeffIF_B ε τ (repPlaq_B n p) with ha
  have hle : ∀ ω : HiggsIF.Cfg (ZMod n),
      ‖HiggsIF.expPhi ε (fun _ => 0) σ (HiggsIF.per n ω)
        - HiggsIF.expPhi ε (fun _ => 0) τ (HiggsIF.per n ω)‖ ≤ |∑ p, a p * ω.1 p| := by
    intro ω
    unfold HiggsIF.expPhi
    refine (norm_cexp_sub_le_B _ _).trans (le_of_eq ?_)
    rw [Phi_per_eq_B ε hε n σ hσ, Phi_per_eq_B ε hε n τ hτ, ← Finset.sum_sub_distrib]
    simp only [ha, sub_mul]
  have hJ := TorusLib.torusJensen c n _ _ a (measurable_expPhi_per_B ε σ n)
    (measurable_expPhi_per_B ε τ n)
    ⟨1, fun ω => ⟨le_of_eq (norm_expPhi_B _ _ _ _), le_of_eq (norm_expPhi_B _ _ _ _)⟩⟩ hle
  have hGM := (H.gaussianMoments c n hn a).2.1
  have hsum : ∑' q, (coeffIF_B ε σ q - coeffIF_B ε τ q) ^ 2 = ∑ p, a p ^ 2 := by
    rw [tsum_plaq_eq_sum_B ε hε n]
    intro q hq
    beta_reduce
    rw [coeffIF_eq_zero_B ε n σ hσ q hq, coeffIF_eq_zero_B ε n τ hτ q hq]
    ring
  rw [hsum]
  exact hJ.trans (Real.sqrt_le_sqrt hGM)

theorem coeffIF_toPair_sub_B (ε : ℝ) (f g : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f)
    (hg : Higgs3dCurv.IsTest g) (q : HiggsIF.Plaq ℤ) :
    coeffIF_B ε (toPair f hf) q - coeffIF_B ε (toPair g hg) q
      = ε ^ (3 / 2 : ℝ) * (f - g) (HiggsIF.plaqCentre ε q) q.2.1.1 q.2.1.2 := by
  show ε ^ (3 / 2 : ℝ) * f (HiggsIF.plaqCentre ε q) q.2.1.1 q.2.1.2
      - ε ^ (3 / 2 : ℝ) * g (HiggsIF.plaqCentre ε q) q.2.1.1 q.2.1.2 = _
  simp only [Pi.sub_apply]
  ring

def unitForm_B (d : HiggsIF.Dir2) (μ ν : Fin 3) : ℤ :=
  if (μ, ν) = d.1 then 1 else if (ν, μ) = d.1 then -1 else 0

theorem unitForm_antisymm_B :
    ∀ (d : HiggsIF.Dir2) (μ ν : Fin 3), unitForm_B d μ ν = -unitForm_B d ν μ := by
  unfold unitForm_B
  decide

theorem unitForm_self_B (d : HiggsIF.Dir2) : unitForm_B d d.1.1 d.1.2 = 1 := by
  simp [unitForm_B]

theorem plane_sep_B : ∀ d d' : HiggsIF.Dir2, d ≠ d' →
    ∃ i : Fin 3, ¬ ((i = d.1.1 ∨ i = d.1.2) ↔ (i = d'.1.1 ∨ i = d'.1.2)) := by
  decide

theorem abs_int_add_half_B (k : ℤ) (d : ℝ) (hd : d = 1 / 2 ∨ d = -(1 / 2)) :
    1 / 2 ≤ |(k : ℝ) + d| := by
  rw [le_abs]
  have hd' : -(1 / 2 : ℝ) ≤ d ∧ d ≤ 1 / 2 := by
    rcases hd with h | h <;> rw [h] <;> norm_num
  rcases lt_trichotomy k 0 with hk | hk | hk
  · right
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  · subst hk
    rcases hd with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  · left
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith

theorem plaqCentre_sep_B (ε : ℝ) (hε : 0 < ε) (q q' : HiggsIF.Plaq ℤ) (h : q' ≠ q) :
    ε / 4 ≤ dist (HiggsIF.plaqCentre ε q') (HiggsIF.plaqCentre ε q) := by
  have key : ∃ i : Fin 3, 1 / 2 ≤
      |((q'.1 i : ℤ) : ℝ) + (if i = q'.2.1.1 ∨ i = q'.2.1.2 then 1 / 2 else 0)
        - (((q.1 i : ℤ) : ℝ) + (if i = q.2.1.1 ∨ i = q.2.1.2 then 1 / 2 else 0))| := by
    by_cases hd : q'.2 = q.2
    · have h1 : q'.1 ≠ q.1 := fun h1 => h (Prod.ext h1 hd)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
      refine ⟨i, ?_⟩
      rw [hd]
      have hne : q'.1 i - q.1 i ≠ 0 := sub_ne_zero.2 hi
      have h1' : (1 : ℝ) ≤ |((q'.1 i - q.1 i : ℤ) : ℝ)| := by
        have := Int.one_le_abs hne
        rw [← Int.cast_abs]
        exact_mod_cast this
      push_cast at h1'
      have e : ((q'.1 i : ℤ) : ℝ) + (if i = q.2.1.1 ∨ i = q.2.1.2 then 1 / 2 else 0)
          - (((q.1 i : ℤ) : ℝ) + (if i = q.2.1.1 ∨ i = q.2.1.2 then 1 / 2 else 0))
          = ((q'.1 i : ℤ) : ℝ) - ((q.1 i : ℤ) : ℝ) := by ring
      rw [e]
      linarith
    · obtain ⟨i, hi⟩ := plane_sep_B q'.2 q.2 hd
      refine ⟨i, ?_⟩
      have e : ∀ a b : ℝ, ((q'.1 i : ℤ) : ℝ) + a - (((q.1 i : ℤ) : ℝ) + b)
          = ((q'.1 i - q.1 i : ℤ) : ℝ) + (a - b) := by
        intro a b; push_cast; ring
      rw [e]
      apply abs_int_add_half_B
      by_cases h1 : i = q'.2.1.1 ∨ i = q'.2.1.2
      · have h2 : ¬ (i = q.2.1.1 ∨ i = q.2.1.2) := fun h2 => hi (iff_of_true h1 h2)
        rw [if_pos h1, if_neg h2]; left; ring
      · have h2 : i = q.2.1.1 ∨ i = q.2.1.2 := by
          by_contra h2; exact hi (iff_of_false h1 h2)
        rw [if_neg h1, if_pos h2]; right; ring
  obtain ⟨i, hi⟩ := key
  have hdi : |HiggsIF.plaqCentre ε q' i - HiggsIF.plaqCentre ε q i|
      ≤ dist (HiggsIF.plaqCentre ε q') (HiggsIF.plaqCentre ε q) := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ i
  have he : |HiggsIF.plaqCentre ε q' i - HiggsIF.plaqCentre ε q i|
      = ε * |((q'.1 i : ℤ) : ℝ) + (if i = q'.2.1.1 ∨ i = q'.2.1.2 then 1 / 2 else 0)
        - (((q.1 i : ℤ) : ℝ) + (if i = q.2.1.1 ∨ i = q.2.1.2 then 1 / 2 else 0))| := by
    simp only [HiggsIF.plaqCentre]
    rw [← mul_sub, abs_mul, abs_of_pos hε]
  rw [he] at hdi
  nlinarith

def bump_B (ε : ℝ) (hε : 0 < ε) (q : HiggsIF.Plaq ℤ) : ContDiffBump (HiggsIF.plaqCentre ε q) :=
  ⟨ε / 8, ε / 4, by positivity, by linarith⟩

def phiB (ε : ℝ) (hε : 0 < ε) (q : HiggsIF.Plaq ℤ) : Higgs3dCurv.Source :=
  fun ξ μ ν => bump_B ε hε q ξ * (unitForm_B q.2 μ ν : ℝ)

theorem isTest_phiB (ε : ℝ) (hε : 0 < ε) (q : HiggsIF.Plaq ℤ) : Higgs3dCurv.IsTest (phiB ε hε q) := by
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_pi.2 fun μ => contDiff_pi.2 fun ν =>
      (bump_B ε hε q).contDiff.mul contDiff_const
  · exact (bump_B ε hε q).hasCompactSupport.comp_left
      (g := fun (r : ℝ) (μ ν : Fin 3) => r * (unitForm_B q.2 μ ν : ℝ)) (by funext μ ν; simp)
  · intro ξ μ ν
    simp only [phiB]
    rw [unitForm_antisymm_B q.2 μ ν]
    push_cast
    ring

theorem phiB_sample_B (ε : ℝ) (hε : 0 < ε) (q q' : HiggsIF.Plaq ℤ) :
    phiB ε hε q (HiggsIF.plaqCentre ε q') q'.2.1.1 q'.2.1.2 = if q' = q then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [phiB, unitForm_self_B]
    rw [(bump_B ε hε q').one_of_mem_closedBall
      (Metric.mem_closedBall_self (show (0 : ℝ) ≤ (bump_B ε hε q').rIn from
        (bump_B ε hε q').rIn_pos.le))]
    norm_num
  · simp only [phiB]
    rw [(bump_B ε hε q).zero_of_le_dist (plaqCentre_sep_B ε hε q q' h), zero_mul]

theorem isTest_zero_B : Higgs3dCurv.IsTest 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, fun x i j => by simp⟩

theorem isTest_add_B {f g : Higgs3dCurv.Source} (hf : Higgs3dCurv.IsTest f)
    (hg : Higgs3dCurv.IsTest g) : Higgs3dCurv.IsTest (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun x i j => ?_⟩
  simp only [Pi.add_apply]
  rw [hf.2.2 x i j, hg.2.2 x i j]
  ring

theorem isTest_smul_B (c : ℝ) {f : Higgs3dCurv.Source} (hf : Higgs3dCurv.IsTest f) :
    Higgs3dCurv.IsTest (c • f) := by
  refine ⟨hf.1.const_smul c, ?_, fun x i j => ?_⟩
  · exact hf.2.1.comp_left (g := fun M : Fin 3 → Fin 3 → ℝ => c • M) (smul_zero c)
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf.2.2 x i j]
    ring

def Rlev_B (ε : ℝ) (h : Higgs3dCurv.Source) : ℝ :=
  Real.sqrt (∑' q : HiggsIF.Plaq ℤ, (ε ^ (3 / 2 : ℝ) * h (HiggsIF.plaqCentre ε q) q.2.1.1 q.2.1.2) ^ 2)

theorem exists_countable_dense_B (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set Higgs3dCurv.Source, D.Countable ∧ (∀ g ∈ D, Higgs3dCurv.IsTest g) ∧
      ∀ f, Higgs3dCurv.IsTest f → ∀ η : ℝ, 0 < η → ∃ g ∈ D, Rlev_B ε (f - g) < η := by
  classical
  refine ⟨Set.range (fun S : Finset (HiggsIF.Plaq ℤ × ℚ) => ∑ x ∈ S, ((x.2 : ℚ) : ℝ) • phiB ε hε x.1),
    Set.countable_range _, ?_, ?_⟩
  · rintro g ⟨S, rfl⟩
    exact Finset.sum_induction _ Higgs3dCurv.IsTest (fun a b ha hb => isTest_add_B ha hb)
      isTest_zero_B (fun x _ => isTest_smul_B _ (isTest_phiB ε hε x.1))
  · intro f hf η hη
    set K : ℝ := ε ^ (3 / 2 : ℝ) with hKdef
    have hK : 0 < K := Real.rpow_pos_of_pos hε _
    obtain ⟨n₀, hn₀⟩ := fitsBound_B ε hε (toPair f hf)
    haveI : NeZero (n₀ + 1) := ⟨by omega⟩
    have hfit := hn₀ (n₀ + 1) (by omega)
    set P : Finset (HiggsIF.Plaq ℤ) := Finset.univ.image (repPlaq_B (n₀ + 1)) with hP
    set s : HiggsIF.Plaq ℤ → ℝ := fun q => f (HiggsIF.plaqCentre ε q) q.2.1.1 q.2.1.2 with hs
    have hsP : ∀ q, q ∉ P → s q = 0 := by
      intro q hq
      by_contra hne
      obtain ⟨p, rfl⟩ := support_subset_repPlaq_B ε hε (n₀ + 1) s
        (fun q' hq' => (hfit _ hq').1 _ _) hne
      exact hq (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    set M : ℝ := (P.card : ℝ) + 1 with hM
    have hMpos : 0 < M := by positivity
    set θ : ℝ := η ^ 2 / (M * K ^ 2) with hθ
    have hθpos : 0 < θ := by positivity
    set δ' : ℝ := min 1 θ with hδ'
    have hδ'pos : 0 < δ' := lt_min one_pos hθpos
    choose r hr using fun q => exists_rat_btwn (show s q - δ' < s q + δ' by linarith)
    refine ⟨∑ x ∈ P.image (fun q => (q, r q)), ((x.2 : ℚ) : ℝ) • phiB ε hε x.1, ⟨_, rfl⟩, ?_⟩
    have hsum_eq : ∑ x ∈ P.image (fun q => (q, r q)), ((x.2 : ℚ) : ℝ) • phiB ε hε x.1
        = ∑ q ∈ P, ((r q : ℚ) : ℝ) • phiB ε hε q := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact (Prod.mk.inj hxy).1
    rw [hsum_eq]
    have hg : ∀ q', (f - ∑ q ∈ P, ((r q : ℚ) : ℝ) • phiB ε hε q) (HiggsIF.plaqCentre ε q')
        q'.2.1.1 q'.2.1.2 = s q' - if q' ∈ P then ((r q' : ℚ) : ℝ) else 0 := by
      intro q'
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiB_sample_B,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hs]
    unfold Rlev_B
    rw [Real.sqrt_lt' hη, tsum_eq_sum (s := P)]
    · have hterm : ∀ q ∈ P, (K * (f - ∑ q ∈ P, ((r q : ℚ) : ℝ) • phiB ε hε q)
          (HiggsIF.plaqCentre ε q) q.2.1.1 q.2.1.2) ^ 2 ≤ η ^ 2 / M := by
        intro q hq
        rw [hg, if_pos hq]
        have h1 : |s q - ((r q : ℚ) : ℝ)| < δ' := by
          rw [abs_lt]; constructor <;> linarith [(hr q).1, (hr q).2]
        have h2 : |s q - ((r q : ℚ) : ℝ)| ≤ 1 := le_trans h1.le (min_le_left _ _)
        have h3 : |s q - ((r q : ℚ) : ℝ)| < θ := lt_of_lt_of_le h1 (min_le_right _ _)
        have h4 : (s q - ((r q : ℚ) : ℝ)) ^ 2 ≤ θ := by
          rw [← sq_abs]; nlinarith [abs_nonneg (s q - ((r q : ℚ) : ℝ))]
        have h5 : K ^ 2 * θ = η ^ 2 / M := by
          rw [hθ, mul_div_assoc', div_eq_div_iff (mul_ne_zero hMpos.ne' (pow_ne_zero 2 hK.ne'))
            hMpos.ne']
          ring
        calc (K * (s q - ((r q : ℚ) : ℝ))) ^ 2 = K ^ 2 * (s q - ((r q : ℚ) : ℝ)) ^ 2 := by ring
          _ ≤ K ^ 2 * θ := by gcongr
          _ = η ^ 2 / M := h5
      calc _ ≤ ∑ q ∈ P, η ^ 2 / M := Finset.sum_le_sum hterm
        _ = (P.card : ℝ) * (η ^ 2 / M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < η ^ 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hMpos]
          have : (P.card : ℝ) < M := by rw [hM]; linarith
          nlinarith [sq_pos_of_pos hη]
    · intro q hq
      rw [hg, if_neg hq, hsP q hq]
      ring

theorem torus_diff_le_Rlev_B (H : HiggsIF.Interface) (c : HiggsIF.Coeffs) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) [NeZero n] (hn : Even n) (f g : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f)
    (hg : Higgs3dCurv.IsTest g) (hff : HiggsIF.Fits ε n (toPair f hf))
    (hgf : HiggsIF.Fits ε n (toPair g hg)) :
    ‖HiggsIF.torusExp (ZMod n) c
          (fun ω => HiggsIF.expPhi ε (fun _ => 0) (toPair f hf) (HiggsIF.per n ω))
      - HiggsIF.torusExp (ZMod n) c
          (fun ω => HiggsIF.expPhi ε (fun _ => 0) (toPair g hg) (HiggsIF.per n ω))‖
      ≤ Rlev_B ε (f - g) := by
  refine (torus_diff_le_B H c ε hε n hn _ _ hff hgf).trans (le_of_eq ?_)
  unfold Rlev_B
  congr 1
  refine tsum_congr (fun q => ?_)
  rw [coeffIF_toPair_sub_B]

theorem isBBL_iota_B (ε : ℝ) (a : HiggsIF.Alg) : HiggsIF.IsBBL (HiggsIF.iota ε (fun _ => 0) a) := by
  unfold HiggsIF.iota
  generalize a.coeff = F
  induction F using Finsupp.induction with
  | zero =>
    simp only [Finsupp.sum_zero_index]
    exact isBBL_zero_B
  | single_add σ c F _ _ ih =>
    rw [Finsupp.sum_add_index' (h := fun σ z => z • HiggsIF.expPhi ε (fun _ => 0) σ)
        (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_single_index (h := fun σ z => z • HiggsIF.expPhi ε (fun _ => 0) σ)
        (zero_smul ℂ _)]
    exact isBBL_add_B (isBBL_smul_B c (isBBL_expPhi_B ε σ)) ih

theorem isBBL_minPhi_B (ε : ℝ) (σ : HiggsIF.T) :
    HiggsIF.IsBBL (fun x => ((min |HiggsIF.Phi ε (fun _ => 0) σ x| 2 : ℝ) : ℂ)) := by
  obtain ⟨P, a, hPa⟩ := Phi_zero_finite_B ε σ
  have hfun : (fun x : HiggsIF.Cfg ℤ => ((min |HiggsIF.Phi ε (fun _ => 0) σ x| 2 : ℝ) : ℂ))
      = fun x => ((min |∑ p ∈ P, a p * x.1 p| 2 : ℝ) : ℂ) := by
    funext x; rw [hPa]
  rw [hfun]
  refine ⟨?_, ⟨2, fun x => ?_⟩, ⟨P, ∅, fun ω ω' h1 _ => ?_⟩⟩
  · refine Complex.measurable_ofReal.comp
      (Measurable.min (continuous_abs.measurable.comp ?_) measurable_const)
    exact Finset.measurable_sum _
      (fun p _ => measurable_const.mul ((measurable_pi_apply p).comp measurable_fst))
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (by norm_num))]
    exact min_le_right _ _
  · simp only
    rw [Finset.sum_congr rfl (fun p hp => by rw [h1 p hp])]

def latTransl_B (s : HiggsIF.Site ℤ) : HiggsIF.LatSym ℤ := ⟨1, fun _ => 1, s⟩

theorem pull_latTransl_B (s : HiggsIF.Site ℤ) (ω : HiggsIF.Cfg ℤ) (p : HiggsIF.Plaq ℤ) :
    (HiggsIF.pull (latTransl_B s) ω).1 p = ω.1 (p.1 + s, p.2) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, h⟩⟩ := p
  have h' : μ < ν := h
  have hact : (⟨1, fun _ => 1, s⟩ : HiggsIF.LatSym ℤ).act x = x + s := by
    funext α
    simp [HiggsIF.LatSym.act]
    rfl
  simp [HiggsIF.pull, HiggsIF.LatSym.corner, HiggsIF.evalAnti, h', latTransl_B, hact]

theorem Phi_transl_B (ε : ℝ) (k : ℤ) (σ : HiggsIF.T) (ω : HiggsIF.Cfg ℤ) :
    HiggsIF.Phi ε (fun _ => 0) (HiggsIF.transl (Pi.single 2 (ε * k)) σ) ω
      = HiggsIF.Phi ε (fun _ => 0) σ (HiggsIF.pull (latTransl_B (Pi.single 2 k)) ω) := by
  unfold HiggsIF.Phi
  simp only [mul_zero, tsum_zero, add_zero, pull_latTransl_B]
  congr 1
  refine (tsum_congr (fun q => ?_)).trans
    (((Equiv.subRight (Pi.single 2 k : HiggsIF.Site ℤ)).prodCongr
      (Equiv.refl HiggsIF.Dir2)).tsum_eq _)
  simp only [Equiv.prodCongr_apply, Equiv.subRight_apply, Equiv.refl_apply, Prod.map, sub_add_cancel,
    Prod.mk.eta]
  congr 1
  show σ.1.1 q.2.1.1 q.2.1.2 (HiggsIF.plaqCentre ε q - Pi.single 2 (ε * k)) = _
  refine congrArg (σ.1.1 q.2.1.1 q.2.1.2) ?_
  funext i
  simp only [HiggsIF.plaqCentre, Pi.sub_apply]
  by_cases hi : i = 2
  · subst hi
    simp
    ring
  · simp [hi]

theorem iota_tauA_B (ε : ℝ) (k : ℤ) (a : HiggsIF.Alg) :
    HiggsIF.iota ε (fun _ => 0) (HiggsIF.tauA (ε * k) a)
      = HiggsIF.iota ε (fun _ => 0) a ∘ HiggsIF.pull (latTransl_B (Pi.single 2 k)) := by
  funext ω
  change (Finsupp.mapDomain (HiggsIF.transl (Pi.single 2 (ε * k))) a.coeff).sum
      (fun σ z => z • HiggsIF.expPhi ε (fun _ => 0) σ) ω
    = (a.coeff.sum fun σ z => z • HiggsIF.expPhi ε (fun _ => 0) σ)
        (HiggsIF.pull (latTransl_B (Pi.single 2 k)) ω)
  rw [Finsupp.sum_mapDomain_index (h := fun σ z => z • HiggsIF.expPhi ε (fun _ => 0) σ)
      (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)]
  simp only [Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, HiggsIF.expPhi, Phi_transl_B]

theorem levelLimit_of_fineState [LamR] (H : HiggsIF.Interface) (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (δm : ℕ → ℕ → ℝ)
    (j N : ℕ) (hj : 0 < j) (hje : Even j) (ωN : (HiggsIF.Cfg ℤ → ℂ) → ℂ)
    (hstate : HiggsIF.IsState (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) ωN)
    (hD2 : IsClusterOfTorusMeans δ₀ ℓ hδ δm j N ωN) :
    Higgs3dCurv.IsLevelLimit δ₀ ℓ δm j N
      (fun f => ωN (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f))) := by
  classical
  have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
  obtain ⟨D, hD, hDt, hdense⟩ := exists_countable_dense_B (HiggsIF.eps δ₀ N) hε
  choose thr hthr using fun σ : HiggsIF.T => fitsBound_B (HiggsIF.eps δ₀ N) hε σ
  have hZ : ∀ (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f) (n : ℕ) [NeZero n],
      Higgs3dCurv.Admissible j N n → thr (toPair f hf) ≤ n →
      Higgs3dCurv.Zbox δ₀ ℓ (δm N n) N n f
        = HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N (δm N n) hδ)
            (fun ω => HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPair f hf)
              (HiggsIF.per n ω)) :=
    fun f hf n _ hadm hn => Zbox_eq_torusExp_B δ₀ ℓ hδ (δm N n) N n
      (admissible_even j N n hje hadm) f hf (hthr _ n hn)
  refine Higgs3dCurv.levelLimit_sequence δ₀ ℓ δm j N (Rlev_B (HiggsIF.eps δ₀ N)) _ D hD hDt hdense
    ?_ ?_ ?_
  ·
    intro f g hf hg
    refine ⟨max (thr (toPair f hf)) (thr (toPair g hg)), fun n hn hadm => ?_⟩
    haveI : NeZero n := ⟨admissible_ne_zero j N n hj hadm⟩
    have h1 : thr (toPair f hf) ≤ n := le_trans (le_max_left _ _) hn
    have h2 : thr (toPair g hg) ≤ n := le_trans (le_max_right _ _) hn
    rw [hZ f hf n hadm h1, hZ g hg n hadm h2]
    exact torus_diff_le_Rlev_B H _ _ hε n (admissible_even j N n hje hadm) f g hf hg
      (hthr _ n h1) (hthr _ n h2)
  ·
    intro f g hf hg
    show ‖ωN (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f))
        - ωN (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD g))‖ ≤ _
    rw [toPairD_of_isTest f hf, toPairD_of_isTest g hg]
    apply le_of_forall_pos_lt_add
    intro η hη
    obtain ⟨n, hn, hadm, hcl⟩ := hD2
      {HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPair f hf),
        HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPair g hg)}
      (by
        intro F hF
        rcases Finset.mem_insert.1 hF with rfl | hF
        · exact isBBL_expPhi_B _ _
        · rw [Finset.mem_singleton.1 hF]; exact isBBL_expPhi_B _ _)
      (η / 2) (by positivity) (max (thr (toPair f hf)) (thr (toPair g hg)))
    haveI : NeZero n := ⟨admissible_ne_zero j N n hj hadm⟩
    have h1 := hcl _ (Finset.mem_insert_self _ _)
    have h2 := hcl _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h3 := torus_diff_le_Rlev_B H (goalCoeffs δ₀ ℓ N (δm N n) hδ) _ hε n
      (admissible_even j N n hje hadm) f g hf hg (hthr _ n (le_trans (le_max_left _ _) hn))
      (hthr _ n (le_trans (le_max_right _ _) hn))
    set Ef := HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPair f hf)
    set Eg := HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPair g hg)
    set Tf := HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N (δm N n) hδ)
      (fun ω => Ef (HiggsIF.per n ω))
    set Tg := HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N (δm N n) hδ)
      (fun ω => Eg (HiggsIF.per n ω))
    have e : ωN Ef - ωN Eg = (Tf - Tg) - (Tf - ωN Ef) + (Tg - ωN Eg) := by ring
    have t : ‖ωN Ef - ωN Eg‖ ≤ ‖Tf - Tg‖ + ‖Tf - ωN Ef‖ + ‖Tg - ωN Eg‖ := by
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  ·
    intro s hs η hη n₀
    obtain ⟨n, hn, hadm, hcl⟩ := hD2
      (s.image fun g => HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD g))
      (by
        intro F hF
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hF
        exact isBBL_expPhi_B _ _)
      η hη (max n₀ (s.sup fun g => thr (toPairD g)))
    haveI : NeZero n := ⟨admissible_ne_zero j N n hj hadm⟩
    refine ⟨n, le_trans (le_max_left _ _) hn, hadm, fun g hg => ?_⟩
    have hgt := hDt g (hs g hg)
    have hthr' : thr (toPair g hgt) ≤ n := by
      rw [← toPairD_of_isTest g hgt]
      exact le_trans (Finset.le_sup (f := fun g => thr (toPairD g)) hg)
        (le_trans (le_max_right _ _) hn)
    have h1 := hcl _ (Finset.mem_image_of_mem _ hg)
    rw [hZ g hgt n hadm hthr']
    rw [toPairD_of_isTest g hgt] at h1
    show ‖_ - ωN (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD g))‖ < η
    rw [toPairD_of_isTest g hgt]
    exact h1

theorem continuumLimit_exists (δ₀ : ℝ) (N₀ : ℕ) (ωs : ℕ → (HiggsIF.Cfg ℤ → ℂ) → ℂ)
    (h : HiggsIF.HasLimitFunctional δ₀ N₀ (fun _ => 0) ωs) :
    ∃ Z : Higgs3dCurv.Source → ℂ, Higgs3dCurv.IsContinuumLimit
      (fun N f => ωs N (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f))) Z := by
  obtain ⟨Nm, S, hNm, -, hlim, hinv, hcont, -, -⟩ := h
  refine ⟨fun f => S (HiggsIF.basisE (toPairD f)), Nm, hNm, ?_, ?_, ?_⟩
  · intro f _
    have := hlim (HiggsIF.basisE (toPairD f))
    simpa only [iota_basisE_B] using this
  · intro t f hf
    have hs := isTest_shift_B t f hf
    show S (HiggsIF.basisE (toPairD (Higgs3dCurv.shift t f))) = S (HiggsIF.basisE (toPairD f))
    rw [toPairD_of_isTest _ hs, toPairD_of_isTest _ hf, toPair_shift t f hf hs, ← tauA_basisE_B,
      hinv]
  · intro f₁ f₂ hf₁ hf₂ hp₁ hp₂
    have hc := hcont (HiggsIF.basisE (toPair f₁ hf₁))
      (Submodule.subset_span ⟨_, supportedPos_toPair f₁ hf₁ hp₁, rfl⟩)
      (HiggsIF.basisE (toPair f₂ hf₂))
      (Submodule.subset_span ⟨_, supportedPos_toPair f₂ hf₂ hp₂, rfl⟩)
    refine hc.congr (fun t _ => ?_)
    have hs := isTest_shift_B t f₂ hf₂
    have hθ := isTest_theta_B f₁ hf₁
    have hd := isTest_sub_B _ _ hs hθ
    show S (HiggsIF.basisE (toPairD (Higgs3dCurv.shift t f₂ - Higgs3dCurv.θ f₁)))
      = S (HiggsIF.ThetaA (HiggsIF.basisE (toPair f₁ hf₁)) * HiggsIF.tauA t (HiggsIF.basisE (toPair f₂ hf₂)))
    rw [toPairD_of_isTest _ hd, toPair_sub _ _ hs hθ hd, toPair_shift t f₂ hf₂ hs,
      toPair_theta f₁ hf₁ hθ, ThetaA_basisE_B, tauA_basisE_B, basisE_mul_B]
    congr 2
    abel

structure PaperData where

  δbar : ℝ

  ℓmin : ℝ → ℝ

  N₀ : ℝ → ℝ → ℕ

  j : ℝ → ℕ

  C : ℝ → ℝ → ℝ

  m : ℝ → ℝ → ℝ

  δm : ℝ → ℝ → ℕ → ℕ → ℝ

  ω : ℝ → ℝ → ℕ → (HiggsIF.Cfg ℤ → ℂ) → ℂ

def PaperData.Zlev (D : PaperData) (δ₀ ℓ : ℝ) : ℕ → Higgs3dCurv.Source → ℂ :=
  fun N f => D.ω δ₀ ℓ N (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f))

structure MassGapPaper [LamR] (D : PaperData) : Prop where

  regime : 0 < D.δbar ∧ D.δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → 0 < D.j δ₀ ∧ Even (D.j δ₀)

  counterterm : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ →
    ∀ N n : ℕ, |D.δm δ₀ ℓ N n| ≤ D.C δ₀ ℓ / 5 ^ N

  fineState : ∀ (δ₀ ℓ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → ∀ N : ℕ, D.N₀ δ₀ ℓ ≤ N →
    HiggsIF.IsState (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) (D.ω δ₀ ℓ N) ∧
    HiggsIF.LatticeInvariant (D.ω δ₀ ℓ N) ∧
    IsClusterOfTorusMeans δ₀ ℓ hδ (D.δm δ₀ ℓ) (D.j δ₀) N (D.ω δ₀ ℓ N)

  reflectionPositive : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ →
    ∀ Z : Higgs3dCurv.Source → ℂ, Higgs3dCurv.IsContinuumLimit (D.Zlev δ₀ ℓ) Z →
      Higgs3dCurv.ReflectionPositive Z

  gap : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ →
    0 < D.m δ₀ ℓ ∧ ∀ Z : Higgs3dCurv.Source → ℂ, Higgs3dCurv.IsContinuumLimit (D.Zlev δ₀ ℓ) Z →
      Higgs3dCurv.Gap (D.m δ₀ ℓ / δ₀) Z

theorem hasLimitFunctional_of_paper [LamR] (H : HiggsIF.Interface) {D : PaperData} (P : MassGapPaper D)
    (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (hle : δ₀ ≤ D.δbar) (hℓ : D.ℓmin δ₀ ≤ ℓ) :
    HiggsIF.HasLimitFunctional δ₀ (D.N₀ δ₀ ℓ) (fun _ => 0) (D.ω δ₀ ℓ) := by
  classical
  have hj := P.regime.2.2 δ₀ hδ hle
  have hsf := H.seminormFacts δ₀ (D.N₀ δ₀ ℓ) (fun _ => 0) hδ ⟨0, fun r => by simp⟩
  refine H.passageToLimit δ₀ (D.N₀ δ₀ ℓ) (fun _ => 0) (fun N => Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N))
    (D.ω δ₀ ℓ) (HiggsIF.pairNorm δ₀ (D.N₀ δ₀ ℓ) (fun _ => 0)) hδ measurable_const
    ⟨0, fun r => by simp⟩
    (fun N hN => (P.fineState δ₀ ℓ hδ hle hℓ N hN).1)
    (fun N hN => (P.fineState δ₀ ℓ hδ hle hℓ N hN).2.1) ?_ hsf.2.2.1 hsf.2.2.2 ?_
  ·
    intro N hN a k
    rw [iota_tauA_B]
    exact (P.fineState δ₀ ℓ hδ hle hℓ N hN).2.1 _ _ (isBBL_iota_B _ a)
  ·
    intro N hN σ
    have hcl := (P.fineState δ₀ ℓ hδ hle hℓ N hN).2.2
    have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
    set F : HiggsIF.Cfg ℤ → ℂ :=
      fun x => ((min |HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ x| 2 : ℝ) : ℂ) with hFdef
    have hF : HiggsIF.IsBBL F := isBBL_minPhi_B _ σ
    obtain ⟨n₀, hn₀⟩ := fitsBound_B _ hε σ
    apply le_of_forall_pos_lt_add
    intro η hη
    obtain ⟨n, hn, hadm, hcl'⟩ := hcl {F}
      (by intro G hG; rw [Finset.mem_singleton.1 hG]; exact hF) η hη n₀
    haveI : NeZero n := ⟨admissible_ne_zero _ N n hj.1 hadm⟩
    have hev : Even n := admissible_even _ N n hj.2 hadm
    have h1 := hcl' F (Finset.mem_singleton_self F)
    have hfit := hn₀ n hn
    set c := goalCoeffs δ₀ ℓ N (D.δm δ₀ ℓ N n) hδ with hc
    set a : HiggsIF.Plaq (ZMod n) → ℝ := fun p => coeffIF_B (HiggsIF.eps δ₀ N) σ (repPlaq_B n p)
      with ha
    have hPhi : ∀ ω : HiggsIF.Cfg (ZMod n),
        HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ (HiggsIF.per n ω) = ∑ p, a p * ω.1 p :=
      fun ω => Phi_per_eq_B _ hε n σ hfit ω
    have hJ := TorusLib.torusJensen c n (fun ω => F (HiggsIF.per n ω)) (fun _ => 0) a
      (hF.measurable.comp (measurable_per_B n)) measurable_const
      ⟨2, fun ω => ⟨by
        simp only [hFdef]
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (le_min (abs_nonneg _) (by norm_num))]
        exact min_le_right _ _, by simp⟩⟩
      (fun ω => by
        simp only [hFdef, sub_zero]
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (le_min (abs_nonneg _) (by norm_num)), ← hPhi]
        exact min_le_left _ _)
    rw [TorusLib.torusExp_const, sub_zero] at hJ
    have hTE := H.torusEstimate c δ₀ (D.N₀ δ₀ ℓ) (fun _ => 0) hδ measurable_const
      ⟨0, fun r => by simp⟩ σ N hN n hev hfit
    have hfun : (fun ω : HiggsIF.Cfg (ZMod n) =>
        (HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ (HiggsIF.per n ω)) ^ 2)
        = fun ω => (∑ p, a p * ω.1 p) ^ 2 := by
      funext ω; rw [hPhi]
    rw [hfun] at hTE
    set Tn := HiggsIF.torusExp (ZMod n) c (fun ω => F (HiggsIF.per n ω))
    have t : ‖D.ω δ₀ ℓ N F‖ ≤ ‖Tn‖ + ‖Tn - D.ω δ₀ ℓ N F‖ := by
      have := norm_sub_le Tn (Tn - D.ω δ₀ ℓ N F)
      rwa [sub_sub_cancel] at this
    have hre := Complex.re_le_norm (D.ω δ₀ ℓ N F)
    linarith

theorem continuumLimit_of_interface_and_paper [LamR] (H : HiggsIF.Interface) {D : PaperData}
    (P : MassGapPaper D) (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (hle : δ₀ ≤ D.δbar) (hℓ : D.ℓmin δ₀ ≤ ℓ) :
    ∃ Z : Higgs3dCurv.Source → ℂ, Higgs3dCurv.IsContinuumLimit (D.Zlev δ₀ ℓ) Z := by
  exact continuumLimit_exists δ₀ (D.N₀ δ₀ ℓ) (D.ω δ₀ ℓ) (hasLimitFunctional_of_paper H P δ₀ ℓ hδ hle hℓ)

theorem higgs3d_gap_of_interface_and_paper [LamR] (H : HiggsIF.Interface) {D : PaperData}
    (P : MassGapPaper D) : Higgs3dCurv.GapStatement := by
  unfold Higgs3dCurv.GapStatement
  exact ⟨D.δbar, P.regime.1, P.regime.2.1, fun δ₀ hδ hle => ⟨D.ℓmin δ₀, fun ℓ hℓ =>
         ⟨D.N₀ δ₀ ℓ, D.j δ₀, D.C δ₀ ℓ, D.m δ₀ ℓ, D.δm δ₀ ℓ,
           (P.regime.2.2 δ₀ hδ hle).1, (P.regime.2.2 δ₀ hδ hle).2, (P.gap δ₀ ℓ hδ hle hℓ).1,
           P.counterterm δ₀ ℓ hδ hle hℓ, D.Zlev δ₀ ℓ,
           fun N hN => levelLimit_of_fineState H δ₀ ℓ hδ (D.δm δ₀ ℓ) (D.j δ₀) N
             (P.regime.2.2 δ₀ hδ hle).1 (P.regime.2.2 δ₀ hδ hle).2 (D.ω δ₀ ℓ N)
             (P.fineState δ₀ ℓ hδ hle hℓ N hN).1 (P.fineState δ₀ ℓ hδ hle hℓ N hN).2.2,
           continuumLimit_of_interface_and_paper H P δ₀ ℓ hδ hle hℓ,
           fun Z hZ => ⟨P.reflectionPositive δ₀ ℓ hδ hle hℓ Z hZ, (P.gap δ₀ ℓ hδ hle hℓ).2 Z hZ⟩⟩⟩⟩

end HiggsBridge

namespace HiggsBridge

structure PaperFour [LamR] (D : PaperData) : Prop where
  regime : 0 < D.δbar ∧ D.δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → 0 < D.j δ₀ ∧ Even (D.j δ₀)
  counterterm : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ →
    ∀ N n : ℕ, |D.δm δ₀ ℓ N n| ≤ D.C δ₀ ℓ / 5 ^ N
  fineState : ∀ (δ₀ ℓ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → ∀ N : ℕ, D.N₀ δ₀ ℓ ≤ N →
    HiggsIF.IsState (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) (D.ω δ₀ ℓ N) ∧
    HiggsIF.LatticeInvariant (D.ω δ₀ ℓ N) ∧
    IsClusterOfTorusMeans δ₀ ℓ hδ (D.δm δ₀ ℓ) (D.j δ₀) N (D.ω δ₀ ℓ N)
  reflectionPositive : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ →
    ∀ Z : Higgs3dCurv.Source → ℂ, Higgs3dCurv.IsContinuumLimit (D.Zlev δ₀ ℓ) Z →
      Higgs3dCurv.ReflectionPositive Z

def sepTime (D : PaperData) (δ₀ : ℝ) (q : ℕ) : ℝ := (q : ℝ) * ((D.j δ₀ : ℕ) : ℝ) * δ₀

def fineObs (δ₀ : ℝ) (N : ℕ) (a : HiggsIF.Alg) : HiggsIF.Cfg ℤ → ℂ :=
  HiggsIF.iota (HiggsIF.eps δ₀ N) (fun _ => 0) a

def FineClustering (D : PaperData) (δ₀ ℓ : ℝ) : Prop :=
  0 < D.m δ₀ ℓ ∧ ∀ N : ℕ, D.N₀ δ₀ ℓ ≤ N → ∀ a ∈ HiggsIF.Aplus,
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 0 < q →
      ‖D.ω δ₀ ℓ N (fineObs δ₀ N (HiggsIF.ThetaA a * HiggsIF.tauA (sepTime D δ₀ q) a))
          - D.ω δ₀ ℓ N (fineObs δ₀ N (HiggsIF.ThetaA a))
            * D.ω δ₀ ℓ N (fineObs δ₀ N (HiggsIF.tauA (sepTime D δ₀ q) a))‖
        ≤ K * Real.exp (-(D.m δ₀ ℓ / δ₀) * (sepTime D δ₀ q - δ₀))

namespace RPD

open ComplexConjugate

theorem abstract_RP {Ω Ω0 Ω1 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω0] [MeasurableSpace Ω1]
    [Nonempty Ω1]
    {μ : Measure Ω} {μ0 : Measure Ω0} {μ1 : Measure Ω1} [SigmaFinite μ0] [SigmaFinite μ1]
    (e : Ω ≃ᵐ Ω0 × Ω1 × Ω1) (he : MeasurePreserving e μ (μ0.prod (μ1.prod μ1)))
    (Θ : Ω → Ω) (hΘ : ∀ ω, e (Θ ω) = ((e ω).1, (e ω).2.2, (e ω).2.1))
    (W0 Wp : Ω → ℝ) (G : Ω → ℂ)
    (hW0 : ∀ ω ω', (e ω).1 = (e ω').1 → W0 ω = W0 ω')
    (hWp : ∀ ω ω', (e ω).1 = (e ω').1 → (e ω).2.1 = (e ω').2.1 → Wp ω = Wp ω')
    (hG : ∀ ω ω', (e ω).1 = (e ω').1 → (e ω).2.1 = (e ω').2.1 → G ω = G ω')
    (hW0nn : ∀ᵐ x0 ∂μ0, ∀ x1 x2, 0 ≤ W0 (e.symm (x0, x1, x2)))
    (hint : Integrable (fun ω => ((W0 ω * Wp ω * Wp (Θ ω) : ℝ) : ℂ) * (conj (G (Θ ω)) * G ω)) μ) :
    ∃ x : ℝ, 0 ≤ x ∧
      ∫ ω, ((W0 ω * Wp ω * Wp (Θ ω) : ℝ) : ℂ) * (conj (G (Θ ω)) * G ω) ∂μ = x := by
  obtain ⟨d⟩ := ‹Nonempty Ω1›
  set w0 : Ω0 → ℝ := fun x0 => W0 (e.symm (x0, d, d)) with hw0
  set g : Ω0 → Ω1 → ℝ := fun x0 x1 => Wp (e.symm (x0, x1, d)) with hg
  set H : Ω0 → Ω1 → ℂ := fun x0 x1 => G (e.symm (x0, x1, d)) with hH
  set F : Ω → ℂ := fun ω => ((W0 ω * Wp ω * Wp (Θ ω) : ℝ) : ℂ) * (conj (G (Θ ω)) * G ω) with hF
  have key : ∀ z : Ω0 × Ω1 × Ω1, F (e.symm z) =
      (w0 z.1 : ℂ) * (((g z.1 z.2.1 : ℂ) * H z.1 z.2.1) * ((g z.1 z.2.2 : ℂ) * conj (H z.1 z.2.2))) := by
    rintro ⟨x0, x1, x2⟩
    have h1 : W0 (e.symm (x0, x1, x2)) = w0 x0 := hW0 _ _ (by simp)
    have h2 : Wp (e.symm (x0, x1, x2)) = g x0 x1 := hWp _ _ (by simp) (by simp)
    have h3 : G (e.symm (x0, x1, x2)) = H x0 x1 := hG _ _ (by simp) (by simp)
    have h4 : Wp (Θ (e.symm (x0, x1, x2))) = g x0 x2 := hWp _ _ (by simp [hΘ]) (by simp [hΘ])
    have h5 : G (Θ (e.symm (x0, x1, x2))) = H x0 x2 := hG _ _ (by simp [hΘ]) (by simp [hΘ])
    simp only [F, h1, h2, h3, h4, h5]
    push_cast; ring
  have hsymm : MeasurePreserving e.symm (μ0.prod (μ1.prod μ1)) μ := he.symm e
  have hint' : Integrable (fun z : Ω0 × Ω1 × Ω1 => (w0 z.1 : ℂ) *
      (((g z.1 z.2.1 : ℂ) * H z.1 z.2.1) * ((g z.1 z.2.2 : ℂ) * conj (H z.1 z.2.2))))
      (μ0.prod (μ1.prod μ1)) := by
    have := (hsymm.integrable_comp_emb e.symm.measurableEmbedding (g := F)).2 hint
    refine this.congr (Eventually.of_forall fun z => ?_)
    exact key z
  have step1 : ∫ ω, F ω ∂μ = ∫ z, F (e.symm z) ∂(μ0.prod (μ1.prod μ1)) := by
    rw [← he.integral_comp']
    simp
  set A : Ω0 → ℂ := fun x0 => ∫ x1, (g x0 x1 : ℂ) * H x0 x1 ∂μ1 with hA
  have step2 : ∀ x0, ∫ y : Ω1 × Ω1, (w0 x0 : ℂ) *
      (((g x0 y.1 : ℂ) * H x0 y.1) * ((g x0 y.2 : ℂ) * conj (H x0 y.2))) ∂(μ1.prod μ1)
      = ((w0 x0 * ‖A x0‖ ^ 2 : ℝ) : ℂ) := by
    intro x0
    rw [integral_const_mul, integral_prod_mul (fun y => (g x0 y : ℂ) * H x0 y)
      (fun y => (g x0 y : ℂ) * conj (H x0 y))]
    have hc : ∫ y, (g x0 y : ℂ) * conj (H x0 y) ∂μ1 = conj (A x0) := by
      rw [hA, ← integral_conj]
      congr 1; funext y
      simp [map_mul, Complex.conj_ofReal]
    rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  refine ⟨∫ x0, w0 x0 * ‖A x0‖ ^ 2 ∂μ0, ?_, ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [hW0nn] with x0 hx0
    exact mul_nonneg (hx0 d d) (sq_nonneg _)
  · show ∫ ω, F ω ∂μ = _
    rw [step1, integral_congr_ae (Eventually.of_forall key), integral_prod _ hint']
    simp only [step2]
    exact integral_ofReal

structure Refl (K : Type*) where
  r : K → K
  r_r : ∀ k, r (r k) = k
  up : K → Bool
  s : K → Bool
  s_r : ∀ k, s (r k) = s k
  up_r : ∀ k, up k = true → up (r k) = false
  plane : ∀ k, up k = false → up (r k) = false → r k = k ∧ s k = false

namespace Refl

variable {K : Type*} [Fintype K] (R : Refl K)

abbrev K0 := {k : K // R.up k = false ∧ R.up (R.r k) = false}

abbrev Kp := {k : K // R.up k = true}

theorem up_r_of_not (k : K) (h0 : ¬ (R.up k = false ∧ R.up (R.r k) = false)) (h1 : ¬ R.up k = true) :
    R.up (R.r k) = true := by
  cases h : R.up k <;> cases h' : R.up (R.r k) <;> simp_all

def E : R.K0 ⊕ (R.Kp ⊕ R.Kp) ≃ K where
  toFun j := match j with
    | .inl k => k.1
    | .inr (.inl k) => k.1
    | .inr (.inr k) => R.r k.1
  invFun k := if h0 : R.up k = false ∧ R.up (R.r k) = false then .inl ⟨k, h0⟩
    else if h1 : R.up k = true then .inr (.inl ⟨k, h1⟩)
    else .inr (.inr ⟨R.r k, R.up_r_of_not k h0 h1⟩)
  left_inv j := by
    rcases j with k | k | k
    · simp [k.2]
    · have : ¬ (R.up k.1 = false ∧ R.up (R.r k.1) = false) := by simp [k.2]
      simp [this, k.2]
    · have h1 := R.up_r k.1 k.2
      have hA : ¬ (R.up (R.r k.1) = false ∧ R.up (R.r (R.r k.1)) = false) := by
        rw [R.r_r]; simp [k.2]
      have hB : ¬ R.up (R.r k.1) = true := by simp [h1]
      show (if h0 : _ then _ else _) = _
      rw [dif_neg hA, dif_neg hB]
      congr 2; exact Subtype.ext (R.r_r k.1)
  right_inv k := by
    by_cases h0 : R.up k = false ∧ R.up (R.r k) = false
    · simp [h0]
    · by_cases h1 : R.up k = true
      · simp [h0, h1]
      · have h2 : R.up (R.r k) = true := R.up_r_of_not k h0 h1
        simp [h1, h2, R.r_r]

variable {V : Type*} [MeasurableSpace V]

def Θ (φ : V → V) (x : K → V) : K → V := fun k => bif R.s k then φ (x (R.r k)) else x (R.r k)

def flipE (φ : V ≃ᵐ V) (b : Bool) : V ≃ᵐ V := bif b then φ else MeasurableEquiv.refl V

def flipJ (φ : V ≃ᵐ V) : R.K0 ⊕ (R.Kp ⊕ R.Kp) → (V ≃ᵐ V)
  | .inr (.inr k) => flipE φ (R.s k.1)
  | _ => MeasurableEquiv.refl V

def eK (φ : V ≃ᵐ V) : (K → V) ≃ᵐ (R.K0 → V) × (R.Kp → V) × (R.Kp → V) :=
  (MeasurableEquiv.piCongrLeft (fun _ => V) R.E).symm.trans
   ((MeasurableEquiv.piCongrRight (fun j => R.flipJ φ j)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => V)).trans
     (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
       (MeasurableEquiv.sumPiEquivProdPi (fun _ => V)))))

theorem eK_fst (φ : V ≃ᵐ V) (x : K → V) : (R.eK φ x).1 = fun k => x k.1 := rfl

theorem eK_snd_fst (φ : V ≃ᵐ V) (x : K → V) : (R.eK φ x).2.1 = fun k => x k.1 := rfl

theorem eK_snd_snd (φ : V ≃ᵐ V) (x : K → V) : (R.eK φ x).2.2 = fun k => R.Θ φ x k.1 := by
  funext k
  show flipE φ (R.s k.1) (x (R.r k.1)) = _
  unfold Θ flipE
  cases R.s k.1 <;> rfl

theorem eK_measurePreserving (φ : V ≃ᵐ V) (ν : Measure V) [SigmaFinite ν]
    (hφ : MeasurePreserving φ ν ν) :
    MeasurePreserving (R.eK φ) (Measure.pi fun _ : K => ν)
      ((Measure.pi fun _ : R.K0 => ν).prod
        ((Measure.pi fun _ : R.Kp => ν).prod (Measure.pi fun _ : R.Kp => ν))) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : K => ν) R.E).symm
  have hJ : ∀ j, MeasurePreserving (R.flipJ φ j) ν ν := by
    rintro (k | k | k)
    · exact MeasurePreserving.id ν
    · exact MeasurePreserving.id ν
    · show MeasurePreserving (flipE φ (R.s k.1)) ν ν
      unfold flipE; cases R.s k.1
      · exact MeasurePreserving.id ν
      · exact hφ
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight (fun j => R.flipJ φ j))
      (Measure.pi fun _ : R.K0 ⊕ (R.Kp ⊕ R.Kp) => ν) (Measure.pi fun _ => ν) :=
    measurePreserving_pi (fun _ => ν) (fun _ => ν) hJ
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : R.K0 ⊕ (R.Kp ⊕ R.Kp) => ν)
  have h4 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (R.K0 → V))
       (MeasurableEquiv.sumPiEquivProdPi (fun _ : R.Kp ⊕ R.Kp => V)))
      ((Measure.pi fun _ : R.K0 => ν).prod (Measure.pi fun _ : R.Kp ⊕ R.Kp => ν))
      ((Measure.pi fun _ : R.K0 => ν).prod
        ((Measure.pi fun _ : R.Kp => ν).prod (Measure.pi fun _ : R.Kp => ν))) :=
    (MeasurePreserving.id _).prod (measurePreserving_sumPiEquivProdPi (fun _ : R.Kp ⊕ R.Kp => ν))
  exact h4.comp (h3.comp (h2.comp h1))

theorem Θ_plane (φ : V → V) (x : K → V) (k : R.K0) : R.Θ φ x k.1 = x k.1 := by
  obtain ⟨h1, h2⟩ := R.plane k.1 k.2.1 k.2.2
  simp [Θ, h1, h2]

theorem Θ_Θ (φ : V → V) (hφ : ∀ v, φ (φ v) = v) (x : K → V) : R.Θ φ (R.Θ φ x) = x := by
  funext k
  simp only [Θ, R.s_r, R.r_r]
  cases R.s k <;> simp [hφ]

theorem eK_Θ (φ : V ≃ᵐ V) (hφ : ∀ v, φ (φ v) = v) (x : K → V) :
    R.eK φ (R.Θ φ x) = ((R.eK φ x).1, (R.eK φ x).2.2, (R.eK φ x).2.1) := by
  ext k
  · rw [eK_fst, eK_fst]; exact R.Θ_plane φ x k
  · rw [eK_snd_fst, eK_snd_snd]
  · rw [eK_snd_snd, eK_snd_fst, R.Θ_Θ φ hφ]

end Refl

section Shuffle

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

def ppc : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) :=
  MeasurableEquiv.prodAssoc.trans
   ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl α) MeasurableEquiv.prodAssoc.symm).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl δ))).trans
     ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl α) MeasurableEquiv.prodAssoc).trans
      MeasurableEquiv.prodAssoc.symm)))

theorem ppc_mp (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd] :
    MeasurePreserving (ppc : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
      (MeasurableEquiv.prodAssoc : (β × γ) × δ ≃ᵐ β × γ × δ).symm)
      (μa.prod (μb.prod (μc.prod μd))) (μa.prod ((μb.prod μc).prod μd)) :=
    (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
        (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β)
          (MeasurableEquiv.refl δ)))
      (μa.prod ((μb.prod μc).prod μd)) (μa.prod ((μc.prod μb).prod μd)) :=
    (MeasurePreserving.id μa).prod ((Measure.measurePreserving_swap).prod (MeasurePreserving.id μd))
  have h4 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
      (MeasurableEquiv.prodAssoc : (γ × β) × δ ≃ᵐ γ × β × δ))
      (μa.prod ((μc.prod μb).prod μd)) (μa.prod (μc.prod (μb.prod μd))) :=
    (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm _
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

variable {A0 A1 A2 B0 B1 B2 C0 C1 C2 : Type*} [MeasurableSpace A0] [MeasurableSpace A1]
  [MeasurableSpace A2] [MeasurableSpace B0] [MeasurableSpace B1] [MeasurableSpace B2]
  [MeasurableSpace C0] [MeasurableSpace C1] [MeasurableSpace C2]

def shuffle : (A0 × A1 × A2) × ((B0 × B1 × B2) × (C0 × C1 × C2)) ≃ᵐ
    (A0 × B0 × C0) × ((A1 × B1 × C1) × (A2 × B2 × C2)) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ppc).trans
   ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ppc)).trans
    (ppc.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ppc)))

@[simp] theorem shuffle_apply (x : (A0 × A1 × A2) × ((B0 × B1 × B2) × (C0 × C1 × C2))) :
    shuffle x = ((x.1.1, x.2.1.1, x.2.2.1), ((x.1.2.1, x.2.1.2.1, x.2.2.2.1),
      (x.1.2.2, x.2.1.2.2, x.2.2.2.2))) := rfl

theorem shuffle_mp (a0 : Measure A0) (a1 : Measure A1) (a2 : Measure A2)
    (b0 : Measure B0) (b1 : Measure B1) (b2 : Measure B2)
    (c0 : Measure C0) (c1 : Measure C1) (c2 : Measure C2)
    [SigmaFinite a0] [SigmaFinite a1] [SigmaFinite a2] [SigmaFinite b0] [SigmaFinite b1]
    [SigmaFinite b2] [SigmaFinite c0] [SigmaFinite c1] [SigmaFinite c2] :
    MeasurePreserving (shuffle : (A0 × A1 × A2) × ((B0 × B1 × B2) × (C0 × C1 × C2)) ≃ᵐ _)
      ((a0.prod (a1.prod a2)).prod ((b0.prod (b1.prod b2)).prod (c0.prod (c1.prod c2))))
      ((a0.prod (b0.prod c0)).prod ((a1.prod (b1.prod c1)).prod (a2.prod (b2.prod c2)))) := by
  have s1 := (MeasurePreserving.id (a0.prod (a1.prod a2))).prod
    (ppc_mp b0 (b1.prod b2) c0 (c1.prod c2))
  have s2 := (MeasurePreserving.id (a0.prod (a1.prod a2))).prod
    ((MeasurePreserving.id (b0.prod c0)).prod (ppc_mp b1 b2 c1 c2))
  have s3 := ppc_mp a0 (a1.prod a2) (b0.prod c0) ((b1.prod c1).prod (b2.prod c2))
  have s4 := (MeasurePreserving.id (a0.prod (b0.prod c0))).prod
    (ppc_mp a1 a2 (b1.prod c1) (b2.prod c2))
  exact s4.comp (s3.comp (s2.comp s1))

end Shuffle

section Val

variable {n : ℕ} [NeZero n]

theorem val_neg' (a : ZMod n) : (-a).val = if a.val = 0 then 0 else n - a.val := by
  rw [ZMod.neg_val]
  simp [ZMod.val_eq_zero]

theorem val_add_one_of_lt (a : ZMod n) (h : a.val + 1 < n) : (a + 1).val = a.val + 1 := by
  have h1 : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
  rw [ZMod.val_add_of_lt (by rw [h1]; exact h), h1]

theorem val_neg_sub_one (a : ZMod n) : (-a - 1).val = n - 1 - a.val := by
  have hlt := ZMod.val_lt a
  by_cases h : a.val + 1 < n
  · have e : -a - 1 = -(a + 1) := by ring
    rw [e, val_neg', val_add_one_of_lt a h]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    omega
  · have hv : a.val = n - 1 := by omega
    have ha : a + 1 = 0 := by
      have : a = ((n - 1 : ℕ) : ZMod n) := by rw [← hv, ZMod.natCast_zmod_val]
      rw [this]
      have : ((n - 1 : ℕ) : ZMod n) + 1 = ((n - 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
      rw [this, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    have e : -a - 1 = -(a + 1) := by ring
    rw [e, ha, neg_zero, ZMod.val_zero]
    omega

theorem neg_eq_self_of_val_half (hn : Even n) (a : ZMod n) (h : a.val = n / 2) : -a = a := by
  have h2 : n / 2 + n / 2 = n := by
    have := Nat.two_mul_div_two_of_even hn; omega
  have ha : a = ((n / 2 : ℕ) : ZMod n) := by rw [← h, ZMod.natCast_zmod_val]
  rw [neg_eq_iff_add_eq_zero, ha, ← Nat.cast_add, h2, ZMod.natCast_self]

end Val

section Lattice

variable {n : ℕ} [NeZero n]

open HiggsIF

def tm (t0 : ZMod n) (x : Site (ZMod n)) : ℕ := (x 2 - t0).val

def reflS (t0 : ZMod n) (x : Site (ZMod n)) : Site (ZMod n) :=
  fun i => if i = 2 then 2 * t0 - x 2 else x i

theorem unitVec_apply' (μ i : Fin 3) : unitVec (ZMod n) μ i = if i = μ then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

theorem tm_lt (t0 : ZMod n) (x : Site (ZMod n)) : tm t0 x < n := ZMod.val_lt _

theorem reflS_reflS (t0 : ZMod n) (x : Site (ZMod n)) : reflS t0 (reflS t0 x) = x := by
  funext i; by_cases h : i = 2 <;> simp [reflS, h]

theorem reflS_add_e (t0 : ZMod n) (x : Site (ZMod n)) (μ : Fin 3) (hμ : μ ≠ 2) :
    reflS t0 (x + unitVec _ μ) = reflS t0 x + unitVec _ μ := by
  funext i; by_cases h : i = 2
  · subst h; simp [reflS, unitVec_apply', Ne.symm hμ]
  · simp [reflS, h]

theorem reflS_add_e2 (t0 : ZMod n) (x : Site (ZMod n)) :
    reflS t0 (x + unitVec _ 2) = reflS t0 x - unitVec _ 2 := by
  funext i; by_cases h : i = 2
  · subst h; simp [reflS, unitVec_apply']; ring
  · simp [reflS, h, unitVec_apply']

theorem reflS_sub_e2 (t0 : ZMod n) (x : Site (ZMod n)) :
    reflS t0 (x - unitVec _ 2) = reflS t0 x + unitVec _ 2 := by
  funext i; by_cases h : i = 2
  · subst h; simp [reflS, unitVec_apply']; ring
  · simp [reflS, h, unitVec_apply']

theorem tm_add_e (t0 : ZMod n) (x : Site (ZMod n)) (μ : Fin 3) (hμ : μ ≠ 2) :
    tm t0 (x + unitVec _ μ) = tm t0 x := by
  simp [tm, unitVec_apply', Ne.symm hμ]

theorem tm_add_e2 (t0 : ZMod n) (x : Site (ZMod n)) (h : tm t0 x + 1 < n) :
    tm t0 (x + unitVec _ 2) = tm t0 x + 1 := by
  have : (x + unitVec (ZMod n) 2) 2 - t0 = (x 2 - t0) + 1 := by simp [unitVec_apply']; ring
  rw [tm, this, val_add_one_of_lt _ h]; rfl

theorem tm_reflS (t0 : ZMod n) (x : Site (ZMod n)) :
    tm t0 (reflS t0 x) = if tm t0 x = 0 then 0 else n - tm t0 x := by
  have : reflS t0 x 2 - t0 = -(x 2 - t0) := by simp [reflS]; ring
  rw [tm, this, val_neg']; rfl

theorem tm_reflS_sub_e2 (t0 : ZMod n) (x : Site (ZMod n)) :
    tm t0 (reflS t0 x - unitVec _ 2) = n - 1 - tm t0 x := by
  have : (reflS t0 x - unitVec (ZMod n) 2) 2 - t0 = -(x 2 - t0) - 1 := by
    simp [reflS, unitVec_apply']; ring
  rw [tm, this, val_neg_sub_one]; rfl

theorem reflS_eq_self (hn : Even n) (t0 : ZMod n) (x : Site (ZMod n))
    (h : tm t0 x = 0 ∨ tm t0 x = n / 2) : reflS t0 x = x := by
  funext i
  by_cases hi : i = 2
  · subst hi
    have key : -(x 2 - t0) = x 2 - t0 := by
      rcases h with h | h
      · have : x 2 - t0 = 0 := (ZMod.val_eq_zero _).1 h
        rw [this, neg_zero]
      · exact neg_eq_self_of_val_half hn _ h
    show (if (2 : Fin 3) = 2 then 2 * t0 - x 2 else x 2) = x 2
    rw [if_pos rfl]
    linear_combination key
  · simp [reflS, hi]

theorem half_facts (hn : Even n) : n = 2 * (n / 2) ∧ 1 ≤ n / 2 := by
  have h1 := Nat.two_mul_div_two_of_even hn
  have h2 : n ≠ 0 := NeZero.ne n
  omega

def RS (hn : Even n) (t0 : ZMod n) : Refl (Site (ZMod n)) where
  r := reflS t0
  r_r := reflS_reflS t0
  up x := decide (0 < tm t0 x ∧ tm t0 x < n / 2)
  s _ := false
  s_r _ := rfl
  up_r x h := by
    have := half_facts hn
    have := tm_lt t0 x
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    rw [tm_reflS]; split_ifs <;> omega
  plane x h1 h2 := by
    have := half_facts hn
    have := tm_lt t0 x
    simp only [decide_eq_false_iff_not] at h1 h2
    rw [tm_reflS] at h2
    refine ⟨reflS_eq_self hn t0 x ?_, rfl⟩
    split_ifs at h2 <;> omega

def rB (t0 : ZMod n) (b : Bond (ZMod n)) : Bond (ZMod n) :=
  if b.2 = 2 then (reflS t0 b.1 - unitVec _ 2, 2) else (reflS t0 b.1, b.2)

def RB (hn : Even n) (t0 : ZMod n) : Refl (Bond (ZMod n)) where
  r := rB t0
  r_r b := by
    rcases b with ⟨x, μ⟩
    by_cases h : μ = 2
    · subst h; simp [rB, reflS_sub_e2, reflS_reflS]
    · simp [rB, h, reflS_reflS]
  up b := if b.2 = 2 then decide (tm t0 b.1 < n / 2) else decide (0 < tm t0 b.1 ∧ tm t0 b.1 < n / 2)
  s b := decide (b.2 = 2)
  s_r b := by
    rcases b with ⟨x, μ⟩
    by_cases h : μ = 2
    · subst h; simp [rB]
    · simp [rB, h]
  up_r b hb := by
    rcases b with ⟨x, μ⟩
    have := half_facts hn
    have := tm_lt t0 x
    by_cases h : μ = 2
    · subst h
      simp only [rB, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at hb ⊢
      rw [tm_reflS_sub_e2]; omega
    · simp only [rB, if_neg h, decide_eq_true_eq, decide_eq_false_iff_not] at hb ⊢
      rw [tm_reflS]; split_ifs <;> omega
  plane b h1 h2 := by
    rcases b with ⟨x, μ⟩
    have := half_facts hn
    have := tm_lt t0 x
    by_cases h : μ = 2
    · subst h
      simp only [rB, ↓reduceIte, decide_eq_false_iff_not] at h1 h2
      rw [tm_reflS_sub_e2] at h2; omega
    · simp only [rB, if_neg h, decide_eq_false_iff_not] at h1 h2 ⊢
      rw [tm_reflS] at h2
      refine ⟨?_, by simp [h]⟩
      rw [reflS_eq_self hn t0 x (by split_ifs at h2 <;> omega)]

def rP (t0 : ZMod n) (p : Plaq (ZMod n)) : Plaq (ZMod n) :=
  if p.2 = d01 then (reflS t0 p.1, p.2) else (reflS t0 p.1 - unitVec _ 2, p.2)

def RPl (hn : Even n) (t0 : ZMod n) : Refl (Plaq (ZMod n)) where
  r := rP t0
  r_r p := by
    rcases p with ⟨x, d⟩
    by_cases h : d = d01
    · subst h; simp [rP, reflS_reflS]
    · simp [rP, h, reflS_sub_e2, reflS_reflS]
  up p := if p.2 = d01 then decide (0 < tm t0 p.1 ∧ tm t0 p.1 < n / 2) else decide (tm t0 p.1 < n / 2)
  s p := decide (p.2 ≠ d01)
  s_r p := by
    rcases p with ⟨x, d⟩
    by_cases h : d = d01
    · subst h; simp [rP]
    · simp [rP, h]
  up_r p hp := by
    rcases p with ⟨x, d⟩
    have := half_facts hn
    have := tm_lt t0 x
    by_cases h : d = d01
    · subst h
      simp only [rP, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at hp ⊢
      rw [tm_reflS]; split_ifs <;> omega
    · simp only [rP, if_neg h, decide_eq_true_eq, decide_eq_false_iff_not] at hp ⊢
      rw [tm_reflS_sub_e2]; omega
  plane p h1 h2 := by
    rcases p with ⟨x, d⟩
    have := half_facts hn
    have := tm_lt t0 x
    by_cases h : d = d01
    · subst h
      simp only [rP, ↓reduceIte, decide_eq_false_iff_not] at h1 h2 ⊢
      rw [tm_reflS] at h2
      refine ⟨?_, by simp⟩
      rw [reflS_eq_self hn t0 x (by split_ifs at h2 <;> omega)]
    · simp only [rP, if_neg h, decide_eq_false_iff_not] at h1 h2
      rw [tm_reflS_sub_e2] at h2; omega

def RC (hn : Even n) (t0 : ZMod n) : Refl (Site (ZMod n)) where
  r x := reflS t0 x - unitVec _ 2
  r_r x := by simp [reflS_sub_e2, reflS_reflS]
  up x := decide (tm t0 x < n / 2)
  s _ := false
  s_r _ := rfl
  up_r x hx := by
    have := half_facts hn
    have := tm_lt t0 x
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hx ⊢
    rw [tm_reflS_sub_e2]; omega
  plane x h1 h2 := by
    have := half_facts hn
    have := tm_lt t0 x
    simp only [decide_eq_false_iff_not] at h1 h2
    rw [tm_reflS_sub_e2] at h2; omega

end Lattice

section Factor

open HiggsIF

theorem norm_exp_mul_sub_sq' (θ a b : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) * (a : ℂ) - (b : ℂ)‖ ^ 2
      = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have := Real.sin_sq_add_cos_sq θ
  nlinarith [this]

theorem hop_symm (c : Coeffs) (r r' ϑ : ℝ) : hop c r r' (-ϑ) = hop c r' r ϑ := by
  unfold hop
  rw [norm_exp_mul_sub_sq', norm_exp_mul_sub_sq', mul_neg, Real.cos_neg]
  ring_nf

theorem Refl.prod_split {K : Type*} [Fintype K] (R : Refl K) {M : Type*} [CommMonoid M]
    (f g : K → M) (hfg : ∀ k, f (R.r k) = g k) :
    ∏ k, f k = (∏ k : R.K0, f k) * (∏ k : R.Kp, f k) * (∏ k : R.Kp, g k) := by
  rw [← Fintype.prod_equiv R.E (fun j => f (R.E j)) f (fun j => rfl), Fintype.prod_sum_type,
    Fintype.prod_sum_type, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl (fun k _ => hfg k.1)

variable {n : ℕ} [NeZero n]

def siteFac (c : Coeffs) (ρ : Site (ZMod n) → ℝ) (x : Site (ZMod n)) : ℝ := siteFactor c (ρ x)

def bondFac (c : Coeffs) (ρ : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (b : Bond (ZMod n)) : ℝ :=
  hop c (ρ b.1) (ρ (b.1 + unitVec (ZMod n) b.2)) (B b)

def plaqFac (c : Coeffs) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) (p : Plaq (ZMod n)) : ℝ :=
  Real.exp (-(curv c.γ B m p) ^ 2 / 2)

def cubeFac (m : Plaq (ZMod n) → ℤ) (x : Site (ZMod n)) : ℝ := if dPlaq m x = 0 then 1 else 0

theorem weight_eq (c : Coeffs) (ρ : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ)
    (m : Plaq (ZMod n) → ℤ) :
    weight (ZMod n) c ρ B m = (∏ x, siteFac c ρ x) * (∏ b, bondFac c ρ B b) * (∏ p, plaqFac c B m p) :=
  rfl

open Classical in
theorem closed_eq (m : Plaq (ZMod n) → ℤ) :
    (if IsClosedForm m then (1 : ℝ) else 0) = ∏ x, cubeFac m x := by
  unfold cubeFac
  rw [Finset.prod_boole]
  by_cases h : ∀ x, dPlaq m x = 0 <;> simp [IsClosedForm, h]

variable (hn : Even n) (t0 : ZMod n)

def thP (m : Plaq (ZMod n) → ℤ) : Plaq (ZMod n) → ℤ := (RPl hn t0).Θ ⇑(MeasurableEquiv.neg ℤ) m

def thS (ρ : Site (ZMod n) → ℝ) : Site (ZMod n) → ℝ := (RS hn t0).Θ ⇑(MeasurableEquiv.refl ℝ) ρ

def thB (B : Bond (ZMod n) → ℝ) : Bond (ZMod n) → ℝ := (RB hn t0).Θ ⇑(MeasurableEquiv.neg ℝ) B

def thC (f : Plaq (ZMod n) → ℝ) : Plaq (ZMod n) → ℝ := (RPl hn t0).Θ (Neg.neg) f

theorem thS_apply (ρ : Site (ZMod n) → ℝ) (x : Site (ZMod n)) : thS hn t0 ρ x = ρ (reflS t0 x) := rfl

theorem thB_apply (B : Bond (ZMod n) → ℝ) (x : Site (ZMod n)) (μ : Fin 3) :
    thB hn t0 B (x, μ) = if μ = 2 then -B (reflS t0 x - unitVec _ 2, 2) else B (reflS t0 x, μ) := by
  by_cases h : μ = 2
  · subst h; simp [thB, Refl.Θ, RB, rB]
  · simp [thB, Refl.Θ, RB, rB, h]

theorem thP_apply (m : Plaq (ZMod n) → ℤ) (x : Site (ZMod n)) (d : Dir2) :
    thP hn t0 m (x, d) = if d = d01 then m (reflS t0 x, d) else -m (reflS t0 x - unitVec _ 2, d) := by
  by_cases h : d = d01
  · subst h; simp [thP, Refl.Θ, RPl, rP]
  · simp [thP, Refl.Θ, RPl, rP, h]

theorem thC_apply (f : Plaq (ZMod n) → ℝ) (x : Site (ZMod n)) (d : Dir2) :
    thC hn t0 f (x, d) = if d = d01 then f (reflS t0 x, d) else -f (reflS t0 x - unitVec _ 2, d) := by
  by_cases h : d = d01
  · subst h; simp [thC, Refl.Θ, RPl, rP]
  · simp [thC, Refl.Θ, RPl, rP, h]

theorem dir2_cases (d : Dir2) : d = d01 ∨ d = d02 ∨ d = d12 := by
  rcases d with ⟨⟨a, b⟩, h⟩
  fin_cases a <;> fin_cases b <;> simp_all [d01, d02, d12] <;> exact absurd h (by decide)

theorem curv_th (c : Coeffs) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    curv c.γ (thB hn t0 B) (thP hn t0 m) = thC hn t0 (curv c.γ B m) := by
  funext ⟨x, d⟩
  rw [thC_apply]
  rcases dir2_cases d with rfl | rfl | rfl
  · simp only [curv, dBond, thP_apply, thB_apply, d01, if_true]
    simp [reflS_add_e t0 x 0 (by decide), reflS_add_e t0 x 1 (by decide)]
  · simp only [curv, dBond, thP_apply, thB_apply, d02, d01]
    simp [reflS_add_e t0 x 0 (by decide), reflS_add_e2]
    rw [show reflS t0 x - unitVec (ZMod n) 2 + unitVec (ZMod n) 0
      = reflS t0 x + unitVec (ZMod n) 0 - unitVec (ZMod n) 2 by abel]
    ring
  · simp only [curv, dBond, thP_apply, thB_apply, d12, d01]
    simp [reflS_add_e t0 x 1 (by decide), reflS_add_e2]
    rw [show reflS t0 x - unitVec (ZMod n) 2 + unitVec (ZMod n) 1
      = reflS t0 x + unitVec (ZMod n) 1 - unitVec (ZMod n) 2 by abel]
    ring

theorem dPlaq_th (m : Plaq (ZMod n) → ℤ) (x : Site (ZMod n)) :
    dPlaq (thP hn t0 m) x = -dPlaq m (reflS t0 x - unitVec _ 2) := by
  simp only [dPlaq, thP_apply, d12, d02, d01]
  simp [reflS_add_e t0 x 0 (by decide), reflS_add_e t0 x 1 (by decide), reflS_add_e2]
  rw [show reflS t0 x - unitVec (ZMod n) 2 + unitVec (ZMod n) 0
      = reflS t0 x + unitVec (ZMod n) 0 - unitVec (ZMod n) 2 by abel,
    show reflS t0 x - unitVec (ZMod n) 2 + unitVec (ZMod n) 1
      = reflS t0 x + unitVec (ZMod n) 1 - unitVec (ZMod n) 2 by abel]
  ring

theorem bondFac_th (c : Coeffs) (ρ : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (b : Bond (ZMod n)) :
    bondFac c ρ B (rB t0 b) = bondFac c (thS hn t0 ρ) (thB hn t0 B) b := by
  rcases b with ⟨x, μ⟩
  by_cases h : μ = 2
  · subst h
    simp only [bondFac, rB, thB_apply, thS_apply, if_true, reflS_add_e2, sub_add_cancel]
    rw [hop_symm]
  · simp only [bondFac, rB, thB_apply, thS_apply, if_neg h, reflS_add_e t0 x μ h]

theorem plaqFac_th (c : Coeffs) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) (p : Plaq (ZMod n)) :
    plaqFac c B m (rP t0 p) = plaqFac c (thB hn t0 B) (thP hn t0 m) p := by
  rcases p with ⟨x, d⟩
  simp only [plaqFac, curv_th, thC_apply, rP]
  by_cases h : d = d01
  · simp [h]
  · simp [h]

theorem cubeFac_th (m : Plaq (ZMod n) → ℤ) (x : Site (ZMod n)) :
    cubeFac m (reflS t0 x - unitVec _ 2) = cubeFac (thP hn t0 m) x := by
  simp [cubeFac, dPlaq_th]

def thΩ (ω : (Plaq (ZMod n) → ℤ) × ((Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ))) :
    (Plaq (ZMod n) → ℤ) × ((Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ)) :=
  (thP hn t0 ω.1, (thS hn t0 ω.2.1, thB hn t0 ω.2.2))

def W0 (c : Coeffs) (ω : (Plaq (ZMod n) → ℤ) × ((Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ))) : ℝ :=
  (∏ k : (RS hn t0).K0, siteFac c ω.2.1 k.1) * (∏ k : (RB hn t0).K0, bondFac c ω.2.1 ω.2.2 k.1)
    * (∏ k : (RPl hn t0).K0, plaqFac c ω.2.2 ω.1 k.1) * (∏ k : (RC hn t0).K0, cubeFac ω.1 k.1)

def Wp (c : Coeffs) (ω : (Plaq (ZMod n) → ℤ) × ((Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ))) : ℝ :=
  (∏ k : (RS hn t0).Kp, siteFac c ω.2.1 k.1) * (∏ k : (RB hn t0).Kp, bondFac c ω.2.1 ω.2.2 k.1)
    * (∏ k : (RPl hn t0).Kp, plaqFac c ω.2.2 ω.1 k.1) * (∏ k : (RC hn t0).Kp, cubeFac ω.1 k.1)

open Classical in
theorem weight_factor (c : Coeffs)
    (ω : (Plaq (ZMod n) → ℤ) × ((Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ))) :
    (if IsClosedForm ω.1 then (1 : ℝ) else 0) * weight (ZMod n) c ω.2.1 ω.2.2 ω.1
      = W0 hn t0 c ω * Wp hn t0 c ω * Wp hn t0 c (thΩ hn t0 ω) := by
  rw [closed_eq, weight_eq,
    (RS hn t0).prod_split (siteFac c ω.2.1) (siteFac c (thS hn t0 ω.2.1)) (fun k => rfl),
    (RB hn t0).prod_split (bondFac c ω.2.1 ω.2.2) (bondFac c (thS hn t0 ω.2.1) (thB hn t0 ω.2.2))
      (fun k => bondFac_th hn t0 c _ _ k),
    (RPl hn t0).prod_split (plaqFac c ω.2.2 ω.1) (plaqFac c (thB hn t0 ω.2.2) (thP hn t0 ω.1))
      (fun k => plaqFac_th hn t0 c _ _ k),
    (RC hn t0).prod_split (cubeFac ω.1) (cubeFac (thP hn t0 ω.1)) (fun k => cubeFac_th hn t0 _ k)]
  simp only [W0, Wp, thΩ]
  ring

end Factor

section Global

open HiggsIF

variable {n : ℕ} [NeZero n] (hn : Even n) (t0 : ZMod n)

abbrev Cf (n : ℕ) := (Plaq (ZMod n) → ℤ) × ((Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ))

abbrev Om0 := ((RPl hn t0).K0 → ℤ) × (((RS hn t0).K0 → ℝ) × ((RB hn t0).K0 → ℝ))

abbrev Om1 := ((RPl hn t0).Kp → ℤ) × (((RS hn t0).Kp → ℝ) × ((RB hn t0).Kp → ℝ))

def eΩ : Cf n ≃ᵐ Om0 hn t0 × Om1 hn t0 × Om1 hn t0 :=
  (MeasurableEquiv.prodCongr ((RPl hn t0).eK (MeasurableEquiv.neg ℤ))
     (MeasurableEquiv.prodCongr ((RS hn t0).eK (MeasurableEquiv.refl ℝ))
       ((RB hn t0).eK (MeasurableEquiv.neg ℝ)))).trans shuffle

theorem eΩ_apply (ω : Cf n) : eΩ hn t0 ω = shuffle ((RPl hn t0).eK (MeasurableEquiv.neg ℤ) ω.1,
    ((RS hn t0).eK (MeasurableEquiv.refl ℝ) ω.2.1, (RB hn t0).eK (MeasurableEquiv.neg ℝ) ω.2.2)) := rfl

theorem eΩ_th (ω : Cf n) :
    eΩ hn t0 (thΩ hn t0 ω) = ((eΩ hn t0 ω).1, (eΩ hn t0 ω).2.2, (eΩ hn t0 ω).2.1) := by
  rw [eΩ_apply, eΩ_apply]
  simp only [thΩ, thP, thS, thB]
  rw [Refl.eK_Θ _ _ (fun v => by simp), Refl.eK_Θ _ _ (fun v => by simp),
    Refl.eK_Θ _ _ (fun v => by simp)]
  rfl

def νB (c : Coeffs) : Measure ℝ := volume.restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ))

def νS (c : Coeffs) : Measure ℝ := volume.restrict (Set.Ici (-c.ρ0))

instance (c : Coeffs) : SigmaFinite (νS c) := by unfold νS; infer_instance

instance (c : Coeffs) : SigmaFinite (νB c) := by unfold νB; infer_instance

def μΩ (c : Coeffs) : Measure (Cf n) :=
  (Measure.pi fun _ : Plaq (ZMod n) => (Measure.count : Measure ℤ)).prod
    ((siteMeasure (ZMod n) c).prod (bondMeasure (ZMod n) c))

def μ0 (c : Coeffs) : Measure (Om0 hn t0) :=
  (Measure.pi fun _ : (RPl hn t0).K0 => (Measure.count : Measure ℤ)).prod
    ((Measure.pi fun _ : (RS hn t0).K0 => νS c).prod (Measure.pi fun _ : (RB hn t0).K0 => νB c))

def μ1 (c : Coeffs) : Measure (Om1 hn t0) :=
  (Measure.pi fun _ : (RPl hn t0).Kp => (Measure.count : Measure ℤ)).prod
    ((Measure.pi fun _ : (RS hn t0).Kp => νS c).prod (Measure.pi fun _ : (RB hn t0).Kp => νB c))

instance (c : Coeffs) : SigmaFinite (μ0 hn t0 c) := by unfold μ0; infer_instance

instance (c : Coeffs) : SigmaFinite (μ1 hn t0 c) := by unfold μ1; infer_instance

theorem mp_neg_Ioc (a : ℝ) : MeasurePreserving (MeasurableEquiv.neg ℝ)
    ((volume : Measure ℝ).restrict (Set.Ioc (-a) a)) ((volume : Measure ℝ).restrict (Set.Ioc (-a) a)) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (-a) a))
  have e : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc (-a) a = Set.Ico (-a) a := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro h <;>
      constructor <;> linarith [h.1, h.2]
  rw [e, Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  simpa using h

theorem eΩ_mp (c : Coeffs) : MeasurePreserving (eΩ hn t0) (μΩ c)
    ((μ0 hn t0 c).prod ((μ1 hn t0 c).prod (μ1 hn t0 c))) := by
  have hP := (RPl hn t0).eK_measurePreserving (MeasurableEquiv.neg ℤ) (Measure.count : Measure ℤ)
    (by simpa using Measure.measurePreserving_neg (Measure.count : Measure ℤ))
  have hS := (RS hn t0).eK_measurePreserving (MeasurableEquiv.refl ℝ) (νS c)
    (MeasurePreserving.id _)
  have hB := (RB hn t0).eK_measurePreserving (MeasurableEquiv.neg ℝ) (νB c) (mp_neg_Ioc _)
  have := (shuffle_mp _ _ _ _ _ _ _ _ _).comp (hP.prod (hS.prod hB))
  exact this

end Global

section Dep

open HiggsIF

theorem Refl.agree0 {K V : Type*} [Fintype K] [MeasurableSpace V] (R : Refl K) (φ : V ≃ᵐ V)
    {x x' : K → V} (h : (R.eK φ x).1 = (R.eK φ x').1) (k : K)
    (hk : R.up k = false ∧ R.up (R.r k) = false) : x k = x' k :=
  congrFun h ⟨k, hk⟩

theorem Refl.agree1 {K V : Type*} [Fintype K] [MeasurableSpace V] (R : Refl K) (φ : V ≃ᵐ V)
    {x x' : K → V} (h0 : (R.eK φ x).1 = (R.eK φ x').1) (h1 : (R.eK φ x).2.1 = (R.eK φ x').2.1)
    (k : K) (hk : R.up (R.r k) = false) : x k = x' k := by
  by_cases hu : R.up k = true
  · exact congrFun h1 ⟨k, hu⟩
  · exact congrFun h0 ⟨k, by simpa using hu, hk⟩

variable {n : ℕ} [NeZero n] (hn : Even n) (t0 : ZMod n)

theorem RS_up (x : Site (ZMod n)) : (RS hn t0).up x = true ↔ 0 < tm t0 x ∧ tm t0 x < n / 2 := by
  simp [RS]

theorem RS_pou (x : Site (ZMod n)) : (RS hn t0).up ((RS hn t0).r x) = false ↔ tm t0 x ≤ n / 2 := by
  have := half_facts hn; have := tm_lt t0 x
  show decide (0 < tm t0 (reflS t0 x) ∧ tm t0 (reflS t0 x) < n / 2) = false ↔ _
  rw [decide_eq_false_iff_not, tm_reflS]; split_ifs <;> omega

theorem RS_K0 (x : Site (ZMod n)) :
    ((RS hn t0).up x = false ∧ (RS hn t0).up ((RS hn t0).r x) = false) ↔
      (tm t0 x = 0 ∨ tm t0 x = n / 2) := by
  have := half_facts hn; have := tm_lt t0 x
  show (decide (0 < tm t0 x ∧ tm t0 x < n / 2) = false ∧
    decide (0 < tm t0 (reflS t0 x) ∧ tm t0 (reflS t0 x) < n / 2) = false) ↔ _
  rw [decide_eq_false_iff_not, decide_eq_false_iff_not, tm_reflS]; split_ifs <;> omega

theorem RB_up_def (x : Site (ZMod n)) (μ : Fin 3) : (RB hn t0).up (x, μ) =
    if μ = 2 then decide (tm t0 x < n / 2) else decide (0 < tm t0 x ∧ tm t0 x < n / 2) := rfl

theorem RB_r_def (b : Bond (ZMod n)) : (RB hn t0).r b = rB t0 b := rfl

theorem rB_two (x : Site (ZMod n)) : rB t0 (x, 2) = (reflS t0 x - unitVec _ 2, 2) := by simp [rB]

theorem rB_ne (x : Site (ZMod n)) (μ : Fin 3) (h : μ ≠ 2) : rB t0 (x, μ) = (reflS t0 x, μ) := by
  simp [rB, h]

theorem RB_up (x : Site (ZMod n)) (μ : Fin 3) : (RB hn t0).up (x, μ) = true ↔
    (if μ = 2 then tm t0 x < n / 2 else 0 < tm t0 x ∧ tm t0 x < n / 2) := by
  rw [RB_up_def]; split_ifs <;> simp

theorem RB_pou (x : Site (ZMod n)) (μ : Fin 3) : (RB hn t0).up ((RB hn t0).r (x, μ)) = false ↔
    (if μ = 2 then tm t0 x < n / 2 else tm t0 x ≤ n / 2) := by
  have := half_facts hn; have := tm_lt t0 x
  rw [RB_r_def]
  by_cases h : μ = 2
  · subst h
    rw [rB_two, RB_up_def, if_pos rfl, if_pos rfl, decide_eq_false_iff_not, tm_reflS_sub_e2]; omega
  · rw [rB_ne t0 x μ h, RB_up_def, if_neg h, if_neg h, decide_eq_false_iff_not, tm_reflS]
    split_ifs <;> omega

theorem RB_K0 (x : Site (ZMod n)) (μ : Fin 3) :
    ((RB hn t0).up (x, μ) = false ∧ (RB hn t0).up ((RB hn t0).r (x, μ)) = false) ↔
      (μ ≠ 2 ∧ (tm t0 x = 0 ∨ tm t0 x = n / 2)) := by
  have := half_facts hn; have := tm_lt t0 x
  rw [RB_pou]
  have hu : (RB hn t0).up (x, μ) = false ↔
      ¬ (if μ = 2 then tm t0 x < n / 2 else 0 < tm t0 x ∧ tm t0 x < n / 2) := by
    rw [← RB_up hn]; simp
  rw [hu]
  by_cases h : μ = 2
  · subst h; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]; omega
  · rw [if_neg h, if_neg h]; simp only [ne_eq, h, not_false_eq_true, true_and]; omega

theorem RPl_up_def (x : Site (ZMod n)) (d : Dir2) : (RPl hn t0).up (x, d) =
    if d = d01 then decide (0 < tm t0 x ∧ tm t0 x < n / 2) else decide (tm t0 x < n / 2) := rfl

theorem RPl_r_def (p : Plaq (ZMod n)) : (RPl hn t0).r p = rP t0 p := rfl

theorem rP_01 (x : Site (ZMod n)) : rP t0 (x, d01) = (reflS t0 x, d01) := by simp [rP]

theorem rP_ne (x : Site (ZMod n)) (d : Dir2) (h : d ≠ d01) :
    rP t0 (x, d) = (reflS t0 x - unitVec _ 2, d) := by
  simp [rP, h]

theorem RPl_up (x : Site (ZMod n)) (d : Dir2) : (RPl hn t0).up (x, d) = true ↔
    (if d = d01 then 0 < tm t0 x ∧ tm t0 x < n / 2 else tm t0 x < n / 2) := by
  rw [RPl_up_def]; split_ifs <;> simp

theorem RPl_pou (x : Site (ZMod n)) (d : Dir2) : (RPl hn t0).up ((RPl hn t0).r (x, d)) = false ↔
    (if d = d01 then tm t0 x ≤ n / 2 else tm t0 x < n / 2) := by
  have := half_facts hn; have := tm_lt t0 x
  rw [RPl_r_def]
  by_cases h : d = d01
  · subst h
    rw [rP_01, RPl_up_def, if_pos rfl, if_pos rfl, decide_eq_false_iff_not, tm_reflS]
    split_ifs <;> omega
  · rw [rP_ne t0 x d h, RPl_up_def, if_neg h, if_neg h, decide_eq_false_iff_not, tm_reflS_sub_e2]
    omega

theorem RPl_K0 (x : Site (ZMod n)) (d : Dir2) :
    ((RPl hn t0).up (x, d) = false ∧ (RPl hn t0).up ((RPl hn t0).r (x, d)) = false) ↔
      (d = d01 ∧ (tm t0 x = 0 ∨ tm t0 x = n / 2)) := by
  have := half_facts hn; have := tm_lt t0 x
  rw [RPl_pou]
  have hu : (RPl hn t0).up (x, d) = false ↔
      ¬ (if d = d01 then 0 < tm t0 x ∧ tm t0 x < n / 2 else tm t0 x < n / 2) := by
    rw [← RPl_up hn]; simp
  rw [hu]
  by_cases h : d = d01
  · subst h; simp only [↓reduceIte, true_and]; omega
  · rw [if_neg h, if_neg h]; simp only [h, false_and, iff_false]; omega

theorem RC_up (x : Site (ZMod n)) : (RC hn t0).up x = true ↔ tm t0 x < n / 2 := by
  simp [RC]

theorem RC_K0 (x : Site (ZMod n)) :
    ¬ ((RC hn t0).up x = false ∧ (RC hn t0).up ((RC hn t0).r x) = false) := by
  have := half_facts hn; have := tm_lt t0 x
  show ¬ (decide (tm t0 x < n / 2) = false ∧ decide (tm t0 (reflS t0 x - unitVec _ 2) < n / 2) = false)
  rw [decide_eq_false_iff_not, decide_eq_false_iff_not, tm_reflS_sub_e2]; omega

theorem agree_of_eΩ (ω ω' : Cf n) (h0 : (eΩ hn t0 ω).1 = (eΩ hn t0 ω').1)
    (h1 : (eΩ hn t0 ω).2.1 = (eΩ hn t0 ω').2.1) :
    (∀ p, (RPl hn t0).up ((RPl hn t0).r p) = false → ω.1 p = ω'.1 p) ∧
    (∀ x, tm t0 x ≤ n / 2 → ω.2.1 x = ω'.2.1 x) ∧
    (∀ b, (RB hn t0).up ((RB hn t0).r b) = false → ω.2.2 b = ω'.2.2 b) := by
  rw [eΩ_apply, eΩ_apply] at h0 h1
  simp only [shuffle_apply, Prod.mk.injEq] at h0 h1
  exact ⟨fun p hp => (RPl hn t0).agree1 _ h0.1 h1.1 p hp,
    fun x hx => (RS hn t0).agree1 _ h0.2.1 h1.2.1 x ((RS_pou hn t0 x).2 hx),
    fun b hb => (RB hn t0).agree1 _ h0.2.2 h1.2.2 b hb⟩

theorem agree0_of_eΩ (ω ω' : Cf n) (h0 : (eΩ hn t0 ω).1 = (eΩ hn t0 ω').1) :
    (∀ x, (tm t0 x = 0 ∨ tm t0 x = n / 2) → ω.1 (x, d01) = ω'.1 (x, d01)) ∧
    (∀ x, (tm t0 x = 0 ∨ tm t0 x = n / 2) → ω.2.1 x = ω'.2.1 x) ∧
    (∀ x μ, μ ≠ 2 → (tm t0 x = 0 ∨ tm t0 x = n / 2) → ω.2.2 (x, μ) = ω'.2.2 (x, μ)) := by
  rw [eΩ_apply, eΩ_apply] at h0
  simp only [shuffle_apply, Prod.mk.injEq] at h0
  exact ⟨fun x hx => (RPl hn t0).agree0 _ h0.1 _ ((RPl_K0 hn t0 x d01).2 ⟨rfl, hx⟩),
    fun x hx => (RS hn t0).agree0 _ h0.2.1 x ((RS_K0 hn t0 x).2 hx),
    fun x μ hμ hx => (RB hn t0).agree0 _ h0.2.2 _ ((RB_K0 hn t0 x μ).2 ⟨hμ, hx⟩)⟩

theorem curv_dep (γ : ℝ) (B B' : Bond (ZMod n) → ℝ) (m m' : Plaq (ZMod n) → ℤ) (p : Plaq (ZMod n))
    (hp : (RPl hn t0).up p = true)
    (hB : ∀ b, (RB hn t0).up ((RB hn t0).r b) = false → B b = B' b)
    (hm : ∀ q, (RPl hn t0).up ((RPl hn t0).r q) = false → m q = m' q) :
    curv γ B m p = curv γ B' m' p := by
  have hmp : m p = m' p := hm p ((RPl hn t0).up_r p hp)
  rcases p with ⟨x, d⟩
  rw [RPl_up] at hp
  have := half_facts hn; have := tm_lt t0 x
  have hB' : ∀ y μ, (if μ = 2 then tm t0 y < n / 2 else tm t0 y ≤ n / 2) → B (y, μ) = B' (y, μ) :=
    fun y μ h => hB (y, μ) ((RB_pou hn t0 y μ).2 h)
  simp only [curv, dBond, hmp]
  rcases dir2_cases d with rfl | rfl | rfl
  · simp at hp
    simp only [d01]
    rw [hB' x 0 (by simp; omega),
      hB' (x + unitVec _ 0) 1 (by simp [tm_add_e t0 x 0 (by decide)]; omega),
      hB' (x + unitVec _ 1) 0 (by simp [tm_add_e t0 x 1 (by decide)]; omega),
      hB' x 1 (by simp; omega)]
  · have hp' : tm t0 x < n / 2 := by simpa [d02, d01] using hp
    simp only [d02]
    rw [hB' x 0 (by simp; omega),
      hB' (x + unitVec _ 0) 2 (by simp [tm_add_e t0 x 0 (by decide)]; omega),
      hB' (x + unitVec _ 2) 0 (by simp [tm_add_e2 t0 x (by omega)]; omega),
      hB' x 2 (by simp; omega)]
  · have hp' : tm t0 x < n / 2 := by simpa [d12, d01] using hp
    simp only [d12]
    rw [hB' x 1 (by simp; omega),
      hB' (x + unitVec _ 1) 2 (by simp [tm_add_e t0 x 1 (by decide)]; omega),
      hB' (x + unitVec _ 2) 1 (by simp [tm_add_e2 t0 x (by omega)]; omega),
      hB' x 2 (by simp; omega)]

theorem Wp_dep (c : Coeffs) (ω ω' : Cf n) (h0 : (eΩ hn t0 ω).1 = (eΩ hn t0 ω').1)
    (h1 : (eΩ hn t0 ω).2.1 = (eΩ hn t0 ω').2.1) : Wp hn t0 c ω = Wp hn t0 c ω' := by
  obtain ⟨hm, hρ, hB⟩ := agree_of_eΩ hn t0 ω ω' h0 h1
  have hm' : ∀ y d, (if d = d01 then tm t0 y ≤ n / 2 else tm t0 y < n / 2) → ω.1 (y, d) = ω'.1 (y, d) :=
    fun y d h => hm (y, d) ((RPl_pou hn t0 y d).2 h)
  have hB' : ∀ y μ, (if μ = 2 then tm t0 y < n / 2 else tm t0 y ≤ n / 2) →
      ω.2.2 (y, μ) = ω'.2.2 (y, μ) :=
    fun y μ h => hB (y, μ) ((RB_pou hn t0 y μ).2 h)
  have := half_facts hn
  unfold Wp
  congr 1; congr 1; congr 1
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    have := (RS_up hn t0 k.1).1 k.2
    simp only [siteFac, hρ k.1 (by omega)]
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    obtain ⟨⟨x, μ⟩, hk⟩ := k
    have hk' := (RB_up hn t0 x μ).1 hk
    have := tm_lt t0 x
    simp only [bondFac]
    by_cases h : μ = 2
    · subst h
      simp only [↓reduceIte] at hk'
      rw [hρ x (by omega), hρ (x + unitVec _ 2) (by rw [tm_add_e2 t0 x (by omega)]; omega),
        hB' x 2 (by simpa using hk')]
    · rw [if_neg h] at hk'
      rw [hρ x (by omega), hρ (x + unitVec _ μ) (by rw [tm_add_e t0 x μ h]; omega),
        hB' x μ (by rw [if_neg h]; omega)]
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    simp only [plaqFac, curv_dep hn t0 c.γ ω.2.2 ω'.2.2 ω.1 ω'.1 k.1 k.2 hB hm]
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    obtain ⟨x, hk⟩ := k
    have hx := (RC_up hn t0 x).1 hk
    have := tm_lt t0 x
    have hd : dPlaq ω.1 x = dPlaq ω'.1 x := by
      simp only [dPlaq]
      rw [hm' (x + unitVec _ 0) d12 (by simp [d12, d01, tm_add_e t0 x 0 (by decide)]; omega),
        hm' x d12 (by simp [d12, d01]; omega),
        hm' (x + unitVec _ 1) d02 (by simp [d02, d01, tm_add_e t0 x 1 (by decide)]; omega),
        hm' x d02 (by simp [d02, d01]; omega),
        hm' (x + unitVec _ 2) d01 (by simp [tm_add_e2 t0 x (by omega)]; omega),
        hm' x d01 (by simp; omega)]
    simp only [cubeFac, hd]

theorem W0_dep (c : Coeffs) (ω ω' : Cf n) (h0 : (eΩ hn t0 ω).1 = (eΩ hn t0 ω').1) :
    W0 hn t0 c ω = W0 hn t0 c ω' := by
  obtain ⟨hm, hρ, hB⟩ := agree0_of_eΩ hn t0 ω ω' h0
  unfold W0
  congr 1; congr 1; congr 1
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    simp only [siteFac, hρ k.1 ((RS_K0 hn t0 k.1).1 k.2)]
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    obtain ⟨⟨x, μ⟩, hk⟩ := k
    obtain ⟨hμ, hx⟩ := (RB_K0 hn t0 x μ).1 hk
    simp only [bondFac]
    rw [hρ x hx, hρ (x + unitVec _ μ) (by rw [tm_add_e t0 x μ hμ]; exact hx), hB x μ hμ hx]
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    obtain ⟨⟨x, d⟩, hk⟩ := k
    obtain ⟨rfl, hx⟩ := (RPl_K0 hn t0 x d).1 hk
    simp only [plaqFac, curv]
    rw [hm x hx]
    simp only [dBond, d01]
    rw [hB x 0 (by decide) hx,
      hB (x + unitVec _ 0) 1 (by decide) (by rw [tm_add_e t0 x 0 (by decide)]; exact hx),
      hB (x + unitVec _ 1) 0 (by decide) (by rw [tm_add_e t0 x 1 (by decide)]; exact hx),
      hB x 1 (by decide) hx]
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    exact absurd k.2 (RC_K0 hn t0 k.1)

end Dep

section Integr

open HiggsIF

open scoped ENNReal

namespace Caux

theorem tsum_pi_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ → ℝ≥0∞) :
    ∑' m : ι → ℤ, ∏ i, f i (m i) ≤ ∏ i, ∑' k, f i k := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ m ∈ s, ∏ i, f i (m i)
      ≤ ∑ m ∈ Fintype.piFinset (fun i => s.image (fun m => m i)), ∏ i, f i (m i) := by
        apply Finset.sum_le_sum_of_subset
        intro m hm
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_image_of_mem _ hm
    _ = ∏ i, ∑ k ∈ s.image (fun m => m i), f i k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' k, f i k := by
        apply Finset.prod_le_prod' fun i _ => ENNReal.sum_le_tsum _

theorem exp_shift_le (A c a : ℝ) (hc : 0 < c) (ha : |a| ≤ A) (k : ℤ) :
    Real.exp (-(a + c * k) ^ 2 / 2)
      ≤ |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * (c ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (2 * Real.pi)) * |(k : ℝ)|)) := by
  rw [pow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  have hpi := Real.pi_pos
  have e1 : -Real.pi * (c ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (2 * Real.pi)) * |(k : ℝ)|)
        = -(c ^ 2 * (k : ℝ) ^ 2) / 2 + A * c * |(k : ℝ)| := by
    field_simp
    ring
  rw [e1]
  have h1 : -(a * (c * k)) ≤ |a| * (c * |(k : ℝ)|) := by
    have : |a * (c * k)| = |a| * (c * |(k : ℝ)|) := by
      rw [abs_mul, abs_mul, abs_of_pos hc]
    rw [← this]; exact neg_le_abs _
  have h2 : |a| * (c * |(k : ℝ)|) ≤ A * (c * |(k : ℝ)|) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  nlinarith [sq_nonneg a]

theorem summable_exp_shift_bound (A c : ℝ) (hc : 0 < c) :
    Summable fun k : ℤ => |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * (c ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2
          - 2 * (A * c / (2 * Real.pi)) * |(k : ℝ)|)) := by
  have hT : 0 < c ^ 2 / (2 * Real.pi) := by positivity
  simpa using summable_pow_mul_jacobiTheta₂_term_bound (A * c / (2 * Real.pi)) hT 0

theorem quartic_lower (lam R β t : ℝ) (hlam : 0 < lam) (hR : 0 ≤ R) :
    -(β ^ 2 / (4 * lam) + |β| * R) ≤ lam * (t - R) ^ 2 + β * t := by
  have key : 0 ≤ (2 * lam * (t - R) + β) ^ 2 / (4 * lam) := by positivity
  have e : (2 * lam * (t - R) + β) ^ 2 / (4 * lam)
      = lam * (t - R) ^ 2 + β * (t - R) + β ^ 2 / (4 * lam) := by
    field_simp
    ring
  have h3 : -(|β| * R) ≤ β * R := by
    have := neg_abs_le β
    nlinarith
  linarith

theorem integrable_siteFactor_shape (ρ0 lam δm : ℝ) (hlam : 0 < lam) :
    Integrable (fun r : ℝ => (ρ0 + r) * Real.exp (-(lam * ((ρ0 + r) ^ 2 - ρ0 ^ 2) ^ 2))
      * Real.exp (-(1 / 2 * δm * (ρ0 + r) ^ 2))) := by
  set C : ℝ := (δm / 2 - 1) ^ 2 / (4 * lam) + |δm / 2 - 1| * ρ0 ^ 2 with hC
  have hbase : Integrable (fun x : ℝ => x * Real.exp (-1 * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq one_pos
  have hshift : Integrable (fun r : ℝ => (r + ρ0) * Real.exp (-1 * (r + ρ0) ^ 2)) :=
    hbase.comp_add_right ρ0
  have hdom : Integrable (fun r : ℝ => Real.exp C * ‖(r + ρ0) * Real.exp (-1 * (r + ρ0) ^ 2)‖) :=
    hshift.norm.const_mul _
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    add_comm r ρ0]
  have key : Real.exp (-(lam * ((ρ0 + r) ^ 2 - ρ0 ^ 2) ^ 2)) * Real.exp (-(1 / 2 * δm * (ρ0 + r) ^ 2))
      ≤ Real.exp C * Real.exp (-1 * (ρ0 + r) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := quartic_lower lam (ρ0 ^ 2) (δm / 2 - 1) ((ρ0 + r) ^ 2) hlam (sq_nonneg _)
    rw [← hC] at this
    nlinarith [this]
  calc _ = |ρ0 + r| * (Real.exp (-(lam * ((ρ0 + r) ^ 2 - ρ0 ^ 2) ^ 2))
          * Real.exp (-(1 / 2 * δm * (ρ0 + r) ^ 2))) := by ring
    _ ≤ |ρ0 + r| * (Real.exp C * Real.exp (-1 * (ρ0 + r) ^ 2)) :=
        mul_le_mul_of_nonneg_left key (abs_nonneg _)
    _ = _ := by ring

section Interchange

variable {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs)

def siteF (ρt : HiggsIF.Site (ZMod n) → ℝ) : ℝ := ∏ x, HiggsIF.siteFactor c (ρt x)

def plaqF (B : HiggsIF.Bond (ZMod n) → ℝ) (m : HiggsIF.Plaq (ZMod n) → ℤ) : ℝ :=
  ∏ p : HiggsIF.Plaq (ZMod n), Real.exp (-(HiggsIF.curv c.γ B m p) ^ 2 / 2)

def thetaBound (γ : ℝ) : ℝ :=
  ∑' k : ℤ, |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * ((2 * Real.pi / γ) ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2
          - 2 * ((4 * Real.pi / γ) * (2 * Real.pi / γ) / (2 * Real.pi)) * |(k : ℝ)|))

theorem hop_nonneg (r r' ϑ : ℝ) : 0 ≤ HiggsIF.hop c r r' ϑ := (Real.exp_pos _).le

theorem hop_le_one (r r' ϑ : ℝ) : HiggsIF.hop c r r' ϑ ≤ 1 := by
  unfold HiggsIF.hop
  apply Real.exp_le_one_iff.mpr
  have := c.κ_nonneg
  have : 0 ≤ 1 / 2 * c.κ *
      ‖Complex.exp (Complex.I * ((c.γ * ϑ : ℝ) : ℂ)) * ((c.ρ0 + r' : ℝ) : ℂ)
        - ((c.ρ0 + r : ℝ) : ℂ)‖ ^ 2 := by positivity
  linarith

theorem abs_weight_le (ρt : HiggsIF.Site (ZMod n) → ℝ) (B : HiggsIF.Bond (ZMod n) → ℝ)
    (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    |HiggsIF.weight (ZMod n) c ρt B m| ≤ |siteF c ρt| * plaqF c B m := by
  unfold HiggsIF.weight siteF plaqF
  set H := ∏ b : HiggsIF.Bond (ZMod n),
    HiggsIF.hop c (ρt b.1) (ρt (b.1 + HiggsIF.unitVec (ZMod n) b.2)) (B b) with hH
  have h0 : 0 ≤ H := Finset.prod_nonneg fun b _ => hop_nonneg c _ _ _
  have h1 : H ≤ 1 := Finset.prod_le_one₀ (fun b _ => hop_nonneg c _ _ _) (fun b _ => hop_le_one c _ _ _)
  have h2 : 0 ≤ ∏ p : HiggsIF.Plaq (ZMod n), Real.exp (-(HiggsIF.curv c.γ B m p) ^ 2 / 2) :=
    Finset.prod_nonneg fun p _ => (Real.exp_pos _).le
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h2]
  have h3 := abs_nonneg (∏ x, HiggsIF.siteFactor c (ρt x))
  calc _ ≤ |∏ x, HiggsIF.siteFactor c (ρt x)| * 1
        * ∏ p : HiggsIF.Plaq (ZMod n), Real.exp (-(HiggsIF.curv c.γ B m p) ^ 2 / 2) := by
          gcongr
    _ = _ := by ring

omit [NeZero n] in
theorem abs_dBond_le (B : HiggsIF.Bond (ZMod n) → ℝ)
    (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) (p : HiggsIF.Plaq (ZMod n)) :
    |HiggsIF.dBond B p| ≤ 4 * Real.pi / c.γ := by
  unfold HiggsIF.dBond
  have h1 := hB (p.1, p.2.1.1)
  have h2 := hB (p.1 + HiggsIF.unitVec (ZMod n) p.2.1.1, p.2.1.2)
  have h3 := hB (p.1 + HiggsIF.unitVec (ZMod n) p.2.1.2, p.2.1.1)
  have h4 := hB (p.1, p.2.1.2)
  simp only [Set.mem_Ioc] at h1 h2 h3 h4
  have e : 4 * Real.pi / c.γ = 4 * (Real.pi / c.γ) := by ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem tsum_plaqF_le (B : HiggsIF.Bond (ZMod n) → ℝ)
    (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) :
    ∑' m : HiggsIF.Plaq (ZMod n) → ℤ, ENNReal.ofReal (plaqF c B m)
      ≤ ENNReal.ofReal (thetaBound c.γ) ^ Fintype.card (HiggsIF.Plaq (ZMod n)) := by
  have hγ := c.γ_pos
  calc ∑' m : HiggsIF.Plaq (ZMod n) → ℤ, ENNReal.ofReal (plaqF c B m)
      = ∑' m : HiggsIF.Plaq (ZMod n) → ℤ, ∏ p, ENNReal.ofReal
          (Real.exp (-(HiggsIF.dBond B p + 2 * Real.pi / c.γ * (m p : ℝ)) ^ 2 / 2)) := by
        congr 1; funext m
        unfold plaqF HiggsIF.curv
        rw [ENNReal.ofReal_prod_of_nonneg (fun p _ => (Real.exp_pos _).le)]
    _ ≤ ∏ p, ∑' k : ℤ, ENNReal.ofReal
          (Real.exp (-(HiggsIF.dBond B p + 2 * Real.pi / c.γ * (k : ℝ)) ^ 2 / 2)) :=
        tsum_pi_prod_le (fun p k => ENNReal.ofReal
          (Real.exp (-(HiggsIF.dBond B p + 2 * Real.pi / c.γ * (k : ℝ)) ^ 2 / 2)))
    _ ≤ ∏ p : HiggsIF.Plaq (ZMod n), ENNReal.ofReal (thetaBound c.γ) := by
        apply Finset.prod_le_prod' fun p _ => ?_
        unfold thetaBound
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_exp_shift_bound _ _ (by positivity))]
        exact ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
          (exp_shift_le _ _ _ (by positivity) (abs_dBond_le c B hB p) k)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

theorem bondMeasure_eq_restrict : HiggsIF.bondMeasure (ZMod n) c
    = (volume : Measure (HiggsIF.Bond (ZMod n) → ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

theorem ae_box : ∀ᵐ B ∂(HiggsIF.bondMeasure (ZMod n) c),
    ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ) := by
  rw [bondMeasure_eq_restrict]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with B hB
  simpa using hB

theorem isFiniteMeasure_bondMeasure : IsFiniteMeasure (HiggsIF.bondMeasure (ZMod n) c) := by
  unfold HiggsIF.bondMeasure
  infer_instance

omit [NeZero n] in
theorem continuous_curv (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    Continuous fun B : HiggsIF.Bond (ZMod n) → ℝ => HiggsIF.curv c.γ B m := by
  unfold HiggsIF.curv HiggsIF.dBond
  fun_prop

theorem continuous_plaqF (m : HiggsIF.Plaq (ZMod n) → ℤ) : Continuous fun B => plaqF c B m := by
  unfold plaqF HiggsIF.curv HiggsIF.dBond
  fun_prop

theorem continuous_siteF : Continuous fun ρt : HiggsIF.Site (ZMod n) → ℝ => siteF c ρt := by
  unfold siteF HiggsIF.siteFactor
  fun_prop

theorem continuous_weight (m : HiggsIF.Plaq (ZMod n) → ℤ) :
    Continuous fun q : (HiggsIF.Site (ZMod n) → ℝ) × (HiggsIF.Bond (ZMod n) → ℝ) =>
      HiggsIF.weight (ZMod n) c q.1 q.2 m := by
  unfold HiggsIF.weight HiggsIF.siteFactor HiggsIF.hop HiggsIF.curv HiggsIF.dBond
  fun_prop

end Interchange

section Swap

variable {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs)

theorem integrable_siteF : Integrable (fun ρt => siteF c ρt) (HiggsIF.siteMeasure (ZMod n) c) := by
  unfold siteF HiggsIF.siteMeasure
  exact Integrable.fintype_prod (f := fun _ => HiggsIF.siteFactor c)
    (fun _ => (integrable_siteFactor_shape c.ρ0 c.lam c.δm c.lam_pos).restrict)

end Swap

end Caux

variable {n : ℕ} [NeZero n] (c : Coeffs)

instance sigmaFinite_siteMeasure : SigmaFinite (siteMeasure (ZMod n) c) := by
  unfold siteMeasure; infer_instance

open Classical in

def integrand (F : Cfg (ZMod n) → ℂ) (ω : Cf n) : ℂ :=
  ((if IsClosedForm ω.1 then (1 : ℝ) else 0) * weight (ZMod n) c ω.2.1 ω.2.2 ω.1) •
    F (curv c.γ ω.2.2 ω.1, ω.2.1)

theorem measurable_integrand (F : Cfg (ZMod n) → ℂ) (hF : Measurable F) :
    Measurable (integrand c F) := by
  classical
  apply measurable_from_prod_countable_right
  intro m
  have h1 : Measurable fun q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ) =>
      (if IsClosedForm m then (1 : ℝ) else 0) * weight (ZMod n) c q.1 q.2 m :=
    measurable_const.mul (Caux.continuous_weight c m).measurable
  have h2 : Measurable fun q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ) =>
      F (curv c.γ q.2 m, q.1) :=
    hF.comp (((Caux.continuous_curv c m).measurable.comp measurable_snd).prodMk measurable_fst)
  exact h1.smul h2

theorem plaqF_le_one (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : Caux.plaqF c B m ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le)
    (fun p _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (curv c.γ B m p)]))

theorem plaqF_nonneg (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : 0 ≤ Caux.plaqF c B m :=
  Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)

theorem norm_integrand_le (F : Cfg (ZMod n) → ℂ) (C : ℝ) (hC : ∀ ω, ‖F ω‖ ≤ C) (ω : Cf n) :
    ‖integrand c F ω‖ ≤ C * (|Caux.siteF c ω.2.1| * Caux.plaqF c ω.2.2 ω.1) := by
  classical
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0))
  unfold integrand
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |(if IsClosedForm ω.1 then (1 : ℝ) else 0) * weight (ZMod n) c ω.2.1 ω.2.2 ω.1|
      ≤ |Caux.siteF c ω.2.1| * Caux.plaqF c ω.2.2 ω.1 := by
    rw [abs_mul]
    have := Caux.abs_weight_le c ω.2.1 ω.2.2 ω.1
    have h2 : |(if IsClosedForm ω.1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    calc _ ≤ 1 * |weight (ZMod n) c ω.2.1 ω.2.2 ω.1| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact this
  calc _ ≤ (|Caux.siteF c ω.2.1| * Caux.plaqF c ω.2.2 ω.1) * C :=
        mul_le_mul h1 (hC _) (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (plaqF_nonneg c _ _))
    _ = _ := by ring

theorem pi_count_singleton {ι : Type*} [Fintype ι] (m : ι → ℤ) :
    (Measure.pi fun _ : ι => (Measure.count : Measure ℤ)) {m} = 1 := by
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp

theorem integrable_dom : Integrable (fun ω : Cf n => |Caux.siteF c ω.2.1| * Caux.plaqF c ω.2.2 ω.1)
    (μΩ c) := by
  have hmeas : Measurable (fun ω : Cf n => |Caux.siteF c ω.2.1| * Caux.plaqF c ω.2.2 ω.1) := by
    apply measurable_from_prod_countable_right
    intro m
    exact ((Caux.continuous_siteF c).measurable.comp measurable_fst).abs.mul
      ((Caux.continuous_plaqF c m).measurable.comp measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hfin := Caux.isFiniteMeasure_bondMeasure (n := n) c
  unfold HasFiniteIntegral μΩ
  have e1 : ∀ ω : Cf n, ‖|Caux.siteF c ω.2.1| * Caux.plaqF c ω.2.2 ω.1‖ₑ
      = ‖Caux.siteF c ω.2.1‖ₑ * ENNReal.ofReal (Caux.plaqF c ω.2.2 ω.1) := by
    intro ω
    rw [Real.enorm_eq_ofReal (mul_nonneg (abs_nonneg _) (plaqF_nonneg c _ _)),
      ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  simp_rw [e1]
  have hm2 : Measurable (fun ω : Cf n => ‖Caux.siteF c ω.2.1‖ₑ * ENNReal.ofReal (Caux.plaqF c ω.2.2 ω.1)) := by
    apply measurable_from_prod_countable_right
    intro m
    exact ((Caux.continuous_siteF c).measurable.comp measurable_fst).enorm.mul
      ((Caux.continuous_plaqF c m).measurable.comp measurable_snd).ennreal_ofReal
  set A : ℝ≥0∞ := ∫⁻ ρ, ‖Caux.siteF c ρ‖ₑ ∂(siteMeasure (ZMod n) c) with hA
  set g : (Plaq (ZMod n) → ℤ) → ℝ≥0∞ :=
    fun m => ∫⁻ B, ENNReal.ofReal (Caux.plaqF c B m) ∂(bondMeasure (ZMod n) c) with hg
  have e2 : ∀ m : Plaq (ZMod n) → ℤ,
      ∫⁻ q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ),
        ‖Caux.siteF c q.1‖ₑ * ENNReal.ofReal (Caux.plaqF c q.2 m)
        ∂((siteMeasure (ZMod n) c).prod (bondMeasure (ZMod n) c)) = A * g m := by
    intro m
    exact lintegral_prod_mul (Caux.continuous_siteF c).measurable.enorm.aemeasurable
      (Caux.continuous_plaqF c m).measurable.ennreal_ofReal.aemeasurable
  calc ∫⁻ ω, ‖Caux.siteF c ω.2.1‖ₑ * ENNReal.ofReal (Caux.plaqF c ω.2.2 ω.1)
        ∂((Measure.pi fun _ : Plaq (ZMod n) => (Measure.count : Measure ℤ)).prod
          ((siteMeasure (ZMod n) c).prod (bondMeasure (ZMod n) c)))
      = ∫⁻ m, (∫⁻ q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ),
          ‖Caux.siteF c q.1‖ₑ * ENNReal.ofReal (Caux.plaqF c q.2 m)
          ∂((siteMeasure (ZMod n) c).prod (bondMeasure (ZMod n) c)))
          ∂(Measure.pi fun _ : Plaq (ZMod n) => (Measure.count : Measure ℤ)) :=
        lintegral_prod _ hm2.aemeasurable
    _ = ∫⁻ m, A * g m ∂(Measure.pi fun _ : Plaq (ZMod n) => (Measure.count : Measure ℤ)) :=
        lintegral_congr e2
    _ = A * ∑' m, g m := by
        rw [lintegral_const_mul _ (measurable_of_countable _), lintegral_countable']
        simp only [pi_count_singleton, mul_one]
    _ < ∞ := by
        refine ENNReal.mul_lt_top (Caux.integrable_siteF c).2 ?_
        rw [hg, ← lintegral_tsum (fun m =>
          (Caux.continuous_plaqF c m).measurable.ennreal_ofReal.aemeasurable)]
        refine lt_of_le_of_lt
          (lintegral_mono_ae ((Caux.ae_box c).mono fun B hB => Caux.tsum_plaqF_le c B hB)) ?_
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (measure_lt_top _ _)

theorem integrable_integrand (F : Cfg (ZMod n) → ℂ) (hF : Measurable F)
    (hb : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C) : Integrable (integrand c F) (μΩ c) := by
  obtain ⟨C, hC⟩ := hb
  exact ((integrable_dom c).const_mul C).mono' (measurable_integrand c F hF).aestronglyMeasurable
    (ae_of_all _ fun ω => norm_integrand_le c F C hC ω)

theorem torusIntegral_eq (F : Cfg (ZMod n) → ℂ) (hF : Measurable F)
    (hb : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C) :
    HiggsIF.torusIntegral (ZMod n) c F = ∫ ω, integrand c F ω ∂(μΩ c) := by
  classical
  have hI := integrable_integrand c F hF hb
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0))
  have hfin := Caux.isFiniteMeasure_bondMeasure (n := n) c
  have hJm : ∀ m, Integrable (fun q => integrand c F (m, q))
      ((siteMeasure (ZMod n) c).prod (bondMeasure (ZMod n) c)) := by
    intro m
    refine Integrable.mono' (((Caux.integrable_siteF c).norm.mul_prod
        (integrable_const C)))
      ((measurable_integrand c F hF).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    refine (norm_integrand_le c F C hC (m, q)).trans ?_
    have := plaqF_le_one c q.2 m
    have h0 := plaqF_nonneg c q.2 m
    simp only [Real.norm_eq_abs]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (Caux.siteF c q.1)) hC0) (sub_nonneg.2 this)]
  unfold HiggsIF.torusIntegral
  have e1 := tsum_subtype {m : Plaq (ZMod n) → ℤ | IsClosedForm m}
    (fun m => ∫ ρt, (∫ B, weight (ZMod n) c ρt B m • F (curv c.γ B m, ρt)
      ∂(bondMeasure (ZMod n) c)) ∂(siteMeasure (ZMod n) c))
  refine e1.trans ?_
  have e2 : ∀ m, Set.indicator {m : Plaq (ZMod n) → ℤ | IsClosedForm m}
      (fun m => ∫ ρt, (∫ B, weight (ZMod n) c ρt B m • F (curv c.γ B m, ρt)
        ∂(bondMeasure (ZMod n) c)) ∂(siteMeasure (ZMod n) c)) m
      = ∫ q, integrand c F (m, q) ∂((siteMeasure (ZMod n) c).prod (bondMeasure (ZMod n) c)) := by
    intro m
    rw [integral_prod _ (hJm m)]
    by_cases hm : IsClosedForm m
    · rw [Set.indicator_of_mem (show m ∈ {m | IsClosedForm m} from hm)]
      simp [integrand, hm]
    · rw [Set.indicator_of_notMem (show m ∉ {m | IsClosedForm m} from hm)]
      simp [integrand, hm]
  simp_rw [e2]
  have hJ := hI.integral_prod_left
  unfold μΩ at hI hJ ⊢
  rw [integral_prod _ hI, integral_countable hJ]
  congr 1; funext m
  rw [measureReal_def, pi_count_singleton]
  simp

end Integr

section TorusRP

open HiggsIF

variable {n : ℕ} [NeZero n] (hn : Even n) (t0 : ZMod n) (c : Coeffs)

theorem measurable_thC : Measurable (thC hn t0 : (Plaq (ZMod n) → ℝ) → (Plaq (ZMod n) → ℝ)) := by
  refine Measurable.of_eval (fun k => ?_)
  show Measurable fun f : Plaq (ZMod n) → ℝ =>
    (bif (RPl hn t0).s k then -f ((RPl hn t0).r k) else f ((RPl hn t0).r k))
  cases (RPl hn t0).s k
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).neg

theorem siteFactor_nonneg' (r : ℝ) (h : -c.ρ0 ≤ r) : 0 ≤ siteFactor c r := by
  unfold siteFactor
  have : 0 ≤ c.ρ0 + r := by linarith
  positivity

theorem ae_W0_nonneg : ∀ᵐ x0 ∂(μ0 hn t0 c), ∀ x1 x2, 0 ≤ W0 hn t0 c ((eΩ hn t0).symm (x0, x1, x2)) := by
  have hS : ∀ᵐ y ∂(Measure.pi fun _ : (RS hn t0).K0 => νS c), ∀ k, -c.ρ0 ≤ y k := by
    rw [Filter.eventually_all]
    intro k
    have h1 : ∀ᵐ t ∂(νS c), t ∈ Set.Ici (-c.ρ0) := ae_restrict_mem measurableSet_Ici
    exact (Measure.tendsto_eval_ae_ae (i := k)).eventually h1
  have h2 : ∀ᵐ x0 ∂(μ0 hn t0 c), ∀ k, -c.ρ0 ≤ x0.2.1 k := by
    unfold μ0
    have h3 : ∀ᵐ z ∂((Measure.pi fun _ : (RS hn t0).K0 => νS c).prod
        (Measure.pi fun _ : (RB hn t0).K0 => νB c)), ∀ k, -c.ρ0 ≤ z.1 k :=
      Measure.quasiMeasurePreserving_fst.ae hS
    exact Measure.quasiMeasurePreserving_snd.ae h3
  filter_upwards [h2] with x0 hx0
  intro x1 x2
  set ω := (eΩ hn t0).symm (x0, x1, x2) with hω
  have he : eΩ hn t0 ω = (x0, x1, x2) := by simp [hω]
  have hρ : ∀ k : (RS hn t0).K0, ω.2.1 k.1 = x0.2.1 k := by
    intro k
    have := congrArg (fun z => z.1.2.1 k) he
    simpa [eΩ_apply, shuffle_apply, Refl.eK_fst] using this
  unfold W0
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
  · exact Finset.prod_nonneg fun k _ => by
      simp only [siteFac, hρ k]; exact siteFactor_nonneg' c _ (hx0 k)
  · exact Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
  · exact Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
  · exact Finset.prod_nonneg fun k _ => by unfold cubeFac; split_ifs <;> norm_num

theorem torus_RP (Gc : (Plaq (ZMod n) → ℝ) → ℂ) (hGm : Measurable Gc) (hGb : ∃ C, ∀ f, ‖Gc f‖ ≤ C)
    (hGdep : ∀ f f' : Plaq (ZMod n) → ℝ, (∀ p, (RPl hn t0).up p = true → f p = f' p) → Gc f = Gc f') :
    ∃ x : ℝ, 0 ≤ x ∧ HiggsIF.torusIntegral (ZMod n) c
      (fun ω => conj (Gc (thC hn t0 ω.1)) * Gc ω.1) = x := by
  obtain ⟨C, hC⟩ := hGb
  set F : Cfg (ZMod n) → ℂ := fun ω => conj (Gc (thC hn t0 ω.1)) * Gc ω.1 with hF
  have hFm : Measurable F :=
    (Complex.continuous_conj.measurable.comp ((hGm.comp (measurable_thC hn t0)).comp measurable_fst)).mul
      (hGm.comp measurable_fst)
  have hFb : ∃ C', ∀ ω, ‖F ω‖ ≤ C' := ⟨C * C, fun ω => by
    simp only [hF, norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))⟩
  rw [torusIntegral_eq c F hFm hFb]
  set G : Cf n → ℂ := fun ω => Gc (curv c.γ ω.2.2 ω.1) with hG
  have hint_eq : ∀ ω, integrand c F ω =
      ((W0 hn t0 c ω * Wp hn t0 c ω * Wp hn t0 c (thΩ hn t0 ω) : ℝ) : ℂ) * (conj (G (thΩ hn t0 ω)) * G ω) := by
    intro ω
    simp only [integrand, hF, hG, thΩ]
    rw [weight_factor hn t0 c ω, curv_th, Complex.real_smul]
    rfl
  rw [integral_congr_ae (ae_of_all _ hint_eq)]
  have hint := (integrable_integrand c F hFm hFb).congr (ae_of_all _ hint_eq)
  refine abstract_RP (eΩ hn t0) (eΩ_mp hn t0 c) (thΩ hn t0) (eΩ_th hn t0) (W0 hn t0 c) (Wp hn t0 c) G
    (W0_dep hn t0 c) (Wp_dep hn t0 c) ?_ (ae_W0_nonneg hn t0 c) hint
  intro ω ω' h0 h1
  obtain ⟨hm, -, hB⟩ := agree_of_eΩ hn t0 ω ω' h0 h1
  exact hGdep _ _ fun p hp => curv_dep hn t0 c.γ _ _ _ _ p hp hB hm

end TorusRP

section Algebra

open HiggsIF

theorem coef_finite_D (σ : T) {ε : ℝ} (hε : 0 < ε) :
    {p : Plaq ℤ | σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) ≠ 0}.Finite := by
  have hσ := T.isTestPair σ
  have hK : IsCompact (⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν)) :=
    isCompact_iUnion fun μ => isCompact_iUnion fun ν => (hσ.compact_f μ ν).isCompact
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := exists_nat_gt (R / ε + 1)
  refine ((Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-(M : ℤ)) M)
    fun _ => Set.finite_Icc _ _).prod (Set.finite_univ (α := Dir2))).subset ?_
  intro p hp
  refine ⟨fun i _ => ?_, Set.mem_univ _⟩
  have hmem : plaqCentre ε p ∈ ⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν) :=
    Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨_, subset_tsupport _ (Function.mem_support.2 hp)⟩⟩
  have hi : ‖plaqCentre ε p i‖ ≤ R := (norm_le_pi_norm _ i).trans (hR _ hmem)
  rw [Real.norm_eq_abs] at hi
  simp only [plaqCentre] at hi
  have hd : 0 ≤ (if i = p.2.1.1 ∨ i = p.2.1.2 then (1 : ℝ) / 2 else 0) ∧
      (if i = p.2.1.1 ∨ i = p.2.1.2 then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by
    split_ifs <;> norm_num
  generalize (if i = p.2.1.1 ∨ i = p.2.1.2 then (1 : ℝ) / 2 else 0) = d at hi hd
  rw [abs_mul, abs_of_pos hε] at hi
  have h1 : |(p.1 i : ℝ) + d| ≤ R / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h2 := abs_le.1 h1
  have hR0 : (R / ε + 1) < (M : ℝ) := hM
  constructor
  · have : (-(M : ℝ)) ≤ ((p.1 i : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  · have : ((p.1 i : ℤ) : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this

theorem summable_coef_D (σ : T) {ε : ℝ} (hε : 0 < ε) (g : Plaq ℤ → ℝ) :
    Summable (fun p : Plaq ℤ => σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) * g p) := by
  apply summable_of_finite_support
  refine (coef_finite_D σ hε).subset ?_
  intro p hp
  exact left_ne_zero_of_mul hp

theorem Phi_zero_density_D (ε : ℝ) (σ : T) (ω : Cfg ℤ) :
    Phi ε (fun _ => 0) σ ω
      = ε ^ (3 / 2 : ℝ) * ∑' p : Plaq ℤ, σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) * ω.1 p := by
  unfold Phi; simp

theorem Phi_add_D {ε : ℝ} (hε : 0 < ε) (σ τ : T) (ω : Cfg ℤ) :
    Phi ε (fun _ => 0) (σ + τ) ω = Phi ε (fun _ => 0) σ ω + Phi ε (fun _ => 0) τ ω := by
  simp only [Phi_zero_density_D]
  rw [← mul_add, ← (summable_coef_D σ hε _).tsum_add (summable_coef_D τ hε _)]
  congr 1
  refine tsum_congr fun p => ?_
  show (σ.1.1 _ _ _ + τ.1.1 _ _ _) * _ = _
  ring

theorem Phi_neg_D (ε : ℝ) (σ : T) (ω : Cfg ℤ) :
    Phi ε (fun _ => 0) (-σ) ω = -Phi ε (fun _ => 0) σ ω := by
  simp only [Phi_zero_density_D]
  rw [← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun p => ?_
  show (-σ.1.1 _ _ _) * _ = _
  ring

theorem expPhi_add_D {ε : ℝ} (hε : 0 < ε) (σ τ : T) (ω : Cfg ℤ) :
    expPhi ε (fun _ => 0) (σ + τ) ω = expPhi ε (fun _ => 0) σ ω * expPhi ε (fun _ => 0) τ ω := by
  simp only [expPhi, Phi_add_D hε, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem iota_add_D (ε : ℝ) (gd : ℝ → ℝ) (x y : Alg) : iota ε gd (x + y) = iota ε gd x + iota ε gd y := by
  unfold iota
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)

theorem iota_single_D (ε : ℝ) (gd : ℝ → ℝ) (σ : T) (r : ℂ) :
    iota ε gd (AddMonoidAlgebra.single σ r) = r • expPhi ε gd σ := by
  unfold iota
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_smul ℂ _)

theorem iota_zero_D (ε : ℝ) (gd : ℝ → ℝ) : iota ε gd 0 = 0 := by
  unfold iota; simp

theorem iota_mul_D {ε : ℝ} (hε : 0 < ε) (x y : Alg) (ω : Cfg ℤ) :
    iota ε (fun _ => 0) (x * y) ω = iota ε (fun _ => 0) x ω * iota ε (fun _ => 0) y ω := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [iota_zero_D]
  | add x x' hx hx' =>
    rw [add_mul, iota_add_D, iota_add_D, Pi.add_apply, Pi.add_apply, hx, hx', add_mul]
  | single σ r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp [iota_zero_D]
    | add y y' hy hy' =>
      rw [mul_add, iota_add_D, iota_add_D, Pi.add_apply, Pi.add_apply, hy, hy', mul_add]
    | single τ r' =>
      rw [AddMonoidAlgebra.single_mul_single, iota_single_D, iota_single_D, iota_single_D]
      simp only [Pi.smul_apply, smul_eq_mul, expPhi_add_D hε]
      ring

theorem transl_add_D (v : E3) (σ τ : T) : transl v (σ + τ) = transl v σ + transl v τ := Subtype.ext rfl

theorem transl_neg_D (v : E3) (σ : T) : transl v (-σ) = -transl v σ := Subtype.ext rfl

theorem tauA_add_D (s : ℝ) (x y : Alg) : tauA s (x + y) = tauA s x + tauA s y :=
  AddMonoidAlgebra.mapDomain_add _ _ _

theorem tauA_zero_D (s : ℝ) : tauA s 0 = 0 := AddMonoidAlgebra.mapDomain_zero _

theorem tauA_mul_D (s : ℝ) (x y : Alg) : tauA s (x * y) = tauA s x * tauA s y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, tauA_zero_D, zero_mul]
  | add x x' hx hx' => rw [add_mul, tauA_add_D, hx, hx', tauA_add_D, add_mul]
  | single σ r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, tauA_zero_D, mul_zero]
    | add y y' hy hy' => rw [mul_add, tauA_add_D, hy, hy', tauA_add_D, mul_add]
    | single τ r' =>
      rw [AddMonoidAlgebra.single_mul_single, tauA_single_A, tauA_single_A, tauA_single_A,
        AddMonoidAlgebra.single_mul_single, transl_add_D]

def reflZ (c : ℤ) (y : Site ℤ) : Site ℤ := fun i => if i = 2 then 2 * c - y 2 else y i

def RZp (c : ℤ) (p : Plaq ℤ) : Plaq ℤ :=
  if p.2 = d01 then (reflZ c p.1, p.2) else (reflZ c p.1 - unitVec ℤ 2, p.2)

theorem reflZ_reflZ (c : ℤ) (y : Site ℤ) : reflZ c (reflZ c y) = y := by
  funext i; by_cases h : i = 2 <;> simp [reflZ, h]

theorem reflZ_sub_e2 (c : ℤ) (y : Site ℤ) : reflZ c (y - unitVec ℤ 2) = reflZ c y + unitVec ℤ 2 := by
  funext i; by_cases h : i = 2
  · subst h; simp [reflZ, unitVec]; ring
  · simp [reflZ, h, unitVec, Pi.single_apply]

theorem RZp_01 (c : ℤ) (y : Site ℤ) : RZp c (y, d01) = (reflZ c y, d01) := by simp [RZp]

theorem RZp_ne (c : ℤ) (y : Site ℤ) (d : Dir2) (h : d ≠ d01) :
    RZp c (y, d) = (reflZ c y - unitVec ℤ 2, d) := by simp [RZp, h]

theorem RZp_RZp (c : ℤ) (p : Plaq ℤ) : RZp c (RZp c p) = p := by
  rcases p with ⟨y, d⟩
  by_cases h : d = d01
  · subst h; rw [RZp_01, RZp_01, reflZ_reflZ]
  · rw [RZp_ne c y d h, RZp_ne _ _ d h, reflZ_sub_e2, add_sub_cancel_right, reflZ_reflZ]

def RZe (c : ℤ) : Plaq ℤ ≃ Plaq ℤ := ⟨RZp c, RZp c, RZp_RZp c, RZp_RZp c⟩

theorem castSite_reflZ (n : ℕ) [NeZero n] (c : ℤ) (y : Site ℤ) :
    castSite n (reflZ c y) = reflS (c : ZMod n) (castSite n y) := by
  funext i; by_cases h : i = 2
  · subst h; simp [castSite, reflZ, reflS]
  · simp [castSite, reflZ, reflS, h]

theorem castSite_sub_e2 (n : ℕ) [NeZero n] (y : Site ℤ) :
    castSite n (y - unitVec ℤ 2) = castSite n y - unitVec (ZMod n) 2 := by
  funext i; by_cases h : i = 2
  · subst h; simp [castSite, unitVec]
  · simp [castSite, unitVec, Pi.single_apply, h]

theorem plaqCentre_RZp (ε : ℝ) (c : ℤ) (p : Plaq ℤ) :
    plaqCentre ε (RZp c p) - Pi.single 2 (ε * c) = refl3 (plaqCentre ε p - Pi.single 2 (ε * c)) := by
  rcases p with ⟨y, d⟩
  funext i
  rcases dir2_cases d with rfl | rfl | rfl
  · rw [RZp_01]
    fin_cases i <;> simp [plaqCentre, refl3, sgn3, reflZ, d01] <;> ring
  · rw [RZp_ne c y d02 (by decide)]
    fin_cases i <;> simp [plaqCentre, refl3, sgn3, reflZ, d02, unitVec] <;> ring
  · rw [RZp_ne c y d12 (by decide)]
    fin_cases i <;> simp [plaqCentre, refl3, sgn3, reflZ, d12, unitVec] <;> ring

end Algebra

section Observable

open HiggsIF

variable {n : ℕ} [NeZero n] (hn : Even n)

theorem Phi_theta_D (ε : ℝ) (c : ℤ) (σ : T) (ω : Cfg (ZMod n)) :
    Phi ε (fun _ => 0) (transl (Pi.single 2 (ε * c)) (theta σ)) (per n ω)
      = Phi ε (fun _ => 0) (transl (Pi.single 2 (ε * c)) σ)
          (per n (thC hn (c : ZMod n) ω.1, ω.2)) := by
  simp only [Phi_zero_density_D]
  congr 1
  rw [← (RZe c).tsum_eq]
  refine tsum_congr fun p => ?_
  rcases p with ⟨y, d⟩
  show (transl (Pi.single 2 (ε * c)) (theta σ)).1.1 (RZp c (y, d)).2.1.1 (RZp c (y, d)).2.1.2
        (plaqCentre ε (RZp c (y, d))) * ω.1 (castSite n (RZp c (y, d)).1, (RZp c (y, d)).2)
      = (transl (Pi.single 2 (ε * c)) σ).1.1 d.1.1 d.1.2 (plaqCentre ε (y, d))
        * thC hn (c : ZMod n) ω.1 (castSite n y, d)
  have key := plaqCentre_RZp ε c (RZp c (y, d))
  rw [RZp_RZp] at key
  rcases dir2_cases d with rfl | rfl | rfl
  · rw [RZp_01] at key ⊢
    show sgn3 0 * sgn3 1 * σ.1.1 0 1 (refl3 (plaqCentre ε (reflZ c y, d01) - Pi.single 2 (ε * c)))
        * ω.1 (castSite n (reflZ c y), d01)
      = σ.1.1 0 1 (plaqCentre ε (y, d01) - Pi.single 2 (ε * c)) * thC hn (c : ZMod n) ω.1 (castSite n y, d01)
    rw [← key, thC_apply, if_pos rfl, castSite_reflZ]
    simp [sgn3]
  · rw [RZp_ne c y d02 (by decide)] at key ⊢
    show sgn3 0 * sgn3 2 * σ.1.1 0 2
          (refl3 (plaqCentre ε (reflZ c y - unitVec ℤ 2, d02) - Pi.single 2 (ε * c)))
        * ω.1 (castSite n (reflZ c y - unitVec ℤ 2), d02)
      = σ.1.1 0 2 (plaqCentre ε (y, d02) - Pi.single 2 (ε * c)) * thC hn (c : ZMod n) ω.1 (castSite n y, d02)
    rw [← key, thC_apply, if_neg (by decide), castSite_sub_e2, castSite_reflZ]
    simp [sgn3]
  · rw [RZp_ne c y d12 (by decide)] at key ⊢
    show sgn3 1 * sgn3 2 * σ.1.1 1 2
          (refl3 (plaqCentre ε (reflZ c y - unitVec ℤ 2, d12) - Pi.single 2 (ε * c)))
        * ω.1 (castSite n (reflZ c y - unitVec ℤ 2), d12)
      = σ.1.1 1 2 (plaqCentre ε (y, d12) - Pi.single 2 (ε * c)) * thC hn (c : ZMod n) ω.1 (castSite n y, d12)
    rw [← key, thC_apply, if_neg (by decide), castSite_sub_e2, castSite_reflZ]
    simp [sgn3]

theorem expPhi_theta_D (ε : ℝ) (c : ℤ) (σ : T) (ω : Cfg (ZMod n)) :
    expPhi ε (fun _ => 0) (transl (Pi.single 2 (ε * c)) (-theta σ)) (per n ω)
      = conj (expPhi ε (fun _ => 0) (transl (Pi.single 2 (ε * c)) σ)
          (per n (thC hn (c : ZMod n) ω.1, ω.2))) := by
  simp only [expPhi, transl_neg_D, Phi_neg_D, Phi_theta_D hn]
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem iota_tauA_ThetaA_D (ε : ℝ) (c : ℤ) (a : Alg) (ω : Cfg (ZMod n)) :
    iota ε (fun _ => 0) (tauA (ε * c) (ThetaA a)) (per n ω)
      = conj (iota ε (fun _ => 0) (tauA (ε * c) a) (per n (thC hn (c : ZMod n) ω.1, ω.2))) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [ThetaA_zero_A, tauA_zero_D, iota_zero_D]
  | add x y hx hy =>
    rw [ThetaA_add_A, tauA_add_D, iota_add_D, tauA_add_D, iota_add_D, Pi.add_apply, Pi.add_apply,
      hx, hy, map_add]
  | single σ r =>
    rw [ThetaA_single_A, tauA_single_A, tauA_single_A, iota_single_D, iota_single_D]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, expPhi_theta_D hn]
    rfl

theorem expPhi_per_density_D (ε : ℝ) (σ : T) (ω : Cfg (ZMod n)) :
    expPhi ε (fun _ => 0) σ (per n ω) = expPhi ε (fun _ => 0) σ (per n (ω.1, 0)) := by
  simp only [expPhi, Phi_zero_density_D]
  rfl

theorem iota_per_density_D (ε : ℝ) (b : Alg) (ω : Cfg (ZMod n)) :
    iota ε (fun _ => 0) b (per n ω) = iota ε (fun _ => 0) b (per n (ω.1, 0)) := by
  unfold iota Finsupp.sum
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.smul_apply]
  rw [expPhi_per_density_D]

theorem iota_tauA_expand_D (ε u : ℝ) (a : Alg) :
    iota ε (fun _ => 0) (tauA u a)
      = ∑ σ ∈ a.coeff.support, a.coeff σ • expPhi ε (fun _ => 0) (transl (Pi.single 2 u) σ) := by
  let iotaHom : Alg →+ (Cfg ℤ → ℂ) :=
    { toFun := iota ε (fun _ => 0), map_zero' := iota_zero_D ε _, map_add' := iota_add_D ε _ }
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a]
  rw [Finsupp.sum, tauA_sum_A]
  have : iota ε (fun _ => 0) (∑ σ ∈ a.coeff.support, tauA u (AddMonoidAlgebra.single σ (a.coeff σ)))
      = ∑ σ ∈ a.coeff.support, iota ε (fun _ => 0) (tauA u (AddMonoidAlgebra.single σ (a.coeff σ))) :=
    map_sum iotaHom _ _
  rw [this]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [tauA_single_A, iota_single_D]

theorem norm_expPhi_D (ε : ℝ) (σ : T) (ω : Cfg ℤ) : ‖expPhi ε (fun _ => 0) σ ω‖ = 1 := by
  unfold expPhi
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem measurable_expPhi_per_D {ε : ℝ} (hε : 0 < ε) (σ : T) :
    Measurable (fun f : Plaq (ZMod n) → ℝ => expPhi ε (fun _ => 0) σ (per n (f, 0))) := by
  have h : ∀ f : Plaq (ZMod n) → ℝ, Phi ε (fun _ => 0) σ (per n (f, 0)) = ε ^ (3 / 2 : ℝ) *
      ∑ p ∈ (coef_finite_D σ hε).toFinset,
        σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) * f (castSite n p.1, p.2) := by
    intro f
    rw [Phi_zero_density_D, tsum_eq_sum (s := (coef_finite_D σ hε).toFinset)]
    · rfl
    · intro p hp
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hp
      rw [hp, zero_mul]
  simp only [expPhi, h]
  refine Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ?_))
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun p _ => (measurable_pi_apply _).const_mul _

theorem half_real (hn : Even n) : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) := by
  have h := Nat.two_mul_div_two_of_even hn
  have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h.symm
  rw [this]; ring

theorem tm_castSite (c : ℤ) (y : Site ℤ) (h0 : 0 ≤ y 2 - c) (h1 : y 2 - c < n) :
    (tm (c : ZMod n) (castSite n y) : ℤ) = y 2 - c := by
  have e : castSite n y 2 - (c : ZMod n) = (((y 2 - c).toNat : ℕ) : ZMod n) := by
    rw [show (((y 2 - c).toNat : ℕ) : ZMod n) = (((y 2 - c).toNat : ℤ) : ZMod n) by push_cast; rfl,
      Int.toNat_of_nonneg h0]
    simp [castSite]
  rw [tm, e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem up_of_centre {ε : ℝ} (hε : 0 < ε) (c : ℤ) (p : Plaq ℤ)
    (h1 : ε * c < plaqCentre ε p 2) (h2 : plaqCentre ε p 2 < ε * c + ε * n / 2) :
    (RPl hn (c : ZMod n)).up (castSite n p.1, p.2) = true := by
  rcases p with ⟨y, d⟩
  have hh := half_facts hn
  have hr := half_real hn
  rcases dir2_cases d with rfl | rfl | rfl
  · rw [RPl_up hn (c : ZMod n) (castSite n y) d01]
    set h := n / 2 with hh'
    have e : plaqCentre ε (y, d01) 2 = ε * (y 2 : ℝ) := by simp [plaqCentre, d01]
    rw [e] at h1 h2
    have a1 : (c : ℝ) < y 2 := lt_of_mul_lt_mul_left h1 hε.le
    have a2 : (y 2 : ℝ) < c + h := by
      have : ε * (y 2 : ℝ) < ε * (c + h) := by rw [mul_add, ← hr]; linarith
      exact lt_of_mul_lt_mul_left this hε.le
    have b1 : c < y 2 := by exact_mod_cast a1
    have b2 : y 2 < c + h := by exact_mod_cast a2
    have ht := tm_castSite (n := n) c y (by omega) (by omega)
    simp only [↓reduceIte]
    omega
  · rw [RPl_up hn (c : ZMod n) (castSite n y) d02]
    set h := n / 2 with hh'
    have e : plaqCentre ε (y, d02) 2 = ε * ((y 2 : ℝ) + 1 / 2) := by simp [plaqCentre, d02]
    rw [e] at h1 h2
    have a1 : (c : ℝ) < y 2 + 1 / 2 := lt_of_mul_lt_mul_left h1 hε.le
    have a2 : (y 2 : ℝ) + 1 / 2 < c + h := by
      have : ε * ((y 2 : ℝ) + 1 / 2) < ε * (c + h) := by rw [mul_add ε (c : ℝ), ← hr]; linarith
      exact lt_of_mul_lt_mul_left this hε.le
    have b1 : c < y 2 + 1 := by
      have : (c : ℝ) < y 2 + 1 := by linarith
      exact_mod_cast this
    have b2 : y 2 < c + h := by
      have : (y 2 : ℝ) < c + h := by linarith
      exact_mod_cast this
    have ht := tm_castSite (n := n) c y (by omega) (by omega)
    rw [if_neg (by decide)]
    omega
  · rw [RPl_up hn (c : ZMod n) (castSite n y) d12]
    set h := n / 2 with hh'
    have e : plaqCentre ε (y, d12) 2 = ε * ((y 2 : ℝ) + 1 / 2) := by simp [plaqCentre, d12]
    rw [e] at h1 h2
    have a1 : (c : ℝ) < y 2 + 1 / 2 := lt_of_mul_lt_mul_left h1 hε.le
    have a2 : (y 2 : ℝ) + 1 / 2 < c + h := by
      have : ε * ((y 2 : ℝ) + 1 / 2) < ε * (c + h) := by rw [mul_add ε (c : ℝ), ← hr]; linarith
      exact lt_of_mul_lt_mul_left this hε.le
    have b1 : c < y 2 + 1 := by
      have : (c : ℝ) < y 2 + 1 := by linarith
      exact_mod_cast this
    have b2 : y 2 < c + h := by
      have : (y 2 : ℝ) < c + h := by linarith
      exact_mod_cast this
    have ht := tm_castSite (n := n) c y (by omega) (by omega)
    rw [if_neg (by decide)]
    omega

end Observable

section Final

open HiggsIF

theorem torusIntegral_one_complex_D (n : ℕ) [NeZero n] (c : Coeffs) :
    HiggsIF.torusIntegral (ZMod n) c (fun _ => (1 : ℂ)) = ((torusZ (ZMod n) c : ℝ) : ℂ) := by
  unfold torusZ HiggsIF.torusIntegral
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ρt => ?_)
  simp only
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
  simp [Complex.real_smul]

theorem torusZ_nonneg_D (n : ℕ) [NeZero n] (hn : Even n) (c : Coeffs) : 0 ≤ torusZ (ZMod n) c := by
  obtain ⟨x, hx0, hx⟩ := torus_RP hn (0 : ZMod n) c (fun _ => (1 : ℂ)) measurable_const
    ⟨1, fun _ => by simp⟩ (fun _ _ _ => rfl)
  have e : HiggsIF.torusIntegral (ZMod n) c
      (fun ω => conj ((fun _ => (1 : ℂ)) (thC hn 0 ω.1)) * (fun _ => (1 : ℂ)) ω.1)
      = HiggsIF.torusIntegral (ZMod n) c (fun _ => (1 : ℂ)) := by simp
  rw [e, torusIntegral_one_complex_D] at hx
  have := Complex.ofReal_injective hx
  linarith

theorem torusExp_RP_D (n : ℕ) [NeZero n] (hn : Even n) (c : Coeffs) (ε : ℝ) (hε : 0 < ε) (k : ℤ)
    (a : Alg)
    (hslab : ∀ σ ∈ a.coeff.support, ∀ μ ν : Fin 3,
      tsupport (σ.1.1 μ ν) ⊆ {ξ : E3 | 0 < ξ 2 ∧ ξ 2 < ε * (n : ℝ) / 2}) :
    ∃ x : ℝ, 0 ≤ x ∧ torusExp (ZMod n) c
      (fun ω => iota ε (fun _ => 0) (tauA (ε * k) (ThetaA a * a)) (per n ω)) = (x : ℂ) := by
  set u := ε * k with hu
  set Gc : (Plaq (ZMod n) → ℝ) → ℂ := fun f => iota ε (fun _ => 0) (tauA u a) (per n (f, 0)) with hGc
  have hGexp : ∀ f, Gc f = ∑ σ ∈ a.coeff.support,
      a.coeff σ * expPhi ε (fun _ => 0) (transl (Pi.single 2 u) σ) (per n (f, 0)) := by
    intro f
    simp only [hGc, iota_tauA_expand_D, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hGm : Measurable Gc := by
    have e : Gc = fun f => ∑ σ ∈ a.coeff.support,
        a.coeff σ * expPhi ε (fun _ => 0) (transl (Pi.single 2 u) σ) (per n (f, 0)) := funext hGexp
    rw [e]
    exact Finset.measurable_sum _ fun σ _ => (measurable_expPhi_per_D hε _).const_mul _
  have hGb : ∃ C, ∀ f, ‖Gc f‖ ≤ C := ⟨∑ σ ∈ a.coeff.support, ‖a.coeff σ‖, fun f => by
    rw [hGexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul, norm_expPhi_D, mul_one]⟩
  have hGdep : ∀ f f' : Plaq (ZMod n) → ℝ, (∀ p, (RPl hn (k : ZMod n)).up p = true → f p = f' p) →
      Gc f = Gc f' := by
    intro f f' hff
    rw [hGexp, hGexp]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hP : Phi ε (fun _ => 0) (transl (Pi.single 2 u) σ) (per n (f, 0))
        = Phi ε (fun _ => 0) (transl (Pi.single 2 u) σ) (per n (f', 0)) := by
      simp only [Phi_zero_density_D]
      congr 1
      refine tsum_congr fun p => ?_
      by_cases h0 : (transl (Pi.single 2 u) σ).1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p) = 0
      · rw [h0, zero_mul, zero_mul]
      · congr 1
        show f (castSite n p.1, p.2) = f' (castSite n p.1, p.2)
        apply hff
        have hne : σ.1.1 p.2.1.1 p.2.1.2 (plaqCentre ε p - Pi.single 2 u) ≠ 0 := h0
        have hmem := hslab σ hσ p.2.1.1 p.2.1.2 (subset_tsupport _ (Function.mem_support.2 hne))
        simp only [Set.mem_setOf_eq, Pi.sub_apply, Pi.single_eq_same] at hmem
        exact up_of_centre hn hε k p (by rw [← hu]; linarith [hmem.1])
          (by rw [← hu]; linarith [hmem.2])
    simp only [expPhi, hP]
  have hfun : (fun ω : Cfg (ZMod n) => iota ε (fun _ => 0) (tauA u (ThetaA a * a)) (per n ω))
      = fun ω => conj (Gc (thC hn (k : ZMod n) ω.1)) * Gc ω.1 := by
    funext ω
    rw [tauA_mul_D, iota_mul_D hε, hu, iota_tauA_ThetaA_D hn, ← hu,
      iota_per_density_D ε (tauA u a) ω,
      iota_per_density_D ε (tauA u a) (thC hn (k : ZMod n) ω.1, ω.2)]
  obtain ⟨x, hx0, hx⟩ := torus_RP hn (k : ZMod n) c Gc hGm hGb hGdep
  refine ⟨(torusZ (ZMod n) c)⁻¹ * x, mul_nonneg (inv_nonneg.2 (torusZ_nonneg_D n hn c)) hx0, ?_⟩
  unfold torusExp
  rw [hfun, hx, Complex.real_smul]
  push_cast
  ring

end Final

theorem torusExp_reflectionPositive_D [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (j N n : ℕ) [NeZero n]
    (hj : Even j) (hn : Higgs3dCurv.Admissible j N n) (u : ℝ) (hu : u = 0 ∨ u = δ₀)
    (a : HiggsIF.Alg) (ha : a ∈ HiggsIF.Aplus)
    (hslab : ∀ σ ∈ a.coeff.support, ∀ μ ν : Fin 3,
      tsupport (σ.1.1 μ ν) ⊆ {ξ : HiggsIF.E3 | 0 < ξ 2 ∧ ξ 2 < HiggsIF.eps δ₀ N * (n : ℝ) / 2}) :
    ∃ x : ℝ, 0 ≤ x ∧
      HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ)
        (fun ω => fineObs δ₀ N (HiggsIF.tauA u (HiggsIF.ThetaA a * a)) (HiggsIF.per n ω)) = (x : ℂ) := by
  have hne : Even n := admissible_even j N n hj hn
  have hε := HiggsIF.eps_pos hδ N
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u = HiggsIF.eps δ₀ N * k := by
    rcases hu with h | h
    · exact ⟨0, by simp [h]⟩
    · refine ⟨5 ^ N, ?_⟩
      rw [h, HiggsIF.eps]
      push_cast
      field_simp
  rw [hk]
  exact torusExp_RP_D n hne (goalCoeffs δ₀ ℓ N δm hδ) _ hε k a hslab

end RPD

theorem torusExp_reflectionPositive [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (j N n : ℕ) [NeZero n]
    (hj : Even j) (hn : Higgs3dCurv.Admissible j N n) (u : ℝ) (hu : u = 0 ∨ u = δ₀)
    (a : HiggsIF.Alg) (ha : a ∈ HiggsIF.Aplus)
    (hslab : ∀ σ ∈ a.coeff.support, ∀ μ ν : Fin 3,
      tsupport (σ.1.1 μ ν) ⊆ {ξ : HiggsIF.E3 | 0 < ξ 2 ∧ ξ 2 < HiggsIF.eps δ₀ N * (n : ℝ) / 2}) :
    ∃ x : ℝ, 0 ≤ x ∧
      HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ)
        (fun ω => fineObs δ₀ N (HiggsIF.tauA u (HiggsIF.ThetaA a * a)) (HiggsIF.per n ω)) = (x : ℂ) :=
  RPD.torusExp_reflectionPositive_D δ₀ ℓ δm hδ j N n hj hn u hu a ha hslab

theorem coef_finite_A (σ : HiggsIF.T) {ε : ℝ} (hε : 0 < ε) :
    {p : HiggsIF.Plaq ℤ | σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) ≠ 0}.Finite := by
  have hσ := HiggsIF.T.isTestPair σ
  have hK : IsCompact (⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν)) :=
    isCompact_iUnion fun μ => isCompact_iUnion fun ν => (hσ.compact_f μ ν).isCompact
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := exists_nat_gt (R / ε + 1)
  refine ((Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-(M : ℤ)) M)
    fun _ => Set.finite_Icc _ _).prod (Set.finite_univ (α := HiggsIF.Dir2))).subset ?_
  intro p hp
  refine ⟨fun i _ => ?_, Set.mem_univ _⟩
  have hmem : HiggsIF.plaqCentre ε p ∈ ⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν) :=
    Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨_, subset_tsupport _ (Function.mem_support.2 hp)⟩⟩
  have hi : ‖HiggsIF.plaqCentre ε p i‖ ≤ R := (norm_le_pi_norm _ i).trans (hR _ hmem)
  rw [Real.norm_eq_abs] at hi
  simp only [HiggsIF.plaqCentre] at hi
  have hd : 0 ≤ (if i = p.2.1.1 ∨ i = p.2.1.2 then (1 : ℝ) / 2 else 0) ∧
      (if i = p.2.1.1 ∨ i = p.2.1.2 then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by
    split_ifs <;> norm_num
  generalize (if i = p.2.1.1 ∨ i = p.2.1.2 then (1 : ℝ) / 2 else 0) = d at hi hd
  rw [abs_mul, abs_of_pos hε] at hi
  have h1 : |(p.1 i : ℝ) + d| ≤ R / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h2 := abs_le.1 h1
  have hR0 : (R / ε + 1) < (M : ℝ) := hM
  constructor
  · have : (-(M : ℝ)) ≤ ((p.1 i : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  · have : ((p.1 i : ℤ) : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this

theorem Phi_eq_sum_A (σ : HiggsIF.T) {ε : ℝ} (hε : 0 < ε) (ω : HiggsIF.Cfg ℤ) :
    HiggsIF.Phi ε (fun _ => 0) σ ω
      = ε ^ (3 / 2 : ℝ) * ∑ p ∈ (coef_finite_A σ hε).toFinset,
          σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) * ω.1 p := by
  unfold HiggsIF.Phi
  rw [tsum_eq_sum (s := (coef_finite_A σ hε).toFinset)]
  · simp only [mul_zero, tsum_zero, add_zero]
  · intro p hp
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hp
    rw [hp, zero_mul]

theorem iota_apply_A (ε : ℝ) (gd : ℝ → ℝ) (b : HiggsIF.Alg) (ω : HiggsIF.Cfg ℤ) :
    HiggsIF.iota ε gd b ω = ∑ σ ∈ b.coeff.support, b.coeff σ * HiggsIF.expPhi ε gd σ ω := by
  unfold HiggsIF.iota Finsupp.sum
  rw [Finset.sum_apply]
  rfl

theorem isBBL_iota_A (b : HiggsIF.Alg) {ε : ℝ} (hε : 0 < ε) :
    HiggsIF.IsBBL (HiggsIF.iota ε (fun _ => 0) b) := by
  have hPhi : ∀ σ : HiggsIF.T, Measurable (HiggsIF.Phi ε (fun _ => 0) σ) := by
    intro σ
    have h : HiggsIF.Phi ε (fun _ => 0) σ = fun ω => ε ^ (3 / 2 : ℝ) *
        ∑ p ∈ (coef_finite_A σ hε).toFinset,
          σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) * ω.1 p :=
      funext (Phi_eq_sum_A σ hε)
    rw [h]
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun p _ => Measurable.const_mul ?_ _
    exact (measurable_pi_apply p).comp measurable_fst
  have hexp : ∀ σ : HiggsIF.T, Measurable (HiggsIF.expPhi ε (fun _ => 0) σ) := fun σ =>
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (hPhi σ)))
  refine ⟨?_, ?_, ?_⟩
  · have h : HiggsIF.iota ε (fun _ => 0) b = fun ω =>
        ∑ σ ∈ b.coeff.support, b.coeff σ * HiggsIF.expPhi ε (fun _ => 0) σ ω :=
      funext (iota_apply_A ε _ b)
    rw [h]
    exact Finset.measurable_sum _ fun σ _ => (hexp σ).const_mul _
  · refine ⟨∑ σ ∈ b.coeff.support, ‖b.coeff σ‖, fun ω => ?_⟩
    rw [iota_apply_A]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul]
    have h1 : ‖HiggsIF.expPhi ε (fun _ => 0) σ ω‖ = 1 := by
      unfold HiggsIF.expPhi
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [h1, mul_one]
  · refine ⟨b.coeff.support.biUnion fun σ => (coef_finite_A σ hε).toFinset, ∅,
      fun ω ω' h _ => ?_⟩
    rw [iota_apply_A, iota_apply_A]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hP : HiggsIF.Phi ε (fun _ => 0) σ ω = HiggsIF.Phi ε (fun _ => 0) σ ω' := by
      rw [Phi_eq_sum_A σ hε, Phi_eq_sum_A σ hε]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [h p (Finset.mem_biUnion.2 ⟨σ, hσ, hp⟩)]
    simp only [HiggsIF.expPhi, hP]

theorem supp_of_mem_Aplus_A {a : HiggsIF.Alg} (ha : a ∈ HiggsIF.Aplus) :
    ∀ σ ∈ a.coeff.support, HiggsIF.SupportedPos σ := by
  classical
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ, hτ, rfl⟩ := hx
    intro σ hσ
    have h1 : σ ∈ (Finsupp.single τ (1 : ℂ)).support := hσ
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h1
    rw [h1]; exact hτ
  | zero => intro σ hσ; simp at hσ
  | add x y _ _ hx hy =>
    intro σ hσ
    rw [AddMonoidAlgebra.coeff_add] at hσ
    rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
    exacts [hx σ h, hy σ h]
  | smul c x _ hx =>
    intro σ hσ
    rw [AddMonoidAlgebra.coeff_smul] at hσ
    exact hx σ (Finsupp.support_smul hσ)

theorem fineState_reflectionPositive [LamR] {D : PaperData} (P4 : PaperFour D)
    (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (hδb : δ₀ ≤ D.δbar) (hℓ : D.ℓmin δ₀ ≤ ℓ) (N : ℕ) (hN : D.N₀ δ₀ ℓ ≤ N)
    (u : ℝ) (hu : u = 0 ∨ u = δ₀) (a : HiggsIF.Alg) (ha : a ∈ HiggsIF.Aplus) :
    ∃ x : ℝ, 0 ≤ x ∧
      D.ω δ₀ ℓ N (fineObs δ₀ N (HiggsIF.tauA u (HiggsIF.ThetaA a * a))) = (x : ℂ) := by
  obtain ⟨-, -, hclus⟩ := P4.fineState δ₀ ℓ hδ hδb hℓ N hN
  obtain ⟨hjpos, hjeven⟩ := P4.regime.2.2 δ₀ hδ hδb
  have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
  have hBBL : HiggsIF.IsBBL (fineObs δ₀ N (HiggsIF.tauA u (HiggsIF.ThetaA a * a))) :=
    isBBL_iota_A _ hε

  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ σ ∈ a.coeff.support, ∀ μ ν : Fin 3,
      ∀ ξ ∈ tsupport (σ.1.1 μ ν), ξ 2 ≤ M := by
    have hK : IsCompact (⋃ σ ∈ a.coeff.support, ⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν)) :=
      a.coeff.support.isCompact_biUnion fun σ _ => isCompact_iUnion fun μ =>
        isCompact_iUnion fun ν => ((HiggsIF.T.isTestPair σ).compact_f μ ν).isCompact
    obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_apply 2).continuousOn
    refine ⟨M, fun σ hσ μ ν ξ hξ => hM ⟨ξ, ?_, rfl⟩⟩
    simp only [Set.mem_iUnion]
    exact ⟨σ, hσ, μ, ν, hξ⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * M / HiggsIF.eps δ₀ N)
  set z := D.ω δ₀ ℓ N (fineObs δ₀ N (HiggsIF.tauA u (HiggsIF.ThetaA a * a))) with hz
  have key : ∀ η : ℝ, 0 < η → |z.im| < η ∧ -η < z.re := by
    intro η hη
    obtain ⟨n, hn, hadm, hclose⟩ := hclus {fineObs δ₀ N (HiggsIF.tauA u (HiggsIF.ThetaA a * a))}
      (by simpa using hBBL) η hη n₀
    have : NeZero n := ⟨admissible_ne_zero _ _ _ hjpos hadm⟩
    have h1 := hclose (fineObs δ₀ N (HiggsIF.tauA u (HiggsIF.ThetaA a * a)))
      (Finset.mem_singleton_self _)
    have hslab : ∀ σ ∈ a.coeff.support, ∀ μ ν : Fin 3,
        tsupport (σ.1.1 μ ν) ⊆ {ξ : HiggsIF.E3 | 0 < ξ 2 ∧ ξ 2 < HiggsIF.eps δ₀ N * (n : ℝ) / 2} := by
      intro σ hσ μ ν ξ hξ
      refine ⟨(supp_of_mem_Aplus_A ha σ hσ).1 μ ν hξ, ?_⟩
      have hξM := hM σ hσ μ ν ξ hξ
      have hn' : 2 * M / HiggsIF.eps δ₀ N < (n : ℝ) :=
        lt_of_lt_of_le hn₀ (by exact_mod_cast hn)
      rw [div_lt_iff₀ hε] at hn'
      linarith
    obtain ⟨x, hx0, hx⟩ := torusExp_reflectionPositive δ₀ ℓ (D.δm δ₀ ℓ N n) hδ (D.j δ₀) N n
      hjeven hadm u hu a ha hslab
    rw [hx] at h1
    constructor
    · have h2 : |z.im| = |((x : ℂ) - z).im| := by
        simp [abs_neg]
      rw [h2]
      exact lt_of_le_of_lt (Complex.abs_im_le_norm _) h1
    · have h2 : ((x : ℂ) - z).re = x - z.re := by simp
      have h3 := lt_of_le_of_lt (Complex.re_le_norm _) h1
      rw [h2] at h3
      linarith
  have him : z.im = 0 := by
    by_contra h
    exact lt_irrefl _ (key |z.im| (abs_pos.2 h)).1
  have hre : 0 ≤ z.re := by
    by_contra h
    have h' := not_le.1 h
    have := (key (-z.re) (by linarith)).2
    linarith
  exact ⟨z.re, hre, Complex.ext (by simp) (by simp [him])⟩

theorem transl_add_A (v : HiggsIF.E3) (σ τ : HiggsIF.T) :
    HiggsIF.transl v (σ + τ) = HiggsIF.transl v σ + HiggsIF.transl v τ := Subtype.ext rfl

theorem transl_zero_A (v : HiggsIF.E3) : HiggsIF.transl v 0 = 0 := Subtype.ext rfl

theorem transl_neg_A (v : HiggsIF.E3) (σ : HiggsIF.T) :
    HiggsIF.transl v (-σ) = -HiggsIF.transl v σ := Subtype.ext rfl

theorem transl_transl_A (s s' : ℝ) (σ : HiggsIF.T) :
    HiggsIF.transl (Pi.single 2 s) (HiggsIF.transl (Pi.single 2 s') σ)
      = HiggsIF.transl (Pi.single 2 (s + s')) σ := by
  have h : ∀ ξ : HiggsIF.E3, ξ - (Pi.single 2 s : HiggsIF.E3) - Pi.single 2 s'
      = ξ - Pi.single 2 (s + s') := by
    intro ξ; rw [sub_sub, Pi.single_add]
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext μ ν ξ
    show σ.1.1 μ ν (ξ - Pi.single 2 s - Pi.single 2 s') = σ.1.1 μ ν (ξ - Pi.single 2 (s + s'))
    rw [h]
  · funext ξ
    show σ.1.2 (ξ - Pi.single 2 s - Pi.single 2 s') = σ.1.2 (ξ - Pi.single 2 (s + s'))
    rw [h]

theorem transl_single_zero_A (σ : HiggsIF.T) :
    HiggsIF.transl (Pi.single 2 (0 : ℝ)) σ = σ := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext μ ν ξ
    show σ.1.1 μ ν (ξ - Pi.single 2 (0 : ℝ)) = σ.1.1 μ ν ξ
    rw [Pi.single_zero, sub_zero]
  · funext ξ
    show σ.1.2 (ξ - Pi.single 2 (0 : ℝ)) = σ.1.2 ξ
    rw [Pi.single_zero, sub_zero]

theorem theta_zero_A : HiggsIF.theta 0 = 0 := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext μ ν ξ
    show HiggsIF.sgn3 μ * HiggsIF.sgn3 ν * (0 : ℝ) = 0
    ring
  · rfl

theorem refl3_sub_A (s : ℝ) (ξ : HiggsIF.E3) :
    HiggsIF.refl3 ξ - (Pi.single 2 s : HiggsIF.E3) = HiggsIF.refl3 (ξ - Pi.single 2 (-s)) := by
  funext i
  fin_cases i <;> simp [HiggsIF.refl3, HiggsIF.sgn3]; ring

theorem theta_transl_A (s : ℝ) (σ : HiggsIF.T) :
    HiggsIF.theta (HiggsIF.transl (Pi.single 2 s) σ)
      = HiggsIF.transl (Pi.single 2 (-s)) (HiggsIF.theta σ) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext μ ν ξ
    show HiggsIF.sgn3 μ * HiggsIF.sgn3 ν * σ.1.1 μ ν (HiggsIF.refl3 ξ - Pi.single 2 s)
      = HiggsIF.sgn3 μ * HiggsIF.sgn3 ν * σ.1.1 μ ν (HiggsIF.refl3 (ξ - Pi.single 2 (-s)))
    rw [refl3_sub_A]
  · funext ξ
    show σ.1.2 (HiggsIF.refl3 ξ - Pi.single 2 s) = σ.1.2 (HiggsIF.refl3 (ξ - Pi.single 2 (-s)))
    rw [refl3_sub_A]

theorem tauA_add_A (s : ℝ) (x y : HiggsIF.Alg) :
    HiggsIF.tauA s (x + y) = HiggsIF.tauA s x + HiggsIF.tauA s y :=
  AddMonoidAlgebra.mapDomain_add _ _ _

theorem tauA_zero'_A (s : ℝ) : HiggsIF.tauA s 0 = 0 :=
  AddMonoidAlgebra.mapDomain_zero _

theorem tauA_smul_A (s : ℝ) (c : ℂ) (x : HiggsIF.Alg) :
    HiggsIF.tauA s (c • x) = c • HiggsIF.tauA s x := by
  simp only [HiggsIF.tauA, HiggsIF.translA]
  simp

theorem tauA_mul_A (s : ℝ) (x y : HiggsIF.Alg) :
    HiggsIF.tauA s (x * y) = HiggsIF.tauA s x * HiggsIF.tauA s y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, tauA_zero'_A, zero_mul]
  | add x x' hx hx' => rw [add_mul, tauA_add_A, hx, hx', tauA_add_A, add_mul]
  | single σ r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, tauA_zero'_A, mul_zero]
    | add y y' hy hy' => rw [mul_add, tauA_add_A, hy, hy', tauA_add_A, mul_add]
    | single τ r' =>
      rw [AddMonoidAlgebra.single_mul_single, tauA_single_A, tauA_single_A, tauA_single_A,
        AddMonoidAlgebra.single_mul_single, transl_add_A]

theorem tauA_tauA_A (s s' : ℝ) (x : HiggsIF.Alg) :
    HiggsIF.tauA s (HiggsIF.tauA s' x) = HiggsIF.tauA (s + s') x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [tauA_zero'_A, tauA_zero'_A, tauA_zero'_A]
  | add x x' hx hx' => rw [tauA_add_A, tauA_add_A, hx, hx', tauA_add_A]
  | single σ r => rw [tauA_single_A, tauA_single_A, tauA_single_A, transl_transl_A]

theorem tauA_zero_A (x : HiggsIF.Alg) : HiggsIF.tauA 0 x = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [tauA_zero'_A]
  | add x x' hx hx' => rw [tauA_add_A, hx, hx']
  | single σ r => rw [tauA_single_A, transl_single_zero_A]

theorem tauA_one_A (s : ℝ) : HiggsIF.tauA s 1 = 1 := by
  rw [AddMonoidAlgebra.one_def, tauA_single_A, transl_zero_A]

theorem ThetaA_smul_A (c : ℂ) (x : HiggsIF.Alg) :
    HiggsIF.ThetaA (c • x) = star c • HiggsIF.ThetaA x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, ThetaA_zero_A, smul_zero]
  | add x x' hx hx' => rw [smul_add, ThetaA_add_A, hx, hx', ThetaA_add_A, smul_add]
  | single σ r =>
    rw [AddMonoidAlgebra.smul_single', ThetaA_single_A, ThetaA_single_A,
      AddMonoidAlgebra.smul_single', star_mul']

theorem ThetaA_one_A : HiggsIF.ThetaA 1 = 1 := by
  rw [AddMonoidAlgebra.one_def, ThetaA_single_A, theta_zero_A, neg_zero, star_one]

theorem ThetaA_sub_A (x y : HiggsIF.Alg) :
    HiggsIF.ThetaA (x - y) = HiggsIF.ThetaA x - HiggsIF.ThetaA y := by
  have h := ThetaA_add_A (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem ThetaA_tauA_A (s : ℝ) (x : HiggsIF.Alg) :
    HiggsIF.ThetaA (HiggsIF.tauA s x) = HiggsIF.tauA (-s) (HiggsIF.ThetaA x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [tauA_zero'_A, ThetaA_zero_A, tauA_zero'_A]
  | add x x' hx hx' => rw [tauA_add_A, ThetaA_add_A, hx, hx', ThetaA_add_A, tauA_add_A]
  | single σ r =>
    rw [tauA_single_A, ThetaA_single_A, ThetaA_single_A, tauA_single_A, theta_transl_A,
      transl_neg_A]

theorem supportedPos_transl_A {s : ℝ} (hs : 0 ≤ s) {σ : HiggsIF.T}
    (hσ : HiggsIF.SupportedPos σ) : HiggsIF.SupportedPos (HiggsIF.transl (Pi.single 2 s) σ) := by
  have hc : Continuous (fun ξ : HiggsIF.E3 => ξ - (Pi.single 2 s : HiggsIF.E3)) :=
    continuous_id.sub continuous_const
  refine ⟨fun μ ν => ?_, ?_⟩
  · intro ξ hξ
    have h2 := hσ.1 μ ν (tsupport_comp_subset_preimage (σ.1.1 μ ν) hc hξ)
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Pi.sub_apply, Pi.single_eq_same] at h2 ⊢
    linarith
  · intro ξ hξ
    have h2 := hσ.2 (tsupport_comp_subset_preimage σ.1.2 hc hξ)
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Pi.sub_apply, Pi.single_eq_same] at h2 ⊢
    linarith

theorem tauA_mem_Aplus_A {s : ℝ} (hs : 0 ≤ s) {x : HiggsIF.Alg} (hx : x ∈ HiggsIF.Aplus) :
    HiggsIF.tauA s x ∈ HiggsIF.Aplus := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, hσ, rfl⟩ := hx
    rw [HiggsIF.basisE, tauA_single_A]
    exact Submodule.subset_span ⟨_, supportedPos_transl_A hs hσ, rfl⟩
  | zero => rw [tauA_zero'_A]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [tauA_add_A]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [tauA_smul_A]; exact Submodule.smul_mem _ c hx

theorem one_mem_Aplus_A : (1 : HiggsIF.Alg) ∈ HiggsIF.Aplus := by
  have h0 : HiggsIF.SupportedPos 0 := by
    have hz : tsupport (0 : HiggsIF.E3 → ℝ) = ∅ := tsupport_zero
    refine ⟨fun μ ν => ?_, ?_⟩
    · show tsupport (0 : HiggsIF.E3 → ℝ) ⊆ _
      rw [hz]; exact Set.empty_subset _
    · show tsupport (0 : HiggsIF.E3 → ℝ) ⊆ _
      rw [hz]; exact Set.empty_subset _
  exact Submodule.subset_span ⟨0, h0, rfl⟩

def formA (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (x y : HiggsIF.Alg) : ℂ := E (HiggsIF.ThetaA x * y)

theorem formA_add_left_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (x x' y : HiggsIF.Alg) :
    formA E (x + x') y = formA E x y + formA E x' y := by
  simp only [formA, ThetaA_add_A, add_mul, map_add]

theorem formA_smul_left_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (c : ℂ) (x y : HiggsIF.Alg) :
    formA E (c • x) y = star c * formA E x y := by
  simp only [formA, ThetaA_smul_A, smul_mul_assoc, map_smul, smul_eq_mul]

theorem formA_add_right_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (x y y' : HiggsIF.Alg) :
    formA E x (y + y') = formA E x y + formA E x y' := by
  simp only [formA, mul_add, map_add]

theorem formA_smul_right_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (c : ℂ) (x y : HiggsIF.Alg) :
    formA E x (c • y) = c * formA E x y := by
  simp only [formA, mul_smul_comm, map_smul, smul_eq_mul]

theorem formA_herm_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ)
    (hpsd : ∀ a ∈ HiggsIF.Aplus, ∃ x : ℝ, 0 ≤ x ∧ E (HiggsIF.ThetaA a * a) = x)
    {x y : HiggsIF.Alg} (hx : x ∈ HiggsIF.Aplus) (hy : y ∈ HiggsIF.Aplus) :
    formA E y x = star (formA E x y) := by
  have hreal : ∀ z ∈ HiggsIF.Aplus, (formA E z z).im = 0 := by
    intro z hz
    obtain ⟨r, -, hr⟩ := hpsd z hz
    simp only [formA, hr, Complex.ofReal_im]
  have h1 := hreal (x + y) (Submodule.add_mem _ hx hy)
  have h2 := hreal (x + Complex.I • y) (Submodule.add_mem _ hx (Submodule.smul_mem _ _ hy))
  have hxx := hreal x hx
  have hyy := hreal y hy
  have hsI : star Complex.I = -Complex.I := Complex.conj_I
  have e1 : formA E (x + y) (x + y)
      = formA E x x + formA E x y + formA E y x + formA E y y := by
    rw [formA_add_left_A, formA_add_right_A, formA_add_right_A]; ring
  have e2 : formA E (x + Complex.I • y) (x + Complex.I • y)
      = formA E x x + Complex.I * formA E x y - Complex.I * formA E y x + formA E y y := by
    rw [formA_add_left_A, formA_add_right_A, formA_add_right_A, formA_smul_left_A,
      formA_smul_left_A, formA_smul_right_A, formA_smul_right_A, hsI]
    linear_combination (-(formA E y y)) * Complex.I_mul_I
  rw [e1] at h1
  rw [e2] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at h1 h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

theorem formA_cs_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ)
    (hpsd : ∀ a ∈ HiggsIF.Aplus, ∃ x : ℝ, 0 ≤ x ∧ E (HiggsIF.ThetaA a * a) = x)
    {x y : HiggsIF.Alg} (hx : x ∈ HiggsIF.Aplus) (hy : y ∈ HiggsIF.Aplus) :
    ‖formA E x y‖ ^ 2 ≤ (formA E x x).re * (formA E y y).re := by
  let core : PreInnerProductSpace.Core ℂ ↥HiggsIF.Aplus :=
    { inner := fun u v => formA E u.1 v.1
      conj_inner_symm := fun u v => by
        show (starRingEnd ℂ) (formA E v.1 u.1) = formA E u.1 v.1
        rw [formA_herm_A E hpsd u.2 v.2, starRingEnd_apply, star_star]
      re_inner_nonneg := fun u => by
        show 0 ≤ RCLike.re (formA E u.1 u.1)
        obtain ⟨r, hr0, hr⟩ := hpsd u.1 u.2
        simp only [formA, hr, RCLike.re_to_complex, Complex.ofReal_re]
        exact hr0
      add_left := fun u v w => formA_add_left_A E u.1 v.1 w.1
      smul_left := fun u v r => by
        show formA E (r • u.1) v.1 = (starRingEnd ℂ) r * formA E u.1 v.1
        rw [formA_smul_left_A, starRingEnd_apply] }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ ↥HiggsIF.Aplus _ _ _ core
    ⟨x, hx⟩ ⟨y, hy⟩
  change ‖formA E x y‖ * ‖formA E y x‖ ≤ RCLike.re (formA E x x) * RCLike.re (formA E y y) at h
  rw [formA_herm_A E hpsd hx hy, norm_star, RCLike.re_to_complex, RCLike.re_to_complex] at h
  rw [sq]; exact h

theorem logconvex_bound_A (G : ℕ → ℝ) (h0 : ∀ k, 0 ≤ G k)
    (hconv : ∀ k, G (k + 1) ^ 2 ≤ G k * G (k + 2)) (L : ℕ) (hL : 0 < L) (C : ℝ)
    (hbdd : ∀ q : ℕ, 0 < q → G (q * L) ≤ C) : ∀ k, G k ≤ G 0 := by
  have hmono : ∀ k, G (k + 1) ≤ G k := by
    intro k₀
    by_contra hlt
    have hlt' : G k₀ < G (k₀ + 1) := not_le.1 hlt
    have hpos0 : 0 < G k₀ := by
      rcases (h0 k₀).lt_or_eq with h | h
      · exact h
      · exfalso
        have hc := hconv k₀
        rw [← h, zero_mul] at hc
        have : G (k₀ + 1) = 0 := by nlinarith [h0 (k₀ + 1)]
        linarith
    set ρ := G (k₀ + 1) / G k₀ with hρ
    have hρ1 : 1 < ρ := by rw [hρ, lt_div_iff₀ hpos0]; linarith
    have key : ∀ n, 0 < G (k₀ + n) ∧ ρ * G (k₀ + n) ≤ G (k₀ + n + 1) := by
      intro n
      induction n with
      | zero => exact ⟨hpos0, by rw [hρ, add_zero, div_mul_cancel₀ _ hpos0.ne']⟩
      | succ n ih =>
        obtain ⟨hp, hr⟩ := ih
        have e1 : k₀ + (n + 1) = k₀ + n + 1 := by ring
        have e2 : k₀ + n + 1 + 1 = k₀ + n + 2 := by ring
        rw [e1, e2]
        have hp' : 0 < G (k₀ + n + 1) := by
          have : 0 < ρ * G (k₀ + n) := mul_pos (by linarith) hp
          linarith
        refine ⟨hp', ?_⟩
        have hc := hconv (k₀ + n)
        have : G (k₀ + n) * (ρ * G (k₀ + n + 1)) ≤ G (k₀ + n) * G (k₀ + n + 2) := by
          nlinarith
        exact le_of_mul_le_mul_left this hp
    have grow : ∀ n, ρ ^ n * G k₀ ≤ G (k₀ + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← add_assoc]
        have h1 := (key n).2
        have h2 : ρ ^ n * G k₀ * ρ ≤ G (k₀ + n) * ρ := mul_le_mul_of_nonneg_right ih (by linarith)
        nlinarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / G k₀) hρ1
    have hq : 0 < k₀ + n + 1 := by omega
    have hqL : k₀ + n ≤ (k₀ + n + 1) * L := by nlinarith
    obtain ⟨m, hm⟩ : ∃ m, (k₀ + n + 1) * L = k₀ + (n + m) :=
      ⟨(k₀ + n + 1) * L - k₀ - n, by omega⟩
    have h1 := hbdd _ hq
    rw [hm] at h1
    have h2 := grow (n + m)
    have h3 : ρ ^ n ≤ ρ ^ (n + m) := pow_le_pow_right₀ hρ1.le (by omega)
    have h4 : C < ρ ^ n * G k₀ := by rwa [div_lt_iff₀ hpos0] at hn
    have h5 : ρ ^ n * G k₀ ≤ ρ ^ (n + m) * G k₀ := mul_le_mul_of_nonneg_right h3 hpos0.le
    linarith
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact (hmono k).trans ih

theorem formA_shift_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (ε : ℝ)
    (hshift : ∀ (k : ℤ) (x : HiggsIF.Alg), E (HiggsIF.tauA (ε * k) x) = E x)
    (m m' : ℕ) (x y : HiggsIF.Alg) :
    formA E (HiggsIF.tauA (ε * m) x) (HiggsIF.tauA (ε * m') y)
      = formA E x (HiggsIF.tauA (ε * (m + m' : ℕ)) y) := by
  unfold formA
  have h1 : HiggsIF.tauA (ε * m') y
      = HiggsIF.tauA (-(ε * m)) (HiggsIF.tauA (ε * (m + m' : ℕ)) y) := by
    rw [tauA_tauA_A]; congr 1; push_cast; ring
  rw [ThetaA_tauA_A, h1, ← tauA_mul_A]
  have h2 := hshift (-(m : ℤ)) (HiggsIF.ThetaA x * HiggsIF.tauA (ε * (m + m' : ℕ)) y)
  rw [show ε * (((-(m : ℤ)) : ℤ) : ℝ) = -(ε * m) by push_cast; ring] at h2
  exact h2

theorem formA_vac_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (hone : E 1 = 1) (x y : HiggsIF.Alg) (α : ℂ)
    (T : ℝ) (hT : E (HiggsIF.tauA T y) = E y) :
    formA E (x - α • 1) (HiggsIF.tauA T (y - E y • 1))
      = E (HiggsIF.ThetaA x * HiggsIF.tauA T y) - E (HiggsIF.ThetaA x) * E y := by
  unfold formA
  have hτ : HiggsIF.tauA T (y - E y • 1) = HiggsIF.tauA T y - E y • 1 := by
    rw [sub_eq_add_neg, tauA_add_A, ← neg_smul, tauA_smul_A, tauA_one_A, neg_smul,
      ← sub_eq_add_neg]
  rw [hτ, ThetaA_sub_A, ThetaA_smul_A, ThetaA_one_A]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
    map_smul, smul_eq_mul, hone, hT]
  ring

theorem level_decay_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (ε μ : ℝ)
    (hpsd : ∀ a ∈ HiggsIF.Aplus, ∃ x : ℝ, 0 ≤ x ∧ E (HiggsIF.ThetaA a * a) = x)
    (hshift : ∀ (k : ℤ) (x : HiggsIF.Alg), E (HiggsIF.tauA (ε * k) x) = E x)
    (hone : E 1 = 1) (hε : 0 ≤ ε) (L : ℕ) (hL : 0 < L)
    (hclus : ∀ a ∈ HiggsIF.Aplus, ∃ K : ℝ, ∀ q : ℕ, 0 < q →
      ‖E (HiggsIF.ThetaA a * HiggsIF.tauA (ε * (2 * q * L : ℕ)) a)
        - E (HiggsIF.ThetaA a) * E (HiggsIF.tauA (ε * (2 * q * L : ℕ)) a)‖
        ≤ K * Real.exp (-μ * (ε * (2 * q * L : ℕ))))
    {a : HiggsIF.Alg} (ha : a ∈ HiggsIF.Aplus) (m : ℕ) :
    (formA E (HiggsIF.tauA (ε * m) (a - E a • 1)) (HiggsIF.tauA (ε * m) (a - E a • 1))).re
      ≤ (formA E (a - E a • 1) (a - E a • 1)).re * Real.exp (-(2 * μ * ε) * m) := by
  set a' := a - E a • 1 with ha'
  have ha'm : a' ∈ HiggsIF.Aplus :=
    Submodule.sub_mem _ ha (Submodule.smul_mem _ _ one_mem_Aplus_A)
  have hτm : ∀ m : ℕ, HiggsIF.tauA (ε * m) a' ∈ HiggsIF.Aplus := fun m =>
    tauA_mem_Aplus_A (mul_nonneg hε (Nat.cast_nonneg m)) ha'm
  set g : ℕ → ℝ := fun m => (formA E (HiggsIF.tauA (ε * m) a') (HiggsIF.tauA (ε * m) a')).re
    with hg
  have hreal : ∀ m : ℕ,
      formA E (HiggsIF.tauA (ε * m) a') (HiggsIF.tauA (ε * m) a') = (g m : ℂ) := by
    intro m
    obtain ⟨r, -, hr⟩ := hpsd _ (hτm m)
    simp only [hg, formA, hr, Complex.ofReal_re]
  have hg0 : ∀ m, 0 ≤ g m := by
    intro m
    obtain ⟨r, hr0, hr⟩ := hpsd _ (hτm m)
    simp only [hg, formA, hr, Complex.ofReal_re]
    exact hr0
  have hconv : ∀ m, g (m + 1) ^ 2 ≤ g m * g (m + 2) := by
    intro m
    have e1 : formA E (HiggsIF.tauA (ε * ((m + 1 : ℕ) : ℝ)) a') (HiggsIF.tauA (ε * ((m + 1 : ℕ) : ℝ)) a')
        = formA E (HiggsIF.tauA (ε * (m : ℝ)) a') (HiggsIF.tauA (ε * ((m + 2 : ℕ) : ℝ)) a') := by
      rw [formA_shift_A E ε hshift, formA_shift_A E ε hshift,
        show m + 1 + (m + 1) = m + (m + 2) by omega]
    have hcs := formA_cs_A E hpsd (hτm m) (hτm (m + 2))
    rw [← e1, hreal (m + 1), hreal m, hreal (m + 2)] at hcs
    simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, sq_abs] at hcs
    exact hcs
  set c := 2 * μ * ε with hc
  set G : ℕ → ℝ := fun m => g m * Real.exp (c * m) with hG
  have hG0 : ∀ m, 0 ≤ G m := fun m => mul_nonneg (hg0 m) (Real.exp_pos _).le
  have hGconv : ∀ m, G (m + 1) ^ 2 ≤ G m * G (m + 2) := by
    intro m
    simp only [hG]
    have he : Real.exp (c * ((m + 1 : ℕ) : ℝ)) ^ 2
        = Real.exp (c * (m : ℝ)) * Real.exp (c * ((m + 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; push_cast; ring
    calc (g (m + 1) * Real.exp (c * ((m + 1 : ℕ) : ℝ))) ^ 2
        = g (m + 1) ^ 2 * Real.exp (c * ((m + 1 : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ (g m * g (m + 2)) * Real.exp (c * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (hconv m) (sq_nonneg _)
      _ = g m * Real.exp (c * (m : ℝ)) * (g (m + 2) * Real.exp (c * ((m + 2 : ℕ) : ℝ))) := by
          rw [he]; ring
  obtain ⟨K, hK⟩ := hclus a ha
  have hGb : ∀ q : ℕ, 0 < q → G (q * L) ≤ K := by
    intro q hq
    have hT : E (HiggsIF.tauA (ε * ((2 * q * L : ℕ) : ℝ)) a) = E a := by
      have := hshift ((2 * q * L : ℕ) : ℤ) a
      rwa [Int.cast_natCast] at this
    have e1 : formA E (HiggsIF.tauA (ε * ((q * L : ℕ) : ℝ)) a') (HiggsIF.tauA (ε * ((q * L : ℕ) : ℝ)) a')
        = E (HiggsIF.ThetaA a * HiggsIF.tauA (ε * ((2 * q * L : ℕ) : ℝ)) a)
          - E (HiggsIF.ThetaA a) * E a := by
      rw [formA_shift_A E ε hshift, show q * L + q * L = 2 * q * L by ring]
      exact formA_vac_A E hone a a (E a) _ hT
    have h1 := hK q hq
    rw [hT] at h1
    have h2 : g (q * L) ≤ K * Real.exp (-μ * (ε * ((2 * q * L : ℕ) : ℝ))) := by
      have : g (q * L) = ‖formA E (HiggsIF.tauA (ε * ((q * L : ℕ) : ℝ)) a')
          (HiggsIF.tauA (ε * ((q * L : ℕ) : ℝ)) a')‖ := by
        rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
      rw [this, e1]; exact h1
    have h3 : Real.exp (-μ * (ε * ((2 * q * L : ℕ) : ℝ))) * Real.exp (c * ((q * L : ℕ) : ℝ)) = 1 := by
      rw [← Real.exp_add, hc]; push_cast
      rw [show -μ * (ε * (2 * (q : ℝ) * L)) + 2 * μ * ε * ((q : ℝ) * L) = 0 by ring, Real.exp_zero]
    show g (q * L) * Real.exp (c * ((q * L : ℕ) : ℝ)) ≤ K
    calc g (q * L) * Real.exp (c * ((q * L : ℕ) : ℝ))
        ≤ K * Real.exp (-μ * (ε * ((2 * q * L : ℕ) : ℝ))) * Real.exp (c * ((q * L : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = K := by rw [mul_assoc, h3, mul_one]
  have hdec := logconvex_bound_A G hG0 hGconv L hL K hGb m
  have hG0' : G 0 = (formA E a' a').re := by
    simp only [hG, hg, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, tauA_zero_A]
  rw [hG0'] at hdec
  have hdec' : g m * Real.exp (c * m) ≤ (formA E a' a').re := hdec
  have hexp : Real.exp (c * m) * Real.exp (-(2 * μ * ε) * m) = 1 := by
    rw [← Real.exp_add, hc, show 2 * μ * ε * (m : ℝ) + -(2 * μ * ε) * m = 0 by ring, Real.exp_zero]
  show g m ≤ _
  calc g m = g m * Real.exp (c * m) * Real.exp (-(2 * μ * ε) * m) := by
        rw [mul_assoc, hexp, mul_one]
    _ ≤ (formA E a' a').re * Real.exp (-(2 * μ * ε) * m) :=
        mul_le_mul_of_nonneg_right hdec' (Real.exp_pos _).le

theorem formA_vacsub_le_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ)
    (hpsd : ∀ a ∈ HiggsIF.Aplus, ∃ x : ℝ, 0 ≤ x ∧ E (HiggsIF.ThetaA a * a) = x)
    (hone : E 1 = 1) {a : HiggsIF.Alg} (ha : a ∈ HiggsIF.Aplus) :
    (formA E (a - E a • 1) (a - E a • 1)).re ≤ (E (HiggsIF.ThetaA a * a)).re := by
  have e1 : formA E (a - E a • 1) (a - E a • 1)
      = E (HiggsIF.ThetaA a * a) - E (HiggsIF.ThetaA a) * E a := by
    have h := formA_vac_A E hone a a (E a) 0 (by rw [tauA_zero_A])
    rwa [tauA_zero_A, tauA_zero_A] at h
  have e2 : E (HiggsIF.ThetaA a) = star (E a) := by
    have h := formA_herm_A E hpsd one_mem_Aplus_A ha
    simp only [formA, ThetaA_one_A, one_mul, mul_one] at h
    exact h
  rw [e1, e2, Complex.sub_re]
  have : 0 ≤ (star (E a) * E a).re := by
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_self_nonneg (E a).re, mul_self_nonneg (E a).im]
  linarith

theorem level_gap_A (E : HiggsIF.Alg →ₗ[ℂ] ℂ) (ε μ : ℝ)
    (hpsd : ∀ a ∈ HiggsIF.Aplus, ∃ x : ℝ, 0 ≤ x ∧ E (HiggsIF.ThetaA a * a) = x)
    (hshift : ∀ (k : ℤ) (x : HiggsIF.Alg), E (HiggsIF.tauA (ε * k) x) = E x)
    (hone : E 1 = 1) (hε : 0 ≤ ε) (L : ℕ) (hL : 0 < L)
    (hclus : ∀ a ∈ HiggsIF.Aplus, ∃ K : ℝ, ∀ q : ℕ, 0 < q →
      ‖E (HiggsIF.ThetaA a * HiggsIF.tauA (ε * (2 * q * L : ℕ)) a)
        - E (HiggsIF.ThetaA a) * E (HiggsIF.tauA (ε * (2 * q * L : ℕ)) a)‖
        ≤ K * Real.exp (-μ * (ε * (2 * q * L : ℕ))))
    {A B : HiggsIF.Alg} (hA : A ∈ HiggsIF.Aplus) (hB : B ∈ HiggsIF.Aplus) (k : ℕ) :
    ‖E (HiggsIF.ThetaA A * HiggsIF.tauA (ε * (2 * k : ℕ)) B) - E (HiggsIF.ThetaA A) * E B‖ ^ 2
      ≤ Real.exp (-2 * μ * (ε * (2 * k : ℕ))) * (E (HiggsIF.ThetaA A * A)).re
          * (E (HiggsIF.ThetaA B * B)).re := by
  have hdA := level_decay_A E ε μ hpsd hshift hone hε L hL hclus hA k
  have hdB := level_decay_A E ε μ hpsd hshift hone hε L hL hclus hB k
  have hA' : A - E A • 1 ∈ HiggsIF.Aplus :=
    Submodule.sub_mem _ hA (Submodule.smul_mem _ _ one_mem_Aplus_A)
  have hB' : B - E B • 1 ∈ HiggsIF.Aplus :=
    Submodule.sub_mem _ hB (Submodule.smul_mem _ _ one_mem_Aplus_A)
  have hk0 : 0 ≤ ε * (k : ℝ) := mul_nonneg hε (Nat.cast_nonneg k)
  have hT : E (HiggsIF.tauA (ε * ((2 * k : ℕ) : ℝ)) B) = E B := by
    have := hshift ((2 * k : ℕ) : ℤ) B
    rwa [Int.cast_natCast] at this
  have e1 : E (HiggsIF.ThetaA A * HiggsIF.tauA (ε * ((2 * k : ℕ) : ℝ)) B)
        - E (HiggsIF.ThetaA A) * E B
      = formA E (HiggsIF.tauA (ε * k) (A - E A • 1)) (HiggsIF.tauA (ε * k) (B - E B • 1)) := by
    rw [formA_shift_A E ε hshift, show k + k = 2 * k by ring]
    exact (formA_vac_A E hone A B (E A) _ hT).symm
  rw [e1]
  have hcs := formA_cs_A E hpsd (tauA_mem_Aplus_A hk0 hA') (tauA_mem_Aplus_A hk0 hB')
  have pos : ∀ z ∈ HiggsIF.Aplus, 0 ≤ (formA E z z).re := by
    intro z hz
    obtain ⟨r, hr0, hr⟩ := hpsd z hz
    simp only [formA, hr, Complex.ofReal_re]; exact hr0
  have hA0 := formA_vacsub_le_A E hpsd hone hA
  have hB0 := formA_vacsub_le_A E hpsd hone hB
  have pA := pos _ hA'
  have pB := pos _ hB'
  have pBk := pos _ (tauA_mem_Aplus_A hk0 hB')
  have hexp : Real.exp (-(2 * μ * ε) * k) * Real.exp (-(2 * μ * ε) * k)
      = Real.exp (-2 * μ * (ε * ((2 * k : ℕ) : ℝ))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc _ ≤ _ := hcs
    _ ≤ ((formA E (A - E A • 1) (A - E A • 1)).re * Real.exp (-(2 * μ * ε) * k))
          * ((formA E (B - E B • 1) (B - E B • 1)).re * Real.exp (-(2 * μ * ε) * k)) :=
        mul_le_mul hdA hdB pBk (mul_nonneg pA (Real.exp_pos _).le)
    _ = Real.exp (-2 * μ * (ε * ((2 * k : ℕ) : ℝ))) * (formA E (A - E A • 1) (A - E A • 1)).re
          * (formA E (B - E B • 1) (B - E B • 1)).re := by
        rw [← hexp]; ring
    _ ≤ _ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA0 (Real.exp_pos _).le) hB0 pB
        exact mul_nonneg (Real.exp_pos _).le (pA.trans hA0)

theorem iota_add_A (ε : ℝ) (gd : ℝ → ℝ) (x y : HiggsIF.Alg) :
    HiggsIF.iota ε gd (x + y) = HiggsIF.iota ε gd x + HiggsIF.iota ε gd y := by
  unfold HiggsIF.iota
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem iota_smul_A (ε : ℝ) (gd : ℝ → ℝ) (c : ℂ) (x : HiggsIF.Alg) :
    HiggsIF.iota ε gd (c • x) = c • HiggsIF.iota ε gd x := by
  unfold HiggsIF.iota
  rw [AddMonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index' (h := fun σ z => z • HiggsIF.expPhi ε gd σ) (fun _ => zero_smul _ _),
    Finsupp.smul_sum]
  exact Finsupp.sum_congr fun i _ => mul_smul _ _ _

theorem iota_single_A (ε : ℝ) (gd : ℝ → ℝ) (σ : HiggsIF.T) (r : ℂ) :
    HiggsIF.iota ε gd (AddMonoidAlgebra.single σ r) = r • HiggsIF.expPhi ε gd σ := by
  unfold HiggsIF.iota
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h := fun σ z => z • HiggsIF.expPhi ε gd σ) (zero_smul _ _)]

theorem iota_zero_A (ε : ℝ) (gd : ℝ → ℝ) : HiggsIF.iota ε gd 0 = 0 := by
  unfold HiggsIF.iota
  simp

theorem expPhi_zero_A (ε : ℝ) (gd : ℝ → ℝ) : HiggsIF.expPhi ε gd 0 = fun _ => 1 := by
  funext ω
  have h : HiggsIF.Phi ε gd 0 ω = 0 := by
    simp [HiggsIF.Phi]
  simp [HiggsIF.expPhi, h]

def levelE_A (ω : (HiggsIF.Cfg ℤ → ℂ) → ℂ) (ρ0 ε : ℝ) (hε : 0 < ε) (hω : HiggsIF.IsState ρ0 ω) :
    HiggsIF.Alg →ₗ[ℂ] ℂ where
  toFun x := ω (HiggsIF.iota ε (fun _ => 0) x)
  map_add' x y := by
    rw [iota_add_A, hω.map_add _ _ (isBBL_iota_A x hε) (isBBL_iota_A y hε)]
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [iota_smul_A, hω.map_smul _ _ (isBBL_iota_A x hε)]

theorem levelE_apply_A (ω : (HiggsIF.Cfg ℤ → ℂ) → ℂ) (ρ0 ε : ℝ) (hε : 0 < ε)
    (hω : HiggsIF.IsState ρ0 ω) (x : HiggsIF.Alg) :
    levelE_A ω ρ0 ε hε hω x = ω (HiggsIF.iota ε (fun _ => 0) x) := rfl

theorem levelE_one_A (ω : (HiggsIF.Cfg ℤ → ℂ) → ℂ) (ρ0 ε : ℝ) (hε : 0 < ε)
    (hω : HiggsIF.IsState ρ0 ω) : levelE_A ω ρ0 ε hε hω 1 = 1 := by
  rw [levelE_apply_A, AddMonoidAlgebra.one_def, iota_single_A, expPhi_zero_A, one_smul]
  exact hω.map_one

theorem levelE_basis_A (ω : (HiggsIF.Cfg ℤ → ℂ) → ℂ) (ρ0 ε : ℝ) (hε : 0 < ε)
    (hω : HiggsIF.IsState ρ0 ω) (σ : HiggsIF.T) :
    levelE_A ω ρ0 ε hε hω (HiggsIF.basisE σ) = ω (HiggsIF.expPhi ε (fun _ => 0) σ) := by
  rw [levelE_apply_A, HiggsIF.basisE, iota_single_A, one_smul]

def tShift_A (k : ℤ) : HiggsIF.LatSym ℤ := ⟨1, fun _ => 1, Pi.single 2 k⟩

theorem pull_tShift_fst_A (k : ℤ) (ω : HiggsIF.Cfg ℤ) (p : HiggsIF.Plaq ℤ) :
    (HiggsIF.pull (tShift_A k) ω).1 p = ω.1 (p.1 + Pi.single 2 k, p.2) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, h⟩⟩ := p
  have h' : μ < ν := h
  have hact : ∀ y : HiggsIF.Site ℤ,
      (⟨1, fun _ => 1, Pi.single 2 k⟩ : HiggsIF.LatSym ℤ).act y = y + Pi.single 2 k := by
    intro y; funext α; simp [HiggsIF.LatSym.act]; rfl
  simp [HiggsIF.pull, tShift_A, HiggsIF.LatSym.corner, HiggsIF.evalAnti, h']
  rw [hact]

theorem plaqCentre_shift_A (ε : ℝ) (k : ℤ) (p : HiggsIF.Plaq ℤ) :
    HiggsIF.plaqCentre ε (p.1 + Pi.single 2 k, p.2) - (Pi.single 2 (ε * k) : HiggsIF.E3)
      = HiggsIF.plaqCentre ε p := by
  funext i
  simp only [HiggsIF.plaqCentre, Pi.sub_apply, Pi.add_apply]
  fin_cases i <;> simp [Pi.single_apply] <;> ring

theorem Phi_pull_tShift_A (σ : HiggsIF.T) (ε : ℝ) (k : ℤ) (ω : HiggsIF.Cfg ℤ) :
    HiggsIF.Phi ε (fun _ => 0) σ (HiggsIF.pull (tShift_A k) ω)
      = HiggsIF.Phi ε (fun _ => 0) (HiggsIF.transl (Pi.single 2 (ε * k)) σ) ω := by
  unfold HiggsIF.Phi
  simp only [mul_zero, tsum_zero, add_zero]
  congr 1
  let e : HiggsIF.Plaq ℤ ≃ HiggsIF.Plaq ℤ :=
    (Equiv.addRight (Pi.single 2 k : HiggsIF.Site ℤ)).prodCongr (Equiv.refl _)
  refine Eq.trans ?_ (e.tsum_eq _)
  congr 1
  funext p
  rw [pull_tShift_fst_A]
  show σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) * ω.1 (p.1 + Pi.single 2 k, p.2)
    = σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε (p.1 + Pi.single 2 k, p.2)
        - Pi.single 2 (ε * k)) * ω.1 (p.1 + Pi.single 2 k, p.2)
  rw [plaqCentre_shift_A]

theorem iota_tauA_A (ε : ℝ) (k : ℤ) (x : HiggsIF.Alg) :
    HiggsIF.iota ε (fun _ => 0) (HiggsIF.tauA (ε * k) x)
      = HiggsIF.iota ε (fun _ => 0) x ∘ HiggsIF.pull (tShift_A k) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [tauA_zero'_A, iota_zero_A]; rfl
  | add x y hx hy => rw [tauA_add_A, iota_add_A, iota_add_A, hx, hy]; rfl
  | single σ r =>
    rw [tauA_single_A, iota_single_A, iota_single_A]
    funext ω
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, HiggsIF.expPhi, Phi_pull_tShift_A]

theorem levelE_shift_A (ω : (HiggsIF.Cfg ℤ → ℂ) → ℂ) (ρ0 ε : ℝ) (hε : 0 < ε)
    (hω : HiggsIF.IsState ρ0 ω) (hinv : HiggsIF.LatticeInvariant ω) (k : ℤ) (x : HiggsIF.Alg) :
    levelE_A ω ρ0 ε hε hω (HiggsIF.tauA (ε * k) x) = levelE_A ω ρ0 ε hε hω x := by
  rw [levelE_apply_A, levelE_apply_A, iota_tauA_A]
  exact hinv (tShift_A k) _ (isBBL_iota_A x hε)

theorem level_gap_goal_A [LamR] {D : PaperData} (P4 : PaperFour D) (δ₀ ℓ : ℝ) (hδ : 0 < δ₀)
    (hδb : δ₀ ≤ D.δbar) (hℓ : D.ℓmin δ₀ ≤ ℓ) (hFC : FineClustering D δ₀ ℓ) (N : ℕ)
    (hN : D.N₀ δ₀ ℓ ≤ N) (a b : Higgs3dCurv.Elt) (ha : a.IsPos) (hb : b.IsPos) (k : ℕ) :
    ‖Higgs3dCurv.SformShift (D.Zlev δ₀ ℓ N) (HiggsIF.eps δ₀ N * ((2 * k : ℕ) : ℝ)) a b
        - Higgs3dCurv.Sbar (D.Zlev δ₀ ℓ N) a * Higgs3dCurv.Sval (D.Zlev δ₀ ℓ N) b‖ ^ 2
      ≤ Real.exp (-2 * (D.m δ₀ ℓ / δ₀) * (HiggsIF.eps δ₀ N * ((2 * k : ℕ) : ℝ)))
        * (Higgs3dCurv.Sform (D.Zlev δ₀ ℓ N) a a).re
        * (Higgs3dCurv.Sform (D.Zlev δ₀ ℓ N) b b).re := by
  obtain ⟨hstate, hinv, -⟩ := P4.fineState δ₀ ℓ hδ hδb hℓ N hN
  obtain ⟨hjpos, hjeven⟩ := P4.regime.2.2 δ₀ hδ hδb
  obtain ⟨j', hj'⟩ := hjeven
  have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
  set ε := HiggsIF.eps δ₀ N with hεdef
  set E := levelE_A (D.ω δ₀ ℓ N) (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) ε hε hstate with hE
  have hS : ∀ (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f),
      E (HiggsIF.basisE (toPair f hf)) = D.Zlev δ₀ ℓ N f := by
    intro f hf
    rw [hE, levelE_basis_A]
    simp only [PaperData.Zlev, toPairD_of_isTest f hf]
    rfl
  have ha' : ∀ i, Higgs3dCurv.IsTest (a.f i) := fun i => (ha i).1
  have hb' : ∀ i, Higgs3dCurv.IsTest (b.f i) := fun i => (hb i).1
  obtain ⟨-, h2, h3, h4⟩ := Sform_eq (D.Zlev δ₀ ℓ N) E hS a b ha' hb' (ε * ((2 * k : ℕ) : ℝ))
  obtain ⟨h5, -, -, -⟩ := Sform_eq (D.Zlev δ₀ ℓ N) E hS a a ha' ha' 0
  obtain ⟨h6, -, -, -⟩ := Sform_eq (D.Zlev δ₀ ℓ N) E hS b b hb' hb' 0
  rw [h2, h3, h4, h5, h6]
  have hpsd : ∀ x ∈ HiggsIF.Aplus, ∃ r : ℝ, 0 ≤ r ∧ E (HiggsIF.ThetaA x * x) = r := by
    intro x hx
    obtain ⟨r, hr0, hr⟩ :=
      fineState_reflectionPositive P4 δ₀ ℓ hδ hδb hℓ N hN 0 (Or.inl rfl) x hx
    refine ⟨r, hr0, ?_⟩
    rw [tauA_zero_A] at hr
    exact hr
  have hshift : ∀ (k : ℤ) (x : HiggsIF.Alg), E (HiggsIF.tauA (ε * k) x) = E x :=
    levelE_shift_A _ _ ε hε hstate hinv
  have hone : E 1 = 1 := levelE_one_A _ _ ε hε hstate
  have hj'pos : 0 < j' := by omega
  have hL : 0 < j' * 5 ^ N := Nat.mul_pos hj'pos (by positivity)
  have hclus : ∀ x ∈ HiggsIF.Aplus, ∃ K : ℝ, ∀ q : ℕ, 0 < q →
      ‖E (HiggsIF.ThetaA x * HiggsIF.tauA (ε * ((2 * q * (j' * 5 ^ N) : ℕ) : ℝ)) x)
        - E (HiggsIF.ThetaA x) * E (HiggsIF.tauA (ε * ((2 * q * (j' * 5 ^ N) : ℕ) : ℝ)) x)‖
        ≤ K * Real.exp (-(D.m δ₀ ℓ / δ₀) * (ε * ((2 * q * (j' * 5 ^ N) : ℕ) : ℝ))) := by
    intro x hx
    obtain ⟨K, -, hK⟩ := hFC.2 N hN x hx
    refine ⟨K * Real.exp (D.m δ₀ ℓ), fun q hq => ?_⟩
    have hT : ε * ((2 * q * (j' * 5 ^ N) : ℕ) : ℝ) = sepTime D δ₀ q := by
      rw [hεdef, sepTime, hj', HiggsIF.eps]
      push_cast
      field_simp
      ring
    rw [hT]
    have h7 := hK q hq
    have h8 : K * Real.exp (-(D.m δ₀ ℓ / δ₀) * (sepTime D δ₀ q - δ₀))
        = K * Real.exp (D.m δ₀ ℓ) * Real.exp (-(D.m δ₀ ℓ / δ₀) * sepTime D δ₀ q) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    rw [h8] at h7
    exact h7
  exact level_gap_A E ε (D.m δ₀ ℓ / δ₀) hpsd hshift hone hε.le (j' * 5 ^ N) hL hclus
    (eltToAlg_mem_Aplus a ha) (eltToAlg_mem_Aplus b hb) k

theorem grid_eq_A (δ₀ : ℝ) {M N : ℕ} (hMN : M ≤ N) (k : ℕ) :
    HiggsIF.eps δ₀ M * ((2 * k : ℕ) : ℝ)
      = HiggsIF.eps δ₀ N * ((2 * (k * 5 ^ (N - M)) : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  simp only [HiggsIF.eps, Nat.add_sub_cancel_left, pow_add]
  push_cast
  field_simp

theorem tendsto_sums_A (Zs : ℕ → Higgs3dCurv.Source → ℂ) (Z : Higgs3dCurv.Source → ℂ)
    (hZ : ∀ f, Higgs3dCurv.IsTest f → Tendsto (fun n => Zs n f) atTop (𝓝 (Z f)))
    (a b : Higgs3dCurv.Elt) (ha : ∀ i, Higgs3dCurv.IsTest (a.f i))
    (hb : ∀ j, Higgs3dCurv.IsTest (b.f j)) (t : ℝ) :
    Tendsto (fun n => Higgs3dCurv.SformShift (Zs n) t a b) atTop
        (𝓝 (Higgs3dCurv.SformShift Z t a b)) ∧
    Tendsto (fun n => Higgs3dCurv.Sbar (Zs n) a) atTop (𝓝 (Higgs3dCurv.Sbar Z a)) ∧
    Tendsto (fun n => Higgs3dCurv.Sval (Zs n) b) atTop (𝓝 (Higgs3dCurv.Sval Z b)) ∧
    Tendsto (fun n => Higgs3dCurv.Sform (Zs n) a a) atTop (𝓝 (Higgs3dCurv.Sform Z a a)) ∧
    Tendsto (fun n => Higgs3dCurv.Sform (Zs n) b b) atTop (𝓝 (Higgs3dCurv.Sform Z b b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Higgs3dCurv.SformShift]
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (hZ _ (isTest_sub_A (isTest_shift_A t (hb j)) (isTest_theta_A (ha i)))).const_mul _
  · simp only [Higgs3dCurv.Sbar]
    exact tendsto_finset_sum _ fun i _ =>
      (hZ _ (isTest_neg_A (isTest_theta_A (ha i)))).const_mul _
  · simp only [Higgs3dCurv.Sval]
    exact tendsto_finset_sum _ fun j _ => (hZ _ (hb j)).const_mul _
  · simp only [Higgs3dCurv.Sform]
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (hZ _ (isTest_sub_A (ha j) (isTest_theta_A (ha i)))).const_mul _
  · simp only [Higgs3dCurv.Sform]
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (hZ _ (isTest_sub_A (hb j) (isTest_theta_A (hb i)))).const_mul _

theorem continuousOn_SformShift_A (Z : Higgs3dCurv.Source → ℂ)
    (hTC : Higgs3dCurv.TimeContinuous Z) (a b : Higgs3dCurv.Elt) (ha : a.IsPos)
    (hb : b.IsPos) :
    ContinuousOn (fun t => Higgs3dCurv.SformShift Z t a b) (Set.Ici 0) := by
  simp only [Higgs3dCurv.SformShift]
  exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    continuousOn_const.mul (hTC (a.f i) (b.f j) (ha i).1 (hb j).1 (ha i).2 (hb j).2)

theorem gap_of_fineClustering [LamR] (H : HiggsIF.Interface) {D : PaperData} (P4 : PaperFour D)
    (hc : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → FineClustering D δ₀ ℓ) :
    ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ →
      0 < D.m δ₀ ℓ ∧ ∀ Z : Higgs3dCurv.Source → ℂ, Higgs3dCurv.IsContinuumLimit (D.Zlev δ₀ ℓ) Z →
        Higgs3dCurv.Gap (D.m δ₀ ℓ / δ₀) Z := by
  intro δ₀ ℓ hδ hδb hℓ
  have hFC := hc δ₀ ℓ hδ hδb hℓ
  refine ⟨hFC.1, fun Z hZ => ?_⟩
  obtain ⟨Nk, hNk, hlim, -, hTC⟩ := hZ
  intro a b ha hb t ht
  have ha' : ∀ i, Higgs3dCurv.IsTest (a.f i) := fun i => (ha i).1
  have hb' : ∀ i, Higgs3dCurv.IsTest (b.f i) := fun i => (hb i).1

  have hgrid : ∀ M k : ℕ,
      ‖Higgs3dCurv.SformShift Z (HiggsIF.eps δ₀ M * ((2 * k : ℕ) : ℝ)) a b
          - Higgs3dCurv.Sbar Z a * Higgs3dCurv.Sval Z b‖ ^ 2
        ≤ Real.exp (-2 * (D.m δ₀ ℓ / δ₀) * (HiggsIF.eps δ₀ M * ((2 * k : ℕ) : ℝ)))
          * (Higgs3dCurv.Sform Z a a).re * (Higgs3dCurv.Sform Z b b).re := by
    intro M k
    have hev : ∀ᶠ n in atTop,
        ‖Higgs3dCurv.SformShift (D.Zlev δ₀ ℓ (Nk n)) (HiggsIF.eps δ₀ M * ((2 * k : ℕ) : ℝ)) a b
            - Higgs3dCurv.Sbar (D.Zlev δ₀ ℓ (Nk n)) a * Higgs3dCurv.Sval (D.Zlev δ₀ ℓ (Nk n)) b‖ ^ 2
          ≤ Real.exp (-2 * (D.m δ₀ ℓ / δ₀) * (HiggsIF.eps δ₀ M * ((2 * k : ℕ) : ℝ)))
            * (Higgs3dCurv.Sform (D.Zlev δ₀ ℓ (Nk n)) a a).re
            * (Higgs3dCurv.Sform (D.Zlev δ₀ ℓ (Nk n)) b b).re := by
      filter_upwards [hNk.tendsto_atTop.eventually_ge_atTop (max M (D.N₀ δ₀ ℓ))] with n hn
      have hNM : M ≤ Nk n := le_of_max_le_left hn
      have hN0 : D.N₀ δ₀ ℓ ≤ Nk n := le_of_max_le_right hn
      rw [grid_eq_A δ₀ hNM k]
      exact level_gap_goal_A P4 δ₀ ℓ hδ hδb hℓ hFC (Nk n) hN0 a b ha hb _
    obtain ⟨t1, t2, t3, t4, t5⟩ := tendsto_sums_A (fun n => D.Zlev δ₀ ℓ (Nk n)) Z hlim a b ha' hb'
      (HiggsIF.eps δ₀ M * ((2 * k : ℕ) : ℝ))
    refine le_of_tendsto_of_tendsto ?_ ?_ hev
    · exact ((t1.sub (t2.mul t3)).norm).pow 2
    · exact (tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp t4)).mul
        ((Complex.continuous_re.tendsto _).comp t5)

  have hepos : ∀ M, 0 < HiggsIF.eps δ₀ M := HiggsIF.eps_pos hδ
  have he : Tendsto (fun M : ℕ => HiggsIF.eps δ₀ M) atTop (𝓝 0) := by
    simp only [HiggsIF.eps]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  set kM : ℕ → ℕ := fun M => ⌊t / (2 * HiggsIF.eps δ₀ M)⌋₊ with hkM
  set tM : ℕ → ℝ := fun M => HiggsIF.eps δ₀ M * ((2 * kM M : ℕ) : ℝ) with htM
  have htM_le : ∀ M, tM M ≤ t := by
    intro M
    have hp := hepos M
    have h1 := Nat.floor_le (div_nonneg ht (by positivity : (0 : ℝ) ≤ 2 * HiggsIF.eps δ₀ M))
    rw [le_div_iff₀ (by positivity)] at h1
    simp only [htM, hkM]
    push_cast
    linarith
  have htM_ge : ∀ M, t - 2 * HiggsIF.eps δ₀ M ≤ tM M := by
    intro M
    have hp := hepos M
    have h1 := Nat.lt_floor_add_one (t / (2 * HiggsIF.eps δ₀ M))
    rw [div_lt_iff₀ (by positivity)] at h1
    simp only [htM, hkM]
    push_cast
    nlinarith
  have htM0 : ∀ M, 0 ≤ tM M := fun M => mul_nonneg (hepos M).le (Nat.cast_nonneg _)
  have htend0 : Tendsto tM atTop (𝓝 t) := by
    have hlow : Tendsto (fun M => t - 2 * HiggsIF.eps δ₀ M) atTop (𝓝 t) := by
      have h2 := tendsto_const_nhds (x := t) |>.sub (he.const_mul 2)
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds htM_ge htM_le
  have htend : Tendsto tM atTop (𝓝[Set.Ici 0] t) :=
    tendsto_nhdsWithin_iff.2 ⟨htend0, Eventually.of_forall htM0⟩
  have hcont := continuousOn_SformShift_A Z hTC a b ha hb
  have hL : Tendsto (fun M => ‖Higgs3dCurv.SformShift Z (tM M) a b
      - Higgs3dCurv.Sbar Z a * Higgs3dCurv.Sval Z b‖ ^ 2) atTop
      (𝓝 (‖Higgs3dCurv.SformShift Z t a b - Higgs3dCurv.Sbar Z a * Higgs3dCurv.Sval Z b‖ ^ 2)) := by
    have h1 : Tendsto (fun M => Higgs3dCurv.SformShift Z (tM M) a b) atTop
        (𝓝 (Higgs3dCurv.SformShift Z t a b)) :=
      ((hcont t (Set.mem_Ici.2 ht)).tendsto).comp htend
    exact ((h1.sub tendsto_const_nhds).norm).pow 2
  have hR : Tendsto (fun M => Real.exp (-2 * (D.m δ₀ ℓ / δ₀) * tM M)
      * (Higgs3dCurv.Sform Z a a).re * (Higgs3dCurv.Sform Z b b).re) atTop
      (𝓝 (Real.exp (-2 * (D.m δ₀ ℓ / δ₀) * t)
        * (Higgs3dCurv.Sform Z a a).re * (Higgs3dCurv.Sform Z b b).re)) :=
    (((Real.continuous_exp.tendsto _).comp (htend0.const_mul (-2 * (D.m δ₀ ℓ / δ₀)))).mul_const
      _).mul_const _
  exact le_of_tendsto_of_tendsto' hL hR (fun M => hgrid M (kM M))

structure MassGapPaper' [LamR] (D : PaperData) : Prop where
  regime : 0 < D.δbar ∧ D.δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → 0 < D.j δ₀ ∧ Even (D.j δ₀)
  counterterm : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ →
    ∀ N n : ℕ, |D.δm δ₀ ℓ N n| ≤ D.C δ₀ ℓ / 5 ^ N
  fineState : ∀ (δ₀ ℓ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → ∀ N : ℕ, D.N₀ δ₀ ℓ ≤ N →
    HiggsIF.IsState (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) (D.ω δ₀ ℓ N) ∧
    HiggsIF.LatticeInvariant (D.ω δ₀ ℓ N) ∧
    IsClusterOfTorusMeans δ₀ ℓ hδ (D.δm δ₀ ℓ) (D.j δ₀) N (D.ω δ₀ ℓ N)
  reflectionPositive : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ →
    ∀ Z : Higgs3dCurv.Source → ℂ, Higgs3dCurv.IsContinuumLimit (D.Zlev δ₀ ℓ) Z →
      Higgs3dCurv.ReflectionPositive Z

  fineClustering : ∀ δ₀ ℓ : ℝ, 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → FineClustering D δ₀ ℓ

theorem MassGapPaper'.four [LamR] {D : PaperData} (P : MassGapPaper' D) : PaperFour D :=
  ⟨P.regime, P.counterterm, P.fineState, P.reflectionPositive⟩

theorem MassGapPaper'.toMassGapPaper [LamR] (H : HiggsIF.Interface) {D : PaperData} (P : MassGapPaper' D) :
    MassGapPaper D :=
  ⟨P.regime, P.counterterm, P.fineState, P.reflectionPositive,
    gap_of_fineClustering H P.four P.fineClustering⟩

theorem higgs3d_gap_of_interface_and_paper' [LamR] (H : HiggsIF.Interface) {D : PaperData}
    (P : MassGapPaper' D) : Higgs3dCurv.GapStatement :=
  higgs3d_gap_of_interface_and_paper H (P.toMassGapPaper H)

end HiggsBridge

namespace NewLeanTop

open HiggsIF HiggsBridge

theorem measurable_per_E (n : ℕ) : Measurable (per n) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.mpr fun p =>
      (measurable_pi_apply (castSite n p.1, p.2)).comp measurable_fst
  · exact measurable_pi_iff.mpr fun x => (measurable_pi_apply (castSite n x)).comp measurable_snd

def tmE [LamR] (δ₀ ℓ : ℝ) (N n : ℕ) (δm : ℝ) (F : Cfg ℤ → ℂ) : ℂ :=
  if h : 0 < δ₀ ∧ n ≠ 0 then
    haveI : NeZero n := ⟨h.2⟩
    torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm h.1) (fun ω => F (per n ω))
  else 0

theorem tmE_eq [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] (δm : ℝ) (F : Cfg ℤ → ℂ) :
    tmE δ₀ ℓ N n δm F = torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ) (fun ω => F (per n ω)) := by
  unfold tmE
  rw [dif_pos ⟨hδ, NeZero.ne n⟩]

def sideE (j N k : ℕ) : ℕ := (k + 1) * j * 5 ^ N

theorem sideE_adm (j N k : ℕ) : Higgs3dCurv.Admissible j N (sideE j N k) :=
  ⟨k + 1, Nat.succ_pos k, rfl⟩

theorem sideE_ne_zero (j N k : ℕ) (hj : 0 < j) : sideE j N k ≠ 0 := by
  unfold sideE; positivity

theorem le_sideE (j N k : ℕ) (hj : 0 < j) : k ≤ sideE j N k := by
  unfold sideE
  have h5 : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have hj1 : 1 ≤ j := hj
  calc k ≤ (k + 1) * 1 * 1 := by omega
    _ ≤ (k + 1) * j * 5 ^ N := by gcongr

abbrev UE : Filter ℕ := ↑(Filter.hyperfilter ℕ)

def seqE [LamR] (δ₀ ℓ : ℝ) (j N : ℕ) (δm : ℕ → ℕ → ℝ) (F : Cfg ℤ → ℂ) (k : ℕ) : ℂ :=
  tmE δ₀ ℓ N (sideE j N k) (δm N (sideE j N k)) F

def fsE [LamR] (δ₀ ℓ : ℝ) (j N : ℕ) (δm : ℕ → ℕ → ℝ) (F : Cfg ℤ → ℂ) : ℂ :=
  limUnder UE (seqE δ₀ ℓ j N δm F)

theorem seqE_eq [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j N : ℕ) (hj : 0 < j) (δm : ℕ → ℕ → ℝ)
    (F : Cfg ℤ → ℂ) (k : ℕ) :
    have : NeZero (sideE j N k) := ⟨sideE_ne_zero j N k hj⟩
    seqE δ₀ ℓ j N δm F k = torusExp (ZMod (sideE j N k))
      (goalCoeffs δ₀ ℓ N (δm N (sideE j N k)) hδ) (fun ω => F (per (sideE j N k) ω)) := by
  have : NeZero (sideE j N k) := ⟨sideE_ne_zero j N k hj⟩
  exact tmE_eq δ₀ ℓ hδ N _ _ F

theorem seqE_bound [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j N : ℕ) (hj : 0 < j) (δm : ℕ → ℕ → ℝ)
    (F : Cfg ℤ → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ ω, ‖F ω‖ ≤ C) (k : ℕ) :
    ‖seqE δ₀ ℓ j N δm F k‖ ≤ C := by
  have : NeZero (sideE j N k) := ⟨sideE_ne_zero j N k hj⟩
  rw [seqE_eq δ₀ ℓ hδ j N hj]
  exact TorusLib.torusExp_norm_le _ _ _ C (hF.comp (measurable_per_E _)) (fun ω => hC _)

theorem fsE_tendsto [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j N : ℕ) (hj : 0 < j) (δm : ℕ → ℕ → ℝ)
    (F : Cfg ℤ → ℂ) (hF : Measurable F) (hb : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C) :
    Tendsto (seqE δ₀ ℓ j N δm F) UE (𝓝 (fsE δ₀ ℓ j N δm F)) := by
  obtain ⟨C, hC⟩ := hb
  have hK : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall 0 C
  have hmem : ↑(Ultrafilter.map (seqE δ₀ ℓ j N δm F) (Filter.hyperfilter ℕ))
      ≤ 𝓟 (Metric.closedBall (0 : ℂ) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun k => by
      simpa using seqE_bound δ₀ ℓ hδ j N hj δm F hF C hC k
  obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds _ hmem
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem fsE_cluster [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j N : ℕ) (hj : 0 < j) (δm : ℕ → ℕ → ℝ) :
    IsClusterOfTorusMeans δ₀ ℓ hδ δm j N (fsE δ₀ ℓ j N δm) := by
  intro s hs η hη n₀
  have hev : ∀ᶠ k in UE, n₀ ≤ k ∧
      ∀ F ∈ s, ‖seqE δ₀ ℓ j N δm F k - fsE δ₀ ℓ j N δm F‖ < η := by
    refine Filter.Eventually.and ?_ ?_
    · have h1 : ∀ᶠ k in (Filter.cofinite : Filter ℕ), n₀ ≤ k := by
        rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop n₀
      exact Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite h1
    · rw [Filter.eventually_all_finset]
      intro F hF
      have h2 := fsE_tendsto δ₀ ℓ hδ j N hj δm F (hs F hF).measurable (hs F hF).bounded
      exact (Metric.tendsto_nhds.mp h2 η hη).mono fun k hk => by rwa [dist_eq_norm] at hk
  obtain ⟨k, hk1, hk2⟩ := hev.exists
  refine ⟨sideE j N k, le_trans hk1 (le_sideE j N k hj), sideE_adm j N k, ?_⟩
  intro _ F hF
  have h3 := hk2 F hF
  unfold seqE at h3
  rwa [tmE_eq δ₀ ℓ hδ] at h3

theorem fsE_isState [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j N : ℕ) (hj : 0 < j) (δm : ℕ → ℕ → ℝ) :
    IsState (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) (fsE δ₀ ℓ j N δm) := by
  have hT : ∀ F, IsBBL F → Tendsto (seqE δ₀ ℓ j N δm F) UE (𝓝 (fsE δ₀ ℓ j N δm F)) :=
    fun F hF => fsE_tendsto δ₀ ℓ hδ j N hj δm F hF.measurable hF.bounded
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G hF hG
    have hseq : seqE δ₀ ℓ j N δm (F + G) = seqE δ₀ ℓ j N δm F + seqE δ₀ ℓ j N δm G := by
      funext k
      have : NeZero (sideE j N k) := ⟨sideE_ne_zero j N k hj⟩
      rw [Pi.add_apply, seqE_eq δ₀ ℓ hδ j N hj, seqE_eq δ₀ ℓ hδ j N hj, seqE_eq δ₀ ℓ hδ j N hj]
      obtain ⟨CF, hCF⟩ := hF.bounded
      obtain ⟨CG, hCG⟩ := hG.bounded
      exact TorusLib.torusExp_add _ _ (fun ω => F (per _ ω)) (fun ω => G (per _ ω))
        (hF.measurable.comp (measurable_per_E _)) ⟨CF, fun ω => hCF _⟩
        (hG.measurable.comp (measurable_per_E _)) ⟨CG, fun ω => hCG _⟩
    unfold fsE
    rw [hseq]
    exact ((hT F hF).add (hT G hG)).limUnder_eq
  · intro z F hF
    have hseq : seqE δ₀ ℓ j N δm (z • F) = fun k => z * seqE δ₀ ℓ j N δm F k := by
      funext k
      have : NeZero (sideE j N k) := ⟨sideE_ne_zero j N k hj⟩
      rw [seqE_eq δ₀ ℓ hδ j N hj, seqE_eq δ₀ ℓ hδ j N hj]
      exact TorusLib.torusExp_smul _ _ z (fun ω => F (per _ ω))
    unfold fsE
    rw [hseq]
    exact ((hT F hF).const_mul z).limUnder_eq
  · have hseq : seqE δ₀ ℓ j N δm (fun _ => 1) = fun _ => 1 := by
      funext k
      have : NeZero (sideE j N k) := ⟨sideE_ne_zero j N k hj⟩
      rw [seqE_eq δ₀ ℓ hδ j N hj]
      exact TorusLib.torusExp_const _ _ 1
    unfold fsE
    rw [hseq]
    exact tendsto_const_nhds.limUnder_eq
  · intro F hF hpos
    have hmem : ∀ k, seqE δ₀ ℓ j N δm F k ∈ {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
      intro k
      have : NeZero (sideE j N k) := ⟨sideE_ne_zero j N k hj⟩
      rw [seqE_eq δ₀ ℓ hδ j N hj]
      obtain ⟨C, hC⟩ := hF.bounded
      obtain ⟨r, hr, hr'⟩ := TorusLib.torusExp_nonneg (goalCoeffs δ₀ ℓ N (δm N (sideE j N k)) hδ)
        (sideE j N k) (fun ω => F (per _ ω))
        (hF.measurable.comp (measurable_per_E _)) ⟨C, fun ω => hC _⟩
        (fun ω hω => hpos (per (sideE j N k) ω) (fun x => hω (castSite _ x)))
      rw [hr']
      simp [hr]
    have hcl : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    have h1 := hcl.mem_of_tendsto (hT F hF) (Filter.Eventually.of_forall hmem)
    exact ⟨(fsE δ₀ ℓ j N δm F).re, h1.1, Complex.ext (by simp) (by simp [h1.2])⟩

def symCastE (n : ℕ) (g : LatSym ℤ) : LatSym (ZMod n) := ⟨g.perm, g.sgn, castSite n g.shift⟩

theorem castSite_add_E (n : ℕ) (x y : Site ℤ) :
    castSite n (x + y) = castSite n x + castSite n y := by
  funext i; simp [castSite]

theorem castSite_act_E (n : ℕ) (g : LatSym ℤ) (x : Site ℤ) :
    castSite n (g.act x) = (symCastE n g).act (castSite n x) := by
  funext α; simp [castSite, LatSym.act, symCastE]

theorem castSite_corner_E (n : ℕ) (g : LatSym ℤ) (μ : Fin 3) :
    castSite n (g.corner μ) = (symCastE n g).corner μ := by
  unfold LatSym.corner
  by_cases h : g.sgn μ = 1
  · have h' : (symCastE n g).sgn μ = 1 := h
    rw [if_pos h, if_pos h']
    funext i; simp [castSite]
  · have h' : ¬ (symCastE n g).sgn μ = 1 := h
    rw [if_neg h, if_neg h']
    funext i
    simp only [castSite, unitVec, Pi.neg_apply, Pi.single_apply, symCastE]
    split_ifs <;> simp

theorem evalAnti_per_E (n : ℕ) (ω : Cfg (ZMod n)) (y : Site ℤ) (α β : Fin 3) :
    evalAnti (per n ω).1 y α β = evalAnti ω.1 (castSite n y) α β := rfl

theorem pull_per_E (n : ℕ) (g : LatSym ℤ) (ω : Cfg (ZMod n)) :
    pull g (per n ω) = per n (pull (symCastE n g) ω) := by
  refine Prod.ext ?_ ?_
  · funext p
    show (((g.sgn p.2.1.1 * g.sgn p.2.1.2 : ℤˣ) : ℤ) : ℝ)
        * evalAnti (per n ω).1 (g.act p.1 + g.corner p.2.1.1 + g.corner p.2.1.2)
            (g.perm p.2.1.1) (g.perm p.2.1.2)
      = (((g.sgn p.2.1.1 * g.sgn p.2.1.2 : ℤˣ) : ℤ) : ℝ)
        * evalAnti ω.1 ((symCastE n g).act (castSite n p.1) + (symCastE n g).corner p.2.1.1
            + (symCastE n g).corner p.2.1.2) (g.perm p.2.1.1) (g.perm p.2.1.2)
    rw [evalAnti_per_E, castSite_add_E, castSite_add_E, castSite_act_E, castSite_corner_E,
      castSite_corner_E]
  · funext x
    show ω.2 (castSite n (g.act x)) = ω.2 ((symCastE n g).act (castSite n x))
    rw [castSite_act_E]

theorem fsE_latticeInvariant [LamR] (H : Interface) (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j N : ℕ) (hj : 0 < j)
    (hje : Even j) (δm : ℕ → ℕ → ℝ) : LatticeInvariant (fsE δ₀ ℓ j N δm) := by
  intro g F hF
  unfold fsE
  congr 1
  funext k
  have : NeZero (sideE j N k) := ⟨sideE_ne_zero j N k hj⟩
  rw [seqE_eq δ₀ ℓ hδ j N hj, seqE_eq δ₀ ℓ hδ j N hj]
  have hev : Even (sideE j N k) := admissible_even j N _ hje (sideE_adm j N k)
  obtain ⟨C, hC⟩ := hF.bounded
  have hsym := H.torusSymmetry (goalCoeffs δ₀ ℓ N (δm N (sideE j N k)) hδ) (sideE j N k) hev
    (symCastE (sideE j N k) g) (fun ω => F (per (sideE j N k) ω))
    (hF.measurable.comp (measurable_per_E _)) ⟨C, fun ω => hC _⟩
  rw [← hsym]
  congr 1
  funext ω
  show F (pull g (per (sideE j N k) ω)) = F (per (sideE j N k) (pull (symCastE (sideE j N k) g) ω))
  rw [pull_per_E]

theorem levelRP_E [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j N : ℕ) (hjpos : 0 < j) (hjeven : Even j)
    (δm : ℕ → ℕ → ℝ) (ωN : (Cfg ℤ → ℂ) → ℂ) (hclus : IsClusterOfTorusMeans δ₀ ℓ hδ δm j N ωN)
    (u : ℝ) (hu : u = 0 ∨ u = δ₀) (a : Alg) (ha : a ∈ Aplus) :
    ∃ x : ℝ, 0 ≤ x ∧ ωN (fineObs δ₀ N (tauA u (ThetaA a * a))) = (x : ℂ) := by
  have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
  have hBBL : IsBBL (fineObs δ₀ N (tauA u (ThetaA a * a))) := isBBL_iota_A _ hε
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ σ ∈ a.coeff.support, ∀ μ ν : Fin 3,
      ∀ ξ ∈ tsupport (σ.1.1 μ ν), ξ 2 ≤ M := by
    have hK : IsCompact (⋃ σ ∈ a.coeff.support, ⋃ μ, ⋃ ν, tsupport (σ.1.1 μ ν)) :=
      a.coeff.support.isCompact_biUnion fun σ _ => isCompact_iUnion fun μ =>
        isCompact_iUnion fun ν => ((HiggsIF.T.isTestPair σ).compact_f μ ν).isCompact
    obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_apply 2).continuousOn
    refine ⟨M, fun σ hσ μ ν ξ hξ => hM ⟨ξ, ?_, rfl⟩⟩
    simp only [Set.mem_iUnion]
    exact ⟨σ, hσ, μ, ν, hξ⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * M / HiggsIF.eps δ₀ N)
  set z := ωN (fineObs δ₀ N (tauA u (ThetaA a * a))) with hz
  have key : ∀ η : ℝ, 0 < η → |z.im| < η ∧ -η < z.re := by
    intro η hη
    obtain ⟨n, hn, hadm, hclose⟩ := hclus {fineObs δ₀ N (tauA u (ThetaA a * a))}
      (by simpa using hBBL) η hη n₀
    have : NeZero n := ⟨admissible_ne_zero _ _ _ hjpos hadm⟩
    have h1 := hclose (fineObs δ₀ N (tauA u (ThetaA a * a))) (Finset.mem_singleton_self _)
    have hslab : ∀ σ ∈ a.coeff.support, ∀ μ ν : Fin 3,
        tsupport (σ.1.1 μ ν) ⊆ {ξ : E3 | 0 < ξ 2 ∧ ξ 2 < HiggsIF.eps δ₀ N * (n : ℝ) / 2} := by
      intro σ hσ μ ν ξ hξ
      refine ⟨(supp_of_mem_Aplus_A ha σ hσ).1 μ ν hξ, ?_⟩
      have hξM := hM σ hσ μ ν ξ hξ
      have hn' : 2 * M / HiggsIF.eps δ₀ N < (n : ℝ) :=
        lt_of_lt_of_le hn₀ (by exact_mod_cast hn)
      rw [div_lt_iff₀ hε] at hn'
      linarith
    obtain ⟨x, hx0, hx⟩ := torusExp_reflectionPositive δ₀ ℓ (δm N n) hδ j N n
      hjeven hadm u hu a ha hslab
    rw [hx] at h1
    constructor
    · have h2 : |z.im| = |((x : ℂ) - z).im| := by
        simp [abs_neg]
      rw [h2]
      exact lt_of_le_of_lt (Complex.abs_im_le_norm _) h1
    · have h2 : ((x : ℂ) - z).re = x - z.re := by simp
      have h3 := lt_of_le_of_lt (Complex.re_le_norm _) h1
      rw [h2] at h3
      linarith
  have him : z.im = 0 := by
    by_contra h
    exact lt_irrefl _ (key |z.im| (abs_pos.2 h)).1
  have hre : 0 ≤ z.re := by
    by_contra h
    have h' := not_le.1 h
    have := (key (-z.re) (by linarith)).2
    linarith
  exact ⟨z.re, hre, Complex.ext (by simp) (by simp [him])⟩

theorem iota_add_E (ε : ℝ) (gd : ℝ → ℝ) (b b' : Alg) :
    iota ε gd (b + b') = iota ε gd b + iota ε gd b' := by
  unfold iota
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem iota_smul_E (ε : ℝ) (gd : ℝ → ℝ) (z : ℂ) (b : Alg) :
    iota ε gd (z • b) = z • iota ε gd b := by
  unfold iota
  rw [AddMonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index' (h := fun σ w => w • expPhi ε gd σ) (fun _ => zero_smul _ _),
    Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem iota_basisE_E (ε : ℝ) (gd : ℝ → ℝ) (σ : T) : iota ε gd (basisE σ) = expPhi ε gd σ := by
  unfold iota basisE
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h := fun σ w => w • expPhi ε gd σ) (zero_smul _ _), one_smul]

def levelS_E (ρ0 ε : ℝ) (ωN : (Cfg ℤ → ℂ) → ℂ) (hst : IsState ρ0 ωN) (hε : 0 < ε) :
    Alg →ₗ[ℂ] ℂ where
  toFun b := ωN (iota ε (fun _ => 0) b)
  map_add' b b' := by
    rw [iota_add_E]
    exact hst.map_add _ _ (isBBL_iota_A b hε) (isBBL_iota_A b' hε)
  map_smul' z b := by
    simp only [RingHom.id_apply]
    rw [iota_smul_E]
    exact hst.map_smul z _ (isBBL_iota_A b hε)

theorem transl_zero_E (σ : T) : transl 0 σ = σ := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext μ ν ξ
    show σ.1.1 μ ν (ξ - 0) = σ.1.1 μ ν ξ
    rw [sub_zero]
  · funext ξ
    show σ.1.2 (ξ - 0) = σ.1.2 ξ
    rw [sub_zero]

theorem tauA_zero_E (b : Alg) : tauA 0 b = b := by
  have h0 : (Pi.single 2 (0 : ℝ) : E3) = 0 := Pi.single_zero 2
  have h1 : transl (0 : E3) = id := funext transl_zero_E
  show AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain (transl (Pi.single 2 (0 : ℝ))) b.coeff) = b
  rw [h0, h1, Finsupp.mapDomain_id]

theorem rp_E (δ₀ : ℝ) (hδ : 0 < δ₀) (N₀ : ℕ) (ρ0 : ℕ → ℝ) (ω : ℕ → (Cfg ℤ → ℂ) → ℂ)
    (hstate : ∀ N, N₀ ≤ N → IsState (ρ0 N) (ω N))
    (hrp : ∀ N, N₀ ≤ N → ∀ a ∈ Aplus,
      ∃ x : ℝ, 0 ≤ x ∧ ω N (fineObs δ₀ N (tauA 0 (ThetaA a * a))) = (x : ℂ))
    (Z : Higgs3dCurv.Source → ℂ)
    (hZ : Higgs3dCurv.IsContinuumLimit
      (fun N f => ω N (expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f))) Z) :
    Higgs3dCurv.ReflectionPositive Z := by
  intro a ha
  obtain ⟨Nk, hmono, hlim, -, -⟩ := hZ
  have hTa : ∀ i, Higgs3dCurv.IsTest (a.f i) := fun i => (ha i).1
  have hlev : ∀ N, N₀ ≤ N →
      Higgs3dCurv.Sform (fun f => ω N (expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f))) a a
        ∈ {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
    intro N hN
    have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
    have hS : ∀ (f : Higgs3dCurv.Source) (hf : Higgs3dCurv.IsTest f),
        levelS_E (ρ0 N) (HiggsIF.eps δ₀ N) (ω N) (hstate N hN) hε (basisE (toPair f hf))
          = ω N (expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f)) := by
      intro f hf
      show ω N (iota _ _ (basisE (toPair f hf))) = ω N (expPhi _ _ (toPairD f))
      rw [iota_basisE_E, toPairD_of_isTest f hf]
    have h1 := (Sform_eq _ _ hS a a hTa hTa 0).1
    obtain ⟨x, hx0, hx⟩ := hrp N hN _ (eltToAlg_mem_Aplus a ha)
    rw [tauA_zero_E] at hx
    rw [h1]
    show ω N (fineObs δ₀ N (ThetaA (eltToAlg a hTa) * eltToAlg a hTa)) ∈ _
    rw [hx]
    simp [hx0]
  have htend : Tendsto (fun k => Higgs3dCurv.Sform
      (fun f => ω (Nk k) (expPhi (HiggsIF.eps δ₀ (Nk k)) (fun _ => 0) (toPairD f))) a a)
      atTop (𝓝 (Higgs3dCurv.Sform Z a a)) := by
    unfold Higgs3dCurv.Sform
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
    exact (hlim _ (isTest_sub_A (hTa j) (isTest_theta_A (hTa i)))).const_mul _
  have hcl : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hev := (hmono.tendsto_atTop.eventually_ge_atTop N₀).mono fun k hk => hlev _ hk
  exact hcl.mem_of_tendsto htend hev

end NewLeanTop

theorem NewLeanAG.gapStatement_iff_goalStatement [LamR] : Higgs3dCurv.GapStatement ↔ Higgs3dCurv.GoalStatement := Iff.rfl

end
