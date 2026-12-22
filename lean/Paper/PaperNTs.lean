import PaperMain

/-!
# The continuum limit is not empty: the statements

Every statement of this part as a `def … : Prop`. The final statement is `Higgs3dCurv.GoalStatement` with one more clause for every continuum limit: `NonTriv Z`, there is a finite sum `a` at positive times with `S(Θa·a) ≠ S(Θa) S(a)`.
No new estimate of the renormalisation group is used: only the bounds of `Expo.Bounds`, the exact formula with a function of the averaged links, and comparisons of partition functions up to `exp (small · volume)`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

/-! ## A. the partition function of a gas without marks -/

/-- **A1.** The partition function of a good gas without marks is between `exp (-δ R³)` and `exp (δ R³)`, `δ = κ₀/10⁶`. -/
def GasBulk : Prop := ∀ {μ K ν κ₀ η : ℝ}, 0 < μ → 0 < ν → 0 < κ₀ → 0 < η →
  ∃ (D : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (R : ℕ) [NeZero R] (C : Type) [Fintype C] (Q : Matrix (A0Var R) (A0Var R) ℝ) (supp : Fin 2 ⊕ C → Finset (Cube R))
    (rem : Fin 2 ⊕ C → Finset (A0Var R)) (φ : Finset (Fin 2 ⊕ C) → (A0Var R → ℝ) → ℂ) (c : Fin 2 → ℝ) (a : C → ℝ) (len : C → ℕ),
    Good μ K ν κ₀ η ε D Q supp rem φ c a len →
      Real.exp (-(κ₀ / 1000000 * (R : ℝ) ^ 3)) ≤ ‖ZB D Q supp rem φ ∅‖ ∧ ‖ZB D Q supp rem φ ∅‖ ≤ Real.exp (κ₀ / 1000000 * (R : ℝ) ^ 3)

section Unit

variable {R : ℕ} [NeZero R] {K : Comps R}

/-- the integral of the main part: the constant in front of the gas in Theorem B. -/
def Expo.Z0 (E : Expo K) : ℝ := Real.exp (-E.q0) * ∫ x : A0Var R → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (E.Hs *ᵥ x)))

/-- the space of the retained labels and the removed variables of a family, and the density of the family on it. -/
abbrev Pnt (K : Comps R) (σ : Finset K.C) : Type := (↥(univ \ K.HH σ) → ℝ) × (∀ c : σ, K.Om c)
def Expo.dnn (E : Expo K) (σ : Finset K.C) (p : Pnt K σ) : ℂ := E.dens σ (PRF1P.ext (univ \ K.HH σ) p.1) (K.extw σ p.2)

/-- the exponent with the absolute values of the factors `Φ_c`, times `exp (lam |W c|)`. -/
def Expo.abst (E : Expo K) (lam : ℝ) : Expo K :=
  { E with
    Phi := fun c x w => ((‖E.Phi c x w‖ * Real.exp (lam * ((K.W c).card : ℝ)) : ℝ) : ℂ)
    Phi_reads := fun c w x x' h => by simp only [E.Phi_reads c w x x' h]
    Phi_meas := fun c => Complex.measurable_ofReal.comp ((E.Phi_meas c).norm.mul measurable_const)
    Phi_win := fun c x w h u hu => E.Phi_win c x w (fun h0 => h (by simp [h0])) u hu }

end Unit

/-- the class of the constants of Section 10. -/
structure Cls (μ Λ ν κ' Cq κ₀ η : ℝ) : Prop where
  μ_pos : 0 < μ
  μ_le : μ ≤ Λ
  Λ_one : 1 ≤ Λ
  ν_pos : 0 < ν
  κ'_pos : 0 < κ'
  Cq_one : 1 ≤ Cq
  κ₀_pos : 0 < κ₀
  κ₀_le : κ₀ ≤ κ' / 16
  η_pos : 0 < η
  η_le : η ≤ 1 / 2

/-- **A2.** The sum of the integrals of the families without marks is the integral of the main part up to `exp (± δ R³)`. -/
def UnitBulk : Prop := ∀ {μ Λ Kd ν κ' Cq κ₀ η : ℝ}, Cls μ Λ ν κ' Cq κ₀ η →
  ∃ τ : ℝ, 0 < τ ∧ ∀ (R : ℕ) [NeZero R] (K : Comps R) (E : Expo K) (cm : Fin 2 → ℝ), E.Conv → E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm →
    0 < E.Z0 ∧ Real.exp (-(κ₀ / 1000000 * (R : ℝ) ^ 3)) * E.Z0 ≤ ‖∑ σ ∈ K.fam ∅, E.intStr σ‖ ∧
      ‖∑ σ ∈ K.fam ∅, E.intStr σ‖ ≤ Real.exp (κ₀ / 1000000 * (R : ℝ) ^ 3) * E.Z0

/-- **A3.** The bounds hold for the absolute values with the factor `exp (lam |W c|)`, with `κ₀/2` in place of `κ₀`; and the bounds are monotone in the size `τ`. -/
def AbstOK : Prop := ∀ (R : ℕ) [NeZero R] (K : Comps R) (E : Expo K) (lam : ℝ), 0 ≤ lam → E.Conv → (E.abst lam).Conv ∧
  ∀ (μ Λ Kd ν κ' Cq κ₀ η τ : ℝ) (cm : Fin 2 → ℝ), 0 < η → lam ≤ κ₀ / 2 → E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm → (E.abst lam).Bounds μ Λ Kd ν κ' Cq (κ₀ / 2) η τ cm
def BoundsMono : Prop := ∀ (R : ℕ) [NeZero R] (K : Comps R) (E : Expo K) (μ Λ Kd ν κ' Cq κ₀ η τ τ' : ℝ) (cm : Fin 2 → ℝ), 0 < τ → τ ≤ τ' →
  E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm → E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ' cm

/-- **A4, one free label.** `T` : labels of cubes outside `W(σ)`; `B u` : a condition that does not depend on the other labels of `T` and that confines the label `u` to an interval of length `2 s` when all other variables are fixed. Then factors `1 + β 1_(B u)` cost
    at most `1 + 16 β s (1 + P Λ₁)` each, `Λ₁` a bound for the sums of the rows of the form. (Conditionally on all other variables the density of `u` changes at most by a factor `e²` over the distance `1/(1 + P Λ₁)`.) -/
def FreeLabel : Prop := ∀ {κ' Cq : ℝ}, 0 < κ' → 1 ≤ Cq → ∃ τ : ℝ, 0 < τ ∧ ∀ (R : ℕ) [NeZero R] (K : Comps R) (E : Expo K) (μ Λ Kd ν κ₀ η : ℝ) (cm : Fin 2 → ℝ), E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm →
  ∀ Λ₁ : ℝ, (∀ u, ∑ v, |E.Hs u v| ≤ Λ₁) → ∀ σ : Finset K.C, K.Sep σ → ∀ T : Finset (A0Var R), (∀ u ∈ T, own u ∉ K.WW σ) →
  ∀ B : A0Var R → Set (Pnt K σ), (∀ u, MeasurableSet (B u)) → ∀ s : ℝ, 0 < s →
    (∀ u ∈ T, ∀ u' ∈ T, u' ≠ u → ∀ (h : u' ∈ univ \ K.HH σ) (p : Pnt K σ) (t : ℝ), (Function.update p.1 ⟨u', h⟩ t, p.2) ∈ B u ↔ p ∈ B u) →
    (∀ u ∈ T, ∀ (h : u ∈ univ \ K.HH σ) (p : Pnt K σ), ∃ a : ℝ, ∀ t, |t| ≤ E.P → (Function.update p.1 ⟨u, h⟩ t, p.2) ∈ B u → |t - a| ≤ s) →
    ∀ β : ℝ, 0 ≤ β →
      ∫⁻ p, ‖E.dnn σ p‖ₑ * ∏ u ∈ T, (1 + if p ∈ B u then ENNReal.ofReal β else 0) ≤ ENNReal.ofReal (1 + 16 * β * s * (1 + E.P * Λ₁)) ^ T.card * ∫⁻ p, ‖E.dnn σ p‖ₑ

/-- **A5, the tilt.** With at most one label per cube in `T`: the sum over the families with the factors `1 + β 1_(B u)`, `β ≤ exp(κ₀/2) - 1`, is at most `(1 + 16 β s (1 + P Λ₁))^|T| exp(κ₀ R³/500000)` times the sum without them. -/
def UnitTilt : Prop := ∀ {μ Λ Kd ν κ' Cq κ₀ η : ℝ}, Cls μ Λ ν κ' Cq κ₀ η →
  ∃ τ : ℝ, 0 < τ ∧ ∀ (R : ℕ) [NeZero R] (K : Comps R) (E : Expo K) (cm : Fin 2 → ℝ), E.Conv → E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm →
  ∀ Λ₁ : ℝ, (∀ u, ∑ v, |E.Hs u v| ≤ Λ₁) → ∀ T : Finset (A0Var R), Set.InjOn own (T : Set (A0Var R)) →
  ∀ B : ∀ σ : Finset K.C, A0Var R → Set (Pnt K σ), (∀ σ u, MeasurableSet (B σ u)) → ∀ s : ℝ, 0 < s →
    (∀ σ, K.Sep σ → ∀ u ∈ T, ∀ u' ∈ T, u' ≠ u → own u ∉ K.WW σ → own u' ∉ K.WW σ → ∀ (h : u' ∈ univ \ K.HH σ) (p : Pnt K σ) (t : ℝ), (Function.update p.1 ⟨u', h⟩ t, p.2) ∈ B σ u ↔ p ∈ B σ u) →
    (∀ σ, K.Sep σ → ∀ u ∈ T, own u ∉ K.WW σ → ∀ (h : u ∈ univ \ K.HH σ) (p : Pnt K σ), ∃ a : ℝ, ∀ t, |t| ≤ E.P → (Function.update p.1 ⟨u, h⟩ t, p.2) ∈ B σ u → |t - a| ≤ s) →
    ∀ β : ℝ, 0 ≤ β → β ≤ Real.exp (κ₀ / 2) - 1 →
      ‖∑ σ ∈ K.fam ∅, ∫ p, E.dnn σ p * ((∏ u ∈ T, (1 + if p ∈ B σ u then β else 0) : ℝ) : ℂ)‖ ≤
        (1 + 16 * β * s * (1 + E.P * Λ₁)) ^ T.card * Real.exp (κ₀ / 500000 * (R : ℝ) ^ 3) * ‖∑ σ ∈ K.fam ∅, E.intStr σ‖

/-! ## B. a function of the averaged links in the exact formula -/

/-- the links averaged down to the unit lattice. -/
def avN {M : ℕ} : (i : ℕ) → (Bo (side M i) → Circle) → Bo (side M 0) → Circle
  | 0, u => u
  | i + 1, u => avN i (avuC (n := side M i) u)

/-- the measure of the model on the configurations of the finest level and the closed integer fields. -/
def mdl (n : ℕ) [NeZero n] (e lam ρ0 dm : ℝ) : Measure (Yy n × Cl n) :=
  ((volY n).prod Measure.count).withDensity fun q => ENNReal.ofReal (wgt0 lam ρ0 dm q.1 (curvC e q.1.2 q.2.1))

/-- **B1.** For a bounded measurable gauge invariant function `U` of the links of the unit lattice, the integral of `U` of the averaged links over the model is the sum over the families without marks, `U` at the links of the configuration of the family. -/
def IntSumU [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ), ObsX (g := g) n X → ∀ (κ' : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw κ' Ct X L E →
  ∀ U : (Bo (side M 0) → Circle) → ℝ, Measurable U → (∃ C, ∀ v, |U v| ≤ C) → (∀ (lam : Si (side M 0) → Circle) v, U (guC lam v) = U v) →
    ((∫ q, U (avN (n + 1) q.1.2) ∂(mdl (side M (n + 1)) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2)) : ℝ) : ℂ) =
      ∑ σ ∈ (P.cmp n sR hB).fam ∅, ∫ p, E.dnn σ p * (U (cfgF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)).2 : ℂ)

/-- **B2.** The sums of the rows of the form of the unit lattice. -/
def RowH [LamR] : Prop := TPre fun _ _ _ Ct _ _ => fun {M _} _ {_} P => ∀ u : A0Var M, ∑ v, |P.HsF u v| ≤ Ct

/-! ## C. the plaquette of the averaged links and the average of the curvature -/

/-- one step of the average of a function of the plaquettes: the mean over the block of the sums over the squares of side 5. -/
def qav {n : ℕ} (G : Pl (5 * n) → ℝ) (p : Pl n) : ℝ :=
  1 / 125 * ∑ t : Offs, ∑ i ∈ range 5, ∑ j ∈ range 5, G (pt p.1 t + i • ev (5 * n) p.2.1.1 + j • ev (5 * n) p.2.1.2, p.2)
def qavN {M : ℕ} : (i : ℕ) → (Pl (side M i) → ℝ) → Pl (side M 0) → ℝ
  | 0, G => G
  | i + 1, G => qavN i (qav (n := side M i) G)

/-- **C1.** But for a set of measure at most 1/8 of the total the angle of the plaquette of the averaged links is the average of the angles `e F`, uniformly in the number `N` of steps and in the torus, for `l ≥ l₁`. -/
def AvgLow : Prop := ∃ l₁ : ℝ, ∀ l : ℝ, l₁ ≤ l → ∀ (N M : ℕ) [NeZero M], Even M → 2 ≤ M → ∀ lam ρ0 dm : ℝ, 0 < lam → 0 < ρ0 → ∀ z : Si (side M 0),
  (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm).real {q | Complex.arg (plaqU (cl (avN N q.1.2)) (z, HiggsIF.d01)) ≠ Higgs3dCurv.ef l N * qavN N (curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1) (z, HiggsIF.d01)} ≤
    1 / 8 * (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm).real Set.univ

/-- the weights of the averaged curvature of the unit plaquette at 0 in the plane (0,1): two tents in the directions 0 and 1, a slab in the direction 2 (the time). -/
def tnt (N r : ℕ) : ℝ := ((min (r + 1) (2 * 5 ^ N - 1 - r) : ℕ) : ℝ) / 5 ^ N
def wXP (N : ℕ) {n : ℕ} (p : Pl n) : ℝ :=
  if p.2 = HiggsIF.d01 ∧ (p.1 2).val < 5 ^ N then (Real.sqrt 5 ^ (3 * N))⁻¹ * (tnt N (p.1 0).val * tnt N (p.1 1).val) else 0

/-- **C2.** The average of the curvature in formulas. -/
def AvgForm : Prop := ∀ (N M : ℕ) [NeZero M], 3 ≤ M → ∀ G : Pl (side M N) → ℝ, (Real.sqrt 5 ^ N)⁻¹ * qavN N G (0, HiggsIF.d01) = ∑ p, wXP N p * G p

/-- **C3.** Expectations of functions of the curvature are integrals over `mdl`; and the law of the average does not depend on the plaquette (translations). -/
def MdlMean : Prop := ∀ (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs), c.κ = 1 → IsFiniteMeasure (mdl n c.γ c.lam c.ρ0 c.δm) ∧ 0 < (mdl n c.γ c.lam c.ρ0 c.δm).real Set.univ ∧
  ∀ G : (Pl n → ℝ) → ℝ, Measurable G → (∃ C, ∀ F, |G F| ≤ C) →
    ∫ q, G (curvC c.γ q.1.2 q.2.1) ∂(mdl n c.γ c.lam c.ρ0 c.δm) = (mdl n c.γ c.lam c.ρ0 c.δm).real Set.univ * HiggsIF.torusExp (ZMod n) c fun ω => G ω.1
def AvgShift : Prop := ∀ (N M : ℕ) [NeZero M], Even M → ∀ (c : HiggsIF.Coeffs) (z : Si (side M 0)) (h : ℝ → ℝ), Measurable h → (∃ C, ∀ r, |h r| ≤ C) →
  HiggsIF.torusExp (ZMod (side M N)) c (fun ω => h (qavN N ω.1 (z, HiggsIF.d01))) = HiggsIF.torusExp (ZMod (side M N)) c fun ω => h (qavN N ω.1 (0, HiggsIF.d01))

/-! ## D. the fluctuation of the smeared curvature, uniformly in the lattice spacing -/

open Higgs3dCurv in
/-- the second moment of the averaged curvature of a unit plaquette is at least `c₁`, for the level `N`, the counterterm `dm` (a function of the side) and all admissible sides `n ≥ n₀`. -/
def FlucAt [LamR] (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j N : ℕ) (dm : ℕ → ℝ) (n₀ : ℕ) (c₁ : ℝ) : Prop := ∀ (n : ℕ) [NeZero n], Admissible j N n → n₀ ≤ n →
  c₁ ≤ HiggsIF.torusExp (ZMod n) (NewLeanP5.cf δ₀ ℓ hδ N (dm n)) fun ω => (∑ p, wXP N p * ω.1 p) ^ 2

/-! ## E. from the lattice to the limit -/

open Higgs3dCurv in
/-- a property holds for all large levels and all large admissible boxes. -/
def Evl (j : ℕ) (Pr : ℕ → ℕ → Prop) : Prop := ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → Admissible j N n → Pr N n

open Higgs3dCurv in
/-- the source in the plane orthogonal to the time axis with the density `φ(x₂) ψ(x₀) ψ(x₁)`. -/
def tsrc (φ ψ : ℝ → ℝ) : Source := fun x i k => (if i = 0 ∧ k = 1 then 1 else if i = 1 ∧ k = 0 then -1 else 0) * (φ (x 2) * ψ (x 0) * ψ (x 1))

/-- smooth with compact support. -/
def Smo (φ : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

open Higgs3dCurv in
/-- **E1.** Continuity in the mean square norm of the time profile. -/
def SrcCont [LamR] : Prop := ∀ (δ₀ ℓ : ℝ), 0 < δ₀ → ∀ (j : ℕ), 0 < j → Even j → ∀ δm : ℕ → ℕ → ℝ, ∀ ψ : ℝ → ℝ, Smo ψ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ φ₁ φ₂ : ℝ → ℝ, Smo φ₁ → Smo φ₂ → ∀ B : ℝ, 0 < B → ∫ t, (φ₁ t - φ₂ t) ^ 2 < B ^ 2 →
    Evl j fun N n => ‖Zbox δ₀ ℓ (δm N n) N n (tsrc φ₁ ψ) - Zbox δ₀ ℓ (δm N n) N n (tsrc φ₂ ψ)‖ ≤ C * B

open Higgs3dCurv in
/-- **E2.** A source whose time profile is the derivative of a small function has almost no effect: the curvature is closed, so the time derivative can be moved to the space directions. -/
def SrcDeriv [LamR] : Prop := ∀ (δ₀ ℓ : ℝ), 0 < δ₀ → ∀ (j : ℕ), 0 < j → Even j → ∀ δm : ℕ → ℕ → ℝ, ∀ (L : ℝ) (ψ : ℝ → ℝ), Smo ψ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ φ : ℝ → ℝ, Smo φ → (∀ t, φ t ≠ 0 → 0 ≤ t ∧ t ≤ L) → ∀ B : ℝ, 0 < B → (∀ t, |φ t| ≤ B) →
    Evl j fun N n => ‖Zbox δ₀ ℓ (δm N n) N n (tsrc (deriv φ) ψ) - 1‖ ≤ C * B

/-- a smooth approximation of the indicator of `(0, L)`: between 0 and 1, support in the open interval, 1 but for pieces of length `ε` at the ends. -/
structure IsPlat (L ε : ℝ) (χ : ℝ → ℝ) : Prop where
  smo : Smo χ
  range : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1
  supp : tsupport χ ⊆ Set.Ioo 0 L
  one : ∀ t, ε ≤ t → t ≤ L - ε → χ t = 1

open Higgs3dCurv in
/-- **E3.** From the fluctuation of the average: there is a profile `ψ` such that for every plateau `χ` the box functional at the source `tsrc χ ψ` stays away from the modulus 1. -/
def SrcLow [LamR] : Prop := ∀ (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ), 0 < j → Even j → ∀ (δm : ℕ → ℕ → ℝ) (N₀ : ℕ) (n₀ : ℕ → ℕ) (c₁ : ℝ), 0 < c₁ → (∀ N, N₀ ≤ N → FlucAt δ₀ hδ ℓ j N (δm N) (n₀ N) c₁) →
  ∃ (ψ : ℝ → ℝ) (ε₀ c₃ : ℝ), Smo ψ ∧ 0 < ε₀ ∧ 0 < c₃ ∧ ∀ χ : ℝ → ℝ, IsPlat δ₀ ε₀ χ → Evl j fun N n => ‖Zbox δ₀ ℓ (δm N n) N n (tsrc χ ψ)‖ ≤ 1 - c₃

open Higgs3dCurv in
/-- **the limit is not empty**: for some finite sum `a` of exponentials at positive times the two-point function `S(Θa·a)` is not `S(Θa) S(a)`; the Hilbert space of the reconstruction is not one-dimensional, the mass is finite. -/
def NonTriv (Z : Source → ℂ) : Prop := ∃ a : Elt, a.IsPos ∧ Sform Z a a ≠ Sbar Z a * Sval Z a

open Higgs3dCurv in
/-- **E4.** The limit argument. If all truncated functions vanished, sources in disjoint time slabs would be independent; the plateau, cut into `n` thin plateaus, would have the same modulus with alternating signs, and with alternating signs it is a derivative of a small function. -/
def LimNT [LamR] : Prop := SrcCont → SrcDeriv → ∀ (δ₀ : ℝ) (_hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ), 0 < j → Even j → ∀ (δm : ℕ → ℕ → ℝ) (N₀ : ℕ) (Zlev : ℕ → Source → ℂ), (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) →
  ∀ (ψ : ℝ → ℝ) (ε₀ c₃ : ℝ), Smo ψ → 0 < ε₀ → 0 < c₃ → (∀ χ : ℝ → ℝ, IsPlat δ₀ ε₀ χ → Evl j fun N n => ‖Zbox δ₀ ℓ (δm N n) N n (tsrc χ ψ)‖ ≤ 1 - c₃) →
    ∀ Z : Source → ℂ, IsContinuumLimit Zlev Z → NonTriv Z

/-! ## the final statement -/

open Higgs3dCurv in
/-- **the goal, with a limit that is not empty**: `GoalStatement` with the clause `NonTriv Z` for every continuum limit. -/
def GoalNT [LamR] : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z)

/-- the new statement contains the old one. -/
theorem goal_of_goalNT [LamR] (h : GoalNT) : Higgs3dCurv.GoalStatement := by
  obtain ⟨δbar, h0, h1, H⟩ := h
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨ℓmin, H⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, a7⟩ := H ℓ hℓ
  exact ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, fun Z hZ => ⟨(a7 Z hZ).1, (a7 Z hZ).2.1⟩⟩

end

end PaperLean

#print axioms PaperLean.goal_of_goalNT
