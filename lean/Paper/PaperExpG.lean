import PaperModG
import PaperCmpD
import PaperSixE

/-!
# Region factors, exponent and local terms at the unit lattice (T6, T7, T7', T8)

The components are `cmpK` with the removed variables `HV` (held variables of all steps, integers) and the removed labels. `PhiF` : the factor `Φ_c` ; `HsF` : the form ; `q0F` : the constant ; `VaF`, `VbF` : the local terms. `IsExp` : a `Local` and an `Expo` with exactly these functions, the functions of (7.1) being those of Section 8. `ExpEx` : they exist (reads and measurability). `LocHyp` : the bounds of the local
terms. `IntSum` : the integral of the model with observables is the sum of the integrals `intStr` over the families of components, with one constant for all sets of marks. `ConvT` : convergence.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-! ## the removed variables and the components -/

/-- the removed labels of a component: over its removed cubes and the cubes near its failed labels, with their ranges. -/
abbrev RLb (c : Str g.p) : Type := {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)} → ℝ
def RPar.rgR (c : Str g.p) : Set (RLb (g := g) c) :=
  {x | ∀ u : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)}, (∀ y, u.1 = Sum.inl y → -P.rho < x u) ∧ ∀ b, u.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < x u ∧ x u ≤ Real.pi / P.p.eh 0}
def RPar.mRL (c : Str g.p) : Measure (RLb (g := g) c) := volume.restrict (P.rgR c)

instance (n : ℕ) (c : Str g.p) : SigmaFinite (mHV (g := g) n c) := by
  haveI h1 : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume.restrict (Set.Ioc (-Real.pi) Real.pi) : Measure ℝ)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold mHV
  infer_instance
instance (n : ℕ) (c : Str g.p) : Nonempty (HV (g := g) n c) := ⟨(fun _ => (fun _ => 0, fun _ => 0), fun _ => 0)⟩

/-- the spaces of the removed variables. -/
def RPar.omS (n : ℕ) : OmS g where
  Om := fun c => HV (g := g) n c × RLb (g := g) c
  mO := fun c => ⟨(mHV n c).prod (P.mRL c)⟩
  sO := fun c => by
    show SigmaFinite ((mHV n c).prod (P.mRL c))
    haveI : SigmaFinite (P.mRL c) := by unfold RPar.mRL; infer_instance
    infer_instance
  nO := fun c => ⟨(Classical.arbitrary _, fun _ => 0)⟩

/-- the components at unit scale. -/
abbrev RPar.cmp (n sR : ℕ) (hB : GeomB g sR) : Comps M := cmpK g (P.omS n) sR hB

variable (n : ℕ) {sR : ℕ} {hB : GeomB g sR}

/-- a family of components as a family of structures; its held labels; its labels and its configuration of the unit lattice: the removed labels where they are removed, `x` elsewhere. -/
def famS (σ : Finset (P.cmp n sR hB).C) : Fam g := σ.image Subtype.val
def heldF (σ : Finset (P.cmp n sR hB).C) (w : ∀ c, (P.cmp n sR hB).Om c) : Wd M := fun h =>
  (fun x => ∑ c ∈ σ, (gluc n c.1 (w c).1 h).1 x, fun b => ∑ c ∈ σ, (gluc n c.1 (w c).1 h).2 b)
def labF (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (u : A0Var M) : ℝ :=
  (if u ∈ (P.cmp n sR hB).HH σ then 0 else x u) + ∑ c ∈ σ, if h : u ∈ lab (c.1.RN g.N g.bx g.ρf) then (w c).2 ⟨u, h⟩ else 0
def cfgF (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) : Yy (side M 0) := conf (P.p.eh 0) P.rho (labF P n σ x w)

/-! ## constants, the form -/

/-- the constant of a coarse site that is not removed; the value of the functions at the vacuum. -/
def RPar.Ch [LamR] (h : ℕ) (q : Si (side M h)) : ℝ := Real.pi⁻¹ * (2 * Real.pi) ^ 249 * (P.p.eh (h + 1) / (2 * Real.pi)) ^ 248 * Real.exp (-P.vS h q)
def RPar.vac0 : Yy (side M 0) := conf (P.p.eh 0) P.rho (0 : A0Var M → ℝ)
def RPar.v0 [LamR] (q : Cube M) : ℝ := (P.Fh 0).mS ∅ P.vac0 (fun _ => 0) q + (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q

/-- the critical configuration of the labels `x` on the whole torus, its energy at a cube, the second order part at the vacuum of the energy at a cube, the form. -/
def RPar.crt0 [LamR] (x : A0Var M → ℝ) : FF M g.N :=
  solv P.p.K 0 P.p.x₀ P.p.c₀ (fun y => ((P.p.eps 0 * (P.rho + x (Sum.inl y)) : ℝ) : ℂ)) (fun y => ((P.p.eps 0 * (P.rho + x (Sum.inl y)) : ℝ) : ℂ)) (fun b => (((1 / 5 : ℝ) ^ g.N * (P.p.eh 0 * x (Sum.inr b)) : ℝ) : ℂ))
def RPar.en0 [LamR] (x : A0Var M → ℝ) (q : Cube M) : ℝ := (mE 0 P.p.x₀ (P.crt0 x) q).re / P.p.e₀ ^ 2
def RPar.Qq [LamR] (q : Cube M) (x : A0Var M → ℝ) : ℝ := 1 / 2 * ∑ u, ∑ v, dv2 (fun z => P.en0 z q) u v * (x u * x v)
def RPar.HsF [LamR] : Matrix (A0Var M) (A0Var M) ℝ := Matrix.of fun u v => ∑ q, dv2 (fun z => P.en0 z q) u v

/-- the exponent of the empty structure at the vacuum. -/
def RPar.q0F [LamR] : ℝ := -Real.log (Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (side M g.N))) * (∏ h ∈ range g.N, ∏ q, P.Ch h q) * J0 (P.p.eh 0) P.rho ^ Fintype.card (Cube M) * Real.exp (-∑ q, P.v0 q))

/-! ## the region factor -/

/-- **`Φ_c`**: the region factor of T5 at the configuration of the component alone, the cutoffs of the labels over `𝒲(c)` (the failed ones above `Pw`, the others below), the density of the removed labels, and the constants of the sites that are removed. -/
def PhiF [LamR] (K Pw : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (c : (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : (P.cmp n sR hB).Om c) : ℂ :=
  let z : A0Var M → ℝ := fun u => if h : u ∈ lab (c.1.RN g.N g.bx g.ρf) then w.2 ⟨u, h⟩ else if u ∈ lab (c.1.WW g) then x u else 0
  P.Rgc n c.1 (conf (P.p.eh 0) P.rho z) w.1 K X *
    (((∏ u ∈ c.1.fl, (1 - chU Pw z u)) * (∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU Pw z u) * (∏ q ∈ c.1.RN g.N g.bx g.ρf, (1 + z (Sum.inl q) / P.rho)) *
      (∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹) * ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q) : ℝ) : ℂ)

/-! ## the local terms -/

/-- the terms of the first kind: at a cube the energy and the interaction minus their values at the vacuum, minus the second order part, minus the logarithm of the density of the label. -/
def VaF [LamR] (q : Cube M) (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) : ℝ :=
  (if q ∈ RR (famS P n σ) 0 then 0 else (P.Fh 0).mS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q + (P.Fh 0).WS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q - P.v0 q)
    - P.Qq q (fun u => if u ∈ (P.cmp n sR hB).HH σ then 0 else x u) - if q ∈ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf) then 0 else Real.log (1 + x (Sum.inl q) / P.rho)

/-- the terms of the second kind: what was taken out in the steps over a removed cube of the component `c`. -/
def VbF [LamR] (c : (P.cmp n sR hB).C) (q : Cube M) (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) : ℝ :=
  if c ∈ σ ∧ q ∈ c.1.RN g.N g.bx g.ρf then
    ∑ i ∈ range g.N, ∑ q₁ ∈ (HO (g := g) {c.1} i \ RR {c.1} (i + 1)).filter (fun q₁ => up M (i + 1) q₁ = q), (P.Fh 0).tS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) i q₁
  else 0

/-- the held data and the retained labels of a family are admissible: the family is separated, the conditions of the held data, on the unit lattice too, and the window `PL` of the retained labels over `𝒲`. -/
def admF [LamR] (K PL : ℝ) (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) : Prop :=
  (P.cmp n sR hB).Sep σ ∧ P.OKw K (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ x w) ∧ P.OKz K (famS P n σ) (cfgF P n σ x w) ∧ ∀ u ∈ lab ((P.cmp n sR hB).WW σ) \ (P.cmp n sR hB).HH σ, |x u| ≤ PL

/-! ## the structures of Sections 7 and 8 with these functions -/

/-- `L` and `E` are the local terms and the exponent of the model: `Pw` : the window of the unit labels, `κ'` : the rate of Section 8, `Ck` : the size of the terms of the first kind. -/
structure IsExp [LamR] (γ K Pw κ' Ck : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)) : Prop where
  Rm : L.Rm = fun c => c.1.RN g.N g.bx g.ρf
  tm : ∃ e : L.T ≃ (Cube M ⊕ (P.cmp n sR hB).C × Cube M), (∀ t q, e t = Sum.inl q → L.X t = {q} ∧ L.V t = VaF P n q ∧ ∀ σ, L.k σ t = Ck) ∧
    ∀ t c q, e t = Sum.inr (c, q) → L.X t = {q} ∧ L.V t = VbF P n c q ∧ ∀ σ, L.k σ t = if c ∈ σ ∧ q ∈ c.1.RN g.N g.bx g.ρf then Real.exp (-(γ / 200) * (K * P.LL 0)) else 0
  tot : ∀ σ x w, L.tot σ x w = ∑ q, VaF P n q σ x w + ∑ c, ∑ q, VbF P n c q σ x w
  Hs : E.Hs = P.HsF
  q0 : E.q0 = P.q0F
  Pw_eq : E.P = Pw
  Phi : E.Phi = PhiF P n K Pw X
  gS : E.gS = Sec6.dSing L
  gR : E.gR = Sec6.dRes L
  gT : E.gT = Sec6.dTie L κ'

/-! ## the common form of the lemmas from here on -/

/-- **the common form of the lemmas after the flow.** As `RPre`; then `δ₀ = x₀ 5^N` is given (at most `η₀`), then a constant `Ct` that may depend on it (all larger ones are allowed), then two positive numbers `a`, `b` that a later lemma asks for (the decay `κ₀` of Section 10, the smallness `τ`), then `l = LL 0` large. -/
def TPre [LamR] (C : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop) : Prop :=
  ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ A : RBase, A.OK → A.δ = δ → A.Mc = Mc → A.gM = gM → A.k = k → A.γ ≤ γ₀ → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ cR₀ : ℝ, 0 < cR₀ ∧ ∀ cR : ℝ, 0 < cR → cR ≤ cR₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ η₀ → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ Ct : ℝ, C₀ ≤ Ct → ∀ a b : ℝ, 0 < a → 0 < b → ∃ l₀ : ℝ, ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η₀ → P.p.xh 0 = δ₀ → l₀ ≤ P.LL 0 → C A K cR Ct a b P

/-- the window of the labels of the unit lattice, the larger window at which the local terms are bounded, the factor of one label difference. -/
def RPar.Pw : ℝ := P.LL 0 ^ 4
def RPar.PL (Ct : ℝ) : ℝ := Ct * P.Pw
def RPar.tht (Ct : ℝ) : ℝ := Ct * P.p.eh 0 ^ (1 / 3 : ℝ) * P.PL Ct

/-- the fine sites over a cube. -/
def ovC (z : Cube M) : Finset (Si (side M g.N)) := univ.filter fun x => up M g.N x = z
theorem ovC_ne (z : Cube M) : (if (ovC (g := g) z).Nonempty then ovC (g := g) z else univ).Nonempty := by
  split_ifs with h
  · exact h
  · exact ⟨fun _ => 0, Finset.mem_univ _⟩

/-- **L14 (start).** Labels `z` of the unit lattice: at most `PL` off the regions, held data that satisfy their conditions. The configurations of the labels, with switches for the regions in `J` (absent: the removed labels are 0) and for the labels of the cubes of `Z` (with any numbers `a` such that `a |z| ≤ E₀^(-1/2)`), are admissible at the height 0; without switches the references have the sizes `Usz`. -/
def StartF [LamR] : Prop := TPre fun A K cR Ct _ _ => fun {M _} _ {g} P => ∀ (K₁ J : Fam g), IsFam g (K₁ ∪ J) → Disjoint K₁ J → ∀ (w : Wd M) (z : A0Var M → ℝ),
  (∀ u, u ∉ (K₁ ∪ J).biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ P.PL Ct) → P.OKw K (K₁ ∪ J) w g.N 0 (conf (P.p.eh 0) P.rho z) → P.OKz K (K₁ ∪ J) (conf (P.p.eh 0) P.rho z) →
    (P.Adm K cR 1 0 (SysPt _) (K₁ ∪ J) ∅ w (fun _ _ => conf (P.p.eh 0) P.rho z) ∧ P.RefU K 0 (K₁ ∪ J) (conf (P.p.eh 0) P.rho z)) ∧
    ∀ Z : Finset (Cube M), (∀ c ∈ K₁ ∪ J, Disjoint Z (c.WW g)) → ∀ (a : ↥Z → ℝ) (ha : ∀ q, 1 ≤ a q) (hr : 0 ≤ A.γ / 3), (∀ (q : ↥Z) u, own u = q.1 → a q * |z u| ≤ (Real.sqrt (P.p.eh 0))⁻¹) →
      P.Adm K cR 1 0 (swL 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a (A.γ / 3) (fun q => ovC_ne q.1) ha hr).swi K₁ J w
        fun b k => conf (P.p.eh 0) P.rho fun u => if (∃ c : ↥J, k c = false ∧ u ∈ lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ own u = q.1 then 0 else z u

/-- what the observables may be: bounded measurable functions of the curvature that read the plaquettes with all corners in their box. -/
structure ObsX (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) : Prop where
  meas : ∀ i, Measurable (X i)
  bdd : ∀ i, ∃ C : ℝ, ∀ F, ‖X i F‖ ≤ C
  reads : ∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F'

/-- **T6.** The local terms and the exponent of the model exist (reads, measurability, windows). -/
def ExpEx [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ), ObsX (g := g) n X → ∀ κ' : ℝ,
  ∃ (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw κ' Ct X L E

/-- **T7, L15.** The bounds of the local terms at the window `PL`. -/
def LocHyp [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (κ' : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw κ' Ct X L E →
  IsAdm (P.cmp n sR hB) (P.PL Ct) (admF P n K (P.PL Ct)) ∧ L.Hyp (admF P n K (P.PL Ct)) (P.PL Ct) (4 * Ct) (P.tht Ct) (A.γ / 4000) 1 ∧
    ∀ σ, (P.cmp n sR hB).Sep σ → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → admF P n K (P.PL Ct) σ x w

/-- **T7'.** The integral of the model with the observables of `B` is the sum over the families of components with the marks `B`; the constant is the same for all `B`. -/
def IntSum [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ), ObsX (g := g) n X → ∀ (κ' : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw κ' Ct X L E →
  ∀ B : Finset (Fin 2), int0 (n := 5 * side M n) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (fun F => ∏ i ∈ B, X i F) = ∑ σ ∈ (P.cmp n sR hB).fam B, E.intStr σ

/-- **T8.** Convergence; `κ'` is a rate for which the bounds of Section 8 hold. -/
def ConvT [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ), ObsX (g := g) n X → ∀ (κ' : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw κ' Ct X L E → E.Conv

end

end PaperLean
