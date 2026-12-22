import PaperAdmF
import PaperFirst
import PaperChnW
import PaperUnitProof
import PaperStrcProof

/-!
# The model as a scheme of steps, and the density of one structure (T1 to T5)

`thS`, `thZ`, `omW` : the factor of a structure of a step (cutoffs of the elements, windows of the sites relative to the centre, conditions on the new field), and what is left on the new field. `SchLaw` : the factors are admissible in the representation and sum to the window (T3). `SumStr` : the integral of the model is the sum over all structures (T4). `OneStr` : the density of a structure is a
constant times the integral over the held variables of the product of the region factors `Rgc` and the integral `GG` over the live variables (T5). The first step goes from the height `n+1 = N` to `n` and carries the integer field.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

/-! ## elements of a lattice, conditions -/

/-- sites, bonds, plaquettes; their corners; as elements of the step above. -/
abbrev EC (n : ℕ) := Si n ⊕ Bo n ⊕ Pl n
def crn {n : ℕ} [NeZero n] : EC n → Finset (Si n)
  | Sum.inl x => {x}
  | Sum.inr (Sum.inl b) => {b.1, b.1 + ev n b.2}
  | Sum.inr (Sum.inr q) => {q.1, q.1 + ev n q.2.1.1, q.1 + ev n q.2.1.2, q.1 + ev n q.2.1.1 + ev n q.2.1.2}
def toE {n : ℕ} : EC (5 * n) → El n
  | Sum.inl x => Sum.inl x
  | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr (Sum.inl b))
  | Sum.inr (Sum.inr q) => Sum.inr (Sum.inr (Sum.inr q))

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-- the condition of a site, bond, plaquette of the lattice of height `i` with the threshold `t`. -/
def RPar.cdc (i : ℕ) (t : ℝ) (Y : Yy (side M i)) : EC (side M i) → Prop
  | Sum.inl x => P.p.cndX i t Y x
  | Sum.inr (Sum.inl b) => cndB t Y b
  | Sum.inr (Sum.inr q) => cndP (P.p.eh i) t Y q

/-! ## the numbers of a step (T1) -/

/-- the window of a site: the data of the new field are regular around its block, and its labels relative to the centre are at most `t`. -/
def RPar.winL [LamR] (h : ℕ) (t : ℝ) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (x : Si (side M (h + 1))) : ℝ :=
  if P.p.Rgl h (P.s h) P.c₇ Y' (bl (n := side M h) x) ∧ P.p.labLe h (P.s h) P.c₇ t Y Y' x then 1 else 0

/-- the cutoffs of a step; in the first step the plaquettes are tested with the true curvature. -/
def RPar.chiS (h : ℕ) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ) (e : El (side M h)) : ℝ := if P.p.cnd h (P.pk (h + 1)) Y ψ e then 1 else 0
def RPar.chiZ (h : ℕ) (Y : Yy (side M (h + 1))) (m : Pl (5 * side M h) → ℤ) (ψ : Si (side M h) → ℂ) : El (side M h) → ℝ
  | Sum.inr (Sum.inr (Sum.inr q)) => if |curvC (n := 5 * side M h) P.p.e₀ Y.2 m q| ≤ P.pk (h + 1) then 1 else 0
  | e => P.chiS h Y ψ e

/-- the numbers of the module `PaperThree` for a step: cutoffs `chi`, windows `K² p`, small windows `K p`, and a factor `W'`. -/
def RPar.numS [LamR] (K : ℝ) (h : ℕ) (chi : El (side M h) → ℝ) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (W' : Finset (El (side M h)) → ℝ) : Geo.Num (El (side M h)) (g.p h).Q where
  chi := chi
  w := fun _ q => ∏ x ∈ univ.filter (fun x => (g.p h).pav x = q), P.winL h (K ^ 2 * P.pk (h + 1)) Y Y' x
  s := fun _ q => ∏ x ∈ univ.filter (fun x => (g.p h).pav x = q), P.winL h (K * P.pk (h + 1)) Y Y' x
  W' := W'

/-- the deep sites under the older removed set `Rm` and the violated elements `V`. -/
def dpV (h : ℕ) (Rm : Finset (Si (side M (h + 1)))) (V : Finset (El (side M h))) : Finset (Si (side M h)) :=
  (univ.filter fun x : Si (side M (h + 1)) => (g.p h).pav x ∈ ((g.p h).geo Rm).dil 1 (((g.p h).geo Rm).AA V)).image (bl (n := side M h))

/-- what a step leaves on the new field of the height `i`: the conditions with `2 K p_(i+1)` of all elements without a corner among the deep sites. -/
def RPar.omW (K : ℝ) (i : ℕ) (Dp : Finset (Si (side M i))) (Y : Yy (side M i)) : ℝ :=
  if ∀ e : EC (side M i), Disjoint (crn e) Dp → P.cdc i (2 * K * P.pk (i + 1)) Y e then 1 else 0

/-- the factor of a structure `t` of the step from the height `h+1` to `h`: the factor of `PaperThree` without `W'`, times those conditions left by the step before that are not implied by cutoffs. -/
def RPar.thS [LamR] (K : ℝ) (h : ℕ) (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) : ℝ :=
  if ((g.p h).geo Rm).IsStr t then ((g.p h).geo Rm).Theta (P.numS K h (P.chiS h Y Y'.1) Y Y' fun _ => 1) t *
    (if ∀ e : EC (side M (h + 1)), Disjoint (crn e) Dp → (¬ Disjoint (crn e) Rm ∨ toE (n := side M h) e ∈ t.1) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) Y e then 1 else 0) else 0

/-- the integer `l'` of a plaquette vanishes: the true curvature is the principal one. -/
def RPar.lz (h : ℕ) (Y : Yy (side M (h + 1))) (m : Pl (5 * side M h) → ℤ) (q : Pl (5 * side M h)) : Prop :=
  curvC (n := 5 * side M h) P.p.e₀ Y.2 m q = Complex.arg (plaqU (cl (m := 5 * side M h) Y.2) q) / P.p.e₀

/-- the factor of a structure of the first step. -/
def RPar.thZ [LamR] (K : ℝ) (h : ℕ) (Rm : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (Y : Yy (5 * side M h)) (m : Cl (5 * side M h)) (Y' : Yy (side M h)) : ℝ :=
  if ((g.p h).geo Rm).IsStr t then ((g.p h).geo Rm).Theta (P.numS K h (P.chiZ h Y m.1 Y'.1) Y Y'
    fun V => if ∀ q : Pl (5 * side M h), (Sum.inr (Sum.inr (Sum.inr q)) : El (side M h)) ∈ ((g.p h).geo Rm).EE → (Sum.inr (Sum.inr (Sum.inr q)) : El (side M h)) ∉ V → P.lz h Y m.1 q then 1 else 0) t else 0

/-- **T2, T3: the scheme.** The factors are admissible for the representation; the sum over the structures of a step is the window left by the step before; in the first step it is 1. -/
def SchLaw [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P =>
  (∀ h, h < g.N → ∀ (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)), Fac (n := side M h) (P.thS K h Rm Dp t)) ∧
  (∀ i, i < g.N → ∀ Dp : Finset (Si (side M i)), Measurable (P.omW K i Dp) ∧ GInv (P.omW K i Dp)) ∧
  (∀ h, h + 1 < g.N → ∀ (Rm Dp : Finset (Si (side M (h + 1)))) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ),
    ∑ t : Trip (g.p h), P.thS K h Rm Dp t Y (ψ, avuC (n := side M h) Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC (n := side M h) Y.2) = P.omW K (h + 1) Dp Y) ∧
  ∀ h, h + 1 = g.N →
    (∃ σ : (Si (5 * side M h) → Circle) → Yy (5 * side M h) → Cl (5 * side M h) ≃ Cl (5 * side M h), (∀ lam Y m, curvC P.p.e₀ (guC lam Y.2) (σ lam Y m).1 = curvC P.p.e₀ Y.2 m.1) ∧
      ∀ (Rm : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)), FacZ σ (P.thZ K h Rm t)) ∧
    ∀ (Rm : Finset (Si (side M (h + 1)))) (Y : Yy (5 * side M h)) (m : Cl (5 * side M h)) (ψ : Si (side M h) → ℂ),
      ∑ t : Trip (g.p h), P.thZ K h Rm t Y m (ψ, avuC Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC Y.2) = 1

/-! ## the sum over structures (T4) -/

/-- the removed sets and the deep sites of a structure. -/
def RRs (s : Str g.p) (i : ℕ) : Finset (Si (side M i)) := s.R g.N g.bx i
def Dps (s : Str g.p) (i : ℕ) : Finset (Si (side M i)) := dpV (g := g) i (RRs s (i + 1)) (s.t i).1

/-- the density on the unit lattice after the steps below the height `j`, with the triples of `s`. -/
def RPar.dnsS [LamR] (K : ℝ) (s : Str g.p) : (j : ℕ) → (Yy (side M j) → ℂ) → Yy (side M 0) → ℂ
  | 0, G => G
  | j + 1, G => RPar.dnsS K s j (stepOp (n := side M j) G (P.thS K j (RRs s (j + 1)) (Dps s (j + 1)) (s.t j)))

/-- the function on the lattice of height `n` that the first step leaves: the weight of the model times a function `X` of the curvature. -/
def RPar.fstS [LamR] (K : ℝ) (s : Str g.p) (n : ℕ) (X : (Pl (5 * side M n) → ℝ) → ℂ) : Yy (side M n) → ℂ :=
  stepOpZ (n := side M n) (fun Y m => (wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Y (curvC P.p.e₀ Y.2 m.1) : ℂ) * X (curvC P.p.e₀ Y.2 m.1)) (P.thZ K n (RRs s (n + 1)) (s.t n))

/-- the cutoffs of the unit lattice. -/
def chU (Pw : ℝ) (x : NewLeanP5.A0Var M → ℝ) (u : NewLeanP5.A0Var M) : ℝ := if |x u| ≤ Pw then 1 else 0

/-- the vacuum value of the modulus on the unit lattice: `ρ = δ₀ / E₀`. -/
def RPar.rho : ℝ := P.p.xh 0 / P.p.eh 0

/-- **T4.** The integral of the model with observables in the boxes of `B` is the sum over the valid structures with the marks `B`. -/
def SumStr [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ Pw : ℝ, 0 < Pw → ∀ X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ, (∀ i, Measurable (X i) ∧ ∃ C : ℝ, ∀ F, ‖X i F‖ ≤ C) → ∀ B : Finset (Fin 2),
  int0 (n := 5 * side M n) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (fun F => ∏ i ∈ B, X i F) =
    ∑ᶠ s ∈ {s : Str g.p | s.Valid g.N g.bx ∧ s.mks = B}, ∫ x in rangeL (n := M) (P.p.eh 0) P.rho,
      ((labD (P.p.eh 0) P.rho x * (∏ u ∈ s.fl, (1 - chU Pw x u)) * (∏ u ∈ univ \ s.fl, chU Pw x u) * P.omW K 0 (Dps s 0) (conf (P.p.eh 0) P.rho x) : ℝ) : ℂ) *
        P.dnsS K s n (P.fstS K s n fun F => ∏ i ∈ B, X i F) (conf (P.p.eh 0) P.rho x)

/-! ## the held variables and the region factors (T5) -/

/-- the plaquettes of a component with a free integer: violated in the first step, or with a corner in a box of the component. -/
def Pfc (n : ℕ) (c : Str g.p) : Finset (Pl (5 * side M n)) :=
  univ.filter fun q => (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∈ (c.t n).1 ∨ ¬ Disjoint (crn (Sum.inr (Sum.inr q) : EC (5 * side M n))) (RR (g := g) {c} (n + 1))

/-- the held variables of a component: for every step a complex number for every held site and an angle for every free bond that starts there; an integer for every plaquette of `Pfc`. -/
abbrev HV (n : ℕ) (c : Str g.p) : Type :=
  (∀ h : Fin (n + 1), ({x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h} → ℂ) × ({b : frB (side M h) // b.1.1 ∈ HO (g := g) {c} h} → ℝ)) × ({q : Pl (5 * side M n) // q ∈ Pfc n c} → ℤ)

/-- their measure: Lebesgue measure, the uniform probability measure on `(-π, π]`, the counting measure. -/
def mHV (n : ℕ) (c : Str g.p) : Measure (HV n c) :=
  (Measure.pi fun _ => (volume : Measure _).prod (Measure.pi fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))).prod (Measure.pi fun _ => Measure.count)

/-- the held labels of a component, and of a family, as held labels of all steps (0 where nothing is held; the held sets of different components are disjoint). -/
def gluc (n : ℕ) (c : Str g.p) (w : HV n c) : Wd M := fun h =>
  (fun x => if e : h < n + 1 ∧ x ∈ HO (g := g) {c} h then (w.1 ⟨h, e.1⟩).1 ⟨x, e.2⟩ else 0,
    fun b => if e : h < n + 1 ∧ b.1.1 ∈ HO (g := g) {c} h then (w.1 ⟨h, e.1⟩).2 ⟨b, e.2⟩ else 0)
def glu (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) : Wd M := fun h =>
  (fun x => ∑ c : ↥σ, (gluc n c.1 (w c) h).1 x, fun b => ∑ c : ↥σ, (gluc n c.1 (w c) h).2 b)

variable (n : ℕ) (c : Str g.p) (y : Yy (side M 0)) (w : HV n c)

/-- the configurations of all heights on the held sites of the component `c` (elsewhere the centre, which is not used). -/
def RPar.fldC [LamR] : (i : ℕ) → Yy (side M i)
  | 0 => y
  | i + 1 => P.cn i {c} (RPar.fldC i) (gluc n c w) 0

/-- principal and true curvature at the finest level; the integer field. -/
def RPar.fpr [LamR] (q : Pl (5 * side M n)) : ℝ := Complex.arg (plaqU (cl (m := 5 * side M n) (P.fldC n c y w (n + 1)).2) q) / P.p.e₀
def RPar.ftr [LamR] (q : Pl (5 * side M n)) : ℝ := P.fpr n c y w q + 2 * Real.pi / P.p.e₀ * (if h : q ∈ Pfc n c then (w.2 ⟨q, h⟩ : ℝ) else 0)
def RPar.mfd [LamR] (q : Pl (5 * side M n)) : ℤ := round ((P.ftr n c y w q - curvC (n := 5 * side M n) P.p.e₀ (P.fldC n c y w (n + 1)).2 (fun _ => 0) q) * P.p.e₀ / (2 * Real.pi))

/-- the 3-cube at `x` has a face in the set `S`. -/
def hasF {m : ℕ} [NeZero m] (S : Finset (Pl m)) (x : Si m) : Prop := ∃ q ∈ S, q.1 = x ∨ ∃ ν : Fin 3, ν ≠ q.2.1.1 ∧ ν ≠ q.2.1.2 ∧ q.1 = x + ev m ν

/-- the numbers of a step for the component alone, with the windows 1 outside the removed set. -/
def RPar.numC [LamR] (K : ℝ) (h : ℕ) (chi : El (side M h) → ℝ) (W' : Finset (El (side M h)) → ℝ) : Geo.Num (El (side M h)) (g.p h).Q :=
  let x := P.numS K h chi (P.fldC n c y w (h + 1)) (P.fldC n c y w h) W'
  { x with w := fun V q => if q ∈ ((g.p h).geo (RR (g := g) {c} (h + 1))).rem' (c.t h).1 (c.t h).2.1 (c.t h).2.2 then x.w V q else 1 }

/-- **the region factor of a component**: observables of its boxes; the energy with the true curvature in the boxes, the difference of true and principal curvature energy at the other plaquettes with a free integer; closedness of the integer field; the kernels over the removed coarse sites; the factors of the steps; the conditions left on the new fields. -/
def RPar.Rgc [LamR] (K : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) : ℂ :=
  let Y := P.fldC n c y w (n + 1)
  let R := RR (g := g) {c}
  (∏ i ∈ c.mks, X i (P.ftr n c y w)) * ((
    -- K2, K2'
    Real.exp (-∑ q ∈ R (n + 1), (1 / 2 * ∑ μ : Fin 3, ‖covD (cl (m := side M (n + 1)) Y.2) Y.1 (q, μ)‖ ^ 2 + lamR * P.p.e₀ ^ 2 * (‖Y.1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 +
        1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = q), P.ftr n c y w r ^ 2 + P.μ₀ * (P.p.e₀ ^ 2 * ‖Y.1 q‖ ^ 2 - P.p.x₀ ^ 2))
      - 1 / 2 * ∑ q ∈ (Pfc n c).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ R (n + 1)), (P.ftr n c y w q ^ 2 - P.fpr n c y w q ^ 2)) *
    -- K3
    (if ∀ x : Si (5 * side M n), hasF (Pfc n c) x → HiggsIF.dPlaq (P.mfd n c y w) x = 0 then 1 else 0) *
    -- K4
    (∏ h ∈ range (n + 1), ∏ y₁ ∈ R h, Real.pi⁻¹ * Real.exp (-kerX (n := side M h) (P.fldC n c y w h) (P.fldC n c y w (h + 1)) y₁)) *
    -- K5
    (∏ h ∈ range n, ((g.p h).geo (R (h + 1))).Theta (P.numC n c y w K h (P.chiS h (P.fldC n c y w (h + 1)) (P.fldC n c y w h).1) fun _ => 1) (c.t h)) *
    ((g.p n).geo (R (n + 1))).Theta (P.numC n c y w K n
      (fun e => match e with
        | Sum.inr (Sum.inr (Sum.inr q)) => if |P.ftr n c y w q| ≤ P.pk (n + 1) then 1 else 0
        | e => P.chiS n Y (P.fldC n c y w n).1 e)
      fun V => if ∀ q ∈ Pfc n c, (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∈ ((g.p n).geo (R (n + 1))).EE → (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∉ V → P.ftr n c y w q = P.fpr n c y w q then 1 else 0) (c.t n) *
    -- K6
    (∏ h ∈ range n, if ∀ e : EC (side M (h + 1)), Disjoint (crn e) (Dps c (h + 1)) → (¬ Disjoint (crn e) (R (h + 1)) ∨ toE (n := side M h) e ∈ (c.t h).1) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) (P.fldC n c y w (h + 1)) e then 1 else 0) *
    (if ∀ e : EC (side M 0), Disjoint (crn e) (Dps c 0) → ¬ Disjoint (crn e) (ovR 0 c) → P.cdc 0 (2 * K * P.pk 1) y e then 1 else 0) : ℝ) : ℂ)

/-- **T5.** The density of a valid structure at almost every configuration of the unit lattice whose labels away from its regions are at most `Pw`: a constant, times the integral over the held variables of the product of the region factors and the integral `GG` over the live variables. -/
def OneStr [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ Pw : ℝ, 1 ≤ Pw → 4 * Pw ≤ 2 * K * P.pk 1 → P.p.xh 0 + P.p.eh 0 * Pw ≤ 1 → Real.sqrt (P.p.eh 0) ≤ P.p.xh 0 →
  ∀ X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ, (∀ i, Measurable (X i) ∧ (∃ C : ℝ, ∀ F, ‖X i F‖ ≤ C) ∧ ∀ F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F') →
    ∀ σ : Fam g, IsFam g σ → let s := Str.joinF σ
      ∀ᵐ x ∂((volume : Measure (NewLeanP5.A0Var M → ℝ)).restrict (rangeL (n := M) (P.p.eh 0) P.rho)), (∀ u, u ∉ ShipGas.lab (s.RN g.N g.bx g.ρf) → |x u| ≤ Pw) →
        let y : Yy (side M 0) := conf (P.p.eh 0) P.rho x
        Integrable (fun w : ∀ c : ↥σ, HV n c.1 => (∏ c : ↥σ, P.Rgc n c.1 y (w c) K X) * ((P.GG σ (glu n σ w) g.N 0 y : ℝ) : ℂ)) (Measure.pi fun c : ↥σ => mHV n c.1) ∧
        (P.omW K 0 (Dps s 0) y : ℂ) * P.dnsS K s n (P.fstS K s n fun F => ∏ i ∈ s.mks, X i F) y =
          ((Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (5 * side M n))) * ∏ h ∈ range g.N, (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR σ h).card) : ℝ) : ℂ) *
            ∫ w : (∀ c : ↥σ, HV n c.1), (∏ c : ↥σ, P.Rgc n c.1 y (w c) K X) * ((P.GG σ (glu n σ w) g.N 0 y : ℝ) : ℂ) ∂(Measure.pi fun c : ↥σ => mHV n c.1)

/-- **T5'.** If the conditions hold at the elements of the unit lattice near the regions (as far as the centres read), nonvanishing region factors imply the conditions of the held data; the region factor reads the configuration of the unit lattice near its region only; it is measurable. -/
def HeldOK [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ, (∀ i, Measurable (X i)) →
  (∀ σ : Fam g, IsFam g σ → ∀ (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1),
    (∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, NewLeanP5.dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e) →
    (∀ c : ↥σ, P.Rgc n c.1 y (w c) K X ≠ 0) → P.OKw K σ (glu n σ w) g.N 0 y ∧ P.OKz K σ y) ∧
  ∀ c : Str g.p, IsComp g c → (∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, NewLeanP5.dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X) ∧
    Measurable fun z : Yy (side M 0) × HV n c => P.Rgc n c z.1 z.2 K X

end

end PaperLean
