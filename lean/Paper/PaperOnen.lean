import PaperModG
import PaperSixE

/-!
# The density of one structure: intermediate statements (split of `OneStr`)

The fields of all heights are written over the configuration of the unit lattice with the held labels of a family and the live labels of every step (`fldV`). `StepVar` : one step in the held and live labels. `FactS`, `FactZ` : the factor of a joint structure is the product of the factors of its components and of the windows of the live sites. `TopSum` : the first step: the sum over the closed integer fields is a sum over the integers at the plaquettes of the components.
`HelVar` : the held variables of the components are the held variables of the family, step by step.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-! ## the variables of one step -/

/-- the held variables of the step from the height `h+1` to `h` for a held set `H`, their measure, and the held labels that they give (0 elsewhere). -/
abbrev HX (h : ℕ) (H : Finset (Si (side M (h + 1)))) : Type := ({x : Si (side M (h + 1)) // x ∈ H} → ℂ) × ({b : frB (side M h) // b.1.1 ∈ H} → ℝ)
def mHX (h : ℕ) (H : Finset (Si (side M (h + 1)))) : Measure (HX h H) :=
  (volume : Measure ({x : Si (side M (h + 1)) // x ∈ H} → ℂ)).prod (Measure.pi fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
def exH {h : ℕ} {H : Finset (Si (side M (h + 1)))} (q : HX h H) : (Si (side M (h + 1)) → ℂ) × (frB (side M h) → ℝ) :=
  (fun x => if e : x ∈ H then q.1 ⟨x, e⟩ else 0, fun b => if e : b.1.1 ∈ H then q.2 ⟨b, e⟩ else 0)

/-- the live labels of the step, and their extension by 0. -/
abbrev LX (h : ℕ) (H : Finset (Si (side M (h + 1)))) : Type := {u : Lb (side M h) // cbL u ∉ H} → ℝ
def exL {h : ℕ} {H : Finset (Si (side M (h + 1)))} (v : LX h H) : Lb (side M h) → ℝ := fun u => if e : cbL u ∉ H then v ⟨u, e⟩ else 0

/-- the configuration of the height `h+1` over `y` with held variables `q` and live labels `v`. -/
def RPar.cnX [LamR] (h : ℕ) (H : Finset (Si (side M (h + 1)))) (y : Yy (side M h)) (p : HX h H × LX h H) : Yy (side M (h + 1)) :=
  P.p.cnf h (P.s h) P.c₇ H (fun i => if e : i = h then e ▸ exH p.1 else (fun _ => 0, fun _ => 0)) y (exL p.2)

/-- the windows of the live sites: as in the sum over structures, and as in `GG`. -/
def RPar.wnS [LamR] (K : ℝ) (h : ℕ) (H : Finset (Si (side M (h + 1)))) (Y : Yy (side M (h + 1))) (y : Yy (side M h)) : ℝ := ∏ x ∈ univ \ H, P.winL h (K ^ 2 * P.pk (h + 1)) Y y x
def RPar.wnG (h : ℕ) (H : Finset (Si (side M (h + 1)))) (y : Yy (side M h)) (l : Lb (side M h) → ℝ) : ℝ := ∏ x ∈ univ \ H, if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x l else 0

/-- **One step in the held and live labels** (`CoordRaw` and the change of variables `z = zc + l`, `θ = tc + e l` at the live labels): an identity of measures on the configurations of the height `h+1`, for every configuration `y` of the height `h` and every held set that is a union of blocks over `R`. The window makes the box of the angles harmless. -/
def StepVar [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (R : Finset (Si (side M h))) (H : Finset (Si (side M (h + 1)))), (∀ x, x ∈ H ↔ bl (n := side M h) x ∈ R) → ∀ y : Yy (side M h),
  Measure.map (fun Y : Yy (5 * side M h) => eff y Y) ((volY (5 * side M h)).withDensity fun Y => ENNReal.ofReal (P.wnS K h H (eff y Y) y)) =
    ENNReal.ofReal ((P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ R).card)) • Measure.map (P.cnX h H y) (((mHX h H).prod (volume : Measure (LX h H))).withDensity fun p => ENNReal.ofReal (P.wnG h H y (exL p.2)))

/-- where the windows of `GG` are not 0 the windows of the sum over structures are 1 (the angles of the live labels lie in the box, the configuration is axial). -/
def WinEq [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (R : Finset (Si (side M h))) (H : Finset (Si (side M (h + 1)))), (∀ x, x ∈ H ↔ bl (n := side M h) x ∈ R) → ∀ (y : Yy (side M h)) (p : HX h H × LX h H),
  P.wnG h H y (exL p.2) ≠ 0 → P.wnS K h H (P.cnX h H y p) y = 1

/-! ## the fields of a family -/

/-- the fields of all heights over `y` with the held labels `W` of the family and the live labels `v`. -/
def RPar.fldV [LamR] (σ : Fam g) (W : Wd M) (y : Yy (side M 0)) (v : ∀ i, Lb (side M i) → ℝ) : (i : ℕ) → Yy (side M i)
  | 0 => y
  | i + 1 => P.cn i σ (RPar.fldV σ W y v i) W (v i)

variable (n : ℕ) (c : Str g.p) (y : Yy (side M 0)) (w : HV n c)

/-- the factors of a component at a step `h < n`: the kernels at its removed coarse sites; the factor of its structure and the conditions left by the step before. -/
def RPar.kC [LamR] (h : ℕ) : ℝ := ∏ y₁ ∈ RR (g := g) {c} h, Real.pi⁻¹ * Real.exp (-kerX (n := side M h) (P.fldC n c y w h) (P.fldC n c y w (h + 1)) y₁)
def RPar.tC [LamR] (K : ℝ) (h : ℕ) : ℝ := ((g.p h).geo (RR (g := g) {c} (h + 1))).Theta (P.numC n c y w K h (P.chiS h (P.fldC n c y w (h + 1)) (P.fldC n c y w h).1) fun _ => 1) (c.t h) *
  if ∀ e : EC (side M (h + 1)), Disjoint (crn e) (Dps c (h + 1)) → (¬ Disjoint (crn e) (RR (g := g) {c} (h + 1)) ∨ toE (n := side M h) e ∈ (c.t h).1) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) (P.fldC n c y w (h + 1)) e then 1 else 0

/-- the factor of a component at the first step: observables, energies, closedness, the factor of its structure (K1, K2, K2', K3 and the last part of K5). -/
def RPar.zC [LamR] (K : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) : ℂ :=
  let Y := P.fldC n c y w (n + 1)
  let R := RR (g := g) {c}
  (∏ i ∈ c.mks, X i (P.ftr n c y w)) * ((
    Real.exp (-∑ q ∈ R (n + 1), (1 / 2 * ∑ μ : Fin 3, ‖covD (cl (m := side M (n + 1)) Y.2) Y.1 (q, μ)‖ ^ 2 + lamR * P.p.e₀ ^ 2 * (‖Y.1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 +
        1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = q), P.ftr n c y w r ^ 2 + P.μ₀ * (P.p.e₀ ^ 2 * ‖Y.1 q‖ ^ 2 - P.p.x₀ ^ 2))
      - 1 / 2 * ∑ q ∈ (Pfc n c).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ R (n + 1)), (P.ftr n c y w q ^ 2 - P.fpr n c y w q ^ 2)) *
    (if ∀ x : Si (5 * side M n), hasF (Pfc n c) x → HiggsIF.dPlaq (P.mfd n c y w) x = 0 then 1 else 0) *
    ((g.p n).geo (R (n + 1))).Theta (P.numC n c y w K n
      (fun e => match e with
        | Sum.inr (Sum.inr (Sum.inr q)) => if |P.ftr n c y w q| ≤ P.pk (n + 1) then 1 else 0
        | e => P.chiS n Y (P.fldC n c y w n).1 e)
      fun V => if ∀ q ∈ Pfc n c, (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∈ ((g.p n).geo (R (n + 1))).EE → (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∉ V → P.ftr n c y w q = P.fpr n c y w q then 1 else 0) (c.t n) : ℝ) : ℂ)

/-- the conditions left on the unit lattice near the component (last part of K6). -/
def RPar.uC (K : ℝ) : ℝ := if ∀ e : EC (side M 0), Disjoint (crn e) (Dps c 0) → ¬ Disjoint (crn e) (ovR 0 c) → P.cdc 0 (2 * K * P.pk 1) y e then 1 else 0

/-- the region factor is the product of these factors. -/
theorem Rgc_eq [LamR] (K : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) : P.Rgc n c y w K X = P.zC n c y w K X * ((((∏ h ∈ range (n + 1), P.kC n c y w h) * ∏ h ∈ range n, P.tC n c y w K h) * P.uC c y K : ℝ) : ℂ) := by
  have key : ∀ (A : ℂ) (a b k t d u z : ℝ), A * ((a * b * k * t * d * u * z : ℝ) : ℂ) = A * ((a * b * d : ℝ) : ℂ) * ((k * (t * u) * z : ℝ) : ℂ) := fun A a b k t d u z => by push_cast; ring
  have h1 : ∏ h ∈ range n, P.tC n c y w K h = (∏ h ∈ range n, ((g.p h).geo (RR (g := g) {c} (h + 1))).Theta (P.numC n c y w K h (P.chiS h (P.fldC n c y w (h + 1)) (P.fldC n c y w h).1) fun _ => 1) (c.t h)) *
      ∏ h ∈ range n, (if ∀ e : EC (side M (h + 1)), Disjoint (crn e) (Dps c (h + 1)) → (¬ Disjoint (crn e) (RR (g := g) {c} (h + 1)) ∨ toE (n := side M h) e ∈ (c.t h).1) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) (P.fldC n c y w (h + 1)) e then 1 else 0) := prod_mul_distrib
  rw [h1]
  exact key _ _ _ _ _ _ _ _

/-- the held variables of a component with other integers. -/
def seI {n : ℕ} {c : Str g.p} (w : HV n c) (l : {q : Pl (5 * side M n) // q ∈ Pfc n c} → ℤ) : HV n c := (w.1, l)

/-- **the factor of a joint structure at a step `h < n`** is the product of the factors of its components, times the windows of the live sites; for all held and live labels. -/
def FactS [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ σ : Fam g, IsFam g σ → ∀ (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1) (v : ∀ i, Lb (side M i) → ℝ),
  let s := Str.joinF σ
  let Y := P.fldV σ (glu n σ w) y v
  (∀ h, h < n → P.thS K h (RRs s (h + 1)) (Dps s (h + 1)) (s.t h) (Y (h + 1)) (Y h) = (∏ c : ↥σ, P.tC n c.1 y (w c) K h) * P.wnS K h (HO σ h) (Y (h + 1)) (Y h)) ∧
  ∀ h, h ≤ n → ∏ y₁ ∈ RR σ h, (Real.pi⁻¹ * Real.exp (-kerX (n := side M h) (Y h) (Y (h + 1)) y₁)) = ∏ c : ↥σ, P.kC n c.1 y (w c) h

/-- **the conditions left on the unit lattice**: where the labels away from the regions are at most `Pw` only the elements near the regions are left. -/
def FactU [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ Pw : ℝ, 1 ≤ Pw → 4 * Pw ≤ 2 * K * P.pk 1 → P.p.xh 0 + P.p.eh 0 * Pw ≤ 1 → Real.sqrt (P.p.eh 0) ≤ P.p.xh 0 →
  ∀ σ : Fam g, IsFam g σ → ∀ x : NewLeanP5.A0Var M → ℝ, (∀ u, -P.rho < x (Sum.inl u)) → (∀ b, -(Real.pi / P.p.eh 0) < x (Sum.inr b) ∧ x (Sum.inr b) ≤ Real.pi / P.p.eh 0) →
    (∀ u, u ∉ ShipGas.lab ((Str.joinF σ).RN g.N g.bx g.ρf) → |x u| ≤ Pw) → P.omW K 0 (Dps (Str.joinF σ) 0) (conf (P.p.eh 0) P.rho x) = ∏ c : ↥σ, P.uC c.1 (conf (P.p.eh 0) P.rho x) K

/-- **the first step**: for all held and live labels the sum over the closed integer fields of the weight, the observables and the factor of the joint structure is a constant, times the weight of the live part, times the windows of the live sites, times the sum over the integers of the components of the product of their factors. The same with absolute values, as sums in `[0, ∞]`. -/
def TopSum [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ,
  (∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F') →
    ∀ σ : Fam g, IsFam g σ → ∀ (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1) (v : ∀ i, Lb (side M i) → ℝ),
      let s := Str.joinF σ
      let Y := P.fldV σ (glu n σ w) y v
      let C : ℝ := Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (5 * side M n))) * Real.exp (-∑ q ∈ univ \ RR σ (n + 1), ((P.topF (n + 1)).mS σ (Y (n + 1)) (glu n σ w) q + (P.topF (n + 1)).WS σ (Y (n + 1)) (glu n σ w) q)) *
        P.wnS K n (HO σ n) (Y (n + 1)) (Y n)
      let A : Cl (5 * side M n) → ℂ := fun m => (wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (Y (n + 1)) (curvC (n := 5 * side M n) P.p.e₀ (Y (n + 1)).2 m.1) : ℂ) * (∏ i ∈ s.mks, X i (curvC (n := 5 * side M n) P.p.e₀ (Y (n + 1)).2 m.1)) *
        ((P.thZ K n (RRs s (n + 1)) (s.t n) (Y (n + 1)) m (Y n) : ℝ) : ℂ)
      let B : (∀ c : ↥σ, {q : Pl (5 * side M n) // q ∈ Pfc n c.1} → ℤ) → ℂ := fun l => ∏ c : ↥σ, P.zC n c.1 y (seI (w c) (l c)) K X
      (∑' m, A m = (C : ℂ) * ∑' l, B l) ∧ ∑' m, ‖A m‖ₑ = ENNReal.ofReal C * ∑' l, ‖B l‖ₑ

/-- **the held variables of the components are the held variables of the family**, step by step, with the integers of the components: a map that preserves the measures and gives the same held labels. -/
def HelVar : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (n : ℕ), g.N = n + 1 → ∀ σ : Fam g, IsFam g σ →
  ∃ f : (∀ c : ↥σ, HV n c.1) ≃ᵐ (∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) × (∀ c : ↥σ, {q : Pl (5 * side M n) // q ∈ Pfc n c.1} → ℤ),
    MeasurePreserving f (Measure.pi fun c : ↥σ => mHV n c.1) ((Measure.pi fun h : Fin (n + 1) => mHX (h : ℕ) (HO σ h)).prod Measure.count) ∧
    (∀ w c, (f w).2 c = (w c).2) ∧ (∀ w l, f (fun c => seI (w c) (l c)) = ((f w).1, l)) ∧ ∀ w (h : Fin (n + 1)), exH ((f w).1 h) = glu n σ w h

end

end PaperLean
