import PaperExpG
import PaperEnerProof
import PaperDatF
import PaperShp
import PaperPar

/-!
# Theorem C (T9 to T15)

For a family `σ` of separated components, labels `x` and held variables `w`: `tow` is the tower of centres over the configuration of the unit lattice; `Etw` its energy outside the boxes. `Unroll` : the energies of all functions with regions add up to the energy of the tower (T10 (i)). `InterBd`, `FarTot` : the interactions against the vacuum. `EnLow` : the energy pays for the origins and for the labels (T10 (iii) to (v)). `PtBd` : the pointwise bound of the
factors of the components (T9, T10). `KepInt` : the integral over the held variables of what is kept (T11). `ThmC0` : the pinned mass before the sum over the shapes (T12). `PriceC` : prices of the components and the sum over the shapes (T13, T14). `FormH` : the form of the unit lattice (T15).
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas ShipMain
open RecB.GenPK80.GTiIface (dVar)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-! ## the energy of the tower -/

/-- the energy of the tower outside the boxes: the finest level and the kernels of all steps at the sites that are not removed. -/
def RPar.Etw [LamR] (σ : Fam g) (w : Wd M) (y₀ : Yy (side M 0)) : ℝ :=
  ∑ q ∈ univ \ RR σ g.N, (P.Fh g.N).mS σ (P.tow σ w y₀ g.N) w q + ∑ h ∈ range g.N, ∑ y₁ ∈ univ \ RR σ h, kerX (P.tow σ w y₀ h) (P.tow σ w y₀ (h + 1)) y₁

/-- **T10 (i).** All energies and interactions at the height 0, with those that were taken out, are the energy of the tower and the interactions along the tower. -/
def Unroll [LamR] : Prop := ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g) (σ : Fam g), IsFam g σ → ∀ (w : Wd M) (y₀ : Yy (side M 0)),
  ∑ q ∈ univ \ RR σ 0, ((P.Fh 0).mS σ y₀ w q + (P.Fh 0).WS σ y₀ w q) + ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh 0).tS σ y₀ w i q =
    P.Etw σ w y₀ + ∑ q ∈ univ \ RR σ 0, (P.Fh 0).WS σ y₀ w q + ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q

/-- the sets of a family of structures on the unit lattice. -/
def WWf (σ : Fam g) : Finset (Cube M) := σ.biUnion fun c => c.WW g
def RNf (σ : Fam g) : Finset (Cube M) := σ.biUnion fun c => c.RN g.N g.bx g.ρf

/-- the energy of the empty family vanishes at the vacuum. -/
def VacZero [LamR] : Prop := RLem fun _ _ _ => fun {_ _} _ {_} P => ∀ (w : Wd _) (q : Cube _), (P.Fh 0).mS ∅ P.vac0 w q = 0

/-- labels that decay away from a set of cubes: at most `PL`, and at most `PL exp(-d/Ct)` at the distance `d`. -/
def decL (B Ct : ℝ) (W : Finset (Cube M)) (z : A0Var M → ℝ) : Prop := ∀ u, ∃ q ∈ W, |z u| ≤ B * Real.exp (-(dT (own u) q : ℝ) / Ct)

/-- **S12, InterBd**. The interactions of a family of structures, and those along the tower at the held sites, are not much below those of the vacuum. -/
def InterBd [LamR] : Prop := TPre fun A K cR Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ σ : Fam g, IsFam g σ → σ.Nonempty → ∀ (w : Wd M) (z : A0Var M → ℝ), let y₀ : Yy (side M 0) := conf (P.p.eh 0) P.rho z
  (∀ u, own u ∉ RNf σ → ∃ q ∈ WWf σ, |z u| ≤ P.PL Ct * Real.exp (-(dT (own u) q : ℝ) / Ct)) → P.OKw K σ w g.N 0 y₀ → P.OKz K σ y₀ →
    -(Ct ^ 8 * (WWf σ).card + 2 * K * ∑ h ∈ range g.N, ((HO σ h).card : ℝ) + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO σ n \ RR σ (n + 1), ‖(P.tow σ w y₀ (n + 1)).1 q‖ ^ 2) ≤
      ∑ q ∈ univ \ RR σ 0, ((P.Fh 0).WS σ y₀ w q - (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q) + ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q

/-- **FarTot.** The exponent of the empty structure at labels that vanish over `W` and decay away from it. -/
def FarTot [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (κ' : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw κ' Ct X L E →
  ∀ (W : Finset (Cube M)) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c), W.Nonempty → (∀ u ∈ lab W, x u = 0) → decL (P.PL Ct) Ct W x → |L.tot ∅ x w| ≤ Ct ^ 8 * W.card

/-- **T15.** The form of the unit lattice. -/
def FormH [LamR] : Prop := TPre fun _ _ _ Ct _ _ => fun {_ _} _ {_} P => P.HsF.IsSymm ∧ (∀ y : A0Var _ → ℝ, lamLo * P.p.xh 0 ^ 2 / 150 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.HsF *ᵥ y)) ∧ (∀ y : A0Var _ → ℝ, y ⬝ᵥ (P.HsF *ᵥ y) ≤ Ct * (y ⬝ᵥ y)) ∧
  ∀ u v, |P.HsF⁻¹ u v| ≤ Ct * Real.exp (-(1 / Ct) * (dVar u v : ℝ))

/-! ## the pieces of the bound of a family of components -/

section Fam

variable (n : ℕ) {sR : ℕ} {hB : GeomB g sR} (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c)

/-- the number of the origins (violated elements, leaders, late origins) of the step from the height `h+1` to `h`; the failed labels. -/
def nor (h : ℕ) : ℕ := ∑ c ∈ σ, ((c.1.t h).1.card + (c.1.t h).2.1.card + (c.1.t h).2.2.card)
def flF : Finset (A0Var M) := σ.biUnion fun c => c.1.fl

/-- the retained labels that have energy: not over the regions, and the bond does not end at a removed site. -/
def V1f : Finset (A0Var M) := univ.filter fun u => u ∈ lab ((P.cmp n sR hB).WW σ) ∧ u ∉ (P.cmp n sR hB).HH σ ∧ ∀ b, u = Sum.inr b → (b.1 + ev M b.2 : Si M) ∉ RR (famS P n σ) 0

/-- the gain of the energy: the origins, the retained labels, the failed labels. `c_g = lamLo 15/56000`, `c_F = lamLo δ₀²/600`. -/
def gainF [LamR] : ℝ := ∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h + lamLo * P.p.xh 0 ^ 2 / 600 * (∑ u ∈ V1f P n σ, x u ^ 2 + P.Pw ^ 2 * (flF P n σ).card)

/-- the costs: cubes, removed sites, held sites, removed labels, with logarithms; the boxes enter through their removed sites. -/
def costF : ℝ := ((P.cmp n sR hB).WW σ).card + P.LL 0 * ((P.cmp n sR hB).HH σ).card + P.Pw ^ 2 * (RR (famS P n σ) 0).card + ∑ h ∈ range g.N, P.LL (h + 1) * (((HO (famS P n σ) h).card : ℝ) + (RR (famS P n σ) (h + 1)).card)

/-- **what is kept under the integral** over the held variables: half of the kernels at the removed coarse sites, a part of the quartic term at the held finest sites (`lamLo e₀²/16`, at most half of it), a part of the curvature energy at the plaquettes with a free integer, the bounds of the held data, the density of the removed labels. -/
def kepF [LamR] (K : ℝ) : ℝ :=
  let S := famS P n σ
  let y := P.tow S (heldF P n σ w) (cfgF P n σ x w)
  (∏ h ∈ range g.N, ∏ y₁ ∈ RR S h, Real.pi⁻¹ * Real.exp (-(1 / 2) * kerX (y h) (y (h + 1)) y₁)) *
    Real.exp (-∑ q ∈ HO S n, (lamLo * P.p.e₀ ^ 2 / 16 * (‖(y (n + 1)).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 - K * P.p.e₀ ^ 2 * ‖(y (n + 1)).1 q‖ ^ 2)) *
    Real.exp (-∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2 / 4) *
    (if P.OKw K S (heldF P n σ w) g.N 0 (cfgF P n σ x w) ∧ P.OKz K S (cfgF P n σ x w) then 1 else 0) * ∏ q ∈ RNf S, (1 + labF P n σ x w (Sum.inl q) / P.rho)

end Fam

/-- **T10 (iii) to (v).** Where no region factor vanishes, the energy of the tower with the kernels over the removed sites and the difference of true and principal curvature energy is at least twice the gain (with the failed labels whose bond touches a removed site not counted: they are charged to the cost). -/
def EnLow [LamR] : Prop := TPre fun A K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (κ' : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw κ' Ct X L E →
  ∀ σ, (P.cmp n sR hB).Sep σ → σ.Nonempty → ∀ (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c), (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ c ∈ σ, (w c).2 ∈ P.rgR c.1) → decL (P.PL Ct) Ct ((P.cmp n sR hB).WW σ) (fun u => if u ∈ (P.cmp n sR hB).HH σ then 0 else x u) →
    let S := famS P n σ
    let y := P.tow S (heldF P n σ w) (cfgF P n σ x w)
    2 * gainF P n σ x - P.p.xh 0 ^ 2 * P.Pw ^ 2 * (RR S 0).card ≤ P.Etw S (heldF P n σ w) (cfgF P n σ x w) + ∑ h ∈ range g.N, ∑ y₁ ∈ RR S h, kerX (y h) (y (h + 1)) y₁ +
      1 / 2 * ∑ c ∈ σ, ∑ q ∈ (Pfc n c.1).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR S (n + 1)), (P.ftr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2 - P.fpr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2)

/-- **T9, T10: the pointwise bound** of the factors of a family of components. `cX` : bounds of the observables. `a` : the rate `κ'` of Section 8, `b = 1/Cq` its constant. -/
def PtBd [LamR] : Prop := TPre fun A K _ Ct a b => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (cX : Fin 2 → ℝ), ObsX (g := g) n X → (∀ i F, ‖X i F‖ ≤ cX i) →
  b ≤ 1 → ∀ (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw a Ct X L E →
    (∀ σ q B, (P.cmp n sR hB).Sep σ → (P.cmp n sR hB).IsTie σ q B → ∀ x w, admF P n K (P.PL Ct) σ x w → (∀ u ∈ lab B, |x u| ≤ P.PL Ct) → |E.gT q B ((P.cmp n sR hB).hit σ q) x w| ≤ b⁻¹ ^ q.card * (b⁻¹ * P.tht Ct) ^ B.card * Real.exp (-a * (treeLen (q ∪ B) : ℝ))) →
    ∀ σ, (P.cmp n sR hB).Sep σ → σ.Nonempty → ∀ (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c), (∀ u, u ∉ lab ((P.cmp n sR hB).WW σ) ∨ u ∈ (P.cmp n sR hB).HH σ → x u = 0) → (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ c ∈ σ, (w c).2 ∈ P.rgR c.1) →
      let Lab := lab ((P.cmp n sR hB).WW σ)
      ∏ c ∈ σ, (‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c))) ≤
        (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i)) * Real.exp (1 / 2 * ((fun u : ↥Lab => x u) ⬝ᵥ ((P.HsF⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥Lab ↥Lab ℝ)⁻¹ *ᵥ fun u : ↥Lab => x u)) - gainF P n σ x + Ct ^ 9 * costF P n σ) * kepF P n σ x w K

/-- **T11.** What is kept is measurable; its integral over the held variables and the removed labels of the deep sites, for fixed other labels. The removed labels at the sites that are not deep and at their bonds are fixed (`z`). -/
def KepInt [LamR] : Prop := TPre fun _ K _ Ct _ _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (σ : Finset (P.cmp n sR hB).C), (P.cmp n sR hB).Sep σ →
  (Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K) ∧ ∀ (x : A0Var M → ℝ) (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1),
  let D : (c : (P.cmp n sR hB).C) → Set {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)} := fun _ => {u | own u.1 ∈ dpS (famS P n σ) 0}
  ∫⁻ v : (∀ c : ↥σ, HV (g := g) n c.1.1), (∫⁻ q₂ : (∀ c : ↥σ, D c.1 → ℝ),
      ENNReal.ofReal (if ∀ (c : ↥σ) (u : D c.1), (∀ y, u.1.1 = Sum.inl y → -P.rho < q₂ c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q₂ c u ∧ q₂ c u ≤ Real.pi / P.p.eh 0 then
        kepF P n σ x (fun c => if hc : c ∈ σ then (v ⟨c, hc⟩, fun u => if hu : u ∈ D c then q₂ ⟨c, hc⟩ ⟨u, hu⟩ else z c u) else (Classical.arbitrary _, z c)) K else 0)) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤
    ENNReal.ofReal (Real.exp (Ct ^ 9 * costF P n σ))

/-- **T12.** The pinned mass of a family of components, before the sum over the shapes, for `1 ≤ lam ≤ 1 + 2/Ct`. `a` : the rate `κ'` of Section 8, `b = 1/Cq` its constant. -/
def ThmC0 [LamR] : Prop := TPre fun A K _ Ct a b => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (cX : Fin 2 → ℝ), ObsX (g := g) n X → (∀ i F, ‖X i F‖ ≤ cX i) →
  b ≤ 1 → ∀ (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw a Ct X L E → E.Conv →
    (∀ σ q B, (P.cmp n sR hB).Sep σ → (P.cmp n sR hB).IsTie σ q B → ∀ x w, admF P n K (P.PL Ct) σ x w → (∀ u ∈ lab B, |x u| ≤ P.PL Ct) → |E.gT q B ((P.cmp n sR hB).hit σ q) x w| ≤ b⁻¹ ^ q.card * (b⁻¹ * P.tht Ct) ^ B.card * Real.exp (-a * (treeLen (q ∪ B) : ℝ))) →
    ∀ σ, (P.cmp n sR hB).Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 / Ct →
      pinMass E.Hs (lab ((P.cmp n sR hB).WW σ)) ((P.cmp n sR hB).HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤
        (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i)) * Real.exp (-(∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h) - lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 * (flF P n σ).card + Ct ^ 12 * costF P n σ)

/-- the factor of the mark `i`: it depends on the bound `cX i` of the observable, on the number `v` of the cubes of the boxes, on `N` and on `l` only. -/
def RPar.cmB (cX : Fin 2 → ℝ) (v : ℕ) (i : Fin 2) : ℝ := max 1 (cX i) * Real.exp (Real.exp (P.LL 0) * (v : ℝ) * 125 ^ (2 * g.N))

/-- **T13, T14.** Prices of the components, and the sum over the shapes: the last clause of `Expo.Bounds`. `a` : the decay `κ₀`; `b` : the smallness `τ`. -/
def PriceC [LamR] : Prop := TPre fun _ _ _ Ct a b => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (hB : GeomB g (40 * g.r)) (E : Expo (P.cmp n (40 * g.r) hB)) (cX : Fin 2 → ℝ) (v : ℕ), (∀ i, (((g.bx i g.N).image (up M g.N)).card ≤ v)) →
  (∀ σ, (P.cmp n (40 * g.r) hB).Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 / Ct →
    pinMass E.Hs (lab ((P.cmp n (40 * g.r) hB).WW σ)) ((P.cmp n (40 * g.r) hB).HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤
      (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i)) * Real.exp (-(∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h) - lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 * (flF P n σ).card + Ct ^ 12 * costF P n σ)) →
      ∃ (pc : (P.cmp n (40 * g.r) hB).C → ℝ) (len : (P.cmp n (40 * g.r) hB).C → ℕ), (∀ c, 0 ≤ pc c) ∧
        (∀ σ, (P.cmp n (40 * g.r) hB).Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 * (1 / Ct) → pinMass E.Hs (lab ((P.cmp n (40 * g.r) hB).WW σ)) ((P.cmp n (40 * g.r) hB).HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤ ∏ c ∈ σ, ((∏ i ∈ (P.cmp n (40 * g.r) hB).mark c, P.cmB cX v i) * pc c)) ∧
        (∀ c, ∃ G : Finset (Cube M × Cube M), ∑ e ∈ G, dT e.1 e.2 ≤ len c ∧ ∀ z ∈ (P.cmp n (40 * g.r) hB).S c, ∀ y ∈ (P.cmp n (40 * g.r) hB).S c, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y) ∧
        ∀ z : Cube M, ∑ c with z ∈ (P.cmp n (40 * g.r) hB).S c, pc c * (1 + 2 * (1 / Ct)) ^ (2 * ((P.cmp n (40 * g.r) hB).W c).card) * Real.exp (a * ((((P.cmp n (40 * g.r) hB).S c).card : ℝ) + (len c : ℝ))) ≤ b

end

end PaperLean
