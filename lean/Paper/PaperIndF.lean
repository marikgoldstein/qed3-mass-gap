import PaperAdmF
import PaperStepV

/-!
# The lemmas of one step of the flow with removed regions

`RegLaw` : exact covariance, reads and measurability of all functions with regions (L0). `Geo1`, `Geo2` : distances. `Compar` (L2), `AdmStep` (L1), `TowBd` (the tower of centres), `TayReg` (L3), `GradBd` (L4), `ShiftBd` (L5), `FormFl` (L6), `VertBd` (L7), `DensReg` (L8); then the induction: `StepC1` (L9, L10), `StepC3` (L11), `StepC0` (L12), `RegTop` (L13). `RegAll` : the induction statement holds at all heights; it follows from the last four.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-! ## covariance, reads, measurability -/

/-- the held labels of the family `σ` in the steps `i ≥ i₀` agree. -/
def HeldEq (i₀ : ℕ) (σ : Fam g) (w w' : Wd M) : Prop :=
  ∀ i, i₀ ≤ i → i < g.N → ∀ x ∈ HO σ i, (w i).1 x = (w' i).1 x ∧ ∀ b : frB (side M i), b.1.1 = x → (w i).2 b = (w' i).2 b

/-- the site of the height `h` over which a site of the height `i ≥ h` lies; the held labels multiplied by a gauge function of the height `h`. -/
def dnTo (h : ℕ) : (i : ℕ) → Si (side M i) → Si (side M h)
  | 0 => fun x => if e : 0 = h then e ▸ x else fun _ => 0
  | i + 1 => fun x => if e : i + 1 = h then e ▸ x else dnTo h i (bl (n := side M i) x)
def lamW (h : ℕ) (lam : Si (side M h) → Circle) (w : Wd M) : Wd M := fun i => if h ≤ i then (fun x => (lam (dnTo h (i + 1) x) : ℂ) * (w i).1 x, (w i).2) else w i

/-- **L0.** The functions with regions are invariant under gauge functions of the configuration and of the held labels TOGETHER; they read the held labels of `σ` only (for a family of separated components); they are measurable in the configuration and the held labels together. -/
def RegLaw [LamR] : Prop := RLem fun _ _ _ => fun {M _} _ {g} P => ∀ h, h ≤ g.N → ∀ σ : Fam g,
  (∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M), (∀ q, (P.Fh h).mS σ (gY lam y) (lamW h lam w) q = (P.Fh h).mS σ y w q ∧ (P.Fh h).WS σ (gY lam y) (lamW h lam w) q = (P.Fh h).WS σ y w q) ∧
    ∀ i q, (P.Fh h).tS σ (gY lam y) (lamW h lam w) i q = (P.Fh h).tS σ y w i q) ∧
  (IsFam g σ → ∀ (y : Yy (side M h)) (w w' : Wd M), HeldEq h σ w w' → (∀ q, (P.Fh h).mS σ y w q = (P.Fh h).mS σ y w' q ∧ (P.Fh h).WS σ y w q = (P.Fh h).WS σ y w' q) ∧ ∀ i q, (P.Fh h).tS σ y w i q = (P.Fh h).tS σ y w' i q) ∧
  (∀ q, Measurable (fun z : Yy (side M h) × Wd M => (P.Fh h).mS σ z.1 z.2 q) ∧ Measurable (fun z : Yy (side M h) × Wd M => (P.Fh h).WS σ z.1 z.2 q)) ∧
  ∀ i q, Measurable (fun z : Yy (side M h) × Wd M => (P.Fh h).tS σ z.1 z.2 i q)

/-- the hole-free local functions at the centre are invariant under gauge functions and measurable where the data are regular. -/
def HoleInv [LamR] : Prop := RLem fun _ _ _ => fun {M _} _ {g} P => ∀ h, h ≤ g.N → ∀ q : Si (side M h),
  (∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)), P.p.Rgl h (P.rh h / 4) P.c₇ y q → P.p.Rgl h (P.rh h / 4) P.c₇ (gY lam y) q ∧ P.eLh h (gY lam y) q = P.eLh h y q ∧ P.wLh h (gY lam y) q = P.wLh h y q) ∧
  Measurable (fun y : Yy (side M h) => if P.p.Rgl h (P.rh h / 4) P.c₇ y q then P.eLh h y q else 0) ∧ Measurable (fun y : Yy (side M h) => if P.p.Rgl h (P.rh h / 4) P.c₇ y q then P.wLh h y q else 0)

/-- the coefficients of the relevant part: weighted sums, and the sum rule of the rearrangement. -/
def KrSum [LamR] : Prop := RLem fun A K _ => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ q : Si (side M h), ∑ x, |P.kR h q x| * Real.exp (A.γ * (NewLeanP5.dT q x : ℝ)) ≤ K * 25 ^ (g.N - h) ∧ |P.mR h| ≤ K * 25 ^ (g.N - h) ∧ ∀ x, ∑ q, P.kR h q x = P.mR h

/-! ## geometry -/

/-- a cube that is not over `𝒲(c)`: the ball `rh h` around it is outside the range of the dependence on `c`. -/
def Geo1 [LamR] : Prop := RLem fun _ _ _ => fun {_ _} _ {g} P => ∀ h, h ≤ g.N → ∀ c : Str g.p, IsComp g c → ∀ q, q ∉ ovW h c → ∀ x, NewLeanP5.dT x q ≤ P.rh h → ∀ z ∈ ovR h c, P.ro h < NewLeanP5.dT x z

/-- within three cubes of the live set: the ball of the coarse site misses the deep sites; the held sites of the ball are away from the violated elements. -/
def Geo2 [LamR] : Prop := RLem fun _ _ _ => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ σ : Fam g, IsFam g σ → ∀ x : Si (side M (h + 1)), (∃ y, y ∉ HO σ h ∧ NewLeanP5.dT x y ≤ 3 * P.rh (h + 1)) →
  (∀ y, NewLeanP5.dT y (bl (n := side M h) x) ≤ P.rh h → y ∉ deepS σ h) ∧ ∀ z, NewLeanP5.dT z x ≤ P.rh (h + 1) → z ∉ layA σ h 2

/-! ## comparison of hole-free functions at two families -/

/-- **L2.** Two families of critical configurations whose data agree near `q` up to a gauge function without parameters and up to a difference of the size `κd`; the second family may live on the folded system (`fld` is 1-Lipschitz and the identity near `q`). Then local functions at `q` agree up to `C B (exp(-g₂ R) + κd/cR)`; without the gauge function also the data, the averages and the phases of the next finer height over `q`. -/
def Compar [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ c₁ ≤ k.c₂ ∧
  ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ →
    ∀ (gf g₂ cR κd : ℝ), 0 < g₂ → g₂ ≤ gf → gf ≤ gM → 0 < cR → C * cR ≤ c₁ → p.x₀ * 5 ^ (N - i) ≤ cR → 0 ≤ κd → κd ≤ cR →
      ∀ s : Sys (Si (side M N)), SysH N i (gf - g₂) s → ∀ (fld : Si (side M N) → Si (side M N)) (q : Si (side M i)) (R : ℕ), (∀ x x', NewLeanP5.dT (fld x) (fld x') ≤ NewLeanP5.dT x x') → (∀ x, NewLeanP5.dT (prj N i x) q ≤ 2 * R → fld x = x) →
        ∀ F₁ F₂ : s.Om → FF M N, (∀ ω, p.CritF i (F₁ ω)) → (∀ ω, p.CritF i (F₂ ω)) → FBd N i s F₁ cR → FBd N i (s.comap fld) F₂ cR → ∀ lam : Si (side M i) → ℝ,
          (∀ x, NewLeanP5.dT (prj N i x) q ≤ 2 * R →
            s.NB x (fun ω => (F₂ ω).dat i p.x₀ (prj N i x) - Complex.exp (-Complex.I * lam (prj N i x)) * (F₁ ω).dat i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
            s.NB x (fun ω => (F₂ ω).dat' i p.x₀ (prj N i x) - Complex.exp (Complex.I * lam (prj N i x)) * (F₁ ω).dat' i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
            ∀ μ, NewLeanP5.dT (prj N i x + ev _ μ) q ≤ 2 * R →
              s.NB x (fun ω => Qb N i (F₂ ω).α (prj N i x, μ) - Qb N i (F₁ ω).α (prj N i x, μ) - (((1 / 5 : ℝ) ^ (N - i) * (lam (prj N i x + ev _ μ) - lam (prj N i x)) : ℝ) : ℂ)) (κd * (1 / 5 : ℝ) ^ (N - i))) →
          (∀ (cD B : ℝ) (f : Si (side M i) → FF M N → ℂ), C * cR ≤ cD → cD ≤ k.c₂ → Loc p gf cD i f B → ∀ x, prj N i x = q → s.NB x (fun ω => f q (F₁ ω) - f q (F₂ ω)) (C * B * (Real.exp (-g₂ * R) + κd / cR))) ∧
          (lam = 0 → i < N → ∀ x, prj N i x = q →
            s.NB x (fun ω => (F₁ ω).dat (i + 1) p.x₀ (prj N (i + 1) x) - (F₂ ω).dat (i + 1) p.x₀ (prj N (i + 1) x)) (C * (cR * Real.exp (-g₂ * R) + κd) * (1 / 5 : ℝ) ^ (N - i)) ∧
            s.NB x (fun ω => (F₁ ω).dat' (i + 1) p.x₀ (prj N (i + 1) x) - (F₂ ω).dat' (i + 1) p.x₀ (prj N (i + 1) x)) (C * (cR * Real.exp (-g₂ * R) + κd) * (1 / 5 : ℝ) ^ (N - i)) ∧
            (∀ μ, s.NB x (fun ω => Qb N (i + 1) (F₁ ω).α (prj N (i + 1) x, μ) - Qb N (i + 1) (F₂ ω).α (prj N (i + 1) x, μ)) (C * (cR * Real.exp (-g₂ * R) + κd) * (1 / 5 : ℝ) ^ (N - i))) ∧
            s.NB x (fun ω => phs N i (F₁ ω).α (prj N (i + 1) x) - phs N i (F₂ ω).α (prj N (i + 1) x)) (C * (cR * Real.exp (-g₂ * R) + κd)))

/-! ## one step keeps admissible families -/

/-- a shift that may be used in a step: small, without parameters, and acting for every region near its held set only. -/
structure RPar.ShOK (K : ℝ) (h : ℕ) (K₁ J : Fam g) (S : (↥J → Bool) → Lb (side M h) → ℝ) : Prop where
  le : ∀ k u, |S k u| ≤ K ^ 2 * P.pk (h + 1) / 8
  loc : ∀ (k k' : ↥J → Bool) (c : ↥J), (∀ c', c' ≠ c → k c' = k' c') → ∀ u, (∀ z ∈ HO {c.1} h, P.rh (h + 1) / 3 < NewLeanP5.dT (cbL u) z) → S k u = S k' u

/-- the configurations of the step over an admissible family, with a shift and labels. -/
def RPar.stepY [LamR] (h : ℕ) (K₁ J : Fam g) (w : Wd M) {s : Sys (Si (side M g.N))} (Y : s.Om → (↥J → Bool) → Yy (side M h)) (S : (↥J → Bool) → Lb (side M h) → ℝ) (ω : s.Om) (k : ↥J → Bool) (l : Lb (side M h) → ℝ) : Yy (side M (h + 1)) :=
  P.cn h (stK K₁ J k) (Y ω k) w fun u => S k u + l u

/-- **L1.** One step keeps admissible families (from the size `t = 1` of the references to `t = 1/2`), up to gauge functions that may depend on the parameters and the states; at all held sites these gauge functions are 1, so the held labels do not change. -/
def AdmStep [LamR] : Prop := RLem fun A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s sL : Sys (Si (side M g.N))) (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → AdmSys A.γ (h + 1) (s.prod sL) J r' hr' → P.Adm K cR 1 h s K₁ J w Y → ∀ S, P.ShOK K h K₁ J S →
    ∀ lab : (s.prod sL).Om → Lb (side M h) → ℝ, (∀ ω u, |lab ω u| ≤ 2 * K ^ 2 * P.pk (h + 1)) →
      DBd g.N (h + 1) (s.prod sL) (fun ω => dsZ (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsZ' (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsB (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (cR / (40 * A.k.Cm)) →
        ∃ gam : (s.prod sL).Om → (↥J → Bool) → Si (side M (h + 1)) → Circle, (∀ ω k, ∀ x ∈ HO (stK K₁ J k) h, gam ω k x = 1) ∧
          P.Adm K cR (1 / 2) (h + 1) (s.prod sL) K₁ J w fun ω k => gY (gam ω k) (P.stepY h K₁ J w Y S (fstO ω) k (lab ω))

/-- **the tower of centres**: along the centres with the shift the configurations stay admissible, and the sizes of the fields are the numbers `Usz`, not only `cR` at every height. -/
def TowBd [LamR] : Prop := RLem fun _ K cR => fun {M _} _ {g} P => ∀ (σ : Fam g) (w : Wd M) (y₀ : Yy (side M 0)), IsFam g σ → P.Adm K cR 1 0 (SysPt _) σ ∅ w (fun _ _ => y₀) → P.RefU K 0 σ y₀ → ∀ i, i ≤ g.N →
  P.Adm K cR 1 i (SysPt _) σ ∅ w (fun _ _ => P.tow σ w y₀ i) ∧ P.RefU K i σ (P.tow σ w y₀ i) ∧
    ∀ q, (∀ x, NewLeanP5.dT x q ≤ P.rh i → x ∉ dpS σ i) → P.p.eh i * ‖(P.tow σ w y₀ i).1 q‖ ≤ K * P.Usz K i ∧ ∀ p : Pl (side M i), p.1 = q → |Complex.arg (plaqU (cl (P.tow σ w y₀ i).2) p)| ≤ P.Omg K i

/-! ## the hole-free energies near the live set -/

/-- `P` : the bound of the labels in the integral. -/
def RPar.PP (h : ℕ) : ℝ := 9 / 8 * P.P1 h

/-- **L3.** Taylor coefficients in the live labels of the hole-free local energy and interaction at a cube near the live set, not over `𝒲(c)`, `c ∈ J`; they do not depend on the states of `J`. -/
def TayReg [LamR] : Prop := RLem fun A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ S, P.ShOK K h K₁ J S → ∀ q : Si (side M (h + 1)), (∃ y, y ∉ HO K₁ h ∧ NewLeanP5.dT q y ≤ P.rh (h + 1)) → (∀ c ∈ J, q ∉ ovW (h + 1) c) →
    ∃ a b : (Lb (side M h) → ℕ) → s.Om → ℂ,
      (∀ x, prj g.N (h + 1) x = q → ∀ α,
        s.NB x (a α) (K * (P.p.ek h)⁻¹ ^ 2 * (K * P.p.ek h / cR) ^ (∑ u, α u) * Real.exp (-(7 * A.γ) * (netL (n := side M h) q (univ.filter fun u => α u ≠ 0) : ℝ))) ∧
        s.NB x (b α) (K * (K * P.p.ek h / cR) ^ (∑ u, α u) * Real.exp (-(7 / 10 * A.γ) * (netL (n := side M h) q (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
      ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ ω k,
        HasSum (fun α => a α ω * ((∏ u, η u ^ α u : ℝ) : ℂ)) ((P.eL h (P.stepY h K₁ J w Y S ω k η) q : ℝ) : ℂ) ∧ HasSum (fun α => b α ω * ((∏ u, η u ^ α u : ℝ) : ℂ)) ((P.wL h (P.stepY h K₁ J w Y S ω k η) q : ℝ) : ℂ)

/-- the hole-free energy of the step for the family `σ`: the cubes near the live set and all kernels. -/
def RPar.E0K [LamR] (h : ℕ) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) : ℝ :=
  ∑ q ∈ univ.filter (fun q => q ∉ RR σ (h + 1) ∧ ∃ x, x ∉ HO σ h ∧ NewLeanP5.dT q x ≤ P.rh (h + 1)), P.eL h (P.cn h σ y w l) q + ∑ y₁ ∈ univ \ RR σ h, kerX y (P.cn h σ y w l) y₁

/-- first derivative, and second derivative with `1` at the dead labels, of the energy in the live labels at the shift `S`. -/
def RPar.grK [LamR] (h : ℕ) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) (u : Lb (side M h)) : ℝ := dv1 (fun η => P.E0K h σ y w fun v => S v + η v) u
def RPar.fmK [LamR] (h : ℕ) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) : Matrix (Lb (side M h)) (Lb (side M h)) ℝ :=
  Matrix.of fun u u' => if cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h then (if u = u' then 1 else 0) else dv2 (fun η => P.E0K h σ y w fun v => S v + η v) u u'

/-- the system of the regions with the additional factor `2` for every region. -/
def regW2 (h : ℕ) (J : Fam g) (r : ℝ) (hr : 0 ≤ r) : Wts (Si (side M g.N)) ↥J :=
  netWts NewLeanP5.dT (fun c : ↥J => plW c.1) (fun _ => 2) (r * (1 / 5 : ℝ) ^ (g.N - h)) (fun c => plW_ne c.1) (fun _ => one_le_two) (mul_nonneg hr (by positivity))

/-- **L6.** The quadratic form of the step: symmetric, with floor and ceiling of the class, decaying entries as functions of the states of the regions; its dependence on the parameters is small (`K cR`). For every shift that may be used. -/
def FormFl [LamR] : Prop := RPre fun cH CH ν₀ _ _ _ A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ S, P.ShOK K h K₁ J S → ∀ (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80),
    (∀ k, (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k)).IsSymm ∧ (∀ y : Lb (side M h) → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k) *ᵥ y)) ∧ ∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k) *ᵥ y) ≤ CH * (y ⬝ᵥ y)) ∧
    ∀ u u' x, prj g.N (h + 1) x = cbL u →
      (regW2 (h + 1) J (A.γ / 80) hr').swi.NB x (fun k => ((P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ)) (CH * Real.exp (-ν₀ * (NewLeanP5.dT (cbL u) (cbL u') : ℝ))) ∧
      (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => ((P.fmK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (S (kapO ω)) u u' - P.fmK h (stK K₁ J (kapO ω)) (Y ω₀ (kapO ω)) w (S (kapO ω)) u u' : ℝ) : ℂ))
        (K * cR * Real.exp (-(6 / 5 * A.γ) * (NewLeanP5.dT (cbL u) (cbL u') : ℝ)))

/-- **L5.** The shift of `PaperRegi`: it does not depend on the parameters, it may be used, and it cancels the first order of the energy up to a tiny rest. -/
def ShiftBd [LamR] : Prop := RLem fun A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ ω₀ : s.Om,
    (∀ ω k u, P.shf h (stK K₁ J k) (Y ω k) w u = P.shf h (stK K₁ J k) (Y ω₀ k) w u) ∧ P.ShOK K h K₁ J (fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) ∧
    ∀ ω k u, cbL u ∉ HO (stK K₁ J k) h →
      |P.grK h (stK K₁ J k) (Y ω k) w 0 u + ∑ u', P.fmK h (stK K₁ J k) (Y ω k) w 0 u u' * P.shf h (stK K₁ J k) (Y ω₀ k) w u'| ≤ Real.exp (-(A.γ / 5) * P.rh (h + 1))

/-- **L4 (ii).** The first order that is left at the shift, for each label after the sum over the cubes: of the size `p² e`; it depends on the state of a region only over `𝒲(c)`. -/
def GradBd [LamR] : Prop := RLem fun A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ ω₀ : s.Om, let S := fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w
    (∀ k u, cbL u ∉ HO (stK K₁ J k) h → ∀ x, prj g.N (h + 1) x = cbL u →
      s.NB x (fun ω => ((P.grK h (stK K₁ J k) (Y ω k) w (S k) u : ℝ) : ℂ)) (K ^ 10 * cR⁻¹ ^ 3 * P.pk (h + 1) ^ 2 * P.p.ek h + Real.exp (-(A.γ / 6) * P.rh (h + 1)))) ∧
    ∀ (k k' : ↥J → Bool) (c : ↥J), (∀ c', c' ≠ c → k c' = k' c') → ∀ u, cbL u ∉ ovW (h + 1) c.1 → ∀ ω, P.grK h (stK K₁ J k) (Y ω k) w (S k) u = P.grK h (stK K₁ J k') (Y ω k') w (S k') u

/-! ## the vertices and the densities -/

/-- the rate of the systems in the step integral, per unit of the height `h+1`: ordinary parameters `.18 γ`, regions `γ/80`, one comparison switch `γ/200`. -/
def sigS (γ : ℝ) : ℝ := 1975 / 10000 * γ

/-- **L7.** The exponent of the step is the quadratic form at the parameters plus vertices with norms at every field, with networks, and with a small sum. (The dummies of the dead labels are part of the form.) `κ₁`, `ε` : what the step integral asks for. -/
def VertBd [LamR] : Prop := RPre fun _ _ _ κ₁ ε _ A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → P.RegInd A K cR (h + 1) → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80), let S := fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w
    ∃ (V : Finset (Si (side M (h + 1))) → (Lb (side M h) → ℝ) → (sysJ (h + 1) s J (A.γ / 80) hr').Om → ℂ) (vb : Finset (Si (side M (h + 1))) → ℝ) (len : Finset (Si (side M (h + 1))) → ℕ),
      GOK vb len NewLeanP5.dT (sigS A.γ) κ₁ (P.PP h) ε ∧ (∀ η ω, V ∅ η ω = 0) ∧ (∀ B ω, ReadsL (labs (cbL (n := side M h)) B) fun η => V B η ω) ∧ (∀ B ω, Measurable fun η => V B η ω) ∧
      (∀ B, B.Nonempty → ∃ q ∈ B, ∀ x, prj g.N (h + 1) x = q → ∀ η : Lb (side M h) → ℝ, (∀ u ∈ labs (cbL (n := side M h)) B, |η u| ≤ P.PP h) →
        (sysJ (h + 1) s J (A.γ / 80) hr').NB x (V B η) (vb B * ∑ u ∈ labs (cbL (n := side M h)) B, |η u|)) ∧
      ∀ (η : Lb (side M h) → ℝ), (∀ u, |η u| ≤ P.PP h) → ∀ ω : (sysJ (h + 1) s J (A.γ / 80) hr').Om, let σ := stK K₁ J (kapO ω)
        ((P.EK h (P.Fh (h + 1)) σ (Y (ordO ω) (kapO ω)) w η - P.EK h (P.Fh (h + 1)) σ (Y (ordO ω) (kapO ω)) w 0 + 1 / 2 * ∑ u ∈ univ.filter (fun u => cbL u ∈ HO σ h), η u ^ 2 : ℝ) : ℂ) =
          ((1 / 2 * (η ⬝ᵥ (P.fmK h σ (Y (ordO ω) (kapO ω)) w (S (kapO ω)) *ᵥ η)) : ℝ) : ℂ) + ∑ B, V B η ω

/-- **L8.** The densities of the step with regions: the integral over the labels is `(2π)^(n/2)` times the exponential of minus their sum; they are bounded by an absolute constant; away from the regions that are present they agree with the hole-free densities. -/
def DensReg [LamR] : Prop := RPre fun _ _ _ _ _ Cd A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → P.RegInd A K cR (h + 1) → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y →
    (∀ ω k, Integrable (P.wgS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w) ∧
      ∫ η, P.wgS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w η = (2 * Real.pi) ^ ((Fintype.card (Lb (side M h)) : ℝ) / 2) * Real.exp (-∑ x, P.dnS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w x)) ∧
    ∀ (hr' : 0 ≤ A.γ / 20) (x₁ : Si (side M (h + 1))), (∀ c ∈ J, x₁ ∉ ovW (h + 1) c) → ∀ x, prj g.N (h + 1) x = x₁ →
      (sysJ h s J (A.γ / 20) hr').NB x (fun ω => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w x₁ : ℝ) : ℂ)) Cd ∧
      ((∀ z ∈ RR K₁ h, P.rh h ≤ NewLeanP5.dT (bl (n := side M h) x₁) z) →
        (sysJ h s J (A.γ / 20) hr').NB x (fun ω => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w x₁ -
            (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (Y (ordO ω) (kapO ω)) (bl (n := side M h) x₁))) x₁).re : ℝ) : ℂ)) (Cd * Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h)))

/-! ## the induction -/

def StepC0 [LamR] : Prop := RLem fun A K cR => fun {_ _} _ {g} P => ∀ h, h < g.N → P.RegInd A K cR (h + 1) → P.IndC0 K cR h
def StepC1 [LamR] : Prop := RLem fun A K cR => fun {_ _} _ {g} P => ∀ h, h < g.N → P.RegInd A K cR (h + 1) → P.IndC1 A K cR h
def StepC3 [LamR] : Prop := RLem fun A K cR => fun {_ _} _ {g} P => ∀ h, h < g.N → (∀ j, h < j → j ≤ g.N → P.RegInd A K cR j) → P.IndC3 A K cR h ∧ P.IndC3b A K cR h
def RegTop [LamR] : Prop := RLem fun A K cR => fun {_ _} _ {g} P => P.RegInd A K cR g.N

/-- the induction statement at all heights. -/
def RegAll [LamR] : Prop := RLem fun A K cR => fun {_ _} _ {g} P => ∀ h, h ≤ g.N → P.RegInd A K cR h

end

end PaperLean
