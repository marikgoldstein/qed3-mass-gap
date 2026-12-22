import PaperRegF
import PaperPavF
import PaperCndF
import PaperTayo

/-!
# Admissible families and the induction statement of the flow with removed regions

`RBase` : the constants of the flow without regions. `RPar.Good` : the parameters, with ONE large constant `K`, one small constant `cR` (the size of the references) and one small number `η` (everything that is small for large `l`). `RPre`, `RLem` : the common form of all lemmas, with one order of the constants.
`Adm` : admissible families of configurations with parameters and with switches for regions. `RegInd` : what is known of the functions with regions at a height.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-! ## constants -/

/-- the constants of the flow without regions: Lemma 6.3 at the rate `gM`, the class of the interactions (rate `γ`, domain `cD`, bound `CW`). -/
structure RBase [LamR] where
  δ : ℝ
  Mc : ℝ
  gM : ℝ
  k : MinC
  γ : ℝ
  cD : ℝ
  CW : ℝ

structure RBase.OK [LamR] (A : RBase) : Prop where
  δ_pos : 0 < A.δ
  Mc_le : 1 ≤ A.Mc
  gM_pos : 0 < A.gM
  gM_le : A.gM ≤ 1
  F1 : MinF1 A.δ A.Mc A.gM A.k
  F3 : MinF3 A.δ A.Mc A.gM A.k
  hol : MinHol A.δ A.Mc A.k
  γ_pos : 0 < A.γ
  γ_le : 64 * A.γ ≤ A.gM
  cD_pos : 0 < A.cD
  cD_le : A.cD ≤ A.k.c₂
  CW_le : 1 ≤ A.CW

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-- `L i = -log (e^(i))`, the thresholds `p_i = (L i)^8`, the bound of the curvature of the references of the height `h` (in units of the lattice of height `h`; `25^(-(N-h))` of it at the fine plaquettes). -/
def RPar.LL (i : ℕ) : ℝ := -Real.log (P.p.eh i)
def RPar.pk (i : ℕ) : ℝ := P.LL i ^ 8
def RPar.Omg (K : ℝ) (h : ℕ) : ℝ := K ^ 6 * P.rh h * P.p.eh h * P.pk h

/-- **good parameters.** `K` : the large constant (windows `K² p`, small windows `K p`, conditions left on the next field `2 K p`, conditions of the held data `K⁴ p`, the regularity constant `c₇ = K cR`, the sides `rh i` between `K L i` and `2 K L i`); `η` : small. -/
structure RPar.Good [LamR] (A : RBase) (K cR η : ℝ) : Prop where
  hδ : P.p.δ = A.δ
  hMc : P.p.Mc = A.Mc
  hc₀ : P.p.c₀ = A.k.c₀
  e_pos : 0 < P.p.e₀
  x_pos : 0 < P.p.x₀
  /-- `δ₀ = x₀ 5^N` is small -/
  x_le : P.p.xh 0 ≤ η
  div : 2 * A.k.M₁ ∣ M
  /-- the flow without regions, for the counterterm `μ₀` -/
  flow : ∀ h, h ≤ g.N → Loc P.p A.γ A.cD h (P.p.WW P.μ₀ h) A.CW ∧ ‖P.p.mm P.μ₀ h‖ ≤ A.CW * 25 ^ (g.N - h)
  μ_le : |P.μ₀| ≤ A.CW
  /-- sharp windows -/
  chi : ∀ h r, P.p.chi h r = if |r| ≤ P.P1 h then 1 else 0
  P1_eq : ∀ h, P.P1 h = K ^ 2 * P.pk (h + 1)
  c₇_eq : P.c₇ = K * cR
  /-- everything that is small for large `l` -/
  L_large : ∀ i, i ≤ g.N → 1 / η ≤ P.LL i
  small : ∀ i, i ≤ g.N → P.LL i ^ 100 * Real.exp (-(P.LL i / 4)) ≤ η
  /-- the sides of the large cubes and the radii of the centres -/
  rh_dvd : ∀ i, 25 ∣ P.rh i
  rh_mono : ∀ i, P.rh i ≤ P.rh (i + 1)
  rh_low : ∀ i, 1 ≤ i → i ≤ g.N → K * P.LL i ≤ P.rh i
  rh_up : ∀ i, 1 ≤ i → i ≤ g.N → (P.rh i : ℝ) ≤ 2 * K * P.LL i
  rh_zero : P.rh 0 = P.rh 1 ∧ g.r = P.rh 1
  s_eq : ∀ h, P.s h = P.rh (h + 1) / 10 - 6
  pav : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))
  ρf_eq : g.ρf = 2
  ρw_eq : g.ρw = 4 * g.r
  side_le : ∀ i, i ≤ g.N → P.rh i * (P.rh i + 25) ≤ side M i ∧ 100 * P.rh i ≤ side M i

/-- **the common form of the lemmas.** Order of the constants: Lemma 6.3 (`δ, Mc, gM, k`); the class of the quadratic forms (`cH, CH, ν₀`); the rate `γ` of the flow, small against the class; domain and bound of the interactions (the base `A`); numbers `κ₁, ε` that a later lemma asks for; an absolute constant `Cd`; then `K` large, `cR` small, `η` small. The claim is for all tori, all numbers of steps, all geometries. -/
def RPre [LamR] (C : ∀ (_cH _CH _ν₀ _κ₁ _ε _Cd : ℝ) (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop) : Prop :=
  ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k → ∃ cH CH ν₀ : ℝ, 0 < cH ∧ cH ≤ 1 ∧ 1 ≤ CH ∧ 0 < ν₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ A : RBase, A.OK → A.δ = δ → A.Mc = Mc → A.gM = gM → A.k = k → A.γ ≤ γ₀ → ∀ κ₁ ε : ℝ, 0 < κ₁ → 0 < ε → ∃ Cd K₀ : ℝ, 1 ≤ Cd ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ cR₀ : ℝ, 0 < cR₀ ∧ ∀ cR : ℝ, 0 < cR → cR ≤ cR₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η₀ → C cH CH ν₀ κ₁ ε Cd A K cR P

/-- the common form for claims that contain only the base, `K` and `cR`. -/
def RLem [LamR] (C : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop) : Prop :=
  RPre fun _ _ _ _ _ _ A K cR => fun {_ _} _ {_} P => C A K cR P

/-! ## systems with regions -/

/-- the family in the state `k` of the switches. -/
def stK (K₁ J : Fam g) (k : ↥J → Bool) : Fam g := K₁ ∪ (univ.filter fun c : ↥J => k c = true).image Subtype.val

/-- the sites of the height `h` over the removed and failed cubes of a component, over its set `𝒲`. -/
def ovR (h : ℕ) (c : Str g.p) : Finset (Si (side M h)) := univ.filter fun x => up M h x ∈ c.RN g.N g.bx g.ρf
def ovW (h : ℕ) (c : Str g.p) : Finset (Si (side M h)) := univ.filter fun x => up M h x ∈ c.WW g

/-- the place of the switch of a component on the finest lattice (not empty for a component). -/
def plW (c : Str g.p) : Finset (Si (side M g.N)) := if (ovW g.N c).Nonempty then ovW g.N c else univ
theorem plW_ne (c : Str g.p) : (plW c).Nonempty := by
  unfold plW
  split_ifs with h
  · exact h
  · exact ⟨fun _ => 0, Finset.mem_univ _⟩

/-- **the system of the regions** in `J`: one switch for every component, network weights with the rate `r` per unit of the lattice of height `h`. -/
def regW (h : ℕ) (J : Fam g) (r : ℝ) (hr : 0 ≤ r) : Wts (Si (side M g.N)) ↥J :=
  netWts NewLeanP5.dT (fun c : ↥J => plW c.1) (fun _ => 1) (r * (1 / 5 : ℝ) ^ (g.N - h)) (fun c => plW_ne c.1) (fun _ => le_refl 1) (mul_nonneg hr (by positivity))

/-- the system of the parameters `s` and the switches of `J`. -/
def sysJ (h : ℕ) (s : Sys (Si (side M g.N))) (J : Fam g) (r : ℝ) (hr : 0 ≤ r) : Sys (Si (side M g.N)) := s.prod (regW h J r hr).swi

/-- the state of the switches at a point of the system. -/
def kapO {h : ℕ} {s : Sys (Si (side M g.N))} {J : Fam g} {r : ℝ} {hr : 0 ≤ r} (ω : (sysJ h s J r hr).Om) : ↥J → Bool := fun c => (sndO ω c : Bool)
def ordO {h : ℕ} {s : Sys (Si (side M g.N))} {J : Fam g} {r : ℝ} {hr : 0 ≤ r} (ω : (sysJ h s J r hr).Om) : s.Om := fstO ω

/-- the range of the dependence on a region. -/
def RPar.ro : ℕ → ℕ
  | 0 => 0
  | h + 1 => max (5 * (RPar.ro h + P.s h + 2)) (P.rh (h + 1) / 3)

/-- the deep sites of all heights. -/
def dpS (K : Fam g) : (h : ℕ) → Finset (Si (side M h))
  | 0 => if 0 < g.N then deepS K 0 else ∅
  | h + 1 => if h + 1 < g.N then deepS K (h + 1) else layA K h 1

/-! ## held data -/

/-- **the held data satisfy the conditions** (OKw), step by step from the height `h` upwards: relative labels of the held sites away from the violated elements at most `K² p`, in the outermost layer at most `K p`; the condition of every site, bond and plaquette in the held set without a deep site, with `K⁴ p`. For the finest level the violated elements and the boxes are excluded. -/
def RPar.OKw [LamR] (K : ℝ) (σ : Fam g) (w : Wd M) : (n : ℕ) → (h : ℕ) → Yy (side M h) → Prop
  | 0, _, _ => True
  | n + 1, h, y =>
    let Y := P.cn h σ y w 0
    let ex : El (side M h) → Prop := fun e => if h + 1 < g.N then ¬ Disjoint (ste e) (dpS σ (h + 1)) else e ∈ ((Str.joinF σ).t h).1 ∨ ¬ Disjoint (ste e) (RR σ (h + 1))
    (∀ x ∈ HO σ h, x ∉ layA σ h 2 → P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) ∧ P.p.labLe h (P.s h) P.c₇ (K ^ 2 * P.pk (h + 1)) Y y x) ∧
    (∀ x ∈ outS σ h, P.p.labLe h (P.s h) P.c₇ (K * P.pk (h + 1)) Y y x) ∧
    (∀ e : El (side M h), ste e ⊆ HO σ h → ¬ ex e → (∀ y₁, e ≠ Sum.inr (Sum.inl y₁)) → P.p.cnd h (K ^ 4 * P.pk (h + 1)) Y y.1 e) ∧ RPar.OKw K σ w n (h + 1) Y

/-- the conditions of the unit lattice at the elements that touch the removed and failed cubes and are not deep. -/
def RPar.OKz (K : ℝ) (σ : Fam g) (y : Yy (side M 0)) : Prop :=
  let R : Finset (Si (side M 0)) := σ.biUnion fun c => ovR 0 c
  (∀ x ∈ R, x ∉ dpS σ 0 → P.p.cndX 0 (2 * K * P.pk 1) y x) ∧
  (∀ b : Bo (side M 0), (b.1 ∈ R ∨ b.1 + ev _ b.2 ∈ R) → b.1 ∉ dpS σ 0 → b.1 + ev _ b.2 ∉ dpS σ 0 → cndB (2 * K * P.pk 1) y b) ∧
  ∀ q : Pl (side M 0), (∃ i j : Fin 2, q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2 ∈ R) → (∀ i j : Fin 2, q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2 ∉ dpS σ 0) → cndP (P.p.eh 0) (2 * K * P.pk 1) y q

/-! ## admissible families -/

/-- **a reference** of the configuration `y` on the ball of radius `R` around `q`, in the gauge `lam`: a real critical configuration with the data of `y`. -/
structure RPar.IsRef [LamR] (h : ℕ) (F : FF M g.N) (y : Yy (side M h)) (lam : Si (side M h) → ℝ) (q : Si (side M h)) (R : ℕ) : Prop where
  crit : P.p.CritF h F
  real : F.Real
  z : ∀ x, NewLeanP5.dT x q ≤ R → F.dat h P.p.x₀ x = (P.p.eps h : ℂ) * Complex.exp (-Complex.I * lam x) * y.1 x
  u : ∀ b : Bo (side M h), NewLeanP5.dT b.1 q ≤ R → NewLeanP5.dT (b.1 + ev _ b.2) q ≤ R →
    Complex.exp (Complex.I * (5 ^ (g.N - h) * Qb g.N h F.α b)) = Complex.exp (-Complex.I * lam b.1) * (y.2 b : ℂ) * Complex.exp (Complex.I * lam (b.1 + ev _ b.2))

/-- two configurations agree at a site and at the bonds that start there. -/
def agr {n : ℕ} (y y' : Yy n) (x : Si n) : Prop := y.1 x = y'.1 x ∧ ∀ μ, y.2 (x, μ) = y'.2 (x, μ)

/-- **admissible families** of the height `h`: configurations `Y ω k` for the parameters `ω` of `s` and the states `k` of the regions in `J`, the regions of `K₁` being present. The number `t ≤ 1` measures the size of the references: the induction uses `t = 1`, one step leads from `t = 1` to `t = 1/2`. -/
structure RPar.Adm [LamR] (K cR t : ℝ) (h : ℕ) (s : Sys (Si (side M g.N))) (K₁ J : Fam g) (w : Wd M) (Y : s.Om → (↥J → Bool) → Yy (side M h)) : Prop where
  /-- (A1) a region acts within the range `ro h` of its removed cubes only -/
  A1 : ∀ ω (k k' : ↥J → Bool) (c : ↥J), (∀ c', c' ≠ c → k c' = k' c') → ∀ x, (∀ z ∈ ovR h c.1, P.ro h < NewLeanP5.dT x z) → agr (Y ω k) (Y ω k') x
  /-- (A2) near the removed sites of the regions that are present nothing depends on the parameters -/
  A2 : ∀ ω ω' k x, (∃ z ∈ RR (stK K₁ J k) h, NewLeanP5.dT x z ≤ 4 * P.rh h) → agr (Y ω k) (Y ω' k) x
  /-- (A3), (A0) references with a gauge function without parameters, for every state, with the bound `t cR`; the values of their curvature over the ball of half the radius are small -/
  A3 : ∀ k q, (∀ x, NewLeanP5.dT x q ≤ P.rh h → x ∉ dpS (stK K₁ J k) h) → ∃ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), FBd g.N h s F (t * cR) ∧
    (∀ ω (p : Pl (side M g.N)), NewLeanP5.dT (prj g.N h p.1) q ≤ P.rh h / 2 → ‖cur (F ω).α p‖ ≤ t * P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h)) ∧
    ∀ ω, P.IsRef h (F ω) (Y ω k) lam q (P.rh h)
  /-- (A4) the held data satisfy the conditions -/
  A4 : ∀ ω k, P.OKw K (stK K₁ J k) w (g.N - h) h (Y ω k)

/-- the systems that are allowed at the height `h`: total rate `.9 γ`, regions with a rate `r ≤ γ/20`. -/
def AdmSys (γ : ℝ) (h : ℕ) (s : Sys (Si (side M g.N))) (J : Fam g) (r : ℝ) (hr : 0 ≤ r) : Prop := r ≤ γ / 20 ∧ SysH g.N h (9 / 10 * γ) (sysJ h s J r hr)

/-! ## the tower of centres -/

/-- the size of the fields of the height `i` along the tower of centres; summable over any number of heights. -/
def RPar.Usz (K : ℝ) (i : ℕ) : ℝ := K ^ 6 * (P.p.xh i + P.rh i * Real.sqrt (P.p.eh i) * P.pk i)

/-- references with the bound `Usz` at every cube whose ball misses the deep sites. -/
def RPar.RefU [LamR] (K : ℝ) (i : ℕ) (σ : Fam g) (y : Yy (side M i)) : Prop :=
  ∀ q, (∀ x, NewLeanP5.dT x q ≤ P.rh i → x ∉ dpS σ i) → ∃ (lam : Si (side M i) → ℝ) (F : FF M g.N), P.IsRef i F y lam q (P.rh i) ∧ FBd g.N i (SysPt _) (fun _ => F) (P.Usz K i) ∧
    ∀ p : Pl (side M g.N), NewLeanP5.dT (prj g.N i p.1) q ≤ P.rh i / 2 → ‖cur F.α p‖ ≤ P.Omg K i * (1 / 25 : ℝ) ^ (g.N - i)

/-- the tower over a configuration of the unit lattice: the centres with the shift, all fluctuations 0. -/
def RPar.tow [LamR] (σ : Fam g) (w : Wd M) (y₀ : Yy (side M 0)) : (i : ℕ) → Yy (side M i)
  | 0 => y₀
  | i + 1 => P.cS i σ (RPar.tow σ w y₀ i) w 0

/-! ## the induction statement -/

/-- the hole-free local energy and interaction at the height `h`. (`P.eL h = P.eLh (h+1)`.) -/
def RPar.cLh [LamR] (h : ℕ) (y : Yy (side M h)) (q : Si (side M h)) : FF M g.N := P.p.cF h (P.rh h / 4) y q
def RPar.eLh [LamR] (h : ℕ) (y : Yy (side M h)) (q : Si (side M h)) : ℝ := (mE h P.p.x₀ (P.cLh h y q) q).re / P.p.e₀ ^ 2
def RPar.wLh [LamR] (h : ℕ) (y : Yy (side M h)) (q : Si (side M h)) : ℝ := (P.p.WW P.μ₀ h q (P.cLh h y q)).re

/-- the constant of the identity: per step and coarse site that is not removed `(1/π) (2π)^249 exp(-vac)`. -/
def RPar.Cst [LamR] (σ : Fam g) : (n : ℕ) → (h : ℕ) → ℝ
  | 0, _ => 1
  | n + 1, h => RPar.Cst σ n (h + 1) * ∏ q ∈ univ \ RR σ h, (Real.pi⁻¹ * (2 * Real.pi) ^ 249 * Real.exp (-P.vS h q))

/-- (C0) the exact identity. -/
def RPar.IdC [LamR] (h : ℕ) (σ : Fam g) (w : Wd M) (y : Yy (side M h)) : Prop :=
  P.GG σ w (g.N - h) h y = P.Cst σ (g.N - h) h * Real.exp (-(∑ q ∈ univ \ RR σ h, ((P.Fh h).mS σ y w q + (P.Fh h).WS σ y w q)) - ∑ i ∈ Ico h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh h).tS σ y w i q) ∧ 0 < P.GG σ w (g.N - h) h y

/-- the switches of the labels that are introduced at the height `h`: one for every element of `ι`, at the place `pl`, with a number `a ≥ 1` and the rate `r` per unit of the height `h`. -/
def swL (h : ℕ) {ι : Type} (pl : ι → Finset (Si (side M g.N))) (a : ι → ℝ) (r : ℝ) (hne : ∀ i, (pl i).Nonempty) (ha : ∀ i, 1 ≤ a i) (hr : 0 ≤ r) : Wts (Si (side M g.N)) ι :=
  netWts NewLeanP5.dT pl a (r * (1 / 5 : ℝ) ^ (g.N - h)) hne ha (mul_nonneg hr (by positivity))

/-- (C0) for all families and all admissible configurations without parameters: the integral over the live labels above the height `h` is the exponential of minus the functions with regions. -/
def RPar.IndC0 [LamR] (K cR : ℝ) (h : ℕ) : Prop := ∀ σ : Fam g, IsFam g σ → ∀ (w : Wd M) (y : Yy (side M h)), P.Adm K cR 1 h (SysPt _) σ ∅ w (fun _ _ => y) → P.IdC h σ w y

/-- (C1), (C2): bounds `K` for the interactions, `e^(3 L h)` for the energies; away from the removed set the differences to the hole-free functions are at most `exp(-(γ/200) K L h)` (this exponent gains the factor 125 of one step, `rh` need not). The cube `q` is not over `𝒲(c)` for the `c` whose switches are parameters. -/
def RPar.IndC1 [LamR] (A : RBase) (K cR : ℝ) (h : ℕ) : Prop := ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)), IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y →
    ∀ q, q ∉ RR K₁ h → (∀ c ∈ J, q ∉ ovW h c) → (∀ x, NewLeanP5.dT x q ≤ P.rh h → x ∉ dpS K₁ h) → ∀ x, prj g.N h x = q →
      (sysJ h s J r hr).NB x (fun ω => (((P.Fh h).WS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q : ℝ) : ℂ)) K ∧
      (sysJ h s J r hr).NB x (fun ω => (((P.Fh h).mS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q : ℝ) : ℂ)) (Real.exp (3 * P.LL h)) ∧
      ((∀ z ∈ RR K₁ h, P.rh h ≤ NewLeanP5.dT q z) →
        (sysJ h s J r hr).NB x (fun ω => (((P.Fh h).mS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q - P.eLh h (Y (ordO ω) (kapO ω)) q : ℝ) : ℂ)) (Real.exp (-(A.γ / 200) * (K * P.LL h))) ∧
        (sysJ h s J r hr).NB x (fun ω => (((P.Fh h).WS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q - P.wLh h (Y (ordO ω) (kapO ω)) q : ℝ) : ℂ)) (Real.exp (-(A.γ / 200) * (K * P.LL h))))

/-- (C3), first part: the terms that were taken out depend very little on the labels that are introduced at the height `h` (their numbers `a` divided by `K`). -/
def RPar.IndC3 [LamR] (A : RBase) (K cR : ℝ) (h : ℕ) : Prop := ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (ι : Type) [Fintype ι] (pl : ι → Finset (Si (side M g.N))) (a : ι → ℝ) (r₂ : ℝ) (hne : ∀ i, (pl i).Nonempty) (ha : ∀ i, 1 ≤ a i) (hr₂ : 0 ≤ r₂) (r : ℝ) (hr : 0 ≤ r),
    IsFam g (K₁ ∪ J) → Disjoint K₁ J → (∀ i, K ≤ a i) → ∀ hK : ∀ i, 1 ≤ a i / K, AdmSys A.γ h (s.prod (swL h pl a r₂ hne ha hr₂).swi) J r hr →
      ∀ Y : (s.prod (swL h pl a r₂ hne ha hr₂).swi).Om → (↥J → Bool) → Yy (side M h), P.Adm K cR 1 h _ K₁ J w Y → ∀ i, h ≤ i → i < g.N → ∀ q ∈ HO K₁ i \ RR K₁ (i + 1), (∀ c ∈ J, q ∉ ovW (i + 1) c) → ∀ x, prj g.N (i + 1) x = q → ∀ hr' : 0 ≤ A.γ / 20,
        (sysJ (i + 1) (s.prod (swL h pl (fun i => a i / K) r₂ hne hK hr₂).swi) J (A.γ / 20) hr').NB x
          (fun ω => (((P.Fh h).tS (stK K₁ J (kapO ω)) (Y (pairO (fstO (ordO ω)) (sndO (ordO ω))) (kapO ω)) w i q - (P.Fh h).tS (stK K₁ J (kapO ω)) (Y (pairO (fstO (ordO ω)) fun _ => false) (kapO ω)) w i q : ℝ) : ℂ))
          (2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - h) * P.rh h))

/-- (C3), second part: they depend by terms of their own size on the states of the regions, with the higher rate `γ/20` per unit of their own height. -/
def RPar.IndC3b [LamR] (A : RBase) (K cR : ℝ) (h : ℕ) : Prop := ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r), IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr →
  ∀ Y : s.Om → (↥J → Bool) → Yy (side M h), P.Adm K cR 1 h s K₁ J w Y → ∀ i, h ≤ i → i < g.N → ∀ q ∈ HO K₁ i \ RR K₁ (i + 1), (∀ c ∈ J, q ∉ ovW (i + 1) c) → ∀ x, prj g.N (i + 1) x = q → ∀ hr' : 0 ≤ A.γ / 20,
    (sysJ (i + 1) s J (A.γ / 20) hr').NB x (fun ω => (((P.Fh h).tS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w i q - (P.Fh h).tS K₁ (Y (ordO ω) fun _ => false) w i q : ℝ) : ℂ)) (3 * Real.exp (3 * P.LL (i + 1)))

/-- **the induction statement at the height `h`** for the functions with regions. -/
structure RPar.RegInd [LamR] (A : RBase) (K cR : ℝ) (h : ℕ) : Prop where
  C0 : P.IndC0 K cR h
  C1 : P.IndC1 A K cR h
  C3 : P.IndC3 A K cR h
  C3b : P.IndC3b A K cR h

end

end PaperLean
