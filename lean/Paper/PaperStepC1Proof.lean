import PaperIndG
import PaperShfProof
import PaperVertProof
import PaperLawProof
import PaperStepOneProof
import PaperFlowProof
import PaperTayRProof
import PaperAdmProof
import PaperComProof
import PaperGeoProof
import PaperElpProof
import PaperEngProof
import PaperCooProof

/-!
# L9, L10: the bounds (C1), (C2) of the functions with regions go from the height `h+1` to the height `h`

`stepC1 (hD : DensReg) : StepC1` (Paper/PaperIndF.lean). `DensReg` is the only hypothesis. Helper lemmas in `PaperLean.C1P`.

* Part 1 : a local function at the critical configuration of the folded data of a configuration with a reference (`ref_val`, `near_ref`); `cmpG`, `fo_cmpG` : `Compar` without gauge function for all rates.
* Part 2 : one reference for all states of the regions (`ref_all`); `Nu`, `Nu.val` : values and norms of a local function at `cLh`, comparison with its value at the reference.
* Part 3 : `tr` : the new configurations are an admissible family of the height `h+1` up to gauge functions that are 1 at the held sites, and norms for this family are norms at the height `h`; `nb_rate` : smaller rates of the regions.
* Part 4 : `up_all` : energies and interactions at the 125 sites, from the induction statement of the height `h+1`; `miss`, `miss0`.
* Parts 5, 6 : `real_step`, `step_cmp` : a local function of the height `h+1` at the centre against the reference of the height `h`; `ker_all` : the kernel.
* Part 7 : `cS_near` : near a cube that is far from the removed set the new configuration is the centre, without held labels and without shift.
* Part 8 : the energies (`mS_bd`, `mS_c2`).
* Part 9 : `split` : from cubes that are not over the regions of `J` to all cubes (a region over the cube is fixed, on or off); `gx_all`, `ind_all`.
* Part 10 : the relevant part (`rel1`, `rel2`, `rel3`); `wLh_eq` : the hole-free interaction by the recursion of the flow.
* Part 11 : the interactions (`WS_bd`, `WS_c2`).
* Part 12 : `vs_ex` : the densities at the vacuum. Parts 13 to 15 : numbers and constants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 1: a local function at the folded data of a configuration with a reference -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba sv famD famP fo foB_le foB_ball cm_c0)
open TyR (foSL foBL)

variable [LamR]
variable {M N i : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM : ℝ}

theorem minF1_mono {δ Mc g g' : ℝ} (h : MinF1 δ Mc g k) (hg : g' ≤ g) : MinF1 δ Mc g' k := fun M N i _ a b K x₀ c d =>
  ⟨fun s hs => (h M N i a b K x₀ c d).1 s (CoP.sys_mono hs hg), (h M N i a b K x₀ c d).2⟩

theorem ba_mono {gf : ℝ} (B : Ba p k gM i) (h0 : 0 < gf) (h1 : gf ≤ gM) : Ba p k gf i :=
  ⟨B.hδ, B.hMc, h0, h1.trans B.hg1, minF1_mono B.F1 h1, B.hol, B.hc₀, B.div, B.hi, B.hx, B.hx'⟩

/-- `Compar` without a gauge function, for all rates. -/
def CmpG (δ Mc gM : ℝ) (k : MinC) (C c₁ : ℝ) : Prop := ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ →
  ∀ (gf g₂ cR κd : ℝ), 0 < g₂ → g₂ ≤ gf → gf ≤ gM → 0 < cR → C * cR ≤ c₁ → p.x₀ * 5 ^ (N - i) ≤ cR → 0 ≤ κd → κd ≤ cR →
    ∀ s : Sys (Si (side M N)), SysH N i (gf - g₂) s → ∀ (fld : Si (side M N) → Si (side M N)) (q : Si (side M i)) (R : ℕ), (∀ x x', dT (fld x) (fld x') ≤ dT x x') → (∀ x, dT (prj N i x) q ≤ 2 * R → fld x = x) →
      ∀ F₁ F₂ : s.Om → FF M N, (∀ ω, p.CritF i (F₁ ω)) → (∀ ω, p.CritF i (F₂ ω)) → FBd N i s F₁ cR → FBd N i (s.comap fld) F₂ cR →
        (∀ x, dT (prj N i x) q ≤ 2 * R →
          s.NB x (fun ω => (F₂ ω).dat i p.x₀ (prj N i x) - (F₁ ω).dat i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => (F₂ ω).dat' i p.x₀ (prj N i x) - (F₁ ω).dat' i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
          ∀ μ, dT (prj N i x + ev _ μ) q ≤ 2 * R → s.NB x (fun ω => Qb N i (F₂ ω).α (prj N i x, μ) - Qb N i (F₁ ω).α (prj N i x, μ)) (κd * (1 / 5 : ℝ) ^ (N - i))) →
        ∀ (cD B : ℝ) (f : Si (side M i) → FF M N → ℂ), C * cR ≤ cD → cD ≤ k.c₂ → Loc p gf cD i f B → ∀ x, prj N i x = q → s.NB x (fun ω => f q (F₁ ω) - f q (F₂ ω)) (C * B * (Real.exp (-g₂ * R) + κd / cR))

theorem cmpG {δ Mc gM : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (hF1 : MinF1 δ Mc gM k) : ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ c₁ ≤ k.c₂ ∧ CmpG δ Mc gM k C c₁ := by
  obtain ⟨C, c₁, h1, h2, h3, H⟩ := compar δ Mc gM k hδ hMc hg hg1 hF1
  refine ⟨C, c₁, h1, h2, h3, ?_⟩
  intro M N i _ hi p e1 e2 e3 hd hx gf g₂ cR κd g1 g2 g3 hc hc1 hxc hκ hκc s hs fld q R f1 f2 F₁ F₂ c1 c2 b1 b2 hcl cD B f d1 d2 hf x hx'
  refine (H M N i hi p e1 e2 e3 hd hx gf g₂ cR κd g1 g2 g3 hc hc1 hxc hκ hκc s hs fld q R f1 f2 F₁ F₂ c1 c2 b1 b2 (fun _ => 0) (fun x hx => ?_)).1 cD B f d1 d2 hf x hx'
  obtain ⟨a1, a2, a3⟩ := hcl x hx
  refine ⟨a1.congr fun ω => ?_, a2.congr fun ω => ?_, fun μ hμ => (a3 μ hμ).congr fun ω => ?_⟩ <;> simp

/-- **the folded function against the function of a family**, whose data are near the folded ones. -/
theorem fo_cmpG (B : Ba p k gM i) {Cp c₁ : ℝ} (hCp : 1 ≤ Cp) (hc₁ : c₁ ≤ k.c₂) (hcm : CmpG p.δ p.Mc gM k Cp c₁) {gf g₂ : ℝ} (g1 : 0 < g₂) (g2 : g₂ ≤ gf) (g3 : gf ≤ gM) {cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gf cf i f BB) (hcf : cf ≤ k.c₂)
    {s₁ : ℕ} (hs1 : 1 ≤ s₁) (hn : 4 * s₁ + 4 ≤ side M i) (q : Si (side M i))
    {S : Sys (Si (side M N))} (hS : SysH N i (gf - g₂) S) {ζ ζ' : S.Om → Sc M i} {a : S.Om → Bf M i} {F : S.Om → FF M N} {τ cb κd : ℝ} (h0 : 0 ≤ τ) (hcb : 0 < cb) (hτ : k.Cm * (9 * τ) ≤ cb) (hcb1 : Cp * cb ≤ c₁) (hcb2 : Cp * cb ≤ cf) (hxc : p.x₀ * 5 ^ (N - i) ≤ cb)
    (hκ : 0 ≤ κd) (hκc : κd ≤ cb) (hD : DBd N i S ζ ζ' a τ) (hF : ∀ ω, p.CritF i (F ω)) (hFb : FBd N i S F cb) {R : ℕ} (hR : 2 * R ≤ s₁)
    (hcl : ∀ x, dT (prj N i x) q ≤ 2 * R → S.NB x (fun ω => ζ ω (prj N i x) - (F ω).dat i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧ S.NB x (fun ω => ζ' ω (prj N i x) - (F ω).dat' i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
      ∀ μ, dT (prj N i x + ev _ μ) q ≤ 2 * R → S.NB x (fun ω => a ω (prj N i x, μ) - Qb N i (F ω).α (prj N i x, μ)) (κd * (1 / 5 : ℝ) ^ (N - i))) :
    ∀ x, prj N i x = q → S.NB x (fun ω => f q (F ω) - f q (fo p i s₁ q (ζ ω) (ζ' ω) (a ω))) (Cp * BB * (Real.exp (-g₂ * R) + κd / cb)) := by
  have hCm := k.Cm_le
  have hSM : SysH N i gM S := CoP.sys_mono hS (by linarith)
  have h9 : 9 * τ ≤ k.Cm * (9 * τ) := le_mul_of_one_le_left (by positivity) hCm
  have hcRc : cb ≤ k.c₂ := (le_mul_of_one_le_left hcb.le hCp).trans (hcb1.trans hc₁)
  obtain ⟨fl, hfl1, hfl2, hfl3⟩ := fineFold M N i s₁ B.hi hn hs1 q
  have hS2 : SysH N i gM (S.comap fl) := CoP.sys_comap hSM B.hg.le hfl1
  have hD2 := TyR.dbd_fold hSM B.hg.le B.hg1 B.hi hn q hfl2 h0 hD
  obtain ⟨g1', g2', g3'⟩ := famD B hS2 (by positivity) (h9.trans (hτ.trans hcRc)) hD2
  refine hcm M N i B.hi p rfl rfl B.hc₀ B.div B.hx gf g₂ cb κd g1 g2 g3 hcb hcb1 hxc hκ hκc S hS fl q R hfl1 (fun x hx => hfl3 x (hx.trans hR)) F (fun ω => fo p i s₁ q (ζ ω) (ζ' ω) (a ω)) hF g1' hFb (MiP.FBd.mono' g3' hτ) (fun x hx => ?_) cf BB f hcb2 hcf hf
  obtain ⟨c1, c2, c3⟩ := hcl x hx
  have hfx : fold s₁ q (prj N i x) = prj N i x := (foldLaw (side M i) s₁ hn hs1 q).2.1 _ (hx.trans hR)
  refine ⟨c1.congr fun ω => ?_, c2.congr fun ω => ?_, fun μ hμ => (c3 μ hμ).congr fun ω => ?_⟩
  · refine congrArg (· - (F ω).dat i p.x₀ (prj N i x)) ((congrFun (g2' ω).1 _).trans ?_)
    exact congrArg (ζ ω) hfx
  · refine congrArg (· - (F ω).dat' i p.x₀ (prj N i x)) ((congrFun (g2' ω).2.1 _).trans ?_)
    exact congrArg (ζ' ω) hfx
  · refine congrArg (· - Qb N i (F ω).α (prj N i x, μ)) ((congrFun (g2' ω).2.2 _).trans ?_)
    exact foB_ball hn hs1 q (a ω) (prj N i x, μ) (hx.trans hR) (hμ.trans hR)

variable {κ : ℕ} {g : Geom M κ} {P : RPar g}

/-- a reference in the ball is near the configuration, in the form of `TyR.Near`, without labels. -/
theorem near_ref (hi : i ≤ g.N) {F : FF M g.N} {y : Yy (side M i)} {lam : Si (side M i) → ℝ} {q : Si (side M i)} {R t : ℕ} (H : P.IsRef i F y lam q R) (ht : t ≤ R) {Ω : ℝ} (hcu : ∀ r : Pl (side M i), dT r.1 q ≤ t → |AdS.cuR (AdS.ang i F) r| ≤ Ω) :
    TyR.Near P.p t q F (0 : (Empty → ℂ) →ₗ[ℂ] Sc M i) (0 : (Empty → ℂ) →ₗ[ℂ] Bf M i) Ω (fun u => u.elim) y (fun x => Circle.exp (-lam x)) (AdS.ang i F) := by
  refine ⟨fun x hx => ?_, fun b hb hb' => ⟨?_, ?_⟩, fun r hr => ?_⟩
  · rw [H.z x (hx.trans ht), LinearMap.zero_apply, Pi.zero_apply, add_zero, Circle.coe_exp]
    rw [show ((-lam x : ℝ) : ℂ) * Complex.I = -Complex.I * lam x by push_cast; ring]
    ring
  · have h := AdS.ref_u hi H (hb.trans ht) (hb'.trans ht)
    show Circle.exp (-lam b.1) * y.2 b * (Circle.exp (-lam (b.1 + ev _ b.2)))⁻¹ = Circle.exp (AdS.ang i F b)
    rw [h, Circle.exp_neg, Circle.exp_neg, inv_inv]
    show (Circle.exp (lam b.1))⁻¹ * (Circle.exp (lam b.1) * Circle.exp (AdS.ang i F b) * (Circle.exp (lam (b.1 + ev _ b.2)))⁻¹) * Circle.exp (lam (b.1 + ev _ b.2)) = _
    group
  · rw [LinearMap.zero_apply, Pi.zero_apply, add_zero]; exact (AdS.Qb_ang hi H.real b).symm
  · exact hcu r (by simpa using hr 0 0)

/-- **the value at the folded data of a configuration with a reference.** -/
theorem ref_val {gf cf BB : ℝ} (B : Ba P.p k gf i) {f : Si (side M i) → FF M g.N → ℂ} (hf : Loc P.p gf cf i f BB) {s₁ : ℕ} (hs1 : 1 ≤ s₁) (hn : 4 * s₁ + 4 ≤ side M i) {F : FF M g.N} (hFr : F.Real) {τ Ω : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hτf : k.Cm * τ ≤ cf)
    (hb1 : ∀ x, ‖F.dat i P.p.x₀ x‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - i)) (hb3 : ∀ b, ‖Qb g.N i F.α b‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - i)) (hΩ : 0 ≤ Ω) (hΩ1 : 2 * (s₁ : ℝ) * Ω ≤ 1) (hΩ2 : 2 * (s₁ : ℝ) * Ω ≤ τ)
    {Y : Yy (side M i)} {q : Si (side M i)} {μ : Si (side M i) → Circle} {A : Bo (side M i) → ℝ} (H : TyR.Near P.p s₁ q F (0 : (Empty → ℂ) →ₗ[ℂ] Sc M i) (0 : (Empty → ℂ) →ₗ[ℂ] Bf M i) Ω (fun u => u.elim) Y μ A) :
    f q (P.p.cF i s₁ Y q) = f q (fo P.p i s₁ q (F.dat i P.p.x₀) (F.dat' i P.p.x₀) (Qb g.N i F.α)) := by
  have h := ShQ.fo_real B hf hs1 hn (F := F) rfl rfl h0 hτ hτf (fun x => by rw [LinearMap.zero_apply, add_zero]; exact hb1 x) (fun b => by rw [LinearMap.zero_apply, add_zero]; exact hb3 b) hΩ hΩ1 hΩ2 H
  rw [h]
  simp only [LinearMap.zero_apply, add_zero]
  rw [show CeP.cj (F.dat i P.p.x₀) = F.dat' i P.p.x₀ from funext fun x => (AdS.dat_real hFr x).symm]

/-- the solution for the own data. -/
theorem sv_self (B : Ba p k gM i) {F : FF M N} (hF : p.CritF i F) (hb : FBd N i (SysPt _) (fun _ => F) k.c₀) : sv p i (F.dat i p.x₀) (F.dat' i p.x₀) (Qb N i F.α) = F := by
  unfold sv; rw [B.hc₀]
  exact TaP.solv_eq B.F1 B.div B.hi p.K B.hx B.hx' hF hb

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 2: one reference for all states of the regions; the value and the norms at the folded data -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba sv famD famP fo foB_le foB_ball cm_c0)
open AdS (Rf DatP ang cuR)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

/-- **one reference for all states**, at a cube that is not over the regions in `J`. -/
theorem ref_all (hK : 1 ≤ K) (hP : P.Good A K cR 1) {i : ℕ} (hi : i ≤ g.N) {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {Y : s.Om → (↥J → Bool) → Yy (side M i)} (hY : P.Adm K cR 1 i s K₁ J w Y)
    {q : Si (side M i)} (hq : ∀ c ∈ J, q ∉ ovW i c) (hb : ∀ x, dT x q ≤ P.rh i → x ∉ dpS K₁ i) :
    ∃ (lam : Si (side M i) → ℝ) (F : s.Om → FF M g.N), Rf P.p i s F cR ∧ (∀ ω (p : Pl (side M g.N)), dT (prj g.N i p.1) q ≤ P.rh i / 2 → ‖cur (F ω).α p‖ ≤ P.Omg K i * (1 / 25 : ℝ) ^ (g.N - i)) ∧
      (∀ ω k x, dT x q ≤ P.rh i → agr (Y ω k) (Y ω fun _ => false) x) ∧ ∀ ω k, P.IsRef i (F ω) (Y ω k) lam q (P.rh i) := by
  obtain ⟨lam, F, h1, h2, h3⟩ := hY.A3 (fun _ => false) q (by rw [TyR.stK_off]; exact hb)
  rw [one_mul] at h1
  have hst : ∀ ω k x, dT x q ≤ P.rh i → agr (Y ω k) (Y ω fun _ => false) x := fun ω k z hz => by
    have h1 := TyR.sw_const (fun k => ((Y ω k).1 z, fun μ => (Y ω k).2 (z, μ))) (fun k k' c hc => by
      obtain ⟨a1, a2⟩ := hY.A1 ω k k' c hc z fun z' hz' => TyR.geo1d hK hP hi (hq c.1 c.2) hz hz'
      exact Prod.ext a1 (funext a2)) k (fun _ => false)
    exact ⟨congrArg Prod.fst h1, fun μ => congrFun (congrArg Prod.snd h1) μ⟩
  refine ⟨lam, F, ⟨fun ω => (h3 ω).crit, fun ω => (h3 ω).real, h1⟩, fun ω p hp => ?_, hst, fun ω k => ⟨(h3 ω).crit, (h3 ω).real, fun x hx => ?_, fun b hb hb' => ?_⟩⟩
  · have := h2 ω p hp; rwa [one_mul] at this
  · rw [(hst ω k x hx).1]; exact (h3 ω).z x hx
  · rw [show (Y ω k).2 b = (Y ω fun _ => false).2 b from (hst ω k b.1 hb).2 b.2]; exact (h3 ω).u b hb hb'

/-- the numbers of the comparison at one height; the data have at most the size `cb / (9 Cm)`. -/
structure Nu (P : RPar g) (A : RBase) (K cR Cd Cp c₁ cb cD : ℝ) : Prop where
  K1 : 1 ≤ K
  ok : A.OK
  good : P.Good A K cR 1
  cR0 : 0 < cR
  hd : DatP P.p.δ P.p.Mc A.gM A.k Cd
  Cd1 : 1 ≤ Cd
  Cp1 : 1 ≤ Cp
  c₁k : c₁ ≤ A.k.c₂
  hcm : CmpG P.p.δ P.p.Mc A.gM A.k Cp c₁
  cb0 : 0 < cb
  cb1 : Cp * cb ≤ c₁
  cb2 : Cp * cb ≤ cD
  cDk : cD ≤ A.k.c₂
  xcb : ∀ i, i ≤ g.N → P.p.x₀ * 5 ^ (g.N - i) ≤ cb
  cRb : 9 * A.k.Cm * (Cd * cR) ≤ cb
  om0 : ∀ i, 0 ≤ P.Omg K i
  om : ∀ i, i ≤ g.N → 9 * A.k.Cm * (P.rh i / 2 * P.Omg K i) ≤ cb
  rh100 : ∀ i, i ≤ g.N → 100 ≤ P.rh i

variable {Cd Cp c₁ cb cD : ℝ}

namespace Nu
variable (N : Nu P A K cR Cd Cp c₁ cb cD)
include N

theorem ba {i : ℕ} (hi : i ≤ g.N) : Ba P.p A.k A.gM i where
  hδ := by rw [N.good.hδ]; exact N.ok.δ_pos
  hMc := by rw [N.good.hMc]; exact N.ok.Mc_le
  hg := N.ok.gM_pos
  hg1 := N.ok.gM_le
  F1 := by rw [N.good.hδ, N.good.hMc]; exact N.ok.F1
  hol := by rw [N.good.hδ, N.good.hMc]; exact N.ok.hol
  hc₀ := N.good.hc₀
  div := N.good.div
  hi := hi
  hx := N.good.x_pos.le
  hx' := (N.xcb i hi).trans ((le_mul_of_one_le_left N.cb0.le N.Cp1).trans (N.cb1.trans N.c₁k))

theorem cbk : cb ≤ A.k.c₂ := (le_mul_of_one_le_left N.cb0.le N.Cp1).trans (N.cb1.trans N.c₁k)
theorem cbD : cb ≤ cD := (le_mul_of_one_le_left N.cb0.le N.Cp1).trans N.cb2
theorem Cm0 : 0 < A.k.Cm := lt_of_lt_of_le one_pos A.k.Cm_le

/-- the size of the data. -/
theorem tau : 0 ≤ cb / (9 * A.k.Cm) ∧ A.k.Cm * (9 * (cb / (9 * A.k.Cm))) = cb ∧ 9 * (cb / (9 * A.k.Cm)) ≤ cb ∧ Cd * cR ≤ cb / (9 * A.k.Cm) ∧ cR ≤ cb := by
  have hC := N.Cm0
  have hC1 := A.k.Cm_le
  have h1 := N.cb0
  have h2 : A.k.Cm * (9 * (cb / (9 * A.k.Cm))) = cb := by field_simp
  have h0 : 0 ≤ cb / (9 * A.k.Cm) := by positivity
  have h3 : 9 * (cb / (9 * A.k.Cm)) ≤ cb := (le_mul_of_one_le_left (by positivity) hC1).trans h2.le
  have h4 : Cd * cR ≤ cb / (9 * A.k.Cm) := by rw [le_div_iff₀ (by positivity)]; have := N.cRb; linarith
  have h5 : cR ≤ Cd * cR := le_mul_of_one_le_left N.cR0.le N.Cd1
  exact ⟨h0, h2, h3, h4, by linarith⟩

/-- the data of a reference as a family. -/
theorem dbd {i : ℕ} (hi : i ≤ g.N) {s : Sys (Si (side M g.N))} (hs : SysH g.N i A.gM s) {F : s.Om → FF M g.N} (hF : Rf P.p i s F cR) :
    DBd g.N i s (fun ω => (F ω).dat i P.p.x₀) (fun ω => (F ω).dat' i P.p.x₀) (fun ω => Qb g.N i (F ω).α) (cb / (9 * A.k.Cm)) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := N.tau
  have B := N.ba hi
  have hc : cR ≤ A.k.c₀ := t4.trans (N.cbk.trans A.k.c₂_le)
  have H := N.hd M g.N i hi P.p.K P.p.x₀ B.hx B.hx' s hs F cR N.cR0.le hc hF.cr hF.bd i le_rfl hi
  have h5 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - i) := by positivity
  exact ⟨fun x => (H x 0).1.mono (mul_le_mul_of_nonneg_right t3 h5), fun x => (H x 0).2.1.mono (mul_le_mul_of_nonneg_right t3 h5), fun x μ => (H x μ).2.2.mono (mul_le_mul_of_nonneg_right t3 h5)⟩

theorem dat_pt {i : ℕ} (hi : i ≤ g.N) {s : Sys (Si (side M g.N))} (hs : SysH g.N i A.gM s) {F : s.Om → FF M g.N} (hF : Rf P.p i s F cR) (ω : s.Om) :
    (∀ x, ‖(F ω).dat i P.p.x₀ x‖ ≤ cb / (9 * A.k.Cm) * (1 / 5 : ℝ) ^ (g.N - i)) ∧ ∀ b, ‖Qb g.N i (F ω).α b‖ ≤ cb / (9 * A.k.Cm) * (1 / 5 : ℝ) ^ (g.N - i) := by
  have H := N.dbd hi hs hF
  refine ⟨fun x => ?_, fun b => ?_⟩
  · have h := (H.ζ_le (MiP.lft hi x)).norm_le ω; rwa [MiP.prj_lft] at h
  · have h := (H.a_le (MiP.lft hi b.1) b.2).norm_le ω; rwa [MiP.prj_lft] at h

/-- the curvature of the angles near `q`. -/
theorem cu {i : ℕ} (hi : i ≤ g.N) {F : FF M g.N} {q : Si (side M i)} (hcur : ∀ p : Pl (side M g.N), dT (prj g.N i p.1) q ≤ P.rh i / 2 → ‖cur F.α p‖ ≤ P.Omg K i * (1 / 25 : ℝ) ^ (g.N - i)) (r : Pl (side M i)) (hr : dT r.1 q ≤ P.rh i / 4) :
    |cuR (ang i F) r| ≤ P.Omg K i := by
  refine AdS.cu_avg hi r fun p' hp' => hcur p' ?_
  have h1 := MiP.dT_tri (prj g.N i p'.1) r.1 q
  have h2 := N.rh100 i hi
  omega

/-- **values and norms at the folded data**: for a local function `f` with the rate `gf` and a family of references. -/
theorem val {i : ℕ} (hi : i ≤ g.N) {gf BB : ℝ} (h0 : 0 < gf) (h1 : gf ≤ A.gM) {f : Si (side M i) → FF M g.N → ℂ} (hf : Loc P.p gf cD i f BB) {S : Sys (Si (side M g.N))} (hS : SysH g.N i gf S) {F : S.Om → FF M g.N} (hF : Rf P.p i S F cR)
    {q : Si (side M i)} (hcur : ∀ ω (p : Pl (side M g.N)), dT (prj g.N i p.1) q ≤ P.rh i / 2 → ‖cur (F ω).α p‖ ≤ P.Omg K i * (1 / 25 : ℝ) ^ (g.N - i)) {y : S.Om → Yy (side M i)} {lam : Si (side M i) → ℝ} (hR : ∀ ω, P.IsRef i (F ω) (y ω) lam q (P.rh i)) :
    (∀ ω, f q (P.p.cF i (P.rh i / 4) (y ω) q) = f q (fo P.p i (P.rh i / 4) q ((F ω).dat i P.p.x₀) ((F ω).dat' i P.p.x₀) (Qb g.N i (F ω).α))) ∧
    (∀ x, prj g.N i x = q → S.NB x (fun ω => f q (P.p.cF i (P.rh i / 4) (y ω) q)) BB) ∧
    ∀ g₂ : ℝ, 0 < g₂ → g₂ ≤ gf → SysH g.N i (gf - g₂) S → ∀ x, prj g.N i x = q → S.NB x (fun ω => f q (F ω) - f q (P.p.cF i (P.rh i / 4) (y ω) q)) (Cp * BB * Real.exp (-g₂ * (P.rh i / 8 : ℕ))) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := N.tau
  have B := N.ba hi
  have hSM := CoP.sys_mono hS h1
  have hrh := N.rh100 i hi
  have hside := (N.good.side_le i hi).2
  have hs1 : 1 ≤ P.rh i / 4 := by omega
  have hn : 4 * (P.rh i / 4) + 4 ≤ side M i := by omega
  have hD := N.dbd hi hSM hF
  have hbk := N.cbk
  have hOm := N.om0 i
  have h2s : 2 * ((P.rh i / 4 : ℕ) : ℝ) ≤ P.rh i / 2 := by
    have : ((P.rh i / 4 : ℕ) : ℝ) ≤ P.rh i / 4 := Nat.cast_div_le
    linarith
  have hO1 : 2 * ((P.rh i / 4 : ℕ) : ℝ) * P.Omg K i ≤ cb / (9 * A.k.Cm) := by
    rw [le_div_iff₀ (by have := N.Cm0; positivity)]
    have h3 := N.om i hi
    have h4 := mul_le_mul_of_nonneg_right h2s hOm
    have h5 := mul_le_mul_of_nonneg_left h4 (by have := N.Cm0; positivity : (0 : ℝ) ≤ 9 * A.k.Cm)
    linarith
  have hk1 : A.k.c₂ ≤ 1 := A.k.c₂_le.trans A.k.c₀_le
  have hval : ∀ ω, f q (P.p.cF i (P.rh i / 4) (y ω) q) = f q (fo P.p i (P.rh i / 4) q ((F ω).dat i P.p.x₀) ((F ω).dat' i P.p.x₀) (Qb g.N i (F ω).α)) := fun ω => by
    obtain ⟨d1, d2⟩ := N.dat_pt hi hSM hF ω
    refine ref_val (ba_mono B h0 h1) hf hs1 hn (hF.re ω) t0 (by linarith) ?_ d1 d2 hOm (by linarith) hO1 (near_ref hi (hR ω) (Nat.div_le_self _ _) fun r hr => N.cu hi (hcur ω) r hr)
    have := N.cbD; have := N.Cm0
    nlinarith
  refine ⟨hval, fun x hx => ?_, fun g₂ hg1 hg2 hS2 x hx => ?_⟩
  · obtain ⟨fl, hfl1, hfl2, hfl3⟩ := fineFold M g.N i (P.rh i / 4) hi hn hs1 q
    exact ((ShQ.fo_NB (ba_mono B h0 h1) hf hs1 hn q hS hfl1 hfl2 hfl3 t0 (by linarith) (by rw [t1]; exact N.cbD) hD).2.2.2 x hx).congr hval
  · have h := fo_cmpG B N.Cp1 N.c₁k N.hcm hg1 hg2 h1 hf N.cDk hs1 hn q hS2 t0 N.cb0 t1.le N.cb1 N.cb2 (N.xcb i hi) le_rfl N.cb0.le hD hF.cr (MiP.FBd.mono' hF.bd t4) (R := P.rh i / 8) (by omega)
      (fun x hx => by
        have e : ∀ (a : S.Om → ℂ), S.NB x (fun ω => a ω - a ω) (0 * (1 / 5 : ℝ) ^ (g.N - i)) := fun a => by
          rw [zero_mul]; exact (CoP.nb0 x le_rfl).congr fun ω => sub_self _
        exact ⟨e _, e _, fun μ _ => e _⟩) x hx
    refine (h.congr fun ω => by rw [hval ω]).mono (le_of_eq (by rw [zero_div, add_zero]))

end Nu

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 3: the systems of two heights; the functions with regions at the new configuration -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open VeP (AdN ShP RegP nb_emb inJ exK onK reK)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r}

/-- the parameters without the trivial system. -/
def emb (S Jt : Type) : ((S ⊕ Empty) ⊕ Jt) ↪ (S ⊕ Jt) := ⟨fun x => match x with
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr e) => e.elim
    | Sum.inr j => Sum.inr j, by
  rintro ((i | e) | j) ((i' | e') | j') hh
  · simp only [Sum.inl.injEq] at hh; rw [hh]
  · exact e'.elim
  · simp at hh
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · simp at hh
  · exact e'.elim
  · simp only [Sum.inr.injEq] at hh; rw [hh]⟩

theorem emb_lft {S Jt : Type} [Fintype S] [Fintype Jt] (T : Finset ((S ⊕ Empty) ⊕ Jt)) : lft (T.map (emb S Jt)) = lft (lft T) ∧ rgt (T.map (emb S Jt)) = rgt T := by
  constructor
  · ext i
    rw [NeP.mem_lft, NeP.mem_lft, NeP.mem_lft]
    exact Finset.mem_map' (f := emb S Jt) (a := Sum.inl (Sum.inl i))
  · ext i
    rw [NeP.mem_rgt, NeP.mem_rgt]
    exact Finset.mem_map' (f := emb S Jt) (a := Sum.inr i)

theorem rate_eq (hh : h < g.N) (r : ℝ) : r / 5 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) = r * (1 / 5 : ℝ) ^ (g.N - h) := by
  rw [show g.N - h = (g.N - (h + 1)) + 1 by omega, pow_succ]; ring

/-- the system of the height `h+1` with the rate `r/5` has the weights of the system of the height `h` with the rate `r`. -/
theorem wt_eq (hh : h < g.N) (hr' : 0 ≤ r / 5) (x : Si (side M g.N)) (T : Finset ((s.I ⊕ Empty) ⊕ ↥J)) :
    (sysJ (h + 1) (s.prod (SysPt _)) J (r / 5) hr').wt x T = (sysJ h s J r hr).wt x (T.map (emb s.I ↥J)) := by
  show (s.wt x (lft (lft T)) * 1) * (regW (h + 1) J (r / 5) hr').wt x (rgt T) = s.wt x (lft _) * (regW h J r hr).wt x (rgt _)
  have e1 : (regW (h + 1) J (r / 5) hr').wt x (rgt T) = (regW h J r hr).wt x (rgt T) := by
    show (∏ _c ∈ rgt T, (1 : ℝ)) * Real.exp (r / 5 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * _) = (∏ _c ∈ rgt T, (1 : ℝ)) * Real.exp (r * (1 / 5 : ℝ) ^ (g.N - h) * _)
    rw [rate_eq hh]
  rw [mul_one, e1]
  exact (congrArg₂ (fun a b => s.wt x a * (regW h J r hr).wt x b) (emb_lft T).1 (emb_lft T).2).symm

/-- the system of a height, seen from the next one. -/
theorem sys_next (hh : h < g.N) (hs : AdmSys A.γ h s J r hr) : SysH g.N (h + 1) (9 / 50 * A.γ) (sysJ h s J r hr) := by
  refine TaP.lip_mono hs.2 (le_of_eq ?_)
  rw [show g.N - h = (g.N - (h + 1)) + 1 by omega, pow_succ]; ring

theorem adm_next (hγ : 0 < A.γ) (hh : h < g.N) (hs : AdmSys A.γ h s J r hr) (hr' : 0 ≤ r / 5) : AdmSys A.γ (h + 1) (s.prod (SysPt _)) J (r / 5) hr' := by
  refine ⟨by have := hs.1; linarith, fun x x' T => ?_⟩
  have h1 := (CoP.sys_mono (sys_next hh hs) (by linarith : 9 / 50 * A.γ ≤ 9 / 10 * A.γ)) x x' (T.map (emb s.I ↥J))
  exact (le_of_eq (wt_eq hh hr' x T)).trans (h1.trans (le_of_eq (congrArg _ (wt_eq hh hr' x' T).symm)))

/-- a norm for a larger rate of the regions. -/
theorem nb_rate {i : ℕ} {r' : ℝ} (hr' : 0 ≤ r') (h1 : r ≤ r') {x : Si (side M g.N)} {Φ : s.Om → (↥J → Bool) → ℂ} {B : ℝ} (H : (sysJ i s J r' hr').NB x (fun ω => Φ (ordO ω) (kapO ω)) B) :
    (sysJ i s J r hr).NB x (fun ω => Φ (ordO ω) (kapO ω)) B := by
  refine nb_emb (s := sysJ i s J r hr) (s' := sysJ i s J r' hr') (Function.Embedding.refl _) (fun ω => ω) (fun ω ω' i hi => hi) (fun T => ?_) H
  have e : ((T : Finset (s.I ⊕ ↥J)).map (Function.Embedding.refl (s.I ⊕ ↥J))) = T := Finset.map_refl
  refine (le_of_eq (congrArg ((sysJ i s J r hr).wt x) e)).trans ?_
  show s.wt x (lft T) * (regW i J r hr).wt x (rgt T) ≤ s.wt x (lft T) * (regW i J r' hr').wt x (rgt T)
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (s.one_le _ _))
  show (∏ _c ∈ rgt T, (1 : ℝ)) * Real.exp (r * (1 / 5 : ℝ) ^ (g.N - i) * _) ≤ (∏ _c ∈ rgt T, (1 : ℝ)) * Real.exp (r' * (1 / 5 : ℝ) ^ (g.N - i) * _)
  rw [Finset.prod_const_one, one_mul, one_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (Nat.cast_nonneg _))

/-- **the new configurations** are, up to gauge functions that are 1 at the held sites, an admissible family of the height `h+1`; norms for this family are norms at the height `h`. -/
theorem tr (hγ : 0 < A.γ) (hcR : 0 < cR) (hO : 0 ≤ P.Omg K (h + 1)) (hpk : 0 ≤ P.pk (h + 1)) (hA : AdN P A K cR) (hSh : ShP P A K cR) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J) (hs : AdmSys A.γ h s J r hr) {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)}
    (hY : P.Adm K cR 1 h s K₁ J w Y) (ω₀ : s.Om) (hr' : 0 ≤ r / 5) :
    ∃ Y' : (s.prod (SysPt _)).Om → (↥J → Bool) → Yy (side M (h + 1)), P.Adm K cR 1 (h + 1) (s.prod (SysPt _)) K₁ J w Y' ∧
      (∀ ω k, ∃ lam : Si (side M (h + 1)) → Circle, (∀ x ∈ HO (stK K₁ J k) h, lam x = 1) ∧ Y' ω k = gY lam (P.cS h (stK K₁ J k) (Y (fstO ω) k) w 0)) ∧
        ∀ (Φ : s.Om → (↥J → Bool) → ℂ) (x : Si (side M g.N)) (B : ℝ), (sysJ (h + 1) (s.prod (SysPt _)) J (r / 5) hr').NB x (fun ω => Φ (fstO (ordO ω)) (kapO ω)) B →
          (sysJ h s J r hr).NB x (fun ω => Φ (ordO ω) (kapO ω)) B := by
  have hsys := adm_next hγ hh hs hr'
  obtain ⟨S1, S2, -⟩ := hSh h hh K₁ J w s r hr Y hF hdis hs hY ω₀
  have h0 : ∀ (x : Si (side M g.N)) (y : ℂ), y = 0 → ∀ B : ℝ, 0 ≤ B → (s.prod (SysPt (Si (side M g.N)))).NB x (fun _ => y) B := fun x y hy B hB => by rw [hy]; exact CoP.nb0 x hB
  have hCm : 0 < A.k.Cm := lt_of_lt_of_le one_pos A.k.Cm_le
  have hp : 0 ≤ cR / (40 * A.k.Cm) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  obtain ⟨gam, g1, -, g2⟩ := hA h hh K₁ J w s (SysPt _) r (r / 5) hr hr' Y hF hdis hs hsys hY _ S2 (fun _ _ => 0) (fun ω u => by rw [abs_zero]; positivity)
    ⟨fun x => h0 x _ (by simp [dsZ]) _ hp, fun x => h0 x _ (by simp [dsZ']) _ hp, fun x μ => h0 x _ (TyR.dsB_zero (n := side M h) _ _) _ hp⟩
  refine ⟨_, VeP.adm_mono hcR.le hO (by norm_num) g2, fun ω k => ⟨gam ω k, g1 ω k, ?_⟩, fun Φ x B H => ?_⟩
  · refine congrArg (gY (gam ω k)) ?_
    exact congrArg (fun T : Lb (side M h) → ℝ => P.cn h (stK K₁ J k) (Y (fstO ω) k) w T) (funext fun u => congrArg (· + (0 : ℝ)) (S1 (fstO ω) k u).symm)
  · let pt₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
    exact nb_emb (s := sysJ h s J r hr) (s' := sysJ (h + 1) (s.prod (SysPt _)) J (r / 5) hr') (emb s.I ↥J) (fun ω => pairO (pairO (ordO ω) pt₀) (kapO ω)) (by
      rintro ω ω' ((i | e) | j) hi
      · exact hi
      · exact e.elim
      · exact hi) (fun T => (wt_eq hh hr' x T).symm.le) H

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 4: energies and interactions at the 125 sites of the next height -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open VeP (AdN ShP RegP nb_emb inJ exK onK reK)
open TyR (foSL foBL)
open AdS (Rf DatP ang cuR)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Cd Cp c₁ cb cD Cc Ce : ℝ}

/-- a configuration with a reference is regular. -/
theorem Nu.rgl (N : Nu P A K cR Cd Cp c₁ cb cD) {i : ℕ} (hi : i ≤ g.N) {S : Sys (Si (side M g.N))} (hS : SysH g.N i A.gM S) {F : S.Om → FF M g.N} (hF : Rf P.p i S F cR)
    {q : Si (side M i)} (hcur : ∀ ω (p : Pl (side M g.N)), dT (prj g.N i p.1) q ≤ P.rh i / 2 → ‖cur (F ω).α p‖ ≤ P.Omg K i * (1 / 25 : ℝ) ^ (g.N - i)) {y : S.Om → Yy (side M i)} {lam : Si (side M i) → ℝ} (hR : ∀ ω, P.IsRef i (F ω) (y ω) lam q (P.rh i)) (ω : S.Om) :
    P.p.Rgl i (P.rh i / 4) (cb / (9 * A.k.Cm)) (y ω) q := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := N.tau
  have hrh := N.rh100 i hi
  have hside := (N.good.side_le i hi).2
  have hOm := N.om0 i
  have hbk := N.cbk
  have h2s : 2 * ((P.rh i / 4 : ℕ) : ℝ) ≤ P.rh i / 2 := by
    have : ((P.rh i / 4 : ℕ) : ℝ) ≤ P.rh i / 4 := Nat.cast_div_le
    linarith
  have hO1 : 2 * ((P.rh i / 4 : ℕ) : ℝ) * P.Omg K i ≤ cb / (9 * A.k.Cm) := by
    rw [le_div_iff₀ (by have := N.Cm0; positivity)]
    have h3 := N.om i hi
    have h4 := mul_le_mul_of_nonneg_right h2s hOm
    have h5 := mul_le_mul_of_nonneg_left h4 (by have := N.Cm0; positivity : (0 : ℝ) ≤ 9 * A.k.Cm)
    linarith
  have hk1 : A.k.c₂ ≤ 1 := A.k.c₂_le.trans A.k.c₀_le
  obtain ⟨d1, d2⟩ := N.dat_pt hi hS hF ω
  obtain ⟨la, l1, l2, l3⟩ := TyR.near_fold (s₁ := P.rh i / 4) (by omega) (by omega) hOm (by linarith) (near_ref hi (hR ω) (Nat.div_le_self _ _) fun r hr => N.cu hi (hcur ω) r hr)
  refine ⟨fun x => ?_, fun b => (l3 b).trans (mul_le_mul_of_nonneg_right hO1 (by positivity))⟩
  rw [l1 x, norm_mul, CoP.nexp, one_mul, LinearMap.zero_apply, add_zero]
  exact d1 _

/-- a cube outside the removed set (and outside the held set of the step above) is far from the deep sites. -/
theorem miss (hP : P.Good A K cR 1) (hrh : ∀ i, 1 ≤ P.rh i) {σ : Fam g} (hh : h < g.N) {q : Si (side M (h + 1))} (hq : q ∉ HO σ h) (x : Si (side M (h + 1))) (hx : dT x q ≤ P.rh (h + 1)) : x ∉ dpS σ (h + 1) := by
  intro hd
  replace hd : x ∈ (if h + 1 < g.N then deepS σ (h + 1) else layA σ h 1) := hd
  split_ifs at hd with h1
  · have h2 := GeP.far_deep (hP.pav (h + 1) h1) h1 (hP.rh_mono (h + 1)) (hrh _) (fun hc => hq (GeP.RR_sub σ h hc)) hd
    rw [MiP.dT_comm] at h2; omega
  · have h2 := GeP.far_lay (hP.pav h hh) hq (j := 1) (by norm_num) hd
    rw [MiP.dT_comm] at h2
    have := hrh (h + 1)
    omega

theorem miss0 (hP : P.Good A K cR 1) (hrh : ∀ i, 1 ≤ P.rh i) {σ : Fam g} (hh : h < g.N) {q : Si (side M h)} (hq : q ∉ RR σ h) (x : Si (side M h)) (hx : dT x q ≤ P.rh h) : x ∉ dpS σ h := by
  intro hd
  have h3 : x ∈ deepS σ h := by
    cases h with
    | zero =>
      replace hd : x ∈ (if 0 < g.N then deepS σ 0 else ∅) := hd
      rwa [if_pos hh] at hd
    | succ h =>
      replace hd : x ∈ (if h + 1 < g.N then deepS σ (h + 1) else layA σ h 1) := hd
      rwa [if_pos hh] at hd
  have h2 := GeP.far_deep (hP.pav h hh) hh (hP.rh_mono h) (hrh _) hq h3
  rw [MiP.dT_comm] at h2; omega

/-- everything that is used of the parameters. -/
structure En (P : RPar g) (A : RBase) (K cR Cd Cp c₁ cb cD Cc Ce : ℝ) : Prop where
  N : Nu P A K cR Cd Cp c₁ cb cD
  X : LaP.Ctx P A K cR cD Cc Ce
  adN : AdN P A K cR
  sh : ShP P A K cR
  reg : RegP P

theorem nb_div {Q : Type} {S : Sys Q} {x : Q} {F : S.Om → ℂ} {B e : ℝ} (he : 0 < e) (H : S.NB x F B) : S.NB x (fun ω => (((F ω).re / e ^ 2 : ℝ) : ℂ)) (B / e ^ 2) := by
  refine (((TyR.NB_re H).const_mul (((e ^ 2)⁻¹ : ℝ) : ℂ)).congr fun ω => ?_).mono (le_of_eq ?_)
  · rw [← Complex.ofReal_mul]; congr 1; rw [div_eq_inv_mul]
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

/-- **energies and interactions at a live site of the height `h+1`**: they are near the hole-free functions, these are bounded. -/
theorem up_all (E : En P A K cR Cd Cp c₁ cb cD Cc Ce) (hh : h < g.N) (hI : P.RegInd A K cR (h + 1)) (hF : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J) (hs : AdmSys A.γ h s J r hr) {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)}
    (hY : P.Adm K cR 1 h s K₁ J w Y) (ω₀ : s.Om) {z : Si (side M (h + 1))} (hz : z ∉ HO K₁ h) (hzJ : ∀ c ∈ J, z ∉ ovW (h + 1) c) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = z) :
    let σ := fun ω : (sysJ h s J r hr).Om => stK K₁ J (kapO ω)
    let y := fun ω : (sysJ h s J r hr).Om => P.cS h (σ ω) (Y (ordO ω) (kapO ω)) w 0
    (sysJ h s J r hr).NB x (fun ω => (((P.Fh (h + 1)).mS (σ ω) (y ω) w z - P.eLh (h + 1) (y ω) z : ℝ) : ℂ)) (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1)))) ∧
    (sysJ h s J r hr).NB x (fun ω => (((P.Fh (h + 1)).WS (σ ω) (y ω) w z - P.wLh (h + 1) (y ω) z : ℝ) : ℂ)) (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1)))) ∧
    (sysJ h s J r hr).NB x (fun ω => ((P.eLh (h + 1) (y ω) z : ℝ) : ℂ)) (Ce * (1 / 5 : ℝ) ^ (g.N - (h + 1)) / P.p.e₀ ^ 2) ∧
    (sysJ h s J r hr).NB x (fun ω => ((P.wLh (h + 1) (y ω) z : ℝ) : ℂ)) A.CW := by
  intro σ y
  have N := E.N
  have hP := N.good
  have hγ := N.ok.γ_pos
  have hγM := N.ok.γ_le
  have hrh1 : ∀ i, 1 ≤ P.rh i := fun i => le_trans (by norm_num) (LaP.rh25 E.X i)
  have hr' : 0 ≤ r / 5 := by positivity
  have hK₁ : IsFam g K₁ := SbP.isFam_sub hF Finset.subset_union_left
  have hpk : 0 ≤ P.pk (h + 1) := TyR.pk_nn _
  obtain ⟨Y', hY', hrel, htr⟩ := tr (hr := hr) hγ N.cR0 (N.om0 _) hpk E.adN E.sh hh hF hdis hs hY ω₀ hr'
  have hsys := adm_next hγ hh hs hr'
  have hzb := miss hP hrh1 hh hz
  -- the reference of the height h+1
  obtain ⟨lam, F, hFR, hcur, -, hR⟩ := ref_all N.K1 hP hh hY' hzJ hzb
  let S' := sysJ (h + 1) (s.prod (SysPt _)) J (r / 5) hr'
  have hS'' : SysH g.N (h + 1) (9 / 10 * A.γ) S' := hsys.2
  have hSγ : SysH g.N (h + 1) A.γ S' := CoP.sys_mono hS'' (by linarith)
  have hSM : SysH g.N (h + 1) A.gM S' := CoP.sys_mono hS'' (by linarith)
  have hF' : Rf P.p (h + 1) S' (fun ω => F (ordO ω)) cR := AdS.Rf_fst hFR
  have hrgl' := N.rgl hh hSM hF' (fun ω => hcur (ordO ω)) (y := fun ω => Y' (ordO ω) (kapO ω)) fun ω => hR (ordO ω) (kapO ω)
  have hrgl : ∀ (ω : s.Om) k, P.p.Rgl (h + 1) (P.rh (h + 1) / 4) (cb / (9 * A.k.Cm)) (P.cS h (stK K₁ J k) (Y ω k) w 0) z := fun ω k => by
    have h1 := hrgl' (pairO (pairO ω fun i => i.elim) k)
    obtain ⟨la, -, l2⟩ := hrel (pairO ω fun i => i.elim) k
    have h2 : P.p.Rgl (h + 1) (P.rh (h + 1) / 4) (cb / (9 * A.k.Cm)) (Y' (pairO ω fun i => i.elim) k) z := h1
    rw [l2, CeP.Rgl_gauge] at h2
    exact h2
  have htt : cb / (9 * A.k.Cm) ≤ IrP.tt A.k cD := by
    have := N.Cm0; have := N.cbD; have := N.cb0
    unfold IrP.tt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the gauge functions
  have hinvE : ∀ ω k, P.eLh (h + 1) (Y' ω k) z = P.eLh (h + 1) (P.cS h (stK K₁ J k) (Y (fstO ω) k) w 0) z := fun ω k => by
    obtain ⟨la, -, l2⟩ := hrel ω k
    rw [l2]
    exact congrArg (fun z : ℂ => z.re / P.p.e₀ ^ 2) (LaP.cF_inv (E.X.cE (h + 1) hh) htt (hrgl (fstO ω) k) la)
  have hinvW : ∀ ω k, P.wLh (h + 1) (Y' ω k) z = P.wLh (h + 1) (P.cS h (stK K₁ J k) (Y (fstO ω) k) w 0) z := fun ω k => by
    obtain ⟨la, -, l2⟩ := hrel ω k
    rw [l2]
    exact congrArg (fun z : ℂ => z.re) (LaP.cF_inv (E.X.cW (h + 1) hh) htt (hrgl (fstO ω) k) la)
  have hinvR : ∀ ω k, (P.Fh (h + 1)).mS (stK K₁ J k) (Y' ω k) w z = (P.Fh (h + 1)).mS (stK K₁ J k) (P.cS h (stK K₁ J k) (Y (fstO ω) k) w 0) w z ∧
      (P.Fh (h + 1)).WS (stK K₁ J k) (Y' ω k) w z = (P.Fh (h + 1)).WS (stK K₁ J k) (P.cS h (stK K₁ J k) (Y (fstO ω) k) w 0) w z := fun ω k => by
    obtain ⟨la, l1, l2⟩ := hrel ω k
    rw [l2]
    exact (VeP.reg_cov E.reg hh (VeP.fam_sub hF (VeP.stK_sub K₁ J k)) w l1 _).1 z
  -- the induction hypothesis
  have hC := (hI.C1 K₁ J w (s.prod (SysPt _)) (r / 5) hr' Y' hF hdis hsys hY' z (fun hc => hz (GeP.RR_sub K₁ h hc)) hzJ hzb x hx).2.2 fun z' hz' => by
    have := GeP.far_RR (hP.pav h hh) hz hz'; omega
  -- the norms of the hole-free functions
  have he := (N.val hh N.ok.gM_pos le_rfl (E.X.cE (h + 1) hh).loc hSM hF' (fun ω => hcur (ordO ω)) (y := fun ω => Y' (ordO ω) (kapO ω)) fun ω => hR (ordO ω) (kapO ω)).2.1 x hx
  have hw := (N.val hh hγ (by linarith) (E.X.cW (h + 1) hh).loc hSγ hF' (fun ω => hcur (ordO ω)) (y := fun ω => Y' (ordO ω) (kapO ω)) fun ω => hR (ordO ω) (kapO ω)).2.1 x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine htr (fun ω k => (((P.Fh (h + 1)).mS (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w 0) w z - P.eLh (h + 1) (P.cS h (stK K₁ J k) (Y ω k) w 0) z : ℝ) : ℂ)) x _ (hC.1.congr fun ω => ?_)
    rw [(hinvR (ordO ω) (kapO ω)).1, hinvE (ordO ω) (kapO ω)]
  · refine htr (fun ω k => (((P.Fh (h + 1)).WS (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w 0) w z - P.wLh (h + 1) (P.cS h (stK K₁ J k) (Y ω k) w 0) z : ℝ) : ℂ)) x _ (hC.2.congr fun ω => ?_)
    rw [(hinvR (ordO ω) (kapO ω)).2, hinvW (ordO ω) (kapO ω)]
  · refine htr (fun ω k => ((P.eLh (h + 1) (P.cS h (stK K₁ J k) (Y ω k) w 0) z : ℝ) : ℂ)) x _ ((nb_div hP.e_pos he).congr fun ω => ?_)
    exact congrArg (fun r : ℝ => (r : ℂ)) (hinvE (ordO ω) (kapO ω)).symm
  · refine htr (fun ω k => ((P.wLh (h + 1) (P.cS h (stK K₁ J k) (Y ω k) w 0) z : ℝ) : ℂ)) x _ ((TyR.NB_re hw).congr fun ω => ?_)
    exact congrArg (fun r : ℝ => (r : ℂ)) (hinvW (ordO ω) (kapO ω)).symm

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 5: the centre of a step against the reference of the height `h` -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba sv famD famP fo ba ba' bA)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr dZ dZ' dA ang cuR pB)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c₇ Ω cR : ℝ}

/-- the displacement without labels. -/
theorem dsp0 (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc cR) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {F : s.Om → FF M g.N} (hF : Rf P.p h s F cR) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) :
    DBd g.N (h + 1) s (fun ω => dZ P.p h t (F ω) lam z r fun _ => 0) (fun ω => dZ' P.p h t (F ω) lam z r fun _ => 0) (fun ω => dA P.p h t (F ω) z r fun _ => 0) (100 * rhoC k gM Cd Cc cR Rc) := by
  have hz : ∀ (x : Si (side M g.N)) (a : ℂ), a = 0 → s.NB x (fun _ => a) (0 * (1 / 5 : ℝ) ^ (g.N - (h + 1))) := fun x a ha => by
    rw [ha, zero_mul]; exact CoP.nb0 x le_rfl
  have h1 := AdS.dsp_DBd C hs hF lam z r (fun _ _ => 0) (σ := 0) le_rfl (fun x _ => ⟨hz x _ (ShQ.dsZ0 (n := side M h) _ _), hz x _ (ShQ.dsZ0' (n := side M h) _ _), fun μ _ => hz x _ (TyR.dsB_zero (n := side M h) _ _)⟩)
  rwa [mul_zero, add_zero] at h1

/-- **the value at the folded data of the centre**: `F` a reference of the height `h` near the block, `Y` the centre in the ball of radius `r`. -/
theorem real_step (C₀ : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc cR) (C' : C7 P.p k cs Cd t cR c₇ Ω) {gf cf BB : ℝ} (B : Ba P.p k gf (h + 1)) {F : FF M g.N} (hF₀ : Rf P.p h (SysPt _) (fun _ => F) cR) {y : Yy (side M h)} {lam : Si (side M h) → ℝ}
    {f : Si (side M (h + 1)) → FF M g.N → ℂ} (hf : Loc P.p gf cf (h + 1) f BB) {z q : Si (side M (h + 1))} {r s₁ : ℕ} (hs1 : 1 ≤ s₁) (hsn : 4 * s₁ + 4 ≤ side M (h + 1)) (hq : dT q z + s₁ ≤ r) (H : ∀ x : Si (side M (h + 1)), dT x z ≤ r + 8 → Nr P h t Ω F y lam (bl (n := side M h) x))
    {Ω₁ τ : ℝ} (hΩ₁ : 0 ≤ Ω₁) (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hτf : k.Cm * τ ≤ cf) (hcu : ∀ q' : Pl (side M (h + 1)), pB r z q' → |cuR (ang (h + 1) F) q'| ≤ Ω₁)
    (hb1 : ∀ x, ‖ba P.p h t F lam z r x‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) (hb2 : ∀ x, ‖ba' P.p h t F lam z r x‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) (hb3 : ∀ b, ‖bA P.p h t F z r b‖ ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1)))
    (hΩ1 : 2 * (s₁ : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc)) ≤ 1) (hΩ2 : 2 * (s₁ : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc)) ≤ τ)
    {Y : Yy (side M (h + 1))} (hY1 : ∀ x, dT x z ≤ r → Y.1 x = P.p.zc h t c₇ y x)
    (hY2 : ∀ b : Bo (side M (h + 1)), dT b.1 z ≤ r → dT (b.1 + ev _ b.2) z ≤ r → Y.2 b = fib (n := side M h) y.2 (lnk fun b' => P.p.tc h t c₇ y b') b) :
    f q (P.p.cF (h + 1) s₁ Y q) = f q (fo P.p (h + 1) s₁ q (ba P.p h t F lam z r) (ba' P.p h t F lam z r) (bA P.p h t F z r)) := by
  have hj : h + 1 ≤ g.N := C₀.B.hh
  have hFr : F.Real := hF₀.re fun i => i.elim
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h C₀.B.e_pos
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  have hρ0 := AdS.rho_nn C₀
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  obtain ⟨-, ⟨f1, f2, f3⟩, -⟩ := famP B h0 hτ hb1 hb2 hb3
  -- the new configuration in the gauge
  set gam : Si (side M (h + 1)) → Circle := fun x => Circle.exp (-((phs g.N h (foF P.p h t F (bl (n := side M h) x)).α x).re + (fun _ => (0 : ℝ)) x)) with hgam
  have hW : AdS.Nw P h t c₇ F y z r (fun _ => 0) (fun _ => 0) (gY gam Y) gam := by
    refine ⟨fun x hx => ?_, fun b hb hb' => ?_, fun x _ => rfl, fun x b' _ _ => ?_⟩
    · show (gam x : ℂ) * Y.1 x = _
      rw [hY1 x hx]; push_cast; ring
    · show gam b.1 * Y.2 b * (gam (b.1 + ev _ b.2))⁻¹ = _
      rw [hY2 b hb hb']
      simp only [mul_zero, add_zero]
    · rw [mul_zero, abs_zero]; norm_num
  obtain ⟨n1, n2, n3⟩ := AdS.newRef effLin effCen C₀ C' hF₀ H hW
  -- the displacement in values
  have hdA : ∀ b, ‖dA P.p h t F z r (fun _ => 0) b‖ ≤ (100 * rhoC k gM Cd Cc cR Rc) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := fun ⟨x, μ⟩ => by
    have h1 := dsp0 C₀ (AdS.sysPt_h (g := g) (h + 1) C₀.hg') hF₀ lam z r
    obtain ⟨x', rfl⟩ := MiP.fib_ne (M := M) hj x
    exact (h1.a_le x' μ).norm_le ω₀
  set A : Bo (side M (h + 1)) → ℝ := fun b => 5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b + dA P.p h t F z r (fun _ => 0) b).re with hA
  have hAi : ∀ b, (Qb g.N (h + 1) F.α b + dA P.p h t F z r (fun _ => 0) b).im = 0 := fun b => by
    have e1 := Complex.conj_eq_iff_im.1 (Complex.conj_eq_iff_re.2 (AdS.Qb_real hj hFr b))
    rw [Complex.add_im, e1, n3.2 b, add_zero]
  have hAc : ∀ b, ((A b : ℝ) : ℂ) = 5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b + dA P.p h t F z r (fun _ => 0) b) := fun b => by
    rw [hA]; push_cast
    rw [Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hAi b))]
  set μ : Si (side M (h + 1)) → Circle := fun x => Circle.exp (-lam (bl (n := side M h) x)) * gam x with hμ
  have hNear : TyR.Near P.p s₁ q (sv P.p (h + 1) (ba P.p h t F lam z r) (ba' P.p h t F lam z r) (bA P.p h t F z r)) (0 : (Empty → ℂ) →ₗ[ℂ] Sc M (h + 1)) (0 : (Empty → ℂ) →ₗ[ℂ] Bf M (h + 1))
      (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc)) (fun u => u.elim) Y μ A := by
    have hin : ∀ x, dT x q ≤ s₁ → dT x z ≤ r := fun x hx => (MiP.dT_tri x q z).trans (by omega)
    refine ⟨fun x hx => ?_, fun b hb hb' => ⟨?_, ?_⟩, fun q' hq' => ?_⟩
    · have e1 := n1 x (hin x hx)
      rw [f1, LinearMap.zero_apply, Pi.zero_apply, add_zero]
      refine Eq.trans ?_ e1.symm
      show (P.p.eps (h + 1) : ℂ) * (((Circle.exp (-lam (bl (n := side M h) x)) * gam x : Circle) : ℂ) * Y.1 x) = (P.p.ep h : ℂ) * Complex.exp (-Complex.I * ((lam (bl (n := side M h) x) - 0 : ℝ) : ℂ)) * ((gam x : ℂ) * Y.1 x)
      have e3 : ((Circle.exp (-lam (bl (n := side M h) x)) : Circle) : ℂ) = Complex.exp (-Complex.I * ((lam (bl (n := side M h) x) - 0 : ℝ) : ℂ)) := by
        rw [Circle.coe_exp]; congr 1; push_cast; ring
      rw [Circle.coe_mul, e3]
      show (P.p.ep h : ℂ) * _ = _
      ring
    · have e1 := n2 b (hin _ hb) (hin _ hb')
      apply Circle.coe_injective
      have e4 : ∀ x : Si (side M (h + 1)), ((Circle.exp (-lam (bl (n := side M h) x)) : Circle) : ℂ) = Complex.exp (-Complex.I * ((lam (bl (n := side M h) x) - 0 : ℝ) : ℂ)) := fun x => by
        rw [Circle.coe_exp]; congr 1; push_cast; ring
      have e5 : ∀ x : Si (side M (h + 1)), (((Circle.exp (-lam (bl (n := side M h) x)))⁻¹ : Circle) : ℂ) = Complex.exp (Complex.I * ((lam (bl (n := side M h) x) - 0 : ℝ) : ℂ)) := fun x => by
        rw [← Circle.exp_neg, Circle.coe_exp]; congr 1; push_cast; ring
      rw [Circle.coe_exp, hAc, mul_comm _ Complex.I]
      refine Eq.trans ?_ e1.symm
      show ((Circle.exp (-lam (bl (n := side M h) b.1)) * gam b.1 * Y.2 b * (Circle.exp (-lam (bl (n := side M h) (b.1 + ev _ b.2))) * gam (b.1 + ev _ b.2))⁻¹ : Circle) : ℂ) = _ * ((gam b.1 * Y.2 b * (gam (b.1 + ev _ b.2))⁻¹ : Circle) : ℂ) * _
      rw [mul_inv]
      simp only [Circle.coe_mul]
      have e9 := e5 (b.1 + ev (side M (h + 1)) b.2)
      rw [e4]
      linear_combination Complex.exp (-Complex.I * ((lam (bl (n := side M h) b.1) - 0 : ℝ) : ℂ)) * (gam b.1 : ℂ) * (Y.2 b : ℂ) * (((gam (b.1 + ev (side M (h + 1)) b.2))⁻¹ : Circle) : ℂ) * e9
    · rw [f3, LinearMap.zero_apply, Pi.zero_apply, add_zero, Complex.ofReal_mul, hAc, ← mul_assoc]
      have e6 : (((1 / 5 : ℝ) ^ (g.N - (h + 1)) : ℝ) : ℂ) * 5 ^ (g.N - (h + 1)) = 1 := by push_cast; exact AdS.p5c _
      rw [e6, one_mul]; rfl
    · have e7 : TyR.cuR A q' = cuR (ang (h + 1) F) q' + cuR (fun b => 5 ^ (g.N - (h + 1)) * (dA P.p h t F z r (fun _ => 0) b).re) q' := by
        rw [hA]; unfold TyR.cuR cuR ang; simp only [Complex.add_re]; ring
      rw [e7]
      refine (abs_add_le _ _).trans (add_le_add (hcu q' fun i j => hin _ (hq' i j)) (AdS.cuR_le (fun b => ?_) q'))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 ^ (g.N - (h + 1)))]
      have e8 := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hdA b)) (by positivity : (0 : ℝ) ≤ 5 ^ (g.N - (h + 1)))
      refine e8.trans (le_of_eq ?_)
      linear_combination (100 * rhoC k gM Cd Cc cR Rc) * AdS.p5 (g.N - (h + 1))
  have hΩ0 : 0 ≤ Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc) := by positivity
  have hfin := ShQ.fo_real B hf hs1 hsn f1 f3 (L := Empty) (η := fun u => u.elim) h0 hτ hτf (fun x => by rw [LinearMap.zero_apply, add_zero]; exact hb1 x) (fun b => by rw [LinearMap.zero_apply, add_zero]; exact hb3 b) hΩ0 hΩ1 hΩ2 hNear
  rw [hfin]
  simp only [LinearMap.zero_apply, add_zero]
  have hcj : ba' P.p h t F lam z r = CeP.cj (ba P.p h t F lam z r) := by
    funext x
    show F.dat' (h + 1) P.p.x₀ x + dZ' P.p h t F lam z r (fun _ => 0) x = (starRingEnd ℂ) (F.dat (h + 1) P.p.x₀ x + dZ P.p h t F lam z r (fun _ => 0) x)
    rw [map_add, AdS.dat_real hFr, n3.1 x]
  rw [hcj]

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 6: the centre of a step against the reference of the height `h`, in the norms; the kernel -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba sv famD famP fo ba ba' bA)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr dZ dZ' dA ang cuR pB)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {Cd Cp c₁ cb cD Cc Ce cs Cc' c₁' g' : ℝ} {Rc : ℕ}

/-- the numbers of one step: `ρ` the size of the difference between the centre and the reference. -/
structure Ns (P : RPar g) (A : RBase) (K cR Cd cb cs Cc' c₁' g' : ℝ) (h Rc : ℕ) : Prop where
  hh : h < g.N
  C₀ : Cm8 P.p A.k A.gM cs Cd Cc' c₁' g' h (P.s h) Rc cR
  C' : C7 P.p A.k cs Cd (P.s h) cR P.c₇ (P.Omg K h)
  n1 : Cd * cR + 100 * rhoC A.k A.gM Cd Cc' cR Rc ≤ cb / (9 * A.k.Cm)
  n2 : P.rh (h + 1) / 2 * (P.Omg K h + 4 * (100 * rhoC A.k A.gM Cd Cc' cR Rc)) ≤ cb / (9 * A.k.Cm)
  n3 : 100 * rhoC A.k A.gM Cd Cc' cR Rc ≤ cb
  r3 : P.rh (h + 1) ≤ 3 * P.rh h
  s10 : 10 * P.s h + 60 ≤ P.rh (h + 1)

/-- the reference near a site. -/
theorem nr_all (hh : h < g.N) {F : FF M g.N} {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {q : Si (side M h)} (hR : P.IsRef h F y lam q (P.rh h))
    (hcur : ∀ p : Pl (side M g.N), dT (prj g.N h p.1) q ≤ P.rh h / 2 → ‖cur F.α p‖ ≤ P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h)) {v₀ : Si (side M h)} (hv : dT v₀ q + P.s h + 3 ≤ P.rh h / 2) : Nr P h (P.s h) (P.Omg K h) F y lam v₀ := by
  have hb : ∀ x, dT x v₀ ≤ P.s h → dT x q ≤ P.rh h := fun x hx => by have := MiP.dT_tri x v₀ q; omega
  refine ⟨fun x hx => hR.z x (hb x hx), fun b hb1 hb2 => AdS.ref_u hh.le hR (hb _ hb1) (hb _ hb2), fun r hr => AdS.cu_avg hh.le r fun p' hp' => hcur p' ?_⟩
  have h1 : dT r.1 v₀ ≤ P.s h := by simpa using hr 0 0
  have h2 := MiP.dT_tri (prj g.N h p'.1) r.1 q
  have h3 := MiP.dT_tri r.1 v₀ q
  omega

/-- the curvature of the angles of the height `h+1`. -/
theorem cu_next (hh : h < g.N) (hO : 0 ≤ P.Omg K h) {F : FF M g.N} {q : Si (side M h)} (hcur : ∀ p : Pl (side M g.N), dT (prj g.N h p.1) q ≤ P.rh h / 2 → ‖cur F.α p‖ ≤ P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h)) {z : Si (side M (h + 1))} (hz : bl (n := side M h) z = q) {r : ℕ}
    (hr : r + 7 ≤ 5 * (P.rh h / 2)) (q' : Pl (side M (h + 1))) (hq' : pB r z q') : |cuR (ang (h + 1) F) q'| ≤ P.Omg K h := by
  refine AdS.cu_avg (h := h + 1) hh q' fun p' hp' => (hcur p' ?_).trans ?_
  · have a1 : dT q'.1 z ≤ r := by simpa using hq' 0 0
    have a2 := MiP.dT_tri (prj g.N (h + 1) p'.1) q'.1 z
    have a3 : prj g.N h p'.1 = bl (n := side M h) (prj g.N (h + 1) p'.1) := EnG.prj_step hh p'.1
    rw [a3, ← hz]
    exact AdS.dT_blk1 (h := h) (by omega)
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hO

/-- **a local function of the height `h+1` at the centre and at the reference of the height `h`.** -/
theorem step_cmp (N : Nu P A K cR Cd Cp c₁ cb cD) (Q : Ns P A K cR Cd cb cs Cc' c₁' g' h Rc) {S : Sys (Si (side M g.N))} (hS : SysH g.N (h + 1) g' S) {F : S.Om → FF M g.N} (hF : Rf P.p h S F cR) {y : S.Om → Yy (side M h)} {lam : Si (side M h) → ℝ}
    {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + P.rh (h + 1) / 4 ≤ r) (H : ∀ ω, ∀ x : Si (side M (h + 1)), dT x z ≤ r + 8 → Nr P h (P.s h) (P.Omg K h) (F ω) (y ω) lam (bl (n := side M h) x))
    (hcu : ∀ ω, ∀ q' : Pl (side M (h + 1)), pB r z q' → |cuR (ang (h + 1) (F ω)) q'| ≤ P.Omg K h)
    {Y : S.Om → Yy (side M (h + 1))} (hY1 : ∀ ω x, dT x z ≤ r → (Y ω).1 x = P.p.zc h (P.s h) P.c₇ (y ω) x)
    (hY2 : ∀ ω, ∀ b : Bo (side M (h + 1)), dT b.1 z ≤ r → dT (b.1 + ev _ b.2) z ≤ r → (Y ω).2 b = fib (n := side M h) (y ω).2 (lnk fun b' => P.p.tc h (P.s h) P.c₇ (y ω) b') b)
    {gf g₂ BB : ℝ} (hg1 : 0 < g₂) (hg2 : g₂ ≤ gf) (hg3 : gf ≤ A.gM) {f : Si (side M (h + 1)) → FF M g.N → ℂ} (hf : Loc P.p gf cD (h + 1) f BB) (hS2 : SysH g.N (h + 1) (gf - g₂) S) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    S.NB x (fun ω => f q (F ω) - f q (P.p.cF (h + 1) (P.rh (h + 1) / 4) (Y ω) q)) (Cp * BB * (Real.exp (-g₂ * (P.rh (h + 1) / 8 : ℕ)) + 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb)) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := N.tau
  have hh := Q.hh
  have hj : h + 1 ≤ g.N := hh
  have B := N.ba hj
  have hrh := N.rh100 (h + 1) hj
  have hside := (N.good.side_le (h + 1) hj).2
  have hs1 : 1 ≤ P.rh (h + 1) / 4 := by omega
  have hsn : 4 * (P.rh (h + 1) / 4) + 4 ≤ side M (h + 1) := by omega
  have hO := N.om0 h
  have hρ0 := AdS.rho_nn Q.C₀
  have hbk := N.cbk
  have hk1 : A.k.c₂ ≤ 1 := A.k.c₂_le.trans A.k.c₀_le
  set ρ := rhoC A.k A.gM Cd Cc' cR Rc with hρ
  have hSM : SysH g.N (h + 1) A.gM S := CoP.sys_mono hS2 (by linarith)
  have hSh : SysH g.N h A.gM S := CoP.sys_mono (AdS.sysH_up hh Q.C₀.hg' hS) (by linarith [Q.C₀.hg2, Q.C₀.B.hg])
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  -- the sizes of the data
  have hcc : cR ≤ A.k.c₀ := t4.trans (hbk.trans A.k.c₂_le)
  have hx' : P.p.x₀ * 5 ^ (g.N - h) ≤ A.k.c₂ := (N.ba hh.le).hx'
  have hdat := N.hd M g.N h hh.le P.p.K P.p.x₀ B.hx hx' S hSh F cR N.cR0.le hcc hF.cr hF.bd (h + 1) (Nat.le_succ h) hj
  have hstep : Cd * cR * (1 / 5 : ℝ) ^ (g.N - h) ≤ Cd * cR * (1 / 5 : ℝ) ^ (g.N - (h + 1)) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (mul_nonneg (by linarith [N.Cd1]) N.cR0.le)
  have hd0 := dsp0 Q.C₀ hS hF lam z r
  have hsz : Cd * cR * (1 / 5 : ℝ) ^ (g.N - h) + 100 * ρ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) ≤ cb / (9 * A.k.Cm) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by
    have := mul_le_mul_of_nonneg_right Q.n1 h5.le
    rw [add_mul] at this
    linarith
  have hD : DBd g.N (h + 1) S (fun ω => ba P.p h (P.s h) (F ω) lam z r) (fun ω => ba' P.p h (P.s h) (F ω) lam z r) (fun ω => bA P.p h (P.s h) (F ω) z r) (cb / (9 * A.k.Cm)) :=
    ⟨fun x => ((hdat x 0).1.add (hd0.ζ_le x)).mono hsz, fun x => ((hdat x 0).2.1.add (hd0.ζ'_le x)).mono hsz, fun x μ => ((hdat x μ).2.2.add (hd0.a_le x μ)).mono hsz⟩
  have hs4 : 2 * ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) / 2 := by
    have h1 : ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) / 4 := Nat.cast_div_le
    linarith
  have hO1 : 2 * ((P.rh (h + 1) / 4 : ℕ) : ℝ) * (P.Omg K h + 4 * (100 * ρ)) ≤ cb / (9 * A.k.Cm) := (mul_le_mul_of_nonneg_right hs4 (by positivity)).trans Q.n2
  have hτf : A.k.Cm * (cb / (9 * A.k.Cm)) ≤ cD := by have := N.cbD; have := N.Cm0; nlinarith
  -- the values
  have hval : ∀ ω, f q (P.p.cF (h + 1) (P.rh (h + 1) / 4) (Y ω) q) = f q (fo P.p (h + 1) (P.rh (h + 1) / 4) q (ba P.p h (P.s h) (F ω) lam z r) (ba' P.p h (P.s h) (F ω) lam z r) (bA P.p h (P.s h) (F ω) z r)) := fun ω => by
    refine real_step Q.C₀ Q.C' (ba_mono B (by linarith) hg3) (AdS.Rf.pt (hF.cr ω) (hF.re ω) (TaP.fbd_pt hF.bd ω)) hf hs1 hsn hq (H ω) hO t0 (by linarith) hτf (hcu ω) (fun x => ?_) (fun x => ?_) (fun b => ?_) (by linarith) hO1 (hY1 ω) (hY2 ω)
    · have h := (hD.ζ_le (MiP.lft hj x)).norm_le ω; rwa [MiP.prj_lft] at h
    · have h := (hD.ζ'_le (MiP.lft hj x)).norm_le ω; rwa [MiP.prj_lft] at h
    · have h := (hD.a_le (MiP.lft hj b.1) b.2).norm_le ω; rwa [MiP.prj_lft] at h
  have hFb : FBd g.N (h + 1) S F cb := MiP.FBd.mono' (AdS.fbd_next hh N.cR0.le hF.bd) (by linarith [N.cR0])
  refine (fo_cmpG B N.Cp1 N.c₁k N.hcm hg1 hg2 hg3 hf N.cDk hs1 hsn q hS2 t0 N.cb0 t1.le N.cb1 N.cb2 (N.xcb _ hj) (by positivity) Q.n3 hD (fun ω => FlP.critF_up (Nat.le_succ h) hj (hF.cr ω)) hFb (R := P.rh (h + 1) / 8) (by omega)
    (fun x hx => ⟨(hd0.ζ_le x).congr fun ω => ?_, (hd0.ζ'_le x).congr fun ω => ?_, fun μ _ => (hd0.a_le x μ).congr fun ω => ?_⟩) x hx).congr fun ω => by rw [hval ω]
  · show (F ω).dat (h + 1) P.p.x₀ _ + dZ _ _ _ _ _ _ _ _ _ - (F ω).dat (h + 1) P.p.x₀ _ = _
    ring
  · show (F ω).dat' (h + 1) P.p.x₀ _ + dZ' _ _ _ _ _ _ _ _ _ - (F ω).dat' (h + 1) P.p.x₀ _ = _
    ring
  · show Qb g.N (h + 1) (F ω).α _ + dA _ _ _ _ _ _ _ _ - Qb g.N (h + 1) (F ω).α _ = _
    ring

/-- the discs at one value of the labels. -/
theorem disc_fix {Q L : Type} [Fintype L] {s : Sys Q} (w : Wts Q L) {R : ℝ} (hR : 0 < R) {x : Q} {Φ : (L → ℂ) → s.Om → ℂ} {B : ℝ} (H : (s.prod w.discs).NB x (fun ω => Φ (discV w R ω) (fstO ω)) B) {v : L → ℂ} (hv : ∀ u, ‖v u‖ ≤ R) : s.NB x (fun ω => Φ v ω) B := by
  have h1 := NeP.fix_NB H (fun u : L => (⟨v u / R, by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]; exact (div_le_one hR).2 (hv u)⟩ : Disc))
  refine h1.congr fun ω => ?_
  refine congrArg (fun v' => Φ v' ω) (funext fun u => ?_)
  show v u = (R : ℂ) * (v u / R)
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp

/-- **the kernel of a block**: bounded; without labels near the kernel of the reference. -/
theorem ker_all (N : Nu P A K cR Cd Cp c₁ cb cD) (Q : Ns P A K cR Cd cb cs Cc' c₁' g' h Rc) (hg1 : g' ≤ 1) {S : Sys (Si (side M g.N))} (hS : SysH g.N (h + 1) g' S) {F : S.Om → FF M g.N} (hF : Rf P.p h S F cR) {y : S.Om → Yy (side M h)} {lam : Si (side M h) → ℝ}
    {q : Si (side M h)} (H : ∀ ω, Nr P h (P.s h) (P.Omg K h) (F ω) (y ω) lam q) {Y : S.Om → Yy (side M (h + 1))} {L : Lb (side M h) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hτ1 : ShQ.tau6 A.k A.gM Cd Cc' cR ρ Rc ≤ 1) (hL : ∀ u, |L u| ≤ 2 * ρ / P.p.ek h)
    (hY2 : ∀ ω, ∃ v θ, (Y ω).2 = fib (n := side M h) v (lnk θ)) (hY1 : ∀ ω x, bl (n := side M h) x = q → (Y ω).1 x = P.p.zc h (P.s h) P.c₇ (y ω) x + ((L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ))) {x : Si (side M g.N)} (hx : prj g.N h x = q) :
    S.NB x (fun ω => ((kerX (n := side M h) (y ω) (Y ω) q : ℝ) : ℂ)) ((P.p.e₀ ^ 2)⁻¹ * (10 ^ 12 * (1 / 5 : ℝ) ^ (g.N - (h + 1)))) ∧
    ((∀ u, L u = 0) → S.NB x (fun ω => ((kerX (n := side M h) (y ω) (Y ω) q : ℝ) : ℂ) - ((P.p.e₀ ^ 2)⁻¹ : ℝ) * kerE g.N h (F ω).α ((F ω).dat (h + 1) P.p.x₀) ((F ω).dat' (h + 1) P.p.x₀) ((F ω).dat h P.p.x₀) ((F ω).dat' h P.p.x₀) q)
      ((P.p.e₀ ^ 2)⁻¹ * (10 ^ 13 * rhoC A.k A.gM Cd Cc' cR Rc * (1 / 5 : ℝ) ^ (g.N - (h + 1))))) := by
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h Q.C₀.B.e_pos
  have hR0 : 0 < 2 * ρ / P.p.ek h := by positivity
  obtain ⟨k1, k2, k3⟩ := ShQ.KhKf (gL := 0) (hgL := le_rfl) Q.C₀ hS hF lam zero_le_one (by linarith) hρ hτ1 q hx
  have hv : ∀ u, ‖((L u : ℝ) : ℂ)‖ ≤ 2 * ρ / P.p.ek h := fun u => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hL u
  have hreal : ∀ ω, ((kerX (n := side M h) (y ω) (Y ω) q : ℝ) : ℂ) = ((P.p.e₀ ^ 2)⁻¹ : ℝ) * ShQ.Kh P.p h (P.s h) (F ω) lam q fun u => (L u : ℂ) := fun ω => by
    obtain ⟨v, θ, e⟩ := hY2 ω
    exact ShQ.Kh_real Q.C₀ Q.C' (AdS.Rf.pt (hF.cr ω) (hF.re ω) (TaP.fbd_pt hF.bd ω)) (H ω) e (hY1 ω)
  have hn : ‖(((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)‖ = (P.p.e₀ ^ 2)⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨?_, fun hL0 => ?_⟩
  · have h1 := (disc_fix _ hR0 (Φ := fun v ω => ShQ.Kh P.p h (P.s h) (F ω) lam q v) k1 hv).const_mul (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)
    rw [hn] at h1
    exact h1.congr hreal
  · have h1 := (disc_fix _ hR0 (Φ := fun v ω => ShQ.Kh P.p h (P.s h) (F ω) lam q v - ShQ.Kf P.p h (P.s h) (F ω) lam q v) k3 hv).const_mul (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)
    rw [hn] at h1
    refine h1.congr fun ω => ?_
    rw [hreal ω]
    have e0 : (fun u => ((L u : ℝ) : ℂ)) = 0 := funext fun u => by rw [hL0 u]; simp
    have e1 : ShQ.Kf P.p h (P.s h) (F ω) lam q (fun u => (L u : ℂ)) = kerE g.N h (F ω).α ((F ω).dat (h + 1) P.p.x₀) ((F ω).dat' (h + 1) P.p.x₀) ((F ω).dat h P.p.x₀) ((F ω).dat' h P.p.x₀) q := by
      unfold ShQ.Kf; rw [e0, map_zero, map_zero, add_zero, add_zero]
    rw [e1]; ring

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 7: what the configuration of a step is near a cube that is far from the removed set -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g}

theorem RR_ovR (c : Str g.p) {i : ℕ} (hi : i ≤ g.N) {x : Si (side M i)} (hx : x ∈ RR {c} i) : x ∈ ovR i c := by
  unfold RR at hx
  rw [GeP.joinF_single] at hx
  exact mem_filter.2 ⟨mem_univ _, mem_union_left _ (SbP.R_zero c i hi x hx)⟩

/-- near a cube that is not over the regions in `J` no site is removed by them. -/
theorem RR_near (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hF : IsFam g (K₁ ∪ J)) {i : ℕ} (hi : i ≤ g.N) {q : Si (side M i)} (hq : ∀ c ∈ J, q ∉ ovW i c) (k : ↥J → Bool) {z : Si (side M i)} (hz : z ∈ RR (stK K₁ J k) i) : z ∈ RR K₁ i ∨ P.rh i < dT q z := by
  rw [GeP.RR_union (VeP.fam_sub hF (VeP.stK_sub K₁ J k)) hi, Finset.mem_biUnion] at hz
  obtain ⟨c, hc, hzc⟩ := hz
  rcases VeP.mem_stK.1 hc with h1 | ⟨h1, -⟩
  · left
    rw [GeP.RR_union (SbP.isFam_sub hF Finset.subset_union_left) hi, Finset.mem_biUnion]
    exact ⟨c, h1, hzc⟩
  · right
    by_contra hn
    have h2 := TyR.geo1d hK hP hi (hq c h1) (x := z) (by rw [MiP.dT_comm]; omega) (RR_ovR c hi hzc)
    rw [MiP.dT_self] at h2
    exact absurd h2 (Nat.not_lt_zero _)

theorem RR_mono' (hF : IsFam g (K₁ ∪ J)) {i : ℕ} (hi : i ≤ g.N) (k : ↥J → Bool) : RR K₁ i ⊆ RR (stK K₁ J k) i :=
  VeP.RR_mono (VeP.fam_sub hF (VeP.stK_sub K₁ J k)) Finset.subset_union_left hi

/-- the held sites are far from the block of a cube that is far from the removed set. -/
theorem away (hh : h < g.N) {σ : Fam g} {q : Si (side M h)} (hfar : ∀ z ∈ RR σ h, P.rh h ≤ dT q z) {z₀ : Si (side M (h + 1))} (hz₀ : bl (n := side M h) z₀ = q) {x x' : Si (side M (h + 1))} (hx' : x' ∈ HO σ h) {m : ℕ} (hx : dT x z₀ ≤ m) :
    5 * P.rh h ≤ m + 4 + dT x x' := by
  have h1 : bl (n := side M h) x' ∈ RR σ h := by rw [GeP.RR_image σ hh]; exact Finset.mem_image_of_mem _ hx'
  have h2 := hfar _ h1
  have h3 := GeP.dT_down (n := side M h) z₀ x'
  rw [hz₀] at h3
  have h4 : dT (M := 5 * side M h) z₀ x' ≤ dT (M := 5 * side M h) z₀ x + dT (M := 5 * side M h) x x' := MiP.dT_tri z₀ x x'
  have h5 : dT (M := 5 * side M h) z₀ x ≤ m := (le_of_eq (MiP.dT_comm z₀ x)).trans hx
  have h6 : 5 * P.rh h ≤ m + 4 + dT (M := 5 * side M h) x x' := by omega
  exact h6

/-- the shift vanishes far from the held set. -/
theorem shf_zero (hh : h < g.N) {σ : Fam g} (hσ : IsFam g σ) (y : Yy (side M h)) (w : Wd M) {u : Lb (side M h)} (hu : ∀ x' ∈ HO σ h, P.rh (h + 1) / 3 < dT (cbL (n := side M h) u) x') : P.shf h σ y w u = 0 := by
  unfold RPar.shf
  refine Finset.sum_eq_zero fun c hc => ShQ.sh1_zero fun hn => ?_
  obtain ⟨-, z, hz, hzu⟩ := hn
  have h1 : z ∈ HO σ h := by rw [GeP.HO_union hσ hh, Finset.mem_biUnion]; exact ⟨c, hc, hz⟩
  have := hu z h1
  omega

theorem cS_fst (σ : Fam g) (y : Yy (side M h)) (w : Wd M) {x : Si (side M (h + 1))} (hx : x ∉ HO σ h) :
    (P.cS h σ y w 0).1 x = P.p.zc h (P.s h) P.c₇ y x + ((P.shf h σ y w (Sum.inl (x, 0)) : ℂ) + Complex.I * (P.shf h σ y w (Sum.inl (x, 1)) : ℂ)) := by
  show (if x ∈ HO σ h then (w h).1 x else P.p.zc h (P.s h) P.c₇ y x + (((P.shf h σ y w (Sum.inl (x, 0)) + 0 : ℝ) : ℂ) + Complex.I * ((P.shf h σ y w (Sum.inl (x, 1)) + 0 : ℝ) : ℂ))) = _
  rw [if_neg hx, add_zero, add_zero]

theorem cS_snd (σ : Fam g) (y : Yy (side M h)) (w : Wd M) : (P.cS h σ y w 0).2 = fib (n := side M h) y.2 (lnk (TyR.raw P h σ y w fun u => P.shf h σ y w u + (0 : Lb (side M h) → ℝ) u)) := rfl

/-- the links near a site where nothing is held and the shift vanishes. -/
theorem cS_bond {σ : Fam g} {y : Yy (side M h)} {w : Wd M} {b : Bo (side M (h + 1))} (h1 : ∀ x, dT b.1 x ≤ 9 → x ∉ HO σ h) (h2 : ∀ u : Lb (side M h), dT b.1 (cbL (n := side M h) u) ≤ 9 → P.shf h σ y w u = 0) :
    (P.cS h σ y w 0).2 b = fib (n := side M h) y.2 (lnk fun b' => P.p.tc h (P.s h) P.c₇ y b') b := by
  rw [cS_snd]
  refine VeP.fib_congr (n := side M h) y.2 fun b' hb' => ?_
  unfold lnk
  by_cases hf : b' ∉ treeB (side M h) ∧ b' ∉ fcB (side M h)
  · rw [dif_pos hf, dif_pos hf]
    congr 1
    unfold TyR.raw
    rw [if_neg (h1 b'.1 hb')]
    let b₁ : frB (side M h) := ⟨b', hf⟩
    have e : P.shf h σ y w (Sum.inr b₁) = 0 := h2 (Sum.inr b₁) hb'
    show P.p.tc h (P.s h) P.c₇ y b₁ + P.p.ek h * (P.shf h σ y w (Sum.inr b₁) + 0) = P.p.tc h (P.s h) P.c₇ y b₁
    rw [e]; ring
  · rw [dif_neg hf, dif_neg hf]

/-- **the configuration of a step near a cube that is far from the removed set**: the centre, without held labels and without shift. -/
theorem cS_near (hh : h < g.N) (hr3 : P.rh (h + 1) ≤ 3 * P.rh h) (hrh : 100 ≤ P.rh h) {σ : Fam g} (hσ : IsFam g σ) (y : Yy (side M h)) (w : Wd M) {q : Si (side M h)} (hfar : ∀ z ∈ RR σ h, P.rh h ≤ dT q z) {z₀ : Si (side M (h + 1))} (hz₀ : bl (n := side M h) z₀ = q) :
    (∀ x, dT x z₀ ≤ P.rh (h + 1) / 4 + 4 → x ∉ HO σ h ∧ (P.cS h σ y w 0).1 x = P.p.zc h (P.s h) P.c₇ y x) ∧
      ∀ b : Bo (side M (h + 1)), dT b.1 z₀ ≤ P.rh (h + 1) / 4 + 4 → (P.cS h σ y w 0).2 b = fib (n := side M h) y.2 (lnk fun b' => P.p.tc h (P.s h) P.c₇ y b') b := by
  have hn : ∀ x, dT x z₀ ≤ P.rh (h + 1) / 4 + 13 → ∀ x' ∈ HO σ h, P.rh (h + 1) / 3 < dT x x' := fun x hx x' hx' => by
    have := away (P := P) hh hfar hz₀ hx' hx; omega
  have hH : ∀ x, dT x z₀ ≤ P.rh (h + 1) / 4 + 13 → x ∉ HO σ h := fun x hx hc => by
    have := hn x hx x hc; rw [MiP.dT_self] at this; exact absurd this (Nat.not_lt_zero _)
  have hS : ∀ u : Lb (side M h), dT (cbL (n := side M h) u) z₀ ≤ P.rh (h + 1) / 4 + 13 → P.shf h σ y w u = 0 := fun u hu => shf_zero hh hσ y w (hn _ hu)
  refine ⟨fun x hx => ⟨hH x (by omega), ?_⟩, fun b hb => cS_bond (fun x hx => hH x ?_) fun u hu => hS u ?_⟩
  · rw [cS_fst σ y w (hH x (by omega)), hS (Sum.inl (x, 0)) (show dT x z₀ ≤ _ by omega), hS (Sum.inl (x, 1)) (show dT x z₀ ≤ _ by omega)]; simp
  · have h1 : dT x z₀ ≤ dT x b.1 + dT b.1 z₀ := MiP.dT_tri x b.1 z₀
    have h2 : dT x b.1 ≤ 9 := (le_of_eq (MiP.dT_comm x b.1)).trans hx
    omega
  · have h1 : dT (cbL (n := side M h) u) z₀ ≤ dT (cbL (n := side M h) u) b.1 + dT b.1 z₀ := MiP.dT_tri _ b.1 z₀
    have h2 : dT (cbL (n := side M h) u) b.1 ≤ 9 := (le_of_eq (MiP.dT_comm _ b.1)).trans hu
    omega

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 8: the energies of the height `h` -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC C7 Nr ang cuR pB)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Cd Cp c₁ cb cD Cc Ce cs Cc' c₁' : ℝ} {Rc : ℕ}

theorem ovW_bl {c : Str g.p} (x : Si (side M (h + 1))) : x ∈ ovW (h + 1) c ↔ bl (n := side M h) x ∈ ovW h c := by
  unfold ovW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

theorem pt_bl (q : Si (side M h)) (t : Offs) : bl (n := side M h) (pt (n := side M h) q t) = q := AvP.bl_pt (n := side M h) q t

/-- the setting of the step at one cube `q`. -/
structure At (P : RPar g) (A : RBase) (K cR : ℝ) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (q : Si (side M h)) : Prop where
  hI : P.RegInd A K cR (h + 1)
  fam : IsFam g (K₁ ∪ J)
  dis : Disjoint K₁ J
  sys : AdmSys A.γ h s J r hr
  adm : P.Adm K cR 1 h s K₁ J w Y
  hR : q ∉ RR K₁ h
  hJ : ∀ c ∈ J, q ∉ ovW h c
  hb : ∀ x, dT x q ≤ P.rh h → x ∉ dpS K₁ h

/-- the configuration of the height `h`, of the height `h+1`, the family. -/
def σO (K₁ J : Fam g) (ω : (sysJ h s J r hr).Om) : Fam g := stK K₁ J (kapO ω)
def yO {J : Fam g} {hr : 0 ≤ r} (Y : s.Om → (↥J → Bool) → Yy (side M h)) (ω : (sysJ h s J r hr).Om) : Yy (side M h) := Y (ordO ω) (kapO ω)
def yN (P : RPar g) (K₁ : Fam g) {J : Fam g} {hr : 0 ≤ r} (w : Wd M) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (ω : (sysJ h s J r hr).Om) : Yy (side M (h + 1)) := P.cS h (σO K₁ J ω) (yO Y ω) w 0

variable {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {q : Si (side M h)}

theorem mS_rec (hh : h < g.N) (σ : Fam g) (y : Yy (side M h)) (q : Si (side M h)) :
    (P.Fh h).mS σ y w q = ∑ t : Offs, (P.Fh (h + 1)).mS σ (P.cS h σ y w 0) w (pt (n := side M h) q t) + kerX (n := side M h) y (P.cS h σ y w 0) q := by
  rw [LaP.Fh_step P hh]; rfl

theorem live (hh : h < g.N) (D : At P A K cR h K₁ J w s r hr Y q) (z : Si (side M (h + 1))) (hz : bl (n := side M h) z = q) : z ∉ HO K₁ h := fun hc => D.hR (by
  rw [GeP.RR_image K₁ hh, ← hz]; exact Finset.mem_image_of_mem _ hc)

theorem notW (D : At P A K cR h K₁ J w s r hr Y q) (z : Si (side M (h + 1))) (hz : bl (n := side M h) z = q) : ∀ c ∈ J, z ∉ ovW (h + 1) c := fun c hc hn => D.hJ c hc (by rw [← hz]; exact (ovW_bl z).1 hn)

theorem q_notR (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (D : At P A K cR h K₁ J w s r hr Y q) (k : ↥J → Bool) : q ∉ RR (stK K₁ J k) h := fun hc => by
  rcases RR_near hK hP D.fam hh.le D.hJ k hc with h1 | h1
  · exact D.hR h1
  · rw [MiP.dT_self] at h1; exact absurd h1 (Nat.not_lt_zero _)

/-- norms at the sites of one cube of the height `h`. -/
theorem to_x (hγ : 0 < A.γ) (hγ1 : A.γ ≤ 1) (hh : h < g.N) (hs : AdmSys A.γ h s J r hr) {x x' : Si (side M g.N)} (e : prj g.N h x' = prj g.N h x) {F : (sysJ h s J r hr).Om → ℂ} {B : ℝ} (H : (sysJ h s J r hr).NB x' F B) : (sysJ h s J r hr).NB x F (3 * B) :=
  FlP.nb_fib hs.2 (by positivity) (by linarith) le_rfl hh.le e H

/-- a sum over the 125 sites. -/
theorem sum_t (hγ : 0 < A.γ) (hγ1 : A.γ ≤ 1) (hh : h < g.N) (hs : AdmSys A.γ h s J r hr) {x : Si (side M g.N)} (hx : prj g.N h x = q) {F : Offs → (sysJ h s J r hr).Om → ℂ} {B : ℝ}
    (H : ∀ t x', prj g.N (h + 1) x' = pt (n := side M h) q t → (sysJ h s J r hr).NB x' (F t) B) : (sysJ h s J r hr).NB x (fun ω => ∑ t : Offs, F t ω) (375 * B) := by
  refine (Sys.NB.sum (s := sysJ h s J r hr) (q := x) (univ : Finset Offs) (B := fun _ => 3 * B) fun t _ => ?_).mono (le_of_eq ?_)
  · have e := MiP.prj_lft (M := M) (N := g.N) (i := h + 1) hh (pt (n := side M h) q t)
    refine to_x hγ hγ1 hh hs ?_ (H t _ e)
    rw [EnG.prj_step hh, e, hx]; exact pt_bl q t
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Offs = 125 by simp [Offs]]; push_cast; ring

section
variable (E : En P A K cR Cd Cp c₁ cb cD Cc Ce) (Q : Ns P A K cR Cd cb cs Cc' c₁' (9 / 10 * A.γ) h Rc)
include E Q

/-- the references at `q`, for all states. -/
theorem ref_q (D : At P A K cR h K₁ J w s r hr Y q) : ∃ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), Rf P.p h (sysJ h s J r hr) (fun ω => F (ordO ω)) cR ∧
    (∀ ω (p : Pl (side M g.N)), dT (prj g.N h p.1) q ≤ P.rh h / 2 → ‖cur (F ω).α p‖ ≤ P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h)) ∧
      (∀ ω k x, dT x q ≤ P.rh h → agr (Y ω k) (Y ω fun _ => false) x) ∧ ∀ ω k, P.IsRef h (F ω) (Y ω k) lam q (P.rh h) := by
  obtain ⟨lam, F, a1, a2, a3, a4⟩ := ref_all E.N.K1 E.N.good Q.hh.le D.adm D.hJ D.hb
  exact ⟨lam, F, AdS.Rf_fst a1, a2, a3, a4⟩

/-- the labels of the shift over the cube `q` do not depend on the parameters. -/
theorem shf_q (D : At P A K cR h K₁ J w s r hr Y q) (ω₀ : s.Om) : ∃ L : Lb (side M h) → ℝ, (∀ u, |L u| ≤ K ^ 2 * P.pk (h + 1) / 8) ∧ ∀ ω k (x : Si (side M (h + 1))), bl (n := side M h) x = q →
    (P.cS h (stK K₁ J k) (Y ω k) w 0).1 x = P.p.zc h (P.s h) P.c₇ (Y ω k) x + ((L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ)) := by
  have hh := Q.hh
  obtain ⟨S1, S2, -⟩ := E.sh h hh K₁ J w s r hr Y D.fam D.dis D.sys D.adm ω₀
  refine ⟨fun u => P.shf h (stK K₁ J fun _ => false) (Y ω₀ fun _ => false) w u, S2.le _, fun ω k x hx => ?_⟩
  have h1 : x ∉ HO (stK K₁ J k) h := fun hc => q_notR E.N.K1 E.N.good hh D k (by rw [GeP.RR_image _ hh, ← hx]; exact Finset.mem_image_of_mem _ hc)
  have h2 : ∀ u : Lb (side M h), cbL (n := side M h) u = x → P.shf h (stK K₁ J k) (Y ω k) w u = P.shf h (stK K₁ J fun _ => false) (Y ω₀ fun _ => false) w u := fun u hu => by
    rw [S1 ω k u]
    exact TyR.st_S E.N.K1 E.N.good hh (notW D x hx) S2 (u := u) (by rw [hu, MiP.dT_self]; exact Nat.zero_le _) k fun _ => false
  rw [cS_fst _ _ w h1, h2 (Sum.inl (x, 0)) rfl, h2 (Sum.inl (x, 1)) rfl]

theorem sys_nx (D : At P A K cR h K₁ J w s r hr Y q) : SysH g.N (h + 1) (9 / 10 * A.γ) (sysJ h s J r hr) := CoP.sys_mono (sys_next Q.hh D.sys) (by have := E.N.ok.γ_pos; linarith)

theorem nr_q (D : At P A K cR h K₁ J w s r hr Y q) {F : FF M g.N} {y : Yy (side M h)} {lam : Si (side M h) → ℝ} (hR : P.IsRef h F y lam q (P.rh h))
    (hcur : ∀ p : Pl (side M g.N), dT (prj g.N h p.1) q ≤ P.rh h / 2 → ‖cur F.α p‖ ≤ P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h)) : Nr P h (P.s h) (P.Omg K h) F y lam q := by
  refine nr_all Q.hh hR hcur ?_
  have := Q.r3; have := Q.s10; have := E.N.rh100 h Q.hh.le
  rw [MiP.dT_self]; omega

/-- **the bound of the energies.** -/
theorem mS_bd (D : At P A K cR h K₁ J w s r hr Y q) (ω₀ : s.Om) {ρ : ℝ} (hρ : 0 < ρ) (hτ1 : ShQ.tau6 A.k A.gM Cd Cc' cR ρ Rc ≤ 1) (hL : K ^ 2 * P.pk (h + 1) / 8 ≤ 2 * ρ / P.p.ek h) {x : Si (side M g.N)} (hx : prj g.N h x = q) :
    (sysJ h s J r hr).NB x (fun ω => (((P.Fh h).mS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q : ℝ) : ℂ))
      (375 * (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) + Ce * (1 / 5 : ℝ) ^ (g.N - (h + 1)) / P.p.e₀ ^ 2) + (P.p.e₀ ^ 2)⁻¹ * (10 ^ 12 * (1 / 5 : ℝ) ^ (g.N - (h + 1)))) := by
  have hh := Q.hh
  have hγ := E.N.ok.γ_pos
  have hγ1 : A.γ ≤ 1 := by have := E.N.ok.γ_le; have := E.N.ok.gM_le; linarith
  obtain ⟨lam, F, hF, hcur, -, hR⟩ := ref_q E Q (hr := hr) D
  obtain ⟨L, L1, L2⟩ := shf_q E Q D ω₀
  have h1 := sum_t hγ hγ1 hh D.sys hx (F := fun t ω => (((P.Fh (h + 1)).mS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) : ℝ) : ℂ)) fun t x' hx' => by
    obtain ⟨a1, -, a3, -⟩ := up_all E hh D.hI D.fam D.dis D.sys D.adm ω₀ (live hh D _ (pt_bl q t)) (notW D _ (pt_bl q t)) hx'
    refine (a1.add a3).congr fun ω => ?_
    rw [← Complex.ofReal_add]; congr 1
    show (P.Fh (h + 1)).mS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) = (P.Fh (h + 1)).mS (σO K₁ J ω) (yN P K₁ w Y ω) w _ - P.eLh (h + 1) (yN P K₁ w Y ω) _ + P.eLh (h + 1) (yN P K₁ w Y ω) _
    ring
  have h2 := (ker_all E.N Q (by linarith) (sys_nx E Q D) hF (y := yO Y) (lam := lam) (q := q) (fun ω => nr_q E Q D (hR (ordO ω) (kapO ω)) (hcur (ordO ω))) (Y := yN P K₁ w Y) (L := L) hρ hτ1 (fun u => (L1 u).trans hL)
    (fun ω => ⟨_, _, cS_snd _ _ _⟩) (fun ω x hx => L2 (ordO ω) (kapO ω) x hx) hx).1
  refine (h1.add h2).congr fun ω => ?_
  rw [mS_rec hh, Complex.ofReal_add, Complex.ofReal_sum]; rfl

/-- the numbers of the comparison of the energies. -/
def eC (P : RPar g) (A : RBase) (Cd Cp Cc' cb cR Ce : ℝ) (h Rc : ℕ) : ℝ :=
  375 * (Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - (h + 1))) * (Real.exp (-(A.gM / 2) * (P.rh (h + 1) / 8 : ℕ)) + 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb) / P.p.e₀ ^ 2) + (P.p.e₀ ^ 2)⁻¹ * (10 ^ 13 * rhoC A.k A.gM Cd Cc' cR Rc * (1 / 5 : ℝ) ^ (g.N - (h + 1))) +
    Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - h)) * Real.exp (-(A.gM / 2) * (P.rh h / 8 : ℕ)) / P.p.e₀ ^ 2

/-- what is used at a cube that is far from the removed set: the configuration of the height `h+1` near the block is the centre. -/
theorem far_q (D : At P A K cR h K₁ J w s r hr Y q) (hfar : ∀ z ∈ RR K₁ h, P.rh h ≤ dT q z) (ω : (sysJ h s J r hr).Om) :
    (∀ x, dT x (pt (n := side M h) q fun _ => 0) ≤ P.rh (h + 1) / 4 + 4 → x ∉ HO (σO K₁ J ω) h ∧ (yN P K₁ w Y ω).1 x = P.p.zc h (P.s h) P.c₇ (yO Y ω) x) ∧
      ∀ b : Bo (side M (h + 1)), dT b.1 (pt (n := side M h) q fun _ => 0) ≤ P.rh (h + 1) / 4 + 4 → (yN P K₁ w Y ω).2 b = fib (n := side M h) (yO Y ω).2 (lnk fun b' => P.p.tc h (P.s h) P.c₇ (yO Y ω) b') b :=
  cS_near Q.hh Q.r3 (E.N.rh100 h Q.hh.le) (VeP.fam_sub D.fam (VeP.stK_sub K₁ J _)) _ w (fun z hz => by
    rcases RR_near E.N.K1 E.N.good D.fam Q.hh.le D.hJ _ hz with h1 | h1
    · exact hfar z h1
    · exact h1.le) (pt_bl q _)

/-- **the comparison at the 125 sites**, for a local function of the height `h+1`. -/
theorem cmp_t (D : At P A K cR h K₁ J w s r hr Y q) (hfar : ∀ z ∈ RR K₁ h, P.rh h ≤ dT q z) {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} (hF : Rf P.p h (sysJ h s J r hr) (fun ω => F (ordO ω)) cR)
    (hcur : ∀ ω (p : Pl (side M g.N)), dT (prj g.N h p.1) q ≤ P.rh h / 2 → ‖cur (F ω).α p‖ ≤ P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h)) (hR : ∀ ω k, P.IsRef h (F ω) (Y ω k) lam q (P.rh h))
    {gf g₂ BB : ℝ} (hg1 : 0 < g₂) (hg2 : g₂ ≤ gf) (hg3 : gf ≤ A.gM) (hg4 : 9 / 50 * A.γ ≤ gf - g₂) {f : Si (side M (h + 1)) → FF M g.N → ℂ} (hf : Loc P.p gf cD (h + 1) f BB) (t : Offs) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = pt (n := side M h) q t) :
    (sysJ h s J r hr).NB x (fun ω => f (pt (n := side M h) q t) (F (ordO ω)) - f (pt (n := side M h) q t) (P.p.cF (h + 1) (P.rh (h + 1) / 4) (yN P K₁ w Y ω) (pt (n := side M h) q t)))
      (Cp * BB * (Real.exp (-g₂ * (P.rh (h + 1) / 8 : ℕ)) + 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb)) := by
  have hh := Q.hh
  have hr3 := Q.r3; have hs10 := Q.s10; have hrh := E.N.rh100 h hh.le; have hrh1 := E.N.rh100 (h + 1) hh
  have hO := E.N.om0 h
  set z₀ : Si (side M (h + 1)) := pt (n := side M h) q fun _ => 0 with hz₀
  have hb0 : bl (n := side M h) z₀ = q := pt_bl q _
  have h4 : dT (pt (n := side M h) q t : Si (side M (h + 1))) z₀ ≤ 4 := AdS.dT_blk (h := h) ((pt_bl q t).trans hb0.symm)
  refine step_cmp E.N Q (sys_nx E Q D) hF (y := yO Y) (lam := lam) (z := z₀) (r := P.rh (h + 1) / 4 + 4) (by omega) (fun ω x hx => ?_) (fun ω q' hq' => cu_next hh hO (hcur (ordO ω)) hb0 (by omega) q' hq') (fun ω x hx => ((far_q E Q D hfar ω).1 x hx).2)
    (fun ω b hb _ => (far_q E Q D hfar ω).2 b hb) hg1 hg2 hg3 hf (CoP.sys_mono (sys_next hh D.sys) hg4) hx
  refine nr_all hh (hR (ordO ω) (kapO ω)) (hcur (ordO ω)) ?_
  have h5 := AdS.dT_blk1 (h := h) (z := x) (z' := z₀) (m := P.rh (h + 1) / 20 + 4) (by omega)
  rw [hb0] at h5
  omega

/-- **the energies away from the removed set.** -/
theorem mS_c2 (D : At P A K cR h K₁ J w s r hr Y q) (hfar : ∀ z ∈ RR K₁ h, P.rh h ≤ dT q z) (ω₀ : s.Om) {ρ : ℝ} (hρ : 0 < ρ) (hτ1 : ShQ.tau6 A.k A.gM Cd Cc' cR ρ Rc ≤ 1) {x : Si (side M g.N)} (hx : prj g.N h x = q) :
    (sysJ h s J r hr).NB x (fun ω => (((P.Fh h).mS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q - P.eLh h (Y (ordO ω) (kapO ω)) q : ℝ) : ℂ))
      (375 * Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) + eC P A Cd Cp Cc' cb cR Ce h Rc) := by
  have hh := Q.hh
  have hγ := E.N.ok.γ_pos
  have hγM := E.N.ok.γ_le
  have hgM := E.N.ok.gM_pos
  have hγ1 : A.γ ≤ 1 := by have := E.N.ok.gM_le; linarith
  have he := E.N.good.e_pos
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h he
  obtain ⟨lam, F, hF, hcur, -, hR⟩ := ref_q E Q (hr := hr) D
  -- the 125 energies
  have h1 := sum_t hγ hγ1 hh D.sys hx (F := fun t ω => (((P.Fh (h + 1)).mS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) - P.eLh (h + 1) (yN P K₁ w Y ω) (pt (n := side M h) q t) : ℝ) : ℂ)) fun t x' hx' =>
    (up_all E hh D.hI D.fam D.dis D.sys D.adm ω₀ (live hh D _ (pt_bl q t)) (notW D _ (pt_bl q t)) hx').1
  -- the comparison of the energies at the 125 sites
  have h2 := sum_t hγ hγ1 hh D.sys hx (F := fun t ω => (((mE (h + 1) P.p.x₀ (F (ordO ω)) (pt (n := side M h) q t) - mE (h + 1) P.p.x₀ (P.p.cF (h + 1) (P.rh (h + 1) / 4) (yN P K₁ w Y ω) (pt (n := side M h) q t)) (pt (n := side M h) q t)).re / P.p.e₀ ^ 2 : ℝ) : ℂ)) fun t x' hx' =>
    nb_div he (cmp_t E Q D hfar hF hcur hR (g₂ := A.gM / 2) (by linarith) (by linarith) le_rfl (by linarith) (E.X.cE (h + 1) hh).loc t hx')
  -- the kernel
  have h3 := TyR.NB_re ((ker_all E.N Q (by linarith) (sys_nx E Q D) hF (y := yO Y) (lam := lam) (q := q) (fun ω => nr_q E Q D (hR (ordO ω) (kapO ω)) (hcur (ordO ω))) (Y := yN P K₁ w Y) (L := fun _ => 0) hρ hτ1 (fun u => by rw [abs_zero]; positivity)
    (fun ω => ⟨_, _, cS_snd _ _ _⟩) (fun ω x hx => by
      have h5 : dT x (pt (n := side M h) q fun _ => 0) ≤ 4 := AdS.dT_blk (h := h) (hx.trans (pt_bl q _).symm)
      rw [((far_q E Q D hfar ω).1 x (by omega)).2]; simp) hx).2 fun _ => rfl)
  -- the energy at `q`
  have h4 := nb_div he ((E.N.val hh.le hgM le_rfl (E.X.cE h hh.le).loc (CoP.sys_mono D.sys.2 (by linarith)) hF (fun ω => hcur (ordO ω)) (y := yO Y) fun ω => hR (ordO ω) (kapO ω)).2.2 (A.gM / 2) (by linarith) (by linarith) (CoP.sys_mono D.sys.2 (by linarith)) x hx)
  refine (((h1.sub h2).add h3).add h4).congr (fun ω => ?_) |>.mono (le_of_eq ?_)
  · have e1 := engRec M g.N h hh P.p.x₀ (F (ordO ω)) q
    have e2 := congrArg Complex.re e1
    rw [Complex.add_re, Complex.re_sum] at e2
    rw [mS_rec hh, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 1
    rw [Finset.sum_sub_distrib, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have e3 : ∑ t : Offs, (mE (h + 1) P.p.x₀ (F (ordO ω)) (pt (n := side M h) q t) - mE (h + 1) P.p.x₀ (P.p.cF (h + 1) (P.rh (h + 1) / 4) (yN P K₁ w Y ω) (pt (n := side M h) q t)) (pt (n := side M h) q t)).re / P.p.e₀ ^ 2 =
        (∑ t : Offs, (mE (h + 1) P.p.x₀ (F (ordO ω)) (pt (n := side M h) q t)).re) / P.p.e₀ ^ 2 - ∑ t : Offs, P.eLh (h + 1) (yN P K₁ w Y ω) (pt (n := side M h) q t) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Complex.sub_re, sub_div]; rfl
    rw [e3, e2]
    show ∑ t : Offs, (P.Fh (h + 1)).mS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) + kerX (n := side M h) (yO Y ω) (yN P K₁ w Y ω) q - P.eLh h (yO Y ω) q = _
    have e4 : P.eLh h (yO Y ω) q = (mE h P.p.x₀ (P.p.cF h (P.rh h / 4) (yO Y ω) q) q).re / P.p.e₀ ^ 2 := rfl
    rw [e4]
    ring
  · unfold eC; ring

end

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 9: the relevant densities in the norms -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open AdS (Rf)
open VeP (dat_res nb_emb inJ exK onK reK ex_re stK_ex sysJ_res)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Cd Cp c₁ cb cD Cc Ce cs Cc' c₁' : ℝ} {Rc : ℕ}
variable {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {q : Si (side M h)}

/-- the state of a region over the cube has norm 1. -/
theorem bit1 {c₀ : Str g.p} (hc : c₀ ∈ J) {i : ℕ} (hi : i ≤ g.N) {q : Si (side M i)} (hq : q ∈ ovW i c₀) {x : Si (side M g.N)} (hx : prj g.N i x = q) (f : Bool → ℂ) (hf : ∀ b, ‖f b‖ ≤ 1) :
    (sysJ i s J r hr).NB x (fun ω => f (kapO ω ⟨c₀, hc⟩)) 1 := by
  have h1 : (regW i J r hr).swi.NB x (fun ω => f (ω ⟨c₀, hc⟩ : Bool)) 1 := by
    refine (Sys.NB.of_reads x ({(⟨c₀, hc⟩ : ↥J)} : Finset ↥J) zero_le_one (fun ω ω' e => ?_) fun ω => hf _).mono ?_
    · exact congrArg f (e _ (Finset.mem_singleton_self _))
    · show (∏ _c ∈ ({(⟨c₀, hc⟩ : ↥J)} : Finset ↥J), (1 : ℝ)) * Real.exp (_ * (netp dT (fun c : ↥J => plW c.1) x {(⟨c₀, hc⟩ : ↥J)} : ℝ)) * 1 ≤ 1
      have hxW : x ∈ ovW g.N c₀ := by
        rw [VeP.mem_ovW, VeP.up_prj g.N i hi, hx]; exact VeP.mem_ovW.1 hq
      have h2 : x ∈ plW c₀ := by
        unfold plW; rw [if_pos ⟨x, hxW⟩]; exact hxW
      have h3 : netp dT (fun c : ↥J => plW c.1) x {(⟨c₀, hc⟩ : ↥J)} = 0 :=
        Nat.sInf_eq_zero.mpr (Or.inl ⟨∅, Finset.sum_empty, fun i hi => ⟨x, by rw [Finset.mem_singleton.1 hi]; exact h2, Relation.ReflTransGen.refl⟩⟩)
      rw [h3]; simp
  exact NeP.snd_NB (s := s) h1

/-- **from cubes that are not over the regions to all cubes**: a region over the cube is fixed, on or off. -/
theorem split (D : VeP.Dat P A K cR Cc h K₁ J w s r hr Y) {v : Si (side M h)} {x : Si (side M g.N)} (hx : prj g.N h x = v) (Φ : Fam g → Yy (side M h) → ℂ) {B : ℝ}
    (H : ∀ (K₂ J₂ : Fam g) (Y₂ : s.Om → (↥J₂ → Bool) → Yy (side M h)), VeP.Dat P A K cR Cc h K₂ J₂ w s r hr Y₂ → (∀ c ∈ J₂, v ∉ ovW h c) → (sysJ h s J₂ r hr).NB x (fun ω => Φ (stK K₂ J₂ (kapO ω)) (Y₂ (ordO ω) (kapO ω))) B) :
    (sysJ h s J r hr).NB x (fun ω => Φ (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω))) (2 * B) := by
  by_cases hq : ∀ c ∈ J, v ∉ ovW h c
  · have h1 := H K₁ J Y D hq
    exact h1.mono (by linarith [h1.nonneg])
  · push Not at hq
    obtain ⟨c₀, hc, hqc⟩ := hq
    have hq' : ∀ c ∈ J.erase c₀, v ∉ ovW h c := fun c hc' h1 => by
      obtain ⟨hne, hcJ⟩ := Finset.mem_erase.1 hc'
      have h2 := D.fam.2 c (Finset.mem_union_right _ hcJ) c₀ (Finset.mem_union_right _ hc) hne _ (VeP.mem_ovW.1 h1) _ (VeP.mem_ovW.1 hqc)
      have h3 := MiP.dT_self (up M h v)
      omega
    have hC := fun b => H _ _ _ (dat_res D hc b) hq'
    let F : Bool → (sysJ h s J r hr).Om → ℂ := fun b ω => Φ (stK (onK c₀ b K₁) (J.erase c₀) (reK c₀ (kapO ω))) (Y (ordO ω) (exK c₀ b (reK c₀ (kapO ω))))
    have hF : ∀ b, (sysJ h s J r hr).NB x (F b) B := fun b => by
      refine nb_emb (s := sysJ h s J r hr) (s' := sysJ h s (J.erase c₀) r hr) (Function.Embedding.sumMap (Function.Embedding.refl s.I) (inJ c₀)) (fun ω => pairO (ordO ω) (reK c₀ (kapO ω))) ?_ (fun T => (sysJ_res c₀ _ _ _ x T).le) (hC b)
      rintro ω ω' (i | i) hi
      · exact hi
      · exact hi
    have hFe : ∀ ω, F (kapO ω ⟨c₀, hc⟩) ω = Φ (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) := fun ω => by
      have e1 : exK c₀ (kapO ω ⟨c₀, hc⟩) (reK c₀ (kapO ω)) = kapO ω := ex_re hc (kapO ω)
      have e2 : stK (onK c₀ (kapO ω ⟨c₀, hc⟩) K₁) (J.erase c₀) (reK c₀ (kapO ω)) = stK K₁ J (kapO ω) := (stK_ex hc _ _).trans (congrArg _ e1)
      exact congrArg₂ Φ e2 (congrArg _ e1)
    have h1 := ((bit1 (s := s) (r := r) (hr := hr) hc D.num.hh.le hqc hx (fun b => if b = true then 1 else 0) (fun b => by cases b <;> simp)).mul (hF true)).add
      ((bit1 (s := s) (r := r) (hr := hr) hc D.num.hh.le hqc hx (fun b => if b = true then 0 else 1) (fun b => by cases b <;> simp)).mul (hF false))
    refine (h1.congr fun ω => ?_).mono (le_of_eq (by ring))
    rw [← hFe]
    cases kapO ω ⟨c₀, hc⟩ <;> simp

/-- the size of the relevant densities. -/
def Bg (g : Geom M κ) (Cd cR : ℝ) (h : ℕ) : ℝ := ((Cd * cR) ^ 2 + cR ^ 2) * (1 / 25 : ℝ) ^ (g.N - h)

theorem Bg_nn : 0 ≤ Bg g Cd cR h := by unfold Bg; positivity
theorem Bg_25 : Bg g Cd cR h * 25 ^ (g.N - h) = (Cd * cR) ^ 2 + cR ^ 2 := by
  unfold Bg
  rw [mul_assoc, ← mul_pow, show (1 / 25 : ℝ) * 25 = 1 by norm_num, one_pow, mul_one]

/-- the relevant density at a site of a reference ball. -/
theorem gx_ref {F : FF M g.N} {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {q : Si (side M h)} {R : ℕ} (hR : P.IsRef h F y lam q R) {v : Si (side M h)} (hv : dT v q ≤ R) :
    ((P.gx h y v : ℝ) : ℂ) = F.dat' h P.p.x₀ v * F.dat h P.p.x₀ v - (P.p.x₀ : ℂ) ^ 2 := by
  rw [AdS.dat_real hR.real, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hR.z v hv, norm_mul, norm_mul, CoP.nexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  unfold RPar.gx
  rw [mul_pow, sq_abs]; push_cast; ring

section
variable (E : En P A K cR Cd Cp c₁ cb cD Cc Ce) (Q : Ns P A K cR Cd cb cs Cc' c₁' (9 / 10 * A.γ) h Rc)
include E Q

theorem gx_NB {S : Sys (Si (side M g.N))} (hS : SysH g.N h (9 / 10 * A.γ) S) {F : S.Om → FF M g.N} (hF : Rf P.p h S F cR) {y : S.Om → Yy (side M h)} {lam : Si (side M h) → ℝ} {q : Si (side M h)} {R : ℕ} (hR : ∀ ω, P.IsRef h (F ω) (y ω) lam q R)
    {v : Si (side M h)} (hv : dT v q ≤ R) {x : Si (side M g.N)} (hx : prj g.N h x = v) : S.NB x (fun ω => ((P.gx h (y ω) v : ℝ) : ℂ)) (Bg g Cd cR h) := by
  have hh := Q.hh
  have hγ := E.N.ok.γ_pos
  have hγM := E.N.ok.γ_le
  have hSM : SysH g.N h A.gM S := CoP.sys_mono hS (by linarith)
  have B := E.N.ba hh.le
  have hcc : cR ≤ A.k.c₀ := E.N.tau.2.2.2.2.trans (E.N.cbk.trans A.k.c₂_le)
  have hdat := E.N.hd M g.N h hh.le P.p.K P.p.x₀ B.hx B.hx' S hSM F cR E.N.cR0.le hcc hF.cr hF.bd h le_rfl hh.le x 0
  have hxc := Q.C₀.hxc
  have hx0 := E.N.good.x_pos
  have h5 : (1 / 5 : ℝ) ^ (g.N - h) * (1 / 5 : ℝ) ^ (g.N - h) = (1 / 25 : ℝ) ^ (g.N - h) := by rw [← mul_pow]; norm_num
  have hx1 : P.p.x₀ ≤ cR * (1 / 5 : ℝ) ^ (g.N - h) := by
    have h6 := mul_le_mul_of_nonneg_right hxc (by positivity : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - h))
    rwa [mul_assoc, ← mul_pow, show (5 : ℝ) * (1 / 5) = 1 by norm_num, one_pow, mul_one] at h6
  rw [hx] at hdat
  refine (((hdat.2.1.mul hdat.1).sub (Sys.NB.const x ((P.p.x₀ : ℂ) ^ 2))).congr fun ω => gx_ref (hR ω) hv).mono ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have h7 : P.p.x₀ ^ 2 ≤ (cR * (1 / 5 : ℝ) ^ (g.N - h)) ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
  unfold Bg
  rw [← h5]
  nlinarith

/-- **the relevant density at a site that is not removed**, 0 at a removed site. -/
theorem gx_all (D : VeP.Dat P A K cR Cc h K₁ J w s r hr Y) {v : Si (side M h)} {x : Si (side M g.N)} (hx : prj g.N h x = v) :
    (sysJ h s J r hr).NB x (fun ω => if v ∈ RR (stK K₁ J (kapO ω)) h then 0 else ((P.gx h (Y (ordO ω) (kapO ω)) v : ℝ) : ℂ)) (2 * Bg g Cd cR h) := by
  have hh := Q.hh
  refine split D hx (fun σ y => if v ∈ RR σ h then 0 else ((P.gx h y v : ℝ) : ℂ)) fun K₂ J₂ Y₂ D₂ hv => ?_
  by_cases hR : v ∈ RR K₂ h
  · refine (CoP.nb0 x Bg_nn).congr fun ω => ?_
    exact if_pos (RR_mono' D₂.fam hh.le _ hR)
  · have hrh1 : ∀ i, 1 ≤ P.rh i := fun i => le_trans (by norm_num) (LaP.rh25 E.X i)
    obtain ⟨lam, F, a1, a2, a3, a4⟩ := ref_all E.N.K1 E.N.good hh.le D₂.adm hv (miss0 E.N.good hrh1 hh hR)
    refine (gx_NB E Q D₂.sys.2 (AdS.Rf_fst a1) (fun ω => a4 (ordO ω) (kapO ω)) (v := v) (by rw [MiP.dT_self]; exact Nat.zero_le _) hx).congr fun ω => ?_
    refine if_neg fun hc => ?_
    rcases RR_near E.N.K1 E.N.good D₂.fam hh.le hv _ hc with h1 | h1
    · exact hR h1
    · rw [MiP.dT_self] at h1; exact absurd h1 (Nat.not_lt_zero _)

/-- the removed sites in the norms. -/
theorem ind_all (D : VeP.Dat P A K cR Cc h K₁ J w s r hr Y) {v : Si (side M h)} {x : Si (side M g.N)} (hx : prj g.N h x = v) :
    (sysJ h s J r hr).NB x (fun ω => if v ∈ RR (stK K₁ J (kapO ω)) h then (1 : ℂ) else 0) 2 := by
  have hh := Q.hh
  refine (split D hx (fun σ y => if v ∈ RR σ h then (1 : ℂ) else 0) (B := 1) fun K₂ J₂ Y₂ D₂ hv => ?_).mono (by norm_num)
  by_cases hR : v ∈ RR K₂ h
  · exact (Sys.NB.one x).congr fun ω => if_pos (RR_mono' D₂.fam hh.le _ hR)
  · refine (CoP.nb0 x zero_le_one).congr fun ω => if_neg fun hc => ?_
    rcases RR_near E.N.K1 E.N.good D₂.fam hh.le hv _ hc with h1 | h1
    · exact hR h1
    · rw [MiP.dT_self] at h1; exact absurd h1 (Nat.not_lt_zero _)

end

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 10: the sums of the relevant part; the hole-free interaction in closed form -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open AdS (Rf)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Cd Cp c₁ cb cD Cc Ce cs Cc' c₁' : ℝ} {Rc : ℕ}
variable {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {q : Si (side M h)}

/-- the bounds of the coefficients at one height. -/
def KrP (P : RPar g) (A : RBase) (K : ℝ) (h : ℕ) : Prop := ∀ q : Si (side M h), ∑ x, |P.kR h q x| * Real.exp (A.γ * (dT q x : ℝ)) ≤ K * 25 ^ (g.N - h) ∧ |P.mR h| ≤ K * 25 ^ (g.N - h) ∧ ∀ x, ∑ q, P.kR h q x = P.mR h

theorem kr_pt {i : ℕ} {γ : ℝ} (hkr : ∀ q : Si (side M i), ∑ x, |P.kR i q x| * Real.exp (γ * (dT q x : ℝ)) ≤ K * 25 ^ (g.N - i)) (v q : Si (side M i)) : |P.kR i v q| ≤ K * 25 ^ (g.N - i) * Real.exp (-γ * (dT q v : ℝ)) := by
  have h1 := (Finset.single_le_sum (f := fun x => |P.kR i v x| * Real.exp (γ * (dT v x : ℝ))) (fun x _ => by positivity) (Finset.mem_univ q)).trans (hkr v)
  have h2 : |P.kR i v q| = |P.kR i v q| * Real.exp (γ * (dT v q : ℝ)) * Real.exp (-γ * (dT v q : ℝ)) := by
    rw [mul_assoc, ← Real.exp_add, show γ * (dT v q : ℝ) + -γ * (dT v q : ℝ) = 0 by ring, Real.exp_zero, mul_one]
  rw [h2, MiP.dT_comm q v]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem exp3 {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (d : ℕ) : Real.exp (9 / 10 * γ * ((d : ℝ) + 1)) ≤ 3 * Real.exp (-(γ / 10) * d) * Real.exp (γ * d) := by
  have h2 : Real.exp (9 / 10 * γ) ≤ 3 := (Real.exp_le_exp.2 (by linarith : 9 / 10 * γ ≤ 1)).trans (by have := Real.exp_one_lt_d9; linarith)
  calc Real.exp (9 / 10 * γ * ((d : ℝ) + 1)) = Real.exp (9 / 10 * γ) * (Real.exp (-(γ / 10) * d) * Real.exp (γ * d)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 3 * (Real.exp (-(γ / 10) * d) * Real.exp (γ * d)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- a norm at a site of the cube `v`, seen from the cube `q`. -/
theorem mv (hγ : 0 < A.γ) (hh : h ≤ g.N) {S : Sys (Si (side M g.N))} (hS : SysH g.N h (9 / 10 * A.γ) S) {q v : Si (side M h)} {x : Si (side M g.N)} (hx : prj g.N h x = q) {F : S.Om → ℂ} {B : ℝ} (H : ∀ x', prj g.N h x' = v → S.NB x' F B) {d : ℕ} (hd : dT q v ≤ d) :
    S.NB x F (Real.exp (9 / 10 * A.γ * ((d : ℝ) + 1)) * B) := by
  have e := MiP.prj_lft (M := M) (N := g.N) (i := h) hh v
  exact AdS.nb_mv (m := d) hh (by positivity) hS (by rw [hx, e]; exact hd) (H _ e)

section
variable (E : En P A K cR Cd Cp c₁ cb cD Cc Ce) (Q : Ns P A K cR Cd cb cs Cc' c₁' (9 / 10 * A.γ) h Rc)
include E Q

/-- the relevant part of the sites that are not removed. -/
theorem rel1 (hkr : KrP P A K h) (D : VeP.Dat P A K cR Cc h K₁ J w s r hr Y) {x : Si (side M g.N)} (hx : prj g.N h x = q) :
    (sysJ h s J r hr).NB x (fun ω => ((∑ v ∈ univ \ RR (stK K₁ J (kapO ω)) h, P.kR h q v * P.gx h (Y (ordO ω) (kapO ω)) v : ℝ) : ℂ)) (6 * K * ((Cd * cR) ^ 2 + cR ^ 2)) := by
  have hh := Q.hh
  have hγ := E.N.ok.γ_pos
  have hγ1 : A.γ ≤ 1 := by have := E.N.ok.γ_le; have := E.N.ok.gM_le; linarith
  have hB := Bg_nn (g := g) (Cd := Cd) (cR := cR) (h := h)
  have h1 := Sys.NB.sum (s := sysJ h s J r hr) (q := x) (univ : Finset (Si (side M h))) fun v _ => (mv hγ hh.le D.sys.2 hx (v := v) (fun x' hx' => gx_all E Q D hx') le_rfl).const_mul ((P.kR h q v : ℝ) : ℂ)
  refine (h1.congr fun ω => ?_).mono ?_
  · rw [Complex.ofReal_sum, ← Finset.sum_sdiff (Finset.subset_univ (RR (stK K₁ J (kapO ω)) h))]
    rw [Finset.sum_eq_zero (s := RR (stK K₁ J (kapO ω)) h) fun v hv => by rw [if_pos hv, mul_zero], add_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [if_neg (Finset.mem_sdiff.1 hv).2, Complex.ofReal_mul]
  · calc ∑ v, ‖((P.kR h q v : ℝ) : ℂ)‖ * (Real.exp (9 / 10 * A.γ * ((dT q v : ℝ) + 1)) * (2 * Bg g Cd cR h)) ≤ ∑ v, |P.kR h q v| * Real.exp (A.γ * (dT q v : ℝ)) * (6 * Bg g Cd cR h) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h2 := exp3 hγ hγ1 (dT q v)
          have h3 : Real.exp (-(A.γ / 10) * (dT q v : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ dT q v := Nat.cast_nonneg _; nlinarith)
          have h4 : Real.exp (9 / 10 * A.γ * ((dT q v : ℝ) + 1)) ≤ 3 * Real.exp (A.γ * (dT q v : ℝ)) := h2.trans (by have := Real.exp_pos (A.γ * (dT q v : ℝ)); nlinarith)
          calc _ ≤ |P.kR h q v| * (3 * Real.exp (A.γ * (dT q v : ℝ)) * (2 * Bg g Cd cR h)) := by gcongr
            _ = _ := by ring
      _ = (∑ v, |P.kR h q v| * Real.exp (A.γ * (dT q v : ℝ))) * (6 * Bg g Cd cR h) := by rw [Finset.sum_mul]
      _ ≤ K * 25 ^ (g.N - h) * (6 * Bg g Cd cR h) := mul_le_mul_of_nonneg_right (hkr q).1 (by linarith)
      _ = 6 * K * (Bg g Cd cR h * 25 ^ (g.N - h)) := by ring
      _ = _ := by rw [Bg_25]

/-- the boundary coefficient. -/
theorem rel2 (hkr : KrP P A K h) (D : VeP.Dat P A K cR Cc h K₁ J w s r hr Y) {x : Si (side M g.N)} (hx : prj g.N h x = q) {D₀ : ℕ} (hD₀ : ∀ k, ∀ v ∈ RR (stK K₁ J k) h, D₀ ≤ dT q v) :
    (sysJ h s J r hr).NB x (fun ω => ((∑ v ∈ RR (stK K₁ J (kapO ω)) h, P.kR h v q : ℝ) : ℂ)) (6 * K * 25 ^ (g.N - h) * (Real.exp (-(A.γ / 20) * D₀) * ToP.Ssh (A.γ / 20))) := by
  have hh := Q.hh
  have hγ := E.N.ok.γ_pos
  have hγ1 : A.γ ≤ 1 := by have := E.N.ok.γ_le; have := E.N.ok.gM_le; linarith
  have hK := E.N.K1
  have h1 := Sys.NB.sum (s := sysJ h s J r hr) (q := x) (univ : Finset (Si (side M h))) (F := fun v ω => ((P.kR h v q : ℝ) : ℂ) * (if v ∈ RR (stK K₁ J (kapO ω)) h then (1 : ℂ) else 0))
    (B := fun v => 6 * K * 25 ^ (g.N - h) * Real.exp (-(A.γ / 20) * D₀) * Real.exp (-(A.γ / 20) * (dT q v : ℝ))) fun v _ => ?_
  · refine (h1.congr fun ω => ?_).mono ?_
    · rw [Complex.ofReal_sum]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp
    · rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (ToP.shell MiP.cubesT (by positivity) q) (by positivity)).trans (le_of_eq (by ring))
  · by_cases hv : D₀ ≤ dT q v
    · refine ((mv hγ hh.le D.sys.2 hx (v := v) (fun x' hx' => ind_all E Q D hx') le_rfl).const_mul ((P.kR h v q : ℝ) : ℂ)).mono ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 := exp3 hγ hγ1 (dT q v)
      have h3 := kr_pt (fun q => (hkr q).1) v q
      have h4 : Real.exp (-(A.γ / 10) * (dT q v : ℝ)) ≤ Real.exp (-(A.γ / 20) * D₀) * Real.exp (-(A.γ / 20) * (dT q v : ℝ)) := by
        rw [← Real.exp_add]
        have : (D₀ : ℝ) ≤ dT q v := by exact_mod_cast hv
        exact Real.exp_le_exp.2 (by nlinarith)
      have h5 : Real.exp (-A.γ * (dT q v : ℝ)) * Real.exp (A.γ * (dT q v : ℝ)) = 1 := by rw [← Real.exp_add, show -A.γ * (dT q v : ℝ) + A.γ * (dT q v : ℝ) = 0 by ring, Real.exp_zero]
      calc |P.kR h v q| * (Real.exp (9 / 10 * A.γ * ((dT q v : ℝ) + 1)) * 2) ≤ (K * 25 ^ (g.N - h) * Real.exp (-A.γ * (dT q v : ℝ))) * ((3 * Real.exp (-(A.γ / 10) * (dT q v : ℝ)) * Real.exp (A.γ * (dT q v : ℝ))) * 2) := by gcongr
        _ = 6 * K * 25 ^ (g.N - h) * Real.exp (-(A.γ / 10) * (dT q v : ℝ)) * (Real.exp (-A.γ * (dT q v : ℝ)) * Real.exp (A.γ * (dT q v : ℝ))) := by ring
        _ ≤ 6 * K * 25 ^ (g.N - h) * (Real.exp (-(A.γ / 20) * D₀) * Real.exp (-(A.γ / 20) * (dT q v : ℝ))) := by rw [h5, mul_one]; gcongr
        _ = _ := by ring
    · refine (CoP.nb0 x (by positivity)).congr fun ω => ?_
      rw [if_neg fun hc => hv (hD₀ _ v hc), mul_zero]

/-- **the rearranged part away from the removed set.** -/
theorem rel3 (hkr : KrP P A K h) (D : VeP.Dat P A K cR Cc h K₁ J w s r hr Y) {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} (hF : Rf P.p h (sysJ h s J r hr) (fun ω => F (ordO ω)) cR) (hR : ∀ ω k, P.IsRef h (F ω) (Y ω k) lam q (P.rh h))
    (hfar : ∀ k, ∀ v ∈ RR (stK K₁ J k) h, P.rh h ≤ dT q v) {x : Si (side M g.N)} (hx : prj g.N h x = q) :
    (sysJ h s J r hr).NB x (fun ω => ((∑ v, P.kR h q v * P.gx h (Y (ordO ω) (kapO ω)) (fold (P.rh h / 4) q v) - ∑ v ∈ univ \ RR (stK K₁ J (kapO ω)) h, P.kR h q v * P.gx h (Y (ordO ω) (kapO ω)) v : ℝ) : ℂ))
      (9 * K * ((Cd * cR) ^ 2 + cR ^ 2) * Real.exp (-(A.γ / 40) * P.rh h)) := by
  have hh := Q.hh
  have hγ := E.N.ok.γ_pos
  have hγ1 : A.γ ≤ 1 := by have := E.N.ok.γ_le; have := E.N.ok.gM_le; linarith
  have hB := Bg_nn (g := g) (Cd := Cd) (cR := cR) (h := h)
  have hrh := E.N.rh100 h hh.le
  have hside := (E.N.good.side_le h hh.le).2
  have hfl := foldLaw (side M h) (P.rh h / 4) (by omega) (by omega) q
  have h1 := Sys.NB.sum (s := sysJ h s J r hr) (q := x) (univ : Finset (Si (side M h)))
    (F := fun v ω => ((P.kR h q v : ℝ) : ℂ) * (((P.gx h (Y (ordO ω) (kapO ω)) (fold (P.rh h / 4) q v) : ℝ) : ℂ) - if v ∈ RR (stK K₁ J (kapO ω)) h then 0 else ((P.gx h (Y (ordO ω) (kapO ω)) v : ℝ) : ℂ)))
    (B := fun v => |P.kR h q v| * Real.exp (A.γ * (dT q v : ℝ)) * (9 * Bg g Cd cR h * Real.exp (-(A.γ / 40) * P.rh h))) fun v _ => ?_
  · refine (h1.congr fun ω => ?_).mono ?_
    · rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun v _ => Complex.ofReal_mul _ _
      · rw [← Finset.sum_sdiff (Finset.subset_univ (RR (stK K₁ J (kapO ω)) h)) (f := fun v => ((P.kR h q v : ℝ) : ℂ) * if v ∈ RR (stK K₁ J (kapO ω)) h then 0 else ((P.gx h (Y (ordO ω) (kapO ω)) v : ℝ) : ℂ))]
        rw [Finset.sum_eq_zero (s := RR (stK K₁ J (kapO ω)) h) fun v hv => by rw [if_pos hv, mul_zero], add_zero]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [if_neg (Finset.mem_sdiff.1 hv).2, Complex.ofReal_mul]
    · rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (hkr q).1 (by positivity)).trans (le_of_eq ?_)
      rw [← Bg_25 (g := g) (h := h)]; ring
  · by_cases hv : dT v q ≤ P.rh h / 4
    · refine (CoP.nb0 x (by positivity)).congr fun ω => ?_
      have h2 : v ∉ RR (stK K₁ J (kapO ω)) h := fun hc => by
        have := hfar _ v hc; rw [MiP.dT_comm] at this; omega
      rw [if_neg h2, hfl.2.1 v hv, sub_self, mul_zero]
    · have hb := hfl.1 v
      have h3 := mv hγ hh.le D.sys.2 hx (v := fold (P.rh h / 4) q v) (fun x' hx' => gx_NB E Q D.sys.2 hF (fun ω => hR (ordO ω) (kapO ω)) (v := fold (P.rh h / 4) q v) (by omega) hx') (d := dT q v) (by rw [MiP.dT_comm q, MiP.dT_comm q]; omega)
      have h4 := mv hγ hh.le D.sys.2 hx (v := v) (fun x' hx' => gx_all E Q D hx') le_rfl
      refine ((h3.sub h4).const_mul ((P.kR h q v : ℝ) : ℂ)).mono ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h5 := exp3 hγ hγ1 (dT q v)
      have h6 : Real.exp (-(A.γ / 10) * (dT q v : ℝ)) ≤ Real.exp (-(A.γ / 40) * P.rh h) := by
        have h7 : P.rh h ≤ 4 * dT q v := by rw [MiP.dT_comm q]; omega
        have h8 : (P.rh h : ℝ) ≤ 4 * dT q v := by exact_mod_cast h7
        exact Real.exp_le_exp.2 (by nlinarith)
      calc |P.kR h q v| * (Real.exp (9 / 10 * A.γ * ((dT q v : ℝ) + 1)) * Bg g Cd cR h + Real.exp (9 / 10 * A.γ * ((dT q v : ℝ) + 1)) * (2 * Bg g Cd cR h)) =
            |P.kR h q v| * (Real.exp (9 / 10 * A.γ * ((dT q v : ℝ) + 1)) * (3 * Bg g Cd cR h)) := by ring
        _ ≤ |P.kR h q v| * ((3 * Real.exp (-(A.γ / 40) * P.rh h) * Real.exp (A.γ * (dT q v : ℝ))) * (3 * Bg g Cd cR h)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h5.trans ?_) (by linarith)) (abs_nonneg _)
          have := Real.exp_pos (A.γ * (dT q v : ℝ))
          gcongr
        _ = _ := by ring

/-- **the hole-free interaction**, by the recursion of the flow. -/
theorem wLh_eq {y : Yy (side M h)} (hrg : P.p.Rgl h (P.rh h / 4) (cb / (9 * A.k.Cm)) y q) :
    P.wLh h y q = (FlP.sm h (P.p.WW P.μ₀ (h + 1)) q (P.cLh h y q)).re + ∑ t : Offs, (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h y q)) (pt (n := side M h) q t)).re - P.vS h q -
      ∑ v, P.kR h q v * P.gx h y (fold (P.rh h / 4) q v) + P.mR h * P.gx h y q := by
  have hh := Q.hh
  obtain ⟨t0, t1, t2, t3, t4⟩ := E.N.tau
  have B := E.N.ba hh.le
  have hrh := E.N.rh100 h hh.le
  have hside := (E.N.good.side_le h hh.le).2
  have hfl := foldLaw (side M h) (P.rh h / 4) (by omega) (by omega) q
  have hk := E.N.cbk
  obtain ⟨-, ⟨u1, u2, -⟩, -⟩ := ShQ.famP B t0 (by linarith) (ζ := P.p.fz h (P.rh h / 4) y q) (ζ' := fun x => (starRingEnd ℂ) (P.p.fz h (P.rh h / 4) y q x)) (a := P.p.fa h (P.rh h / 4) y q) hrg.1 (fun x => by rw [RCLike.norm_conj]; exact hrg.1 x) hrg.2
  have hG : P.cLh h y q = ShQ.sv P.p h (P.p.fz h (P.rh h / 4) y q) (fun x => (starRingEnd ℂ) (P.p.fz h (P.rh h / 4) y q x)) (P.p.fa h (P.rh h / 4) y q) := rfl
  have hz : ∀ v, FlP.zz P.p h v (P.cLh h y q) - (P.p.x₀ : ℂ) ^ 2 = ((P.gx h y (fold (P.rh h / 4) q v) : ℝ) : ℂ) := fun v => by
    unfold FlP.zz
    rw [hG, u1, u2, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    unfold Par.fz RPar.gx
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast; ring
  have hqq : fold (P.rh h / 4) q q = q := hfl.2.1 q (by rw [MiP.dT_self]; exact Nat.zero_le _)
  have h1 := FlP.WW_lt P.p P.μ₀ hh q (P.cLh h y q)
  show (P.p.WW P.μ₀ h q (P.cLh h y q)).re = _
  rw [h1, hz q, hqq]
  simp only [hz, Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.re_mul_ofReal]
  have e1 : (P.p.SS h (P.p.WW P.μ₀ (h + 1)) q (P.cLh h y q)).re = ∑ t : Offs, (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h y q)) (pt (n := side M h) q t)).re := by
    unfold Par.SS; rw [Complex.re_sum]
  rw [e1]
  show _ + (_ - P.vS h q) - ∑ v, P.kR h q v * _ + P.mR h * _ = _
  ring

end

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 11: the interactions of the height `h` -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open AdS (Rf rhoC)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Cd Cp c₁ cb cD Cc Ce cs Cc' c₁' Cn Cv : ℝ} {Rc : ℕ}
variable {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {q : Si (side M h)}

/-- what is used of the densities of the step. -/
def DnP (P : RPar g) (A : RBase) (K Cn : ℝ) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) : Prop :=
  ∀ (hr' : 0 ≤ A.γ / 20) (x₁ : Si (side M (h + 1))), (∀ c ∈ J, x₁ ∉ ovW (h + 1) c) → ∀ x, prj g.N (h + 1) x = x₁ →
      (sysJ h s J (A.γ / 20) hr').NB x (fun ω => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w x₁ : ℝ) : ℂ)) Cn ∧
      ((∀ z ∈ RR K₁ h, P.rh h ≤ NewLeanP5.dT (bl (n := side M h) x₁) z) →
        (sysJ h s J (A.γ / 20) hr').NB x (fun ω => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w x₁ -
            (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (Y (ordO ω) (kapO ω)) (bl (n := side M h) x₁))) x₁).re : ℝ) : ℂ)) (Cn * Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h)))

theorem WS_rec (hh : h < g.N) (σ : Fam g) (y : Yy (side M h)) (q : Si (side M h)) :
    (P.Fh h).WS σ y w q = ∑ t : Offs, ((P.Fh (h + 1)).WS σ (P.cS h σ y w 0) w (pt (n := side M h) q t) + P.dnS h (P.Fh (h + 1)) σ y w (pt (n := side M h) q t)) - P.vS h q -
      ∑ x ∈ univ \ RR σ h, P.kR h q x * P.gx h y x + (P.mR h - ∑ r ∈ RR σ h, P.kR h r q) * P.gx h y q := by
  rw [LaP.Fh_step P hh]; rfl

section
variable (E : En P A K cR Cd Cp c₁ cb cD Cc Ce) (Q : Ns P A K cR Cd cb cs Cc' c₁' (9 / 10 * A.γ) h Rc)
include E Q

theorem mkDat (D : At P A K cR h K₁ J w s r hr Y q) (hep : P.p.ek h * (K ^ 2 * P.pk (h + 1)) ≤ 1 / 2000) : VeP.Dat P A K cR Cc h K₁ J w s r hr Y where
  num := ⟨E.N.K1, E.N.good, Q.hh, E.N.rh100 _ Q.hh, E.X.c72, E.X.c7p, E.X.Cc7, E.X.xl (i := 0) (Nat.zero_le _), hep⟩
  cR0 := E.N.cR0
  γ0 := E.N.ok.γ_pos
  γ1 := E.N.ok.γ_le.trans E.N.ok.gM_le
  adN := E.adN
  reg := E.reg
  fam := D.fam
  dis := D.dis
  sys := D.sys
  adm := D.adm

/-- **the bound of the interactions.** -/
theorem WS_bd (hkr : KrP P A K h) (D : At P A K cR h K₁ J w s r hr Y q) (hep : P.p.ek h * (K ^ 2 * P.pk (h + 1)) ≤ 1 / 2000) (hDn : DnP P A K Cn h K₁ J w s Y) (hv : |P.vS h q| ≤ Cv) (ω₀ : s.Om) {x : Si (side M g.N)} (hx : prj g.N h x = q) :
    (sysJ h s J r hr).NB x (fun ω => (((P.Fh h).WS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q : ℝ) : ℂ))
      (375 * (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) + A.CW + Cn) + Cv + K * ((Cd * cR) ^ 2 + cR ^ 2) * (7 + 6 * ToP.Ssh (A.γ / 20))) := by
  have hh := Q.hh
  have hγ := E.N.ok.γ_pos
  have hγ1 : A.γ ≤ 1 := by have := E.N.ok.γ_le; have := E.N.ok.gM_le; linarith
  have hr' : 0 ≤ A.γ / 20 := by positivity
  have DD := mkDat E Q D hep
  have hK := E.N.K1
  obtain ⟨lam, F, hF, hcur, -, hR⟩ := ref_q E Q (hr := hr) D
  have h1 := sum_t hγ hγ1 hh D.sys hx (F := fun t ω => (((P.Fh (h + 1)).WS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) + P.dnS h (P.Fh (h + 1)) (σO K₁ J ω) (yO Y ω) w (pt (n := side M h) q t) : ℝ) : ℂ)) fun t x' hx' => by
    obtain ⟨-, a2, -, a4⟩ := up_all E hh D.hI D.fam D.dis D.sys D.adm ω₀ (live hh D _ (pt_bl q t)) (notW D _ (pt_bl q t)) hx'
    have a5 := nb_rate (hr := hr) hr' D.sys.1 (Φ := fun ω k => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w (pt (n := side M h) q t) : ℝ) : ℂ)) (hDn hr' _ (notW D _ (pt_bl q t)) x' hx').1
    refine ((a2.add a4).add a5).congr fun ω => ?_
    rw [← Complex.ofReal_add, ← Complex.ofReal_add]; congr 1
    show (P.Fh (h + 1)).WS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) + P.dnS h (P.Fh (h + 1)) (σO K₁ J ω) (yO Y ω) w (pt (n := side M h) q t) =
      (P.Fh (h + 1)).WS (σO K₁ J ω) (yN P K₁ w Y ω) w _ - P.wLh (h + 1) (yN P K₁ w Y ω) _ + P.wLh (h + 1) (yN P K₁ w Y ω) _ + P.dnS h (P.Fh (h + 1)) (σO K₁ J ω) (yO Y ω) w _
    ring
  have h2 : (sysJ h s J r hr).NB x (fun _ => ((P.vS h q : ℝ) : ℂ)) Cv := (Sys.NB.const x _).mono (by rw [Complex.norm_real]; exact hv)
  have h3 := rel1 E Q hkr DD hx
  have h4 := rel2 E Q hkr DD hx (D₀ := 0) fun _ _ _ => Nat.zero_le _
  have h5 : (sysJ h s J r hr).NB x (fun _ => ((P.mR h : ℝ) : ℂ)) (K * 25 ^ (g.N - h)) := (Sys.NB.const x _).mono (by rw [Complex.norm_real]; exact (hkr q).2.1)
  have h6 := gx_NB E Q D.sys.2 hF (fun ω => hR (ordO ω) (kapO ω)) (v := q) (by rw [MiP.dT_self]; exact Nat.zero_le _) hx
  refine ((((h1.sub h2).sub h3).add ((h5.sub h4).mul h6)).congr fun ω => ?_).mono (le_of_eq ?_)
  · rw [WS_rec hh]
    push_cast
    rfl
  · have h7 := Bg_25 (g := g) (Cd := Cd) (cR := cR) (h := h)
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    linear_combination (K + 6 * K * ToP.Ssh (A.γ / 20)) * h7

/-- the numbers of the comparison of the interactions. -/
def wC (P : RPar g) (A : RBase) (K Cd Cp Cc' cb cR Cn : ℝ) (h Rc : ℕ) : ℝ :=
  375 * (Cp * A.CW * (Real.exp (-(A.γ / 2) * (P.rh (h + 1) / 8 : ℕ)) + 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb)) + Cp * (375 * A.CW) * Real.exp (-(A.γ / 10) * (P.rh h / 8 : ℕ)) + 375 * (Cn * Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h)) +
    K * ((Cd * cR) ^ 2 + cR ^ 2) * (9 * Real.exp (-(A.γ / 40) * P.rh h) + 6 * (Real.exp (-(A.γ / 20) * P.rh h) * ToP.Ssh (A.γ / 20)))

/-- **the interactions away from the removed set.** -/
theorem WS_c2 (hcs : cD ≤ cs) (hkr : KrP P A K h) (D : At P A K cR h K₁ J w s r hr Y q) (hep : P.p.ek h * (K ^ 2 * P.pk (h + 1)) ≤ 1 / 2000) (hDn : DnP P A K Cn h K₁ J w s Y) (hfar : ∀ z ∈ RR K₁ h, P.rh h ≤ dT q z) (ω₀ : s.Om)
    {x : Si (side M g.N)} (hx : prj g.N h x = q) :
    (sysJ h s J r hr).NB x (fun ω => (((P.Fh h).WS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q - P.wLh h (Y (ordO ω) (kapO ω)) q : ℝ) : ℂ))
      (375 * Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) + wC P A K Cd Cp Cc' cb cR Cn h Rc) := by
  have hh := Q.hh
  have hγ := E.N.ok.γ_pos
  have hγM := E.N.ok.γ_le
  have hgM := E.N.ok.gM_pos
  have hγ1 : A.γ ≤ 1 := by have := E.N.ok.gM_le; linarith
  have hr' : 0 ≤ A.γ / 20 := by positivity
  have DD := mkDat E Q D hep
  have hK := E.N.K1
  have hfar' : ∀ k, ∀ v ∈ RR (stK K₁ J k) h, P.rh h ≤ dT q v := fun k v hv => by
    rcases RR_near E.N.K1 E.N.good D.fam hh.le D.hJ _ hv with h1 | h1
    · exact hfar v h1
    · exact h1.le
  obtain ⟨lam, F, hF, hcur, -, hR⟩ := ref_q E Q (hr := hr) D
  have hW1 := E.X.cW (h + 1) hh
  have hW0 := E.X.cW h hh.le
  -- the 125 interactions
  have h1 := sum_t hγ hγ1 hh D.sys hx (F := fun t ω => (((P.Fh (h + 1)).WS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) - P.wLh (h + 1) (yN P K₁ w Y ω) (pt (n := side M h) q t) : ℝ) : ℂ)) fun t x' hx' =>
    (up_all E hh D.hI D.fam D.dis D.sys D.adm ω₀ (live hh D _ (pt_bl q t)) (notW D _ (pt_bl q t)) hx').2.1
  have h2 := sum_t hγ hγ1 hh D.sys hx (F := fun t ω => (((P.p.WW P.μ₀ (h + 1) (pt (n := side M h) q t) (F (ordO ω)) - P.p.WW P.μ₀ (h + 1) (pt (n := side M h) q t) (P.p.cF (h + 1) (P.rh (h + 1) / 4) (yN P K₁ w Y ω) (pt (n := side M h) q t))).re : ℝ) : ℂ)) fun t x' hx' =>
    TyR.NB_re (cmp_t E Q D hfar hF hcur hR (g₂ := A.γ / 2) (by linarith) (by linarith) (by linarith) (by linarith) hW1.loc t hx')
  -- one height lower
  have hGS := FlP.gs_of hgM Q.C₀.B.GS E.N.good.div E.N.good.x_pos.le hW1.hcD.le hcs hW0.hx
  have hsm := FlP.loc_down hγ.le hγ1 hW1.hcD.le hh hGS hW1.loc
  have h3 := TyR.NB_re ((E.N.val hh.le hγ (by linarith) hsm (CoP.sys_mono D.sys.2 (by linarith)) hF (fun ω => hcur (ordO ω)) (y := yO Y) fun ω => hR (ordO ω) (kapO ω)).2.2 (A.γ / 10) (by linarith) (by linarith) (CoP.sys_mono D.sys.2 (by linarith)) x hx)
  have hrg := E.N.rgl hh.le (CoP.sys_mono D.sys.2 (by linarith)) hF (fun ω => hcur (ordO ω)) (y := yO Y) fun ω => hR (ordO ω) (kapO ω)
  -- the densities
  have h4 := sum_t hγ hγ1 hh D.sys hx (F := fun t ω => ((P.dnS h (P.Fh (h + 1)) (σO K₁ J ω) (yO Y ω) w (pt (n := side M h) q t) - (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (yO Y ω) q)) (pt (n := side M h) q t)).re : ℝ) : ℂ)) fun t x' hx' => by
    have a5 := (hDn hr' _ (notW D _ (pt_bl q t)) x' hx').2 (fun z hz => by
      have := hfar z hz; rwa [pt_bl q t])
    refine (nb_rate (hr := hr) hr' D.sys.1 (Φ := fun ω k => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w (pt (n := side M h) q t) - (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (Y ω k) (bl (n := side M h) (pt (n := side M h) q t)))) (pt (n := side M h) q t)).re : ℝ) : ℂ)) a5).congr fun ω => ?_
    rw [pt_bl q t]; rfl
  -- the relevant part
  have h5 := rel3 E Q hkr DD hF hR hfar' hx
  have h6 := (rel2 E Q hkr DD hx (D₀ := P.rh h) hfar').mul (gx_NB E Q D.sys.2 hF (fun ω => hR (ordO ω) (kapO ω)) (v := q) (by rw [MiP.dT_self]; exact Nat.zero_le _) hx)
  refine (((((h1.sub h2).add h3).add h4).add h5).sub h6).congr (fun ω => ?_) |>.mono (le_of_eq ?_)
  · have e1 : P.wLh h (Y (ordO ω) (kapO ω)) q = _ := wLh_eq E Q (hrg ω)
    have e2 : ∀ t : Offs, (P.p.WW P.μ₀ (h + 1) (pt (n := side M h) q t) (F (ordO ω)) - P.p.WW P.μ₀ (h + 1) (pt (n := side M h) q t) (P.p.cF (h + 1) (P.rh (h + 1) / 4) (yN P K₁ w Y ω) (pt (n := side M h) q t))).re =
        (P.p.WW P.μ₀ (h + 1) (pt (n := side M h) q t) (F (ordO ω))).re - P.wLh (h + 1) (yN P K₁ w Y ω) (pt (n := side M h) q t) := fun t => Complex.sub_re _ _
    have e3 : (FlP.sm h (P.p.WW P.μ₀ (h + 1)) q (F (ordO ω)) - FlP.sm h (P.p.WW P.μ₀ (h + 1)) q (P.p.cF h (P.rh h / 4) (yO Y ω) q)).re =
        ∑ t : Offs, (P.p.WW P.μ₀ (h + 1) (pt (n := side M h) q t) (F (ordO ω))).re - (FlP.sm h (P.p.WW P.μ₀ (h + 1)) q (P.cLh h (yO Y ω) q)).re := by
      rw [Complex.sub_re]
      refine congrArg₂ (· - ·) ?_ rfl
      unfold FlP.sm
      rw [Complex.re_sum]
    have key : (P.Fh h).WS (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q - P.wLh h (Y (ordO ω) (kapO ω)) q =
        ∑ t : Offs, ((P.Fh (h + 1)).WS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) - P.wLh (h + 1) (yN P K₁ w Y ω) (pt (n := side M h) q t)) -
          ∑ t : Offs, (P.p.WW P.μ₀ (h + 1) (pt (n := side M h) q t) (F (ordO ω)) - P.p.WW P.μ₀ (h + 1) (pt (n := side M h) q t) (P.p.cF (h + 1) (P.rh (h + 1) / 4) (yN P K₁ w Y ω) (pt (n := side M h) q t))).re +
          (FlP.sm h (P.p.WW P.μ₀ (h + 1)) q (F (ordO ω)) - FlP.sm h (P.p.WW P.μ₀ (h + 1)) q (P.p.cF h (P.rh h / 4) (yO Y ω) q)).re +
          ∑ t : Offs, (P.dnS h (P.Fh (h + 1)) (σO K₁ J ω) (yO Y ω) w (pt (n := side M h) q t) - (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (yO Y ω) q)) (pt (n := side M h) q t)).re) +
          (∑ v, P.kR h q v * P.gx h (Y (ordO ω) (kapO ω)) (fold (P.rh h / 4) q v) - ∑ v ∈ univ \ RR (stK K₁ J (kapO ω)) h, P.kR h q v * P.gx h (Y (ordO ω) (kapO ω)) v) -
          (∑ v ∈ RR (stK K₁ J (kapO ω)) h, P.kR h v q) * P.gx h (Y (ordO ω) (kapO ω)) q := by
      rw [WS_rec hh, e1, e3]
      simp only [e2]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      show ∑ t : Offs, (P.Fh (h + 1)).WS (σO K₁ J ω) (yN P K₁ w Y ω) w (pt (n := side M h) q t) + ∑ t : Offs, P.dnS h (P.Fh (h + 1)) (σO K₁ J ω) (yO Y ω) w (pt (n := side M h) q t) - P.vS h q -
        ∑ x ∈ univ \ RR (stK K₁ J (kapO ω)) h, P.kR h q x * P.gx h (Y (ordO ω) (kapO ω)) x + (P.mR h - ∑ r ∈ RR (stK K₁ J (kapO ω)) h, P.kR h r q) * P.gx h (Y (ordO ω) (kapO ω)) q -
        ((FlP.sm h (P.p.WW P.μ₀ (h + 1)) q (P.cLh h (yO Y ω) q)).re + ∑ t : Offs, (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (yO Y ω) q)) (pt (n := side M h) q t)).re - P.vS h q -
          ∑ v, P.kR h q v * P.gx h (Y (ordO ω) (kapO ω)) (fold (P.rh h / 4) q v) + P.mR h * P.gx h (Y (ordO ω) (kapO ω)) q) = _
      ring
    refine (congrArg (fun r : ℝ => (r : ℂ)) key).trans ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  · have h7 := Bg_25 (g := g) (Cd := Cd) (cR := cR) (h := h)
    unfold wC
    linear_combination (6 * K * (Real.exp (-(A.γ / 20) * P.rh h) * ToP.Ssh (A.γ / 20))) * h7

end

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 12: the densities at the vacuum -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open TyR (Loc_mono Good_mono L_small sharp_win)

/-- **the vacuum value of the densities of a step** is bounded by a constant that is chosen before `K`. -/
theorem vs_ex [LamR] (δ Mc gM : ℝ) (k : MinC) (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (hF1 : MinF1 δ Mc gM k) (hF3 : MinF3 δ Mc gM k) (hHol : MinHol δ Mc k) : ∃ g₁ : ℝ, 0 < g₁ ∧
    ∀ A : RBase, A.OK → A.δ = δ → A.Mc = Mc → A.gM = gM → A.k = k → A.γ ≤ g₁ → ∃ Cv K₀ : ℝ, 1 ≤ Cv ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ (cR : ℝ) (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η₀ → ∀ h, h < g.N → ∀ q : Si (side M h), |P.vS h q| ≤ Cv := by
  obtain ⟨g₁, hg₁, hg₁64, hS⟩ := stepOne osgood δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  refine ⟨g₁, hg₁, fun A hA e1 e2 e3 e4 hγ₁ => ?_⟩
  have hγ := hA.γ_pos
  have hγM : A.γ ≤ gM := by linarith
  have hγ1 : A.γ ≤ 1 := hγM.trans hgM1
  obtain ⟨cs, hcs, hcs2, hS⟩ := hS A.γ hγ hγ₁
  set cD : ℝ := min A.cD cs with hcD
  have hcD0 : 0 < cD := lt_min hA.cD_pos hcs
  have hcD1 : cD ≤ A.cD := min_le_left _ _
  have hcD2 : cD ≤ k.c₂ := (min_le_right _ _).trans hcs2
  obtain ⟨ε₁, Pm, Cs, hε₁, hPm, hCs, hS⟩ := hS cD hcD0 (min_le_right _ _)
  have hCW := hA.CW_le
  refine ⟨Cs, max 1 Pm, hCs, le_max_left _ _, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hKP : Pm ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := by linarith
  set η₀ : ℝ := min (min 1 cD) (ε₁ / (K ^ 6 + A.CW * K ^ 2)) with hη₀
  have hη0 : 0 < η₀ := lt_min (lt_min one_pos hcD0) (by positivity)
  have hη1 : η₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηc : η₀ ≤ cD := (min_le_left _ _).trans (min_le_right _ _)
  have hηe : (K ^ 6 + A.CW * K ^ 2) * η₀ ≤ ε₁ := by
    have : η₀ ≤ ε₁ / (K ^ 6 + A.CW * K ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨η₀, hη0, fun cR M κ _ g P hP h hh q => ?_⟩
  have hP1 := Good_mono hη0 hη1 hP
  have hL1 : 1 ≤ P.LL (h + 1) := GeP.LL_ge hP1 hh
  have q1 : P.p.δ = δ := hP.hδ.trans e1
  have q2 : P.p.Mc = Mc := hP.hMc.trans e2
  have q3 : P.p.c₀ = k.c₀ := by rw [hP.hc₀, e4]
  have q4 : 2 * k.M₁ ∣ M := by rw [← e4]; exact hP.div
  have hxh : ∀ i, P.p.x₀ * 5 ^ (g.N - i) ≤ cD := fun i =>
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le).trans hP.x_le).trans hηc
  have heh : P.p.eh (h + 1) = P.p.ek h := rfl
  have hL := fun m hm => L_small hη1 hη0 hP (i := h + 1) hh (m := m) hm
  have hP1e : P.P1 h = K ^ 2 * P.LL (h + 1) ^ 8 := hP.P1_eq h
  have hpk1 : 1 ≤ P.LL (h + 1) ^ 8 := one_le_pow₀ hL1
  have hKP1 : K ≤ P.P1 h := by rw [hP1e]; nlinarith [mul_le_mul hK1 hK1 zero_le_one hK0.le, mul_le_mul_of_nonneg_left hpk1 (sq_nonneg K)]
  have hOK : P.p.StepOK δ Mc k cD h (P.P1 h) := ⟨q1, q2, q3, hP.e_pos, hP.x_pos.le, hxh h, q4, sharp_win hP1 h (by linarith)⟩
  have hsm : (P.P1 h ^ 3 + A.CW * P.P1 h) * P.p.ek h ≤ ε₁ := by
    refine le_trans ?_ hηe
    rw [hP1e]
    have h24 := hL 24 (by norm_num)
    have h8 := hL 8 (by norm_num)
    rw [heh] at h24 h8
    calc _ = K ^ 6 * (P.LL (h + 1) ^ 24 * P.p.ek h) + A.CW * K ^ 2 * (P.LL (h + 1) ^ 8 * P.p.ek h) := by ring
      _ ≤ K ^ 6 * η₀ + A.CW * K ^ 2 * η₀ := by gcongr
      _ = _ := by ring
  have hW := Loc_mono (hP.flow (h + 1) hh).1 hcD1
  have hSS := (hS M g.N h hh P.p (P.P1 h) hOK (hKP.trans hKP1)).1 (P.p.WW P.μ₀ (h + 1)) A.CW (by linarith) hsm hW
  have h1 := hSS.bd (SysPt _) (MiP.sysPt_H hγ.le) (fun _ => P.p.vac) (fun _ => FlP.vac_crit P.p hh.le) (FlP.vac_fbd P.p hP.x_pos.le (hxh h) _) (MiP.lft hh.le q)
  have h2 := h1.norm_le fun i => i.elim
  rw [MiP.prj_lft] at h2
  exact (Complex.abs_re_le_norm _).trans h2

/-- the parameters of `Ctx` with a smaller domain. -/
theorem ctx_mono [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR cD Cc Ce cD' : ℝ} (H : LaP.Ctx P A K cR cD Cc Ce) (h0 : 0 < cD') (h1 : cD' ≤ cD) (h2 : 2 * P.c₇ ≤ IrP.tt A.k cD') (h3 : ∀ i, i ≤ g.N → P.p.x₀ * 5 ^ (g.N - i) ≤ cD') : LaP.Ctx P A K cR cD' Cc Ce where
  K1 := H.K1
  ok := H.ok
  good := H.good
  cR_pos := H.cR_pos
  c7 := h2
  c7' := H.c7'
  Cc7 := H.Cc7
  cen := H.cen
  cE := fun l hl => { H.cE l hl with hcD := h0, hcD2 := h1.trans (H.cE l hl).hcD2, hx := h3 l hl, loc := Loc_mono (H.cE l hl).loc h1 }
  cW := fun l hl => { H.cW l hl with hcD := h0, hcD2 := h1.trans (H.cW l hl).hcD2, hx := h3 l hl, loc := Loc_mono (H.cW l hl).loc h1 }

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 13: numbers -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open AdS (rhoC)

theorem log5 : 8 / 5 ≤ Real.log 5 ∧ Real.log 5 ≤ 2 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp (8 / 5) ^ 5 ≤ 5 ^ 5 := by
      rw [← Real.exp_nat_mul]
      have h2 : Real.exp (((5 : ℕ) : ℝ) * (8 / 5)) = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 8).trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith

theorem exp_fl {a R : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) {m : ℕ} (hR : R ≤ m) : Real.exp (-a * (m / 8 : ℕ)) ≤ 2 * Real.exp (-(a / 8) * R) := by
  have h1 : (m : ℝ) ≤ 8 * (m / 8 : ℕ) + 7 := by
    have : m ≤ 8 * (m / 8) + 7 := by omega
    exact_mod_cast this
  have h2 : Real.exp (7 / 16) ≤ 2 := by
    have h3 := Real.exp_bound' (x := 7 / 16) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    refine h3.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left hR ha, mul_le_mul_of_nonneg_left h1 ha]

/-- small numbers win against the exponent of the claim. -/
theorem sm {γ K L η C : ℝ} (hγ : 0 < γ) (hK : 1 ≤ K) (hη : 0 < η) (hL : 1 / η ≤ L) (hC : 0 ≤ C) (h : C * (134 * η / γ) ≤ 1 / 4) : C * Real.exp (-(γ / 80) * (K * L)) ≤ 1 / 4 * Real.exp (-(γ / 200) * (K * L)) := by
  have hL0 : 0 < 1 / η := by positivity
  have hL1 : 0 < L := hL0.trans_le hL
  have h1 : 1 / η ≤ K * L := hL.trans (le_mul_of_one_le_left hL1.le hK)
  have h2 : Real.exp (-(3 / 400 * γ) * (K * L)) ≤ 134 * η / γ := by
    have h3 : 0 < 3 / 400 * γ * (K * L) := by positivity
    have h4 := Real.add_one_le_exp (3 / 400 * γ * (K * L))
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    have h5 : (134 * η / γ)⁻¹ = γ / 134 * (1 / η) := by field_simp
    rw [h5]
    have h6 : γ / 134 * (1 / η) ≤ 3 / 400 * γ * (K * L) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 / 400 * γ)
      have h7 : 0 ≤ γ * (1 / η) := by positivity
      nlinarith
    linarith
  have h3 : Real.exp (-(γ / 80) * (K * L)) = Real.exp (-(3 / 400 * γ) * (K * L)) * Real.exp (-(γ / 200) * (K * L)) := by rw [← Real.exp_add]; congr 1; ring
  rw [h3, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h2 hC).trans h) (Real.exp_pos _).le

/-- the factor of one step. -/
theorem e1_le {γ K L L' : ℝ} (hγ : 0 < γ) (hK : 2000 ≤ γ * K) (hL : L + 4 / 5 ≤ L') : 375 * Real.exp (-(γ / 200) * (K * L')) ≤ 1 / 4 * Real.exp (-(γ / 200) * (K * L)) := by
  have hK0 : 0 < K := by by_contra hc; nlinarith [not_lt.1 hc]
  have h1 : Real.exp (-(8 : ℝ)) ≤ 1 / 1500 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 8)
  have h2 : Real.exp (-(γ / 200) * (K * L')) ≤ Real.exp (-(8 : ℝ)) * Real.exp (-(γ / 200) * (K * L)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ γ / 200 * K)
    nlinarith
  have h4 := Real.exp_pos (-(γ / 200) * (K * L))
  nlinarith

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {Cd Cp cb Ce Cc' Cn W η : ℝ} {Rc : ℕ}

/-- the numbers of one step. -/
structure Nb (P : RPar g) (A : RBase) (K cR Cd cb Cc' W η : ℝ) (h Rc : ℕ) : Prop where
  ok : A.OK
  K1 : 1 ≤ K
  γK : 2000 ≤ A.γ * K
  η0 : 0 < η
  η1 : η ≤ 1
  Lη : 1 / η ≤ P.LL h
  Ls : P.LL (h + 1) = P.LL h + Real.log 5 / 2
  r0 : K * P.LL h ≤ P.rh h
  r1 : K * P.LL h ≤ P.rh (h + 1)
  e_pos : 0 < P.p.e₀
  eke : P.p.ek h = Real.exp (-P.LL (h + 1))
  hh : h < g.N
  cb0 : 0 < cb
  W0 : 0 ≤ W
  ρ0 : 0 ≤ rhoC A.k A.gM Cd Cc' cR Rc
  ρW : rhoC A.k A.gM Cd Cc' cR Rc ≤ 10 * W * Real.exp (-(A.gM / 40) * P.rh (h + 1))

variable (N : Nb P A K cR Cd cb Cc' W η h Rc)
include N

theorem Nb.L1 : 1 ≤ P.LL h := le_trans (by rw [le_div_iff₀ N.η0]; linarith [N.η1]) N.Lη

theorem Nb.ex : Real.exp (-(8 / 5 * A.γ) * (K * P.LL h)) ≤ Real.exp (-(A.γ / 80) * (K * P.LL h)) := by
  have hγ := N.ok.γ_pos
  have h1 : 0 ≤ K * P.LL h := mul_nonneg (by linarith [N.K1]) (by linarith [N.L1])
  exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hγ.le h1])

theorem Nb.rho : rhoC A.k A.gM Cd Cc' cR Rc ≤ 10 * W * Real.exp (-(8 / 5 * A.γ) * (K * P.LL h)) := by
  refine N.ρW.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith [N.W0]))
  have hγ := N.ok.γ_pos
  have hγM := N.ok.γ_le
  have h1 : 0 ≤ K * P.LL h := mul_nonneg (by linarith [N.K1]) (by linarith [N.L1])
  have h2 : 8 / 5 * A.γ * (K * P.LL h) ≤ A.gM / 40 * P.rh (h + 1) := mul_le_mul (by linarith) N.r1 h1 (by linarith [N.ok.gM_pos])
  linarith

/-- the comparison of the interactions is small. -/
theorem Nb.wC_le (hCp : 1 ≤ Cp) (hCn : 1 ≤ Cn) (h1 : (375 * (Cp * A.CW * (2 + 1000 * W / cb)) + Cp * (375 * A.CW) * 2 + K * ((Cd * cR) ^ 2 + cR ^ 2) * (9 + 6 * ToP.Ssh (A.γ / 20))) * (134 * η / A.γ) ≤ 1 / 4) (h2 : 3000 * Cn * η ≤ 1) :
    wC P A K Cd Cp Cc' cb cR Cn h Rc ≤ 1 / 2 * Real.exp (-(A.γ / 200) * (K * P.LL h)) := by
  have hγ := N.ok.γ_pos
  have hγM := N.ok.γ_le
  have hgM1 := N.ok.gM_le
  have hCW := N.ok.CW_le
  have hK := N.K1
  have hL := N.L1
  have hcb := N.cb0
  have hW := N.W0
  have hS := ToP.Ssh_nonneg (A.γ / 20)
  have hu : 0 ≤ K * P.LL h := mul_nonneg (by linarith) (by linarith)
  have hu' := mul_nonneg hγ.le hu
  have a1 : Real.exp (-(A.γ / 2) * (P.rh (h + 1) / 8 : ℕ)) ≤ 2 * Real.exp (-(A.γ / 80) * (K * P.LL h)) :=
    (exp_fl (by linarith) (by linarith) N.r1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by norm_num))
  have a2 : Real.exp (-(A.γ / 10) * (P.rh h / 8 : ℕ)) ≤ 2 * Real.exp (-(A.γ / 80) * (K * P.LL h)) :=
    (exp_fl (by linarith) (by linarith) N.r0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by norm_num))
  have a3 : Real.exp (-(A.γ / 40) * P.rh h) ≤ Real.exp (-(A.γ / 80) * (K * P.LL h)) := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left N.r0 hγ.le])
  have a4 : Real.exp (-(A.γ / 20) * P.rh h) ≤ Real.exp (-(A.γ / 80) * (K * P.LL h)) := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left N.r0 hγ.le])
  have a5 : 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb ≤ 1000 * W / cb * Real.exp (-(A.γ / 80) * (K * P.LL h)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hcb]
    have := N.rho.trans (mul_le_mul_of_nonneg_left N.ex (by linarith))
    linarith
  have a6 : Real.sqrt (P.p.ek h) ≤ 2 * η := by
    rw [N.eke, ← Real.exp_half, neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by have := N.η0; positivity)]
    have b1 := Real.add_one_le_exp (P.LL (h + 1) / 2)
    have b2 : (2 * η)⁻¹ = 1 / 2 * (1 / η) := by have := N.η0; field_simp
    rw [b2]
    have b3 := N.Lη; have b4 := N.Ls; have b5 := log5.1
    linarith
  have a7 : Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) ≤ Real.exp (-(A.γ / 200) * (K * P.LL h)) := Real.exp_le_exp.2 (by
    have b4 := N.Ls; have b5 := log5.1
    have : K * P.LL h ≤ K * P.LL (h + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith)
  have hE := Real.exp_pos (-(A.γ / 200) * (K * P.LL h))
  set e := Real.exp (-(A.γ / 80) * (K * P.LL h)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hs := sm hγ hK N.η0 N.Lη (by positivity) h1
  rw [← he] at hs
  have hX : 0 ≤ K * ((Cd * cR) ^ 2 + cR ^ 2) := by positivity
  have b1 : 375 * (Cp * A.CW * (Real.exp (-(A.γ / 2) * (P.rh (h + 1) / 8 : ℕ)) + 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb)) ≤ 375 * (Cp * A.CW * (2 + 1000 * W / cb)) * e := by
    have := mul_le_mul_of_nonneg_left (add_le_add a1 a5) (by positivity : 0 ≤ 375 * (Cp * A.CW))
    calc _ = 375 * (Cp * A.CW) * (Real.exp (-(A.γ / 2) * (P.rh (h + 1) / 8 : ℕ)) + 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have b2 : Cp * (375 * A.CW) * Real.exp (-(A.γ / 10) * (P.rh h / 8 : ℕ)) ≤ Cp * (375 * A.CW) * 2 * e := (mul_le_mul_of_nonneg_left a2 (by positivity)).trans (le_of_eq (by ring))
  have b3 : K * ((Cd * cR) ^ 2 + cR ^ 2) * (9 * Real.exp (-(A.γ / 40) * P.rh h) + 6 * (Real.exp (-(A.γ / 20) * P.rh h) * ToP.Ssh (A.γ / 20))) ≤ K * ((Cd * cR) ^ 2 + cR ^ 2) * (9 + 6 * ToP.Ssh (A.γ / 20)) * e := by
    rw [mul_assoc (K * ((Cd * cR) ^ 2 + cR ^ 2))]
    refine mul_le_mul_of_nonneg_left ?_ hX
    have := mul_le_mul_of_nonneg_right a4 hS
    linarith
  have b4 : 375 * (Cn * Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h)) ≤ 1 / 4 * Real.exp (-(A.γ / 200) * (K * P.LL h)) := by
    calc _ ≤ 375 * (Cn * Real.exp (-(A.γ / 200) * (K * P.LL h)) * (2 * η)) := by gcongr
      _ = 750 * Cn * η * Real.exp (-(A.γ / 200) * (K * P.LL h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE.le
  unfold wC
  linarith

/-- the unit of the energies. -/
theorem Nb.unit : (1 / 5 : ℝ) ^ (g.N - (h + 1)) / P.p.e₀ ^ 2 = 5 * Real.exp (2 * P.LL h) ∧ (P.p.e₀ ^ 2)⁻¹ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) = 5 * Real.exp (2 * P.LL h) ∧ (1 / 5 : ℝ) ^ (g.N - h) / P.p.e₀ ^ 2 ≤ 5 * Real.exp (2 * P.LL h) ∧
    5 * Real.exp (2 * P.LL h) ≤ Real.exp (A.γ / 10 * (K * P.LL h)) := by
  have he := N.e_pos
  have h1 : P.p.ek h ^ 2 = P.p.e₀ ^ 2 * 5 ^ (g.N - (h + 1)) := by
    unfold Par.ek; rw [mul_pow, ← pow_mul, mul_comm (g.N - (h + 1)) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have h5 : (0 : ℝ) < 5 ^ (g.N - (h + 1)) := by positivity
  have h2 : (1 / 5 : ℝ) ^ (g.N - (h + 1)) / P.p.e₀ ^ 2 = (P.p.ek h ^ 2)⁻¹ := by
    rw [h1, one_div, inv_pow]; field_simp
  have hl5 : Real.exp (Real.log 5) = 5 := Real.exp_log (by norm_num)
  have h3 : (P.p.ek h ^ 2)⁻¹ = 5 * Real.exp (2 * P.LL h) := by
    rw [N.eke, ← Real.exp_nat_mul, ← Real.exp_neg, N.Ls]
    have : -(((2 : ℕ) : ℝ) * -(P.LL h + Real.log 5 / 2)) = Real.log 5 + 2 * P.LL h := by push_cast; ring
    rw [this, Real.exp_add, hl5]
  have h4 := h2.trans h3
  refine ⟨h4, ?_, ?_, ?_⟩
  · exact (div_eq_inv_mul _ _).symm.trans h4
  · rw [← h4]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  · have h6 : 5 * Real.exp (2 * P.LL h) = Real.exp (Real.log 5 + 2 * P.LL h) := by rw [Real.exp_add, hl5]
    rw [h6]
    refine Real.exp_le_exp.2 ?_
    have h7 := log5.2; have h8 := N.L1
    have h9 := mul_le_mul_of_nonneg_right N.γK (by linarith : 0 ≤ P.LL h)
    nlinarith

/-- the comparison of the energies is small. -/
theorem Nb.eC_le (hCp : 1 ≤ Cp) (hCe : 1 ≤ Ce) (h1 : (375 * (Cp * Ce * (2 + 1000 * W / cb)) + 10 ^ 14 * W + Cp * Ce * 2) * (134 * η / A.γ) ≤ 1 / 4) : eC P A Cd Cp Cc' cb cR Ce h Rc ≤ 1 / 4 * Real.exp (-(A.γ / 200) * (K * P.LL h)) := by
  have hγ := N.ok.γ_pos
  have hγM := N.ok.γ_le
  have hgM1 := N.ok.gM_le
  have hgM := N.ok.gM_pos
  have hK := N.K1
  have hL := N.L1
  have hcb := N.cb0
  have hW := N.W0
  have hu : 0 ≤ K * P.LL h := mul_nonneg (by linarith) (by linarith)
  have hu' := mul_nonneg hγ.le hu
  have hgu : 64 * (A.γ * (K * P.LL h)) ≤ A.gM * (K * P.LL h) := by have := mul_le_mul_of_nonneg_right hγM hu; linarith
  obtain ⟨u1, u2, u3, u4⟩ := N.unit
  set f := Real.exp (-(8 / 5 * A.γ) * (K * P.LL h)) with hf
  have hf0 : 0 < f := Real.exp_pos _
  have a1 : Real.exp (-(A.gM / 2) * (P.rh (h + 1) / 8 : ℕ)) ≤ 2 * f := (exp_fl (by linarith) (by linarith) N.r1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by norm_num))
  have a2 : Real.exp (-(A.gM / 2) * (P.rh h / 8 : ℕ)) ≤ 2 * f := (exp_fl (by linarith) (by linarith) N.r0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by norm_num))
  have a3 := N.rho
  rw [← hf] at a3
  have a5 : 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb ≤ 1000 * W / cb * f := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hcb]; linarith
  set U := 5 * Real.exp (2 * P.LL h) with hU
  have hU0 : 0 < U := by positivity
  have a6 : U * f ≤ Real.exp (-(A.γ / 80) * (K * P.LL h)) := by
    refine (mul_le_mul_of_nonneg_right u4 hf0.le).trans ?_
    rw [hf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hs := sm hγ hK N.η0 N.Lη (by positivity) h1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left a6 (by positivity)).trans hs)
  unfold eC
  have b1 : 375 * (Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - (h + 1))) * (Real.exp (-(A.gM / 2) * (P.rh (h + 1) / 8 : ℕ)) + 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb) / P.p.e₀ ^ 2) ≤ 375 * (Cp * Ce * (2 + 1000 * W / cb)) * (U * f) := by
    calc _ = 375 * (Cp * Ce) * ((1 / 5 : ℝ) ^ (g.N - (h + 1)) / P.p.e₀ ^ 2) * (Real.exp (-(A.gM / 2) * (P.rh (h + 1) / 8 : ℕ)) + 100 * rhoC A.k A.gM Cd Cc' cR Rc / cb) := by ring
      _ ≤ 375 * (Cp * Ce) * U * (2 * f + 1000 * W / cb * f) := by rw [u1]; gcongr
      _ = _ := by ring
  have b2 : (P.p.e₀ ^ 2)⁻¹ * (10 ^ 13 * rhoC A.k A.gM Cd Cc' cR Rc * (1 / 5 : ℝ) ^ (g.N - (h + 1))) ≤ 10 ^ 14 * W * (U * f) := by
    calc _ = 10 ^ 13 * rhoC A.k A.gM Cd Cc' cR Rc * ((P.p.e₀ ^ 2)⁻¹ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) := by ring
      _ ≤ 10 ^ 13 * (10 * W * f) * U := by rw [u2]; gcongr
      _ = _ := by ring
  have b3 : Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - h)) * Real.exp (-(A.gM / 2) * (P.rh h / 8 : ℕ)) / P.p.e₀ ^ 2 ≤ Cp * Ce * 2 * (U * f) := by
    calc _ = Cp * Ce * ((1 / 5 : ℝ) ^ (g.N - h) / P.p.e₀ ^ 2) * Real.exp (-(A.gM / 2) * (P.rh h / 8 : ℕ)) := by ring
      _ ≤ Cp * Ce * U * (2 * f) := by gcongr
      _ = _ := by ring
  linarith

/-- the bound of the energies. -/
theorem Nb.mS_le (hCe : 1 ≤ Ce) (h1 : 5 * (375 * (1 + Ce) + 10 ^ 12) * η ≤ 1) :
    375 * (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) + Ce * (1 / 5 : ℝ) ^ (g.N - (h + 1)) / P.p.e₀ ^ 2) + (P.p.e₀ ^ 2)⁻¹ * (10 ^ 12 * (1 / 5 : ℝ) ^ (g.N - (h + 1))) ≤ Real.exp (3 * P.LL h) := by
  have hγ := N.ok.γ_pos
  have hK := N.K1
  have hL := N.L1
  obtain ⟨u1, u2, -, -⟩ := N.unit
  have h2 : Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) ≤ 5 * Real.exp (2 * P.LL h) := by
    have b1 : Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have b4 := N.Ls; have b5 := log5.1
      have : 0 ≤ K * P.LL (h + 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith)
    have b2 : 1 ≤ Real.exp (2 * P.LL h) := Real.one_le_exp (by linarith)
    linarith
  have h3 : 5 * (375 * (1 + Ce) + 10 ^ 12) ≤ Real.exp (P.LL h) := by
    have b1 := Real.add_one_le_exp (P.LL h)
    have b2 : 5 * (375 * (1 + Ce) + 10 ^ 12) ≤ 1 / η := by rw [le_div_iff₀ N.η0]; exact h1
    linarith [N.Lη]
  have h4 : Real.exp (3 * P.LL h) = Real.exp (P.LL h) * Real.exp (2 * P.LL h) := by rw [← Real.exp_add]; congr 1; ring
  rw [h4]
  calc _ = 375 * (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) + Ce * ((1 / 5 : ℝ) ^ (g.N - (h + 1)) / P.p.e₀ ^ 2)) + 10 ^ 12 * ((P.p.e₀ ^ 2)⁻¹ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) := by ring
    _ ≤ 375 * (5 * Real.exp (2 * P.LL h) + Ce * (5 * Real.exp (2 * P.LL h))) + 10 ^ 12 * (5 * Real.exp (2 * P.LL h)) := by rw [u1, u2]; gcongr
    _ = 5 * (375 * (1 + Ce) + 10 ^ 12) * Real.exp (2 * P.LL h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

end

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 14: the claim at one height; the facts of good parameters -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C1P

noncomputable section

open NewLeanP5 (cd dT)
open AdS (Rf rhoC)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {Cd Cp c₁ cb cD Cc Ce cs Cc' c₁' Cn Cv W η : ℝ} {Rc : ℕ}

theorem nb_empty {S : Sys (Si (side M g.N))} (hS : ¬ Nonempty S.Om) (x : Si (side M g.N)) (F : S.Om → ℂ) {B : ℝ} (hB : 0 ≤ B) : S.NB x F B := (CoP.nb0 x hB).congr fun ω => (hS ⟨ω⟩).elim

/-- **(C1), (C2) at the height `h`.** -/
theorem ind_c1 (E : En P A K cR Cd Cp c₁ cb cD Cc Ce) (Q : Ns P A K cR Cd cb cs Cc' c₁' (9 / 10 * A.γ) h Rc) (N : Nb P A K cR Cd cb Cc' W η h Rc) (hcs : cD ≤ cs) (hkr : KrP P A K h) (hep : P.p.ek h * (K ^ 2 * P.pk (h + 1)) ≤ 1 / 2000)
    {ρ : ℝ} (hρ : 0 < ρ) (hτ1 : ShQ.tau6 A.k A.gM Cd Cc' cR ρ Rc ≤ 1) (hL : K ^ 2 * P.pk (h + 1) / 8 ≤ 2 * ρ / P.p.ek h) (hI : P.RegInd A K cR (h + 1))
    (hDn : ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)), IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → DnP P A K Cn h K₁ J w s Y)
    (hv : ∀ q, |P.vS h q| ≤ Cv) (hCp : 1 ≤ Cp) (hCe : 1 ≤ Ce) (hCn : 1 ≤ Cn) (n1 : 375 * (1 + A.CW + Cn) + Cv + K * ((Cd * cR) ^ 2 + cR ^ 2) * (7 + 6 * ToP.Ssh (A.γ / 20)) ≤ K)
    (n2 : 5 * (375 * (1 + Ce) + 10 ^ 12) * η ≤ 1) (n3 : (375 * (Cp * Ce * (2 + 1000 * W / cb)) + 10 ^ 14 * W + Cp * Ce * 2) * (134 * η / A.γ) ≤ 1 / 4)
    (n4 : (375 * (Cp * A.CW * (2 + 1000 * W / cb)) + Cp * (375 * A.CW) * 2 + K * ((Cd * cR) ^ 2 + cR ^ 2) * (9 + 6 * ToP.Ssh (A.γ / 20))) * (134 * η / A.γ) ≤ 1 / 4) (n5 : 3000 * Cn * η ≤ 1) : P.IndC1 A K cR h := by
  intro K₁ J w s r hr Y hF hdis hs hY q hqR hqJ hb x hx
  have hγ := N.ok.γ_pos
  have hK := N.K1
  by_cases hne : Nonempty s.Om
  swap
  · have hS : ¬ Nonempty (sysJ h s J r hr).Om := fun ⟨ω⟩ => hne ⟨ordO ω⟩
    exact ⟨nb_empty hS x _ (by linarith), nb_empty hS x _ (Real.exp_pos _).le, fun _ => ⟨nb_empty hS x _ (Real.exp_pos _).le, nb_empty hS x _ (Real.exp_pos _).le⟩⟩
  obtain ⟨ω₀⟩ := hne
  have D : At P A K cR h K₁ J w s r hr Y q := ⟨hI, hF, hdis, hs, hY, hqR, hqJ, hb⟩
  have hD := hDn K₁ J w s r hr Y hF hdis hs hY
  have hE1 : Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have b4 := N.Ls; have b5 := log5.1; have b6 := N.L1
    have : 0 ≤ K * P.LL (h + 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith)
  have hE2 := e1_le (K := K) (L := P.LL h) (L' := P.LL (h + 1)) hγ N.γK (by have := N.Ls; have := log5.1; linarith)
  have hE3 := Real.exp_pos (-(A.γ / 200) * (K * P.LL h))
  refine ⟨(WS_bd E Q hkr D hep hD (hv q) ω₀ hx).mono (by linarith), (mS_bd E Q D ω₀ hρ hτ1 hL hx).mono (N.mS_le hCe n2), fun hfar => ⟨?_, ?_⟩⟩
  · refine (mS_c2 E Q D hfar ω₀ hρ hτ1 hx).mono ?_
    have := N.eC_le (Cp := Cp) hCp hCe n3
    linarith
  · refine (WS_c2 E Q hcs hkr D hep hD hfar ω₀ hx).mono ?_
    have := N.wC_le (Cp := Cp) hCp hCn n4 n5
    linarith

/-! ## good parameters -/

theorem LL_next (hP : P.Good A K cR 1) {i : ℕ} (hi : i < g.N) : P.LL (i + 1) = P.LL i + Real.log 5 / 2 := by
  rw [GeP.LL_eq hP i, GeP.LL_eq hP (i + 1), Real.log_sqrt (by norm_num), show g.N - i = (g.N - (i + 1)) + 1 by omega]
  push_cast; ring

theorem rh_lo (hP : P.Good A K cR 1) (hK : 0 ≤ K) (hN : 1 ≤ g.N) {i : ℕ} (hi : i ≤ g.N) : K * P.LL i ≤ P.rh i := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [hP.rh_zero.1]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hK) (hP.rh_low 1 le_rfl hN)
    have := LL_next hP (i := 0) (by omega); have := log5.1
    linarith
  · exact hP.rh_low i h0 hi

theorem rh_hi (hP : P.Good A K cR 1) (hK : 0 ≤ K) (hN : 1 ≤ g.N) {i : ℕ} (hi : i ≤ g.N) : (P.rh i : ℝ) ≤ 4 * K * P.LL i := by
  have hL := GeP.LL_ge hP hi
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [hP.rh_zero.1]
    refine (hP.rh_up 1 le_rfl hN).trans ?_
    have h1 := LL_next hP (i := 0) (by omega); have h2 := log5.2
    have h3 : P.LL (0 + 1) ≤ 2 * P.LL 0 := by rw [h1]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * K)
    show 2 * K * P.LL (0 + 1) ≤ _
    linarith
  · refine (hP.rh_up i h0 hi).trans ?_
    have : 0 ≤ K * P.LL i := mul_nonneg hK (by linarith)
    linarith

/-- the curvature numbers are small at every height. -/
theorem om_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hPη : P.Good A K cR η) (hK : 1 ≤ K) (hN : 1 ≤ g.N) {i : ℕ} (hi : i ≤ g.N) : 0 ≤ P.Omg K i ∧ P.rh i / 2 * P.Omg K i ≤ 8 * K ^ 8 * η := by
  have hP := TyR.Good_mono hη0 hη1 hPη
  have hL := GeP.LL_ge hP hi
  have he : 0 < P.p.eh i := by unfold Par.eh; have := hP.e_pos; positivity
  have h1 := rh_hi hP (by linarith) hN hi
  have h2 := TyR.L_small hη1 hη0 hPη hi (m := 10) (by norm_num)
  have hr : (0 : ℝ) ≤ P.rh i := Nat.cast_nonneg _
  have hp : P.pk i = P.LL i ^ 8 := rfl
  have hL0 : 0 ≤ P.LL i := by linarith
  refine ⟨by unfold RPar.Omg; rw [hp]; positivity, ?_⟩
  unfold RPar.Omg
  rw [hp]
  have h3 : (P.rh i : ℝ) * P.rh i ≤ (4 * K * P.LL i) * (4 * K * P.LL i) := mul_le_mul h1 h1 hr (by positivity)
  calc (P.rh i : ℝ) / 2 * (K ^ 6 * P.rh i * P.p.eh i * P.LL i ^ 8) = K ^ 6 * P.p.eh i * P.LL i ^ 8 / 2 * (P.rh i * P.rh i) := by ring
    _ ≤ K ^ 6 * P.p.eh i * P.LL i ^ 8 / 2 * ((4 * K * P.LL i) * (4 * K * P.LL i)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 8 * K ^ 8 * (P.LL i ^ 10 * P.p.eh i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem tau6_mono {k : MinC} {gM Cd Cc c c' ρ : ℝ} {Rc : ℕ} (hCd : 0 ≤ Cd) (hCc : 0 ≤ Cc) (h : c ≤ c') : ShQ.tau6 k gM Cd Cc c ρ Rc ≤ ShQ.tau6 k gM Cd Cc c' ρ Rc := by
  have := k.Cm_le
  unfold ShQ.tau6 rhoC
  gcongr

/-- **the facts of one step from good parameters.** -/
theorem env (hA : A.OK) {B : ShQ.Cs} {V : ShQ.Cv} {m τ₁ ρv : ℝ} (C : ShQ.Cls A.δ A.Mc B V m τ₁ ρv) (e3 : A.gM = B.gM) (e4 : A.k = B.k) (hcm : CmpG A.δ A.Mc A.gM A.k Cp c₁) (hCp : 1 ≤ Cp) (hc₁ : c₁ ≤ A.k.c₂) {cD₀ : ℝ}
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hPη : P.Good A K cR η) {η' : ℝ} (F : ShQ.Fl P B V A K cR η' h) (X : LaP.Ctx P A K cR cD₀ Cc Ce) (ad : VeP.AdN P A K cR) (sh : VeP.ShP P A K cR) (rg : VeP.RegP P)
    (hcD0 : 0 < cD) (hcD1 : cD ≤ cD₀) (hcb0 : 0 < cb) (hcb1 : Cp * cb ≤ c₁) (hcb2 : Cp * cb ≤ cD) (hK : 100 ≤ K) (hγK : 2000 ≤ A.γ * K) (r1 : 18 * A.k.Cm * (B.Cd * cR) ≤ cb) (r2 : 18000 * A.k.Cm * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) ≤ cb) (r3 : 2 * (K * cR) * A.k.Cm ≤ cD)
    (t1 : η ≤ cb) (t2 : η ≤ cD) (t3 : 72 * A.k.Cm * K ^ 8 * η ≤ cb) :
    En P A K cR B.Cd Cp c₁ cb cD Cc Ce ∧ Ns P A K cR B.Cd cb B.cs B.Cc B.c₁ (9 / 10 * A.γ) h (ShQ.Rcc P h) ∧ Nb P A K cR B.Cd cb B.Cc (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) η h (ShQ.Rcc P h) := by
  have hP := TyR.Good_mono hη0 hη1 hPη
  have hh := F.al.hh
  have hN : 1 ≤ g.N := by omega
  have hK1 : 1 ≤ K := by linarith
  have hCm := A.k.Cm_le
  have hCd := C.Cd1
  have hCc := C.Cc1
  have hcR := F.cR0
  have hγ := hA.γ_pos
  have hγM := hA.γ_le
  have hxh : ∀ i, P.p.x₀ * 5 ^ (g.N - i) ≤ η := fun i => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le).trans hPη.x_le
  have hO := fun i (hi : i ≤ g.N) => om_le hη0 hη1 hPη hK1 hN hi
  have hrh : ∀ i, i ≤ g.N → 100 ≤ P.rh i := fun i hi => by
    have h1 := rh_lo hP (by linarith) hN hi
    have h2 := GeP.LL_ge hP hi
    have h3 : (100 : ℝ) ≤ P.rh i := by nlinarith
    exact_mod_cast h3
  have hO0 : ∀ i, 0 ≤ P.Omg K i := fun i => by
    have : 0 ≤ P.p.eh i := by unfold Par.eh; have := hP.e_pos; positivity
    have := TyR.pk_nn (P := P) i
    unfold RPar.Omg; positivity
  have C₀ : AdS.Cm8 P.p A.k A.gM B.cs B.Cd B.Cc B.c₁ (9 / 10 * A.γ) h (P.s h) (ShQ.Rcc P h) cR := by rw [e3, e4]; exact F.al.C₀
  have C' : AdS.C7 P.p A.k B.cs B.Cd (P.s h) cR P.c₇ (P.Omg K h) := by rw [e4]; exact F.al.C'
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ShQ.rads F.al
  have hρ0 := AdS.rho_nn C₀
  have hW0 : 0 ≤ B.Cc * (A.k.Cm * (9 * B.Cd * cR)) := by positivity
  have hρW := ShQ.rho_le (P := P) (h := h) (k := A.k) (gM := A.gM) (Cd := B.Cd) (Cc := B.Cc) (c := cR) hA.gM_pos hA.gM_le hW0 q3
  have hρ1 : rhoC A.k A.gM B.Cd B.Cc cR (ShQ.Rcc P h) ≤ 10 * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) := by
    refine hρW.trans (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 ?_))
    have : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
    nlinarith [hA.gM_pos]
  have hcR1 : cR ≤ B.Cd * cR := le_mul_of_one_le_left hcR.le hCd
  have p1 : B.Cd * cR ≤ cb / (18 * A.k.Cm) := by rw [le_div_iff₀ (by positivity)]; linarith
  have p2 : 100 * rhoC A.k A.gM B.Cd B.Cc cR (ShQ.Rcc P h) ≤ cb / (18 * A.k.Cm) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hρ1 (by positivity : 0 ≤ 100 * (18 * A.k.Cm))
    linarith
  have p3 : cb / (18 * A.k.Cm) + cb / (18 * A.k.Cm) = cb / (9 * A.k.Cm) := by field_simp; norm_num
  have p4 : cb / (18 * A.k.Cm) ≤ cb := div_le_self hcb0.le (by linarith)
  have p5 : 0 ≤ cb / (18 * A.k.Cm) := by positivity
  refine ⟨⟨⟨hK1, hA, hP, hcR, ?_, hCd, hCp, hc₁, ?_, hcb0, hcb1, hcb2, hcD1.trans (X.cE g.N le_rfl).hcD2, fun i _ => (hxh i).trans t1, ?_, hO0, fun i hi => ?_, hrh⟩, ctx_mono X hcD0 hcD1 ?_ fun i _ => (hxh i).trans t2, ad, sh, rg⟩, ⟨hh, C₀, C', ?_, ?_, p2.trans p4, q4, q2⟩, ?_⟩
  · rw [hP.hδ, hP.hMc, e3, e4]; exact C.hd
  · rw [hP.hδ, hP.hMc]; exact hcm
  · have : 0 ≤ A.k.Cm * (B.Cd * cR) := by positivity
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hO i hi).2 (by positivity : 0 ≤ 9 * A.k.Cm)
    linarith
  · unfold IrP.tt
    rw [hP.c₇_eq, le_div_iff₀ (by positivity)]; exact r3
  · linarith
  · have h1 := F.O3
    rw [← e3, ← e4] at h1
    have h2 : 0 ≤ P.p.ek h * ShQ.TT0 P K h := mul_nonneg (OnS.ek_pos P.p h hP.e_pos).le F.al.T0.le
    have h3 : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
    have h4 : P.rh (h + 1) / 2 * (P.Omg K h + 4 * (100 * rhoC A.k A.gM B.Cd B.Cc cR (ShQ.Rcc P h))) ≤ (P.rh (h + 1) : ℝ) * (P.Omg K h + 4 * (100 * rhoC A.k A.gM B.Cd B.Cc cR (ShQ.Rcc P h) + 11 / 10 * (6 * (P.p.ek h * ShQ.TT0 P K h)))) := by
      refine mul_le_mul (by linarith) (by linarith) (by have := hO0 h; positivity) h3
    linarith
  · exact ⟨hA, hK1, hγK, hη0, hη1, hPη.L_large h hh.le, LL_next hP hh, rh_lo hP (by linarith) hN hh.le, (rh_lo hP (by linarith) hN hh.le).trans (by exact_mod_cast hP.rh_mono h), hP.e_pos, TyR.eh_exp hP (h + 1), hh, hcb0, hW0, hρ0, hρW⟩

end

end
end C1P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 15: the constants, `StepC1` -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 (cd dT)

namespace C1P
/-- what is used of the lemmas without densities, for given parameters. -/
def Bas [LamR] (A : RBase) (K cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) : Prop := VeP.AdN P A K cR ∧ VeP.RegP P ∧ VeP.ShP P A K cR ∧ ∀ h, h < g.N → KrP P A K h

theorem bas [LamR] : RLem fun A K cR => fun {_ _} _ {_} P => Bas A K cR P :=
  VeP.rlem_and admStepN (VeP.rlem_and regLaw (VeP.rlem_and shiftBd krSum))

/-- a small number for one condition. -/
theorem one_ex {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : ∃ ζ : ℝ, 0 < ζ ∧ ∀ x, 0 ≤ x → x ≤ ζ → a * x ≤ b := by
  refine ⟨b / (a + 1), by positivity, fun x h0 hx => ?_⟩
  rw [le_div_iff₀ (by linarith)] at hx
  linarith

/-- the size of the references. -/
theorem cr_ex {Cd Cc Cm cb cD K S : ℝ} (hCd : 1 ≤ Cd) (hCc : 1 ≤ Cc) (hCm : 1 ≤ Cm) (hcb : 0 < cb) (hcD : 0 < cD) (hK : 1 ≤ K) (hS : 0 ≤ S) : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ ∀ cR : ℝ, 0 < cR → cR ≤ ζ →
    18 * Cm * (Cd * cR) ≤ cb ∧ 18000 * Cm * (Cc * (Cm * (9 * Cd * cR))) ≤ cb ∧ 2 * (K * cR) * Cm ≤ cD ∧ K * ((Cd * cR) ^ 2 + cR ^ 2) * (7 + 6 * S) ≤ 1 := by
  obtain ⟨z1, a1, b1⟩ := one_ex (a := 18 * Cm * Cd) (by positivity) hcb
  obtain ⟨z2, a2, b2⟩ := one_ex (a := 18000 * Cm * (Cc * (Cm * (9 * Cd)))) (by positivity) hcb
  obtain ⟨z3, a3, b3⟩ := one_ex (a := 2 * K * Cm) (by positivity) hcD
  obtain ⟨z4, a4, b4⟩ := one_ex (a := K * (Cd ^ 2 + 1) * (7 + 6 * S)) (by positivity) one_pos
  refine ⟨min (min z1 z2) (min z3 (min z4 1)), lt_min (lt_min a1 a2) (lt_min a3 (lt_min a4 one_pos)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), fun x h0 h => ?_⟩
  have c1 := b1 x h0.le (h.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have c2 := b2 x h0.le (h.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have c3 := b3 x h0.le (h.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c4 := b4 x h0.le (h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have c5 : x ≤ 1 := h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨by linarith, le_trans (le_of_eq (by ring)) c2, by linarith, ?_⟩
  have u1 : x ^ 2 ≤ x := by nlinarith
  have u2 : (Cd * x) ^ 2 + x ^ 2 ≤ (Cd ^ 2 + 1) * x := by have := mul_le_mul_of_nonneg_left u1 (by positivity : 0 ≤ Cd ^ 2 + 1); nlinarith
  refine le_trans ?_ c4
  calc _ ≤ K * ((Cd ^ 2 + 1) * x) * (7 + 6 * S) := by gcongr
    _ = _ := by ring

/-- the last small number. -/
theorem eta_ex {γ K cb cD Cm c5 c6 c7 c8 : ℝ} (hγ : 0 < γ) (hK : 1 ≤ K) (hcb : 0 < cb) (hcD : 0 < cD) (hCm : 1 ≤ Cm) (h5 : 0 ≤ c5) (h6 : 0 ≤ c6) (h7 : 0 ≤ c7) (h8 : 0 ≤ c8) : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η ≤ ξ →
    η ≤ cb ∧ η ≤ cD ∧ 72 * Cm * K ^ 8 * η ≤ cb ∧ K ^ 2 * η ≤ 1 / 2000 ∧ c5 * η ≤ 1 ∧ c6 * (134 * η / γ) ≤ 1 / 4 ∧ c7 * (134 * η / γ) ≤ 1 / 4 ∧ c8 * η ≤ 1 := by
  obtain ⟨z3, a3, b3⟩ := one_ex (a := 72 * Cm * K ^ 8) (by positivity) hcb
  obtain ⟨z4, a4, b4⟩ := one_ex (a := K ^ 2) (b := 1 / 2000) (by positivity) (by norm_num)
  obtain ⟨z5, a5, b5⟩ := one_ex h5 one_pos
  obtain ⟨z6, a6, b6⟩ := one_ex (a := c6 * (134 / γ)) (b := 1 / 4) (by positivity) (by norm_num)
  obtain ⟨z7, a7, b7⟩ := one_ex (a := c7 * (134 / γ)) (b := 1 / 4) (by positivity) (by norm_num)
  obtain ⟨z8, a8, b8⟩ := one_ex h8 one_pos
  refine ⟨min (min (min cb cD) (min z3 z4)) (min (min z5 z6) (min (min z7 z8) 1)), lt_min (lt_min (lt_min hcb hcD) (lt_min a3 a4)) (lt_min (lt_min a5 a6) (lt_min (lt_min a7 a8) one_pos)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), fun η h0 h => ?_⟩
  have l := h.trans (min_le_left _ _)
  have r := h.trans (min_le_right _ _)
  have ll := l.trans (min_le_left _ _)
  have lr := l.trans (min_le_right _ _)
  have rl := r.trans (min_le_left _ _)
  have rr := (r.trans (min_le_right _ _)).trans (min_le_left _ _)
  exact ⟨ll.trans (min_le_left _ _), ll.trans (min_le_right _ _), b3 η h0.le (lr.trans (min_le_left _ _)), b4 η h0.le (lr.trans (min_le_right _ _)), b5 η h0.le (rl.trans (min_le_left _ _)), (le_of_eq (by ring)).trans (b6 η h0.le (rl.trans (min_le_right _ _))),
    (le_of_eq (by ring)).trans (b7 η h0.le (rr.trans (min_le_left _ _))), b8 η h0.le (rr.trans (min_le_right _ _))⟩

/-- the assembly at fixed parameters. -/
theorem fin [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} (hA : A.OK) {B : ShQ.Cs} {V : ShQ.Cv} {m τ₁ ρv Cp c₁ cb cD cD₀ Cc Ce Cn Cv η η' : ℝ} (C : ShQ.Cls A.δ A.Mc B V m τ₁ ρv) (e3 : A.gM = B.gM) (e4 : A.k = B.k)
    (hcm : CmpG A.δ A.Mc A.gM A.k Cp c₁) (hCp : 1 ≤ Cp) (hc₁ : c₁ ≤ A.k.c₂) (hη0 : 0 < η) (hη1 : η ≤ 1) (hPη : P.Good A K cR η) (hBas : Bas A K cR P) (hF : ∀ h, h < g.N → ShQ.Fl P B V A K cR η' h) (X : LaP.Ctx P A K cR cD₀ Cc Ce)
    (hDn : ∀ h, h < g.N → P.RegInd A K cR (h + 1) → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)), IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → DnP P A K Cn h K₁ J w s Y)
    (hv : ∀ h, h < g.N → ∀ q : Si (side M h), |P.vS h q| ≤ Cv) (hcD0 : 0 < cD) (hcD1 : cD ≤ cD₀) (hcD2 : cD ≤ B.cs) (hcb0 : 0 < cb) (hcb1 : Cp * cb ≤ c₁) (hcb2 : Cp * cb ≤ cD) (hCe : 1 ≤ Ce) (hCn : 1 ≤ Cn)
    (k1 : 100 ≤ K) (k2 : 2000 ≤ A.γ * K) (k3 : 375 * (1 + A.CW + Cn) + Cv + 1 ≤ K)
    (q : 18 * A.k.Cm * (B.Cd * cR) ≤ cb ∧ 18000 * A.k.Cm * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) ≤ cb ∧ 2 * (K * cR) * A.k.Cm ≤ cD ∧ K * ((B.Cd * cR) ^ 2 + cR ^ 2) * (7 + 6 * ToP.Ssh (A.γ / 20)) ≤ 1)
    (w : η ≤ cb ∧ η ≤ cD ∧ 72 * A.k.Cm * K ^ 8 * η ≤ cb ∧ K ^ 2 * η ≤ 1 / 2000 ∧ 5 * (375 * (1 + Ce) + 10 ^ 12) * η ≤ 1 ∧
      (375 * (Cp * Ce * (2 + 1000 * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) / cb)) + 10 ^ 14 * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) + Cp * Ce * 2) * (134 * η / A.γ) ≤ 1 / 4 ∧
      (375 * (Cp * A.CW * (2 + 1000 * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) / cb)) + Cp * (375 * A.CW) * 2 + K * ((B.Cd * cR) ^ 2 + cR ^ 2) * (9 + 6 * ToP.Ssh (A.γ / 20))) * (134 * η / A.γ) ≤ 1 / 4 ∧ 3000 * Cn * η ≤ 1) :
    ∀ h, h < g.N → P.RegInd A K cR (h + 1) → P.IndC1 A K cR h := by
  intro h hh hI
  obtain ⟨q1, q2, q3, q4⟩ := q
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := w
  obtain ⟨ad, rg, sh, kr⟩ := hBas
  have F := hF h hh
  obtain ⟨E, Q, N⟩ := env (Cp := Cp) (c₁ := c₁) (cb := cb) (cD := cD) hA C e3 e4 hcm hCp hc₁ hη0 hη1 hPη F X ad sh rg hcD0 hcD1 hcb0 hcb1 hcb2 k1 k2 q1 q2 q3 w1 w2 w3
  have hls := TyR.L_small hη1 hη0 hPη (i := h + 1) hh (m := 8) (by norm_num)
  have hCd := C.Cd1
  have hCc := C.Cc1
  refine ind_c1 E Q N hcD2 (kr h hh) ?_ (ρ := B.ρ) C.ρ0 ?_ ?_ hI (hDn h hh hI) (hv h hh) hCp hCe hCn (by linarith) w5 w6 w7 w8
  · have : P.pk (h + 1) * P.p.ek h ≤ η := hls
    calc P.p.ek h * (K ^ 2 * P.pk (h + 1)) = K ^ 2 * (P.pk (h + 1) * P.p.ek h) := by ring
      _ ≤ K ^ 2 * η := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ _ := w4
  · have h9 := F.al.τ1
    rw [e3, e4]
    exact (tau6_mono (by linarith) (by linarith) F.al.cRN).trans h9
  · have h9 := F.h8
    have h8 := F.kp
    have h7 : 2 * B.ρ / P.p.ek h = 2 * (B.ρ / P.p.ek h) := by ring
    rw [h7]
    linarith

end C1P

open C1P

/-- **L9, L10.** The bounds of the functions with regions go from the height `h+1` to the height `h`. -/
theorem stepC1 [LamR] (hD : DensReg) : StepC1 := by
  intro δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, HD⟩ := hD δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨_, _, _, _, _, _, _, γ₁, a6, HB⟩ := bas δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨g₁, a7, HV⟩ := vs_ex δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨B, V, m, τ₁, ρv, hBk, hBg, C⟩ := ShQ.cls δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨Cp, c₁, hCp, hc1, hc₁, hcm⟩ := cmpG hδ hMc hg hg1 F1
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, min γ₀ (min γ₁ g₁), lt_min a5 (lt_min a6 a7), fun A hA e1 e2 e3 e4 hγ' κ₁ ε hκ hε => ?_⟩
  obtain ⟨Cn, K₁, hCn, b1, HD1⟩ := HD A hA e1 e2 e3 e4 (hγ'.trans (min_le_left _ _)) κ₁ ε hκ hε
  obtain ⟨_, K₂, _, b2, HB1⟩ := HB A hA e1 e2 e3 e4 (hγ'.trans ((min_le_right _ _).trans (min_le_left _ _))) κ₁ ε hκ hε
  obtain ⟨Cv, K₃, hCv, b3, HV1⟩ := HV A hA e1 e2 e3 e4 (hγ'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear HD HB HV hD
  have e3' : A.gM = B.gM := e3.trans hBg.symm
  have e4' : A.k = B.k := e4.trans hBk.symm
  subst e1 e2 e3 e4
  obtain ⟨K₄, b4, HF1⟩ := ShQ.fls C A hA rfl rfl e3' e4'
  obtain ⟨cD₀, Cc, Ce, cR₁, η₁, x1, x2, hCe, x4, x5, x6, HX⟩ := LaP.ctx_ex A hA hδ hMc
  have hγ := hA.γ_pos
  have hCW := hA.CW_le
  have hCp0 : 0 < Cp := by linarith
  -- the domain and the size of the data
  have hcD0 : 0 < min cD₀ B.cs := lt_min x1 C.cs0
  have hcb0 : 0 < min c₁ (min cD₀ B.cs) / Cp := div_pos (lt_min hc1 hcD0) hCp0
  have hcbC : Cp * (min c₁ (min cD₀ B.cs) / Cp) = min c₁ (min cD₀ B.cs) := by field_simp
  refine ⟨Cn, max (max (max K₁ K₂) (max K₃ K₄)) (max (max 100 (2000 / A.γ)) (375 * (1 + A.CW + Cn) + Cv + 1)), hCn, b1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun K hK => ?_⟩
  have k0 := (le_max_left _ _).trans hK
  have k5 := (le_max_right _ _).trans hK
  have k6 : 100 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans k5
  have k7 : 2000 ≤ A.γ * K := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans k5
    rw [div_le_iff₀ hγ] at this; linarith
  have k8 : 375 * (1 + A.CW + Cn) + Cv + 1 ≤ K := (le_max_right _ _).trans k5
  have hK0 : 0 < K := by linarith
  obtain ⟨r₁, c1, HD2⟩ := HD1 K (((le_max_left _ _).trans (le_max_left _ _)).trans k0)
  obtain ⟨r₂, c2, HB2⟩ := HB1 K (((le_max_right _ _).trans (le_max_left _ _)).trans k0)
  obtain ⟨ηv, c3, HV2⟩ := HV1 K (((le_max_left _ _).trans (le_max_right _ _)).trans k0)
  obtain ⟨r₄, c4, HF2⟩ := HF1 K (((le_max_right _ _).trans (le_max_right _ _)).trans k0)
  clear HD1 HB1 HV1 HF1
  obtain ⟨ζ, z0, z1, hz⟩ := cr_ex (K := K) C.Cd1 C.Cc1 A.k.Cm_le hcb0 hcD0 (by linarith) (ToP.Ssh_nonneg (A.γ / 20))
  refine ⟨min (min r₁ r₂) (min r₄ (min (cR₁ / K) ζ)), lt_min (lt_min c1 c2) (lt_min c4 (lt_min (by positivity) z0)), fun cR h0 h1 => ?_⟩
  have y0 := h1.trans (min_le_right _ _)
  have hq := hz cR h0 ((y0.trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨η₂, d1, HD3⟩ := HD2 cR h0 (h1.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨η₃, d2, HB3⟩ := HB2 cR h0 (h1.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨η₄, d4, -, HF3⟩ := HF2 cR h0 (y0.trans (min_le_left _ _)) 1 one_pos
  have y5 : cR ≤ cR₁ / K := (y0.trans (min_le_right _ _)).trans (min_le_left _ _)
  clear HD2 HB2 HF2
  have hCd := C.Cd1
  have hCc := C.Cc1
  have hCm := A.k.Cm_le
  have hW0 : 0 ≤ B.Cc * (A.k.Cm * (9 * B.Cd * cR)) := by positivity
  have hS := ToP.Ssh_nonneg (A.γ / 20)
  obtain ⟨ξ, v0, v1, hv⟩ := eta_ex (K := K) (c5 := 5 * (375 * (1 + Ce) + 10 ^ 12)) (c6 := 375 * (Cp * Ce * (2 + 1000 * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) / (min c₁ (min cD₀ B.cs) / Cp))) + 10 ^ 14 * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) + Cp * Ce * 2)
    (c7 := 375 * (Cp * A.CW * (2 + 1000 * (B.Cc * (A.k.Cm * (9 * B.Cd * cR))) / (min c₁ (min cD₀ B.cs) / Cp))) + Cp * (375 * A.CW) * 2 + K * ((B.Cd * cR) ^ 2 + cR ^ 2) * (9 + 6 * ToP.Ssh (A.γ / 20))) (c8 := 3000 * Cn) hγ (by linarith) hcb0 hcD0 hCm
    (by positivity) (by positivity) (by positivity) (by positivity)
  have hη0 : 0 < min (min (min η₂ η₃) (min η₄ ηv)) (min η₁ ξ) := lt_min (lt_min (lt_min d1 d2) (lt_min d4 c3)) (lt_min x5 v0)
  have o0 := min_le_left (min (min η₂ η₃) (min η₄ ηv)) (min η₁ ξ)
  have o2 := min_le_right (min (min η₂ η₃) (min η₄ ηv)) (min η₁ ξ)
  refine ⟨min (min (min η₂ η₃) (min η₄ ηv)) (min η₁ ξ), hη0, fun M κ _ g P hPη => ?_⟩
  generalize min (min (min η₂ η₃) (min η₄ ηv)) (min η₁ ξ) = η at hη0 hPη o0 o2
  have o6 : η ≤ ξ := o2.trans (min_le_right _ _)
  refine fin hA C e3' e4' hcm hCp hc₁ hη0 (o6.trans v1) hPη (HB3 M κ g P (TyR.Good_mono hη0 (o0.trans ((min_le_left _ _).trans (min_le_right _ _))) hPη))
    (HF3 M κ g P (TyR.Good_mono hη0 (o0.trans ((min_le_right _ _).trans (min_le_left _ _))) hPη)) (HX K k6 cR h0 y5 η hη0 (o2.trans (min_le_left _ _)) M κ g P hPη)
    (fun h hh hI K₁ J w s r hr Y a b c d => (HD3 M κ g P (TyR.Good_mono hη0 (o0.trans ((min_le_left _ _).trans (min_le_left _ _))) hPη) h hh hI K₁ J w s r hr Y a b c d).2)
    (HV2 cR M κ g P (TyR.Good_mono hη0 (o0.trans ((min_le_right _ _).trans (min_le_right _ _))) hPη)) hcD0 (min_le_left _ _) (min_le_right _ _) hcb0 (hcbC.le.trans (min_le_left _ _)) (hcbC.le.trans (min_le_right _ _)) hCe hCn k6 k7 k8 hq (hv η hη0 o6)

end

end PaperLean

#print axioms PaperLean.stepC1

