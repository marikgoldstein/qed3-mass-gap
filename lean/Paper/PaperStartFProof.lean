import PaperExpG
import PaperStepC3Proof
import PaperCutWinProof
import PaperGoodProof
import PaperFlowProof

/-!
# L14, the start: the configurations of the labels of the unit lattice are admissible at the height 0

`startF : StartF` (Paper/PaperExpG.lean), no hypotheses. Helpers in `PaperLean.StF`:

1. `okw_sub` : the conditions of the held data pass to subfamilies.
2. `ref_fam` : the critical configurations of a family of displaced vacuum data (`MinF3` from the vacuum; the curvature at every parameter by uniqueness, `MinF1`).
3. `lamz`, `dz`, `tz` : the gauge function `0` or `π` in which the scalars are positive, the scalar data minus the vacuum, the angles; `tz_le` : the angles from the covariant difference; `ref_lab` : the reference of a family of labels on a ball; `cur_top` : the case of one lattice only (`g.N = 0`).
4. `Sn` : the numbers; `dev_le`, `ang_le` : the data in a ball without deep sites.
5. `core` : the reference for one state of the regions.
6. `adm_pt`, `adm_sw` : the two parts of the claim; `zst` : the labels of a state.
7. `sm_of` : the numbers from good parameters.
-/

/-! # Part 1: the conditions of the held data pass to subfamilies -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace StF

noncomputable section

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM cs : ℝ}

/-- near a held site of the subfamily the held sites of the family are those of the subfamily. -/
theorem ho_near {σ τ : Fam g} (hσ : IsFam g σ) (hτ : τ ⊆ σ) {h : ℕ} (hh : h < g.N) {x x' : Si (side M (h + 1))} (hx : x ∈ HO τ h) (hd : dT x x' ≤ g.r) {c : Str g.p} (hc : c ∈ σ) (hx' : x' ∈ HO {c} h) : c ∈ τ := by
  rw [GeP.HO_union (SbP.isFam_sub hσ hτ) hh, Finset.mem_biUnion] at hx
  obtain ⟨c', hc', hx⟩ := hx
  by_contra hn
  have h1 := GeP.far_comp hσ hh (hτ hc') hc (fun e => hn (e ▸ hc')) hx hx'
  have h2 : g.r ≤ 5 ^ (h + 1) * g.r := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem lay_HO (G : AdS.Gd P k gM cs) (σ : Fam g) {h j : ℕ} (hh : h < g.N) (hj : j ≤ 10) {x : Si (side M (h + 1))} (hx : x ∈ layA σ h j) : x ∈ HO σ h := by
  by_contra hn
  have h1 := GeP.far_lay (G.pav h hh) hn (by omega) hx
  rw [MiP.dT_self] at h1
  exact absurd h1 (Nat.not_lt_zero _)

theorem dps_RR (G : AdS.Gd P k gM cs) (σ : Fam g) {h : ℕ} (hh : h < g.N) {x : Si (side M h)} (hx : x ∈ deepS σ h) : x ∈ RR σ h := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  rw [GeP.RR_image σ hh]
  exact Finset.mem_image_of_mem _ (lay_HO G σ hh (by norm_num) hz)

theorem dpS_eq (σ : Fam g) {h : ℕ} (hh : h < g.N) : dpS σ h = deepS σ h := by
  cases h with
  | zero => exact if_pos hh
  | succ h => exact if_pos hh

theorem dps_own (G : AdS.Gd P k gM cs) {σ τ : Fam g} (hσ : IsFam g σ) (hF : IsFam g τ) {h : ℕ} (h1 : h + 1 < g.N) {x : Si (side M (h + 1))} (H : ∀ c ∈ σ, x ∈ HO {c} h → c ∈ τ) (hx : x ∈ dpS σ (h + 1)) : x ∈ dpS τ (h + 1) := by
  rw [dpS_eq _ h1] at hx ⊢
  rw [GeP.deepS_union hσ h1, Finset.mem_biUnion] at hx
  obtain ⟨c, hc, hx⟩ := hx
  rw [GeP.deepS_union hF h1, Finset.mem_biUnion]
  exact ⟨c, H c hc (GeP.RR_sub {c} h (dps_RR G {c} h1 hx)), hx⟩

theorem rr_own {σ τ : Fam g} (hσ : IsFam g σ) (hF : IsFam g τ) {h : ℕ} (h1 : h + 1 ≤ g.N) {x : Si (side M (h + 1))} (H : ∀ c ∈ σ, x ∈ HO {c} h → c ∈ τ) (hx : x ∈ RR σ (h + 1)) : x ∈ RR τ (h + 1) := by
  rw [GeP.RR_union hσ h1, Finset.mem_biUnion] at hx
  obtain ⟨c, hc, hx⟩ := hx
  rw [GeP.RR_union hF h1, Finset.mem_biUnion]
  exact ⟨c, H c hc (GeP.RR_sub {c} h hx), hx⟩

/-- **the conditions of the held data pass to subfamilies**, for a configuration that agrees near the removed sites of the subfamily. -/
theorem okw_sub (G : AdS.Gd P k gM cs) (hr : 8 ≤ g.r) (K : ℝ) {σ τ : Fam g} (hσ : IsFam g σ) (hτ : τ ⊆ σ) (w : Wd M) : ∀ (n h : ℕ), h + n = g.N → ∀ Y Y' : Yy (side M h), (∀ x, (∃ z ∈ RR τ h, dT x z ≤ 4 * P.rh h) → agr Y Y' x) → P.OKw K σ w n h Y → P.OKw K τ w n h Y'
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, h, hn, Y, Y', H, hO => by
    have hh : h < g.N := by omega
    have g2 := G.s2 h hh
    have g3 := G.r3 h hh
    have g4 := G.big h hh
    have hF := SbP.isFam_sub hσ hτ
    have hN : ∀ x x₁, x₁ ∈ HO τ h → dT x x₁ ≤ 8 → ∀ z, dT z (bl (n := side M h) x) ≤ P.s h + 2 → agr Y Y' z := fun x x₁ hx₁ hd z hz => by
      refine H z ⟨bl (n := side M h) x₁, by rw [GeP.RR_image τ hh]; exact Finset.mem_image_of_mem _ hx₁, ?_⟩
      have a1 := AdS.dT_blk1 (h := h) (m := 2) (z := x) (z' := x₁) (by omega)
      have a2 := MiP.dT_tri z (bl (n := side M h) x) (bl (n := side M h) x₁)
      omega
    have hs : ∀ x₁ ∈ HO τ h, ∀ x', dT x₁ x' ≤ 8 → (x' ∈ HO σ h ↔ x' ∈ HO τ h) := fun x₁ hx₁ x' hd => by
      constructor
      · intro hx'
        rw [GeP.HO_union hσ hh, Finset.mem_biUnion] at hx'
        obtain ⟨c, hc, hx'⟩ := hx'
        rw [GeP.HO_union hF hh, Finset.mem_biUnion]
        exact ⟨c, ho_near hσ hτ hh hx₁ (hd.trans hr) hc hx', hx'⟩
      · intro hx'
        rw [GeP.HO_union hF hh, Finset.mem_biUnion] at hx'
        obtain ⟨c, hc, hx'⟩ := hx'
        rw [GeP.HO_union hσ hh, Finset.mem_biUnion]
        exact ⟨c, hτ hc, hx'⟩
    have hs0 : ∀ x₁ ∈ HO τ h, x₁ ∈ HO σ h := fun x₁ hx₁ => (hs x₁ hx₁ x₁ (by rw [MiP.dT_self]; omega)).2 hx₁
    have hown : ∀ x₁ ∈ HO τ h, ∀ c ∈ σ, x₁ ∈ HO {c} h → c ∈ τ := fun x₁ hx₁ c hc hx => ho_near hσ hτ hh hx₁ (by rw [MiP.dT_self]; omega) hc hx
    have hA : ∀ x₁ ∈ HO τ h, agr (P.cn h σ Y w 0) (P.cn h τ Y' w 0) x₁ := fun x₁ hx₁ => AdS.cn_agr G hh (hN x₁ x₁ hx₁ (by rw [MiP.dT_self]; omega)) (hs x₁ hx₁) fun _ _ _ => rfl
    have hC : ∀ x₁ ∈ HO τ h, _ := fun x₁ hx₁ => AdS.ca_loc G hh Y Y' (bl (n := side M h) x₁) fun z hz => hN x₁ x₁ hx₁ (by rw [MiP.dT_self]; omega) z (by omega)
    have hL : ∀ x₁ ∈ HO τ h, ∀ T, P.p.labLe h (P.s h) P.c₇ T (P.cn h σ Y w 0) Y x₁ → P.p.labLe h (P.s h) P.c₇ T (P.cn h τ Y' w 0) Y' x₁ := fun x₁ hx₁ T hl => by
      rw [AdS.labLe_held σ _ w _ (hs0 x₁ hx₁)] at hl
      rw [AdS.labLe_held τ _ w _ hx₁]
      obtain ⟨-, c2, c3⟩ := hC x₁ hx₁
      rw [← c2 x₁ rfl]
      exact ⟨hl.1, fun b hb => by rw [← c3 b (by rw [hb])]; exact hl.2 b hb⟩
    have hlay : ∀ x₁ ∈ HO τ h, x₁ ∉ layA τ h 2 → x₁ ∉ layA σ h 2 := fun x₁ hx₁ hx hx' => by
      rw [GeP.layA_union hσ hh, Finset.mem_biUnion] at hx'
      obtain ⟨c, hc, hx'⟩ := hx'
      refine hx ?_
      rw [GeP.layA_union hF hh, Finset.mem_biUnion]
      exact ⟨c, hown x₁ hx₁ c hc (lay_HO G {c} hh (by norm_num) hx'), hx'⟩
    have hout : ∀ x₁ ∈ outS τ h, x₁ ∈ outS σ h := fun x₁ hx => by
      rw [GeP.outS_union hF hh, Finset.mem_biUnion] at hx
      obtain ⟨c, hc, hx⟩ := hx
      rw [GeP.outS_union hσ hh, Finset.mem_biUnion]
      exact ⟨c, hτ hc, hx⟩
    obtain ⟨o1, o2, o3, o4⟩ := hO
    refine ⟨fun x hx hx2 => ⟨(hC x hx).1.1 (o1 x (hs0 x hx) (hlay x hx hx2)).1, hL x hx _ (o1 x (hs0 x hx) (hlay x hx hx2)).2⟩, fun x hx => hL x (AdS.outS_sub τ h hx) _ (o2 x (hout x hx)), fun e he hex hc => AdS.cnd_agr hc (fun x hx => hA x (he hx)) (o3 e (fun x hx => hs0 x (he hx)) (fun hx => hex ?_) hc), ?_⟩
    · split_ifs at hx ⊢ with h1
      · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 hx
        exact Finset.not_disjoint_iff.2 ⟨x, hx, dps_own G hσ hF h1 (hown x (he hx)) hx'⟩
      · rcases hx with hx | hx
        · left
          rw [((famUnion M κ g σ hσ).2 h hh).2.1, Finset.mem_biUnion] at hx
          rw [((famUnion M κ g τ hF).2 h hh).2.1, Finset.mem_biUnion]
          obtain ⟨c, hc, hx⟩ := hx
          obtain ⟨x, hx1⟩ := ste_ne e
          refine ⟨c, hown x (he hx1) c hc ?_, hx⟩
          refine lay_HO G {c} hh (j := 0) (by norm_num) ((GeP.mem_layA _ _ _ _).2 ?_)
          rw [GeP.joinF_single]
          exact ThP.tch_sub_AA _ _ hx (Finset.mem_image_of_mem _ hx1)
        · right
          obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 hx
          exact Finset.not_disjoint_iff.2 ⟨x, hx, rr_own hσ hF (by omega) (hown x (he hx)) hx'⟩
    · refine okw_sub G hr K hσ hτ w n (h + 1) (by omega) _ _ (fun x hx => hA x ?_) o4
      obtain ⟨z, hz, hd⟩ := hx
      by_contra hx'
      have a1 := GeP.far_RR (G.pav h hh) hx' hz
      omega

end
end StF
end PaperLean

/-! # Part 2: the reference of a family of displaced vacuum data -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace StF

noncomputable section

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM : ℝ}

/-- the constants of the base that are used here. -/
structure Bv (P : RPar g) (k : MinC) (gM δ₀ : ℝ) : Prop where
  F1 : MinF1 P.p.δ P.p.Mc gM k
  F3 : MinF3 P.p.δ P.p.Mc gM k
  hg : 0 ≤ gM
  div : 2 * k.M₁ ∣ M
  hx : 0 < P.p.x₀
  he : 0 < P.p.e₀
  hd : P.p.x₀ * 5 ^ (g.N - 0) = δ₀
  d1 : δ₀ ≤ k.c₂
  d5 : δ₀ ≤ k.c₀ / 5

theorem ref_fam {δ₀ : ℝ} (B : Bv P k gM δ₀) {s : Sys (Si (side M g.N))} (hs : SysH g.N 0 gM s) (d : s.Om → Si (side M 0) → ℝ) (θ : s.Om → Bo (side M 0) → ℝ) {σ₁ τ : ℝ}
    (h0 : 0 ≤ σ₁) (h1 : σ₁ ≤ k.c₁) (t0 : 0 ≤ τ) (t1 : τ ≤ k.c₁) (hd : ∀ x, s.NB x (fun ω => ((d ω (prj g.N 0 x) : ℝ) : ℂ)) (σ₁ * (1 / 5 : ℝ) ^ (g.N - 0)))
    (hθ : ∀ x μ, s.NB x (fun ω => (((1 / 5 : ℝ) ^ (g.N - 0) * θ ω (prj g.N 0 x, μ) : ℝ) : ℂ)) (σ₁ * (1 / 5 : ℝ) ^ (g.N - 0)))
    (hd' : ∀ ω x, |d ω x| ≤ τ * (1 / 5 : ℝ) ^ (g.N - 0)) (hθ' : ∀ ω b, |θ ω b| ≤ τ) :
    ∃ F : s.Om → FF M g.N, FBd g.N 0 s F (δ₀ + k.Cm * σ₁) ∧
      (∀ ω, P.p.CritF 0 (F ω) ∧ (F ω).Real ∧ (∀ x, (F ω).dat 0 P.p.x₀ x = (P.p.x₀ : ℂ) + (d ω x : ℝ)) ∧ ∀ b, Qb g.N 0 (F ω).α b = (((1 / 5 : ℝ) ^ (g.N - 0) * θ ω b : ℝ) : ℂ)) ∧
      ∀ ω p, ‖cur (F ω).α p‖ ≤ 2 * (k.Cm * τ) * (1 / 25 : ℝ) ^ (g.N - 0) := by
  have hN : 0 ≤ g.N := Nat.zero_le _
  have hCm := k.Cm_le
  have hu0 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - 0) := by positivity
  have hv := (AdS.crF (h := 0) P.p.vac).1 (FlP.vac_crit P.p hN)
  have hx1 : P.p.x₀ * 5 ^ (g.N - 0) ≤ k.c₂ := B.hd.le.trans B.d1
  have hvb : ∀ s' : Sys (Si (side M g.N)), FBd g.N 0 s' (fun _ => P.p.vac) δ₀ := fun s' => FlP.vac_fbd P.p B.hx.le B.hd.le s'
  have hvr : P.p.vac.Real := ⟨fun x => by show (P.p.x₀ : ℂ) = (starRingEnd ℂ) (P.p.x₀ : ℂ); rw [Complex.conj_ofReal], fun b => rfl⟩
  obtain ⟨-, a1⟩ := B.F3 M g.N 0 B.div hN P.p.K P.p.x₀ B.hx.le hx1 s hs (fun _ => P.p.vac) _ _ _ (fun _ => hv) (MiP.FBd.mono' (hvb s) B.d5)
  obtain ⟨F, f1, f2, f3, f4⟩ := a1 (fun ω x => ((d ω x : ℝ) : ℂ)) (fun ω x => ((d ω x : ℝ) : ℂ)) (fun ω b => (((1 / 5 : ℝ) ^ (g.N - 0) * θ ω b : ℝ) : ℂ)) σ₁ h0 h1 ⟨hd, hd, hθ⟩
  have hdr : ∀ ω, DReal (fun x => ((d ω x : ℝ) : ℂ)) (fun x => ((d ω x : ℝ) : ℂ)) (fun b => (((1 / 5 : ℝ) ^ (g.N - 0) * θ ω b : ℝ) : ℂ)) := fun ω => ⟨fun y => (Complex.conj_ofReal _).symm, fun b => Complex.ofReal_im _⟩
  refine ⟨F, MiP.FBd.addCl (hvb s) f2, fun ω => ?_, fun ω p => ?_⟩
  · obtain ⟨d1, d2, d3⟩ := AdS.crit_dat hN (f1 ω)
    refine ⟨?_, f4 ω hvr (hdr ω), fun x => ?_, fun b => ?_⟩
    · rw [AdS.crF, d1, d2, d3]; exact f1 ω
    · rw [d1, Pi.add_apply, (FlP.vac_dat P.p hN x).1]
    · rw [d3, Pi.add_apply]
      have e : Qb g.N 0 P.p.vac.α b = 0 := by
        have := congrFun (AlP.QbL_apply (M := M) hN (0 : Bf M g.N)) b
        rw [map_zero] at this
        exact this.symm
      rw [e, zero_add]
  · obtain ⟨-, b1⟩ := B.F3 M g.N 0 B.div hN P.p.K P.p.x₀ B.hx.le hx1 (SysPt _) (MiP.sysPt_H B.hg) (fun _ => P.p.vac) _ _ _ (fun _ => hv) (MiP.FBd.mono' (hvb _) B.d5)
    obtain ⟨F', g1, g2, g3, -⟩ := b1 (fun _ x => ((d ω x : ℝ) : ℂ)) (fun _ x => ((d ω x : ℝ) : ℂ)) (fun _ b => (((1 / 5 : ℝ) ^ (g.N - 0) * θ ω b : ℝ) : ℂ)) τ t0 t1
      ⟨fun x => CeP.nb_pt _ (by rw [AdS.nr]; exact hd' ω _), fun x => CeP.nb_pt _ (by rw [AdS.nr]; exact hd' ω _), fun x μ => CeP.nb_pt _ (by
        rw [AdS.nr, abs_mul, abs_of_pos hu0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hθ' ω _) hu0.le)⟩
    let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
    have hsm := k.small.2
    have hc0 := k.c₀_pos
    have c1 : k.Cm * σ₁ ≤ k.c₀ / 25 := (mul_le_mul_of_nonneg_left h1 (by linarith)).trans hsm
    have c2 : k.Cm * τ ≤ k.c₀ / 25 := (mul_le_mul_of_nonneg_left t1 (by linarith)).trans hsm
    have e : F ω = F' ω₀ := (B.F1 M g.N 0 B.div hN P.p.K P.p.x₀ B.hx.le hx1).2 (F ω) (F' ω₀) _ _ _ (f1 ω) (g1 ω₀) (MiP.FBd.mono' (TaP.fbd_pt f3 ω) (by linarith)) (MiP.FBd.mono' (TaP.fbd_pt g3 ω₀) (by linarith))
    rw [e]
    have h2 := (g2.dα_le (p.1, p.2.1.2) p.2.1.1).norm_le ω₀
    have h3 := (g2.dα_le (p.1, p.2.1.1) p.2.1.2).norm_le ω₀
    have e1 : cur (F' ω₀).α p = (((F' ω₀).α (p.1 + ev _ p.2.1.1, p.2.1.2) - (F' ω₀).α (p.1, p.2.1.2)) - (P.p.vac.α (p.1 + ev _ p.2.1.1, p.2.1.2) - P.p.vac.α (p.1, p.2.1.2))) -
        (((F' ω₀).α (p.1 + ev _ p.2.1.2, p.2.1.1) - (F' ω₀).α (p.1, p.2.1.1)) - (P.p.vac.α (p.1 + ev _ p.2.1.2, p.2.1.1) - P.p.vac.α (p.1, p.2.1.1))) := by
      simp only [cur, Par.vac]; ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    linarith

end
end StF
end PaperLean

/-! # Part 3: the data of a configuration of labels in the gauge where the scalars are positive -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace StF

noncomputable section

open NewLeanP5 (cd dT A0Var)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) {k : MinC} {gM : ℝ}

/-- the sign of a real number as a phase. -/
def sgc (t : ℝ) : Circle := if 0 ≤ t then 1 else -1
/-- the gauge function: 0 where the scalar is positive, `π` where it is negative. -/
def lamz (z : A0Var M → ℝ) (x : Si (side M 0)) : ℝ := if 0 ≤ P.rho + z (Sum.inl x) then 0 else Real.pi
/-- the scalar data minus the vacuum, the links in this gauge, their angles. -/
def dz (z : A0Var M → ℝ) (x : Si (side M 0)) : ℝ := P.p.eps 0 * (|P.rho + z (Sum.inl x)| - P.rho)
def vz (z : A0Var M → ℝ) (b : Bo (side M 0)) : Circle := sgc (P.rho + z (Sum.inl b.1)) * Circle.exp (P.p.eh 0 * z (Sum.inr b)) * sgc (P.rho + z (Sum.inl (b.1 + ev _ b.2)))
def tz (z : A0Var M → ℝ) (b : Bo (side M 0)) : ℝ := Complex.arg (vz P z b : ℂ)

theorem sgc_abs (t : ℝ) : (sgc t : ℂ) * (t : ℂ) = ((|t| : ℝ) : ℂ) := by
  unfold sgc
  split_ifs with h
  · rw [abs_of_nonneg h, Circle.coe_one, one_mul]
  · rw [abs_of_neg (not_le.1 h), Circle.coe_neg, Circle.coe_one]; push_cast; ring
theorem sgc_sq (t : ℝ) : (sgc t : ℂ) * (sgc t : ℂ) = 1 := by
  unfold sgc
  split_ifs with h
  · simp
  · rw [Circle.coe_neg, Circle.coe_one]; norm_num
theorem lam_neg (z : A0Var M → ℝ) (x : Si (side M 0)) : Complex.exp (-Complex.I * (lamz P z x : ℝ)) = (sgc (P.rho + z (Sum.inl x)) : ℂ) := by
  unfold lamz sgc
  split_ifs with h
  · simp
  · rw [neg_mul, mul_comm, Complex.exp_neg, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]; norm_num
theorem lam_pos (z : A0Var M → ℝ) (x : Si (side M 0)) : Complex.exp (Complex.I * (lamz P z x : ℝ)) = (sgc (P.rho + z (Sum.inl x)) : ℂ) := by
  unfold lamz sgc
  split_ifs with h
  · simp
  · rw [mul_comm, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

variable {P}

theorem eps_rho (he : 0 < P.p.e₀) : P.p.eps 0 * P.rho = P.p.x₀ := by
  have h1 := AdS.eps_eh P.p 0
  have h2 : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  rw [← h1]
  unfold RPar.rho Par.xh
  field_simp
  have h3 : (1 / 5 : ℝ) ^ (g.N - 0) * 5 ^ (g.N - 0) = 1 := AdS.p5 _
  linear_combination P.p.x₀ * h3

theorem dz_le (he : 0 < P.p.e₀) {z : A0Var M → ℝ} {x : Si (side M 0)} {D : ℝ} (h : |(|P.rho + z (Sum.inl x)| - P.rho)| ≤ D) : |dz P z x| ≤ P.p.eh 0 * D * (1 / 5 : ℝ) ^ (g.N - 0) := by
  unfold dz
  rw [abs_mul, abs_of_pos (AdS.eps_pos he), ← AdS.eps_eh P.p 0]
  have h2 : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  calc (1 / 5 : ℝ) ^ (g.N - 0) * P.p.eh 0 * _ ≤ (1 / 5 : ℝ) ^ (g.N - 0) * P.p.eh 0 * D := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- the angles from the covariant difference. -/
theorem tz_le (hr : 0 ≤ P.rho) {z : A0Var M → ℝ} {b : Bo (side M 0)} {T D : ℝ} (hT : cndB T (conf (P.p.eh 0) P.rho z) b) (h1 : |(|P.rho + z (Sum.inl b.1)| - P.rho)| ≤ D)
    (h2 : |(|P.rho + z (Sum.inl (b.1 + ev _ b.2))| - P.rho)| ≤ D) : P.rho * |tz P z b| ≤ 2 * (T + 2 * D) := by
  have hT' : ‖((Circle.exp (P.p.eh 0 * z (Sum.inr b)) : Circle) : ℂ) * ((P.rho + z (Sum.inl (b.1 + ev _ b.2)) : ℝ) : ℂ) - ((P.rho + z (Sum.inl b.1) : ℝ) : ℂ)‖ ≤ T := hT
  set y₁ : ℝ := P.rho + z (Sum.inl b.1) with hy₁
  set y₂ : ℝ := P.rho + z (Sum.inl (b.1 + ev _ b.2)) with hy₂
  set u : ℂ := ((Circle.exp (P.p.eh 0 * z (Sum.inr b)) : Circle) : ℂ) with hu
  have hv : (vz P z b : ℂ) = (sgc y₁ : ℂ) * u * (sgc y₂ : ℂ) := by unfold vz; rw [Circle.coe_mul, Circle.coe_mul]
  have e1 : (vz P z b : ℂ) * ((|y₂| : ℝ) : ℂ) - ((|y₁| : ℝ) : ℂ) = (sgc y₁ : ℂ) * (u * (y₂ : ℂ) - (y₁ : ℂ)) := by
    rw [hv, ← sgc_abs y₁, ← sgc_abs y₂]
    linear_combination (sgc y₁ : ℂ) * u * (y₂ : ℂ) * sgc_sq y₂
  have e2 : ‖(vz P z b : ℂ) * ((|y₂| : ℝ) : ℂ) - ((|y₁| : ℝ) : ℂ)‖ ≤ T := by rw [e1, norm_mul, Circle.norm_coe, one_mul]; exact hT'
  have e3 : (P.rho : ℂ) * ((vz P z b : ℂ) - 1) = ((vz P z b : ℂ) * ((|y₂| : ℝ) : ℂ) - ((|y₁| : ℝ) : ℂ)) - (vz P z b : ℂ) * ((|y₂| - P.rho : ℝ) : ℂ) + ((|y₁| - P.rho : ℝ) : ℂ) := by push_cast; ring
  have e4 : P.rho * ‖(vz P z b : ℂ) - 1‖ ≤ T + 2 * D := by
    calc P.rho * ‖(vz P z b : ℂ) - 1‖ = ‖(P.rho : ℂ) * ((vz P z b : ℂ) - 1)‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
      _ ≤ T + D + D := by
        rw [e3]
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add e2 ?_)) ?_)
        · rw [norm_mul, Circle.norm_coe, one_mul, AdS.nr]; exact h2
        · rw [AdS.nr]; exact h1
      _ = _ := by ring
  have e5 : |tz P z b| ≤ 2 * ‖(vz P z b : ℂ) - 1‖ := WiP.arg_sz (vz P z b)
  calc P.rho * |tz P z b| ≤ P.rho * (2 * ‖(vz P z b : ℂ) - 1‖) := mul_le_mul_of_nonneg_left e5 hr
    _ ≤ _ := by linarith

/-- the angles where both scalars are positive. -/
theorem tz_eq {z : A0Var M → ℝ} {b : Bo (side M 0)} (h1 : 0 ≤ P.rho + z (Sum.inl b.1)) (h2 : 0 ≤ P.rho + z (Sum.inl (b.1 + ev _ b.2))) (h3 : |P.p.eh 0 * z (Sum.inr b)| ≤ 3) : tz P z b = P.p.eh 0 * z (Sum.inr b) := by
  unfold tz vz sgc
  rw [if_pos h1, if_pos h2, one_mul, mul_one]
  exact AdS.arg_exp' h3

/-- **the reference of a family of labels**, on a ball where the deviations from the vacuum are small. -/
theorem ref_lab {δ₀ : ℝ} (B : Bv P k gM δ₀) {s : Sys (Si (side M g.N))} (hs : SysH g.N 0 gM s) (zz : s.Om → A0Var M → ℝ) (lam₀ : Si (side M 0) → ℝ) (q : Si (side M 0)) (R : ℕ) {σ₁ τ : ℝ}
    (h0 : 0 ≤ σ₁) (h1 : σ₁ ≤ k.c₁) (t0 : 0 ≤ τ) (t1 : τ ≤ k.c₁) (hl : ∀ ω x, dT x q ≤ R → lamz P (zz ω) x = lam₀ x)
    (hd : ∀ x, dT (prj g.N 0 x) q ≤ R → s.NB x (fun ω => ((dz P (zz ω) (prj g.N 0 x) : ℝ) : ℂ)) (σ₁ * (1 / 5 : ℝ) ^ (g.N - 0)))
    (hθ : ∀ x μ, dT (prj g.N 0 x) q ≤ R → dT (prj g.N 0 x + ev _ μ) q ≤ R → s.NB x (fun ω => (((1 / 5 : ℝ) ^ (g.N - 0) * tz P (zz ω) (prj g.N 0 x, μ) : ℝ) : ℂ)) (σ₁ * (1 / 5 : ℝ) ^ (g.N - 0)))
    (hd' : ∀ ω x, dT x q ≤ R → |dz P (zz ω) x| ≤ τ * (1 / 5 : ℝ) ^ (g.N - 0)) (hθ' : ∀ ω (b : Bo (side M 0)), dT b.1 q ≤ R → dT (b.1 + ev _ b.2) q ≤ R → |tz P (zz ω) b| ≤ τ) :
    ∃ F : s.Om → FF M g.N, FBd g.N 0 s F (δ₀ + k.Cm * σ₁) ∧ (∀ ω, P.IsRef 0 (F ω) (conf (P.p.eh 0) P.rho (zz ω)) lam₀ q R) ∧ ∀ ω p, ‖cur (F ω).α p‖ ≤ 2 * (k.Cm * τ) * (1 / 25 : ℝ) ^ (g.N - 0) := by
  have hu0 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - 0) := by positivity
  obtain ⟨F, f1, f2, f3⟩ := ref_fam B hs (fun ω x => if dT x q ≤ R then dz P (zz ω) x else 0) (fun ω b => if dT b.1 q ≤ R ∧ dT (b.1 + ev _ b.2) q ≤ R then tz P (zz ω) b else 0) h0 h1 t0 t1
    (fun x => by
      by_cases hx : dT (prj g.N 0 x) q ≤ R
      · simp only [if_pos hx]; exact hd x hx
      · simp only [if_neg hx, Complex.ofReal_zero]; exact CoP.nb0 x (by positivity))
    (fun x μ => by
      by_cases hx : dT (prj g.N 0 x) q ≤ R ∧ dT (prj g.N 0 x + ev _ μ) q ≤ R
      · simp only [if_pos hx]; exact hθ x μ hx.1 hx.2
      · simp only [if_neg hx, mul_zero, Complex.ofReal_zero]; exact CoP.nb0 x (by positivity))
    (fun ω x => by
      by_cases hx : dT x q ≤ R
      · simp only [if_pos hx]; exact hd' ω x hx
      · simp only [if_neg hx, abs_zero]; positivity)
    (fun ω b => by
      by_cases hx : dT b.1 q ≤ R ∧ dT (b.1 + ev _ b.2) q ≤ R
      · simp only [if_pos hx]; exact hθ' ω b hx.1 hx.2
      · simp only [if_neg hx, abs_zero]; exact t0)
  refine ⟨F, f1, fun ω => ?_, f3⟩
  obtain ⟨a1, a2, a3, a4⟩ := f2 ω
  refine ⟨a1, a2, fun x hx => ?_, fun b hb hb' => ?_⟩
  · rw [a3 x, if_pos hx, ← hl ω x hx, lam_neg]
    have e := sgc_abs (P.rho + zz ω (Sum.inl x))
    show _ = (P.p.eps 0 : ℂ) * (sgc (P.rho + zz ω (Sum.inl x)) : ℂ) * ((P.rho + zz ω (Sum.inl x) : ℝ) : ℂ)
    rw [mul_assoc, e]
    unfold dz
    have e2 := eps_rho (P := P) B.he
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    linear_combination -e2
  · rw [a4 b, if_pos ⟨hb, hb'⟩, ← hl ω _ hb, ← hl ω _ hb', lam_neg, lam_pos]
    have e1 : (5 : ℂ) ^ (g.N - 0) * (((1 / 5 : ℝ) ^ (g.N - 0) * tz P (zz ω) b : ℝ) : ℂ) = ((tz P (zz ω) b : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← mul_assoc]; push_cast; rw [mul_comm ((5 : ℂ) ^ (g.N - 0)), AdS.p5c, one_mul]
    rw [e1]
    have e2 := WiP.coe_exp_arg (vz P (zz ω) b)
    refine e2.symm.trans ?_
    unfold vz
    rw [Circle.coe_mul, Circle.coe_mul]; rfl

theorem near_pl {n : ℕ} [NeZero n] (p : Pl n) (i j : Fin 2) : dT (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) p.1 ≤ 2 := by
  have h1 : ∀ (x : Si n) (μ : Fin 3) (i : Fin 2), dT (x + (i : ℕ) • ev n μ) x ≤ 1 := fun x μ i => by
    have h1 := MiP.dT_ev x (i : ℕ) μ
    have h2 := i.2
    rw [MiP.dT_comm] at h1
    omega
  have h2 := MiP.dT_tri (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) (p.1 + (i : ℕ) • ev n p.2.1.1) p.1
  have h3 := h1 p.1 p.2.1.1 i
  have h4 := h1 (p.1 + (i : ℕ) • ev n p.2.1.1) p.2.1.2 j
  omega

/-- on the finest lattice the curvature of a reference is the curvature of the configuration. -/
theorem cur_top (hN : g.N = 0) {F : FF M g.N} {y : Yy (side M 0)} {lam : Si (side M 0) → ℝ} {q : Si (side M 0)} {R : ℕ} (H : P.IsRef 0 F y lam q R) {c : ℝ} (hF : FBd g.N 0 (SysPt _) (fun _ => F) c) (hc : c ≤ 3 / 4)
    {t : ℝ} (hp : ∀ p : Pl (side M 0), AdS.pB R q p → |Complex.arg (plaqU (cl y.2) p)| ≤ t) (hR : 4 ≤ R) (p : Pl (side M g.N)) (hd : dT (prj g.N 0 p.1) q ≤ R / 2) : ‖cur F.α p‖ ≤ t := by
  obtain ⟨N', hN'⟩ : ∃ N', N' = g.N := ⟨_, rfl⟩
  have hQ : ∀ (N' : ℕ) (e : N' = 0) (α : Bf M N') (hr : ∀ b, (α b).im = 0) (c : ℝ) (hc : ∀ b, ‖α b‖ ≤ c) (Φ : ℝ → Prop) (p : Pl (side M N')) (hΦ : ∀ p' : Pl (side M 0), p'.1 = prj N' 0 p.1 → (∀ b, |5 ^ (N' - 0) * (Qb N' 0 α b).re| ≤ c) → Φ |AdS.cuR (fun b => 5 ^ (N' - 0) * (Qb N' 0 α b).re) p'|), Φ ‖cur α p‖ := by
    rintro N' rfl α hr c hc Φ p hΦ
    have e1 : ∀ b, 5 ^ (0 - 0) * (Qb 0 0 α b).re = (α b).re := fun b => by rw [MiP.Qb_self]; simp
    have h1 := hΦ p (by rw [MiP.prj_self]) (fun b => by rw [e1]; exact (Complex.abs_re_le_norm _).trans (hc b))
    simp only [e1] at h1
    have e2 : cur α p = ((AdS.cuR (fun b => (α b).re) p : ℝ) : ℂ) := by
      have e3 : ∀ b, α b = (((α b).re : ℝ) : ℂ) := fun b => by
        apply Complex.ext <;> simp [hr b]
      unfold cur AdS.cuR
      rw [e3 (p.1, p.2.1.1), e3 (p.1 + ev _ p.2.1.1, p.2.1.2), e3 (p.1 + ev _ p.2.1.2, p.2.1.1), e3 (p.1, p.2.1.2)]
      push_cast; simp
    rw [e2, AdS.nr]; exact h1
  have hc1 : ∀ b, ‖F.α b‖ ≤ 3 / 4 := fun b => by
    have h1 := CeP.pt_norm (hF.α_le b)
    have h2 : (1 / 5 : ℝ) ^ (g.N - 0) = 1 := by rw [Nat.sub_zero]; exact (congrArg (fun m => (1 / 5 : ℝ) ^ m) hN).trans (pow_zero _)
    rw [h2, mul_one] at h1
    linarith
  refine hQ g.N hN F.α H.real.2 (3 / 4) hc1 (fun r => r ≤ t) p fun p' hp' hs => ?_
  have hb : AdS.pB R q p' := fun i j => by
    have h1 := near_pl p' i j
    have h2 := MiP.dT_tri (p'.1 + (i : ℕ) • ev _ p'.2.1.1 + (j : ℕ) • ev _ p'.2.1.2) p'.1 q
    rw [hp'] at h1 h2 ⊢
    omega
  have h3 := AdS.ref_pl (h := 0) (F := F) (fun b h1 h2 => AdS.ref_u (Nat.zero_le _) H h1 h2) hb ((AdS.cuR_le (c := 3 / 4) hs p').trans (by norm_num))
  have h4 := hp p' hb
  rw [h3] at h4
  exact h4

end
end StF
end PaperLean

/-! # Part 4: the references of the labels -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace StF

noncomputable section

open NewLeanP5 (cd dT A0Var own)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM : ℝ}

/-- the numbers of the unit lattice that are used. `D₀` : the deviation of the scalars that satisfy OKz, `Bb` : the size of all data in units of `E₀`. -/
structure Sn (P : RPar g) (k : MinC) (gM δ₀ K PL Bb : ℝ) : Prop where
  B : Bv P k gM δ₀
  hK : 0 ≤ K
  pk : 0 ≤ P.pk 1
  PL0 : 0 ≤ PL
  PLr : PL ≤ P.rho
  PL3 : P.p.eh 0 * PL ≤ 3
  sq : Real.sqrt (P.p.eh 0) ≤ P.p.xh 0
  d0 : 0 < δ₀
  b2 : PL + 2 * K * P.pk 1 / δ₀ ≤ Bb
  b3 : 2 * (2 * K * P.pk 1 + 2 * (PL + 2 * K * P.pk 1 / δ₀)) ≤ δ₀ * Bb
  t1 : P.p.eh 0 * Bb ≤ k.c₁
  rw : g.ρw = 4 * g.r
  rh : P.rh 0 = g.r
  rh4 : 4 ≤ P.rh 0
  xh1 : P.p.xh 0 ≤ 1
  cu : 2 * (k.Cm * (P.p.eh 0 * Bb)) ≤ P.Omg K 0 ∨ g.N = 0 ∧ P.p.eh 0 * (2 * K * P.pk 1 + 4 * PL) ≤ P.Omg K 0

variable {δ₀ K PL Bb : ℝ}

theorem eh_pos (B : Bv P k gM δ₀) : 0 < P.p.eh 0 := by have := B.he; unfold Par.eh; positivity
theorem xh_eq (B : Bv P k gM δ₀) : P.p.xh 0 = δ₀ := B.hd
theorem rho_eq (B : Bv P k gM δ₀) : P.p.eh 0 * P.rho = δ₀ := by rw [← B.hd]; exact mul_div_cancel₀ _ (eh_pos B).ne'

theorem WW_of (c : Str g.p) {x x' : Si (side M 0)} (hx : x ∈ c.RN g.N g.bx g.ρf) (hd : dT x' x ≤ g.ρw) : x' ∈ c.WW g := (SbP.mem_enl _ _ _).2 ⟨x, hx, hd⟩

theorem mem_ov0 (c : Str g.p) (x : Si (side M 0)) : x ∈ ovR 0 c ↔ x ∈ c.RN g.N g.bx g.ρf := ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

theorem RR_RN (c : Str g.p) {x : Si (side M 0)} (hx : x ∈ RR {c} 0) : x ∈ c.RN g.N g.bx g.ρf := by
  rw [GeP.RR_single] at hx
  exact Finset.mem_union_left _ hx

/-- two components of a family: a site in both sets `𝒲` belongs to one component. -/
theorem WW_one {U : Fam g} (hU : IsFam g U) {c c' : Str g.p} (hc : c ∈ U) (hc' : c' ∈ U) {x : Si (side M 0)} (hx : x ∈ c.WW g) (hx' : x ∈ c'.WW g) : c = c' := by
  by_contra hn
  have h1 := hU.2 c hc c' hc' hn x hx x hx'
  exact Nat.not_lt_zero _ (h1.trans_eq (MiP.dT_self (n := M) x))

/-- deep sites of a subfamily. -/
theorem dp_sub {U S : Fam g} (hU : IsFam g U) (hS : S ⊆ U) (hL : ∀ (c : Str g.p) (x : Si (side M 0)), 0 < g.N → x ∈ deepS {c} 0 → x ∈ RR {c} 0) {c : Str g.p} (hc : c ∈ S) {x : Si (side M 0)} (hx : x ∈ c.RN g.N g.bx g.ρf) (hd : x ∉ dpS S 0) : x ∉ dpS U 0 := by
  intro h
  rcases Nat.eq_zero_or_pos g.N with h0 | h0
  · rw [show dpS U 0 = ∅ from if_neg (by omega)] at h
    exact absurd h (Finset.notMem_empty _)
  · rw [dpS_eq _ h0] at h hd
    rw [GeP.deepS_union hU h0, Finset.mem_biUnion] at h
    obtain ⟨c', hc', hx'⟩ := h
    have e := WW_one hU (hS hc) hc' (SbP.RN_WW c hx) (SbP.RN_WW c' (RR_RN c' (hL c' x h0 hx')))
    subst e
    apply hd
    rw [GeP.deepS_union (SbP.isFam_sub hU hS) h0, Finset.mem_biUnion]
    exact ⟨c, hc, hx'⟩

/-- the labels of a state: those of `z` near the regions that are present, small elsewhere. -/
structure Zs (U S : Fam g) (z z' : A0Var M → ℝ) (PL : ℝ) : Prop where
  h1 : ∀ u, (∃ c ∈ S, own u ∈ c.WW g) → z' u = z u
  h2 : ∀ u, (∀ c ∈ S, own u ∉ c.RN g.N g.bx g.ρf) → |z' u| ≤ PL

/-- a site of the ball: the deviation of the scalar. -/
theorem dev_le (H : Sn P k gM δ₀ K PL Bb) {U S : Fam g} (hU : IsFam g U) (hS : S ⊆ U) (hL : ∀ (c : Str g.p) (x : Si (side M 0)), 0 < g.N → x ∈ deepS {c} 0 → x ∈ RR {c} 0) {z z' : A0Var M → ℝ} (hz : P.OKz K U (conf (P.p.eh 0) P.rho z)) (Z : Zs U S z z' PL)
    {x : Si (side M 0)} (hx : x ∉ dpS S 0) : |(|P.rho + z' (Sum.inl x)| - P.rho)| ≤ PL + 2 * K * P.pk 1 / δ₀ := by
  have hD : 0 ≤ 2 * K * P.pk 1 / δ₀ := div_nonneg (mul_nonneg (mul_nonneg zero_le_two H.hK) H.pk) H.d0.le
  by_cases hc : ∃ c ∈ S, x ∈ c.RN g.N g.bx g.ρf
  · obtain ⟨c, hc, hxc⟩ := hc
    rw [Z.h1 (Sum.inl x) ⟨c, hc, SbP.RN_WW c hxc⟩]
    have h1 := hz.1 x (Finset.mem_biUnion.2 ⟨c, hS hc, (mem_ov0 c x).2 hxc⟩) (dp_sub hU hS hL hc hxc hx)
    unfold Par.cndX at h1
    rw [if_pos H.sq, xh_eq H.B] at h1
    have e : ‖(conf (P.p.eh 0) P.rho z).1 x‖ - δ₀ / P.p.eh 0 = |P.rho + z (Sum.inl x)| - P.rho := by
      rw [show δ₀ / P.p.eh 0 = P.rho by unfold RPar.rho; rw [xh_eq H.B]]
      show ‖((P.rho + z (Sum.inl x) : ℝ) : ℂ)‖ - P.rho = _
      rw [Complex.norm_real, Real.norm_eq_abs]
    replace h1 := (congrArg (fun r : ℝ => δ₀ * |r|) e).symm.trans_le h1
    have h2 : |(|P.rho + z (Sum.inl x)| - P.rho)| ≤ 2 * K * P.pk 1 / δ₀ := by rw [le_div_iff₀ H.d0, mul_comm]; exact h1
    linarith [H.PL0]
  · push Not at hc
    have h1 := Z.h2 (Sum.inl x) hc
    have h2 := abs_le.1 h1
    have h3 := H.PLr
    rw [abs_of_nonneg (by linarith : 0 ≤ P.rho + z' (Sum.inl x)), add_sub_cancel_left]
    linarith

theorem pos_of (H : Sn P k gM δ₀ K PL Bb) {U S : Fam g} {z z' : A0Var M → ℝ} (Z : Zs U S z z' PL) {x : Si (side M 0)} (hc : ∀ c ∈ S, x ∉ c.RN g.N g.bx g.ρf) : 0 ≤ P.rho + z' (Sum.inl x) := by
  have h2 := abs_le.1 (Z.h2 (Sum.inl x) hc)
  have h3 := H.PLr
  linarith

/-- a bond of the ball: the angle. -/
theorem ang_le (H : Sn P k gM δ₀ K PL Bb) {U S : Fam g} (hU : IsFam g U) (hS : S ⊆ U) (hL : ∀ (c : Str g.p) (x : Si (side M 0)), 0 < g.N → x ∈ deepS {c} 0 → x ∈ RR {c} 0) {z z' : A0Var M → ℝ} (hz : P.OKz K U (conf (P.p.eh 0) P.rho z)) (Z : Zs U S z z' PL)
    {b : Bo (side M 0)} (hx : b.1 ∉ dpS S 0) (hx' : b.1 + ev _ b.2 ∉ dpS S 0) : |tz P z' b| ≤ P.p.eh 0 * Bb := by
  have he := eh_pos H.B
  have hD : 0 ≤ 2 * K * P.pk 1 / δ₀ := div_nonneg (mul_nonneg (mul_nonneg zero_le_two H.hK) H.pk) H.d0.le
  have hr0 : 0 ≤ P.rho := H.PL0.trans H.PLr
  by_cases hc : ∃ c ∈ S, b.1 ∈ c.RN g.N g.bx g.ρf ∨ b.1 + ev _ b.2 ∈ c.RN g.N g.bx g.ρf
  · obtain ⟨c, hc, hxc⟩ := hc
    have hw : 1 ≤ g.ρw := by have := H.rw; have := g.r_pos; omega
    have w1 : b.1 ∈ c.WW g := by
      rcases hxc with h | h
      · exact SbP.RN_WW c h
      · exact WW_of c h ((MiP.dT_ev1 b.1 b.2).trans hw)
    have w2 : b.1 + ev _ b.2 ∈ c.WW g := by
      rcases hxc with h | h
      · exact WW_of c h ((MiP.dT_comm _ _).trans_le ((MiP.dT_ev1 b.1 b.2).trans hw))
      · exact SbP.RN_WW c h
    -- the ends are not deep in the family `U`
    have dU : ∀ x : Si (side M 0), x ∈ c.WW g → x ∉ dpS S 0 → x ∉ dpS U 0 := fun x hxw hxd h => by
      rcases Nat.eq_zero_or_pos g.N with h0 | h0
      · rw [show dpS U 0 = ∅ from if_neg (by omega)] at h
        exact absurd h (Finset.notMem_empty _)
      · rw [dpS_eq _ h0] at h
        have h' := h
        rw [GeP.deepS_union hU h0, Finset.mem_biUnion] at h
        obtain ⟨c', hc', hx'⟩ := h
        have r1 := RR_RN c' (hL c' x h0 hx')
        have e := WW_one hU (hS hc) hc' hxw (SbP.RN_WW c' r1)
        subst e
        exact dp_sub hU hS hL hc r1 hxd (by rw [dpS_eq _ h0]; exact h')
    have h1 := hz.2.1 b (hxc.imp (fun h => Finset.mem_biUnion.2 ⟨c, hS hc, (mem_ov0 c _).2 h⟩) fun h => Finset.mem_biUnion.2 ⟨c, hS hc, (mem_ov0 c _).2 h⟩) (dU _ w1 hx) (dU _ w2 hx')
    have h2 : cndB (2 * K * P.pk 1) (conf (P.p.eh 0) P.rho z') b := by
      have e1 := Z.h1 (Sum.inl b.1) ⟨c, hc, w1⟩
      have e2 := Z.h1 (Sum.inl (b.1 + ev _ b.2)) ⟨c, hc, w2⟩
      have e3 := Z.h1 (Sum.inr b) ⟨c, hc, w1⟩
      have h1' : ‖((Circle.exp (P.p.eh 0 * z (Sum.inr b)) : Circle) : ℂ) * ((P.rho + z (Sum.inl (b.1 + ev _ b.2)) : ℝ) : ℂ) - ((P.rho + z (Sum.inl b.1) : ℝ) : ℂ)‖ ≤ 2 * K * P.pk 1 := h1
      rw [← e1, ← e2, ← e3] at h1'
      exact h1'
    have h3 := tz_le hr0 h2 (dev_le H hU hS hL hz Z hx) (dev_le H hU hS hL hz Z hx')
    have h4 : P.rho * |tz P z' b| ≤ P.rho * (P.p.eh 0 * Bb) := by
      refine h3.trans (H.b3.trans (le_of_eq ?_))
      rw [← rho_eq H.B]; ring
    have hrp : 0 < P.rho := by
      have h5 : 0 < P.p.eh 0 * P.rho := by rw [rho_eq H.B]; exact H.d0
      exact (mul_pos_iff_of_pos_left he).1 h5
    exact le_of_mul_le_mul_left h4 hrp
  · push Not at hc
    have h1 := Z.h2 (Sum.inr b) fun c hc' => (hc c hc').1
    rw [tz_eq (pos_of H Z fun c hc' => (hc c hc').1) (pos_of H Z fun c hc' => (hc c hc').2) (by
      rw [abs_mul, abs_of_pos he]; exact (mul_le_mul_of_nonneg_left h1 he.le).trans H.PL3), abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (h1.trans (by linarith [H.b2])) he.le

end
end StF
end PaperLean

/-! # Part 5: the reference for one state of the regions -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace StF

noncomputable section

open NewLeanP5 (cd dT A0Var own)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM : ℝ} {δ₀ K PL Bb : ℝ}

theorem arg_le (θ : ℝ) : |Complex.arg ((Circle.exp θ : Circle) : ℂ)| ≤ |θ| := by
  by_cases h : |θ| < Real.pi
  · rw [Circle.arg_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le]
  · exact (Complex.abs_arg_le_pi _).trans (not_lt.1 h)

theorem plq_cg {n : ℕ} [NeZero n] (e ρ : ℝ) (z z' : A0Var n → ℝ) (p : Pl n) (h1 : z' (Sum.inr (p.1, p.2.1.1)) = z (Sum.inr (p.1, p.2.1.1))) (h2 : z' (Sum.inr (p.1, p.2.1.2)) = z (Sum.inr (p.1, p.2.1.2)))
    (h3 : z' (Sum.inr (p.1 + ev _ p.2.1.1, p.2.1.2)) = z (Sum.inr (p.1 + ev _ p.2.1.1, p.2.1.2))) (h4 : z' (Sum.inr (p.1 + ev _ p.2.1.2, p.2.1.1)) = z (Sum.inr (p.1 + ev _ p.2.1.2, p.2.1.1))) :
    plaqU (cl (conf e ρ z').2) p = plaqU (cl (conf e ρ z).2) p := by
  have cc : ∀ {b : Bo n}, z' (Sum.inr b) = z (Sum.inr b) → cl (conf e ρ z').2 b = cl (conf e ρ z).2 b := fun {b} h => by
    show ((Circle.exp (e * z' (Sum.inr b)) : Circle) : ℂ) = ((Circle.exp (e * z (Sum.inr b)) : Circle) : ℂ)
    rw [h]
  unfold plaqU
  rw [cc h1, cc h2, cc h3, cc h4]

theorem plq_le {n : ℕ} [NeZero n] {e ρ PL : ℝ} (he : 0 < e) {z' : A0Var n → ℝ} (p : Pl n) (a1 : |z' (Sum.inr (p.1, p.2.1.1))| ≤ PL) (a2 : |z' (Sum.inr (p.1, p.2.1.2))| ≤ PL)
    (a3 : |z' (Sum.inr (p.1 + ev _ p.2.1.1, p.2.1.2))| ≤ PL) (a4 : |z' (Sum.inr (p.1 + ev _ p.2.1.2, p.2.1.1))| ≤ PL) : |Complex.arg (plaqU (cl (conf e ρ z').2) p)| ≤ 4 * (e * PL) := by
  have e1 : (conf e ρ z').2 = AdS.cx (fun b : Bo n => e * z' (Sum.inr b)) := rfl
  rw [e1, CeP.plC_coe, AdS.plC_cx]
  refine (arg_le _).trans ?_
  have m : ∀ {b : Bo n}, |z' (Sum.inr b)| ≤ PL → |e * z' (Sum.inr b)| ≤ e * PL := fun h => by rw [abs_mul, abs_of_pos he]; exact mul_le_mul_of_nonneg_left h he.le
  have b1 := abs_le.1 (m a1); have b2 := abs_le.1 (m a2); have b3 := abs_le.1 (m a3); have b4 := abs_le.1 (m a4)
  unfold AdS.cuR
  rw [abs_le]
  constructor <;> linarith

theorem corn {n : ℕ} [NeZero n] (p : Pl n) (Q : Si n → Prop) (h : ∀ i j : Fin 2, Q (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2)) : Q p.1 ∧ Q (p.1 + ev n p.2.1.1) ∧ Q (p.1 + ev n p.2.1.2) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using h 0 0
  · simpa using h 1 0
  · simpa using h 0 1

/-- the plaquettes of the ball, if there is only one lattice. -/
theorem pl_le (H : Sn P k gM δ₀ K PL Bb) (hN : g.N = 0) {U S : Fam g} (hS : S ⊆ U) {z z' : A0Var M → ℝ} (hz : P.OKz K U (conf (P.p.eh 0) P.rho z)) (Z : Zs U S z z' PL) (p : Pl (side M 0)) :
    |Complex.arg (plaqU (cl (conf (P.p.eh 0) P.rho z').2) p)| ≤ P.p.eh 0 * (2 * K * P.pk 1 + 4 * PL) := by
  have he := eh_pos H.B
  have hT : 0 ≤ 2 * K * P.pk 1 := mul_nonneg (mul_nonneg zero_le_two H.hK) H.pk
  by_cases hc : ∃ c ∈ S, ∃ i j : Fin 2, p.1 + (i : ℕ) • ev _ p.2.1.1 + (j : ℕ) • ev _ p.2.1.2 ∈ c.RN g.N g.bx g.ρf
  · obtain ⟨c, hc, i, j, hij⟩ := hc
    have hw : 4 ≤ g.ρw := by have := H.rw; have := g.r_pos; omega
    have hnr : ∀ x : Si (side M 0), dT x p.1 ≤ 1 → x ∈ c.WW g := fun x hx => WW_of c hij (by
      have a1 := near_pl p i j
      have a2 := MiP.dT_tri x p.1 (p.1 + (i : ℕ) • ev _ p.2.1.1 + (j : ℕ) • ev _ p.2.1.2)
      have a3 := MiP.dT_comm p.1 (p.1 + (i : ℕ) • ev _ p.2.1.1 + (j : ℕ) • ev _ p.2.1.2)
      omega)
    have w1 := hnr p.1 (by have := MiP.dT_self p.1; omega)
    have w2 := hnr (p.1 + ev _ p.2.1.1) ((MiP.dT_comm _ _).trans_le (MiP.dT_ev1 _ _))
    have w3 := hnr (p.1 + ev _ p.2.1.2) ((MiP.dT_comm _ _).trans_le (MiP.dT_ev1 _ _))
    have h1 := hz.2.2 p ⟨i, j, Finset.mem_biUnion.2 ⟨c, hS hc, (mem_ov0 c _).2 hij⟩⟩ fun i j h => by
      rw [show dpS U 0 = ∅ from if_neg (by omega)] at h
      exact absurd h (Finset.notMem_empty _)
    have e : plaqU (cl (conf (P.p.eh 0) P.rho z').2) p = plaqU (cl (conf (P.p.eh 0) P.rho z).2) p :=
      plq_cg (n := side M 0) _ _ z z' p (Z.h1 (Sum.inr (p.1, p.2.1.1)) ⟨c, hc, w1⟩) (Z.h1 (Sum.inr (p.1, p.2.1.2)) ⟨c, hc, w1⟩) (Z.h1 (Sum.inr (p.1 + ev _ p.2.1.1, p.2.1.2)) ⟨c, hc, w2⟩) (Z.h1 (Sum.inr (p.1 + ev _ p.2.1.2, p.2.1.1)) ⟨c, hc, w3⟩)
    rw [e]
    have h2 : |Complex.arg (plaqU (cl (conf (P.p.eh 0) P.rho z).2) p)| ≤ 2 * K * P.pk 1 * P.p.eh 0 := (div_le_iff₀ he).1 h1
    have := mul_nonneg he.le H.PL0
    nlinarith
  · push Not at hc
    obtain ⟨q1, q2, q3⟩ := corn (n := side M 0) p (fun x => ∀ c ∈ S, x ∉ c.RN g.N g.bx g.ρf) fun i j c hc' => hc c hc' i j
    have h1 := plq_le (n := side M 0) (ρ := P.rho) he p (Z.h2 (Sum.inr (p.1, p.2.1.1)) q1) (Z.h2 (Sum.inr (p.1, p.2.1.2)) q1) (Z.h2 (Sum.inr (p.1 + ev _ p.2.1.1, p.2.1.2)) q2) (Z.h2 (Sum.inr (p.1 + ev _ p.2.1.2, p.2.1.1)) q3)
    have b5 := mul_nonneg he.le hT
    refine h1.trans ?_
    linarith

theorem cst3 (a e r : ℝ) : ((a * (e * r) : ℝ) : ℂ) = ((a * e : ℝ) : ℂ) * (r : ℂ) := by push_cast; ring

theorem tz_cg {z z' : A0Var M → ℝ} {b : Bo (side M 0)} (h1 : lamz P z b.1 = lamz P z' b.1) (h2 : lamz P z (b.1 + ev _ b.2) = lamz P z' (b.1 + ev _ b.2)) (h3 : z (Sum.inr b) = z' (Sum.inr b)) : tz P z b = tz P z' b := by
  have e : ∀ x : Si (side M 0), lamz P z x = lamz P z' x → sgc (P.rho + z (Sum.inl x)) = sgc (P.rho + z' (Sum.inl x)) := fun x h => by
    apply Circle.coe_injective
    rw [← lam_pos, ← lam_pos, h]
  exact congrArg (fun c : Circle => Complex.arg (c : ℂ)) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (e _ h1) (congrArg (fun r : ℝ => Circle.exp (P.p.eh 0 * r)) h3)) (e _ h2))

/-- **the reference for one state.** -/
theorem core (H : Sn P k gM δ₀ K PL Bb) {s : Sys (Si (side M g.N))} (hs : SysH g.N 0 gM s) (ω₀ : s.Om) {U S : Fam g} (hU : IsFam g U) (hS : S ⊆ U) (hL : ∀ (c : Str g.p) (x : Si (side M 0)), 0 < g.N → x ∈ deepS {c} 0 → x ∈ RR {c} 0) {z : A0Var M → ℝ}
    (hz : P.OKz K U (conf (P.p.eh 0) P.rho z)) (zz : s.Om → A0Var M → ℝ) (Z : ∀ ω, Zs U S z (zz ω) PL) {σ₁ B₁ : ℝ} (h1 : P.p.eh 0 * Bb ≤ σ₁) (h2 : σ₁ ≤ k.c₁) (h3 : 0 ≤ B₁) (h4 : P.p.eh 0 * B₁ ≤ σ₁) (h5 : δ₀ + k.Cm * σ₁ ≤ 3 / 4)
    (hr : ∀ u, (∀ ω ω', zz ω u = zz ω' u) ∨ (∀ c ∈ S, own u ∉ c.WW g) ∧ ∀ x : Si (side M g.N), prj g.N 0 x = own u → s.NB x (fun ω => ((zz ω u : ℝ) : ℂ)) B₁)
    {q : Si (side M 0)} (hq : ∀ x, dT x q ≤ P.rh 0 → x ∉ dpS S 0) :
    ∃ (lam : Si (side M 0) → ℝ) (F : s.Om → FF M g.N), FBd g.N 0 s F (δ₀ + k.Cm * σ₁) ∧
      (∀ ω (p : Pl (side M g.N)), dT (prj g.N 0 p.1) q ≤ P.rh 0 / 2 → ‖cur (F ω).α p‖ ≤ P.Omg K 0 * (1 / 25 : ℝ) ^ (g.N - 0)) ∧ ∀ ω, P.IsRef 0 (F ω) (conf (P.p.eh 0) P.rho (zz ω)) lam q (P.rh 0) := by
  have he := eh_pos H.B
  have hu0 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - 0) := by positivity
  have hD : 0 ≤ 2 * K * P.pk 1 / δ₀ := div_nonneg (mul_nonneg (mul_nonneg zero_le_two H.hK) H.pk) H.d0.le
  have hBb : 0 ≤ Bb := le_trans (add_nonneg H.PL0 hD) H.b2
  have hτ : 0 ≤ P.p.eh 0 * Bb := mul_nonneg he.le hBb
  have hrp : 0 ≤ P.rho := H.PL0.trans H.PLr
  -- the gauge function does not depend on the parameters
  have hl : ∀ ω x, lamz P (zz ω) x = if ∃ c ∈ S, x ∈ c.RN g.N g.bx g.ρf then lamz P z x else 0 := fun ω x => by
    split_ifs with hc
    · obtain ⟨c, hc, hx⟩ := hc
      unfold lamz
      rw [(Z ω).h1 (Sum.inl x) ⟨c, hc, SbP.RN_WW c hx⟩]
    · push Not at hc
      exact if_pos (pos_of H (Z ω) hc)
  have eps_e : P.p.eps 0 = (1 / 5 : ℝ) ^ (g.N - 0) * P.p.eh 0 := (AdS.eps_eh P.p 0).symm
  have hw1 : 1 ≤ g.ρw := by have := H.rw; have := g.r_pos; omega
  have dd : ∀ ω x, dT x q ≤ P.rh 0 → |dz P (zz ω) x| ≤ P.p.eh 0 * Bb * (1 / 5 : ℝ) ^ (g.N - 0) := fun ω x hx =>
    (dz_le H.B.he (dev_le H hU hS hL hz (Z ω) (hq x hx))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.b2 he.le) hu0.le)
  have dt : ∀ ω (b : Bo (side M 0)), dT b.1 q ≤ P.rh 0 → dT (b.1 + ev _ b.2) q ≤ P.rh 0 → |tz P (zz ω) b| ≤ P.p.eh 0 * Bb := fun ω b hb hb' => ang_le H hU hS hL hz (Z ω) (hq _ hb) (hq _ hb')
  obtain ⟨F, f1, f2, f3⟩ := ref_lab H.B hs zz (fun x => if ∃ c ∈ S, x ∈ c.RN g.N g.bx g.ρf then lamz P z x else 0) q (P.rh 0) (hτ.trans h1) h2 hτ H.t1 (fun ω x _ => hl ω x)
    (fun x hx => by
      rcases hr (Sum.inl (prj g.N 0 x)) with hc | ⟨hc, hn⟩
      · have e : ∀ ω, dz P (zz ω) (prj g.N 0 x) = dz P (zz ω₀) (prj g.N 0 x) := fun ω => by unfold dz; rw [hc ω ω₀]
        refine ((Sys.NB.const (s := s) x _).congr fun ω => by rw [e ω]).mono ?_
        rw [AdS.nr]
        exact (dd ω₀ _ hx).trans (mul_le_mul_of_nonneg_right h1 hu0.le)
      · refine (((hn x rfl).const_mul (P.p.eps 0 : ℂ)).congr fun ω => ?_).mono ?_
        · have h6 := pos_of H (Z ω) (x := prj g.N 0 x) fun c hc' h => hc c hc' (SbP.RN_WW c h)
          unfold dz
          rw [abs_of_nonneg h6, add_sub_cancel_left, Complex.ofReal_mul]
        · rw [AdS.nr, abs_of_pos (AdS.eps_pos H.B.he), eps_e]
          calc _ = P.p.eh 0 * B₁ * (1 / 5 : ℝ) ^ (g.N - 0) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h4 hu0.le)
    (fun x μ hx hx' => by
      rcases hr (Sum.inr (prj g.N 0 x, μ)) with hc | ⟨hc, hn⟩
      · have e : ∀ ω, tz P (zz ω) (prj g.N 0 x, μ) = tz P (zz ω₀) (prj g.N 0 x, μ) := fun ω => tz_cg ((hl ω _).trans (hl ω₀ _).symm) ((hl ω _).trans (hl ω₀ _).symm) (hc ω ω₀)
        refine ((Sys.NB.const (s := s) x _).congr fun ω => by rw [e ω]).mono ?_
        rw [AdS.nr, abs_mul, abs_of_pos hu0, mul_comm]
        exact mul_le_mul_of_nonneg_right ((dt ω₀ (prj g.N 0 x, μ) hx hx').trans h1) hu0.le
      · refine (((hn x rfl).const_mul (((1 / 5 : ℝ) ^ (g.N - 0) * P.p.eh 0 : ℝ) : ℂ)).congr fun ω => ?_).mono ?_
        · have h6 := pos_of H (Z ω) (x := prj g.N 0 x) fun c hc' h => hc c hc' (SbP.RN_WW c h)
          have h7 := pos_of H (Z ω) (x := prj g.N 0 x + ev _ μ) fun c hc' h => hc c hc' (WW_of c h ((MiP.dT_ev1 _ _).trans hw1))
          have h8 := (Z ω).h2 (Sum.inr (prj g.N 0 x, μ)) fun c hc' h => hc c hc' (SbP.RN_WW c h)
          rw [tz_eq h6 h7 (by rw [abs_mul, abs_of_pos he]; exact (mul_le_mul_of_nonneg_left h8 he.le).trans H.PL3)]
          exact cst3 _ _ _
        · rw [AdS.nr, abs_of_pos (by positivity)]
          calc _ = P.p.eh 0 * B₁ * (1 / 5 : ℝ) ^ (g.N - 0) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h4 hu0.le) dd dt
  refine ⟨_, F, f1, fun ω p hp => ?_, f2⟩
  rcases H.cu with hc | ⟨hN, hc⟩
  · exact (f3 ω p).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · have h6 := cur_top hN (f2 ω) (TaP.fbd_pt f1 ω) h5 (fun p' _ => pl_le H hN hS hz (Z ω) p') H.rh4 p hp
    have h7 : (1 / 25 : ℝ) ^ (g.N - 0) = 1 := by rw [Nat.sub_zero]; exact (congrArg (fun m => (1 / 25 : ℝ) ^ m) hN).trans (pow_zero _)
    rw [h7, mul_one]
    exact h6.trans hc

end
end StF
end PaperLean

/-! # Part 6: the families of the start are admissible -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace StF

noncomputable section

open NewLeanP5 (cd dT A0Var own)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM : ℝ} {δ₀ K PL Bb cR : ℝ}

/-- the numbers of the claim. -/
structure Sm (P : RPar g) (k : MinC) (gM δ₀ K PL Bb cR : ℝ) : Prop extends Sn P k gM δ₀ K PL Bb where
  c1 : Real.sqrt (P.p.eh 0) + P.p.eh 0 * Bb ≤ k.c₁
  c2 : δ₀ + k.Cm * (Real.sqrt (P.p.eh 0) + P.p.eh 0 * Bb) ≤ cR
  c3 : δ₀ + k.Cm * (Real.sqrt (P.p.eh 0) + P.p.eh 0 * Bb) ≤ 3 / 4
  us : δ₀ + k.Cm * (P.p.eh 0 * Bb) ≤ P.Usz K 0
  lay : ∀ (c : Str g.p) (x : Si (side M 0)), 0 < g.N → x ∈ deepS {c} 0 → x ∈ RR {c} 0
  okw : ∀ (U S : Fam g), IsFam g U → S ⊆ U → ∀ (w : Wd M) (Y Y' : Yy (side M 0)), (∀ x, (∃ z ∈ RR S 0, dT x z ≤ 4 * P.rh 0) → agr Y Y' x) → P.OKw K U w g.N 0 Y → P.OKw K S w g.N 0 Y'

theorem agr_lab {n : ℕ} [NeZero n] {e ρ : ℝ} {z z' : A0Var n → ℝ} {x : Si n} (h : ∀ u, own u = x → z u = z' u) : agr (conf e ρ z) (conf e ρ z') x := by
  refine ⟨?_, fun μ => ?_⟩
  · show ((ρ + z (Sum.inl x) : ℝ) : ℂ) = ((ρ + z' (Sum.inl x) : ℝ) : ℂ)
    rw [h (Sum.inl x) rfl]
  · show Circle.exp (e * z (Sum.inr (x, μ))) = Circle.exp (e * z' (Sum.inr (x, μ)))
    rw [h (Sum.inr (x, μ)) rfl]

theorem mem_lab' (T : Finset (Si M)) (u : A0Var M) : u ∈ ShipGas.lab T ↔ own u ∈ T := by simp [ShipGas.lab]

theorem zs_all {U : Fam g} {z : A0Var M → ℝ} (h : ∀ u, u ∉ U.biUnion (fun c => ShipGas.lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ PL) : Zs U U z z PL :=
  ⟨fun _ _ => rfl, fun u hu => h u fun hu' => by
    obtain ⟨c, hc, hu'⟩ := Finset.mem_biUnion.1 hu'
    exact hu c hc ((mem_lab' _ _).1 hu')⟩

theorem Sm.Bb0 (H : Sm P k gM δ₀ K PL Bb cR) : 0 ≤ P.p.eh 0 * Bb :=
  mul_nonneg (eh_pos H.B).le (le_trans (add_nonneg H.PL0 (div_nonneg (mul_nonneg (mul_nonneg zero_le_two H.hK) H.pk) H.d0.le)) H.b2)

/-- **the first part**: no parameters, the regions are present. -/
theorem adm_pt (H : Sm P k gM δ₀ K PL Bb cR) {U : Fam g} (hU : IsFam g U) {w : Wd M} {z : A0Var M → ℝ} (h : ∀ u, u ∉ U.biUnion (fun c => ShipGas.lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ PL)
    (hw : P.OKw K U w g.N 0 (conf (P.p.eh 0) P.rho z)) (hz : P.OKz K U (conf (P.p.eh 0) P.rho z)) :
    P.Adm K cR 1 0 (SysPt _) U ∅ w (fun _ _ => conf (P.p.eh 0) P.rho z) ∧ P.RefU K 0 U (conf (P.p.eh 0) P.rho z) := by
  have hCm := k.Cm_le
  have hs0 := Real.sqrt_nonneg (P.p.eh 0)
  have hB0 := H.Bb0
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  have key : ∀ q, (∀ x, dT x q ≤ P.rh 0 → x ∉ dpS U 0) → _ := fun q hq => core H.toSn (s := SysPt _) (MiP.sysPt_H H.B.hg) ω₀ hU (Finset.Subset.refl U) H.lay hz (fun _ => z) (fun _ => zs_all h) (σ₁ := P.p.eh 0 * Bb) (B₁ := 0) le_rfl H.t1 le_rfl (by rw [mul_zero]; exact hB0)
    (le_trans (by nlinarith [mul_nonneg (zero_le_one.trans hCm) hs0]) H.c3) (fun u => Or.inl fun _ _ => rfl) hq
  constructor
  · refine ⟨fun ω k₁ k₂ c => absurd c.2 (Finset.notMem_empty _), fun ω ω' k₁ x _ => ⟨rfl, fun _ => rfl⟩, fun k₁ q hq => ?_, fun ω k₁ => by rw [AdS.stK_nil]; exact hw⟩
    rw [AdS.stK_nil] at hq
    obtain ⟨lam, F, f1, f2, f3⟩ := key q hq
    refine ⟨lam, F, MiP.FBd.mono' f1 ?_, fun ω p hp => ?_, f3⟩
    · rw [one_mul]; exact le_trans (by nlinarith [mul_nonneg (zero_le_one.trans hCm) hs0]) H.c2
    · rw [one_mul]; exact f2 ω p hp
  · intro q hq
    obtain ⟨lam, F, f1, f2, f3⟩ := key q hq
    exact ⟨lam, F ω₀, f3 ω₀, AdS.pt_all (MiP.FBd.mono' f1 H.us) ω₀, f2 ω₀⟩

/-- the weight of one switch over its cube. -/
theorem sw_wt {Z : Finset (NewLeanP5.Cube M)} {a : ↥Z → ℝ} {r : ℝ} {ha : ∀ q, 1 ≤ a q} {hr : 0 ≤ r} (q : ↥Z) {x : Si (side M g.N)} (hx : prj g.N 0 x = q.1) :
    (swL (g := g) 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a r (fun q => ovC_ne q.1) ha hr).wt x {q} = a q := by
  have h0 : x ∈ ovC (g := g) q.1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, (ShQ.up_prj (Nat.zero_le g.N) x).symm.trans hx⟩
  have h1 : NewLeanP5.dT x x = 0 := MiP.dT_self x
  have h2 : netp dT (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) x {q} = 0 := by
    refine Nat.le_zero.1 ((ShQ.netp_one (z := x) ?_).trans h1.le)
    rw [if_pos ⟨x, h0⟩]; exact h0
  show (∏ i ∈ {q}, a i) * Real.exp (r * (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT _ x {q} : ℝ)) = _
  rw [h2, Finset.prod_singleton, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]

/-- a function of one switch. -/
theorem nb_sw {Z : Finset (NewLeanP5.Cube M)} {a : ↥Z → ℝ} {r : ℝ} {ha : ∀ q, 1 ≤ a q} {hr : 0 ≤ r} (q : ↥Z) {x : Si (side M g.N)} (hx : prj g.N 0 x = q.1) (f : (↥Z → Bool) → ℝ) {B : ℝ} (hB : ∀ b, |f b| ≤ B) (hf : ∀ b b', b q = b' q → f b = f b') :
    (swL (g := g) 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a r (fun q => ovC_ne q.1) ha hr).swi.NB x (fun b => ((f b : ℝ) : ℂ)) (a q * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => false)
  let s := (swL (g := g) 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a r (fun q => ovC_ne q.1) ha hr).swi
  have h1 := Sys.NB.of_reads (s := s) x ({q} : Finset ↥Z) (F := fun b => ((f b : ℝ) : ℂ)) (M := B) hB0 (fun b b' hb => congrArg _ (hf b b' (hb q (Finset.mem_singleton_self _)))) fun b => by rw [AdS.nr]; exact hB b
  exact h1.mono (mul_le_mul_of_nonneg_right (sw_wt (g := g) (a := a) (r := r) (ha := ha) (hr := hr) q hx).le hB0)

theorem agr_lab0 {e ρ : ℝ} {z z' : A0Var M → ℝ} {x : NewLeanP5.Cube M} (h : ∀ u : A0Var M, own u = x → z u = z' u) : agr (n := side M 0) (conf (n := side M 0) e ρ z) (conf (n := side M 0) e ρ z') x := agr_lab (n := M) h

/-- the labels of a state. -/
def zst (J : Fam g) (Z : Finset (NewLeanP5.Cube M)) (z : A0Var M → ℝ) (b : ↥Z → Bool) (κ₁ : ↥J → Bool) (u : A0Var M) : ℝ :=
  if (∃ c : ↥J, κ₁ c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ own u = q.1 then 0 else z u

theorem zst_cg {J : Fam g} {Z : Finset (NewLeanP5.Cube M)} {z : A0Var M → ℝ} {b b' : ↥Z → Bool} {κ₁ κ₂ : ↥J → Bool} {u : A0Var M}
    (h1 : (∃ c : ↥J, κ₁ c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) ↔ ∃ c : ↥J, κ₂ c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) (h2 : (∃ q : ↥Z, b q = false ∧ own u = q.1) ↔ ∃ q : ↥Z, b' q = false ∧ own u = q.1) :
    zst J Z z b κ₁ u = zst J Z z b' κ₂ u := by
  have h := or_congr h1 h2
  unfold zst
  by_cases h3 : (∃ c : ↥J, κ₁ c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ own u = q.1
  · rw [if_pos h3, if_pos (h.1 h3)]
  · rw [if_neg h3, if_neg fun h4 => h3 (h.2 h4)]

theorem mem_of {T : Finset (Si M)} {u : A0Var M} {x : NewLeanP5.Cube M} (hu : own u = x) (h : u ∈ ShipGas.lab T) : x ∈ T := by subst hu; exact (mem_lab' _ _).1 h
theorem of_mem {T : Finset (Si M)} {u : A0Var M} {x : NewLeanP5.Cube M} (hu : own u = x) (h : x ∈ T) : own u ∈ T := by subst hu; exact h

theorem zs_st {K₁ J : Fam g} (hU : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J) {Z : Finset (NewLeanP5.Cube M)} (hZ : ∀ c ∈ K₁ ∪ J, Disjoint Z (c.WW g)) {z : A0Var M → ℝ} (hPL : 0 ≤ PL) (h : ∀ u, u ∉ (K₁ ∪ J).biUnion (fun c => ShipGas.lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ PL) (b : ↥Z → Bool) (κ₁ : ↥J → Bool) :
    Zs (K₁ ∪ J) (stK K₁ J κ₁) z (zst J Z z b κ₁) PL := by
  have hS := VeP.stK_sub K₁ J κ₁
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨c, hc, hw⟩ := hu
    refine if_neg ?_
    rintro (⟨c', hk, hu'⟩ | ⟨q, hq, hu'⟩)
    · have e := WW_one hU (hS hc) (Finset.mem_union_right _ c'.2) hw (SbP.RN_WW c'.1 ((mem_lab' _ _).1 hu'))
      subst e
      rcases AdS.mem_stK.1 hc with h1 | ⟨c'', h1, h2⟩
      · exact Finset.disjoint_left.1 hdis h1 c'.2
      · rw [Subtype.ext h2] at h1
        rw [h1] at hk; exact absurd hk (by decide)
    · exact Finset.disjoint_left.1 (hZ c (hS hc)) q.2 (hu' ▸ hw)
  · by_cases hc : (∃ c : ↥J, κ₁ c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ own u = q.1
    · unfold zst; rw [if_pos hc, abs_zero]; exact hPL
    · unfold zst; rw [if_neg hc]
      refine h u fun hu' => ?_
      obtain ⟨c, hc', hu'⟩ := Finset.mem_biUnion.1 hu'
      have h1 := (mem_lab' _ _).1 hu'
      rcases Finset.mem_union.1 hc' with h2 | h2
      · exact hu c (AdS.mem_stK.2 (Or.inl h2)) h1
      · cases h3 : κ₁ ⟨c, h2⟩ with
        | true => exact hu c (AdS.mem_stK.2 (Or.inr ⟨⟨c, h2⟩, h3, rfl⟩)) h1
        | false => exact hc (Or.inl ⟨⟨c, h2⟩, h3, hu'⟩)

/-- near the removed sites of the state the labels are those of `z`. -/
theorem near_WW (H : Sn P k gM δ₀ K PL Bb) {S : Fam g} (hS : IsFam g S) {x : Si (side M 0)} (hx : ∃ z ∈ RR S 0, dT x z ≤ 4 * P.rh 0) : ∃ c ∈ S, x ∈ c.WW g := by
  obtain ⟨y, hy, hd⟩ := hx
  rw [GeP.RR_union hS (Nat.zero_le _), Finset.mem_biUnion] at hy
  obtain ⟨c, hc, hy⟩ := hy
  exact ⟨c, hc, WW_of c (RR_RN c hy) (by rw [H.rw, ← H.rh]; exact hd)⟩

/-- **the second part**: switches for the regions of `J` and for the labels over the cubes of `Z`. -/
theorem adm_sw (H : Sm P k gM δ₀ K PL Bb cR) {K₁ J : Fam g} (hU : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J) {w : Wd M} {z : A0Var M → ℝ} (h : ∀ u, u ∉ (K₁ ∪ J).biUnion (fun c => ShipGas.lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ PL)
    (hw : P.OKw K (K₁ ∪ J) w g.N 0 (conf (P.p.eh 0) P.rho z)) (hz : P.OKz K (K₁ ∪ J) (conf (P.p.eh 0) P.rho z)) {Z : Finset (NewLeanP5.Cube M)} (hZ : ∀ c ∈ K₁ ∪ J, Disjoint Z (c.WW g)) {a : ↥Z → ℝ} {r : ℝ} (hrg : r ≤ gM)
    (ha : ∀ q, 1 ≤ a q) (hr : 0 ≤ r) (haz : ∀ (q : ↥Z) u, own u = q.1 → a q * |z u| ≤ (Real.sqrt (P.p.eh 0))⁻¹) :
    P.Adm K cR 1 0 (swL (g := g) 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a r (fun q => ovC_ne q.1) ha hr).swi K₁ J w (fun b κ₁ => conf (P.p.eh 0) P.rho (zst J Z z b κ₁)) := by
  have he := eh_pos H.B
  have hCm := k.Cm_le
  have hs0 := Real.sqrt_pos.2 he
  have hB0 := H.Bb0
  have hZs := fun b κ₁ => zs_st hU hdis hZ H.PL0 h b κ₁
  have hsub := fun κ₁ => VeP.stK_sub K₁ J κ₁
  have hSf := fun κ₁ => SbP.isFam_sub hU (hsub κ₁)
  have hsys : SysH g.N 0 gM (swL (g := g) 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a r (fun q => ovC_ne q.1) ha hr).swi :=
    CoP.sys_mono (netWts_lip (d := dT) a _ (fun q => ovC_ne q.1) ha _ fun _ => Bool) hrg
  refine ⟨fun b κ₁ κ₂ c hk x hx => agr_lab0 fun u hu => ?_, fun b b' κ₁ x hx => agr_lab0 fun u hu => ?_, fun κ₁ q hq => ?_, fun b κ₁ => ?_⟩
  · -- (A1)
    have hx' : x ∉ c.1.RN g.N g.bx g.ρf := fun h' => by
      have h1 := hx x ((mem_ov0 c.1 x).2 h')
      rw [MiP.dT_self] at h1
      exact Nat.not_lt_zero _ h1
    have e : (∃ c' : ↥J, κ₁ c' = false ∧ u ∈ ShipGas.lab (c'.1.RN g.N g.bx g.ρf)) ↔ ∃ c' : ↥J, κ₂ c' = false ∧ u ∈ ShipGas.lab (c'.1.RN g.N g.bx g.ρf) := by
      constructor
      · rintro ⟨c', h1, h2⟩
        have hn : c' ≠ c := fun e => by subst e; exact hx' (mem_of hu h2)
        exact ⟨c', by rw [← hk c' hn]; exact h1, h2⟩
      · rintro ⟨c', h1, h2⟩
        have hn : c' ≠ c := fun e => by subst e; exact hx' (mem_of hu h2)
        exact ⟨c', by rw [hk c' hn]; exact h1, h2⟩
    exact zst_cg e Iff.rfl
  · -- (A2)
    obtain ⟨c, hc, hxc⟩ := near_WW H.toSn (hSf κ₁) hx
    have hu' : ∃ c ∈ stK K₁ J κ₁, own u ∈ c.WW g := ⟨c, hc, of_mem hu hxc⟩
    exact ((hZs b κ₁).h1 u hu').trans ((hZs b' κ₁).h1 u hu').symm
  · -- (A3)
    obtain ⟨lam, F, f1, f2, f3⟩ := core H.toSn hsys (fun _ => false) hU (hsub κ₁) H.lay hz (fun b => zst J Z z b κ₁) (fun b => hZs b κ₁) (σ₁ := Real.sqrt (P.p.eh 0) + P.p.eh 0 * Bb) (B₁ := (Real.sqrt (P.p.eh 0))⁻¹) (by linarith) H.c1 (by positivity)
      (by
        have e : P.p.eh 0 * (Real.sqrt (P.p.eh 0))⁻¹ = Real.sqrt (P.p.eh 0) := by
          rw [← div_eq_mul_inv, Real.div_sqrt]
        rw [e]; linarith) H.c3 (fun u => by
        by_cases hu : own u ∈ Z
        · right
          refine ⟨fun c hc hc' => Finset.disjoint_left.1 (hZ c (hsub κ₁ hc)) hu hc', fun x hx => ?_⟩
          have h1 : |z u| ≤ (Real.sqrt (P.p.eh 0))⁻¹ := by
            have h2 := haz ⟨own u, hu⟩ u rfl
            exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (ha _)) h2
          refine (nb_sw (g := g) ⟨own u, hu⟩ hx (fun b => zst J Z z b κ₁ u) (B := |z u|) (fun b => ?_) fun b b' e => ?_).mono (haz ⟨own u, hu⟩ u rfl)
          · unfold zst
            split_ifs
            · rw [abs_zero]; exact abs_nonneg _
            · exact le_rfl
          · have e' : (∃ q : ↥Z, b q = false ∧ own u = q.1) ↔ ∃ q : ↥Z, b' q = false ∧ own u = q.1 := by
              constructor
              · rintro ⟨q, h3, h4⟩
                have e5 : q = ⟨own u, hu⟩ := Subtype.ext h4.symm
                exact ⟨q, by rw [e5, ← e, ← e5]; exact h3, h4⟩
              · rintro ⟨q, h3, h4⟩
                have e5 : q = ⟨own u, hu⟩ := Subtype.ext h4.symm
                exact ⟨q, by rw [e5, e, ← e5]; exact h3, h4⟩
            exact zst_cg Iff.rfl e'
        · left
          intro b b'
          have e : ∀ b : ↥Z → Bool, ¬ ∃ q : ↥Z, b q = false ∧ own u = q.1 := fun b => by
            rintro ⟨q, -, h4⟩
            exact hu (h4 ▸ q.2)
          exact zst_cg Iff.rfl ⟨fun h => absurd h (e b), fun h => absurd h (e b')⟩) hq
    refine ⟨lam, F, MiP.FBd.mono' f1 (by rw [one_mul]; exact H.c2), fun ω p hp => ?_, f3⟩
    rw [one_mul]; exact f2 ω p hp
  · -- (A4)
    refine H.okw _ _ hU (hsub κ₁) w _ _ (fun x hx => agr_lab0 fun u hu => ?_) hw
    obtain ⟨c, hc, hxc⟩ := near_WW H.toSn (hSf κ₁) hx
    exact ((hZs b κ₁).h1 u ⟨c, hc, of_mem hu hxc⟩).symm

end
end StF
end PaperLean

/-! # Part 7: the numbers, the claim -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace StF

noncomputable section

open NewLeanP5 (cd dT A0Var own)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

theorem LL_one_le (hP : P.Good A K cR 1) : P.LL 1 ≤ P.LL 0 + 1 := by
  rw [GeP.LL_eq hP 1, GeP.LL_eq hP 0]
  have h1 := GeP.log_sqrt5
  have h2 : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (Real.one_le_sqrt.2 (by norm_num))
  have h3 : ((g.N - 0 : ℕ) : ℝ) ≤ ((g.N - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show g.N - 0 ≤ g.N - 1 + 1 by omega)
  nlinarith

theorem LL_one_ge (hP : P.Good A K cR 1) : P.LL 0 ≤ P.LL 1 := by
  rw [GeP.LL_eq hP 1, GeP.LL_eq hP 0]
  have h2 : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (Real.one_le_sqrt.2 (by norm_num))
  have h3 : ((g.N - 1 : ℕ) : ℝ) ≤ ((g.N - 0 : ℕ) : ℝ) := by exact_mod_cast (show g.N - 1 ≤ g.N - 0 by omega)
  nlinarith

theorem LL_one_eq (hP : P.Good A K cR 1) (hN : g.N = 0) : P.LL 1 = P.LL 0 := by
  rw [GeP.LL_eq hP 1, GeP.LL_eq hP 0]
  rw [show g.N - 1 = g.N - 0 by omega]

/-- the constant of the data. -/
def Cb (K Ct δ₀ : ℝ) : ℝ := 7 * (Ct + 512 * K) / δ₀ ^ 2

theorem bb2 {p t d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hp : 0 ≤ p) (ht : 0 ≤ t) (h : 7 * (p + t) ≤ d ^ 2 * B) : p + t / d ≤ B ∧ 2 * (t + 2 * (p + t / d)) ≤ d * B := by
  obtain ⟨q, hq⟩ : ∃ q, q = t / d := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hqd : t = q * d := by rw [hq, div_mul_cancel₀ _ hd.ne']
  rw [← hq]
  have hd2 : d ^ 2 ≤ d := by rw [pow_two]; exact mul_le_of_le_one_left hd.le hd1
  have a1 : d ^ 2 * p ≤ 1 * p := mul_le_mul_of_nonneg_right (hd2.trans hd1) hp
  have a2 : d ^ 2 * q ≤ d * q := mul_le_mul_of_nonneg_right hd2 hq0
  have a3 : d * p ≤ 1 * p := mul_le_mul_of_nonneg_right hd1 hp
  have a4 : 0 ≤ d * q := mul_nonneg hd.le hq0
  constructor
  · have h5 : d ^ 2 * (p + q) ≤ d ^ 2 * B := by
      refine le_trans ?_ h
      rw [hqd]; linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  · have h5 : d * (2 * (t + 2 * (p + q))) ≤ d * (d * B) := by
      refine le_trans ?_ (h.trans (le_of_eq (by ring)))
      rw [hqd]
      have e : d * (2 * (q * d + 2 * (p + q))) = 2 * (d ^ 2 * q) + 4 * (d * p) + 4 * (d * q) := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left h5 hd

theorem k6 {K r : ℝ} (hK : 2 ≤ K) (hr : 1 ≤ r) : 2 * K + 4 ≤ K ^ 6 * r := by
  have a1 : K ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have a3 : 2 * 2 ≤ K * K := mul_le_mul hK hK (by norm_num) (by linarith)
  have a2 : K * (2 * 2) ≤ K * (K * K) := mul_le_mul_of_nonneg_left a3 (by linarith)
  have a4 : K ^ 3 = K * (K * K) := by ring
  have a5 : K ^ 6 ≤ K ^ 6 * r := le_mul_of_one_le_right (by positivity) hr
  linarith

set_option maxHeartbeats 1000000 in
/-- **the numbers** from good parameters and `l` large. -/
theorem sm_of {k : MinC} {gM δ₀ Ct ε : ℝ} (hA : A.OK) (hk : A.k = k) (hgM : A.gM = gM) (hP : P.Good A K cR 1) (hK : 2 ≤ K) (hδ : 0 < δ₀) (hx : P.p.xh 0 = δ₀) (h1 : δ₀ ≤ 1) (h2 : δ₀ ≤ k.c₂) (h3 : δ₀ ≤ k.c₀ / 5) (h4 : δ₀ ≤ cR / 2) (hcR : cR ≤ 3 / 4)
    (hCt : 1 ≤ Ct) (hε : 0 < ε) (e1 : ε ≤ k.c₁) (e2 : k.Cm * ε ≤ cR / 2) (e3 : k.Cm * ε ≤ δ₀) (l1 : 1 ≤ P.LL 0) (l2 : Ct ≤ P.LL 0) (l3 : 2 * k.Cm * Cb K Ct δ₀ ≤ P.LL 0)
    (l4 : Cb K Ct δ₀ * (P.LL 0 ^ 8 * Real.exp (-(P.LL 0 * 1))) ≤ ε / 2) (l5 : 1 * (P.LL 0 ^ 0 * Real.exp (-(P.LL 0 * (1 / 2)))) ≤ ε / 2)
    (hG : 0 < g.N → ∃ cs, AdS.Gd P k gM cs) : Sm P k gM δ₀ K (P.PL Ct) (Cb K Ct δ₀ * P.LL 0 ^ 8) cR := by
  set L := P.LL 0 with hL
  have hCm := k.Cm_le
  have hE : P.p.eh 0 = Real.exp (-L) := ScP.eh_exp hP 0
  have he : 0 < P.p.eh 0 := by rw [hE]; exact Real.exp_pos _
  have hsq : Real.sqrt (P.p.eh 0) = Real.exp (-(L * (1 / 2))) := by
    rw [hE, show -L = -(L * (1 / 2)) + -(L * (1 / 2)) by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hεδ : ε ≤ δ₀ := le_trans (le_mul_of_one_le_left hε.le hCm) e3
  have l4' : P.p.eh 0 * (Cb K Ct δ₀ * L ^ 8) ≤ ε / 2 := by
    refine le_trans (le_of_eq ?_) l4
    rw [hE, mul_one]; ring
  have l5' : Real.sqrt (P.p.eh 0) ≤ ε / 2 := by
    rw [hsq]; simpa using l5
  have hd2 : δ₀ ^ 2 ≤ 1 := pow_le_one₀ hδ.le h1
  have hCb : 0 ≤ Cb K Ct δ₀ := by unfold Cb; positivity
  have hB0 : 0 ≤ Cb K Ct δ₀ * L ^ 8 := by positivity
  have hEB : 0 ≤ P.p.eh 0 * (Cb K Ct δ₀ * L ^ 8) := by positivity
  have hs0 := Real.sqrt_nonneg (P.p.eh 0)
  -- the thresholds
  have hL1 : P.LL 1 ≤ 2 * L := by have := LL_one_le hP; linarith
  have hL1' : 0 ≤ P.LL 1 := by have := LL_one_ge hP; linarith
  have hpk : P.pk 1 ≤ 256 * L ^ 8 := by
    unfold RPar.pk
    calc P.LL 1 ^ 8 ≤ (2 * L) ^ 8 := pow_le_pow_left₀ hL1' hL1 8
      _ = _ := by ring
  have hpk0 : 0 ≤ P.pk 1 := by unfold RPar.pk; positivity
  have hPL : P.PL Ct ≤ Ct * L ^ 8 := by
    unfold RPar.PL RPar.Pw
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (by norm_num)) (by linarith)
  have hPL0 : 0 ≤ P.PL Ct := by unfold RPar.PL RPar.Pw; positivity
  have hT0 : 0 ≤ 2 * K * P.pk 1 := by positivity
  have hsum : 7 * (P.PL Ct + 2 * K * P.pk 1) ≤ δ₀ ^ 2 * (Cb K Ct δ₀ * L ^ 8) := by
    have e : δ₀ ^ 2 * (Cb K Ct δ₀ * L ^ 8) = 7 * (Ct * L ^ 8) + 7 * (512 * K * L ^ 8) := by unfold Cb; field_simp
    rw [e]
    have h5 : 2 * K * P.pk 1 ≤ 512 * K * L ^ 8 := by
      calc 2 * K * P.pk 1 ≤ 2 * K * (256 * L ^ 8) := mul_le_mul_of_nonneg_left hpk (by linarith)
        _ = _ := by ring
    linarith
  obtain ⟨b2, b3⟩ := bb2 hδ h1 hPL0 hT0 hsum
  have hTd0 : 0 ≤ 2 * K * P.pk 1 / δ₀ := by positivity
  have hPB : P.PL Ct ≤ Cb K Ct δ₀ * L ^ 8 := by linarith
  have hPE : P.p.eh 0 * P.PL Ct ≤ ε / 2 := (mul_le_mul_of_nonneg_left hPB he.le).trans l4'
  have hrho : P.rho = δ₀ / P.p.eh 0 := by unfold RPar.rho; rw [hx]
  have hrh1 : P.rh 0 = g.r := hP.rh_zero.1.trans hP.rh_zero.2.symm
  have hrh25 : 25 ≤ P.rh 0 := by
    have a1 := g.r_pos
    exact Nat.le_of_dvd (by rw [hrh1]; omega) (hP.rh_dvd 0)
  have hB : Bv P k gM δ₀ := by
    subst hk; subst hgM
    exact ⟨by rw [hP.hδ, hP.hMc]; exact hA.F1, by rw [hP.hδ, hP.hMc]; exact hA.F3, hA.gM_pos.le, hP.div, hP.x_pos, hP.e_pos, hx, h2, h3⟩
  have hK6 : 2 ≤ K ^ 6 := by
    have : K ^ 1 ≤ K ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hsig : k.Cm * (Real.sqrt (P.p.eh 0) + P.p.eh 0 * (Cb K Ct δ₀ * L ^ 8)) ≤ k.Cm * ε := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsig2 : k.Cm * (P.p.eh 0 * (Cb K Ct δ₀ * L ^ 8)) ≤ k.Cm * ε := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hpk00 : P.pk 0 = L ^ 8 := rfl
  refine { B := hB, hK := by linarith, pk := hpk0, PL0 := hPL0, PLr := ?_, PL3 := by linarith, sq := ?_, d0 := hδ, b2 := b2, b3 := b3, t1 := by linarith, rw := hP.ρw_eq, rh := hrh1, rh4 := by omega, xh1 := by rw [hx]; exact h1, cu := ?_, c1 := by linarith, c2 := by linarith, c3 := by linarith, us := ?_, lay := ?_, okw := ?_ }
  · rw [hrho, le_div_iff₀ he, mul_comm]; linarith
  · rw [hx]; linarith
  · rcases Nat.eq_zero_or_pos g.N with h0 | h0
    · right
      refine ⟨h0, ?_⟩
      have e : P.pk 1 = L ^ 8 := by unfold RPar.pk; rw [LL_one_eq hP h0]
      have hr1 : (1 : ℝ) ≤ P.rh 0 := by exact_mod_cast (by omega : 1 ≤ P.rh 0)
      have h5 : 4 * P.PL Ct ≤ 4 * L ^ 8 := by
        have : P.PL Ct ≤ L * L ^ 4 := by unfold RPar.PL RPar.Pw; exact mul_le_mul_of_nonneg_right l2 (by positivity)
        have : L * L ^ 4 ≤ L ^ 8 := by rw [← pow_succ']; exact pow_le_pow_right₀ l1 (by norm_num)
        linarith
      have h6 : 2 * K + 4 ≤ K ^ 6 * P.rh 0 := k6 hK hr1
      unfold RPar.Omg
      rw [e, hpk00]
      calc P.p.eh 0 * (2 * K * L ^ 8 + 4 * P.PL Ct) ≤ P.p.eh 0 * ((2 * K + 4) * L ^ 8) := mul_le_mul_of_nonneg_left (by linarith) he.le
        _ ≤ P.p.eh 0 * (K ^ 6 * P.rh 0 * L ^ 8) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (by positivity)) he.le
        _ = _ := by ring
    · left
      have hr1 : L ≤ P.rh 0 := by
        have a1 := C1P.rh_lo hP (by linarith) h0 (Nat.zero_le _)
        have a2 : L ≤ K * L := le_mul_of_one_le_left (by linarith) (by linarith)
        exact a2.trans a1
      unfold RPar.Omg
      rw [hpk00]
      calc 2 * (k.Cm * (P.p.eh 0 * (Cb K Ct δ₀ * L ^ 8))) = 2 * k.Cm * Cb K Ct δ₀ * (P.p.eh 0 * L ^ 8) := by ring
        _ ≤ P.rh 0 * (P.p.eh 0 * L ^ 8) := mul_le_mul_of_nonneg_right (l3.trans hr1) (by positivity)
        _ ≤ K ^ 6 * (P.rh 0 * (P.p.eh 0 * L ^ 8)) := le_mul_of_one_le_left (by positivity) (by linarith)
        _ = _ := by ring
  · have h5 : δ₀ + k.Cm * ε ≤ 2 * δ₀ := by linarith
    unfold RPar.Usz
    rw [hx, hpk00]
    have h6 : 0 ≤ (P.rh 0 : ℝ) * Real.sqrt (P.p.eh 0) * L ^ 8 := by positivity
    calc _ ≤ 2 * δ₀ := by linarith
      _ ≤ K ^ 6 * δ₀ := mul_le_mul_of_nonneg_right hK6 hδ.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro c x h0 hx
    obtain ⟨cs, G⟩ := hG h0
    exact dps_RR G {c} h0 hx
  · intro U S hU hS w Y Y' H hO
    rcases Nat.eq_zero_or_pos g.N with h0 | h0
    · have : ∀ m, m = 0 → P.OKw K S w m 0 Y' := by rintro _ rfl; trivial
      exact this _ h0
    · obtain ⟨cs, G⟩ := hG h0
      exact okw_sub G (by omega) K hU hS w g.N 0 (by omega) Y Y' H hO

end
end StF

/-- **L14 (start).** -/
theorem startF [LamR] : StartF := by
  intro δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  obtain ⟨cH, CH, ν₀, -, -, -, -, γ₁, hγ₁, G1⟩ := C3P.st_all δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  refine ⟨γ₁, hγ₁, fun A hA hAδ hAM hAg hAk hAγ => ?_⟩
  obtain ⟨Cd, K₁, -, hK₁, G2⟩ := G1 A hA hAδ hAM hAg hAk hAγ 1 1 one_pos one_pos
  refine ⟨max K₁ 2, le_max_of_le_left hK₁, fun K hK => ?_⟩
  obtain ⟨cR₁, hcR₁, G3⟩ := G2 K ((le_max_left _ _).trans hK)
  refine ⟨min cR₁ (3 / 4), lt_min hcR₁ (by norm_num), fun cR hcR hcR' => ?_⟩
  obtain ⟨η₁, hη₁, G4⟩ := G3 cR hcR (hcR'.trans (min_le_left _ _))
  have hc0 := k.c₀_pos
  have hc2 := k.c₂_pos
  have hc1 := k.c₁_pos
  have hCm := k.Cm_le
  refine ⟨min η₁ (min (cR / 2) (min k.c₂ (min (k.c₀ / 5) 1))), by positivity, fun δ₀ hδ₀ hδη => ⟨1, le_rfl, fun Ct hCt a b _ _ => ?_⟩⟩
  have m1 := hδη.trans (min_le_right _ _)
  have m2 := m1.trans (min_le_right _ _)
  have m3 := m2.trans (min_le_right _ _)
  set ε : ℝ := min k.c₁ (min (cR / 2) δ₀ / k.Cm) with hε
  have hε0 : 0 < ε := by positivity
  have hεm : k.Cm * ε ≤ min (cR / 2) δ₀ := by
    have h1 : ε ≤ min (cR / 2) δ₀ / k.Cm := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    rw [mul_comm]; exact h1
  obtain ⟨l1, hl1⟩ := GoP.small_of (StF.Cb K Ct δ₀) (ε / 2) 1 8 (by positivity) one_pos
  obtain ⟨l2, hl2⟩ := GoP.small_of 1 (ε / 2) (1 / 2) 0 (by positivity) (by norm_num)
  refine ⟨max (max 1 Ct) (max (2 * k.Cm * StF.Cb K Ct δ₀) (max l1 l2)), fun M κ _ g P hP hx hL => ?_⟩
  have n1 := (le_max_left _ _).trans hL
  have n2 := (le_max_right _ _).trans hL
  have n3 := (le_max_right _ _).trans n2
  have hP1 : P.Good A K cR 1 := TyR.Good_mono (by positivity) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hP
  have hS := G4 M κ g P (TyR.Good_mono (by positivity) (min_le_left _ _) hP)
  have H := StF.sm_of (P := P) (A := A) (K := K) (cR := cR) (k := k) (gM := gM) (δ₀ := δ₀) (Ct := Ct) (ε := ε) hA hAk hAg hP1 ((le_max_right _ _).trans hK) hδ₀ hx (m3.trans (min_le_right _ _)) (m2.trans (min_le_left _ _)) (m3.trans (min_le_left _ _))
    (m1.trans (min_le_left _ _)) (hcR'.trans (min_le_right _ _)) hCt hε0 (min_le_left _ _) (hεm.trans (min_le_left _ _)) (hεm.trans (min_le_right _ _)) ((le_max_left _ _).trans n1) ((le_max_right _ _).trans n1) ((le_max_left _ _).trans n2)
    (hl1 _ ((le_max_left _ _).trans n3)) (hl2 _ ((le_max_right _ _).trans n3)) fun h0 => by
      obtain ⟨-, cs, G⟩ := hS h0
      exact ⟨cs, by rw [← hAk, ← hAg]; exact G⟩
  intro K₁' J hU hdis w z hz hw hOz
  refine ⟨StF.adm_pt H hU hz hw hOz, fun Z hZ a' ha hr haz => ?_⟩
  have h := StF.adm_sw H hU hdis hz hw hOz hZ (by have h1 := hA.γ_le; have h2 := hA.γ_pos; rw [hAg] at h1; linarith) ha hr haz
  convert h using 4 with b κ₁
  funext u
  unfold StF.zst
  by_cases h3 : (∃ c : ↥J, κ₁ c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ NewLeanP5.own u = q.1
  · exact (if_pos h3).trans (if_pos h3).symm
  · exact (if_neg h3).trans (if_neg h3).symm

end PaperLean

#print axioms PaperLean.startF
