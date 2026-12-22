import PaperStepC1Proof

/-!
# L11: the terms that were taken out in finer steps (C3)

`stepC3 : StepC3` (Paper/PaperIndF.lean), no hypotheses. Helper lemmas in `PaperLean.C3P`.

* Part 1 : `gamP_loc`, `AdL`, `st_all` : one step of an admissible family (`AdS.stepP`) with the additional information that its gauge function reads the configuration in the ball of the centre only.
* Part 2 : `one`, `tower`, `top` : the tower of configurations over an admissible family, by induction on the height; the terms `tS i` are energy plus interaction of the height `i+1` at an admissible family (`t = 1/2`); the family of the height `j` does not depend on the parameters
  within `3.5 * 5^(j-h) * rh h` of a site over a removed site of the height `h` (`Lv.loc`).
* Part 3 : `exc` : on the finest lattice near the violated elements the terms read held labels only; `indC3b`. Part 4 : `stepC3b`, the second part of (C3) alone.
* Part 5 : `nb_dif`, `mid`, `sw_ne`, `sw_lip` : the systems of the first part. Parts 6, 7 : `cur_far`, `refB` : the reference of the family with one additional switch. Part 8 : `adm_new`. Part 9 : `indC3`. Part 10 : the constants, `stepC3`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 1: one step of an admissible family, with a gauge function that reads the ball of the centre only -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

/-- fixing the parameters of a second system keeps admissible families. -/
theorem adm_fix {t : ℝ} {h : ℕ} {s s' : Sys (Si (side M g.N))} {K₁ J : Fam g} {w : Wd M} {Y : (s.prod s').Om → (↥J → Bool) → Yy (side M h)} (H : P.Adm K cR t h (s.prod s') K₁ J w Y) (ω' : s'.Om) :
    P.Adm K cR t h s K₁ J w fun ω k => Y (pairO ω ω') k where
  A1 := fun ω => H.A1 _
  A2 := fun ω₁ ω₂ => H.A2 _ _
  A3 := fun k q hq => by
    obtain ⟨lam, F, h1, h2, h3⟩ := H.A3 k q hq
    exact ⟨lam, fun ω => F (pairO ω ω'), ⟨fun x => NeP.fix_NB (h1.ψ_le x) ω', fun x => NeP.fix_NB (h1.ψ'_le x) ω', fun x => NeP.fix_NB (h1.dψ_le x) ω', fun x => NeP.fix_NB (h1.dψ'_le x) ω', fun x => NeP.fix_NB (h1.α_le x) ω',
      fun x ν => NeP.fix_NB (h1.dα_le x ν) ω'⟩, fun ω => h2 _, fun ω => h3 _⟩
  A4 := fun ω => H.A4 _

/-- the gauge function of a step reads the configuration in the ball of the centre only. -/
theorem gamP_loc {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {Rc h : ℕ} {c : ℝ} {s : Sys (Si (side M g.N))} (G : AdS.Gd P k gM cs) (hh : h < g.N) (C : AdS.Cm8 P.p k gM cs Cd Cc c₁ g' h (P.s h) Rc c) (hs : SysH g.N h gM s) (hc3 : Cd * c ≤ 3) {K : ℝ} {σ : Fam g}
    {y : s.Om → Yy (side M h)} (A3 : AdS.A3h P K h s σ y c) (ω ω' : s.Om) (x : Si (side M (h + 1))) (hx : ∀ z, dT z (bl (n := side M h) x) ≤ P.s h → agr (y ω) (y ω') z) :
    AdS.gamP P h c s (HO σ h) y ω x = AdS.gamP P h c s (HO σ h) y ω' x := by
  by_cases hH : x ∈ HO σ h
  · exact (if_pos hH).trans (if_pos hH).symm
  · obtain ⟨a1, lam₁, a2⟩ := AdS.pk_live G hh A3 hH
    have b1 := fun ω => AdS.trY_Rp.1 (a2 ω)
    have b2 := fun ω => (AdS.fam_db C hs a1 ω (bl (n := side M h) x)).1
    refine (if_neg hH).trans (Eq.trans ?_ (if_neg hH).symm)
    rw [AdS.foF_const C.hn C.ht (b1 ω) (b1 ω') (fun b => (b2 ω b).trans hc3) (fun b => (b2 ω' b).trans hc3) hx]

/-- one step of an admissible family with the shift `S`. -/
def AdL (P : RPar g) (A : RBase) (K cR : ℝ) : Prop := ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ S, P.ShOK K h K₁ J S →
    ∃ gam : s.Om → (↥J → Bool) → Si (side M (h + 1)) → Circle, (∀ ω k, ∀ x ∈ HO (stK K₁ J k) h, gam ω k x = 1) ∧
      (∀ ω ω' k x, (∀ z, dT z (bl (n := side M h) x) ≤ P.s h → agr (Y ω k) (Y ω' k) z) → gam ω k x = gam ω' k x) ∧
      P.Adm K cR (1 / 2) (h + 1) s K₁ J w fun ω k => gY (gam ω k) (P.cn h (stK K₁ J k) (Y ω k) w fun u => S k u + 0)

/-- the step, and the numbers of the centres. -/
def St (P : RPar g) (A : RBase) (K cR : ℝ) : Prop := 0 < g.N → AdL P A K cR ∧ ∃ cs, AdS.Gd P A.k A.gM cs

theorem st_all : RLem fun A K cR => fun {_ _} _ {_} P => St P A K cR := by
  refine AdS.rlem_k _ _ AdS.rlem_true fun A Cd Cc c₁ cs m K cR η hKst hKch M κ _ g P hP _ => ?_
  intro hN
  obtain ⟨G, hbig, -, -⟩ := AdS.gd_of hKst hKch hP hN
  refine ⟨fun h hh K₁ J w s r hr Y hσ hs hA S hS => ?_, cs, G⟩
  · obtain ⟨nm, nh, nf⟩ := AdS.nums hKst hKch hP hh
    have hγ := hKst.ok.γ_pos
    have hs0 : SysH g.N h (9 / 10 * A.γ) s := AdS.sys_fst hs.2
    have hs1 : SysH g.N (h + 1) (9 / 10 * A.γ) (s.prod (SysPt _)) := fun x x' T => by
      have h1 := C1P.sys_next (h := h) (s := s) (J := J) (r := r) (hr := hr) hh hs
      have h2 := (CoP.sys_mono (AdS.sys_fst h1) (by linarith : 9 / 50 * A.γ ≤ 9 / 10 * A.γ)) x x' (lft T)
      show s.wt x (lft T) * 1 ≤ 1 * _ * (s.wt x' (lft T) * 1)
      rw [mul_one, mul_one]; exact h2
    have hCm : 0 < A.k.Cm := lt_of_lt_of_le one_pos A.k.Cm_le
    have hp : 0 ≤ cR / (40 * A.k.Cm) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by have := hKch.c0; positivity
    have h0 : ∀ (x : Si (side M g.N)) (y : ℂ), y = 0 → ∀ B : ℝ, 0 ≤ B → (s.prod (SysPt (Si (side M g.N)))).NB x (fun _ => y) B := fun x y hy B hB => by rw [hy]; exact CoP.nb0 x hB
    have hpk : 0 ≤ P.pk (h + 1) := by have := nm.T0; have := hKch.K1; by_contra hn; push Not at hn; nlinarith [mul_pos_of_neg_of_neg hn hn, sq_nonneg K, mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < K ^ 2) hn]
    obtain ⟨g1, -, g2⟩ := AdS.stepP effLin effCen (by rw [hP.hδ, hP.hMc]; exact hKst.ok.F3) G hbig hh nm nh nf (sL := SysPt _) hs1 hσ hA hS (lab := fun _ _ => 0) (fun ω u => by rw [abs_zero]; positivity)
      ⟨fun x => h0 x _ (by simp [dsZ]) _ hp, fun x => h0 x _ (by simp [dsZ']) _ hp, fun x μ => h0 x _ (TyR.dsB_zero (n := side M h) _ _) _ hp⟩
    let pt₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
    refine ⟨fun ω k x => AdS.gamP P h cR s (HO (stK K₁ J k) h) (fun ω => Y ω k) ω x, fun ω k => g1 (pairO ω pt₀) k, fun ω ω' k x hx => ?_, adm_fix g2 pt₀⟩
    have hA3 : AdS.A3h P K h s (stK K₁ J k) (fun ω => Y ω k) cR := fun q hq => by
      obtain ⟨lam, F, b1, b2, b3⟩ := hA.A3 k q hq
      rw [one_mul] at b1
      exact ⟨lam, F, b1, fun ω p hp => by have := b2 ω p hp; rwa [one_mul] at this, b3⟩
    have hgM := hKst.ok.γ_le
    have h3 : Cd * cR ≤ 3 := by
      have := nm.C'.hτc; have := nm.C'.hc; have := A.k.c₂_le; have := A.k.c₀_le; linarith
    exact gamP_loc G hh nm.C (CoP.sys_mono hs0 (by linarith)) h3 hA3 ω ω' x hx

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 2: the tower of configurations over an admissible family -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)
open VeP (ShP RegP)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

/-- what is used of the parameters in the tower. -/
structure Tw (P : RPar g) (A : RBase) (K cR : ℝ) : Prop where
  γ0 : 0 < A.γ
  cR0 : 0 < cR
  st : AdL P A K cR
  cen : ∃ cs, AdS.Gd P A.k A.gM cs
  sh : ShP P A K cR
  reg : RegP P
  om : ∀ h, h ≤ g.N → 0 ≤ P.Omg K h
  r25 : ∀ h, h < g.N → 2 * P.rh (h + 1) ≤ 5 * P.rh h

theorem adm_half {t : ℝ} {h : ℕ} (T : Tw P A K cR) (hh : h ≤ g.N) (ht : t ≤ 1) {s : Sys (Si (side M g.N))} {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (H : P.Adm K cR t h s K₁ J w Y) : P.Adm K cR 1 h s K₁ J w Y :=
  VeP.adm_mono T.cR0.le (T.om h hh) ht H

/-- the systems of the next height. -/
theorem sys_nx {h : ℕ} (hγ : 0 < A.γ) (hh : h < g.N) {s : Sys (Si (side M g.N))} {J : Fam g} {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr) (hr' : 0 ≤ r / 5) : AdmSys A.γ (h + 1) s J (r / 5) hr' := by
  refine ⟨by have := hs.1; linarith, fun x x' T => ?_⟩
  have e : ∀ x, (sysJ (h + 1) s J (r / 5) hr').wt x T = (sysJ h s J r hr).wt x T := fun x => by
    show s.wt x (lft T) * ((∏ _c ∈ rgt T, (1 : ℝ)) * Real.exp (r / 5 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * _)) = s.wt x (lft T) * ((∏ _c ∈ rgt T, (1 : ℝ)) * Real.exp (r * (1 / 5 : ℝ) ^ (g.N - h) * _))
    rw [C1P.rate_eq hh]; rfl
  have h1 := (CoP.sys_mono (C1P.sys_next hh hs) (by linarith : 9 / 50 * A.γ ≤ 9 / 10 * A.γ)) x x' T
  rw [e, e]; exact h1

/-- **one step**: the next configurations are admissible with half the size of the references, up to gauge functions that are 1 at the held sites; they do not depend on the parameters where the configurations below do not. -/
theorem one (T : Tw P A K cR) {h : ℕ} (hh : h < g.N) {K₁ J : Fam g} (hF : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J) {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr)
    {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR 1 h s K₁ J w Y) (ω₀ : s.Om) :
    ∃ Y' : s.Om → (↥J → Bool) → Yy (side M (h + 1)), P.Adm K cR (1 / 2) (h + 1) s K₁ J w Y' ∧
      (∀ ω k, ∃ lam : Si (side M (h + 1)) → Circle, (∀ x ∈ HO (stK K₁ J k) h, lam x = 1) ∧ Y' ω k = gY lam (P.cS h (stK K₁ J k) (Y ω k) w 0)) ∧
      ∀ ω ω' k (x : Si (side M (h + 1))), (∀ z, dT z (bl (n := side M h) x) ≤ P.s h + 3 → agr (Y ω k) (Y ω' k) z) → agr (Y' ω k) (Y' ω' k) x := by
  obtain ⟨S1, S2, -⟩ := T.sh h hh K₁ J w s r hr Y hF hdis hs hY ω₀
  obtain ⟨gam, g1, g2, g3⟩ := T.st h hh K₁ J w s r hr Y hF hs hY _ S2
  obtain ⟨cs, G⟩ := T.cen
  refine ⟨_, g3, fun ω k => ⟨gam ω k, g1 ω k, ?_⟩, fun ω ω' k x hx => ?_⟩
  · refine congrArg (gY (gam ω k)) ?_
    exact congrArg (fun T : Lb (side M h) → ℝ => P.cn h (stK K₁ J k) (Y ω k) w T) (funext fun u => congrArg (· + (0 : ℝ)) (S1 ω k u).symm)
  · have e1 : gam ω k x = gam ω' k x := g2 ω ω' k x fun z hz => hx z (by omega)
    have e2 : agr (P.cn h (stK K₁ J k) (Y ω k) w fun u => P.shf h (stK K₁ J k) (Y ω₀ k) w u + 0) (P.cn h (stK K₁ J k) (Y ω' k) w fun u => P.shf h (stK K₁ J k) (Y ω₀ k) w u + 0) x :=
      AdS.cn_agr G hh (fun z hz => hx z (by omega)) (fun _ _ => Iff.rfl) fun _ _ _ => rfl
    constructor
    · show ((gam ω k x : Circle) : ℂ) * _ = ((gam ω' k x : Circle) : ℂ) * _
      rw [e1, e2.1]
    · intro μ
      have e3 : gam ω k (x + ev (side M (h + 1)) μ) = gam ω' k (x + ev (side M (h + 1)) μ) := g2 ω ω' k _ fun z hz => hx z (by
        have a1 := GeP.dT_down (n := side M h) (x + ev (side M (h + 1)) μ) x
        have a2 : dT (M := 5 * side M h) (x + ev (side M (h + 1)) μ) x ≤ 1 := (le_of_eq (MiP.dT_comm _ _)).trans (MiP.dT_ev1 x μ)
        have a3 := MiP.dT_tri z (bl (n := side M h) (x + ev (side M (h + 1)) μ)) (bl (n := side M h) x)
        omega)
      show gam ω k x * _ * (gam ω k (x + ev _ μ))⁻¹ = gam ω' k x * _ * (gam ω' k (x + ev _ μ))⁻¹
      rw [e1, e3, e2.2 μ]

/-- the tower over an admissible family. -/
structure Lv (P : RPar g) (A : RBase) (K cR : ℝ) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (j : ℕ) (Z : s.Om → (↥J → Bool) → Yy (side M j)) : Prop where
  adm : P.Adm K cR 1 j s K₁ J w Z
  sys : ∃ (r : ℝ) (hr : 0 ≤ r), AdmSys A.γ j s J r hr
  tS : ∀ i, j ≤ i → ∀ ω k q, (P.Fh h).tS (stK K₁ J k) (Y ω k) w i q = (P.Fh j).tS (stK K₁ J k) (Z ω k) w i q
  loc : ∀ ω ω' k (z : Si (side M j)), (∀ v, dT v (dnTo (M := M) h j z) ≤ 4 * P.rh h → agr (Y ω k) (Y ω' k) v) → ∀ x, 2 * dT x z ≤ 7 * 5 ^ (j - h) * P.rh h + P.rh j → agr (Z ω k) (Z ω' k) x

theorem dnTo_nx {h j : ℕ} (hj : h ≤ j) (x : Si (side M (j + 1))) : dnTo (M := M) h (j + 1) x = dnTo h j (bl (n := side M j) x) := VeP.dnTo_lt (by omega) x

/-- the ball of the locality goes one step up. -/
theorem ball_up (G : ∃ cs, AdS.Gd P A.k A.gM cs) {h j : ℕ} (hj : h ≤ j) (hjN : j < g.N) (hr : 2 * P.rh (j + 1) ≤ 5 * P.rh j) {x z : Si (side M (j + 1))} (hx : 2 * dT x z ≤ 7 * 5 ^ (j + 1 - h) * P.rh h + P.rh (j + 1)) {v : Si (side M j)} (hv : dT v (bl (n := side M j) x) ≤ P.s j + 3) :
    2 * dT v (bl (n := side M j) z) ≤ 7 * 5 ^ (j - h) * P.rh h + P.rh j := by
  obtain ⟨cs, G⟩ := G
  have a1 := GeP.dT_down (n := side M j) x z
  have a2 := MiP.dT_tri v (bl (n := side M j) x) (bl (n := side M j) z)
  have a3 := G.s2 j hjN
  have a4 : 7 * 5 ^ (j + 1 - h) * P.rh h = 5 * (7 * 5 ^ (j - h) * P.rh h) := by rw [show j + 1 - h = (j - h) + 1 by omega, pow_succ]; ring
  have a5 : 2 * dT (M := 5 * side M j) x z ≤ 7 * 5 ^ (j + 1 - h) * P.rh h + P.rh (j + 1) := hx
  rw [a4] at a5
  omega

theorem tower (T : Tw P A K cR) {h : ℕ} {K₁ J : Fam g} (hF : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J) {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr)
    {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR 1 h s K₁ J w Y) (ω₀ : s.Om) : ∀ j, h ≤ j → j ≤ g.N → ∃ Z : s.Om → (↥J → Bool) → Yy (side M j), Lv P A K cR h K₁ J w s Y j Z := by
  have base : Lv P A K cR h K₁ J w s Y h Y := ⟨hY, ⟨r, hr, hs⟩, fun _ _ _ _ _ => rfl, fun ω ω' k z H x hx => H x (by
    rw [LaP.dnTo_self]; rw [Nat.sub_self, pow_zero] at hx; omega)⟩
  intro j
  induction j with
  | zero =>
    intro h1 _
    obtain rfl : h = 0 := by omega
    exact ⟨Y, base⟩
  | succ j ih =>
    intro h1 h2
    by_cases e : h = j + 1
    · subst e; exact ⟨Y, base⟩
    · obtain ⟨Z, L⟩ := ih (by omega) (by omega)
      obtain ⟨r', hr', hs'⟩ := L.sys
      have hjN : j < g.N := by omega
      obtain ⟨Z', b1, b2, b3⟩ := one T hjN hF hdis hs' L.adm ω₀
      refine ⟨Z', adm_half T h2 (by norm_num) b1, ⟨r' / 5, by positivity, sys_nx T.γ0 hjN hs' _⟩, fun i hi ω k q => ?_, fun ω ω' k z H x hx => ?_⟩
      · obtain ⟨lam, l1, l2⟩ := b2 ω k
        rw [L.tS i (by omega) ω k q, UnR.Fh_lt P hjN, l2]
        refine Eq.trans ?_ ((VeP.reg_cov T.reg hjN (VeP.fam_sub hF (VeP.stK_sub K₁ J k)) w l1 _).2 i q).symm
        show (if e : i = j then _ else (P.Fh (j + 1)).tS (stK K₁ J k) (P.cS j (stK K₁ J k) (Z ω k) w 0) w i q) = _
        rw [dif_neg (by omega)]
      · refine b3 ω ω' k x fun v hv => L.loc ω ω' k (bl (n := side M j) z) (fun v' hv' => H v' (by rw [dnTo_nx (by omega)]; exact hv')) v (ball_up T.cen (by omega) hjN (T.r25 j hjN) hx hv)

/-- **the terms that were taken out in the step `i`**: energy and interaction of the height `i+1` at an admissible family. -/
theorem top (T : Tw P A K cR) {h : ℕ} {K₁ J : Fam g} (hF : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J) {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr)
    {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR 1 h s K₁ J w Y) (ω₀ : s.Om) {i : ℕ} (hi : h ≤ i) (hiN : i < g.N) :
    ∃ (Z : s.Om → (↥J → Bool) → Yy (side M i)) (X : s.Om → (↥J → Bool) → Yy (side M (i + 1))), Lv P A K cR h K₁ J w s Y i Z ∧ P.Adm K cR (1 / 2) (i + 1) s K₁ J w X ∧
      (∀ ω k q, (P.Fh h).tS (stK K₁ J k) (Y ω k) w i q = (P.Fh (i + 1)).mS (stK K₁ J k) (P.cS i (stK K₁ J k) (Z ω k) w 0) w q + (P.Fh (i + 1)).WS (stK K₁ J k) (P.cS i (stK K₁ J k) (Z ω k) w 0) w q) ∧
      (∀ ω k q, (P.Fh h).tS (stK K₁ J k) (Y ω k) w i q = (P.Fh (i + 1)).mS (stK K₁ J k) (X ω k) w q + (P.Fh (i + 1)).WS (stK K₁ J k) (X ω k) w q) ∧
      ∀ ω ω' k (z : Si (side M (i + 1))), (∀ v, dT v (dnTo (M := M) h (i + 1) z) ≤ 4 * P.rh h → agr (Y ω k) (Y ω' k) v) → ∀ x, 2 * dT x z ≤ 7 * 5 ^ (i + 1 - h) * P.rh h → agr (X ω k) (X ω' k) x := by
  obtain ⟨Z, L⟩ := tower T hF hdis hs hY ω₀ i hi hiN.le
  obtain ⟨r', hr', hs'⟩ := L.sys
  obtain ⟨X, b1, b2, b3⟩ := one T hiN hF hdis hs' L.adm ω₀
  have h0 : ∀ ω k q, (P.Fh h).tS (stK K₁ J k) (Y ω k) w i q = (P.Fh (i + 1)).mS (stK K₁ J k) (P.cS i (stK K₁ J k) (Z ω k) w 0) w q + (P.Fh (i + 1)).WS (stK K₁ J k) (P.cS i (stK K₁ J k) (Z ω k) w 0) w q := fun ω k q => by
    rw [L.tS i le_rfl ω k q, UnR.Fh_lt P hiN]
    show (if e : i = i then _ else _) = _
    rw [dif_pos rfl]
  refine ⟨Z, X, L, b1, h0, fun ω k q => ?_, fun ω ω' k z H x hx => ?_⟩
  · obtain ⟨lam, l1, l2⟩ := b2 ω k
    have c1 := (VeP.reg_cov T.reg hiN (VeP.fam_sub hF (VeP.stK_sub K₁ J k)) w l1 (P.cS i (stK K₁ J k) (Z ω k) w 0)).1 q
    rw [h0, l2, c1.1, c1.2]
  · exact b3 ω ω' k x fun v hv => L.loc ω ω' k (bl (n := side M i) z) (fun v' hv' => H v' (by rw [dnTo_nx hi]; exact hv')) v (ball_up T.cen hi hiN (T.r25 i hiN) (hx.trans (Nat.le_add_right _ _)) hv)

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 3: the dependence on the regions -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)
open VeP (ShP RegP)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

/-- the numbers of the first part. -/
structure Nn (P : RPar g) (A : RBase) (K cR : ℝ) : Prop where
  K1 : 1 ≤ K
  good : P.Good A K cR 1
  rh100 : ∀ i, i ≤ g.N → 100 ≤ P.rh i
  e2K : ∀ i, i ≤ g.N → 2 * K ≤ Real.exp (3 * P.LL i)

/-- all states of the regions give the same configuration near a cube that is not over them. -/
theorem st_all' (hK : 1 ≤ K) (hP : P.Good A K cR 1) {i : ℕ} (hi : i ≤ g.N) {K₁ J : Fam g} {q : Si (side M i)} (hq : ∀ c ∈ J, q ∉ ovW i c) {t : ℝ} {s : Sys (Si (side M g.N))} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M i)} (hY : P.Adm K cR t i s K₁ J w Y)
    {z : Si (side M i)} (hz : dT z q ≤ P.rh i) (ω : s.Om) (k k' : ↥J → Bool) : agr (Y ω k) (Y ω k') z := by
  have h1 := TyR.sw_const (fun k => ((Y ω k).1 z, fun μ => (Y ω k).2 (z, μ))) (fun k k' c hc => by
    obtain ⟨a1, a2⟩ := hY.A1 ω k k' c hc z fun z' hz' => TyR.geo1d hK hP hi (hq c.1 c.2) hz hz'
    exact Prod.ext a1 (funext a2)) k k'
  exact ⟨congrArg Prod.fst h1, fun μ => congrFun (congrArg Prod.snd h1) μ⟩

theorem agr_tr {n : ℕ} {y y' y'' : Yy n} {x : Si n} (h : agr y y' x) (h' : agr y' y'' x) : agr y y'' x := ⟨h.1.trans h'.1, fun μ => (h.2 μ).trans (h'.2 μ)⟩

/-- **the exceptional case**: a held cube of the finest lattice near the violated elements; there energy and interaction read held labels only. -/
theorem exc (N : Nn P A K cR) (T : Tw P A K cR) {i : ℕ} (hi : i < g.N) {K₁ J : Fam g} (hF : IsFam g (K₁ ∪ J)) {q : Si (side M (i + 1))} (hq : q ∈ HO K₁ i) (hnR : q ∉ RR K₁ (i + 1)) (hqJ : ∀ c ∈ J, q ∉ ovW (i + 1) c)
    (hex : ∃ x, dT x q ≤ P.rh (i + 1) ∧ x ∈ dpS K₁ (i + 1)) {t : ℝ} {s : Sys (Si (side M g.N))} {w : Wd M} {Z : s.Om → (↥J → Bool) → Yy (side M i)} (hZ : P.Adm K cR t i s K₁ J w Z) (ω ω' : s.Om) (k k' : ↥J → Bool) :
    (P.Fh (i + 1)).mS (stK K₁ J k) (P.cS i (stK K₁ J k) (Z ω k) w 0) w q = (P.Fh (i + 1)).mS (stK K₁ J k') (P.cS i (stK K₁ J k') (Z ω' k') w 0) w q ∧
      (P.Fh (i + 1)).WS (stK K₁ J k) (P.cS i (stK K₁ J k) (Z ω k) w 0) w q = (P.Fh (i + 1)).WS (stK K₁ J k') (P.cS i (stK K₁ J k') (Z ω' k') w 0) w q := by
  obtain ⟨cs, G⟩ := T.cen
  obtain ⟨x₀, h1, h2⟩ := hex
  have hrh : ∀ j, 1 ≤ P.rh j := by
    intro j
    by_cases hj : j ≤ g.N
    · have := N.rh100 j hj; omega
    · have h3 := N.rh100 g.N le_rfl
      have h4 : ∀ m, P.rh g.N ≤ P.rh (g.N + m) := fun m => by
        induction m with
        | zero => exact le_rfl
        | succ m ih => exact ih.trans (N.good.rh_mono _)
      have h5 := h4 (j - g.N)
      rw [show g.N + (j - g.N) = j by omega] at h5; omega
  have hiN : ¬ i + 1 < g.N := fun hc => C1P.miss0 N.good hrh hc hnR x₀ h1 h2
  have h3 : x₀ ∈ layA K₁ i 1 := by
    replace h2 : x₀ ∈ (if i + 1 < g.N then deepS K₁ (i + 1) else layA K₁ i 1) := h2
    rwa [if_neg hiN] at h2
  have hr1 := N.rh100 (i + 1) hi
  have held : ∀ x : Si (side M (i + 1)), dT x q ≤ 10 → x ∈ HO K₁ i := fun x hx => by
    by_contra hn
    have a1 := GeP.far_lay (N.good.pav i hi) hn (j := 1) (by norm_num) h3
    have a2 := MiP.dT_tri x q x₀
    rw [MiP.dT_comm q x₀] at a2
    omega
  have b1 : ∀ x : Si (side M (i + 1)), dT x q ≤ 1 → agr (P.cS i (stK K₁ J k) (Z ω k) w 0) (P.cS i (stK K₁ J k') (Z ω' k') w 0) x := fun x hx => by
    have hH : ∀ k, ∀ x', dT x x' ≤ 8 → x' ∈ HO (stK K₁ J k) i := fun k x' hx' => by
      have a1 := MiP.dT_tri x' x q
      rw [MiP.dT_comm x' x] at a1
      exact (TyR.st_HO N.K1 N.good hi hF hqJ (x := x') (by omega) k).2 (held x' (by omega))
    refine AdS.cn_agr G hi (fun z hz => ?_) (fun x' hx' => iff_of_true (hH k x' hx') (hH k' x' hx')) fun u hu hu' => absurd (hH k _ hu) hu'
    have c1 := G.s2 i hi; have c2 := G.r3 i hi
    have hx0 := hH k x (by rw [MiP.dT_self]; omega)
    refine agr_tr (hZ.A2 ω ω' k z ⟨bl (n := side M i) x, ?_, by omega⟩) (st_all' N.K1 N.good hi.le (q := bl (n := side M i) q) (fun c hc hn => hqJ c hc ((C1P.ovW_bl q).2 hn)) hZ ?_ ω' k k')
    · rw [GeP.RR_image _ hi]; exact Finset.mem_image_of_mem _ hx0
    · have d1 := GeP.dT_down (n := side M i) x q
      have d2 := MiP.dT_tri z (bl (n := side M i) x) (bl (n := side M i) q)
      have d3 : dT (M := 5 * side M i) x q ≤ 1 := hx
      omega
  have hN : i + 1 = g.N := by omega
  rw [VeP.Fh_top P hN]
  exact VeP.topF_congr P (stK K₁ J k) w (fun x hx => (b1 x (by rwa [MiP.dT_comm])).1) fun b hb => (b1 b.1 (by rwa [MiP.dT_comm])).2 b.2

/-- the systems of a later height. -/
theorem sys_up {γ : ℝ} (hγ : 0 ≤ γ) {h j : ℕ} (hj : h < j) (hjN : j ≤ g.N) {s : Sys (Si (side M g.N))} (hs : SysH g.N h (9 / 10 * γ) s) : SysH g.N j (9 / 50 * γ) s := by
  refine TaP.lip_mono hs ?_
  rw [show g.N - h = (g.N - j) + (j - h) by omega, pow_add]
  have h1 : (1 / 5 : ℝ) ^ (j - h) ≤ 1 / 5 := by
    calc (1 / 5 : ℝ) ^ (j - h) ≤ (1 / 5 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  have h2 : 0 ≤ (1 / 5 : ℝ) ^ (g.N - j) := by positivity
  nlinarith [mul_nonneg hγ h2, mul_le_mul_of_nonneg_left h1 (mul_nonneg hγ h2)]

theorem sys_reg {γ a : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (ha1 : a ≤ 17 / 20) {j : ℕ} {s : Sys (Si (side M g.N))} (hs : SysH g.N j (a * γ) s) (J : Fam g) (hr' : 0 ≤ γ / 20) : AdmSys γ j s J (γ / 20) hr' := by
  refine ⟨le_rfl, ?_⟩
  have h2 : (regW j J (γ / 20) hr').swi.Lip dT 1 (γ / 20 * (1 / 5 : ℝ) ^ (g.N - j)) := netWts_lip (d := dT) (pl := fun c : ↥J => plW c.1) (fun _ : ↥J => (1 : ℝ)) (γ / 20 * (1 / 5 : ℝ) ^ (g.N - j)) (fun c => plW_ne c.1) (fun _ => le_refl 1) (by positivity) _
  have h1 := (prodNB s (regW j J (γ / 20) hr').swi (fun _ => 0)).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one hs h2
  rw [mul_one] at h1
  refine TaP.lip_mono h1 ?_
  have h3 : 0 ≤ (1 / 5 : ℝ) ^ (g.N - j) := by positivity
  nlinarith [mul_nonneg hγ h3, mul_nonneg (mul_nonneg hγ h3) (sub_nonneg.2 ha1)]

/-- energy plus interaction at an admissible family of the height `i+1`. -/
theorem sum_bd {i : ℕ} (hi : i < g.N) (hγ : 0 ≤ A.γ) (hI : P.RegInd A K cR (i + 1)) {K₁ J : Fam g} (hF : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J) {w : Wd M} {s : Sys (Si (side M g.N))} {r' : ℝ} {hr' : 0 ≤ r'} (hs : AdmSys A.γ (i + 1) s J r' hr')
    {X : s.Om → (↥J → Bool) → Yy (side M (i + 1))} (hX : P.Adm K cR 1 (i + 1) s K₁ J w X) {q : Si (side M (i + 1))} (hnR : q ∉ RR K₁ (i + 1)) (hqJ : ∀ c ∈ J, q ∉ ovW (i + 1) c) (hb : ∀ x, dT x q ≤ P.rh (i + 1) → x ∉ dpS K₁ (i + 1))
    {x : Si (side M g.N)} (hx : prj g.N (i + 1) x = q) :
    (sysJ (i + 1) s J r' hr').NB x (fun ω => (((P.Fh (i + 1)).mS (stK K₁ J (kapO ω)) (X (ordO ω) (kapO ω)) w q + (P.Fh (i + 1)).WS (stK K₁ J (kapO ω)) (X (ordO ω) (kapO ω)) w q : ℝ) : ℂ)) (K + Real.exp (3 * P.LL (i + 1))) := by
  obtain ⟨h1, h2, -⟩ := hI.C1 K₁ J w s r' hr' X hF hdis hs hX q hnR hqJ hb x hx
  exact ((h1.add h2).congr fun ω => by push_cast; ring)

/-- (C3), second part. -/
theorem indC3b (N : Nn P A K cR) (T : Tw P A K cR) {h : ℕ} (hh : h < g.N) (hI : ∀ j, h < j → j ≤ g.N → P.RegInd A K cR j) : P.IndC3b A K cR h := by
  intro K₁ J w s r hr hF hdis hs Y hY i hi hiN q hq hqJ x hx hr'
  rw [Finset.mem_sdiff] at hq
  obtain ⟨hq, hnR⟩ := hq
  have hB : 0 ≤ 3 * Real.exp (3 * P.LL (i + 1)) := by positivity
  by_cases hne : Nonempty s.Om
  swap
  · exact C1P.nb_empty (fun ⟨ω⟩ => hne ⟨ordO ω⟩) x _ hB
  obtain ⟨ω₀⟩ := hne
  obtain ⟨Z, X, L, hX, e1, e2, -⟩ := top T hF hdis hs hY ω₀ hi hiN
  have eoff : ∀ ω q, (P.Fh h).tS K₁ (Y ω fun _ => false) w i q = (P.Fh h).tS (stK K₁ J fun _ => false) (Y ω fun _ => false) w i q := fun ω q => by rw [TyR.stK_off]
  by_cases hb : ∀ x, dT x q ≤ P.rh (i + 1) → x ∉ dpS K₁ (i + 1)
  · have hs2 : AdmSys A.γ (i + 1) s J (A.γ / 20) hr' := sys_reg T.γ0.le (by norm_num) (by norm_num) (sys_up T.γ0.le (by omega) (by omega) (AdS.sys_fst hs.2)) J hr'
    have a1 := sum_bd hiN T.γ0.le (hI (i + 1) (by omega) (by omega)) hF hdis hs2 (adm_half T (by omega) (by norm_num) hX) hnR hqJ hb hx
    have a2 := NeP.fst_NB (s' := (regW (i + 1) J (A.γ / 20) hr').swi) (NeP.fix_NB a1 fun _ => false)
    refine ((a1.sub a2).congr fun ω => ?_).mono ?_
    · rw [eoff, e2, e2]; push_cast; rfl
    · have := N.e2K (i + 1) (by omega); linarith
  · push Not at hb
    refine (CoP.nb0 x hB).congr fun ω => ?_
    obtain ⟨c1, c2⟩ := exc N T hiN hF hq hnR hqJ hb L.adm (ordO ω) (ordO ω) (kapO ω) fun _ => false
    rw [eoff, e1, e1, c1, c2, sub_self, Complex.ofReal_zero]

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 4: the numbers; (C3), second part, as a lemma of the common form -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)
open VeP (ShP RegP)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

theorem nt_of (hγ : 0 < A.γ) (hK : 100 ≤ K) (hcR : 0 < cR) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hη2 : 2 * K * η ≤ 1) (hP : P.Good A K cR η) (hN : 0 < g.N) (hSt : St P A K cR) (hB : C1P.Bas A K cR P) : Nn P A K cR ∧ Tw P A K cR := by
  have hP1 : P.Good A K cR 1 := TyR.Good_mono hη (by linarith) hP
  have hK1 : 1 ≤ K := by linarith
  have hL : ∀ i, i ≤ g.N → 4 ≤ P.LL i ∧ 2 * K ≤ P.LL i := fun i hi => by
    have h1 := hP.L_large i hi
    have h2 : 4 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    have h3 : 2 * K ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    exact ⟨h2.trans h1, h3.trans h1⟩
  have hlo : ∀ i, i ≤ g.N → K * P.LL i ≤ P.rh i := fun i hi => C1P.rh_lo hP1 (by linarith) hN hi
  obtain ⟨h1, h2⟩ := hSt hN
  refine ⟨⟨hK1, hP1, fun i hi => ?_, fun i hi => ?_⟩, ⟨hγ, hcR, h1, h2, hB.2.2.1, hB.2.1, fun i hi => (C1P.om_le hη (by linarith) hP hK1 hN hi).1, fun h hh => ?_⟩⟩
  · have a1 := hlo i hi; have a2 := (hL i hi).1
    have : (100 : ℝ) ≤ P.rh i := by nlinarith
    exact_mod_cast this
  · have a2 := (hL i hi).2
    have a3 := Real.add_one_le_exp (3 * P.LL i)
    linarith [(hL i hi).1]
  · have a1 := hlo h hh.le
    have a2 := hP.rh_up (h + 1) (by omega) (by omega)
    have a3 := C1P.LL_next hP1 hh
    have a4 := C1P.log5
    have a5 := (hL h hh.le).1
    have : (2 * P.rh (h + 1) : ℝ) ≤ 5 * P.rh h := by
      rw [a3] at a2
      nlinarith [mul_le_mul_of_nonneg_left a5 (by linarith : (0 : ℝ) ≤ K), mul_le_mul_of_nonneg_left a4.2 (by linarith : (0 : ℝ) ≤ K)]
    exact_mod_cast this

/-- **(C3), second part**, at all heights. -/
theorem stepC3b : RLem fun A K cR => fun {_ _} _ {g} P => ∀ h, h < g.N → (∀ j, h < j → j ≤ g.N → P.RegInd A K cR j) → P.IndC3b A K cR h := by
  refine TyR.rlem_use (VeP.rlem_and st_all C1P.bas) fun A hA hδ hMc => ⟨100, by norm_num, fun K hK => ⟨1, one_pos, fun cR hcR _ => ⟨1 / (4 * K), by positivity, fun M κ _ g P hP hC h hh hI => ?_⟩⟩⟩
  have hK0 : 0 < K := by linarith
  have h1 : 1 / (4 * K) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : 2 * K * (1 / (4 * K)) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  obtain ⟨N, T⟩ := nt_of hA.γ_pos hK hcR (by positivity) h1 h2 hP (by omega) hC.1 hC.2
  exact indC3b N T hh hI

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 5: the systems of (C3), first part

PLAN of the first part of (C3) (`S = s.prod sw`, `sw` the switches `b_z` with the numbers `a_z`; `S' = s.prod sw'`, the numbers `a_z / K`; `j = i + 1`).
1. `nb_dif` : a function `G` of `S` with the norm `B` : `G (ω, b) - G (ω, 0)` has the norm `2 B / K` in `S'`.
2. One more switch `β` with the weight `W` : `W = 1` at the fine points at which the configurations of the height `j` depend on `b`, and `W x = exp((γ/2) D)` at the point `x` over `q`; `D = 3.5 · 5^(j-h) rh h` is the distance up to which nothing depends on `b` (`top`, last clause).
   `S₁ = S'.prod β`. The new family: `XB (ω, b, β) = X (ω, β b)`.
3. `refB` : a reference `F (ω, b)` of `X` gives a reference of `XB` : the data of `F (ω, 0)` displaced by `1_ball β (data F (ω, b) - data F (ω, 0))`, which has the norm `2 Cd c / K` in `S₁` (`MinF3`); the curvature by `CoP.core`.
4. `adm_new` : `XB` is admissible with `t = 1` for `S₁`.
5. `sum_bd` for `S₁` and `mid` (the difference in the switch `β` in the middle of a product of systems) : `2 (K + exp(3 LL j)) / W x`.
-/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)

section
variable {Q ι : Type} [Fintype ι] {s : Sys Q} {w w' : Wts Q ι}

/-- the difference to the state with all switches off, for numbers divided by `K`. -/
theorem nb_dif {K : ℝ} (hK : 0 < K) (hw : ∀ x T, T ≠ ∅ → K * w'.wt x T ≤ w.wt x T) {x : Q} {G : (s.prod w.swi).Om → ℂ} {B : ℝ} (h : (s.prod w.swi).NB x G B) :
    (s.prod w'.swi).NB x (fun ω => G (pairO (fstO ω) (sndO ω)) - G (pairO (fstO ω) fun _ => false)) (2 * B / K) := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have hterm : ∀ T : Finset (s.I ⊕ ι), (s.prod w'.swi).NB x (fun ω => f T (pairO (fstO ω) (sndO ω)) - f T (pairO (fstO ω) fun _ => false)) (2 / K * ((s.prod w.swi).wt x T * b T)) := fun T => by
    have hb := (h1 T).1
    have hW : 0 ≤ (s.prod w.swi).wt x T := zero_le_one.trans ((s.prod w.swi).one_le _ _)
    by_cases hT : rgt T = ∅
    · refine ((Sys.NB.const (s := s.prod w'.swi) x (0 : ℂ)).mono (by rw [norm_zero]; positivity)).congr fun ω => ?_
      rw [(h1 T).2 (pairO (fstO ω) (sndO ω)) (pairO (fstO ω) fun _ => false) fun i hi => ?_, sub_self]
      rcases i with i | i
      · rfl
      · exact absurd (NeP.mem_rgt.2 hi) (by rw [hT]; exact Finset.notMem_empty i)
    · refine (Sys.NB.of_reads (s := s.prod w'.swi) x T (M := 2 * b T) (by linarith) (fun ω ω' hω => ?_) fun ω => ?_).mono ?_
      · have e1 : f T (pairO (fstO ω) (sndO ω)) = f T (pairO (fstO ω') (sndO ω')) := (h1 T).2 _ _ fun i hi => by
          rcases i with i | i
          · exact hω _ hi
          · exact hω _ hi
        have e2 : f T (pairO (fstO ω) fun _ => false) = f T (pairO (fstO ω') fun _ => false) := (h1 T).2 _ _ fun i hi => by
          rcases i with i | i
          · exact hω _ hi
          · rfl
        simp only [e1, e2]
      · refine (norm_sub_le _ _).trans ?_
        have a1 := h2 T (pairO (fstO ω) (sndO ω)); have a2 := h2 T (pairO (fstO ω) fun _ => false)
        linarith
      · have e : (s.prod w'.swi).wt x T ≤ (s.prod w.swi).wt x T / K := by
          rw [le_div_iff₀ hK]
          have a1 := hw x (rgt T) hT
          have a2 : 0 ≤ s.wt x (lft T) := zero_le_one.trans (s.one_le _ _)
          show s.wt x (lft T) * w'.wt x (rgt T) * K ≤ s.wt x (lft T) * w.wt x (rgt T)
          calc _ = s.wt x (lft T) * (K * w'.wt x (rgt T)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left a1 a2
        calc _ ≤ (s.prod w.swi).wt x T / K * (2 * b T) := mul_le_mul_of_nonneg_right e (by linarith)
          _ = _ := by ring
  refine ((Sys.NB.sum (s := s.prod w'.swi) (q := x) univ fun T _ => hterm T).congr fun ω => ?_).mono ?_
  · rw [h3, h3]; exact (Finset.sum_sub_distrib _ _).symm
  · rw [← Finset.mul_sum]
    calc _ ≤ 2 / K * B := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

end

section
variable {Q : Type} {s R : Sys Q} {W : Q → ℝ} {hW : ∀ x, 1 ≤ W x}

/-- the point of the product with the value `b` of the switch in the middle. -/
def ins (ω : (s.prod R).Om) (b : Bool) : ((s.prod (CoP.oneW W hW).swi).prod R).Om := pairO (pairO (fstO ω) fun _ => b) (sndO ω)

/-- the parameters in another order. -/
def swp (S Rt : Type) : ((S ⊕ Unit) ⊕ Rt) ≃ ((S ⊕ Rt) ⊕ Unit) where
  toFun := fun x => match x with
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr u) => Sum.inr u
    | Sum.inr j => Sum.inl (Sum.inr j)
  invFun := fun x => match x with
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inr u => Sum.inl (Sum.inr u)
    | Sum.inl (Sum.inr j) => Sum.inr j
  left_inv := by rintro ((i | u) | j) <;> rfl
  right_inv := by rintro ((i | j) | u) <;> rfl

theorem swp_lft {S Rt : Type} [Fintype S] [Fintype Rt] (T : Finset ((S ⊕ Unit) ⊕ Rt)) :
    lft (lft (T.map (swp S Rt).toEmbedding)) = lft (lft T) ∧ rgt (lft (T.map (swp S Rt).toEmbedding)) = rgt T ∧ rgt (T.map (swp S Rt).toEmbedding) = rgt (lft T) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rw [NeP.mem_lft, NeP.mem_lft, NeP.mem_lft, NeP.mem_lft]
    exact Finset.mem_map' (f := (swp S Rt).toEmbedding) (a := Sum.inl (Sum.inl i))
  · ext i
    rw [NeP.mem_rgt, NeP.mem_lft, NeP.mem_rgt]
    exact Finset.mem_map' (f := (swp S Rt).toEmbedding) (a := Sum.inr i)
  · ext i
    rw [NeP.mem_rgt, NeP.mem_rgt, NeP.mem_lft]
    exact Finset.mem_map' (f := (swp S Rt).toEmbedding) (a := Sum.inl (Sum.inr i))

/-- **the difference in a switch in the middle.** -/
theorem mid {x : Q} {Φ : ((s.prod (CoP.oneW W hW).swi).prod R).Om → ℂ} {B : ℝ} (h : ((s.prod (CoP.oneW W hW).swi).prod R).NB x Φ B) :
    (s.prod R).NB x (fun ω => Φ (ins ω true) - Φ (ins ω false)) (2 * B / W x) := by
  have h1 : ((s.prod R).prod (CoP.oneW W hW).swi).NB x (fun ω => Φ (pairO (pairO (fstO (fstO ω)) (sndO ω)) (sndO (fstO ω)))) B := by
    refine VeP.nb_emb (s := (s.prod R).prod (CoP.oneW W hW).swi) (s' := (s.prod (CoP.oneW W hW).swi).prod R) (swp s.I R.I).toEmbedding (fun ω => pairO (pairO (fstO (fstO ω)) (sndO ω)) (sndO (fstO ω))) ?_ (fun T => ?_) h
    · rintro ω ω' ((i | u) | j) hi
      · exact hi
      · exact hi
      · exact hi
    · obtain ⟨e1, e2, e3⟩ := swp_lft (S := s.I) (Rt := R.I) T
      show s.wt x (lft (lft (T.map (swp s.I R.I).toEmbedding))) * R.wt x (rgt (lft (T.map (swp s.I R.I).toEmbedding))) * (CoP.oneW W hW).swi.wt x (rgt (T.map (swp s.I R.I).toEmbedding)) ≤ s.wt x (lft (lft T)) * (CoP.oneW W hW).swi.wt x (rgt (lft T)) * R.wt x (rgt T)
      refine le_of_eq (Eq.trans (congrArg₂ (· * ·) (congrArg₂ (fun a b => s.wt x a * R.wt x b) e1 e2) (congrArg ((CoP.oneW W hW).swi.wt x) e3)) (mul_right_comm _ _ _))
  exact CoP.mix_diff h1

end

/-! ## the numbers of the switches divided by `K` -/

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {ι : Type} [Fintype ι]

theorem sw_mul {h : ℕ} {pl : ι → Finset (Si (side M g.N))} {a : ι → ℝ} {r₂ K : ℝ} {hne : ∀ i, (pl i).Nonempty} {ha : ∀ i, 1 ≤ a i} {hr₂ : 0 ≤ r₂} {hK : ∀ i, 1 ≤ a i / K} (hK0 : 0 < K) (x : Si (side M g.N)) (T : Finset ι) :
    K ^ T.card * (swL (g := g) h pl (fun i => a i / K) r₂ hne hK hr₂).wt x T = (swL (g := g) h pl a r₂ hne ha hr₂).wt x T := by
  show K ^ T.card * ((∏ i ∈ T, a i / K) * Real.exp _) = (∏ i ∈ T, a i) * Real.exp _
  rw [Finset.prod_div_distrib, Finset.prod_const]
  field_simp

theorem sw_ne {h : ℕ} {pl : ι → Finset (Si (side M g.N))} {a : ι → ℝ} {r₂ K : ℝ} {hne : ∀ i, (pl i).Nonempty} {ha : ∀ i, 1 ≤ a i} {hr₂ : 0 ≤ r₂} {hK : ∀ i, 1 ≤ a i / K} (hK1 : 1 ≤ K) (x : Si (side M g.N)) (T : Finset ι) (hT : T ≠ ∅) :
    K * (swL (g := g) h pl (fun i => a i / K) r₂ hne hK hr₂).wt x T ≤ (swL (g := g) h pl a r₂ hne ha hr₂).wt x T := by
  rw [← sw_mul (ha := ha) (hK := hK) (by linarith) x T]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (Wts.one_le _ _ _))
  have h1 : T.card ≠ 0 := fun h => hT (Finset.card_eq_zero.1 h)
  calc K = K ^ 1 := (pow_one K).symm
    _ ≤ _ := pow_le_pow_right₀ hK1 (by omega)

theorem sw_lip {s : Sys (Si (side M g.N))} {h : ℕ} {pl : ι → Finset (Si (side M g.N))} {a : ι → ℝ} {r₂ K : ℝ} {hne : ∀ i, (pl i).Nonempty} {ha : ∀ i, 1 ≤ a i} {hr₂ : 0 ≤ r₂} {hK : ∀ i, 1 ≤ a i / K} (hK0 : 0 < K) {γ : ℝ} {j : ℕ}
    (H : SysH g.N j γ (s.prod (swL (g := g) h pl a r₂ hne ha hr₂).swi)) : SysH g.N j γ (s.prod (swL (g := g) h pl (fun i => a i / K) r₂ hne hK hr₂).swi) := fun x x' T => by
  have h1 := H x x' T
  have e : ∀ x, (s.prod (swL (g := g) h pl a r₂ hne ha hr₂).swi).wt x T = K ^ (rgt T).card * (s.prod (swL (g := g) h pl (fun i => a i / K) r₂ hne hK hr₂).swi).wt x T := fun x => by
    show s.wt x (lft T) * (swL (g := g) h pl a r₂ hne ha hr₂).wt x (rgt T) = K ^ (rgt T).card * (s.wt x (lft T) * (swL (g := g) h pl (fun i => a i / K) r₂ hne hK hr₂).wt x (rgt T))
    rw [← sw_mul (ha := ha) (hK := hK) hK0 x (rgt T)]; exact mul_left_comm _ _ _
  rw [e, e] at h1
  have h2 : 0 < K ^ (rgt T).card := by positivity
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) h2
  ring

end

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 6: the reference of the family with the additional switch -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba)
open AdS (Rf DatP ang)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM : ℝ} {j : ℕ}

/-- two references with the same gauge function: where the configurations agree the data agree. -/
theorem same (hj : j ≤ g.N) {F F' : FF M g.N} {y y' : Yy (side M j)} {lam : Si (side M j) → ℝ} {q : Si (side M j)} {R : ℕ} (H : P.IsRef j F y lam q R) (H' : P.IsRef j F' y' lam q R) (hA : ∀ b, |ang j F b| ≤ 3) (hA' : ∀ b, |ang j F' b| ≤ 3) :
    (∀ x, dT x q ≤ R → y.1 x = y'.1 x → F.dat j P.p.x₀ x = F'.dat j P.p.x₀ x ∧ F.dat' j P.p.x₀ x = F'.dat' j P.p.x₀ x) ∧
      ∀ b : Bo (side M j), dT b.1 q ≤ R → dT (b.1 + ev _ b.2) q ≤ R → y.2 b = y'.2 b → Qb g.N j F.α b = Qb g.N j F'.α b := by
  refine ⟨fun x hx e => ?_, fun b h1 h2 e => ?_⟩
  · have e1 : F.dat j P.p.x₀ x = F'.dat j P.p.x₀ x := by rw [H.z x hx, H'.z x hx, e]
    exact ⟨e1, by rw [AdS.dat_real H.real, AdS.dat_real H'.real, e1]⟩
  · have a1 := AdS.ref_u hj H h1 h2
    rw [e, AdS.ref_u hj H' h1 h2, mul_left_inj, mul_right_inj] at a1
    have a2 := AdS.arg_exp' (hA b); have a3 := AdS.arg_exp' (hA' b)
    have a4 : ang j F b = ang j F' b := by
      rw [← a2, ← a3]; exact congrArg (fun z : Circle => Complex.arg (z : ℂ)) a1.symm
    rw [AdS.Qb_ang hj H.real, AdS.Qb_ang hj H'.real, a4]

/-- the curvature of a family of critical configurations. -/
theorem cur_NB {s' : Sys (Si (side M g.N))} {G : s'.Om → FF M g.N} {c : ℝ} (H : FBd g.N j s' G c) (p : Pl (side M g.N)) : s'.NB p.1 (fun ω => cur (G ω).α p) (2 * c * (1 / 25 : ℝ) ^ (g.N - j)) := by
  have h1 := H.dα_le (p.1, p.2.1.2) p.2.1.1
  have h2 := H.dα_le (p.1, p.2.1.1) p.2.1.2
  refine ((h1.sub h2).congr fun ω => ?_).mono (le_of_eq (by ring))
  simp only [cur]; ring

/-- the bounds of the data of one configuration. -/
theorem dbd_of (B : Ba P.p k gM j) {Cd : ℝ} (hd : DatP P.p.δ P.p.Mc gM k Cd) {s : Sys (Si (side M g.N))} (hs : SysH g.N j gM s) {F : s.Om → FF M g.N} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ k.c₀) (hF : ∀ ω, P.p.CritF j (F ω)) (hb : FBd g.N j s F c) :
    DBd g.N j s (fun ω => (F ω).dat j P.p.x₀) (fun ω => (F ω).dat' j P.p.x₀) (fun ω => Qb g.N j (F ω).α) (Cd * c) := by
  have H := hd M g.N j B.hi P.p.K P.p.x₀ B.hx B.hx' s hs F c hc hc' hF hb j le_rfl B.hi
  exact ⟨fun x => (H x 0).1, fun x => (H x 0).2.1, fun x μ => (H x μ).2.2⟩

/-- **the curvature near the centre of a ball in which the data agree.** -/
theorem cur_far (B : Ba P.p k gM j) {F F' : FF M g.N} (h1 : P.p.CritF j F) (h2 : P.p.CritF j F') (b1 : FBd g.N j (SysPt _) (fun _ => F) k.c₀) (b2 : FBd g.N j (SysPt _) (fun _ => F') k.c₀) {τ : ℝ} (hτ : 0 < τ) (hτ7 : 7 * τ ≤ k.c₂)
    (d1 : DBd g.N j (SysPt _) (fun _ => F.dat j P.p.x₀) (fun _ => F.dat' j P.p.x₀) (fun _ => Qb g.N j F.α) τ) (d2 : DBd g.N j (SysPt _) (fun _ => F'.dat j P.p.x₀) (fun _ => F'.dat' j P.p.x₀) (fun _ => Qb g.N j F'.α) τ) {q : Si (side M j)} {R : ℕ}
    (e1 : ∀ x, dT x q ≤ R → F.dat j P.p.x₀ x = F'.dat j P.p.x₀ x ∧ F.dat' j P.p.x₀ x = F'.dat' j P.p.x₀ x) (e2 : ∀ b : Bo (side M j), dT b.1 q ≤ R → dT (b.1 + ev _ b.2) q ≤ R → Qb g.N j F.α b = Qb g.N j F'.α b)
    (p : Pl (side M g.N)) (hp : dT (prj g.N j p.1) q ≤ R / 2) : ‖cur F.α p - cur F'.α p‖ ≤ 2 * (2 * (k.Cm * (7 * τ)) * (1 / 25 : ℝ) ^ (g.N - j)) * Real.exp (-(gM / 2) * (R / 2 : ℕ)) := by
  have hz : ∀ (x : Si (side M g.N)) (a b : ℂ), a = b → (SysPt (Si (side M g.N))).NB x (fun _ => a - b) (0 * (1 / 5 : ℝ) ^ (g.N - j)) := fun x a b e => by
    rw [e, sub_self, zero_mul]; exact CoP.nb0 x le_rfl
  have hc := CoP.core (s := SysPt (Si (side M g.N))) B.F1 B.div B.hi P.p.K B.hx B.hx' (gf := gM) (g₂ := gM / 2) (by linarith [B.hg]) (by linarith [B.hg]) le_rfl B.hg1 (MiP.sysPt_H (by linarith [B.hg])) hτ hτ7 (κ' := 0) le_rfl hτ.le (R := R / 2) p.1
    (G₁ := fun _ => F) (G₂ := fun _ => F') (fun _ => h1) (fun _ => h2) b1 b2 d1 d2 (fun x hx => by
      have a1 := MiP.dT_tri (prj g.N j x) (prj g.N j p.1) q
      have a2 : dT (prj g.N j x) q ≤ R := by omega
      refine ⟨hz x _ _ (e1 _ a2).1, hz x _ _ (e1 _ a2).2, fun μ => hz x _ _ (e2 _ a2 ?_)⟩
      have a3 := MiP.dT_tri (prj g.N j x + ev _ μ) (prj g.N j x) q
      have a4 := MiP.dT_ev1 (prj g.N j x) μ
      rw [MiP.dT_comm (prj g.N j x + ev _ μ) (prj g.N j x)] at a3
      show dT (prj g.N j x + ev _ μ) q ≤ R
      omega) (Φ := fun G => cur G.α p) (B' := 2 * (k.Cm * (7 * τ)) * (1 / 25 : ℝ) ^ (g.N - j)) (fun s' hs' G hG hb => cur_NB hb p)
  have h3 := hc.norm_le fun i => i.elim
  rwa [zero_div, zero_add] at h3

end

section
variable {Q ι : Type} [Fintype ι] {s : Sys Q} {w w' : Wts Q ι} {W : Q → ℝ} {hW : ∀ x, 1 ≤ W x}

theorem po_eq (a : s.Om) (b : ι → Bool) : ((pairO (s := s) (s' := w'.swi) a b : (s.prod w'.swi).Om) : (s.prod w.swi).Om) = pairO (s := s) (s' := w.swi) a b := by
  funext i
  rcases i with i | i <;> rfl

/-- the values of the parameters: the switches of `ι` are off if the additional switch is off. -/
def mx (w w' : Wts Q ι) (ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om) : (s.prod w.swi).Om := pairO (fstO (fstO ω)) fun i => if CoP.tg ω = true then (sndO (fstO ω) i : Bool) else false
/-- the values with all switches of `ι` off. -/
def mo (w w' : Wts Q ι) (ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om) : (s.prod w.swi).Om := pairO (fstO (fstO ω)) fun _ => false

theorem mx_t {ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om} (h : CoP.tg ω = true) : mx w w' ω = pairO (fstO (fstO ω)) (sndO (fstO ω)) := by
  funext i
  rcases i with i | i
  · rfl
  · exact if_pos h
theorem mx_f {ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om} (h : ¬ CoP.tg ω = true) : mx w w' ω = mo w w' ω := by
  funext i
  rcases i with i | i
  · rfl
  · exact if_neg h

/-- where the additional switch has the weight 1 the dependence on the switches of `ι` is small. -/
theorem mx_NB {K : ℝ} (hK : 0 < K) (hw : ∀ x T, T ≠ ∅ → K * w'.wt x T ≤ w.wt x T) {x : Q} (hx : W x = 1) {G : (s.prod w.swi).Om → ℂ} {B : ℝ} (h : (s.prod w.swi).NB x G B) :
    ((s.prod w'.swi).prod (CoP.oneW W hW).swi).NB x (fun ω => G (mx w w' ω) - G (mo w w' ω)) (2 * B / K) := by
  have h1 := nb_dif (w' := w') hK hw h
  have h0 : (s.prod w'.swi).NB x (fun _ => (0 : ℂ)) 0 := (Sys.NB.const (s := s.prod w'.swi) x (0 : ℂ)).mono (by rw [norm_zero])
  have h2 := CoP.mix_NB (s := s.prod w'.swi) (W := W) (hW := hW) (F := fun ω : (s.prod w'.swi).Om => G (pairO (fstO ω) (sndO ω)) - G (pairO (fstO ω) fun _ => false)) h0 (h1.congr fun ω => sub_zero _)
  rw [hx, one_mul, zero_add] at h2
  refine h2.congr fun ω => ?_
  by_cases ht : CoP.tg ω = true
  · rw [if_pos ht, mx_t ht]
    exact congrArg₂ (fun a b => G a - G b) (po_eq (w := w) (w' := w') (fstO (fstO ω)) (sndO (fstO ω))) rfl
  · rw [if_neg ht, mx_f ht, sub_self]

end

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 7: the displaced reference -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba)
open AdS (Rf DatP ang)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM : ℝ} {j : ℕ}
variable {ι : Type} [Fintype ι] {s : Sys (Si (side M g.N))} {w w' : Wts (Si (side M g.N)) ι} {W : Si (side M g.N) → ℝ} {hW : ∀ x, 1 ≤ W x}

/-- the displacements of the data of the reference with all switches off. -/
def dz (P : RPar g) (j : ℕ) (w w' : Wts (Si (side M g.N)) ι) (F : (s.prod w.swi).Om → FF M g.N) (q : Si (side M j)) (R : ℕ) (ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om) : Sc M j := fun x =>
  if dT x q ≤ R then (F (mx w w' ω)).dat j P.p.x₀ x - (F (mo w w' ω)).dat j P.p.x₀ x else 0
def dz' (P : RPar g) (j : ℕ) (w w' : Wts (Si (side M g.N)) ι) (F : (s.prod w.swi).Om → FF M g.N) (q : Si (side M j)) (R : ℕ) (ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om) : Sc M j := fun x =>
  if dT x q ≤ R then (F (mx w w' ω)).dat' j P.p.x₀ x - (F (mo w w' ω)).dat' j P.p.x₀ x else 0
def da (j : ℕ) (w w' : Wts (Si (side M g.N)) ι) (F : (s.prod w.swi).Om → FF M g.N) (q : Si (side M j)) (R : ℕ) (ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om) : Bf M j := fun b =>
  if dT b.1 q ≤ R ∧ dT (b.1 + ev _ b.2) q ≤ R then Qb g.N j (F (mx w w' ω)).α b - Qb g.N j (F (mo w w' ω)).α b else 0

/-- the angles of a family of references are small. -/
theorem ang_le (hj : j ≤ g.N) {S : Sys (Si (side M g.N))} {ζ ζ' : S.Om → Sc M j} {F : S.Om → FF M g.N} {τ : ℝ} (H : DBd g.N j S ζ ζ' (fun ω => Qb g.N j (F ω).α) τ) (ω : S.Om) (b : Bo (side M j)) : |ang j (F ω) b| ≤ τ := by
  have h1 := (H.a_le (MiP.lft hj b.1) b.2).norm_le ω
  rw [MiP.prj_lft] at h1
  have h2 : (0 : ℝ) < 5 ^ (g.N - j) := by positivity
  unfold AdS.ang
  rw [abs_mul, abs_of_pos h2]
  calc _ ≤ (5 : ℝ) ^ (g.N - j) * (τ * (1 / 5 : ℝ) ^ (g.N - j)) := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h1) h2.le
    _ = τ * (5 * (1 / 5 : ℝ)) ^ (g.N - j) := by rw [mul_pow]; ring
    _ = τ := by norm_num

theorem dsp (B : Ba P.p k gM j) {K : ℝ} (hK : 0 < K) (hw : ∀ x T, T ≠ ∅ → K * w'.wt x T ≤ w.wt x T) {τ : ℝ} (hτ : 0 ≤ τ) (hτ3 : τ ≤ 3) {F : (s.prod w.swi).Om → FF M g.N}
    (hD : DBd g.N j (s.prod w.swi) (fun ω => (F ω).dat j P.p.x₀) (fun ω => (F ω).dat' j P.p.x₀) (fun ω => Qb g.N j (F ω).α) τ) {y : (s.prod w.swi).Om → Yy (side M j)} {lam : Si (side M j) → ℝ} {q : Si (side M j)} {R : ℕ} (hR : ∀ ω, P.IsRef j (F ω) (y ω) lam q R)
    (hZ : ∀ x, W x = 1 ∨ ∀ ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om, agr (y (mx w w' ω)) (y (mo w w' ω)) (prj g.N j x)) :
    DBd g.N j ((s.prod w'.swi).prod (CoP.oneW W hW).swi) (dz P j w w' F q R) (dz' P j w w' F q R) (da j w w' F q R) (2 * τ / K) := by
  have hA := ang_le B.hi hD
  have hs := fun ω ω' => same B.hi (hR ω) (hR ω') (fun b => (hA ω b).trans hτ3) (fun b => (hA ω' b).trans hτ3)
  have hu : (0 : ℝ) ≤ 2 * τ / K * (1 / 5 : ℝ) ^ (g.N - j) := by positivity
  have e : 2 * (τ * (1 / 5 : ℝ) ^ (g.N - j)) / K = 2 * τ / K * (1 / 5 : ℝ) ^ (g.N - j) := by ring
  refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
  · by_cases hb : dT (prj g.N j x) q ≤ R
    · rcases hZ x with h | h
      · exact ((mx_NB (hW := hW) hK hw h (hD.ζ_le x)).congr fun ω => if_pos hb).mono (le_of_eq e)
      · exact (CoP.nb0 x hu).congr fun ω => (if_pos hb).trans (by rw [((hs (mx w w' ω) (mo w w' ω)).1 _ hb (h ω).1).1, sub_self])
    · exact (CoP.nb0 x hu).congr fun ω => if_neg hb
  · by_cases hb : dT (prj g.N j x) q ≤ R
    · rcases hZ x with h | h
      · exact ((mx_NB (hW := hW) hK hw h (hD.ζ'_le x)).congr fun ω => if_pos hb).mono (le_of_eq e)
      · exact (CoP.nb0 x hu).congr fun ω => (if_pos hb).trans (by rw [((hs (mx w w' ω) (mo w w' ω)).1 _ hb (h ω).1).2, sub_self])
    · exact (CoP.nb0 x hu).congr fun ω => if_neg hb
  · by_cases hb : dT (prj g.N j x) q ≤ R ∧ dT (prj g.N j x + ev _ μ) q ≤ R
    · rcases hZ x with h | h
      · exact ((mx_NB (hW := hW) hK hw h (hD.a_le x μ)).congr fun ω => if_pos hb).mono (le_of_eq e)
      · exact (CoP.nb0 x hu).congr fun ω => (if_pos hb).trans (by rw [(hs (mx w w' ω) (mo w w' ω)).2 (prj g.N j x, μ) hb.1 hb.2 ((h ω).2 μ), sub_self])
    · exact (CoP.nb0 x hu).congr fun ω => if_neg hb

theorem dsp_real (hj : j ≤ g.N) {F : (s.prod w.swi).Om → FF M g.N} (hF : ∀ ω, (F ω).Real) (q : Si (side M j)) (R : ℕ) (ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om) : DReal (dz P j w w' F q R ω) (dz' P j w w' F q R ω) (da j w w' F q R ω) := by
  refine ⟨fun x => ?_, fun b => ?_⟩
  · unfold dz dz'
    split_ifs
    · rw [AdS.dat_real (hF _), AdS.dat_real (hF _), map_sub]
    · rw [map_zero]
  · unfold da
    split_ifs
    · rw [← AdS.Qb_real hj (hF (mx w w' ω)), ← AdS.Qb_real hj (hF (mo w w' ω)), ← Complex.ofReal_sub, Complex.ofReal_im]
    · rfl

/-- **the reference of the family with the additional switch.** -/
theorem refB (B : Ba P.p k gM j) (F3 : MinF3 P.p.δ P.p.Mc gM k) {Cd : ℝ} (hd : DatP P.p.δ P.p.Mc gM k Cd) (hCd : 1 ≤ Cd) {K : ℝ} (hK : 1 ≤ K) (hw : ∀ x T, T ≠ ∅ → K * w'.wt x T ≤ w.wt x T)
    (hS : SysH g.N j gM (s.prod w.swi)) (hS₁ : SysH g.N j gM ((s.prod w'.swi).prod (CoP.oneW W hW).swi)) {c : ℝ} (hc0 : 0 < c) (hc5 : c ≤ k.c₀ / 5) (h21 : 21 * (Cd * c) ≤ k.c₂) (hc1 : 2 * (Cd * c) / K ≤ k.c₁)
    {F : (s.prod w.swi).Om → FF M g.N} (hF : Rf P.p j (s.prod w.swi) F c) {y : (s.prod w.swi).Om → Yy (side M j)} {lam : Si (side M j) → ℝ} {q : Si (side M j)} {R : ℕ} (hR : ∀ ω, P.IsRef j (F ω) (y ω) lam q R)
    (hZ : ∀ x, W x = 1 ∨ ∀ ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om, agr (y (mx w w' ω)) (y (mo w w' ω)) (prj g.N j x)) :
    ∃ F₁ : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om → FF M g.N, FBd g.N j ((s.prod w'.swi).prod (CoP.oneW W hW).swi) F₁ (c + k.Cm * (2 * (Cd * c) / K)) ∧ (∀ ω, P.IsRef j (F₁ ω) (y (mx w w' ω)) lam q R) ∧
      ∀ ω (p : Pl (side M g.N)), dT (prj g.N j p.1) q ≤ R / 2 → ‖cur (F₁ ω).α p‖ ≤ ‖cur (F (mx w w' ω)).α p‖ + 2 * (2 * (k.Cm * (7 * (3 * (Cd * c)))) * (1 / 25 : ℝ) ^ (g.N - j)) * Real.exp (-(gM / 2) * (R / 2 : ℕ)) := by
  have hCm := k.Cm_le
  have hc2 := k.c₂_le; have hc01 := k.c₀_le; have hc0p := k.c₀_pos
  have hK0 : 0 < K := by linarith
  have hτ0 : 0 < Cd * c := by positivity
  have hD := dbd_of B hd hS hc0.le (by linarith) hF.cr hF.bd
  have hδ := dsp (hW := hW) B hK0 hw hτ0.le (by linarith) hD hR hZ
  have hσ0 : 0 ≤ 2 * (Cd * c) / K := by positivity
  have hσ2 : 2 * (Cd * c) / K ≤ 2 * (Cd * c) := div_le_self (by positivity) hK
  have hfix : FBd g.N j s (fun a => F (pairO a fun _ => false)) c := ⟨fun x => NeP.fix_NB (hF.bd.ψ_le x) _, fun x => NeP.fix_NB (hF.bd.ψ'_le x) _, fun x => NeP.fix_NB (hF.bd.dψ_le x) _, fun x => NeP.fix_NB (hF.bd.dψ'_le x) _,
    fun x => NeP.fix_NB (hF.bd.α_le x) _, fun x ν => NeP.fix_NB (hF.bd.dα_le x ν) _⟩
  have hF₀ : FBd g.N j ((s.prod w'.swi).prod (CoP.oneW W hW).swi) (fun ω => F (mo w w' ω)) c := TaP.fbd_fst (TaP.fbd_fst hfix)
  obtain ⟨-, a1⟩ := F3 M g.N j B.div B.hi P.p.K P.p.x₀ B.hx B.hx' _ hS₁ (fun ω => F (mo w w' ω)) _ _ _ (fun ω => hF.cr _) (MiP.FBd.mono' hF₀ hc5)
  obtain ⟨F₁, f1, f2, f3, f4⟩ := a1 _ _ _ _ hσ0 hc1 hδ
  have hdt := fun ω => AdS.crit_dat B.hi (f1 ω)
  have cr : ∀ ω, P.p.CritF j (F₁ ω) := fun ω => by
    obtain ⟨e1, e2, e3⟩ := hdt ω
    rw [AdS.crF, e1, e2, e3]; exact f1 ω
  -- the data in the ball
  have b1 : ∀ ω x, dT x q ≤ R → (F₁ ω).dat j P.p.x₀ x = (F (mx w w' ω)).dat j P.p.x₀ x ∧ (F₁ ω).dat' j P.p.x₀ x = (F (mx w w' ω)).dat' j P.p.x₀ x := fun ω x hx => by
    rw [(hdt ω).1, (hdt ω).2.1]
    refine ⟨?_, ?_⟩
    · show _ + dz P j w w' F q R ω x = _
      unfold dz; rw [if_pos hx]; ring
    · show _ + dz' P j w w' F q R ω x = _
      unfold dz'; rw [if_pos hx]; ring
  have b2 : ∀ ω (b : Bo (side M j)), dT b.1 q ≤ R → dT (b.1 + ev _ b.2) q ≤ R → Qb g.N j (F₁ ω).α b = Qb g.N j (F (mx w w' ω)).α b := fun ω b h1 h2 => by
    rw [(hdt ω).2.2]
    show _ + da j w w' F q R ω b = _
    unfold da; rw [if_pos ⟨h1, h2⟩]; ring
  refine ⟨F₁, MiP.FBd.addCl hF₀ f2, fun ω => ⟨cr ω, f4 ω (hF.re _) (dsp_real B.hi hF.re q R ω), fun x hx => ?_, fun b h1 h2 => ?_⟩, fun ω p hp => ?_⟩
  · rw [(b1 ω x hx).1]; exact (hR _).z x hx
  · rw [b2 ω b h1 h2]; exact (hR _).u b h1 h2
  · have c1 : FBd g.N j (SysPt _) (fun _ => F₁ ω) k.c₀ := MiP.FBd.mono' (TaP.fbd_pt f3 ω) (by
      have h1 := mul_le_mul_of_nonneg_left hc1 (zero_le_one.trans hCm)
      have h2 := k.small.2
      linarith)
    have c2 : FBd g.N j (SysPt _) (fun _ => F (mx w w' ω)) k.c₀ := MiP.FBd.mono' (TaP.fbd_pt hF.bd _) (by linarith)
    have h5 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - j) := by positivity
    have d2 : DBd g.N j (SysPt _) (fun _ => (F (mx w w' ω)).dat j P.p.x₀) (fun _ => (F (mx w w' ω)).dat' j P.p.x₀) (fun _ => Qb g.N j (F (mx w w' ω)).α) (3 * (Cd * c)) :=
      ⟨fun x => (CeP.nb_pt x ((hD.ζ_le x).norm_le _)).mono (by nlinarith), fun x => (CeP.nb_pt x ((hD.ζ'_le x).norm_le _)).mono (by nlinarith), fun x μ => (CeP.nb_pt x ((hD.a_le x μ).norm_le _)).mono (by nlinarith)⟩
    have hs3 : ∀ u v : ℂ, ‖u‖ ≤ Cd * c * (1 / 5 : ℝ) ^ (g.N - j) → ‖v‖ ≤ 2 * (Cd * c) / K * (1 / 5 : ℝ) ^ (g.N - j) → ‖u + v‖ ≤ 3 * (Cd * c) * (1 / 5 : ℝ) ^ (g.N - j) := fun u v h1 h2 => by
      have h3 := mul_le_mul_of_nonneg_right hσ2 h5
      refine (norm_add_le _ _).trans ?_
      linarith
    have d1 : DBd g.N j (SysPt _) (fun _ => (F₁ ω).dat j P.p.x₀) (fun _ => (F₁ ω).dat' j P.p.x₀) (fun _ => Qb g.N j (F₁ ω).α) (3 * (Cd * c)) := by
      rw [(hdt ω).1, (hdt ω).2.1, (hdt ω).2.2]
      exact ⟨fun x => CeP.nb_pt x (hs3 _ _ ((hD.ζ_le x).norm_le _) ((hδ.ζ_le x).norm_le ω)), fun x => CeP.nb_pt x (hs3 _ _ ((hD.ζ'_le x).norm_le _) ((hδ.ζ'_le x).norm_le ω)),
        fun x μ => CeP.nb_pt x (hs3 _ _ ((hD.a_le x μ).norm_le _) ((hδ.a_le x μ).norm_le ω))⟩
    have h6 := cur_far B (cr ω) (hF.cr _) c1 c2 (τ := 3 * (Cd * c)) (by positivity) (by linarith) d1 d2 (b1 ω) (b2 ω) p hp
    have h7 := norm_add_le (cur (F₁ ω).α p - cur (F (mx w w' ω)).α p) (cur (F (mx w w' ω)).α p)
    rw [sub_add_cancel] at h7
    linarith

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 8: (C3), first part -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba)
open AdS (Rf DatP ang)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cd : ℝ}

/-- the numbers of the first part of (C3). -/
structure Nk (P : RPar g) (A : RBase) (K cR Cd : ℝ) : Prop where
  ok : A.OK
  cR0 : 0 < cR
  hd : DatP P.p.δ P.p.Mc A.gM A.k Cd
  Cd1 : 1 ≤ Cd
  F3 : MinF3 P.p.δ P.p.Mc A.gM A.k
  ba : ∀ j, j ≤ g.N → Ba P.p A.k A.gM j
  n1 : cR ≤ A.k.c₀ / 5
  n2 : 21 * (Cd * cR) ≤ A.k.c₂
  n3 : 2 * (Cd * cR) / K ≤ A.k.c₁
  n4 : 2 * (A.k.Cm * Cd) ≤ K
  n5 : ∀ j, j ≤ g.N → 2 * (2 * (A.k.Cm * (7 * (3 * (Cd * cR))))) * Real.exp (-(A.gM / 2) * (P.rh j / 2 : ℕ)) ≤ 1 / 2 * P.Omg K j
  n6 : ∀ h i, h ≤ i → i < g.N → 3 * P.LL (i + 1) + 1 + A.γ / 4 ≤ A.γ / 4 * (5 ^ (i + 1 - h) * P.rh h)

/-! ## the weight of the additional switch -/

def wE (g' : ℝ) (E : ℕ) (x z : Si (side M g.N)) : ℝ := Real.exp (g' * ((E - dT z x : ℕ) : ℝ))

theorem wE_one {g' : ℝ} (hg : 0 ≤ g') (E : ℕ) (x z : Si (side M g.N)) : 1 ≤ wE g' E x z := Real.one_le_exp (by positivity)
theorem wE_far {g' : ℝ} {E : ℕ} {x z : Si (side M g.N)} (h : E ≤ dT z x) : wE g' E x z = 1 := by
  unfold wE; rw [Nat.sub_eq_zero_of_le h]; simp
theorem wE_self (g' : ℝ) (E : ℕ) (x : Si (side M g.N)) : wE g' E x x = Real.exp (g' * E) := by
  unfold wE; rw [MiP.dT_self, Nat.sub_zero]
theorem wE_lip {g' : ℝ} (hg : 0 ≤ g') (E : ℕ) (x z z' : Si (side M g.N)) : wE g' E x z ≤ Real.exp (g' * (dT z z' : ℝ)) * wE g' E x z' := by
  unfold wE
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hg)
  have h1 := MiP.dT_tri z' z x
  rw [MiP.dT_comm z' z] at h1
  exact_mod_cast (by omega : E - dT z x ≤ dT z z' + (E - dT z' x))

section
variable {ι : Type} [Fintype ι] {s : Sys (Si (side M g.N))} {w w' : Wts (Si (side M g.N)) ι} {W : Si (side M g.N) → ℝ} {hW : ∀ x, 1 ≤ W x} {j : ℕ} {K₁ J : Fam g} {w₀ : Wd M}

/-- **the family with the additional switch is admissible.** -/
theorem adm_new (N : Nk P A K cR Cd) (hK : 1 ≤ K) (hj : j ≤ g.N) (hw : ∀ x T, T ≠ ∅ → K * w'.wt x T ≤ w.wt x T)
    (hS : SysH g.N j A.gM (s.prod w.swi)) (hS₁ : SysH g.N j A.gM ((s.prod w'.swi).prod (CoP.oneW W hW).swi)) {X : (s.prod w.swi).Om → (↥J → Bool) → Yy (side M j)} (hX : P.Adm K cR (1 / 2) j (s.prod w.swi) K₁ J w₀ X)
    (hZ : ∀ x, W x = 1 ∨ ∀ (ω : ((s.prod w'.swi).prod (CoP.oneW W hW).swi).Om) k, agr (X (mx w w' ω) k) (X (mo w w' ω) k) (prj g.N j x)) :
    P.Adm K cR 1 j ((s.prod w'.swi).prod (CoP.oneW W hW).swi) K₁ J w₀ fun ω k => X (mx w w' ω) k where
  A1 := fun ω => hX.A1 _
  A2 := fun ω ω' => hX.A2 _ _
  A4 := fun ω => hX.A4 _
  A3 := fun k q hq => by
    obtain ⟨lam, F, h1, h2, h3⟩ := hX.A3 k q hq
    have hcR := N.cR0
    have hCd := N.Cd1
    have hCm := A.k.Cm_le
    have hK0 : 0 < K := by linarith
    have a0 : 0 < Cd * cR := by positivity
    have a1 : Cd * (1 / 2 * cR) = 1 / 2 * (Cd * cR) := by ring
    have a2 : 2 * (Cd * (1 / 2 * cR)) / K ≤ 2 * (Cd * cR) / K := div_le_div_of_nonneg_right (by linarith) hK0.le
    obtain ⟨F₁, f1, f2, f3⟩ := refB (hW := hW) (N.ba j hj) N.F3 N.hd hCd hK hw hS hS₁ (c := 1 / 2 * cR) (by positivity) (by linarith [N.n1]) (by linarith [N.n2]) (a2.trans N.n3) (F := F) ⟨fun ω => (h3 ω).crit, fun ω => (h3 ω).real, h1⟩ (y := fun ω => X ω k) h3
      fun x => (hZ x).imp id fun h ω => h ω k
    refine ⟨lam, F₁, MiP.FBd.mono' f1 ?_, fun ω p hp => ?_, f2⟩
    · have a3 : A.k.Cm * (2 * (Cd * (1 / 2 * cR)) / K) = A.k.Cm * Cd / K * cR := by ring
      have a4 : A.k.Cm * Cd / K ≤ 1 / 2 := by rw [div_le_iff₀ hK0]; linarith [N.n4]
      rw [a3]
      have := mul_le_mul_of_nonneg_right a4 hcR.le
      linarith
    · have b1 := f3 ω p hp
      have b2 := h2 (mx w w' ω) p hp
      have b3 := N.n5 j hj
      have h25 : (0 : ℝ) ≤ (1 / 25 : ℝ) ^ (g.N - j) := by positivity
      have b4 : 2 * (2 * (A.k.Cm * (7 * (3 * (Cd * (1 / 2 * cR))))) * (1 / 25 : ℝ) ^ (g.N - j)) * Real.exp (-(A.gM / 2) * (P.rh j / 2 : ℕ)) ≤ 1 / 2 * P.Omg K j * (1 / 25 : ℝ) ^ (g.N - j) := by
        have e := mul_le_mul_of_nonneg_right b3 h25
        refine le_trans ?_ e
        rw [a1]
        have e2 : 0 ≤ A.k.Cm * (Cd * cR) * (1 / 25 : ℝ) ^ (g.N - j) * Real.exp (-(A.gM / 2) * (P.rh j / 2 : ℕ)) := by positivity
        calc _ = 42 * (A.k.Cm * (Cd * cR) * (1 / 25 : ℝ) ^ (g.N - j) * Real.exp (-(A.gM / 2) * (P.rh j / 2 : ℕ))) := by ring
          _ ≤ 84 * (A.k.Cm * (Cd * cR) * (1 / 25 : ℝ) ^ (g.N - j) * Real.exp (-(A.gM / 2) * (P.rh j / 2 : ℕ))) := by linarith
          _ = _ := by ring
      linarith

end

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 9: (C3), first part: the assembly -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba)
open AdS (Rf DatP ang)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cd : ℝ}

/-- the system with the additional switch at a later height. -/
theorem sys_one {ι : Type} [Fintype ι] {s : Sys (Si (side M g.N))} {w' : Wts (Si (side M g.N)) ι} {γ : ℝ} (hγ : 0 ≤ γ) {j : ℕ} (hs : SysH g.N j (9 / 50 * γ) (s.prod w'.swi)) (E : ℕ) (x₀ : Si (side M g.N)) (hW : ∀ x, 1 ≤ wE (γ / 2 * (1 / 5 : ℝ) ^ (g.N - j)) E x₀ x) :
    SysH g.N j (17 / 25 * γ) ((s.prod w'.swi).prod (CoP.oneW (wE (γ / 2 * (1 / 5 : ℝ) ^ (g.N - j)) E x₀) hW).swi) := by
  have hg : 0 ≤ γ / 2 * (1 / 5 : ℝ) ^ (g.N - j) := by positivity
  have h1 := (prodNB (s.prod w'.swi) (CoP.oneW (wE (γ / 2 * (1 / 5 : ℝ) ^ (g.N - j)) E x₀) hW).swi x₀).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one hs (CoP.oneW_lip (hW := hW) hg fun x x' => wE_lip hg E x₀ x x')
  rw [mul_one] at h1
  refine TaP.lip_mono h1 (le_of_eq (by ring))

/-- a site over a removed site. -/
theorem dn_hold {h i : ℕ} (hi : h ≤ i) (hiN : i < g.N) {σ : Fam g} {q : Si (side M (i + 1))} (hq : q ∈ HO σ i) : dnTo (M := M) h (i + 1) q ∈ RR σ h := by
  rw [dnTo_nx hi]
  refine VeP.dn_RR σ i hi hiN.le _ ?_
  rw [GeP.RR_image σ hiN]; exact Finset.mem_image_of_mem _ hq

/-- (C3), first part. -/
theorem indC3 (N : Nn P A K cR) (T : Tw P A K cR) (Q : Nk P A K cR Cd) {h : ℕ} (hh : h < g.N) (hI : ∀ j, h < j → j ≤ g.N → P.RegInd A K cR j) : P.IndC3 A K cR h := by
  intro K₁ J w₀ s ι _ pl a r₂ hne ha hr₂ r hr hF hdis hKa hK hs Y hY i hi hiN q hq hqJ x hx hr'
  rw [Finset.mem_sdiff] at hq
  obtain ⟨hq, hnR⟩ := hq
  have hK1 := N.K1
  have hK0 : 0 < K := by linarith
  have hγ := T.γ0
  have hB : 0 ≤ 2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - h) * P.rh h) := by positivity
  set w := swL (g := g) h pl a r₂ hne ha hr₂ with hwd
  set w' := swL (g := g) h pl (fun i => a i / K) r₂ hne hK hr₂ with hwd'
  by_cases hne' : Nonempty s.Om
  swap
  · exact C1P.nb_empty (fun ⟨ω⟩ => hne' ⟨fstO (ordO ω)⟩) x _ hB
  obtain ⟨a₀⟩ := hne'
  obtain ⟨Z, X, L, hX, e1, e2, hloc⟩ := top T hF hdis hs hY (pairO a₀ fun _ => false) hi hiN
  by_cases hb : ∀ x, dT x q ≤ P.rh (i + 1) → x ∉ dpS K₁ (i + 1)
  swap
  · push Not at hb
    refine (CoP.nb0 x hB).congr fun ω => ?_
    obtain ⟨c1, c2⟩ := exc N T hiN hF hq hnR hqJ hb L.adm (pairO (fstO (ordO ω)) (sndO (ordO ω))) (pairO (fstO (ordO ω)) fun _ => false) (kapO ω) (kapO ω)
    rw [e1, e1, c1, c2, sub_self, Complex.ofReal_zero]
  -- the systems
  have hsS : SysH g.N h (9 / 10 * A.γ) (s.prod w.swi) := AdS.sys_fst hs.2
  have hS : SysH g.N (i + 1) (9 / 50 * A.γ) (s.prod w.swi) := sys_up hγ.le (by omega) (by omega) hsS
  have hS' : SysH g.N (i + 1) (9 / 50 * A.γ) (s.prod w'.swi) := sw_lip hK0 hS
  have hw : ∀ x T, T ≠ ∅ → K * w'.wt x T ≤ w.wt x T := sw_ne hK1
  -- the weight
  set D : ℕ := 7 * 5 ^ (i + 1 - h) * P.rh h / 2 with hD
  set E : ℕ := 5 ^ (g.N - (i + 1)) * D with hE
  set g' : ℝ := A.γ / 2 * (1 / 5 : ℝ) ^ (g.N - (i + 1)) with hg'
  have hg0 : 0 ≤ g' := by positivity
  have hW : ∀ z, 1 ≤ wE g' E x z := wE_one hg0 E x
  have hS₁ := sys_one hγ.le hS' E x hW
  have hγM := Q.ok.γ_le
  have hdn : ∀ k, dnTo (M := M) h (i + 1) q ∈ RR (stK K₁ J k) h := fun k => C1P.RR_mono' hF hh.le k (dn_hold hi hiN hq)
  have hZ : ∀ z, wE g' E x z = 1 ∨ ∀ (ω : ((s.prod w'.swi).prod (CoP.oneW (wE g' E x) hW).swi).Om) k, agr (X (mx w w' ω) k) (X (mo w w' ω) k) (prj g.N (i + 1) z) := fun z => by
    by_cases hz : E ≤ dT z x
    · exact Or.inl (wE_far hz)
    · refine Or.inr fun ω k => hloc _ _ k q (fun v hv => hY.A2 _ _ k v ⟨_, hdn k, hv⟩) _ ?_
      have b1 := TaP.dT_prj_low (N := g.N) (i := i + 1) (by omega) z x
      rw [hx] at b1
      have b2 : 5 ^ (g.N - (i + 1)) * dT (prj g.N (i + 1) z) q < 5 ^ (g.N - (i + 1)) * (D + 1) := by rw [mul_add, mul_one, ← hE]; omega
      have b3 := Nat.lt_of_mul_lt_mul_left b2
      omega
  have hXn := adm_new (hW := hW) Q hK1 (by omega) hw (CoP.sys_mono hS (by linarith)) (CoP.sys_mono hS₁ (by linarith)) hX hZ
  have hs2 : AdmSys A.γ (i + 1) ((s.prod w'.swi).prod (CoP.oneW (wE g' E x) hW).swi) J (A.γ / 20) hr' := sys_reg hγ.le (by norm_num) (by norm_num) hS₁ J hr'
  have c1 := sum_bd hiN hγ.le (hI (i + 1) (by omega) (by omega)) hF hdis hs2 hXn hnR hqJ hb hx
  have c2 := mid (R := (regW (i + 1) J (A.γ / 20) hr').swi) c1
  rw [wE_self] at c2
  refine (c2.congr fun ω => ?_).mono ?_
  · have d1 : mx w w' (pairO (s := s.prod w'.swi) (s' := (CoP.oneW (wE g' E x) hW).swi) (ordO ω) fun _ => true) = pairO (s' := w.swi) (fstO (ordO ω)) (sndO (ordO ω)) :=
      (mx_t (w := w) (w' := w') (hW := hW) (ω := pairO (s := s.prod w'.swi) (s' := (CoP.oneW (wE g' E x) hW).swi) (ordO ω) fun _ => true) rfl).trans (po_eq (w := w) (w' := w') (fstO (ordO ω)) (sndO (ordO ω)))
    have d2 : mx w w' (pairO (s := s.prod w'.swi) (s' := (CoP.oneW (wE g' E x) hW).swi) (ordO ω) fun _ => false) = pairO (s' := w.swi) (fstO (ordO ω)) fun _ => false := mx_f fun h => Bool.false_ne_true h
    rw [e2, e2, Complex.ofReal_sub, ← d1, ← d2]; rfl
  · have f1 : (7 * 5 ^ (i + 1 - h) * P.rh h : ℕ) ≤ 2 * D + 1 := by omega
    have f2 : (7 * 5 ^ (i + 1 - h) * P.rh h : ℝ) ≤ 2 * D + 1 := by exact_mod_cast f1
    have f3 : g' * E = A.γ / 2 * D := by
      rw [hg', hE]; push_cast
      calc _ = A.γ / 2 * D * ((1 / 5 : ℝ) * 5) ^ (g.N - (i + 1)) := by rw [mul_pow]; ring
        _ = _ := by norm_num
    have f4 := Q.n6 h i hi hiN
    set X₀ : ℝ := 5 ^ (i + 1 - h) * P.rh h with hX₀
    have f5 : K + Real.exp (3 * P.LL (i + 1)) ≤ K * Real.exp (3 * P.LL (i + 1) + 1) := by
      have h1 : 1 ≤ Real.exp (3 * P.LL (i + 1)) := Real.one_le_exp (by have := GeP.LL_ge N.good (i := i + 1) (by omega); linarith)
      have h2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [Real.exp_add]
      have h3 : 0 < Real.exp (3 * P.LL (i + 1)) := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left h2 h3.le, mul_le_mul_of_nonneg_left h1 hK0.le]
    rw [f3, div_le_iff₀ (Real.exp_pos _)]
    calc 2 * (K + Real.exp (3 * P.LL (i + 1))) ≤ 2 * (K * Real.exp (3 * P.LL (i + 1) + 1)) := by linarith
      _ ≤ 2 * (K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - h) * P.rh h + A.γ / 2 * D)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le) two_pos.le
          have g1 : -(3 / 2) * A.γ * 5 ^ (i + 1 - h) * P.rh h = -(3 / 2) * A.γ * X₀ := by rw [hX₀]; ring
          have g2 : 7 * X₀ ≤ 2 * D + 1 := by rw [hX₀]; linarith
          have g3 := mul_le_mul_of_nonneg_left g2 hγ.le
          rw [g1]; linarith
      _ = _ := by rw [Real.exp_add]; ring

end
end C3P
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 10: the constants; `StepC3` -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace C3P

noncomputable section

open NewLeanP5 (cd dT)
open ShQ (Ba)
open AdS (Rf DatP ang)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cd : ℝ}

theorem LL_add (hP : P.Good A K cR 1) {h : ℕ} : ∀ m, h + m ≤ g.N → P.LL (h + m) ≤ P.LL h + m := fun m => by
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := C1P.LL_next hP (i := h + m) (by omega)
    have h2 := C1P.log5.2
    have h3 := ih (by omega)
    rw [show h + (m + 1) = h + m + 1 by omega, h1]; push_cast; linarith

theorem nk_of (hA : A.OK) (hd : DatP A.δ A.Mc A.gM A.k Cd) (hCd : 1 ≤ Cd) (hK : 100 ≤ K) (hK1 : 2 * (A.k.Cm * Cd) ≤ K) (hK2 : 2000 ≤ A.γ * K) (hK3 : 16 ≤ A.gM * K) (hcR : 0 < cR) (r1 : cR ≤ A.k.c₀ / 5) (r2 : 21 * (Cd * cR) ≤ A.k.c₂) (r3 : 2 * (Cd * cR) ≤ A.k.c₁)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hη2 : η ≤ A.k.c₂) (hP : P.Good A K cR η) (hN : 0 < g.N) : Nk P A K cR Cd := by
  have hP1 : P.Good A K cR 1 := TyR.Good_mono hη (by linarith) hP
  have hL : ∀ i, i ≤ g.N → 4 ≤ P.LL i := fun i hi => by
    have h1 := hP.L_large i hi
    have h2 : 4 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    exact h2.trans h1
  have hK0 : 0 < K := by linarith
  have hlo : ∀ i, i ≤ g.N → K * P.LL i ≤ P.rh i := fun i hi => C1P.rh_lo hP1 (by linarith) hN hi
  have hγ := hA.γ_pos
  have hγ1 : A.γ ≤ 1 := by have := hA.γ_le; have := hA.gM_le; linarith
  have hg := hA.gM_pos
  have hCm := A.k.Cm_le
  refine ⟨hA, hcR, by rw [hP.hδ, hP.hMc]; exact hd, hCd, by rw [hP.hδ, hP.hMc]; exact hA.F3, fun j hj => ⟨by rw [hP.hδ]; exact hA.δ_pos, by rw [hP.hMc]; exact hA.Mc_le, hg, hA.gM_le, by rw [hP.hδ, hP.hMc]; exact hA.F1, by rw [hP.hδ, hP.hMc]; exact hA.hol, hP.hc₀, hP.div, hj, hP.x_pos.le, ?_⟩,
    r1, r2, (div_le_self (by positivity) (by linarith)).trans r3, hK1, fun j hj => ?_, fun h i hi hiN => ?_⟩
  · refine le_trans ?_ (hP.x_le.trans hη2)
    show _ ≤ P.p.x₀ * 5 ^ (g.N - 0)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hP.x_pos.le
  · have h1 := hL j hj
    have h2 := hlo j hj
    have h3 : 4 * (A.k.Cm * (21 * (Cd * cR))) ≤ 1 / 2 := by
      have a1 := mul_le_mul_of_nonneg_left r2 (zero_le_one.trans hCm)
      have a2 := A.k.small.1; have a3 := A.k.c₀_le
      linarith
    have h4 : P.rh j ≤ 2 * (P.rh j / 2) + 1 := by omega
    have h5 : (P.rh j : ℝ) ≤ 2 * (P.rh j / 2 : ℕ) + 1 := by exact_mod_cast h4
    have h6 : P.LL j ≤ A.gM / 2 * (P.rh j / 2 : ℕ) := by
      have b1 : K * P.LL j - 1 ≤ 2 * (P.rh j / 2 : ℕ) := by linarith
      have b2 := mul_le_mul_of_nonneg_left b1 hg.le
      have b3 := mul_le_mul_of_nonneg_right hK3 (by linarith : 0 ≤ P.LL j)
      nlinarith [hA.gM_le]
    have h7 : Real.exp (-P.LL j) = P.p.eh j := by
      unfold RPar.LL
      rw [neg_neg, Real.exp_log]
      unfold Par.eh; have := hP.e_pos; positivity
    have h8 : Real.exp (-(A.gM / 2) * (P.rh j / 2 : ℕ)) ≤ P.p.eh j := by
      rw [← h7]; exact Real.exp_le_exp.2 (by linarith)
    have h9 : 0 < P.p.eh j := by rw [← h7]; exact Real.exp_pos _
    have h10 : P.p.eh j ≤ P.Omg K j := by
      unfold RPar.Omg RPar.pk
      have c1 : (1 : ℝ) ≤ K ^ 6 := one_le_pow₀ (by linarith)
      have c2 : (1 : ℝ) ≤ P.rh j := by nlinarith
      have c3 : (1 : ℝ) ≤ P.LL j ^ 8 := one_le_pow₀ (by linarith)
      calc P.p.eh j = 1 * 1 * P.p.eh j * 1 := by ring
        _ ≤ K ^ 6 * P.rh j * P.p.eh j * P.LL j ^ 8 := by gcongr
    calc 2 * (2 * (A.k.Cm * (7 * (3 * (Cd * cR))))) * Real.exp (-(A.gM / 2) * (P.rh j / 2 : ℕ)) = 4 * (A.k.Cm * (21 * (Cd * cR))) * Real.exp (-(A.gM / 2) * (P.rh j / 2 : ℕ)) := by ring
      _ ≤ 1 / 2 * P.Omg K j := mul_le_mul h3 (h8.trans h10) (Real.exp_pos _).le (by norm_num)
  · have h1 := LL_add hP1 (h := h) (i + 1 - h) (by omega)
    rw [show h + (i + 1 - h) = i + 1 by omega] at h1
    have h2 := hL h (by omega)
    have h3 := hlo h (by omega)
    set m := i + 1 - h with hm
    have h4 : m + 1 ≤ 5 ^ m := Nat.lt_pow_self (by norm_num)
    have h5 : (m : ℝ) + 1 ≤ 5 ^ m := by exact_mod_cast h4
    have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h7 : ((m : ℝ) + 1) * (K * P.LL h) ≤ 5 ^ m * P.rh h := mul_le_mul h5 h3 (by nlinarith) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ A.γ / 4)
    have h9 : 500 * (((m : ℝ) + 1) * P.LL h) ≤ A.γ / 4 * (((m : ℝ) + 1) * (K * P.LL h)) := by
      have e : 0 ≤ ((m : ℝ) + 1) * P.LL h := by nlinarith
      calc _ = 2000 / 4 * (((m : ℝ) + 1) * P.LL h) := by ring
        _ ≤ A.γ * K / 4 * (((m : ℝ) + 1) * P.LL h) := mul_le_mul_of_nonneg_right (by linarith) e
        _ = _ := by ring
    nlinarith [mul_nonneg h6 (by linarith : 0 ≤ P.LL h - 4)]

end
end C3P

/-- **L11.** The terms that were taken out in finer steps depend very little on the labels that are introduced at the height `h`, and by terms of their own size on the regions. -/
theorem stepC3 [LamR] : StepC3 := by
  refine TyR.rlem_use (VeP.rlem_and C3P.st_all C1P.bas) fun A hA hδ hMc => ?_
  obtain ⟨Cd, hCd, hd⟩ := CoP.dat_bd hδ hMc hA.gM_pos hA.gM_le A.k
  have hγ := hA.γ_pos
  have hg := hA.gM_pos
  have hCm := A.k.Cm_le
  have hc0 := A.k.c₀_pos; have hc1 := A.k.c₁_pos; have hc2 := A.k.c₂_pos
  refine ⟨100 + 2 * (A.k.Cm * Cd) + 2000 / A.γ + 16 / A.gM, ?_, fun K hK => ⟨min (A.k.c₀ / 5) (min (A.k.c₂ / (21 * Cd)) (A.k.c₁ / (2 * Cd))), by positivity, fun cR hcR hcR1 => ⟨min (1 / (4 * K)) A.k.c₂, ?_, fun M κ _ g P hP hC h hh hI => ?_⟩⟩⟩
  · have : 0 ≤ 2 * (A.k.Cm * Cd) + 2000 / A.γ + 16 / A.gM := by positivity
    linarith
  · have : 0 < 2 * (A.k.Cm * Cd) + 2000 / A.γ + 16 / A.gM := by positivity
    have hK0 : 0 < K := by linarith
    positivity
  · have p1 : 0 < 2 * (A.k.Cm * Cd) := by positivity
    have p2 : 0 < 2000 / A.γ := by positivity
    have p3 : 0 < 16 / A.gM := by positivity
    have hK0 : 0 < K := by linarith
    have hη : 0 < min (1 / (4 * K)) A.k.c₂ := by positivity
    have h1 : 1 / (4 * K) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 2 * K * (1 / (4 * K)) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h3 : min (1 / (4 * K)) A.k.c₂ ≤ 1 / (4 * K) := min_le_left _ _
    obtain ⟨N, T⟩ := C3P.nt_of hγ (by linarith) hcR hη (h3.trans h1) ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2) hP (by omega) hC.1 hC.2
    have q1 : 2000 ≤ A.γ * K := by
      have := (div_le_iff₀ hγ).1 (by linarith : 2000 / A.γ ≤ K); linarith
    have q2 : 16 ≤ A.gM * K := by
      have := (div_le_iff₀ hg).1 (by linarith : 16 / A.gM ≤ K); linarith
    have r2 : 21 * (Cd * cR) ≤ A.k.c₂ := by
      have := (le_div_iff₀ (by positivity)).1 (hcR1.trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
    have r3 : 2 * (Cd * cR) ≤ A.k.c₁ := by
      have := (le_div_iff₀ (by positivity)).1 (hcR1.trans ((min_le_right _ _).trans (min_le_right _ _))); linarith
    have Q := C3P.nk_of hA hd hCd (by linarith) (by linarith) q1 q2 hcR (hcR1.trans (min_le_left _ _)) r2 r3 hη (h3.trans h1) (min_le_right _ _) hP (by omega)
    exact ⟨C3P.indC3 N T Q hh hI, C3P.indC3b N T hh hI⟩

end PaperLean

#print axioms PaperLean.stepC3
