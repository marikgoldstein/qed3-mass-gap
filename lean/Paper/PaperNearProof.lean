import PaperDensProof
import PaperShfProof

/-!
# `nearCmp : NearCmp`: near the site `x₁` the form and the rest of a step with regions agree with those of the hole-free side

Reading guide. `x₁` is not over `W c`, `c ∈ J`, and far from the regions of `K₁`; `F` is the reference around the block of `x₁`.
* Part A: a local function of any rate at the displaced reference in the labels of the step (`Pg`) against the same function at the folded data of the step (`ShQ.Ph`): `PgPh` (one system, labels in discs), `Ph_realg` (the real labels), from `compar`.
* Part B: energy with kernel: `TG` (hole-free) against `ShQ.TA` (step): `TGTA`; `TG_ff`: `TG` is the exponent of `StepOne` at the rotated labels.
* Part C: `ser_disc` (norm on the discs gives a power series), `t3_bdD`, `t1_bdD` (mixed differences of a series), `der_re` (derivatives of a real part), `eH_TG`, `wH_Pg`.
* Part D: `Ct`: geometry near `x₁`: live sites, no shift, the reference represents the configurations for every state; `Ct.eR`, `Ct.wR`: the step at real labels.
* Part E: `Ct.mixE`, `Ct.mixW`: the mixed differences of energy (orders at least 3) and interaction.
* Part F: `Dt.mSd`, `Dt.WSd`: functions with regions against the hole-free ones (third clause of `IndC1`), `Dt.gr`, `Dt.rgM`: the first order.
* Part H: `Dt.half` (cubes not over a region of `J`), `Dt.rest` (all cubes near `x₁`, one state fixed).
* Part I: the form: `Dt.q_k`, `Dt.q_w` (one cube), Part J: the numbers, Part K: `Dt.form1`, `Dt.form2`, `nearCmp`.
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL foSL foBL)
open AdS (foF dZ dZ' dA dph dT0 Cm8 Rf rhoC pw_step C7 Nr ang cx cuR pB)
open ShQ (Ba sv fo mu mu' Dza Dza' Dba Dzf Dzf' Dbf ba ba' bA tau6 Ph sys_lab famD famP dbd_pt hol_D mu_NB dat_all ba_add foB_ball foB_le)

attribute [local implicit_reducible] side

/-! # Part A: the hole-free side in the labels of the step, for local functions of any rate -/

section
variable [LamR]
variable {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ} {s : Sys (Si (side M N))}

/-- the weights of the labels. -/
abbrev wLb (hh : h < N) (gL : ℝ) (hgL : 0 ≤ gL) : Wts (Si (side M N)) (Lb (side M h)) := TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL

/-- the phase between the reference and the labels with the phases of the reference itself, and its partner. -/
def mG (h : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (x : Si (side M (h + 1))) : ℂ :=
  Complex.exp (-Complex.I * lam (bl (n := side M h) x)) * Complex.exp (-Complex.I * phs N h F.α x)
def mG' (h : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (x : Si (side M (h + 1))) : ℂ :=
  Complex.exp (Complex.I * lam (bl (n := side M h) x)) * Complex.exp (Complex.I * phs N h F.α x)

/-- the displacements of the reference. -/
def Dzg (p : Par M N) (h : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1) := dgL (mG h F lam) ∘ₗ TaP.dsZL (n := side M h) (p.ep h)
def Dzg' (p : Par M N) (h : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1) := dgL (mG' h F lam) ∘ₗ TaP.dsZL' (n := side M h) (p.ep h)

theorem Dzf_ap (t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (v : Lb (side M h) → ℂ) (x : Si (side M (h + 1))) : (Dzf p h t F lam v) x = mu p h t F lam x * TaP.dsZL (n := side M h) (p.ep h) v x := rfl
theorem Dzf'_ap (t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (v : Lb (side M h) → ℂ) (x : Si (side M (h + 1))) : (Dzf' p h t F lam v) x = mu' p h t F lam x * TaP.dsZL' (n := side M h) (p.ep h) v x := rfl
theorem Dzg_ap (F : FF M N) (lam : Si (side M h) → ℝ) (v : Lb (side M h) → ℂ) (x : Si (side M (h + 1))) : (Dzg p h F lam v) x = mG h F lam x * TaP.dsZL (n := side M h) (p.ep h) v x := rfl
theorem Dzg'_ap (F : FF M N) (lam : Si (side M h) → ℝ) (v : Lb (side M h) → ℂ) (x : Si (side M (h + 1))) : (Dzg' p h F lam v) x = mG' h F lam x * TaP.dsZL' (n := side M h) (p.ep h) v x := rfl

/-- a local function at the displaced reference. -/
def Pg (p : Par M N) (h : ℕ) (f : Si (side M (h + 1)) → FF M N → ℂ) (F : FF M N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : ℂ :=
  f q (sv p (h + 1) (F.dat (h + 1) p.x₀ + Dzg p h F lam v) (F.dat' (h + 1) p.x₀ + Dzg' p h F lam v) (Qb N (h + 1) F.α + Dbf p h v))

/-- a phase that is close to another one. -/
theorem ph_two {Q : Type} {S : Sys Q} {x : Q} {f f' : S.Om → ℂ} {ρ₀ : ℝ} (hρ : 6000 * ρ₀ ≤ 1) (hf : S.NB x (fun ω => f ω - f' ω) ρ₀) (e : ℂ) (he : ‖e‖ = 1) (r : ℂ) (hr : ‖r‖ = 1) (hf' : S.NB x (fun ω => r * Complex.exp (e * f ω)) (11 / 10)) :
    S.NB x (fun ω => r * Complex.exp (e * f' ω)) (12 / 10) ∧ S.NB x (fun ω => r * Complex.exp (e * f' ω) - r * Complex.exp (e * f ω)) (3 * ρ₀) := by
  have h0 := hf.nonneg
  have h1 := (hf.const_mul (-e)).exp_sub_one
  rw [norm_neg, he, one_mul] at h1
  have h2 : ρ₀ * Real.exp ρ₀ ≤ 2 * ρ₀ := by
    have h3 : Real.exp ρ₀ ≤ 2 := by
      have h4 := Real.exp_bound_div_one_sub_of_interval h0 (by linarith : ρ₀ < 1)
      refine h4.trans ?_
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have h5 : Real.exp ρ₀ - 1 ≤ 2 * ρ₀ := by
    have h4 := Real.exp_bound_div_one_sub_of_interval h0 (by linarith : ρ₀ < 1)
    have : 1 / (1 - ρ₀) ≤ 1 + 2 * ρ₀ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h6 : S.NB x (fun ω => r * Complex.exp (e * f' ω) - r * Complex.exp (e * f ω)) (3 * ρ₀) := by
    refine ((hf'.mul (h1.mono h5)).congr fun ω => ?_).mono (by linarith)
    have : Complex.exp (e * f' ω) = Complex.exp (e * f ω) * Complex.exp (-e * (f ω - f' ω)) := by rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  exact ⟨((hf'.add h6).congr fun ω => by ring).mono (by linarith), h6⟩

theorem mG_NB (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (x : Si (side M N)) :
    (s.NB x (fun ω => mG h (F ω) lam (prj N (h + 1) x)) (12 / 10) ∧ s.NB x (fun ω => mG' h (F ω) lam (prj N (h + 1) x)) (12 / 10)) ∧
    s.NB x (fun ω => mG h (F ω) lam (prj N (h + 1) x) - mu p h t (F ω) lam (prj N (h + 1) x)) (3 * rhoC k gM Cd Cc c Rc) ∧ s.NB x (fun ω => mG' h (F ω) lam (prj N (h + 1) x) - mu' p h t (F ω) lam (prj N (h + 1) x)) (3 * rhoC k gM Cd Cc c Rc) := by
  have hs2 : SysH N h (gM / 2) s := CoP.sys_mono (AdS.sysH_up C.B.hh C.hg' hs) C.hg2
  have hup : prj N h x = bl (n := side M h) (prj N (h + 1) x) := EnG.prj_step C.B.hh x
  have hc := (AdS.cmpF C.B C.hd C.hCd C.hcm hs2 C.ht C.hn C.hc C.hc' C.hc1 C.hxc hF (prj N h x) C.hR x (by rw [MiP.dT_self]; exact Nat.zero_le _)).2.2.2
  rw [hup] at hc
  obtain ⟨m1, m2⟩ := mu_NB C hs hF lam x
  obtain ⟨a1, a2⟩ := ph_two C.hρ hc (-Complex.I) (by rw [norm_neg, Complex.norm_I]) (Complex.exp (-Complex.I * lam (bl (n := side M h) (prj N (h + 1) x)))) (CoP.nexp _) m1
  obtain ⟨b1, b2⟩ := ph_two C.hρ hc Complex.I Complex.norm_I (Complex.exp (Complex.I * lam (bl (n := side M h) (prj N (h + 1) x)))) (CoP.nexp' _) m2
  exact ⟨⟨a1, b1⟩, a2, b2⟩

variable {gL ρ : ℝ} {hgL : 0 ≤ gL}

/-- **the data of the displaced reference**: size, and closeness to the data in the ball. -/
theorem dat_g (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) (hgL1 : gL ≤ 1) (hρ : 0 < ρ) (hρ1 : 12 * 3 ^ 9 * ρ ≤ 1) :
    DBd N (h + 1) (s.prod (wLb C.B.hh gL hgL).discs) (fun v => (F (fstO v)).dat (h + 1) p.x₀ + Dzg p h (F (fstO v)) lam (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v))
      (fun v => (F (fstO v)).dat' (h + 1) p.x₀ + Dzg' p h (F (fstO v)) lam (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v))
      (fun v => Qb N (h + 1) (F (fstO v)).α + Dbf p h (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (tau6 k gM Cd Cc c ρ Rc) ∧
    ∀ x, dT (prj N (h + 1) x) z ≤ r →
      (s.prod (wLb C.B.hh gL hgL).discs).NB x (fun v => (ba p h t (F (fstO v)) lam z r + Dza p h t (F (fstO v)) lam z r (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x) -
        ((F (fstO v)).dat (h + 1) p.x₀ + Dzg p h (F (fstO v)) lam (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x)) (200 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
      (s.prod (wLb C.B.hh gL hgL).discs).NB x (fun v => (ba' p h t (F (fstO v)) lam z r + Dza' p h t (F (fstO v)) lam z r (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x) -
        ((F (fstO v)).dat' (h + 1) p.x₀ + Dzg' p h (F (fstO v)) lam (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x)) (200 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
      ∀ μ, dT (prj N (h + 1) x + ev _ μ) z ≤ r →
        (s.prod (wLb C.B.hh gL hgL).discs).NB x (fun v => (bA p h t (F (fstO v)) z r + Dba p h z r (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x, μ) -
          (Qb N (h + 1) (F (fstO v)).α + Dbf p h (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x, μ)) (200 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) := by
  have hj : h + 1 ≤ N := C.B.hh
  have hu : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have hρ0 := AdS.rho_nn C
  have hCd := C.hCd
  have hc0 := C.hc
  have hcc : c ≤ k.c₀ := by have := k.c₂_le; have := C.hc'; nlinarith
  have hsM : SysH N h gM s := CoP.sys_mono (AdS.sysH_up C.B.hh C.hg' hs) (by linarith [C.hg2, C.B.hg])
  have hd := fun x μ => C.hd M N h C.B.hh.le p.K p.x₀ C.B.hx C.B.hx' s hsM F c hc0.le hcc hF.cr hF.bd (h + 1) (Nat.le_succ h) hj x μ
  have hdc : Cd * c * (1 / 5 : ℝ) ^ (N - h) ≤ Cd * c * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
    rw [pw_step C.B.hh]; nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < Cd) hc0) hu]
  obtain ⟨-, d2, d3⟩ := dat_all (hgL := hgL) C hs hF lam z r hgL1 hρ
  have hstep := TaP.dbd_step (h := h) p C.B.e_pos C.B.hh hρ hgL hgL1 (le_refl (12 * 3 ^ 9 * ρ))
  set w := wLb (M := M) C.B.hh gL hgL with hw
  set τ₁ : ℝ := 12 * 3 ^ 9 * ρ with hτ₁
  have hτ₁0 : 0 < τ₁ := by positivity
  have hm := fun x => mG_NB C hs hF lam x
  have lz := fun x => (NeP.fst_NB (s' := w.discs) (hm x).1.1).mul (NeP.snd_NB (s := s) (hstep.ζ_le x))
  have lz' := fun x => (NeP.fst_NB (s' := w.discs) (hm x).1.2).mul (NeP.snd_NB (s := s) (hstep.ζ'_le x))
  have dz : ∀ x, (s.prod w.discs).NB x (fun v => (mG h (F (fstO v)) lam (prj N (h + 1) x) - mu p h t (F (fstO v)) lam (prj N (h + 1) x)) * TaP.dsZL (n := side M h) (p.ep h) (discV w (2 * ρ / p.ek h) v) (prj N (h + 1) x)) _ := fun x => (NeP.fst_NB (s' := w.discs) (hm x).2.1).mul (NeP.snd_NB (s := s) (hstep.ζ_le x))
  have dz' : ∀ x, (s.prod w.discs).NB x (fun v => (mG' h (F (fstO v)) lam (prj N (h + 1) x) - mu' p h t (F (fstO v)) lam (prj N (h + 1) x)) * TaP.dsZL' (n := side M h) (p.ep h) (discV w (2 * ρ / p.ek h) v) (prj N (h + 1) x)) _ := fun x => (NeP.fst_NB (s' := w.discs) (hm x).2.2).mul (NeP.snd_NB (s := s) (hstep.ζ'_le x))
  have hl : 12 / 10 * (τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1))) ≤ 2 * τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by nlinarith [mul_pos hτ₁0 hu]
  have h100 : 0 ≤ 100 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have etau : ∀ A D : ℝ, A ≤ Cd * c * (1 / 5 : ℝ) ^ (N - (h + 1)) → D ≤ 2 * τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) → A + D ≤ tau6 k gM Cd Cc c ρ Rc * (1 / 5 : ℝ) ^ (N - (h + 1)) := fun A D h1 h3 => by
    unfold tau6; rw [← hτ₁]; linarith
  have h3 : 3 * rhoC k gM Cd Cc c Rc * (τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1))) ≤ 100 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
    have : τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) ≤ (1 / 5 : ℝ) ^ (N - (h + 1)) := mul_le_of_le_one_left hu.le hρ1
    calc _ ≤ 3 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hu.le
  refine ⟨⟨fun x => ?_, fun x => ?_, fun x μ => d2.a_le x μ⟩, fun x hx => ⟨?_, ?_, fun μ hμ => ?_⟩⟩
  · exact (((NeP.fst_NB (s' := w.discs) (hd x 0).1).add (lz x)).congr fun v => rfl).mono (etau _ _ hdc hl)
  · exact (((NeP.fst_NB (s' := w.discs) (hd x 0).2.1).add (lz' x)).congr fun v => rfl).mono (etau _ _ hdc hl)
  · refine (((d3 x hx).1.sub (dz x)).congr fun v => ?_).mono (by linarith)
    simp only [Pi.add_apply, Dzf_ap, Dzg_ap]; ring
  · refine (((d3 x hx).2.1.sub (dz' x)).congr fun v => ?_).mono (by linarith)
    simp only [Pi.add_apply, Dzf'_ap, Dzg'_ap]; ring
  · exact ((d3 x hx).2.2 μ hμ).mono (by linarith)
end

section
variable [LamR]
variable {M N i : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM : ℝ}

theorem fo_holg (B : Ba p k gM i) {gf cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gf cf i f BB) {s₁ : ℕ} (q : Si (side M i)) {L : Type} [Fintype L] (ζ ζ' : Sc M i) (a : Bf M i) (Dz Dz' : (L → ℂ) →ₗ[ℂ] Sc M i) (Db : (L → ℂ) →ₗ[ℂ] Bf M i)
    {R τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hτf : k.Cm * τ ≤ cf)
    (hb : ∀ v : L → ℂ, (∀ u, ‖v u‖ < R) → (∀ x, ‖(ζ + Dz v) x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) ∧ (∀ x, ‖(ζ' + Dz' v) x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) ∧ ∀ b, ‖(a + Db v) b‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) :
    DifferentiableOn ℂ (fun v => f q (fo p i s₁ q (ζ + Dz v) (ζ' + Dz' v) (a + Db v))) (Metric.ball 0 R) := by
  have h := hol_D B hf (foSL s₁ q ζ) (foSL s₁ q ζ') (foBL s₁ q a) (foSL s₁ q ∘ₗ Dz) (foSL s₁ q ∘ₗ Dz') (foBL s₁ q ∘ₗ Db) (R := R) h0 hτ hτf (fun v hv => by
    obtain ⟨b1, b2, b3⟩ := hb v hv
    refine ⟨fun x => ?_, fun x => ?_, fun b => ?_⟩
    · rw [LinearMap.comp_apply, ← map_add]; exact b1 _
    · rw [LinearMap.comp_apply, ← map_add]; exact b2 _
    · rw [LinearMap.comp_apply, ← map_add]; exact foB_le (by positivity) b3 b) q
  refine h.congr fun v _ => ?_
  unfold fo
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, ← map_add, ← map_add]

theorem fo_realg (B : Ba p k gM i) {gf cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gf cf i f BB) {s₁ : ℕ} (hs1 : 1 ≤ s₁) (hn : 4 * s₁ + 4 ≤ side M i) {q : Si (side M i)} {L : Type} {ζ : Sc M i} {a : Bf M i}
    {F : FF M N} (hFz : F.dat i p.x₀ = ζ) (hFa : Qb N i F.α = a) {Dz : (L → ℂ) →ₗ[ℂ] Sc M i} {Db : (L → ℂ) →ₗ[ℂ] Bf M i} {η : L → ℝ} {Ω τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hτf : k.Cm * τ ≤ cf)
    (hb1 : ∀ x, ‖(ζ + Dz fun u => (η u : ℂ)) x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) (hb3 : ∀ b, ‖(a + Db fun u => (η u : ℂ)) b‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) (hΩ : 0 ≤ Ω) (hΩ1 : 2 * (s₁ : ℝ) * Ω ≤ 1) (hΩ2 : 2 * (s₁ : ℝ) * Ω ≤ τ)
    {Y : Yy (side M i)} {μ : Si (side M i) → Circle} {A : Bo (side M i) → ℝ} (H : TyR.Near p s₁ q F Dz Db Ω η Y μ A) :
    f q (p.cF i s₁ Y q) = f q (fo p i s₁ q (ζ + Dz fun u => (η u : ℂ)) (CeP.cj (ζ + Dz fun u => (η u : ℂ))) (a + Db fun u => (η u : ℂ))) := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - i) := by positivity
  obtain ⟨lam, l1, l2, l3⟩ := TyR.near_fold hs1 hn hΩ hΩ1 H
  rw [hFz] at l1
  rw [hFa] at l2
  set z : Sc M i := ζ + Dz fun u => (η u : ℂ) with hz
  set aa : Bf M i := a + Db fun u => (η u : ℂ) with haa
  obtain ⟨s1, ⟨u1, u2, u3⟩, s2⟩ := famP B h0 hτ (ζ := foSL s₁ q z) (ζ' := foSL s₁ q (CeP.cj z)) (a := foBL s₁ q aa) (fun x => hb1 _) (fun x => by
    show ‖(starRingEnd ℂ) (z _)‖ ≤ _
    rw [RCLike.norm_conj]; exact hb1 _) (fun b => foB_le (by positivity) hb3 b)
  obtain ⟨t1, ⟨v1, v2, v3⟩, t2⟩ := famP B h0 hτ (ζ := p.fz i s₁ Y q) (ζ' := fun x => (starRingEnd ℂ) (p.fz i s₁ Y q x)) (a := p.fa i s₁ Y q) (fun x => by
      rw [l1 x, norm_mul, CoP.nexp, one_mul]; exact hb1 _) (fun x => by rw [RCLike.norm_conj, l1 x, norm_mul, CoP.nexp, one_mul]; exact hb1 _)
      (fun b => (l3 b).trans (mul_le_mul_of_nonneg_right hΩ2 h5.le))
  have hcF : p.cF i s₁ Y q = sv p i (p.fz i s₁ Y q) (fun x => (starRingEnd ℂ) (p.fz i s₁ Y q x)) (p.fa i s₁ Y q) := rfl
  rw [hcF]
  exact hf.gauge _ _ lam s1 t1 (MiP.FBd.mono' s2 hτf) (MiP.FBd.mono' t2 hτf) (fun y => by
    rw [v1, v2, u1, u2]
    refine ⟨l1 y, ?_⟩
    show (starRingEnd ℂ) (p.fz i s₁ Y q y) = _ * (starRingEnd ℂ) (foSL s₁ q z y)
    rw [l1 y, map_mul, ← Complex.exp_conj]
    congr 2
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]) (fun b => by
    rw [u3, v3]; exact l2 b) q
end

/-- what is used of `Compar`: any rates, no gauge function. -/
def CmpG [LamR] (δ Mc gM : ℝ) (k : MinC) (C c₁ : ℝ) : Prop := ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ →
  ∀ (gf g₂ cR κd : ℝ), 0 < g₂ → g₂ ≤ gf → gf ≤ gM → 0 < cR → C * cR ≤ c₁ → p.x₀ * 5 ^ (N - i) ≤ cR → 0 ≤ κd → κd ≤ cR →
    ∀ s : Sys (Si (side M N)), SysH N i (gf - g₂) s → ∀ (fld : Si (side M N) → Si (side M N)) (q : Si (side M i)) (R : ℕ), (∀ x x', dT (fld x) (fld x') ≤ dT x x') → (∀ x, dT (prj N i x) q ≤ 2 * R → fld x = x) →
      ∀ F₁ F₂ : s.Om → FF M N, (∀ ω, p.CritF i (F₁ ω)) → (∀ ω, p.CritF i (F₂ ω)) → FBd N i s F₁ cR → FBd N i (s.comap fld) F₂ cR →
        (∀ x, dT (prj N i x) q ≤ 2 * R →
          s.NB x (fun ω => (F₂ ω).dat i p.x₀ (prj N i x) - (F₁ ω).dat i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => (F₂ ω).dat' i p.x₀ (prj N i x) - (F₁ ω).dat' i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
          ∀ μ, dT (prj N i x + ev _ μ) q ≤ 2 * R → s.NB x (fun ω => Qb N i (F₂ ω).α (prj N i x, μ) - Qb N i (F₁ ω).α (prj N i x, μ)) (κd * (1 / 5 : ℝ) ^ (N - i))) →
        ∀ (cD B : ℝ) (f : Si (side M i) → FF M N → ℂ), C * cR ≤ cD → cD ≤ k.c₂ → Loc p gf cD i f B → ∀ x, prj N i x = q → s.NB x (fun ω => f q (F₁ ω) - f q (F₂ ω)) (C * B * (Real.exp (-g₂ * R) + κd / cR))

theorem cmpG [LamR] {δ Mc gM : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (hF1 : MinF1 δ Mc gM k) : ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ c₁ ≤ k.c₂ ∧ CmpG δ Mc gM k C c₁ := by
  obtain ⟨C, c₁, h1, h2, h3, H⟩ := compar δ Mc gM k hδ hMc hg hg1 hF1
  refine ⟨C, c₁, h1, h2, h3, ?_⟩
  intro M N i _ hi p e1 e2 e3 hd hx gf g₂ cR κd hg2 hgf hgfM hc hc1 hxc hκ hκc s hs fld q R f1 f2 F₁ F₂ c1 c2 b1 b2 hcl cD B f d1 d2 hf x hx'
  refine (H M N i hi p e1 e2 e3 hd hx gf g₂ cR κd hg2 hgf hgfM hc hc1 hxc hκ hκc s hs fld q R f1 f2 F₁ F₂ c1 c2 b1 b2 (fun _ => 0) (fun x hx => ?_)).1 cD B f d1 d2 hf x hx'
  obtain ⟨a1, a2, a3⟩ := hcl x hx
  refine ⟨a1.congr fun ω => ?_, a2.congr fun ω => ?_, fun μ hμ => (a3 μ hμ).congr fun ω => ?_⟩ <;> simp

section
variable [LamR]
variable {M N i : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM : ℝ}

theorem fo_cmpg (B : Ba p k gM i) {Cp c₁ : ℝ} (hCp : 1 ≤ Cp) (hc₁ : c₁ ≤ k.c₂) (hcm : CmpG p.δ p.Mc gM k Cp c₁) {gf g₂ cf BB : ℝ} (hg20 : 0 < g₂) (hg2f : g₂ ≤ gf) (hgfM : gf ≤ gM) {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gf cf i f BB) (hcf : cf ≤ k.c₂) {s₁ : ℕ} (hs1 : 1 ≤ s₁) (hn : 4 * s₁ + 4 ≤ side M i) (q : Si (side M i))
    {S : Sys (Si (side M N))} (hS : SysH N i (gf - g₂) S) {ζ ζ' ξ ξ' : S.Om → Sc M i} {a α : S.Om → Bf M i} {τ cR κd : ℝ} (h0 : 0 ≤ τ) (hcR : 0 < cR) (hτ : k.Cm * (9 * τ) ≤ cR) (hcR1 : Cp * cR ≤ c₁) (hcR2 : Cp * cR ≤ cf) (hxc : p.x₀ * 5 ^ (N - i) ≤ cR)
    (hκ : 0 ≤ κd) (hκc : κd ≤ cR) (hD : DBd N i S ζ ζ' a τ) (hE : DBd N i S ξ ξ' α τ) {R : ℕ} (hR : 2 * R ≤ s₁)
    (hcl : ∀ x, dT (prj N i x) q ≤ 2 * R → S.NB x (fun ω => ζ ω (prj N i x) - ξ ω (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧ S.NB x (fun ω => ζ' ω (prj N i x) - ξ' ω (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
      ∀ μ, dT (prj N i x + ev _ μ) q ≤ 2 * R → S.NB x (fun ω => a ω (prj N i x, μ) - α ω (prj N i x, μ)) (κd * (1 / 5 : ℝ) ^ (N - i))) :
    ∀ x, prj N i x = q → S.NB x (fun ω => f q (sv p i (ξ ω) (ξ' ω) (α ω)) - f q (fo p i s₁ q (ζ ω) (ζ' ω) (a ω))) (Cp * BB * (Real.exp (-g₂ * R) + κd / cR)) := by
  have hCm := k.Cm_le
  have hSM : SysH N i gM S := CoP.sys_mono hS (by linarith)
  have h9 : 9 * τ ≤ k.Cm * (9 * τ) := le_mul_of_one_le_left (by positivity) hCm
  have hcRc : cR ≤ k.c₂ := (le_mul_of_one_le_left hcR.le hCp).trans (hcR1.trans hc₁)
  have hcRf : cR ≤ cf := (le_mul_of_one_le_left hcR.le hCp).trans hcR2
  obtain ⟨fl, hfl1, hfl2, hfl3⟩ := fineFold M N i s₁ B.hi hn hs1 q
  have hS2 : SysH N i gM (S.comap fl) := CoP.sys_comap hSM B.hg.le hfl1
  obtain ⟨g1, g2, g3⟩ := famD B hS2 (by positivity) (h9.trans (hτ.trans hcRc)) (TyR.dbd_fold hSM B.hg.le B.hg1 B.hi hn q hfl2 h0 hD)
  obtain ⟨e1, e2, e3⟩ := famD B hSM h0 (by linarith) hE
  have hτc : k.Cm * τ ≤ cR := le_trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hCm)) hτ
  refine hcm M N i B.hi p rfl rfl B.hc₀ B.div B.hx gf g₂ cR κd hg20 hg2f hgfM hcR hcR1 hxc hκ hκc S hS fl q R hfl1 (fun x hx => hfl3 x (hx.trans hR)) _ _ e1 g1 (MiP.FBd.mono' e3 hτc) (MiP.FBd.mono' g3 hτ) (fun x hx => ?_) cf BB f hcR2 hcf hf
  obtain ⟨c1, c2, c3⟩ := hcl x hx
  have hfx : fold s₁ q (prj N i x) = prj N i x := (foldLaw (side M i) s₁ hn hs1 q).2.1 _ (hx.trans hR)
  refine ⟨c1.congr fun ω => ?_, c2.congr fun ω => ?_, fun μ hμ => (c3 μ hμ).congr fun ω => ?_⟩
  · rw [(g2 ω).1, (e2 ω).1]
    show ζ ω (fold s₁ q (prj N i x)) - _ = _
    rw [hfx]
  · rw [(g2 ω).2.1, (e2 ω).2.1]
    show ζ' ω (fold s₁ q (prj N i x)) - _ = _
    rw [hfx]
  · rw [(g2 ω).2.2, (e2 ω).2.2]
    show TyR.foB s₁ q (a ω) (prj N i x, μ) - _ = _
    rw [foB_ball hn hs1 q (a ω) (prj N i x, μ) (hx.trans hR) (hμ.trans hR)]
end

section
variable [LamR]
variable {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ} {s : Sys (Si (side M N))}

/-- the numbers of the height `h+1` for a local function of the rate `gf`; `g₂` : the rate of the comparison. -/
structure N7g (p : Par M N) (k : MinC) (gM Cd Cc c ρ g' gL gf g₂ cf cb Cp c₂' : ℝ) (h Rc s₁ : ℕ) : Prop where
  B : Ba p k gM (h + 1)
  hcf : cf ≤ k.c₂
  hCp : 1 ≤ Cp
  hc₂ : c₂' ≤ k.c₂
  hcm : CmpG p.δ p.Mc gM k Cp c₂'
  cb0 : 0 < cb
  h1 : k.Cm * (9 * tau6 k gM Cd Cc c ρ Rc) ≤ cb
  h2 : Cp * cb ≤ c₂'
  h3 : Cp * cb ≤ cf
  h4 : p.x₀ * 5 ^ (N - (h + 1)) ≤ cb
  h5 : 200 * rhoC k gM Cd Cc c Rc ≤ cb
  rho : 0 < ρ
  rho1 : 12 * 3 ^ 9 * ρ ≤ 1
  g20 : 0 < g₂
  g2f : g₂ ≤ gf
  gfM : gf ≤ gM
  rate : g' + gL ≤ gf - g₂
  gL1 : gL ≤ 1
  s1 : 1 ≤ s₁
  sn : 4 * s₁ + 4 ≤ side M (h + 1)

variable {ρ gL gf g₂ cf cb Cp c₂' BB : ℝ} {hgL : 0 ≤ gL} {s₁ : ℕ}

/-- **the two functions**: holomorphic, close to each other. -/
theorem PgPh (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (Q : N7g p k gM Cd Cc c ρ g' gL gf g₂ cf cb Cp c₂' h Rc s₁) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) {f : Si (side M (h + 1)) → FF M N → ℂ}
    (hf : Loc p gf cf (h + 1) f BB) {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + s₁ ≤ r) :
    (∀ ω, DifferentiableOn ℂ (Ph p h t f (F ω) lam z r s₁ q) (Metric.ball 0 (2 * ρ / p.ek h)) ∧ DifferentiableOn ℂ (Pg p h f (F ω) lam q) (Metric.ball 0 (2 * ρ / p.ek h))) ∧
    ∀ x, prj N (h + 1) x = q → ∀ R : ℕ, 2 * R ≤ s₁ →
      (s.prod (wLb C.B.hh gL hgL).discs).NB x (fun v => Pg p h f (F (fstO v)) lam q (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v) - Ph p h t f (F (fstO v)) lam z r s₁ q (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v))
        (Cp * BB * (Real.exp (-g₂ * R) + 200 * rhoC k gM Cd Cc c Rc / cb)) := by
  obtain ⟨d1, -, -⟩ := dat_all (hgL := hgL) C hs hF lam z r Q.gL1 Q.rho
  obtain ⟨d2, d3⟩ := dat_g (hgL := hgL) C hs hF lam z r Q.gL1 Q.rho Q.rho1
  have hCm := k.Cm_le
  have hρ0 := AdS.rho_nn C
  have hek : 0 < p.ek h := OnS.ek_pos p h C.B.e_pos
  have hR : 0 < 2 * ρ / p.ek h := by have := Q.rho; positivity
  have hτ0 : 0 ≤ tau6 k gM Cd Cc c ρ Rc := by have := C.hCd; have := C.hc; have := Q.rho; unfold tau6; positivity
  set τ := tau6 k gM Cd Cc c ρ Rc with hτ
  have hcbf : cb ≤ cf := (le_mul_of_one_le_left Q.cb0.le Q.hCp).trans Q.h3
  have hcbc : cb ≤ k.c₂ := hcbf.trans Q.hcf
  have h9 : 9 * τ ≤ cb := (le_mul_of_one_le_left (by positivity) hCm).trans Q.h1
  have hτ1 : τ ≤ k.c₂ := by linarith
  have hτc : k.Cm * τ ≤ cb := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) Q.h1
  have hτf : k.Cm * τ ≤ cf := hτc.trans hcbf
  have hS := sys_lab C.B.hh hs hgL
  have hS' : SysH N (h + 1) (gf - g₂) (s.prod (wLb C.B.hh gL hgL).discs) := CoP.sys_mono hS Q.rate
  have hSM : SysH N (h + 1) gM (s.prod (wLb C.B.hh gL hgL).discs) := CoP.sys_mono hS' (by have := Q.g20; have := Q.gfM; linarith)
  refine ⟨fun ω => ⟨?_, ?_⟩, fun x hx R hR2 => ?_⟩
  · exact fo_holg Q.B hf q _ _ _ _ _ _ hτ0 hτ1 hτf fun v hv => dbd_pt Q.B.hi hR (ζ := fun ω v => ba p h t (F ω) lam z r + Dza p h t (F ω) lam z r v) (ζ' := fun ω v => ba' p h t (F ω) lam z r + Dza' p h t (F ω) lam z r v)
      (a := fun ω v => bA p h t (F ω) z r + Dba p h z r v) d1 ω fun u => (hv u).le
  · exact hol_D Q.B hf _ _ _ _ _ _ hτ0 hτ1 hτf (fun v hv => dbd_pt Q.B.hi hR (ζ := fun ω v => (F ω).dat (h + 1) p.x₀ + Dzg p h (F ω) lam v) (ζ' := fun ω v => (F ω).dat' (h + 1) p.x₀ + Dzg' p h (F ω) lam v)
      (a := fun ω v => Qb N (h + 1) (F ω).α + Dbf p h v) d2 ω fun u => (hv u).le) q
  · exact fo_cmpg Q.B Q.hCp Q.hc₂ Q.hcm Q.g20 Q.g2f Q.gfM hf Q.hcf Q.s1 Q.sn q hS' hτ0 Q.cb0 Q.h1 Q.h2 Q.h3 Q.h4 (by positivity) Q.h5 d1 d2 hR2 (fun x' hx' => by
      have a1 : dT (prj N (h + 1) x') z ≤ r := (MiP.dT_tri _ q z).trans (by omega)
      obtain ⟨b1, b2, b3⟩ := d3 x' a1
      exact ⟨b1, b2, fun μ hμ => b3 μ ((MiP.dT_tri _ q z).trans (by omega))⟩) x hx
end

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {ρ gL gf g₂ cf cb Cp c₂' BB : ℝ} {s₁ : ℕ}

theorem Ph_realg (hL : EffLin) (hC : EffCen) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (Q : N7g P.p k gM Cd Cc c ρ g' gL gf g₂ cf cb Cp c₂' h Rc s₁) (hgL : 0 ≤ gL) {cR : ℝ} (C₀ : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc cR) (C' : C7 P.p k cs Cd t cR c₇ Ω)
    {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) (hF₀ : Rf P.p h (SysPt _) (fun _ => F) cR) {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {f : Si (side M (h + 1)) → FF M g.N → ℂ}
    (hf : Loc P.p gf cf (h + 1) f BB) {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + s₁ ≤ r) (H : ∀ x : Si (side M (h + 1)), dT x z ≤ r + 8 → Nr P h t Ω F y lam (bl (n := side M h) x))
    {Ω₁ T : ℝ} (hΩ₁ : 0 ≤ Ω₁) (hT : 0 ≤ T) (hcu : ∀ q' : Pl (side M (h + 1)), pB r z q' → |cuR (ang (h + 1) F) q'| ≤ Ω₁) (hT1 : 200 * (P.p.ek h * T) ≤ 1) (hT2 : T ≤ 2 * ρ / P.p.ek h)
    (hΩ1 : 2 * (s₁ : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) ≤ 1) (hΩ2 : 2 * (s₁ : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) ≤ tau6 k gM Cd Cc c ρ Rc)
    {Y : Yy (side M (h + 1))} {L : Lb (side M h) → ℝ} (hLT : ∀ u, |L u| ≤ T) (hY1 : ∀ x, dT x z ≤ r → Y.1 x = P.p.zc h t c₇ y x + ((L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ)))
    (hY2 : ∀ b : Bo (side M (h + 1)), dT b.1 z ≤ r → dT (b.1 + ev _ b.2) z ≤ r → Y.2 b = fib (n := side M h) y.2 (lnk fun b' => P.p.tc h t c₇ y b' + P.p.ek h * L (Sum.inr b')) b) :
    f q (P.p.cF (h + 1) s₁ Y q) = Ph P.p h t f F lam z r s₁ q fun u => (L u : ℂ) := by
  have hj : h + 1 ≤ g.N := C.B.hh
  have hFr : F.Real := hF.re fun i => i.elim
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h C.B.e_pos
  have hR : 0 < 2 * ρ / P.p.ek h := by have := Q.rho; positivity
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  have hρ0 := AdS.rho_nn C₀
  -- the bounds of the data
  obtain ⟨d1, -, -⟩ := dat_all (hgL := hgL) C (AdS.sysPt_h (g := g) (h + 1) C.hg') hF lam z r Q.gL1 Q.rho
  have hτ0 : 0 ≤ tau6 k gM Cd Cc c ρ Rc := by have := C.hCd; have := C.hc; have := Q.rho; have := AdS.rho_nn C; unfold tau6; positivity
  have hCm := k.Cm_le
  have hcbf : cb ≤ cf := (le_mul_of_one_le_left Q.cb0.le Q.hCp).trans Q.h3
  have hcbc : cb ≤ k.c₂ := hcbf.trans Q.hcf
  have h9 : 9 * tau6 k gM Cd Cc c ρ Rc ≤ cb := (le_mul_of_one_le_left (by positivity) hCm).trans Q.h1
  have hτf : k.Cm * tau6 k gM Cd Cc c ρ Rc ≤ cf := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (Q.h1.trans hcbf)
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  have hpt := dbd_pt Q.B.hi hR (ζ := fun _ v => ba P.p h t F lam z r + Dza P.p h t F lam z r v) (ζ' := fun _ v => ba' P.p h t F lam z r + Dza' P.p h t F lam z r v)
      (a := fun _ v => bA P.p h t F z r + Dba P.p h z r v) d1 ω₀ (v := fun u => (L u : ℂ)) fun u => by rw [AdS.nr]; exact (hLT u).trans hT2
  -- a critical configuration with the data at labels 0
  have hpt0 := dbd_pt Q.B.hi hR (ζ := fun _ v => ba P.p h t F lam z r + Dza P.p h t F lam z r v) (ζ' := fun _ v => ba' P.p h t F lam z r + Dza' P.p h t F lam z r v)
      (a := fun _ v => bA P.p h t F z r + Dba P.p h z r v) d1 ω₀ (v := 0) fun u => by rw [Pi.zero_apply, norm_zero]; exact hR.le
  simp only [map_zero, add_zero] at hpt0
  obtain ⟨-, ⟨f1, f2, f3⟩, -⟩ := famP Q.B hτ0 (by linarith) hpt0.1 hpt0.2.1 hpt0.2.2
  -- the new configuration in the gauge
  set gam : Si (side M (h + 1)) → Circle := fun x => Circle.exp (-((phs g.N h (foF P.p h t F (bl (n := side M h) x)).α x).re + (fun _ => (0 : ℝ)) x)) with hgam
  have hW : AdS.Nw P h t c₇ F y z r L (fun _ => 0) (gY gam Y) gam := by
    refine ⟨fun x hx => ?_, fun b hb hb' => ?_, fun x _ => rfl, fun x b' _ _ => ?_⟩
    · show (gam x : ℂ) * Y.1 x = _
      rw [hY1 x hx]
    · show gam b.1 * Y.2 b * (gam (b.1 + ev _ b.2))⁻¹ = _
      rw [hY2 b hb hb']
    · rw [abs_mul, abs_of_pos hek]
      have := mul_le_mul_of_nonneg_left (hLT (Sum.inr b')) hek.le
      linarith
  obtain ⟨n1, n2, n3⟩ := AdS.newRef hL hC C₀ C' hF₀ H hW
  -- the displacement in values
  have hdA : ∀ b, ‖dA P.p h t F z r L b‖ ≤ (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T))) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := fun ⟨x, μ⟩ => by
    have h1 := AdS.dsp_DBd C₀ (AdS.sysPt_h (g := g) (h + 1) C.hg') hF₀ lam z r (fun _ => L) (σ := 6 * (P.p.ek h * T)) (by positivity) (AdS.LBd_const (P := P) (L := fun _ => L) C.B.e_pos hT fun u _ => ⟨L u, hLT u, fun _ => rfl⟩)
    obtain ⟨x', rfl⟩ := MiP.fib_ne (M := M) hj x
    exact (h1.a_le x' μ).norm_le ω₀
  set A : Bo (side M (h + 1)) → ℝ := fun b => 5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b + dA P.p h t F z r L b).re with hA
  have hAi : ∀ b, (Qb g.N (h + 1) F.α b + dA P.p h t F z r L b).im = 0 := fun b => by
    have e1 := Complex.conj_eq_iff_im.1 (Complex.conj_eq_iff_re.2 (AdS.Qb_real hj hFr b))
    rw [Complex.add_im, e1, n3.2 b, add_zero]
  have hAc : ∀ b, ((A b : ℝ) : ℂ) = 5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b + dA P.p h t F z r L b) := fun b => by
    rw [hA]; push_cast
    rw [Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hAi b))]
  have hbd := ba_add (p := P.p) (h := h) (t := t) F lam z r L
  set μ : Si (side M (h + 1)) → Circle := fun x => Circle.exp (-lam (bl (n := side M h) x)) * gam x with hμ
  have hNear : TyR.Near P.p s₁ q (sv P.p (h + 1) (ba P.p h t F lam z r) (ba' P.p h t F lam z r) (bA P.p h t F z r)) (Dza P.p h t F lam z r) (Dba P.p h z r)
      (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) L Y μ A := by
    have hin : ∀ x, dT x q ≤ s₁ → dT x z ≤ r := fun x hx => (MiP.dT_tri x q z).trans (by omega)
    refine ⟨fun x hx => ?_, fun b hb hb' => ⟨?_, ?_⟩, fun q' hq' => ?_⟩
    · have e1 := n1 x (hin x hx)
      have e2 := congrFun hbd.1 x
      rw [Pi.add_apply, Pi.add_apply] at e2
      rw [f1, e2, e1]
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
    · have e2 := congrFun hbd.2.2 b
      rw [Pi.add_apply, Pi.add_apply] at e2
      rw [f3, e2, Complex.ofReal_mul, hAc, ← mul_assoc]
      have e6 : (((1 / 5 : ℝ) ^ (g.N - (h + 1)) : ℝ) : ℂ) * 5 ^ (g.N - (h + 1)) = 1 := by push_cast; exact AdS.p5c _
      rw [e6, one_mul]
    · have e7 : TyR.cuR A q' = cuR (ang (h + 1) F) q' + cuR (fun b => 5 ^ (g.N - (h + 1)) * (dA P.p h t F z r L b).re) q' := by
        rw [hA]; unfold TyR.cuR cuR ang; simp only [Complex.add_re]; ring
      rw [e7]
      refine (abs_add_le _ _).trans (add_le_add (hcu q' fun i j => hin _ (hq' i j)) (AdS.cuR_le (fun b => ?_) q'))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 ^ (g.N - (h + 1)))]
      have e8 := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hdA b)) (by positivity : (0 : ℝ) ≤ 5 ^ (g.N - (h + 1)))
      refine e8.trans (le_of_eq ?_)
      linear_combination (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T))) * AdS.p5 (g.N - (h + 1))
  have hΩ0 : 0 ≤ Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T))) := by positivity
  have hfin := fo_realg Q.B hf Q.s1 Q.sn f1 f3 (L := Lb (side M h)) (η := L) hτ0 (by linarith) hτf hpt.1 hpt.2.2 hΩ0 hΩ1 hΩ2 hNear
  rw [hfin]
  unfold Ph
  have hcj : ba' P.p h t F lam z r + (Dza' P.p h t F lam z r fun u => (L u : ℂ)) = CeP.cj (ba P.p h t F lam z r + Dza P.p h t F lam z r fun u => (L u : ℂ)) := by
    rw [hbd.1, hbd.2.1]
    funext x
    show F.dat' (h + 1) P.p.x₀ x + dZ' P.p h t F lam z r L x = (starRingEnd ℂ) (F.dat (h + 1) P.p.x₀ x + dZ P.p h t F lam z r L x)
    rw [map_add, AdS.dat_real hFr, n3.1 x]
  rw [hcj]

end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL foSL foBL)
open AdS (foF dZ dZ' dA dph dT0 Cm8 Rf rhoC pw_step C7 Nr ang cx cuR pB)
open ShQ (Ba sv fo mu mu' Dza Dza' Dba Dzf Dzf' Dbf ba ba' bA tau6 Ph sys_lab famD famP dbd_pt hol_D mu_NB dat_all ba_add foB_ball foB_le Kh Kf TA fE d1 d2 der_dc d_sub dc res_NB prod_diff ker_hol KhKf)

attribute [local implicit_reducible] side

/-! # Part B: energy and kernel -/

section
variable [LamR]
variable {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ} {s : Sys (Si (side M N))}

/-- the exponent of the kernel at the displaced reference. -/
def Kg (p : Par M N) (h : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (y₁ : Si (side M h)) (v : Lb (side M h) → ℂ) : ℂ :=
  kerE N h F.α (F.dat (h + 1) p.x₀ + Dzg p h F lam v) (F.dat' (h + 1) p.x₀ + Dzg' p h F lam v) (F.dat h p.x₀) (F.dat' h p.x₀) y₁

/-- energy and kernel at the cube `q` at the displaced reference. -/
def TG (p : Par M N) (h : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : ℂ :=
  ((p.e₀ ^ 2)⁻¹ : ℝ) * (Pg p h (fE p h) F lam q v + if off (n := side M h) q = 0 then Kg p h F lam (bl (n := side M h) q) v else 0)

variable {ρ gL : ℝ} {hgL : 0 ≤ gL}

set_option maxHeartbeats 1600000 in
theorem KhKg (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (hgL1 : gL ≤ 1) (hgg : g' + gL ≤ 1) (hρ : 0 < ρ) (hτ1 : tau6 k gM Cd Cc c ρ Rc ≤ 1) (hρ4 : 12 * 3 ^ 9 * ρ ≤ 1 / 4) (y₁ : Si (side M h)) {x : Si (side M N)} (hx : prj N h x = y₁) :
    (s.prod (wLb C.B.hh gL hgL).discs).NB x (fun v => Kh p h t (F (fstO v)) lam y₁ (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (10 ^ 12 * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
    (s.prod (wLb C.B.hh gL hgL).discs).NB x (fun v => Kg p h (F (fstO v)) lam y₁ (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (10 ^ 12 * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
    (s.prod (wLb C.B.hh gL hgL).discs).NB x (fun v => Kh p h t (F (fstO v)) lam y₁ (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v) - Kg p h (F (fstO v)) lam y₁ (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v))
      (10 ^ 13 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) := by
  have hj : h + 1 ≤ N := C.B.hh
  set l : ℝ := (1 / 5 : ℝ) ^ (N - (h + 1)) with hl
  have hl0 : 0 < l := by positivity
  set τ := tau6 k gM Cd Cc c ρ Rc with hτ
  set ρ₀ := rhoC k gM Cd Cc c Rc with hρ₀
  have hρ0 : 0 ≤ ρ₀ := AdS.rho_nn C
  have hCd := C.hCd
  have hc0 := C.hc
  have hτ0 : 0 ≤ τ := by rw [hτ]; unfold tau6; positivity
  have hρ1 : 6000 * ρ₀ ≤ 1 := C.hρ
  have hcτ : Cd * c ≤ τ := by rw [hτ]; unfold tau6; rw [← hρ₀]; nlinarith
  have hrτ : 100 * ρ₀ ≤ τ := by rw [hτ]; unfold tau6; rw [← hρ₀]; have : 0 < Cd * c := by positivity
                                nlinarith
  have hcc : c ≤ k.c₀ := by have := k.c₂_le; have := C.hc'; nlinarith
  have hs2 : SysH N h (gM / 2) s := CoP.sys_mono (AdS.sysH_up C.B.hh C.hg' hs) C.hg2
  have hsM : SysH N h gM s := CoP.sys_mono hs2 (by linarith [C.B.hg])
  have hS := sys_lab (gL := gL) C.B.hh hs hgL
  set w := wLb (M := M) C.B.hh gL hgL with hw
  have hpwh := pw_step C.B.hh
  have hNh : N - h = (N - (h + 1)) + 1 := by omega
  -- the fine points over the sites of the block
  have hfib : ∀ x₁ : Offs, ∃ x' : Si (side M N), prj N (h + 1) x' = pt (n := side M h) y₁ x₁ ∧ prj N h x' = y₁ := fun x₁ => by
    obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hj (pt (n := side M h) y₁ x₁)
    exact ⟨x', hx', by rw [MiP.prj_lt C.B.hh, hx']; exact AvP.bl_pt (n := side M h) y₁ x₁⟩
  have hmv : ∀ (x' : Si (side M N)) {f : (s.prod w.discs).Om → ℂ} {B : ℝ}, prj N h x' = y₁ → (s.prod w.discs).NB x' f B → (s.prod w.discs).NB x f (243 * B) := fun x' f B hx' hf => by
    have h1 := MiP.mv hS (by have := C.hg'; linarith) hgg 5 (x := x) (x' := x') (by
      have h2 := MiP.dT_fib C.B.hh.le (x := x) (x' := x') (hx'.trans hx.symm)
      rw [hNh, pow_succ] at h2; omega) hf
    exact h1.mono (le_of_eq (by norm_num))
  -- what is known at the points
  have hd := fun (j : ℕ) (hj1 : h ≤ j) (hj2 : j ≤ N) x μ => C.hd M N h C.B.hh.le p.K p.x₀ C.B.hx C.B.hx' s hsM F c hc0.le hcc hF.cr hF.bd j hj1 hj2 x μ
  have hcl : Cd * c * (1 / 5 : ℝ) ^ (N - h) ≤ τ * l := by rw [hpwh]; nlinarith [mul_nonneg hτ0 hl0.le, mul_le_mul_of_nonneg_right hcτ hl0.le]
  have hcmp := fun x' (hx' : prj N h x' = y₁) => AdS.cmpF C.B C.hd C.hCd C.hcm hs2 C.ht C.hn C.hc C.hc' C.hc1 C.hxc hF y₁ C.hR x' (by rw [hx', MiP.dT_self]; exact Nat.zero_le _)
  have hstep := TaP.dbd_step (h := h) p C.B.e_pos C.B.hh hρ hgL hgL1 (le_refl (12 * 3 ^ 9 * ρ))
  have hD0 : 12 / 10 * (12 * 3 ^ 9 * ρ * l) ≤ τ * l := by
    have : 2 * (12 * 3 ^ 9 * ρ) ≤ τ := by rw [hτ]; unfold tau6; have : 0 < Cd * c := by positivity
                                          linarith
    nlinarith [mul_pos hρ hl0]
  have hsum : Cd * c * (1 / 5 : ℝ) ^ (N - h) + 12 / 10 * (12 * 3 ^ 9 * ρ * l) ≤ τ * l := by
    have h1 : Cd * c * (1 / 5 : ℝ) ^ (N - h) ≤ Cd * c * l := by rw [hpwh]; nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < Cd) hc0) hl0]
    have h2 : Cd * c + 2 * (12 * 3 ^ 9 * ρ) ≤ τ := by rw [hτ]; unfold tau6; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hl0.le, mul_pos hρ hl0]
  have hZ₂ : ∀ x₁ : Offs, (s.prod w.discs).NB x (fun v => ((F (fstO v)).dat (h + 1) p.x₀ + Dzg p h (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (243 * (τ * l)) ∧
      (s.prod w.discs).NB x (fun v => ((F (fstO v)).dat' (h + 1) p.x₀ + Dzg' p h (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (243 * (τ * l)) := fun x₁ => by
    obtain ⟨x', e1, e2⟩ := hfib x₁
    have a1 := ((NeP.fst_NB (s' := w.discs) (hd (h + 1) (Nat.le_succ h) hj x' 0).1).add ((NeP.fst_NB (s' := w.discs) (mG_NB C hs hF lam x').1.1).mul (NeP.snd_NB (s := s) (hstep.ζ_le x')))).mono hsum
    have a2 := ((NeP.fst_NB (s' := w.discs) (hd (h + 1) (Nat.le_succ h) hj x' 0).2.1).add ((NeP.fst_NB (s' := w.discs) (mG_NB C hs hF lam x').1.2).mul (NeP.snd_NB (s := s) (hstep.ζ'_le x')))).mono hsum
    rw [e1] at a1 a2
    exact ⟨hmv x' e2 a1, hmv x' e2 a2⟩
  have hε : ∀ x₁ : Offs, (s.prod w.discs).NB x (fun v => ((foF p h t (F (fstO v)) y₁).dat (h + 1) p.x₀ + Dzf p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁) -
        ((F (fstO v)).dat (h + 1) p.x₀ + Dzg p h (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (243 * (ρ₀ * l)) ∧
      (s.prod w.discs).NB x (fun v => ((foF p h t (F (fstO v)) y₁).dat' (h + 1) p.x₀ + Dzf' p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁) -
        ((F (fstO v)).dat' (h + 1) p.x₀ + Dzg' p h (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (243 * (ρ₀ * l)) := fun x₁ => by
    obtain ⟨x', e1, e2⟩ := hfib x₁
    have hle : ρ₀ * (1 / 5 : ℝ) ^ (N - h) + 3 * ρ₀ * (12 * 3 ^ 9 * ρ * l) ≤ ρ₀ * l := by
      rw [hpwh]; have h9 := mul_le_mul_of_nonneg_left hρ4 (mul_nonneg hρ0 hl0.le); nlinarith [mul_nonneg hρ0 hl0.le]
    have dz : (s.prod w.discs).NB x' (fun v => (mG h (F (fstO v)) lam (prj N (h + 1) x') - mu p h t (F (fstO v)) lam (prj N (h + 1) x')) * TaP.dsZL (n := side M h) (p.ep h) (discV w (2 * ρ / p.ek h) v) (prj N (h + 1) x')) _ :=
      (NeP.fst_NB (s' := w.discs) (mG_NB C hs hF lam x').2.1).mul (NeP.snd_NB (s := s) (hstep.ζ_le x'))
    have dz' : (s.prod w.discs).NB x' (fun v => (mG' h (F (fstO v)) lam (prj N (h + 1) x') - mu' p h t (F (fstO v)) lam (prj N (h + 1) x')) * TaP.dsZL' (n := side M h) (p.ep h) (discV w (2 * ρ / p.ek h) v) (prj N (h + 1) x')) _ :=
      (NeP.fst_NB (s' := w.discs) (mG_NB C hs hF lam x').2.2).mul (NeP.snd_NB (s := s) (hstep.ζ'_le x'))
    have a1 := ((NeP.fst_NB (s' := w.discs) (hcmp x' e2).1).sub dz).mono hle
    have a2 := ((NeP.fst_NB (s' := w.discs) (hcmp x' e2).2.1).sub dz').mono hle
    rw [e1] at a1 a2
    exact ⟨(hmv x' e2 a1).congr fun v => by simp only [Pi.add_apply, Dzf_ap, Dzg_ap]; ring, (hmv x' e2 a2).congr fun v => by simp only [Pi.add_apply, Dzf'_ap, Dzg'_ap]; ring⟩
  have hZ : ∀ x₁ : Offs, (s.prod w.discs).NB x (fun v => ((foF p h t (F (fstO v)) y₁).dat (h + 1) p.x₀ + Dzf p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (486 * (τ * l)) ∧
      (s.prod w.discs).NB x (fun v => ((foF p h t (F (fstO v)) y₁).dat' (h + 1) p.x₀ + Dzf' p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (486 * (τ * l)) := fun x₁ => by
    have hle : 243 * (ρ₀ * l) + 243 * (τ * l) ≤ 486 * (τ * l) := by nlinarith [mul_le_mul_of_nonneg_right hrτ hl0.le, mul_nonneg hρ0 hl0.le]
    exact ⟨(((hε x₁).1.add (hZ₂ x₁).1).congr fun v => by ring).mono hle, (((hε x₁).2.add (hZ₂ x₁).2).congr fun v => by ring).mono hle⟩
  have hZ₂' : ∀ x₁, (s.prod w.discs).NB x _ (486 * (τ * l)) ∧ (s.prod w.discs).NB x _ (486 * (τ * l)) := fun x₁ =>
    ⟨(hZ₂ x₁).1.mono (by nlinarith [mul_nonneg hτ0 hl0.le]), (hZ₂ x₁).2.mono (by nlinarith [mul_nonneg hτ0 hl0.le])⟩
  -- the phases, for both signs
  have hE1 : Real.exp (44 * (k.Cm * (9 * Cd * c))) ≤ 11 / 10 := C.hE
  have hexpρ : Real.exp ρ₀ ≤ 2 := by
    have : Real.exp ρ₀ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    refine this.trans ?_
    have h1 := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine h1.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexpρ' : Real.exp ρ₀ - 1 ≤ 2 * ρ₀ := by
    have h1 : 1 - ρ₀ ≤ Real.exp (-ρ₀) := by have := Real.add_one_le_exp (-ρ₀); linarith
    have h2 : Real.exp ρ₀ * Real.exp (-ρ₀) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos ρ₀, mul_le_mul_of_nonneg_left h1 (Real.exp_pos ρ₀).le]
  have hE : ∀ (σ : ℂ), ‖σ‖ = 1 → ∀ x₁ : Offs, (s.prod w.discs).NB x (fun v => Complex.exp (σ * phs N h (foF p h t (F (fstO v)) y₁).α (pt (n := side M h) y₁ x₁))) 600 ∧
      (s.prod w.discs).NB x (fun v => Complex.exp (σ * phs N h (F (fstO v)).α (pt (n := side M h) y₁ x₁))) 600 ∧
      (s.prod w.discs).NB x (fun v => Complex.exp (σ * phs N h (foF p h t (F (fstO v)) y₁).α (pt (n := side M h) y₁ x₁)) - Complex.exp (σ * phs N h (F (fstO v)).α (pt (n := side M h) y₁ x₁))) (600 * ρ₀) := fun σ hσ x₁ => by
    obtain ⟨x', e1, e2⟩ := hfib x₁
    have a1 := AdS.phs_foF_NB C hs hF x'
    have a2 := (hcmp x' e2).2.2.2
    rw [e1] at a1 a2
    rw [e2] at a1
    have b1 : s.NB x' (fun ω => Complex.exp (σ * phs N h (foF p h t (F ω) y₁).α (pt (n := side M h) y₁ x₁))) (11 / 10) := (a1.const_mul σ).exp.mono (by rw [hσ, one_mul]; exact hE1)
    have b2 := (a2.const_mul (-σ)).exp
    have b3 := (a2.const_mul (-σ)).exp_sub_one
    rw [norm_neg, hσ, one_mul] at b2 b3
    have b4 := b1.mul b2
    have b5 := (b1.mul b3).neg
    refine ⟨(hmv x' e2 (NeP.fst_NB (s' := w.discs) b1)).mono (by norm_num), ((hmv x' e2 (NeP.fst_NB (s' := w.discs) b4)).congr fun v => ?_).mono (by nlinarith), ((hmv x' e2 (NeP.fst_NB (s' := w.discs) b5)).congr fun v => ?_).mono (by nlinarith)⟩
    · rw [← Complex.exp_add]; congr 1; ring
    · have : Complex.exp (σ * phs N h (F (fstO v)).α (pt (n := side M h) y₁ x₁)) = Complex.exp (σ * phs N h (foF p h t (F (fstO v)) y₁).α (pt (n := side M h) y₁ x₁)) *
          Complex.exp (-σ * (phs N h (foF p h t (F (fstO v)) y₁).α (pt (n := side M h) y₁ x₁) - phs N h (F (fstO v)).α (pt (n := side M h) y₁ x₁))) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
  have hph : ∀ (α : Bf M N) (x : Si (side M (h + 1))), phs N h (-α) x = -phs N h α x := fun α x => by
    have := OnS.phs_smul C.B.hh (-1) α x
    rwa [neg_one_smul, neg_one_mul] at this
  have h0 := (NeP.fst_NB (s' := w.discs) (hd h le_rfl C.B.hh.le x 0).1).mono hcl
  have h0' := (NeP.fst_NB (s' := w.discs) (hd h le_rfl C.B.hh.le x 0).2.1).mono hcl
  rw [hx] at h0 h0'
  obtain ⟨r1, r2, r3⟩ := res_NB h0 (fun t => (hE Complex.I Complex.norm_I t).1) (fun t => (hE Complex.I Complex.norm_I t).2.1) (fun t => (hZ t).1) (fun t => (hZ₂' t).1) (fun t => (hE Complex.I Complex.norm_I t).2.2) (fun t => (hε t).1)
  have hnI : ‖(-Complex.I : ℂ)‖ = 1 := by rw [norm_neg, Complex.norm_I]
  obtain ⟨r1', r2', r3'⟩ := res_NB h0' (fun t => (hE (-Complex.I) hnI t).1) (fun t => (hE (-Complex.I) hnI t).2.1) (fun t => (hZ t).2) (fun t => (hZ₂' t).2) (fun t => (hE (-Complex.I) hnI t).2.2) (fun t => (hε t).2)
  obtain ⟨p1, p2, p3⟩ := prod_diff r1 r1' r2 r2' r3 r3'
  have hneg : ∀ (α : Bf M N) (ζ₁ : Sc M (h + 1)) (ζ : Sc M h), rsd N h (-α) ζ₁ ζ y₁ = ζ y₁ - (1 / 125 : ℂ) * ∑ t : Offs, Complex.exp (-Complex.I * phs N h α (pt (n := side M h) y₁ t)) * ζ₁ (pt (n := side M h) y₁ t) := fun α ζ₁ ζ => by
    unfold rsd
    simp only [hph, mul_neg, neg_mul]
  have h5n : ‖(5 : ℂ) ^ (N - h)‖ = 5 * 5 ^ (N - (h + 1)) := by rw [norm_pow, hNh, pow_succ]; norm_num; ring
  have h5l : (5 : ℝ) ^ (N - (h + 1)) * l = 1 := by rw [hl, ← mul_pow]; norm_num
  have hA0 : τ * l + 600 * (486 * (τ * l)) ≤ 300000 * (τ * l) := by nlinarith [mul_nonneg hτ0 hl0.le]
  have hAp : 0 ≤ τ * l + 600 * (486 * (τ * l)) := by positivity
  have hsq : 5 * 5 ^ (N - (h + 1)) * ((τ * l + 600 * (486 * (τ * l))) * (τ * l + 600 * (486 * (τ * l)))) ≤ 10 ^ 12 * l := by
    have h1 := mul_le_mul hA0 hA0 hAp (by positivity)
    calc _ ≤ 5 * 5 ^ (N - (h + 1)) * (300000 * (τ * l) * (300000 * (τ * l))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 5 * 300000 ^ 2 * (τ * τ) * (5 ^ (N - (h + 1)) * l) * l := by ring
      _ ≤ 5 * 300000 ^ 2 * (1 * 1) * 1 * l := by rw [h5l]; gcongr
      _ ≤ _ := by nlinarith
  refine ⟨((p1.const_mul ((5 : ℂ) ^ (N - h))).congr fun v => ?_).mono (by rw [h5n]; exact hsq), ((p2.const_mul ((5 : ℂ) ^ (N - h))).congr fun v => ?_).mono (by rw [h5n]; exact hsq), ((p3.const_mul ((5 : ℂ) ^ (N - h))).congr fun v => ?_).mono ?_⟩
  · unfold Kh kerE; rw [hneg]; unfold rsd; rfl
  · unfold Kg kerE; rw [hneg]; unfold rsd; rfl
  · unfold Kh Kg kerE; rw [hneg, hneg]; unfold rsd; ring
  · rw [h5n]
    have h2 : 600 * ρ₀ * (486 * (τ * l)) + 600 * (243 * (ρ₀ * l)) ≤ 500000 * (ρ₀ * l) := by nlinarith [mul_nonneg (mul_nonneg hρ0 hl0.le) (by linarith : (0 : ℝ) ≤ 1 - τ), mul_nonneg hρ0 hl0.le]
    have h3 := mul_le_mul hA0 h2 (by positivity) (by positivity)
    calc _ ≤ 5 * 5 ^ (N - (h + 1)) * (2 * (300000 * (τ * l) * (500000 * (ρ₀ * l)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
      _ = 5 * 2 * 300000 * 500000 * (τ * ρ₀) * (5 ^ (N - (h + 1)) * l) * l := by ring
      _ ≤ 5 * 2 * 300000 * 500000 * (1 * ρ₀) * 1 * l := by rw [h5l]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hρ0 hl0.le]

variable {cf cb Cp c₂' CE : ℝ} {s₁ : ℕ} {gf g₂ : ℝ}

/-- the relative difference of the two functions. -/
def delg (k : MinC) (gM Cd Cc Cp cb c : ℝ) (Rc R : ℕ) : ℝ := Cp * (Real.exp (-(gM / 4) * R) + 200 * rhoC k gM Cd Cc c Rc / cb) + 10 * rhoC k gM Cd Cc c Rc

/-- **energy and kernel**: holomorphic; the difference of the hole-free function and of the function of the step. -/
theorem TGTA (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (Q : N7g p k gM Cd Cc c ρ g' gL gM (gM / 4) cf cb Cp c₂' h Rc s₁) (hτ1 : tau6 k gM Cd Cc c ρ Rc ≤ 1) (hρ4 : 12 * 3 ^ 9 * ρ ≤ 1 / 4) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (hCE : 0 ≤ CE)
    (hE : Loc p gM cf (h + 1) (fE p h) (CE * (1 / 5 : ℝ) ^ (N - (h + 1)))) {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + s₁ ≤ r) :
    (∀ ω, DifferentiableOn ℂ (TA p h t (F ω) lam z r s₁ q) (Metric.ball 0 (2 * ρ / p.ek h)) ∧ DifferentiableOn ℂ (TG p h (F ω) lam q) (Metric.ball 0 (2 * ρ / p.ek h))) ∧
    ∀ x, prj N (h + 1) x = q → ∀ R : ℕ, 2 * R ≤ s₁ → (s.prod (wLb C.B.hh gL hgL).discs).NB x (fun v => TG p h (F (fstO v)) lam q (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v) - TA p h t (F (fstO v)) lam z r s₁ q (discV (wLb C.B.hh gL hgL) (2 * ρ / p.ek h) v))
      ((CE + 10 ^ 12) * delg k gM Cd Cc Cp cb c Rc R / p.ek h ^ 2) := by
  have hh := C.B.hh
  have he := C.B.e_pos
  have hek : 0 < p.ek h := OnS.ek_pos p h he
  have hρ := Q.rho
  have hρ0 := AdS.rho_nn C
  obtain ⟨g1, g2⟩ := PgPh (hgL := hgL) C Q hs hF lam hE hq
  have hgg : g' + gL ≤ 1 := by have := Q.rate; have := Q.B.hg1; have := Q.g20; linarith
  have hi := OnS.ek_inv p h
  have hei : 0 ≤ (p.e₀ ^ 2)⁻¹ := by positivity
  have hn : ‖(((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)‖ = (p.e₀ ^ 2)⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hei]
  refine ⟨fun ω => ⟨?_, ?_⟩, fun x hx R hR2 => ?_⟩
  · refine DifferentiableOn.const_mul ((g1 ω).1.add ?_) _
    split_ifs
    · exact (ker_hol (hh := hh) _ _ _ _ _ _ _ _).differentiableOn
    · exact differentiableOn_const _
  · refine DifferentiableOn.const_mul ((g1 ω).2.add ?_) _
    split_ifs
    · exact (ker_hol (hh := hh) _ _ _ _ _ _ _ _).differentiableOn
    · exact differentiableOn_const _
  have n3 := g2 x hx R hR2
  have hker : prj N h x = bl (n := side M h) q := by rw [← hx]; exact EnG.prj_step hh x
  obtain ⟨-, -, m3⟩ := KhKg (hgL := hgL) C hs hF lam Q.gL1 hgg hρ hτ1 hρ4 _ hker
  have hl0 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have h1 : (s.prod (wLb (M := M) hh gL hgL).discs).NB x (fun v => (if off (n := side M h) q = 0 then Kg p h (F (fstO v)) lam (bl (n := side M h) q) (discV (wLb (M := M) hh gL hgL) (2 * ρ / p.ek h) v) else 0) -
      if off (n := side M h) q = 0 then Kh p h t (F (fstO v)) lam (bl (n := side M h) q) (discV (wLb (M := M) hh gL hgL) (2 * ρ / p.ek h) v) else 0) (10 ^ 13 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) := by
    split_ifs
    · exact m3.neg.congr fun v => by ring
    · exact (CoP.nb0 x (by positivity)).congr fun v => by ring
  refine (((n3.add h1).const_mul (((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)).congr (fun v => by unfold TG TA; ring)).mono ?_
  rw [hn]
  have hD : 0 ≤ Cp * (Real.exp (-(gM / 4) * R) + 200 * rhoC k gM Cd Cc c Rc / cb) := by have := Q.hCp; have := Q.cb0; positivity
  set D := Cp * (Real.exp (-(gM / 4) * R) + 200 * rhoC k gM Cd Cc c Rc / cb) with hDd
  have e1 : (p.e₀ ^ 2)⁻¹ * (Cp * (CE * (1 / 5 : ℝ) ^ (N - (h + 1))) * (Real.exp (-(gM / 4) * R) + 200 * rhoC k gM Cd Cc c Rc / cb) + 10 ^ 13 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) = (CE * D + 10 ^ 13 * rhoC k gM Cd Cc c Rc) * (1 / p.ek h ^ 2) := by
    rw [← hi, hDd]; ring
  rw [e1, mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold delg; rw [← hDd]
  nlinarith [mul_nonneg hCE hρ0]

/-- the labels of `StepOne` that belong to the labels of the step. -/
def Rg (h : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (v : Lb (side M h) → ℂ) : Lb (side M h) → ℂ := fun u => match u with
    | Sum.inl (x, i) => if i = 0 then 1 / 2 * (mG h F lam x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) + mG' h F lam x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))
        else -Complex.I / 2 * (mG h F lam x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - mG' h F lam x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))
    | Sum.inr b => v (Sum.inr b)

theorem Rg_ds (F : FF M N) (lam : Si (side M h) → ℝ) (v : Lb (side M h) → ℂ) :
    (fun x => dsZ (n := side M h) (p.ep h) (Rg h F lam v) x) = Dzg p h F lam v ∧ (fun x => dsZ' (n := side M h) (p.ep h) (Rg h F lam v) x) = Dzg' p h F lam v ∧ (fun b => dsB (n := side M h) (p.ep h) (Rg h F lam v) b) = Dbf p h v := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  refine ⟨funext fun x => ?_, funext fun x => ?_, rfl⟩
  · show (p.ep h : ℂ) * (1 / 2 * (_ + _) + Complex.I * (-Complex.I / 2 * (_ - _))) = mG h F lam x * ((p.ep h : ℂ) * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))))
    linear_combination (-(p.ep h : ℂ) / 2 * (mG h F lam x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - mG' h F lam x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))) * hI
  · show (p.ep h : ℂ) * (1 / 2 * (_ + _) - Complex.I * (-Complex.I / 2 * (_ - _))) = mG' h F lam x * ((p.ep h : ℂ) * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))
    linear_combination ((p.ep h : ℂ) / 2 * (mG h F lam x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - mG' h F lam x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))) * hI

/-- energy and kernel at the displaced reference are the exponent of `StepOne` at the rotated labels. -/
theorem TG_ff (F : FF M N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : TG p h F lam q v = OnS.ff p h F 1 (Rg h F lam v) q := by
  obtain ⟨e1, e2, e3⟩ := Rg_ds (p := p) F lam v
  have f1 : OnS.dZt p h F 1 (Rg h F lam v) = F.dat (h + 1) p.x₀ + Dzg p h F lam v := by rw [← e1]; funext x; unfold OnS.dZt; rw [one_mul]; rfl
  have f2 : OnS.dZt' p h F 1 (Rg h F lam v) = F.dat' (h + 1) p.x₀ + Dzg' p h F lam v := by rw [← e2]; funext x; unfold OnS.dZt'; rw [one_mul]; rfl
  have f3 : OnS.dBt p h F 1 (Rg h F lam v) = Qb N (h + 1) F.α + Dbf p h v := by rw [← e3]; funext x; unfold OnS.dBt; rw [one_mul]; rfl
  unfold OnS.ff OnS.EE OnS.dspt
  rw [f1, f2, f3, one_smul]
  have f4 : (fun z => 1 * F.dat h p.x₀ z) = F.dat h p.x₀ := funext fun z => one_mul _
  have f5 : (fun z => 1 * F.dat' h p.x₀ z) = F.dat' h p.x₀ := funext fun z => one_mul _
  rw [f4, f5]
  unfold TG Pg Kg sv fE
  rfl
end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL foSL foBL)
open AdS (foF dZ dZ' dA dph dT0 Cm8 Rf rhoC pw_step C7 Nr ang cx cuR pB)
open ShQ (Ba sv fo mu mu' Dza Dza' Dba Dzf Dzf' Dbf ba ba' bA tau6 Ph sys_lab famD famP dbd_pt hol_D mu_NB dat_all ba_add foB_ball foB_le Kh Kf TA fE d1 d2 der_dc d_sub dc res_NB prod_diff ker_hol KhKf)

attribute [local implicit_reducible] side

/-! # Part C: series in the labels, real points -/

open VeP (Mix cut nq C2 T2 cut_le cut_abs Mix_add Mix_const sum_abs_nn ser_C2 nbz nq_lab mix_mo)

section
variable {Q' Q L : Type} [Fintype Q] [Fintype L]

theorem t3_bdD {d : Q → Q → ℕ} {cb : L → Q} (hcb : ∀ z, (labs cb {z}).card ≤ 5) {S : Sys Q'} {x : Q'} {q : Q} {f : (L → ℝ) → S.Om → ℝ} {a : (L → ℕ) → S.Om → ℂ} {D θ PP gE β : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hP : 0 < PP) (hg : 0 ≤ β) (hβ : β ≤ gE)
    (hs : 128 * (θ * PP) ≤ 1)
    (ha : ∀ α, S.NB x (a α) (D * θ ^ SeP.dg α * Real.exp (-gE * (netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) : ℝ))))
    (hf : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => a α ω * ((SeP.mo η α : ℝ) : ℂ)) ((f η ω : ℝ) : ℂ)) :
    (∀ ω, C2 fun η => f η ω) ∧ ∀ U : Finset Q, U.Nonempty → ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) →
      S.NB x (Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ)) η) (D * (128 * (θ * PP)) ^ U.card * (Real.exp (-β * (nq d q U : ℝ)) * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|))) := by
  have hexp1 : ∀ n : ℕ, Real.exp (-gE * (n : ℝ)) ≤ 1 := fun n => Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  have hAb : ∀ ω α, |(a α ω).re| ≤ D * θ ^ SeP.dg α := fun ω α => (Complex.abs_re_le_norm _).trans (((ha α).norm_le ω).trans (mul_le_of_le_one_right (by positivity) (hexp1 _)))
  have hfr : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => (a α ω).re * SeP.mo η α) (f η ω) := fun η hη ω => by
    have h1 := Complex.hasSum_re (hf η hη ω)
    simpa [Complex.re_mul_ofReal] using h1
  have hC := fun ω => ser_C2 (f := fun η => f η ω) (A := fun α => (a α ω).re) hD hθ hP (by linarith) (hAb ω) fun η hη => hfr η hη ω
  refine ⟨fun ω => (hC ω).1, fun U hU η hη => ?_⟩
  -- the series of the orders at least 3
  let t : (L → ℕ) → (L → ℝ) → S.Om → ℂ := fun α η ω => if 3 ≤ SeP.dg α then (((a α ω).re : ℝ) : ℂ) * ((SeP.mo η α : ℝ) : ℂ) else 0
  have hts : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => t α η ω) (((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) := fun η hη ω => by
    let G : (L → ℕ) → ℂ := fun α => (((a α ω).re * SeP.mo η α : ℝ) : ℂ)
    have h1 : HasSum G ((f η ω : ℝ) : ℂ) := Complex.hasSum_ofReal.2 (hfr η hη ω)
    have h2 := SeP.low_sum G
    have h3 := hasSum_ite_eq (0 : L → ℕ) (G 0)
    have h4 := (h1.sub h2).sub h3
    have e0 : G 0 = (((a 0 ω).re : ℝ) : ℂ) := by simp [G, SeP.mo]
    have e1 : ∑ u, G (ex1 u) + 1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * G (ex2 u u') = ((T2 (fun η => f η ω) η : ℝ) : ℂ) := by
      unfold T2
      simp only [(hC ω).2.1, (hC ω).2.2, G, SeP.mo_ex1, SeP.mo_ex2]
      push_cast
      congr 2
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      split_ifs <;> push_cast <;> ring
    rw [e1, e0] at h4
    rw [Complex.ofReal_sub]
    refine h4.congr_fun fun α => ?_
    show t α η ω = _
    by_cases hα : α = 0
    · subst hα
      simp [t, SeP.dg, e0]
    · by_cases h5 : 3 ≤ SeP.dg α
      · simp [t, hα, h5, G]
      · simp [t, hα, h5]
  have hM : ∀ ω, HasSum (fun α => Mix cb U (t α) η ω) (Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ)) η ω) := fun ω => by
    have h1 : HasSum (fun α => Mix cb U (t α) η ω) (Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) η ω) :=
      hasSum_sum fun S' _ => (hts (cut cb S' η) (cut_le hP.le S' hη) ω).mul_left _
    have h2 : Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) η ω = Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ)) η ω := by
      simp only [sub_eq_add_neg]
      rw [Mix_add, Mix_const hU (fun ω => -(((a 0 ω).re : ℝ) : ℂ)), add_zero]
    rwa [h2] at h1
  -- the bounds
  set ϑ : ℝ := θ * PP with hϑ
  have hϑ0 : 0 ≤ ϑ := by positivity
  set E : ℝ := Real.exp (-β * (nq d q U : ℝ)) * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|) with hE
  have hsn := sum_abs_nn (labs cb U) η
  have hE0 : 0 ≤ E := by positivity
  have hcU : 1 ≤ U.card := hU.card_pos
  set C0 : ℝ := D * 2 ^ U.card * (2 * ϑ) ^ max 3 U.card * E with hC0
  have hC00 : 0 ≤ C0 := by positivity
  have hterm : ∀ α, S.NB x (Mix cb U (t α) η) (if α = 0 then 0 else (C0 * if SeP.sp α ⊆ labs cb U then 1 else 0) * (1 / 2) ^ SeP.dg α) := fun α => by
    have e1 : ∀ ω, Mix cb U (t α) η ω = if 3 ≤ SeP.dg α then (∑ S ∈ U.powerset, (-1 : ℂ) ^ (U.card - S.card) * ((SeP.mo (cut cb S η) α : ℝ) : ℂ)) * (((a α ω).re : ℝ) : ℂ) else 0 := fun ω => by
      by_cases h3 : 3 ≤ SeP.dg α
      · simp only [Mix, t, h3, ite_true]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [Mix, t, h3]
    have hrhs : 0 ≤ (if α = 0 then 0 else (C0 * if SeP.sp α ⊆ labs cb U then 1 else 0) * (1 / 2 : ℝ) ^ SeP.dg α) := by split_ifs <;> positivity
    by_cases h3 : 3 ≤ SeP.dg α
    swap
    · exact (nbz x hrhs).congr fun ω => by rw [e1, ite_eq_right h3]
    have hα : α ≠ 0 := SeP.ne_of_dg (by omega)
    obtain ⟨m1, m2⟩ := mix_mo (cb := cb) (U := U) hP.le hη hα
    by_cases hc : (∀ u ∈ SeP.sp α, cb u ∈ U) ∧ ∀ z ∈ U, ∃ u ∈ SeP.sp α, cb u = z
    swap
    · exact (nbz x hrhs).congr fun ω => by rw [e1, ite_eq_left h3, m1 hc, zero_mul]
    have hsub : SeP.sp α ⊆ labs cb U := fun u hu => SeP.mem_labs.2 (hc.1 u hu)
    refine (((TyR.NB_re (ha α)).const_mul (∑ S ∈ U.powerset, (-1 : ℂ) ^ (U.card - S.card) * ((SeP.mo (cut cb S η) α : ℝ) : ℂ))).congr fun ω => by rw [e1, ite_eq_left h3]).mono ?_
    rw [ite_eq_right hα, ite_eq_left hsub, mul_one]
    have hcard : U.card ≤ SeP.dg α := by
      refine le_trans ?_ (SeP.sp_le α)
      have : U ⊆ (SeP.sp α).image cb := fun z hz => by
        obtain ⟨u, hu, rfl⟩ := hc.2 z hz; exact Finset.mem_image_of_mem _ hu
      exact (Finset.card_le_card this).trans Finset.card_image_le
    have hmax : max 3 U.card ≤ SeP.dg α := max_le h3 hcard
    have hx1 : Real.exp (-gE * (netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) : ℝ)) ≤ Real.exp (-β * (nq d q U : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      have h5 : (nq d q U : ℝ) ≤ netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) := by exact_mod_cast nq_lab hc.2
      have h6 : (0 : ℝ) ≤ nq d q U := Nat.cast_nonneg _
      nlinarith
    have hpow : θ ^ SeP.dg α * PP ^ (SeP.dg α - 1) = PP⁻¹ * ((2 * ϑ) ^ SeP.dg α * (1 / 2) ^ SeP.dg α) := by
      rw [← mul_pow, show 2 * ϑ * (1 / 2) = θ * PP by rw [hϑ]; ring, mul_pow]
      have : PP ^ SeP.dg α = PP ^ (SeP.dg α - 1) * PP := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    have hpow2 : (2 * ϑ) ^ SeP.dg α ≤ (2 * ϑ) ^ max 3 U.card := pow_le_pow_of_le_one (by positivity) (by linarith) hmax
    calc _ ≤ 2 ^ U.card * (PP ^ (SeP.dg α - 1) * ∑ u ∈ labs cb U, |η u|) * (D * θ ^ SeP.dg α * Real.exp (-β * (nq d q U : ℝ))) := mul_le_mul (m2 hc.1) (mul_le_mul_of_nonneg_left hx1 (by positivity)) (by positivity) (by positivity)
      _ = D * 2 ^ U.card * (θ ^ SeP.dg α * PP ^ (SeP.dg α - 1)) * (Real.exp (-β * (nq d q U : ℝ)) * ∑ u ∈ labs cb U, |η u|) := by ring
      _ = D * 2 ^ U.card * (2 * ϑ) ^ SeP.dg α * E * (1 / 2) ^ SeP.dg α := by rw [hpow, hE]; ring
      _ ≤ _ := by rw [hC0]; gcongr
  have hsum := SeP.sum_supp (L := L) fun S => C0 * if S ⊆ labs cb U then 1 else 0
  refine (NeP.NB_hasSum hterm hM hsum).mono ?_
  have h1 : ∑ S ∈ univ.filter (fun S : Finset L => S.Nonempty), (C0 * if S ⊆ labs cb U then 1 else 0) ≤ C0 * 2 ^ (5 * U.card) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC00
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ((univ.filter fun S : Finset L => S.Nonempty).filter fun S => S ⊆ labs cb U).card ≤ 2 ^ (labs cb U).card := by
      rw [← Finset.card_powerset]
      exact Finset.card_le_card fun S hS => Finset.mem_powerset.2 (Finset.mem_filter.1 hS).2
    have h3 : (labs cb U).card ≤ 5 * U.card := by
      have : labs cb U = U.biUnion fun z => labs cb {z} := by
        ext u; simp [SeP.mem_labs]
      rw [this, mul_comm]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun z _ => hcb z
    have h4 : 2 ^ (labs cb U).card ≤ 2 ^ (5 * U.card) := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h2.trans h4
  refine h1.trans ?_
  have h2 : (2 : ℝ) ^ U.card * 2 ^ (5 * U.card) ≤ 64 ^ max 3 U.card := by
    rw [← pow_add, show U.card + 5 * U.card = 6 * U.card by ring, pow_mul]
    exact (pow_le_pow_right₀ (by norm_num) (le_max_right 3 _)).trans (le_of_eq (by norm_num))
  have h3 : D * (128 * ϑ) ^ max 3 U.card ≤ D * (128 * ϑ) ^ U.card := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hs (le_max_right _ _)) hD
  calc C0 * 2 ^ (5 * U.card) = D * (2 * ϑ) ^ max 3 U.card * (2 ^ U.card * 2 ^ (5 * U.card)) * E := by rw [hC0]; ring
    _ ≤ D * (2 * ϑ) ^ max 3 U.card * 64 ^ max 3 U.card * E := by gcongr
    _ = D * (128 * ϑ) ^ max 3 U.card * E := by
      rw [mul_assoc D, ← mul_pow]; congr 3; ring
    _ ≤ D * (128 * ϑ) ^ U.card * E := mul_le_mul_of_nonneg_right h3 hE0

theorem t1_bdD {d : Q → Q → ℕ} {cb : L → Q} (hcb : ∀ z, (labs cb {z}).card ≤ 5) {S : Sys Q'} {x : Q'} {q : Q} {f : (L → ℝ) → S.Om → ℝ} {a : (L → ℕ) → S.Om → ℂ} {D θ PP gE β : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hP : 0 < PP) (hg : 0 ≤ β) (hβ : β ≤ gE)
    (hs : 128 * (θ * PP) ≤ 1)
    (ha : ∀ α, S.NB x (a α) (D * θ ^ SeP.dg α * Real.exp (-gE * (netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) : ℝ))))
    (hf : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => a α ω * ((SeP.mo η α : ℝ) : ℂ)) ((f η ω : ℝ) : ℂ)) :
    ∀ U : Finset Q, U.Nonempty → ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) →
      S.NB x (Mix cb U (fun η ω => ((f η ω : ℝ) : ℂ)) η) (D * (128 * (θ * PP)) ^ U.card * (Real.exp (-β * (nq d q U : ℝ)) * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|))) := by
  have hexp1 : ∀ n : ℕ, Real.exp (-gE * (n : ℝ)) ≤ 1 := fun n => Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  have hAb : ∀ ω α, |(a α ω).re| ≤ D * θ ^ SeP.dg α := fun ω α => (Complex.abs_re_le_norm _).trans (((ha α).norm_le ω).trans (mul_le_of_le_one_right (by positivity) (hexp1 _)))
  have hfr : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => (a α ω).re * SeP.mo η α) (f η ω) := fun η hη ω => by
    have h1 := Complex.hasSum_re (hf η hη ω)
    simpa [Complex.re_mul_ofReal] using h1
  have hC := fun ω => ser_C2 (f := fun η => f η ω) (A := fun α => (a α ω).re) hD hθ hP (by linarith) (hAb ω) fun η hη => hfr η hη ω
  intro U hU η hη
  -- the series of the orders at least 3
  let t : (L → ℕ) → (L → ℝ) → S.Om → ℂ := fun α η ω => if 1 ≤ SeP.dg α then (((a α ω).re : ℝ) : ℂ) * ((SeP.mo η α : ℝ) : ℂ) else 0
  have hts : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => t α η ω) (((f η ω : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) := fun η hη ω => by
    let G : (L → ℕ) → ℂ := fun α => (((a α ω).re * SeP.mo η α : ℝ) : ℂ)
    have h1 : HasSum G ((f η ω : ℝ) : ℂ) := Complex.hasSum_ofReal.2 (hfr η hη ω)
    have h3 := hasSum_ite_eq (0 : L → ℕ) (G 0)
    have h4 := h1.sub h3
    have e0 : G 0 = (((a 0 ω).re : ℝ) : ℂ) := by simp [G, SeP.mo]
    rw [e0] at h4
    refine h4.congr_fun fun α => ?_
    show t α η ω = _
    by_cases hα : α = 0
    · subst hα
      simp [t, SeP.dg, e0]
    · have h5 : 1 ≤ SeP.dg α := by
        by_contra h5
        have h6 : SeP.dg α = 0 := by omega
        exact hα (funext fun u => by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1 h6 u (Finset.mem_univ u)
          exact this)
      simp [t, hα, h5, G]
  have hM : ∀ ω, HasSum (fun α => Mix cb U (t α) η ω) (Mix cb U (fun η ω => ((f η ω : ℝ) : ℂ)) η ω) := fun ω => by
    have h1 : HasSum (fun α => Mix cb U (t α) η ω) (Mix cb U (fun η ω => ((f η ω : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) η ω) :=
      hasSum_sum fun S' _ => (hts (cut cb S' η) (cut_le hP.le S' hη) ω).mul_left _
    have h2 : Mix cb U (fun η ω => ((f η ω : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) η ω = Mix cb U (fun η ω => ((f η ω : ℝ) : ℂ)) η ω := by
      simp only [sub_eq_add_neg]
      rw [Mix_add, Mix_const hU (fun ω => -(((a 0 ω).re : ℝ) : ℂ)), add_zero]
    rwa [h2] at h1
  -- the bounds
  set ϑ : ℝ := θ * PP with hϑ
  have hϑ0 : 0 ≤ ϑ := by positivity
  set E : ℝ := Real.exp (-β * (nq d q U : ℝ)) * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|) with hE
  have hsn := sum_abs_nn (labs cb U) η
  have hE0 : 0 ≤ E := by positivity
  have hcU : 1 ≤ U.card := hU.card_pos
  set C0 : ℝ := D * 2 ^ U.card * (2 * ϑ) ^ max 1 U.card * E with hC0
  have hC00 : 0 ≤ C0 := by positivity
  have hterm : ∀ α, S.NB x (Mix cb U (t α) η) (if α = 0 then 0 else (C0 * if SeP.sp α ⊆ labs cb U then 1 else 0) * (1 / 2) ^ SeP.dg α) := fun α => by
    have e1 : ∀ ω, Mix cb U (t α) η ω = if 1 ≤ SeP.dg α then (∑ S ∈ U.powerset, (-1 : ℂ) ^ (U.card - S.card) * ((SeP.mo (cut cb S η) α : ℝ) : ℂ)) * (((a α ω).re : ℝ) : ℂ) else 0 := fun ω => by
      by_cases h3 : 1 ≤ SeP.dg α
      · simp only [Mix, t, h3, ite_true]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [Mix, t, h3]
    have hrhs : 0 ≤ (if α = 0 then 0 else (C0 * if SeP.sp α ⊆ labs cb U then 1 else 0) * (1 / 2 : ℝ) ^ SeP.dg α) := by split_ifs <;> positivity
    by_cases h3 : 1 ≤ SeP.dg α
    swap
    · exact (nbz x hrhs).congr fun ω => by rw [e1, ite_eq_right h3]
    have hα : α ≠ 0 := SeP.ne_of_dg (by omega)
    obtain ⟨m1, m2⟩ := mix_mo (cb := cb) (U := U) hP.le hη hα
    by_cases hc : (∀ u ∈ SeP.sp α, cb u ∈ U) ∧ ∀ z ∈ U, ∃ u ∈ SeP.sp α, cb u = z
    swap
    · exact (nbz x hrhs).congr fun ω => by rw [e1, ite_eq_left h3, m1 hc, zero_mul]
    have hsub : SeP.sp α ⊆ labs cb U := fun u hu => SeP.mem_labs.2 (hc.1 u hu)
    refine (((TyR.NB_re (ha α)).const_mul (∑ S ∈ U.powerset, (-1 : ℂ) ^ (U.card - S.card) * ((SeP.mo (cut cb S η) α : ℝ) : ℂ))).congr fun ω => by rw [e1, ite_eq_left h3]).mono ?_
    rw [ite_eq_right hα, ite_eq_left hsub, mul_one]
    have hcard : U.card ≤ SeP.dg α := by
      refine le_trans ?_ (SeP.sp_le α)
      have : U ⊆ (SeP.sp α).image cb := fun z hz => by
        obtain ⟨u, hu, rfl⟩ := hc.2 z hz; exact Finset.mem_image_of_mem _ hu
      exact (Finset.card_le_card this).trans Finset.card_image_le
    have hmax : max 1 U.card ≤ SeP.dg α := max_le h3 hcard
    have hx1 : Real.exp (-gE * (netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) : ℝ)) ≤ Real.exp (-β * (nq d q U : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      have h5 : (nq d q U : ℝ) ≤ netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) := by exact_mod_cast nq_lab hc.2
      have h6 : (0 : ℝ) ≤ nq d q U := Nat.cast_nonneg _
      nlinarith
    have hpow : θ ^ SeP.dg α * PP ^ (SeP.dg α - 1) = PP⁻¹ * ((2 * ϑ) ^ SeP.dg α * (1 / 2) ^ SeP.dg α) := by
      rw [← mul_pow, show 2 * ϑ * (1 / 2) = θ * PP by rw [hϑ]; ring, mul_pow]
      have : PP ^ SeP.dg α = PP ^ (SeP.dg α - 1) * PP := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    have hpow2 : (2 * ϑ) ^ SeP.dg α ≤ (2 * ϑ) ^ max 1 U.card := pow_le_pow_of_le_one (by positivity) (by linarith) hmax
    calc _ ≤ 2 ^ U.card * (PP ^ (SeP.dg α - 1) * ∑ u ∈ labs cb U, |η u|) * (D * θ ^ SeP.dg α * Real.exp (-β * (nq d q U : ℝ))) := mul_le_mul (m2 hc.1) (mul_le_mul_of_nonneg_left hx1 (by positivity)) (by positivity) (by positivity)
      _ = D * 2 ^ U.card * (θ ^ SeP.dg α * PP ^ (SeP.dg α - 1)) * (Real.exp (-β * (nq d q U : ℝ)) * ∑ u ∈ labs cb U, |η u|) := by ring
      _ = D * 2 ^ U.card * (2 * ϑ) ^ SeP.dg α * E * (1 / 2) ^ SeP.dg α := by rw [hpow, hE]; ring
      _ ≤ _ := by rw [hC0]; gcongr
  have hsum := SeP.sum_supp (L := L) fun S => C0 * if S ⊆ labs cb U then 1 else 0
  refine (NeP.NB_hasSum hterm hM hsum).mono ?_
  have h1 : ∑ S ∈ univ.filter (fun S : Finset L => S.Nonempty), (C0 * if S ⊆ labs cb U then 1 else 0) ≤ C0 * 2 ^ (5 * U.card) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC00
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ((univ.filter fun S : Finset L => S.Nonempty).filter fun S => S ⊆ labs cb U).card ≤ 2 ^ (labs cb U).card := by
      rw [← Finset.card_powerset]
      exact Finset.card_le_card fun S hS => Finset.mem_powerset.2 (Finset.mem_filter.1 hS).2
    have h3 : (labs cb U).card ≤ 5 * U.card := by
      have : labs cb U = U.biUnion fun z => labs cb {z} := by
        ext u; simp [SeP.mem_labs]
      rw [this, mul_comm]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun z _ => hcb z
    have h4 : 2 ^ (labs cb U).card ≤ 2 ^ (5 * U.card) := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h2.trans h4
  refine h1.trans ?_
  have h2 : (2 : ℝ) ^ U.card * 2 ^ (5 * U.card) ≤ 64 ^ max 1 U.card := by
    rw [← pow_add, show U.card + 5 * U.card = 6 * U.card by ring, pow_mul]
    exact (pow_le_pow_right₀ (by norm_num) (le_max_right 1 _)).trans (le_of_eq (by norm_num))
  have h3 : D * (128 * ϑ) ^ max 1 U.card ≤ D * (128 * ϑ) ^ U.card := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hs (le_max_right _ _)) hD
  calc C0 * 2 ^ (5 * U.card) = D * (2 * ϑ) ^ max 1 U.card * (2 ^ U.card * 2 ^ (5 * U.card)) * E := by rw [hC0]; ring
    _ ≤ D * (2 * ϑ) ^ max 1 U.card * 64 ^ max 1 U.card * E := by gcongr
    _ = D * (128 * ϑ) ^ max 1 U.card * E := by
      rw [mul_assoc D, ← mul_pow]; congr 3; ring
    _ ≤ D * (128 * ϑ) ^ U.card * E := mul_le_mul_of_nonneg_right h3 hE0
end

section
variable {M N h : ℕ} [NeZero M] {p : Par M N} {s : Sys (Si (side M N))} {ρ gL : ℝ} {hgL : 0 ≤ gL}

/-- **from the norm on the discs to a power series** at the real labels. -/
theorem ser_disc (hh : h < N) (he : 0 < p.e₀) (hgL1 : gL ≤ 1) (hρ : 0 < ρ) {Φ : (Lb (side M h) → ℂ) → s.Om → ℂ} (hΦ : ∀ ω, DifferentiableOn ℂ (fun v => Φ v ω) (Metric.ball 0 (2 * ρ / p.ek h))) {x : Si (side M N)} {D : ℝ}
    (hB : (s.prod (wLb (M := M) hh gL hgL).discs).NB x (fun v => Φ (discV (wLb (M := M) hh gL hgL) (2 * ρ / p.ek h) v) (fstO v)) D) :
    ∃ a : (Lb (side M h) → ℕ) → s.Om → ℂ, (∀ α, s.NB x (a α) (D * (54 * p.ek h / ρ) ^ SeP.dg α * Real.exp (-gL * (netp dT (fun u : Lb (side M h) => ({cbL u} : Finset (Si (side M (h + 1))))) (prj N (h + 1) x) (SeP.sp α) : ℝ)))) ∧
      ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| < ρ / p.ek h) → ∀ ω, HasSum (fun α => a α ω * ((SeP.mo η α : ℝ) : ℂ)) (Φ (fun u => (η u : ℂ)) ω) := by
  have hek : 0 < p.ek h := OnS.ek_pos p h he
  have hD : 0 ≤ D := hB.nonneg
  have hR : 0 < ρ / p.ek h := by positivity
  have hB' : (s.prod (wLb (M := M) hh gL hgL).discs).NB x (fun v => Φ (discV (wLb (M := M) hh gL hgL) (ρ / p.ek h) v) (fstO v)) D := by
    refine (TaP.NB_sub hB fun j => match j with
      | Sum.inl j => fun t => t
      | Sum.inr u => fun t => (⟨(show Disc from t).1 / 2, by
          have := (show Disc from t).2
          rw [norm_div]; have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]; linarith⟩ : Disc)).congr fun ω => ?_
    show Φ (discV _ (ρ / p.ek h) ω) (fstO ω) = Φ _ (fstO ω)
    congr 1
    funext u
    show ((ρ / p.ek h : ℝ) : ℂ) * (show Disc from sndO ω u).1 = ((2 * ρ / p.ek h : ℝ) : ℂ) * ((show Disc from sndO ω u).1 / 2)
    push_cast; ring
  have hRR : ρ / p.ek h < 2 * ρ / p.ek h := by rw [mul_div_assoc]; linarith
  obtain ⟨a, -, h2, h3⟩ := TaP.taylorNBx s (wLb (M := M) hh gL hgL) (2 * ρ / p.ek h) (ρ / p.ek h) D hR hRR Φ hΦ x hB'
  refine ⟨a, fun α => (h2 x hB' α).mono ?_, fun η hη ω => ?_⟩
  · set w' := wLb (M := M) (N := N) hh gL hgL with hw'
    set Sα : Finset (Lb (side M h)) := univ.filter fun u => α u ≠ 0 with hSα
    have hsp : SeP.sp α = Sα := rfl
    have hdg : SeP.dg α = ∑ u, α u := rfl
    rw [hsp, hdg]
    set m : ℕ := ∑ u, α u with hm
    have hW : 0 < w'.wt x Sα := zero_lt_one.trans_le (w'.one_le x Sα)
    have hlow := TaP.lbW_low (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL hgL1 x Sα
    have hinv : (w'.wt x Sα)⁻¹ ≤ 27 ^ Sα.card * Real.exp (-gL * (netp dT (fun u : Lb (side M h) => ({cbL u} : Finset (Si (side M (h + 1))))) (prj N (h + 1) x) Sα : ℝ)) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hW (Real.exp_pos _), one_mul]
      exact hlow
    have hcard : Sα.card ≤ m := by
      rw [hm, Finset.card_eq_sum_ones]
      exact (Finset.sum_le_sum fun u hu => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hu).2).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have h54 : (54 : ℝ) ^ Sα.card ≤ 54 ^ m := pow_le_pow_right₀ (by norm_num) hcard
    have he : ((ρ / p.ek h) ^ m)⁻¹ = (p.ek h / ρ) ^ m := by rw [← inv_pow, inv_div]
    set E := Real.exp (-gL * (netp dT (fun u : Lb (side M h) => ({cbL u} : Finset (Si (side M (h + 1))))) (prj N (h + 1) x) Sα : ℝ)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    calc 2 ^ Sα.card * D / ((ρ / p.ek h) ^ m * w'.wt x Sα) = 2 ^ Sα.card * D * (p.ek h / ρ) ^ m * (w'.wt x Sα)⁻¹ := by rw [← he]; field_simp
      _ ≤ 2 ^ Sα.card * D * (p.ek h / ρ) ^ m * (27 ^ Sα.card * E) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = D * 54 ^ Sα.card * (p.ek h / ρ) ^ m * E := by
        rw [show (54 : ℝ) = 2 * 27 by norm_num, mul_pow]; ring
      _ ≤ D * 54 ^ m * (p.ek h / ρ) ^ m * E := by gcongr
      _ = _ := by rw [mul_div_assoc, mul_pow]; ring
  · refine (h3 (fun u => (η u : ℂ)) (fun u => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hη u) ω).congr_fun fun α => ?_
    unfold SeP.mo; push_cast; rfl
end

section
variable {L : Type} [Fintype L]

/-- the derivatives of the real part of a holomorphic function at 0. -/
theorem der_re {f : (L → ℂ) → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {b : ℝ} (hb : 0 < b) {φ : (L → ℝ) → ℝ} (h : ∀ η : L → ℝ, (∀ u, |η u| ≤ b) → φ η = (f fun u => (η u : ℂ)).re) :
    ShQ.C2 φ ∧ (∀ u, dv1 φ u = (d1 f 0 u).re) ∧ ∀ u u', dv2 φ u u' = (d2 f 0 u u').re := by
  have h1 := ShQ.der_cut Metric.isOpen_ball (Metric.mem_ball_self hr) hf Set.univ (φ := φ) (by
    filter_upwards [Metric.ball_mem_nhds (0 : L → ℝ) hb] with η hη
    rw [h η fun u => (norm_le_pi_norm η u).trans (mem_ball_zero_iff.1 hη).le]
    congr 2; funext u; simp)
  exact ⟨h1.1, fun u => by rw [h1.2.1 u, if_pos (Set.mem_univ u)], fun u u' => by rw [h1.2.2 u u', if_pos ⟨Set.mem_univ u, Set.mem_univ u'⟩]⟩
end

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

theorem mG_ph (hh : h < g.N) {F : FF M g.N} (hF : F.Real) (lam : Si (side M h) → ℝ) (x : Si (side M (h + 1))) :
    mG h F lam x = (P.phR h lam F x : ℂ) ∧ mG' h F lam x = (starRingEnd ℂ) (P.phR h lam F x : ℂ) := by
  have h1 := AdS.phs_real hh hF x
  have e1 : mG h F lam x = (P.phR h lam F x : ℂ) := by
    unfold mG RPar.phR
    rw [Circle.coe_exp, ← Complex.exp_add]; congr 1; push_cast; rw [h1]; ring
  refine ⟨e1, ?_⟩
  rw [← e1]
  unfold mG mG'
  have h2 := h1.symm
  generalize (phs g.N h F.α x).re = r at h2
  rw [h2, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
  simp [Complex.conj_ofReal]

/-- at real labels the rotation is the rotation by the phases. -/
theorem Rg_ro [LamR] (hh : h < g.N) {F : FF M g.N} (hF : F.Real) (lam : Si (side M h) → ℝ) (η : Lb (side M h) → ℝ) :
    Rg h F lam (fun u => (η u : ℂ)) = fun u => ((LaP.Ro (n := side M h) (P.phR h lam F) η u : ℝ) : ℂ) := by
  funext u
  rcases u with ⟨x, i⟩ | b
  · obtain ⟨m1, m2⟩ := mG_ph (P := P) hh hF lam x
    have hz := LaP.ro_z (n := side M h) (P.phR h lam F) η x
    set a : ℝ := LaP.Ro (n := side M h) (P.phR h lam F) η (Sum.inl (x, 0)) with ha
    set b : ℝ := LaP.Ro (n := side M h) (P.phR h lam F) η (Sum.inl (x, 1)) with hb
    have hz' : (a : ℂ) - Complex.I * (b : ℂ) = (starRingEnd ℂ) (P.phR h lam F x : ℂ) * ((η (Sum.inl (x, 0)) : ℂ) - Complex.I * (η (Sum.inl (x, 1)) : ℂ)) := by
      have := congrArg (starRingEnd ℂ) hz
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal] at this
      linear_combination this
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    fin_cases i
    · show 1 / 2 * (mG h F lam x * ((η (Sum.inl (x, 0)) : ℂ) + Complex.I * (η (Sum.inl (x, 1)) : ℂ)) + mG' h F lam x * ((η (Sum.inl (x, 0)) : ℂ) - Complex.I * (η (Sum.inl (x, 1)) : ℂ))) = (a : ℂ)
      rw [m1, m2, ← hz, ← hz']; ring
    · show -Complex.I / 2 * (mG h F lam x * ((η (Sum.inl (x, 0)) : ℂ) + Complex.I * (η (Sum.inl (x, 1)) : ℂ)) - mG' h F lam x * ((η (Sum.inl (x, 0)) : ℂ) - Complex.I * (η (Sum.inl (x, 1)) : ℂ))) = (b : ℂ)
      rw [m1, m2, ← hz, ← hz']; linear_combination (-(b : ℂ)) * hI
  · rfl

theorem eH_TG [LamR] (hh : h < g.N) {F : FF M g.N} (hF : F.Real) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : P.eH h lam F q η = (TG P.p h F lam q fun u => (η u : ℂ)).re := by
  unfold RPar.eH
  rw [TG_ff, Rg_ro (P := P) hh hF]

theorem wH_Pg [LamR] (hh : h < g.N) {F : FF M g.N} (hF : F.Real) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : P.wH h lam F q η = (Pg P.p h (P.p.WW P.μ₀ (h + 1)) F lam q fun u => (η u : ℂ)).re := by
  unfold RPar.wH Pg
  obtain ⟨e1, e2, e3⟩ := Rg_ds (p := P.p) F lam fun u => (η u : ℂ)
  rw [← e1, ← e2, ← e3, Rg_ro (P := P) hh hF]
  rfl
end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (Cm8 Rf rhoC C7 Nr ang cx cuR pB)
open ShQ (Ba tau6 Ph TA fE Al Cs rads eQ Rz Rcc TT0 adm_fix Fl Cv)

attribute [local implicit_reducible] side

/-! # Part D: the cubes near `x₁` -/

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- what is given at one step near the site `x₁`. -/
structure Ct [LamR] (P : RPar g) (A : RBase) (B : Cs) (K cR : ℝ) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (x₁ : Si (side M (h + 1))) (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N) : Prop where
  al : Al P B (9 / 10 * A.γ) K cR h
  gd : P.Good A K cR 1
  hF : IsFam g (K₁ ∪ J)
  hs : SysH g.N h (9 / 10 * A.γ) s
  adm : P.Adm K cR 1 h s K₁ J w Y
  hx : ∀ c ∈ J, x₁ ∉ ovW (h + 1) c
  far : ∀ z ∈ RR K₁ h, P.rh h ≤ dT (bl (n := side M h) x₁) z
  rf : P.RefH K cR h J s Y lam F (bl (n := side M h) x₁)
  r2 : 100 * P.rh (h + 1) ≤ 203 * P.rh h

variable [LamR]
variable {P : RPar g} {A : RBase} {B : Cs} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N}

/-- the cubes near `x₁`. -/
def Nx (P : RPar g) (h : ℕ) (x₁ q : Si (side M (h + 1))) : Prop := 3 * dT q x₁ ≤ 4 * P.rh h

theorem Ct.nums (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) : 1000 ≤ P.rh (h + 1) ∧ 10 * P.s h + 60 ≤ P.rh (h + 1) ∧ 100 * P.rh (h + 1) ≤ 203 * P.rh h ∧ 490 ≤ P.rh h ∧ 4 * (P.rh (h + 1) / 4) ≤ P.rh (h + 1) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads T.al
  have := T.r2
  exact ⟨r1, r2, T.r2, by omega, by omega⟩

theorem Ct.sys (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) : SysH g.N (h + 1) (9 / 50 * A.γ) s := by
  have e : g.N - h = (g.N - (h + 1)) + 1 := by have := T.al.hh; omega
  refine TaP.lip_mono T.hs (le_of_eq ?_)
  rw [e, pow_succ]; ring

theorem Ct.sys9 (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) : SysH g.N (h + 1) (9 / 10 * A.γ) s := CoP.sys_mono T.sys (by have := T.al.C.hg'; linarith)

theorem Ct.sysM (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) : SysH g.N h B.gM s := CoP.sys_mono (AdS.sysH_up T.al.hh T.al.C.hg' T.sys9) (by linarith [T.al.C.hg2, T.al.C.B.hg])

theorem Ct.Rf (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) : AdS.Rf P.p h s F cR := ⟨fun ω => (T.rf.rf ω).crit, fun ω => (T.rf.rf ω).real, T.rf.bd⟩

/-- the reference for every state. -/
theorem Ct.ref (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) (ω : s.Om) (k : ↥J → Bool) : P.IsRef h (F ω) (Y ω k) lam (bl (n := side M h) x₁) (P.rh h) := by
  have h1 := T.rf.rf ω
  have h2 := fun y hy => DeP.state_ball T.al.K1 T.gd T.al.hh T.adm T.hx ω k (fun _ => false) (y := y) hy
  exact ⟨h1.crit, h1.real, fun x hx => by rw [h1.z x hx, (h2 x hx).1], fun b hb hb' => by rw [h1.u b hb hb', ← (h2 b.1 hb).2 b.2]⟩

theorem Ct.live (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) {x : Si (side M (h + 1))} (hx : dT x x₁ ≤ 4 * P.rh h) (k : ↥J → Bool) : x ∉ HO (stK K₁ J k) h :=
  DeP.live_ball T.al.K1 T.gd T.al.hh T.hF T.hx T.far (by have := T.nums; omega) hx k

theorem Ct.sh0 (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) {u : Lb (side M h)} (hu : dT (cbL u) x₁ ≤ 3 * P.rh h) (k : ↥J → Bool) (y : Yy (side M h)) : P.shf h (stK K₁ J k) y w u = 0 :=
  DeP.shift_ball T.al.K1 T.gd T.al.hh T.hF T.hx T.far (by have := T.nums; omega) (by have := T.nums; omega) k y

/-- the reference represents the configuration near every site of the ball. -/
theorem Ct.nr (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (ω : s.Om) (k : ↥J → Bool) (x : Si (side M (h + 1))) (hx : dT x q ≤ P.rh (h + 1) / 4 + 8) :
    Nr P h (P.s h) (P.Omg K h) (F ω) (Y ω k) lam (bl (n := side M h) x) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := T.nums
  have H := T.al
  have hh := H.hh
  have hxx : dT x x₁ ≤ P.rh (h + 1) / 4 + 8 + dT q x₁ := (MiP.dT_tri x q x₁).trans (by omega)
  unfold Nx at hq
  have hlive : x ∉ HO (stK K₁ J k) h := T.live (by omega) k
  have hY := adm_fix T.adm k
  have hang : ∀ ω b, |ang h (F ω) b| ≤ B.Cd * cR := fun ω => (AdS.fam_db H.C₀ T.sysM T.Rf ω (bl (n := side M h) x₁)).1
  have hCd9 := AdS.Cdc_le H.C₀
  have hin : ∀ v, dT v (bl (n := side M h) x) ≤ P.s h → dT v (bl (n := side M h) x₁) ≤ P.rh h := fun v hv => by
    have a1 : 5 * dT (bl (n := side M h) x) (bl (n := side M h) x₁) ≤ dT x x₁ + 4 := GeP.dT_down (n := side M h) x x₁
    have a2 := MiP.dT_tri v (bl (n := side M h) x) (bl (n := side M h) x₁)
    omega
  refine AdS.nr_of hh.le (T.ref ω k) hin (fun b => (hang ω b).trans (by linarith)) fun p hp => ?_
  obtain ⟨lx, Fx, b1, b2, b3⟩ := ShQ.ad_A3 hY (bl (n := side M h) x) (AdS.near_live H.G hh hlive (by rw [MiP.dT_self]; exact Nat.zero_le _)).1
  have hFx : AdS.Rf P.p h s Fx cR := ⟨fun ω => (b3 ω).crit, fun ω => (b3 ω).real, b1⟩
  have ha := (AdS.fam_db H.C₀ T.sysM hFx ω (bl (n := side M h) x₁)).1
  have hin' : ∀ v, dT v (bl (n := side M h) x) ≤ P.s h → dT v (bl (n := side M h) x) ≤ P.rh h := fun v hv => by omega
  rw [AdS.ref_pl (fun b h1 h2 => AdS.ref_u hh.le (b3 ω) (hin' _ h1) (hin' _ h2)) hp ((AdS.cuR_le ha p).trans (by linarith))]
  refine AdS.cu_avg hh.le p fun p' hp' => b2 ω p' ?_
  have a1 : dT p.1 (bl (n := side M h) x) ≤ P.s h := by simpa using hp 0 0
  have a2 := MiP.dT_tri (prj g.N h p'.1) p.1 (bl (n := side M h) x)
  omega

theorem Ct.cu (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (ω : s.Om) (q' : Pl (side M (h + 1))) (hq' : pB (P.rh (h + 1) / 4) q q') : |cuR (ang (h + 1) (F ω)) q'| ≤ P.Omg K h := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := T.nums
  have hh := T.al.hh
  unfold Nx at hq
  refine AdS.cu_avg (h := h + 1) hh q' fun p' hp' => (T.rf.cu ω p' ?_).trans ?_
  · have a1 : dT q'.1 q ≤ P.rh (h + 1) / 4 := by simpa using hq' 0 0
    have a2 := MiP.dT_tri (prj g.N (h + 1) p'.1) q'.1 q
    have a4 := MiP.dT_tri (prj g.N (h + 1) p'.1) q x₁
    have a3 : prj g.N h p'.1 = bl (n := side M h) (prj g.N (h + 1) p'.1) := EnG.prj_step hh p'.1
    rw [a3]
    have a5 : 5 * dT (bl (n := side M h) (prj g.N (h + 1) p'.1)) (bl (n := side M h) x₁) ≤ dT (prj g.N (h + 1) p'.1) x₁ + 4 := GeP.dT_down (n := side M h) _ x₁
    omega
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) T.al.O0

/-- the configurations of the step near `x₁`. -/
theorem Ct.cn (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (ω : s.Om) (k : ↥J → Bool) (η : Lb (side M h) → ℝ) :
    (∀ x, dT x q ≤ P.rh (h + 1) / 4 → (P.cS h (stK K₁ J k) (Y ω k) w η).1 x = P.p.zc h (P.s h) P.c₇ (Y ω k) x + ((η (Sum.inl (x, 0)) : ℂ) + Complex.I * (η (Sum.inl (x, 1)) : ℂ))) ∧
    ∀ b : Bo (side M (h + 1)), dT b.1 q ≤ P.rh (h + 1) / 4 → (P.cS h (stK K₁ J k) (Y ω k) w η).2 b = fib (n := side M h) (Y ω k).2 (lnk fun b' => P.p.tc h (P.s h) P.c₇ (Y ω k) b' + P.p.ek h * η (Sum.inr b')) b := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := T.nums
  unfold Nx at hq
  refine ⟨fun x hx => ?_, fun b hb => ?_⟩
  · have hxx : dT x x₁ ≤ P.rh (h + 1) / 4 + dT q x₁ := (MiP.dT_tri x q x₁).trans (by omega)
    have h0 : ∀ i : Fin 2, P.shf h (stK K₁ J k) (Y ω k) w (Sum.inl (x, i)) = 0 := fun i => T.sh0 (u := Sum.inl (x, i)) (show dT x x₁ ≤ _ by omega) k _
    unfold RPar.cS
    rw [TyR.cn_fst, if_neg (T.live (by omega) k), h0, h0]; push_cast; ring
  · unfold RPar.cS
    rw [TyR.cn_snd]
    refine AdS.fib_cg (n := side M h) b (fun _ => rfl) fun b' hb' => ?_
    have hbb : dT b'.1 x₁ ≤ P.rh (h + 1) / 4 + 9 + dT q x₁ := by
      have h1 := MiP.dT_tri b'.1 b.1 x₁
      have h2 := MiP.dT_tri b.1 q x₁
      rw [MiP.dT_comm b'.1 b.1] at h1; omega
    unfold lnk
    split_ifs with hx
    · have e1 : TyR.raw P h (stK K₁ J k) (Y ω k) w (fun u => P.shf h (stK K₁ J k) (Y ω k) w u + η u) ⟨b', hx⟩ = P.p.tc h (P.s h) P.c₇ (Y ω k) ⟨b', hx⟩ + P.p.ek h * η (Sum.inr ⟨b', hx⟩) := by
        unfold TyR.raw
        have e2 := T.sh0 (u := Sum.inr ⟨b', hx⟩) (show dT b'.1 x₁ ≤ _ by omega) k (Y ω k)
        rw [if_neg (T.live (x := b'.1) (by omega) k)]
        show _ + P.p.ek h * (P.shf h (stK K₁ J k) (Y ω k) w (Sum.inr ⟨b', hx⟩) + _) = _
        rw [e2, zero_add]
      rw [e1]
    · rfl
end

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the numbers of the comparison with the hole-free side, for the energies and for the interactions. -/
structure Ng [LamR] (P : RPar g) (A : RBase) (B : Cs) (K cR ρ cf cb Cq cq : ℝ) (h : ℕ) : Prop where
  QE : N7g P.p B.k B.gM B.Cd B.Cc cR ρ (9 / 10 * A.γ) (B.gM / 2) B.gM (B.gM / 4) cf cb Cq cq h (Rcc P h) (P.rh (h + 1) / 4)
  QW : N7g P.p B.k B.gM B.Cd B.Cc cR ρ (9 / 50 * A.γ) (7 / 10 * A.γ) A.γ (3 / 25 * A.γ) cf cb Cq cq h (Rcc P h) (P.rh (h + 1) / 4)
  CW : Cm8 P.p B.k B.gM B.cs B.Cd B.Cc B.c₁ (9 / 50 * A.γ) h (P.s h) (Rcc P h) cR
  lE : Loc P.p B.gM cf (h + 1) (fE P.p h) (B.CE * (1 / 5 : ℝ) ^ (g.N - (h + 1)))
  lW : Loc P.p A.γ cf (h + 1) (P.p.WW P.μ₀ (h + 1)) A.CW
  τ1 : tau6 B.k B.gM B.Cd B.Cc cR ρ (Rcc P h) ≤ 1
  ρ4 : 12 * 3 ^ 9 * ρ ≤ 1 / 4
  O3 : (P.rh (h + 1) : ℝ) * (P.Omg K h + 4 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h)))) ≤ cR
  T2 : 4 * TT0 P K h ≤ ρ / P.p.ek h
  γ0 : 0 < A.γ
  PT : P.PP h ≤ TT0 P K h
  PP0 : 0 < P.PP h

variable [LamR]
variable {P : RPar g} {A : RBase} {B : Cs} {K cR ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N}

/-- the energy with the kernel of the step near `x₁`, at the real labels. -/
theorem Ct.eR (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (ω : s.Om) (k : ↥J → Bool) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ TT0 P K h) :
    P.eL h (P.cS h (stK K₁ J k) (Y ω k) w η) q + (if off (n := side M h) q = 0 then kerX (n := side M h) (Y ω k) (P.cS h (stK K₁ J k) (Y ω k) w η) (bl (n := side M h) q) else 0) =
      (TA P.p h (P.s h) (F ω) lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q fun u => (η u : ℂ)).re := by
  have H := T.al
  obtain ⟨n1, n2, n3, n4, n5⟩ := T.nums
  obtain ⟨c1, c2⟩ := T.cn hq ω k η
  have hF₀ : AdS.Rf P.p h (SysPt _) (fun _ => F ω) cR := AdS.Rf.pt (T.Rf.cr ω) (T.Rf.re ω) (TaP.fbd_pt T.Rf.bd ω)
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := H.Q.rho
  have h2 : TT0 P K h ≤ 2 * B.ρ / P.p.ek h := by
    have h1 := H.T2
    have : 0 < B.ρ / P.p.ek h := by positivity
    rw [mul_div_assoc]; linarith
  exact ShQ.TA_real (by omega) effLin effCen H.C H.Q (by have := H.C.B.hg; positivity) H.C₀ H.C' (ShQ.rf_N H hF₀) hF₀ H.hE (z := q) (q := q) (r := P.rh (h + 1) / 4) (by rw [MiP.dT_self]; omega) (T.nr hq ω k) H.O0 H.T0.le (T.cu hq ω) H.T1 h2 H.O1 H.O2 hη c1
    (fun b hb _ => c2 b hb) ⟨_, _, TyR.cn_snd _ _ _ _⟩

/-- the interaction of the step near `x₁`, at the real labels. -/
theorem Ct.wR (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) (G : Ng P A B K cR ρ cf cb Cq cq h) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (ω : s.Om) (k : ↥J → Bool) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ TT0 P K h) :
    P.wL h (P.cS h (stK K₁ J k) (Y ω k) w η) q = (Ph P.p h (P.s h) (P.p.WW P.μ₀ (h + 1)) (F ω) lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q fun u => (η u : ℂ)).re := by
  have H := T.al
  obtain ⟨n1, n2, n3, n4, n5⟩ := T.nums
  obtain ⟨c1, c2⟩ := T.cn hq ω k η
  have hF₀ : AdS.Rf P.p h (SysPt _) (fun _ => F ω) cR := AdS.Rf.pt (T.Rf.cr ω) (T.Rf.re ω) (TaP.fbd_pt T.Rf.bd ω)
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := G.QW.rho
  have hρ0 := AdS.rho_nn H.C₀
  have h2 : TT0 P K h ≤ 2 * ρ / P.p.ek h := by
    have h1 := G.T2
    have h3 := H.T0
    have : 0 < ρ / P.p.ek h := by positivity
    rw [mul_div_assoc]; linarith
  have hs4 : 2 * ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) := by
    have h1 : ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) / 4 := Nat.cast_div_le
    have : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
    linarith
  have hnn : 0 ≤ P.Omg K h + 4 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h))) := by have := H.O0; have := H.T0; positivity
  have hO := (mul_le_mul_of_nonneg_right hs4 hnn).trans G.O3
  have hcR := H.C₀.hc
  have hc2 := H.C₀.hc2
  have hCd := H.C₀.hCd
  have hτ : cR ≤ tau6 B.k B.gM B.Cd B.Cc cR ρ (Rcc P h) := by unfold tau6; nlinarith
  exact congrArg Complex.re (Ph_realg effLin effCen G.CW G.QW (by have := G.γ0; positivity) G.CW H.C' hF₀ hF₀ G.lW (z := q) (q := q) (r := P.rh (h + 1) / 4) (by rw [MiP.dT_self]; omega) (T.nr hq ω k) H.O0 H.T0.le (T.cu hq ω) H.T1 h2 (hO.trans (by linarith)) (hO.trans hτ) hη c1
    (fun b hb _ => c2 b hb))

end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (Cm8 Rf rhoC C7 Nr ang cx cuR pB)
open ShQ (Ba tau6 Ph TA fE Al Cs rads eQ Rz Rcc TT0 adm_fix Fl Cv)

attribute [local implicit_reducible] side

/-! # Part E: the mixed differences of energies and interactions at a cube near `x₁` -/

open VeP (Mix Eb fq cbh card5 Mix_subc Mix_congr ker_aff T2_add T2)

section
variable {L : Type} [Fintype L]

theorem T2_germ {φ ψ : (L → ℝ) → ℝ} {b : ℝ} (hb : 0 < b) (h : ∀ η : L → ℝ, (∀ u, |η u| ≤ b) → φ η = ψ η) (η : L → ℝ) : T2 φ η = T2 ψ η := by
  have h1 : φ =ᶠ[𝓝 0] ψ := by
    filter_upwards [Metric.ball_mem_nhds (0 : L → ℝ) hb] with η hη
    exact h η fun u => (norm_le_pi_norm η u).trans (mem_ball_zero_iff.1 hη).le
  have h2 : fderiv ℝ φ =ᶠ[𝓝 0] fderiv ℝ ψ := h1.fderiv
  unfold T2 dv1 dv2
  rw [h1.fderiv_eq, h2.fderiv_eq]

theorem c2V {φ : (L → ℝ) → ℝ} (h : ShQ.C2 φ) : VeP.C2 φ := ⟨h.1, h.2⟩
theorem c2S {φ : (L → ℝ) → ℝ} (h : VeP.C2 φ) : ShQ.C2 φ := ⟨h.1, h.2⟩

/-- the Taylor polynomials of a difference. -/
theorem T2_sub {φ ψ : (L → ℝ) → ℝ} (h : VeP.C2 φ) (h' : VeP.C2 ψ) (η : L → ℝ) : T2 (fun η => φ η - ψ η) η = T2 φ η - T2 ψ η := by
  have h1 : VeP.C2 (fun η => φ η - ψ η) := c2V (ShQ.C2.sub (c2S h) (c2S h'))
  have h2 := T2_add h1 h' η
  have e : (fun η => φ η - ψ η + ψ η) = φ := funext fun η => by ring
  rw [e] at h2; linarith
end

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ}
variable [LamR]
variable {P : RPar g} {A : RBase} {B : Cs} {K cR ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N}

/-- the sizes of the differences. -/
def dE (P : RPar g) (B : Cs) (cR cb Cq : ℝ) (h : ℕ) : ℝ := (B.CE + 10 ^ 12) * delg B.k B.gM B.Cd B.Cc Cq cb cR (Rcc P h) (P.rh (h + 1) / 4 / 2) / P.p.ek h ^ 2
def dW (P : RPar g) (A : RBase) (B : Cs) (cR cb Cq : ℝ) (h : ℕ) : ℝ := Cq * A.CW * (Real.exp (-(3 / 25 * A.γ) * (P.rh (h + 1) / 4 / 2 : ℕ)) + 200 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) / cb)
/-- the size of one label. -/
def tL (P : RPar g) (ρ : ℝ) (h : ℕ) : ℝ := 128 * (54 * P.p.ek h / ρ * P.PP h)

/-- the difference of the energies as a function of complex labels. -/
def DE (P : RPar g) (h : ℕ) (F : FF M g.N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : ℂ := TG P.p h F lam q v - TA P.p h (P.s h) F lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q v
def DW (P : RPar g) (h : ℕ) (F : FF M g.N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : ℂ :=
  Pg P.p h (P.p.WW P.μ₀ (h + 1)) F lam q v - Ph P.p h (P.s h) (P.p.WW P.μ₀ (h + 1)) F lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q v

theorem Ct.DE_NB (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) (G : Ng P A B K cR ρ cf cb Cq cq h) (q : Si (side M (h + 1))) :
    (∀ ω, DifferentiableOn ℂ (TA P.p h (P.s h) (F ω) lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q) (Metric.ball 0 (2 * ρ / P.p.ek h)) ∧ DifferentiableOn ℂ (TG P.p h (F ω) lam q) (Metric.ball 0 (2 * ρ / P.p.ek h))) ∧
    ∀ x, prj g.N (h + 1) x = q → (s.prod (wLb (M := M) T.al.hh (B.gM / 2) (by have := T.al.C.B.hg; positivity)).discs).NB x (fun v => DE P h (F (fstO v)) lam q (discV (wLb (M := M) T.al.hh (B.gM / 2) (by have := T.al.C.B.hg; positivity)) (2 * ρ / P.p.ek h) v)) (dE P B cR cb Cq h) := by
  obtain ⟨g1, g2⟩ := TGTA (hgL := by have := T.al.C.B.hg; positivity) T.al.C₀ G.QE G.τ1 G.ρ4 T.sys9 T.Rf lam T.al.CE0 G.lE (z := q) (q := q) (r := P.rh (h + 1) / 4) (by rw [MiP.dT_self]; omega)
  exact ⟨g1, fun x hx => g2 x hx (P.rh (h + 1) / 4 / 2) (by omega)⟩

theorem Ct.DW_NB (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) (G : Ng P A B K cR ρ cf cb Cq cq h) (q : Si (side M (h + 1))) :
    (∀ ω, DifferentiableOn ℂ (DW P h (F ω) lam q) (Metric.ball 0 (2 * ρ / P.p.ek h))) ∧
    ∀ x, prj g.N (h + 1) x = q → (s.prod (wLb (M := M) T.al.hh (7 / 10 * A.γ) (by have := G.γ0; positivity)).discs).NB x (fun v => DW P h (F (fstO v)) lam q (discV (wLb (M := M) T.al.hh (7 / 10 * A.γ) (by have := G.γ0; positivity)) (2 * ρ / P.p.ek h) v)) (dW P A B cR cb Cq h) := by
  obtain ⟨g1, g2⟩ := PgPh (hgL := by have := G.γ0; positivity) G.CW G.QW T.sys T.Rf lam G.lW (z := q) (q := q) (r := P.rh (h + 1) / 4) (by rw [MiP.dT_self]; omega)
  exact ⟨fun ω => (g1 ω).2.sub (g1 ω).1, fun x hx => g2 x hx (P.rh (h + 1) / 4 / 2) (by omega)⟩

theorem lab_lt (G : Ng P A B K cR ρ cf cb Cq cq h) (he : 0 < P.p.ek h) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) (u : Lb (side M h)) : |η u| < ρ / P.p.ek h := by
  have h1 := G.T2; have h2 := G.PT; have h3 := G.PP0
  have := G.QE.rho
  have : 0 < ρ / P.p.ek h := by positivity
  linarith [hη u]

theorem re_sum {ι : Type} {a : ι → ℂ} {r : ι → ℝ} {X : ℂ} (h : HasSum (fun i => a i * (r i : ℂ)) X) : HasSum (fun i => (((a i).re : ℝ) : ℂ) * (r i : ℂ)) ((X.re : ℝ) : ℂ) := by
  have h1 := Complex.hasSum_ofReal.2 (Complex.hasSum_re h)
  refine h1.congr_fun fun i => ?_
  rw [Complex.re_mul_ofReal]; push_cast; rfl

/-- functions that differ by a constant have the same mixed differences. -/
theorem Mix_cst {Q L : Type} [Fintype Q] [Fintype L] {cb : L → Q} {U : Finset Q} (hU : U.Nonempty) {Ω Ω' : Type} (f : (L → ℝ) → Ω → ℝ) (f' : (L → ℝ) → Ω' → ℝ) (η : L → ℝ) (ω : Ω) (ω' : Ω') (c : ℝ) (h : ∀ S ⊆ U, f (VeP.cut cb S η) ω = f' (VeP.cut cb S η) ω' + c) :
    Mix cb U (fun η ω => ((f η ω : ℝ) : ℂ)) η ω = Mix cb U (fun η ω => ((f' η ω : ℝ) : ℂ)) η ω' := by
  have h1 := Mix_subc (cb := cb) hU (Ω := Ω') f' (fun _ => -c) η ω'
  rw [← h1]
  refine Finset.sum_congr rfl fun S hS => ?_
  refine congrArg (fun r : ℝ => (-1 : ℂ) ^ (U.card - S.card) * (r : ℂ)) ?_
  rw [h S (Finset.mem_powerset.1 hS), sub_neg_eq_add]

/-- **the energies at the real labels**: the difference of the orders at least 3 is that of one function, up to a constant. -/
theorem Ct.ptE (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) (G : Ng P A B K cR ρ cf cb Cq cq h) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (ω₁ : s.Om) (k : ↥J → Bool) :
    ∃ c : ℝ, ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → (P.eH h lam (F ω₁) q η - T2 (P.eH h lam (F ω₁) q) η) - (fq P h (stK K₁ J k) (Y ω₁ k) w q η - T2 (fq P h (stK K₁ J k) (Y ω₁ k) w q) η) =
      ((DE P h (F ω₁) lam q fun u => (η u : ℂ)).re - T2 (fun η => (DE P h (F ω₁) lam q fun u => (η u : ℂ)).re) η) + c := by
  have H := T.al
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := G.QE.rho
  have hP := G.PP0
  have hR : 0 < 2 * ρ / P.p.ek h := by positivity
  obtain ⟨g1, -⟩ := T.DE_NB G q
  have hreal : (F ω₁).Real := T.Rf.re ω₁
  have eG : ∀ η, P.eH h lam (F ω₁) q η = (TG P.p h (F ω₁) lam q fun u => (η u : ℂ)).re := eH_TG H.hh hreal lam q
  set gA : (Lb (side M h) → ℝ) → ℝ := fun η => (TA P.p h (P.s h) (F ω₁) lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q fun u => (η u : ℂ)).re with hgA
  set kr : (Lb (side M h) → ℝ) → ℝ := fun η => if off (n := side M h) q = 0 then kerX (n := side M h) (Y ω₁ k) (P.cS h (stK K₁ J k) (Y ω₁ k) w η) (bl (n := side M h) q) else 0 with hkr
  have cG : VeP.C2 (P.eH h lam (F ω₁) q) := c2V (der_re hR (g1 ω₁).2 one_pos fun η _ => eG η).1
  have cA : VeP.C2 gA := c2V (der_re hR (g1 ω₁).1 one_pos fun η _ => rfl).1
  have cK : VeP.C2 kr ∧ ∀ η, T2 kr η = kr η - kr 0 := by
    by_cases h0 : off (n := side M h) q = 0
    · obtain ⟨f, f', b1, b2, e⟩ := ker_aff P h (stK K₁ J k) (Y ω₁ k) w (bl (n := side M h) q)
      have e1 : kr = fun η => f η ^ 2 + f' η ^ 2 := funext fun η => by rw [hkr]; simp only [if_pos h0]; exact e η
      rw [e1]
      refine ⟨(b1.sq.1.add b2.sq.1).1, fun η => ?_⟩
      rw [T2_add b1.sq.1 b2.sq.1, b1.sq.2, b2.sq.2]; ring
    · have e1 : kr = fun _ => 0 := funext fun η => by rw [hkr]; simp only [if_neg h0]
      rw [e1]
      refine ⟨(VeP.C2.const 0).1, fun η => ?_⟩
      unfold T2
      simp only [(VeP.C2.const (L := Lb (side M h)) 0).2.1, (VeP.C2.const (L := Lb (side M h)) 0).2.2]; simp
  have eA : ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → fq P h (stK K₁ J k) (Y ω₁ k) w q η = gA η - kr η := fun η hη => by
    have := T.eR hq ω₁ k (η := η) fun u => (hη u).trans G.PT
    rw [hgA, hkr]; simp only
    rw [← this]; unfold fq; ring
  have e2 : ∀ η, T2 (fq P h (stK K₁ J k) (Y ω₁ k) w q) η = T2 gA η - (kr η - kr 0) := fun η => by
    rw [T2_germ hP eA η, T2_sub cA cK.1, cK.2]
  have e3 : ∀ η, T2 (fun η => (DE P h (F ω₁) lam q fun u => (η u : ℂ)).re) η = T2 (P.eH h lam (F ω₁) q) η - T2 gA η := fun η => by
    rw [← T2_sub cG cA]
    refine congrArg (fun φ => T2 φ η) (funext fun η => ?_)
    rw [eG]; unfold DE; rw [Complex.sub_re]
  refine ⟨kr 0, fun η hη => ?_⟩
  rw [e3, eA η hη, e2, eG]
  unfold DE; rw [Complex.sub_re, hgA]; ring

/-- **the energies**: orders at least 3. -/
theorem Ct.mixE (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) (G : Ng P A B K cR ρ cf cb Cq cq h) (hγ : 69 / 100 * A.γ ≤ B.gM / 2) (htL : tL P ρ h ≤ 1) {hr' : 0 ≤ A.γ / 80} {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty)
    {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => (((P.eH h lam (F (ordO ω)) q η - T2 (P.eH h lam (F (ordO ω)) q) η) - (fq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η - T2 (fq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q) η) : ℝ) : ℂ)) η)
      (dE P B cR cb Cq h * tL P ρ h ^ U.card * Eb P A h q U η) := by
  have H := T.al
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := G.QE.rho
  have hgM := H.C.B.hg
  have hgM1 := H.C.B.hg1
  have hP := G.PP0
  obtain ⟨g1, g2⟩ := T.DE_NB G q
  have hD0 : 0 ≤ dE P B cR cb Cq h := (g2 x hx).nonneg
  obtain ⟨a, ha, hs⟩ := ser_disc (p := P.p) H.hh H.C.B.e_pos (by linarith) hρ (Φ := fun v ω => DE P h (F ω) lam q v) (fun ω => (g1 ω).2.sub (g1 ω).1) (g2 x hx)
  rw [hx] at ha
  have h3 := (t3_bdD (d := dT) (cb := cbh M h) (card5 (M := M) (h := h)) (S := s) (x := x) (q := q) (f := fun η ω => (DE P h (F ω) lam q fun u => (η u : ℂ)).re) (a := fun α ω => (((a α ω).re : ℝ) : ℂ)) (D := dE P B cR cb Cq h) (θ := 54 * P.p.ek h / ρ) (PP := P.PP h) (gE := B.gM / 2) (β := 69 / 100 * A.γ)
    hD0 (by positivity) hP (by have := G.γ0; positivity) hγ htL (fun α => TyR.NB_re (ha α)) (fun η hη ω => re_sum (hs η (lab_lt G hek hη) ω))).2 U hU η hη
  refine ((NeP.fst_NB (s := s) (s' := (regW (h + 1) J (A.γ / 80) hr').swi) h3).congr fun ω => ?_).mono (le_of_eq rfl)
  obtain ⟨c, hc⟩ := T.ptE G hq (ordO ω) (kapO ω)
  exact Mix_cst (cb := cbh M h) hU _ _ η ω (fstO ω) c fun S' _ => hc _ (VeP.cut_le (cb := cbh M h) hP.le S' hη)

/-- **the interactions.** -/
theorem Ct.mixW (T : Ct P A B K cR h K₁ J w s Y x₁ lam F) (G : Ng P A B K cR ρ cf cb Cq cq h) (hγ1 : 7 / 10 * A.γ ≤ 1) (htL : tL P ρ h ≤ 1) {hr' : 0 ≤ A.γ / 80} {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty)
    {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => ((P.wH h lam (F (ordO ω)) q η - P.wL h (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) q : ℝ) : ℂ)) η)
      (dW P A B cR cb Cq h * tL P ρ h ^ U.card * Eb P A h q U η) := by
  have H := T.al
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := G.QE.rho
  have hP := G.PP0
  have hγ0 := G.γ0
  have hR : 0 < 2 * ρ / P.p.ek h := by positivity
  obtain ⟨g1, g2⟩ := T.DW_NB G q
  have hD0 : 0 ≤ dW P A B cR cb Cq h := (g2 x hx).nonneg
  obtain ⟨a, ha, hs⟩ := ser_disc (p := P.p) H.hh H.C.B.e_pos hγ1 hρ (Φ := fun v ω => DW P h (F ω) lam q v) g1 (g2 x hx)
  rw [hx] at ha
  have h3 := t1_bdD (d := dT) (cb := cbh M h) (card5 (M := M) (h := h)) (S := s) (x := x) (q := q) (f := fun η ω => (DW P h (F ω) lam q fun u => (η u : ℂ)).re) (a := fun α ω => (((a α ω).re : ℝ) : ℂ)) (D := dW P A B cR cb Cq h) (θ := 54 * P.p.ek h / ρ) (PP := P.PP h) (gE := 7 / 10 * A.γ) (β := 69 / 100 * A.γ)
    hD0 (by positivity) hP (by positivity) (by linarith) htL (fun α => TyR.NB_re (ha α)) (fun η hη ω => re_sum (hs η (lab_lt G hek hη) ω)) U hU η hη
  refine ((NeP.fst_NB (s := s) (s' := (regW (h + 1) J (A.γ / 80) hr').swi) h3).congr fun ω => ?_).mono (le_of_eq rfl)
  refine Finset.sum_congr rfl fun S' _ => ?_
  have hc := VeP.cut_le (cb := cbh M h) hP.le S' hη
  refine congrArg (fun r : ℝ => (-1 : ℂ) ^ (U.card - S'.card) * (r : ℂ)) ?_
  show _ = (DW P h (F (ordO ω)) lam q fun u => _).re
  rw [T.wR G hq (ordO ω) (kapO ω) fun u => (hc u).trans G.PT, wH_Pg H.hh (T.Rf.re (ordO ω))]
  unfold DW; rw [Complex.sub_re]
end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (Cm8 Rf rhoC C7 Nr ang cx cuR pB)
open ShQ (Ba tau6 Ph TA fE Al Cs rads eQ Rz Rcc TT0 adm_fix Fl Cv)

attribute [local implicit_reducible] side

/-! # Part F: the functions with regions against the hole-free ones, and the first order -/

section
open VeP (Mix cbh labS labS_le labS_cut wa wa_ge mz mz_nn mz_le card5 cl0 C2k_pos Mix_z0 step_adm swW swW_low mix0 wt_bd nq sum_abs_nn)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)}

theorem sw_bdR (D : VeP.Dat P A K cR Cc h K₁ J w s r hr Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k) (hsm : K * (5 * P.PP h) ≤ cl0 P A cR h) (hP : 0 < P.PP h) (hr' : 0 ≤ A.γ / 80)
    (G : Fam g → Yy (side M (h + 1)) → ℝ) {x : Si (side M g.N)} {B : ℝ} (hcov : ∀ (ω : s.Om) (k : ↥J → Bool) (lam : Si (side M (h + 1)) → Circle) (η : Lb (side M h) → ℝ), (∀ u, |η u| ≤ P.PP h) → (∀ x ∈ HO (stK K₁ J k) h, lam x = 1) → G (stK K₁ J k) (gY lam (P.cS h (stK K₁ J k) (Y ω k) w η)) = G (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w η))
    (hB : ∀ (sL : Sys (Si (side M g.N))) (Y' : (s.prod sL).Om → (↥J → Bool) → Yy (side M (h + 1))), AdmSys A.γ (h + 1) (s.prod sL) J (A.γ / 80) hr' → P.Adm K cR 1 (h + 1) (s.prod sL) K₁ J w Y' →
      (sysJ (h + 1) (s.prod sL) J (A.γ / 80) hr').NB x (fun ω => ((G (stK K₁ J (kapO ω)) (Y' (ordO ω) (kapO ω)) : ℝ) : ℂ)) B)
    (hB0 : 0 ≤ B) {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => ((G (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) : ℝ) : ℂ)) η)
      (B * (54 * (1 * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT (prj g.N (h + 1) x) U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|)) := by
  have hγ := D.γ0
  have hγ1 := D.γ1
  have hK := D.num.K1
  have hc0 : 0 < cl0 P A cR h := by have := D.cR0; have := C2k_pos A; have := TyR.ek_pos D.num; unfold cl0; positivity
  have hrhs : 0 ≤ B * (54 * (1 * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT (prj g.N (h + 1) x) U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|) := by
    have := sum_abs_nn (labs (cbh M h) U) η
    positivity
  by_cases hm : ∀ z ∈ U, 0 < mz (cbh M h) η z
  swap
  · push Not at hm
    obtain ⟨z, hz, h0⟩ := hm
    exact (CoP.nb0 x hrhs).congr fun ω => Mix_z0 hz (le_antisymm h0 (mz_nn _ _ _)) _ ω
  have hm5 := mz_le (cb := cbL (n := side M h)) (card5 (M := M) (h := h)) hP.le hη
  have ha : ∀ z, 1 ≤ wa (cbh M h) U η (cl0 P A cR h) K z := fun z => hK.trans (wa_ge hsm (by linarith) hm hm5 z)
  have hr₂ : 0 ≤ 7 / 10 * A.γ := by positivity
  obtain ⟨hsys, gam, hg1, hY'⟩ := step_adm D hS hsm hη hm ha hr₂ hr'
  set W := swW g D.num.hh (wa (cbh M h) U η (cl0 P A cR h) K) ha (7 / 10 * A.γ) hr₂ with hW
  have h1 := hB W.swi _ hsys hY'
  have h2 := mix0 s W (regW (h + 1) J (A.γ / 80) hr') (regW (h + 1) J (A.γ / 80) hr') x (fun _ => le_rfl)
    (fun k ω b => ((G (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w (labS (cbh M h) U η b)) : ℝ) : ℂ)) (B := B) (h1.congr fun ω => by
      refine congrArg (fun r : ℝ => (r : ℂ)) ?_
      have e1 : P.stepY h K₁ J w Y S (fstO (ordO ω)) (kapO ω) (labS (cbh M h) U η fun z => (sndO (ordO ω) z : Bool)) = P.cS h (stK K₁ J (kapO ω)) (Y (fstO (ordO ω)) (kapO ω)) w (labS (cbh M h) U η fun z => (sndO (ordO ω) z : Bool)) :=
        (congrArg (fun T : Lb (side M h) → ℝ => P.cn h (stK K₁ J (kapO ω)) (Y (fstO (ordO ω)) (kapO ω)) w fun u => T u + labS (cbh M h) U η (fun z => (sndO (ordO ω) z : Bool)) u) (hSe (fstO (ordO ω)) (kapO ω))).symm
      refine Eq.trans ?_ (congrArg (fun y => G (stK K₁ J (kapO ω)) (gY _ y)) e1).symm
      exact (hcov (fstO (ordO ω)) (kapO ω) _ _ (fun u => labS_le.trans (hη u)) (hg1 (ordO ω) (kapO ω))).symm) U
  have hlow := swW_low (hh := D.num.hh) (ha := ha) (hr₂ := hr₂) (by linarith) x U
  refine (h2.congr fun ω => ?_).mono (wt_bd (K := K) (K' := 1) hU hc0 one_pos hP hB0 hm hm5 (W := W.wt x U) (β := 7 / 10 * A.γ) (n := (nq dT (prj g.N (h + 1) x) U : ℝ)) ?_)
  · unfold Mix
    refine Finset.sum_congr rfl fun S' hS' => ?_
    exact congrArg (fun T => (-1 : ℂ) ^ (U.card - S'.card) * ((G (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w T) : ℝ) : ℂ)) (labS_cut (cb := cbh M h) (Finset.mem_powerset.1 hS') η).symm
  · simp only [div_one]; exact hlow
end

section
variable [LamR]
variable {M N i : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM : ℝ}

/-- a local function at the critical configuration of small folded data is invariant under gauge functions. -/
theorem cF_gaugeL (B : Ba p k gM i) {gf cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gf cf i f BB) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hτf : k.Cm * τ ≤ cf) {s₁ : ℕ} {Y : Yy (side M i)} {q : Si (side M i)}
    (h1 : ∀ x, ‖p.fz i s₁ Y q x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) (h2 : ∀ b, ‖p.fa i s₁ Y q b‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) (lam : Si (side M i) → Circle) : f q (p.cF i s₁ (gY lam Y) q) = f q (p.cF i s₁ Y q) := by
  have e1 := CeP.fz_gauge p s₁ lam Y q
  have e2 := CeP.fa_gauge p s₁ lam Y q
  obtain ⟨a1, ⟨b1, b2, b3⟩, a3⟩ := ShQ.famP B h0 hτ (ζ := p.fz i s₁ Y q) (ζ' := fun x => (starRingEnd ℂ) (p.fz i s₁ Y q x)) (a := p.fa i s₁ Y q) h1 (fun x => by rw [RCLike.norm_conj]; exact h1 x) h2
  obtain ⟨c1, ⟨d1, d2, d3⟩, c3⟩ := ShQ.famP B h0 hτ (ζ := p.fz i s₁ (gY lam Y) q) (ζ' := fun x => (starRingEnd ℂ) (p.fz i s₁ (gY lam Y) q x)) (a := p.fa i s₁ (gY lam Y) q) (fun x => by rw [e1]; simp only; rw [norm_mul, Circle.norm_coe, one_mul]; exact h1 x)
    (fun x => by rw [RCLike.norm_conj, e1]; simp only; rw [norm_mul, Circle.norm_coe, one_mul]; exact h1 x) (fun b => by rw [e2]; exact h2 b)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (lam q : ℂ) = Complex.exp (-Complex.I * ((-r : ℝ) : ℂ)) := by
    refine ⟨Complex.arg (lam q : ℂ), ?_⟩
    have h3 := Circle.exp_arg (lam q)
    conv_lhs => rw [← h3]
    rw [Circle.coe_exp]; congr 1; push_cast; ring
  have hr' : (starRingEnd ℂ) (lam q : ℂ) = Complex.exp (Complex.I * ((-r : ℝ) : ℂ)) := by
    rw [hr, ← Complex.exp_conj]; congr 1; rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  refine hf.gauge (ShQ.sv p i (p.fz i s₁ Y q) (fun x => (starRingEnd ℂ) (p.fz i s₁ Y q x)) (p.fa i s₁ Y q)) (ShQ.sv p i (p.fz i s₁ (gY lam Y) q) (fun x => (starRingEnd ℂ) (p.fz i s₁ (gY lam Y) q x)) (p.fa i s₁ (gY lam Y) q)) (fun _ => -r) a1 c1 (MiP.FBd.mono' a3 hτf) (MiP.FBd.mono' c3 hτf) (fun y => ?_) (fun b => ?_) q
  · rw [d1, d2, b1, b2, e1, ← hr, ← hr']
    exact ⟨rfl, map_mul _ _ _⟩
  · rw [d3, b3, e2]; simp
end

section
open VeP (Mix Eb cbh cl0 nq reg_cov eL_gY RG RW RM RT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {B : Cs} {K cR Cc ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {S : (↥J → Bool) → Lb (side M h) → ℝ}

/-- further numbers. -/
structure Nm (P : RPar g) (A : RBase) (B : Cs) (K cR ρ cf cb : ℝ) (h : ℕ) : Prop where
  g1 : 8 * (9 / 10 * A.γ) ≤ B.gM
  g2 : 2 * (9 / 10 * A.γ) ≤ 1
  dl1 : ShQ.DL P B h ≤ 1
  hsm : K * (5 * P.PP h) ≤ cl0 P A cR h
  cW1 : B.k.Cm * (2 * B.Cd * cR) ≤ cf
  LL : 0 ≤ P.LL (h + 1)

/-- all that is given. -/
structure Dt (P : RPar g) (A : RBase) (B : Cs) (K cR Cc ρ cf cb Cq cq : ℝ) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (x₁ : Si (side M (h + 1))) (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N) (S : (↥J → Bool) → Lb (side M h) → ℝ) : Prop where
  T : Ct P A B K cR h K₁ J w s Y x₁ lam F
  G : Ng P A B K cR ρ cf cb Cq cq h
  N : Nm P A B K cR ρ cf cb h
  D : VeP.Dat P A K cR Cc h K₁ J w s r hr Y
  oA : A.OK
  hI : P.RegInd A K cR (h + 1)
  hS : P.ShOK K h K₁ J S
  hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k
  hG2 : ∀ (k k' : ↥J → Bool) (c : ↥J), (∀ c', c' ≠ c → k c' = k' c') → ∀ u, cbL u ∉ ovW (h + 1) c.1 → ∀ ω, P.grK h (stK K₁ J k) (Y ω k) w (S k) u = P.grK h (stK K₁ J k') (Y ω k') w (S k') u

/-- where the cube is with respect to the regions that are present. -/
theorem Dt.pos (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) :
    q ∉ RR K₁ (h + 1) ∧ (∀ x, dT x q ≤ P.rh (h + 1) → x ∉ dpS K₁ (h + 1)) ∧ ∀ z ∈ RR K₁ (h + 1), P.rh (h + 1) ≤ dT q z := by
  have hlive : q ∉ HO K₁ h := by
    have h1 := Z.T.live (x := q) (by unfold Nx at hq; omega) fun _ => false
    rwa [TyR.stK_off] at h1
  have hqR : q ∉ RR K₁ (h + 1) := fun h1 => hlive (GeP.RR_sub K₁ h h1)
  have hF₁ : IsFam g K₁ := VeP.fam_sub Z.D.fam Finset.subset_union_left
  refine ⟨hqR, fun x hx => TyR.dpS_free Z.D.num hF₁ ⟨q, hlive, by rw [MiP.dT_self]; exact Nat.zero_le _⟩ hx, fun z hz => ?_⟩
  have h3 := GeP.far_RR (Z.D.num.good.pav h Z.D.num.hh) hlive hz
  omega

/-- the sizes of the folded data of the step near `x₁`. -/
theorem Dt.fold (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (ω : s.Om) (k : ↥J → Bool) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) :
    (∀ x, ‖P.p.fz (h + 1) (P.rh (h + 1) / 4) (P.cS h (stK K₁ J k) (Y ω k) w η) q x‖ ≤ 2 * B.Cd * cR * (1 / 5 : ℝ) ^ (g.N - (h + 1))) ∧
      ∀ b, ‖P.p.fa (h + 1) (P.rh (h + 1) / 4) (P.cS h (stK K₁ J k) (Y ω k) w η) q b‖ ≤ 2 * B.Cd * cR * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by
  have T := Z.T
  have G := Z.G
  have H := T.al
  obtain ⟨n1, n2, n3, n4, n5⟩ := T.nums
  obtain ⟨c1, c2⟩ := T.cn hq ω k η
  have hF₀ : AdS.Rf P.p h (SysPt _) (fun _ => F ω) cR := AdS.Rf.pt (T.Rf.cr ω) (T.Rf.re ω) (TaP.fbd_pt T.Rf.bd ω)
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := H.Q.rho
  have hρ0 := AdS.rho_nn H.C₀
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  have h2 : TT0 P K h ≤ 2 * B.ρ / P.p.ek h := by
    have h1 := H.T2
    have : 0 < B.ρ / P.p.ek h := by positivity
    rw [mul_div_assoc]; linarith
  have hs4 : 2 * ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) := by
    have h1 : ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) / 4 := Nat.cast_div_le
    have : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
    linarith
  set X := P.Omg K h + 4 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h))) with hX
  have hnn : 0 ≤ X := by have := H.O0; have := H.T0; positivity
  have hcR := H.C₀.hc
  have hCd := H.C₀.hCd
  have hCR : cR ≤ B.Cd * cR := le_mul_of_one_le_left hcR.le hCd
  obtain ⟨f1, f2⟩ := ShQ.Ph_rgl effLin effCen H.C H.Q (by have := H.C.B.hg; positivity) H.C₀ H.C' (ShQ.rf_N H hF₀) hF₀ (z := q) (q := q) (r := P.rh (h + 1) / 4) (by rw [MiP.dT_self]; omega) (T.nr hq ω k) H.O0 H.T0.le (T.cu hq ω) H.T1 h2
    ((mul_le_mul_of_nonneg_right hs4 hnn).trans H.O1) ((mul_le_mul_of_nonneg_right hs4 hnn).trans H.O2) (Y := P.cS h (stK K₁ J k) (Y ω k) w η) (L := η) (fun u => (hη u).trans G.PT) c1 (fun b hb _ => c2 b hb)
  have hr1 : (1 : ℝ) ≤ P.rh (h + 1) := by have : 1 ≤ P.rh (h + 1) := by omega
                                          exact_mod_cast this
  have hXc : X ≤ cR := le_trans (le_mul_of_one_le_left hnn hr1) G.O3
  refine ⟨fun x => (f1 x).trans (mul_le_mul_of_nonneg_right ?_ h5.le), fun b => (f2 b).trans (mul_le_mul_of_nonneg_right ?_ h5.le)⟩
  · have := H.O0; have h7 : 0 ≤ 100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h)) := by have := H.T0; positivity
    linarith
  · exact ((mul_le_mul_of_nonneg_right hs4 hnn).trans G.O3).trans (by linarith)

variable {hr' : 0 ≤ A.γ / 80}

/-- **the energies with regions** against the hole-free ones. -/
theorem Dt.mSd (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (hqW : ∀ c ∈ J, q ∉ ovW (h + 1) c) {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => (((P.Fh (h + 1)).mS (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) w q - P.eL h (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) q : ℝ) : ℂ)) η)
      (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * (54 * (1 * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|)) := by
  obtain ⟨hqR, hb, hfar⟩ := Z.pos hq
  have D := Z.D
  have h1 := sw_bdR (hr' := hr') D Z.hS Z.hSe Z.N.hsm Z.G.PP0 (fun σ y => (P.Fh (h + 1)).mS σ y w q - P.eL h y q) (x := x) (B := Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))))
    (fun ω k lam' η _ hl' => congrArg₂ (· - ·) ((reg_cov D.reg D.num.hh (VeP.fam_sub D.fam (VeP.stK_sub K₁ J k)) w hl' _).1 q).1 (eL_gY Z.oA D.num lam' _ q))
    (fun sL Y' h1 h2 => ((Z.hI.C1 K₁ J w (s.prod sL) _ _ Y' D.fam D.dis h1 h2 q hqR hqW hb x hx).2.2 hfar).1) (Real.exp_pos _).le hU hη
  rw [hx] at h1
  exact h1

/-- **the interactions with regions** against the hole-free ones. -/
theorem Dt.WSd (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (hqW : ∀ c ∈ J, q ∉ ovW (h + 1) c) {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => (((P.Fh (h + 1)).WS (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) w q - P.wL h (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) q : ℝ) : ℂ)) η)
      (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * (54 * (1 * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|)) := by
  obtain ⟨hqR, hb, hfar⟩ := Z.pos hq
  have D := Z.D
  have hcR := Z.T.al.C₀.hc
  have hCd := Z.T.al.C₀.hCd
  have hCm := B.k.Cm_le
  have hτ : 2 * B.Cd * cR ≤ B.k.c₂ := by
    have h1 := Z.N.cW1; have h2 := Z.G.QW.hcf
    have : 2 * B.Cd * cR ≤ B.k.Cm * (2 * B.Cd * cR) := le_mul_of_one_le_left (by positivity) hCm
    linarith
  have h1 := sw_bdR (hr' := hr') D Z.hS Z.hSe Z.N.hsm Z.G.PP0 (fun σ y => (P.Fh (h + 1)).WS σ y w q - P.wL h y q) (x := x) (B := Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))))
    (fun ω k lam' η hη hl' => congrArg₂ (· - ·) ((reg_cov D.reg D.num.hh (VeP.fam_sub D.fam (VeP.stK_sub K₁ J k)) w hl' _).1 q).2 (by
      obtain ⟨f1, f2⟩ := Z.fold hq ω k hη
      exact congrArg Complex.re (cF_gaugeL Z.G.QW.B Z.G.lW (by positivity) hτ Z.N.cW1 f1 f2 lam')))
    (fun sL Y' h1 h2 => ((Z.hI.C1 K₁ J w (s.prod sL) _ _ Y' D.fam D.dis h1 h2 q hqR hqW hb x hx).2.2 hfar).2) (Real.exp_pos _).le hU hη
  rw [hx] at h1
  exact h1
end

section
open VeP (Mix Eb cbh nq RG Mix_zero cut cut_abs sum_abs_nn)
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {B : Cs} {K cR Cc ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {S : (↥J → Bool) → Lb (side M h) → ℝ}

/-- **the first order at a label near `x₁`** is very small, for every state. -/
theorem Dt.gr (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {u : Lb (side M h)} (hq : Nx P h x₁ (cbL u)) (k : ↥J → Bool) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) :
    s.NB x (fun ω => ((P.grK h (stK K₁ J k) (Y ω k) w (S k) u : ℝ) : ℂ)) (ShQ.tn P B h) := by
  have T := Z.T
  have H := T.al
  obtain ⟨n1, n2, n3, n4, n5⟩ := T.nums
  unfold Nx at hq
  have hY := adm_fix T.adm k
  have hS : ∀ u, |S k u| ≤ K ^ 2 * P.pk (h + 1) := fun u => (Z.hS.le k u).trans (by have := ShQ.Kp_nn (P := P) (K := K) (h := h); linarith)
  have hu : cbL u ∉ HO (stK K₁ J k) h := T.live (by omega) k
  obtain ⟨lam', F', R⟩ := ShQ.refz H T.sys9 hY (ShQ.live_nr hu)
  have h1 := ShQ.first_NB H Z.N.g1 Z.N.g2 Z.N.dl1 T.sys9 R hx
  refine (TyR.NB_re h1).congr fun ω => ?_
  have hbs : ShQ.bs P h (stK K₁ J k) (Y ω k) w (S k) (cbL u) (ShQ.rr P h + 8) = 0 := funext fun v => by
    unfold ShQ.bs
    split_ifs with hv
    · have h3 : dT (cbL v) x₁ ≤ 3 * P.rh h := by
        have := MiP.dT_tri (cbL v) (cbL u) x₁
        unfold ShQ.rr at hv; omega
      have h4 : S k v = 0 := by rw [← Z.hSe ω k]; exact T.sh0 h3 k _
      unfold AdS.Lcs
      rw [if_neg (T.live (by omega) k), h4, Complex.ofReal_zero]; rfl
    · rfl
  have h2 := ShQ.gr_ref H (ShQ.stK_isFam T.hF k) (T.adm.A4 ω k) hS (ShQ.href_all H T.sys9 hY ω) hu (R.at_ ω)
  rw [hbs] at h2
  exact congrArg (fun r : ℝ => (r : ℂ)) h2

variable {hr' : 0 ≤ A.γ / 80}

/-- the mixed differences of the first order. -/
theorem Dt.rgM (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (hqW : ∀ c ∈ J, q ∉ ovW (h + 1) c) {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) {η : Lb (side M h) → ℝ} {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => ((RG P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η) ((if U.card = 1 then 2 * (P.PP h * ShQ.tn P B h) else 0) * Eb P A h q U η) := by
  have hP := Z.G.PP0
  have hE : 0 ≤ Eb P A h q U η := by have := sum_abs_nn (labs (cbh M h) U) η; unfold Eb; positivity
  have T := Z.T
  have hNu : ∀ u : Lb (side M h), cbL u = q → Nx P h x₁ (cbL u) := fun u hu => by
    have h4 : ∀ q', q' = q → Nx P h x₁ q' := fun q' e => e ▸ hq
    exact h4 _ hu
  have hlive : ∀ (k : ↥J → Bool) (u : Lb (side M h)), cbL u = q → cbL u ∉ HO (stK K₁ J k) h := fun k u hu => by
    have h4 := hNu u hu
    unfold Nx at h4
    exact T.live (by omega) k
  obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from T.al.hh) q
  have ht0 : ∀ u : Lb (side M h), cbL u = q → 0 ≤ ShQ.tn P B h := fun u hu => (Z.gr (hNu u hu) (fun _ => false) (hx'.trans hu.symm)).nonneg
  by_cases hz : ∃ z ∈ U, z ≠ q
  · obtain ⟨z, hz, hzq⟩ := hz
    have hrhs : 0 ≤ (if U.card = 1 then 2 * (P.PP h * ShQ.tn P B h) else 0) * Eb P A h q U η := by
      split_ifs
      · by_cases hn : ∃ u : Lb (side M h), cbL u = q
        · obtain ⟨u, hu⟩ := hn; have := ht0 u hu; positivity
        · exact absurd (DeP.hcb5 (M := M) (h := h) q).2 hn
      · rw [zero_mul]
    refine (VeP.nbz x hrhs).congr fun ω => ?_
    refine Mix_zero hz fun S' _ => congrArg (fun r : ℝ => (r : ℂ)) ?_
    unfold RG
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : cbL u = q ∧ cbL u ∉ HO (stK K₁ J (kapO ω)) h
    · rw [if_pos hu, if_pos hu]
      have hne : cbh M h u ≠ z := fun e => hzq (e.symm.trans hu.1)
      congr 1
      unfold cut
      simp [hne]
    · rw [if_neg hu, if_neg hu]
  · push Not at hz
    have hUq : U = {q} := by
      obtain ⟨z, hz'⟩ := hU
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨hz z hz' ▸ hz', hz⟩
    set Gb := ShQ.tn P B h with hGb
    let k₀ : ↥J → Bool := fun _ => false
    have hnW : ∀ (u : Lb (side M h)), cbL u = q → ∀ c ∈ J, cbL u ∉ ovW (h + 1) c := fun u hu => by
      have h4 : ∀ q' : Si (side M (h + 1)), q' = q → ∀ c ∈ J, q' ∉ ovW (h + 1) c := fun q' e => by rw [e]; exact hqW
      exact h4 _ hu
    have hkk : ∀ (ω₁ : s.Om) (k : ↥J → Bool) (u : Lb (side M h)), cbL u = q → P.grK h (stK K₁ J k) (Y ω₁ k) w (S k) u = P.grK h (stK K₁ J k₀) (Y ω₁ k₀) w (S k₀) u := fun ω₁ k u hu =>
      TyR.sw_const (J := ↥J) (α := ℝ) (fun k => P.grK h (stK K₁ J k) (Y ω₁ k) w (S k) u) (fun k k' c hc => Z.hG2 k k' c hc u (hnW u hu c.1 c.2) ω₁) k k₀
    have h1 : ∀ η' : Lb (side M h) → ℝ, (∀ u, |η' u| ≤ |η u|) → (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => ((RG P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η' : ℝ) : ℂ)) (Gb * ∑ u ∈ labs (cbh M h) U, |η u|) := fun η' hη' => by
      have h2 : ∀ u, (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => ((if cbL u = q then P.grK h (stK K₁ J k₀) (Y (ordO ω) k₀) w (S k₀) u * η' u else 0 : ℝ) : ℂ)) (if cbh M h u = q then Gb * |η u| else 0) := fun u => by
        by_cases hu : cbL u = q
        · have h3 := NeP.fst_NB (s := s) (s' := (regW (h + 1) J (A.γ / 80) hr').swi) (Z.gr (hNu u hu) k₀ (hx.trans hu.symm))
          have h4 : cbh M h u = q := hu
          rw [if_pos h4]
          refine ((h3.const_mul ((η' u : ℝ) : ℂ)).congr fun ω => ?_).mono ?_
          · rw [if_pos hu]; push_cast; rw [mul_comm]; rfl
          · rw [Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_left (hη' u) (ht0 u hu)
        · have h4 : ¬ cbh M h u = q := hu
          rw [if_neg h4]
          refine (VeP.nbz x le_rfl).congr fun ω => ?_
          rw [if_neg hu, Complex.ofReal_zero]
      refine ((Sys.NB.sum univ fun u _ => h2 u).congr fun ω => ?_).mono (le_of_eq ?_)
      · unfold RG
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u _ => congrArg (fun r : ℝ => (r : ℂ)) ?_
        by_cases hu : cbL u = q
        · rw [if_pos hu, if_pos ⟨hu, hlive (kapO ω) u hu⟩]
          exact congrArg (· * η' u) ((congrArg (fun T => P.grK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w T u) (Z.hSe (ordO ω) (kapO ω))).trans (hkk (ordO ω) (kapO ω) u hu))
        · rw [if_neg hu, if_neg fun h3 => hu h3.1]
      · rw [hUq, ← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp [labs]
    refine (Sys.NB.sum U.powerset fun S' _ => (h1 (cut (cbh M h) S' η) (cut_abs _ _ _)).const_mul ((-1 : ℂ) ^ (U.card - S'.card))).mono ?_
    have h5 : ∀ n : ℕ, ‖(-1 : ℂ) ^ n‖ = 1 := fun n => by rw [norm_pow, norm_neg, norm_one, one_pow]
    simp only [h5, one_mul]
    have hn0 : nq dT q U = 0 := by
      rw [hUq]
      exact Nat.sInf_eq_zero.mpr (Or.inl ⟨∅, Finset.sum_empty, fun i hi => ⟨q, by rw [Finset.mem_singleton.1 hi]; exact Finset.mem_singleton_self _, Relation.ReflTransGen.refl⟩⟩)
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    unfold Eb
    rw [hn0, hUq, Finset.card_singleton, if_pos rfl]
    simp only [pow_one, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    refine le_of_eq ?_
    push_cast; field_simp
end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (Cm8 Rf rhoC C7 Nr ang cx cuR pB)
open ShQ (Ba tau6 Ph TA fE Al Cs rads eQ Rz Rcc TT0 adm_fix Fl Cv)

attribute [local implicit_reducible] side

/-! # Part H: the rest at a cube near `x₁` -/

section
open VeP (Mix Eb cbh cl0 nq RG RW RM RT Rq fq T2 cut nearQ exK onK reK ex_re stK_ex dat_res inJ sysJ_res bit_one sum_abs_nn)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {B : Cs} {K cR Cc ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {S : (↥J → Bool) → Lb (side M h) → ℝ}

theorem RR_prj (σ : Fam g) {n : ℕ} (hn : n ≤ g.N) {z : Si (side M n)} (hz : z ∈ RR σ n) : ∀ d m, m + d = n → prj (M := M) n m z ∈ RR σ m := by
  intro d
  induction d with
  | zero =>
    intro m e
    have e1 : m = n := by omega
    subst e1; rw [MiP.prj_self]; exact hz
  | succ d ih =>
    intro m e
    rw [MiP.prj_lt (show m < n by omega)]
    exact (UnR.mem_HO_iff σ (show m < g.N by omega) _).1 (GeP.RR_sub σ m (ih (m + 1) (by omega)))

/-- at a live cube there are no terms taken out before. -/
theorem RT_zero {σ : Fam g} {y : Yy (side M h)} {q : Si (side M (h + 1))} (hq : q ∉ HO σ h) (η : Lb (side M h) → ℝ) : RT P h σ y w q η = 0 := by
  unfold RT
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun q₁ hq₁ => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hi
  rw [if_neg]
  intro e
  refine hq (GeP.RR_sub σ h ?_)
  rw [← e]
  have h3 : bl (n := side M i) q₁ ∈ RR σ i := (UnR.mem_HO_iff σ h2 q₁).1 (Finset.mem_sdiff.1 hq₁).1
  have h4 := RR_prj σ h2.le h3 (i - (h + 1)) (h + 1) (by omega)
  have h5 : prj (M := M) (i + 1) (h + 1) q₁ = prj (M := M) i (h + 1) (bl (n := side M i) q₁) := by
    have h6 := VeP.prj_comp (M := M) (Nat.le_succ i) q₁ (i - (h + 1)) (h + 1) rfl (by omega)
    rw [h6]
    congr 1
    rw [MiP.prj_lt (Nat.lt_succ_self i), MiP.prj_self]
    rfl
  rw [h5]; exact h4

/-- **the difference at one cube** as a sum of five differences. -/
theorem Dt.five (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (ω : s.Om) (k : ↥J → Bool) (η : Lb (side M h) → ℝ) :
    P.RH h lam (F ω) q η - Rq P h (stK K₁ J k) (Y ω k) w q η =
      (P.wH h lam (F ω) q η - P.wL h (P.cS h (stK K₁ J k) (Y ω k) w η) q) - ((P.Fh (h + 1)).WS (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w η) w q - P.wL h (P.cS h (stK K₁ J k) (Y ω k) w η) q) +
        ((P.eH h lam (F ω) q η - T2 (P.eH h lam (F ω) q) η) - (fq P h (stK K₁ J k) (Y ω k) w q η - T2 (fq P h (stK K₁ J k) (Y ω k) w q) η)) - ((P.Fh (h + 1)).mS (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w η) w q - P.eL h (P.cS h (stK K₁ J k) (Y ω k) w η) q) -
        RG P h (stK K₁ J k) (Y ω k) w q η := by
  have hlive : q ∉ HO (stK K₁ J k) h := Z.T.live (by unfold Nx at hq; omega) k
  have hqR : q ∉ RR (stK K₁ J k) (h + 1) := fun h1 => hlive (GeP.RR_sub _ h h1)
  have hn : nearQ P h (stK K₁ J k) q := ⟨hqR, q, hlive, by rw [MiP.dT_self]; exact Nat.zero_le _⟩
  unfold Rq RW RM RPar.RH
  rw [RT_zero hlive, if_neg hqR, if_neg hqR, if_pos hn]
  have e : fq P h (stK K₁ J k) (Y ω k) w q η = P.eL h (P.cS h (stK K₁ J k) (Y ω k) w η) q := rfl
  rw [e]; ring

/-- the numbers of the end. -/
structure Fn (P : RPar g) (A : RBase) (B : Cs) (K cR ρ cb Cq lm : ℝ) (h : ℕ) : Prop where
  γ1 : 7 / 10 * A.γ ≤ 1
  γ2 : 69 / 100 * A.γ ≤ B.gM / 2
  l0 : 0 < lm
  f0 : tL P ρ h ≤ 1
  f1 : tL P ρ h ≤ lm
  f2 : dW P A B cR cb Cq h * Real.exp (A.γ / 200 * P.Rb A K h) ≤ 1 / 10
  f3 : dE P B cR cb Cq h * Real.exp (A.γ / 200 * P.Rb A K h) ≤ 1 / 10
  f4 : 10 * Real.exp (P.LL (h + 1) / 2) * (54 * (1 * (5 * P.PP h)) / cl0 P A cR h) ≤ lm
  f5 : 2 * (P.PP h * ShQ.tn P B h) * Real.exp (A.γ / 200 * P.Rb A K h) ≤ 1 / 10 * lm

theorem phi_le {γ R : ℝ} (hγ : 0 ≤ γ) (hR : 0 ≤ R) (x₁ q : Si (side M (h + 1))) : DeP.phi γ R x₁ q ≤ Real.exp (γ / 200 * R) := by
  unfold DeP.phi
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (max_le hR ?_) (by positivity))
  have : (0 : ℝ) ≤ dT q x₁ := Nat.cast_nonneg _
  linarith

variable {hr' : 0 ≤ A.γ / 80}

theorem pow_num {X t lm : ℝ} (hX : 1 ≤ X) (ht : 0 ≤ t) (h : X * t ≤ lm) {n : ℕ} (hn : 1 ≤ n) : X * t ^ n ≤ lm ^ n := by
  calc X * t ^ n ≤ X ^ n * t ^ n := mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hX hn) (by positivity)
    _ = (X * t) ^ n := (mul_pow _ _ _).symm
    _ ≤ lm ^ n := pow_le_pow_left₀ (by positivity) h _

/-- **the rest at a cube near `x₁`** that is not over the regions of `J`. -/
theorem Dt.half (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {lm : ℝ} (E : Fn P A B K cR ρ cb Cq lm h) (hRb : 0 ≤ P.Rb A K h) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (hqW : ∀ c ∈ J, q ∉ ovW (h + 1) c)
    {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => ((P.RH h lam (F (ordO ω)) q η - Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η) (1 / 2 * (lm ^ U.card * Eb P A h q U η / DeP.phi A.γ (P.Rb A K h) x₁ q)) := by
  have T := Z.T
  have G := Z.G
  have hγ0 := G.γ0
  have hP := G.PP0
  have hn : 1 ≤ U.card := hU.card_pos
  have b1 := T.mixW G E.γ1 E.f0 (hr' := hr') hq hU hη hx
  have b2 := Z.WSd (hr' := hr') hq hqW hU hη hx
  have b3 := T.mixE G E.γ2 E.f0 (hr' := hr') hq hU hη hx
  have b4 := Z.mSd (hr' := hr') hq hqW hU hη hx
  have b5 := Z.rgM (hr' := hr') hq hqW hU (η := η) hx
  have hsum := (((b1.sub b2).add b3).sub b4).sub b5
  refine (hsum.congr fun ω => ?_).mono ?_
  · unfold Mix
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S' _ => ?_
    have h1 := Z.five hq (ordO ω) (kapO ω) (cut (cbh M h) S' η)
    have h2 := congrArg (fun r : ℝ => (-1 : ℂ) ^ (U.card - S'.card) * (r : ℂ)) h1
    refine h2.trans ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_add]
    ring
  · set Φ := Real.exp (A.γ / 200 * P.Rb A K h) with hΦ
    have hΦ0 : 0 < Φ := Real.exp_pos _
    have hph1 := phi_le hγ0.le hRb x₁ q
    have hph0 : 0 < DeP.phi A.γ (P.Rb A K h) x₁ q := lt_of_lt_of_le one_pos (DeP.phi_ge hγ0.le x₁ q)
    have hSm := sum_abs_nn (labs (cbh M h) U) η
    have hE : 0 ≤ Eb P A h q U η := by unfold Eb; positivity
    have htL : 0 ≤ tL P ρ h := by have := G.QE.rho; have := OnS.ek_pos P.p h T.al.C.B.e_pos; unfold tL; positivity
    have hcl : 0 < cl0 P A cR h := VeP.cl0_pos Z.D
    set tC := 54 * (1 * (5 * P.PP h)) / cl0 P A cR h with htC
    have htC0 : 0 ≤ tC := by positivity
    set e0 := Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) with he0
    have hl := E.l0
    have hln : 0 < lm ^ U.card := by positivity
    have hexp : Real.exp (-(7 / 10 * A.γ) * (nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|) ≤ Eb P A h q U η := by
      unfold Eb
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
      have : (0 : ℝ) ≤ nq dT q U := Nat.cast_nonneg _
      nlinarith
    have hDW : 0 ≤ dW P A B cR cb Cq h := ((T.DW_NB G q).2 x hx).nonneg
    have hDE : 0 ≤ dE P B cR cb Cq h := ((T.DE_NB G q).2 x hx).nonneg
    have hpw : tL P ρ h ^ U.card ≤ lm ^ U.card := pow_le_pow_left₀ htL E.f1 _
    -- the five bounds
    have c1 : dW P A B cR cb Cq h * tL P ρ h ^ U.card * Φ ≤ 1 / 10 * lm ^ U.card := by
      calc _ = (dW P A B cR cb Cq h * Φ) * tL P ρ h ^ U.card := by ring
        _ ≤ 1 / 10 * lm ^ U.card := mul_le_mul E.f2 hpw (by positivity) (by norm_num)
    have c3 : dE P B cR cb Cq h * tL P ρ h ^ U.card * Φ ≤ 1 / 10 * lm ^ U.card := by
      calc _ = (dE P B cR cb Cq h * Φ) * tL P ρ h ^ U.card := by ring
        _ ≤ 1 / 10 * lm ^ U.card := mul_le_mul E.f3 hpw (by positivity) (by norm_num)
    have hLL := Z.N.LL
    have he0Φ : e0 * Φ = Real.exp (P.LL (h + 1) / 2) := by
      rw [he0, hΦ, ← Real.exp_add]; congr 1; unfold RPar.Rb; field_simp; ring
    have c2 : e0 * tC ^ U.card * Φ ≤ 1 / 10 * lm ^ U.card := by
      have hX : 1 ≤ 10 * Real.exp (P.LL (h + 1) / 2) := by have := Real.one_le_exp (by positivity : 0 ≤ P.LL (h + 1) / 2); linarith
      have h1 := pow_num hX htC0 E.f4 hn
      calc _ = 1 / 10 * (10 * (e0 * Φ) * tC ^ U.card) := by ring
        _ ≤ _ := by rw [he0Φ]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    have c5 : (if U.card = 1 then 2 * (P.PP h * ShQ.tn P B h) else 0) * Φ ≤ 1 / 10 * lm ^ U.card := by
      split_ifs with h1
      · rw [h1, pow_one]; exact E.f5
      · rw [zero_mul]; positivity
    have hT : (dW P A B cR cb Cq h * tL P ρ h ^ U.card + e0 * tC ^ U.card + dE P B cR cb Cq h * tL P ρ h ^ U.card + e0 * tC ^ U.card + (if U.card = 1 then 2 * (P.PP h * ShQ.tn P B h) else 0)) * DeP.phi A.γ (P.Rb A K h) x₁ q ≤ 1 / 2 * lm ^ U.card := by
      by_cases hneg : 0 ≤ dW P A B cR cb Cq h * tL P ρ h ^ U.card + e0 * tC ^ U.card + dE P B cR cb Cq h * tL P ρ h ^ U.card + e0 * tC ^ U.card + (if U.card = 1 then 2 * (P.PP h * ShQ.tn P B h) else 0)
      · refine (mul_le_mul_of_nonneg_left hph1 hneg).trans ?_
        linarith
      · push Not at hneg
        exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hph0.le).trans (by positivity)
    have hfin : dW P A B cR cb Cq h * tL P ρ h ^ U.card * Eb P A h q U η + e0 * tC ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|) + dE P B cR cb Cq h * tL P ρ h ^ U.card * Eb P A h q U η +
        e0 * tC ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|) + (if U.card = 1 then 2 * (P.PP h * ShQ.tn P B h) else 0) * Eb P A h q U η ≤
        (dW P A B cR cb Cq h * tL P ρ h ^ U.card + e0 * tC ^ U.card + dE P B cR cb Cq h * tL P ρ h ^ U.card + e0 * tC ^ U.card + (if U.card = 1 then 2 * (P.PP h * ShQ.tn P B h) else 0)) * Eb P A h q U η := by
      have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ e0 * tC ^ U.card)
      rw [← mul_assoc] at h1
      linarith
    refine hfin.trans ?_
    rw [mul_div_assoc', le_div_iff₀ hph0]
    calc _ = _ * DeP.phi A.γ (P.Rb A K h) x₁ q * Eb P A h q U η := by ring
      _ ≤ 1 / 2 * lm ^ U.card * Eb P A h q U η := mul_le_mul_of_nonneg_right hT hE
      _ = _ := by ring
end

section
open VeP (Mix Eb cbh Rq exK onK reK ex_re stK_ex dat_res inJ sysJ_res bit_one sum_abs_nn nb_emb mem_ovW)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {B : Cs} {K cR Cc ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {S : (↥J → Bool) → Lb (side M h) → ℝ}

theorem exK_ne {c₀ : Str g.p} {b : Bool} {k k' : ↥(J.erase c₀) → Bool} {c : ↥(J.erase c₀)} (hk : ∀ c', c' ≠ c → k c' = k' c') (c' : ↥J) (hc' : c' ≠ ⟨c.1, Finset.mem_of_mem_erase c.2⟩) : exK c₀ b k c' = exK c₀ b k' c' := by
  unfold exK
  split_ifs with e
  · rfl
  · exact hk _ fun e' => hc' (Subtype.ext (show c'.1 = c.1 from congrArg (fun z : ↥(J.erase c₀) => z.1) e'))

/-- the data with a fixed state of one region. -/
theorem Dt.res (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {c₀ : Str g.p} (hc : c₀ ∈ J) (b : Bool) :
    Dt P A B K cR Cc ρ cf cb Cq cq h (onK c₀ b K₁) (J.erase c₀) w s r hr (fun ω k' => Y ω (exK c₀ b k')) x₁ lam F (fun k' => S (exK c₀ b k')) := by
  have D' := dat_res Z.D hc b
  have T := Z.T
  have H := T.al
  refine ⟨⟨H, T.gd, D'.fam, T.hs, D'.adm, fun c hc' => T.hx c (Finset.mem_of_mem_erase hc'), fun z hz => ?_, ⟨T.rf.bd, T.rf.cu, fun ω => T.ref ω _⟩, T.r2⟩, Z.G, Z.N, D', Z.oA, Z.hI, ⟨fun k u => Z.hS.le _ u, fun k k' c hk u hu => Z.hS.loc _ _ ⟨c.1, Finset.mem_of_mem_erase c.2⟩ (exK_ne hk) u hu⟩, fun ω k => ?_, fun k k' c hk u hu ω => ?_⟩
  · -- the regions that are present
    by_contra hd
    push Not at hd
    rw [GeP.RR_image _ H.hh] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rw [GeP.HO_union (VeP.fam_sub D'.fam Finset.subset_union_left) H.hh, Finset.mem_biUnion] at hx
    obtain ⟨c, hcc, hxc⟩ := hx
    have hcase : c = c₀ ∨ c ∈ K₁ := by
      unfold onK at hcc
      split_ifs at hcc
      · exact Finset.mem_insert.1 hcc
      · exact Or.inr hcc
    rcases hcase with rfl | hcK
    · have h6 : bl (n := side M h) x ∈ ovR h c := Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (TyR.ho_ovR c H.hh hxc)).2⟩
      have h7 := TyR.geo1d H.K1 T.gd H.hh.le (q := bl (n := side M h) x₁) (fun h8 => T.hx c hc (mem_ovW.2 (show up M (h + 1) x₁ ∈ _ from (mem_ovW (h := h) (x := bl (n := side M h) x₁)).1 h8))) (x := bl (n := side M h) x) (by rw [MiP.dT_comm]; exact hd.le) h6
      rw [MiP.dT_self] at h7; omega
    · have h1 : bl (n := side M h) x ∈ RR K₁ h := (UnR.mem_HO_iff K₁ H.hh x).1 (VeP.HO_mono (VeP.fam_sub T.hF Finset.subset_union_left) (Finset.singleton_subset_iff.2 hcK) H.hh hxc)
      exact absurd (T.far _ h1) (not_le.2 hd)
  · rw [stK_ex hc]; exact Z.hSe ω _
  · have h1 := Z.hG2 (exK c₀ b k) (exK c₀ b k') ⟨c.1, Finset.mem_of_mem_erase c.2⟩ (exK_ne hk) u hu ω
    simp only [stK_ex hc]; exact h1

variable {hr' : 0 ≤ A.γ / 80}

/-- **the rest at every cube near `x₁`.** -/
theorem Dt.rest (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {lm : ℝ} (E : Fn P A B K cR ρ cb Cq lm h) (hRb : 0 ≤ P.Rb A K h) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q)
    {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => ((P.RH h lam (F (ordO ω)) q η - Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η) (lm ^ U.card * Eb P A h q U η / DeP.phi A.γ (P.Rb A K h) x₁ q) := by
  by_cases hqW : ∀ c ∈ J, q ∉ ovW (h + 1) c
  · have h1 := Z.half (hr' := hr') E hRb hq hqW hU hη hx
    have h2 := h1.nonneg
    exact h1.mono (by linarith)
  · push Not at hqW
    obtain ⟨c₀, hc, hqc⟩ := hqW
    have hqW' : ∀ c ∈ J.erase c₀, q ∉ ovW (h + 1) c := fun c hc' h1 => by
      obtain ⟨hne, hcJ⟩ := Finset.mem_erase.1 hc'
      have h2 := Z.D.fam.2 c (Finset.mem_union_right _ hcJ) c₀ (Finset.mem_union_right _ hc) hne _ (mem_ovW.1 h1) _ (mem_ovW.1 hqc)
      have h3 := MiP.dT_self (up M (h + 1) q)
      omega
    let G : Bool → (sysJ (h + 1) s J (A.γ / 80) hr').Om → ℂ := fun b ω => Mix (cbh M h) U (fun η (ω : (sysJ (h + 1) s (J.erase c₀) (A.γ / 80) hr').Om) => ((P.RH h lam (F (ordO ω)) q η - Rq P h (stK (onK c₀ b K₁) (J.erase c₀) (kapO ω)) (Y (ordO ω) (exK c₀ b (kapO ω))) w q η : ℝ) : ℂ)) η (pairO (ordO ω) (reK c₀ (kapO ω)))
    have hG : ∀ b, (sysJ (h + 1) s J (A.γ / 80) hr').NB x (G b) (1 / 2 * (lm ^ U.card * Eb P A h q U η / DeP.phi A.γ (P.Rb A K h) x₁ q)) := fun b => by
      refine nb_emb (s := sysJ (h + 1) s J (A.γ / 80) hr') (s' := sysJ (h + 1) s (J.erase c₀) (A.γ / 80) hr') (Function.Embedding.sumMap (Function.Embedding.refl s.I) (inJ c₀)) (fun ω => pairO (ordO ω) (reK c₀ (kapO ω))) ?_ (fun T => (sysJ_res c₀ _ _ _ x T).le) ((Z.res hc b).half (hr' := hr') E hRb hq hqW' hU hη hx)
      rintro ω ω' (i | i) hi
      · exact hi
      · exact hi
    have hGe : ∀ ω, G (kapO ω ⟨c₀, hc⟩) ω = Mix (cbh M h) U (fun η ω => ((P.RH h lam (F (ordO ω)) q η - Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η ω := fun ω => by
      refine Finset.sum_congr rfl fun S' _ => ?_
      have e1 : exK c₀ (kapO ω ⟨c₀, hc⟩) (reK c₀ (kapO ω)) = kapO ω := ex_re hc (kapO ω)
      have e2 : stK (onK c₀ (kapO ω ⟨c₀, hc⟩) K₁) (J.erase c₀) (reK c₀ (kapO ω)) = stK K₁ J (kapO ω) := (stK_ex hc _ _).trans (congrArg _ e1)
      have e3 : Y (ordO ω) (exK c₀ (kapO ω ⟨c₀, hc⟩) (reK c₀ (kapO ω))) = Y (ordO ω) (kapO ω) := congrArg _ e1
      exact congrArg (fun r : ℝ => (-1 : ℂ) ^ (U.card - S'.card) * (r : ℂ)) (congrArg₂ (fun σ y => P.RH h lam (F (ordO ω)) q (VeP.cut (cbh M h) S' η) - Rq P h σ y w q (VeP.cut (cbh M h) S' η)) e2 e3)
    have h1 := ((bit_one (s := s) hc Z.D.num.hh hqc hx hr' (fun b => if b = true then 1 else 0) (fun b => by cases b <;> simp)).mul (hG true)).add
      ((bit_one (s := s) hc Z.D.num.hh hqc hx hr' (fun b => if b = true then 0 else 1) (fun b => by cases b <;> simp)).mul (hG false))
    refine (h1.congr fun ω => ?_).mono (le_of_eq (by ring))
    rw [← hGe]
    cases kapO ω ⟨c₀, hc⟩ <;> simp
end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (Cm8 Rf rhoC C7 Nr ang cx cuR pB)
open ShQ (Ba tau6 Ph TA fE Al Cs rads eQ Rz Rcc TT0 adm_fix Fl Cv G1P Bq C2k C2k_nn fmK_split stK_isFam href_all dv2_le' absorb sw_NB sw_NB0 sw_NB1 sw_NB2 eQ_reg reg_wt dc dead_eQ dv2_NB d2 d1 conv2 der_dc)

attribute [local implicit_reducible] side

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

theorem eQ_k1 (H : Al P B g' K cR h) (G1 : G1P P h) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁ ∪ J)) (hY : P.Adm K cR 1 h s K₁ J w Y)
    {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hKp : 0 ≤ K ^ 2 * P.pk (h + 1)) (ω₀ : s.Om) {r : ℝ} (hr : 0 ≤ r) (hrg : 8 * r ≤ B.gM) (hr1 : 2 * r ≤ 1) (u u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) :
    ∀ q ∈ Bq P h u, (regW2 (g := g) (h + 1) J r hr).swi.NB x (fun k => ((dv2 (eQ P h (stK K₁ J fun c => (k c : Bool)) (Y ω₀ fun c => (k c : Bool)) w (S fun c => (k c : Bool)) q) u u' : ℝ) : ℂ)) (12 * C2k B * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := by
  have hgM := H.C.B.hg
  have hC := C2k_nn H
  have hS0 := ToP.Ssh_nonneg (B.gM / 16)
  have hSb : ∀ k u, |S k u| ≤ K ^ 2 * P.pk (h + 1) := fun k u => (hS.le k u).trans (by linarith)
  have hsplit := fun k => fmK_split H (stK_isFam hF k) (hY.A4 ω₀ k) (hSb k) (href_all H hs (adm_fix hY k) ω₀) u u'
  set W := regW2 (g := g) (h + 1) J r hr with hW
  exact fun q hq => by
    have hb : ∀ k : ↥J → Bool, ‖((dv2 (eQ P h (stK K₁ J k) (Y ω₀ k) w (S k) q) u u' : ℝ) : ℂ)‖ ≤ C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := fun k => by
      rw [AdS.nr]; exact dv2_le' H (hY.A4 ω₀ k) (hSb k) (href_all H hs (adm_fix hY k) ω₀) hq u'
    have hab := absorb hgM hrg hr1 (n := side M h) q u u'
    have he1 : 1 ≤ Real.exp (r * ((dT q (cbL u) : ℝ) + 1)) := Real.one_le_exp (by positivity)
    have hdd : 0 ≤ dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u' := by unfold dc; positivity
    have hle1 : dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u' ≤ 2 * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u') := le_trans (by nlinarith) hab
    rcases eQ_reg H G1 hF hY hS q with hd | ⟨c, hc, hd⟩
    · refine (sw_NB2 W hb fun k k' => by rw [hd k k' ω₀]).mono ?_
      have := mul_le_mul_of_nonneg_left hle1 hC
      have h4 : 0 ≤ dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u' := by unfold dc; positivity
      nlinarith [mul_nonneg hC h4]
    · refine (sw_NB1 W hb c fun k k' hk => by rw [hd k k' hk ω₀]).mono ?_
      have h3 : W.wt x {c} ≤ 2 * Real.exp (r * ((dT (prj g.N (h + 1) x) q : ℝ) + 1)) := reg_wt (g := g) hr one_le_two _ H.hh hc x
      rw [hx, MiP.dT_comm] at h3
      calc 3 * W.wt x {c} * (C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) ≤ 3 * (2 * Real.exp (r * ((dT q (cbL u) : ℝ) + 1))) * (C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) := by gcongr
        _ = 6 * C2k B * (Real.exp (r * ((dT q (cbL u) : ℝ) + 1)) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) := by ring
        _ ≤ 6 * C2k B * (2 * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := mul_le_mul_of_nonneg_left hab (by positivity)
        _ = _ := by ring

theorem eQ_w1 (H : Al P B g' K cR h) (G1 : G1P P h) (hc : 0 < cR) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁ ∪ J)) (hY : P.Adm K cR 1 h s K₁ J w Y)
    {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hKp : 0 ≤ K ^ 2 * P.pk (h + 1)) (ω₀ : s.Om) {r : ℝ} (hr : 0 ≤ r) (hrg : 8 * (r + g') ≤ B.gM) (hr1 : 2 * (r + g') ≤ 1) (u u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) :
    ∀ q ∈ Bq P h u, (s.prod (regW (g := g) (h + 1) J r hr).swi).NB x (fun ω => ((dv2 (eQ P h (stK K₁ J fun c => (sndO ω c : Bool)) (Y (fstO ω) fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) q) u u' -
      dv2 (eQ P h (stK K₁ J fun c => (sndO ω c : Bool)) (Y ω₀ fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) q) u u' : ℝ) : ℂ)) (12 * C2k B * (cR / B.cN) * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := by
  have hgM := H.C.B.hg
  have hg' := H.C.hg'
  have hC := C2k_nn H
  have hcN : 0 < B.cN := H.C.hc
  have hS0 := ToP.Ssh_nonneg (B.gM / 16)
  have hSb : ∀ k u, |S k u| ≤ K ^ 2 * P.pk (h + 1) := fun k u => (hS.le k u).trans (by linarith)
  have hsplit := fun k ω => fmK_split H (stK_isFam hF k) (hY.A4 ω k) (hSb k) (href_all H hs (adm_fix hY k) ω) u u'
  set W := regW (g := g) (h + 1) J r hr with hW
  exact fun q hq => by
    obtain ⟨xq, hxq⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) q
    have hdd : 0 ≤ dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u' := by unfold dc; positivity
    set D : ℝ := 2 * C2k B * (cR / B.cN) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') with hD
    have hD0 : 0 ≤ D := by positivity
    have hb : ∀ k : ↥J → Bool, s.NB x (fun ω => ((dv2 (eQ P h (stK K₁ J k) (Y ω k) w (S k) q) u u' - dv2 (eQ P h (stK K₁ J k) (Y ω₀ k) w (S k) q) u u' : ℝ) : ℂ)) (Real.exp (g' * ((dT q (cbL u) : ℝ) + 1)) * D) := fun k => by
      by_cases hu : cbL u ∈ HO (stK K₁ J k) h
      · refine (CoP.nb0 x (by positivity)).congr fun ω => ?_
        rw [(dead_eQ H _ _ w (S k) q hu).2.1 u', (dead_eQ H _ _ w (S k) q hu).2.1 u', sub_self, Complex.ofReal_zero]
      · have h3 := dv2_NB H hc hs (stK_isFam hF k) (adm_fix hY k) (hSb k) ω₀ hu hq u' hxq
        exact AdS.nb_mv (show h + 1 ≤ g.N from H.hh) hg' hs (m := dT q (cbL u)) (by rw [hx, hxq, MiP.dT_comm]) h3
    have hab := absorb hgM hrg hr1 (n := side M h) q u u'
    have he0 : Real.exp (r * ((dT q (cbL u) : ℝ) + 1)) * Real.exp (g' * ((dT q (cbL u) : ℝ) + 1)) = Real.exp ((r + g') * ((dT q (cbL u) : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring
    have he1 : 1 ≤ Real.exp (r * ((dT q (cbL u) : ℝ) + 1)) := Real.one_le_exp (by positivity)
    have hfin : 3 * Real.exp (r * ((dT q (cbL u) : ℝ) + 1)) * (Real.exp (g' * ((dT q (cbL u) : ℝ) + 1)) * D) ≤ 12 * C2k B * (cR / B.cN) * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u') := by
      calc _ = 6 * C2k B * (cR / B.cN) * (Real.exp ((r + g') * ((dT q (cbL u) : ℝ) + 1)) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) := by rw [← he0, hD]; ring
        _ ≤ 6 * C2k B * (cR / B.cN) * (2 * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := mul_le_mul_of_nonneg_left hab (by positivity)
        _ = _ := by ring
    have hX : 0 ≤ Real.exp (g' * ((dT q (cbL u) : ℝ) + 1)) * D := by positivity
    rcases eQ_reg H G1 hF hY hS q with hd | ⟨c, hc', hd⟩
    · refine (sw_NB0 W (Φ := fun k ω => ((dv2 (eQ P h (stK K₁ J k) (Y ω k) w (S k) q) u u' - dv2 (eQ P h (stK K₁ J k) (Y ω₀ k) w (S k) q) u u' : ℝ) : ℂ)) hb fun k k' => funext fun ω => by rw [hd k k' ω, hd k k' ω₀]).mono (le_trans ?_ hfin)
      nlinarith
    · refine (sw_NB W (Φ := fun k ω => ((dv2 (eQ P h (stK K₁ J k) (Y ω k) w (S k) q) u u' - dv2 (eQ P h (stK K₁ J k) (Y ω₀ k) w (S k) q) u u' : ℝ) : ℂ)) hb c fun k k' hk => funext fun ω => by rw [hd k k' hk ω, hd k k' hk ω₀]).mono (le_trans ?_ hfin)
      have h3 : W.wt x {c} ≤ 1 * Real.exp (r * ((dT (prj g.N (h + 1) x) q : ℝ) + 1)) := reg_wt (g := g) hr le_rfl _ H.hh hc' x
      rw [hx, MiP.dT_comm, one_mul] at h3
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hX
end

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {B : Cs} {K cR Cc ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {S : (↥J → Bool) → Lb (side M h) → ℝ}

/-- the size of the difference of the second derivatives. -/
def D2 (P : RPar g) (B : Cs) (cR ρ cb Cq : ℝ) (h : ℕ) : ℝ := 864 * (dE P B cR cb Cq h * P.p.ek h ^ 2) / ρ ^ 2

/-- the function of the hole-free side and of the step. -/
abbrev tG (P : RPar g) (h : ℕ) (F : FF M g.N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) : (Lb (side M h) → ℂ) → ℂ := TG P.p h F lam q
abbrev tA (P : RPar g) (h : ℕ) (F : FF M g.N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) : (Lb (side M h) → ℂ) → ℂ := TA P.p h (P.s h) F lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q

theorem Dt.d2n (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) (q : Si (side M (h + 1))) (u u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    s.NB x (fun ω => (((d2 (tG P h (F ω) lam q) 0 u u').re - (d2 (tA P h (F ω) lam q) 0 u u').re : ℝ) : ℂ)) (D2 P B cR ρ cb Cq h * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) ∧
      s.NB x (fun ω => (((d2 (tG P h (F ω) lam q) 0 u u').re : ℝ) : ℂ)) ((C2k B + D2 P B cR ρ cb Cq h) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) := by
  have T := Z.T
  have H := T.al
  have G := Z.G
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := G.QE.rho
  have hρB := H.Q.rho
  have hgM := H.C.B.hg
  have hgM1 := H.C.B.hg1
  have hR : 0 < 2 * ρ / P.p.ek h := by positivity
  have hz : ∀ (ρ : ℝ), 0 < ρ → ∀ v : Lb (side M h), ‖(0 : Lb (side M h) → ℂ) v‖ ≤ ρ / P.p.ek h / 2 := fun ρ hρ v => by rw [Pi.zero_apply, norm_zero]; positivity
  obtain ⟨g1, g2⟩ := T.DE_NB G q
  have hgL : (0 : ℝ) ≤ B.gM / 2 := by positivity
  have hcc : dE P B cR cb Cq h * P.p.ek h ^ 2 / P.p.ek h ^ 2 = dE P B cR cb Cq h := by field_simp
  have h1 := (der_dc (p := P.p) (gL := B.gM / 2) (hgL := hgL) H.hh H.C.B.e_pos (by linarith) hρ (Φ := fun v ω => tG P h (F ω) lam q v - tA P h (F ω) lam q v) (fun ω => (g1 ω).2.sub (g1 ω).1) (x := x) (C := dE P B cR cb Cq h * P.p.ek h ^ 2)
    (by rw [hcc]; exact g2 x hx) (a := 0) (hz ρ hρ)).2 u u'
  have h2 := fun ω => (ShQ.d_sub Metric.isOpen_ball (g1 ω).2 (g1 ω).1 (Metric.mem_ball_self hR)).2 u u'
  rw [hx] at h1
  have h3 : s.NB x (fun ω => (((d2 (tG P h (F ω) lam q) 0 u u').re - (d2 (tA P h (F ω) lam q) 0 u u').re : ℝ) : ℂ)) (D2 P B cR ρ cb Cq h * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) := by
    refine (TyR.NB_re h1).congr fun ω => ?_
    have := h2 ω
    rw [← Complex.sub_re]
    exact congrArg (fun z : ℂ => ((z.re : ℝ) : ℂ)) this.symm
  refine ⟨h3, ?_⟩
  have hF : AdS.Rf P.p h s F B.cN := ⟨T.Rf.cr, T.Rf.re, MiP.FBd.mono' T.Rf.bd H.cRN⟩
  have h4 := ((ShQ.TT H.C H.Q H.τ1 T.sys9 hF lam (by positivity : (0 : ℝ) ≤ B.gM / 2) H.CE0 H.hE (r := P.rh (h + 1) / 4) (z := q) (q := q) (by rw [MiP.dT_self]; omega)).2 x hx 0 (hz B.ρ hρB)).2.1 u u'
  refine ((h3.add (TyR.NB_re h4)).congr fun ω => ?_).mono (le_of_eq (by unfold C2k; ring))
  rw [← Complex.ofReal_add]
  exact congrArg (fun a : ℝ => (a : ℂ)) (by ring)

/-- the second derivatives of the hole-free energy. -/
theorem Dt.dvH (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) (ω : s.Om) (q : Si (side M (h + 1))) (u u' : Lb (side M h)) : dv2 (P.eH h lam (F ω) q) u u' = (d2 (tG P h (F ω) lam q) 0 u u').re := by
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h Z.T.al.C.B.e_pos
  have hρ := Z.G.QE.rho
  exact (der_re (by positivity) ((Z.T.DE_NB Z.G q).1 ω).2 one_pos fun η _ => eH_TG Z.T.al.hh (Z.T.Rf.re ω) lam q η).2.2 u u'

/-- the second derivatives of the energy of the step near `x₁`. -/
theorem Dt.dvQ (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) (ω : s.Om) (k : ↥J → Bool) {q : Si (side M (h + 1))} (hq : Nx P h x₁ q) (u u' : Lb (side M h)) :
    dv2 (eQ P h (stK K₁ J k) (Y ω k) w (S k) q) u u' = (d2 (tA P h (F ω) lam q) 0 u u').re := by
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h Z.T.al.C.B.e_pos
  have hρ := Z.G.QE.rho
  refine (der_re (by positivity) ((Z.T.DE_NB Z.G q).1 ω).1 Z.T.al.T0 fun η hη => ?_).2.2 u u'
  have h1 := Z.T.eR hq ω k hη
  unfold eQ
  unfold RPar.cS at h1
  rw [← Z.hSe ω k]
  exact h1

/-- the matrix entries as sums over the cubes. -/
theorem Dt.fmS (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) (ω : s.Om) (k : ↥J → Bool) {u : Lb (side M h)} (hu : Nx P h x₁ (cbL u)) (u' : Lb (side M h)) :
    P.fmK h (stK K₁ J k) (Y ω k) w (S k) u u' = ∑ q, if q ∈ Bq P h u then dv2 (eQ P h (stK K₁ J k) (Y ω k) w (S k) q) u u' else 0 := by
  have T := Z.T
  have H := T.al
  have hS : ∀ u, |S k u| ≤ K ^ 2 * P.pk (h + 1) := fun u => (Z.hS.le k u).trans (by have := ShQ.Kp_nn (P := P) (K := K) (h := h); linarith)
  have hlive : cbL u ∉ HO (stK K₁ J k) h := T.live (by unfold Nx at hu; omega) k
  rw [fmK_split H (stK_isFam T.hF k) (T.adm.A4 ω k) hS (href_all H T.sys9 (adm_fix T.adm k) ω) u u', Finset.sum_ite_mem, Finset.univ_inter]
  have hd : ShQ.dD (stK K₁ J k) u u' = 0 := by
    unfold ShQ.dD
    split_ifs with h1 h2
    · subst h2; exact absurd h1 (not_or.2 ⟨hlive, hlive⟩)
    · rfl
    · rfl
  rw [hd, zero_add]
end

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {B : Cs} {K cR Cc ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {S : (↥J → Bool) → Lb (side M h) → ℝ}

/-- the size of one cube in the sums. -/
def YY (P : RPar g) (B : Cs) (cR ρ cb Cq : ℝ) (h : ℕ) : ℝ := 2 * D2 P B cR ρ cb Cq h + (2 * (C2k B + D2 P B cR ρ cb Cq h) + 12 * C2k B) * Real.exp (-(B.gM / 320) * P.rh (h + 1))

theorem D2_nn (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) : 0 ≤ D2 P B cR ρ cb Cq h := by
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from Z.T.al.hh) x₁
  have h1 := ((Z.T.DE_NB Z.G x₁).2 x hx).nonneg
  unfold D2; positivity

/-- the cubes at a small distance of a label. -/
def Nq (P : RPar g) (h : ℕ) (u : Lb (side M h)) (q : Si (side M (h + 1))) : Prop := 20 * dT q (cbL u) ≤ P.rh (h + 1)

/-- the decays, near and far. -/
theorem dc_far (B : Cs) (hg : 0 < B.gM) {u u' : Lb (side M h)} {q : Si (side M (h + 1))} : dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u' ≤ dc (B.gM / 8) (n := side M h) q u * dc (B.gM / 8) (n := side M h) q u' ∧
    (¬ Nq P h u q → dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u' ≤ Real.exp (-(B.gM / 320) * P.rh (h + 1)) * (dc (B.gM / 8) (n := side M h) q u * dc (B.gM / 8) (n := side M h) q u')) := by
  have h0 : (0 : ℝ) ≤ dT q (cbL u) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ dT q (cbL u') := Nat.cast_nonneg _
  refine ⟨?_, fun hq => ?_⟩
  · unfold dc
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  · unfold dc
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    unfold Nq at hq
    push Not at hq
    have h2 : (P.rh (h + 1) : ℝ) ≤ 20 * dT q (cbL u) := by exact_mod_cast hq.le
    nlinarith

theorem Nq_Nx {u : Lb (side M h)} {q : Si (side M (h + 1))} (h1 : (dT (cbL u) x₁ : ℝ) ≤ 6 / 5 * P.rh h) (h2 : 100 * P.rh (h + 1) ≤ 203 * P.rh h) (hq : Nq P h u q) : Nx P h x₁ q := by
  unfold Nq at hq
  unfold Nx
  have h3 : 5 * dT (cbL u) x₁ ≤ 6 * P.rh h := by
    have : (5 : ℝ) * dT (cbL u) x₁ ≤ 6 * P.rh h := by linarith
    exact_mod_cast this
  have h4 := MiP.dT_tri q (cbL u) x₁
  omega

/-- moving from the cube to the label. -/
theorem Dt.mvq (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) {q : Si (side M (h + 1))} {u u' : Lb (side M h)} {x xq : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) (hxq : prj g.N (h + 1) xq = q) {f : s.Om → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hf : s.NB xq f (D * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u'))) : s.NB x f (2 * D * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := by
  have H := Z.T.al
  have h1 := AdS.nb_mv (show h + 1 ≤ g.N from H.hh) H.C.hg' Z.T.sys9 (m := dT q (cbL u)) (by rw [hx, hxq, MiP.dT_comm]) hf
  refine h1.mono ?_
  have h2 := absorb H.C.B.hg Z.N.g1 Z.N.g2 (n := side M h) q u u'
  calc _ = D * (Real.exp (9 / 10 * A.γ * ((dT q (cbL u) : ℝ) + 1)) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) := by ring
    _ ≤ D * (2 * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := mul_le_mul_of_nonneg_left h2 hD
    _ = _ := by ring

theorem nb_sub0 {Q : Type} {S : Sys Q} {x : Q} {f : S.Om → ℂ} {D : ℝ} (h : S.NB x f D) (ω₀ : S.Om) : S.NB x (fun ω => f ω - f ω₀) (2 * D) :=
  (h.sub (Sys.NB.const x (f ω₀))).mono (by have := h.norm_le ω₀; linarith)

variable {hr' : 0 ≤ A.γ / 80}

/-- one cube, as a function of the states. -/
theorem Dt.q_k (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) (G1 : G1P P h) (ω₀ : s.Om) (h80 : 8 * (A.γ / 80) ≤ B.gM) (h81 : 2 * (A.γ / 80) ≤ 1) {u : Lb (side M h)} (hu : (dT (cbL u) x₁ : ℝ) ≤ 6 / 5 * P.rh h) (u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) (q : Si (side M (h + 1))) :
    (regW2 (g := g) (h + 1) J (A.γ / 80) hr').swi.NB x (fun k => ((dv2 (P.eH h lam (F ω₀) q) u u' - (if q ∈ Bq P h u then dv2 (eQ P h (stK K₁ J fun c => (k c : Bool)) (Y ω₀ fun c => (k c : Bool)) w (S fun c => (k c : Bool)) q) u u' else 0) : ℝ) : ℂ))
      (YY P B cR ρ cb Cq h * (dc (B.gM / 8) (n := side M h) q u * dc (B.gM / 8) (n := side M h) q u')) := by
  have T := Z.T
  have H := T.al
  have hgM := H.C.B.hg
  have hC := C2k_nn H
  have hD := D2_nn Z
  have hE := Real.exp_pos (-(B.gM / 320) * (P.rh (h + 1) : ℝ))
  obtain ⟨xq, hxq⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) q
  obtain ⟨m1, m2⟩ := Z.d2n q u u' hxq
  have m1' := Z.mvq hx hxq hD m1
  have m2' := Z.mvq hx hxq (by positivity) m2
  obtain ⟨f1, f2⟩ := dc_far (P := P) B hgM (u := u) (u' := u') (q := q)
  have hd8 : 0 ≤ dc (B.gM / 8) (n := side M h) q u * dc (B.gM / 8) (n := side M h) q u' := by unfold dc; positivity
  by_cases hq : Nq P h u q
  · have hqN := Nq_Nx hu T.r2 hq
    have hqB : q ∈ Bq P h u := Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold Nq at hq; omega⟩
    simp only [if_pos hqB]
    refine (sw_NB2 _ (Φ := fun k => ((dv2 (P.eH h lam (F ω₀) q) u u' - dv2 (eQ P h (stK K₁ J k) (Y ω₀ k) w (S k) q) u u' : ℝ) : ℂ)) (B := 2 * D2 P B cR ρ cb Cq h * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) (fun k => ?_) fun k k' => ?_).mono ?_
    · rw [Z.dvH, Z.dvQ ω₀ k hqN]; exact m1'.norm_le ω₀
    · rw [Z.dvQ ω₀ k hqN, Z.dvQ ω₀ k' hqN]
    · refine (mul_le_mul_of_nonneg_left f1 (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hd8)
      unfold YY
      have : 0 ≤ (2 * (C2k B + D2 P B cR ρ cb Cq h) + 12 * C2k B) * Real.exp (-(B.gM / 320) * P.rh (h + 1)) := by positivity
      linarith
  · have f3 := f2 hq
    have a1 : (regW2 (g := g) (h + 1) J (A.γ / 80) hr').swi.NB x (fun _ => ((dv2 (P.eH h lam (F ω₀) q) u u' : ℝ) : ℂ)) (2 * (C2k B + D2 P B cR ρ cb Cq h) * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) :=
      (Sys.NB.const x _).mono (by rw [Z.dvH]; exact m2'.norm_le ω₀)
    have a2 : (regW2 (g := g) (h + 1) J (A.γ / 80) hr').swi.NB x (fun k => (((if q ∈ Bq P h u then dv2 (eQ P h (stK K₁ J fun c => (k c : Bool)) (Y ω₀ fun c => (k c : Bool)) w (S fun c => (k c : Bool)) q) u u' else 0) : ℝ) : ℂ))
        (12 * C2k B * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := by
      by_cases hqB : q ∈ Bq P h u
      · simp only [if_pos hqB]
        exact eQ_k1 H G1 T.sys9 T.hF T.adm Z.hS ShQ.Kp_nn ω₀ hr' h80 h81 u u' hx q hqB
      · simp only [if_neg hqB, Complex.ofReal_zero]
        exact CoP.nb0 x (by unfold dc; positivity)
    refine ((a1.sub a2).congr fun k => by push_cast; rfl).mono ?_
    rw [← add_mul]
    refine (mul_le_mul_of_nonneg_left f3 (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hd8
    unfold YY; linarith

/-- one cube, as a function of the parameters and the states. -/
theorem Dt.q_w (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) (G1 : G1P P h) (ω₀ : s.Om) (h80 : 8 * (A.γ / 80 + 9 / 10 * A.γ) ≤ B.gM) (h81 : 2 * (A.γ / 80 + 9 / 10 * A.γ) ≤ 1) {u : Lb (side M h)} (hu : (dT (cbL u) x₁ : ℝ) ≤ 6 / 5 * P.rh h) (u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) (q : Si (side M (h + 1))) :
    (s.prod (regW (g := g) (h + 1) J (A.γ / 80) hr').swi).NB x (fun ω => (((dv2 (P.eH h lam (F (fstO ω)) q) u u' - dv2 (P.eH h lam (F ω₀) q) u u') -
        ((if q ∈ Bq P h u then dv2 (eQ P h (stK K₁ J fun c => (sndO ω c : Bool)) (Y (fstO ω) fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) q) u u' else 0) - (if q ∈ Bq P h u then dv2 (eQ P h (stK K₁ J fun c => (sndO ω c : Bool)) (Y ω₀ fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) q) u u' else 0)) : ℝ) : ℂ))
      (2 * YY P B cR ρ cb Cq h * (dc (B.gM / 8) (n := side M h) q u * dc (B.gM / 8) (n := side M h) q u')) := by
  have T := Z.T
  have H := T.al
  have hgM := H.C.B.hg
  have hC := C2k_nn H
  have hD := D2_nn Z
  have hcN : 0 < B.cN := H.C.hc
  have hcR := H.C₀.hc
  have hE := Real.exp_pos (-(B.gM / 320) * (P.rh (h + 1) : ℝ))
  obtain ⟨xq, hxq⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) q
  obtain ⟨m1, m2⟩ := Z.d2n q u u' hxq
  have m1' := Z.mvq hx hxq hD m1
  have m2' := Z.mvq hx hxq (by positivity) m2
  obtain ⟨f1, f2⟩ := dc_far (P := P) B hgM (u := u) (u' := u') (q := q)
  have hd8 : 0 ≤ dc (B.gM / 8) (n := side M h) q u * dc (B.gM / 8) (n := side M h) q u' := by unfold dc; positivity
  by_cases hq : Nq P h u q
  · have hqN := Nq_Nx hu T.r2 hq
    have hqB : q ∈ Bq P h u := Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold Nq at hq; omega⟩
    simp only [if_pos hqB]
    refine ((NeP.fst_NB (s := s) (s' := (regW (g := g) (h + 1) J (A.γ / 80) hr').swi) (nb_sub0 m1' ω₀)).congr fun ω => ?_).mono ?_
    · have e1 := Z.dvQ (fstO ω) (fun c => (sndO ω c : Bool)) hqN u u'
      have e2 := Z.dvQ ω₀ (fun c => (sndO ω c : Bool)) hqN u u'
      rw [Z.dvH, Z.dvH]
      refine (congrArg₂ (fun a b : ℝ => (((d2 (tG P h (F (fstO ω)) lam q) 0 u u').re - (d2 (tG P h (F ω₀) lam q) 0 u u').re - (a - b) : ℝ) : ℂ)) e1 e2).trans ?_
      push_cast; ring
    · have h1 := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ 2 * (2 * D2 P B cR ρ cb Cq h))
      refine le_trans (le_of_eq (by ring)) (h1.trans (mul_le_mul_of_nonneg_right ?_ hd8))
      unfold YY
      have : 0 ≤ (2 * (C2k B + D2 P B cR ρ cb Cq h) + 12 * C2k B) * Real.exp (-(B.gM / 320) * P.rh (h + 1)) := by positivity
      linarith
  · have f3 := f2 hq
    have a1 := (NeP.fst_NB (s := s) (s' := (regW (g := g) (h + 1) J (A.γ / 80) hr').swi) (nb_sub0 m2' ω₀)).congr (G := fun ω => ((dv2 (P.eH h lam (F (fstO ω)) q) u u' - dv2 (P.eH h lam (F ω₀) q) u u' : ℝ) : ℂ)) fun ω => by
      rw [Z.dvH, Z.dvH]; push_cast; rfl
    have a2 : (s.prod (regW (g := g) (h + 1) J (A.γ / 80) hr').swi).NB x (fun ω => (((if q ∈ Bq P h u then dv2 (eQ P h (stK K₁ J fun c => (sndO ω c : Bool)) (Y (fstO ω) fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) q) u u' else 0) -
        (if q ∈ Bq P h u then dv2 (eQ P h (stK K₁ J fun c => (sndO ω c : Bool)) (Y ω₀ fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) q) u u' else 0) : ℝ) : ℂ)) (12 * C2k B * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := by
      have hd4 : 0 ≤ dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u' := by unfold dc; positivity
      by_cases hqB : q ∈ Bq P h u
      · simp only [if_pos hqB]
        refine (eQ_w1 H G1 hcR T.sys9 T.hF T.adm Z.hS ShQ.Kp_nn ω₀ hr' h80 h81 u u' hx q hqB).mono (mul_le_mul_of_nonneg_right ?_ hd4)
        have : cR / B.cN ≤ 1 := by rw [div_le_one hcN]; exact H.cRN
        exact mul_le_of_le_one_right (by positivity) this
      · simp only [if_neg hqB, sub_zero, Complex.ofReal_zero]
        exact CoP.nb0 x (by positivity)
    refine ((a1.sub a2).congr fun k => by push_cast; rfl).mono ?_
    rw [← mul_assoc, ← add_mul]
    refine (mul_le_mul_of_nonneg_left f3 (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hd8
    unfold YY
    nlinarith [mul_nonneg hC hE.le, mul_nonneg hD hE.le]
end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (Cm8 Rf rhoC C7 Nr ang cx cuR pB)
open ShQ (Ba tau6 Ph TA fE Al Cs rads eQ Rz Rcc TT0 adm_fix Fl Cv G1P C2k C2k_nn dc conv2)

attribute [local implicit_reducible] side

/-! # Part J: the numbers -/

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the size of the comparison in units of `cR`. -/
def Xr [LamR] (B : Cs) : ℝ := B.Cc * (B.k.Cm * (9 * B.Cd))
def Xd [LamR] (B : Cs) (Cq cb : ℝ) : ℝ := Cq * (2 + 2000 * Xr B / cb) + 100 * Xr B
def X2 [LamR] (B : Cs) (Cq cb ρ : ℝ) : ℝ := 864 * ((B.CE + 10 ^ 12) * Xd B Cq cb) / ρ ^ 2

/-- all that is asked of the constants. -/
structure Kc [LamR] (A : RBase) (B : Cs) (V : Cv) (Cq cq cf cb ρ K cR lm ε₂ η : ℝ) : Prop where
  q1 : 1 ≤ Cq
  q2 : cq ≤ B.k.c₂
  qm : CmpG A.δ A.Mc B.gM B.k Cq cq
  Cc1 : 1 ≤ B.Cc
  Cd1 : 1 ≤ B.Cd
  CE1 : 1 ≤ B.CE
  cf0 : 0 < cf
  cfB : cf ≤ B.cf
  cfD : cf ≤ A.cD
  cf2 : cf ≤ B.k.c₂
  cb0 : 0 < cb
  cb1 : Cq * cb ≤ cq
  cb2 : Cq * cb ≤ cf
  cb3 : cb ≤ 1
  ρ0 : 0 < ρ
  ρ1 : B.k.Cm * (9 * (2 * (12 * 3 ^ 9 * ρ))) ≤ cb / 3
  cR0 : 0 < cR
  cR1 : B.k.Cm * (9 * (B.Cd * cR)) ≤ cb / 3
  cR2 : B.k.Cm * (9 * (100 * (Xr B * cR))) ≤ cb / 3
  cR3 : 200 * (Xr B * cR) ≤ cb
  cR4 : B.k.Cm * (2 * B.Cd * cR) ≤ cf
  cR5 : cR ≤ 1
  K1 : 1000 ≤ K
  K2 : 1000 ≤ A.γ * K
  l0 : 0 < lm
  e0 : 0 < ε₂
  m1 : 1 * η ≤ cb
  m2 : 1000 * η ≤ 1
  m3 : 12 * K ^ 2 * η ≤ ρ
  m4 : 7776 * K ^ 2 / ρ * η ≤ 1
  m5 : 7776 * K ^ 2 / ρ * η ≤ lm
  m6 : Cq * A.CW * (2 + 2000 * Xr B / cb) * η ≤ 1 / 10
  m7 : (B.CE + 10 ^ 12) * Xd B Cq cb * η ≤ 1 / 10
  m8 : 2700 * VeP.C2k A * (9 / 8 * K ^ 2) / cR * η ≤ lm
  m9 : 9 / 4 * K ^ 2 * (ShQ.C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4)) * η ≤ 1 / 10 * lm
  m10 : (4 * X2 B Cq cb ρ + 14 * ShQ.C2k B) * ToP.Ssh (B.gM / 32) * η ≤ 1
  m11 : (4 * X2 B Cq cb ρ + 14 * ShQ.C2k B) * ToP.Ssh (B.gM / 32) * η ≤ ε₂ / 2

variable [LamR]
variable {P : RPar g} {A : RBase} {B : Cs} {V : Cv} {Cq cq cf cb ρ K cR lm ε₂ η : ℝ} {h : ℕ}

/-- the exponentially small numbers against the factor `phi`. -/
theorem small_e {γ K LL rh a b : ℝ} (hγ : 0 < γ) (hK : 1000 ≤ γ * K) (hL : 0 ≤ LL) (hK0 : 0 ≤ K) (hr : K * LL ≤ rh) (ha : 3 / 200 * γ ≤ a) (hb : b ≤ 4) :
    Real.exp (-a * rh) * Real.exp (b * LL) * Real.exp (γ / 200 * (K * LL + 100 / γ * LL)) ≤ Real.exp (-LL) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : γ / 200 * (K * LL + 100 / γ * LL) = γ * K * LL / 200 + LL / 2 := by field_simp; ring
  have h2 : 3 / 200 * γ * (K * LL) ≤ a * rh := mul_le_mul ha hr (mul_nonneg hK0 hL) (by linarith)
  have h3 : 1000 * LL ≤ γ * K * LL := mul_le_mul_of_nonneg_right hK hL
  have h4 : b * LL ≤ 4 * LL := mul_le_mul_of_nonneg_right hb hL
  rw [h1]
  nlinarith

/-- the powers of `L` that occur. -/
theorem pow_e (hP : P.Good A K cR η) (hη0 : 0 < η) (hη1 : η ≤ 1) (hh : h < g.N) (hL : 1 ≤ P.LL (h + 1)) : P.p.ek h ≤ η ∧ P.pk (h + 1) * P.p.ek h ≤ η ∧ P.pk (h + 1) * Real.exp (-(P.LL (h + 1) / 2)) ≤ η := by
  have hLe := fun m hm => TyR.L_small hη1 hη0 hP (i := h + 1) hh (m := m) hm
  refine ⟨by have := hLe 0 (by norm_num); rw [pow_zero, one_mul] at this; exact this, hLe 8 (by norm_num), ?_⟩
  refine le_trans ?_ (hP.small (h + 1) hh)
  exact mul_le_mul (pow_le_pow_right₀ hL (by norm_num)) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)

/-- the size of `rhoC`. -/
theorem rho_two (Q : Kc A B V Cq cq cf cb ρ K cR lm ε₂ η) (hg : 0 < B.gM) (hg1 : B.gM ≤ 1) (hs : P.rh (h + 1) ≤ 10 * P.s h + 70) : rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) ≤ Xr B * cR ∧ rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) ≤ 10 * Xr B * Real.exp (-(B.gM / 40) * P.rh (h + 1)) := by
  have h1 := Q.Cc1; have h2 := Q.Cd1; have h3 := B.k.Cm_le; have h4 := Q.cR0
  have h5 : 0 ≤ B.Cc * (B.k.Cm * (9 * B.Cd * cR)) := by positivity
  have e : B.Cc * (B.k.Cm * (9 * B.Cd * cR)) = Xr B * cR := by unfold Xr; ring
  have hX : 0 ≤ Xr B := by unfold Xr; positivity
  constructor
  · unfold rhoC
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ (Rcc P h : ℕ) := Nat.cast_nonneg _
                                                                            nlinarith))
  · refine (ShQ.rho_le hg hg1 h5 hs).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [e]
    have := mul_le_of_le_one_right hX Q.cR5
    linarith

theorem tau_le (Q : Kc A B V Cq cq cf cb ρ K cR lm ε₂ η) (hr : rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) ≤ Xr B * cR) : B.k.Cm * (9 * tau6 B.k B.gM B.Cd B.Cc cR ρ (Rcc P h)) ≤ cb := by
  have h1 := Q.ρ1; have h2 := Q.cR1; have h3 := Q.cR2
  have hCm := B.k.Cm_le
  unfold tau6
  have h4 : B.k.Cm * (9 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h))) ≤ B.k.Cm * (9 * (100 * (Xr B * cR))) := by gcongr
  calc _ = B.k.Cm * (9 * (B.Cd * cR)) + B.k.Cm * (9 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h))) + B.k.Cm * (9 * (2 * (12 * 3 ^ 9 * ρ))) := by ring
    _ ≤ cb := by linarith

/-- **the numbers of the comparison.** -/
theorem ng_of (Q : Kc A B V Cq cq cf cb ρ K cR lm ε₂ η) (L : Fl P B V A K cR η h) (hP : P.Good A K cR η) (hη1 : η ≤ 1) (hN : TyR.Num P A K cR 0 h) : Ng P A B K cR ρ cf cb Cq cq h := by
  have H := L.al
  have hγ := L.ok.γ_pos
  have hγ1 := L.ok.γ_le
  rw [L.hgM] at hγ1
  have hg := H.C.B.hg
  have hg1 := H.C.B.hg1
  have hrd := rads H
  obtain ⟨r1, r2⟩ := rho_two (P := P) (h := h) Q hg hg1 hrd.2.2.1
  have hρ0 := AdS.rho_nn H.C₀
  have hτ := tau_le (P := P) (h := h) Q r1
  have hCm := B.k.Cm_le
  have hL1 : 1 ≤ P.LL (h + 1) := by have := L.L1; linarith
  obtain ⟨p1, p2, p3⟩ := pow_e hP L.η0 hη1 H.hh hL1
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hτ0 : 0 ≤ tau6 B.k B.gM B.Cd B.Cc cR ρ (Rcc P h) := by have := Q.Cd1; have := Q.cR0; have := Q.ρ0; unfold tau6; positivity
  have hτ1 : tau6 B.k B.gM B.Cd B.Cc cR ρ (Rcc P h) ≤ 1 := by
    have h1 := Q.cb3
    have h2 : 9 * tau6 B.k B.gM B.Cd B.Cc cR ρ (Rcc P h) ≤ B.k.Cm * (9 * tau6 B.k B.gM B.Cd B.Cc cR ρ (Rcc P h)) := le_mul_of_one_le_left (by positivity) hCm
    linarith
  have hρ1 : 12 * 3 ^ 9 * ρ ≤ 1 / 4 := by
    have h1 := Q.ρ1; have h2 := Q.cb3; have h3 := Q.ρ0
    have h4 : 9 * (2 * (12 * 3 ^ 9 * ρ)) ≤ B.k.Cm * (9 * (2 * (12 * 3 ^ 9 * ρ))) := le_mul_of_one_le_left (by positivity) hCm
    linarith
  have hx : P.p.x₀ * 5 ^ (g.N - (h + 1)) ≤ cb := by
    refine le_trans ?_ ((hP.x_le.trans (by linarith)).trans Q.m1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le
  have hcm : CmpG P.p.δ P.p.Mc B.gM B.k Cq cq := by rw [hP.hδ, hP.hMc]; exact Q.qm
  have hh5 : 200 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) ≤ cb := by have := Q.cR3; linarith
  have hE : ∀ {g' gL gf g₂ : ℝ}, 0 < g₂ → g₂ ≤ gf → gf ≤ B.gM → g' + gL ≤ gf - g₂ → gL ≤ 1 → N7g P.p B.k B.gM B.Cd B.Cc cR ρ g' gL gf g₂ cf cb Cq cq h (Rcc P h) (P.rh (h + 1) / 4) := fun a1 a2 a3 a4 a5 =>
    ⟨H.Q.B, Q.cf2, Q.q1, Q.q2, hcm, Q.cb0, hτ, Q.cb1, Q.cb2, hx, hh5, Q.ρ0, by linarith, a1, a2, a3, a4, a5, H.Q.s1, H.Q.sn⟩
  have hTT : TT0 P K h = 3 * (K ^ 2 * P.pk (h + 1)) := rfl
  have hKp := L.kp
  refine ⟨hE (by positivity) (by linarith) le_rfl (by linarith) (by linarith), hE (by positivity) (by linarith) (by linarith) (by linarith) (by linarith), { H.C₀ with hg' := by positivity, hg2 := by linarith, hg3 := by linarith },
    TyR.Loc_mono H.hE Q.cfB, TyR.Loc_mono (hP.flow (h + 1) H.hh).1 Q.cfD, hτ1, hρ1, L.O3, ?_, hγ, ?_, ?_⟩
  · rw [le_div_iff₀ hek, hTT]
    calc _ = 12 * K ^ 2 * (P.pk (h + 1) * P.p.ek h) := by ring
      _ ≤ 12 * K ^ 2 * η := mul_le_mul_of_nonneg_left p2 (by positivity)
      _ ≤ ρ := Q.m3
  · rw [TyR.PP_eq hN, hTT]; linarith
  · rw [TyR.PP_eq hN]; linarith

theorem nm_of (Q : Kc A B V Cq cq cf cb ρ K cR lm ε₂ η) (L : Fl P B V A K cR η h) {l : ℝ} (S : VeP.Sml P A K cR h l) : Nm P A B K cR ρ cf cb h := by
  have hγ := L.ok.γ_pos
  have hγ1 := L.ok.γ_le
  rw [L.hgM] at hγ1
  have hg1 := L.al.C.B.hg1
  exact ⟨by linarith, by linarith, L.dl1, S.s1, Q.cR4, by have := L.L1; linarith⟩
end

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {B : Cs} {V : Cv} {Cq cq cf cb ρ K cR lm ε₂ η : ℝ} {h : ℕ}

theorem exp_two {t : ℝ} (h : t ≤ 1 / 4) : Real.exp t ≤ 2 := by
  refine (Real.exp_le_exp.2 h).trans ?_
  have h7 := Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  refine h7.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem R_low (rh : ℕ) : (rh : ℝ) / 8 - 1 ≤ ((rh / 4 / 2 : ℕ) : ℝ) := by
  have h1 : rh ≤ 8 * (rh / 4 / 2) + 8 := by omega
  have h2 : (rh : ℝ) ≤ 8 * ((rh / 4 / 2 : ℕ) : ℝ) + 8 := by exact_mod_cast h1
  linarith

set_option maxHeartbeats 1600000 in
/-- **the numbers of the end.** -/
theorem fn_of (Q : Kc A B V Cq cq cf cb ρ K cR lm ε₂ η) (L : Fl P B V A K cR η h) (hP : P.Good A K cR η) (hη1 : η ≤ 1) (hN : TyR.Num P A K cR 0 h) :
    Fn P A B K cR ρ cb Cq lm h ∧ YY P B cR ρ cb Cq h * ToP.Ssh (B.gM / 32) * Real.exp (A.γ / 200 * P.Rb A K h) ≤ 1 ∧ 2 * YY P B cR ρ cb Cq h * ToP.Ssh (B.gM / 32) * Real.exp (A.γ / 200 * P.Rb A K h) ≤ ε₂ := by
  have H := L.al
  have hγ := L.ok.γ_pos
  have hγ1 := L.ok.γ_le
  rw [L.hgM] at hγ1
  have hg := H.C.B.hg
  have hg1 := H.C.B.hg1
  have hCW := L.ok.CW_le
  have hrd := rads H
  obtain ⟨-, r2⟩ := rho_two (P := P) (h := h) Q hg hg1 hrd.2.2.1
  have hρ0 := AdS.rho_nn H.C₀
  have hL := L.L1
  have hL0 : 0 ≤ P.LL (h + 1) := by linarith
  obtain ⟨p1, p2, p3⟩ := pow_e hP L.η0 hη1 H.hh (by linarith)
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hK0 : 0 ≤ K := by have := Q.K1; linarith
  have hcR := Q.cR0
  have hρ := Q.ρ0
  have hcb := Q.cb0
  have hq1 := Q.q1
  have hCE := Q.CE1
  have hlm := Q.l0
  have hη0 := L.η0
  have hXr : 0 ≤ Xr B := by have := Q.Cc1; have := Q.Cd1; have := B.k.Cm_le; unfold Xr; positivity
  have hXd : 0 ≤ Xd B Cq cb := by unfold Xd; positivity
  have hX2 : 0 ≤ X2 B Cq cb ρ := by unfold X2; positivity
  have hC2 : 0 ≤ C2k B := C2k_nn H
  have hC1 : 0 ≤ ShQ.C1k B := ShQ.C1k_nn H
  have hCD := L.CD0
  have hS8 := ToP.Ssh_nonneg (B.gM / 8)
  have hS32 := ToP.Ssh_nonneg (B.gM / 32)
  have hC2A := VeP.C2k_pos A
  have hPP : P.PP h = 9 / 8 * (K ^ 2 * P.pk (h + 1)) := TyR.PP_eq hN
  have hpk : 0 ≤ P.pk (h + 1) := TyR.pk_nn _
  set rh : ℝ := (P.rh (h + 1) : ℝ) with hrh
  have hrh0 : 0 ≤ rh := Nat.cast_nonneg _
  set LL := P.LL (h + 1) with hLL
  set Φ := Real.exp (A.γ / 200 * P.Rb A K h) with hΦ
  have hΦ0 : 0 < Φ := Real.exp_pos _
  have hsm : ∀ a b : ℝ, 3 / 200 * A.γ ≤ a → b ≤ 4 → Real.exp (-a * rh) * Real.exp (b * LL) * Φ ≤ η := fun a b ha hb => by
    refine (small_e hγ Q.K2 hL0 hK0 L.rlo ha hb).trans ?_
    rw [← L.eke]; exact p1
  have hsm0 : ∀ a : ℝ, 3 / 200 * A.γ ≤ a → Real.exp (-a * rh) * Φ ≤ η := fun a ha => by
    have := hsm a 0 ha (by norm_num)
    rwa [zero_mul, Real.exp_zero, mul_one] at this
  have hR := R_low (P.rh (h + 1))
  -- the two differences
  have hE40 : 0 < Real.exp (-(B.gM / 40) * rh) := Real.exp_pos _
  have hE15 : 0 < Real.exp (-(3 / 200 * A.γ) * rh) := Real.exp_pos _
  have hcmp : Real.exp (-(B.gM / 40) * rh) ≤ Real.exp (-(3 / 200 * A.γ) * rh) := Real.exp_le_exp.2 (by nlinarith)
  have hdel : delg B.k B.gM B.Cd B.Cc Cq cb cR (Rcc P h) (P.rh (h + 1) / 4 / 2) ≤ Xd B Cq cb * Real.exp (-(B.gM / 40) * rh) := by
    have h1 : Real.exp (-(B.gM / 4) * ((P.rh (h + 1) / 4 / 2 : ℕ) : ℝ)) ≤ 2 * Real.exp (-(B.gM / 40) * rh) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_two (by linarith : B.gM / 4 ≤ 1 / 4)) hE40.le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h2 : 200 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) / cb ≤ 2000 * Xr B / cb * Real.exp (-(B.gM / 40) * rh) := by
      rw [div_le_iff₀ hcb]
      calc _ ≤ 200 * (10 * Xr B * Real.exp (-(B.gM / 40) * rh)) := mul_le_mul_of_nonneg_left r2 (by norm_num)
        _ = _ := by field_simp; ring
    unfold delg Xd
    calc _ ≤ Cq * (2 * Real.exp (-(B.gM / 40) * rh) + 2000 * Xr B / cb * Real.exp (-(B.gM / 40) * rh)) + 10 * (10 * Xr B * Real.exp (-(B.gM / 40) * rh)) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith)) (mul_le_mul_of_nonneg_left r2 (by norm_num))
      _ = _ := by ring
  have hdW : dW P A B cR cb Cq h ≤ Cq * A.CW * (2 + 2000 * Xr B / cb) * Real.exp (-(3 / 200 * A.γ) * rh) := by
    have h1 : Real.exp (-(3 / 25 * A.γ) * ((P.rh (h + 1) / 4 / 2 : ℕ) : ℝ)) ≤ 2 * Real.exp (-(3 / 200 * A.γ) * rh) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_two (by linarith : 3 / 25 * A.γ ≤ 1 / 4)) hE15.le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h2 : 200 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) / cb ≤ 2000 * Xr B / cb * Real.exp (-(3 / 200 * A.γ) * rh) := by
      rw [div_le_iff₀ hcb]
      calc _ ≤ 200 * (10 * Xr B * Real.exp (-(3 / 200 * A.γ) * rh)) := mul_le_mul_of_nonneg_left (r2.trans (mul_le_mul_of_nonneg_left hcmp (by positivity))) (by norm_num)
        _ = _ := by field_simp; ring
    unfold dW
    calc _ ≤ Cq * A.CW * (2 * Real.exp (-(3 / 200 * A.γ) * rh) + 2000 * Xr B / cb * Real.exp (-(3 / 200 * A.γ) * rh)) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = _ := by ring
  have heki : 1 / P.p.ek h ^ 2 = Real.exp (2 * LL) := by
    rw [L.eke, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]; congr 1; push_cast; ring
  have hdEe : dE P B cR cb Cq h * P.p.ek h ^ 2 ≤ (B.CE + 10 ^ 12) * Xd B Cq cb * Real.exp (-(B.gM / 40) * rh) := by
    unfold dE
    rw [div_mul_cancel₀ _ (by positivity)]
    calc _ ≤ (B.CE + 10 ^ 12) * (Xd B Cq cb * Real.exp (-(B.gM / 40) * rh)) := mul_le_mul_of_nonneg_left hdel (by positivity)
      _ = _ := by ring
  have hdE : dE P B cR cb Cq h ≤ (B.CE + 10 ^ 12) * Xd B Cq cb * (Real.exp (-(B.gM / 40) * rh) * Real.exp (2 * LL)) := by
    have e : dE P B cR cb Cq h = dE P B cR cb Cq h * P.p.ek h ^ 2 * (1 / P.p.ek h ^ 2) := by field_simp
    rw [e, heki, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdEe (Real.exp_pos _).le
  have hg64 : 3 / 200 * A.γ ≤ B.gM / 40 := by linarith
  -- labels
  have htL : tL P ρ h ≤ 7776 * K ^ 2 / ρ * η := by
    unfold tL
    rw [hPP]
    calc _ = 7776 * K ^ 2 / ρ * (P.pk (h + 1) * P.p.ek h) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p2 (by positivity)
  -- the form
  have hD2 : D2 P B cR ρ cb Cq h ≤ X2 B Cq cb ρ * Real.exp (-(B.gM / 40) * rh) := by
    unfold D2 X2
    calc _ ≤ 864 * ((B.CE + 10 ^ 12) * Xd B Cq cb * Real.exp (-(B.gM / 40) * rh)) / ρ ^ 2 := by gcongr
      _ = _ := by ring
  have hE320 : 0 < Real.exp (-(B.gM / 320) * rh) := Real.exp_pos _
  have hE32 : Real.exp (-(B.gM / 320) * rh) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hE43 : Real.exp (-(B.gM / 40) * rh) ≤ Real.exp (-(B.gM / 320) * rh) := Real.exp_le_exp.2 (by nlinarith)
  have hYY : YY P B cR ρ cb Cq h ≤ (4 * X2 B Cq cb ρ + 14 * C2k B) * Real.exp (-(B.gM / 320) * rh) := by
    have h1 : D2 P B cR ρ cb Cq h ≤ X2 B Cq cb ρ * Real.exp (-(B.gM / 320) * rh) := hD2.trans (mul_le_mul_of_nonneg_left hE43 hX2)
    have h2 : D2 P B cR ρ cb Cq h ≤ X2 B Cq cb ρ := h1.trans (mul_le_of_le_one_right hX2 hE32)
    unfold YY
    have h3 : (2 * (C2k B + D2 P B cR ρ cb Cq h) + 12 * C2k B) * Real.exp (-(B.gM / 320) * rh) ≤ (2 * (C2k B + X2 B Cq cb ρ) + 12 * C2k B) * Real.exp (-(B.gM / 320) * rh) := by gcongr
    linarith
  have hYf : YY P B cR ρ cb Cq h * ToP.Ssh (B.gM / 32) * Φ ≤ (4 * X2 B Cq cb ρ + 14 * C2k B) * ToP.Ssh (B.gM / 32) * η := by
    calc _ ≤ (4 * X2 B Cq cb ρ + 14 * C2k B) * Real.exp (-(B.gM / 320) * rh) * ToP.Ssh (B.gM / 32) * Φ := by gcongr
      _ = (4 * X2 B Cq cb ρ + 14 * C2k B) * ToP.Ssh (B.gM / 32) * (Real.exp (-(B.gM / 320) * rh) * Φ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsm0 _ (by linarith)) (by positivity)
  refine ⟨⟨by linarith, by linarith, hlm, htL.trans Q.m4, htL.trans Q.m5, ?_, ?_, ?_, ?_⟩, hYf.trans Q.m10, ?_⟩
  · calc _ ≤ Cq * A.CW * (2 + 2000 * Xr B / cb) * Real.exp (-(3 / 200 * A.γ) * rh) * Φ := mul_le_mul_of_nonneg_right hdW hΦ0.le
      _ = Cq * A.CW * (2 + 2000 * Xr B / cb) * (Real.exp (-(3 / 200 * A.γ) * rh) * Φ) := by ring
      _ ≤ Cq * A.CW * (2 + 2000 * Xr B / cb) * η := mul_le_mul_of_nonneg_left (hsm0 _ le_rfl) (by positivity)
      _ ≤ _ := Q.m6
  · calc _ ≤ (B.CE + 10 ^ 12) * Xd B Cq cb * (Real.exp (-(B.gM / 40) * rh) * Real.exp (2 * LL)) * Φ := mul_le_mul_of_nonneg_right hdE hΦ0.le
      _ = (B.CE + 10 ^ 12) * Xd B Cq cb * (Real.exp (-(B.gM / 40) * rh) * Real.exp (2 * LL) * Φ) := by ring
      _ ≤ (B.CE + 10 ^ 12) * Xd B Cq cb * η := mul_le_mul_of_nonneg_left (hsm _ 2 hg64 (by norm_num)) (by positivity)
      _ ≤ _ := Q.m7
  · have e1 : Real.exp (LL / 2) * P.p.ek h = Real.exp (-(LL / 2)) := by rw [L.eke, ← Real.exp_add]; congr 1; ring
    unfold VeP.cl0
    rw [hPP]
    calc _ = 2700 * VeP.C2k A * (9 / 8 * K ^ 2) / cR * (P.pk (h + 1) * (Real.exp (LL / 2) * P.p.ek h)) := by field_simp; ring
      _ ≤ 2700 * VeP.C2k A * (9 / 8 * K ^ 2) / cR * η := by rw [e1]; exact mul_le_mul_of_nonneg_left p3 (by positivity)
      _ ≤ _ := Q.m8
  · have hek1 : 1 / P.p.ek h = Real.exp LL := by rw [L.eke, one_div, ← Real.exp_neg, neg_neg]
    have htn : ShQ.tn P B h ≤ ShQ.C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4) * (Real.exp (-(B.gM / 40) * rh) * Real.exp LL) := by
      have h1 : 2 * ShQ.DL P B h + 4 * Real.exp (-(B.gM / 32) * rh) ≤ (2 * V.CD + 4) * Real.exp (-(B.gM / 40) * rh) := by
        have h2 : Real.exp (-(B.gM / 32) * rh) ≤ Real.exp (-(B.gM / 40) * rh) := Real.exp_le_exp.2 (by nlinarith)
        have := L.dlt
        linarith
      unfold ShQ.tn
      calc _ = ShQ.C1k B * ToP.Ssh (B.gM / 8) * (1 / P.p.ek h) * (2 * ShQ.DL P B h + 4 * Real.exp (-(B.gM / 32) * rh)) := by ring
        _ ≤ ShQ.C1k B * ToP.Ssh (B.gM / 8) * (1 / P.p.ek h) * ((2 * V.CD + 4) * Real.exp (-(B.gM / 40) * rh)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by rw [hek1]; ring
    have hpe : P.pk (h + 1) ≤ Real.exp LL := by
      have h1 : P.pk (h + 1) * Real.exp (-LL) ≤ 1 := by rw [← L.eke]; exact p2.trans hη1
      rw [Real.exp_neg] at h1
      have h2 := Real.exp_pos LL
      rwa [mul_inv_le_iff₀ h2, one_mul] at h1
    rw [hPP]
    have hX : 0 ≤ ShQ.C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4) := by positivity
    calc _ = 9 / 4 * K ^ 2 * (P.pk (h + 1) * ShQ.tn P B h) * Φ := by ring
      _ ≤ 9 / 4 * K ^ 2 * (Real.exp LL * (ShQ.C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4) * (Real.exp (-(B.gM / 40) * rh) * Real.exp LL))) * Φ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hΦ0.le
          exact (mul_le_mul_of_nonneg_left htn hpk).trans (mul_le_mul_of_nonneg_right hpe (by positivity))
      _ = 9 / 4 * K ^ 2 * (ShQ.C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4)) * (Real.exp (-(B.gM / 40) * rh) * (Real.exp LL * Real.exp LL) * Φ) := by ring
      _ ≤ 9 / 4 * K ^ 2 * (ShQ.C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4)) * η := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_add, ← two_mul]; exact hsm _ 2 hg64 (by norm_num)
      _ ≤ _ := Q.m9
  · have := hYf.trans Q.m11
    calc _ = 2 * (YY P B cR ρ cb Cq h * ToP.Ssh (B.gM / 32) * Φ) := by ring
      _ ≤ _ := by linarith
end

end
end NcP
end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace NcP

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (Cm8 Rf rhoC C7 Nr ang cx cuR pB)
open ShQ (Ba tau6 Ph TA fE Al Cs rads eQ Rz Rcc TT0 adm_fix Fl Cv G1P C2k C2k_nn dc conv2)

attribute [local implicit_reducible] side

/-! # Part K: the end -/

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {B : Cs} {K cR Cc ρ cf cb Cq cq : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {x₁ : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {S : (↥J → Bool) → Lb (side M h) → ℝ}

theorem YY_nn (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) : 0 ≤ YY P B cR ρ cb Cq h := by
  have h1 := D2_nn Z
  have h2 := C2k_nn Z.T.al
  unfold YY; positivity

theorem sum_dc (hg : 0 < B.gM) {Yv : ℝ} (hY : 0 ≤ Yv) (u u' : Lb (side M h)) : ∑ q : Si (side M (h + 1)), Yv * (dc (B.gM / 8) (n := side M h) q u * dc (B.gM / 8) (n := side M h) q u') ≤ Yv * ToP.Ssh (B.gM / 32) * Real.exp (-(B.gM / 32) * (dT (cbL u) (cbL u') : ℝ)) := by
  rw [← Finset.mul_sum, mul_assoc]
  have h4 := conv2 (n := side M h) (gL := B.gM / 8) (by positivity) u u'
  rw [show B.gM / 8 / 4 = B.gM / 32 by ring] at h4
  exact mul_le_mul_of_nonneg_left h4 hY

/-- from the factor `phi` to its bound. -/
theorem over_phi {γ R X ε : ℝ} (hγ : 0 ≤ γ) (hR : 0 ≤ R) (hX : 0 ≤ X) (h1 : X * Real.exp (γ / 200 * R) ≤ ε) (x₁ q : Si (side M (h + 1))) {E E' : ℝ} (hE : 0 ≤ E) (hEE : E ≤ E') : X * E ≤ ε * E' / DeP.phi γ R x₁ q := by
  have hph : 0 < DeP.phi γ R x₁ q := lt_of_lt_of_le one_pos (DeP.phi_ge hγ x₁ q)
  have h2 := phi_le (h := h) hγ hR x₁ q
  have hε : 0 ≤ ε := le_trans (by positivity) h1
  rw [le_div_iff₀ hph]
  calc _ = X * DeP.phi γ R x₁ q * E := by ring
    _ ≤ ε * E' := mul_le_mul ((mul_le_mul_of_nonneg_left h2 hX).trans h1) hEE hE hε

theorem Nx_of {u : Si (side M (h + 1))} (h1 : (dT u x₁ : ℝ) ≤ 6 / 5 * P.rh h) : Nx P h x₁ u := by
  unfold Nx
  have h3 : 5 * dT u x₁ ≤ 6 * P.rh h := by
    have : (5 : ℝ) * dT u x₁ ≤ 6 * P.rh h := by linarith
    exact_mod_cast this
  omega

variable {hr' : 0 ≤ A.γ / 80}

/-- **the form as a function of the states.** -/
theorem Dt.form1 (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) (G1 : G1P P h) (hRb : 0 ≤ P.Rb A K h) (hRb2 : P.Rb A K h ≤ 6 / 5 * P.rh h) (hY : YY P B cR ρ cb Cq h * ToP.Ssh (B.gM / 32) * Real.exp (A.γ / 200 * P.Rb A K h) ≤ 1) (ω₀ : s.Om)
    {u : Lb (side M h)} (hu : (dT (cbL u) x₁ : ℝ) < P.Rb A K h) (u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) :
    (regW2 (g := g) (h + 1) J (A.γ / 80) hr').swi.NB x (fun k => ((P.MH h lam (F ω₀) u u' - P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ)) (1 * Real.exp (-(B.gM / 32) * (dT (cbL u) (cbL u') : ℝ)) / DeP.phi A.γ (P.Rb A K h) x₁ (cbL u)) := by
  have hγ := Z.G.γ0
  have hg := Z.T.al.C.B.hg
  have hg1 := Z.N.g1
  have hg2 := Z.N.g2
  have hu1 : (dT (cbL u) x₁ : ℝ) ≤ 6 / 5 * P.rh h := hu.le.trans hRb2
  have hYn := YY_nn Z
  have hS := ToP.Ssh_nonneg (B.gM / 32)
  have h1 := Sys.NB.sum (s := (regW2 (g := g) (h + 1) J (A.γ / 80) hr').swi) (q := x) univ fun q _ => Z.q_k (hr' := hr') G1 ω₀ (by linarith) (by linarith) hu1 u' hx q
  refine (h1.congr fun k => ?_).mono ((sum_dc hg hYn u u').trans (over_phi hγ.le hRb (by positivity) hY x₁ (cbL u) (Real.exp_pos _).le le_rfl))
  have h2 := Z.fmS ω₀ (fun c => (k c : Bool)) (Nx_of hu1) u'
  refine (congrArg (fun a : ℝ => ((P.MH h lam (F ω₀) u u' - a : ℝ) : ℂ)) h2).trans ?_
  show (((∑ q, dv2 (P.eH h lam (F ω₀) q) u u') - _ : ℝ) : ℂ) = _
  rw [← Finset.sum_sub_distrib, Complex.ofReal_sum]

/-- **the form as a function of the parameters.** -/
theorem Dt.form2 (Z : Dt P A B K cR Cc ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F S) (G1 : G1P P h) (hRb : 0 ≤ P.Rb A K h) (hRb2 : P.Rb A K h ≤ 6 / 5 * P.rh h) {ε : ℝ} (hY : 2 * YY P B cR ρ cb Cq h * ToP.Ssh (B.gM / 32) * Real.exp (A.γ / 200 * P.Rb A K h) ≤ ε) (h64 : 64 * A.γ ≤ B.gM) (ω₀ : s.Om)
    {u : Lb (side M h)} (hu : (dT (cbL u) x₁ : ℝ) < P.Rb A K h) (u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => (((P.MH h lam (F (ordO ω)) u u' - P.MH h lam (F ω₀) u u') - (P.fmK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (S (kapO ω)) u u' - P.fmK h (stK K₁ J (kapO ω)) (Y ω₀ (kapO ω)) w (S (kapO ω)) u u') : ℝ) : ℂ))
      (ε * Real.exp (-(6 / 5 * A.γ) * (dT (cbL u) (cbL u') : ℝ)) / DeP.phi A.γ (P.Rb A K h) x₁ (cbL u)) := by
  have hγ := Z.G.γ0
  have hg := Z.T.al.C.B.hg
  have hgg := Z.T.al.C.B.hg1
  have hu1 : (dT (cbL u) x₁ : ℝ) ≤ 6 / 5 * P.rh h := hu.le.trans hRb2
  have hYn := YY_nn Z
  have hS := ToP.Ssh_nonneg (B.gM / 32)
  have hd : (0 : ℝ) ≤ dT (cbL u) (cbL u') := Nat.cast_nonneg _
  have h1 := Sys.NB.sum (s := s.prod (regW (g := g) (h + 1) J (A.γ / 80) hr').swi) (q := x) univ fun q _ => Z.q_w (hr' := hr') G1 ω₀ (by linarith) (by linarith) hu1 u' hx q
  refine (h1.congr fun ω => ?_).mono ((sum_dc hg (by positivity) u u').trans (over_phi hγ.le hRb (by positivity) hY x₁ (cbL u) (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith))))
  have h2 := Z.fmS (fstO ω) (fun c => (sndO ω c : Bool)) (Nx_of hu1) u'
  have h3 := Z.fmS ω₀ (fun c => (sndO ω c : Bool)) (Nx_of hu1) u'
  refine (congrArg₂ (fun a b : ℝ => ((P.MH h lam (F (fstO ω)) u u' - P.MH h lam (F ω₀) u u' - (a - b) : ℝ) : ℂ)) h2 h3).trans ?_
  show ((((∑ q, dv2 (P.eH h lam (F (fstO ω)) q) u u') - (∑ q, dv2 (P.eH h lam (F ω₀) q) u u')) - (_ - _) : ℝ) : ℂ) = _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
end

/-- the conditions on the last small number. -/
def cnd [LamR] (A : RBase) (B : Cs) (V : Cv) (Cq cb ρ K cR lm ε₂ : ℝ) : List (ℝ × ℝ) :=
  [(1, cb), (1000, 1), (12 * K ^ 2, ρ), (7776 * K ^ 2 / ρ, 1), (7776 * K ^ 2 / ρ, lm), (Cq * A.CW * (2 + 2000 * Xr B / cb), 1 / 10), ((B.CE + 10 ^ 12) * Xd B Cq cb, 1 / 10), (2700 * VeP.C2k A * (9 / 8 * K ^ 2) / cR, lm),
    (9 / 4 * K ^ 2 * (ShQ.C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4)) + 1, 1 / 10 * lm), ((4 * X2 B Cq cb ρ + 14 * ShQ.C2k B) * ToP.Ssh (B.gM / 32) + 1, 1), ((4 * X2 B Cq cb ρ + 14 * ShQ.C2k B) * ToP.Ssh (B.gM / 32) + 1, ε₂ / 2)]

end

end NcP

open NcP in
set_option maxHeartbeats 1600000 in
/-- **near `x₁` the form and the rest of the step with regions agree with those of the hole-free side.** -/
theorem nearCmp [LamR] : NearCmp := by
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨B, V, m, τ₁, ρv, eB1, eB2, C⟩ := ShQ.cls δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨Cq, cq, hq1, hq0, hq2, hqm⟩ := cmpG h1 h2 h3 h4 h5
  obtain ⟨_, _, _, -, -, -, -, γ₁, hγ₁, HY⟩ := VeP.hyps regLaw shiftBd gradBd δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  refine ⟨1, 1, gM / 32, one_pos, le_rfl, le_rfl, by positivity, γ₁, hγ₁, fun A hA e1 e2 e3 e4 e5 lm ε₂ hlm hε₂ => ?_⟩
  obtain ⟨_, K₁', -, c2, HYa⟩ := HY A hA e1 e2 e3 e4 e5 lm ε₂ hlm hε₂
  obtain ⟨K₂, d1, FL⟩ := ShQ.fls C A hA e1 e2 (e3.trans eB2.symm) (e4.trans eB1.symm)
  subst eB1 eB2 e1 e2
  have hγ := hA.γ_pos
  have hγ64 := hA.γ_le
  rw [e3] at hγ64
  have hCm := B.k.Cm_le
  have hCd := C.Cd1
  have hCc := C.Cc1
  have hCE := C.CE1
  have hk2 : B.k.c₂ ≤ 1 := B.k.c₂_le.trans B.k.c₀_le
  have hk20 := B.k.c₂_pos
  have hXr : 0 < Xr B := by unfold Xr; positivity
  -- the constants of the comparison
  set cf : ℝ := min B.cf A.cD with hcf
  have hcf0 : 0 < cf := lt_min C.cf0 hA.cD_pos
  set cb : ℝ := min cq cf / Cq with hcb
  have hcb0 : 0 < cb := div_pos (lt_min hq0 hcf0) (by linarith)
  have hcbC : Cq * cb = min cq cf := by rw [hcb]; field_simp
  have hcbq : Cq * cb ≤ cq := hcbC.le.trans (min_le_left _ _)
  have hcbf : Cq * cb ≤ cf := hcbC.le.trans (min_le_right _ _)
  have hcb1 : cb ≤ 1 := by have : cb ≤ Cq * cb := le_mul_of_one_le_left hcb0.le hq1
                           linarith
  set ρ : ℝ := cb / (3 * B.k.Cm * (9 * (2 * (12 * 3 ^ 9)))) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : B.k.Cm * (9 * (2 * (12 * 3 ^ 9 * ρ))) ≤ cb / 3 := by rw [hρ]; refine le_of_eq ?_; field_simp
  have hgi : 0 < 1000 / A.γ := by positivity
  have hgi3 : 0 < 300 / A.γ := by positivity
  refine ⟨1, max (max K₁' K₂) (1000 + 1000 / A.γ), le_rfl, c2.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K hK => ?_⟩
  have hK2 := (le_max_right _ _).trans hK
  have hK1000 : 1000 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hKγ : 1000 ≤ A.γ * K := by
    have h1 : 1000 / A.γ ≤ K := by linarith
    rw [div_le_iff₀ hγ] at h1; linarith
  obtain ⟨cR₁, k3, HYb⟩ := HYa K (((le_max_left _ _).trans (le_max_left _ _)).trans hK)
  obtain ⟨cR₂, l3, FLb⟩ := FL K (((le_max_right _ _).trans (le_max_left _ _)).trans hK)
  set c₃ : ℝ := min (min (cb / 3 / (B.k.Cm * (9 * B.Cd))) (cb / 3 / (B.k.Cm * (9 * (100 * Xr B))))) (min (min (cb / (200 * Xr B)) (cf / (B.k.Cm * (2 * B.Cd)))) (min 1 (B.k.c₂ / K))) with hc₃
  have hc₃0 : 0 < c₃ := lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos (by positivity)))
  refine ⟨min (min cR₁ cR₂) c₃, lt_min (lt_min k3 l3) hc₃0, fun cR hcR hcR' => ?_⟩
  have hc3 : cR ≤ c₃ := hcR'.trans (min_le_right _ _)
  have r1 : B.k.Cm * (9 * (B.Cd * cR)) ≤ cb / 3 := by
    have := hc3.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have r2 : B.k.Cm * (9 * (100 * (Xr B * cR))) ≤ cb / 3 := by
    have := hc3.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have r3 : 200 * (Xr B * cR) ≤ cb := by
    have := hc3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have r4 : B.k.Cm * (2 * B.Cd * cR) ≤ cf := by
    have := hc3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have r5 : cR ≤ 1 := hc3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r6 : K * cR ≤ A.k.c₂ := by
    have := hc3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ hK0] at this; rw [e4]; linarith
  obtain ⟨η₁, k4, HYc⟩ := HYb cR hcR (hcR'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hC2A := VeP.C2k_pos A
  have hCW := hA.CW_le
  have hAk2 := A.k.c₂_pos
  have hC1 : 0 ≤ ShQ.C1k B := by have := C.ρ0; unfold ShQ.C1k ShQ.cD1; positivity
  have hC2 : 0 ≤ ShQ.C2k B := by have := C.ρ0; unfold ShQ.C2k ShQ.cD2; positivity
  have hCD : 0 ≤ V.CD := by rw [C.CDe]; have := C.Cp1; have := C.cb0; have := C.cN0; positivity
  have hS8 := ToP.Ssh_nonneg (B.gM / 8)
  have hS32 := ToP.Ssh_nonneg (B.gM / 32)
  have hXd : 0 < Xd B Cq cb := by unfold Xd; positivity
  have hX2 : 0 ≤ X2 B Cq cb ρ := by unfold X2; positivity
  obtain ⟨η₂, n0, n1, nc⟩ := VeP.small_ex (cnd A B V Cq cb ρ K cR lm ε₂ ++ VeP.conds A K cR 1) (by
    simp only [cnd, VeP.conds, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨one_pos, hcb0⟩, ⟨by norm_num, one_pos⟩, ⟨by positivity, hρ0⟩, ⟨by positivity, one_pos⟩, ⟨by positivity, hlm⟩, ⟨by positivity, by norm_num⟩, ⟨by positivity, by norm_num⟩, ⟨by positivity, hlm⟩, ⟨by positivity, by positivity⟩, ⟨by positivity, one_pos⟩, ⟨by positivity, by positivity⟩,
      ⟨by positivity, hcR⟩, ⟨by positivity, one_pos⟩, ⟨by positivity, one_pos⟩, ⟨by positivity, by positivity⟩, ⟨by positivity, one_pos⟩, ⟨by positivity, one_pos⟩, ⟨by positivity, one_pos⟩, ⟨one_pos, hAk2⟩⟩)
  obtain ⟨η₀, f0, f1, FLc⟩ := FLb cR hcR (hcR'.trans ((min_le_left _ _).trans (min_le_right _ _))) (min η₁ η₂) (lt_min k4 n0)
  have hη1 : η₀ ≤ η₁ := f1.trans (min_le_left _ _)
  have hη2 : η₀ ≤ η₂ := f1.trans (min_le_right _ _)
  have hη : η₀ ≤ 1 := hη2.trans n1
  have hcnd : ∀ p ∈ cnd A B V Cq cb ρ K cR lm ε₂ ++ VeP.conds A K cR 1, 0 ≤ p.1 → p.1 * η₀ ≤ p.2 := fun p hp h0 => (mul_le_mul_of_nonneg_left hη2 h0).trans (nc p hp)
  have Q : Kc A B V Cq cq cf cb ρ K cR lm ε₂ η₀ := by
    have hh := fun p hp => hcnd p (List.mem_append_left _ hp)
    simp only [cnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hh
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hh
    have m9' := m9 (by positivity)
    have m10' := m10 (by positivity)
    have m11' := m11 (by positivity)
    rw [add_mul, one_mul] at m9' m10' m11'
    exact ⟨hq1, hq2, hqm, hCc, hCd, hCE, hcf0, min_le_left _ _, min_le_right _ _, (min_le_left _ _).trans C.cf2, hcb0, hcbq, hcbf, hcb1, hρ0, hρ1, hcR, r1, r2, r3, r4, r5, hK1000, hKγ, hlm, hε₂,
      m1 zero_le_one, m2 (by norm_num), m3 (by positivity), m4 (by positivity), m5 (by positivity), m6 (by positivity), m7 (by positivity), m8 (by positivity), by linarith, by linarith, by linarith⟩
  refine ⟨η₀, f0, fun M κ _ g P hP => ?_⟩
  obtain ⟨hAd, hReg, -, hSh, hGr⟩ := HYc M κ g P (TyR.Good_mono f0 hη1 hP)
  have hP1 : P.Good A K cR 1 := TyR.Good_mono f0 hη hP
  intro h hh hI K₁ J w s r hr Y hF hdis hs hY x₁ hx₁ hfar lam F hRf ω₀ hr'
  have L := FLc M κ g P hP h hh
  obtain ⟨hNum, hSml⟩ := VeP.sml_of hA (max_le (by linarith) (by rw [div_le_iff₀ hγ]; linarith)) hcR r6 one_pos le_rfl f0 hη (fun p hp => (mul_le_mul_of_nonneg_left hη2 (by
    simp only [VeP.conds, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> positivity)).trans (nc p (List.mem_append_right _ hp))) hP hh
  have D : VeP.Dat P A K cR 0 h K₁ J w s r hr Y := ⟨hNum, hcR, hγ, hA.γ_le.trans hA.gM_le, hAd, hReg, hF, hdis, hs, hY⟩
  have hgM1 := C.hgM1
  have hγ1 : A.γ ≤ 1 := by linarith
  have hr1 := (DeP.rad_num hγ hγ1 hK1000 (by linarith) hP1 hh L.L1).1
  have hr2 : 100 * P.rh (h + 1) ≤ 203 * P.rh h := by
    have h1 := L.rup
    have h2 : (100 : ℝ) * P.rh (h + 1) ≤ 203 * P.rh h := by
      have h3 : 0 ≤ K * P.LL (h + 1) := mul_nonneg hK0.le (by have := L.L1; linarith)
      linarith
    exact_mod_cast h2
  have hRb0 : 0 ≤ P.Rb A K h := by have := L.L1; unfold RPar.Rb; positivity
  have hRb1 := DeP.Rb_num hγ hγ1 hK1000 hKγ hP1 hh L.L1
  obtain ⟨hSe, hS, -⟩ := hSh h hh K₁ J w s r hr Y hF hdis hs hY ω₀
  obtain ⟨-, hG2⟩ := hGr h hh K₁ J w s r hr Y hF hdis hs hY ω₀
  have Z : Dt P A B K cR 0 ρ cf cb Cq cq h K₁ J w s r hr Y x₁ lam F (fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) :=
    ⟨⟨L.al, hP1, hF, TyR.sys_fst hs.2, hY, hx₁, hfar, hRf, hr2⟩, ng_of Q L hP hη hNum, nm_of Q L hSml, D, hA, hI, hS, fun ω k => funext fun u => hSe ω k u, hG2⟩
  obtain ⟨E, y1, y2⟩ := fn_of Q L hP hη hNum
  refine ⟨fun u u' hu x hx => ⟨Z.form1 (hr' := hr') L.g1 hRb0 hRb1 y1 ω₀ hu u' hx, Z.form2 (hr' := hr') L.g1 hRb0 hRb1 y2 hγ64 ω₀ hu u' hx⟩, fun q hq U hU η hη x hx => ?_⟩
  exact Z.rest (hr' := hr') E hRb0 (Nx_of (hq.le.trans hRb1)) hU hη hx

end PaperLean

namespace PaperLean

/-- **L8 from the hole-free side alone.** -/
theorem densReg_hol [LamR] (hHo : HolSide) : DensReg := densReg_two formFl shiftBd gradBd hHo nearCmp

end PaperLean

#print axioms PaperLean.densReg_hol
#print axioms PaperLean.nearCmp
