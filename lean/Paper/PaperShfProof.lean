import PaperIndF
import PaperTayRProof
import PaperAdmProof
import PaperStepOneProof
import PaperVacProof
import PaperSwiProof
import PaperToolProof
import PaperCooProof
import PaperGeoProof
import PaperCenProof
import PaperComProof
import PaperElpProof

/-!
# Proofs of `FormFl`, `ShiftBd`, `GradBd` (Paper/PaperIndF.lean): L6, L5, L4 (ii) of the step with removed regions

No hypothesis is left. The coefficients of `TayReg` and the statement `AdmStep` are not used: everything goes back to ONE reference of the height `h` (Adm, (A3)) at the cube that is considered.
Helper lemmas in `PaperLean.ShQ`.
* Parts 1, 2, 6, 7 : the energy at a cube is a holomorphic function `Ph` of ALL labels (held labels relative to the centre included), with class constants; the same with the reference displaced everywhere (`Ps`); the difference is exponentially small in the norms (`Compar`). The explicit data of a step are those of `AdS.newRef`.
* Parts 3 to 5 : first and second derivatives of holomorphic functions of several variables; norms of the derivatives (`der_NB`); Taylor in one variable (`tay1`); `amp` : all weights multiplied by a number, which turns a bound at a larger domain into a small dependence on the parameters.
* Parts 8 to 11 : the kernels; energy and kernel of one cube together (`TA`, `TB`, `TT`); real points (`TA_real`); the first order vanishes (`TB_first`, from `firstOrd`).
* Parts 12, 17, 18 : the form of a reference is the vacuum form up to `C cR` (`vac_cmp`), the labels rotated by phases (`Rt_real`); floor by `locFloor` (`floorK`), ceiling, entries.
* Parts 13 to 16, 19, 20 : gradient and form of the step as sums over cubes (`gr_fm`); dependence on the parameters (`form_w`) and on the states of the regions (`form_k`).
* Parts 21, 22 : the constants (`cls`, `fls`).
* Parts 24 to 32 : gradient without shift (`gr0_le`), the energy of one component (`E0_der`), regularity (`okS_of`), reads (`sh1_cong`, `shf_loc`), the linear response (`solve`, `resp`), the claims of `ShiftBd` and `GradBd` (`shift_core`, `grad_core`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 1: a local function at the solutions for data that depend on labels; folded data; comparison -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)

variable {M N i : ℕ} [NeZero M]

/-- the base facts at the height `i`. -/
structure Ba [LamR] (p : Par M N) (k : MinC) (gM : ℝ) (i : ℕ) : Prop where
  hδ : 0 < p.δ
  hMc : 1 ≤ p.Mc
  hg : 0 < gM
  hg1 : gM ≤ 1
  F1 : MinF1 p.δ p.Mc gM k
  hol : MinHol p.δ p.Mc k
  hc₀ : p.c₀ = k.c₀
  div : 2 * k.M₁ ∣ M
  hi : i ≤ N
  hx : 0 ≤ p.x₀
  hx' : p.x₀ * 5 ^ (N - i) ≤ k.c₂

variable [LamR]
variable {p : Par M N} {k : MinC} {gM : ℝ}

/-- the solution for given data. -/
def sv (p : Par M N) (i : ℕ) (ζ ζ' : Sc M i) (a : Bf M i) : FF M N := solv p.K i p.x₀ p.c₀ ζ ζ' a

theorem cm_c0 (k : MinC) {τ : ℝ} (hτ : τ ≤ k.c₂) : k.Cm * τ ≤ k.c₀ / 25 :=
  (mul_le_mul_of_nonneg_left hτ (zero_le_one.trans k.Cm_le)).trans (by have := k.small.1; linarith)

/-- the solutions for a family of data. -/
theorem famD (B : Ba p k gM i) {S : Sys (Si (side M N))} (hS : SysH N i gM S) {ζ ζ' : S.Om → Sc M i} {a : S.Om → Bf M i} {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hD : DBd N i S ζ ζ' a τ) :
    (∀ ω, p.CritF i (sv p i (ζ ω) (ζ' ω) (a ω))) ∧ (∀ ω, (sv p i (ζ ω) (ζ' ω) (a ω)).dat i p.x₀ = ζ ω ∧ (sv p i (ζ ω) (ζ' ω) (a ω)).dat' i p.x₀ = ζ' ω ∧ Qb N i (sv p i (ζ ω) (ζ' ω) (a ω)).α = a ω) ∧
      FBd N i S (fun ω => sv p i (ζ ω) (ζ' ω) (a ω)) (k.Cm * τ) := by
  obtain ⟨F, f1, f2, f3⟩ := CoP.ex_fam B.F1 B.div B.hi p.K B.hx B.hx' hS h0 hτ hD
  have hc := cm_c0 k hτ
  have hc0 := k.c₀_pos
  have e : ∀ ω, sv p i (ζ ω) (ζ' ω) (a ω) = F ω := fun ω => by
    unfold sv; rw [B.hc₀]
    refine TaP.solv_eq B.F1 B.div B.hi p.K B.hx B.hx' ?_ (MiP.FBd.mono' (TaP.fbd_pt f2 ω) (by linarith))
    obtain ⟨g1, g2, g3⟩ := f3 ω
    have h := f1 ω
    unfold CoP.CrF at h
    rwa [g1, g2, g3] at h
  have e' : (fun ω => sv p i (ζ ω) (ζ' ω) (a ω)) = F := funext e
  refine ⟨fun ω => by rw [e]; exact f1 ω, fun ω => by rw [e]; exact f3 ω, by rw [e']; exact f2⟩

/-- the pointwise form. -/
theorem famP (B : Ba p k gM i) {ζ ζ' : Sc M i} {a : Bf M i} {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (h1 : ∀ x, ‖ζ x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) (h2 : ∀ x, ‖ζ' x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) (h3 : ∀ b, ‖a b‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) :
    p.CritF i (sv p i ζ ζ' a) ∧ ((sv p i ζ ζ' a).dat i p.x₀ = ζ ∧ (sv p i ζ ζ' a).dat' i p.x₀ = ζ' ∧ Qb N i (sv p i ζ ζ' a).α = a) ∧ FBd N i (SysPt _) (fun _ => sv p i ζ ζ' a) (k.Cm * τ) := by
  obtain ⟨a1, a2, a3⟩ := famD B (S := SysPt _) (MiP.sysPt_H B.hg.le) (ζ := fun _ => ζ) (ζ' := fun _ => ζ') (a := fun _ => a) h0 hτ ⟨fun x => TaP.nb_pt _ (h1 _), fun x => TaP.nb_pt _ (h2 _), fun x μ => TaP.nb_pt _ (h3 _)⟩
  exact ⟨a1 fun j => j.elim, a2 fun j => j.elim, a3⟩

/-- every point of the ball is a value of the discs. -/
theorem disc_pt {Q L : Type} [Fintype L] {s : Sys Q} (w : Wts Q L) {R : ℝ} (hR : 0 < R) {v : L → ℂ} (hv : ∀ u, ‖v u‖ ≤ R) (ω : s.Om) : ∃ ω' : (s.prod w.discs).Om, fstO ω' = ω ∧ discV w R ω' = v := by
  refine ⟨pairO (s' := w.discs) ω fun u : L => (⟨v u / R, by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]; exact (div_le_one hR).2 (hv u)⟩ : Disc), rfl, funext fun u => ?_⟩
  show (R : ℂ) * (v u / R) = v u
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp

/-- the size of data that depend on the labels, at the points of the ball. -/
theorem dbd_pt {L : Type} [Fintype L] {s : Sys (Si (side M N))} {w : Wts (Si (side M N)) L} (hi : i ≤ N) {R : ℝ} (hR : 0 < R) {ζ ζ' : s.Om → (L → ℂ) → Sc M i} {a : s.Om → (L → ℂ) → Bf M i} {τ : ℝ}
    (hD : DBd N i (s.prod w.discs) (fun v => ζ (fstO v) (discV w R v)) (fun v => ζ' (fstO v) (discV w R v)) (fun v => a (fstO v) (discV w R v)) τ) (ω : s.Om) {v : L → ℂ} (hv : ∀ u, ‖v u‖ ≤ R) :
    (∀ x, ‖ζ ω v x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) ∧ (∀ x, ‖ζ' ω v x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) ∧ ∀ b, ‖a ω v b‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i) := by
  obtain ⟨ω', e1, e2⟩ := disc_pt w hR hv ω
  refine ⟨fun y => ?_, fun y => ?_, fun ⟨y, μ⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := MiP.fib_ne (M := M) hi y
    have h := (hD.ζ_le x).norm_le ω'
    rwa [e1, e2] at h
  · obtain ⟨x, rfl⟩ := MiP.fib_ne (M := M) hi y
    have h := (hD.ζ'_le x).norm_le ω'
    rwa [e1, e2] at h
  · obtain ⟨x, rfl⟩ := MiP.fib_ne (M := M) hi y
    have h := (hD.a_le x μ).norm_le ω'
    rwa [e1, e2] at h

/-- **holomorphy in the labels.** -/
theorem hol_D (B : Ba p k gM i) {gf cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gf cf i f BB) {L : Type} [Fintype L] (ζ ζ' : Sc M i) (a : Bf M i) (Dz Dz' : (L → ℂ) →ₗ[ℂ] Sc M i) (Db : (L → ℂ) →ₗ[ℂ] Bf M i)
    {R τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hτf : k.Cm * τ ≤ cf)
    (hb : ∀ v : L → ℂ, (∀ u, ‖v u‖ < R) → (∀ x, ‖(ζ + Dz v) x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) ∧ (∀ x, ‖(ζ' + Dz' v) x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) ∧ ∀ b, ‖(a + Db v) b‖ ≤ τ * (1 / 5 : ℝ) ^ (N - i)) (q : Si (side M i)) :
    DifferentiableOn ℂ (fun v => f q (sv p i (ζ + Dz v) (ζ' + Dz' v) (a + Db v))) (Metric.ball 0 R) := by
  have hc := cm_c0 k hτ
  have hc0 := k.c₀_pos
  set Φ : (L → ℂ) → FF M N := fun v => sv p i (ζ + Dz v) (ζ' + Dz' v) (a + Db v) with hΦ
  let e := Fintype.equivFin L
  let T : (Fin (Fintype.card L) → ℂ) →ₗ[ℂ] (L → ℂ) := LinearMap.funLeft ℂ ℂ e
  let T' : (L → ℂ) →ₗ[ℂ] (Fin (Fintype.card L) → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
  have hTd : Differentiable ℂ T := (LinearMap.toContinuousLinearMap T).differentiable
  have hTd' : Differentiable ℂ T' := (LinearMap.toContinuousLinearMap T').differentiable
  have hTT : ∀ v, T (T' v) = v := fun v => funext fun u => by
    show v (e.symm (e u)) = v u
    rw [e.symm_apply_apply]
  let U : Set (Fin (Fintype.card L) → ℂ) := T ⁻¹' Metric.ball 0 R
  have hU : IsOpen U := Metric.isOpen_ball.preimage hTd.continuous
  have hbl : ∀ v ∈ Metric.ball (0 : L → ℂ) R, ∀ u, ‖v u‖ < R := fun v hv u => (norm_le_pi_norm v u).trans_lt (mem_ball_zero_iff.1 hv)
  have h1 : ∀ z ∈ U, p.CritF i (Φ (T z)) ∧ ((Φ (T z)).dat i p.x₀ = ζ + Dz (T z) ∧ (Φ (T z)).dat' i p.x₀ = ζ' + Dz' (T z) ∧ Qb N i (Φ (T z)).α = a + Db (T z)) ∧ FBd N i (SysPt _) (fun _ => Φ (T z)) (k.Cm * τ) := fun z hz => by
    obtain ⟨b1, b2, b3⟩ := hb (T z) (hbl _ hz)
    exact famP B h0 hτ b1 b2 b3
  have hd := B.hol M N i B.div B.hi p.K p.x₀ B.hx B.hx' _ U (fun z => Φ (T z)) (fun z => ζ + Dz (T z)) (fun z => ζ' + Dz' (T z)) (fun z => a + Db (T z)) hU (fun z hz => by
      obtain ⟨c1, ⟨c2, c3, c4⟩, c5⟩ := h1 z hz
      refine ⟨?_, MiP.FBd.mono' c5 (by linarith)⟩
      have h := c1
      unfold Par.CritF at h
      rwa [c2, c3, c4] at h)
    (fun y => ⟨((differentiable_const _).add ((TaP.lin_diff Dz y).comp hTd)).differentiableOn, ((differentiable_const _).add ((TaP.lin_diff Dz' y).comp hTd)).differentiableOn⟩)
    (fun b => ((differentiable_const _).add ((TaP.lin_diff Db b).comp hTd)).differentiableOn)
  have h2 := hf.hol _ U (fun z => Φ (T z)) hU (fun z hz => ⟨(h1 z hz).1, MiP.FBd.mono' (h1 z hz).2.2 hτf⟩) hd.1 hd.2 q
  have h3 := h2.comp (s := Metric.ball 0 R) hTd'.differentiableOn fun v hv => by
    show T (T' v) ∈ Metric.ball 0 R
    rwa [hTT]
  refine h3.congr fun v _ => ?_
  show f q (Φ v) = f q (Φ (T (T' v)))
  rw [hTT]

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 2: folded data; the real configurations; comparison of the folded and the unfolded function -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (foSL foBL)

variable [LamR]
variable {M N i : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM : ℝ}

/-- folding does nothing on the ball. -/
theorem foB_ball {s₁ : ℕ} (hn : 4 * s₁ + 4 ≤ side M i) (hs1 : 1 ≤ s₁) (q : Si (side M i)) (a : Bf M i) (b : Bo (side M i)) (h1 : dT b.1 q ≤ s₁) (h2 : dT (b.1 + ev _ b.2) q ≤ s₁) : TyR.foB s₁ q a b = a b := by
  have hf := (foldLaw (side M i) s₁ hn hs1 q).2.1
  have e1 := hf _ h1
  have e2 := hf _ h2
  have hne : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ((j : ℕ) : ZMod (side M i)) ≠ 0 := fun j h1 h2 h => by
    have := (ZMod.natCast_eq_zero_iff j (side M i)).1 h
    have := Nat.le_of_dvd (by omega) this
    omega
  have hs := CeP.foldZ_succ hn (b.1 b.2 - q b.2)
  rw [show b.1 b.2 - q b.2 + 1 = b.1 b.2 + 1 - q b.2 by ring] at hs
  unfold TyR.foB
  by_cases c1 : foldZ (side M i) s₁ (b.1 b.2 + 1 - q b.2) = foldZ (side M i) s₁ (b.1 b.2 - q b.2) + 1
  · rw [if_pos c1, e1]
  · exfalso
    rcases hs with c | c | c
    · have h : fold s₁ q (b.1 + ev _ b.2) = fold s₁ q b.1 := by
        funext j
        unfold fold
        by_cases hj : j = b.2
        · subst hj; rw [CeP.ev_at, c]
        · rw [CeP.ev_ne _ hj]
      rw [e1, e2] at h
      have h' := congrFun h b.2
      rw [CeP.ev_at] at h'
      refine hne 1 le_rfl (by norm_num) ?_
      push_cast
      linear_combination h'
    · exact c1 c
    · have h := CeP.fold_bwd q b.1 b.2 c
      rw [e1, e2] at h
      have h' := congrFun h b.2
      rw [CeP.ev_at, CeP.ev_at] at h'
      refine hne 2 (by norm_num) le_rfl ?_
      push_cast
      linear_combination h'

/-- the solution for the folded data. -/
def fo (p : Par M N) (i s₁ : ℕ) (q : Si (side M i)) (ζ ζ' : Sc M i) (a : Bf M i) : FF M N := sv p i (foSL s₁ q ζ) (foSL s₁ q ζ') (foBL s₁ q a)

theorem foB_le {s₁ : ℕ} {q : Si (side M i)} {a : Bf M i} {t : ℝ} (h0 : 0 ≤ t) (h : ∀ b, ‖a b‖ ≤ t) (b : Bo (side M i)) : ‖foBL s₁ q a b‖ ≤ t := by
  show ‖TyR.foB s₁ q a b‖ ≤ t
  unfold TyR.foB
  split_ifs
  · exact h _
  · rw [norm_neg]; exact h _
  · rw [norm_zero]; exact h0

/-- **the folded function is holomorphic and bounded.** -/
theorem fo_NB (B : Ba p k gM i) {cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gM cf i f BB) {s₁ : ℕ} (hs1 : 1 ≤ s₁) (hn : 4 * s₁ + 4 ≤ side M i) (q : Si (side M i)) {S : Sys (Si (side M N))} (hS : SysH N i gM S)
    {fl : Si (side M N) → Si (side M N)} (hfl1 : ∀ x x', dT (fl x) (fl x') ≤ dT x x') (hfl2 : ∀ x, prj N i (fl x) = fold s₁ q (prj N i x)) (hfl3 : ∀ x, dT (prj N i x) q ≤ s₁ → fl x = x)
    {ζ ζ' : S.Om → Sc M i} {a : S.Om → Bf M i} {τ : ℝ} (h0 : 0 ≤ τ) (hτ : 9 * τ ≤ k.c₂) (hτf : k.Cm * (9 * τ) ≤ cf) (hD : DBd N i S ζ ζ' a τ) :
    (∀ ω, p.CritF i (fo p i s₁ q (ζ ω) (ζ' ω) (a ω))) ∧ (∀ ω, (fo p i s₁ q (ζ ω) (ζ' ω) (a ω)).dat i p.x₀ = foSL s₁ q (ζ ω) ∧ (fo p i s₁ q (ζ ω) (ζ' ω) (a ω)).dat' i p.x₀ = foSL s₁ q (ζ' ω) ∧
      Qb N i (fo p i s₁ q (ζ ω) (ζ' ω) (a ω)).α = foBL s₁ q (a ω)) ∧ FBd N i (S.comap fl) (fun ω => fo p i s₁ q (ζ ω) (ζ' ω) (a ω)) (k.Cm * (9 * τ)) ∧
      ∀ x, prj N i x = q → S.NB x (fun ω => f q (fo p i s₁ q (ζ ω) (ζ' ω) (a ω))) BB := by
  have hS2 : SysH N i gM (S.comap fl) := CoP.sys_comap hS B.hg.le hfl1
  have hD2 := TyR.dbd_fold hS B.hg.le B.hg1 B.hi hn q hfl2 h0 hD
  obtain ⟨g1, g2, g3⟩ := famD B hS2 (by positivity) hτ hD2
  refine ⟨g1, g2, g3, fun x hx => ?_⟩
  have h := hf.bd _ hS2 _ g1 (MiP.FBd.mono' g3 hτf) x
  have e : fl x = x := hfl3 x (by rw [hx, MiP.dT_self]; exact Nat.zero_le _)
  have h' : S.NB (fl x) (fun ω => f (prj N i x) (fo p i s₁ q (ζ ω) (ζ' ω) (a ω))) BB := h
  rwa [e, hx] at h'

theorem fo_hol (B : Ba p k gM i) {cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gM cf i f BB) {s₁ : ℕ} (q : Si (side M i)) {L : Type} [Fintype L] (ζ ζ' : Sc M i) (a : Bf M i) (Dz Dz' : (L → ℂ) →ₗ[ℂ] Sc M i) (Db : (L → ℂ) →ₗ[ℂ] Bf M i)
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

/-- **the real configurations**: the critical configuration of the folded data of `Y` has the same value as the folded function at the labels. -/
theorem fo_real (B : Ba p k gM i) {cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gM cf i f BB) {s₁ : ℕ} (hs1 : 1 ≤ s₁) (hn : 4 * s₁ + 4 ≤ side M i) {q : Si (side M i)} {L : Type} {ζ : Sc M i} {a : Bf M i}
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

/-- what is used of `Compar`: no gauge function. -/
def CmpL (δ Mc gM : ℝ) (k : MinC) (C c₁ : ℝ) : Prop := ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ →
  ∀ (cR κd : ℝ), 0 < cR → C * cR ≤ c₁ → p.x₀ * 5 ^ (N - i) ≤ cR → 0 ≤ κd → κd ≤ cR →
    ∀ s : Sys (Si (side M N)), SysH N i (3 / 4 * gM) s → ∀ (fld : Si (side M N) → Si (side M N)) (q : Si (side M i)) (R : ℕ), (∀ x x', dT (fld x) (fld x') ≤ dT x x') → (∀ x, dT (prj N i x) q ≤ 2 * R → fld x = x) →
      ∀ F₁ F₂ : s.Om → FF M N, (∀ ω, p.CritF i (F₁ ω)) → (∀ ω, p.CritF i (F₂ ω)) → FBd N i s F₁ cR → FBd N i (s.comap fld) F₂ cR →
        (∀ x, dT (prj N i x) q ≤ 2 * R →
          s.NB x (fun ω => (F₂ ω).dat i p.x₀ (prj N i x) - (F₁ ω).dat i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => (F₂ ω).dat' i p.x₀ (prj N i x) - (F₁ ω).dat' i p.x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
          ∀ μ, dT (prj N i x + ev _ μ) q ≤ 2 * R → s.NB x (fun ω => Qb N i (F₂ ω).α (prj N i x, μ) - Qb N i (F₁ ω).α (prj N i x, μ)) (κd * (1 / 5 : ℝ) ^ (N - i))) →
        ∀ (cD B : ℝ) (f : Si (side M i) → FF M N → ℂ), C * cR ≤ cD → cD ≤ k.c₂ → Loc p gM cD i f B → ∀ x, prj N i x = q → s.NB x (fun ω => f q (F₁ ω) - f q (F₂ ω)) (C * B * (Real.exp (-(gM / 4) * R) + κd / cR))

theorem cmpL {δ Mc gM : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (hF1 : MinF1 δ Mc gM k) : ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ c₁ ≤ k.c₂ ∧ CmpL δ Mc gM k C c₁ := by
  obtain ⟨C, c₁, h1, h2, h3, H⟩ := compar δ Mc gM k hδ hMc hg hg1 hF1
  refine ⟨C, c₁, h1, h2, h3, ?_⟩
  intro M N i _ hi p e1 e2 e3 hd hx cR κd hc hc1 hxc hκ hκc s hs fld q R f1 f2 F₁ F₂ c1 c2 b1 b2 hcl cD B f d1 d2 hf x hx'
  refine (H M N i hi p e1 e2 e3 hd hx gM (gM / 4) cR κd (by linarith) (by linarith) le_rfl hc hc1 hxc hκ hκc s (by rwa [show gM - gM / 4 = 3 / 4 * gM by ring]) fld q R f1 f2 F₁ F₂ c1 c2 b1 b2 (fun _ => 0) (fun x hx => ?_)).1 cD B f d1 d2 hf x hx'
  obtain ⟨a1, a2, a3⟩ := hcl x hx
  refine ⟨a1.congr fun ω => ?_, a2.congr fun ω => ?_, fun μ hμ => (a3 μ hμ).congr fun ω => ?_⟩ <;> simp

/-- **the folded and the unfolded function.** -/
theorem fo_cmp (B : Ba p k gM i) {Cp c₁ : ℝ} (hCp : 1 ≤ Cp) (hc₁ : c₁ ≤ k.c₂) (hcm : CmpL p.δ p.Mc gM k Cp c₁) {cf BB : ℝ} {f : Si (side M i) → FF M N → ℂ} (hf : Loc p gM cf i f BB) (hcf : cf ≤ k.c₂) {s₁ : ℕ} (hs1 : 1 ≤ s₁) (hn : 4 * s₁ + 4 ≤ side M i) (q : Si (side M i))
    {S : Sys (Si (side M N))} (hS : SysH N i (3 / 4 * gM) S) {ζ ζ' ξ ξ' : S.Om → Sc M i} {a α : S.Om → Bf M i} {τ cR κd : ℝ} (h0 : 0 ≤ τ) (hcR : 0 < cR) (hτ : k.Cm * (9 * τ) ≤ cR) (hcR1 : Cp * cR ≤ c₁) (hcR2 : Cp * cR ≤ cf) (hxc : p.x₀ * 5 ^ (N - i) ≤ cR)
    (hκ : 0 ≤ κd) (hκc : κd ≤ cR) (hD : DBd N i S ζ ζ' a τ) (hE : DBd N i S ξ ξ' α τ) {R : ℕ} (hR : 2 * R ≤ s₁)
    (hcl : ∀ x, dT (prj N i x) q ≤ 2 * R → S.NB x (fun ω => ζ ω (prj N i x) - ξ ω (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧ S.NB x (fun ω => ζ' ω (prj N i x) - ξ' ω (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
      ∀ μ, dT (prj N i x + ev _ μ) q ≤ 2 * R → S.NB x (fun ω => a ω (prj N i x, μ) - α ω (prj N i x, μ)) (κd * (1 / 5 : ℝ) ^ (N - i))) :
    ∀ x, prj N i x = q → S.NB x (fun ω => f q (sv p i (ξ ω) (ξ' ω) (α ω)) - f q (fo p i s₁ q (ζ ω) (ζ' ω) (a ω))) (Cp * BB * (Real.exp (-(gM / 4) * R) + κd / cR)) := by
  have hCm := k.Cm_le
  have hSM : SysH N i gM S := CoP.sys_mono hS (by have := B.hg; linarith)
  have h9 : 9 * τ ≤ k.Cm * (9 * τ) := le_mul_of_one_le_left (by positivity) hCm
  have hcRc : cR ≤ k.c₂ := (le_mul_of_one_le_left hcR.le hCp).trans (hcR1.trans hc₁)
  have hcRf : cR ≤ cf := (le_mul_of_one_le_left hcR.le hCp).trans hcR2
  obtain ⟨fl, hfl1, hfl2, hfl3⟩ := fineFold M N i s₁ B.hi hn hs1 q
  obtain ⟨g1, g2, g3, -⟩ := fo_NB B hf hs1 hn q hSM hfl1 hfl2 hfl3 h0 (h9.trans (hτ.trans hcRc)) (hτ.trans hcRf) hD
  obtain ⟨e1, e2, e3⟩ := famD B hSM h0 (by linarith) hE
  have hτc : k.Cm * τ ≤ cR := le_trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hCm)) hτ
  refine hcm M N i B.hi p rfl rfl B.hc₀ B.div B.hx cR κd hcR hcR1 hxc hκ hκc S hS fl q R hfl1 (fun x hx => hfl3 x (hx.trans hR)) _ _ e1 g1 (MiP.FBd.mono' e3 hτc) (MiP.FBd.mono' g3 hτ) (fun x hx => ?_) cf BB f hcR2 hcf hf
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
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Part 3: first and second derivatives of holomorphic functions of the labels -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace ShQ

noncomputable section

/-- the difference quotient of a bounded holomorphic function of one variable. -/
theorem quot_le {f : ℂ → ℂ} {δ B : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (hB : ∀ s ∈ Metric.ball (0 : ℂ) δ, ‖f s‖ ≤ B) :
    ‖deriv f 0‖ ≤ 3 * (B + 1) / δ ∧ ∀ h : ℂ, h ≠ 0 → ‖h‖ < δ → ‖(f h - f 0) / h - deriv f 0‖ ≤ 7 * (B + 1) / δ / δ * ‖h‖ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self hδ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  have hm : Set.MapsTo f (Metric.ball 0 δ) (Metric.ball (f 0) (3 * (B + 1))) := fun s hs => by
    rw [mem_ball_iff_norm]
    have h1 := hB s hs; have h2 := hB 0 h0
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 δ) := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h0)).2 hf
  have hq : ∀ s ∈ Metric.ball (0 : ℂ) δ, ‖dslope f 0 s‖ ≤ 3 * (B + 1) / δ := fun s hs => Complex.norm_dslope_le_div_of_mapsTo_ball hf (hm.mono_right Metric.ball_subset_closedBall) hs
  have e0 : dslope f 0 0 = deriv f 0 := dslope_same _ _
  refine ⟨by rw [← e0]; exact hq 0 h0, fun h hh hhδ => ?_⟩
  have hm2 : Set.MapsTo (dslope f 0) (Metric.ball 0 δ) (Metric.closedBall (dslope f 0 0) (7 * (B + 1) / δ)) := fun s hs => by
    rw [mem_closedBall_iff_norm]
    refine (norm_sub_le _ _).trans ((add_le_add (hq s hs) (hq 0 h0)).trans ?_)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have hhb : h ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.2 hhδ
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm2 hhb
  rw [dist_eq_norm, dist_eq_norm, sub_zero, e0, dslope_of_ne _ hh, slope_def_field, sub_zero] at h1
  exact h1

variable {L : Type} [Fintype L]

theorem upd_dist (v : L → ℂ) (i : L) (t : ℂ) : dist (Function.update v i t) v ≤ ‖t - v i‖ := by
  refine (dist_pi_le_iff (norm_nonneg _)).2 fun j => ?_
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, dist_eq_norm]
  · rw [Function.update_of_ne hj, dist_self]; exact norm_nonneg _

theorem sng_norm (u : L) (s : ℂ) : ‖(s • Pi.single u 1 : L → ℂ)‖ ≤ ‖s‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rw [Pi.smul_apply, Pi.single_apply]
  split_ifs
  · rw [smul_eq_mul, mul_one]
  · rw [smul_zero, norm_zero]; exact norm_nonneg _

/-- the partial derivatives of a holomorphic function are holomorphic. -/
theorem hol_part {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (u : L) : DifferentiableOn ℂ (fun v => fderiv ℂ Φ v (Pi.single u 1)) U := by
  -- a ball with a bound around every point
  have hball : ∀ v₀ ∈ U, ∃ δ B : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball v₀ (3 * δ), w ∈ U ∧ ‖Φ w‖ ≤ B := fun v₀ hv => by
    have hc : ContinuousAt Φ v₀ := (hΦ.differentiableAt (hU.mem_nhds hv)).continuousAt
    have h1 : ∀ᶠ w in nhds v₀, ‖Φ w‖ < ‖Φ v₀‖ + 1 := hc.norm.eventually_lt continuousAt_const (by linarith)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (hU.eventually_mem hv))
    exact ⟨ε / 3, ‖Φ v₀‖ + 1, by positivity, fun w hw => by rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at hw; exact ⟨(h2 w hw).2, (h2 w hw).1.le⟩⟩
  -- the line through a point
  have hline : ∀ {v₀ w : L → ℂ} {δ B : ℝ}, 0 < δ → (∀ w ∈ Metric.ball v₀ (3 * δ), w ∈ U ∧ ‖Φ w‖ ≤ B) → w ∈ Metric.ball v₀ (2 * δ) →
      ‖fderiv ℂ Φ w (Pi.single u 1)‖ ≤ 3 * (B + 1) / δ ∧ ∀ h : ℂ, h ≠ 0 → ‖h‖ < δ → ‖(Φ (w + h • Pi.single u 1) - Φ w) / h - fderiv ℂ Φ w (Pi.single u 1)‖ ≤ 7 * (B + 1) / δ / δ * ‖h‖ := fun {v₀ w δ B} hδ hb hw => by
    have hin : ∀ s ∈ Metric.ball (0 : ℂ) δ, w + s • Pi.single u 1 ∈ Metric.ball v₀ (3 * δ) := fun s hs => by
      rw [mem_ball_iff_norm] at hw ⊢
      have h1 := sng_norm (L := L) u s
      have h2 := mem_ball_zero_iff.1 hs
      calc ‖w + s • Pi.single u 1 - v₀‖ = ‖(w - v₀) + s • Pi.single u 1‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ < 3 * δ := by linarith
    have hlin : ∀ s : ℂ, HasDerivAt (fun s : ℂ => w + s • (Pi.single u 1 : L → ℂ)) (Pi.single u 1) s := fun s => by
      simpa using ((hasDerivAt_id s).smul_const (Pi.single u 1 : L → ℂ)).const_add w
    have hdf : DifferentiableOn ℂ (fun s : ℂ => Φ (w + s • Pi.single u 1)) (Metric.ball 0 δ) := fun s hs =>
      ((hΦ.differentiableAt (hU.mem_nhds (hb _ (hin s hs)).1)).comp s (hlin s).differentiableAt).differentiableWithinAt
    have hq := quot_le hδ hdf fun s hs => (hb _ (hin s hs)).2
    have hwU : w ∈ U := by have := (hb _ (hin 0 (Metric.mem_ball_self hδ))).1; rwa [zero_smul, add_zero] at this
    have hder : deriv (fun s : ℂ => Φ (w + s • Pi.single u 1)) 0 = fderiv ℂ Φ w (Pi.single u 1) := by
      have h1 : HasFDerivAt Φ (fderiv ℂ Φ w) (w + (0 : ℂ) • Pi.single u 1) := by rw [zero_smul, add_zero]; exact (hΦ.differentiableAt (hU.mem_nhds hwU)).hasFDerivAt
      exact (h1.comp_hasDerivAt (0 : ℂ) (hlin 0)).deriv
    rw [hder] at hq
    simp only [zero_smul, add_zero] at hq
    exact hq
  -- separately holomorphic
  have hsep : ∀ v₀ ∈ U, ∀ i : L, DifferentiableAt ℂ (fun t : ℂ => fderiv ℂ Φ (Function.update v₀ i t) (Pi.single u 1)) (v₀ i) := fun v₀ hv i => by
    obtain ⟨δ, B, hδ, hb⟩ := hball v₀ hv
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hb v₀ (Metric.mem_ball_self (by positivity))).2
    have hup : ∀ t ∈ Metric.ball (v₀ i) δ, Function.update v₀ i t ∈ Metric.ball v₀ (2 * δ) := fun t ht => by
      rw [Metric.mem_ball]
      exact (upd_dist v₀ i t).trans_lt (by rw [mem_ball_iff_norm] at ht; linarith)
    let hn : ℕ → ℂ := fun n => ((δ / (n + 2) : ℝ) : ℂ)
    have hnn : ∀ n, ‖hn n‖ = δ / (n + 2) := fun n => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn0 : ∀ n, hn n ≠ 0 := fun n => by rw [← norm_ne_zero_iff, hnn]; positivity
    have hnδ : ∀ n, ‖hn n‖ < δ := fun n => by
      rw [hnn, div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hupd : ∀ t, HasFDerivAt (fun t : ℂ => Function.update v₀ i t) (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℂ ℂ))) t := fun t => hasFDerivAt_update v₀ t
    have hseq : TendstoUniformlyOn (fun (n : ℕ) (t : ℂ) => (Φ (Function.update v₀ i t + hn n • Pi.single u 1) - Φ (Function.update v₀ i t)) / hn n) (fun t => fderiv ℂ Φ (Function.update v₀ i t) (Pi.single u 1)) Filter.atTop (Metric.ball (v₀ i) δ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hC : 0 ≤ 7 * (B + 1) / δ / δ := by positivity
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((7 * (B + 1) / δ / δ * δ) / ε)
      filter_upwards [Filter.eventually_ge_atTop n₀] with n hnn' t ht
      rw [dist_comm, dist_eq_norm]
      refine ((hline hδ hb (hup t ht)).2 (hn n) (hn0 n) (hnδ n)).trans_lt ?_
      rw [hnn, mul_div_assoc', div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn₀
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hnn'
      nlinarith
    have hdiff : ∀ n, DifferentiableOn ℂ (fun t : ℂ => (Φ (Function.update v₀ i t + hn n • Pi.single u 1) - Φ (Function.update v₀ i t)) / hn n) (Metric.ball (v₀ i) δ) := fun n t ht => by
      have h1 : Function.update v₀ i t + hn n • Pi.single u 1 ∈ Metric.ball v₀ (3 * δ) := by
        have h2 := hup t ht
        rw [mem_ball_iff_norm] at h2 ⊢
        have h3 := sng_norm (L := L) u (hn n)
        have h4 := hnδ n
        calc ‖Function.update v₀ i t + hn n • Pi.single u 1 - v₀‖ = ‖(Function.update v₀ i t - v₀) + hn n • Pi.single u 1‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
          _ < 3 * δ := by linarith
      have h5 : Function.update v₀ i t ∈ Metric.ball v₀ (3 * δ) := Metric.ball_subset_ball (by linarith) (hup t ht)
      have a1 : DifferentiableAt ℂ (fun t : ℂ => Φ (Function.update v₀ i t + hn n • Pi.single u 1)) t :=
        (hΦ.differentiableAt (hU.mem_nhds (hb _ h1).1)).comp t ((hupd t).differentiableAt.add_const _)
      have a2 : DifferentiableAt ℂ (fun t : ℂ => Φ (Function.update v₀ i t)) t := (hΦ.differentiableAt (hU.mem_nhds (hb _ h5).1)).comp t (hupd t).differentiableAt
      exact ((a1.sub a2).div_const _).differentiableWithinAt
    exact (hseq.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hdiff) Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  -- Osgood
  let e := Fintype.equivFin L
  let T : (Fin (Fintype.card L) → ℂ) →ₗ[ℂ] (L → ℂ) := LinearMap.funLeft ℂ ℂ e
  let T' : (L → ℂ) →ₗ[ℂ] (Fin (Fintype.card L) → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
  have hTd : Differentiable ℂ T := (LinearMap.toContinuousLinearMap T).differentiable
  have hTd' : Differentiable ℂ T' := (LinearMap.toContinuousLinearMap T').differentiable
  have hTT : ∀ v, T (T' v) = v := fun v => funext fun u => by
    show v (e.symm (e u)) = v u
    rw [e.symm_apply_apply]
  have hdist : ∀ z z', dist (T z) (T z') ≤ dist z z' := fun z z' => (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist z z' (e j)
  have hos := osgood (Fintype.card L) (T ⁻¹' U) (fun z => fderiv ℂ Φ (T z) (Pi.single u 1)) (hU.preimage hTd.continuous) (fun z hz => by
      obtain ⟨δ, B, hδ, hb⟩ := hball (T z) hz
      refine ⟨2 * δ, by positivity, 3 * (B + 1) / δ, fun w hw => (hline hδ hb ?_).1⟩
      exact (hdist w z).trans_lt hw) fun z hz j => by
      have h1 := hsep (T z) hz (e.symm j)
      have h2 : T z (e.symm j) = z j := by show z (e (e.symm j)) = z j; rw [e.apply_symm_apply]
      rw [h2] at h1
      have h3 : (fun t : ℂ => fderiv ℂ Φ (T (Function.update z j t)) (Pi.single u 1)) = fun t : ℂ => fderiv ℂ Φ (Function.update (T z) (e.symm j) t) (Pi.single u 1) := funext fun t => by
        have : T (Function.update z j t) = Function.update (T z) (e.symm j) t := funext fun a => by
          show Function.update z j t (e a) = _
          by_cases ha : a = e.symm j
          · subst ha; rw [e.apply_symm_apply, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne ha, Function.update_of_ne fun h => ha (by rw [← h, e.symm_apply_apply])]; rfl
        rw [this]
      rw [h3]; exact h1
  refine (hos.comp (s := U) hTd'.differentiableOn fun v hv => by show T (T' v) ∈ U; rwa [hTT]).congr fun v _ => ?_
  show _ = fderiv ℂ Φ (T (T' v)) (Pi.single u 1)
  rw [hTT]

theorem lin_exp (A : (L → ℂ) →L[ℂ] ℂ) (x : L → ℂ) : A x = ∑ i, x i * A (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : L → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

/-- the derivative of a holomorphic function is differentiable. -/
theorem hol2 {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) : DifferentiableOn ℂ (fderiv ℂ Φ) U := by
  have e : ∀ v, fderiv ℂ Φ v = ∑ u, (fderiv ℂ Φ v (Pi.single u 1)) • (ContinuousLinearMap.proj u : (L → ℂ) →L[ℂ] ℂ) := fun v => by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact (lin_exp (fderiv ℂ Φ v) x).trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  rw [show fderiv ℂ Φ = fun v => ∑ u, (fderiv ℂ Φ v (Pi.single u 1)) • (ContinuousLinearMap.proj u : (L → ℂ) →L[ℂ] ℂ) from funext e]
  exact DifferentiableOn.fun_sum fun u _ => (hol_part hU hΦ u).smul_const _

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! # Part 4: real restrictions, coefficients, norms of the derivatives -/

open Finset MeasureTheory
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

variable {L : Type} [Fintype L]

def d1 (Φ : (L → ℂ) → ℂ) (a : L → ℂ) (u : L) : ℂ := fderiv ℂ Φ a (Pi.single u 1)
def d2 (Φ : (L → ℂ) → ℂ) (a : L → ℂ) (u u' : L) : ℂ := fderiv ℂ (fderiv ℂ Φ) a (Pi.single u 1) (Pi.single u' 1)

/-! ## real functions with two derivatives at 0 -/

/-- two derivatives at `0`. -/
def C2 (φ : (L → ℝ) → ℝ) : Prop := (∀ᶠ η in 𝓝 (0 : L → ℝ), DifferentiableAt ℝ φ η) ∧ DifferentiableAt ℝ (fderiv ℝ φ) 0

theorem C2.sum {ι : Type} (J : Finset ι) {φ : ι → (L → ℝ) → ℝ} (H : ∀ j ∈ J, C2 (φ j)) :
    C2 (fun η => ∑ j ∈ J, φ j η) ∧ (∀ u, dv1 (fun η => ∑ j ∈ J, φ j η) u = ∑ j ∈ J, dv1 (φ j) u) ∧ ∀ u u', dv2 (fun η => ∑ j ∈ J, φ j η) u u' = ∑ j ∈ J, dv2 (φ j) u u' := by
  have h1 : ∀ᶠ η in 𝓝 (0 : L → ℝ), ∀ j ∈ J, DifferentiableAt ℝ (φ j) η := (Finset.eventually_all J).2 fun j hj => (H j hj).1
  have h2 : (fderiv ℝ fun η => ∑ j ∈ J, φ j η) =ᶠ[𝓝 0] fun η => ∑ j ∈ J, fderiv ℝ (φ j) η := by
    filter_upwards [h1] with η hη
    exact fderiv_fun_sum hη
  have h3 : HasFDerivAt (fun η => ∑ j ∈ J, fderiv ℝ (φ j) η) (∑ j ∈ J, fderiv ℝ (fderiv ℝ (φ j)) 0) 0 := HasFDerivAt.fun_sum fun j hj => (H j hj).2.hasFDerivAt
  have h4 := h3.congr_of_eventuallyEq h2
  refine ⟨⟨h1.mono fun η hη => DifferentiableAt.fun_sum hη, h4.differentiableAt⟩, fun u => ?_, fun u u' => ?_⟩
  · unfold dv1
    rw [h2.eq_of_nhds]
    simp only [_root_.sum_apply]
  · unfold dv2
    rw [h4.fderiv]
    simp only [_root_.sum_apply]

theorem C2.add {φ ψ : (L → ℝ) → ℝ} (H : C2 φ) (H' : C2 ψ) : C2 (fun η => φ η + ψ η) ∧ (∀ u, dv1 (fun η => φ η + ψ η) u = dv1 φ u + dv1 ψ u) ∧ ∀ u u', dv2 (fun η => φ η + ψ η) u u' = dv2 φ u u' + dv2 ψ u u' := by
  have h := C2.sum (univ : Finset Bool) (φ := fun b => if b then φ else ψ) fun b _ => by cases b <;> simpa
  simpa using h

theorem C2.congr {φ ψ : (L → ℝ) → ℝ} (H : C2 φ) (h : φ =ᶠ[𝓝 0] ψ) : C2 ψ ∧ (∀ u, dv1 ψ u = dv1 φ u) ∧ ∀ u u', dv2 ψ u u' = dv2 φ u u' := by
  have h1 : fderiv ℝ φ =ᶠ[𝓝 0] fderiv ℝ ψ := h.fderiv
  refine ⟨⟨?_, H.2.congr_of_eventuallyEq h1.symm⟩, fun u => ?_, fun u u' => ?_⟩
  · filter_upwards [h.eventuallyEq_nhds, H.1] with η h2 h3
    exact h3.congr_of_eventuallyEq h2.symm
  · unfold dv1; rw [h1.eq_of_nhds]
  · unfold dv2; rw [h1.fderiv_eq]

theorem C2.symm {φ : (L → ℝ) → ℝ} (H : C2 φ) (u u' : L) : dv2 φ u u' = dv2 φ u' u :=
  second_derivative_symmetric_of_eventually (f' := fderiv ℝ φ) (H.1.mono fun _ h => h.hasFDerivAt) H.2.hasFDerivAt _ _

/-- the real points. -/
def rl (L : Type) [Fintype L] : (L → ℝ) →L[ℝ] (L → ℂ) := ContinuousLinearMap.pi fun u => Complex.ofRealCLM.comp (ContinuousLinearMap.proj u)
theorem rl_apply (η : L → ℝ) : rl L η = fun u => (η u : ℂ) := rfl
theorem rl_single (u : L) : rl L (Pi.single u 1) = Pi.single u 1 := by
  funext j
  show ((Pi.single u (1 : ℝ) : L → ℝ) j : ℂ) = (Pi.single u (1 : ℂ) : L → ℂ) j
  by_cases h : j = u
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Complex.ofReal_zero]

/-- real part and restriction to the real points, of a linear form. -/
def reR (L : Type) [Fintype L] : ((L → ℂ) →L[ℂ] ℂ) →L[ℝ] ((L → ℝ) →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (L → ℝ) ℂ ℝ Complex.reCLM).comp ((ContinuousLinearMap.compL ℝ (L → ℝ) (L → ℂ) ℂ).flip (rl L))).comp (ContinuousLinearMap.restrictScalarsL ℂ (L → ℂ) ℂ ℝ ℝ)
theorem reR_apply (A : (L → ℂ) →L[ℂ] ℂ) (η : L → ℝ) : reR L A η = (A (rl L η)).re := rfl

/-- **derivatives of the real part on the real points.** -/
theorem re_der {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {a : L → ℂ} (ha : a ∈ U) {φ : (L → ℝ) → ℝ} (h : ∀ᶠ η in 𝓝 (0 : L → ℝ), φ η = (Φ (a + fun u => (η u : ℂ))).re) :
    C2 φ ∧ (∀ u, dv1 φ u = (d1 Φ a u).re) ∧ ∀ u u', dv2 φ u u' = (d2 Φ a u u').re := by
  have hG : ∀ η : L → ℝ, HasFDerivAt (fun η : L → ℝ => a + rl L η) (rl L) η := fun η => (rl L).hasFDerivAt.const_add a
  have hG0 : a + rl L 0 = a := by rw [map_zero, add_zero]
  have hin : ∀ᶠ η in 𝓝 (0 : L → ℝ), a + rl L η ∈ U := (hG 0).continuousAt.eventually_mem (by rw [hG0]; exact hU.mem_nhds ha)
  have hd : ∀ᶠ η in 𝓝 (0 : L → ℝ), HasFDerivAt (fun η => (Φ (a + rl L η)).re) (reR L (fderiv ℂ Φ (a + rl L η))) η := by
    filter_upwards [hin] with η hη
    have h1 : HasFDerivAt Φ ((fderiv ℂ Φ (a + rl L η)).restrictScalars ℝ) (a + rl L η) := (hΦ.differentiableAt (hU.mem_nhds hη)).hasFDerivAt.restrictScalars ℝ
    exact Complex.reCLM.hasFDerivAt.comp η (h1.comp η (hG η))
  have hd2 : HasFDerivAt (fun η => reR L (fderiv ℂ Φ (a + rl L η))) ((reR L).comp (((fderiv ℂ (fderiv ℂ Φ) a).restrictScalars ℝ).comp (rl L))) 0 := by
    have h1 : HasFDerivAt (fderiv ℂ Φ) ((fderiv ℂ (fderiv ℂ Φ) a).restrictScalars ℝ) (a + rl L 0) := by
      rw [hG0]; exact ((hol2 hU hΦ).differentiableAt (hU.mem_nhds ha)).hasFDerivAt.restrictScalars ℝ
    exact (reR L).hasFDerivAt.comp 0 (h1.comp 0 (hG 0))
  have hf : (fderiv ℝ fun η => (Φ (a + rl L η)).re) =ᶠ[𝓝 0] fun η => reR L (fderiv ℂ Φ (a + rl L η)) := hd.mono fun η h => h.fderiv
  have hC : C2 (fun η => (Φ (a + rl L η)).re) := ⟨hd.mono fun η h => h.differentiableAt, (hd2.congr_of_eventuallyEq hf).differentiableAt⟩
  obtain ⟨c1, c2, c3⟩ := hC.congr (ψ := φ) (h.mono fun η hη => hη.symm)
  refine ⟨c1, fun u => ?_, fun u u' => ?_⟩
  · rw [c2]; unfold dv1 d1
    rw [hf.eq_of_nhds, hG0, reR_apply, rl_single]
  · rw [c3]; unfold dv2 d2
    rw [(hd2.congr_of_eventuallyEq hf).fderiv]
    show ((fderiv ℂ (fderiv ℂ Φ) a (rl L (Pi.single u 1))) (rl L (Pi.single u' 1))).re = _
    rw [rl_single, rl_single]

/-! ## coefficients -/

/-- a holomorphic function of one variable with a remainder of third order. -/
theorem jet2 {g g₁ : ℂ → ℂ} {g₂ A B C : ℂ} {K r₀ : ℝ} (hr : 0 < r₀) (hK : 0 ≤ K) (h : ∀ r : ℂ, ‖r‖ ≤ r₀ → ‖g r - (A + r * B + r ^ 2 * C)‖ ≤ K * ‖r‖ ^ 3) (h1 : ∀ r : ℂ, ‖r‖ < r₀ → HasDerivAt g (g₁ r) r) (h2 : HasDerivAt g₁ g₂ 0) : g₁ 0 = B ∧ g₂ = 2 * C := by
  set H : ℂ → ℂ := fun r => g r - (A + r * B + r ^ 2 * C) with hH
  have hp : ∀ r : ℂ, HasDerivAt (fun r : ℂ => A + r * B + r ^ 2 * C) (B + 2 * r * C) r := fun r => by
    have a1 : HasDerivAt (fun r : ℂ => r * B) B r := by simpa using (hasDerivAt_id r).mul_const B
    have a2 : HasDerivAt (fun r : ℂ => r ^ 2 * C) (2 * r * C) r := by simpa using (hasDerivAt_pow 2 r).mul_const C
    exact (a1.const_add A).add a2
  have hd : ∀ r : ℂ, ‖r‖ < r₀ → HasDerivAt H (g₁ r - (B + 2 * r * C)) r := fun r hr => (h1 r hr).sub (hp r)
  have hb : ∀ r : ℂ, ‖r‖ ≤ r₀ → ‖H r‖ ≤ K * ‖r‖ ^ 3 := h
  have e0 : H 0 = 0 := by have := hb 0 (by rw [norm_zero]; exact hr.le); rw [norm_zero] at this; exact norm_le_zero_iff.1 (by simpa using this)
  have hO : H =O[𝓝 0] fun r => ‖r - 0‖ ^ 3 := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hr] with r hr'
    rw [sub_zero, norm_pow, norm_norm]; exact hb r (mem_closedBall_zero_iff.1 hr')
  have e1 : g₁ 0 - (B + 2 * 0 * C) = 0 := (hd 0 (by rw [norm_zero]; exact hr)).unique (by simpa using (hO.hasFDerivAt (𝕜 := ℂ) (by norm_num)).hasDerivAt)
  have e1' : g₁ 0 = B := by linear_combination e1
  have hO2 : (fun r => g₁ r - (B + 2 * r * C)) =O[𝓝 0] fun r => ‖r - 0‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (8 * K) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hr)] with r hr'
    rw [mem_ball_zero_iff] at hr'
    rw [sub_zero, norm_pow, norm_norm]
    by_cases hr0 : r = 0
    · subst hr0; rw [e1, norm_zero]; simp
    · have hrn : 0 < ‖r‖ := norm_pos_iff.2 hr0
      have hs : ∀ z ∈ Metric.sphere r ‖r‖, ‖H z‖ ≤ K * (2 * ‖r‖) ^ 3 := fun z hz => by
        have h3 : ‖z‖ ≤ 2 * ‖r‖ := by
          have := norm_add_le (z - r) r
          rw [sub_add_cancel, mem_sphere_iff_norm.1 hz] at this; linarith
        exact (hb z (by linarith)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 3) hK)
      have h4 : DiffContOnCl ℂ H (Metric.ball r ‖r‖) := by
        refine DifferentiableOn.diffContOnCl fun z hz => (hd z ?_).differentiableAt.differentiableWithinAt
        rw [closure_ball r hrn.ne', mem_closedBall_iff_norm] at hz
        have := norm_add_le (z - r) r
        rw [sub_add_cancel] at this; linarith
      have h5 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrn h4 hs
      rw [(hd r (by linarith)).deriv] at h5
      refine h5.trans (le_of_eq ?_)
      field_simp; ring
  have h6 : HasDerivAt (fun r => g₁ r - (B + 2 * r * C)) (g₂ - 2 * C) 0 := by
    have a2 : HasDerivAt (fun r : ℂ => B + 2 * r * C) (2 * C) 0 := by
      have := (((hasDerivAt_id (0 : ℂ)).const_mul 2).mul_const C).const_add B
      simpa using this
    exact h2.sub a2
  have e2 := h6.unique (by simpa using (hO2.hasFDerivAt (𝕜 := ℂ) (by norm_num)).hasDerivAt)
  exact ⟨e1', by linear_combination e2⟩

/-- **the derivatives at 0 are the coefficients.** -/
theorem coef_der {c : (L → ℕ) → ℂ} {Φ : (L → ℂ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (H : ∀ v : L → ℂ, (∀ u, ‖v u‖ < ρ) → HasSum (fun α => c α * ∏ u, v u ^ α u) (Φ v)) {U : Set (L → ℂ)} (hU : IsOpen U) (h0 : (0 : L → ℂ) ∈ U) (hΦ : DifferentiableOn ℂ Φ U) :
    (∀ u, d1 Φ 0 u = c (ex1 u)) ∧ ∀ u u', d2 Φ 0 u u' = (if u = u' then (2 : ℂ) else 1) * c (ex2 u u') := by
  have ray : ∀ y : L → ℂ, fderiv ℂ Φ 0 y = ∑ u, c (ex1 u) * y u ∧ fderiv ℂ (fderiv ℂ Φ) 0 y y = ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * c (ex2 u u') * (y u * y u') := fun y => by
    obtain ⟨r₀, K, hr₀, hK, h⟩ := OnS.ray3 hρ H y
    have hl : ∀ r : ℂ, HasDerivAt (fun r : ℂ => r • y) y r := fun r => by simpa using (hasDerivAt_id r).smul_const y
    have hc : ContinuousAt (fun r : ℂ => r • y) 0 := (hl 0).continuousAt
    have h1 : ∀ᶠ r in 𝓝 (0 : ℂ), r • y ∈ U := hc.eventually_mem (by rw [zero_smul]; exact hU.mem_nhds h0)
    obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have a1 : ∀ r : ℂ, ‖r‖ < min r₀ r₁ → HasDerivAt (fun r : ℂ => Φ (r • y)) (fderiv ℂ Φ (r • y) y) r := fun r hr => by
      have h3 := h2 r (mem_ball_zero_iff.2 (hr.trans_le (min_le_right _ _)))
      exact (hΦ.differentiableAt (hU.mem_nhds h3)).hasFDerivAt.comp_hasDerivAt r (hl r)
    have a2 : HasDerivAt (fun r : ℂ => fderiv ℂ Φ (r • y) y) (fderiv ℂ (fderiv ℂ Φ) 0 y y) 0 := by
      have h4 : HasFDerivAt (fderiv ℂ Φ) (fderiv ℂ (fderiv ℂ Φ) 0) ((0 : ℂ) • y) := by rw [zero_smul]; exact ((hol2 hU hΦ).differentiableAt (hU.mem_nhds h0)).hasFDerivAt
      have h5 := h4.comp_hasDerivAt (0 : ℂ) (hl 0)
      simpa using h5.clm_apply (hasDerivAt_const (0 : ℂ) y)
    obtain ⟨b1, b2⟩ := jet2 (lt_min hr₀ hr₁) hK (fun r hr => h r (hr.trans (min_le_left _ _))) a1 a2
    rw [zero_smul] at b1
    refine ⟨b1, ?_⟩
    rw [b2, ← mul_assoc]; norm_num
  refine ⟨fun u => ?_, fun u u' => ?_⟩
  · unfold d1
    rw [(ray _).1, Finset.sum_eq_single u (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) fun h => absurd (Finset.mem_univ u) h, Pi.single_eq_same, mul_one]
  · have hsym : ∀ y z, fderiv ℂ (fderiv ℂ Φ) 0 y z = fderiv ℂ (fderiv ℂ Φ) 0 z y := fun y z =>
      second_derivative_symmetric_of_eventually (f' := fderiv ℂ Φ) ((hU.eventually_mem h0).mono fun v hv => (hΦ.differentiableAt (hU.mem_nhds hv)).hasFDerivAt) ((hol2 hU hΦ).differentiableAt (hU.mem_nhds h0)).hasFDerivAt y z
    set E : L → L → ℂ := fun u u' => (if u = u' then (2 : ℂ) else 1) * c (ex2 u u') with hE
    have hEs : ∀ u u', E u u' = E u' u := fun u u' => by
      rw [hE]; dsimp only
      rw [SeP.ex2_comm u u']
      congr 1
      exact if_congr eq_comm rfl rfl
    have ev : ∀ (a b : L), ∑ u, ∑ u', E u u' * ((Pi.single a 1 + Pi.single b 1 : L → ℂ) u * (Pi.single a 1 + Pi.single b 1 : L → ℂ) u') = E a a + E a b + E b a + E b b := by
      intro a b
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
      ring
    have ev1 : ∀ a : L, ∑ u, ∑ u', E u u' * ((Pi.single a 1 : L → ℂ) u * (Pi.single a 1 : L → ℂ) u') = E a a := by
      intro a
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
    have h1 := (ray (Pi.single u 1 + Pi.single u' 1)).2
    have h2 := (ray (Pi.single u 1)).2
    have h3 := (ray (Pi.single u' 1)).2
    rw [ev] at h1
    rw [ev1] at h2 h3
    rw [map_add (fderiv ℂ (fderiv ℂ Φ) 0), _root_.add_apply, map_add, map_add, h2, h3, hsym (Pi.single u' 1) (Pi.single u 1), hEs u' u] at h1
    unfold d2
    have h5 : (2 : ℂ) * fderiv ℂ (fderiv ℂ Φ) 0 (Pi.single u 1) (Pi.single u' 1) = 2 * E u u' := by linear_combination h1
    exact mul_left_cancel₀ (by norm_num) h5

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 5: norms of the derivatives; Taylor in one variable; amplified systems -/

open Finset MeasureTheory
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

variable {Q L : Type} [Fintype L] {s : Sys Q}

theorem supp1 (u : L) : (univ.filter fun v => ex1 u v ≠ 0) = {u} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ex1, Pi.single_apply]
  split_ifs with h <;> simp [h]
theorem supp2 (u u' : L) : (univ.filter fun v => ex2 u u' v ≠ 0) = {u, u'} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, ex2, Pi.add_apply, Pi.single_apply]
  split_ifs with h h' h' <;> simp [h, h']
theorem deg1 (u : L) : ∑ v, ex1 u v = 1 := by simp [ex1, Pi.single_apply]
theorem deg2 (u u' : L) : ∑ v, ex2 u u' v = 2 := by simp [ex2, Pi.single_apply, Finset.sum_add_distrib]

/-- **the norms of the first and second derivatives**, at any base point of the inner half of the discs. -/
theorem der_NB {w : Wts Q L} {R R' B : ℝ} (hR' : 0 < R') (hRR : R' < R) {Φ : (L → ℂ) → s.Om → ℂ} (hΦ : ∀ ω, DifferentiableOn ℂ (fun v => Φ v ω) (Metric.ball 0 R)) {x : Q} (hB : (s.prod w.discs).NB x (fun ω => Φ (discV w R' ω) (fstO ω)) B)
    {a : L → ℂ} (ha : ∀ u, ‖a u‖ ≤ R' / 2) :
    (∀ u, s.NB x (fun ω => d1 (fun v => Φ v ω) a u) (4 * B / (R' * w.wt x {u}))) ∧ ∀ u u', s.NB x (fun ω => d2 (fun v => Φ v ω) a u u') (32 * B / (R' ^ 2 * w.wt x {u, u'})) := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hRc : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
  have han : ‖a‖ ≤ R' / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 ha
  -- recentred
  set Ψ : (L → ℂ) → s.Om → ℂ := fun v ω => Φ (a + v) ω with hΨ
  have hΨd : ∀ ω, DifferentiableOn ℂ (fun v => Ψ v ω) (Metric.ball 0 (R - R' / 2)) := fun ω => by
    refine (hΦ ω).comp (differentiable_id.const_add a).differentiableOn fun v hv => ?_
    rw [mem_ball_zero_iff] at hv ⊢
    have := norm_add_le a v
    show ‖a + v‖ < R
    linarith
  have hΨB : (s.prod w.discs).NB x (fun ω => Ψ (discV w (R' / 2) ω) (fstO ω)) B := by
    refine (TaP.NB_sub hB fun j => match j with
      | Sum.inl j => fun t => t
      | Sum.inr u => fun t => (⟨a u / R' + (show Disc from t).1 / 2, by
          have h1 := (show Disc from t).2
          refine (norm_add_le _ _).trans ?_
          rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hR'.le]
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          have h3 : ‖a u‖ / R' ≤ 1 / 2 := by rw [div_le_iff₀ hR']; have := ha u; linarith
          rw [h2]; linarith⟩ : Disc)).congr fun ω => ?_
    show Φ (a + discV w (R' / 2) ω) (fstO ω) = Φ _ (fstO ω)
    congr 1
    funext u
    show a u + ((R' / 2 : ℝ) : ℂ) * (show Disc from sndO ω u).1 = (R' : ℂ) * (a u / R' + (show Disc from sndO ω u).1 / 2)
    push_cast; field_simp
  obtain ⟨c, -, hcb, hcs⟩ := taylorNB s w x (R - R' / 2) (R' / 2) B (by positivity) (by linarith) Ψ hΨd hΨB
  have hU : IsOpen (Metric.ball (0 : L → ℂ) (R - R' / 2)) := Metric.isOpen_ball
  have h0 : (0 : L → ℂ) ∈ Metric.ball (0 : L → ℂ) (R - R' / 2) := Metric.mem_ball_self (by linarith)
  have hcd := fun ω => coef_der (c := fun α => c α ω) (Φ := fun v => Ψ v ω) (half_pos hR') (fun v hv => hcs v hv ω) hU h0 (hΨd ω)
  have hsh : ∀ ω, fderiv ℂ (fun v => Ψ v ω) = fun v => fderiv ℂ (fun v => Φ v ω) (a + v) := fun ω => funext fun v => by rw [← fderiv_comp_add_left]
  have e1 : ∀ ω u, d1 (fun v => Φ v ω) a u = c (ex1 u) ω := fun ω u => by
    rw [← (hcd ω).1 u]; unfold d1; rw [hsh]; simp only [add_zero]
  have e2 : ∀ ω u u', d2 (fun v => Φ v ω) a u u' = (if u = u' then (2 : ℂ) else 1) * c (ex2 u u') ω := fun ω u u' => by
    rw [← (hcd ω).2 u u']; unfold d2; rw [hsh]
    have := fderiv_comp_add_left (𝕜 := ℂ) (f := fderiv ℂ (fun v => Φ v ω)) (x := 0) a
    rw [this, add_zero]
  refine ⟨fun u => ?_, fun u u' => ?_⟩
  · refine ((hcb (ex1 u)).congr fun ω => e1 ω u).mono (le_of_eq ?_)
    rw [supp1, deg1, Finset.card_singleton]
    have hw : 0 < w.wt x {u} := zero_lt_one.trans_le (w.one_le _ _)
    field_simp; ring
  · refine (((hcb (ex2 u u')).const_mul (if u = u' then (2 : ℂ) else 1)).congr fun ω => e2 ω u u').mono ?_
    rw [supp2, deg2]
    have hw : 0 < w.wt x {u, u'} := zero_lt_one.trans_le (w.one_le _ _)
    have h1 : ‖(if u = u' then (2 : ℂ) else 1)‖ ≤ 2 := by split_ifs <;> norm_num
    have h2 : (2 : ℝ) ^ ({u, u'} : Finset L).card ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (Finset.card_le_two)
    calc _ ≤ 2 * (2 ^ 2 * B / ((R' / 2) ^ 2 * w.wt x {u, u'})) := by
          refine mul_le_mul h1 ?_ (by positivity) (by norm_num)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hB0) (by positivity)
      _ = _ := by field_simp; ring

/-- **Taylor in one variable, in the norms**: value at 1 without the orders 0 and 1. -/
theorem tay1 {f : ℂ → s.Om → ℂ} {T T₁ B : ℝ} (hT : 2 ≤ T) (hTT : T < T₁) (hf : ∀ ω, DifferentiableOn ℂ (fun t => f t ω) (Metric.ball 0 T₁)) {x : Q} (hB : ∀ t : ℂ, ‖t‖ ≤ T → s.NB x (f t) B) :
    s.NB x (fun ω => f 1 ω - f 0 ω - deriv (fun t => f t ω) 0) (2 * B / T ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hB0 : 0 ≤ B := (hB 0 (by rw [norm_zero]; exact hT0.le)).nonneg
  have hcl : ∀ ω, DiffContOnCl ℂ (fun t => f t ω) (Metric.ball 0 T) := fun ω => by
    refine DifferentiableOn.diffContOnCl ((hf ω).mono ?_)
    rw [closure_ball _ hT0.ne']; exact Metric.closedBall_subset_ball hTT
  have hcs : ∀ ω, ContinuousOn (fun t => f t ω) (Metric.sphere 0 T) := fun ω => (hf ω).continuousOn.mono fun z hz => by
    rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball, hz]; exact hTT
  have hsn : ∀ z ∈ Metric.sphere (0 : ℂ) T, z ≠ 0 ∧ z - 1 ≠ 0 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨fun h => by rw [h, norm_zero] at hz; linarith, fun h => ?_⟩
    rw [sub_eq_zero.1 h, norm_one] at hz; linarith
  -- the integrand
  set G : ℂ → s.Om → ℂ := fun z ω => (z ^ 2 * (z - 1))⁻¹ * f z ω with hG
  have key : ∀ ω, f 1 ω - f 0 ω - deriv (fun t => f t ω) 0 = (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, T), G z ω := fun ω => by
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have i1 := (hcl ω).circleIntegral_sub_inv_smul (w := 1) (by rw [mem_ball_zero_iff, norm_one]; linarith)
    have i0 := (hcl ω).circleIntegral_sub_inv_smul (w := 0) (Metric.mem_ball_self hT0)
    have i2 := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable (f := fun t => f t ω) Metric.isOpen_ball (show Metric.closedBall (0 : ℂ) T ⊆ Metric.ball 0 T₁ from Metric.closedBall_subset_ball hTT) (hf ω) (Metric.mem_ball_self hT0)
    have ci : ∀ h : ℂ → ℂ, ContinuousOn h (Metric.sphere 0 T) → CircleIntegrable (fun z => h z * f z ω) 0 T := fun h hh => (hh.mul (hcs ω)).circleIntegrable hT0.le
    have c1 : ContinuousOn (fun z : ℂ => (z - 1)⁻¹) (Metric.sphere 0 T) := (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => (hsn z hz).2
    have c0 : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (Metric.sphere 0 T) := (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => by simpa using (hsn z hz).1
    have c2 : ContinuousOn (fun z : ℂ => ((z - 0) ^ 2)⁻¹) (Metric.sphere 0 T) := ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun z hz => by simpa using (hsn z hz).1
    have e : ∮ z in C(0, T), G z ω = (∮ z in C(0, T), (z - 1)⁻¹ * f z ω) - (∮ z in C(0, T), (z - 0)⁻¹ * f z ω) - ∮ z in C(0, T), ((z - 0) ^ 2)⁻¹ * f z ω := by
      have k0 : CircleIntegrable (fun z => (z - 1)⁻¹ * f z ω - (z - 0)⁻¹ * f z ω) 0 T := (ci _ c1).sub (ci _ c0)
      rw [← circleIntegral.integral_sub (ci _ c1) (ci _ c0), ← circleIntegral.integral_sub k0 (ci _ c2)]
      refine circleIntegral.integral_congr hT0.le fun z hz => ?_
      obtain ⟨h1, h2⟩ := hsn z hz
      show (z ^ 2 * (z - 1))⁻¹ * f z ω = (z - 1)⁻¹ * f z ω - (z - 0)⁻¹ * f z ω - ((z - 0) ^ 2)⁻¹ * f z ω
      rw [sub_zero]; field_simp; ring
    simp only [smul_eq_mul] at i1 i0 i2
    have i2' : ∮ z in C(0, T), ((z - 0) ^ 2)⁻¹ * f z ω = (2 * Real.pi * Complex.I) * deriv (fun t => f t ω) 0 := by
      rw [← i2, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    rw [e, i1, i0, i2']
    field_simp
  -- the bound of the integrand
  have hbd : ∀ θ : ℝ, s.NB x (fun ω => deriv (circleMap 0 T) θ • G (circleMap 0 T θ) ω) (T * ((T ^ 2 * (T - 1))⁻¹ * B)) := fun θ => by
    have hz : ‖circleMap 0 T θ‖ = T := by simp [circleMap, abs_of_pos hT0]
    have h1 := ((hB _ hz.le).const_mul ((circleMap 0 T θ ^ 2 * (circleMap 0 T θ - 1))⁻¹)).const_mul (deriv (circleMap 0 T) θ)
    refine h1.mono ?_
    have h2 : ‖deriv (circleMap 0 T) θ‖ = T := by rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]; exact hz
    rw [h2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB0) hT0.le
    rw [norm_inv, norm_mul, norm_pow, hz]
    have h3 : T - 1 ≤ ‖circleMap 0 T θ - 1‖ := by
      have := norm_sub_norm_le (circleMap 0 T θ) 1
      rwa [hz, norm_one] at this
    exact inv_anti₀ (mul_pos (by positivity) (by linarith)) (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hint := (nbLimit s x).2.1 (fun θ ω => deriv (circleMap 0 T) θ • G (circleMap 0 T θ) ω) (fun _ => T * ((T ^ 2 * (T - 1))⁻¹ * B)) 0 (2 * Real.pi) (by positivity) (fun ω => by
      refine Continuous.continuousOn ?_
      have hm : Continuous (circleMap (0 : ℂ) T) := continuous_circleMap 0 T
      have h1 : Continuous fun θ => f (circleMap 0 T θ) ω := (hcs ω).comp_continuous hm fun θ => circleMap_mem_sphere 0 hT0.le θ
      have h2 : Continuous fun θ => (circleMap 0 T θ ^ 2 * (circleMap 0 T θ - 1))⁻¹ := Continuous.inv₀ ((hm.pow 2).mul (hm.sub continuous_const)) fun θ => by
        obtain ⟨h1, h2⟩ := hsn _ (circleMap_mem_sphere 0 hT0.le θ)
        exact mul_ne_zero (pow_ne_zero _ h1) h2
      have h3 : Continuous fun θ => deriv (circleMap (0 : ℂ) T) θ := by simp only [deriv_circleMap]; exact hm.mul continuous_const
      exact h3.smul (h2.mul h1)) continuousOn_const fun θ _ => hbd θ
  refine ((hint.const_mul (2 * Real.pi * Complex.I)⁻¹).congr fun ω => key ω).mono ?_
  rw [intervalIntegral.integral_const, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, sub_zero, smul_eq_mul]
  have hpi := Real.pi_pos
  have h4 : ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ = 2 * Real.pi := by rw [Complex.norm_real, Real.norm_of_nonneg hpi.le]; norm_num
  rw [h4]
  have h5 : (2 * Real.pi)⁻¹ * (2 * Real.pi * (T * ((T ^ 2 * (T - 1))⁻¹ * B))) = B / (T * (T - 1)) := by
    have : T - 1 ≠ 0 := by linarith
    field_simp
  rw [h5, div_le_div_iff₀ (mul_pos hT0 (by linarith)) (by positivity)]
  nlinarith [mul_nonneg hB0 hT0.le]

/-! ## amplified systems -/

/-- all weights of nonempty sets multiplied by `lam ≥ 1`. -/
def amp (s : Sys Q) (lam : ℝ) (hl : 1 ≤ lam) : Sys Q where
  I := s.I
  fI := s.fI
  D := s.D
  wt := fun q T => if T = ∅ then 1 else lam * s.wt q T
  wt_empty := fun q => if_pos rfl
  one_le := fun q T => by
    split_ifs
    · exact le_rfl
    · exact one_le_mul_of_one_le_of_one_le hl (s.one_le q T)
  wt_mono := fun q S T h => by
    by_cases hS : S = ∅
    · rw [if_pos hS]
      split_ifs
      · exact le_rfl
      · exact one_le_mul_of_one_le_of_one_le hl (s.one_le q T)
    · have hT : T ≠ ∅ := fun hT => hS (Finset.subset_empty.1 (hT ▸ h))
      rw [if_neg hS, if_neg hT]
      exact mul_le_mul_of_nonneg_left (s.wt_mono q S T h) (by linarith)
  wt_union := fun q S T => by
    have h1 := s.one_le q S
    have h2 := s.one_le q T
    by_cases hS : S = ∅
    · subst hS; rw [Finset.empty_union, if_pos rfl, one_mul]
    · by_cases hT : T = ∅
      · subst hT; rw [Finset.union_empty, if_pos rfl, mul_one]
      · have hST : S ∪ T ≠ ∅ := fun h => hS (Finset.union_eq_empty.1 h).1
        rw [if_neg hS, if_neg hT, if_neg hST]
        have h3 := s.wt_union q S T
        have h4 : 0 ≤ s.wt q S * s.wt q T := by positivity
        calc lam * s.wt q (S ∪ T) ≤ lam * (s.wt q S * s.wt q T) := mul_le_mul_of_nonneg_left h3 (by linarith)
          _ ≤ lam * (lam * (s.wt q S * s.wt q T)) := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ lam - 1) h4]
          _ = _ := by ring

variable {lam : ℝ} {hl : 1 ≤ lam}

theorem amp_up {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : (amp s lam hl).NB q F (lam * B) := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  refine ⟨f, b, h1, h2, h3, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by linarith))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h1 T).1
  show (if T = ∅ then 1 else lam * s.wt q T) ≤ _
  split_ifs with hT
  · subst hT
    have h5 : lam * s.wt q (∅ : Finset s.I) = lam := by rw [s.wt_empty, mul_one]
    exact hl.trans_eq h5.symm
  · exact le_rfl

theorem amp_down {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : (amp s lam hl).NB q F B) (ω₀ : s.Om) : s.NB q (fun ω => F ω - F ω₀) (2 * B / lam) := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have hl0 : 0 < lam := by linarith
  refine ⟨fun T ω => f T ω - f T ω₀, fun T => if T = ∅ then 0 else 2 * b T, fun T => ⟨?_, fun ω ω' hω => ?_⟩, fun T ω => ?_, fun ω => ?_, ?_⟩
  · show 0 ≤ (if T = ∅ then (0 : ℝ) else 2 * b T)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (h1 T).1
  · show f T ω - f T ω₀ = f T ω' - f T ω₀
    rw [(h1 T).2 ω ω' hω]
  · show ‖f T ω - f T ω₀‖ ≤ (if T = ∅ then (0 : ℝ) else 2 * b T)
    split_ifs with hT
    · rw [(h1 T).2 ω ω₀ fun i hi => by rw [hT] at hi; exact absurd hi (Finset.notMem_empty i), sub_self, norm_zero]
    · exact (norm_sub_le _ _).trans (by have a := h2 T ω; have b := h2 T ω₀; linarith)
  · show F ω - F ω₀ = ∑ T, (f T ω - f T ω₀)
    exact (congrArg₂ (· - ·) (h3 ω) (h3 ω₀)).trans (Finset.sum_sub_distrib _ _).symm
  · rw [le_div_iff₀ hl0, Finset.sum_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    show s.wt q T * (if T = ∅ then 0 else 2 * b T) * lam ≤ 2 * ((if T = ∅ then 1 else lam * s.wt q T) * b T)
    split_ifs with hT
    · have := (h1 T).1; rw [mul_zero, zero_mul]; linarith
    · exact le_of_eq (by ring)

theorem amp_lip {d : Q → Q → ℕ} {g : ℝ} (hg : 0 ≤ g) (h : s.Lip d 1 g) : (amp s lam hl).Lip d 1 g := fun q q' T => by
  show (if T = ∅ then 1 else lam * s.wt q T) ≤ 1 * Real.exp (g * (d q q' : ℝ)) * (if T = ∅ then 1 else lam * s.wt q' T)
  split_ifs with hT
  · rw [one_mul, mul_one]; exact Real.one_le_exp (by positivity)
  · have := mul_le_mul_of_nonneg_left (h q q' T) (by linarith : (0 : ℝ) ≤ lam)
    linarith

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 6: the data of a step with labels, in the gauge of a reference of the height `h` -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (foF dZ dZ' dA dph dT0 Cm8 Rf rhoC pw_step)

variable {M N h : ℕ} [NeZero M]

/-- the phase between the reference and the labels, and its partner. -/
def mu [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (x : Si (side M (h + 1))) : ℂ :=
  Complex.exp (-Complex.I * lam (bl (n := side M h) x)) * Complex.exp (-Complex.I * phs N h (foF p h t F (bl (n := side M h) x)).α x)
def mu' [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (x : Si (side M (h + 1))) : ℂ :=
  Complex.exp (Complex.I * lam (bl (n := side M h) x)) * Complex.exp (Complex.I * phs N h (foF p h t F (bl (n := side M h) x)).α x)

/-- the displacements in the ball. -/
def Dza [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1) :=
  dgL (fun x => if dT x z ≤ r then mu p h t F lam x else 0) ∘ₗ TaP.dsZL (n := side M h) (p.ep h)
def Dza' [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1) :=
  dgL (fun x => if dT x z ≤ r then mu' p h t F lam x else 0) ∘ₗ TaP.dsZL' (n := side M h) (p.ep h)
def Dba (p : Par M N) (h : ℕ) (z : Si (side M (h + 1))) (r : ℕ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Bf M (h + 1) :=
  dgL (fun b : Bo (side M (h + 1)) => if dT b.1 z ≤ r ∧ dT (b.1 + ev _ b.2) z ≤ r then (1 : ℂ) else 0) ∘ₗ TaP.dsBL (n := side M h) (p.ep h)
/-- the displacements everywhere. -/
def Dzf [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1) := dgL (mu p h t F lam) ∘ₗ TaP.dsZL (n := side M h) (p.ep h)
def Dzf' [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1) := dgL (mu' p h t F lam) ∘ₗ TaP.dsZL' (n := side M h) (p.ep h)
def Dbf (p : Par M N) (h : ℕ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Bf M (h + 1) := TaP.dsBL (n := side M h) (p.ep h)

/-- the data of the centre in the ball, those of the reference outside. -/
def ba [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) : Sc M (h + 1) := F.dat (h + 1) p.x₀ + dZ p h t F lam z r fun _ => 0
def ba' [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) : Sc M (h + 1) := F.dat' (h + 1) p.x₀ + dZ' p h t F lam z r fun _ => 0
def bA [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (z : Si (side M (h + 1))) (r : ℕ) : Bf M (h + 1) := Qb N (h + 1) F.α + dA p h t F z r fun _ => 0

theorem dsZ0 {n : ℕ} (ε : ℝ) (x : Si (5 * n)) : dsZ (n := n) ε (fun _ => ((0 : ℝ) : ℂ)) x = 0 := by simp [dsZ]
theorem dsZ0' {n : ℕ} (ε : ℝ) (x : Si (5 * n)) : dsZ' (n := n) ε (fun _ => ((0 : ℝ) : ℂ)) x = 0 := by simp [dsZ']

variable {p : Par M N}

theorem Dza_ap [LamR] (t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) (v : Lb (side M h) → ℂ) (x : Si (side M (h + 1))) :
    (Dza p h t F lam z r v) x = (if dT x z ≤ r then mu p h t F lam x else 0) * TaP.dsZL (n := side M h) (p.ep h) v x := rfl
theorem Dza'_ap [LamR] (t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) (v : Lb (side M h) → ℂ) (x : Si (side M (h + 1))) :
    (Dza' p h t F lam z r v) x = (if dT x z ≤ r then mu' p h t F lam x else 0) * TaP.dsZL' (n := side M h) (p.ep h) v x := rfl
theorem Dba_ap (z : Si (side M (h + 1))) (r : ℕ) (v : Lb (side M h) → ℂ) (b : Bo (side M (h + 1))) :
    (Dba p h z r v) b = (if dT b.1 z ≤ r ∧ dT (b.1 + ev _ b.2) z ≤ r then (1 : ℂ) else 0) * TaP.dsBL (n := side M h) (p.ep h) v b := rfl

/-- the data are the sum of a base and a linear part. -/
theorem ba_add [LamR] {t : ℕ} (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) (L : Lb (side M h) → ℝ) :
    (ba p h t F lam z r + Dza p h t F lam z r fun u => (L u : ℂ)) = F.dat (h + 1) p.x₀ + dZ p h t F lam z r L ∧
    (ba' p h t F lam z r + Dza' p h t F lam z r fun u => (L u : ℂ)) = F.dat' (h + 1) p.x₀ + dZ' p h t F lam z r L ∧
    (bA p h t F z r + Dba p h z r fun u => (L u : ℂ)) = Qb N (h + 1) F.α + dA p h t F z r L := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun b => ?_⟩
  · show F.dat (h + 1) p.x₀ x + dZ p h t F lam z r (fun _ => 0) x + (if dT x z ≤ r then mu p h t F lam x else 0) * dsZ (n := side M h) (p.ep h) (fun u => (L u : ℂ)) x = F.dat (h + 1) p.x₀ x + dZ p h t F lam z r L x
    have h0 : dsZ (n := side M h) (p.ep h) (fun _ => ((0 : ℝ) : ℂ)) x = 0 := dsZ0 (n := side M h) _ _
    unfold dZ mu
    by_cases hx : dT x z ≤ r
    · simp only [if_pos hx, h0]; ring
    · simp only [if_neg hx]; ring
  · show F.dat' (h + 1) p.x₀ x + dZ' p h t F lam z r (fun _ => 0) x + (if dT x z ≤ r then mu' p h t F lam x else 0) * dsZ' (n := side M h) (p.ep h) (fun u => (L u : ℂ)) x = F.dat' (h + 1) p.x₀ x + dZ' p h t F lam z r L x
    have h0 : dsZ' (n := side M h) (p.ep h) (fun _ => ((0 : ℝ) : ℂ)) x = 0 := dsZ0' (n := side M h) _ _
    unfold dZ' mu'
    by_cases hx : dT x z ≤ r
    · simp only [if_pos hx, h0]; ring
    · simp only [if_neg hx]; ring
  · show Qb N (h + 1) F.α b + dA p h t F z r (fun _ => 0) b + (if dT b.1 z ≤ r ∧ dT (b.1 + ev _ b.2) z ≤ r then (1 : ℂ) else 0) * dsB (n := side M h) (p.ep h) (fun u => (L u : ℂ)) b = Qb N (h + 1) F.α b + dA p h t F z r L b
    have h0 : dsB (n := side M h) (p.ep h) (fun _ => ((0 : ℝ) : ℂ)) b = 0 := TyR.dsB_zero (n := side M h) _ _
    unfold dA
    by_cases hx : dT b.1 z ≤ r ∧ dT (b.1 + ev _ b.2) z ≤ r
    · simp only [if_pos hx, h0]; ring
    · simp only [if_neg hx]; ring

variable [LamR]
variable {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ} {s : Sys (Si (side M N))}

/-- the phases in the norms. -/
theorem mu_NB (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (x : Si (side M N)) :
    s.NB x (fun ω => mu p h t (F ω) lam (prj N (h + 1) x)) (11 / 10) ∧ s.NB x (fun ω => mu' p h t (F ω) lam (prj N (h + 1) x)) (11 / 10) := by
  have a1 := AdS.phs_foF_NB C hs hF x
  have hup : prj N h x = bl (n := side M h) (prj N (h + 1) x) := EnG.prj_step C.B.hh x
  rw [hup] at a1
  have a2 := (a1.const_mul (-Complex.I)).exp
  have a3 := (a1.const_mul Complex.I).exp
  rw [norm_neg, Complex.norm_I, one_mul] at a2
  rw [Complex.norm_I, one_mul] at a3
  refine ⟨((a2.const_mul (Complex.exp (-Complex.I * lam (bl (n := side M h) (prj N (h + 1) x))))).mono ?_), (a3.const_mul (Complex.exp (Complex.I * lam (bl (n := side M h) (prj N (h + 1) x))))).mono ?_⟩
  · rw [CoP.nexp, one_mul]; exact C.hE
  · rw [CoP.nexp', one_mul]; exact C.hE

/-- the size of all data: reference, difference of the folded solutions, labels in the discs. -/
def tau6 (k : MinC) (gM Cd Cc c ρ : ℝ) (Rc : ℕ) : ℝ := Cd * c + 100 * rhoC k gM Cd Cc c Rc + 2 * (12 * 3 ^ 9 * ρ)

section
variable {gL ρ : ℝ} {hgL : 0 ≤ gL}

/-- the weights of the labels. -/
abbrev wL (hh : h < N) (gL : ℝ) (hgL : 0 ≤ gL) : Wts (Si (side M N)) (Lb (side M h)) := TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL

/-- **the sizes of the data**, in the ball and everywhere, and their difference. -/
theorem dat_all (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r : ℕ) (hgL1 : gL ≤ 1) (hρ : 0 < ρ) :
    DBd N (h + 1) (s.prod (wL C.B.hh gL hgL).discs) (fun v => ba p h t (F (fstO v)) lam z r + Dza p h t (F (fstO v)) lam z r (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v))
      (fun v => ba' p h t (F (fstO v)) lam z r + Dza' p h t (F (fstO v)) lam z r (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v))
      (fun v => bA p h t (F (fstO v)) z r + Dba p h z r (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (tau6 k gM Cd Cc c ρ Rc) ∧
    DBd N (h + 1) (s.prod (wL C.B.hh gL hgL).discs) (fun v => (F (fstO v)).dat (h + 1) p.x₀ + Dzf p h t (F (fstO v)) lam (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v))
      (fun v => (F (fstO v)).dat' (h + 1) p.x₀ + Dzf' p h t (F (fstO v)) lam (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v))
      (fun v => Qb N (h + 1) (F (fstO v)).α + Dbf p h (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (tau6 k gM Cd Cc c ρ Rc) ∧
    ∀ x, dT (prj N (h + 1) x) z ≤ r →
      (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => (ba p h t (F (fstO v)) lam z r + Dza p h t (F (fstO v)) lam z r (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x) -
        ((F (fstO v)).dat (h + 1) p.x₀ + Dzf p h t (F (fstO v)) lam (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x)) (100 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
      (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => (ba' p h t (F (fstO v)) lam z r + Dza' p h t (F (fstO v)) lam z r (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x) -
        ((F (fstO v)).dat' (h + 1) p.x₀ + Dzf' p h t (F (fstO v)) lam (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x)) (100 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
      ∀ μ, dT (prj N (h + 1) x + ev _ μ) z ≤ r →
        (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => (bA p h t (F (fstO v)) z r + Dba p h z r (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x, μ) -
          (Qb N (h + 1) (F (fstO v)).α + Dbf p h (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (prj N (h + 1) x, μ)) (100 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) := by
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
  have hD0 := AdS.dsp_DBd C hs hF lam z r (fun _ _ => 0) le_rfl (fun x _ => ⟨(CoP.nb0 x (by positivity)).congr fun ω => dsZ0 _ _, (CoP.nb0 x (by positivity)).congr fun ω => dsZ0' _ _, fun μ _ => (CoP.nb0 x (by positivity)).congr fun ω => TyR.dsB_zero (n := side M h) _ _⟩)
  have e0 : 100 * rhoC k gM Cd Cc c Rc + 11 / 10 * 0 = 100 * rhoC k gM Cd Cc c Rc := by ring
  rw [e0] at hD0
  have hstep := TaP.dbd_step (h := h) p C.B.e_pos C.B.hh hρ hgL hgL1 (le_refl (12 * 3 ^ 9 * ρ))
  set w := wL (M := M) C.B.hh gL hgL with hw
  set τ₁ : ℝ := 12 * 3 ^ 9 * ρ with hτ₁
  have hτ₁0 : 0 < τ₁ := by positivity
  -- the linear parts
  have lz := fun x => (NeP.fst_NB (s' := w.discs) (mu_NB C hs hF lam x).1).mul (NeP.snd_NB (s := s) (hstep.ζ_le x))
  have lz' := fun x => (NeP.fst_NB (s' := w.discs) (mu_NB C hs hF lam x).2).mul (NeP.snd_NB (s := s) (hstep.ζ'_le x))
  have lb := fun x μ => NeP.snd_NB (s := s) (hstep.a_le x μ)
  have hl : 11 / 10 * (τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1))) ≤ 2 * τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by nlinarith [mul_pos hτ₁0 hu]
  have hl2 : τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) ≤ 2 * τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by nlinarith [mul_pos hτ₁0 hu]
  have etau : ∀ A B D : ℝ, A ≤ Cd * c * (1 / 5 : ℝ) ^ (N - (h + 1)) → B ≤ 100 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1)) → D ≤ 2 * τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) → A + B + D ≤ tau6 k gM Cd Cc c ρ Rc * (1 / 5 : ℝ) ^ (N - (h + 1)) := fun A B D h1 h2 h3 => by
    unfold tau6; rw [← hτ₁]; linarith
  have h100 : 0 ≤ 100 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have h2t : 0 ≤ 2 * τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  refine ⟨⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩, ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩, fun x hx => ⟨?_, ?_, fun μ hμ => ?_⟩⟩
  · by_cases hx : dT (prj N (h + 1) x) z ≤ r
    · refine (((NeP.fst_NB (s' := w.discs) ((hd x 0).1.add (hD0.ζ_le x))).add (lz x)).congr fun v => ?_).mono (etau _ _ _ hdc le_rfl hl)
      rw [Pi.add_apply, Dza_ap, if_pos hx]; rfl
    · refine (((NeP.fst_NB (s' := w.discs) ((hd x 0).1.add (hD0.ζ_le x))).add (CoP.nb0 (s := s.prod w.discs) x h2t)).congr fun v => ?_).mono (etau _ _ _ hdc le_rfl le_rfl)
      rw [Pi.add_apply, Dza_ap, if_neg hx, zero_mul]; rfl
  · by_cases hx : dT (prj N (h + 1) x) z ≤ r
    · refine (((NeP.fst_NB (s' := w.discs) ((hd x 0).2.1.add (hD0.ζ'_le x))).add (lz' x)).congr fun v => ?_).mono (etau _ _ _ hdc le_rfl hl)
      rw [Pi.add_apply, Dza'_ap, if_pos hx]; rfl
    · refine (((NeP.fst_NB (s' := w.discs) ((hd x 0).2.1.add (hD0.ζ'_le x))).add (CoP.nb0 (s := s.prod w.discs) x h2t)).congr fun v => ?_).mono (etau _ _ _ hdc le_rfl le_rfl)
      rw [Pi.add_apply, Dza'_ap, if_neg hx, zero_mul]; rfl
  · by_cases hx : dT (prj N (h + 1) x) z ≤ r ∧ dT (prj N (h + 1) x + ev _ μ) z ≤ r
    · refine (((NeP.fst_NB (s' := w.discs) ((hd x μ).2.2.add (hD0.a_le x μ))).add (lb x μ)).congr fun v => ?_).mono (etau _ _ _ hdc le_rfl hl2)
      rw [Pi.add_apply, Dba_ap, if_pos hx, one_mul]; rfl
    · refine (((NeP.fst_NB (s' := w.discs) ((hd x μ).2.2.add (hD0.a_le x μ))).add (CoP.nb0 (s := s.prod w.discs) x h2t)).congr fun v => ?_).mono (etau _ _ _ hdc le_rfl le_rfl)
      rw [Pi.add_apply, Dba_ap, if_neg hx, zero_mul]; rfl
  · refine (((NeP.fst_NB (s' := w.discs) (hd x 0).1).add (lz x)).congr fun v => rfl).mono ?_
    have := etau _ _ _ hdc h100 hl; linarith
  · refine (((NeP.fst_NB (s' := w.discs) (hd x 0).2.1).add (lz' x)).congr fun v => rfl).mono ?_
    have := etau _ _ _ hdc h100 hl; linarith
  · refine (((NeP.fst_NB (s' := w.discs) (hd x μ).2.2).add (lb x μ)).congr fun v => rfl).mono ?_
    have := etau _ _ _ hdc h100 hl2; linarith
  · refine (NeP.fst_NB (s' := w.discs) (hD0.ζ_le x)).congr fun v => ?_
    show ((F (fstO v)).dat (h + 1) p.x₀ (prj N (h + 1) x) + dZ p h t (F (fstO v)) lam z r (fun _ => 0) (prj N (h + 1) x)) + (if dT (prj N (h + 1) x) z ≤ r then mu p h t (F (fstO v)) lam (prj N (h + 1) x) else 0) * _ - (_ + mu p h t (F (fstO v)) lam (prj N (h + 1) x) * _) = _
    rw [if_pos hx]; ring
  · refine (NeP.fst_NB (s' := w.discs) (hD0.ζ'_le x)).congr fun v => ?_
    show ((F (fstO v)).dat' (h + 1) p.x₀ (prj N (h + 1) x) + dZ' p h t (F (fstO v)) lam z r (fun _ => 0) (prj N (h + 1) x)) + (if dT (prj N (h + 1) x) z ≤ r then mu' p h t (F (fstO v)) lam (prj N (h + 1) x) else 0) * _ - (_ + mu' p h t (F (fstO v)) lam (prj N (h + 1) x) * _) = _
    rw [if_pos hx]; ring
  · refine (NeP.fst_NB (s' := w.discs) (hD0.a_le x μ)).congr fun v => ?_
    show (Qb N (h + 1) (F (fstO v)).α (prj N (h + 1) x, μ) + dA p h t (F (fstO v)) z r (fun _ => 0) (prj N (h + 1) x, μ)) + (if dT (prj N (h + 1) x) z ≤ r ∧ dT (prj N (h + 1) x + ev _ μ) z ≤ r then (1 : ℂ) else 0) * Dbf p h _ (prj N (h + 1) x, μ) - (Qb N (h + 1) (F (fstO v)).α (prj N (h + 1) x, μ) + Dbf p h _ (prj N (h + 1) x, μ)) = _
    rw [if_pos ⟨hx, hμ⟩]; ring

end

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 7: a local function at the configurations of a step, as a holomorphic function of the labels -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (foF dZ dZ' dA dph dT0 Cm8 Rf rhoC pw_step C7 Nr ang cx cuR pB)

attribute [local implicit_reducible] side

section
variable [LamR]
variable {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ} {s : Sys (Si (side M N))}

/-- the function at the folded data, and at the data of the displaced reference. -/
def Ph (p : Par M N) (h t : ℕ) (f : Si (side M (h + 1)) → FF M N → ℂ) (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r s₁ : ℕ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : ℂ :=
  f q (fo p (h + 1) s₁ q (ba p h t F lam z r + Dza p h t F lam z r v) (ba' p h t F lam z r + Dza' p h t F lam z r v) (bA p h t F z r + Dba p h z r v))
def Ps (p : Par M N) (h t : ℕ) (f : Si (side M (h + 1)) → FF M N → ℂ) (F : FF M N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : ℂ :=
  f q (sv p (h + 1) (F.dat (h + 1) p.x₀ + Dzf p h t F lam v) (F.dat' (h + 1) p.x₀ + Dzf' p h t F lam v) (Qb N (h + 1) F.α + Dbf p h v))

/-- the numbers of the height `h+1`. -/
structure N7 (p : Par M N) (k : MinC) (gM Cd Cc c ρ g' gL cf cb Cp c₂' : ℝ) (h Rc s₁ : ℕ) : Prop where
  B : Ba p k gM (h + 1)
  hcf : cf ≤ k.c₂
  hCp : 1 ≤ Cp
  hc₂ : c₂' ≤ k.c₂
  hcm : CmpL p.δ p.Mc gM k Cp c₂'
  cb0 : 0 < cb
  h1 : k.Cm * (9 * tau6 k gM Cd Cc c ρ Rc) ≤ cb
  h2 : Cp * cb ≤ c₂'
  h3 : Cp * cb ≤ cf
  h4 : p.x₀ * 5 ^ (N - (h + 1)) ≤ cb
  h5 : 100 * rhoC k gM Cd Cc c Rc ≤ cb
  rho : 0 < ρ
  rate : g' + gL ≤ 3 / 4 * gM
  gL1 : gL ≤ 1
  s1 : 1 ≤ s₁
  sn : 4 * s₁ + 4 ≤ side M (h + 1)

variable {ρ gL cf cb Cp c₂' BB : ℝ} {hgL : 0 ≤ gL} {s₁ : ℕ}

theorem sys_lab (hh : h < N) (hs : SysH N (h + 1) g' s) (hgL : 0 ≤ gL) : SysH N (h + 1) (g' + gL) (s.prod (wL (M := M) hh gL hgL).discs) := by
  have h1 : (wL (M := M) hh gL hgL).discs.Lip NewLeanP5.dT 1 (gL * (1 / 5 : ℝ) ^ (N - (h + 1))) := netWts_lip _ _ _ _ _ _
  have h2 := (prodNB s (wL (M := M) hh gL hgL).discs (MiP.lft (M := M) hh.le fun _ => 0)).2.2.2.1 NewLeanP5.dT 1 1 _ _ zero_le_one zero_le_one hs h1
  rw [one_mul, ← add_mul] at h2
  exact h2

/-- **the two functions**: holomorphic, bounded, close to each other. -/
theorem PhPs (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (Q : N7 p k gM Cd Cc c ρ g' gL cf cb Cp c₂' h Rc s₁) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) {f : Si (side M (h + 1)) → FF M N → ℂ}
    (hf : Loc p gM cf (h + 1) f BB) {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + s₁ ≤ r) :
    (∀ ω, DifferentiableOn ℂ (Ph p h t f (F ω) lam z r s₁ q) (Metric.ball 0 (2 * ρ / p.ek h)) ∧ DifferentiableOn ℂ (Ps p h t f (F ω) lam q) (Metric.ball 0 (2 * ρ / p.ek h))) ∧
    ∀ x, prj N (h + 1) x = q →
      (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => Ph p h t f (F (fstO v)) lam z r s₁ q (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) BB ∧
      (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => Ps p h t f (F (fstO v)) lam q (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) BB ∧
      ∀ R : ℕ, 2 * R ≤ s₁ → (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => Ps p h t f (F (fstO v)) lam q (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v) - Ph p h t f (F (fstO v)) lam z r s₁ q (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v))
        (Cp * BB * (Real.exp (-(gM / 4) * R) + 100 * rhoC k gM Cd Cc c Rc / cb)) := by
  obtain ⟨d1, d2, d3⟩ := dat_all (hgL := hgL) C hs hF lam z r Q.gL1 Q.rho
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
  have hτf : k.Cm * τ ≤ cf := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (Q.h1.trans hcbf)
  have hS := sys_lab C.B.hh hs hgL
  have hS' : SysH N (h + 1) (3 / 4 * gM) (s.prod (wL C.B.hh gL hgL).discs) := CoP.sys_mono hS Q.rate
  have hSM : SysH N (h + 1) gM (s.prod (wL C.B.hh gL hgL).discs) := CoP.sys_mono hS' (by have := Q.B.hg; linarith)
  obtain ⟨fl, hfl1, hfl2, hfl3⟩ := fineFold M N (h + 1) s₁ Q.B.hi Q.sn Q.s1 q
  refine ⟨fun ω => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_, fun R hR2 => ?_⟩⟩
  · exact fo_hol Q.B hf q _ _ _ _ _ _ hτ0 hτ1 hτf fun v hv => dbd_pt Q.B.hi hR (ζ := fun ω v => ba p h t (F ω) lam z r + Dza p h t (F ω) lam z r v) (ζ' := fun ω v => ba' p h t (F ω) lam z r + Dza' p h t (F ω) lam z r v)
      (a := fun ω v => bA p h t (F ω) z r + Dba p h z r v) d1 ω fun u => (hv u).le
  · exact hol_D Q.B hf _ _ _ _ _ _ hτ0 hτ1 hτf (fun v hv => dbd_pt Q.B.hi hR (ζ := fun ω v => (F ω).dat (h + 1) p.x₀ + Dzf p h t (F ω) lam v) (ζ' := fun ω v => (F ω).dat' (h + 1) p.x₀ + Dzf' p h t (F ω) lam v)
      (a := fun ω v => Qb N (h + 1) (F ω).α + Dbf p h v) d2 ω fun u => (hv u).le) q
  · exact (fo_NB Q.B hf Q.s1 Q.sn q hSM hfl1 hfl2 hfl3 hτ0 (h9.trans hcbc) (Q.h1.trans hcbf) d1).2.2.2 x hx
  · obtain ⟨e1, e2, e3⟩ := famD Q.B hSM hτ0 hτ1 d2
    have := hf.bd _ hSM _ e1 (MiP.FBd.mono' e3 hτf) x
    rw [hx] at this
    exact this
  · exact fo_cmp Q.B Q.hCp Q.hc₂ Q.hcm hf Q.hcf Q.s1 Q.sn q hS' hτ0 Q.cb0 Q.h1 Q.h2 Q.h3 Q.h4 (by positivity) Q.h5 d1 d2 hR2 (fun x' hx' => by
      have a1 : dT (prj N (h + 1) x') z ≤ r := (MiP.dT_tri _ q z).trans (by omega)
      obtain ⟨b1, b2, b3⟩ := d3 x' a1
      exact ⟨b1, b2, fun μ hμ => b3 μ ((MiP.dT_tri _ q z).trans (by omega))⟩) x hx
end

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {ρ gL cf cb Cp c₂' BB : ℝ} {s₁ : ℕ}

/-- **the real points**: the value at the configuration of a step with the labels `L` relative to the centre. -/
theorem Ph_real (hL : EffLin) (hC : EffCen) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (Q : N7 P.p k gM Cd Cc c ρ g' gL cf cb Cp c₂' h Rc s₁) (hgL : 0 ≤ gL) {cR : ℝ} (C₀ : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc cR) (C' : C7 P.p k cs Cd t cR c₇ Ω)
    {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) (hF₀ : Rf P.p h (SysPt _) (fun _ => F) cR) {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {f : Si (side M (h + 1)) → FF M g.N → ℂ}
    (hf : Loc P.p gM cf (h + 1) f BB) {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + s₁ ≤ r) (H : ∀ x : Si (side M (h + 1)), dT x z ≤ r + 8 → Nr P h t Ω F y lam (bl (n := side M h) x))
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
  have hfin := fo_real Q.B hf Q.s1 Q.sn f1 f3 (L := Lb (side M h)) (η := L) hτ0 (by linarith) hτf hpt.1 hpt.2.2 hΩ0 hΩ1 hΩ2 hNear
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
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 8: the kernel of the step as a function of the labels -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr)

attribute [local implicit_reducible] side

section
variable {Q : Type} {S : Sys Q} {x : Q}

/-- a residual: norm and difference. -/
theorem res_NB {ζ : S.Om → ℂ} {E E₂ Z Z₂ : Offs → S.Om → ℂ} {a b e d ε : ℝ} (h0 : S.NB x ζ a) (hE : ∀ t, S.NB x (E t) e) (hE₂ : ∀ t, S.NB x (E₂ t) e) (hZ : ∀ t, S.NB x (Z t) b) (hZ₂ : ∀ t, S.NB x (Z₂ t) b)
    (hd : ∀ t, S.NB x (fun ω => E t ω - E₂ t ω) d) (hε : ∀ t, S.NB x (fun ω => Z t ω - Z₂ t ω) ε) :
    S.NB x (fun ω => ζ ω - (1 / 125 : ℂ) * ∑ t, E t ω * Z t ω) (a + e * b) ∧ S.NB x (fun ω => ζ ω - (1 / 125 : ℂ) * ∑ t, E₂ t ω * Z₂ t ω) (a + e * b) ∧
      S.NB x (fun ω => (ζ ω - (1 / 125 : ℂ) * ∑ t, E t ω * Z t ω) - (ζ ω - (1 / 125 : ℂ) * ∑ t, E₂ t ω * Z₂ t ω)) (d * b + e * ε) := by
  have e1 : (Fintype.card Offs : ℝ) = 125 := by simp [Offs]
  have e2 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
  have key : ∀ (G : Offs → S.Om → ℂ) (B : ℝ), (∀ t, S.NB x (G t) B) → S.NB x (fun ω => (1 / 125 : ℂ) * ∑ t, G t ω) B := fun G B hG => by
    refine ((Sys.NB.sum (s := S) (q := x) (univ : Finset Offs) fun t _ => hG t).const_mul (1 / 125 : ℂ)).mono (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e1, e2]; ring
  refine ⟨h0.sub (key _ _ fun t => (hE t).mul (hZ t)), h0.sub (key _ _ fun t => (hE₂ t).mul (hZ₂ t)), ?_⟩
  have h1 := (key (fun t ω => (E t ω - E₂ t ω) * Z t ω + E₂ t ω * (Z t ω - Z₂ t ω)) _ fun t => ((hd t).mul (hZ t)).add ((hE₂ t).mul (hε t))).neg
  refine h1.congr fun ω => ?_
  rw [show (∑ t, ((E t ω - E₂ t ω) * Z t ω + E₂ t ω * (Z t ω - Z₂ t ω))) = ∑ t, E t ω * Z t ω - ∑ t, E₂ t ω * Z₂ t ω by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring]
  ring

theorem prod_diff {R R' R₂ R₂' : S.Om → ℂ} {A D : ℝ} (h1 : S.NB x R A) (h1' : S.NB x R' A) (h2 : S.NB x R₂ A) (h2' : S.NB x R₂' A) (hd : S.NB x (fun ω => R ω - R₂ ω) D) (hd' : S.NB x (fun ω => R' ω - R₂' ω) D) :
    S.NB x (fun ω => R ω * R' ω) (A * A) ∧ S.NB x (fun ω => R₂ ω * R₂' ω) (A * A) ∧ S.NB x (fun ω => R ω * R' ω - R₂ ω * R₂' ω) (2 * (A * D)) := by
  refine ⟨h1.mul h1', h2.mul h2', (((hd.mul h1').add (h2.mul hd')).congr fun ω => ?_).mono (le_of_eq (by ring))⟩
  ring
end

section
variable [LamR]
variable {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ} {s : Sys (Si (side M N))}

/-- the exponent of the kernel for the folded solution of the block, and for the reference. -/
def Kh (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (y₁ : Si (side M h)) (v : Lb (side M h) → ℂ) : ℂ :=
  kerE N h (foF p h t F y₁).α ((foF p h t F y₁).dat (h + 1) p.x₀ + Dzf p h t F lam v) ((foF p h t F y₁).dat' (h + 1) p.x₀ + Dzf' p h t F lam v) (F.dat h p.x₀) (F.dat' h p.x₀) y₁
def Kf (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (y₁ : Si (side M h)) (v : Lb (side M h) → ℂ) : ℂ :=
  kerE N h F.α (F.dat (h + 1) p.x₀ + Dzf p h t F lam v) (F.dat' (h + 1) p.x₀ + Dzf' p h t F lam v) (F.dat h p.x₀) (F.dat' h p.x₀) y₁

theorem ker_hol {hh : h < N} (α : Bf M N) (ζ₁ ζ₁' : Sc M (h + 1)) (ζ ζ' : Sc M h) (D D' : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1)) (y₁ : Si (side M h)) :
    Differentiable ℂ fun v => kerE N h α (ζ₁ + D v) (ζ₁' + D' v) ζ ζ' y₁ :=
  OnS.kerE_diff hh (differentiable_const α) (fun x => (differentiable_const _).add (TaP.lin_diff D x)) (fun x => (differentiable_const _).add (TaP.lin_diff D' x)) (fun x => differentiable_const _) (fun x => differentiable_const _) y₁

theorem ker_hol' (hh : h < N) (F : FF M N) (lam : Si (side M h) → ℝ) (y₁ : Si (side M h)) : Differentiable ℂ (Kh p h t F lam y₁) ∧ Differentiable ℂ (Kf p h t F lam y₁) :=
  ⟨ker_hol (hh := hh) _ _ _ _ _ _ _ _, ker_hol (hh := hh) _ _ _ _ _ _ _ _⟩

variable {ρ gL : ℝ} {hgL : 0 ≤ gL}

set_option maxHeartbeats 1600000 in
/-- **the two kernels** are bounded and close to each other. -/
theorem KhKf (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (hgL1 : gL ≤ 1) (hgg : g' + gL ≤ 1) (hρ : 0 < ρ) (hτ1 : tau6 k gM Cd Cc c ρ Rc ≤ 1) (y₁ : Si (side M h)) {x : Si (side M N)} (hx : prj N h x = y₁) :
    (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => Kh p h t (F (fstO v)) lam y₁ (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (10 ^ 12 * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
    (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => Kf p h t (F (fstO v)) lam y₁ (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v)) (10 ^ 12 * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
    (s.prod (wL C.B.hh gL hgL).discs).NB x (fun v => Kh p h t (F (fstO v)) lam y₁ (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v) - Kf p h t (F (fstO v)) lam y₁ (discV (wL C.B.hh gL hgL) (2 * ρ / p.ek h) v))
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
  set w := wL (M := M) C.B.hh gL hgL with hw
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
  have hD0 : 11 / 10 * (12 * 3 ^ 9 * ρ * l) ≤ τ * l := by
    have : 2 * (12 * 3 ^ 9 * ρ) ≤ τ := by rw [hτ]; unfold tau6; have : 0 < Cd * c := by positivity
                                          linarith
    nlinarith [mul_pos hρ hl0]
  have hsum : Cd * c * (1 / 5 : ℝ) ^ (N - h) + 11 / 10 * (12 * 3 ^ 9 * ρ * l) ≤ τ * l := by
    have h1 : Cd * c * (1 / 5 : ℝ) ^ (N - h) ≤ Cd * c * l := by rw [hpwh]; nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < Cd) hc0) hl0]
    have h2 : Cd * c + 2 * (12 * 3 ^ 9 * ρ) ≤ τ := by rw [hτ]; unfold tau6; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hl0.le, mul_pos hρ hl0]
  have hZ₂ : ∀ x₁ : Offs, (s.prod w.discs).NB x (fun v => ((F (fstO v)).dat (h + 1) p.x₀ + Dzf p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (243 * (τ * l)) ∧
      (s.prod w.discs).NB x (fun v => ((F (fstO v)).dat' (h + 1) p.x₀ + Dzf' p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (243 * (τ * l)) := fun x₁ => by
    obtain ⟨x', e1, e2⟩ := hfib x₁
    have a1 := ((NeP.fst_NB (s' := w.discs) (hd (h + 1) (Nat.le_succ h) hj x' 0).1).add ((NeP.fst_NB (s' := w.discs) (mu_NB C hs hF lam x').1).mul (NeP.snd_NB (s := s) (hstep.ζ_le x')))).mono hsum
    have a2 := ((NeP.fst_NB (s' := w.discs) (hd (h + 1) (Nat.le_succ h) hj x' 0).2.1).add ((NeP.fst_NB (s' := w.discs) (mu_NB C hs hF lam x').2).mul (NeP.snd_NB (s := s) (hstep.ζ'_le x')))).mono hsum
    rw [e1] at a1 a2
    exact ⟨hmv x' e2 a1, hmv x' e2 a2⟩
  have hε : ∀ x₁ : Offs, (s.prod w.discs).NB x (fun v => ((foF p h t (F (fstO v)) y₁).dat (h + 1) p.x₀ + Dzf p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁) -
        ((F (fstO v)).dat (h + 1) p.x₀ + Dzf p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (243 * (ρ₀ * l)) ∧
      (s.prod w.discs).NB x (fun v => ((foF p h t (F (fstO v)) y₁).dat' (h + 1) p.x₀ + Dzf' p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁) -
        ((F (fstO v)).dat' (h + 1) p.x₀ + Dzf' p h t (F (fstO v)) lam (discV w (2 * ρ / p.ek h) v)) (pt (n := side M h) y₁ x₁)) (243 * (ρ₀ * l)) := fun x₁ => by
    obtain ⟨x', e1, e2⟩ := hfib x₁
    have hle : ρ₀ * (1 / 5 : ℝ) ^ (N - h) ≤ ρ₀ * l := by rw [hpwh]; nlinarith [mul_nonneg hρ0 hl0.le]
    have a1 := (hcmp x' e2).1.mono hle
    have a2 := (hcmp x' e2).2.1.mono hle
    rw [e1] at a1 a2
    exact ⟨(hmv x' e2 (NeP.fst_NB (s' := w.discs) a1)).congr fun v => by simp only [Pi.add_apply]; ring, (hmv x' e2 (NeP.fst_NB (s' := w.discs) a2)).congr fun v => by simp only [Pi.add_apply]; ring⟩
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
  · unfold Kf kerE; rw [hneg]; unfold rsd; rfl
  · unfold Kh Kf kerE; rw [hneg, hneg]; unfold rsd; ring
  · rw [h5n]
    have h2 : 600 * ρ₀ * (486 * (τ * l)) + 600 * (243 * (ρ₀ * l)) ≤ 500000 * (ρ₀ * l) := by nlinarith [mul_nonneg (mul_nonneg hρ0 hl0.le) (by linarith : (0 : ℝ) ≤ 1 - τ), mul_nonneg hρ0 hl0.le]
    have h3 := mul_le_mul hA0 h2 (by positivity) (by positivity)
    calc _ ≤ 5 * 5 ^ (N - (h + 1)) * (2 * (300000 * (τ * l) * (500000 * (ρ₀ * l)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
      _ = 5 * 2 * 300000 * 500000 * (τ * ρ₀) * (5 ^ (N - (h + 1)) * l) * l := by ring
      _ ≤ 5 * 2 * 300000 * 500000 * (1 * ρ₀) * 1 * l := by rw [h5l]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hρ0 hl0.le]
end

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 9: energy and kernel of one cube together; derivatives in the norms; the first order vanishes -/

open Finset MeasureTheory
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr)

attribute [local implicit_reducible] side

theorem trans_fib {n : ℕ} [NeZero n] (v : Bo n → Circle) (θ : frB n → ℝ) (y : Si n) (t : Offs) : trans (cl (fib v (lnk θ))) y t = 1 := by
  rw [AvP.trans_congr_tree (u' := fun _ => 1) (fun b hb => ?_)]
  · unfold trans run; simp
  · have h3 : (off b.1 b.2 : ℕ) ≤ 3 := hb.1
    show ((fib v (lnk θ) b : Circle) : ℂ) = 1
    rw [AvP.fib_in _ _ (by omega)]
    unfold setT
    rw [if_pos hb]; rfl

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c₇ Ω cR : ℝ}

/-- **the kernel at the real points.** -/
theorem Kh_real (C₀ : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc cR) (C' : C7 P.p k cs Cd t cR c₇ Ω) {F : FF M g.N} (hF₀ : Rf P.p h (SysPt _) (fun _ => F) cR) {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {y₁ : Si (side M h)}
    (H : Nr P h t Ω F y lam y₁) {Y : Yy (side M (h + 1))} {L : Lb (side M h) → ℝ} {v : Bo (side M h) → Circle} {θ : frB (side M h) → ℝ} (hY2 : Y.2 = fib (n := side M h) v (lnk θ))
    (hY1 : ∀ x, bl (n := side M h) x = y₁ → Y.1 x = P.p.zc h t c₇ y x + ((L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ))) :
    ((kerX (n := side M h) y Y y₁ : ℝ) : ℂ) = ((P.p.e₀ ^ 2)⁻¹ : ℝ) * Kh P.p h t F lam y₁ fun u => (L u : ℂ) := by
  have hFr : F.Real := hF₀.re fun i => i.elim
  have he := C₀.B.e_pos
  have hh := C₀.B.hh
  have hdb := (AdS.Rf_DB C₀.B C₀.hd (AdS.sysPt_h (g := g) h C₀.B.hg.le) C₀.hc.le (by have := k.c₂_le; have := C₀.hc'; have := C₀.hCd; have := C₀.hc; nlinarith) hF₀ (fun i => i.elim) t y₁).2.2
  have hGr := (AdS.foF_spec C₀.B C₀.ht C₀.hn (τ := Cd * cR) (by have := C₀.hCd; have := C₀.hc; positivity) (by have := C₀.hc'; have := C₀.hCd; have := C₀.hc; nlinarith) hdb).2.2.2
  obtain ⟨-, a1, -⟩ := AdS.cen_nr C₀ C' hF₀ H
  set G := foF P.p h t F y₁ with hG
  have hep : (P.p.ep h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by unfold Par.ep; positivity)
  have heps : P.p.ep h = Real.sqrt 5 * P.p.eps h := by
    unfold Par.ep Par.eps
    rw [show g.N - h = (g.N - (h + 1)) + 1 by omega, pow_succ]
    have : Real.sqrt 5 * (Real.sqrt 5)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (-P.p.e₀ * (Real.sqrt 5)⁻¹ ^ (g.N - (h + 1))) * this
  have hex : ∀ r : ℝ, Complex.exp (Complex.I * r) * Complex.exp (-Complex.I * r) = 1 := fun r => by rw [← Complex.exp_add]; simp
  -- the terms of the residual
  have hterm : ∀ t₁ : Offs, Complex.exp (Complex.I * phs g.N h G.α (pt (n := side M h) y₁ t₁)) * (G.dat (h + 1) P.p.x₀ + Dzf P.p h t F lam fun u => (L u : ℂ)) (pt (n := side M h) y₁ t₁) =
      (P.p.ep h : ℂ) * Complex.exp (-Complex.I * lam y₁) * Y.1 (pt (n := side M h) y₁ t₁) := fun t₁ => by
    have hb : bl (n := side M h) (pt (n := side M h) y₁ t₁) = y₁ := AvP.bl_pt (n := side M h) y₁ t₁
    set x := pt (n := side M h) y₁ t₁ with hx
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, phs g.N h G.α x = φ := ⟨_, (AdS.phs_real hh hGr x).symm⟩
    rw [hY1 x hb, a1 x hb]
    show _ * (G.dat (h + 1) P.p.x₀ x + mu P.p h t F lam x * dsZ (n := side M h) (P.p.ep h) (fun u => (L u : ℂ)) x) = _
    unfold mu CeP.zf dsZ
    rw [hb, ← hG, hφ, Complex.ofReal_inv]
    have e1 := hex φ
    have e2 := hex (lam y₁)
    have e3 : (P.p.ep h : ℂ) * (P.p.ep h : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hep
    linear_combination (Complex.exp (-Complex.I * lam y₁) * ((P.p.ep h : ℂ) * ((L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ)))) * e1 -
      (Complex.exp (Complex.I * φ) * G.dat (h + 1) P.p.x₀ x) * e2 - (Complex.exp (Complex.I * φ) * G.dat (h + 1) P.p.x₀ x * Complex.exp (Complex.I * lam y₁) * Complex.exp (-Complex.I * lam y₁)) * e3
  have hz := H.z y₁ (by rw [MiP.dT_self]; exact Nat.zero_le _)
  set ρ : ℂ := y.1 y₁ - avz (n := side M h) (cl Y.2) Y.1 y₁ with hρ
  have hav : avz (n := side M h) (cl Y.2) Y.1 y₁ = ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ∑ t₁ : Offs, Y.1 (pt (n := side M h) y₁ t₁) := by
    unfold avz
    congr 1
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [hY2, trans_fib (n := side M h), one_mul]
  have hR : rsd g.N h G.α (G.dat (h + 1) P.p.x₀ + Dzf P.p h t F lam fun u => (L u : ℂ)) (F.dat h P.p.x₀) y₁ = (P.p.eps h : ℂ) * Complex.exp (-Complex.I * lam y₁) * ρ := by
    unfold rsd
    rw [Finset.sum_congr rfl fun t₁ _ => hterm t₁, ← Finset.mul_sum, hz, hρ, hav, heps]
    push_cast; ring
  have hcjD : G.dat' (h + 1) P.p.x₀ + (Dzf' P.p h t F lam fun u => (L u : ℂ)) = fun x => (starRingEnd ℂ) ((if bl (n := side M h) x = y₁ then (G.dat (h + 1) P.p.x₀ + Dzf P.p h t F lam fun u => (L u : ℂ)) x else (starRingEnd ℂ) ((G.dat' (h + 1) P.p.x₀ + (Dzf' P.p h t F lam fun u => (L u : ℂ))) x))) := by
    funext x
    by_cases hb : bl (n := side M h) x = y₁
    · rw [if_pos hb, Pi.add_apply, Pi.add_apply, map_add, AdS.dat_real hGr]
      congr 1
      show mu' P.p h t F lam x * dsZ' (n := side M h) (P.p.ep h) (fun u => (L u : ℂ)) x = (starRingEnd ℂ) (mu P.p h t F lam x * dsZ (n := side M h) (P.p.ep h) (fun u => (L u : ℂ)) x)
      obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, phs g.N h G.α x = φ := ⟨_, (AdS.phs_real hh hGr x).symm⟩
      unfold mu mu' dsZ dsZ'
      rw [hb, ← hG, hφ]
      simp only [map_mul, map_add, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      ring
    · rw [if_neg hb, Complex.conj_conj]
  have hR' : rsd g.N h (-G.α) (G.dat' (h + 1) P.p.x₀ + Dzf' P.p h t F lam fun u => (L u : ℂ)) (F.dat' h P.p.x₀) y₁ = (starRingEnd ℂ) (rsd g.N h G.α (G.dat (h + 1) P.p.x₀ + Dzf P.p h t F lam fun u => (L u : ℂ)) (F.dat h P.p.x₀) y₁) := by
    have hph : ∀ x : Si (side M (h + 1)), phs g.N h (-G.α) x = -phs g.N h G.α x := fun x => by
      have := OnS.phs_smul hh (-1) G.α x
      rwa [neg_one_smul, neg_one_mul] at this
    rw [hcjD]
    unfold rsd
    rw [map_sub, map_mul, map_sum, AdS.dat_real hFr]
    congr 1
    congr 1
    · rw [show (1 / 125 : ℂ) = ((1 / 125 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
    · refine Finset.sum_congr rfl fun t₁ _ => ?_
      have hb : bl (n := side M h) (pt (n := side M h) y₁ t₁) = y₁ := AvP.bl_pt (n := side M h) y₁ t₁
      obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, phs g.N h G.α (pt (n := side M h) y₁ t₁) = φ := ⟨_, (AdS.phs_real hh hGr _).symm⟩
      simp only [if_pos hb]
      rw [hph, hφ, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2; ring
  have hnum : (P.p.e₀ ^ 2)⁻¹ * (5 ^ (g.N - h) * P.p.eps h ^ 2) = 1 := by
    unfold Par.eps
    have h5 : (Real.sqrt 5)⁻¹ ^ 2 = 1 / 5 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [mul_pow, ← pow_mul, mul_comm (g.N - h) 2, pow_mul, h5, show (5 : ℝ) ^ (g.N - h) * (P.p.e₀ ^ 2 * (1 / 5) ^ (g.N - h)) = P.p.e₀ ^ 2 * ((1 / 5 : ℝ) ^ (g.N - h) * 5 ^ (g.N - h)) by ring, AdS.p5, mul_one]
    exact inv_mul_cancel₀ (by positivity)
  unfold Kh kerE kerX
  rw [← hG, hR', hR, Complex.mul_conj, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, AdS.nr, CoP.nexp]
  rw [← hρ, sq_abs]
  have := congrArg (fun r : ℝ => (r : ℂ)) hnum
  push_cast at this ⊢
  linear_combination (-(‖ρ‖ : ℂ) ^ 2) * this
end

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 10: the exponent of one cube: norms of the derivatives, comparison, first order -/

open Finset MeasureTheory
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr)

attribute [local implicit_reducible] side

section
variable {L : Type} [Fintype L]

theorem d_sub {f g : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {a : L → ℂ} (ha : a ∈ U) :
    (∀ u, d1 (fun v => f v - g v) a u = d1 f a u - d1 g a u) ∧ ∀ u u', d2 (fun v => f v - g v) a u u' = d2 f a u u' - d2 g a u u' := by
  have h1 : fderiv ℂ (fun v => f v - g v) =ᶠ[𝓝 a] fun v => fderiv ℂ f v - fderiv ℂ g v := by
    filter_upwards [hU.mem_nhds ha] with v hv
    exact fderiv_fun_sub (hf.differentiableAt (hU.mem_nhds hv)) (hg.differentiableAt (hU.mem_nhds hv))
  refine ⟨fun u => ?_, fun u u' => ?_⟩
  · unfold d1; rw [h1.eq_of_nhds]; rfl
  · unfold d2; rw [h1.fderiv_eq, fderiv_fun_sub ((hol2 hU hf).differentiableAt (hU.mem_nhds ha)) ((hol2 hU hg).differentiableAt (hU.mem_nhds ha))]; rfl
end

variable [LamR]
variable {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ} {s : Sys (Si (side M N))}

/-- the energy as a local function. -/
abbrev fE (p : Par M N) (h : ℕ) : Si (side M (h + 1)) → FF M N → ℂ := fun q F => mE (h + 1) p.x₀ F q

/-- the exponent at the cube `q`: energy, and the kernel of the block at its corner; for the configurations of the step, for the displaced reference. -/
def TA (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (z : Si (side M (h + 1))) (r s₁ : ℕ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : ℂ :=
  ((p.e₀ ^ 2)⁻¹ : ℝ) * (Ph p h t (fE p h) F lam z r s₁ q v + if off (n := side M h) q = 0 then Kh p h t F lam (bl (n := side M h) q) v else 0)
def TB (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : ℂ :=
  ((p.e₀ ^ 2)⁻¹ : ℝ) * (Ps p h t (fE p h) F lam q v + if off (n := side M h) q = 0 then Kf p h t F lam (bl (n := side M h) q) v else 0)

variable {ρ gL cf cb Cp c₂' CE : ℝ} {s₁ : ℕ}

/-- the constants of the derivatives. -/
def cD1 (CE ρ : ℝ) : ℝ := 108 * (CE + 10 ^ 12) / ρ
def cD2 (CE ρ : ℝ) : ℝ := 864 * (CE + 10 ^ 12) / ρ ^ 2
/-- the relative difference of the two functions. -/
def del (k : MinC) (gM Cd Cc Cp cb c : ℝ) (Rc R : ℕ) : ℝ := Cp * (Real.exp (-(gM / 4) * R) + 100 * rhoC k gM Cd Cc c Rc / cb) + 10 * rhoC k gM Cd Cc c Rc

/-- the decay in the distance to the cube of a label. -/
def dc (gL : ℝ) {n : ℕ} (q : Si (5 * n)) (u : Lb n) : ℝ := Real.exp (-(gL / 2) * (dT q (cbL u) : ℝ))

theorem wL_low (hh : h < N) (hgL : 0 ≤ gL) (hgL1 : gL ≤ 1) (x : Si (side M N)) (u u' : Lb (side M h)) :
    ((wL (M := M) hh gL hgL).wt x {u})⁻¹ ≤ 27 * (dc gL (n := side M h) (prj N (h + 1) x) u) ^ 2 ∧ ∀ S : Finset (Lb (side M h)), u ∈ S → u' ∈ S → ((wL (M := M) hh gL hgL).wt x S)⁻¹ ≤ 27 * (dc gL (n := side M h) (prj N (h + 1) x) u * dc gL (n := side M h) (prj N (h + 1) x) u') := by
  have h1 : ∀ u : Lb (side M h), Real.exp (gL * (dT (prj N (h + 1) x) (cbL u) : ℝ)) ≤ 27 * (wL (M := M) hh gL hgL).wt x {u} := fun u => by
    have h2 := TaP.lbW_low (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL hgL1 x {u}
    rw [Finset.card_singleton, pow_one] at h2
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hgL)) h2
    obtain ⟨z, hz, hd⟩ := netLow NewLeanP5.dT (fun u : Lb (side M h) => ({cbL u} : Finset (Si (side M (h + 1))))) MiP.cubesT (fun _ => Finset.singleton_nonempty _) (prj N (h + 1) x) {u} u (Finset.mem_singleton_self u)
    rw [Finset.mem_singleton] at hz; subst hz
    exact_mod_cast hd
  have hp : ∀ S, 0 < (wL (M := M) hh gL hgL).wt x S := fun S => zero_lt_one.trans_le ((wL (M := M) hh gL hgL).one_le x S)
  have e2 : ∀ u : Lb (side M h), (dc gL (n := side M h) (prj N (h + 1) x) u) ^ 2 = Real.exp (-(gL * (dT (prj N (h + 1) x) (cbL u) : ℝ))) := fun u => by
    unfold dc; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : ∀ (S : Finset (Lb (side M h))) (u : Lb (side M h)), u ∈ S → ((wL (M := M) hh gL hgL).wt x S)⁻¹ ≤ 27 * (dc gL (n := side M h) (prj N (h + 1) x) u) ^ 2 := fun S u hu => by
    have h4 := (h1 u).trans (mul_le_mul_of_nonneg_left ((wL (M := M) hh gL hgL).wt_mono x {u} S (Finset.singleton_subset_iff.2 hu)) (by norm_num))
    rw [e2, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (hp S) (Real.exp_pos _), one_mul]
    exact h4
  refine ⟨h3 _ u (Finset.mem_singleton_self u), fun S hu hu' => ?_⟩
  have a1 := h3 S u hu
  have a2 := h3 S u' hu'
  have b1 : 0 < dc gL (n := side M h) (prj N (h + 1) x) u := Real.exp_pos _
  have b2 : 0 < dc gL (n := side M h) (prj N (h + 1) x) u' := Real.exp_pos _
  rcases le_total (dc gL (n := side M h) (prj N (h + 1) x) u) (dc gL (n := side M h) (prj N (h + 1) x) u') with hle | hle
  · exact a1.trans (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_left hle b1.le) (by norm_num))
  · exact a2.trans (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right hle b2.le) (by norm_num))

/-- from norms on the discs to norms of the derivatives, with the decay. -/
theorem der_dc (hh : h < N) (he : 0 < p.e₀) (hgL : 0 ≤ gL) (hgL1 : gL ≤ 1) (hρ : 0 < ρ) {Φ : (Lb (side M h) → ℂ) → s.Om → ℂ} (hΦ : ∀ ω, DifferentiableOn ℂ (fun v => Φ v ω) (Metric.ball 0 (2 * ρ / p.ek h))) {x : Si (side M N)} {C : ℝ}
    (hB : (s.prod (wL (M := M) hh gL hgL).discs).NB x (fun v => Φ (discV (wL (M := M) hh gL hgL) (2 * ρ / p.ek h) v) (fstO v)) (C / p.ek h ^ 2)) {a : Lb (side M h) → ℂ} (ha : ∀ u, ‖a u‖ ≤ ρ / p.ek h / 2) :
    (∀ u, s.NB x (fun ω => d1 (fun v => Φ v ω) a u) (108 * C / ρ / p.ek h * dc gL (n := side M h) (prj N (h + 1) x) u ^ 2)) ∧
      ∀ u u', s.NB x (fun ω => d2 (fun v => Φ v ω) a u u') (864 * C / ρ ^ 2 * (dc gL (n := side M h) (prj N (h + 1) x) u * dc gL (n := side M h) (prj N (h + 1) x) u')) := by
  have hek : 0 < p.ek h := OnS.ek_pos p h he
  have hC : 0 ≤ C := by have := hB.nonneg; rw [le_div_iff₀ (by positivity), zero_mul] at this; exact this
  have hB' : (s.prod (wL (M := M) hh gL hgL).discs).NB x (fun v => Φ (discV (wL (M := M) hh gL hgL) (ρ / p.ek h) v) (fstO v)) (C / p.ek h ^ 2) := by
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
  have hRR : ρ / p.ek h < 2 * ρ / p.ek h := by
    have : 0 < ρ / p.ek h := by positivity
    rw [mul_div_assoc]; linarith
  obtain ⟨b1, b2⟩ := der_NB (R := 2 * ρ / p.ek h) (R' := ρ / p.ek h) (by positivity) hRR hΦ hB' ha
  refine ⟨fun u => (b1 u).mono ?_, fun u u' => (b2 u u').mono ?_⟩
  · have h1 := (wL_low hh hgL hgL1 x u u).1
    calc 4 * (C / p.ek h ^ 2) / (ρ / p.ek h * (wL (M := M) hh gL hgL).wt x {u}) = 4 * C / ρ / p.ek h * ((wL (M := M) hh gL hgL).wt x {u})⁻¹ := by field_simp
      _ ≤ 4 * C / ρ / p.ek h * (27 * dc gL (n := side M h) (prj N (h + 1) x) u ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · have key : ∀ S : Finset (Lb (side M h)), u ∈ S → u' ∈ S → 32 * (C / p.ek h ^ 2) / ((ρ / p.ek h) ^ 2 * (wL (M := M) hh gL hgL).wt x S) ≤ 864 * C / ρ ^ 2 * (dc gL (n := side M h) (prj N (h + 1) x) u * dc gL (n := side M h) (prj N (h + 1) x) u') := fun S hu hu' => by
      have h1 := (wL_low hh hgL hgL1 x u u').2 S hu hu'
      calc 32 * (C / p.ek h ^ 2) / ((ρ / p.ek h) ^ 2 * (wL (M := M) hh gL hgL).wt x S) = 32 * C / ρ ^ 2 * ((wL (M := M) hh gL hgL).wt x S)⁻¹ := by field_simp
        _ ≤ 32 * C / ρ ^ 2 * (27 * (dc gL (n := side M h) (prj N (h + 1) x) u * dc gL (n := side M h) (prj N (h + 1) x) u')) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    exact key _ (by simp) (by simp)

/-- **the exponent of one cube**: holomorphic in the labels; norms of the first and second derivatives; the difference of the two functions. -/
theorem TT (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (Q : N7 p k gM Cd Cc c ρ g' gL cf cb Cp c₂' h Rc s₁) (hτ1 : tau6 k gM Cd Cc c ρ Rc ≤ 1) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (hgL : 0 ≤ gL) (hCE : 0 ≤ CE)
    (hE : Loc p gM cf (h + 1) (fE p h) (CE * (1 / 5 : ℝ) ^ (N - (h + 1)))) {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + s₁ ≤ r) :
    (∀ ω, DifferentiableOn ℂ (TA p h t (F ω) lam z r s₁ q) (Metric.ball 0 (2 * ρ / p.ek h)) ∧ DifferentiableOn ℂ (TB p h t (F ω) lam q) (Metric.ball 0 (2 * ρ / p.ek h))) ∧
    ∀ x, prj N (h + 1) x = q → ∀ a : Lb (side M h) → ℂ, (∀ u, ‖a u‖ ≤ ρ / p.ek h / 2) →
      (∀ u, s.NB x (fun ω => d1 (TA p h t (F ω) lam z r s₁ q) a u) (cD1 CE ρ / p.ek h * dc gL (n := side M h) q u ^ 2)) ∧
      (∀ u u', s.NB x (fun ω => d2 (TA p h t (F ω) lam z r s₁ q) a u u') (cD2 CE ρ * (dc gL (n := side M h) q u * dc gL (n := side M h) q u'))) ∧
      ∀ R : ℕ, 2 * R ≤ s₁ → (∀ u, s.NB x (fun ω => d1 (TB p h t (F ω) lam q) a u - d1 (TA p h t (F ω) lam z r s₁ q) a u) (cD1 CE ρ * del k gM Cd Cc Cp cb c Rc R / p.ek h * dc gL (n := side M h) q u ^ 2)) ∧
        ∀ u u', s.NB x (fun ω => d2 (TB p h t (F ω) lam q) a u u' - d2 (TA p h t (F ω) lam z r s₁ q) a u u') (cD2 CE ρ * del k gM Cd Cc Cp cb c Rc R * (dc gL (n := side M h) q u * dc gL (n := side M h) q u')) := by
  have hh := C.B.hh
  have he := C.B.e_pos
  have hek : 0 < p.ek h := OnS.ek_pos p h he
  have hρ := Q.rho
  have hR : 0 < 2 * ρ / p.ek h := by positivity
  have hρ0 := AdS.rho_nn C
  obtain ⟨g1, g2⟩ := PhPs (hgL := hgL) C Q hs hF lam hE hq
  have hgg : g' + gL ≤ 1 := by have := Q.rate; have := Q.B.hg1; linarith
  have hi := OnS.ek_inv p h
  have hei : 0 ≤ (p.e₀ ^ 2)⁻¹ := by positivity
  have hn : ‖(((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)‖ = (p.e₀ ^ 2)⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hei]
  have hdA : ∀ ω, DifferentiableOn ℂ (TA p h t (F ω) lam z r s₁ q) (Metric.ball 0 (2 * ρ / p.ek h)) := fun ω => by
    refine DifferentiableOn.const_mul ((g1 ω).1.add ?_) _
    split_ifs
    · exact (ker_hol' hh (F ω) lam _).1.differentiableOn
    · exact differentiableOn_const _
  have hdB : ∀ ω, DifferentiableOn ℂ (TB p h t (F ω) lam q) (Metric.ball 0 (2 * ρ / p.ek h)) := fun ω => by
    refine DifferentiableOn.const_mul ((g1 ω).2.add ?_) _
    split_ifs
    · exact (ker_hol' hh (F ω) lam _).2.differentiableOn
    · exact differentiableOn_const _
  refine ⟨fun ω => ⟨hdA ω, hdB ω⟩, fun x hx a ha => ?_⟩
  obtain ⟨n1, n2, n3⟩ := g2 x hx
  have hker : prj N h x = bl (n := side M h) q := by rw [← hx]; exact EnG.prj_step hh x
  obtain ⟨m1, m2, m3⟩ := KhKf (hgL := hgL) C hs hF lam Q.gL1 hgg hρ hτ1 _ hker
  have hl0 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have hBA : (s.prod (wL (M := M) hh gL hgL).discs).NB x (fun v => TA p h t (F (fstO v)) lam z r s₁ q (discV (wL (M := M) hh gL hgL) (2 * ρ / p.ek h) v)) ((CE + 10 ^ 12) / p.ek h ^ 2) := by
    have h1 : (s.prod (wL (M := M) hh gL hgL).discs).NB x (fun v => if off (n := side M h) q = 0 then Kh p h t (F (fstO v)) lam (bl (n := side M h) q) (discV (wL (M := M) hh gL hgL) (2 * ρ / p.ek h) v) else 0) (10 ^ 12 * (1 / 5 : ℝ) ^ (N - (h + 1))) := by
      split_ifs
      · exact m1
      · exact CoP.nb0 x (by positivity)
    refine ((n1.add h1).const_mul (((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)).mono (le_of_eq ?_)
    rw [hn]; linear_combination (CE + 10 ^ 12) * hi
  have hBD : ∀ R : ℕ, 2 * R ≤ s₁ → (s.prod (wL (M := M) hh gL hgL).discs).NB x (fun v => TB p h t (F (fstO v)) lam q (discV (wL (M := M) hh gL hgL) (2 * ρ / p.ek h) v) - TA p h t (F (fstO v)) lam z r s₁ q (discV (wL (M := M) hh gL hgL) (2 * ρ / p.ek h) v))
      ((CE + 10 ^ 12) * del k gM Cd Cc Cp cb c Rc R / p.ek h ^ 2) := fun R hR2 => by
    have h1 : (s.prod (wL (M := M) hh gL hgL).discs).NB x (fun v => (if off (n := side M h) q = 0 then Kf p h t (F (fstO v)) lam (bl (n := side M h) q) (discV (wL (M := M) hh gL hgL) (2 * ρ / p.ek h) v) else 0) -
        if off (n := side M h) q = 0 then Kh p h t (F (fstO v)) lam (bl (n := side M h) q) (discV (wL (M := M) hh gL hgL) (2 * ρ / p.ek h) v) else 0) (10 ^ 13 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) := by
      split_ifs
      · exact m3.neg.congr fun v => by ring
      · exact (CoP.nb0 x (by positivity)).congr fun v => by ring
    refine (((n3 R hR2).add h1).const_mul (((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)).congr (fun v => by unfold TB TA; ring) |>.mono ?_
    rw [hn]
    have hD : 0 ≤ Cp * (Real.exp (-(gM / 4) * R) + 100 * rhoC k gM Cd Cc c Rc / cb) := by have := Q.hCp; have := Q.cb0; positivity
    set D := Cp * (Real.exp (-(gM / 4) * R) + 100 * rhoC k gM Cd Cc c Rc / cb) with hDd
    have e1 : (p.e₀ ^ 2)⁻¹ * (Cp * (CE * (1 / 5 : ℝ) ^ (N - (h + 1))) * (Real.exp (-(gM / 4) * R) + 100 * rhoC k gM Cd Cc c Rc / cb) + 10 ^ 13 * rhoC k gM Cd Cc c Rc * (1 / 5 : ℝ) ^ (N - (h + 1))) = (CE * D + 10 ^ 13 * rhoC k gM Cd Cc c Rc) * (1 / p.ek h ^ 2) := by
      rw [← hi, hDd]; ring
    rw [e1, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold del; rw [← hDd]
    nlinarith [mul_nonneg hCE hρ0]
  have a1 := der_dc (hgL := hgL) hh he Q.gL1 hρ (Φ := fun v ω => TA p h t (F ω) lam z r s₁ q v) hdA hBA ha
  refine ⟨fun u => ((a1.1 u).mono (le_of_eq ?_)), fun u u' => ((a1.2 u u').mono (le_of_eq ?_)), fun R hR2 => ?_⟩
  · rw [hx]; unfold cD1; ring
  · rw [hx]; unfold cD2; ring
  have ha' : a ∈ Metric.ball (0 : Lb (side M h) → ℂ) (2 * ρ / p.ek h) := by
    rw [mem_ball_zero_iff]
    have h1 : ‖a‖ ≤ ρ / p.ek h / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 ha
    have h2 : 0 < ρ / p.ek h := by positivity
    rw [mul_div_assoc]; linarith
  have a2 := der_dc (hgL := hgL) hh he Q.gL1 hρ (Φ := fun v ω => TB p h t (F ω) lam q v - TA p h t (F ω) lam z r s₁ q v) (fun ω => (hdB ω).sub (hdA ω)) (hBD R hR2) ha
  have a3 := fun ω => d_sub Metric.isOpen_ball (hdB ω) (hdA ω) ha'
  refine ⟨fun u => ((a2.1 u).congr fun ω => ((a3 ω).1 u).symm).mono (le_of_eq ?_), fun u u' => ((a2.2 u u').congr fun ω => ((a3 ω).2 u u').symm).mono (le_of_eq ?_)⟩
  · rw [hx]; unfold cD1; ring
  · rw [hx]; unfold cD2; ring

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 11: real points; the rotation of the labels; the first order vanishes -/

open Finset MeasureTheory
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB)

attribute [local implicit_reducible] side

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {ρ gL cf cb Cp c₂' CE : ℝ}

/-- **energy and kernel at the real points.** -/
theorem TA_real (hrh : 100 ≤ P.rh (h + 1)) (hL : EffLin) (hC : EffCen) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (Q : N7 P.p k gM Cd Cc c ρ g' gL cf cb Cp c₂' h Rc (P.rh (h + 1) / 4)) (hgL : 0 ≤ gL) {cR : ℝ} (C₀ : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc cR) (C' : C7 P.p k cs Cd t cR c₇ Ω)
    {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) (hF₀ : Rf P.p h (SysPt _) (fun _ => F) cR) {y : Yy (side M h)} {lam : Si (side M h) → ℝ}
    (hE : Loc P.p gM cf (h + 1) (fE P.p h) (CE * (1 / 5 : ℝ) ^ (g.N - (h + 1)))) {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + P.rh (h + 1) / 4 ≤ r) (H : ∀ x : Si (side M (h + 1)), dT x z ≤ r + 8 → Nr P h t Ω F y lam (bl (n := side M h) x))
    {Ω₁ T : ℝ} (hΩ₁ : 0 ≤ Ω₁) (hT : 0 ≤ T) (hcu : ∀ q' : Pl (side M (h + 1)), pB r z q' → |cuR (ang (h + 1) F) q'| ≤ Ω₁) (hT1 : 200 * (P.p.ek h * T) ≤ 1) (hT2 : T ≤ 2 * ρ / P.p.ek h)
    (hΩ1 : (P.rh (h + 1) : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) ≤ 1) (hΩ2 : (P.rh (h + 1) : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) ≤ tau6 k gM Cd Cc c ρ Rc)
    {Y : Yy (side M (h + 1))} {L : Lb (side M h) → ℝ} (hLT : ∀ u, |L u| ≤ T) (hY1 : ∀ x, dT x z ≤ r → Y.1 x = P.p.zc h t c₇ y x + ((L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ)))
    (hY2 : ∀ b : Bo (side M (h + 1)), dT b.1 z ≤ r → dT (b.1 + ev _ b.2) z ≤ r → Y.2 b = fib (n := side M h) y.2 (lnk fun b' => P.p.tc h t c₇ y b' + P.p.ek h * L (Sum.inr b')) b)
    (hY3 : ∃ (v : Bo (side M h) → Circle) (θ : frB (side M h) → ℝ), Y.2 = fib (n := side M h) v (lnk θ)) :
    (P.eL h Y q + if off (n := side M h) q = 0 then kerX (n := side M h) y Y (bl (n := side M h) q) else 0) = (TA P.p h t F lam z r (P.rh (h + 1) / 4) q fun u => (L u : ℂ)).re := by
  have hs4 : 2 * ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) := by
    have h1 : ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) / 4 := Nat.cast_div_le
    have : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
    linarith
  have hρ0 := AdS.rho_nn C₀
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h C.B.e_pos
  have hnn : 0 ≤ Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T))) := by positivity
  have e1 := Ph_real hL hC C Q hgL C₀ C' hF hF₀ hE hq H hΩ₁ hT hcu hT1 hT2 ((mul_le_mul_of_nonneg_right hs4 hnn).trans hΩ1) ((mul_le_mul_of_nonneg_right hs4 hnn).trans hΩ2) hLT hY1 hY2
  unfold TA
  rw [← e1]
  have e2 : (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ) * (fE P.p h q (P.p.cF (h + 1) (P.rh (h + 1) / 4) Y q) + if off (n := side M h) q = 0 then Kh P.p h t F lam (bl (n := side M h) q) (fun u => (L u : ℂ)) else 0) =
      (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ) * fE P.p h q (P.p.cF (h + 1) (P.rh (h + 1) / 4) Y q) + (((if off (n := side M h) q = 0 then kerX (n := side M h) y Y (bl (n := side M h) q) else 0) : ℝ) : ℂ) := by
    rw [mul_add]
    congr 1
    by_cases ho : off (n := side M h) q = 0
    · rw [if_pos ho, if_pos ho]
      obtain ⟨v, θ, hv⟩ := hY3
      have hb4 : dT q z ≤ r := by omega
      refine (Kh_real C₀ C' hF₀ (H q (by omega)) hv fun x hx => hY1 x ?_).symm
      have h1 := AdS.dT_blk (h := h) (z := x) (z' := q) hx
      have h2 := MiP.dT_tri x q z
      omega
    · rw [if_neg ho, if_neg ho, mul_zero, Complex.ofReal_zero]
  rw [e2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  congr 1
  show (mE (h + 1) P.p.x₀ (P.p.cF (h + 1) (P.rh (h + 1) / 4) Y q) q).re / P.p.e₀ ^ 2 = _
  rw [div_eq_inv_mul]
end

section
variable [LamR]
variable {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ}

/-- the rotation of the labels by the phases. -/
def Rt (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) : (Lb (side M h) → ℂ) →ₗ[ℂ] (Lb (side M h) → ℂ) where
  toFun v := fun u => match u with
    | Sum.inl (x, i) => if i = 0 then 1 / 2 * (mu p h t F lam x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) + mu' p h t F lam x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))
        else -Complex.I / 2 * (mu p h t F lam x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - mu' p h t F lam x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))
    | Sum.inr b => v (Sum.inr b)
  map_add' v v' := by
    funext u
    rcases u with ⟨x, i⟩ | b
    · simp only [Pi.add_apply]; split_ifs <;> ring
    · rfl
  map_smul' a v := by
    funext u
    rcases u with ⟨x, i⟩ | b
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
    · rfl

theorem Rt_ds (F : FF M N) (lam : Si (side M h) → ℝ) (v : Lb (side M h) → ℂ) :
    (fun x => dsZ (n := side M h) (p.ep h) (Rt p h t F lam v) x) = Dzf p h t F lam v ∧ (fun x => dsZ' (n := side M h) (p.ep h) (Rt p h t F lam v) x) = Dzf' p h t F lam v ∧ (fun b => dsB (n := side M h) (p.ep h) (Rt p h t F lam v) b) = Dbf p h v := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  refine ⟨funext fun x => ?_, funext fun x => ?_, rfl⟩
  · show (p.ep h : ℂ) * (1 / 2 * (_ + _) + Complex.I * (-Complex.I / 2 * (_ - _))) = mu p h t F lam x * ((p.ep h : ℂ) * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))))
    linear_combination (-(p.ep h : ℂ) / 2 * (mu p h t F lam x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - mu' p h t F lam x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))) * hI
  · show (p.ep h : ℂ) * (1 / 2 * (_ + _) - Complex.I * (-Complex.I / 2 * (_ - _))) = mu' p h t F lam x * ((p.ep h : ℂ) * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))
    linear_combination ((p.ep h : ℂ) / 2 * (mu p h t F lam x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - mu' p h t F lam x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))))) * hI

/-- the exponent of the displaced reference is the exponent of `StepOne` at the rotated labels. -/
theorem TB_ff (F : FF M N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (v : Lb (side M h) → ℂ) : TB p h t F lam q v = OnS.ff p h F 1 (Rt p h t F lam v) q := by
  obtain ⟨e1, e2, e3⟩ := Rt_ds (p := p) (t := t) F lam v
  have f1 : OnS.dZt p h F 1 (Rt p h t F lam v) = F.dat (h + 1) p.x₀ + Dzf p h t F lam v := by rw [← e1]; funext x; unfold OnS.dZt; rw [one_mul]; rfl
  have f2 : OnS.dZt' p h F 1 (Rt p h t F lam v) = F.dat' (h + 1) p.x₀ + Dzf' p h t F lam v := by rw [← e2]; funext x; unfold OnS.dZt'; rw [one_mul]; rfl
  have f3 : OnS.dBt p h F 1 (Rt p h t F lam v) = Qb N (h + 1) F.α + Dbf p h v := by rw [← e3]; funext x; unfold OnS.dBt; rw [one_mul]; rfl
  unfold OnS.ff OnS.EE OnS.dspt
  rw [f1, f2, f3, one_smul]
  have f4 : (fun z => 1 * F.dat h p.x₀ z) = F.dat h p.x₀ := funext fun z => one_mul _
  have f5 : (fun z => 1 * F.dat' h p.x₀ z) = F.dat' h p.x₀ := funext fun z => one_mul _
  rw [f4, f5]
  unfold TB Ps Kf sv fE
  rfl

/-- the unit vector of a label. -/
def sg {L : Type} (u : L) : L → ℂ := Pi.single u 1

theorem d_line {L : Type} [Fintype L] {f : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (h0 : (0 : L → ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) (u : L) : HasDerivAt (fun r : ℂ => f (r • sg u)) (d1 f 0 u) 0 := by
  have hl : HasDerivAt (fun r : ℂ => r • (Pi.single u 1 : L → ℂ)) (Pi.single u 1) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single u 1 : L → ℂ)
  have h1 : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • (Pi.single u 1 : L → ℂ)) := by rw [zero_smul]; exact (hf.differentiableAt (hU.mem_nhds h0)).hasFDerivAt
  exact h1.comp_hasDerivAt (0 : ℂ) hl

/-- **the first order vanishes**: a reference that is critical at the height `h`. -/
theorem TB_first (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (F3 : MinF3 p.δ p.Mc gM k) {P₀ : ℝ} (hOK : p.StepOK p.δ p.Mc k k.c₂ h P₀) {F : FF M N} (hF : Rf p h (SysPt _) (fun _ => F) c) (lam : Si (side M h) → ℝ)
    {U : Set (Lb (side M h) → ℂ)} (hU : IsOpen U) (h0 : (0 : Lb (side M h) → ℂ) ∈ U) (hd : ∀ q, DifferentiableOn ℂ (TB p h t F lam q) U) (u : Lb (side M h)) : ∑ q, d1 (TB p h t F lam q) 0 u = 0 := by
  have hh := C.B.hh
  have he := C.B.e_pos
  have hek : 0 < p.ek h := OnS.ek_pos p h he
  have hCm := k.Cm_le
  have hc0 := C.hc
  have hCd := C.hCd
  have hc2 : c ≤ k.c₂ := by have := C.hc'; nlinarith
  have hcc : c ≤ k.c₀ / 5 := by have := k.c₂_le; have := C.hc'; nlinarith
  have hFc : p.CritF h F := hF.cr fun i => i.elim
  set w := Rt p h t F lam (sg u) with hw
  have h1 := firstOrd p.δ p.Mc gM k C.B.hδ C.B.hMc C.B.hg C.B.hg1 C.B.F1 F3 C.B.hol M N h hh p P₀ hOK F hFc (MiP.FBd.mono' hF.bd hcc) w
  have h2 := HasDerivAt.fun_sum (u := univ) fun q (_ : q ∈ univ) => d_line hU h0 (hd q) u
  refine h2.unique (h1.congr_of_eventuallyEq ?_)
  -- critical for small labels
  set a : ℝ := min (c / (12 * k.Cm)) (k.c₁ / 6) with ha
  have hk1 := k.c₁_pos
  have ha0 : 0 < a := lt_min (by positivity) (by positivity)
  have ha1 : 12 * k.Cm * a ≤ c := by
    have := min_le_left (c / (12 * k.Cm)) (k.c₁ / 6)
    rw [← ha, le_div_iff₀ (by positivity)] at this; linarith
  have ha2 : 6 * a ≤ k.c₁ := by have := min_le_right (c / (12 * k.Cm)) (k.c₁ / 6); rw [← ha] at this; linarith
  have hsm : ∀ᶠ r : ℂ in 𝓝 0, ∀ u', ‖r * w u'‖ ≤ a / p.ek h := by
    refine Filter.eventually_all.2 fun u' => ?_
    have h3 : Filter.Tendsto (fun r : ℂ => ‖r * w u'‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun r : ℂ => ‖r * w u'‖ := by fun_prop
      simpa using this.tendsto 0
    exact (h3.eventually_lt_const (by positivity : (0 : ℝ) < a / p.ek h)).mono fun r hr => hr.le
  filter_upwards [hsm] with r hr
  have h4 := (OnS.dspW C.B.hg.le p C.B.hc₀ C.B.F1 F3 C.B.div hh he C.B.hx hc0.le hc2 C.hxc hFc hF.bd ha0.le ha1 ha2 (fun u' => r * w u') hr).1
  rw [OnS.actS_ff p hh _ F _ h4, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : Rt p h t F lam (r • sg u) = fun u' => r * w u' := by rw [map_smul]; rfl
  rw [TB_ff, e]

end

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 12: the quadratic form of the displaced reference: the vacuum form up to the size of the reference -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (foF Cm8 Rf rhoC pw_step)

attribute [local implicit_reducible] side

section
variable {L : Type} [Fintype L]

/-- the second derivative as a quadratic form in the coordinates. -/
theorem d2_quad (Φ : (L → ℂ) → ℂ) (a v w : L → ℂ) : fderiv ℂ (fderiv ℂ Φ) a v w = ∑ u, ∑ u', v u * w u' * d2 Φ a u u' := by
  rw [lin_exp _ w]
  have h1 : ∀ i, fderiv ℂ (fderiv ℂ Φ) a v (Pi.single i 1) = ∑ u, v u * d2 Φ a u i := fun i => by
    have h2 := lin_exp ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : L → ℂ)).comp (fderiv ℂ (fderiv ℂ Φ) a)) v
    exact h2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- the second derivative after a linear map. -/
theorem d2_comp {f : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (h0 : (0 : L → ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) (A : (L → ℂ) →ₗ[ℂ] (L → ℂ)) (v w : L → ℂ) :
    fderiv ℂ (fderiv ℂ fun x => f (A x)) 0 v w = fderiv ℂ (fderiv ℂ f) 0 (A v) (A w) := by
  let B : (L → ℂ) →L[ℂ] (L → ℂ) := LinearMap.toContinuousLinearMap A
  have hB : ∀ x, B x = A x := fun x => rfl
  have h1 : ∀ᶠ x in 𝓝 (0 : L → ℂ), A x ∈ U := by
    have : ContinuousAt B 0 := B.continuous.continuousAt
    exact this.eventually_mem (by rw [map_zero]; exact hU.mem_nhds h0)
  have h2 : (fderiv ℂ fun x => f (A x)) =ᶠ[𝓝 0] fun x => (fderiv ℂ f (B x)).comp B := by
    filter_upwards [h1] with x hx
    exact ((hf.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.comp x B.hasFDerivAt).fderiv
  have h3 : HasFDerivAt (fun x => fderiv ℂ f (B x)) ((fderiv ℂ (fderiv ℂ f) 0).comp B) 0 := by
    have h4 : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) 0) (B 0) := by rw [map_zero]; exact ((hol2 hU hf).differentiableAt (hU.mem_nhds h0)).hasFDerivAt
    exact h4.comp 0 B.hasFDerivAt
  have h5 : HasFDerivAt (fun x => (fderiv ℂ f (B x)).comp B) ((((ContinuousLinearMap.compL ℂ (L → ℂ) (L → ℂ) ℂ).flip B)).comp ((fderiv ℂ (fderiv ℂ f) 0).comp B)) 0 :=
    ((ContinuousLinearMap.compL ℂ (L → ℂ) (L → ℂ) ℂ).flip B).hasFDerivAt.comp 0 h3
  rw [h2.fderiv_eq, h5.fderiv]; rfl

theorem d2_sum {ι : Type} (J : Finset ι) {f : ι → (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hf : ∀ j ∈ J, DifferentiableOn ℂ (f j) U) {a : L → ℂ} (ha : a ∈ U) :
    (∀ u, d1 (fun v => ∑ j ∈ J, f j v) a u = ∑ j ∈ J, d1 (f j) a u) ∧ (∀ u u', d2 (fun v => ∑ j ∈ J, f j v) a u u' = ∑ j ∈ J, d2 (f j) a u u') := by
  have h1 : fderiv ℂ (fun v => ∑ j ∈ J, f j v) =ᶠ[𝓝 a] fun v => ∑ j ∈ J, fderiv ℂ (f j) v := by
    filter_upwards [hU.mem_nhds ha] with v hv
    exact fderiv_fun_sum fun j hj => (hf j hj).differentiableAt (hU.mem_nhds hv)
  refine ⟨fun u => ?_, fun u u' => ?_⟩
  · unfold d1; rw [h1.eq_of_nhds]; simp only [_root_.sum_apply]
  · unfold d2; rw [h1.fderiv_eq, fderiv_fun_sum fun j hj => (hol2 hU (hf j hj)).differentiableAt (hU.mem_nhds ha)]; simp only [_root_.sum_apply]
end

/-- sums over the cubes of products of two decaying factors. -/
theorem conv2 {n : ℕ} [NeZero n] {gL : ℝ} (hg : 0 < gL) (u u' : Lb n) : ∑ q, dc gL q u * dc gL q u' ≤ ToP.Ssh (gL / 4) * Real.exp (-(gL / 4) * (dT (cbL u) (cbL u') : ℝ)) := by
  have h1 := ToP.shell (MiP.cubesT (n := 5 * n)) (by positivity : 0 < gL / 4) (cbL u)
  rw [mul_comm (ToP.Ssh _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  unfold dc
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : (dT (cbL u) (cbL u') : ℝ) ≤ dT q (cbL u) + dT q (cbL u') := by
    have := MiP.dT_tri (cbL u) q (cbL u')
    rw [MiP.dT_comm (cbL u) q] at this
    exact_mod_cast this
  have h3 : (dT (cbL u) q : ℝ) = dT q (cbL u) := by rw [MiP.dT_comm]
  rw [h3]
  have h4 : (0 : ℝ) ≤ dT q (cbL u) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ dT q (cbL u') := Nat.cast_nonneg _
  nlinarith

variable [LamR]
variable {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ}

/-- the displacements without phases. -/
def Dz1 (p : Par M N) (h : ℕ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1) := TaP.dsZL (n := side M h) (p.ep h)
def Dz1' (p : Par M N) (h : ℕ) : (Lb (side M h) → ℂ) →ₗ[ℂ] Sc M (h + 1) := TaP.dsZL' (n := side M h) (p.ep h)

/-- the exponent of `StepOne` is holomorphic near 0. -/
theorem ff_hol (B : Ba p k gM (h + 1)) (hh : h < N) (he : 0 < p.e₀) {cf BB : ℝ} (hE : Loc p gM cf (h + 1) (fE p h) BB) {F : FF M N} {τ₀ a : ℝ} (h0 : 0 ≤ τ₀) (ha : 0 < a) (hτ : τ₀ + 6 * a ≤ k.c₂) (hτf : k.Cm * (τ₀ + 6 * a) ≤ cf)
    (h1 : ∀ x, ‖F.dat (h + 1) p.x₀ x‖ ≤ τ₀ * (1 / 5 : ℝ) ^ (N - (h + 1))) (h2 : ∀ x, ‖F.dat' (h + 1) p.x₀ x‖ ≤ τ₀ * (1 / 5 : ℝ) ^ (N - (h + 1))) (h3 : ∀ b, ‖Qb N (h + 1) F.α b‖ ≤ τ₀ * (1 / 5 : ℝ) ^ (N - (h + 1))) (q : Si (side M (h + 1))) :
    DifferentiableOn ℂ (fun v => OnS.ff p h F 1 v q) (Metric.ball 0 (a / p.ek h)) := by
  have hek : 0 < p.ek h := OnS.ek_pos p h he
  have hep : 0 ≤ p.ep h := (VaP.ep_pos p h he).le
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have hs : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < a / p.ek h) → 6 * p.ep h * ‖v‖ ≤ 6 * a * (1 / 5 : ℝ) ^ (N - (h + 1)) := fun v hv => by
    have e1 := TaP.ep_size (h := h) p he (a / 2)
    rw [show 2 * (a / 2) = a by ring] at e1
    have e2 : ‖v‖ ≤ a / p.ek h := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u => (hv u).le
    have e3 := mul_le_mul_of_nonneg_left e2 hep
    linarith
  have k1 := hol_D B hE (F.dat (h + 1) p.x₀) (F.dat' (h + 1) p.x₀) (Qb N (h + 1) F.α) (Dz1 p h) (Dz1' p h) (Dbf p h) (R := a / p.ek h) (by positivity) hτ hτf
    (fun v hv => ⟨fun x => (norm_add_le _ _).trans ((add_le_add (h1 x) ((VaP.dsZ_le (n := side M h) hep v x).trans (hs v hv))).trans (le_of_eq (by ring))),
      fun x => (norm_add_le _ _).trans ((add_le_add (h2 x) ((VaP.dsZ'_le (n := side M h) hep v x).trans (hs v hv))).trans (le_of_eq (by ring))),
      fun x => (norm_add_le _ _).trans ((add_le_add (h3 x) ((VaP.dsB_le (n := side M h) hep v x).trans (hs v hv))).trans (le_of_eq (by ring)))⟩) q
  have k2 : Differentiable ℂ fun v => kerE N h F.α (F.dat (h + 1) p.x₀ + Dz1 p h v) (F.dat' (h + 1) p.x₀ + Dz1' p h v) (F.dat h p.x₀) (F.dat' h p.x₀) (bl (n := side M h) q) :=
    ker_hol (hh := hh) _ _ _ _ _ _ _ _
  have k3 : DifferentiableOn ℂ (fun v => (((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ) * (fE p h q (sv p (h + 1) (F.dat (h + 1) p.x₀ + Dz1 p h v) (F.dat' (h + 1) p.x₀ + Dz1' p h v) (Qb N (h + 1) F.α + Dbf p h v)) +
      if off (n := side M h) q = 0 then kerE N h F.α (F.dat (h + 1) p.x₀ + Dz1 p h v) (F.dat' (h + 1) p.x₀ + Dz1' p h v) (F.dat h p.x₀) (F.dat' h p.x₀) (bl (n := side M h) q) else 0)) (Metric.ball 0 (a / p.ek h)) := by
    refine DifferentiableOn.const_mul (k1.add ?_) _
    split_ifs
    · exact k2.differentiableOn
    · exact differentiableOn_const _
  refine k3.congr fun v _ => ?_
  have f1 : OnS.dZt p h F 1 v = F.dat (h + 1) p.x₀ + Dz1 p h v := by funext x; unfold OnS.dZt; rw [one_mul]; rfl
  have f2 : OnS.dZt' p h F 1 v = F.dat' (h + 1) p.x₀ + Dz1' p h v := by funext x; unfold OnS.dZt'; rw [one_mul]; rfl
  have f3 : OnS.dBt p h F 1 v = Qb N (h + 1) F.α + Dbf p h v := by funext x; unfold OnS.dBt; rw [one_mul]; rfl
  have f4 : (fun z => 1 * F.dat h p.x₀ z) = F.dat h p.x₀ := funext fun z => one_mul _
  have f5 : (fun z => 1 * F.dat' h p.x₀ z) = F.dat' h p.x₀ := funext fun z => one_mul _
  unfold OnS.ff OnS.EE OnS.dspt
  rw [f1, f2, f3, one_smul, f4, f5]
  rfl

/-- the constant of the difference to the vacuum form. -/
def cV (gM CE ρ τ₁ : ℝ) : ℝ := 2 * (4 * (CE + 5) * 54 ^ 2 / ρ ^ 2 * (4200 / τ₁)) * ToP.Ssh (gM / 8)

/-- **the second derivatives of the exponent around a reference are the vacuum form up to the size of the reference.** -/
theorem vac_cmp (B : Ba p k gM (h + 1)) (hh : h < N) (he : 0 < p.e₀) (F3 : MinF3 p.δ p.Mc gM k) (hx : p.x₀ * 5 ^ (N - h) ≤ c) {cf CE : ℝ} (hcf : cf ≤ k.c₂) (hCE : 0 ≤ CE) (hE : Loc p gM cf (h + 1) (fE p h) (CE * (1 / 5 : ℝ) ^ (N - (h + 1)))) {P₀ : ℝ} (hOK : p.StepOK p.δ p.Mc k k.c₂ h P₀)
    {ρ τ₁ : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hτ0 : 0 < τ₁) (n1 : 70000 * c ≤ 1) (n2 : c ≤ k.c₂) (n3 : 8400 * c ≤ τ₁) (n4 : 12 * 3 ^ 9 * ρ ≤ τ₁) (n5 : k.Cm * (2 * τ₁) ≤ cf) (n6 : 2 * τ₁ ≤ k.c₂) (n7 : 6000 * τ₁ ≤ 1)
    (n8 : 2100 * c ≤ τ₁) {F : FF M N} (hFc : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) c)
    {H : Matrix (Lb (side M h)) (Lb (side M h)) ℝ} (hH : H.IsSymm) (hl : ∀ y : Lb (side M h) → ℂ, Filter.Tendsto (fun r : ℂ => (p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (fun u => r * y u) - p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ 0) / r ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds (1 / 2 * ∑ u, y u * ∑ u', (H u u' : ℂ) * y u'))) :
    ∃ a : ℝ, 0 < a ∧ (∀ q, DifferentiableOn ℂ (fun v => OnS.ff p h F 1 v q) (Metric.ball 0 (a / p.ek h))) ∧
      ∀ u u', ‖∑ q, d2 (fun v => OnS.ff p h F 1 v q) 0 u u' - (H u u' : ℂ)‖ ≤ cV gM CE ρ τ₁ * c * Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ)) := by
  have hek : 0 < p.ek h := OnS.ek_pos p h he
  have hgM := B.hg
  have hCm := k.Cm_le
  have hk0 := k.c₀_pos; have hk1 := k.c₁_pos; have hk2 := k.c₂_pos
  have hcc : c ≤ k.c₀ / 5 := by
    have := k.small.1
    have h1 : k.c₂ ≤ k.c₀ / 25 := le_trans (by nlinarith) this
    linarith
  have hs1 : SysH N h gM (SysPt (Si (side M N))) := MiP.sysPt_H hgM.le
  -- the coefficients
  set T : ℝ := τ₁ / (2100 * c) with hT
  have hT4 : 4 ≤ T := by rw [hT, le_div_iff₀ (by positivity)]; linarith
  obtain ⟨cc, c₀, b1, b2, b3⟩ := OnS.coefE (gL := gM / 2) p B.hc₀ hgM B.hg1 B.F1 B.hol B.div hh he B.hx hs1 hgM.le (by positivity) (by linarith) hc.le n1 n2 hx (fun _ => hFc) hFb hcf hCE hE hT4 hρ (τ₁ := τ₁) (by rw [hT]; field_simp; exact le_rfl) n4 n5 n6 n7 B.hg1
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  -- small labels
  set a : ℝ := min ρ (min (c / (12 * k.Cm)) (k.c₁ / 6)) with ha
  have ha0 : 0 < a := lt_min hρ (lt_min (by positivity) (by positivity))
  have ha1 : a ≤ ρ := min_le_left _ _
  have ha2 : 12 * k.Cm * a ≤ c := by
    have := (min_le_right ρ (min (c / (12 * k.Cm)) (k.c₁ / 6))).trans (min_le_left _ _)
    rw [← ha, le_div_iff₀ (by positivity)] at this; linarith
  have ha3 : 6 * a ≤ k.c₁ := by have := (min_le_right ρ (min (c / (12 * k.Cm)) (k.c₁ / 6))).trans (min_le_right _ _); rw [← ha] at this; linarith
  have hae : a / p.ek h ≤ ρ / p.ek h := div_le_div_of_nonneg_right ha1 hek.le
  -- the vacuum
  have hcr0 : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < a / p.ek h) → Crit p.K (h + 1) p.x₀ (p.dsp h ⟨0, 0, 0⟩ v) (OnS.dZt p h ⟨0, 0, 0⟩ 1 v) (OnS.dZt' p h ⟨0, 0, 0⟩ 1 v) (OnS.dBt p h ⟨0, 0, 0⟩ 1 v) := fun v hv =>
    (OnS.dspW hgM.le p B.hc₀ B.F1 F3 B.div hh he B.hx hc.le n2 hx (VaP.crit0 p hh.le) (VaP.fbd_zero h hc.le) ha0.le ha2 ha3 v fun u => (hv u).le).1
  have hfo0 := firstOrd p.δ p.Mc gM k B.hδ B.hMc hgM B.hg1 B.F1 F3 B.hol M N h hh p P₀ hOK _ (VaP.crit0 p hh.le) (VaP.fbd_zero h (by positivity))
  have hH2 := OnS.ord2 (c := fun q α => c₀ q α ω₀) p hh (ρ := a / p.ek h) (by positivity) hcr0 (fun v hv q => by have := (b3 v (fun u => (hv u).trans_le hae) q ω₀).2; rwa [OnS.ff_zero p hh] at this) hfo0 hH hl
  -- the data of `F`
  have hdt := OnS.dbd_of (TaP.lip_mono hs1 (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : N - (h + 1) ≤ N - h)) hgM.le) : SysH N (h + 1) gM (SysPt _)) hgM.le B.hg1 B.hi p.K hc.le (by have h70 := k.lam_le₂ n2; have h71 := mul_nonneg lamHi_pos.le hc.le; linarith) B.hx
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) B.hx).trans hx) (F := fun _ => F) (fun _ => (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ hFc).2.2 (h + 1) (Nat.le_succ h) hh) (MiP.FBd.mono' (TaP.fbd_up hc.le hh hFb) (by linarith))
  have hd1 : ∀ x, ‖F.dat (h + 1) p.x₀ x‖ ≤ 2100 * c * (1 / 5 : ℝ) ^ (N - (h + 1)) := fun x => by
    obtain ⟨x', rfl⟩ := MiP.fib_ne (M := M) B.hi x; exact (hdt.ζ_le x').norm_le ω₀
  have hd2 : ∀ x, ‖F.dat' (h + 1) p.x₀ x‖ ≤ 2100 * c * (1 / 5 : ℝ) ^ (N - (h + 1)) := fun x => by
    obtain ⟨x', rfl⟩ := MiP.fib_ne (M := M) B.hi x; exact (hdt.ζ'_le x').norm_le ω₀
  have hd3 : ∀ b, ‖Qb N (h + 1) F.α b‖ ≤ 2100 * c * (1 / 5 : ℝ) ^ (N - (h + 1)) := fun ⟨x, μ⟩ => by
    obtain ⟨x', rfl⟩ := MiP.fib_ne (M := M) B.hi x; exact (hdt.a_le x' μ).norm_le ω₀
  have h6a : 2100 * c + 6 * a ≤ 2 * τ₁ := by nlinarith
  have hhol := ff_hol B hh he hE (F := F) (τ₀ := 2100 * c) (by positivity) ha0 (h6a.trans n6) ((mul_le_mul_of_nonneg_left h6a (by linarith)).trans n5) hd1 hd2 hd3
  refine ⟨a, ha0, hhol, fun u u' => ?_⟩
  have hcd := fun q => coef_der (c := fun α => cc q α ω₀) (Φ := fun v => OnS.ff p h F 1 v q) (ρ := a / p.ek h) (by positivity) (fun v hv => (b3 v (fun u => (hv u).trans_le hae) q ω₀).1) Metric.isOpen_ball (Metric.mem_ball_self (by positivity)) (hhol q)
  have e1 : ∀ q, d2 (fun v => OnS.ff p h F 1 v q) 0 u u' = (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * cc q (ex2 u u') ω₀ := fun q => (hcd q).2 u u'
  rw [Finset.sum_congr rfl fun q _ => e1 q, ← hH2 u u', ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hn2 : ‖(@ite ℂ (u = u') (Classical.propDecidable _) 2 1)‖ ≤ 2 := by split_ifs <;> norm_num
  have hterm : ∀ q, ‖cc q (ex2 u u') ω₀ - c₀ q (ex2 u u') ω₀‖ ≤ 4 * (CE + 5) * 54 ^ 2 / ρ ^ 2 * (4200 / τ₁) * c * (dc (gM / 2) (n := side M h) q u * dc (gM / 2) (n := side M h) q u') := fun q => by
    obtain ⟨x, rfl⟩ := MiP.fib_ne (M := M) B.hi q
    refine ((b2 x (ex2 u u')).norm_le ω₀).trans ?_
    rw [supp2, deg2]
    have hnet : ∀ S : Finset (Lb (side M h)), u ∈ S → u' ∈ S → Real.exp (-(gM / 2) * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) ≤ dc (gM / 2) (n := side M h) (prj N (h + 1) x) u * dc (gM / 2) (n := side M h) (prj N (h + 1) x) u' := fun S hu hu' => by
      unfold dc
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : ∀ v ∈ S, (dT (prj N (h + 1) x) (cbL v) : ℝ) ≤ netL (n := side M h) (prj N (h + 1) x) S := fun v hv => by
        obtain ⟨z, hz, hd⟩ := netLow NewLeanP5.dT (fun u : Lb (side M h) => ({cbL u} : Finset (Si (side M (h + 1))))) MiP.cubesT (fun _ => Finset.singleton_nonempty _) (prj N (h + 1) x) S v hv
        rw [Finset.mem_singleton] at hz; subst hz
        exact_mod_cast hd
      have h2 := h1 u hu; have h3 := h1 u' hu'
      nlinarith
    have hcard : (54 : ℝ) ^ ({u, u'} : Finset (Lb (side M h))).card ≤ 54 ^ 2 := pow_le_pow_right₀ (by norm_num) Finset.card_le_two
    have key : ∀ S : Finset (Lb (side M h)), u ∈ S → u' ∈ S → S.card ≤ 2 → 4 * ((CE + 5) / p.ek h ^ 2) * 54 ^ S.card * (p.ek h / ρ) ^ 2 * Real.exp (-(gM / 2) * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) * (2 / T) ≤
        4 * (CE + 5) * 54 ^ 2 / ρ ^ 2 * (4200 / τ₁) * c * (dc (gM / 2) (n := side M h) (prj N (h + 1) x) u * dc (gM / 2) (n := side M h) (prj N (h + 1) x) u') := fun S hu hu' hS => by
      have h1 : (54 : ℝ) ^ S.card ≤ 54 ^ 2 := pow_le_pow_right₀ (by norm_num) hS
      calc _ ≤ 4 * ((CE + 5) / p.ek h ^ 2) * 54 ^ 2 * (p.ek h / ρ) ^ 2 * (dc (gM / 2) (n := side M h) (prj N (h + 1) x) u * dc (gM / 2) (n := side M h) (prj N (h + 1) x) u') * (2 / T) := by
            gcongr
            exact hnet S hu hu'
        _ = _ := by rw [hT]; field_simp; ring
    exact key _ (by simp) (by simp) (@Finset.card_le_two _ (fun a b => Classical.propDecidable _) _ _)
  have hconv := conv2 (n := side M h) (gL := gM / 2) (by positivity) u u'
  have e4 : gM / 2 / 4 = gM / 8 := by ring
  rw [e4] at hconv
  have hsum := (norm_sum_le (univ : Finset (Si (side M (h + 1)))) fun q => cc q (ex2 u u') ω₀ - c₀ q (ex2 u u') ω₀).trans (Finset.sum_le_sum fun q _ => hterm q)
  rw [← Finset.mul_sum] at hsum
  have hK : 0 ≤ 4 * (CE + 5) * 54 ^ 2 / ρ ^ 2 * (4200 / τ₁) * c := by positivity
  calc _ ≤ 2 * (4 * (CE + 5) * 54 ^ 2 / ρ ^ 2 * (4200 / τ₁) * c * (ToP.Ssh (gM / 8) * Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ)))) := by
        refine mul_le_mul hn2 (hsum.trans (mul_le_mul_of_nonneg_left hconv hK)) (norm_nonneg _) (by norm_num)
    _ = _ := by unfold cV; ring

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 13: the exponent of one cube as a function of the live labels: derivatives at the shift -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv)

attribute [local implicit_reducible] side

section
variable {L : Type} [Fintype L]

/-- derivatives after an affine map. -/
theorem d_aff {f : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) {a : L → ℂ} (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) (A : (L → ℂ) →ₗ[ℂ] (L → ℂ)) (v w : L → ℂ) :
    fderiv ℂ (fun x => f (a + A x)) 0 v = fderiv ℂ f a (A v) ∧ fderiv ℂ (fderiv ℂ fun x => f (a + A x)) 0 v w = fderiv ℂ (fderiv ℂ f) a (A v) (A w) := by
  set U' : Set (L → ℂ) := (fun x => a + x) ⁻¹' U with hU'
  have hc : Continuous fun x : L → ℂ => a + x := continuous_const.add continuous_id
  have hUo : IsOpen U' := hU.preimage hc
  have h0 : (0 : L → ℂ) ∈ U' := by show a + 0 ∈ U; rwa [add_zero]
  have hg : DifferentiableOn ℂ (fun x => f (a + x)) U' := hf.comp (differentiable_id.const_add a).differentiableOn fun x hx => hx
  have e1 : fderiv ℂ (fun x => f (a + x)) = fun x => fderiv ℂ f (a + x) := funext fun x => by rw [← fderiv_comp_add_left]
  constructor
  · let B : (L → ℂ) →L[ℂ] (L → ℂ) := LinearMap.toContinuousLinearMap A
    have h1 : HasFDerivAt (fun x => f (a + x)) (fderiv ℂ f a) (B 0) := by
      have h2 := (hg.differentiableAt (hUo.mem_nhds h0)).hasFDerivAt
      have h3 : fderiv ℂ (fun x => f (a + x)) 0 = fderiv ℂ f a := by rw [e1]; exact congrArg (fderiv ℂ f) (add_zero a)
      rw [h3] at h2; rwa [map_zero]
    exact congrArg (fun l : (L → ℂ) →L[ℂ] ℂ => l v) (h1.comp 0 B.hasFDerivAt).fderiv
  · have h2 := d2_comp hUo h0 hg A v w
    rw [h2, e1]
    have := fderiv_comp_add_left (𝕜 := ℂ) (f := fderiv ℂ f) (x := 0) a
    rw [this, add_zero]

/-- the labels of a set only. -/
def cut (I : Set L) : (L → ℂ) →ₗ[ℂ] (L → ℂ) where
  toFun v := fun u => if u ∈ I then v u else 0
  map_add' v v' := by funext u; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem cut_single (I : Set L) (u : L) : cut I (Pi.single u 1) = if u ∈ I then Pi.single u 1 else 0 := by
  funext j
  show (if j ∈ I then (Pi.single u 1 : L → ℂ) j else 0) = _
  by_cases hj : j = u
  · subst hj; split_ifs <;> rfl
  · rw [Pi.single_eq_of_ne hj]
    split_ifs <;> simp [Pi.single_eq_of_ne hj]

/-- the derivatives of the real part of a holomorphic function at `a`, in the labels of `I`. -/
theorem der_cut {f : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) {a : L → ℂ} (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) (I : Set L) {φ : (L → ℝ) → ℝ} (h : ∀ᶠ η in 𝓝 (0 : L → ℝ), φ η = (f fun u => a u + if u ∈ I then (η u : ℂ) else 0).re) :
    C2 φ ∧ (∀ u, dv1 φ u = if u ∈ I then (d1 f a u).re else 0) ∧ ∀ u u', dv2 φ u u' = if u ∈ I ∧ u' ∈ I then (d2 f a u u').re else 0 := by
  let B : (L → ℂ) →L[ℂ] (L → ℂ) := LinearMap.toContinuousLinearMap (cut I)
  have hc : Differentiable ℂ fun x : L → ℂ => a + cut I x := B.differentiable.const_add a
  have hUo : IsOpen ((fun x : L → ℂ => a + cut I x) ⁻¹' U) := hU.preimage hc.continuous
  have h0 : (0 : L → ℂ) ∈ (fun x : L → ℂ => a + cut I x) ⁻¹' U := by show a + cut I 0 ∈ U; rwa [map_zero, add_zero]
  have hg : DifferentiableOn ℂ (fun x => f (a + cut I x)) ((fun x : L → ℂ => a + cut I x) ⁻¹' U) := hf.comp hc.differentiableOn fun x hx => hx
  obtain ⟨c1, c2, c3⟩ := re_der (φ := φ) hUo hg h0 (h.mono fun η hη => by rw [hη, zero_add]; rfl)
  refine ⟨c1, fun u => ?_, fun u u' => ?_⟩
  · rw [c2 u]
    unfold d1
    rw [(d_aff hU ha hf (cut I) _ 0).1, cut_single]
    split_ifs
    · rfl
    · rw [map_zero]; rfl
  · rw [c3 u u']
    unfold d2
    rw [(d_aff hU ha hf (cut I) _ _).2, cut_single, cut_single]
    by_cases h1 : u ∈ I
    · by_cases h2 : u' ∈ I
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_neg h2, map_zero, if_neg (fun h' : u ∈ I ∧ u' ∈ I => h2 h'.2)]; rfl
    · rw [if_neg h1, map_zero, if_neg (fun h' : u ∈ I ∧ u' ∈ I => h1 h'.1)]; rfl
end

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {Rc : ℕ} {c Ω : ℝ} {ρ gL cf cb Cp c₂' CE : ℝ}

/-- the exponent at the cube `q`: energy, and the kernel of the block at its corner. -/
def eQ (P : RPar g) (h : ℕ) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ :=
  P.eL h (P.cn h σ y w fun u => S u + η u) q + if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0

/-- the live labels near a cube. -/
def Lv (P : RPar g) (h : ℕ) (σ : Fam g) (z : Si (side M (h + 1))) (R : ℕ) : Set (Lb (side M h)) := {u | cbL u ∉ HO σ h ∧ dT (cbL u) z ≤ R}
/-- the base point: the labels relative to the centre at the shift, cut off. -/
def bs (P : RPar g) (h : ℕ) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) (z : Si (side M (h + 1))) (R : ℕ) (u : Lb (side M h)) : ℂ :=
  if dT (cbL u) z ≤ R then (Lcs P h (HO σ h) w S y u : ℂ) else 0

/-- **the derivatives of the exponent of one cube at the shift.** -/
theorem phi_der (hrh : 100 ≤ P.rh (h + 1)) (hL : EffLin) (hC : EffCen) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h (P.s h) Rc c) (Q : N7 P.p k gM Cd Cc c ρ g' gL cf cb Cp c₂' h Rc (P.rh (h + 1) / 4)) (hgL : 0 ≤ gL) {cR : ℝ}
    (C₀ : Cm8 P.p k gM cs Cd Cc c₁ g' h (P.s h) Rc cR) (C' : C7 P.p k cs Cd (P.s h) cR P.c₇ Ω) (hτ1 : tau6 k gM Cd Cc c ρ Rc ≤ 1) (hCE : 0 ≤ CE)
    {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) (hF₀ : Rf P.p h (SysPt _) (fun _ => F) cR) {y : Yy (side M h)} {lam : Si (side M h) → ℝ}
    (hE : Loc P.p gM cf (h + 1) (fE P.p h) (CE * (1 / 5 : ℝ) ^ (g.N - (h + 1)))) {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + P.rh (h + 1) / 4 ≤ r) (H : ∀ x : Si (side M (h + 1)), dT x z ≤ r + 8 → Nr P h (P.s h) Ω F y lam (bl (n := side M h) x))
    {Ω₁ T : ℝ} (hΩ₁ : 0 ≤ Ω₁) (hT : 0 < T) (hcu : ∀ q' : Pl (side M (h + 1)), pB r z q' → |cuR (ang (h + 1) F) q'| ≤ Ω₁) (hT1 : 200 * (P.p.ek h * T) ≤ 1) (hT2 : T ≤ ρ / P.p.ek h)
    (hΩ1 : (P.rh (h + 1) : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) ≤ 1) (hΩ2 : (P.rh (h + 1) : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) ≤ tau6 k gM Cd Cc c ρ Rc)
    {σ : Fam g} {w : Wd M} {S : Lb (side M h) → ℝ} (hb : ∀ u : Lb (side M h), dT (cbL u) z ≤ r + 8 → |Lcs P h (HO σ h) w S y u| ≤ T / 2) :
    C2 (eQ P h σ y w S q) ∧ (∀ u, dv1 (eQ P h σ y w S q) u = if u ∈ Lv P h σ z (r + 8) then (d1 (TA P.p h (P.s h) F lam z r (P.rh (h + 1) / 4) q) (bs P h σ y w S z (r + 8)) u).re else 0) ∧
      ∀ u u', dv2 (eQ P h σ y w S q) u u' = if u ∈ Lv P h σ z (r + 8) ∧ u' ∈ Lv P h σ z (r + 8) then (d2 (TA P.p h (P.s h) F lam z r (P.rh (h + 1) / 4) q) (bs P h σ y w S z (r + 8)) u u').re else 0 := by
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h C.B.e_pos
  have hρ := Q.rho
  have hhol := ((TT C Q hτ1 (AdS.sysPt_h (g := g) (h + 1) C.hg') hF lam hgL hCE hE hq).1 fun i => i.elim).1
  have hbs : bs P h σ y w S z (r + 8) ∈ Metric.ball (0 : Lb (side M h) → ℂ) (2 * ρ / P.p.ek h) := by
    rw [mem_ball_zero_iff]
    have h1 : ‖bs P h σ y w S z (r + 8)‖ ≤ T / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u => by
      unfold bs
      split_ifs with hu
      · rw [AdS.nr]; exact hb u hu
      · rw [norm_zero]; positivity
    have h2 : 0 < ρ / P.p.ek h := by positivity
    rw [mul_div_assoc]; linarith
  refine der_cut Metric.isOpen_ball hbs hhol (Lv P h σ z (r + 8)) ?_
  have hsm : ∀ᶠ η in 𝓝 (0 : Lb (side M h) → ℝ), ‖η‖ < T / 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Lb (side M h) → ℝ) (by positivity : 0 < T / 2)] with η hη
    exact mem_ball_zero_iff.1 hη
  filter_upwards [hsm] with η hη
  -- the labels, cut off
  set L : Lb (side M h) → ℝ := fun u => if dT (cbL u) z ≤ r + 8 then Ltt P h (HO σ h) w S η y u else 0 with hLd
  have hLT : ∀ u, |L u| ≤ T := fun u => by
    rw [hLd]; simp only
    split_ifs with hu
    · unfold Ltt
      refine (abs_add_le _ _).trans ?_
      have h1 := hb u hu
      have h2 : |liv (HO σ h) η u| ≤ T / 2 := by
        unfold liv; split_ifs
        · rw [abs_zero]; positivity
        · exact (norm_le_pi_norm η u).trans hη.le
      linarith
    · rw [abs_zero]; exact hT.le
  obtain ⟨n1, n2⟩ := AdS.cn_L (P := P) (h := h) C.B.e_pos σ y w S η
  have hT2' : T ≤ 2 * ρ / P.p.ek h := by
    have : 0 < ρ / P.p.ek h := by positivity
    rw [mul_div_assoc]; linarith
  have hreal := TA_real (Y := P.cn h σ y w fun u => S u + η u) (L := L) hrh hL hC C Q hgL C₀ C' hF hF₀ hE hq H hΩ₁ hT.le hcu hT1 hT2' hΩ1 hΩ2 hLT (fun x hx => by
      rw [n1 x]
      have h1 : ∀ i, L (Sum.inl (x, i)) = Ltt P h (HO σ h) w S η y (Sum.inl (x, i)) := fun i => if_pos (show dT x z ≤ r + 8 by omega)
      rw [h1, h1]) (fun b hb1 hb2 => by
      rw [n2]
      refine AdS.fib_cg (n := side M h) b (fun _ => rfl) fun b' hb' => ?_
      unfold lnk
      split_ifs with hx
      · have h1 : L (Sum.inr ⟨b', hx⟩) = Ltt P h (HO σ h) w S η y (Sum.inr ⟨b', hx⟩) := if_pos (show dT b'.1 z ≤ r + 8 by
          have h2 := MiP.dT_tri b'.1 b.1 z
          rw [MiP.dT_comm b'.1 b.1] at h2; omega)
        show Circle.exp (_ + P.p.ek h * Ltt P h (HO σ h) w S η y (Sum.inr ⟨b', hx⟩)) = Circle.exp (_ + P.p.ek h * L (Sum.inr ⟨b', hx⟩))
        rw [h1]
      · rfl) ⟨_, _, n2⟩
  unfold eQ
  rw [hreal]
  congr 2
  funext u
  rw [hLd]; simp only
  unfold bs Ltt Lv liv
  by_cases hu : dT (cbL u) z ≤ r + 8
  · by_cases hH : cbL u ∈ HO σ h
    · rw [if_pos hu, if_pos hu, if_pos hH, if_neg fun h' => h'.1 hH]; push_cast; ring
    · rw [if_pos hu, if_pos hu, if_neg hH, if_pos (show u ∈ {u : Lb (side M h) | cbL u ∉ HO σ h ∧ dT (cbL u) z ≤ r + 8} from ⟨hH, hu⟩)]; push_cast; ring
  · rw [if_neg hu, if_neg hu, if_neg fun h' => hu h'.2]; simp

end

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 14: the numbers of a step; the reference of a cube near the live set -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

/-- the constants of the class. -/
structure Cs [LamR] where
  k : MinC
  gM : ℝ
  cs : ℝ
  Cd : ℝ
  Cc : ℝ
  c₁ : ℝ
  Cp : ℝ
  c₂' : ℝ
  CE : ℝ
  cf : ℝ
  cb : ℝ
  ρ : ℝ
  cN : ℝ

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the radius of a block of cubes that is handled with one reference. -/
def rr (P : RPar g) (h : ℕ) : ℕ := 2 * (P.rh (h + 1) / 4) + 20
/-- the bound of the labels. -/
def TT0 (P : RPar g) (K : ℝ) (h : ℕ) : ℝ := 3 * (K ^ 2 * P.pk (h + 1))
def Rcc (P : RPar g) (h : ℕ) : ℕ := (P.s h - 1) / 2

/-- all that is used of the parameters in one step. -/
structure Al [LamR] (P : RPar g) (B : Cs) (g' K cR : ℝ) (h : ℕ) : Prop where
  G : Gd P B.k B.gM B.cs
  hh : h < g.N
  K1 : 1 ≤ K
  C : Cm8 P.p B.k B.gM B.cs B.Cd B.Cc B.c₁ g' h (P.s h) (Rcc P h) B.cN
  C₀ : Cm8 P.p B.k B.gM B.cs B.Cd B.Cc B.c₁ g' h (P.s h) (Rcc P h) cR
  cRN : cR ≤ B.cN
  big : ∀ i, 25 ≤ P.rh i
  C' : C7 P.p B.k B.cs B.Cd (P.s h) cR P.c₇ (P.Omg K h)
  Q : N7 P.p B.k B.gM B.Cd B.Cc B.cN B.ρ g' (B.gM / 2) B.cf B.cb B.Cp B.c₂' h (Rcc P h) (P.rh (h + 1) / 4)
  τ1 : tau6 B.k B.gM B.Cd B.Cc B.cN B.ρ (Rcc P h) ≤ 1
  CE0 : 0 ≤ B.CE
  hE : Loc P.p B.gM B.cf (h + 1) (fE P.p h) (B.CE * (1 / 5 : ℝ) ^ (g.N - (h + 1)))
  F3 : MinF3 P.p.δ P.p.Mc B.gM B.k
  OK : P.p.StepOK P.p.δ P.p.Mc B.k B.k.c₂ h (P.P1 h)
  T0 : 0 < TT0 P K h
  T1 : 200 * (P.p.ek h * TT0 P K h) ≤ 1
  T2 : TT0 P K h ≤ B.ρ / P.p.ek h
  O0 : 0 ≤ P.Omg K h
  O1 : (P.rh (h + 1) : ℝ) * (P.Omg K h + 4 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h)))) ≤ 1
  O2 : (P.rh (h + 1) : ℝ) * (P.Omg K h + 4 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h)))) ≤ tau6 B.k B.gM B.Cd B.Cc B.cN B.ρ (Rcc P h)

variable [LamR]
variable {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

/-- admissible families without regions as parameters. -/
def Ad1 (P : RPar g) (K cR : ℝ) (h : ℕ) (s : Sys (Si (side M g.N))) (σ : Fam g) (w : Wd M) (y : s.Om → Yy (side M h)) : Prop := P.Adm K cR 1 h s σ ∅ w fun ω _ => y ω

theorem adm_fix {t : ℝ} {s : Sys (Si (side M g.N))} {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (H : P.Adm K cR t h s K₁ J w Y) (κ₁ : ↥J → Bool) : P.Adm K cR t h s (stK K₁ J κ₁) ∅ w fun ω _ => Y ω κ₁ where
  A1 := fun ω k k' c => absurd c.2 (Finset.notMem_empty _)
  A2 := fun ω ω' k x hx => by rw [AdS.stK_nil] at hx; exact H.A2 ω ω' κ₁ x hx
  A3 := fun k q hq => by
    simp only [AdS.stK_nil] at hq
    exact H.A3 κ₁ q hq
  A4 := fun ω k => by rw [AdS.stK_nil]; exact H.A4 ω κ₁

/-- the references of a family. -/
theorem ad_A3 {s : Sys (Si (side M g.N))} {σ : Fam g} {w : Wd M} {y : s.Om → Yy (side M h)} (H : Ad1 P K cR h s σ w y) : AdS.A3h P K h s σ y cR := fun q hq => by
  obtain ⟨lam, F, h1, h2, h3⟩ := H.A3 (fun _ => false) q fun x hx => by rw [AdS.stK_nil]; exact hq x hx
  rw [one_mul] at h1
  exact ⟨lam, F, h1, fun ω p hp => by have := h2 ω p hp; rwa [one_mul] at this, h3⟩

theorem ad_A2 {s : Sys (Si (side M g.N))} {σ : Fam g} {w : Wd M} {y : s.Om → Yy (side M h)} (H : Ad1 P K cR h s σ w y) (ω ω' : s.Om) (x : Si (side M h)) (hx : ∃ z ∈ RR σ h, dT x z ≤ 4 * P.rh h) : agr (y ω) (y ω') x :=
  H.A2 ω ω' (fun _ => false) x (by rw [AdS.stK_nil]; exact hx)

theorem ad_A4 {s : Sys (Si (side M g.N))} {σ : Fam g} {w : Wd M} {y : s.Om → Yy (side M h)} (H : Ad1 P K cR h s σ w y) (ω : s.Om) : P.OKw K σ w (g.N - h) h (y ω) := by
  have := H.A4 ω fun _ => false
  rwa [AdS.stK_nil] at this

/-- the numbers of the radii. -/
theorem rads (H : Al P B g' K cR h) : 1000 ≤ P.rh (h + 1) ∧ 10 * P.s h + 60 ≤ P.rh (h + 1) ∧ P.rh (h + 1) ≤ 10 * P.s h + 70 ∧ P.rh (h + 1) ≤ 3 * P.rh h ∧ 4 * (P.rh (h + 1) / 4) ≤ P.rh (h + 1) ∧ P.rh (h + 1) ≤ 4 * (P.rh (h + 1) / 4) + 3 :=
  ⟨H.G.big h H.hh, H.G.s2 h H.hh, H.G.s3 h H.hh, H.G.r3 h H.hh, by omega, by omega⟩

/-- `z` is near the live set. -/
def NrL (P : RPar g) (h : ℕ) (σ : Fam g) (z : Si (side M (h + 1))) : Prop := ∃ z', z' ∉ HO σ h ∧ dT z' z ≤ 2 * P.rh (h + 1)

/-- what is known of a reference at `z`. -/
structure Rz (P : RPar g) (B : Cs) (K cR : ℝ) (h : ℕ) (s : Sys (Si (side M g.N))) (y : s.Om → Yy (side M h)) (z : Si (side M (h + 1))) (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N) : Prop where
  rf : Rf P.p h s F cR
  nr : ∀ ω, ∀ x : Si (side M (h + 1)), dT x z ≤ rr P h + 8 → Nr P h (P.s h) (P.Omg K h) (F ω) (y ω) lam (bl (n := side M h) x)
  cu : ∀ ω, ∀ q' : Pl (side M (h + 1)), pB (rr P h) z q' → |cuR (ang (h + 1) (F ω)) q'| ≤ P.Omg K h

/-- **the reference of a cube near the live set.** -/
theorem refz (H : Al P B g' K cR h) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {σ : Fam g} {w : Wd M} {y : s.Om → Yy (side M h)} (hY : Ad1 P K cR h s σ w y) {z : Si (side M (h + 1))} (hz : NrL P h σ z) :
    ∃ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), Rz P B K cR h s y z lam F := by
  obtain ⟨z', hz', hzz⟩ := hz
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have G := H.G
  have hh := H.hh
  have C := H.C₀
  have hsM : SysH g.N h B.gM s := CoP.sys_mono (AdS.sysH_up hh C.hg' hs) (by linarith [C.hg2, C.B.hg])
  have hCd9 := AdS.Cdc_le C
  obtain ⟨lam, F, h1, h2, h3⟩ := ad_A3 hY (bl (n := side M h) z) (AdS.near_live G hh hz' (hzz.trans (by omega))).1
  have hF : Rf P.p h s F cR := ⟨fun ω => (h3 ω).crit, fun ω => (h3 ω).real, h1⟩
  have hang : ∀ ω b, |ang h (F ω) b| ≤ B.Cd * cR := fun ω => (AdS.fam_db C hsM hF ω (bl (n := side M h) z)).1
  have hnear : ∀ x : Si (side M (h + 1)), dT x z ≤ rr P h + 8 → dT z' x ≤ 3 * P.rh (h + 1) := fun x hx => by
    have := MiP.dT_tri z' z x; rw [MiP.dT_comm z x] at this; unfold rr at hx; omega
  have hblq : ∀ x : Si (side M (h + 1)), dT x z ≤ rr P h + 8 → ∀ v, dT v (bl (n := side M h) x) ≤ P.s h → dT v (bl (n := side M h) z) ≤ P.rh h := fun x hx v hv => by
    unfold rr at hx
    have a1 := AdS.dT_blk1 (h := h) (m := P.rh (h + 1) / 10 + 7) (z := x) (z' := z) (by omega)
    have a2 := MiP.dT_tri v (bl (n := side M h) x) (bl (n := side M h) z)
    omega
  have hpl : ∀ ω, ∀ x : Si (side M (h + 1)), dT x z ≤ rr P h + 8 → ∀ p : Pl (side M h), pB (P.s h) (bl (n := side M h) x) p → |Complex.arg (plaqU (cl (y ω).2) p)| ≤ P.Omg K h := fun ω x hx p hp => by
    obtain ⟨lx, Fx, b1, b2, b3⟩ := ad_A3 hY (bl (n := side M h) x) (AdS.near_live G hh hz' (hnear x hx)).1
    have hFx : Rf P.p h s Fx cR := ⟨fun ω => (b3 ω).crit, fun ω => (b3 ω).real, b1⟩
    have ha := (AdS.fam_db C hsM hFx ω (bl (n := side M h) z)).1
    have hin : ∀ v, dT v (bl (n := side M h) x) ≤ P.s h → dT v (bl (n := side M h) x) ≤ P.rh h := fun v hv => by omega
    rw [AdS.ref_pl (fun b h1 h2 => AdS.ref_u hh.le (b3 ω) (hin _ h1) (hin _ h2)) hp ((AdS.cuR_le ha p).trans (by linarith))]
    refine AdS.cu_avg hh.le p fun p' hp' => b2 ω p' ?_
    have a1 : dT p.1 (bl (n := side M h) x) ≤ P.s h := by simpa using hp 0 0
    have a2 := MiP.dT_tri (prj g.N h p'.1) p.1 (bl (n := side M h) x)
    omega
  refine ⟨lam, F, hF, fun ω x hx => AdS.nr_of hh.le (h3 ω) (hblq x hx) (fun b => (hang ω b).trans (by linarith)) (hpl ω x hx), fun ω q' hq' => ?_⟩
  refine AdS.cu_avg (h := h + 1) hh q' fun p' hp' => (h2 ω p' ?_).trans ?_
  · have a1 : dT q'.1 z ≤ rr P h := by simpa using hq' 0 0
    have a2 := MiP.dT_tri (prj g.N (h + 1) p'.1) q'.1 z
    have a3 : prj g.N h p'.1 = bl (n := side M h) (prj g.N (h + 1) p'.1) := EnG.prj_step hh p'.1
    rw [a3]
    unfold rr at a1
    have a4 := AdS.dT_blk1 (h := h) (m := P.rh (h + 1) / 10 + 6) (z := prj g.N (h + 1) p'.1) (z' := z) (by omega)
    omega
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) H.O0

/-- the labels relative to the centre near the live set. -/
theorem lab_bd (H : Al P B g' K cR h) {σ : Fam g} {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1)) {z : Si (side M (h + 1))} (hz : NrL P h σ z) (u : Lb (side M h)) (hu : dT (cbL u) z ≤ rr P h + 8) :
    |Lcs P h (HO σ h) w S y u| ≤ K ^ 2 * P.pk (h + 1) := by
  obtain ⟨z', hz', hzz⟩ := hz
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  unfold Lcs
  split_ifs with hH
  · refine AdS.heldL_le H.C.B.e_pos σ y w 0 hH (AdS.OKw_one H.hh hOK _ hH (AdS.near_live H.G H.hh hz' ?_).2)
    have := MiP.dT_tri z' z (cbL u); rw [MiP.dT_comm z (cbL u)] at this; unfold rr at hu; omega
  · exact hS u

theorem T0_eq : TT0 P K h / 2 = 3 / 2 * (K ^ 2 * P.pk (h + 1)) := by unfold TT0; ring
theorem Kp_nn : 0 ≤ K ^ 2 * P.pk (h + 1) := mul_nonneg (sq_nonneg _) (TyR.pk_nn _)

/-- **the derivatives of the exponent of one cube**, with a reference at `z`. -/
theorem eQ_der (H : Al P B g' K cR h) {σ : Fam g} {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1)) {z : Si (side M (h + 1))} (hz : NrL P h σ z)
    {lam : Si (side M h) → ℝ} {F : FF M g.N} (R : Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {q : Si (side M (h + 1))} (hq : dT q z ≤ P.rh (h + 1) / 4 + 20) :
    C2 (eQ P h σ y w S q) ∧ (∀ u, dv1 (eQ P h σ y w S q) u = if u ∈ Lv P h σ z (rr P h + 8) then (d1 (TA P.p h (P.s h) F lam z (rr P h) (P.rh (h + 1) / 4) q) (bs P h σ y w S z (rr P h + 8)) u).re else 0) ∧
      ∀ u u', dv2 (eQ P h σ y w S q) u u' = if u ∈ Lv P h σ z (rr P h + 8) ∧ u' ∈ Lv P h σ z (rr P h + 8) then (d2 (TA P.p h (P.s h) F lam z (rr P h) (P.rh (h + 1) / 4) q) (bs P h σ y w S z (rr P h + 8)) u u').re else 0 := by
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  have hKp := Kp_nn (P := P) (K := K) (h := h)
  have hF : Rf P.p h (SysPt _) (fun _ => F) B.cN := ⟨R.rf.cr, R.rf.re, MiP.FBd.mono' R.rf.bd H.cRN⟩
  exact phi_der (by have := (rads H).1; omega) effLin effCen H.C H.Q (by have := H.C.B.hg; positivity) H.C₀ H.C' H.τ1 H.CE0 hF R.rf H.hE (by unfold rr; omega) (R.nr ω₀) H.O0 H.T0 (R.cu ω₀) H.T1 H.T2 H.O1 H.O2
    fun u hu => (lab_bd H hOK hS hz u hu).trans (by rw [T0_eq]; linarith)

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 15: the energy of the step as a sum over cubes; gradient and form at live labels -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

section
variable {L : Type} [Fintype L]

/-- a function that does not read a label has no derivatives in it. -/
theorem indep {φ : (L → ℝ) → ℝ} (u : L) (h : ∀ η η' : L → ℝ, (∀ v, v ≠ u → η v = η' v) → φ η = φ η') : dv1 φ u = 0 ∧ (∀ u', dv2 φ u u' = 0) ∧ ∀ u', dv2 φ u' u = 0 := by
  have hs : ∀ (η : L → ℝ) (r : ℝ), φ (η + r • Pi.single u 1) = φ η := fun η r => h _ _ fun v hv => by
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hv, smul_zero, add_zero]
  have hline : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (L → ℝ) → E), (∀ (η : L → ℝ) (r : ℝ), f (η + r • Pi.single u 1) = f η) → ∀ η, fderiv ℝ f η (Pi.single u 1) = 0 := fun {E} _ _ f hf η => by
    by_cases hd : DifferentiableAt ℝ f η
    · have h1 : HasDerivAt (fun r : ℝ => η + r • (Pi.single u 1 : L → ℝ)) (Pi.single u 1) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single u 1 : L → ℝ)).const_add η
      have h2 : HasFDerivAt f (fderiv ℝ f η) (η + (0 : ℝ) • (Pi.single u 1 : L → ℝ)) := by rw [zero_smul, add_zero]; exact hd.hasFDerivAt
      have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
      have h4 : (f ∘ fun r : ℝ => η + r • (Pi.single u 1 : L → ℝ)) = fun _ => f η := funext fun r => hf η r
      rw [h4] at h3
      exact h3.unique (hasDerivAt_const _ _)
    · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  have hf' : ∀ (η : L → ℝ) (r : ℝ), fderiv ℝ φ (η + r • Pi.single u 1) = fderiv ℝ φ η := fun η r => by
    have h1 : (fun x => φ (x + r • Pi.single u 1)) = φ := funext fun x => hs x r
    rw [← fderiv_comp_add_right, h1]
  refine ⟨hline φ hs 0, fun u' => ?_, fun u' => ?_⟩
  · unfold dv2; rw [hline _ hf' 0]; rfl
  · unfold dv2
    by_cases hd : DifferentiableAt ℝ (fderiv ℝ φ) 0
    · have h1 : HasFDerivAt (fun η => fderiv ℝ φ η (Pi.single u 1)) ((ContinuousLinearMap.apply ℝ ℝ (Pi.single u 1 : L → ℝ)).comp (fderiv ℝ (fderiv ℝ φ) 0)) 0 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single u 1 : L → ℝ)).hasFDerivAt.comp 0 hd.hasFDerivAt
      have h2 : (fun η => fderiv ℝ φ η (Pi.single u 1)) = fun _ => 0 := funext fun η => hline φ hs η
      rw [h2] at h1
      have h3 := h1.unique (hasFDerivAt_const _ _)
      exact congrArg (fun l : (L → ℝ) →L[ℝ] ℝ => l (Pi.single u' 1)) h3
    · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

theorem C2.of_contDiff {φ : (L → ℝ) → ℝ} (h : ContDiff ℝ 2 φ) : C2 φ :=
  ⟨Filter.Eventually.of_forall fun η => (h.differentiable (by norm_num)) η, ((h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) 0⟩

theorem C2.sub {φ ψ : (L → ℝ) → ℝ} (H : C2 φ) (H' : C2 ψ) : C2 (fun η => φ η - ψ η) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [H.1, H'.1] with η h1 h2
    exact h1.sub h2
  · have h1 : fderiv ℝ (fun η => φ η - ψ η) =ᶠ[𝓝 0] fun η => fderiv ℝ φ η - fderiv ℝ ψ η := by
      filter_upwards [H.1, H'.1] with η h1 h2
      exact fderiv_fun_sub h1 h2
    exact (H.2.sub H'.2).congr_of_eventuallyEq h1

theorem C2.const (r : ℝ) : C2 (fun _ : L → ℝ => r) := C2.of_contDiff contDiff_const
end

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

/-- the local energy reads the ball of radius `rh/4`. -/
theorem eL_loc (H : Al P B g' K cR h) {Y Y' : Yy (side M (h + 1))} {q : Si (side M (h + 1))} (hY : ∀ x, dT x q ≤ P.rh (h + 1) / 4 → agr Y Y' x) : P.eL h Y q = P.eL h Y' q := by
  have h3 := H.Q.sn
  have h4 := H.Q.s1
  obtain ⟨e1, e2⟩ := CeP.D_loc P.p (s := P.rh (h + 1) / 4) h4 h3 (y := Y) (y' := Y') (y₀ := q) (fun x hx => (hY x hx).1) (fun b hb _ => (hY b.1 hb).2 b.2)
  unfold RPar.eL RPar.cL
  have e : P.p.cF (h + 1) (P.rh (h + 1) / 4) Y q = P.p.cF (h + 1) (P.rh (h + 1) / 4) Y' q := by
    show solv _ _ _ _ _ _ _ = solv _ _ _ _ _ _ _
    rw [e1, e2]
  rw [e]

/-- the kernel in terms of the values at the block. -/
theorem kerX_fib {n : ℕ} [NeZero n] (y : Yy n) {Y : Yy (5 * n)} {v : Bo n → Circle} {θ : frB n → ℝ} (hY : Y.2 = fib v (lnk θ)) (y₁ : Si n) : kerX y Y y₁ = ‖y.1 y₁ - ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ∑ t : Offs, Y.1 (pt y₁ t)‖ ^ 2 := by
  unfold kerX avz
  congr 4
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hY, trans_fib, one_mul]

theorem ker_C2 (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) (y₁ : Si (side M h)) : C2 fun η : Lb (side M h) → ℝ => kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) y₁ := by
  refine C2.of_contDiff ?_
  have e : (fun η : Lb (side M h) → ℝ => kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) y₁) = fun η => ‖y.1 y₁ - ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ∑ t : Offs, (P.cn h σ y w fun u => S u + η u).1 (pt (n := side M h) y₁ t)‖ ^ 2 := funext fun η =>
    kerX_fib (n := side M h) y (TyR.cn_snd σ y w _) y₁
  rw [e]
  refine ContDiff.norm_sq ℝ (contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun t _ => ?_)))
  show ContDiff ℝ 2 fun η : Lb (side M h) → ℝ => if pt (n := side M h) y₁ t ∈ HO σ h then (w h).1 (pt (n := side M h) y₁ t) else P.p.zc h (P.s h) P.c₇ y (pt (n := side M h) y₁ t) + (((S (Sum.inl (pt (n := side M h) y₁ t, 0)) + η (Sum.inl (pt (n := side M h) y₁ t, 0)) : ℝ) : ℂ) + Complex.I * ((S (Sum.inl (pt (n := side M h) y₁ t, 1)) + η (Sum.inl (pt (n := side M h) y₁ t, 1)) : ℝ) : ℂ))
  have hc : ∀ u : Lb (side M h), ContDiff ℝ 2 fun η : Lb (side M h) → ℝ => ((S u + η u : ℝ) : ℂ) := fun u => Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_apply ℝ ℝ u))
  split_ifs
  · exact contDiff_const
  · exact contDiff_const.add ((hc _).add (contDiff_const.mul (hc _)))

/-- the cubes of the energy of a step. -/
def QQ (P : RPar g) (h : ℕ) (σ : Fam g) : Finset (Si (side M (h + 1))) := univ.filter fun q => q ∉ RR σ (h + 1) ∧ ∃ x, x ∉ HO σ h ∧ dT q x ≤ P.rh (h + 1)
/-- the cubes near a label. -/
def Bq (P : RPar g) (h : ℕ) (u : Lb (side M h)) : Finset (Si (side M (h + 1))) := univ.filter fun q => dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20

/-- the part of the energy of a step at a cube. -/
def tQ (P : RPar g) (h : ℕ) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ :=
  (if q ∈ QQ P h σ then P.eL h (P.cn h σ y w fun u => S u + η u) q else 0) + if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∉ RR σ h then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0

theorem E0K_sum (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) (η : Lb (side M h) → ℝ) : P.E0K h σ y w (fun v => S v + η v) = ∑ q, tQ P h σ y w S q η := by
  unfold RPar.E0K tQ
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun q _ => rfl
    ext q; unfold QQ; simp
  · refine Eq.symm ((EnG.sum_blocks (n := side M h) (fun q => if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∉ RR σ h then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0)).trans ?_)
    rw [← Finset.sum_subset (Finset.subset_univ (univ \ RR σ h)) fun y₁ _ hy₁ => by
      have hy2 : y₁ ∈ RR σ h := by simpa using hy₁
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg fun h' => h'.2 (by rw [AvP.bl_pt]; exact hy2)]]
    refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
    have hy2 : y₁ ∉ RR σ h := by simpa using hy₁
    simp only [AvP.off_pt, AvP.bl_pt, hy2, not_false_eq_true, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- the geometry of a family. -/
theorem geo (H : Al P B g' K cR h) {σ : Fam g} (hσ : IsFam g σ) :
    RR σ h = (HO σ h).image (bl (n := side M h)) ∧ (∀ x x' : Si (side M (h + 1)), bl (n := side M h) x = bl (n := side M h) x' → (x ∈ HO σ h ↔ x' ∈ HO σ h)) ∧ RR σ (h + 1) ⊆ HO σ h ∧
      (∀ x, x ∉ HO σ h → ∀ z ∈ RR σ (h + 1), 11 * P.rh (h + 1) < dT x z) := by
  obtain ⟨g1, g2, g3, g4, -⟩ := geoDist M κ g P.rh H.G.pav H.G.mono H.big σ hσ h H.hh
  exact ⟨g1, g2, g3, fun x hx => (g4 x hx).1⟩

/-- a change of labels that is not seen at a site. -/
theorem cn_eta (H : Al P B g' K cR h) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) {η η' : Lb (side M h) → ℝ} {x : Si (side M (h + 1))} (hx : ∀ u, dT x (cbL u) ≤ 8 → cbL u ∉ HO σ h → η u = η' u) :
    agr (P.cn h σ y w fun u => S u + η u) (P.cn h σ y w fun u => S u + η' u) x :=
  AdS.cn_agr2 H.G H.hh (fun z _ => ⟨rfl, fun μ => rfl⟩) (fun x' _ => Iff.rfl) fun u hu hu' => by rw [hx u hu hu']

theorem eL_eta (H : Al P B g' K cR h) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) {η η' : Lb (side M h) → ℝ} {q : Si (side M (h + 1))} (hx : ∀ u, dT q (cbL u) ≤ P.rh (h + 1) / 4 + 8 → cbL u ∉ HO σ h → η u = η' u) :
    P.eL h (P.cn h σ y w fun u => S u + η u) q = P.eL h (P.cn h σ y w fun u => S u + η' u) q := by
  refine eL_loc H (Y := P.cn h σ y w fun u => S u + η u) (Y' := P.cn h σ y w fun u => S u + η' u) fun x hx' => cn_eta H σ y w S fun u' hu' hl => hx u' ?_ hl
  have := MiP.dT_tri q x (cbL u'); rw [MiP.dT_comm q x] at this; omega

theorem ker_eta (H : Al P B g' K cR h) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) {η η' : Lb (side M h) → ℝ} {q : Si (side M (h + 1))} (hx : ∀ u, dT q (cbL u) ≤ 12 → cbL u ∉ HO σ h → η u = η' u) :
    kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) = kerX (n := side M h) y (P.cn h σ y w fun u => S u + η' u) (bl (n := side M h) q) := by
  rw [kerX_fib (n := side M h) y (TyR.cn_snd σ y w _), kerX_fib (n := side M h) y (TyR.cn_snd σ y w _)]
  congr 4
  refine Finset.sum_congr rfl fun t _ => (cn_eta H σ y w S fun u' hu' hl => hx u' ?_ hl).1
  have a1 := AdS.dT_blk (h := h) (z := q) (z' := pt (n := side M h) (bl (n := side M h) q) t) (AvP.bl_pt (n := side M h) _ _).symm
  have := MiP.dT_tri q (pt (n := side M h) (bl (n := side M h) q) t) (cbL u'); omega

/-- **the parts of the energy at the live labels**: near the label they are the exponents `eQ`, elsewhere they do not depend on it. -/
theorem tQ_der (H : Al P B g' K cR h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) (q : Si (side M (h + 1))) :
    C2 (tQ P h σ y w S q) ∧ ∀ u : Lb (side M h), cbL u ∉ HO σ h → (q ∈ Bq P h u → dv1 (tQ P h σ y w S q) u = dv1 (eQ P h σ y w S q) u ∧ ∀ u', dv2 (tQ P h σ y w S q) u u' = dv2 (eQ P h σ y w S q) u u') ∧
      (q ∉ Bq P h u → dv1 (tQ P h σ y w S q) u = 0 ∧ ∀ u', dv2 (tQ P h σ y w S q) u u' = 0) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  obtain ⟨g1, g2, g3, g4⟩ := geo H hσ
  have hker := ker_C2 (P := P) σ y w S (bl (n := side M h) q)
  -- the energy alone
  have hE : q ∈ QQ P h σ → C2 fun η : Lb (side M h) → ℝ => P.eL h (P.cn h σ y w fun u => S u + η u) q := fun hq => by
    obtain ⟨-, -, x, hx, hd⟩ := Finset.mem_filter.1 hq
    have hz : NrL P h σ q := ⟨x, hx, by rw [MiP.dT_comm]; omega⟩
    obtain ⟨lam, F, R⟩ := href q hz
    have h1 := (eQ_der H hOK hS hz R (q := q) (by rw [MiP.dT_self]; exact Nat.zero_le _)).1
    have h2 : C2 fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0 := by
      split_ifs
      · exact hker
      · exact C2.const 0
    refine ((h1.sub h2).congr (Filter.Eventually.of_forall fun η => ?_)).1
    unfold eQ; ring
  have hk2 : C2 fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∉ RR σ h then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0 := by
    split_ifs
    · exact hker
    · exact C2.const 0
  have hk1 : C2 fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0 := by
    split_ifs
    · exact hker
    · exact C2.const 0
  have hC : C2 (tQ P h σ y w S q) := by
    refine (C2.add (φ := fun η => if q ∈ QQ P h σ then P.eL h (P.cn h σ y w fun u => S u + η u) q else 0) ?_ hk2).1
    split_ifs with hq
    · exact hE hq
    · exact C2.const 0
  refine ⟨hC, fun u hu => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
    have hq2 : q ∈ QQ P h σ := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' => by
      have := g4 _ hu q h'; rw [MiP.dT_comm] at this; omega, cbL u, hu, by omega⟩
    have e1 : tQ P h σ y w S q = fun η => P.eL h (P.cn h σ y w fun u => S u + η u) q + if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∉ RR σ h then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0 := funext fun η => by unfold tQ; rw [if_pos hq2]
    have e2 : eQ P h σ y w S q = fun η => P.eL h (P.cn h σ y w fun u => S u + η u) q + if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0 := rfl
    obtain ⟨-, a1, a2⟩ := C2.add (hE hq2) hk2
    obtain ⟨-, b1, b2⟩ := C2.add (hE hq2) hk1
    by_cases hr : bl (n := side M h) q ∈ RR σ h
    · -- a held block: its kernel does not depend on the live labels
      have hqH : q ∈ HO σ h := by
        rw [g1] at hr
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hr
        exact (g2 x q e).1 hx
      have hcst : ∀ η η' : Lb (side M h) → ℝ, kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) = kerX (n := side M h) y (P.cn h σ y w fun u => S u + η' u) (bl (n := side M h) q) := fun η η' => by
        rw [kerX_fib (n := side M h) y (TyR.cn_snd σ y w _), kerX_fib (n := side M h) y (TyR.cn_snd σ y w _)]
        congr 4
        refine Finset.sum_congr rfl fun t _ => ?_
        have : pt (n := side M h) (bl (n := side M h) q) t ∈ HO σ h := (g2 _ q (AvP.bl_pt (n := side M h) _ _)).2 hqH
        rw [TyR.cn_fst, TyR.cn_fst, if_pos this, if_pos this]
      have c1 := indep (φ := fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0) u fun η η' _ => by
        split_ifs
        · exact hcst η η'
        · rfl
      have c2 := indep (φ := fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∉ RR σ h then kerX (n := side M h) y (P.cn h σ y w fun u => S u + η u) (bl (n := side M h) q) else 0) u fun η η' _ => by
        split_ifs
        · exact hcst η η'
        · rfl
      rw [e1, e2]
      exact ⟨by rw [a1, b1, c1.1, c2.1], fun u' => by rw [a2, b2, c1.2.1, c2.2.1]⟩
    · have e3 : tQ P h σ y w S q = eQ P h σ y w S q := by
        rw [e1, e2]; funext η
        simp only [hr, not_false_eq_true, and_true]
      rw [e3]; exact ⟨rfl, fun _ => rfl⟩
  · have hq1 : P.rh (h + 1) / 4 + 20 < dT q (cbL u) := by
      by_contra hc; exact hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hc⟩)
    have c1 := indep (φ := tQ P h σ y w S q) u fun η η' hη => by
      have k1 := eL_eta H σ y w S (η := η) (η' := η') (q := q) fun u' hu' _ => hη u' fun e => by rw [e] at hu'; omega
      have k2 := ker_eta H σ y w S (η := η) (η' := η') (q := q) fun u' hu' _ => hη u' fun e => by rw [e] at hu'; omega
      unfold tQ
      rw [k1, k2]
    exact ⟨c1.1, c1.2.1⟩

/-- **gradient and form of the step at live labels.** -/
theorem gr_fm (H : Al P B g' K cR h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) :
    (∀ u : Lb (side M h), cbL u ∉ HO σ h → P.grK h σ y w S u = ∑ q ∈ Bq P h u, dv1 (eQ P h σ y w S q) u) ∧
      (∀ u u' : Lb (side M h), cbL u ∉ HO σ h → cbL u' ∉ HO σ h → P.fmK h σ y w S u u' = ∑ q ∈ Bq P h u, dv2 (eQ P h σ y w S q) u u') ∧
      (P.fmK h σ y w S).IsSymm := by
  have ht := tQ_der H hσ hOK hS href
  have e : (fun η : Lb (side M h) → ℝ => P.E0K h σ y w fun v => S v + η v) = fun η => ∑ q, tQ P h σ y w S q η := funext fun η => E0K_sum σ y w S η
  obtain ⟨c0, c1, c2⟩ := C2.sum (univ : Finset (Si (side M (h + 1)))) (φ := fun q => tQ P h σ y w S q) fun q _ => (ht q).1
  refine ⟨fun u hu => ?_, fun u u' hu hu' => ?_, ?_⟩
  · unfold RPar.grK
    rw [e, c1, ← Finset.sum_subset (Finset.subset_univ (Bq P h u)) fun q _ hq => (((ht q).2 u hu).2 hq).1]
    exact Finset.sum_congr rfl fun q hq => (((ht q).2 u hu).1 hq).1
  · unfold RPar.fmK
    rw [Matrix.of_apply, if_neg (not_or.2 ⟨hu, hu'⟩), e, c2, ← Finset.sum_subset (Finset.subset_univ (Bq P h u)) fun q _ hq => (((ht q).2 u hu).2 hq).2 u']
    exact Finset.sum_congr rfl fun q hq => (((ht q).2 u hu).1 hq).2 u'
  · ext u u'
    unfold RPar.fmK
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, e]
    by_cases h1 : cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h
    · rw [if_pos h1, if_pos h1.symm]; exact if_congr eq_comm rfl rfl
    · rw [if_neg h1, if_neg fun h' => h1 h'.symm]; exact c0.symm u' u

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 16: the second derivatives at one cube: size, dependence on the parameters -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

/-- a family of references in the amplified system. -/
theorem rf_amp {s : Sys (Si (side M g.N))} {F : s.Om → FF M g.N} {c : ℝ} (hF : Rf P.p h s F c) {lam : ℝ} (hl : 1 ≤ lam) : Rf P.p h (amp s lam hl) F (lam * c) :=
  ⟨hF.cr, hF.re, ⟨fun x => (amp_up (hF.bd.ψ_le x)).mono (le_of_eq (by ring)), fun x => (amp_up (hF.bd.ψ'_le x)).mono (le_of_eq (by ring)), fun b => (amp_up (hF.bd.dψ_le b)).mono (le_of_eq (by ring)), fun b => (amp_up (hF.bd.dψ'_le b)).mono (le_of_eq (by ring)),
    fun b => (amp_up (hF.bd.α_le b)).mono (le_of_eq (by ring)), fun b ν => (amp_up (hF.bd.dα_le b ν)).mono (le_of_eq (by ring))⟩⟩

/-- near a held site the exponent does not depend on the parameters. -/
theorem eQ_cst (H : Al P B g' K cR h) {s : Sys (Si (side M g.N))} {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : s.Om → Yy (side M h)} (hY : Ad1 P K cR h s σ w y) (S : Lb (side M h) → ℝ) {x' q : Si (side M (h + 1))} (hx' : x' ∈ HO σ h) (hq : dT q x' ≤ 2 * P.rh (h + 1)) (ω ω' : s.Om) :
    eQ P h σ (y ω) w S q = eQ P h σ (y ω') w S q := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hag : ∀ v, dT v (bl (n := side M h) q) ≤ P.rh h → agr (y ω) (y ω') v := fun v hv => by
    refine ad_A2 hY ω ω' v ⟨bl (n := side M h) x', by rw [(geo H hσ).1]; exact Finset.mem_image_of_mem _ hx', ?_⟩
    have a1 := AdS.dT_blk1 (h := h) (m := P.rh (h + 1) / 2) (z := q) (z' := x') (by omega)
    have a2 := MiP.dT_tri v (bl (n := side M h) q) (bl (n := side M h) x'); omega
  have hcn : ∀ (η : Lb (side M h) → ℝ) (x : Si (side M (h + 1))), dT x q ≤ P.rh (h + 1) / 4 → agr (P.cn h σ (y ω) w fun u => S u + η u) (P.cn h σ (y ω') w fun u => S u + η u) x := fun η x hx =>
    AdS.cn_agr2 H.G H.hh (fun v hv => hag v (by
      have a1 := AdS.dT_blk1 (h := h) (m := P.rh (h + 1) / 20 + 1) (z := x) (z' := q) (by omega)
      have a2 := MiP.dT_tri v (bl (n := side M h) x) (bl (n := side M h) q); omega)) (fun x' _ => Iff.rfl) fun u _ _ => rfl
  funext η
  have e1 : P.eL h (P.cn h σ (y ω) w fun u => S u + η u) q = P.eL h (P.cn h σ (y ω') w fun u => S u + η u) q := eL_loc H (hcn η)
  have e2 : kerX (n := side M h) (y ω) (P.cn h σ (y ω) w fun u => S u + η u) (bl (n := side M h) q) = kerX (n := side M h) (y ω') (P.cn h σ (y ω') w fun u => S u + η u) (bl (n := side M h) q) := by
    rw [kerX_fib (n := side M h) _ (TyR.cn_snd σ (y ω) w _), kerX_fib (n := side M h) _ (TyR.cn_snd σ (y ω') w _), (hag _ (by rw [MiP.dT_self]; exact Nat.zero_le _)).1]
    congr 4
    refine Finset.sum_congr rfl fun t _ => (hcn η _ ?_).1
    have a1 := AdS.dT_blk (h := h) (z := pt (n := side M h) (bl (n := side M h) q) t) (z' := q) (AvP.bl_pt (n := side M h) _ _)
    omega
  unfold eQ
  rw [e1, e2]

/-- the references of all configurations of a family. -/
theorem href_all (H : Al P B g' K cR h) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {σ : Fam g} {w : Wd M} {y : s.Om → Yy (side M h)} (hY : Ad1 P K cR h s σ w y) (ω : s.Om) :
    ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y ω) z lam fun _ => F := fun z hz => by
  obtain ⟨lam, F, R⟩ := refz H hs hY hz
  exact ⟨lam, F ω, AdS.Rf.pt (R.rf.cr ω) (R.rf.re ω) (TaP.fbd_pt R.rf.bd ω), fun _ => R.nr ω, fun _ => R.cu ω⟩

theorem Rz.at_ {s : Sys (Si (side M g.N))} {y : s.Om → Yy (side M h)} {z : Si (side M (h + 1))} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} (R : Rz P B K cR h s y z lam F) (ω : s.Om) : Rz P B K cR h (SysPt _) (fun _ => y ω) z lam fun _ => F ω :=
  ⟨AdS.Rf.pt (R.rf.cr ω) (R.rf.re ω) (TaP.fbd_pt R.rf.bd ω), fun _ => R.nr ω, fun _ => R.cu ω⟩

theorem live_nr {σ : Fam g} {u : Lb (side M h)} (hu : cbL u ∉ HO σ h) : NrL P h σ (cbL u) := ⟨cbL u, hu, by rw [MiP.dT_self]; exact Nat.zero_le _⟩

/-- the base point is in the inner discs. -/
theorem bs_le (H : Al P B g' K cR h) {σ : Fam g} {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1)) {z : Si (side M (h + 1))} (hz : NrL P h σ z) (u : Lb (side M h)) :
    ‖bs P h σ y w S z (rr P h + 8) u‖ ≤ K ^ 2 * P.pk (h + 1) ∧ ‖bs P h σ y w S z (rr P h + 8) u‖ ≤ B.ρ / P.p.ek h / 2 := by
  have h1 : ‖bs P h σ y w S z (rr P h + 8) u‖ ≤ K ^ 2 * P.pk (h + 1) := by
    unfold bs
    split_ifs with hu
    · rw [AdS.nr]; exact lab_bd H hOK hS hz u hu
    · rw [norm_zero]; exact Kp_nn
  refine ⟨h1, h1.trans ?_⟩
  have h2 := H.T2
  have h3 := T0_eq (P := P) (K := K) (h := h)
  have h4 := Kp_nn (P := P) (K := K) (h := h)
  linarith

/-- the constant of the second derivatives. -/
def C2k (B : Cs) : ℝ := cD2 B.CE B.ρ
def C1k (B : Cs) : ℝ := cD1 B.CE B.ρ

/-- **the size of the second derivatives.** -/
theorem dv2_le (H : Al P B g' K cR h) {σ : Fam g} {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {u : Lb (side M h)} (hu : cbL u ∉ HO σ h) {q : Si (side M (h + 1))} (hq : q ∈ Bq P h u) (u' : Lb (side M h)) :
    |dv2 (eQ P h σ y w S q) u u'| ≤ C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := by
  obtain ⟨lam, F, R⟩ := href _ (live_nr hu)
  have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
  rw [(eQ_der H hOK hS (live_nr hu) R hq1).2.2 u u']
  have hC0 : 0 ≤ C2k B := by have := H.CE0; have := H.Q.rho; unfold C2k cD2; positivity
  have hF : Rf P.p h (SysPt _) (fun _ => F) B.cN := ⟨R.rf.cr, R.rf.re, MiP.FBd.mono' R.rf.bd H.cRN⟩
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) q
  split_ifs
  · refine (Complex.abs_re_le_norm _).trans ?_
    exact (((TT H.C H.Q H.τ1 (AdS.sysPt_h (g := g) (h + 1) H.C.hg') hF lam (by have := H.C.B.hg; positivity) H.CE0 H.hE (r := rr P h) (z := cbL u) (q := q) (by unfold rr; omega)).2 x hx (bs P h σ y w S (cbL u) (rr P h + 8))
      fun v => (bs_le H hOK hS (live_nr hu) v).2).2.1 u u').norm_le fun i => i.elim
  · rw [abs_zero]
    unfold dc; positivity

/-- **the second derivatives depend little on the parameters.** -/
theorem dv2_NB (H : Al P B g' K cR h) (hc : 0 < cR) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : s.Om → Yy (side M h)} (hY : Ad1 P K cR h s σ w y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (ω₀ : s.Om) {u : Lb (side M h)} (hu : cbL u ∉ HO σ h) {q : Si (side M (h + 1))} (hq : q ∈ Bq P h u) (u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) :
    s.NB x (fun ω => ((dv2 (eQ P h σ (y ω) w S q) u u' - dv2 (eQ P h σ (y ω₀) w S q) u u' : ℝ) : ℂ)) (2 * C2k B * (cR / B.cN) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u')) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
  have hcN : 0 < B.cN := H.C.hc
  have hC0 : 0 ≤ C2k B := by have := H.CE0; have := H.Q.rho; unfold C2k cD2; positivity
  have hnn : 0 ≤ 2 * C2k B * (cR / B.cN) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := by unfold dc; positivity
  by_cases hnear : ∃ x' ∈ HO σ h, dT x' (cbL u) ≤ rr P h + 8
  · obtain ⟨x', hx', hd⟩ := hnear
    have hqx : dT q x' ≤ 2 * P.rh (h + 1) := by
      have := MiP.dT_tri q (cbL u) x'; rw [MiP.dT_comm (cbL u) x'] at this; unfold rr at hd; omega
    refine (CoP.nb0 x hnn).congr fun ω => ?_
    rw [eQ_cst H hσ hY S hx' hqx ω ω₀, sub_self, Complex.ofReal_zero]
  · have hfar : ∀ v : Lb (side M h), dT (cbL v) (cbL u) ≤ rr P h + 8 → cbL v ∉ HO σ h := fun v hv hv' => hnear ⟨_, hv', hv⟩
    obtain ⟨lam, F, R⟩ := refz H hs hY (live_nr hu)
    have hl : 1 ≤ B.cN / cR := by rw [le_div_iff₀ hc, one_mul]; exact H.cRN
    have hF : Rf P.p h (amp s (B.cN / cR) hl) F B.cN := by
      have := rf_amp R.rf hl
      rwa [div_mul_cancel₀ _ hc.ne'] at this
    have hs' : SysH g.N (h + 1) g' (amp s (B.cN / cR) hl) := amp_lip (by have := H.C.hg'; positivity) hs
    have hbs : ∀ ω, bs P h σ (y ω) w S (cbL u) (rr P h + 8) = fun v => if dT (cbL v) (cbL u) ≤ rr P h + 8 then (S v : ℂ) else 0 := fun ω => funext fun v => by
      unfold bs
      split_ifs with hv
      · unfold Lcs; rw [if_neg (hfar v hv)]
      · rfl
    have h1 := ((TT H.C H.Q H.τ1 hs' hF lam (by have := H.C.B.hg; positivity) H.CE0 H.hE (r := rr P h) (z := cbL u) (q := q) (by unfold rr; omega)).2 x hx (bs P h σ (y ω₀) w S (cbL u) (rr P h + 8))
      fun v => (bs_le H (ad_A4 hY ω₀) hS (live_nr hu) v).2).2.1 u u'
    have h2 := amp_down (TyR.NB_re h1) ω₀
    have h3 : ∀ ω, dv2 (eQ P h σ (y ω) w S q) u u' = if u ∈ Lv P h σ (cbL u) (rr P h + 8) ∧ u' ∈ Lv P h σ (cbL u) (rr P h + 8) then
        (d2 (TA P.p h (P.s h) (F ω) lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) (bs P h σ (y ω₀) w S (cbL u) (rr P h + 8)) u u').re else 0 := fun ω => by
      rw [(eQ_der H (ad_A4 hY ω) hS (live_nr hu) (R.at_ ω) hq1).2.2 u u', hbs ω, hbs ω₀]
    by_cases hc2 : u ∈ Lv P h σ (cbL u) (rr P h + 8) ∧ u' ∈ Lv P h σ (cbL u) (rr P h + 8)
    · refine (h2.congr fun ω => ?_).mono (le_of_eq ?_)
      · rw [h3 ω, h3 ω₀, if_pos hc2, if_pos hc2]; push_cast; rfl
      · unfold C2k; field_simp
    · refine (CoP.nb0 x hnn).congr fun ω => ?_
      rw [h3 ω, h3 ω₀, if_neg hc2, if_neg hc2, sub_self, Complex.ofReal_zero]

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 17: the floor of the form of a reference; the change of the base point -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

section
variable {L : Type} [Fintype L]

theorem d1_hol {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (u : L) : DifferentiableOn ℂ (fun a => d1 Φ a u) U := hol_part hU hΦ u

theorem d2_d1 {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {a : L → ℂ} (ha : a ∈ U) (u u' : L) : d2 Φ a u u' = d1 (fun v => d1 Φ v u') a u := by
  have h1 := ((hol2 hU hΦ).differentiableAt (hU.mem_nhds ha)).hasFDerivAt
  have h2 := (ContinuousLinearMap.apply ℂ ℂ (Pi.single u' 1 : L → ℂ)).hasFDerivAt.comp a h1
  have h3 : HasFDerivAt (fun v => d1 Φ v u') ((ContinuousLinearMap.apply ℂ ℂ (Pi.single u' 1 : L → ℂ)).comp (fderiv ℂ (fderiv ℂ Φ) a)) a := h2
  show _ = fderiv ℂ (fun v => d1 Φ v u') a (Pi.single u 1)
  rw [h3.fderiv]; rfl

theorem d2_hol {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (u u' : L) : DifferentiableOn ℂ (fun a => d2 Φ a u u') U :=
  (d1_hol hU (d1_hol hU hΦ u') u).congr fun a ha => d2_d1 hU hΦ ha u u'

/-- a bounded holomorphic function along a segment. -/
theorem seg_le {f : (L → ℂ) → ℂ} {r D : ℝ} (hr : 0 < r) {U : Set (L → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hin : ∀ a : L → ℂ, (∀ u, ‖a u‖ ≤ r) → a ∈ U ∧ ‖f a‖ ≤ D) {a : L → ℂ} {m : ℝ} (hm : 0 < m) (ha : ∀ u, ‖a u‖ ≤ m) (hmr : 2 * m ≤ r) :
    ‖f a - f 0‖ ≤ 2 * D * (m / r) := by
  set T : ℝ := r / m with hT
  have hT0 : 0 < T := by positivity
  have hT2 : 2 ≤ T := by rw [hT, le_div_iff₀ hm]; exact hmr
  have hpt : ∀ t : ℂ, ‖t‖ ≤ T → ∀ u, ‖(t • a) u‖ ≤ r := fun t ht u => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    calc ‖t‖ * ‖a u‖ ≤ T * m := mul_le_mul ht (ha u) (norm_nonneg _) hT0.le
      _ = r := by rw [hT]; field_simp
  have hd : DifferentiableOn ℂ (fun t : ℂ => f (t • a)) (Metric.ball 0 T) := fun t ht => by
    have h1 := (hf.differentiableAt (hU.mem_nhds (hin _ (hpt t (mem_ball_zero_iff.1 ht).le)).1))
    exact (h1.comp t (differentiableAt_id.smul_const a)).differentiableWithinAt
  have hD : 0 ≤ D := (norm_nonneg _).trans (hin 0 fun u => by rw [Pi.zero_apply, norm_zero]; exact hr.le).2
  have hmaps : Set.MapsTo (fun t : ℂ => f (t • a)) (Metric.ball 0 T) (Metric.closedBall (f ((0 : ℂ) • a)) (2 * D)) := fun t ht => by
    rw [mem_closedBall_iff_norm]
    have h1 := (hin _ (hpt t (mem_ball_zero_iff.1 ht).le)).2
    have h2 := (hin _ (hpt 0 (by rw [norm_zero]; exact hT0.le))).2
    exact (norm_sub_le _ _).trans (by linarith)
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps (z := 1) (by rw [mem_ball_zero_iff, norm_one]; linarith)
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one, one_smul, zero_smul] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hT]; field_simp
end

section
variable {M N h : ℕ} [NeZero M] {p : Par M N}

/-- the rotation keeps the real points and their length. -/
theorem Rt_real [LamR] {t : ℕ} {F : FF M N} {lam : Si (side M h) → ℝ} (hmu : ∀ x, mu' p h t F lam x = (starRingEnd ℂ) (mu p h t F lam x) ∧ ‖mu p h t F lam x‖ = 1) (y : Lb (side M h) → ℝ) :
    ∃ y' : Lb (side M h) → ℝ, Rt p h t F lam (fun u => (y u : ℂ)) = (fun u => (y' u : ℂ)) ∧ y' ⬝ᵥ y' = y ⬝ᵥ y := by
  set R : Lb (side M h) → ℂ := Rt p h t F lam (fun u => (y u : ℂ)) with hR
  have hx : ∀ x : Si (side M (h + 1)), R (Sum.inl (x, 0)) = (((mu p h t F lam x * ((y (Sum.inl (x, 0)) : ℂ) + Complex.I * y (Sum.inl (x, 1)))).re : ℝ) : ℂ) ∧ R (Sum.inl (x, 1)) = (((mu p h t F lam x * ((y (Sum.inl (x, 0)) : ℂ) + Complex.I * y (Sum.inl (x, 1)))).im : ℝ) : ℂ) := fun x => by
    set A : ℂ := mu p h t F lam x * ((y (Sum.inl (x, 0)) : ℂ) + Complex.I * y (Sum.inl (x, 1))) with hA
    have hA' : mu' p h t F lam x * ((y (Sum.inl (x, 0)) : ℂ) - Complex.I * y (Sum.inl (x, 1))) = (starRingEnd ℂ) A := by
      rw [hA, map_mul, (hmu x).1, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
    constructor
    · show (1 / 2 : ℂ) * (A + mu' p h t F lam x * ((y (Sum.inl (x, 0)) : ℂ) - Complex.I * y (Sum.inl (x, 1)))) = _
      rw [hA', Complex.add_conj]; push_cast; ring
    · show (-Complex.I / 2 : ℂ) * (A - mu' p h t F lam x * ((y (Sum.inl (x, 0)) : ℂ) - Complex.I * y (Sum.inl (x, 1)))) = _
      rw [hA', Complex.sub_conj]; push_cast
      linear_combination (-(A.im : ℂ)) * Complex.I_mul_I
  refine ⟨fun u => (R u).re, funext fun u => ?_, ?_⟩
  · rcases u with ⟨x, i⟩ | b
    · have h1 := hx x
      fin_cases i
      · show R (Sum.inl (x, 0)) = (((R (Sum.inl (x, 0))).re : ℝ) : ℂ); rw [h1.1, Complex.ofReal_re]
      · show R (Sum.inl (x, 1)) = (((R (Sum.inl (x, 1))).re : ℝ) : ℂ); rw [h1.2, Complex.ofReal_re]
    · show ((y (Sum.inr b) : ℝ) : ℂ) = _
      show _ = ((((y (Sum.inr b) : ℝ) : ℂ).re : ℝ) : ℂ)
      rw [Complex.ofReal_re]
  · unfold dotProduct
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    show (R (Sum.inl (x, 0))).re * (R (Sum.inl (x, 0))).re + (R (Sum.inl (x, 1))).re * (R (Sum.inl (x, 1))).re = _
    rw [(hx x).1, (hx x).2, Complex.ofReal_re, Complex.ofReal_re]
    set z : ℂ := (y (Sum.inl (x, 0)) : ℂ) + Complex.I * y (Sum.inl (x, 1)) with hz
    have h1 : ‖mu p h t F lam x * z‖ ^ 2 = ‖z‖ ^ 2 := by rw [norm_mul, (hmu x).2, one_mul]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply] at h1
    have h2 : z.re = y (Sum.inl (x, 0)) := by rw [hz]; simp
    have h3 : z.im = y (Sum.inl (x, 1)) := by rw [hz]; simp
    rw [h1, h2, h3]

/-- **the floor of the form of the displaced reference.** -/
theorem TB_floor [LamR] {t : ℕ} {F : FF M N} {lam : Si (side M h) → ℝ} (hmu : ∀ x, mu' p h t F lam x = (starRingEnd ℂ) (mu p h t F lam x) ∧ ‖mu p h t F lam x‖ = 1) {a b : ℝ} (ha : 0 < a) (hff : ∀ q, DifferentiableOn ℂ (fun v => OnS.ff p h F 1 v q) (Metric.ball 0 a)) (hb : 0 < b)
    (hTB : ∀ q, DifferentiableOn ℂ (TB p h t F lam q) (Metric.ball 0 b)) {H : Matrix (Lb (side M h)) (Lb (side M h)) ℝ} {cH e ν : ℝ} (he : 0 ≤ e) (hν : 0 < ν) (hH : ∀ y : Lb (side M h) → ℝ, cH * ∑ u, y u * y u ≤ ∑ u, y u * ∑ u', H u u' * y u')
    (hc : ∀ u u', ‖∑ q, d2 (fun v => OnS.ff p h F 1 v q) 0 u u' - (H u u' : ℂ)‖ ≤ e * Real.exp (-ν * (dT (cbL u) (cbL u') : ℝ))) (y : Lb (side M h) → ℝ) :
    (cH - e * (5 * ToP.Ssh ν)) * (y ⬝ᵥ y) ≤ ∑ u, ∑ u', y u * y u' * (∑ q, d2 (TB p h t F lam q) 0 u u').re := by
  obtain ⟨y', h1, h2⟩ := Rt_real hmu y
  set G : (Lb (side M h) → ℂ) → ℂ := fun v => ∑ q, OnS.ff p h F 1 v q with hG
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 a) := DifferentiableOn.fun_sum fun q _ => hff q
  have h0a : (0 : Lb (side M h) → ℂ) ∈ Metric.ball (0 : Lb (side M h) → ℂ) a := Metric.mem_ball_self ha
  have h0b : (0 : Lb (side M h) → ℂ) ∈ Metric.ball (0 : Lb (side M h) → ℂ) b := Metric.mem_ball_self hb
  have e1 : (fun v => ∑ q, TB p h t F lam q v) = fun v => G (Rt p h t F lam v) := funext fun v => Finset.sum_congr rfl fun q _ => TB_ff F lam q v
  have e2 := (d2_sum (univ : Finset (Si (side M (h + 1)))) (f := fun q => TB p h t F lam q) Metric.isOpen_ball (fun q _ => hTB q) h0b).2
  have e3 := (d2_sum (univ : Finset (Si (side M (h + 1)))) (f := fun q v => OnS.ff p h F 1 v q) Metric.isOpen_ball (fun q _ => hff q) h0a).2
  have e4 := d2_comp Metric.isOpen_ball h0a hGd (Rt p h t F lam) (fun u => (y u : ℂ)) (fun u => (y u : ℂ))
  rw [← e1, d2_quad, d2_quad, h1] at e4
  have e5 := congrArg Complex.re e4
  have key : ∀ (z : Lb (side M h) → ℝ) (E : Lb (side M h) → Lb (side M h) → ℂ), (∑ u, ∑ u', (z u : ℂ) * (z u' : ℂ) * E u u').re = ∑ u, ∑ u', z u * z u' * (E u u').re := fun z E => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [key, key] at e5
  simp only [e2] at e5
  rw [e5]
  -- the comparison with `H`
  have hE : ∀ u u', |(d2 G 0 u u').re - H u u'| ≤ e * Real.exp (-ν * (dT (cbL u) (cbL u') : ℝ)) := fun u u' => by
    have h3 := hc u u'
    rw [← e3] at h3
    refine le_trans ?_ h3
    rw [show (d2 G 0 u u').re - H u u' = (d2 G 0 u u' - (H u u' : ℂ)).re by rw [Complex.sub_re, Complex.ofReal_re]]
    exact Complex.abs_re_le_norm _
  have hlab : ∀ u : Lb (side M h), ∑ u', e * Real.exp (-ν * (dT (cbL u) (cbL u') : ℝ)) ≤ e * (5 * ToP.Ssh ν) := fun u => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ he
    exact ToP.labels (MiP.cubesT (n := side M (h + 1))) (cb := fun u : Lb (side M h) => cbL u) (n₀ := 5) (fun q => by convert ((flucCoord (side M h)).2.2.2.2 q).2) hν (cbL u)
  have hs := ToP.schur (Matrix.of fun u u' => (d2 G 0 u u').re - H u u') (fun u u' => e * Real.exp (-ν * (dT (cbL u) (cbL u') : ℝ))) (e * (5 * ToP.Ssh ν)) hE hlab (fun u' => by
    have := hlab u'
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) this
    rw [MiP.dT_comm]) y'
  have h4 := hH y'
  have h5 : y' ⬝ᵥ (Matrix.of (fun u u' => (d2 G 0 u u').re - H u u') *ᵥ y') = ∑ u, ∑ u', y' u * y' u' * (d2 G 0 u u').re - ∑ u, y' u * ∑ u', H u u' * y' u' := by
    simp only [dotProduct, mulVec, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u' _ => by ring
  rw [h5] at hs
  have h6 : y' ⬝ᵥ y' = ∑ u, y' u * y' u := rfl
  rw [h2] at hs h6
  rw [← h6] at h4
  linarith

end

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 18: floor and ceiling of the form of a step -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

/-- the vacuum form at one height, and the forms of all references. -/
def Vac (P : RPar g) (B : Cs) (h : ℕ) (cR cH eV : ℝ) : Prop := ∃ Hm : Matrix (Lb (side M h)) (Lb (side M h)) ℝ, (∀ y : Lb (side M h) → ℝ, cH * ∑ u, y u * y u ≤ ∑ u, y u * ∑ u', Hm u u' * y u') ∧
  ∀ F : FF M g.N, Rf P.p h (SysPt _) (fun _ => F) cR → ∃ a : ℝ, 0 < a ∧ (∀ q, DifferentiableOn ℂ (fun v => OnS.ff P.p h F 1 v q) (Metric.ball 0 a)) ∧
    ∀ u u', ‖∑ q, d2 (fun v => OnS.ff P.p h F 1 v q) 0 u u' - (Hm u u' : ℂ)‖ ≤ eV * Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ))

/-- a floor from local floors, for one choice of the constants. -/
def LFl (cH CH ν : ℝ) (R : ℕ) (ε : ℝ) : Prop := ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ 5) →
  ∀ H : Matrix L L ℝ, H.IsSymm → (∀ u u', |H u u'| ≤ CH * Real.exp (-ν * (d (cb u) (cb u') : ℝ))) →
    (∀ q, ∃ Hq : Matrix L L ℝ, (∀ y : L → ℝ, (∀ u, R < d q (cb u) → y u = 0) → cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Hq *ᵥ y)) ∧ ∀ u u', d q (cb u) ≤ R → d q (cb u') ≤ R → |H u u' - Hq u u'| ≤ ε) →
      ∀ y : L → ℝ, cH / 2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)

/-- the relative difference between the step and the displaced reference. -/
def DL (P : RPar g) (B : Cs) (h : ℕ) : ℝ := del B.k B.gM B.Cd B.Cc B.Cp B.cb B.cN (Rcc P h) (P.rh (h + 1) / 4 / 2)

/-- the phases of a real reference. -/
theorem mu_real (H : Al P B g' K cR h) {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) cR) (lam : Si (side M h) → ℝ) (x : Si (side M (h + 1))) :
    mu' P.p h (P.s h) F lam x = (starRingEnd ℂ) (mu P.p h (P.s h) F lam x) ∧ ‖mu P.p h (P.s h) F lam x‖ = 1 := by
  have C := H.C₀
  have hdb := (AdS.Rf_DB C.B C.hd (AdS.sysPt_h (g := g) h C.B.hg.le) C.hc.le (by have := B.k.c₂_le; have := C.hc'; have := C.hCd; have := C.hc; nlinarith) hF (fun i => i.elim) (P.s h) (bl (n := side M h) x)).2.2
  have hGr := (AdS.foF_spec C.B C.ht C.hn (τ := B.Cd * cR) (by have := C.hCd; have := C.hc; positivity) (by have := C.hc'; have := C.hCd; have := C.hc; nlinarith) hdb).2.2.2
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, phs g.N h (foF P.p h (P.s h) F (bl (n := side M h) x)).α x = φ := ⟨_, (AdS.phs_real H.hh hGr x).symm⟩
  unfold mu mu'
  rw [hφ]
  refine ⟨?_, by rw [norm_mul, CoP.nexp, CoP.nexp, one_mul]⟩
  rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

theorem rf_N (H : Al P B g' K cR h) {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) cR) : Rf P.p h (SysPt _) (fun _ => F) B.cN := ⟨hF.cr, hF.re, MiP.FBd.mono' hF.bd H.cRN⟩

theorem C2k_nn (H : Al P B g' K cR h) : 0 ≤ C2k B := by have := H.CE0; have := H.Q.rho; unfold C2k cD2; positivity
theorem C1k_nn (H : Al P B g' K cR h) : 0 ≤ C1k B := by have := H.CE0; have := H.Q.rho; unfold C1k cD1; positivity
theorem DL_nn (H : Al P B g' K cR h) : 0 ≤ DL P B h := by
  have h1 := AdS.rho_nn H.C; have h2 := H.Q.hCp; have h3 := H.Q.cb0
  unfold DL del; positivity

/-- **the displaced reference at every cube.** -/
theorem TB_bd (H : Al P B g' K cR h) {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) cR) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) :
    DifferentiableOn ℂ (TB P.p h (P.s h) F lam q) (Metric.ball 0 (2 * B.ρ / P.p.ek h)) ∧
      (∀ u, ‖d1 (TB P.p h (P.s h) F lam q) 0 u‖ ≤ C1k B * (1 + DL P B h) / P.p.ek h * dc (B.gM / 2) (n := side M h) q u ^ 2) ∧
      ∀ u u', ‖d2 (TB P.p h (P.s h) F lam q) 0 u u'‖ ≤ C2k B * (1 + DL P B h) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := by
  have hgM := H.C.B.hg
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  obtain ⟨t1, t2⟩ := TT H.C H.Q H.τ1 (AdS.sysPt_h (g := g) (h + 1) H.C.hg') (rf_N H hF) lam (by positivity : 0 ≤ B.gM / 2) H.CE0 H.hE (z := q) (q := q) (r := P.rh (h + 1) / 4) (by rw [MiP.dT_self]; omega)
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) q
  have hρ := H.Q.rho
  obtain ⟨a1, a2, a3⟩ := t2 x hx 0 fun u => by rw [Pi.zero_apply, norm_zero]; positivity
  obtain ⟨b1, b2⟩ := a3 (P.rh (h + 1) / 4 / 2) (by omega)
  refine ⟨(t1 ω₀).2, fun u => ?_, fun u u' => ?_⟩
  · have e1 := (a1 u).norm_le ω₀; have e2 := (b1 u).norm_le ω₀
    have := norm_add_le (d1 (TB P.p h (P.s h) F lam q) 0 u - d1 (TA P.p h (P.s h) F lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q) 0 u) (d1 (TA P.p h (P.s h) F lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q) 0 u)
    rw [sub_add_cancel] at this
    refine this.trans ((add_le_add e2 e1).trans (le_of_eq ?_))
    unfold C1k DL; ring
  · have e1 := (a2 u u').norm_le ω₀; have e2 := (b2 u u').norm_le ω₀
    have := norm_add_le (d2 (TB P.p h (P.s h) F lam q) 0 u u' - d2 (TA P.p h (P.s h) F lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q) 0 u u') (d2 (TA P.p h (P.s h) F lam q (P.rh (h + 1) / 4) (P.rh (h + 1) / 4) q) 0 u u')
    rw [sub_add_cancel] at this
    refine this.trans ((add_le_add e2 e1).trans (le_of_eq ?_))
    unfold C2k DL; ring

/-- the relative error of the form of a step against the form of a reference. -/
def th0 (P : RPar g) (B : Cs) (K : ℝ) (h : ℕ) : ℝ := 4 * (K ^ 2 * P.pk (h + 1)) * P.p.ek h / B.ρ + DL P B h

/-- near the reference the second derivatives are those of the displaced reference at the zero labels. -/
theorem dv2_TB (H : Al P B g' K cR h) {σ : Fam g} {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1)) {z : Si (side M (h + 1))} (hz : NrL P h σ z)
    {lam : Si (side M h) → ℝ} {F : FF M g.N} (R : Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) (hKp : 0 < K ^ 2 * P.pk (h + 1)) (h8 : 4 * (K ^ 2 * P.pk (h + 1)) ≤ B.ρ / P.p.ek h) {q : Si (side M (h + 1))} (hq : dT q z ≤ P.rh (h + 1) / 4 + 20)
    {u u' : Lb (side M h)} (hu : u ∈ Lv P h σ z (rr P h + 8)) (hu' : u' ∈ Lv P h σ z (rr P h + 8)) :
    |dv2 (eQ P h σ y w S q) u u' - (d2 (TB P.p h (P.s h) F lam q) 0 u u').re| ≤ C2k B * th0 P B K h * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := by
  have hgM := H.C.B.hg
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := H.Q.rho
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) q
  obtain ⟨t1, t2⟩ := TT H.C H.Q H.τ1 (AdS.sysPt_h (g := g) (h + 1) H.C.hg') (rf_N H R.rf) lam (by positivity : 0 ≤ B.gM / 2) H.CE0 H.hE (z := z) (q := q) (r := rr P h) (by unfold rr; omega)
  have t3 := t2 x hx
  set D := C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') with hD
  have hr0 : 0 < B.ρ / P.p.ek h / 2 := by positivity
  have hseg := seg_le (f := fun a => d2 (TA P.p h (P.s h) F lam z (rr P h) (P.rh (h + 1) / 4) q) a u u') (D := D) hr0 Metric.isOpen_ball (d2_hol Metric.isOpen_ball (t1 ω₀).1 u u') (fun a ha => ⟨by
      rw [mem_ball_zero_iff]
      have h1 : ‖a‖ ≤ B.ρ / P.p.ek h / 2 := (pi_norm_le_iff_of_nonneg hr0.le).2 ha
      have h2 : 0 < B.ρ / P.p.ek h := by positivity
      rw [mul_div_assoc]; linarith, ((t3 a ha).2.1 u u').norm_le ω₀⟩) hKp (fun v => (bs_le H hOK hS hz v).1) (by linarith)
  have hdif := (((t3 0 fun v => by rw [Pi.zero_apply, norm_zero]; positivity).2.2 (P.rh (h + 1) / 4 / 2) (by omega)).2 u u').norm_le ω₀
  rw [(eQ_der H hOK hS hz R hq).2.2 u u', if_pos ⟨hu, hu'⟩, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  set X := d2 (TA P.p h (P.s h) F lam z (rr P h) (P.rh (h + 1) / 4) q) (bs P h σ y w S z (rr P h + 8)) u u'
  set X₀ := d2 (TA P.p h (P.s h) F lam z (rr P h) (P.rh (h + 1) / 4) q) 0 u u'
  set Y := d2 (TB P.p h (P.s h) F lam q) 0 u u'
  have h3 : ‖X - Y‖ ≤ ‖X - X₀‖ + ‖Y - X₀‖ := by
    have := norm_sub_le (X - X₀) (Y - X₀)
    rwa [show X - X₀ - (Y - X₀) = X - Y by ring] at this
  refine h3.trans ((add_le_add hseg hdif).trans (le_of_eq ?_))
  rw [hD]; unfold th0 C2k DL
  field_simp; ring

/-- the entries of the form of a step. -/
theorem entK (H : Al P B g' K cR h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) (u u' : Lb (side M h)) :
    |P.fmK h σ y w S u u'| ≤ (1 + C2k B * ToP.Ssh (B.gM / 8)) * Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) := by
  have hgM := H.C.B.hg
  have hC := C2k_nn H
  have hS0 := ToP.Ssh_nonneg (B.gM / 8)
  by_cases hd : cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h
  · have e : P.fmK h σ y w S u u' = if u = u' then 1 else 0 := by unfold RPar.fmK; rw [Matrix.of_apply, if_pos hd]
    rw [e]
    split_ifs with huu
    · subst huu
      rw [MiP.dT_self, Nat.cast_zero, mul_zero, Real.exp_zero, abs_one, mul_one]
      have := mul_nonneg hC hS0; linarith
    · rw [abs_zero]; positivity
  · rw [not_or] at hd
    rw [(gr_fm H hσ hOK hS href).2.1 u u' hd.1 hd.2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q hq => dv2_le H hOK hS href hd.1 hq u').trans ?_)
    rw [← Finset.mul_sum]
    have h1 := conv2 (n := side M h) (gL := B.gM / 2) (by positivity) u u'
    rw [show B.gM / 2 / 4 = B.gM / 8 by ring] at h1
    have h2 : ∑ q ∈ Bq P h u, dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u' ≤ ∑ q, dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by unfold dc; positivity
    refine (mul_le_mul_of_nonneg_left (h2.trans h1) hC).trans ?_
    have h3 := (Real.exp_pos (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ))).le
    nlinarith

/-- **the floor of the form of a step.** -/
theorem floorK (H : Al P B g' K cR h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) (hKp : 0 < K ^ 2 * P.pk (h + 1)) (h8 : 4 * (K ^ 2 * P.pk (h + 1)) ≤ B.ρ / P.p.ek h)
    {cH eV ε : ℝ} {R : ℕ} (hcH : 0 < cH) (hcH1 : cH ≤ 1) (hV : Vac P B h cR cH eV) (heV : 0 ≤ eV) (heV2 : eV * (5 * ToP.Ssh (B.gM / 8)) ≤ cH / 2) (hLF : LFl (cH / 2) (1 + C2k B * ToP.Ssh (B.gM / 8)) (B.gM / 8) R ε) (hR : 16 * R ≤ P.rh (h + 1)) (hDL : DL P B h ≤ 1)
    (hε : C2k B * ToP.Ssh (B.gM / 8) * (th0 P B K h + 3 * Real.exp (-(B.gM / 64) * P.rh (h + 1))) ≤ ε) (y₀ : Lb (side M h) → ℝ) : cH / 2 / 2 * (y₀ ⬝ᵥ y₀) ≤ y₀ ⬝ᵥ (P.fmK h σ y w S *ᵥ y₀) := by
  have hgM := H.C.B.hg
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hC := C2k_nn H
  have hS0 := ToP.Ssh_nonneg (B.gM / 8)
  have hD0 := DL_nn H
  have hρ := H.Q.rho
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hth : 0 ≤ th0 P B K h := by unfold th0; positivity
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  obtain ⟨c1, c2, c3⟩ := gr_fm H hσ hOK hS href
  refine hLF (Si (side M (h + 1))) (Lb (side M h)) NewLeanP5.dT (fun u => cbL u) (MiP.cubesT (n := side M (h + 1))) (fun q => by convert ((flucCoord (side M h)).2.2.2.2 q).2) (P.fmK h σ y w S) c3 (entK H hσ hOK hS href) (fun z => ?_) y₀
  by_cases hlive : ∃ z', z' ∉ HO σ h ∧ dT z z' ≤ R
  · -- a cube near the live set
    obtain ⟨z', hz', hzz⟩ := hlive
    have hz : NrL P h σ z := ⟨z', hz', by rw [MiP.dT_comm]; omega⟩
    obtain ⟨lam, F, Rr⟩ := href z hz
    obtain ⟨Hm, v1, v2⟩ := hV
    obtain ⟨a, ha, v3, v4⟩ := v2 F Rr.rf
    have hTB := fun q => TB_bd H Rr.rf lam q
    have hfl := TB_floor (fun x => mu_real H Rr.rf lam x) ha v3 (by positivity : 0 < 2 * B.ρ / P.p.ek h) (fun q => (hTB q).1) heV (by positivity : 0 < B.gM / 8) v1 v4
    set G : Lb (side M h) → Lb (side M h) → ℝ := fun u u' => (∑ q, d2 (TB P.p h (P.s h) F lam q) 0 u u').re with hG
    refine ⟨Matrix.of fun u u' => if cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h then (if u = u' then 1 else 0) else G u u', fun x _ => ?_, fun u u' hu hu' => ?_⟩
    · -- the floor
      set xL : Lb (side M h) → ℝ := fun u => if cbL u ∈ HO σ h then 0 else x u with hxL
      have h1 := hfl xL
      have h2 : ∑ u, ∑ u', xL u * xL u' * (∑ q, d2 (TB P.p h (P.s h) F lam q) 0 u u').re = ∑ u, ∑ u', if cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h then 0 else x u * x u' * G u u' := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [hxL]; simp only
        by_cases a1 : cbL u ∈ HO σ h
        · rw [if_pos a1, if_pos (Or.inl a1)]; ring
        · by_cases a2 : cbL u' ∈ HO σ h
          · rw [if_pos a2, if_pos (Or.inr a2)]; ring
          · rw [if_neg a1, if_neg a2, if_neg (not_or.2 ⟨a1, a2⟩)]
      have h3 : x ⬝ᵥ ((Matrix.of fun u u' => if cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h then (if u = u' then (1 : ℝ) else 0) else G u u') *ᵥ x) = (∑ u, ∑ u', if cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h then 0 else x u * x u' * G u u') + ∑ u, if cbL u ∈ HO σ h then x u * x u else 0 := by
        simp only [dotProduct, mulVec, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        have e1 : (if cbL u ∈ HO σ h then x u * x u else 0) = ∑ u', if u' = u then (if cbL u ∈ HO σ h then x u * x u else 0) else 0 := by rw [Finset.sum_ite_eq' univ u]; simp
        rw [e1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u' _ => ?_
        by_cases a1 : cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h
        · rw [if_pos a1, if_pos a1, zero_add]
          by_cases a2 : u' = u
          · subst a2; rw [if_pos rfl, if_pos rfl, if_pos (a1.elim id id)]; ring
          · rw [if_neg a2, if_neg fun h' => a2 h'.symm]; ring
        · rw [if_neg a1, if_neg a1]
          split_ifs with a2 a3
          · exact absurd (Or.inl a3) a1
          · ring
          · ring
      have h4 : x ⬝ᵥ x = xL ⬝ᵥ xL + ∑ u, if cbL u ∈ HO σ h then x u * x u else 0 := by
        simp only [dotProduct]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hxL]; simp only
        split_ifs <;> ring
      have h5 : 0 ≤ ∑ u, if cbL u ∈ HO σ h then x u * x u else 0 := Finset.sum_nonneg fun u _ => by split_ifs; exacts [mul_self_nonneg _, le_rfl]
      have h6 : 0 ≤ xL ⬝ᵥ xL := Finset.sum_nonneg fun u _ => mul_self_nonneg _
      rw [h3, ← h2, h4]
      nlinarith
    · -- the difference
      show |P.fmK h σ y w S u u' - if cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h then (if u = u' then (1 : ℝ) else 0) else G u u'| ≤ ε
      by_cases hd : cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h
      · have e : P.fmK h σ y w S u u' = if u = u' then 1 else 0 := by unfold RPar.fmK; rw [Matrix.of_apply, if_pos hd]
        rw [e, if_pos hd, sub_self, abs_zero]; exact hε0
      · rw [if_neg hd]
        rw [not_or] at hd
        have huL : u ∈ Lv P h σ z (rr P h + 8) := ⟨hd.1, by rw [MiP.dT_comm]; unfold rr; omega⟩
        have huL' : u' ∈ Lv P h σ z (rr P h + 8) := ⟨hd.2, by rw [MiP.dT_comm]; unfold rr; omega⟩
        have hsub : P.fmK h σ y w S u u' - G u u' = ∑ q, ((if q ∈ Bq P h u then dv2 (eQ P h σ y w S q) u u' else 0) - (d2 (TB P.p h (P.s h) F lam q) 0 u u').re) := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, c2 u u' hd.1 hd.2, hG]
          simp only
          rw [Complex.re_sum]
        rw [hsub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        -- one cube
        have hq : ∀ q, |(if q ∈ Bq P h u then dv2 (eQ P h σ y w S q) u u' else 0) - (d2 (TB P.p h (P.s h) F lam q) 0 u u').re| ≤
            C2k B * th0 P B K h * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') + 3 * C2k B * Real.exp (-(B.gM / 64) * P.rh (h + 1)) * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ)) := fun q => by
          have hdc : 0 ≤ dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u' := by unfold dc; positivity
          by_cases hb : q ∈ Bq P h u ∧ dT q z ≤ P.rh (h + 1) / 4 + 20
          · rw [if_pos hb.1]
            exact (dv2_TB H hOK hS hz Rr hKp h8 hb.2 huL huL').trans (le_add_of_nonneg_right (by positivity))
          · have hfar : (P.rh (h + 1) : ℝ) / 8 ≤ dT (cbL u) q := by
              have h1 : P.rh (h + 1) ≤ 8 * dT (cbL u) q := by
                have h2 : ¬ (dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 ∧ dT q z ≤ P.rh (h + 1) / 4 + 20) := fun h' => hb ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h'.1⟩, h'.2⟩
                have h3 := MiP.dT_tri q (cbL u) z
                rw [MiP.dT_comm (cbL u) z] at h3
                rw [MiP.dT_comm (cbL u) q]
                omega
              have : (P.rh (h + 1) : ℝ) ≤ 8 * dT (cbL u) q := by exact_mod_cast h1
              linarith
            have hdc2 : dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u' ≤ Real.exp (-(B.gM / 64) * P.rh (h + 1)) * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ)) := by
              have h1 : dc (B.gM / 2) (n := side M h) q u' ≤ 1 := by
                unfold dc
                refine Real.exp_le_one_iff.2 ?_
                have : (0 : ℝ) ≤ dT q (cbL u') := Nat.cast_nonneg _
                nlinarith
              have h2 : dc (B.gM / 2) (n := side M h) q u ≤ Real.exp (-(B.gM / 64) * P.rh (h + 1)) * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ)) := by
                unfold dc
                rw [← Real.exp_add, MiP.dT_comm q (cbL u)]
                refine Real.exp_le_exp.2 ?_
                nlinarith
              calc _ ≤ dc (B.gM / 2) (n := side M h) q u * 1 := mul_le_mul_of_nonneg_left h1 (by unfold dc; positivity)
                _ ≤ _ := by rw [mul_one]; exact h2
            have e1 : |if q ∈ Bq P h u then dv2 (eQ P h σ y w S q) u u' else 0| ≤ C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := by
              split_ifs with h'
              · exact dv2_le H hOK hS href hd.1 h' u'
              · rw [abs_zero]; positivity
            have e2 := (Complex.abs_re_le_norm _).trans ((hTB q).2.2 u u')
            have e3 := (abs_sub _ _).trans (add_le_add e1 e2)
            have e4 : 0 ≤ C2k B * th0 P B K h * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := by positivity
            have e5 := mul_le_mul_of_nonneg_left hdc2 (by positivity : 0 ≤ 3 * C2k B)
            have e6 : C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') + C2k B * (1 + DL P B h) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') ≤ 3 * C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := by
              nlinarith [mul_nonneg hC hdc, mul_le_mul_of_nonneg_right hDL (mul_nonneg hC hdc)]
            linarith
        refine (Finset.sum_le_sum fun q _ => hq q).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 := conv2 (n := side M h) (gL := B.gM / 2) (by positivity) u u'
        rw [show B.gM / 2 / 4 = B.gM / 8 by ring] at h1
        have h0' : Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) ≤ 1 := by
          refine Real.exp_le_one_iff.2 ?_
          have : (0 : ℝ) ≤ dT (cbL u) (cbL u') := Nat.cast_nonneg _
          nlinarith
        have h1' : ∑ q, dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u' ≤ ToP.Ssh (B.gM / 8) := h1.trans (mul_le_of_le_one_right hS0 h0')
        have h2 := ToP.shell (MiP.cubesT (n := side M (h + 1))) (by positivity : 0 < B.gM / 8) (cbL u)
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h1' (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))) (le_trans (le_of_eq ?_) hε)
        ring
  · -- all labels of the ball are dead
    have hdead : ∀ u : Lb (side M h), dT z (cbL u) ≤ R → cbL u ∈ HO σ h := fun u hu => by
      by_contra hc; exact hlive ⟨_, hc, hu⟩
    refine ⟨1, fun x _ => ?_, fun u u' hu hu' => ?_⟩
    · rw [Matrix.one_mulVec]
      have : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun u _ => mul_self_nonneg _
      nlinarith
    · have e : P.fmK h σ y w S u u' = if u = u' then 1 else 0 := by unfold RPar.fmK; rw [Matrix.of_apply, if_pos (Or.inl (hdead u hu))]
      rw [e, Matrix.one_apply]
      have : ((if u = u' then (1 : ℝ) else 0) - if u = u' then 1 else 0) = 0 := by split_ifs <;> ring
      rw [this, abs_zero]; exact hε0

/-- the ceiling. -/
theorem ceilK (H : Al P B g' K cR h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) (y₀ : Lb (side M h) → ℝ) :
    y₀ ⬝ᵥ (P.fmK h σ y w S *ᵥ y₀) ≤ (1 + C2k B * ToP.Ssh (B.gM / 8)) * (5 * ToP.Ssh (B.gM / 8)) * (y₀ ⬝ᵥ y₀) := by
  have hgM := H.C.B.hg
  have hC := C2k_nn H
  have hS0 := ToP.Ssh_nonneg (B.gM / 8)
  have hlab : ∀ u : Lb (side M h), ∑ u', (1 + C2k B * ToP.Ssh (B.gM / 8)) * Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) ≤ (1 + C2k B * ToP.Ssh (B.gM / 8)) * (5 * ToP.Ssh (B.gM / 8)) := fun u => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact ToP.labels (MiP.cubesT (n := side M (h + 1))) (cb := fun u : Lb (side M h) => cbL u) (n₀ := 5) (fun q => by convert ((flucCoord (side M h)).2.2.2.2 q).2) (by positivity) (cbL u)
  have hs := ToP.schur (-(P.fmK h σ y w S)) (fun u u' => (1 + C2k B * ToP.Ssh (B.gM / 8)) * Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ))) _ (fun u u' => by
      rw [Matrix.neg_apply, abs_neg]; exact entK H hσ hOK hS href u u') hlab (fun u' => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) (hlab u')
      rw [MiP.dT_comm]) y₀
  rw [Matrix.neg_mulVec, dotProduct_neg] at hs
  linarith

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 19: the dependence on the states of the regions -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

section
variable {Q : Type} {J : Type} [Fintype J] {s : Sys Q}

/-- the indicator of a state. -/
def ind (b : Bool) : ℂ := if b = true then 1 else 0

/-- **one switch**: a function that depends on the state of one parameter only. -/
theorem sw_NB (w : Wts Q J) {x : Q} {Φ : (J → Bool) → s.Om → ℂ} {B : ℝ} (hB : ∀ κ, s.NB x (Φ κ) B) (j : J) (hd : ∀ κ κ', κ j = κ' j → Φ κ = Φ κ') :
    (s.prod w.swi).NB x (fun ω => Φ (fun i => (sndO ω i : Bool)) (fstO ω)) (3 * w.wt x {j} * B) := by
  have hB0 : 0 ≤ B := (hB fun _ => false).nonneg
  have hw : 1 ≤ w.wt x {j} := w.one_le _ _
  have h1 : w.swi.NB x (fun κ : w.swi.Om => ind (κ j)) (w.wt x {j} * 1) := by
    refine Sys.NB.of_reads (s := w.swi) x {j} zero_le_one (fun κ κ' h => ?_) fun κ => ?_
    · exact congrArg ind (h j (Finset.mem_singleton_self j))
    · unfold ind; split_ifs <;> simp
  have h2 := (NeP.fst_NB (s' := w.swi) (hB fun _ => false)).add ((NeP.snd_NB (s := s) h1).mul (NeP.fst_NB (s' := w.swi) ((hB fun _ => true).sub (hB fun _ => false))))
  refine (h2.congr fun ω => ?_).mono (by nlinarith)
  show _ = Φ (fun _ => false) (fstO ω) + ind (show Bool from sndO ω j) * (Φ (fun _ => true) (fstO ω) - Φ (fun _ => false) (fstO ω))
  rcases Bool.eq_false_or_eq_true (show Bool from sndO ω j) with hj | hj
  · have e : Φ (fun i => (sndO ω i : Bool)) = Φ fun _ => true := hd _ _ hj
    rw [e, hj]; unfold ind; rw [if_pos rfl]; ring
  · have e : Φ (fun i => (sndO ω i : Bool)) = Φ fun _ => false := hd _ _ hj
    rw [e, hj]; unfold ind; rw [if_neg (by decide)]; ring

theorem sw_NB0 (w : Wts Q J) {x : Q} {Φ : (J → Bool) → s.Om → ℂ} {B : ℝ} (hB : ∀ κ, s.NB x (Φ κ) B) (hd : ∀ κ κ', Φ κ = Φ κ') : (s.prod w.swi).NB x (fun ω => Φ (fun i => (sndO ω i : Bool)) (fstO ω)) B :=
  (NeP.fst_NB (s' := w.swi) (hB fun _ => false)).congr fun ω => by rw [hd (fun i => (sndO ω i : Bool)) fun _ => false]

/-- the same without parameters. -/
theorem sw_NB1 (w : Wts Q J) {x : Q} {Φ : (J → Bool) → ℂ} {B : ℝ} (hB : ∀ κ, ‖Φ κ‖ ≤ B) (j : J) (hd : ∀ κ κ', κ j = κ' j → Φ κ = Φ κ') : w.swi.NB x (fun κ : w.swi.Om => Φ fun i => (κ i : Bool)) (3 * w.wt x {j} * B) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB fun _ => false)
  have hw : 1 ≤ w.wt x {j} := w.one_le _ _
  refine (Sys.NB.of_reads (s := w.swi) x {j} hB0 (F := fun κ : w.swi.Om => Φ fun i => (κ i : Bool)) (fun κ κ' h => hd _ _ (h j (Finset.mem_singleton_self j))) fun κ => hB _).mono ?_
  show w.wt x {j} * B ≤ _
  nlinarith [mul_nonneg (by linarith : 0 ≤ w.wt x {j}) hB0]
theorem sw_NB2 (w : Wts Q J) {x : Q} {Φ : (J → Bool) → ℂ} {B : ℝ} (hB : ∀ κ, ‖Φ κ‖ ≤ B) (hd : ∀ κ κ', Φ κ = Φ κ') : w.swi.NB x (fun κ : w.swi.Om => Φ fun i => (κ i : Bool)) B :=
  ((Sys.NB.const (s := w.swi) x (Φ fun _ => false)).mono (hB _)).congr fun κ => hd _ _
end

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

theorem netp_one {Q I : Type} {d : Q → Q → ℕ} {pl : I → Finset Q} {q z : Q} {i : I} (hz : z ∈ pl i) : netp d pl q {i} ≤ d q z := by
  refine Nat.sInf_le ⟨{(q, z)}, by simp, fun j hj => ⟨z, by rw [Finset.mem_singleton.1 hj]; exact hz, Relation.ReflTransGen.single (Or.inl (Finset.mem_singleton_self _))⟩⟩

theorem up_prj : ∀ {n i : ℕ}, i ≤ n → ∀ x : Si (side M n), up M i (prj n i x) = up M n x := by
  intro n i hi x
  refine AlP.down (N := n) (P := fun i => up M i (prj n i x) = up M n x) (by rw [MiP.prj_self]) (fun j hj ih => ?_) i hi
  rw [MiP.prj_lt hj]; exact ih

/-- the weight of a region at a cube near its set. -/
theorem reg_wt {J : Fam g} {r a : ℝ} (hr : 0 ≤ r) (ha : 1 ≤ a) (hne : ∀ c : ↥J, (plW c.1).Nonempty) (hh : h < g.N) {c : ↥J} {q : Si (side M (h + 1))} (hq : q ∈ ovW (h + 1) c.1) (x : Si (side M g.N)) :
    (netWts NewLeanP5.dT (fun c : ↥J => plW c.1) (fun _ => a) (r * (1 / 5 : ℝ) ^ (g.N - (h + 1))) hne (fun _ => ha) (mul_nonneg hr (by positivity))).wt x {c} ≤ a * Real.exp (r * ((dT (prj g.N (h + 1) x) q : ℝ) + 1)) := by
  obtain ⟨z, hz⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from hh) q
  have hzW : z ∈ plW c.1 := by
    have h1 : z ∈ ovW g.N c.1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← up_prj (show h + 1 ≤ g.N from hh) z, hz]; exact (Finset.mem_filter.1 hq).2⟩
    unfold plW; rw [if_pos ⟨z, h1⟩]; exact h1
  show (∏ i ∈ ({c} : Finset ↥J), a) * Real.exp (r * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * _) ≤ _
  rw [Finset.prod_singleton]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
  have h2 : (netp NewLeanP5.dT (fun c : ↥J => plW c.1) x {c} : ℝ) ≤ dT x z := by exact_mod_cast netp_one (pl := fun c : ↥J => plW c.1) hzW
  have h3 : (dT x z : ℝ) ≤ 5 ^ (g.N - (h + 1)) * (dT (prj g.N (h + 1) x) q + 1) := by
    have h4 := MiP.dT_prj (show h + 1 ≤ g.N from hh) x z
    rw [hz] at h4
    have : dT x z ≤ 5 ^ (g.N - (h + 1)) * (dT (prj g.N (h + 1) x) q + 1) := by omega
    exact_mod_cast this
  have h5 : (1 / 5 : ℝ) ^ (g.N - (h + 1)) * 5 ^ (g.N - (h + 1)) = 1 := AdS.p5 _
  calc r * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (netp NewLeanP5.dT (fun c : ↥J => plW c.1) x {c} : ℝ) ≤ r * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (5 ^ (g.N - (h + 1)) * (dT (prj g.N (h + 1) x) q + 1)) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = r * ((1 / 5 : ℝ) ^ (g.N - (h + 1)) * 5 ^ (g.N - (h + 1))) * (dT (prj g.N (h + 1) x) q + 1) := by ring
    _ = _ := by rw [h5, mul_one]

/-- `q` is out of the range of the region `c`. -/
def OutR (P : RPar g) (h : ℕ) (c : Str g.p) (q : Si (side M (h + 1))) : Prop := ∀ x, dT x q ≤ P.rh (h + 1) / 4 + 24 → ∀ z ∈ ovR (h + 1) c, P.ro (h + 1) < dT x z

/-- **a region acts within its range only.** -/
theorem eQ_flip (H : Al P B g' K cR h) {t : ℝ} {s : Sys (Si (side M g.N))} {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁ ∪ J)) (hY : P.Adm K cR t h s K₁ J w Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (ω : s.Om)
    {k k' : ↥J → Bool} {c : ↥J} (hk : ∀ c', c' ≠ c → k c' = k' c') {q : Si (side M (h + 1))} (hq : OutR P h c.1 q) : eQ P h (stK K₁ J k) (Y ω k) w (S k) q = eQ P h (stK K₁ J k') (Y ω k') w (S k') q := by
  have hh := H.hh
  have hnx := fun x hx => AdS.ro_next H.G hh (c := c.1) (x := x) (hq x hx)
  have hov : ∀ x, dT x q ≤ P.rh (h + 1) / 4 + 24 → x ∉ ovR (h + 1) c.1 := fun x hx hx' => by
    have := (hnx x hx).2 x hx'; rw [MiP.dT_self] at this; omega
  have hcn : ∀ (η : Lb (side M h) → ℝ) (x : Si (side M (h + 1))), dT x q ≤ P.rh (h + 1) / 4 + 12 → agr (P.cn h (stK K₁ J k) (Y ω k) w fun u => S k u + η u) (P.cn h (stK K₁ J k') (Y ω k') w fun u => S k' u + η u) x := fun η x hx =>
    AdS.cn_agr2 H.G hh (fun v hv => hY.A1 ω k k' c hk v ((hnx x (by omega)).1 v hv)) (fun x' hx' => by
      have h1 : x' ∉ ovR (h + 1) c.1 := hov x' (by have := MiP.dT_tri x' x q; rw [MiP.dT_comm x' x] at this; omega)
      exact ⟨AdS.HO_state H.G H.big hh hF hk h1, AdS.HO_state H.G H.big hh hF (fun c' hc' => (hk c' hc').symm) h1⟩) fun u hu _ => by
      have h1 : S k u = S k' u := hS.loc k k' c hk u fun z hz => by
        have h2 := (hnx x (by omega)).2 z (TyR.ho_ovR c.1 hh hz)
        have h3 := MiP.dT_tri x (cbL u) z; omega
      rw [h1]
  have a0 : agr (Y ω k) (Y ω k') (bl (n := side M h) q) := hY.A1 ω k k' c hk (bl (n := side M h) q) ((hnx q (by rw [MiP.dT_self]; omega)).1 (bl (n := side M h) q) (by rw [MiP.dT_self]; omega))
  funext η
  have e1 : P.eL h (P.cn h (stK K₁ J k) (Y ω k) w fun u => S k u + η u) q = P.eL h (P.cn h (stK K₁ J k') (Y ω k') w fun u => S k' u + η u) q := eL_loc H (Y := P.cn h (stK K₁ J k) (Y ω k) w fun u => S k u + η u) (Y' := P.cn h (stK K₁ J k') (Y ω k') w fun u => S k' u + η u) fun x hx => hcn η x (by omega)
  have e2 : kerX (n := side M h) (Y ω k) (P.cn h (stK K₁ J k) (Y ω k) w fun u => S k u + η u) (bl (n := side M h) q) = kerX (n := side M h) (Y ω k') (P.cn h (stK K₁ J k') (Y ω k') w fun u => S k' u + η u) (bl (n := side M h) q) := by
    rw [kerX_fib (n := side M h) _ (TyR.cn_snd _ (Y ω k) w _), kerX_fib (n := side M h) _ (TyR.cn_snd _ (Y ω k') w _), a0.1]
    have a2 : ∑ t : Offs, (P.cn h (stK K₁ J k) (Y ω k) w fun u => S k u + η u).1 (pt (n := side M h) (bl (n := side M h) q) t) = ∑ t : Offs, (P.cn h (stK K₁ J k') (Y ω k') w fun u => S k' u + η u).1 (pt (n := side M h) (bl (n := side M h) q) t) :=
      Finset.sum_congr rfl fun t _ => (hcn η _ (by
        have a1 := AdS.dT_blk (h := h) (z := pt (n := side M h) (bl (n := side M h) q) t) (z' := q) (AvP.bl_pt (n := side M h) _ _)
        omega)).1
    rw [a2]
  unfold eQ
  rw [e1, e2]

/-- a cube that is not over `𝒲(c)` is out of the range. -/
def G1P (P : RPar g) (h : ℕ) : Prop := ∀ (c : Str g.p) (q : Si (side M (h + 1))), q ∉ ovW (h + 1) c → ∀ x, dT x q ≤ P.rh (h + 1) → ∀ z ∈ ovR (h + 1) c, P.ro (h + 1) < dT x z

theorem out_of (H : Al P B g' K cR h) (G1 : G1P P h) {c : Str g.p} {q : Si (side M (h + 1))} (hq : q ∉ ovW (h + 1) c) : OutR P h c q := fun x hx => G1 c q hq x (by have := (rads H).1; omega)

/-- the sets of two regions are disjoint. -/
theorem one_reg {K₁ J : Fam g} (hF : IsFam g (K₁ ∪ J)) {c c' : ↥J} {q : Si (side M (h + 1))} (hq : q ∈ ovW (h + 1) c.1) (hq' : q ∈ ovW (h + 1) c'.1) : c = c' := by
  by_contra hne
  have h1 := hF.2 c.1 (Finset.mem_union_right _ c.2) c'.1 (Finset.mem_union_right _ c'.2) (fun e => hne (Subtype.ext e)) _ (Finset.mem_filter.1 hq).2 _ (Finset.mem_filter.1 hq').2
  rw [MiP.dT_self] at h1; omega

/-- a function of the states that does not react to all regions but one depends on the state of this one only. -/
theorem dep_one {J : Type} [Fintype J] {α : Type} (Φ : (J → Bool) → α) (j : J) (h : ∀ k k' : J → Bool, ∀ c, c ≠ j → (∀ c', c' ≠ c → k c' = k' c') → Φ k = Φ k') (k k' : J → Bool) (hj : k j = k' j) : Φ k = Φ k' := by
  have h1 := TyR.sw_const (fun κ : {c // c ≠ j} → Bool => Φ fun c => if hc : c = j then k j else κ ⟨c, hc⟩) (fun κ κ' c hc => by
    refine h _ _ c.1 c.2 fun c' hc' => ?_
    by_cases hj' : c' = j
    · simp only [dif_pos hj']
    · simp only [dif_neg hj']; exact hc ⟨c', hj'⟩ fun e => hc' (congrArg Subtype.val e)) (fun c => k c.1) (fun c => k' c.1)
  have e1 : (fun c => if hc : c = j then k j else k c) = k := funext fun c => by
    by_cases hc : c = j
    · rw [dif_pos hc, hc]
    · rw [dif_neg hc]
  have e2 : (fun c => if hc : c = j then k j else k' c) = k' := funext fun c => by
    by_cases hc : c = j
    · rw [dif_pos hc, hj, hc]
    · rw [dif_neg hc]
  simp only at h1
  rwa [e1, e2] at h1

/-- **the exponent of one cube depends on one region at most.** -/
theorem eQ_reg (H : Al P B g' K cR h) (G1 : G1P P h) {t : ℝ} {s : Sys (Si (side M g.N))} {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁ ∪ J)) (hY : P.Adm K cR t h s K₁ J w Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S)
    (q : Si (side M (h + 1))) : (∀ k k' ω, eQ P h (stK K₁ J k) (Y ω k) w (S k) q = eQ P h (stK K₁ J k') (Y ω k') w (S k') q) ∨
      ∃ c : ↥J, q ∈ ovW (h + 1) c.1 ∧ ∀ k k', k c = k' c → ∀ ω, eQ P h (stK K₁ J k) (Y ω k) w (S k) q = eQ P h (stK K₁ J k') (Y ω k') w (S k') q := by
  by_cases hc : ∃ c : ↥J, q ∈ ovW (h + 1) c.1
  · obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨c, hc, fun k k' hk ω => dep_one (fun k => eQ P h (stK K₁ J k) (Y ω k) w (S k) q) c (fun k k' c' hc' hk' => ?_) k k' hk⟩
    exact eQ_flip H hF hY hS ω hk' (out_of H G1 fun hq => hc' (one_reg hF hq hc))
  · refine Or.inl fun k k' ω => TyR.sw_const (fun k => eQ P h (stK K₁ J k) (Y ω k) w (S k) q) (fun k k' c hk' => ?_) k k'
    exact eQ_flip H hF hY hS ω hk' (out_of H G1 fun hq => hc ⟨c, hq⟩)

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 20: the form of a step for all states of the regions -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

/-- a held label is not read. -/
theorem dead_eQ (H : Al P B g' K cR h) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) (q : Si (side M (h + 1))) {u : Lb (side M h)} (hu : cbL u ∈ HO σ h) :
    dv1 (eQ P h σ y w S q) u = 0 ∧ (∀ u', dv2 (eQ P h σ y w S q) u u' = 0) ∧ ∀ u', dv2 (eQ P h σ y w S q) u' u = 0 := by
  refine indep u fun η η' hη => ?_
  have k1 := eL_eta H σ y w S (η := η) (η' := η') (q := q) fun u' _ hu' => hη u' fun e => hu' (by rw [e]; exact hu)
  have k2 := ker_eta H σ y w S (η := η) (η' := η') (q := q) fun u' _ hu' => hη u' fun e => hu' (by rw [e]; exact hu)
  unfold eQ
  rw [k1, k2]

/-- the part of the form at the dead labels. -/
def dD (σ : Fam g) (u u' : Lb (side M h)) : ℝ := if cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h then (if u = u' then 1 else 0) else 0

theorem fmK_split (H : Al P B g' K cR h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) (u u' : Lb (side M h)) :
    P.fmK h σ y w S u u' = dD σ u u' + ∑ q ∈ Bq P h u, dv2 (eQ P h σ y w S q) u u' := by
  unfold dD
  by_cases hd : cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h
  · have e : P.fmK h σ y w S u u' = if u = u' then 1 else 0 := by unfold RPar.fmK; rw [Matrix.of_apply, if_pos hd]
    rw [e, if_pos hd, Finset.sum_eq_zero fun q _ => ?_, add_zero]
    rcases hd with hd | hd
    · exact (dead_eQ H σ y w S q hd).2.1 u'
    · exact (dead_eQ H σ y w S q hd).2.2 u
  · rw [if_neg hd, zero_add]
    rw [not_or] at hd
    exact (gr_fm H hσ hOK hS href).2.1 u u' hd.1 hd.2

/-- the bound of the second derivatives for all labels. -/
theorem dv2_le' (H : Al P B g' K cR h) {σ : Fam g} {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {u : Lb (side M h)} {q : Si (side M (h + 1))} (hq : q ∈ Bq P h u) (u' : Lb (side M h)) :
    |dv2 (eQ P h σ y w S q) u u'| ≤ C2k B * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u') := by
  by_cases hu : cbL u ∈ HO σ h
  · rw [(dead_eQ H σ y w S q hu).2.1 u', abs_zero]
    have := C2k_nn H; unfold dc; positivity
  · exact dv2_le H hOK hS href hu hq u'

/-- the decay absorbs the weights. -/
theorem absorb {gM r : ℝ} (hg : 0 < gM) (hr : 8 * r ≤ gM) (hr1 : 2 * r ≤ 1) {n : ℕ} (q : Si (5 * n)) (u u' : Lb n) :
    Real.exp (r * ((dT q (cbL u) : ℝ) + 1)) * (dc (gM / 2) q u * dc (gM / 2) q u') ≤ 2 * (dc (gM / 4) q u * dc (gM / 4) q u') := by
  have h0 : (0 : ℝ) ≤ dT q (cbL u) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ dT q (cbL u') := Nat.cast_nonneg _
  have h2 : Real.exp r ≤ 2 := by
    refine (Real.exp_le_exp.2 (by linarith : r ≤ 1 / 2)).trans ?_
    have h3 := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine h3.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : Real.exp (r * ((dT q (cbL u) : ℝ) + 1)) * (dc (gM / 2) q u * dc (gM / 2) q u') ≤ Real.exp r * (dc (gM / 4) q u * dc (gM / 4) q u') := by
    unfold dc
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  refine h3.trans (mul_le_mul_of_nonneg_right h2 ?_)
  unfold dc; positivity

theorem stK_isFam {K₁ J : Fam g} (hF : IsFam g (K₁ ∪ J)) (k : ↥J → Bool) : IsFam g (stK K₁ J k) := AdS.stK_fam hF k

/-- the dead part as a function of the states. -/
theorem dD_reg (H : Al P B g' K cR h) (G1 : G1P P h) {K₁ J : Fam g} (hF : IsFam g (K₁ ∪ J)) (u u' : Lb (side M h)) : (∀ k k', dD (stK K₁ J k) u u' = dD (stK K₁ J k') u u') ∨
    ∃ c : ↥J, cbL u ∈ ovW (h + 1) c.1 ∧ ∀ k k', k c = k' c → dD (stK K₁ J k) u u' = dD (stK K₁ J k') u u' := by
  by_cases huu : u = u'
  · subst huu
    have hfl : ∀ (k k' : ↥J → Bool) (c : ↥J), (∀ c', c' ≠ c → k c' = k' c') → cbL u ∉ ovW (h + 1) c.1 → dD (stK K₁ J k) u u = dD (stK K₁ J k') u u := fun k k' c hk hc => by
      have h1 : cbL u ∉ ovR (h + 1) c.1 := fun h' => by
        have := G1 c.1 _ hc (cbL u) (by rw [MiP.dT_self]; exact Nat.zero_le _) _ h'
        rw [MiP.dT_self] at this; omega
      have h2 : cbL u ∈ HO (stK K₁ J k) h ↔ cbL u ∈ HO (stK K₁ J k') h := ⟨AdS.HO_state H.G H.big H.hh hF hk h1, AdS.HO_state H.G H.big H.hh hF (fun c' hc' => (hk c' hc').symm) h1⟩
      unfold dD; simp only [h2]
    by_cases hc : ∃ c : ↥J, cbL u ∈ ovW (h + 1) c.1
    · obtain ⟨c, hc⟩ := hc
      refine Or.inr ⟨c, hc, fun k k' hk => dep_one (fun k => dD (stK K₁ J k) u u) c (fun k k' c' hc' hk' => ?_) k k' hk⟩
      exact hfl k k' c' hk' fun hq => hc' (one_reg hF hq hc)
    · exact Or.inl fun k k' => TyR.sw_const (fun k => dD (stK K₁ J k) u u) (fun k k' c hk' => hfl k k' c hk' fun hq => hc ⟨c, hq⟩) k k'
  · refine Or.inl fun k k' => ?_
    unfold dD; simp only [if_neg huu, ite_self]

theorem exp_half {r : ℝ} (hr : 2 * r ≤ 1) : Real.exp r ≤ 2 := by
  refine (Real.exp_le_exp.2 (by linarith : r ≤ 1 / 2)).trans ?_
  have h3 := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  refine h3.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- **the entries as functions of the states.** -/
theorem form_k (H : Al P B g' K cR h) (G1 : G1P P h) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁ ∪ J)) (hY : P.Adm K cR 1 h s K₁ J w Y)
    {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hKp : 0 ≤ K ^ 2 * P.pk (h + 1)) (ω₀ : s.Om) {r : ℝ} (hr : 0 ≤ r) (hrg : 8 * r ≤ B.gM) (hr1 : 2 * r ≤ 1) (u u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) :
    (regW2 (h + 1) J r hr).swi.NB x (fun k => ((P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ)) ((12 + 12 * C2k B * ToP.Ssh (B.gM / 16)) * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ))) := by
  have hgM := H.C.B.hg
  have hC := C2k_nn H
  have hS0 := ToP.Ssh_nonneg (B.gM / 16)
  have hSb : ∀ k u, |S k u| ≤ K ^ 2 * P.pk (h + 1) := fun k u => (hS.le k u).trans (by linarith)
  have hsplit := fun k => fmK_split H (stK_isFam hF k) (hY.A4 ω₀ k) (hSb k) (href_all H hs (adm_fix hY k) ω₀) u u'
  set W := regW2 (g := g) (h + 1) J r hr with hW
  -- the dead part
  have h1 : W.swi.NB x (fun k => ((dD (stK K₁ J fun c => (k c : Bool)) u u' : ℝ) : ℂ)) (12 * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ))) := by
    have hb : ∀ k : ↥J → Bool, ‖((dD (stK K₁ J k) u u' : ℝ) : ℂ)‖ ≤ Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ)) := fun k => by
      rw [AdS.nr]; unfold dD
      split_ifs with a1 a2
      · subst a2; rw [MiP.dT_self]; simp
      · rw [abs_zero]; exact (Real.exp_pos _).le
      · rw [abs_zero]; exact (Real.exp_pos _).le
    have hE := (Real.exp_pos (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ))).le
    rcases dD_reg H G1 hF u u' with hd | ⟨c, hc, hd⟩
    · exact (sw_NB2 W hb fun k k' => by rw [hd k k']).mono (by linarith)
    · refine (sw_NB1 W hb c fun k k' hk => by rw [hd k k' hk]).mono ?_
      have h2 : W.wt x {c} ≤ 2 * Real.exp (r * ((dT (prj g.N (h + 1) x) (cbL u) : ℝ) + 1)) := reg_wt (g := g) hr one_le_two _ H.hh hc x
      rw [hx, MiP.dT_self, Nat.cast_zero, zero_add, mul_one] at h2
      have h3 := exp_half hr1
      nlinarith
  -- the cubes
  have h2 : ∀ q ∈ Bq P h u, W.swi.NB x (fun k => ((dv2 (eQ P h (stK K₁ J fun c => (k c : Bool)) (Y ω₀ fun c => (k c : Bool)) w (S fun c => (k c : Bool)) q) u u' : ℝ) : ℂ)) (12 * C2k B * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := fun q hq => by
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
  have h3 := h1.add (Sys.NB.sum (s := W.swi) (q := x) (Bq P h u) h2)
  refine (h3.congr fun k => ?_).mono ?_
  · refine (congrArg (fun a : ℝ => (a : ℂ)) (hsplit fun c => (k c : Bool))).trans ?_
    push_cast; rfl
  · rw [← Finset.mul_sum]
    have h4 := conv2 (n := side M h) (gL := B.gM / 4) (by positivity) u u'
    rw [show B.gM / 4 / 4 = B.gM / 16 by ring] at h4
    have h5 : ∑ q ∈ Bq P h u, dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u' ≤ ∑ q, dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by unfold dc; positivity
    have h6 := mul_le_mul_of_nonneg_left (h5.trans h4) (by positivity : 0 ≤ 12 * C2k B)
    linarith

/-- **the dependence of the entries on the parameters.** -/
theorem form_w (H : Al P B g' K cR h) (G1 : G1P P h) (hc : 0 < cR) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁ ∪ J)) (hY : P.Adm K cR 1 h s K₁ J w Y)
    {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hKp : 0 ≤ K ^ 2 * P.pk (h + 1)) (ω₀ : s.Om) {r : ℝ} (hr : 0 ≤ r) (hrg : 8 * (r + g') ≤ B.gM) (hr1 : 2 * (r + g') ≤ 1) (u u' : Lb (side M h)) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) :
    (sysJ (h + 1) s J r hr).NB x (fun ω => ((P.fmK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (S (kapO ω)) u u' - P.fmK h (stK K₁ J (kapO ω)) (Y ω₀ (kapO ω)) w (S (kapO ω)) u u' : ℝ) : ℂ))
      (12 * C2k B / B.cN * ToP.Ssh (B.gM / 16) * cR * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ))) := by
  have hgM := H.C.B.hg
  have hg' := H.C.hg'
  have hC := C2k_nn H
  have hcN : 0 < B.cN := H.C.hc
  have hS0 := ToP.Ssh_nonneg (B.gM / 16)
  have hSb : ∀ k u, |S k u| ≤ K ^ 2 * P.pk (h + 1) := fun k u => (hS.le k u).trans (by linarith)
  have hsplit := fun k ω => fmK_split H (stK_isFam hF k) (hY.A4 ω k) (hSb k) (href_all H hs (adm_fix hY k) ω) u u'
  set W := regW (g := g) (h + 1) J r hr with hW
  have h2 : ∀ q ∈ Bq P h u, (s.prod W.swi).NB x (fun ω => ((dv2 (eQ P h (stK K₁ J fun c => (sndO ω c : Bool)) (Y (fstO ω) fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) q) u u' -
      dv2 (eQ P h (stK K₁ J fun c => (sndO ω c : Bool)) (Y ω₀ fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) q) u u' : ℝ) : ℂ)) (12 * C2k B * (cR / B.cN) * (dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u')) := fun q hq => by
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
  have h3 := Sys.NB.sum (s := s.prod W.swi) (q := x) (Bq P h u) h2
  refine (h3.congr fun ω => ?_).mono ?_
  · show ((P.fmK h (stK K₁ J fun c => (sndO ω c : Bool)) (Y (fstO ω) fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) u u' - P.fmK h (stK K₁ J fun c => (sndO ω c : Bool)) (Y ω₀ fun c => (sndO ω c : Bool)) w (S fun c => (sndO ω c : Bool)) u u' : ℝ) : ℂ) = _
    refine (congrArg₂ (fun a b : ℝ => ((a - b : ℝ) : ℂ)) (hsplit (fun c => (sndO ω c : Bool)) (fstO ω)) (hsplit (fun c => (sndO ω c : Bool)) ω₀)).trans ?_
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]; push_cast; rfl
  · rw [← Finset.mul_sum]
    have h4 := conv2 (n := side M h) (gL := B.gM / 4) (by positivity) u u'
    rw [show B.gM / 4 / 4 = B.gM / 16 by ring] at h4
    have h5 : ∑ q ∈ Bq P h u, dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u' ≤ ∑ q, dc (B.gM / 4) (n := side M h) q u * dc (B.gM / 4) (n := side M h) q u' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by unfold dc; positivity
    refine (mul_le_mul_of_nonneg_left (h5.trans h4) (by positivity : 0 ≤ 12 * C2k B * (cR / B.cN))).trans (le_of_eq (by ring))

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 24: regularity of the configurations of a step -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open TyR (dgL)
open AdS (foF dZ dZ' dA dph dT0 Cm8 Rf rhoC pw_step C7 Nr ang cx cuR pB)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {ρ gL cf cb Cp c₂' BB : ℝ} {s₁ : ℕ}

/-- **the folded data of the configuration of a step** (the regularity condition). -/
theorem Ph_rgl (hL : EffLin) (hC : EffCen) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (Q : N7 P.p k gM Cd Cc c ρ g' gL cf cb Cp c₂' h Rc s₁) (hgL : 0 ≤ gL) {cR : ℝ} (C₀ : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc cR) (C' : C7 P.p k cs Cd t cR c₇ Ω)
    {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) (hF₀ : Rf P.p h (SysPt _) (fun _ => F) cR) {y : Yy (side M h)} {lam : Si (side M h) → ℝ}
    {z q : Si (side M (h + 1))} {r : ℕ} (hq : dT q z + s₁ ≤ r) (H : ∀ x : Si (side M (h + 1)), dT x z ≤ r + 8 → Nr P h t Ω F y lam (bl (n := side M h) x))
    {Ω₁ T : ℝ} (hΩ₁ : 0 ≤ Ω₁) (hT : 0 ≤ T) (hcu : ∀ q' : Pl (side M (h + 1)), pB r z q' → |cuR (ang (h + 1) F) q'| ≤ Ω₁) (hT1 : 200 * (P.p.ek h * T) ≤ 1) (hT2 : T ≤ 2 * ρ / P.p.ek h)
    (hΩ1 : 2 * (s₁ : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) ≤ 1) (hΩ2 : 2 * (s₁ : ℝ) * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) ≤ tau6 k gM Cd Cc c ρ Rc)
    {Y : Yy (side M (h + 1))} {L : Lb (side M h) → ℝ} (hLT : ∀ u, |L u| ≤ T) (hY1 : ∀ x, dT x z ≤ r → Y.1 x = P.p.zc h t c₇ y x + ((L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ)))
    (hY2 : ∀ b : Bo (side M (h + 1)), dT b.1 z ≤ r → dT (b.1 + ev _ b.2) z ≤ r → Y.2 b = fib (n := side M h) y.2 (lnk fun b' => P.p.tc h t c₇ y b' + P.p.ek h * L (Sum.inr b')) b) :
    (∀ x, ‖P.p.fz (h + 1) s₁ Y q x‖ ≤ (Cd * cR + (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) * (1 / 5 : ℝ) ^ (g.N - (h + 1))) ∧
      ∀ b, ‖P.p.fa (h + 1) s₁ Y q b‖ ≤ 2 * s₁ * (Ω₁ + 4 * (100 * rhoC k gM Cd Cc cR Rc + 11 / 10 * (6 * (P.p.ek h * T)))) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by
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
  obtain ⟨lam', l1, -, l3⟩ := TyR.near_fold Q.s1 Q.sn hΩ0 hΩ1 hNear
  refine ⟨fun x => ?_, l3⟩
  rw [l1 x, norm_mul, CoP.nexp, one_mul, f1, hbd.1]
  show ‖F.dat (h + 1) P.p.x₀ (fold s₁ q x) + dZ P.p h t F lam z r L (fold s₁ q x)‖ ≤ _
  obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hj (fold s₁ q x)
  have h1 := AdS.dsp_DBd C₀ (AdS.sysPt_h (g := g) (h + 1) C.hg') hF₀ lam z r (fun _ => L) (σ := 6 * (P.p.ek h * T)) (by positivity) (AdS.LBd_const (P := P) (L := fun _ => L) C.B.e_pos hT fun u _ => ⟨L u, hLT u, fun _ => rfl⟩)
  have h2 := (h1.ζ_le x').norm_le ω₀
  have h3 := (C₀.hd M g.N h C₀.B.hh.le P.p.K P.p.x₀ C₀.B.hx C₀.B.hx' (SysPt _) (AdS.sysPt_h (g := g) h C₀.B.hg.le) (fun _ => F) cR C₀.hc.le (by have := k.c₂_le; have := C₀.hc'; have := C₀.hCd; have := C₀.hc; nlinarith) hF₀.cr hF₀.bd (h + 1) (Nat.le_succ h) hj x' 0).1.norm_le ω₀
  rw [hx'] at h2 h3
  have h4 : Cd * cR * (1 / 5 : ℝ) ^ (g.N - h) ≤ Cd * cR * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by
    have := C₀.hCd; have := C₀.hc
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add (h3.trans h4) h2).trans (le_of_eq (by ring)))

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 25: the gradient of the energy of a step -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

section
variable {L : Type} [Fintype L]

/-- the change of the gradient along a segment. -/
theorem d1_seg {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {a : L → ℂ} (hin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) • a ∈ U) (u : L) {D : L → ℝ}
    (hD : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, ‖d2 Φ ((t : ℂ) • a) v u‖ ≤ D v) : ‖d1 Φ a u - d1 Φ 0 u‖ ≤ ∑ v, ‖a v‖ * D v := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => d1 Φ ((t : ℂ) • a) u) (∑ v, a v * d2 Φ ((t : ℂ) • a) v u) (Set.Icc 0 1) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) • a) a t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const a
    have h2 := ((hol2 hU hΦ).differentiableAt (hU.mem_nhds (hin t ht.1 ht.2))).hasFDerivAt.restrictScalars ℝ
    have h3 := h2.comp_hasDerivAt t h1
    have h4 := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single u 1 : L → ℂ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h3
    refine (h4.congr_deriv ?_).hasDerivWithinAt
    have h5 := lin_exp ((ContinuousLinearMap.apply ℂ ℂ (Pi.single u 1 : L → ℂ)).comp (fderiv ℂ (fderiv ℂ Φ) ((t : ℂ) • a))) a
    exact h5
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ∑ v, ‖a v‖ * D v) hd fun t ht => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hD t ht.1 ht.2.le v) (norm_nonneg _)
  simpa using h
end

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

/-- a small number: the first order that is left. -/
def tn (P : RPar g) (B : Cs) (h : ℕ) : ℝ := C1k B / P.p.ek h * ToP.Ssh (B.gM / 8) * (2 * DL P B h + 4 * Real.exp (-(B.gM / 32) * P.rh (h + 1)))

/-- **the first order without held labels and shift**, in the norms. -/
theorem first_NB (H : Al P B g' K cR h) (hg1 : 8 * g' ≤ B.gM) (hg2 : 2 * g' ≤ 1) (hDL : DL P B h ≤ 1) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {y : s.Om → Yy (side M h)} {u : Lb (side M h)} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} (R : Rz P B K cR h s y (cbL u) lam F)
    {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = cbL u) :
    s.NB x (fun ω => ∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) (F ω) lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u) (tn P B h) := by
  have hgM := H.C.B.hg
  have hg'0 := H.C.hg'
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := H.Q.rho
  have hC := C1k_nn H
  have hD0 := DL_nn H
  have hS0 := ToP.Ssh_nonneg (B.gM / 8)
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hj : h + 1 ≤ g.N := H.hh
  have hF : Rf P.p h s F B.cN := ⟨R.rf.cr, R.rf.re, MiP.FBd.mono' R.rf.bd H.cRN⟩
  have hgL : (0 : ℝ) ≤ B.gM / 2 := by positivity
  -- the sum over all cubes vanishes
  have hz0 : ∀ ω, ∑ q, d1 (TB P.p h (P.s h) (F ω) lam q) 0 u = 0 := fun ω =>
    TB_first H.C H.F3 H.OK (AdS.Rf.pt (hF.cr ω) (hF.re ω) (TaP.fbd_pt hF.bd ω)) lam Metric.isOpen_ball (Metric.mem_ball_self (by positivity : 0 < 2 * B.ρ / P.p.ek h)) (fun q => (TB_bd H (AdS.Rf.pt (R.rf.cr ω) (R.rf.re ω) (TaP.fbd_pt R.rf.bd ω)) lam q).1) u
  have hsplit : ∀ ω, ∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) (F ω) lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u =
      ∑ q, (if q ∈ Bq P h u then -(d1 (TB P.p h (P.s h) (F ω) lam q) 0 u - d1 (TA P.p h (P.s h) (F ω) lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u) else -d1 (TB P.p h (P.s h) (F ω) lam q) 0 u) := fun ω => by
    have e1 : ∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) (F ω) lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u = ∑ q, (if q ∈ Bq P h u then d1 (TA P.p h (P.s h) (F ω) lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine e1.trans (Eq.trans (b := ∑ q, (if q ∈ Bq P h u then d1 (TA P.p h (P.s h) (F ω) lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u else 0) - ∑ q, d1 (TB P.p h (P.s h) (F ω) lam q) 0 u) (by rw [hz0 ω, sub_zero]) ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  -- one cube
  have hz1 : ∀ v : Lb (side M h), ‖(0 : Lb (side M h) → ℂ) v‖ ≤ B.ρ / P.p.ek h / 2 := fun v => by rw [Pi.zero_apply, norm_zero]; positivity
  have hdc2 : ∀ q : Si (side M (h + 1)), dc (B.gM / 2) (n := side M h) q u ^ 2 = Real.exp (-(B.gM / 2) * (dT (cbL u) q : ℝ)) := fun q => by
    unfold dc; rw [← Real.exp_nat_mul, MiP.dT_comm]; congr 1; push_cast; ring
  have hmove : ∀ q : Si (side M (h + 1)), Real.exp (g' * ((dT (cbL u) q : ℝ) + 1)) * Real.exp (-(B.gM / 2) * (dT (cbL u) q : ℝ)) ≤ 2 * Real.exp (-(B.gM / 4) * (dT (cbL u) q : ℝ)) := fun q => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_half hg2) (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ dT (cbL u) q := Nat.cast_nonneg _
    nlinarith
  have hone : ∀ q, s.NB x (fun ω => if q ∈ Bq P h u then -(d1 (TB P.p h (P.s h) (F ω) lam q) 0 u - d1 (TA P.p h (P.s h) (F ω) lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u) else -d1 (TB P.p h (P.s h) (F ω) lam q) 0 u)
      (C1k B / P.p.ek h * (2 * DL P B h + 4 * Real.exp (-(B.gM / 32) * P.rh (h + 1))) * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ))) := fun q => by
    obtain ⟨xq, hxq⟩ := MiP.fib_ne (M := M) hj q
    have h0 : (0 : ℝ) ≤ dT (cbL u) q := Nat.cast_nonneg _
    have hd : dT (prj g.N (h + 1) x) (prj g.N (h + 1) xq) ≤ dT (cbL u) q := by rw [hx, hxq]
    have hE0 := (Real.exp_pos (-(B.gM / 32) * (P.rh (h + 1) : ℝ))).le
    by_cases hq : q ∈ Bq P h u
    · simp only [if_pos hq]
      have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
      have h1 := (((TT H.C H.Q H.τ1 hs hF lam hgL H.CE0 H.hE (r := rr P h) (z := cbL u) (q := q) (by unfold rr; omega)).2 xq hxq 0 hz1).2.2 (P.rh (h + 1) / 4 / 2) (by omega)).1 u
      refine ((AdS.nb_mv hj hg'0 hs hd h1).neg).mono ?_
      rw [hdc2]
      have h2 := hmove q
      have h3 : Real.exp (-(B.gM / 4) * (dT (cbL u) q : ℝ)) ≤ Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
      calc _ = C1k B / P.p.ek h * DL P B h * (Real.exp (g' * ((dT (cbL u) q : ℝ) + 1)) * Real.exp (-(B.gM / 2) * (dT (cbL u) q : ℝ))) := by unfold C1k DL; ring
        _ ≤ C1k B / P.p.ek h * DL P B h * (2 * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ))) := mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)
        _ = C1k B / P.p.ek h * (2 * DL P B h) * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ)) := by ring
        _ ≤ _ := by gcongr; linarith
    · simp only [if_neg hq]
      have hq1 : P.rh (h + 1) / 4 + 20 < dT (cbL u) q := by
        rw [MiP.dT_comm]; by_contra hc; exact hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hc⟩)
      have hq2 : (P.rh (h + 1) : ℝ) / 4 ≤ dT (cbL u) q := by
        have : P.rh (h + 1) ≤ 4 * dT (cbL u) q := by omega
        have : (P.rh (h + 1) : ℝ) ≤ 4 * dT (cbL u) q := by exact_mod_cast this
        linarith
      have h1 := (TT H.C H.Q H.τ1 hs hF lam hgL H.CE0 H.hE (r := P.rh (h + 1) / 4) (z := q) (q := q) (by rw [MiP.dT_self]; omega)).2 xq hxq 0 hz1
      have h2 := ((h1.2.2 (P.rh (h + 1) / 4 / 2) (by omega)).1 u).add (h1.1 u)
      have h3 := (h2.congr (G := fun ω => d1 (TB P.p h (P.s h) (F ω) lam q) 0 u) fun ω => by ring)
      refine ((AdS.nb_mv hj hg'0 hs hd h3).neg).mono ?_
      rw [hdc2]
      have h4 := hmove q
      have h5 : Real.exp (-(B.gM / 4) * (dT (cbL u) q : ℝ)) ≤ Real.exp (-(B.gM / 32) * P.rh (h + 1)) * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have h6 : 0 ≤ C1k B / P.p.ek h := by positivity
      calc _ = C1k B / P.p.ek h * (1 + DL P B h) * (Real.exp (g' * ((dT (cbL u) q : ℝ) + 1)) * Real.exp (-(B.gM / 2) * (dT (cbL u) q : ℝ))) := by unfold C1k DL; ring
        _ ≤ C1k B / P.p.ek h * 2 * (2 * (Real.exp (-(B.gM / 32) * P.rh (h + 1)) * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ)))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h6) (h4.trans (by linarith)) (by positivity) (by positivity)
        _ = C1k B / P.p.ek h * (4 * Real.exp (-(B.gM / 32) * P.rh (h + 1))) * Real.exp (-(B.gM / 8) * (dT (cbL u) q : ℝ)) := by ring
        _ ≤ _ := by gcongr; linarith
  have hsum := Sys.NB.sum (s := s) (q := x) (univ : Finset (Si (side M (h + 1)))) fun q _ => hone q
  refine (hsum.congr hsplit).mono ?_
  rw [← Finset.mul_sum]
  have h2 := ToP.shell (MiP.cubesT (n := side M (h + 1))) (by positivity : 0 < B.gM / 8) (cbL u)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  unfold tn; ring

/-- the gradient with a reference at the cube of the label. -/
theorem gr_ref (H : Al P B g' K cR h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {u : Lb (side M h)} (hu : cbL u ∉ HO σ h)
    {lam : Si (side M h) → ℝ} {F : FF M g.N} (R : Rz P B K cR h (SysPt _) (fun _ => y) (cbL u) lam fun _ => F) :
    P.grK h σ y w S u = (∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) F lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) (bs P h σ y w S (cbL u) (rr P h + 8)) u).re := by
  rw [(gr_fm H hσ hOK hS href).1 u hu, Complex.re_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
  rw [(eQ_der H hOK hS (live_nr hu) R hq1).2.1 u, if_pos ⟨hu, by rw [MiP.dT_self]; exact Nat.zero_le _⟩]

/-- **the size of the gradient** by the labels in the ball. -/
theorem gr_le (H : Al P B g' K cR h) (hg1 : 8 * g' ≤ B.gM) (hg2 : 2 * g' ≤ 1) (hDL : DL P B h ≤ 1) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1))
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {u : Lb (side M h)} (hu : cbL u ∉ HO σ h) :
    |P.grK h σ y w S u| ≤ C2k B * ToP.Ssh (B.gM / 8) * ∑ v, ‖bs P h σ y w S (cbL u) (rr P h + 8) v‖ * Real.exp (-(B.gM / 8) * (dT (cbL v) (cbL u) : ℝ)) + tn P B h := by
  obtain ⟨lam, F, R⟩ := href _ (live_nr hu)
  have hgM := H.C.B.hg
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := H.Q.rho
  have hC := C2k_nn H
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) (cbL u)
  rw [gr_ref H hσ hOK hS href hu R]
  refine (Complex.abs_re_le_norm _).trans ?_
  set a := bs P h σ y w S (cbL u) (rr P h + 8) with ha
  have h1 := (first_NB H hg1 hg2 hDL (AdS.sysPt_h (g := g) (h + 1) H.C.hg') R hx).norm_le ω₀
  have hr0 : 0 < B.ρ / P.p.ek h / 2 := by positivity
  have hq : ∀ q ∈ Bq P h u, ‖d1 (TA P.p h (P.s h) F lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) a u - d1 (TA P.p h (P.s h) F lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u‖ ≤
      ∑ v, ‖a v‖ * (C2k B * (dc (B.gM / 2) (n := side M h) q v * dc (B.gM / 2) (n := side M h) q u)) := fun q hq => by
    have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
    obtain ⟨xq, hxq⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) q
    obtain ⟨t1, t2⟩ := TT H.C H.Q H.τ1 (AdS.sysPt_h (g := g) (h + 1) H.C.hg') (rf_N H R.rf) lam (by positivity : 0 ≤ B.gM / 2) H.CE0 H.hE (z := cbL u) (q := q) (r := rr P h) (by unfold rr; omega)
    have hta : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, ‖((t : ℂ) • a) v‖ ≤ B.ρ / P.p.ek h / 2 := fun t ht ht1 v => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, AdS.nr, abs_of_nonneg ht]
      calc t * ‖a v‖ ≤ 1 * ‖a v‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact (bs_le H hOK hS (live_nr hu) v).2
    refine d1_seg Metric.isOpen_ball (t1 ω₀).1 (fun t ht ht1 => ?_) u fun t ht ht1 v => ((t2 xq hxq _ (hta t ht ht1)).2.1 v u).norm_le ω₀
    rw [mem_ball_zero_iff]
    have h2 : ‖(t : ℂ) • a‖ ≤ B.ρ / P.p.ek h / 2 := (pi_norm_le_iff_of_nonneg hr0.le).2 (hta t ht ht1)
    have h3 : 0 < B.ρ / P.p.ek h := by positivity
    rw [mul_div_assoc]; linarith
  have h2 : ‖∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) F lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) a u - ∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) F lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u‖ ≤
      C2k B * ToP.Ssh (B.gM / 8) * ∑ v, ‖a v‖ * Real.exp (-(B.gM / 8) * (dT (cbL v) (cbL u) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hq).trans ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := conv2 (n := side M h) (gL := B.gM / 2) (by positivity) v u
    rw [show B.gM / 2 / 4 = B.gM / 8 by ring] at h3
    have h4 : ∑ q ∈ Bq P h u, dc (B.gM / 2) (n := side M h) q v * dc (B.gM / 2) (n := side M h) q u ≤ ∑ q, dc (B.gM / 2) (n := side M h) q v * dc (B.gM / 2) (n := side M h) q u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by unfold dc; positivity
    calc _ ≤ ‖a v‖ * (C2k B * (ToP.Ssh (B.gM / 8) * Real.exp (-(B.gM / 8) * (dT (cbL v) (cbL u) : ℝ)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h4.trans h3) hC) (norm_nonneg _)
      _ = _ := by ring
  have h5 := norm_add_le (∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) F lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) a u - ∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) F lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u) (∑ q ∈ Bq P h u, d1 (TA P.p h (P.s h) F lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) 0 u)
  rw [sub_add_cancel] at h5
  exact h5.trans (add_le_add h2 h1)

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 26: the energy near one component -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {g' K cR : ℝ} {h : ℕ}

/-- a held site that is not in the outermost layer is far from the live sites. -/
theorem held_far (H : Al P B g' K cR h) {σ : Fam g} {x z : Si (side M (h + 1))} (hx : x ∈ HO σ h) (hx2 : x ∉ outS σ h) (hz : z ∉ HO σ h) : P.rh (h + 1) < dT x z := by
  by_contra hc
  have h1 := (H.G.pav h H.hh).far x z (not_lt.1 hc)
  rw [GeP.mem_HO] at hx hz
  rcases h1 with h1 | h1
  · exact hz (h1 ▸ hx)
  · refine hx2 ((GeP.mem_outS σ h x).2 ((ThP.mem_outer _ _ _).2 ⟨hx, _, hz, h1⟩))

/-- the components are far from each other. -/
def Sep (P : RPar g) (h : ℕ) : Prop := 2 * P.rh (h + 1) < 5 ^ (h + 1) * g.r

theorem comp_far (hs : Sep P h) (hh : h < g.N) {σ : Fam g} (hσ : IsFam g σ) {c c' : Str g.p} (hc : c ∈ σ) (hc' : c' ∈ σ) (hne : c ≠ c') {x x' : Si (side M (h + 1))} (hx : x ∈ HO {c} h) (hx' : x' ∈ HO {c'} h) : 2 * P.rh (h + 1) < dT x x' :=
  lt_trans hs (GeP.far_comp hσ hh hc hc' hne hx hx')

theorem mem_HOu {σ : Fam g} (hσ : IsFam g σ) (hh : h < g.N) (x : Si (side M (h + 1))) : x ∈ HO σ h ↔ ∃ c ∈ σ, x ∈ HO {c} h := by rw [GeP.HO_union hσ hh]; simp

/-- near one component only its own held sites are held. -/
theorem near_one (hs : Sep P h) (hh : h < g.N) {σ : Fam g} (hσ : IsFam g σ) {c : Str g.p} (hc : c ∈ σ) {x : Si (side M (h + 1))} (hx : nrS (HO {c} h) (2 * P.rh (h + 1)) x) : x ∈ HO {c} h ↔ x ∈ HO σ h := by
  rw [mem_HOu hσ hh]
  refine ⟨fun h1 => ⟨c, hc, h1⟩, fun ⟨c', hc', h1⟩ => ?_⟩
  by_cases he : c = c'
  · subst he; exact h1
  · obtain ⟨z, hz, hd⟩ := hx
    have := comp_far hs hh hσ hc hc' he hz h1
    rw [MiP.dT_comm] at this; omega

theorem nrS_mono {n : ℕ} {S : Finset (Si n)} {r r' : ℕ} (hr : r ≤ r') {x : Si n} (hx : nrS S r x) : nrS S r' x := by
  obtain ⟨z, hz, hd⟩ := hx; exact ⟨z, hz, hd.trans hr⟩
theorem nrS_tri {n : ℕ} [NeZero n] {S : Finset (Si n)} {r r' : ℕ} {x x' : Si n} (hx : nrS S r x) (hd : dT x' x ≤ r') : nrS S (r + r') x' := by
  obtain ⟨z, hz, hd'⟩ := hx; exact ⟨z, hz, (MiP.dT_tri x' x z).trans (by omega)⟩

/-- near one component the configurations of the component and of the family agree. -/
theorem cn_one (H : Al P B g' K cR h) (hs : Sep P h) {σ : Fam g} (hσ : IsFam g σ) {c : Str g.p} (hc : c ∈ σ) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) {x : Si (side M (h + 1))} (hx : nrS (HO {c} h) (2 * P.rh (h + 1) - 8) x) :
    agr (P.cn h {c} y w l) (P.cn h σ y w fun u => 0 + l u) x := by
  have := (rads H).1
  refine AdS.cn_agr2 H.G H.hh (fun z _ => ⟨rfl, fun μ => rfl⟩) (fun x' hx' => near_one hs H.hh hσ hc ?_) fun u _ _ => (zero_add _).symm
  exact nrS_mono (by omega) (nrS_tri hx (r' := 8) (by rw [MiP.dT_comm]; exact hx'))

/-- the energy of one component as a sum over the cubes. -/
def tC (P : RPar g) (h : ℕ) (y : Yy (side M h)) (w : Wd M) (c : Str g.p) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ :=
  (if q ∈ P.nrQ h c then P.eL h (P.cn h {c} y w η) q else 0) + if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∈ P.nrY h c then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0

theorem E0_sum (y : Yy (side M h)) (w : Wd M) (c : Str g.p) (η : Lb (side M h) → ℝ) : P.E0 h y w c η = ∑ q, tC P h y w c q η := by
  unfold RPar.E0 tC
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun q _ => rfl
    ext q; simp
  · refine Eq.symm ((EnG.sum_blocks (n := side M h) (fun q => if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∈ P.nrY h c then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0)).trans ?_)
    rw [← Finset.sum_subset (Finset.subset_univ (P.nrY h c)) fun y₁ _ hy₁ => by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg fun h' => hy₁ (by have := h'.2; rwa [AvP.bl_pt] at this)]]
    refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
    simp only [AvP.off_pt, AvP.bl_pt, hy₁, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem live_c (hs : Sep P h) (hh : h < g.N) {σ : Fam g} (hσ : IsFam g σ) {c : Str g.p} (hc : c ∈ σ) {u : Lb (side M h)} {r : ℕ} (hr : r ≤ 2 * P.rh (h + 1)) (hu : LivN h c r u) : cbL u ∉ HO σ h := fun h' =>
  hu.1 ((near_one hs hh hσ hc (nrS_mono hr hu.2)).2 h')

/-- **derivatives of the energy of one component at its live labels**: those of the energy of the family without shift. -/
theorem E0_der (H : Al P B g' K cR h) (hs : Sep P h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y)
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {c : Str g.p} (hc : c ∈ σ) :
    (∀ u, LivN h c (P.rh (h + 1) / 2) u → dv1 (P.E0 h y w c) u = P.grK h σ y w 0 u) ∧
      ∀ u u', LivN h c (P.rh (h + 1) / 2) u → LivN h c (P.rh (h + 1) / 2) u' → dv2 (P.E0 h y w c) u u' = P.fmK h σ y w 0 u u' := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hS0 : ∀ u : Lb (side M h), |(0 : Lb (side M h) → ℝ) u| ≤ K ^ 2 * P.pk (h + 1) := fun u => by rw [Pi.zero_apply, abs_zero]; exact Kp_nn
  obtain ⟨g1, g2, g3, g4⟩ := geo H hσ
  have hcσ : IsFam g ({c} : Fam g) := SbP.isFam_sub hσ (Finset.singleton_subset_iff.2 hc)
  obtain ⟨f1, f2, f3, f4⟩ := geo H hcσ
  have hzero : ∀ η : Lb (side M h) → ℝ, (fun u => (0 : ℝ) + η u) = η := fun η => funext fun u => zero_add _
  -- energies near the component
  have hEe : ∀ q, nrS (HO {c} h) (P.rh (h + 1)) q → ∀ η : Lb (side M h) → ℝ, P.eL h (P.cn h {c} y w η) q = P.eL h (P.cn h σ y w fun u => (0 : Lb (side M h) → ℝ) u + η u) q := fun q hq η =>
    eL_loc H (Y := P.cn h {c} y w η) (Y' := P.cn h σ y w fun u => (0 : Lb (side M h) → ℝ) u + η u) fun x hx => cn_one H hs hσ hc y w η (nrS_mono (by omega) (nrS_tri hq hx))
  have hKe : ∀ q, nrS (HO {c} h) (P.rh (h + 1)) q → ∀ η : Lb (side M h) → ℝ, kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) = kerX (n := side M h) y (P.cn h σ y w fun u => (0 : Lb (side M h) → ℝ) u + η u) (bl (n := side M h) q) := fun q hq η => by
    rw [kerX_fib (n := side M h) y (TyR.cn_snd _ y w _), kerX_fib (n := side M h) y (TyR.cn_snd σ y w _)]
    have a2 : ∑ t : Offs, (P.cn h {c} y w η).1 (pt (n := side M h) (bl (n := side M h) q) t) = ∑ t : Offs, (P.cn h σ y w fun u => (0 : Lb (side M h) → ℝ) u + η u).1 (pt (n := side M h) (bl (n := side M h) q) t) :=
      Finset.sum_congr rfl fun t _ => (cn_one H hs hσ hc y w η (nrS_mono (by omega) (nrS_tri hq (r' := 4) (AdS.dT_blk (h := h) (AvP.bl_pt (n := side M h) _ _))))).1
    rw [a2]
  have hkerC : ∀ q, C2 fun η : Lb (side M h) → ℝ => kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) := fun q => by
    have := ker_C2 (P := P) (h := h) ({c} : Fam g) y w (fun _ => 0) (bl (n := side M h) q)
    simpa only [hzero] using this
  have hEC : ∀ q ∈ P.nrQ h c, C2 fun η : Lb (side M h) → ℝ => P.eL h (P.cn h {c} y w η) q := fun q hq => by
    obtain ⟨-, -, hq2, x, hx, hd⟩ := Finset.mem_filter.1 hq
    have hxl : x ∉ HO σ h := fun h' => hx ((near_one hs H.hh hσ hc (nrS_mono (by omega) (nrS_tri hq2 (r' := P.rh (h + 1)) (by rw [MiP.dT_comm]; exact hd)))).2 h')
    obtain ⟨lam, F, R⟩ := href q ⟨x, hxl, by rw [MiP.dT_comm]; omega⟩
    have h1 := (eQ_der H hOK hS0 ⟨x, hxl, by rw [MiP.dT_comm]; omega⟩ R (q := q) (by rw [MiP.dT_self]; exact Nat.zero_le _)).1
    have h2 : C2 fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h σ y w fun u => (0 : Lb (side M h) → ℝ) u + η u) (bl (n := side M h) q) else 0 := by
      split_ifs
      · exact ker_C2 σ y w _ _
      · exact C2.const 0
    refine ((h1.sub h2).congr (Filter.Eventually.of_forall fun η => ?_)).1
    rw [hEe q hq2 η]; unfold eQ; ring
  have hC : ∀ q, C2 (tC P h y w c q) := fun q => by
    refine (C2.add (φ := fun η => if q ∈ P.nrQ h c then P.eL h (P.cn h {c} y w η) q else 0) (ψ := fun η => if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∈ P.nrY h c then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0) ?_ ?_).1
    · split_ifs with hq
      · exact hEC q hq
      · exact C2.const 0
    · split_ifs
      · exact hkerC q
      · exact C2.const 0
  have hfun : P.E0 h y w c = fun η => ∑ q, tC P h y w c q η := funext fun η => E0_sum y w c η
  obtain ⟨-, c1, c2⟩ := C2.sum (univ : Finset (Si (side M (h + 1)))) (φ := fun q => tC P h y w c q) fun q _ => hC q
  -- the cubes that do not read the label
  have hfar : ∀ u : Lb (side M h), ∀ q, q ∉ Bq P h u → dv1 (tC P h y w c q) u = 0 ∧ ∀ u', dv2 (tC P h y w c q) u u' = 0 := fun u q hq => by
    have hq1 : P.rh (h + 1) / 4 + 20 < dT q (cbL u) := by
      by_contra hc'; exact hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hc'⟩)
    have e := indep (φ := tC P h y w c q) u fun η η' hη => by
      have k1 := eL_eta H ({c} : Fam g) y w (fun _ => 0) (η := η) (η' := η') (q := q) fun u' hu' _ => hη u' fun e => by rw [e] at hu'; omega
      have k2 := ker_eta H ({c} : Fam g) y w (fun _ => 0) (η := η) (η' := η') (q := q) fun u' hu' _ => hη u' fun e => by rw [e] at hu'; omega
      rw [hzero, hzero] at k1 k2
      unfold tC; rw [k1, k2]
    exact ⟨e.1, e.2.1⟩
  -- the cubes near the label
  have hnear : ∀ u : Lb (side M h), LivN h c (P.rh (h + 1) / 2) u → ∀ q ∈ Bq P h u, dv1 (tC P h y w c q) u = dv1 (eQ P h σ y w 0 q) u ∧ ∀ u', dv2 (tC P h y w c q) u u' = dv2 (eQ P h σ y w 0 q) u u' := fun u hu q hq => by
    have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
    have hqn : nrS (HO {c} h) (P.rh (h + 1)) q := nrS_mono (by omega) (nrS_tri hu.2 hq1)
    have hqQ : q ∈ P.nrQ h c := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' => by
      have := f4 _ hu.1 q h'; rw [MiP.dT_comm] at this; omega, hqn, cbL u, hu.1, by omega⟩
    have e1 : tC P h y w c q = fun η => P.eL h (P.cn h {c} y w η) q + if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∈ P.nrY h c then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0 := funext fun η => by unfold tC; rw [if_pos hqQ]
    have e2 : eQ P h σ y w 0 q = fun η => P.eL h (P.cn h {c} y w η) q + if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0 := funext fun η => by
      unfold eQ; rw [hEe q hqn η, hKe q hqn η]
    have hk1 : C2 fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∈ P.nrY h c then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0 := by
      split_ifs
      · exact hkerC q
      · exact C2.const 0
    have hk2 : C2 fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0 := by
      split_ifs
      · exact hkerC q
      · exact C2.const 0
    obtain ⟨-, a1, a2⟩ := C2.add (hEC q hqQ) hk1
    obtain ⟨-, b1, b2⟩ := C2.add (hEC q hqQ) hk2
    by_cases hr : bl (n := side M h) q ∈ RR {c} h
    · have hqH : q ∈ HO {c} h := by
        rw [f1] at hr
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hr
        exact (f2 x q e).1 hx
      have hcst : ∀ η η' : Lb (side M h) → ℝ, kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) = kerX (n := side M h) y (P.cn h {c} y w η') (bl (n := side M h) q) := fun η η' => by
        rw [kerX_fib (n := side M h) y (TyR.cn_snd _ y w _), kerX_fib (n := side M h) y (TyR.cn_snd _ y w _)]
        have a2 : ∑ t : Offs, (P.cn h {c} y w η).1 (pt (n := side M h) (bl (n := side M h) q) t) = ∑ t : Offs, (P.cn h {c} y w η').1 (pt (n := side M h) (bl (n := side M h) q) t) := Finset.sum_congr rfl fun t _ => by
          have : pt (n := side M h) (bl (n := side M h) q) t ∈ HO {c} h := (f2 _ q (AvP.bl_pt (n := side M h) _ _)).2 hqH
          rw [TyR.cn_fst, TyR.cn_fst, if_pos this, if_pos this]
        rw [a2]
      have d1 := indep (φ := fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 ∧ bl (n := side M h) q ∈ P.nrY h c then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0) u fun η η' _ => by rw [hcst η η']
      have d2 := indep (φ := fun η : Lb (side M h) → ℝ => if off (n := side M h) q = 0 then kerX (n := side M h) y (P.cn h {c} y w η) (bl (n := side M h) q) else 0) u fun η η' _ => by rw [hcst η η']
      rw [e1, e2]
      exact ⟨by rw [a1, b1, d1.1, d2.1], fun u' => by rw [a2, b2, d1.2.1, d2.2.1]⟩
    · have e3 : tC P h y w c q = eQ P h σ y w 0 q := by
        rw [e1, e2]; funext η
        have hY : off (n := side M h) q = 0 → bl (n := side M h) q ∈ P.nrY h c := fun h0 => Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, fun _ => 0, by
          have : pt (n := side M h) (bl (n := side M h) q) (fun _ => 0) = q := by
            have h1 := AvP.pt_bl_off (n := side M h) q
            rwa [h0] at h1
          rw [this]; exact hqn⟩
        by_cases ho : off (n := side M h) q = 0
        · rw [if_pos ⟨ho, hY ho⟩, if_pos ho]
        · rw [if_neg fun h' => ho h'.1, if_neg ho]
      rw [e3]; exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨m1, m2, -⟩ := gr_fm H hσ hOK hS0 href
  refine ⟨fun u hu => ?_, fun u u' hu hu' => ?_⟩
  · have hul := live_c hs H.hh hσ hc (by omega) hu
    rw [m1 u hul, hfun, c1, ← Finset.sum_subset (Finset.subset_univ (Bq P h u)) fun q _ hq => (hfar u q hq).1]
    exact Finset.sum_congr rfl fun q hq => (hnear u hu q hq).1
  · have hul := live_c hs H.hh hσ hc (by omega) hu
    have hul' := live_c hs H.hh hσ hc (by omega) hu'
    rw [m2 u u' hul hul', hfun, c2, ← Finset.sum_subset (Finset.subset_univ (Bq P h u)) fun q _ hq => (hfar u q hq).2 u']
    exact Finset.sum_congr rfl fun q hq => (hnear u hu q hq).2 u'

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.dupNamespace false

/-! # Part 21: the constants -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd Kst Kch Bn DatP CmpP GSol)

attribute [local implicit_reducible] side

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the constants of the vacuum form and of the localisation. -/
structure Cv where
  cH : ℝ
  Cv : ℝ
  R : ℕ
  ε : ℝ
  CD : ℝ

/-- all facts that are used at one step. -/
structure Fl [LamR] (P : RPar g) (B : Cs) (V : Cv) (A : RBase) (K cR η : ℝ) (h : ℕ) : Prop where
  ok : A.OK
  hgM : A.gM = B.gM
  al : Al P B (9 / 10 * A.γ) K cR h
  g1 : G1P P h
  kp : 0 < K ^ 2 * P.pk (h + 1)
  h8 : 4 * (K ^ 2 * P.pk (h + 1)) ≤ B.ρ / P.p.ek h
  cH0 : 0 < V.cH
  cH1 : V.cH ≤ 1
  vac : Vac P B h cR V.cH (V.Cv * cR)
  eV0 : 0 ≤ V.Cv * cR
  eV2 : V.Cv * cR * (5 * ToP.Ssh (B.gM / 8)) ≤ V.cH / 2
  lf : LFl (V.cH / 2) (1 + C2k B * ToP.Ssh (B.gM / 8)) (B.gM / 8) V.R V.ε
  hR : 16 * V.R ≤ P.rh (h + 1)
  dl1 : DL P B h ≤ 1
  hε : C2k B * ToP.Ssh (B.gM / 8) * (th0 P B K h + 3 * Real.exp (-(B.gM / 64) * P.rh (h + 1))) ≤ V.ε
  dlt : DL P B h ≤ V.CD * Real.exp (-(B.gM / 40) * P.rh (h + 1))
  CD0 : 0 ≤ V.CD
  cR0 : 0 < cR
  η0 : 0 < η
  L1 : 1000 ≤ P.LL (h + 1)
  Lη : 1 / η ≤ P.LL (h + 1)
  sm : P.LL (h + 1) ^ 100 * Real.exp (-(P.LL (h + 1) / 4)) ≤ η
  rlo : K * P.LL (h + 1) ≤ P.rh (h + 1)
  rup : (P.rh (h + 1) : ℝ) ≤ 2 * K * P.LL (h + 1)
  eke : P.p.ek h = Real.exp (-P.LL (h + 1))
  O3 : (P.rh (h + 1) : ℝ) * (P.Omg K h + 4 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h)))) ≤ cR
  c7e : P.c₇ = K * cR
  KCd : B.Cd + 1 ≤ K
  K1000 : 1000 ≤ K
  sep : Sep P h

theorem exp_inv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : Real.exp (-a * t) ≤ 1 / (a * t) ∧ t * Real.exp (-a * t) ≤ 2 / a ^ 2 / t := by
  have h1 : 0 < a * t := by positivity
  have h2 : Real.exp (-a * t) = (Real.exp (a * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have h3 : a * t ≤ Real.exp (a * t) := by have := Real.add_one_le_exp (a * t); linarith
  have h4 : (a * t) ^ 2 / 2 ≤ Real.exp (a * t) := by have := Real.quadratic_le_exp_of_nonneg h1.le; nlinarith
  rw [h2]
  refine ⟨by rw [one_div]; exact inv_anti₀ h1 h3, ?_⟩
  have h5 : (Real.exp (a * t))⁻¹ ≤ ((a * t) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) h4
  calc t * (Real.exp (a * t))⁻¹ ≤ t * ((a * t) ^ 2 / 2)⁻¹ := mul_le_mul_of_nonneg_left h5 ht.le
    _ = _ := by field_simp

/-- the size of the exponentially small numbers. -/
theorem rho_le [LamR] {P : RPar g} {h : ℕ} {k : MinC} {gM Cd Cc c : ℝ} (hgM : 0 < gM) (hgM1 : gM ≤ 1) (hC : 0 ≤ Cc * (k.Cm * (9 * Cd * c))) (hs : P.rh (h + 1) ≤ 10 * P.s h + 70) :
    rhoC k gM Cd Cc c (Rcc P h) ≤ 10 * (Cc * (k.Cm * (9 * Cd * c))) * Real.exp (-(gM / 40) * P.rh (h + 1)) := by
  unfold rhoC
  have h1 : (P.rh (h + 1) : ℝ) / 20 - 9 / 2 ≤ Rcc P h := by
    have h2 : P.rh (h + 1) ≤ 20 * Rcc P h + 90 := by unfold Rcc; omega
    have : (P.rh (h + 1) : ℝ) ≤ 20 * Rcc P h + 90 := by exact_mod_cast h2
    linarith
  have h3 : Real.exp (-(gM / 2) * (Rcc P h : ℝ)) ≤ 10 * Real.exp (-(gM / 40) * P.rh (h + 1)) := by
    have h4 : Real.exp (9 / 4) ≤ 10 := by
      have h5 : Real.exp (9 / 4) = Real.exp (1 / 4) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      have h6 : Real.exp (1 / 4) ≤ 1.2841 := by
        have h7 := Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 5) (by norm_num)
        refine h7.trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [h5]
      refine (pow_le_pow_left₀ (Real.exp_pos _).le h6 9).trans (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  calc _ ≤ Cc * (k.Cm * (9 * Cd * c)) * (10 * Real.exp (-(gM / 40) * P.rh (h + 1))) := mul_le_mul_of_nonneg_left h3 hC
    _ = _ := by ring

/-- the class constants: everything that is chosen before the rate of the flow. -/
structure Cls [LamR] (δ Mc : ℝ) (B : Cs) (V : Cv) (m τ₁ ρv : ℝ) : Prop where
  hgM : 0 < B.gM
  hgM1 : B.gM ≤ 1
  hd : DatP δ Mc B.gM B.k B.Cd
  hcm : CmpP δ Mc B.gM B.k B.Cc B.c₁
  GS : ∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ K : GKer M N δ Mc, GSol K B.k h B.cs
  Cd1 : 1 ≤ B.Cd
  Cc1 : 1 ≤ B.Cc
  cs0 : 0 < B.cs
  cs1 : B.cs ≤ B.k.c₂
  m0 : 0 < m
  m1 : m ≤ 1
  m2 : m ≤ B.k.c₂
  m3 : m ≤ B.c₁
  m4 : m ≤ B.k.c₁
  m5 : m ≤ B.cs
  Cp1 : 1 ≤ B.Cp
  c2p : B.c₂' ≤ B.k.c₂
  hcL : CmpL δ Mc B.gM B.k B.Cp B.c₂'
  cf0 : 0 < B.cf
  cf2 : B.cf ≤ B.k.c₂
  CE1 : 1 ≤ B.CE
  hE : ∀ (M N l : ℕ) [NeZero M], 2 * B.k.M₁ ∣ M → l ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = B.k.c₀ → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - l) ≤ B.cf → Loc p B.gM B.cf l (fun q F => mE l p.x₀ F q) (B.CE * (1 / 5 : ℝ) ^ (N - l))
  cb0 : 0 < B.cb
  cb1 : B.Cp * B.cb ≤ B.c₂'
  cb2 : B.Cp * B.cb ≤ B.cf
  cb3 : B.cb ≤ 1
  ρ0 : 0 < B.ρ
  ρ1 : B.k.Cm * (9 * (B.Cd * B.cN + B.cb / (100 * B.k.Cm) + 2 * (12 * 3 ^ 9 * B.ρ))) ≤ B.cb
  cN0 : 0 < B.cN
  n1 : 9 * B.Cd * B.cN ≤ B.k.c₂
  n2 : B.Cc * (B.k.Cm * (9 * B.Cd * B.cN)) ≤ B.c₁
  n3 : 44 * (B.k.Cm * (9 * B.Cd * B.cN)) ≤ 1 / 20
  n4 : 2000 * B.cN ≤ 1
  τ0 : 0 < τ₁
  ρv0 : 0 < ρv
  v1 : 12 * 3 ^ 9 * ρv ≤ τ₁
  v2 : B.k.Cm * (2 * τ₁) ≤ B.cf
  v3 : 2 * τ₁ ≤ B.k.c₂
  v4 : 6000 * τ₁ ≤ 1
  cH0 : 0 < V.cH
  cH1 : V.cH ≤ 1
  vf : ∃ csV : ℝ, 0 < csV ∧ csV ≤ B.k.c₂ ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ : ℝ), p.StepOK δ Mc B.k csV h P₀ →
    ∃ H : Matrix (Lb (side M h)) (Lb (side M h)) ℝ, H.IsSymm ∧ (∀ y : Lb (side M h) → ℝ, V.cH * (∑ u, y u * y u) ≤ ∑ u, y u * ∑ u', H u u' * y u') ∧
      ∀ y : Lb (side M h) → ℂ, Filter.Tendsto (fun r : ℂ => (p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (fun u => r * y u) - p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ 0) / r ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds (1 / 2 * ∑ u, y u * ∑ u', (H u u' : ℂ) * y u'))
  Cve : V.Cv = cV B.gM B.CE ρv τ₁
  ε0 : 0 < V.ε
  lf : LFl (V.cH / 2) (1 + C2k B * ToP.Ssh (B.gM / 8)) (B.gM / 8) V.R V.ε
  CDe : V.CD = 2 * B.Cp + (B.Cp * 100 / B.cb + 10) * (10 * (B.Cc * (B.k.Cm * (9 * B.Cd * B.cN))))

/-- **the class constants exist.** -/
theorem cls [LamR] (δ Mc gM : ℝ) (k : MinC) (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (F1 : MinF1 δ Mc gM k) (F3 : MinF3 δ Mc gM k) (hol : MinHol δ Mc k) :
    ∃ (B : Cs) (V : Cv) (m τ₁ ρv : ℝ), B.k = k ∧ B.gM = gM ∧ Cls δ Mc B V m τ₁ ρv := by
  obtain ⟨Cd, hCd, hd⟩ := CoP.dat_bd hδ hMc hg hg1 k
  obtain ⟨Cc, c₁, hCc, hc₁, -, hcm⟩ := AdS.cmpP hδ hMc hg hg1 F1
  obtain ⟨cs, hcs, hcs', hGS⟩ := gaugeSol δ Mc gM k hδ hMc hg hg1 F1
  obtain ⟨Cp, c₂', hCp, hc2, hc2', hcL⟩ := cmpL hδ hMc hg hg1 F1
  obtain ⟨CE, cf, hCE, hcf, hcf', hE⟩ := engLoc δ Mc gM k hδ hMc hg hg1 F1
  obtain ⟨cH, CH, ν₀, csV, v1, v2, v3, v4, v5, v6, hV⟩ := vacForm δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  have hCm := k.Cm_le
  have hk0 := k.c₀_pos; have hk1 := k.c₁_pos; have hk2 := k.c₂_pos
  have hc21 : k.c₂ ≤ 1 := k.c₂_le.trans k.c₀_le
  set cb : ℝ := min c₂' cf / Cp with hcb
  have hcb0 : 0 < cb := div_pos (lt_min hc2 hcf) (by linarith)
  have hcbC : Cp * cb = min c₂' cf := by rw [hcb]; field_simp
  have hcb1 : Cp * cb ≤ c₂' := hcbC.le.trans (min_le_left _ _)
  have hcb2 : Cp * cb ≤ cf := hcbC.le.trans (min_le_right _ _)
  have hcb3 : cb ≤ 1 := by have : cb ≤ Cp * cb := le_mul_of_one_le_left hcb0.le hCp
                           linarith
  set ρ : ℝ := cb / (100 * k.Cm) / (2 * (12 * 3 ^ 9)) with hρ
  have hρ0 : 0 < ρ := by positivity
  set cN : ℝ := min (cb / (100 * k.Cm) / Cd) (min (k.c₂ / (9 * Cd)) (min (c₁ / (Cc * (k.Cm * (9 * Cd)))) (min (1 / (20 * 44 * (k.Cm * (9 * Cd)))) (1 / 2000)))) with hcN
  have hcN0 : 0 < cN := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num))))
  have q1 : Cd * cN ≤ cb / (100 * k.Cm) := by
    have := min_le_left (cb / (100 * k.Cm) / Cd) (min (k.c₂ / (9 * Cd)) (min (c₁ / (Cc * (k.Cm * (9 * Cd)))) (min (1 / (20 * 44 * (k.Cm * (9 * Cd)))) (1 / 2000))))
    rw [← hcN, le_div_iff₀ (by positivity)] at this; linarith
  have q2 := min_le_right (cb / (100 * k.Cm) / Cd) (min (k.c₂ / (9 * Cd)) (min (c₁ / (Cc * (k.Cm * (9 * Cd)))) (min (1 / (20 * 44 * (k.Cm * (9 * Cd)))) (1 / 2000))))
  rw [← hcN] at q2
  have q3 : 9 * Cd * cN ≤ k.c₂ := by
    have := q2.trans (min_le_left _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have q4 := q2.trans (min_le_right _ _)
  have q5 : Cc * (k.Cm * (9 * Cd * cN)) ≤ c₁ := by
    have := q4.trans (min_le_left _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have q6 := q4.trans (min_le_right _ _)
  have q7 : 44 * (k.Cm * (9 * Cd * cN)) ≤ 1 / 20 := by
    have := q6.trans (min_le_left _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have q8 : 2000 * cN ≤ 1 := by have := q6.trans (min_le_right _ _); linarith
  set τ₁ : ℝ := min (cf / (2 * k.Cm)) (min (k.c₂ / 2) (1 / 6000)) with hτ
  have hτ0 : 0 < τ₁ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have t1 : k.Cm * (2 * τ₁) ≤ cf := by
    have := min_le_left (cf / (2 * k.Cm)) (min (k.c₂ / 2) (1 / 6000)); rw [← hτ, le_div_iff₀ (by positivity)] at this; linarith
  have t2 := min_le_right (cf / (2 * k.Cm)) (min (k.c₂ / 2) (1 / 6000))
  rw [← hτ] at t2
  have t3 : 2 * τ₁ ≤ k.c₂ := by have := t2.trans (min_le_left _ _); linarith
  have t4 : 6000 * τ₁ ≤ 1 := by have := t2.trans (min_le_right _ _); linarith
  set m := min 1 (min k.c₂ (min c₁ (min k.c₁ cs))) with hm
  have hm0 : 0 < m := lt_min one_pos (lt_min k.c₂_pos (lt_min hc₁ (lt_min k.c₁_pos hcs)))
  have r2 : m ≤ min k.c₂ (min c₁ (min k.c₁ cs)) := min_le_right _ _
  have r3 : m ≤ min c₁ (min k.c₁ cs) := r2.trans (min_le_right _ _)
  have r4 : m ≤ min k.c₁ cs := r3.trans (min_le_right _ _)
  let B : Cs := ⟨k, gM, cs, Cd, Cc, c₁, Cp, c₂', CE, cf, cb, ρ, cN⟩
  have hC2 : 0 ≤ C2k B := by show 0 ≤ cD2 CE ρ; unfold cD2; positivity
  have hS := ToP.Ssh_nonneg (gM / 8)
  obtain ⟨R, ε, hε, hLF⟩ := locFloor (cH / 2) (1 + C2k B * ToP.Ssh (gM / 8)) (gM / 8) 5 (by linarith) (by positivity) (by positivity)
  let V : Cv := ⟨cH, cV gM CE (τ₁ / (12 * 3 ^ 9)) τ₁, R, ε, 2 * Cp + (Cp * 100 / cb + 10) * (10 * (Cc * (k.Cm * (9 * Cd * cN))))⟩
  refine ⟨B, V, m, τ₁, τ₁ / (12 * 3 ^ 9), rfl, rfl, ⟨hg, hg1, hd, hcm, fun M N h _ hh K => hGS M N h hh K, hCd, hCc, hcs, hcs', hm0, min_le_left _ _, r2.trans (min_le_left _ _), r3.trans (min_le_left _ _), r4.trans (min_le_left _ _), r4.trans (min_le_right _ _),
    hCp, hc2', hcL, hcf, hcf', hCE, fun M N l _ h1 h2 p h3 h4 h5 h6 h7 => hE cf hcf le_rfl M N l h1 h2 p h3 h4 h5 h6 h7, hcb0, hcb1, hcb2, hcb3, hρ0, ?_, hcN0, q3, q5, q7, q8, hτ0, by positivity, le_of_eq (by field_simp), t1, t3, t4, v1, v2,
    ⟨csV, v5, v6, fun M N h _ hh p P₀ hp => ?_⟩, rfl, hε, hLF, rfl⟩⟩
  · show k.Cm * (9 * (Cd * cN + cb / (100 * k.Cm) + 2 * (12 * 3 ^ 9 * ρ))) ≤ cb
    have e1 : 2 * (12 * 3 ^ 9 * ρ) = cb / (100 * k.Cm) := by rw [hρ]; field_simp
    rw [e1]
    calc _ ≤ k.Cm * (9 * (cb / (100 * k.Cm) + cb / (100 * k.Cm) + cb / (100 * k.Cm))) := by gcongr
      _ = 27 / 100 * cb := by field_simp; ring
      _ ≤ cb := by linarith
  · obtain ⟨H, w1, w2, w3, w4, w5⟩ := hV M N h hh p P₀ hp
    exact ⟨H, w1, w2, w5⟩

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.dupNamespace false

/-! # Part 22: good parameters give all facts of a step -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd Kst Kch Bn DatP CmpP GSol)

attribute [local implicit_reducible] side

theorem G1_good [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} (hK : 1 ≤ K) (hP : P.Good A K cR 1) {h : ℕ} (hh : h < g.N) : G1P P h := fun c q hq x hx z hz => TyR.geo1d hK hP hh hq hx hz

set_option maxHeartbeats 3200000 in
/-- **good parameters give all facts of a step.** -/
theorem fls [LamR] {δ Mc : ℝ} {B : Cs} {V : Cv} {m τ₁ ρv : ℝ} (C : Cls δ Mc B V m τ₁ ρv) (A : RBase) (hA : A.OK) (e1 : A.δ = δ) (e2 : A.Mc = Mc) (e3 : A.gM = B.gM) (e4 : A.k = B.k) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ cR₀ : ℝ, 0 < cR₀ ∧ ∀ cR : ℝ, 0 < cR → cR ≤ cR₀ → ∀ ηm : ℝ, 0 < ηm → ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ ηm ∧
      ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η₀ → ∀ h, h < g.N → Fl P B V A K cR η₀ h := by
  subst e1 e2
  obtain ⟨csV, w1, w2, wV⟩ := C.vf
  have hCm := B.k.Cm_le
  have hgM := C.hgM
  have hgM1 := C.hgM1
  have hCd := C.Cd1; have hCc := C.Cc1
  have hρ := C.ρ0
  have hS := ToP.Ssh_nonneg (B.gM / 8)
  have hC2 : 0 ≤ C2k B := by have := C.CE1; unfold C2k cD2; positivity
  have hCv : 0 ≤ V.Cv := by rw [C.Cve]; have := C.CE1; have := C.ρv0; have := C.τ0; unfold cV; positivity
  set X := B.k.Cm * B.Cd * B.Cc with hX
  have hX0 : 0 < X := by positivity
  have hgi : 0 < 80 / B.gM := by positivity
  have hR0 : (0 : ℝ) ≤ V.R := Nat.cast_nonneg _
  refine ⟨1000 + 80 / B.gM + B.k.Cm + B.Cd + 16 * V.R, by linarith, fun K hK => ?_⟩
  have hK1000 : 1000 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  set cR₀ : ℝ := min (m / (10 ^ 5 * (K * X))) (min B.cN (min (1 / 70000) (min B.k.c₂ (min (τ₁ / 8400) (V.cH / (2 * (V.Cv * (5 * ToP.Ssh (B.gM / 8)) + 1))))))) with hcR₀
  have hm0 := C.m0; have hcN := C.cN0; have hk2 := B.k.c₂_pos; have hτ := C.τ0; have hcH := C.cH0
  have hcR₀0 : 0 < cR₀ := lt_min (by positivity) (lt_min hcN (lt_min (by norm_num) (lt_min hk2 (lt_min (by positivity) (by positivity)))))
  refine ⟨cR₀, hcR₀0, fun cR h0 h1 ηm hηm => ?_⟩
  have p1 : 10 ^ 5 * (K * X) * cR ≤ m := by
    have := h1.trans (min_le_left _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have p2 := h1.trans (min_le_right _ _)
  have p3 : cR ≤ B.cN := p2.trans (min_le_left _ _)
  have p4 := p2.trans (min_le_right _ _)
  have p5 : 70000 * cR ≤ 1 := by have := p4.trans (min_le_left _ _); linarith
  have p6 := p4.trans (min_le_right _ _)
  have p7 : cR ≤ B.k.c₂ := p6.trans (min_le_left _ _)
  have p8 := p6.trans (min_le_right _ _)
  have p9 : 8400 * cR ≤ τ₁ := by have := p8.trans (min_le_left _ _); linarith
  have p10 : V.Cv * cR * (5 * ToP.Ssh (B.gM / 8)) ≤ V.cH / 2 := by
    have := p8.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [mul_nonneg hCv hS]
  -- the small number
  set Y : ℝ := B.Cc * (B.k.Cm * (9 * B.Cd * B.cN)) with hY
  have hY0 : 0 < Y := by positivity
  have hCD0 : 0 ≤ V.CD := by rw [C.CDe]; have := C.Cp1; have := C.cb0; positivity
  set sm : ℝ := min 1 (min B.ρ (min (B.cb / (100 * B.k.Cm)) (min csV (min B.cf (min (V.ε / (C2k B * ToP.Ssh (B.gM / 8) + 1)) cR))))) with hsm
  have hcb0 := C.cb0; have hcf0 := C.cf0; have hε0 := C.ε0
  have hsm0 : 0 < sm := lt_min one_pos (lt_min hρ (lt_min (by positivity) (lt_min w1 (lt_min hcf0 (lt_min (by positivity) h0)))))
  have s1 : sm ≤ 1 := min_le_left _ _
  have s2' := min_le_right 1 (min B.ρ (min (B.cb / (100 * B.k.Cm)) (min csV (min B.cf (min (V.ε / (C2k B * ToP.Ssh (B.gM / 8) + 1)) cR)))))
  rw [← hsm] at s2'
  have s2 : sm ≤ B.ρ := s2'.trans (min_le_left _ _)
  have s3' := s2'.trans (min_le_right _ _)
  have s3 : sm ≤ B.cb / (100 * B.k.Cm) := s3'.trans (min_le_left _ _)
  have s4' := s3'.trans (min_le_right _ _)
  have s4 : sm ≤ csV := s4'.trans (min_le_left _ _)
  have s5' := s4'.trans (min_le_right _ _)
  have s5 : sm ≤ B.cf := s5'.trans (min_le_left _ _)
  have s6 : (C2k B * ToP.Ssh (B.gM / 8)) * sm ≤ V.ε := by
    have h3 := (s5'.trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    have : 0 ≤ C2k B * ToP.Ssh (B.gM / 8) := by positivity
    nlinarith
  have s7 : sm ≤ cR := (s5'.trans (min_le_right _ _)).trans (min_le_right _ _)
  set Qt : ℝ := 600 * K ^ 2 + 9 * K ^ 8 + 159 * K ^ 3 + 4000 * (B.Cc * (B.k.Cm * (9 * B.Cd * cR))) * (3200 / B.gM ^ 2) + 6000 * (400 * Y / B.gM) + V.CD * (40 / B.gM) + 4 * K ^ 2 / B.ρ + 192 / B.gM + 1 with hQt
  have hQ0 : 0 < Qt := by positivity
  set η₀ : ℝ := min ηm (min (cR / (10 ^ 7 * (K ^ 10 * X))) (sm / Qt)) with hη₀
  have hη0 : 0 < η₀ := lt_min hηm (lt_min (by positivity) (by positivity))
  have b1 : 10 ^ 7 * (K ^ 10 * X) * η₀ ≤ cR := by
    have := (min_le_right ηm (min (cR / (10 ^ 7 * (K ^ 10 * X))) (sm / Qt))).trans (min_le_left _ _)
    rw [← hη₀, le_div_iff₀ (by positivity)] at this; linarith
  have b2 : Qt * η₀ ≤ sm := by
    have := (min_le_right ηm (min (cR / (10 ^ 7 * (K ^ 10 * X))) (sm / Qt))).trans (min_le_right _ _)
    rw [← hη₀, le_div_iff₀ hQ0] at this; linarith
  -- the parts of the sum
  have t1 : 0 ≤ 600 * K ^ 2 := by positivity
  have t2 : 0 ≤ 9 * K ^ 8 + 159 * K ^ 3 := by positivity
  have t3 : 0 ≤ 4000 * (B.Cc * (B.k.Cm * (9 * B.Cd * cR))) * (3200 / B.gM ^ 2) := by positivity
  have t4 : 0 ≤ 6000 * (400 * Y / B.gM) := by positivity
  have t5 : 0 ≤ V.CD * (40 / B.gM) := by positivity
  have t6 : 0 ≤ 4 * K ^ 2 / B.ρ := by positivity
  have t7 : 0 ≤ 192 / B.gM := by positivity
  have part : ∀ q : ℝ, q ≤ Qt → q * η₀ ≤ sm := fun q hq => (mul_le_mul_of_nonneg_right hq hη0.le).trans b2
  have hη1 : η₀ ≤ sm := by have := part 1 (by rw [hQt]; linarith); linarith
  refine ⟨η₀, hη0, min_le_left _ _, fun M κ _ g P hP h hh => ?_⟩
  -- the facts of the proof of `AdmStep`
  have hKst : Kst A B.Cd B.Cc B.c₁ B.cs m := ⟨hA, by rw [e3, e4]; exact C.hd, by rw [e3, e4]; exact C.hcm, by rw [e4]; exact C.GS, hCd, hCc, C.cs0, by rw [e4]; exact C.cs1, hm0, C.m1, by rw [e4]; exact C.m2, C.m3, by rw [e4]; exact C.m4, C.m5⟩
  have hKch : Kch A B.Cd B.Cc m K cR η₀ := ⟨hK1000, by
      rw [e3]
      have h2 : 80 / B.gM ≤ K := by linarith
      rwa [div_le_iff₀ hgM, mul_comm] at h2, by rw [e4]; linarith, by linarith, h0, by rw [e4]; exact p1, hη0, by rw [e4]; exact b1⟩
  obtain ⟨nm, -, -⟩ := AdS.nums hKst hKch hP hh
  obtain ⟨G, hbig, hBn, hc7⟩ := AdS.gd_of hKst hKch hP (by omega)
  have b := hBn h hh
  rw [e3, e4] at nm G
  have C₀ := nm.C
  have hP1 : P.Good A K cR 1 := TyR.Good_mono hη0 (hη1.trans s1) hP
  have eek : P.p.eh (h + 1) = P.p.ek h := rfl
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h hP.e_pos
  have hpk1 := b.p1
  have hkp : 0 < K ^ 2 * P.pk (h + 1) := by positivity
  have hEp : P.p.ek h * (K ^ 2 * P.pk (h + 1)) ≤ K ^ 2 * η₀ := by
    have h2 := mul_le_mul_of_nonneg_left b.Ep (sq_nonneg K); rw [eek] at h2; linarith
  -- the side
  set t : ℝ := ((P.rh (h + 1) : ℕ) : ℝ) with ht
  have hLη : 1 / η₀ ≤ P.LL (h + 1) := hP.L_large (h + 1) hh
  have hLt : P.LL (h + 1) ≤ t := by
    have := b.rlo; have := b.L1
    have h3 : P.LL (h + 1) ≤ K * P.LL (h + 1) := le_mul_of_one_le_left (by linarith) hK1
    linarith
  have ht0 : 0 < t := by have := b.L1; linarith
  have hti : 1 / t ≤ η₀ := by
    rw [div_le_iff₀ ht0]
    have h2 := hLη.trans hLt
    rw [div_le_iff₀ hη0] at h2; linarith
  have x40 := exp_inv (a := B.gM / 40) (t := t) (by positivity) ht0
  have x64 := exp_inv (a := B.gM / 64) (t := t) (by positivity) ht0
  have x40a : Real.exp (-(B.gM / 40) * t) ≤ 40 / B.gM * η₀ := by
    refine x40.1.trans ?_
    calc 1 / (B.gM / 40 * t) = 40 / B.gM * (1 / t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hti (by positivity)
  have x40b : t * Real.exp (-(B.gM / 40) * t) ≤ 3200 / B.gM ^ 2 * η₀ := by
    refine x40.2.trans ?_
    calc 2 / (B.gM / 40) ^ 2 / t = 3200 / B.gM ^ 2 * (1 / t) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hti (by positivity)
  have x64a : 3 * Real.exp (-(B.gM / 64) * t) ≤ 192 / B.gM * η₀ := by
    have h2 : Real.exp (-(B.gM / 64) * t) ≤ 64 / B.gM * η₀ := by
      refine x64.1.trans ?_
      calc 1 / (B.gM / 64 * t) = 64 / B.gM * (1 / t) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hti (by positivity)
    calc _ ≤ 3 * (64 / B.gM * η₀) := by linarith
      _ = _ := by ring
  have hs3 := G.s3 h hh
  have rN := rho_le (P := P) (h := h) (k := B.k) (gM := B.gM) (Cd := B.Cd) (Cc := B.Cc) (c := B.cN) hgM hgM1 hY0.le hs3
  have rR := rho_le (P := P) (h := h) (k := B.k) (gM := B.gM) (Cd := B.Cd) (Cc := B.Cc) (c := cR) hgM hgM1 (by positivity) hs3
  rw [← ht] at rN rR
  have rN' : 6000 * rhoC B.k B.gM B.Cd B.Cc B.cN (Rcc P h) ≤ sm := by
    refine le_trans ?_ (part (6000 * (400 * Y / B.gM)) (by rw [hQt]; linarith))
    calc _ ≤ 6000 * (10 * Y * (40 / B.gM * η₀)) := by
          refine mul_le_mul_of_nonneg_left (rN.trans (mul_le_mul_of_nonneg_left x40a (by positivity))) (by norm_num)
      _ = _ := by ring
  have rN0 : 0 ≤ rhoC B.k B.gM B.Cd B.Cc B.cN (Rcc P h) := by unfold rhoC; positivity
  -- the vacuum value
  have hxh0 : P.p.x₀ * 5 ^ g.N ≤ η₀ := hP.x_le
  have hxh : ∀ i, P.p.x₀ * 5 ^ (g.N - i) ≤ η₀ := fun i => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (Nat.sub_le _ _)) hP.x_pos.le).trans hxh0
  have hηcR : η₀ ≤ cR := by
    have h3 : 1 ≤ K ^ 10 := one_le_pow₀ hK1
    have h4 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCm hCd) hCc
    have h5 := one_le_mul_of_one_le_of_one_le h3 h4
    have h6 := mul_le_mul_of_nonneg_right h5 hη0.le
    rw [one_mul] at h6
    have h7 : 0 ≤ K ^ 10 * X * η₀ := hη0.le.trans h6
    calc η₀ ≤ K ^ 10 * X * η₀ := h6
      _ ≤ 10 ^ 7 * (K ^ 10 * X * η₀) := by linarith
      _ = 10 ^ 7 * (K ^ 10 * X) * η₀ := by ring
      _ ≤ cR := b1
  have hxcR : ∀ i, P.p.x₀ * 5 ^ (g.N - i) ≤ cR := fun i => (hxh i).trans hηcR
  have CN : Cm8 P.p B.k B.gM B.cs B.Cd B.Cc B.c₁ (9 / 10 * A.γ) h (P.s h) (Rcc P h) B.cN :=
    { B := C₀.B, hd := C₀.hd, hCd := C₀.hCd, hcm := C₀.hcm, hCc := C₀.hCc, hg' := C₀.hg', hg2 := C₀.hg2, hg3 := C₀.hg3, ht := C₀.ht, hn := C₀.hn, hc := hcN, hc' := C.n1, hc1 := C.n2, hxc := (hxcR h).trans p3, hR := C₀.hR
      hE := by
        refine (Real.exp_le_exp.2 C.n3).trans ?_
        have h7 := Real.exp_bound' (x := 1 / 20) (by norm_num) (by norm_num) (n := 3) (by norm_num)
        refine h7.trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      hc2 := C.n4
      hρ := rN'.trans s1 }
  have hBa : Ba P.p B.k B.gM (h + 1) := ⟨C₀.B.hδ, C₀.B.hMc, hgM, hgM1, C₀.B.F1, C₀.B.hol, C₀.B.hc₀, C₀.B.div, hh, C₀.B.hx, (hxcR _).trans p7⟩
  have hτρ : 100 * rhoC B.k B.gM B.Cd B.Cc B.cN (Rcc P h) ≤ B.cb / (100 * B.k.Cm) := by linarith
  have hcb1 : B.cb / (100 * B.k.Cm) ≤ B.cb := div_le_self hcb0.le (by linarith)
  have hγM := hA.γ_le; have hγ0 := hA.γ_pos
  rw [e3] at hγM
  have h64 : 9 / 10 * A.γ ≤ B.gM / 64 := by linarith
  have hside := (hP.side_le (h + 1) hh).2
  have hrb := G.big h hh
  have hQ : N7 P.p B.k B.gM B.Cd B.Cc B.cN B.ρ (9 / 10 * A.γ) (B.gM / 2) B.cf B.cb B.Cp B.c₂' h (Rcc P h) (P.rh (h + 1) / 4) :=
    { B := hBa, hcf := C.cf2, hCp := C.Cp1, hc₂ := C.c2p, hcm := by rw [hP.hδ, hP.hMc]; exact C.hcL, cb0 := hcb0
      h1 := by
        refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by linarith)) C.ρ1
        unfold tau6; linarith
      h2 := C.cb1, h3 := C.cb2
      h4 := (hxh _).trans (hη1.trans (s3.trans hcb1))
      h5 := hτρ.trans hcb1
      rho := hρ, rate := by linarith, gL1 := by linarith, s1 := by omega, sn := by omega }
  have htau : B.ρ ≤ tau6 B.k B.gM B.Cd B.Cc B.cN B.ρ (Rcc P h) := by
    unfold tau6
    have h2 : 0 ≤ B.Cd * B.cN := by positivity
    have h3 : 2 * (12 * 3 ^ 9 * B.ρ) = 472392 * B.ρ := by ring
    rw [h3]; linarith
  have hO : t * (P.Omg K h + 4 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h)))) ≤ sm := by
    have h2 : t * P.Omg K h ≤ 9 * K ^ 8 * η₀ := by
      have h3 : P.Omg K h ≤ K ^ 6 * (9 / 4 * (t * P.p.eh (h + 1) * P.pk (h + 1))) := by
        have h4 := mul_le_mul_of_nonneg_left b.om (by positivity : 0 ≤ K ^ 6)
        unfold RPar.Omg; linarith
      have h5 := mul_le_mul_of_nonneg_left h3 ht0.le
      have h6 := mul_le_mul_of_nonneg_left b.rom (by positivity : 0 ≤ K ^ 6 * (9 / 4))
      calc _ ≤ _ := h5
        _ = K ^ 6 * (9 / 4) * (t * (t * P.p.eh (h + 1) * P.pk (h + 1))) := by ring
        _ ≤ K ^ 6 * (9 / 4) * (4 * K ^ 2 * η₀) := h6
        _ = _ := by ring
    have h7 : t * (4 * (11 / 10 * (6 * (P.p.ek h * TT0 P K h)))) ≤ 159 * K ^ 3 * η₀ := by
      have h8 := mul_le_mul_of_nonneg_left b.rEp (by positivity : 0 ≤ 792 / 10 * K ^ 2)
      rw [eek] at h8
      have h9 : 0 ≤ K ^ 3 * η₀ := by positivity
      unfold TT0
      calc _ = 792 / 10 * K ^ 2 * (t * (P.p.ek h * P.pk (h + 1))) := by ring
        _ ≤ 792 / 10 * K ^ 2 * (2 * K * η₀) := h8
        _ = 1584 / 10 * (K ^ 3 * η₀) := by ring
        _ ≤ 159 * (K ^ 3 * η₀) := by linarith
        _ = _ := by ring
    have h9 : t * (4 * (100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h))) ≤ 4000 * (B.Cc * (B.k.Cm * (9 * B.Cd * cR))) * (3200 / B.gM ^ 2) * η₀ := by
      calc _ ≤ t * (4 * (100 * (10 * (B.Cc * (B.k.Cm * (9 * B.Cd * cR))) * Real.exp (-(B.gM / 40) * t)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rR (by norm_num)) (by norm_num)) ht0.le
        _ = 4000 * (B.Cc * (B.k.Cm * (9 * B.Cd * cR))) * (t * Real.exp (-(B.gM / 40) * t)) := by ring
        _ ≤ 4000 * (B.Cc * (B.k.Cm * (9 * B.Cd * cR))) * (3200 / B.gM ^ 2 * η₀) := mul_le_mul_of_nonneg_left x40b (by positivity)
        _ = _ := by ring
    refine le_trans ?_ (part (9 * K ^ 8 + 159 * K ^ 3 + 4000 * (B.Cc * (B.k.Cm * (9 * B.Cd * cR))) * (3200 / B.gM ^ 2)) (by rw [hQt]; linarith))
    linarith
  have h8' : 4 * (K ^ 2 * P.pk (h + 1)) ≤ B.ρ / P.p.ek h := by
    rw [le_div_iff₀ hek]
    have := part (4 * K ^ 2) (by rw [hQt]; linarith)
    linarith
  have hAl : Al P B (9 / 10 * A.γ) K cR h :=
    { G := G, hh := hh, K1 := hK1, C := CN, C₀ := C₀, cRN := p3, big := hbig, C' := nm.C', Q := hQ
      τ1 := by
        have h2 := C.ρ1
        have h3 : 9 * tau6 B.k B.gM B.Cd B.Cc B.cN B.ρ (Rcc P h) ≤ B.cb := (le_mul_of_one_le_left (by have := hρ.le.trans htau; linarith) hCm).trans hQ.h1
        linarith [C.cb3, hρ.le.trans htau]
      CE0 := by linarith [C.CE1]
      hE := C.hE M g.N (h + 1) (by rw [← e4]; exact hP.div) hh P.p hP.hδ hP.hMc (by rw [← e4]; exact hP.hc₀) hP.x_pos.le ((hxh _).trans (hη1.trans s5))
      F3 := by rw [hP.hδ, hP.hMc, ← e3, ← e4]; exact hA.F3
      OK := ⟨rfl, rfl, C₀.B.hc₀, hP.e_pos, hP.x_pos.le, (hxcR h).trans p7, C₀.B.div, TyR.sharp_win hP1 h (by rw [hP.P1_eq]; exact hkp)⟩
      T0 := by unfold TT0; linarith
      T1 := by
        have := part (600 * K ^ 2) (by rw [hQt]; linarith)
        unfold TT0; linarith
      T2 := by unfold TT0; linarith
      O0 := by
        have h2 : 0 ≤ K ^ 6 * ((P.rh h : ℝ) * P.p.eh h * P.pk h) := mul_nonneg (by positivity) b.om0
        unfold RPar.Omg; linarith
      O1 := hO.trans s1
      O2 := hO.trans (s2.trans htau) }
  have hDLe : DL P B h ≤ V.CD * Real.exp (-(B.gM / 40) * t) := by
    unfold DL del
    rw [C.CDe]
    have h2 : Real.exp (-(B.gM / 4) * ((P.rh (h + 1) / 4 / 2 : ℕ) : ℝ)) ≤ 2 * Real.exp (-(B.gM / 40) * t) := by
      have h3 : t / 8 - 1 ≤ ((P.rh (h + 1) / 4 / 2 : ℕ) : ℝ) := by
        have h4 : P.rh (h + 1) ≤ 8 * (P.rh (h + 1) / 4 / 2) + 8 := by omega
        have : t ≤ 8 * ((P.rh (h + 1) / 4 / 2 : ℕ) : ℝ) + 8 := by rw [ht]; exact_mod_cast h4
        linarith
      have h5 : Real.exp (B.gM / 4) ≤ 2 := exp_half (by linarith)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have k1 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ B.gM / 4)
      have k2 := mul_nonneg hgM.le ht0.le
      linarith
    have h6 := C.Cp1
    have h7 : 0 ≤ B.Cp * 100 / B.cb + 10 := by positivity
    have h8 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ B.Cp)
    have h9 := mul_le_mul_of_nonneg_left rN h7
    calc _ = B.Cp * Real.exp (-(B.gM / 4) * ((P.rh (h + 1) / 4 / 2 : ℕ) : ℝ)) + (B.Cp * 100 / B.cb + 10) * rhoC B.k B.gM B.Cd B.Cc B.cN (Rcc P h) := by ring
      _ ≤ _ := add_le_add h8 h9
      _ = _ := by ring
  have hDL40 : DL P B h ≤ V.CD * (40 / B.gM) * η₀ := hDLe.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left x40a hCD0)
  exact
    { ok := hA, hgM := e3, al := hAl, g1 := G1_good hK1 hP1 hh, kp := hkp, h8 := h8', cH0 := hcH, cH1 := C.cH1
      vac := by
        obtain ⟨Hm, k1, k2, k3⟩ := wV M g.N h hh P.p (P.P1 h) (by
          rw [← hP.hδ, ← hP.hMc]
          exact ⟨rfl, rfl, C₀.B.hc₀, hP.e_pos, hP.x_pos.le, (hxh h).trans (hη1.trans s4), C₀.B.div, TyR.sharp_win hP1 h (by rw [hP.P1_eq]; exact hkp)⟩)
        refine ⟨Hm, k2, fun F hF => ?_⟩
        obtain ⟨a, a1, a2, a3⟩ := vac_cmp hBa hh hP.e_pos hAl.F3 (hxcR h) C.cf2 hAl.CE0 hAl.hE hAl.OK C.ρv0 h0 hτ p5 p7 p9 C.v1 C.v2 C.v3 C.v4 (by linarith) (hF.cr fun i => i.elim) hF.bd k1 k3
        exact ⟨a / P.p.ek h, by positivity, a2, fun u u' => by rw [C.Cve]; exact a3 u u'⟩
      eV0 := by positivity, eV2 := p10, lf := C.lf
      hR := by
        have h2 : (16 * V.R : ℝ) ≤ t := by
          have h3 : (16 * V.R : ℝ) ≤ K := by linarith
          have h4 := b.rlo; have h5 := b.L1
          have h6 : K ≤ K * P.LL (h + 1) := le_mul_of_one_le_right hK0.le (by linarith)
          exact h3.trans (h6.trans h4)
        have h7 : ((16 * V.R : ℕ) : ℝ) ≤ ((P.rh (h + 1) : ℕ) : ℝ) := by push_cast; exact h2
        exact Nat.cast_le.1 h7
      dl1 := hDL40.trans ((part (V.CD * (40 / B.gM)) (by rw [hQt]; linarith)).trans s1)
      hε := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) s6
        have h2 : 4 * (K ^ 2 * P.pk (h + 1)) * P.p.ek h / B.ρ ≤ 4 * K ^ 2 / B.ρ * η₀ := by
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hρ.le
          linarith
        have h3 := part (4 * K ^ 2 / B.ρ + V.CD * (40 / B.gM) + 192 / B.gM) (by rw [hQt]; linarith)
        unfold th0
        rw [← ht]
        linarith
      dlt := hDLe, CD0 := hCD0, cR0 := h0, η0 := hη0, L1 := b.L1, Lη := hLη, sm := hP.small (h + 1) hh, rlo := b.rlo, rup := hP.rh_up (h + 1) (by omega) hh
      eke := by rw [← eek]; exact AdS.eh_exp hP.e_pos (h + 1)
      O3 := hO.trans s7, c7e := hc7, KCd := by linarith, K1000 := hK1000
      sep := by
        have h2 := GeP.rh_le hK1 hP1 (i := h + 1) (by omega) hh
        have h3 : 25 ≤ g.r := by rw [hP.rh_zero.2]; exact hbig 1
        have h4 : 4 * (h + 1) < 5 ^ (h + 1) := by
          clear * -
          induction h with
          | zero => norm_num
          | succ n ih => rw [pow_succ]; omega
        have h5 := Nat.mul_lt_mul_of_pos_right h4 (by omega : 0 < g.r)
        unfold Sep
        calc 2 * P.rh (h + 1) ≤ 2 * (2 * ((h + 1) * g.r)) := Nat.mul_le_mul_left _ h2
          _ = 4 * (h + 1) * g.r := by ring
          _ < _ := h5 }

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 23: the statement `FormFl` -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean

noncomputable section

open NewLeanP5 (cd dT)
open ShQ

theorem ShQ.sys_adm {M κ : ℕ} [NeZero M] {g : Geom M κ} {γ : ℝ} (hγ : 0 < γ) {h : ℕ} {s : Sys (Si (side M g.N))} {J : Fam g} {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys γ h s J r hr) : SysH g.N (h + 1) (9 / 10 * γ) s :=
  TaP.lip_mono (TyR.sys_fst hs.2) (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity))

/-- **L6.** The quadratic form of the step. -/
theorem formFl [LamR] : FormFl := by
  intro δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨B, V, m, τ₁, ρv, hBk, hBg, C⟩ := cls δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  subst hBk hBg
  have hC2 : 0 ≤ C2k B := by have := C.CE1; have := C.ρ0; unfold C2k cD2; positivity
  have hS8 := ToP.Ssh_nonneg (B.gM / 8)
  have hS16 := ToP.Ssh_nonneg (B.gM / 16)
  have hcN := C.cN0
  set CH : ℝ := 12 + 12 * C2k B * ToP.Ssh (B.gM / 16) + (1 + C2k B * ToP.Ssh (B.gM / 8)) * (5 * ToP.Ssh (B.gM / 8)) with hCH
  have hc1 : 0 ≤ 12 * C2k B * ToP.Ssh (B.gM / 16) := by positivity
  have hc2 : 0 ≤ (1 + C2k B * ToP.Ssh (B.gM / 8)) * (5 * ToP.Ssh (B.gM / 8)) := by positivity
  refine ⟨V.cH / 2 / 2, CH, B.gM / 16, by have := C.cH0; positivity, by have := C.cH1; have := C.cH0; linarith, by linarith, by positivity, 1, one_pos, fun A hA e1 e2 e3 e4 _ κ₁ ε _ _ => ?_⟩
  obtain ⟨K₀, hK₀, H⟩ := fls C A hA e1 e2 e3 e4
  refine ⟨1, max K₀ (12 * C2k B / B.cN * ToP.Ssh (B.gM / 16)), le_rfl, hK₀.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨cR₀, hcR₀, H⟩ := H K ((le_max_left _ _).trans hK)
  refine ⟨cR₀, hcR₀, fun cR h0 h1 => ?_⟩
  obtain ⟨η₀, hη₀, -, H⟩ := H cR h0 h1 1 one_pos
  refine ⟨η₀, hη₀, fun M κ _ g P hP h hh K₁ J w s r hr Y hF hdis hs hY S hS ω₀ hr' => ?_⟩
  have F := H M κ g P hP h hh
  have hγ := hA.γ_pos
  have hγM := hA.γ_le
  rw [e3] at hγM
  have hsn := sys_adm hγ hs
  have hSb : ∀ k u, |S k u| ≤ K ^ 2 * P.pk (h + 1) := fun k u => (hS.le k u).trans (by linarith [F.kp])
  have hKp : 12 * C2k B / B.cN * ToP.Ssh (B.gM / 16) ≤ K := (le_max_right _ _).trans hK
  refine ⟨fun k => ⟨?_, fun y => ?_, fun y => ?_⟩, fun u u' x hx => ⟨?_, ?_⟩⟩
  · exact (gr_fm F.al (stK_isFam hF k) (hY.A4 ω₀ k) (hSb k) (href_all F.al hsn (adm_fix hY k) ω₀)).2.2
  · exact floorK F.al (stK_isFam hF k) (hY.A4 ω₀ k) (hSb k) (href_all F.al hsn (adm_fix hY k) ω₀) F.kp F.h8 F.cH0 F.cH1 F.vac F.eV0 F.eV2 F.lf F.hR F.dl1 F.hε y
  · refine (ceilK F.al (stK_isFam hF k) (hY.A4 ω₀ k) (hSb k) (href_all F.al hsn (adm_fix hY k) ω₀) y).trans (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun u _ => mul_self_nonneg _))
  · exact (form_k F.al F.g1 hsn hF hY hS F.kp.le ω₀ hr' (by linarith) (by linarith [C.hgM1]) u u' hx).mono (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · refine (form_w F.al F.g1 h0 hsn hF hY hS F.kp.le ω₀ hr' (by linarith) (by linarith [C.hgM1]) u u' hx).mono ?_
    have h2 : Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ)) ≤ Real.exp (-(6 / 5 * A.γ) * (dT (cbL u) (cbL u') : ℝ)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKp h0.le) h2 (Real.exp_pos _).le (mul_nonneg ((by positivity : (0 : ℝ) ≤ 12 * C2k B / B.cN * ToP.Ssh (B.gM / 16)).trans hKp) h0.le)

end

end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 27: regularity near a component; what the shift reads -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {V : Cv} {A : RBase} {K cR η : ℝ} {h : ℕ}

theorem hS00 : ∀ u : Lb (side M h), |(0 : Lb (side M h) → ℝ) u| ≤ K ^ 2 * P.pk (h + 1) := fun u => by rw [Pi.zero_apply, abs_zero]; exact Kp_nn

/-- **the configurations of a step without shift are regular near the live set.** -/
theorem rgl_cn (F : Fl P B V A K cR η h) {σ : Fam g} {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y)
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {q : Si (side M (h + 1))} (hq : NrL P h σ q) :
    P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ (P.cn h σ y w fun u => (0 : Lb (side M h) → ℝ) u + (0 : Lb (side M h) → ℝ) u) q := by
  have H := F.al
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  obtain ⟨lam, Fr, R⟩ := href q hq
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  have hKp := F.kp
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hT2 : TT0 P K h ≤ 2 * B.ρ / P.p.ek h := H.T2.trans (by
    have : 0 < B.ρ / P.p.ek h := by have := H.Q.rho; positivity
    rw [mul_div_assoc]; linarith)
  set L : Lb (side M h) → ℝ := fun u => if dT (cbL u) q ≤ rr P h + 8 then Ltt P h (HO σ h) w 0 0 y u else 0 with hLd
  have hLT : ∀ u, |L u| ≤ TT0 P K h := fun u => by
    rw [hLd]; simp only
    split_ifs with hu
    · have h1 := lab_bd H hOK hS00 hq u hu
      have h2 : liv (HO σ h) (0 : Lb (side M h) → ℝ) u = 0 := by unfold liv; split_ifs <;> rfl
      unfold Ltt TT0; rw [h2, add_zero]; linarith
    · rw [abs_zero]; exact H.T0.le
  obtain ⟨n1, n2⟩ := AdS.cn_L (P := P) (h := h) H.C.B.e_pos σ y w 0 0
  have hs4 : 2 * ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) := by
    have h1 : ((P.rh (h + 1) / 4 : ℕ) : ℝ) ≤ P.rh (h + 1) / 4 := Nat.cast_div_le
    have : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
    linarith
  have hρ0 := AdS.rho_nn H.C₀
  set X : ℝ := 100 * rhoC B.k B.gM B.Cd B.Cc cR (Rcc P h) + 11 / 10 * (6 * (P.p.ek h * TT0 P K h)) with hX
  have hX0 : 0 ≤ X := by have := H.T0; rw [hX]; positivity
  have hnn : 0 ≤ P.Omg K h + 4 * X := by have := H.O0; positivity
  have hrg := Ph_rgl (Y := P.cn h σ y w fun u => (0 : Lb (side M h) → ℝ) u + (0 : Lb (side M h) → ℝ) u) (L := L) effLin effCen H.C H.Q (by have := H.C.B.hg; positivity) H.C₀ H.C' (rf_N H R.rf) R.rf (z := q) (q := q) (r := rr P h) (by rw [MiP.dT_self]; unfold rr; omega) (R.nr ω₀)
    H.O0 H.T0.le (R.cu ω₀) H.T1 hT2 ((mul_le_mul_of_nonneg_right hs4 hnn).trans H.O1) ((mul_le_mul_of_nonneg_right hs4 hnn).trans H.O2) hLT (fun x hx => by
      rw [n1 x]
      have h1 : ∀ i, L (Sum.inl (x, i)) = Ltt P h (HO σ h) w 0 0 y (Sum.inl (x, i)) := fun i => if_pos (show dT x q ≤ rr P h + 8 by omega)
      rw [h1, h1]) (fun b hb1 hb2 => by
      rw [n2]
      refine AdS.fib_cg (n := side M h) b (fun _ => rfl) fun b' hb' => ?_
      unfold lnk
      split_ifs with hx
      · have h1 : L (Sum.inr ⟨b', hx⟩) = Ltt P h (HO σ h) w 0 0 y (Sum.inr ⟨b', hx⟩) := if_pos (show dT b'.1 q ≤ rr P h + 8 by
          have h2 := MiP.dT_tri b'.1 b.1 q
          rw [MiP.dT_comm b'.1 b.1] at h2; omega)
        show Circle.exp (_ + P.p.ek h * Ltt P h (HO σ h) w 0 0 y (Sum.inr ⟨b', hx⟩)) = Circle.exp (_ + P.p.ek h * L (Sum.inr ⟨b', hx⟩))
        rw [h1]
      · rfl)
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  have hrh1 : (1 : ℝ) ≤ P.rh (h + 1) := by have : 1 ≤ P.rh (h + 1) := by omega
                                           exact_mod_cast this
  have hO3 : P.rh (h + 1) * (P.Omg K h + 4 * X) ≤ cR := F.O3
  have hXc : X ≤ cR := by
    have h1 : P.Omg K h + 4 * X ≤ P.rh (h + 1) * (P.Omg K h + 4 * X) := le_mul_of_one_le_left hnn hrh1
    linarith [H.O0]
  have hc7 : B.Cd * cR + X ≤ P.c₇ := by
    rw [F.c7e]
    have := mul_le_mul_of_nonneg_right F.KCd F.cR0.le
    linarith
  have hc7' : cR ≤ P.c₇ := by have : 0 ≤ B.Cd * cR := by have := H.C.hCd; have := F.cR0; positivity
                              linarith [hX0, mul_le_mul_of_nonneg_right F.KCd F.cR0.le, F.c7e]
  refine ⟨fun x => (hrg.1 x).trans (mul_le_mul_of_nonneg_right hc7 h5.le), fun b => (hrg.2 b).trans (mul_le_mul_of_nonneg_right ?_ h5.le)⟩
  exact (mul_le_mul_of_nonneg_right hs4 hnn).trans (hO3.trans hc7')

/-- regularity is a condition on the ball. -/
theorem rgl_loc (H : Al P B (9 / 10 * A.γ) K cR h) {Y Y' : Yy (side M (h + 1))} {q : Si (side M (h + 1))} (hY : ∀ x, dT x q ≤ P.rh (h + 1) / 4 → agr Y Y' x) (h1 : P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ Y q) :
    P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ Y' q := by
  obtain ⟨e1, e2⟩ := CeP.D_loc P.p (s := P.rh (h + 1) / 4) H.Q.s1 H.Q.sn (y := Y) (y' := Y') (y₀ := q) (fun x hx => (hY x hx).1) (fun b hb _ => (hY b.1 hb).2 b.2)
  unfold Par.Rgl at h1 ⊢
  rwa [e1, e2] at h1

/-- **the data are regular on all balls that are used near a component.** -/
theorem okS_of (F : Fl P B V A K cR η h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y)
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {c : Str g.p} (hc : c ∈ σ) : P.okS h y w c := by
  have H := F.al
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hnr : ∀ q ∈ P.nrQ h c, nrS (HO {c} h) (P.rh (h + 1)) q ∧ ∃ z', z' ∉ HO σ h ∧ dT z' q ≤ P.rh (h + 1) := fun q hq => by
    obtain ⟨-, -, hq2, x, hx, hd⟩ := Finset.mem_filter.1 hq
    exact ⟨hq2, x, fun h' => hx ((near_one F.sep H.hh hσ hc (nrS_mono (by omega) (nrS_tri hq2 (r' := P.rh (h + 1)) (by rw [MiP.dT_comm]; exact hd)))).2 h'), by rw [MiP.dT_comm]; exact hd⟩
  refine ⟨fun q hq => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, z', hz', hd⟩ := hnr q hq
    refine rgl_loc H (Y := P.cn h σ y w fun u => (0 : Lb (side M h) → ℝ) u + (0 : Lb (side M h) → ℝ) u) (fun x hx => ?_) (rgl_cn F hOK href ⟨z', hz', by omega⟩)
    have h2 := cn_one H F.sep hσ hc y w (0 : Lb (side M h) → ℝ) (x := x) (nrS_mono (by omega) (nrS_tri h1 hx))
    exact ⟨h2.1.symm, fun μ => (h2.2 μ).symm⟩
  · obtain ⟨q, hq, hd⟩ := hx
    obtain ⟨h1, z', hz', hd'⟩ := hnr q hq
    refine Or.inl ?_
    have hx' : NrL P h σ x := ⟨z', hz', by have := MiP.dT_tri z' q x; rw [MiP.dT_comm q x] at this; omega⟩
    obtain ⟨lam, Fr, R⟩ := href x hx'
    let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
    exact (AdS.cen_nr H.C₀ H.C' R.rf (R.nr ω₀ x (by rw [MiP.dT_self]; exact Nat.zero_le _))).1

/-- **the shift of a component reads the configuration near it only.** -/
theorem sh1_cong (H : Al P B (9 / 10 * A.γ) K cR h) {w : Wd M} {y y' : Yy (side M h)} {c : Str g.p}
    (hy : ∀ x' : Si (side M (h + 1)), nrS (HO {c} h) (P.rh (h + 1) + P.rh (h + 1) / 4 + 20) x' → ∀ v, dT v (bl (n := side M h) x') ≤ P.s h + 1 → agr y y' v) : P.sh1 h y w c = P.sh1 h y' w c := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hcn : ∀ (l : Lb (side M h) → ℝ) (x : Si (side M (h + 1))), nrS (HO {c} h) (P.rh (h + 1) + P.rh (h + 1) / 4 + 20) x → agr (P.cn h {c} y w l) (P.cn h {c} y' w l) x := fun l x hx =>
    AdS.cn_agr2 H.G H.hh (fun v hv => hy x hx v hv) (fun x' _ => Iff.rfl) fun u _ _ => rfl
  have hcn' : ∀ (l : Lb (side M h) → ℝ) (x : Si (side M (h + 1))), nrS (HO {c} h) (P.rh (h + 1) + P.rh (h + 1) / 4 + 20) x → agr (P.cn h {c} y' w l) (P.cn h {c} y w l) x := fun l x hx =>
    ⟨(hcn l x hx).1.symm, fun μ => ((hcn l x hx).2 μ).symm⟩
  have e1 : P.E0 h y w c = P.E0 h y' w c := by
    funext l
    unfold RPar.E0
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) (Finset.sum_congr rfl fun y₁ hy₁ => ?_)
    · show P.eL h (P.cn h {c} y w l) q = P.eL h (P.cn h {c} y' w l) q
      obtain ⟨-, -, hq2, -⟩ := Finset.mem_filter.1 hq
      exact eL_loc H (Y := P.cn h {c} y w l) (Y' := P.cn h {c} y' w l) fun x hx => hcn l x (nrS_mono (by omega) (nrS_tri hq2 hx))
    · show kerX (n := side M h) y (P.cn h {c} y w l) y₁ = kerX (n := side M h) y' (P.cn h {c} y' w l) y₁
      obtain ⟨-, -, t₀, ht₀⟩ := Finset.mem_filter.1 hy₁
      have a0 : agr y y' y₁ := hy _ (nrS_mono (by omega) ht₀) y₁ (by rw [AvP.bl_pt, MiP.dT_self]; exact Nat.zero_le _)
      rw [kerX_fib (n := side M h) y (TyR.cn_snd _ y w _), kerX_fib (n := side M h) y' (TyR.cn_snd _ y' w _), a0.1]
      have a2 : ∑ t : Offs, (P.cn h {c} y w l).1 (pt (n := side M h) y₁ t) = ∑ t : Offs, (P.cn h {c} y' w l).1 (pt (n := side M h) y₁ t) :=
        Finset.sum_congr rfl fun t _ => (hcn l _ (nrS_mono (by omega) (nrS_tri ht₀ (r' := 4) (AdS.dT_blk (h := h) (by rw [AvP.bl_pt, AvP.bl_pt]))))).1
      rw [a2]
  have e2 : P.okS h y w c ↔ P.okS h y' w c := by
    have hq1 : ∀ q ∈ P.nrQ h c, nrS (HO {c} h) (P.rh (h + 1)) q := fun q hq => (Finset.mem_filter.1 hq).2.2.1
    have hq2 : ∀ x : Si (side M (h + 1)), nrS (P.nrQ h c) (P.rh (h + 1) / 4 + 1) x → nrS (HO {c} h) (P.rh (h + 1) + P.rh (h + 1) / 4 + 20) x := fun x ⟨q, hq, hd⟩ => nrS_mono (by omega) (nrS_tri (hq1 q hq) hd)
    unfold RPar.okS
    refine and_congr (forall_congr' fun q => forall_congr' fun hq => ⟨rgl_loc H fun x hx => hcn 0 x (nrS_mono (by omega) (nrS_tri (hq1 q hq) hx)), rgl_loc H fun x hx => hcn' 0 x (nrS_mono (by omega) (nrS_tri (hq1 q hq) hx))⟩)
      (forall_congr' fun x => forall_congr' fun hx => or_congr (AdS.ca_loc H.G H.hh y y' (bl (n := side M h) x) fun z hz => hy x (hq2 x hx) z (by omega)).1 Iff.rfl)
  funext u
  unfold RPar.sh1
  simp only [e1, e2]

/-- outside of the cut-off the shift of a component vanishes. -/
theorem sh1_zero {w : Wd M} {y : Yy (side M h)} {c : Str g.p} {u : Lb (side M h)} (hu : ¬ (LivN h c (P.rh (h + 1) / 2) u ∧ nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u))) : P.sh1 h y w c u = 0 := by
  unfold RPar.sh1
  split_ifs with h1 h2
  · exact absurd ⟨h1.1, h2⟩ hu
  · rfl
  · rfl

/-- **the shift does not depend on the parameters.** -/
theorem shf_w (H : Al P B (9 / 10 * A.γ) K cR h) {s : Sys (Si (side M g.N))} {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : s.Om → Yy (side M h)} (hY : Ad1 P K cR h s σ w y) (ω ω' : s.Om) : P.shf h σ (y ω) w = P.shf h σ (y ω') w := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  funext u
  unfold RPar.shf
  refine Finset.sum_congr rfl fun c hc => congrFun (sh1_cong H fun x' ⟨z, hz, hd⟩ v hv => ?_) u
  have hz' : z ∈ HO σ h := (mem_HOu hσ H.hh z).2 ⟨c, hc, hz⟩
  refine ad_A2 hY ω ω' v ⟨bl (n := side M h) z, by rw [(geo H hσ).1]; exact Finset.mem_image_of_mem _ hz', ?_⟩
  have a1 := AdS.dT_blk1 (h := h) (m := P.rh (h + 1) / 2) (z := x') (z' := z) (by omega)
  have a2 := MiP.dT_tri v (bl (n := side M h) x') (bl (n := side M h) z); omega

/-- the sites near a component are over its set `𝒲`. -/
theorem near_W (H : Al P B (9 / 10 * A.γ) K cR h) (hs : Sep P h) (hρw : g.ρw = 4 * g.r) {c : Str g.p} {x : Si (side M (h + 1))} (hx : nrS (HO {c} h) (2 * P.rh (h + 1)) x) : x ∈ ovW (h + 1) c := by
  obtain ⟨z, hz, hd⟩ := hx
  have h1 := (Finset.mem_filter.1 (TyR.ho_ovR c H.hh hz)).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (SbP.mem_enl _ _ _).2 ⟨_, h1, ?_⟩⟩
  rw [hρw]
  have h2 := GeP.dT_unit (h + 1) x z
  unfold Sep at hs
  by_contra hc
  have h3 : 5 ^ (h + 1) * (4 * g.r + 1) ≤ 5 ^ (h + 1) * dT (up M (h + 1) x) (up M (h + 1) z) := Nat.mul_le_mul_left _ (not_le.1 hc)
  rw [show 5 ^ (h + 1) * (4 * g.r + 1) = 4 * (5 ^ (h + 1) * g.r) + 5 ^ (h + 1) by ring] at h3
  omega

/-- **the shift depends on the state of a region near its held set only.** -/
theorem shf_loc (H : Al P B (9 / 10 * A.γ) K cR h) (G1 : G1P P h) (hs : Sep P h) (hρw : g.ρw = 4 * g.r) {s : Sys (Si (side M g.N))} {K₁ J : Fam g} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁ ∪ J)) (hdis : Disjoint K₁ J)
    (hY : P.Adm K cR 1 h s K₁ J w Y) (ω : s.Om) {k k' : ↥J → Bool} {c : ↥J} (hk : ∀ c', c' ≠ c → k c' = k' c') {u : Lb (side M h)} (hu : ∀ z ∈ HO {c.1} h, P.rh (h + 1) / 3 < dT (cbL u) z) :
    P.shf h (stK K₁ J k) (Y ω k) w u = P.shf h (stK K₁ J k') (Y ω k') w u := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hc0 : ∀ y : Yy (side M h), P.sh1 h y w c.1 u = 0 := fun y => sh1_zero fun h' => by
    obtain ⟨z, hz, hd⟩ := h'.2
    have := hu z hz; omega
  have hmem : ∀ c' : Str g.p, c' ≠ c.1 → (c' ∈ stK K₁ J k ↔ c' ∈ stK K₁ J k') := fun c' hne => by
    rw [AdS.mem_stK, AdS.mem_stK]
    refine or_congr Iff.rfl ⟨fun ⟨c'', h1, h2⟩ => ⟨c'', ?_, h2⟩, fun ⟨c'', h1, h2⟩ => ⟨c'', ?_, h2⟩⟩
    · rw [← hk c'' fun e => hne (by rw [← h2, e])]; exact h1
    · rw [hk c'' fun e => hne (by rw [← h2, e])]; exact h1
  have hterm : ∀ c' ∈ stK K₁ J k, c' ≠ c.1 → P.sh1 h (Y ω k) w c' = P.sh1 h (Y ω k') w c' := fun c' hc' hne => by
    refine sh1_cong H fun x' hx' v hv => ?_
    have h1 : x' ∈ ovW (h + 1) c' := near_W H hs hρw (nrS_mono (by omega) hx')
    have hcF : c' ∈ K₁ ∪ J := by
      rcases AdS.mem_stK.1 hc' with h2 | ⟨c'', -, h2⟩
      · exact Finset.mem_union_left _ h2
      · rw [← h2]; exact Finset.mem_union_right _ c''.2
    have h2 : x' ∉ ovW (h + 1) c.1 := fun h' => by
      have h3 := hF.2 c' hcF c.1 (Finset.mem_union_right _ c.2) hne _ (Finset.mem_filter.1 h1).2 _ (Finset.mem_filter.1 h').2
      rw [MiP.dT_self] at h3; omega
    exact hY.A1 ω k k' c hk v ((AdS.ro_next H.G H.hh (c := c.1) (x := x') fun z hz => G1 c.1 x' h2 x' (by rw [MiP.dT_self]; exact Nat.zero_le _) z hz).1 v hv)
  unfold RPar.shf
  have hsum : ∀ (σ : Fam g) (y : Yy (side M h)), ∑ c' ∈ σ, P.sh1 h y w c' u = ∑ c' ∈ σ.erase c.1, P.sh1 h y w c' u := fun σ y => by
    by_cases hm : c.1 ∈ σ
    · rw [← Finset.add_sum_erase σ _ hm, hc0, zero_add]
    · rw [Finset.erase_eq_of_notMem hm]
  rw [hsum (stK K₁ J k) (Y ω k), hsum (stK K₁ J k') (Y ω k')]
  refine Finset.sum_congr ?_ fun c' hc' => ?_
  · ext c'
    rw [Finset.mem_erase, Finset.mem_erase]
    exact and_congr_right fun h1 => hmem c' h1
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hc'
    exact congrFun (hterm c' ((hmem c' h1).2 h2) h1) u

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 28: the linear response near a component -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

/-- what is used of `CombesThomas`. -/
def CTP (c C ν₀ ν₁ K₁ : ℝ) : Prop := ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ 5) →
  ∀ B : Matrix L L ℝ, B.IsSymm → (∀ y : L → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) → (∀ y : L → ℝ, y ⬝ᵥ (B *ᵥ y) ≤ C * (y ⬝ᵥ y)) →
    (∀ u u', |B u u'| ≤ C * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) → IsUnit B.det ∧ ∀ u u', |B⁻¹ u u'| ≤ K₁ * Real.exp (-ν₁ * (d (cb u) (cb u') : ℝ))

theorem ctp {c C ν₀ : ℝ} (hc : 0 < c) (hC : c ≤ C) (hν : 0 < ν₀) : ∃ ν₁ K₁ : ℝ, 0 < ν₁ ∧ 0 < K₁ ∧ CTP c C ν₀ ν₁ K₁ := by
  obtain ⟨ν₁, K₁, h1, -, h2, H⟩ := combesThomas c C ν₀ 5 hc hC hν
  obtain ⟨κ, -, -, H⟩ := H 1 le_rfl
  refine ⟨ν₁, K₁ / c, h1, by positivity, fun Q L _ _ d cb hQ hn B b1 b2 b3 b4 => ?_⟩
  obtain ⟨k1, k2, -⟩ := H Q L d cb hQ hn B b1 b2 b3 b4
  refine ⟨k1, fun u u' => ?_⟩
  have := k2 0 le_rfl u u'
  simpa using this

/-- **the solution of a linear equation on a part of the labels.** -/
theorem solve {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} {cb : L → Q} (hQ : Cubes Q d) (hn : ∀ q, (univ.filter fun u => cb u = q).card ≤ 5) {c C ν₀ ν₁ K₁ : ℝ} (hCT : CTP c C ν₀ ν₁ K₁) (fm : Matrix L L ℝ) (gr : L → ℝ)
    (h1 : fm.IsSymm) (h2 : ∀ y : L → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (fm *ᵥ y)) (h3 : ∀ y : L → ℝ, y ⬝ᵥ (fm *ᵥ y) ≤ C * (y ⬝ᵥ y)) (h4 : ∀ u u', |fm u u'| ≤ C * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) (Z : L → Prop) [dZ : DecidableEq {u // Z u}] (M : Matrix {u // Z u} {u // Z u} ℝ) (gZ : {u // Z u} → ℝ)
    (hM : ∀ a b, M a b = fm a.1 b.1) (hg : ∀ a, gZ a = gr a.1) :
    (∀ a : {u // Z u}, ∑ b : {u // Z u}, fm a.1 b.1 * (-(M⁻¹ *ᵥ gZ) b) = -gr a.1) ∧ ∀ a : {u // Z u}, |(M⁻¹ *ᵥ gZ) a| ≤ ∑ b : L, K₁ * Real.exp (-ν₁ * (d (cb a.1) (cb b) : ℝ)) * |gr b| := by
  have hK : ∀ a b : L, 0 ≤ K₁ * Real.exp (-ν₁ * (d (cb a) (cb b) : ℝ)) * |gr b| := fun a b => by
    have h5 := (hCT Q L d cb hQ hn fm h1 h2 h3 h4).2 a b
    exact mul_nonneg ((abs_nonneg _).trans h5) (abs_nonneg _)
  have hs : ∀ f : L → ℝ, (∀ u, ¬ Z u → f u = 0) → ∑ u, f u = ∑ u : {u // Z u}, f u.1 := fun f hf =>
    (Finset.sum_subset (Finset.subset_univ (univ.filter Z)) fun u _ hu => hf u fun h' => hu (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)).symm.trans (Finset.sum_subtype (univ.filter Z) (fun u => by simp) f)
  -- extension by zero
  have ext : ∀ y : {u // Z u} → ℝ, ∃ y' : L → ℝ, y' ⬝ᵥ y' = y ⬝ᵥ y ∧ y' ⬝ᵥ (fm *ᵥ y') = y ⬝ᵥ (M *ᵥ y) := fun y => by
    set y' : L → ℝ := fun u => if hu : Z u then y ⟨u, hu⟩ else 0 with hy'
    have hy1 : ∀ a : {u // Z u}, y' a.1 = y a := fun a => by rw [hy']; simp only [dif_pos a.2]
    have hy0 : ∀ u, ¬ Z u → y' u = 0 := fun u hu => by rw [hy']; simp only [dif_neg hu]
    refine ⟨y', ?_, ?_⟩
    · unfold dotProduct
      rw [hs _ fun u hu => by rw [hy0 u hu, mul_zero]]
      exact Finset.sum_congr rfl fun a _ => by rw [hy1]
    · simp only [dotProduct, mulVec]
      rw [hs _ fun u hu => by rw [hy0 u hu, zero_mul]]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hy1, hs _ fun u hu => by rw [hy0 u hu, mul_zero]]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by rw [hy1, hM]
  have hn' : ∀ q, (univ.filter fun a : {u // Z u} => cb a.1 = q).card ≤ 5 := fun q => by
    refine (Finset.card_le_card_of_injOn (s := univ.filter fun a : {u // Z u} => cb a.1 = q) (t := univ.filter fun u => cb u = q) Subtype.val (fun a ha => ?_) (Subtype.val_injective.injOn)).trans (hn q)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2⟩)
  have hct := hCT Q {u // Z u} d (fun a => cb a.1) hQ (fun q => by convert hn' q) M (by
      ext a b; rw [Matrix.transpose_apply, hM, hM]; exact congrFun (congrFun h1 a.1) b.1) (fun y => by obtain ⟨y', e1, e2⟩ := ext y; rw [← e1, ← e2]; exact h2 y') (fun y => by obtain ⟨y', e1, e2⟩ := ext y; rw [← e1, ← e2]; exact h3 y')
    fun a b => by rw [hM]; exact h4 a.1 b.1
  rw [show (fun a b : {u // Z u} => Classical.propDecidable (a = b)) = dZ from Subsingleton.elim _ _] at hct
  obtain ⟨hdet, hinv⟩ := hct
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have e1 : M *ᵥ (M⁻¹ *ᵥ gZ) = gZ := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have e2 := congrFun e1 a
    rw [hg] at e2
    rw [← e2]
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hM]; ring
  · simp only [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e3 : ∑ b : {u // Z u}, K₁ * Real.exp (-ν₁ * (d (cb a.1) (cb b.1) : ℝ)) * |gr b.1| ≤ ∑ b : L, K₁ * Real.exp (-ν₁ * (d (cb a.1) (cb b) : ℝ)) * |gr b| := by
      rw [← Finset.sum_subtype (univ.filter Z) (fun u => by simp) (fun b => K₁ * Real.exp (-ν₁ * (d (cb a.1) (cb b) : ℝ)) * |gr b|)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hK a.1 b
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) e3
    rw [abs_mul, hg]
    exact mul_le_mul_of_nonneg_right (hinv a b) (abs_nonneg _)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {V : Cv} {A : RBase} {K cR η : ℝ} {h : ℕ}

/-- the nearness to the held labels. -/
def WH (σ : Fam g) (a : ℝ) (u : Lb (side M h)) : ℝ := ∑ v : Lb (side M h), if cbL v ∈ HO σ h then Real.exp (-a * (dT (cbL v) (cbL u) : ℝ)) else 0

theorem WH_nn (σ : Fam g) (a : ℝ) (u : Lb (side M h)) : 0 ≤ WH σ a u := Finset.sum_nonneg fun v _ => by split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

theorem labsum {a : ℝ} (ha : 0 < a) (x : Si (side M (h + 1))) : ∑ v : Lb (side M h), Real.exp (-a * (dT x (cbL v) : ℝ)) ≤ 5 * ToP.Ssh a :=
  ToP.labels (MiP.cubesT (n := side M (h + 1))) (cb := fun u : Lb (side M h) => cbL u) (n₀ := 5) (fun q => by convert ((flucCoord (side M h)).2.2.2.2 q).2) ha x

theorem WH_far (σ : Fam g) {a D : ℝ} (ha : 0 < a) {u : Lb (side M h)} (hD : ∀ v : Lb (side M h), cbL v ∈ HO σ h → D ≤ dT (cbL v) (cbL u)) : WH σ a u ≤ Real.exp (-(a / 2) * D) * (5 * ToP.Ssh (a / 2)) := by
  have h1 := labsum (M := M) (h := h) (half_pos ha) (cbL u)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  unfold WH
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with hv
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := hD v hv
    rw [MiP.dT_comm (cbL u) (cbL v)]
    nlinarith
  · positivity

theorem WH_le (σ : Fam g) {a : ℝ} (ha : 0 < a) (u : Lb (side M h)) : WH σ a u ≤ 5 * ToP.Ssh a := by
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (labsum (M := M) (h := h) ha (cbL u))
  split_ifs
  · rw [MiP.dT_comm]
  · exact (Real.exp_pos _).le

theorem WH_conv (σ : Fam g) {a b : ℝ} (ha : 0 < a) (hb : 2 * a ≤ b) (u : Lb (side M h)) : ∑ u', Real.exp (-b * (dT (cbL u) (cbL u') : ℝ)) * WH σ a u' ≤ 5 * ToP.Ssh a * WH σ a u := by
  have h1 : ∀ u' : Lb (side M h), Real.exp (-b * (dT (cbL u) (cbL u') : ℝ)) * WH σ a u' ≤ Real.exp (-a * (dT (cbL u) (cbL u') : ℝ)) * WH σ a u := fun u' => by
    unfold WH
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs
    · rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : (dT (cbL v) (cbL u) : ℝ) ≤ dT (cbL v) (cbL u') + dT (cbL u) (cbL u') := by
        have := MiP.dT_tri (cbL v) (cbL u') (cbL u); rw [MiP.dT_comm (cbL u') (cbL u)] at this; exact_mod_cast this
      have h3 : (0 : ℝ) ≤ dT (cbL u) (cbL u') := Nat.cast_nonneg _
      nlinarith
    · simp
  refine (Finset.sum_le_sum fun u' _ => h1 u').trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (labsum (M := M) (h := h) ha (cbL u)) (WH_nn σ a u)

/-- the constants of the gradient. -/
def G0 (B : Cs) : ℝ := C2k B * ToP.Ssh (B.gM / 8)
def EE1 (P : RPar g) (B : Cs) (K : ℝ) (h : ℕ) : ℝ := G0 B * (K ^ 2 * P.pk (h + 1) * (Real.exp (-(B.gM / 16) * P.rh (h + 1)) * (5 * ToP.Ssh (B.gM / 16)))) + tn P B h

/-- **the gradient without shift**: it comes from the held labels. -/
theorem gr0_le (F : Fl P B V A K cR η h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y)
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha1 : a₀ ≤ B.gM / 8) {u : Lb (side M h)} (hu : cbL u ∉ HO σ h) :
    |P.grK h σ y w 0 u| ≤ G0 B * (K * P.pk (h + 1)) * WH σ a₀ u + EE1 P B K h := by
  have H := F.al
  have hgM := H.C.B.hg
  have hγ := F.ok.γ_pos
  have hγM := F.ok.γ_le
  rw [F.hgM] at hγM
  have hC := C2k_nn H
  have hS0 := ToP.Ssh_nonneg (B.gM / 8)
  have hS1 := ToP.Ssh_nonneg (B.gM / 16)
  have hpk := TyR.pk_nn (P := P) (h + 1)
  have hK1 := H.K1
  have hKp := F.kp
  refine (gr_le H (by linarith) (by linarith [H.C.B.hg1]) F.dl1 hσ hOK hS00 href hu).trans ?_
  have key : ∑ v, ‖bs P h σ y w 0 (cbL u) (rr P h + 8) v‖ * Real.exp (-(B.gM / 8) * (dT (cbL v) (cbL u) : ℝ)) ≤
      K * P.pk (h + 1) * WH σ a₀ u + K ^ 2 * P.pk (h + 1) * (Real.exp (-(B.gM / 16) * P.rh (h + 1)) * (5 * ToP.Ssh (B.gM / 16))) := by
    have h1 := mul_le_mul_of_nonneg_left (labsum (M := M) (h := h) (by positivity : 0 < B.gM / 16) (cbL u)) (Real.exp_pos (-(B.gM / 16) * (P.rh (h + 1) : ℝ))).le
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hKp.le))
    unfold WH
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hd0 : (0 : ℝ) ≤ dT (cbL v) (cbL u) := Nat.cast_nonneg _
    have hE1 : 0 ≤ K ^ 2 * P.pk (h + 1) * (Real.exp (-(B.gM / 16) * P.rh (h + 1)) * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL v) : ℝ))) := by positivity
    by_cases hv : cbL v ∈ HO σ h
    · rw [if_pos hv]
      have hE2 : 0 ≤ K * P.pk (h + 1) * Real.exp (-a₀ * (dT (cbL v) (cbL u) : ℝ)) := by positivity
      by_cases hvs : cbL v ∈ outS σ h
      · have h2 : ‖bs P h σ y w 0 (cbL u) (rr P h + 8) v‖ ≤ K * P.pk (h + 1) := by
          unfold bs
          split_ifs
          · rw [AdS.nr]; unfold Lcs; rw [if_pos hv]
            obtain ⟨n, hn⟩ : ∃ n, g.N - h = n + 1 := ⟨g.N - h - 1, by have := H.hh; omega⟩
            rw [hn] at hOK
            exact AdS.heldL_le H.C.B.e_pos σ y w 0 hv (hOK.2.1 _ hvs)
          · rw [norm_zero]; positivity
        have h3 : Real.exp (-(B.gM / 8) * (dT (cbL v) (cbL u) : ℝ)) ≤ Real.exp (-a₀ * (dT (cbL v) (cbL u) : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
        exact (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)).trans (le_add_of_nonneg_right hE1)
      · have h2 := (bs_le H hOK hS00 (live_nr hu) v).1
        have h4 : (P.rh (h + 1) : ℝ) ≤ dT (cbL v) (cbL u) := by exact_mod_cast (held_far H hv hvs hu).le
        have h3 : Real.exp (-(B.gM / 8) * (dT (cbL v) (cbL u) : ℝ)) ≤ Real.exp (-(B.gM / 16) * P.rh (h + 1)) * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL v) : ℝ)) := by
          rw [← Real.exp_add, MiP.dT_comm (cbL u) (cbL v)]
          exact Real.exp_le_exp.2 (by nlinarith)
        exact (mul_le_mul h2 h3 (Real.exp_pos _).le hKp.le).trans (le_add_of_nonneg_left hE2)
    · have h2 : bs P h σ y w 0 (cbL u) (rr P h + 8) v = 0 := by
        unfold bs
        split_ifs
        · unfold Lcs; rw [if_neg hv, Pi.zero_apply, Complex.ofReal_zero]
        · rfl
      rw [if_neg hv, h2, norm_zero, zero_mul, mul_zero, zero_add]
      exact hE1
  have h2 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ C2k B * ToP.Ssh (B.gM / 8))
  refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
  unfold EE1 G0; ring

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 29: the size of the shift; the first order after the shift -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {V : Cv} {A : RBase} {K cR η : ℝ} {h : ℕ}

/-- a held label has no gradient. -/
theorem dead_gr (H : Al P B (9 / 10 * A.γ) K cR h) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S : Lb (side M h) → ℝ) {u : Lb (side M h)} (hu : cbL u ∈ HO σ h) : P.grK h σ y w S u = 0 := by
  unfold RPar.grK
  refine (indep u fun η η' hη => ?_).1
  rw [E0K_sum, E0K_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have k1 := eL_eta H σ y w S (η := η) (η' := η') (q := q) fun u' _ hu' => hη u' fun e => hu' (by rw [e]; exact hu)
  have k2 := ker_eta H σ y w S (η := η) (η' := η') (q := q) fun u' _ hu' => hη u' fun e => hu' (by rw [e]; exact hu)
  unfold tQ
  rw [k1, k2]

/-- the constants of ceiling and entries. -/
def CC (B : Cs) : ℝ := (1 + C2k B * ToP.Ssh (B.gM / 8)) * (1 + 5 * ToP.Ssh (B.gM / 8))

/-- the constants of the linear response. -/
structure Lr (B : Cs) (V : Cv) (ν₁ K₁ a₀ : ℝ) : Prop where
  ct : CTP (V.cH / 2 / 2) (CC B) (B.gM / 8) ν₁ K₁
  K1 : 0 < K₁
  a0 : 0 < a₀
  a1 : 2 * a₀ ≤ ν₁
  a2 : 16 * a₀ ≤ B.gM

/-- the bound of the shift at a label. -/
def SB (P : RPar g) (B : Cs) (K K₁ a₀ : ℝ) (h : ℕ) (σ : Fam g) (u : Lb (side M h)) : ℝ := K₁ * (5 * ToP.Ssh a₀) * (G0 B * (K * P.pk (h + 1)) * WH σ a₀ u + EE1 P B K h)

variable {ν₁ K₁ a₀ : ℝ}

theorem G0_nn (H : Al P B (9 / 10 * A.γ) K cR h) : 0 ≤ G0 B := mul_nonneg (C2k_nn H) (ToP.Ssh_nonneg _)
theorem tn_nn (H : Al P B (9 / 10 * A.γ) K cR h) : 0 ≤ tn P B h := by
  have h1 := C1k_nn H; have h2 := DL_nn H; have h3 := ToP.Ssh_nonneg (B.gM / 8); have h4 := OnS.ek_pos P.p h H.C.B.e_pos
  unfold tn; positivity
theorem EE1_nn (F : Fl P B V A K cR η h) : 0 ≤ EE1 P B K h := by
  have h1 := G0_nn F.al; have h2 := tn_nn F.al; have h3 := ToP.Ssh_nonneg (B.gM / 16); have h4 := F.kp
  unfold EE1; positivity

/-- **the linear response of one component.** -/
theorem resp (F : Fl P B V A K cR η h) (Q : Lr B V ν₁ K₁ a₀) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y)
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {c : Str g.p} (hc : c ∈ σ) :
    ∃ x : Lb (side M h) → ℝ, (∀ u, ¬ LivN h c (P.rh (h + 1) / 2) u → x u = 0) ∧ (∀ u, |x u| ≤ SB P B K K₁ a₀ h σ u) ∧ (∀ u, LivN h c (P.rh (h + 1) / 2) u → ∑ u', P.fmK h σ y w 0 u u' * x u' = -P.grK h σ y w 0 u) ∧
      ∀ u, P.sh1 h y w c u = if nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u) then x u else 0 := by
  have H := F.al
  obtain ⟨d1E, d2E⟩ := E0_der H F.sep hσ hOK href hc
  have hS8 := ToP.Ssh_nonneg (B.gM / 8)
  have hC := C2k_nn H
  have hCC1 : 1 + C2k B * ToP.Ssh (B.gM / 8) ≤ CC B := by unfold CC; nlinarith [mul_nonneg hC hS8, mul_nonneg (by positivity : 0 ≤ 1 + C2k B * ToP.Ssh (B.gM / 8)) hS8]
  have hCC2 : (1 + C2k B * ToP.Ssh (B.gM / 8)) * (5 * ToP.Ssh (B.gM / 8)) ≤ CC B := by unfold CC; nlinarith [mul_nonneg hC hS8]
  set M' : Matrix {u : Lb (side M h) // LivN h c (P.rh (h + 1) / 2) u} {u // LivN h c (P.rh (h + 1) / 2) u} ℝ := Matrix.of fun a b => dv2 (P.E0 h y w c) a.1 b.1 with hM'
  set gZ : {u : Lb (side M h) // LivN h c (P.rh (h + 1) / 2) u} → ℝ := fun a => dv1 (P.E0 h y w c) a.1 with hgZ
  obtain ⟨s1, s2⟩ := solve (MiP.cubesT (n := side M (h + 1))) (cb := fun u : Lb (side M h) => cbL u) (fun q => by convert ((flucCoord (side M h)).2.2.2.2 q).2) Q.ct (P.fmK h σ y w 0) (P.grK h σ y w 0) (gr_fm H hσ hOK hS00 href).2.2
    (floorK H hσ hOK hS00 href F.kp F.h8 F.cH0 F.cH1 F.vac F.eV0 F.eV2 F.lf F.hR F.dl1 F.hε) (fun y₀ => (ceilK H hσ hOK hS00 href y₀).trans (mul_le_mul_of_nonneg_right hCC2 (Finset.sum_nonneg fun u _ => mul_self_nonneg _)))
    (fun u u' => (entK H hσ hOK hS00 href u u').trans (mul_le_mul_of_nonneg_right hCC1 (Real.exp_pos _).le)) (LivN h c (P.rh (h + 1) / 2)) M' gZ (fun a b => d2E a.1 b.1 a.2 b.2) (fun a => d1E a.1 a.2)
  set x : Lb (side M h) → ℝ := fun u => if hu : LivN h c (P.rh (h + 1) / 2) u then -(M'⁻¹ *ᵥ gZ) ⟨u, hu⟩ else 0 with hx
  have hSB : ∀ u, 0 ≤ SB P B K K₁ a₀ h σ u := fun u => by
    have h1 := G0_nn H; have h2 := EE1_nn F; have h3 := WH_nn σ a₀ u; have h4 := ToP.Ssh_nonneg a₀; have h5 := Q.K1; have h6 := H.K1; have h7 := TyR.pk_nn (P := P) (h + 1)
    unfold SB; positivity
  refine ⟨x, fun u hu => by rw [hx]; simp only [dif_neg hu], fun u => ?_, fun u hu => ?_, fun u => ?_⟩
  · by_cases hu : LivN h c (P.rh (h + 1) / 2) u
    · rw [hx]; simp only [dif_pos hu]
      rw [abs_neg]
      refine (s2 ⟨u, hu⟩).trans ?_
      have hK1 := H.K1
      have hpk := TyR.pk_nn (P := P) (h + 1)
      have hG := G0_nn H
      have hEE := EE1_nn F
      have hb : ∀ b : Lb (side M h), K₁ * Real.exp (-ν₁ * (dT (cbL u) (cbL b) : ℝ)) * |P.grK h σ y w 0 b| ≤ K₁ * (G0 B * (K * P.pk (h + 1))) * (Real.exp (-ν₁ * (dT (cbL u) (cbL b) : ℝ)) * WH σ a₀ b) + K₁ * EE1 P B K h * Real.exp (-a₀ * (dT (cbL u) (cbL b) : ℝ)) := fun b => by
        have h1 : |P.grK h σ y w 0 b| ≤ G0 B * (K * P.pk (h + 1)) * WH σ a₀ b + EE1 P B K h := by
          by_cases hbl : cbL b ∈ HO σ h
          · rw [dead_gr H σ y w 0 hbl, abs_zero]; have := WH_nn σ a₀ b; positivity
          · exact gr0_le F hσ hOK href Q.a0 (by linarith [Q.a2, Q.a0]) hbl
        have h2 : Real.exp (-ν₁ * (dT (cbL u) (cbL b) : ℝ)) ≤ Real.exp (-a₀ * (dT (cbL u) (cbL b) : ℝ)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [Q.a1, Q.a0]) (Nat.cast_nonneg _))
        have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg Q.K1.le (Real.exp_pos (-ν₁ * (dT (cbL u) (cbL b) : ℝ))).le)
        have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg Q.K1.le hEE)
        refine h3.trans ?_
        calc _ = K₁ * (G0 B * (K * P.pk (h + 1))) * (Real.exp (-ν₁ * (dT (cbL u) (cbL b) : ℝ)) * WH σ a₀ b) + K₁ * EE1 P B K h * Real.exp (-ν₁ * (dT (cbL u) (cbL b) : ℝ)) := by ring
          _ ≤ _ := add_le_add le_rfl h4
      refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h5 := mul_le_mul_of_nonneg_left (WH_conv σ Q.a0 Q.a1 u) (by have := Q.K1; positivity : 0 ≤ K₁ * (G0 B * (K * P.pk (h + 1))))
      have h6 := mul_le_mul_of_nonneg_left (labsum (M := M) (h := h) Q.a0 (cbL u)) (mul_nonneg Q.K1.le hEE)
      refine (add_le_add h5 h6).trans (le_of_eq ?_)
      unfold SB; ring
    · rw [hx]; simp only [dif_neg hu]; rw [abs_zero]; exact hSB u
  · rw [← s1 ⟨u, hu⟩]
    have h1 : ∑ u', P.fmK h σ y w 0 u u' * x u' = ∑ u' ∈ univ.filter (LivN h c (P.rh (h + 1) / 2)), P.fmK h σ y w 0 u u' * x u' :=
      (Finset.sum_subset (Finset.subset_univ _) fun u' _ hu' => by
        have : ¬ LivN h c (P.rh (h + 1) / 2) u' := fun h' => hu' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
        rw [hx]; simp only [dif_neg this, mul_zero]).symm
    rw [h1, Finset.sum_subtype (p := LivN h c (P.rh (h + 1) / 2)) (univ.filter (LivN h c (P.rh (h + 1) / 2))) (fun u => by simp) (fun u' => P.fmK h σ y w 0 u u' * x u')]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hx]; simp only [dif_pos b.2]
  · have hok := okS_of F hσ hOK href hc
    unfold RPar.sh1
    by_cases hu : LivN h c (P.rh (h + 1) / 2) u
    · rw [dif_pos ⟨hu, hok⟩, hx]; simp only [dif_pos hu]; rfl
    · rw [dif_neg fun h' => hu h'.1, hx]; simp only [dif_neg hu, ite_self]

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 30: the shift of the family -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {V : Cv} {A : RBase} {K cR η : ℝ} {h : ℕ} {ν₁ K₁ a₀ : ℝ}

/-- two components are not both near one site. -/
theorem two_near (hs : Sep P h) (hh : h < g.N) {σ : Fam g} (hσ : IsFam g σ) {c c' : Str g.p} (hc : c ∈ σ) (hc' : c' ∈ σ) {r r' : ℕ} (hr : r + r' ≤ 2 * P.rh (h + 1)) {x : Si (side M (h + 1))} (h1 : nrS (HO {c} h) r x) (h2 : nrS (HO {c'} h) r' x) : c = c' := by
  by_contra hne
  obtain ⟨z, hz, hd⟩ := h1
  obtain ⟨z', hz', hd'⟩ := h2
  have h3 := comp_far hs hh hσ hc hc' hne hz hz'
  have h4 := MiP.dT_tri z x z'
  rw [MiP.dT_comm z x] at h4; omega

/-- **the values of the shift of a family.** -/
theorem shf_val (F : Fl P B V A K cR η h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (u : Lb (side M h)) :
    (∀ c ∈ σ, nrS (HO {c} h) (P.rh (h + 1) / 2) (cbL u) → P.shf h σ y w u = P.sh1 h y w c u) ∧ ((∀ c ∈ σ, ¬ (LivN h c (P.rh (h + 1) / 2) u ∧ nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u))) → P.shf h σ y w u = 0) := by
  refine ⟨fun c hc hn => ?_, fun hn => Finset.sum_eq_zero fun c hc => sh1_zero (hn c hc)⟩
  unfold RPar.shf
  refine Finset.sum_eq_single c (fun c' hc' hne => sh1_zero fun h' => hne ?_) fun h' => absurd hc h'
  exact two_near F.sep F.al.hh hσ hc' hc (by omega) h'.2 hn

/-- **the size of the shift.** -/
theorem shf_le (F : Fl P B V A K cR η h) (Q : Lr B V ν₁ K₁ a₀) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y)
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) (u : Lb (side M h)) : |P.shf h σ y w u| ≤ SB P B K K₁ a₀ h σ u := by
  have H := F.al
  have hSB : 0 ≤ SB P B K K₁ a₀ h σ u := by
    have h1 := G0_nn H; have h2 := EE1_nn F; have h3 := WH_nn σ a₀ u; have h4 := ToP.Ssh_nonneg a₀; have h5 := Q.K1; have h6 := H.K1; have h7 := TyR.pk_nn (P := P) (h + 1)
    unfold SB; positivity
  by_cases hc : ∃ c ∈ σ, LivN h c (P.rh (h + 1) / 2) u ∧ nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u)
  · obtain ⟨c, hc, h1, h2⟩ := hc
    obtain ⟨x, -, x2, -, x4⟩ := resp F Q hσ hOK href hc
    rw [(shf_val F hσ u).1 c hc h1.2, x4 u, if_pos h2]
    exact x2 u
  · rw [(shf_val F hσ u).2 fun c hc' h' => hc ⟨c, hc', h'⟩, abs_zero]
    exact hSB

/-- the tiny number of the shift. -/
def Wt (P : RPar g) (K a₀ : ℝ) (h : ℕ) : ℝ := (P.p.ek h)⁻¹ * (K ^ 2 * P.pk (h + 1)) * Real.exp (-(a₀ / 6) * P.rh (h + 1))

/-- constants. -/
def Ce1 (B : Cs) (V : Cv) : ℝ := G0 B * (5 * ToP.Ssh (B.gM / 16)) + C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4)

theorem kp1 (F : Fl P B V A K cR η h) : 1 ≤ K ^ 2 * P.pk (h + 1) ∧ 1 ≤ (P.p.ek h)⁻¹ ∧ K * P.pk (h + 1) ≤ K ^ 2 * P.pk (h + 1) := by
  have hK := F.K1000
  have hpk : 1 ≤ P.pk (h + 1) := by unfold RPar.pk; exact one_le_pow₀ (by linarith [F.L1])
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hpk, ?_, ?_⟩
  · rw [F.eke, ← Real.exp_neg, neg_neg]; exact Real.one_le_exp (by linarith [F.L1])
  · have h0 : 0 ≤ K * P.pk (h + 1) := by positivity
    calc K * P.pk (h + 1) ≤ K * (K * P.pk (h + 1)) := le_mul_of_one_le_left h0 (by linarith)
      _ = _ := by ring

theorem EE1_W (F : Fl P B V A K cR η h) (Q : Lr B V ν₁ K₁ a₀) : EE1 P B K h ≤ Ce1 B V * Wt P K a₀ h := by
  have H := F.al
  obtain ⟨k1, k2, -⟩ := kp1 F
  have hG := G0_nn H; have hC1 := C1k_nn H
  have hS8 := ToP.Ssh_nonneg (B.gM / 8); have hS16 := ToP.Ssh_nonneg (B.gM / 16)
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hrh : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
  set E := Real.exp (-(a₀ / 6) * P.rh (h + 1)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : Real.exp (-(B.gM / 16) * P.rh (h + 1)) ≤ E := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [Q.a2, Q.a0]) hrh)
  have e2 : Real.exp (-(B.gM / 32) * P.rh (h + 1)) ≤ E := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [Q.a2, Q.a0]) hrh)
  have e3 : Real.exp (-(B.gM / 40) * P.rh (h + 1)) ≤ E := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [Q.a2, Q.a0]) hrh)
  have hD := F.dlt.trans (mul_le_mul_of_nonneg_left e3 F.CD0)
  have hkp := F.kp
  have hWd : Wt P K a₀ h = (P.p.ek h)⁻¹ * (K ^ 2 * P.pk (h + 1)) * E := rfl
  have w1 : K ^ 2 * P.pk (h + 1) * E ≤ Wt P K a₀ h := by
    calc K ^ 2 * P.pk (h + 1) * E ≤ (P.p.ek h)⁻¹ * (K ^ 2 * P.pk (h + 1) * E) := le_mul_of_one_le_left (by positivity) k2
      _ = _ := by rw [hWd]; ring
  have w2 : (P.p.ek h)⁻¹ * E ≤ Wt P K a₀ h := by
    rw [hWd, mul_right_comm]; exact le_mul_of_one_le_right (by positivity) k1
  unfold EE1 Ce1 tn
  have t1 : G0 B * (K ^ 2 * P.pk (h + 1) * (Real.exp (-(B.gM / 16) * P.rh (h + 1)) * (5 * ToP.Ssh (B.gM / 16)))) ≤ G0 B * (5 * ToP.Ssh (B.gM / 16)) * Wt P K a₀ h := by
    calc _ = G0 B * (5 * ToP.Ssh (B.gM / 16)) * (K ^ 2 * P.pk (h + 1) * Real.exp (-(B.gM / 16) * P.rh (h + 1))) := by ring
      _ ≤ G0 B * (5 * ToP.Ssh (B.gM / 16)) * (K ^ 2 * P.pk (h + 1) * E) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hkp.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left w1 (by positivity)
  have t2 : C1k B / P.p.ek h * ToP.Ssh (B.gM / 8) * (2 * DL P B h + 4 * Real.exp (-(B.gM / 32) * P.rh (h + 1))) ≤ C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4) * Wt P K a₀ h := by
    have hCD := F.CD0
    calc _ ≤ C1k B / P.p.ek h * ToP.Ssh (B.gM / 8) * (2 * (V.CD * E) + 4 * E) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C1k B * ToP.Ssh (B.gM / 8) * (2 * V.CD + 4) * ((P.p.ek h)⁻¹ * E) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w2 (by positivity)
  linarith

theorem Wt_pos (F : Fl P B V A K cR η h) (a₀ : ℝ) : 0 < Wt P K a₀ h := by have := F.kp; have := OnS.ek_pos P.p h F.al.C.B.e_pos; unfold Wt; positivity

/-- far from the held labels the nearness is tiny. -/
theorem WH_W (F : Fl P B V A K cR η h) (Q : Lr B V ν₁ K₁ a₀) {σ : Fam g} {u : Lb (side M h)} (hD : ∀ v : Lb (side M h), cbL v ∈ HO σ h → (P.rh (h + 1) : ℝ) / 3 ≤ dT (cbL v) (cbL u)) : K * P.pk (h + 1) * WH σ a₀ u ≤ 5 * ToP.Ssh (a₀ / 2) * Wt P K a₀ h := by
  obtain ⟨k1, k2, k3⟩ := kp1 F
  have hS := ToP.Ssh_nonneg (a₀ / 2)
  have h1 := WH_far σ Q.a0 hD
  have hkp := F.kp
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h F.al.C.B.e_pos
  have e1 : -(a₀ / 2) * ((P.rh (h + 1) : ℝ) / 3) = -(a₀ / 6) * P.rh (h + 1) := by ring
  rw [e1] at h1
  set E := Real.exp (-(a₀ / 6) * P.rh (h + 1)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hWd : Wt P K a₀ h = (P.p.ek h)⁻¹ * (K ^ 2 * P.pk (h + 1)) * E := rfl
  have w1 : K ^ 2 * P.pk (h + 1) * E ≤ Wt P K a₀ h := by
    calc K ^ 2 * P.pk (h + 1) * E ≤ (P.p.ek h)⁻¹ * (K ^ 2 * P.pk (h + 1) * E) := le_mul_of_one_le_left (by positivity) k2
      _ = _ := by rw [hWd]; ring
  have hKpk : 0 ≤ K * P.pk (h + 1) := by have := F.al.K1; have := TyR.pk_nn (P := P) (h + 1); positivity
  calc _ ≤ K * P.pk (h + 1) * (E * (5 * ToP.Ssh (a₀ / 2))) := mul_le_mul_of_nonneg_left h1 hKpk
    _ ≤ K ^ 2 * P.pk (h + 1) * (E * (5 * ToP.Ssh (a₀ / 2))) := mul_le_mul_of_nonneg_right k3 (by positivity)
    _ = 5 * ToP.Ssh (a₀ / 2) * (K ^ 2 * P.pk (h + 1) * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left w1 (by positivity)

/-- the constants of the claims. -/
def Csf (B : Cs) (V : Cv) (K₁ a₀ : ℝ) : ℝ := K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh (a₀ / 2)) + Ce1 B V)
def Csm (B : Cs) (V : Cv) (K₁ a₀ : ℝ) : ℝ := K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀) + Ce1 B V)
def Cfin (B : Cs) (V : Cv) (K₁ a₀ : ℝ) : ℝ := CC B * (5 * ToP.Ssh (B.gM / 8)) * Csf B V K₁ a₀ + CC B * (5 * ToP.Ssh (B.gM / 16)) * Csm B V K₁ a₀ + (G0 B * (5 * ToP.Ssh (a₀ / 2)) + Ce1 B V) + CC B * K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀) * (5 * ToP.Ssh (a₀ / 2)) + Ce1 B V * (5 * ToP.Ssh (B.gM / 8))) +
  16 * (K₁ * (5 * ToP.Ssh a₀) * Ce1 B V) + 1

theorem Ce1_nn (F : Fl P B V A K cR η h) : 0 ≤ Ce1 B V := by
  have hG := G0_nn F.al; have hC1 := C1k_nn F.al; have := ToP.Ssh_nonneg (B.gM / 8); have := ToP.Ssh_nonneg (B.gM / 16); have := F.CD0
  unfold Ce1; positivity

/-- **the first order after the shift is tiny.** -/
theorem shf_eq (F : Fl P B V A K cR η h) (Q : Lr B V ν₁ K₁ a₀) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y)
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {u : Lb (side M h)} (hu : cbL u ∉ HO σ h) :
    |P.grK h σ y w 0 u + ∑ u', P.fmK h σ y w 0 u u' * P.shf h σ y w u'| ≤ Cfin B V K₁ a₀ * Wt P K a₀ h := by
  have H := F.al
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hgM := H.C.B.hg
  have hS8 := ToP.Ssh_nonneg (B.gM / 8); have hS16 := ToP.Ssh_nonneg (B.gM / 16); have hSa := ToP.Ssh_nonneg a₀; have hSa2 := ToP.Ssh_nonneg (a₀ / 2)
  have hC := C2k_nn H
  have hG := G0_nn H; have hCe := Ce1_nn F; have hW := Wt_pos F a₀; have hEE := EE1_nn F; have hEW := EE1_W F Q; have hK1 := Q.K1
  have hCC0 : 0 ≤ CC B := by unfold CC; positivity
  have hCC1 : 1 + C2k B * ToP.Ssh (B.gM / 8) ≤ CC B := by unfold CC; nlinarith [mul_nonneg hC hS8, mul_nonneg (by positivity : 0 ≤ 1 + C2k B * ToP.Ssh (B.gM / 8)) hS8]
  have hKpk : 0 ≤ K * P.pk (h + 1) := by have := H.K1; have := TyR.pk_nn (P := P) (h + 1); positivity
  have hent : ∀ u u', |P.fmK h σ y w 0 u u'| ≤ CC B * Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) := fun u u' => (entK H hσ hOK hS00 href u u').trans (mul_le_mul_of_nonneg_right hCC1 (Real.exp_pos _).le)
  have hCsf : 0 ≤ Csf B V K₁ a₀ := by unfold Csf; positivity
  have hCsm : 0 ≤ Csm B V K₁ a₀ := by unfold Csm; positivity
  -- the shift far from the held labels, and in general
  have hfar : ∀ u' : Lb (side M h), (∀ v : Lb (side M h), cbL v ∈ HO σ h → (P.rh (h + 1) : ℝ) / 3 ≤ dT (cbL v) (cbL u')) → SB P B K K₁ a₀ h σ u' ≤ Csf B V K₁ a₀ * Wt P K a₀ h := fun u' hD => by
    have h1 := mul_le_mul_of_nonneg_left (WH_W F Q hD) hG
    unfold SB Csf
    calc _ ≤ K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh (a₀ / 2) * Wt P K a₀ h) + Ce1 B V * Wt P K a₀ h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  by_cases hA : ∃ c ∈ σ, nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u)
  · -- a label near a component
    obtain ⟨c, hc, hcu⟩ := hA
    obtain ⟨x, x1, x2, x3, x4⟩ := resp F Q hσ hOK href hc
    have hcu2 : nrS (HO {c} h) (P.rh (h + 1) / 2) (cbL u) := nrS_mono (by omega) hcu
    have huZ : LivN h c (P.rh (h + 1) / 2) u := ⟨fun h' => hu ((mem_HOu hσ H.hh _).2 ⟨c, hc, h'⟩), hcu2⟩
    have e1 : P.grK h σ y w 0 u + ∑ u', P.fmK h σ y w 0 u u' * P.shf h σ y w u' = ∑ u', P.fmK h σ y w 0 u u' * (P.shf h σ y w u' - x u') := by
      have := x3 u huZ
      rw [Finset.sum_congr rfl fun u' _ => mul_sub _ _ _, Finset.sum_sub_distrib, this]; ring
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    -- one label
    have hone : ∀ u', |P.fmK h σ y w 0 u u' * (P.shf h σ y w u' - x u')| ≤ CC B * (Csf B V K₁ a₀ * Wt P K a₀ h) * Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) + CC B * (Csm B V K₁ a₀ * Wt P K a₀ h) * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ)) := fun u' => by
      have hE8 := Real.exp_pos (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)); have hE16 := Real.exp_pos (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ))
      have p1 : 0 ≤ CC B * (Csf B V K₁ a₀ * Wt P K a₀ h) * Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) := by positivity
      have p2 : 0 ≤ CC B * (Csm B V K₁ a₀ * Wt P K a₀ h) * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ)) := by positivity
      rw [abs_mul]
      by_cases hZ : LivN h c (P.rh (h + 1) / 2) u'
      · by_cases hcut : nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u')
        · rw [(shf_val F hσ u').1 c hc hZ.2, x4 u', if_pos hcut, sub_self, abs_zero, mul_zero]; linarith
        · have e2 : P.shf h σ y w u' - x u' = -x u' := by rw [(shf_val F hσ u').1 c hc hZ.2, x4 u', if_neg hcut, zero_sub]
          rw [e2, abs_neg]
          have h1 : |x u'| ≤ Csf B V K₁ a₀ * Wt P K a₀ h := (x2 u').trans (hfar u' fun v hv => by
            obtain ⟨c', hc', hv'⟩ := (mem_HOu hσ H.hh _).1 hv
            have h2 : P.rh (h + 1) ≤ 3 * dT (cbL v) (cbL u') := by
              by_cases hcc : c' = c
              · subst hcc
                by_contra h3
                exact hcut ⟨_, hv', by rw [MiP.dT_comm]; omega⟩
              · by_contra h3
                exact hcc (two_near F.sep H.hh hσ hc' hc (r := P.rh (h + 1)) (r' := P.rh (h + 1) / 2) (by omega) ⟨_, hv', by rw [MiP.dT_comm]; omega⟩ hZ.2)
            have : (P.rh (h + 1) : ℝ) ≤ 3 * dT (cbL v) (cbL u') := by exact_mod_cast h2
            linarith)
          have h2 := mul_le_mul (hent u u') h1 (abs_nonneg _) (by positivity)
          refine h2.trans ((le_of_eq (by ring)).trans (le_add_of_nonneg_right p2))
      · rw [x1 u' hZ, sub_zero]
        by_cases hz : ∃ c' ∈ σ, LivN h c' (P.rh (h + 1) / 2) u' ∧ nrS (HO {c'} h) (P.rh (h + 1) / 3) (cbL u')
        · obtain ⟨c', hc', h1, h2⟩ := hz
          have hne : c ≠ c' := fun e => hZ (by rw [e]; exact h1)
          have hd : P.rh (h + 1) ≤ dT (cbL u) (cbL u') := by
            obtain ⟨z, hz, hd⟩ := hcu; obtain ⟨z', hz', hd'⟩ := h2
            have h3 := comp_far F.sep H.hh hσ hc hc' hne hz hz'
            have h4 := MiP.dT_tri z (cbL u) z'; have h5 := MiP.dT_tri (cbL u) (cbL u') z'
            rw [MiP.dT_comm z (cbL u)] at h4; omega
          have hd' : (P.rh (h + 1) : ℝ) ≤ dT (cbL u) (cbL u') := by exact_mod_cast hd
          obtain ⟨k1, k2, k3⟩ := kp1 F
          have hrh : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
          have h3 : SB P B K K₁ a₀ h σ u' ≤ K₁ * (5 * ToP.Ssh a₀) * (G0 B * (K * P.pk (h + 1)) * (5 * ToP.Ssh a₀) + Ce1 B V * Wt P K a₀ h) := by
            unfold SB
            exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (WH_le σ Q.a0 u') (by positivity)) hEW) (by positivity)
          have h4 : Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) ≤ Real.exp (-(a₀ / 6) * P.rh (h + 1)) * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ)) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
            have h5 : a₀ / 6 * P.rh (h + 1) ≤ B.gM / 16 * dT (cbL u) (cbL u') := mul_le_mul (by linarith [Q.a2, Q.a0]) hd' hrh (by positivity)
            linarith
          have hE0 := Real.exp_pos (-(a₀ / 6) * (P.rh (h + 1) : ℝ))
          have hE1 : Real.exp (-(a₀ / 6) * (P.rh (h + 1) : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (by linarith [Q.a0] : 0 ≤ a₀ / 6) hrh; linarith)
          have hWd : Wt P K a₀ h = (P.p.ek h)⁻¹ * (K ^ 2 * P.pk (h + 1)) * Real.exp (-(a₀ / 6) * P.rh (h + 1)) := rfl
          have hkp := F.kp
          have w1 : K * P.pk (h + 1) * Real.exp (-(a₀ / 6) * P.rh (h + 1)) ≤ Wt P K a₀ h := by
            rw [hWd, mul_assoc (P.p.ek h)⁻¹]
            exact (mul_le_mul_of_nonneg_right k3 hE0.le).trans (le_mul_of_one_le_left (by positivity) k2)
          have h6 : SB P B K K₁ a₀ h σ u' * Real.exp (-(a₀ / 6) * P.rh (h + 1)) ≤ Csm B V K₁ a₀ * Wt P K a₀ h := by
            refine (mul_le_mul_of_nonneg_right h3 hE0.le).trans ?_
            calc _ = K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀) * (K * P.pk (h + 1) * Real.exp (-(a₀ / 6) * P.rh (h + 1))) + Ce1 B V * (Wt P K a₀ h * Real.exp (-(a₀ / 6) * P.rh (h + 1)))) := by ring
              _ ≤ K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀) * Wt P K a₀ h + Ce1 B V * Wt P K a₀ h) :=
                mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left w1 (by positivity)) (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hW.le hE1) hCe)) (by positivity)
              _ = _ := by unfold Csm; ring
          have hSBn : 0 ≤ SB P B K K₁ a₀ h σ u' := (abs_nonneg _).trans (shf_le F Q hσ hOK href u')
          have h7 := mul_le_mul ((hent u u').trans (mul_le_mul_of_nonneg_left h4 hCC0)) (shf_le F Q hσ hOK href u') (abs_nonneg _) (by positivity)
          refine h7.trans (le_trans ?_ (le_add_of_nonneg_left p1))
          calc _ = CC B * (SB P B K K₁ a₀ h σ u' * Real.exp (-(a₀ / 6) * P.rh (h + 1))) * Real.exp (-(B.gM / 16) * (dT (cbL u) (cbL u') : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hCC0) hE16.le
        · rw [(shf_val F hσ u').2 fun c' hc' h' => hz ⟨c', hc', h'⟩, abs_zero, mul_zero]; linarith
    refine (Finset.sum_le_sum fun u' _ => hone u').trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (labsum (M := M) (h := h) (by positivity : 0 < B.gM / 8) (cbL u)) (by positivity : 0 ≤ CC B * (Csf B V K₁ a₀ * Wt P K a₀ h))
    have h2 := mul_le_mul_of_nonneg_left (labsum (M := M) (h := h) (by positivity : 0 < B.gM / 16) (cbL u)) (by positivity : 0 ≤ CC B * (Csm B V K₁ a₀ * Wt P K a₀ h))
    refine (add_le_add h1 h2).trans ?_
    have h3 : 0 ≤ ((G0 B * (5 * ToP.Ssh (a₀ / 2)) + Ce1 B V) + CC B * K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀) * (5 * ToP.Ssh (a₀ / 2)) + Ce1 B V * (5 * ToP.Ssh (B.gM / 8))) + 16 * (K₁ * (5 * ToP.Ssh a₀) * Ce1 B V) + 1) * Wt P K a₀ h := by positivity
    unfold Cfin
    linarith
  · -- a label far from all components
    have hD : ∀ v : Lb (side M h), cbL v ∈ HO σ h → (P.rh (h + 1) : ℝ) / 3 ≤ dT (cbL v) (cbL u) := fun v hv => by
      obtain ⟨c', hc', hv'⟩ := (mem_HOu hσ H.hh _).1 hv
      have h2 : P.rh (h + 1) ≤ 3 * dT (cbL v) (cbL u) := by
        by_contra h3
        exact hA ⟨c', hc', _, hv', by rw [MiP.dT_comm]; omega⟩
      have : (P.rh (h + 1) : ℝ) ≤ 3 * dT (cbL v) (cbL u) := by exact_mod_cast h2
      linarith
    have h0 := WH_W F Q hD
    have h1 : |P.grK h σ y w 0 u| ≤ (G0 B * (5 * ToP.Ssh (a₀ / 2)) + Ce1 B V) * Wt P K a₀ h := by
      refine (gr0_le F hσ hOK href Q.a0 (by linarith [Q.a2, Q.a0]) hu).trans ?_
      have := mul_le_mul_of_nonneg_left h0 hG
      linarith
    have h2 : |∑ u', P.fmK h σ y w 0 u u' * P.shf h σ y w u'| ≤ CC B * K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀) * (5 * ToP.Ssh (a₀ / 2)) + Ce1 B V * (5 * ToP.Ssh (B.gM / 8))) * Wt P K a₀ h := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hone : ∀ u', |P.fmK h σ y w 0 u u' * P.shf h σ y w u'| ≤ CC B * (K₁ * (5 * ToP.Ssh a₀)) * (G0 B * (K * P.pk (h + 1))) * (Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) * WH σ a₀ u') + CC B * (K₁ * (5 * ToP.Ssh a₀)) * EE1 P B K h * Real.exp (-(B.gM / 8) * (dT (cbL u) (cbL u') : ℝ)) := fun u' => by
        rw [abs_mul]
        refine (mul_le_mul (hent u u') (shf_le F Q hσ hOK href u') (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
        unfold SB; ring
      refine (Finset.sum_le_sum fun u' _ => hone u').trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h3 := mul_le_mul_of_nonneg_left (WH_conv σ Q.a0 (by linarith [Q.a2, Q.a0] : 2 * a₀ ≤ B.gM / 8) u) (by positivity : 0 ≤ CC B * (K₁ * (5 * ToP.Ssh a₀)) * (G0 B * (K * P.pk (h + 1))))
      have h4 := mul_le_mul_of_nonneg_left (labsum (M := M) (h := h) (by positivity : 0 < B.gM / 8) (cbL u)) (by positivity : 0 ≤ CC B * (K₁ * (5 * ToP.Ssh a₀)) * EE1 P B K h)
      refine (add_le_add h3 h4).trans ?_
      have h5 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ CC B * (K₁ * (5 * ToP.Ssh a₀)) * G0 B * (5 * ToP.Ssh a₀))
      have h6 := mul_le_mul_of_nonneg_left hEW (by positivity : 0 ≤ CC B * (K₁ * (5 * ToP.Ssh a₀)) * (5 * ToP.Ssh (B.gM / 8)))
      linarith
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : 0 ≤ (CC B * (5 * ToP.Ssh (B.gM / 8)) * Csf B V K₁ a₀ + CC B * (5 * ToP.Ssh (B.gM / 16)) * Csm B V K₁ a₀ + 16 * (K₁ * (5 * ToP.Ssh a₀) * Ce1 B V) + 1) * Wt P K a₀ h := by positivity
    unfold Cfin
    linarith

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 31: the gradient at the shift -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean
namespace ShQ

noncomputable section

open NewLeanP5 (cd dT)
open AdS (foF Cm8 Rf rhoC pw_step C7 Nr ang cuR pB Lcs Ltt heldL liv Gd)

attribute [local implicit_reducible] side

section
variable {L : Type} [Fintype L]

theorem d2_symm {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {a : L → ℂ} (ha : a ∈ U) (u u' : L) : d2 Φ a u u' = d2 Φ a u' u :=
  second_derivative_symmetric_of_eventually (f' := fderiv ℂ Φ) ((hU.eventually_mem ha).mono fun v hv => (hΦ.differentiableAt (hU.mem_nhds hv)).hasFDerivAt) ((hol2 hU hΦ).differentiableAt (hU.mem_nhds ha)).hasFDerivAt _ _

/-- the gradient along a complex line. -/
theorem d1_line {Φ : (L → ℂ) → ℂ} {U : Set (L → ℂ)} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (a b : L → ℂ) (u : L) {t : ℂ} (ht : a + t • b ∈ U) :
    HasDerivAt (fun t : ℂ => d1 Φ (a + t • b) u) (∑ v, b v * d2 Φ (a + t • b) v u) t := by
  have h1 : HasDerivAt (fun t : ℂ => a + t • b) b t := by simpa using ((hasDerivAt_id t).smul_const b).const_add a
  have h2 := ((hol2 hU hΦ).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  have h4 := (ContinuousLinearMap.apply ℂ ℂ (Pi.single u 1 : L → ℂ)).hasFDerivAt.comp_hasDerivAt t h3
  refine h4.congr_deriv ?_
  have h5 := lin_exp ((ContinuousLinearMap.apply ℂ ℂ (Pi.single u 1 : L → ℂ)).comp (fderiv ℂ (fderiv ℂ Φ) (a + t • b))) b
  exact h5
end

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {V : Cv} {A : RBase} {K cR η : ℝ} {h : ℕ} {ν₁ K₁ a₀ : ℝ}

/-- **the terms of higher order in the shift.** -/
theorem gr_rem (F : Fl P B V A K cR η h) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M h)} (hOK : P.OKw K σ w (g.N - h) h y)
    (href : ∀ z, NrL P h σ z → ∃ (lam : Si (side M h) → ℝ) (F : FF M g.N), Rz P B K cR h (SysPt _) (fun _ => y) z lam fun _ => F) {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1) / 8) {u : Lb (side M h)} (hu : cbL u ∉ HO σ h) :
    |P.grK h σ y w S u - (P.grK h σ y w 0 u + ∑ u', P.fmK h σ y w 0 u u' * S u')| ≤ C1k B * ToP.Ssh (B.gM / 8) / (2 * B.ρ ^ 2) * (K ^ 4 * P.pk (h + 1) ^ 2 * P.p.ek h) := by
  have H := F.al
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hgM := H.C.B.hg
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hρ := H.Q.rho
  have hC := C1k_nn H
  have hkp := F.kp
  have h8 := F.h8
  have hSb : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1) := fun u => (hS u).trans (by linarith)
  obtain ⟨lam, Fr, R⟩ := href _ (live_nr hu)
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  set r₁ : ℝ := B.ρ / P.p.ek h with hr₁
  have hr0 : 0 < r₁ := by positivity
  set b₀ := bs P h σ y w 0 (cbL u) (rr P h + 8) with hb₀
  set b : Lb (side M h) → ℂ := fun v => if v ∈ Lv P h σ (cbL u) (rr P h + 8) then (S v : ℂ) else 0 with hb
  have hbS : bs P h σ y w S (cbL u) (rr P h + 8) = b₀ + (1 : ℂ) • b := funext fun v => by
    rw [one_smul, Pi.add_apply, hb₀, hb]; simp only
    unfold bs Lcs Lv
    by_cases h1 : dT (cbL v) (cbL u) ≤ rr P h + 8
    · by_cases h2 : cbL v ∈ HO σ h
      · rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2, if_neg (show ¬ v ∈ {u' : Lb (side M h) | cbL u' ∉ HO σ h ∧ dT (cbL u') (cbL u) ≤ rr P h + 8} from fun h' => h'.1 h2), add_zero]
      · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2, if_pos (show v ∈ {u' : Lb (side M h) | cbL u' ∉ HO σ h ∧ dT (cbL u') (cbL u) ≤ rr P h + 8} from ⟨h2, h1⟩), Pi.zero_apply, Complex.ofReal_zero, zero_add]
    · rw [if_neg h1, if_neg h1, if_neg fun h' => h1 h'.2, add_zero]
  have hbn : ∀ v, ‖b v‖ ≤ K ^ 2 * P.pk (h + 1) / 8 := fun v => by
    rw [hb]; simp only
    split_ifs
    · rw [AdS.nr]; exact hS v
    · rw [norm_zero]; positivity
  have hb0n : ∀ v, ‖b₀ v‖ ≤ r₁ / 4 := fun v => (bs_le H hOK hS00 (live_nr hu) v).1.trans (by linarith)
  set T : ℝ := 2 * r₁ / (K ^ 2 * P.pk (h + 1)) with hT
  have hT0 : 0 < T := by positivity
  have hT2 : 2 ≤ T := by rw [hT, le_div_iff₀ hkp]; linarith
  have hTb : T * (K ^ 2 * P.pk (h + 1) / 8) = r₁ / 4 := by
    rw [hT]
    generalize K ^ 2 * P.pk (h + 1) = Kp at hkp
    field_simp; norm_num
  have hin : ∀ (t : ℂ), ‖t‖ ≤ T → ∀ v, ‖(b₀ + t • b) v‖ ≤ r₁ / 2 := fun t ht v => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul ht (hbn v) (norm_nonneg _) hT0.le
    rw [hTb] at this
    linarith [hb0n v]
  have hball : ∀ t : ℂ, t ∈ Metric.ball (0 : ℂ) (2 * T) → b₀ + t • b ∈ Metric.ball (0 : Lb (side M h) → ℂ) (2 * B.ρ / P.p.ek h) := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢
    have h1 : ‖b₀ + t • b‖ ≤ 3 / 4 * r₁ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun v => by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul ht.le (hbn v) (norm_nonneg _) (by positivity)
      have h2 : 2 * T * (K ^ 2 * P.pk (h + 1) / 8) = r₁ / 2 := by rw [mul_assoc, hTb]; ring
      rw [h2] at this
      linarith [hb0n v]
    rw [mul_div_assoc]; linarith
  -- one cube
  have hone : ∀ q ∈ Bq P h u, ‖d1 (TA P.p h (P.s h) Fr lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) (b₀ + (1 : ℂ) • b) u - d1 (TA P.p h (P.s h) Fr lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) b₀ u -
      ∑ v, b v * d2 (TA P.p h (P.s h) Fr lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) b₀ v u‖ ≤ C1k B / (2 * B.ρ ^ 2) * (K ^ 4 * P.pk (h + 1) ^ 2 * P.p.ek h) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u) := fun q hq => by
    have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
    obtain ⟨xq, hxq⟩ := MiP.fib_ne (M := M) (show h + 1 ≤ g.N from H.hh) q
    obtain ⟨t1, t2⟩ := TT H.C H.Q H.τ1 (AdS.sysPt_h (g := g) (h + 1) H.C.hg') (rf_N H R.rf) lam (by positivity : 0 ≤ B.gM / 2) H.CE0 H.hE (z := cbL u) (q := q) (r := rr P h) (by unfold rr; omega)
    have hol := (t1 ω₀).1
    have hline := fun t (ht : t ∈ Metric.ball (0 : ℂ) (2 * T)) => d1_line Metric.isOpen_ball hol b₀ b u (hball t ht)
    have h1 := tay1 (s := SysPt (Si (side M g.N))) (f := fun t _ => d1 (TA P.p h (P.s h) Fr lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) (b₀ + t • b) u) (T := T) (T₁ := 2 * T) hT2 (by linarith)
      (fun _ t ht => (hline t ht).differentiableAt.differentiableWithinAt) (x := xq) (B := cD1 B.CE B.ρ / P.p.ek h * dc (B.gM / 2) (n := side M h) q u ^ 2) (fun t ht => (t2 xq hxq _ (hin t ht)).1 u)
    have h2 := h1.norm_le ω₀
    have h3 := (hline 0 (Metric.mem_ball_self (by positivity))).deriv
    rw [h3, zero_smul, add_zero] at h2
    refine h2.trans (le_of_eq ?_)
    rw [hT, hr₁]; unfold C1k
    field_simp
  -- the sum
  have e1 := gr_ref H hσ hOK hSb href hu R
  have e2 := gr_ref H hσ hOK hS00 href hu R
  rw [← hb₀] at e2
  have e3 : ∑ u', P.fmK h σ y w 0 u u' * S u' = (∑ q ∈ Bq P h u, ∑ v, b v * d2 (TA P.p h (P.s h) Fr lam (cbL u) (rr P h) (P.rh (h + 1) / 4) q) b₀ v u).re := by
    rw [Finset.sum_comm, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : cbL v ∈ HO σ h
    · have h1 : P.fmK h σ y w 0 u v = 0 := by
        unfold RPar.fmK; rw [Matrix.of_apply, if_pos (Or.inr hv), if_neg fun e => hu (by rw [e]; exact hv)]
      have h2 : b v = 0 := by rw [hb]; simp only; rw [if_neg fun h' => h'.1 hv]
      rw [h1, h2, zero_mul]; simp
    · rw [(gr_fm H hσ hOK hS00 href).2.1 u v hu hv, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
      rw [(eQ_der H hOK hS00 (live_nr hu) R hq1).2.2 u v]
      by_cases hv2 : dT (cbL v) (cbL u) ≤ rr P h + 8
      · have hvL : v ∈ Lv P h σ (cbL u) (rr P h + 8) := ⟨hv, hv2⟩
        have huL : u ∈ Lv P h σ (cbL u) (rr P h + 8) := ⟨hu, by rw [MiP.dT_self]; exact Nat.zero_le _⟩
        have h2 : b v = (S v : ℂ) := by rw [hb]; simp only; rw [if_pos hvL]
        obtain ⟨t1, -⟩ := TT H.C H.Q H.τ1 (AdS.sysPt_h (g := g) (h + 1) H.C.hg') (rf_N H R.rf) lam (by positivity : 0 ≤ B.gM / 2) H.CE0 H.hE (z := cbL u) (q := q) (r := rr P h) (by unfold rr; omega)
        have hb0ball : b₀ ∈ Metric.ball (0 : Lb (side M h) → ℂ) (2 * B.ρ / P.p.ek h) := by have := hball 0 (Metric.mem_ball_self (by positivity)); rwa [zero_smul, add_zero] at this
        rw [if_pos ⟨huL, hvL⟩, h2, Complex.re_ofReal_mul, d2_symm Metric.isOpen_ball (t1 ω₀).1 hb0ball u v, mul_comm]
      · have h2 : b v = 0 := by rw [hb]; simp only; rw [if_neg fun h' => hv2 h'.2]
        rw [if_neg fun h' => hv2 h'.2.2, h2, zero_mul, zero_mul, Complex.zero_re]
  rw [e1, e2, e3, hbS, ← Complex.add_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine le_trans (b := ∑ q ∈ Bq P h u, C1k B / (2 * B.ρ ^ 2) * (K ^ 4 * P.pk (h + 1) ^ 2 * P.p.ek h) * (dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u)) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)) ?_
  · refine le_trans (le_of_eq ?_) (hone q hq)
    congr 1; ring
  · rw [← Finset.mul_sum]
    have h1 := conv2 (n := side M h) (gL := B.gM / 2) (by positivity) u u
    rw [show B.gM / 2 / 4 = B.gM / 8 by ring, MiP.dT_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h1
    have h2 : ∑ q ∈ Bq P h u, dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u ≤ ∑ q, dc (B.gM / 2) (n := side M h) q u * dc (B.gM / 2) (n := side M h) q u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by unfold dc; positivity
    refine (mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)).trans (le_of_eq (by ring))

end
end ShQ
end PaperLean

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! # Part 32: the statements `ShiftBd` and `GradBd` -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical Topology

namespace PaperLean

noncomputable section

open NewLeanP5 (cd dT)
open ShQ

attribute [local implicit_reducible] side

namespace ShQ

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {B : Cs} {V : Cv} {A : RBase} {K cR η : ℝ} {h : ℕ} {ν₁ K₁ a₀ : ℝ}

/-- the constants of the linear response exist. -/
theorem lrs {δ Mc : ℝ} {m τ₁ ρv : ℝ} (C : Cls δ Mc B V m τ₁ ρv) : ∃ ν₁ K₁ a₀ : ℝ, Lr B V ν₁ K₁ a₀ := by
  have hgM := C.hgM
  have hC2 : 0 ≤ C2k B := by have := C.CE1; have := C.ρ0; unfold C2k cD2; positivity
  have hS := ToP.Ssh_nonneg (B.gM / 8)
  have h1 : 1 ≤ CC B := by unfold CC; exact one_le_mul_of_one_le_of_one_le (by have := mul_nonneg hC2 hS; linarith) (by linarith)
  obtain ⟨ν₁, K₁, k1, k2, k3⟩ := ctp (c := V.cH / 2 / 2) (C := CC B) (ν₀ := B.gM / 8) (by have := C.cH0; positivity) (by have := C.cH1; have := C.cH0; linarith) (by positivity)
  refine ⟨ν₁, K₁, min (ν₁ / 2) (B.gM / 16), k3, k2, lt_min (by positivity) (by positivity), ?_, ?_⟩
  · have := min_le_left (ν₁ / 2) (B.gM / 16); linarith
  · have := min_le_right (ν₁ / 2) (B.gM / 16); linarith

/-- the tiny number against the rate of the flow. -/
theorem Wt_le (F : Fl P B V A K cR η h) (ha : 0 < a₀) (hγ : 4 * A.γ ≤ a₀) (hK : 36 ≤ a₀ * K) {Cf : ℝ} (hC0 : 0 ≤ Cf) (hη : Cf * K ^ 2 * η ≤ 1) : Cf * Wt P K a₀ h ≤ Real.exp (-(A.γ / 5) * P.rh (h + 1)) := by
  have hL := F.L1
  have hr := F.rlo
  have hγ0 := F.ok.γ_pos
  set LL := P.LL (h + 1) with hLL
  have hpk : P.pk (h + 1) = LL ^ 8 := rfl
  have h1 : (P.p.ek h)⁻¹ = Real.exp LL := by rw [F.eke, ← Real.exp_neg, neg_neg]
  have h2 : Real.exp LL * Real.exp (-(a₀ / 6) * P.rh (h + 1)) ≤ Real.exp (-(LL / 4)) * Real.exp (-(A.γ / 5) * P.rh (h + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hrh : 0 ≤ (P.rh (h + 1) : ℝ) := Nat.cast_nonneg _
    have h3 : a₀ / 9 * (K * LL) ≤ a₀ / 9 * P.rh (h + 1) := mul_le_mul_of_nonneg_left hr (by positivity)
    have h4 : 4 * LL ≤ a₀ / 9 * (K * LL) := by
      have := mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ LL); linarith
    have h5 : a₀ / 9 * (P.rh (h + 1) : ℝ) ≤ (a₀ / 6 - A.γ / 5) * P.rh (h + 1) := mul_le_mul_of_nonneg_right (by linarith) hrh
    linarith
  have h6 : LL ^ 8 * Real.exp (-(LL / 4)) ≤ η := by
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num : 8 ≤ 100)) (Real.exp_pos _).le) F.sm
  have hE := Real.exp_pos (-(A.γ / 5) * (P.rh (h + 1) : ℝ))
  have hLL0 : 0 ≤ LL := by linarith
  have hX : 0 ≤ Cf * K ^ 2 * LL ^ 8 := by positivity
  unfold Wt
  rw [h1, hpk]
  calc Cf * (Real.exp LL * (K ^ 2 * LL ^ 8) * Real.exp (-(a₀ / 6) * P.rh (h + 1))) = Cf * K ^ 2 * LL ^ 8 * (Real.exp LL * Real.exp (-(a₀ / 6) * P.rh (h + 1))) := by ring
    _ ≤ Cf * K ^ 2 * LL ^ 8 * (Real.exp (-(LL / 4)) * Real.exp (-(A.γ / 5) * P.rh (h + 1))) := mul_le_mul_of_nonneg_left h2 hX
    _ = Cf * K ^ 2 * (LL ^ 8 * Real.exp (-(LL / 4))) * Real.exp (-(A.γ / 5) * P.rh (h + 1)) := by ring
    _ ≤ Cf * K ^ 2 * η * Real.exp (-(A.γ / 5) * P.rh (h + 1)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by positivity)) hE.le
    _ ≤ 1 * Real.exp (-(A.γ / 5) * P.rh (h + 1)) := mul_le_mul_of_nonneg_right hη hE.le
    _ = _ := one_mul _

theorem Cfin_nn (F : Fl P B V A K cR η h) (Q : Lr B V ν₁ K₁ a₀) : 0 ≤ Cfin B V K₁ a₀ ∧ 16 * (K₁ * (5 * ToP.Ssh a₀) * Ce1 B V) ≤ Cfin B V K₁ a₀ ∧ Ce1 B V ≤ Cfin B V K₁ a₀ := by
  have hG := G0_nn F.al; have hCe := Ce1_nn F; have hK1 := Q.K1; have hC := C2k_nn F.al
  have hS8 := ToP.Ssh_nonneg (B.gM / 8); have hS16 := ToP.Ssh_nonneg (B.gM / 16); have hSa := ToP.Ssh_nonneg a₀; have hSa2 := ToP.Ssh_nonneg (a₀ / 2)
  have hCC0 : 0 ≤ CC B := by unfold CC; positivity
  have hCsf : 0 ≤ Csf B V K₁ a₀ := by unfold Csf; positivity
  have hCsm : 0 ≤ Csm B V K₁ a₀ := by unfold Csm; positivity
  have t1 : 0 ≤ CC B * (5 * ToP.Ssh (B.gM / 8)) * Csf B V K₁ a₀ := by positivity
  have t2 : 0 ≤ CC B * (5 * ToP.Ssh (B.gM / 16)) * Csm B V K₁ a₀ := by positivity
  have t3 : 0 ≤ G0 B * (5 * ToP.Ssh (a₀ / 2)) := by positivity
  have t4 : 0 ≤ CC B * K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀) * (5 * ToP.Ssh (a₀ / 2)) + Ce1 B V * (5 * ToP.Ssh (B.gM / 8))) := by positivity
  have t5 : 0 ≤ 16 * (K₁ * (5 * ToP.Ssh a₀) * Ce1 B V) := by positivity
  unfold Cfin
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **the shift: all claims.** -/
theorem shift_core (F : Fl P B V A K cR η h) (Q : Lr B V ν₁ K₁ a₀) (hW : Cfin B V K₁ a₀ * Wt P K a₀ h ≤ Real.exp (-(A.γ / 5) * P.rh (h + 1))) (hKs : 16 * (K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀))) ≤ K) (hρw : g.ρw = 4 * g.r)
    {K₁' J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) (9 / 10 * A.γ) s) {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁' ∪ J)) (hdis : Disjoint K₁' J) (hY : P.Adm K cR 1 h s K₁' J w Y) (ω₀ : s.Om) :
    (∀ ω k u, P.shf h (stK K₁' J k) (Y ω k) w u = P.shf h (stK K₁' J k) (Y ω₀ k) w u) ∧ P.ShOK K h K₁' J (fun k => P.shf h (stK K₁' J k) (Y ω₀ k) w) ∧
      ∀ ω k u, cbL u ∉ HO (stK K₁' J k) h → |P.grK h (stK K₁' J k) (Y ω k) w 0 u + ∑ u', P.fmK h (stK K₁' J k) (Y ω k) w 0 u u' * P.shf h (stK K₁' J k) (Y ω₀ k) w u'| ≤ Real.exp (-(A.γ / 5) * P.rh (h + 1)) := by
  have H := F.al
  obtain ⟨c0, c1, -⟩ := Cfin_nn F Q
  have hrh : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
  have hW1 : Cfin B V K₁ a₀ * Wt P K a₀ h ≤ 1 := hW.trans (Real.exp_le_one_iff.2 (by have := mul_nonneg (by linarith [F.ok.γ_pos] : 0 ≤ A.γ / 5) hrh; linarith))
  have hWp := Wt_pos F a₀
  obtain ⟨k1, k2, k3⟩ := kp1 F
  have hsh : ∀ ω k, P.shf h (stK K₁' J k) (Y ω k) w = P.shf h (stK K₁' J k) (Y ω₀ k) w := fun ω k => shf_w H (stK_isFam hF k) (adm_fix hY k) ω ω₀
  refine ⟨fun ω k u => congrFun (hsh ω k) u, ⟨fun k u => ?_, fun k k' c hk u hu => ?_⟩, fun ω k u hu => ?_⟩
  · refine (shf_le F Q (stK_isFam hF k) (hY.A4 ω₀ k) (href_all H hs (adm_fix hY k) ω₀) u).trans ?_
    have hG := G0_nn H; have hK1 := Q.K1; have hSa := ToP.Ssh_nonneg a₀; have hCe := Ce1_nn F
    have hKpk : 0 ≤ K * P.pk (h + 1) := by have := H.K1; have := TyR.pk_nn (P := P) (h + 1); positivity
    have h1 : SB P B K K₁ a₀ h (stK K₁' J k) u ≤ K₁ * (5 * ToP.Ssh a₀) * (G0 B * (K * P.pk (h + 1)) * (5 * ToP.Ssh a₀) + Ce1 B V * Wt P K a₀ h) := by
      unfold SB
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (WH_le _ Q.a0 u) (by positivity)) (EE1_W F Q)) (by positivity)
    have h2 : 16 * (K₁ * (5 * ToP.Ssh a₀) * Ce1 B V) * Wt P K a₀ h ≤ 1 := (mul_le_mul_of_nonneg_right c1 hWp.le).trans hW1
    have h3 : 16 * (K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀))) * (K * P.pk (h + 1)) ≤ K ^ 2 * P.pk (h + 1) := by
      refine (mul_le_mul_of_nonneg_right hKs hKpk).trans (le_of_eq (by ring))
    linarith
  · exact shf_loc H F.g1 F.sep hρw hF hdis hY ω₀ hk hu
  · rw [← hsh ω k]
    exact (shf_eq F Q (stK_isFam hF k) (hY.A4 ω k) (href_all H hs (adm_fix hY k) ω) hu).trans hW

/-- **the first order that is left.** -/
theorem grad_core (F : Fl P B V A K cR η h) (Q : Lr B V ν₁ K₁ a₀) (hW : Cfin B V K₁ a₀ * Wt P K a₀ h ≤ Real.exp (-(A.γ / 5) * P.rh (h + 1))) (hKs : 16 * (K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀))) ≤ K) (hKr : C1k B * ToP.Ssh (B.gM / 8) / (2 * B.ρ ^ 2) ≤ K) (hρw : g.ρw = 4 * g.r)
    {K₁' J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) (9 / 10 * A.γ) s) {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hF : IsFam g (K₁' ∪ J)) (hdis : Disjoint K₁' J) (hY : P.Adm K cR 1 h s K₁' J w Y) (ω₀ : s.Om) :
    (∀ k u, cbL u ∉ HO (stK K₁' J k) h → ∀ x, prj g.N (h + 1) x = cbL u →
      s.NB x (fun ω => ((P.grK h (stK K₁' J k) (Y ω k) w (P.shf h (stK K₁' J k) (Y ω₀ k) w) u : ℝ) : ℂ)) (K ^ 10 * cR⁻¹ ^ 3 * P.pk (h + 1) ^ 2 * P.p.ek h + Real.exp (-(A.γ / 6) * P.rh (h + 1)))) ∧
    ∀ (k k' : ↥J → Bool) (c : ↥J), (∀ c', c' ≠ c → k c' = k' c') → ∀ u, cbL u ∉ ovW (h + 1) c.1 → ∀ ω, P.grK h (stK K₁' J k) (Y ω k) w (P.shf h (stK K₁' J k) (Y ω₀ k) w) u = P.grK h (stK K₁' J k') (Y ω k') w (P.shf h (stK K₁' J k') (Y ω₀ k') w) u := by
  have H := F.al
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rads H
  have hγ := F.ok.γ_pos
  have hγM := F.ok.γ_le
  rw [F.hgM] at hγM
  have hgM := H.C.B.hg
  have hek : 0 < P.p.ek h := OnS.ek_pos P.p h H.C.B.e_pos
  have hrh : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
  obtain ⟨s1, s2, s3⟩ := shift_core F Q hW hKs hρw hs hF hdis hY ω₀
  obtain ⟨c0, -, c2⟩ := Cfin_nn F Q
  have hWp := Wt_pos F a₀
  have hSb : ∀ k u, |P.shf h (stK K₁' J k) (Y ω₀ k) w u| ≤ K ^ 2 * P.pk (h + 1) := fun k u => (s2.le k u).trans (by linarith [F.kp])
  have he56 : Real.exp (-(A.γ / 5) * P.rh (h + 1)) ≤ Real.exp (-(A.γ / 6) * P.rh (h + 1)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hrh)
  have hcR0 := F.cR0
  have hcR1 : 1 ≤ cR⁻¹ := (one_le_inv₀ hcR0).2 (by have := H.cRN; have := H.C.hc2; linarith)
  have hK1 := H.K1
  have hmain : 0 ≤ K ^ 10 * cR⁻¹ ^ 3 * P.pk (h + 1) ^ 2 * P.p.ek h := by positivity
  refine ⟨fun k u hu x hx => ?_, fun k k' c hk u hu ω => ?_⟩
  · set S := P.shf h (stK K₁' J k) (Y ω₀ k) w with hS
    have hσ := stK_isFam hF k
    by_cases hnear : ∃ v ∈ HO (stK K₁' J k) h, dT v (cbL u) ≤ P.rh (h + 1)
    · -- near a held site nothing depends on the parameters
      obtain ⟨v, hv, hd⟩ := hnear
      have hcst : ∀ ω, P.grK h (stK K₁' J k) (Y ω k) w S u = P.grK h (stK K₁' J k) (Y ω₀ k) w S u := fun ω => by
        rw [(gr_fm H hσ (hY.A4 ω k) (hSb k) (href_all H hs (adm_fix hY k) ω)).1 u hu, (gr_fm H hσ (hY.A4 ω₀ k) (hSb k) (href_all H hs (adm_fix hY k) ω₀)).1 u hu]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
        rw [eQ_cst H hσ (adm_fix hY k) S hv (by
          have h9 : dT q v ≤ dT q (cbL u) + dT v (cbL u) := (MiP.dT_tri q (cbL u) v).trans (Nat.add_le_add_left (le_of_eq (MiP.dT_comm _ _)) _)
          omega) ω ω₀]
      refine ((Sys.NB.const (s := s) x ((P.grK h (stK K₁' J k) (Y ω₀ k) w S u : ℝ) : ℂ)).congr fun ω => by rw [hcst ω]).mono ?_
      rw [AdS.nr]
      have h1 := gr_rem F hσ (hY.A4 ω₀ k) (href_all H hs (adm_fix hY k) ω₀) (s2.le k) hu
      have h2 := s3 ω₀ k u hu
      have h3 := abs_add_le (P.grK h (stK K₁' J k) (Y ω₀ k) w S u - (P.grK h (stK K₁' J k) (Y ω₀ k) w 0 u + ∑ u', P.fmK h (stK K₁' J k) (Y ω₀ k) w 0 u u' * S u')) (P.grK h (stK K₁' J k) (Y ω₀ k) w 0 u + ∑ u', P.fmK h (stK K₁' J k) (Y ω₀ k) w 0 u u' * S u')
      rw [sub_add_cancel] at h3
      refine h3.trans (add_le_add (h1.trans ?_) (h2.trans he56))
      have hX : 0 ≤ P.pk (h + 1) ^ 2 * P.p.ek h := by positivity
      have h4 : K ^ 5 ≤ K ^ 10 * cR⁻¹ ^ 3 := by
        calc K ^ 5 ≤ K ^ 10 := pow_le_pow_right₀ hK1 (by norm_num)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hcR1)
      calc _ ≤ K * (K ^ 4 * P.pk (h + 1) ^ 2 * P.p.ek h) := mul_le_mul_of_nonneg_right hKr (by positivity)
        _ = K ^ 5 * (P.pk (h + 1) ^ 2 * P.p.ek h) := by ring
        _ ≤ K ^ 10 * cR⁻¹ ^ 3 * (P.pk (h + 1) ^ 2 * P.p.ek h) := mul_le_mul_of_nonneg_right h4 hX
        _ = _ := by ring
    · -- far from the held sites
      have hfar : ∀ v ∈ HO (stK K₁' J k) h, P.rh (h + 1) < dT v (cbL u) := fun v hv => by
        by_contra hc; exact hnear ⟨v, hv, not_lt.1 hc⟩
      have hbs : ∀ ω, bs P h (stK K₁' J k) (Y ω k) w S (cbL u) (rr P h + 8) = 0 := fun ω => funext fun v => by
        unfold bs
        split_ifs with hv
        · have hvl : cbL v ∉ HO (stK K₁' J k) h := fun h' => by have := hfar _ h'; unfold rr at hv; omega
          unfold AdS.Lcs
          rw [if_neg hvl, hS, (shf_val F hσ v).2 fun c hc h' => ?_, Complex.ofReal_zero]; · rfl
          obtain ⟨z, hz, hd⟩ := h'.2
          have h1 := hfar z ((mem_HOu hσ H.hh z).2 ⟨c, hc, hz⟩)
          have h2 := MiP.dT_tri z (cbL v) (cbL u)
          rw [MiP.dT_comm z (cbL v)] at h2; unfold rr at hv; omega
        · rfl
      obtain ⟨lam, Fr, R⟩ := refz H hs (adm_fix hY k) (live_nr hu)
      have h1 := first_NB H (by linarith) (by linarith [H.C.B.hg1]) F.dl1 hs R hx
      refine ((TyR.NB_re h1).congr fun ω => ?_).mono ?_
      · rw [gr_ref H hσ (hY.A4 ω k) (hSb k) (href_all H hs (adm_fix hY k) ω) hu (R.at_ ω), hbs ω]
      · have h2 : tn P B h ≤ EE1 P B K h := by
          have h3 := G0_nn H; have h4 := ToP.Ssh_nonneg (B.gM / 16); have h5 := F.kp
          have h6 : 0 ≤ G0 B * (K ^ 2 * P.pk (h + 1) * (Real.exp (-(B.gM / 16) * P.rh (h + 1)) * (5 * ToP.Ssh (B.gM / 16)))) := by positivity
          unfold EE1; linarith
        have h7 := (h2.trans (EE1_W F Q)).trans ((mul_le_mul_of_nonneg_right c2 hWp.le).trans (hW.trans he56))
        linarith
  · -- a region that is far
    have hR : cbL u ∉ ovR (h + 1) c.1 := fun h' => by
      have := F.g1 c.1 _ hu (cbL u) (by rw [MiP.dT_self]; exact Nat.zero_le _) _ h'
      rw [MiP.dT_self] at this; omega
    have hHO : cbL u ∈ HO (stK K₁' J k) h ↔ cbL u ∈ HO (stK K₁' J k') h := ⟨AdS.HO_state H.G H.big H.hh hF hk hR, AdS.HO_state H.G H.big H.hh hF (fun c' hc' => (hk c' hc').symm) hR⟩
    by_cases hl : cbL u ∈ HO (stK K₁' J k) h
    · rw [dead_gr H _ _ w _ hl, dead_gr H _ _ w _ (hHO.1 hl)]
    · rw [(gr_fm H (stK_isFam hF k) (hY.A4 ω k) (hSb k) (href_all H hs (adm_fix hY k) ω)).1 u hl, (gr_fm H (stK_isFam hF k') (hY.A4 ω k') (hSb k') (href_all H hs (adm_fix hY k') ω)).1 u fun h' => hl (hHO.2 h')]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : dT q (cbL u) ≤ P.rh (h + 1) / 4 + 20 := (Finset.mem_filter.1 hq).2
      have hout : OutR P h c.1 q := fun x hx => F.g1 c.1 _ hu x (by have := MiP.dT_tri x q (cbL u); omega)
      have := eQ_flip H hF hY s2 ω hk hout
      rw [this]
end

end ShQ

/-- the common choice of the constants for the shift. -/
theorem ShQ.rlem_sh [LamR] (C : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop)
    (H : ∀ (A : RBase) (K cR η : ℝ) (B : Cs) (V : Cv) (ν₁ K₁ a₀ : ℝ) (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), 0 < A.γ → Lr B V ν₁ K₁ a₀ → g.ρw = 4 * g.r → (∀ h, h < g.N → Fl P B V A K cR η h ∧ Cfin B V K₁ a₀ * Wt P K a₀ h ≤ Real.exp (-(A.γ / 5) * P.rh (h + 1))) →
      16 * (K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀))) ≤ K → C1k B * ToP.Ssh (B.gM / 8) / (2 * B.ρ ^ 2) ≤ K → C A K cR P) : RLem C := by
  intro δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨B, V, m, τ₁, ρv, hBk, hBg, Cl⟩ := cls δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  subst hBk hBg
  obtain ⟨ν₁, K₁, a₀, Q⟩ := lrs Cl
  have ha0 := Q.a0
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, a₀ / 4, by positivity, fun A hA e1 e2 e3 e4 hγ κ₁ ε _ _ => ?_⟩
  obtain ⟨K₀, hK₀, H1⟩ := fls Cl A hA e1 e2 e3 e4
  refine ⟨1, max K₀ (max (36 / a₀) (max (16 * (K₁ * (5 * ToP.Ssh a₀) * (G0 B * (5 * ToP.Ssh a₀)))) (C1k B * ToP.Ssh (B.gM / 8) / (2 * B.ρ ^ 2)))), le_rfl, hK₀.trans (le_max_left _ _), fun K hK => ?_⟩
  have q1 := (le_max_right _ _).trans hK
  have q2 : 36 ≤ a₀ * K := by have := (le_max_left _ _).trans q1; rw [div_le_iff₀ ha0] at this; linarith
  have q3 := (le_max_right _ _).trans q1
  have hK0 : 0 < K := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hK)
  obtain ⟨cR₀, hcR₀, H2⟩ := H1 K ((le_max_left _ _).trans hK)
  refine ⟨cR₀, hcR₀, fun cR h0 h1 => ?_⟩
  obtain ⟨η₀, hη₀, hη1, H3⟩ := H2 cR h0 h1 (1 / ((|Cfin B V K₁ a₀| + 1) * K ^ 2)) (by positivity)
  refine ⟨η₀, hη₀, fun M κ _ g P hP => H A K cR η₀ B V ν₁ K₁ a₀ M κ g P hA.γ_pos Q hP.ρw_eq (fun h hh => ?_) ((le_max_left _ _).trans q3) ((le_max_right _ _).trans q3)⟩
  have F := H3 M κ g P hP h hh
  refine ⟨F, Wt_le F ha0 (by linarith) q2 (Cfin_nn F Q).1 ?_⟩
  rw [le_div_iff₀ (by positivity)] at hη1
  have h2 := le_abs_self (Cfin B V K₁ a₀)
  have h3 : Cfin B V K₁ a₀ * K ^ 2 * η₀ ≤ (|Cfin B V K₁ a₀| + 1) * K ^ 2 * η₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hη₀.le
  linarith

/-- **L5.** The shift. -/
theorem shiftBd [LamR] : ShiftBd := by
  refine rlem_sh _ fun A K cR η B V ν₁ K₁ a₀ M κ _ g P hγ Q hρw HF hKs hKr => ?_
  intro h hh K₁' J w s r hr Y hF hdis hs hY ω₀
  obtain ⟨F, hW⟩ := HF h hh
  exact shift_core F Q hW hKs hρw (sys_adm hγ hs) hF hdis hY ω₀

/-- **L4 (ii).** The first order that is left at the shift. -/
theorem gradBd [LamR] : GradBd := by
  refine rlem_sh _ fun A K cR η B V ν₁ K₁ a₀ M κ _ g P hγ Q hρw HF hKs hKr => ?_
  intro h hh K₁' J w s r hr Y hF hdis hs hY ω₀ S
  obtain ⟨F, hW⟩ := HF h hh
  exact grad_core F Q hW hKs hKr hρw (sys_adm hγ hs) hF hdis hY ω₀

end

end PaperLean

#print axioms PaperLean.formFl
#print axioms PaperLean.shiftBd
#print axioms PaperLean.gradBd
