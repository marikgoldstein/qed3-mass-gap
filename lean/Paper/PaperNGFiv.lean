import PaperNGRem

/-!
# L5T from the bounds of three families of holomorphic functions

`FamT` : energy, interaction and logarithm at a cube as holomorphic functions of complex labels, on a ball of radius `1/(Ct E₀)`, with decay in the labels of far cubes.
`VzT` : the vector `v_z` has no radial component and a bounded `ℓ¹` norm. `EuT` : first and third derivative of `Eu` at the vacuum. **`l5T_of : FamT → VzT → EuT → L5T`.**
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

open Finset Metric Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGana
open NGloc

section Model
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

/-- energy, interaction, logarithm of the density of the radial label: at one cube, as functions of complex labels. -/
def GE [LamR] (q : Cube M) (v : A0Var M → ℂ) : ℂ := (((P.p.e₀ ^ 2)⁻¹ : ℝ) : ℂ) * mE 0 P.p.x₀ (LhP.Fv P.p (P.p.eh 0) v) q
def GW [LamR] (q : Cube M) (v : A0Var M → ℂ) : ℂ := P.p.WW P.μ₀ 0 q (LhP.Fv P.p (P.p.eh 0) v)
def Glg (q : Cube M) (v : A0Var M → ℂ) : ℂ := Complex.log (1 + v (Sum.inl q) / (P.rho : ℂ))

/-- the sum over the cubes, on real labels. -/
def Su (G : Cube M → (A0Var M → ℂ) → ℂ) (x : A0Var M → ℝ) : ℝ := ∑ q, (G q (iR (A0Var M) x)).re

def dC (q q' : Cube M) : ℝ := (dT q q' : ℝ)

end Model

def FamT [LamR] : Prop := TPre fun _ _ _ Ct _ _ => fun {_ _} _ {_} P => 0 < P.p.eh 0 ∧ FamB own dC (GE P) (1 / (Ct * P.p.eh 0)) (Ct / P.p.eh 0 ^ 2) (1 / Ct) ∧
  FamB own dC (GW P) (1 / (Ct * P.p.eh 0)) Ct (1 / Ct) ∧ FamB own dC (Glg P) (1 / (Ct * P.p.eh 0)) Ct (1 / Ct)

def VzT [LamR] : Prop := TPre fun _ _ _ Ct _ _ => fun {M _} _ {_} P => ∀ z : Si M, (∀ s, vz P z (Sum.inl s) = 0) ∧ ∑ u, |vz P z u| ≤ Ct

def EuT [LamR] : Prop := TPre fun _ _ _ _ _ _ => fun {M _} _ {_} P => fderiv ℝ (Eu P) 0 = 0 ∧ ∀ z : Si M, iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, vz P z] = 0

/-! ## from a family to the bounds of the derivatives -/

def Cm : ℝ := 2 ^ 5 * Cc 5

theorem Cm_ge {k : ℕ} (hk : k ≤ 5) : 2 ^ k * Cc k ≤ Cm := by
  unfold Cm
  interval_cases k <;> norm_num [Cc]

section Fam
variable {M : ℕ} [NeZero M]

theorem fam_DB {G : Cube M → (A0Var M → ℂ) → ℂ} {r r' B ρ S : ℝ} (hr : 0 < r') (hrr : r' ≤ r) (hB : 0 ≤ B) (H : FamB own dC G r B ρ) (hS : ∀ q' : Cube M, ∑ q, Real.exp (-(ρ * dC q q')) ≤ S) :
    DB (Su G) r' (Cm * B * S) := by
  have hsub : ball (0 : A0Var M → ℂ) r' ⊆ ball 0 r := ball_subset_ball hrr
  have H' : FamB own dC G r' B ρ := ⟨fun q => (H.hol q).mono hsub, fun q q' v hv => H.dec q q' v (hsub hv)⟩
  have hS0 : 0 ≤ S := (sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hS (fun _ => 0))
  refine ⟨?_, fun k hk j x hx a => ?_⟩
  · refine ContDiffOn.sum fun q _ => ?_
    have h1 : ContDiffOn ℝ 5 (G q) (ball 0 r') := (LaP.hol_smooth isOpen_ball (H'.hol q) 5).restrict_scalars ℝ
    exact Complex.reCLM.contDiff.comp_contDiffOn (h1.comp (iR (A0Var M)).contDiff.contDiffOn fun x hx => by
      rw [mem_ball_zero_iff] at hx ⊢; rwa [iR_norm])
  · have h1 := master own hr hB H' hS j hx a
    refine h1.trans ?_
    have hP : 0 ≤ (∑ u, |a j u|) * ∏ i ∈ univ.erase j, ‖a i‖ := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
    rw [mul_assoc, mul_assoc (Cm * B * S / r' ^ k)]
    refine mul_le_mul_of_nonneg_right ?_ hP
    rw [div_pow, div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc Cc k * B * S * 2 ^ k = (2 ^ k * Cc k) * (B * S) := by ring
      _ ≤ Cm * (B * S) := mul_le_mul_of_nonneg_right (Cm_ge hk) (mul_nonneg hB hS0)
      _ = _ := by ring

theorem sum_dC {C : ℝ} (hC : 1 ≤ C) (q' : Cube M) : ∑ q, Real.exp (-(1 / C * dC q q')) ≤ 1600 * C ^ 4 := by
  refine le_trans (le_of_eq (sum_congr rfl fun q _ => ?_)) ((ToP.shell MiP.cubesT (by positivity : (0 : ℝ) < 1 / C) q').trans (FaP.ssh_le hC))
  unfold dC
  rw [MiP.dT_comm q q']; congr 1; ring

end Fam

section Mod
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

theorem en0_GE [LamR] (he : 0 < P.p.eh 0) (x : A0Var M → ℝ) (q : Cube M) : P.en0 x q = (GE P q (iR (A0Var M) x)).re := by
  refine (congrFun (LhP.en0_eq he q) x).trans ?_
  unfold LhP.enR GE
  rw [Complex.re_ofReal_mul, div_eq_inv_mul]; rfl

theorem Eu_eq [LamR] (he : 0 < P.p.eh 0) : Eu P = Su (GE P) := funext fun x => sum_congr rfl fun q _ => en0_GE he x q

theorem VsM_eq [LamR] (he : 0 < P.p.eh 0) {r A : ℝ} (hr : 0 < r) (hh : ∀ q, DifferentiableOn ℂ (GE P q) (ball 0 r)) : VsM P = VV (Eu P) (Su (GW P)) (Su (Glg P)) := funext fun x => by
  have e1 : ∀ q, (P.p.WW P.μ₀ 0 q (P.crt0 x)).re = (GW P q (iR (A0Var M) x)).re := fun q => by
    rw [LhP.crt_eq he x]; rfl
  have e2 : ∀ q : Si M, Real.log (1 + x (Sum.inl q) / P.rho) = (Glg P q (iR (A0Var M) x)).re := fun q => by
    unfold Glg
    rw [iR_app, show (1 : ℂ) + (x (Sum.inl q) : ℂ) / (P.rho : ℂ) = ((1 + x (Sum.inl q) / P.rho : ℝ) : ℂ) by push_cast; rfl, Complex.log_ofReal_re]
  have e3 : ∑ q, P.Qq q x = qF (Eu P) x := by
    unfold RPar.Qq qF
    have h0 : (0 : A0Var M → ℝ) ∈ ball (0 : A0Var M → ℝ) r := mem_ball_self hr
    have hc : ∀ q ∈ (univ : Finset (Si M)), ContDiffAt ℝ (2 : ℕ) (fun z => P.en0 z q) 0 := fun q _ => by
      have h1 : ContDiffOn ℝ (2 : ℕ) (GE P q) (ball 0 r) := (LaP.hol_smooth isOpen_ball (hh q) 2).restrict_scalars ℝ
      have h2 : ContDiffOn ℝ (2 : ℕ) (fun z => (GE P q (iR (A0Var M) z)).re) (ball 0 r) := Complex.reCLM.contDiff.comp_contDiffOn (h1.comp (iR (A0Var M)).contDiff.contDiffOn fun x hx => by
        rw [mem_ball_zero_iff] at hx ⊢; rwa [iR_norm])
      refine (h2.contDiffAt (isOpen_ball.mem_nhds h0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => en0_GE he z q)
    have h3 := congrArg (fun T => T ![x, x]) (iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) hc)
    simp only [_root_.sum_apply, iteratedFDeriv_two_apply] at h3
    have h4 : fderiv ℝ (fderiv ℝ (Eu P)) 0 x x = ∑ q, fderiv ℝ (fderiv ℝ fun z => P.en0 z q) 0 x x := h3
    rw [h4, mul_sum]
    exact sum_congr rfl fun q _ => by rw [LhP.quad_sum]
  unfold VsM VV
  rw [← e3]
  simp only [Su, ← e1, ← e2, Eu]
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by rw [e1 q]

/-- the projection to the radial labels. -/
def piR (M : ℕ) [NeZero M] : (A0Var M → ℝ) →L[ℝ] (A0Var M → ℝ) := ContinuousLinearMap.pi fun u => match u with
  | Sum.inl s => ContinuousLinearMap.proj (Sum.inl s)
  | Sum.inr _ => 0

theorem Glg_slot {r A : ℝ} (h : DB (Su (Glg P)) r A) {k : ℕ} (hk : k ≤ 5) {x : A0Var M → ℝ} (hx : x ∈ ball (0 : A0Var M → ℝ) r) (a : Fin k → A0Var M → ℝ) (j : Fin k) (hj : ∀ s, a j (Sum.inl s) = 0) :
    iteratedFDeriv ℝ k (Su (Glg P)) x a = 0 := by
  refine slot_zero isOpen_ball (h.sm.of_le (by exact_mod_cast hk)) (piR M) (fun y hy => ?_) (fun y _ => ?_) hx a j ?_
  · rw [mem_ball_zero_iff] at hy ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun u => ?_) hy
    rcases u with s | b
    · exact norm_le_pi_norm y (Sum.inl s)
    · show ‖(0 : ℝ)‖ ≤ _; simp
  · unfold Su Glg
    exact sum_congr rfl fun q _ => rfl
  · funext u
    rcases u with s | b
    · exact hj s
    · rfl

end Mod

/-! ## the statement -/

theorem thr (Ct : ℝ) : ∃ l₁ : ℝ, 1 ≤ l₁ ∧ (1 ≤ Ct → ∀ l : ℝ, l₁ ≤ l → l ^ 8 * Real.exp (-(1 / 10) * l) * (3 * (Cm * Ct * (1600 * Ct ^ 4)) ^ 6 * Ct ^ 4) ≤ 1) := by
  by_cases h : 1 ≤ Ct
  · have hC : 0 < Cm := by unfold Cm; have := Cc_pos 5; positivity
    have h0 : 0 < Ct := by linarith
    have hW : 0 < 3 * (Cm * Ct * (1600 * Ct ^ 4)) ^ 6 * Ct ^ 4 := by positivity
    obtain ⟨l₁, h1⟩ := GoP.small_of 1 (3 * (Cm * Ct * (1600 * Ct ^ 4)) ^ 6 * Ct ^ 4)⁻¹ (1 / 10) 8 (inv_pos.2 hW) (by norm_num)
    refine ⟨max 1 l₁, le_max_left _ _, fun _ l hl => ?_⟩
    have h2 := h1 l ((le_max_right _ _).trans hl)
    rw [one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 hW.le
    rwa [inv_mul_cancel₀ hW.ne', show -(l * (1 / 10)) = -(1 / 10) * l by ring] at h3
  · exact ⟨1, le_rfl, fun h' => absurd h' h⟩

set_option maxHeartbeats 3200000 in
theorem l5T_of [LamR] (hF : FamT) (hV : VzT) (hE : EuT) : L5T := by
  choose lF h1l hlF using thr
  refine NGloc.TPre.raise (hF.and (hV.and hE)) lF ?_
  intro A K cR Ct a b M κ _ g P hCt hl hP hM
  obtain ⟨⟨he, fE, fW, fL⟩, hVz, hEu1, hEu3⟩ := hP
  have key := hlF Ct hCt (P.LL 0) hl
  have hl1 : 1 ≤ P.LL 0 := (h1l Ct).trans hl
  set l := P.LL 0 with hld
  set e := P.p.eh 0 with hed
  have hel : e = Real.exp (-l) := by rw [hld]; unfold RPar.LL; rw [neg_neg, Real.exp_log he]
  have he1 : e ≤ 1 := by rw [hel]; exact Real.exp_le_one_iff.2 (by linarith)
  have hC0 : 0 < Ct := by linarith
  have hCm : 1 ≤ Cm := by have := Cm_ge (k := 0) (by norm_num); simpa [Cc] using this
  set C := Cm * Ct * (1600 * Ct ^ 4) with hCd
  have hCt4 : 1 ≤ Ct ^ 4 := one_le_pow₀ hCt
  have hCC : Ct ≤ C := by
    have h2 : 1 ≤ Cm * (1600 * Ct ^ 4) := by nlinarith
    calc Ct = Ct * 1 := (mul_one _).symm
      _ ≤ Ct * (Cm * (1600 * Ct ^ 4)) := mul_le_mul_of_nonneg_left h2 hC0.le
      _ = C := by rw [hCd]; ring
  have hC : 1 ≤ C := hCt.trans hCC
  have hCp : 0 < C := by linarith
  have hr : 0 < 1 / (C * e) := by positivity
  have hrr : 1 / (C * e) ≤ 1 / (Ct * e) := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hCC he.le)
  have hS := fun q' : Cube M => sum_dC (M := M) hCt q'
  have dE : DB (Eu P) (1 / (C * e)) (C / e ^ 2) := by
    rw [Eu_eq he]
    have := fam_DB hr hrr (by positivity) fE hS
    rwa [show Cm * (Ct / e ^ 2) * (1600 * Ct ^ 4) = C / e ^ 2 by rw [hCd]; ring] at this
  have dW : DB (Su (GW P)) (1 / (C * e)) C := fam_DB hr hrr hC0.le fW hS
  have dL : DB (Su (Glg P)) (1 / (C * e)) C := fam_DB hr hrr hC0.le fL hS
  have hVV : VsM P = VV (Eu P) (Su (GW P)) (Su (Glg P)) := VsM_eq (A := 0) he hr fun q => (fE.hol q).mono (ball_subset_ball hrr)
  -- the numbers
  set p := P.Pw with hpd
  have hpl : p = l ^ 4 := rfl
  have hp1 : 1 ≤ p := by rw [hpl]; exact one_le_pow₀ hl1
  have hp2 : p ^ 2 = l ^ 8 := by rw [hpl]; ring
  set t := Real.exp (-(1 / 10) * l) with htd
  have ht0 : 0 < t := Real.exp_pos _
  have het : ∀ s : ℝ, 1 ≤ s → e ^ (s : ℝ) = e ^ (s - 1 / 10 : ℝ) * t := fun s _ => by
    rw [hel, ← Real.exp_mul, ← Real.exp_mul, htd, ← Real.exp_add]; congr 1; ring
  have hC6 : 1 ≤ C ^ 6 := one_le_pow₀ hC
  have k1 : 3 * C ^ 6 * Ct ^ 4 * p ^ 2 * t ≤ 1 := by rw [hp2]; linarith
  have hpp : p ≤ p ^ 2 := by nlinarith
  have hCt3 : Ct ^ 3 ≤ Ct ^ 4 := pow_le_pow_right₀ hCt (by norm_num)
  have k2 : 3 * C ^ 5 * p ^ 2 * t ≤ 1 := by
    refine le_trans ?_ k1
    have h5 : C ^ 5 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
    have : 3 * C ^ 5 ≤ 3 * C ^ 6 * Ct ^ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) ht0.le
  have k3 : 2 * C ^ 6 * p * Ct ^ 4 * t ≤ 1 := by
    refine le_trans ?_ k1
    have : 2 * C ^ 6 * p * Ct ^ 4 ≤ 3 * C ^ 6 * Ct ^ 4 * p ^ 2 := by
      have h6 : 0 ≤ C ^ 6 * Ct ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hpp h6, mul_nonneg h6 (by positivity : 0 ≤ p ^ 2)]
    exact mul_le_mul_of_nonneg_right this ht0.le
  have hpr : p ≤ 1 / (C * e) / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have h7 : e ≤ t := by rw [hel, htd]; exact Real.exp_le_exp.2 (by linarith)
    have h8 : C ≤ C ^ 6 := by simpa using pow_le_pow_right₀ hC (show 1 ≤ 6 by norm_num)
    calc p * (C * e * 2) = 2 * C * p * e := by ring
      _ ≤ 2 * C ^ 6 * p * Ct ^ 4 * t := by
          refine mul_le_mul ?_ h7 he.le (by positivity)
          have : 2 * C * p ≤ 2 * C ^ 6 * p := by nlinarith
          exact this.trans (le_mul_of_one_le_right (by positivity) hCt4)
      _ ≤ 1 := k3
  have pow_e : ∀ (n : ℕ), e ^ ((n : ℝ) + 1) = e ^ (n + 1) := fun n => by rw [← Real.rpow_natCast]; push_cast; rfl
  -- the bounds
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hVV]
    refine (VV_smooth he hC dE dW dL).mono fun x hx => ?_
    rw [mem_ball_zero_iff]
    refine lt_of_lt_of_le ((pi_norm_lt_iff (by linarith)).2 fun u => hx u) ?_
    linarith
  have hxp : ‖x‖ ≤ p := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun u => hx u
  have hx2 := hxp.trans hpr
  have hxr : x ∈ ball (0 : A0Var M → ℝ) (1 / (C * e)) := by rw [mem_ball_zero_iff]; linarith
  rw [hVV]
  have h9 : ∀ s : ℝ, 1 ≤ s → ∀ X : ℝ, 0 ≤ X → X * t ≤ 1 → X * e ^ (s : ℝ) ≤ e ^ (s - 1 / 10 : ℝ) := fun s hs X hX h => by
    rw [het s hs]
    have := Real.rpow_nonneg he.le (s - 1 / 10)
    nlinarith
  refine ⟨fun k h1 h4 a => ?_, fun z => ?_⟩
  · refine (VV_all he he1 hC hp1 dE dW dL hEu1 hxp hx2 h1 h4 a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    have := h9 1 le_rfl (3 * C ^ 5 * p ^ 2) (by positivity) k2
    rw [Real.rpow_one, show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num] at this
    linarith
  obtain ⟨hv0, hvl⟩ := hVz z
  set v := vz P z with hv
  have hvs : ‖v‖ ≤ Ct := (sup_l1 v).trans hvl
  have hvn := norm_nonneg v
  have hG : ∀ {k : ℕ}, k ≤ 5 → ∀ (a : Fin k → A0Var M → ℝ) (j : Fin k), a j = v → iteratedFDeriv ℝ k (Su (Glg P)) x a = 0 := fun hk a j hj => Glg_slot dL hk hxr a j fun s => by rw [hj]; exact hv0 s
  have e23 : e ^ (2 : ℝ) = e ^ 2 := by exact_mod_cast Real.rpow_natCast e 2
  have e33 : e ^ (3 : ℝ) = e ^ 3 := by exact_mod_cast Real.rpow_natCast e 3
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · have h := VV_slot he he1 hC hp1 dE dW dL hxp hx2 (le_refl 3) (by norm_num) ![v, v, v] 0 (hG (by norm_num) _ 0 rfl) (m := Ct) (b := Ct ^ 2) hvl (by
      rw [er, Fin.prod_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; simp; nlinarith)
    rw [hEu3 z, sub_zero] at h
    refine h.trans ?_
    have h10 := h9 2 (by norm_num) (2 * C ^ 6 * p * Ct ^ 4) (by positivity) k3
    rw [e23, show (2 - 1 / 10 : ℝ) = 19 / 10 by norm_num] at h10
    refine le_trans ?_ h10
    have : 2 * C ^ 6 * p * e ^ 2 * Ct ^ 3 ≤ 2 * C ^ 6 * p * e ^ 2 * Ct ^ 4 := mul_le_mul_of_nonneg_left hCt3 (by positivity)
    simp only [Nat.add_one_sub_one, show 3 - 1 = 2 from rfl]
    linarith
  · have h := VV_slot he he1 hC hp1 dE dW dL hxp hx2 (by norm_num) (le_refl 4) ![v, v, v, v] 0 (hG (by norm_num) _ 0 rfl) (m := Ct) (b := Ct ^ 3) hvl (by
      have h11 : ‖v‖ ^ 3 ≤ Ct ^ 3 := pow_le_pow_left₀ hvn hvs 3
      rw [er, Fin.prod_univ_four]; simp; linarith [show ‖v‖ * ‖v‖ * ‖v‖ = ‖v‖ ^ 3 by ring])
    refine h.trans ?_
    have h10 := h9 3 (by norm_num) (2 * C ^ 6 * p * Ct ^ 4) (by positivity) k3
    rw [e33, show (3 - 1 / 10 : ℝ) = 29 / 10 by norm_num] at h10
    refine le_trans (le_of_eq ?_) h10
    simp only [show 4 - 1 = 3 from rfl]; ring
  · have hys : ‖y‖ ≤ Ct * e := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u => (hy u).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ ((dT (own u) z : ℕ) : ℝ) / Ct := by positivity
      rw [neg_div]; linarith)))
    have h := VV_slot he he1 hC hp1 dE dW dL hxp hx2 (le_refl 3) (by norm_num) ![v, v, y] 0 (hG (by norm_num) _ 0 rfl) (m := Ct) (b := Ct * (Ct * e)) hvl (by
      rw [er, Fin.prod_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; simp
      exact mul_le_mul hvs hys (norm_nonneg _) hC0.le)
    refine h.trans ?_
    have h10 := h9 3 (by norm_num) (2 * C ^ 6 * p * Ct ^ 4) (by positivity) k3
    rw [e33, show (3 - 1 / 10 : ℝ) = 29 / 10 by norm_num] at h10
    refine le_trans ?_ h10
    have : 2 * C ^ 6 * p * e ^ 3 * Ct ^ 3 ≤ 2 * C ^ 6 * p * e ^ 3 * Ct ^ 4 := mul_le_mul_of_nonneg_left hCt3 (by positivity)
    simp only [show 3 - 1 = 2 from rfl]
    calc 2 * C ^ 6 * e ^ 2 * p * Ct * (Ct * (Ct * e)) = 2 * C ^ 6 * p * e ^ 3 * Ct ^ 3 := by ring
      _ ≤ _ := by linarith

end NGana

end

end PaperLean

#print axioms PaperLean.NGana.l5T_of
