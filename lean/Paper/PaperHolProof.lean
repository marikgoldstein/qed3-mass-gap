import PaperDensProof

/-!
# The hole-free side of a step

`holSide : HolSide` (the statement of PaperDensProof, no hypotheses). Helpers in `PaperLean.HsP`:
- `rM`, `rT` : complex rotations of the scalar labels by `mu exp (-i t phs F)`; `tayR`, `coefR` : the power series of the exponent `OnS.ff` at one cube in the rotated labels and in the parameter `t` (at `t = 0` nothing depends on the family); `ord1R`, `ord2R` : the orders 1 and 2.
- `vacR`, `vacR_dec` : the vacuum form in labels rotated by a circle valued function; `FrmR`, `formR` : the coefficients of the exponent in the rotated labels, with the class of the form.
- `t1_bd` : mixed differences of a power series, all orders at least 1; `ser_meas` : measurability of a power series in the labels; `serW` : the series of any local function (`Loc`) of the displaced configuration in rotated labels.
- `eH_ser`, `eH_C2`, `MH_two`, `MH_cls`, `MH_dif`, `RH_mix`, `RH_meas`, `act_im`, `win_wn`, `wg_id` : the parts of the statement.
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)

/-! ## Part 1: complex rotations of the scalar labels -/

section rot
variable {n : ℕ}

/-- the two combinations `v₀ + i v₁`, `v₀ - i v₁` of the scalar labels at `x` multiplied by `m x`, `m' x`. -/
def rM (m m' : Si (5 * n) → ℂ) (v : Lb n → ℂ) : Lb n → ℂ
  | Sum.inl (x, i) => if i = 0 then (m x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) + m' x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1)))) / 2
      else -Complex.I * (m x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - m' x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1)))) / 2
  | Sum.inr b => v (Sum.inr b)

theorem rM0 (m m' : Si (5 * n) → ℂ) (v : Lb n → ℂ) (x : Si (5 * n)) : rM m m' v (Sum.inl (x, 0)) = (m x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) + m' x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1)))) / 2 := by simp [rM]
theorem rM1 (m m' : Si (5 * n) → ℂ) (v : Lb n → ℂ) (x : Si (5 * n)) : rM m m' v (Sum.inl (x, 1)) = -Complex.I * (m x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - m' x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1)))) / 2 := by simp [rM]
theorem rM2 (m m' : Si (5 * n) → ℂ) (v : Lb n → ℂ) (b : frB n) : rM m m' v (Sum.inr b) = v (Sum.inr b) := rfl

theorem rM_Z (ε : ℝ) (m m' : Si (5 * n) → ℂ) (v : Lb n → ℂ) (x : Si (5 * n)) : dsZ ε (rM m m' v) x = m x * dsZ ε v x := by
  unfold dsZ
  rw [rM0, rM1]
  linear_combination (-(ε : ℂ) * (m x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - m' x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1)))) / 2) * Complex.I_sq
theorem rM_Z' (ε : ℝ) (m m' : Si (5 * n) → ℂ) (v : Lb n → ℂ) (x : Si (5 * n)) : dsZ' ε (rM m m' v) x = m' x * dsZ' ε v x := by
  unfold dsZ'
  rw [rM0, rM1]
  linear_combination ((ε : ℂ) * (m x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))) - m' x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1)))) / 2) * Complex.I_sq
theorem rM_B (ε : ℝ) (m m' : Si (5 * n) → ℂ) (v : Lb n → ℂ) (b : Bo (5 * n)) : dsB ε (rM m m' v) b = dsB ε v b := rfl

theorem rM_smul (m m' : Si (5 * n) → ℂ) (r : ℂ) (v : Lb n → ℂ) : (rM m m' fun u => r * v u) = fun u => r * rM m m' v u := by
  funext u
  rcases u with ⟨x, i⟩ | b
  · fin_cases i
    · show rM m m' _ (Sum.inl (x, 0)) = r * rM m m' v (Sum.inl (x, 0))
      rw [rM0, rM0]; ring
    · show rM m m' _ (Sum.inl (x, 1)) = r * rM m m' v (Sum.inl (x, 1))
      rw [rM1, rM1]; ring
  · rfl

theorem rM_zero (m m' : Si (5 * n) → ℂ) : rM m m' 0 = 0 :=
  (congrArg (rM m m') (funext fun u => (zero_mul _).symm : (0 : Lb n → ℂ) = fun u => 0 * (0 : Lb n → ℂ) u)).trans ((rM_smul m m' 0 0).trans (funext fun u => zero_mul _))

/-- the size of the rotated labels. -/
theorem rM_le {m m' : Si (5 * n) → ℂ} {a r : ℝ} (hm : ∀ x, ‖m x‖ ≤ a) (hm' : ∀ x, ‖m' x‖ ≤ a) (ha : 1 ≤ a) (hr : 0 ≤ r) {v : Lb n → ℂ} (hv : ∀ u, ‖v u‖ ≤ r) (u : Lb n) : ‖rM m m' v u‖ ≤ 2 * a * r := by
  have hs : ∀ x, ‖v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1))‖ ≤ 2 * r := fun x => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]; linarith [hv (Sum.inl (x, 0)), hv (Sum.inl (x, 1))]
  have hs' : ∀ x, ‖v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1))‖ ≤ 2 * r := fun x => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]; linarith [hv (Sum.inl (x, 0)), hv (Sum.inl (x, 1))]
  have h1 : ∀ x, ‖m x * (v (Sum.inl (x, 0)) + Complex.I * v (Sum.inl (x, 1)))‖ ≤ a * (2 * r) := fun x => by
    rw [norm_mul]; exact mul_le_mul (hm x) (hs x) (norm_nonneg _) (by linarith)
  have h1' : ∀ x, ‖m' x * (v (Sum.inl (x, 0)) - Complex.I * v (Sum.inl (x, 1)))‖ ≤ a * (2 * r) := fun x => by
    rw [norm_mul]; exact mul_le_mul (hm' x) (hs' x) (norm_nonneg _) (by linarith)
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rcases u with ⟨x, i⟩ | b
  · fin_cases i
    · show ‖rM m m' _ (Sum.inl (x, 0))‖ ≤ _
      rw [rM0, norm_div, h2, div_le_iff₀ two_pos]
      refine (norm_add_le _ _).trans ?_
      linarith [h1 x, h1' x]
    · show ‖rM m m' _ (Sum.inl (x, 1))‖ ≤ _
      rw [rM1, norm_div, h2, div_le_iff₀ two_pos, norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_sub_le _ _).trans ?_
      linarith [h1 x, h1' x]
  · rw [rM2]
    exact (hv _).trans (by nlinarith)

end rot

section ph
variable {M N h : ℕ} [NeZero M]

/-- the phase `mu x * exp (c t phs x)`. -/
def pm (N h : ℕ) (c : ℂ) (mu : Si (side M (h + 1)) → ℂ) (α : Bf M N) (t : ℂ) : Si (side M (h + 1)) → ℂ := fun x => mu x * Complex.exp (c * (t * phs N h α x))

theorem phsT {S : Sys (Si (side M N))} {gM : ℝ} (hS : SysH N (h + 1) gM S) (hgM : 0 ≤ gM) (hgM1 : gM ≤ 1) (hh : h < N) {β : S.Om → Bf M N} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hQ : ∀ x μ, S.NB x (fun ω => Qb N (h + 1) (β ω) (prj N (h + 1) x, μ)) (τ * (1 / 5 : ℝ) ^ (N - (h + 1)))) (x : Si (side M N)) (y : Si (side M (h + 1))) (hy : prj N (h + 1) x = y) : S.NB x (fun ω => phs N h (β ω) y) (5832 * τ) := by
  have hh' : h + 1 ≤ N := hh
  set l : ℝ := (1 / 5 : ℝ) ^ (N - (h + 1)) with hl
  have hl0 : 0 < l := by positivity
  have hl5 : (5 : ℝ) ^ (N - (h + 1)) * l = 1 := by rw [hl, ← mul_pow]; norm_num
  have hNh : N - h = (N - (h + 1)) + 1 := by omega
  have c1 : ∀ e : Bo (side M (h + 1)), MiP.bls h e.1 = MiP.bls h y → S.NB x (fun ω => Qb N (h + 1) (β ω) e) (3 ^ 5 * (τ * l)) := fun e hez => by
    obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hh' e.1
    have h2 := hQ x' e.2
    rw [hx'] at h2
    refine MiP.mv hS hgM hgM1 5 ?_ h2
    have h3 := MiP.dT_fib hh.le (x := x) (x' := x') (by
      rw [MiP.prj_lt hh, MiP.prj_lt hh, hx', hy]; exact hez)
    rw [hNh, pow_succ] at h3; omega
  have h4 := (MiP.twS_NB (i := h) (x := x) (c := fun ω => Qb N (h + 1) (β ω)) (z := y) (by positivity) fun e he => c1 e he).const_mul ((5 : ℂ) ^ (N - (h + 1)))
  refine h4.mono (le_of_eq ?_)
  rw [norm_pow]
  have : ‖(5 : ℂ)‖ = 5 := by norm_num
  rw [this]
  calc _ = 5832 * τ * (5 ^ (N - (h + 1)) * l) := by ring
    _ = _ := by rw [hl5, mul_one]

theorem pmNB {S : Sys (Si (side M N))} {gM : ℝ} (hS : SysH N (h + 1) gM S) (hgM : 0 ≤ gM) (hgM1 : gM ≤ 1) (hh : h < N) {α : S.Om → Bf M N} {t : S.Om → ℂ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ3 : 6000 * τ ≤ 1)
    (hQ : ∀ x μ, S.NB x (fun ω => t ω * Qb N (h + 1) (α ω) (prj N (h + 1) x, μ)) (τ * (1 / 5 : ℝ) ^ (N - (h + 1)))) {c : ℂ} (hc : ‖c‖ ≤ 1) {mu : Si (side M (h + 1)) → ℂ} (hmu : ∀ x, ‖mu x‖ ≤ 1) (x : Si (side M N)) :
    S.NB x (fun ω => pm N h c mu (α ω) (t ω) (prj N (h + 1) x)) 3 := by
  have hh' : h + 1 ≤ N := hh
  have h1 := phsT hS hgM hgM1 hh (β := fun ω => t ω • α ω) hτ0 (fun x μ => (hQ x μ).congr fun ω => (OnS.Qb_smul hh' _ _ _)) x _ rfl
  have h2 := h1.const_mul c
  have h3 := MiP.expb (h2.mono (B' := 1) (by
    calc ‖c‖ * (5832 * τ) ≤ 1 * (5832 * τ) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 := by linarith)) le_rfl
  refine ((h3.const_mul (mu (prj N (h + 1) x))).congr fun ω => ?_).mono ?_
  · unfold pm
    rw [OnS.phs_smul hh]
  · calc _ ≤ (1 : ℝ) * 3 := mul_le_mul_of_nonneg_right (hmu _) (by norm_num)
      _ = 3 := by norm_num

end ph

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {s : Sys (Si (side M N))} {g gM gL : ℝ} {k : MinC}

/-! ## Part 2: the power series of the exponent in rotated labels -/

/-- the labels rotated by `mu exp (-i t phs)`, `mu' exp (i t phs)`. -/
def rT (N h : ℕ) (mu mu' : Si (side M (h + 1)) → ℂ) (α : Bf M N) (t : ℂ) (v : Lb (side M h) → ℂ) : Lb (side M h) → ℂ := rM (n := side M h) (pm N h (-Complex.I) mu α t) (pm N h Complex.I mu' α t) v

theorem dbdR (p : Par M N) (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀) (hgM : 0 ≤ gM) (hgM1 : gM ≤ 1) (hgL : 0 ≤ gL) (hsum : g / 5 + gL ≤ gM) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hcL : 70000 * (lamHi * c) ≤ 1)
    (hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ c) (hF : ∀ ω, p.CritF (h + 1) (F ω)) (hFb : FBd N (h + 1) s F c) {T ρ τ₁ : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hTc : T * (2100 * c) ≤ τ₁) (hρ1 : 3 * (12 * 3 ^ 9 * ρ) ≤ τ₁) (hτ3 : 6000 * τ₁ ≤ 1)
    {mu mu' : Si (side M (h + 1)) → ℂ} (hmu : ∀ x, ‖mu x‖ ≤ 1) (hmu' : ∀ x, ‖mu' x‖ ≤ 1) :
    DBd N (h + 1) (SS3 s hh gL hgL) (fun ω => dZt p h (F (fstO ω)) (tv T ω) (rT N h mu mu' (F (fstO ω)).α (tv T ω) (lv (2 * ρ / p.ek h) ω))) (fun ω => dZt' p h (F (fstO ω)) (tv T ω) (rT N h mu mu' (F (fstO ω)).α (tv T ω) (lv (2 * ρ / p.ek h) ω)))
      (fun ω => dBt p h (F (fstO ω)) (tv T ω) (rT N h mu mu' (F (fstO ω)).α (tv T ω) (lv (2 * ρ / p.ek h) ω))) (2 * τ₁) ∧
    DBd N (h + 1) (SS3 s hh gL hgL) (fun ω x => tv T ω * (F (fstO ω)).dat (h + 1) p.x₀ x) (fun ω x => tv T ω * (F (fstO ω)).dat' (h + 1) p.x₀ x)
      (fun ω b => tv T ω * Qb N (h + 1) (F (fstO ω)).α b) τ₁ := by
  have hgL1 : gL ≤ 1 := by linarith
  have hr0 : 0 ≤ 12 * 3 ^ 9 * ρ := by positivity
  have hτ0 : 0 ≤ τ₁ := by linarith
  have hD := (dbd_t (gL := gL) p hs hg hg1 hh he hx0 hgL hgL1 hc hcL hx hF hFb hT hρ hTc (by linarith)).2
  have h2 := TaP.dbd_step (h := h) p he hh hρ hgL hgL1 (le_refl (12 * 3 ^ 9 * ρ))
  have hS := ss3_H (s := s) hs hh hgL hsum
  have hpos : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have e2 : τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) + 3 * (12 * 3 ^ 9 * ρ * (1 / 5 : ℝ) ^ (N - (h + 1))) ≤ 2 * τ₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
    have := mul_le_mul_of_nonneg_right hρ1 hpos.le
    linarith
  have hI : ‖(-Complex.I : ℂ)‖ ≤ 1 := by simp
  have hI' : ‖(Complex.I : ℂ)‖ ≤ 1 := by simp
  have m1 := pmNB (S := SS3 s hh gL hgL) hS hgM hgM1 hh (α := fun ω => (F (fstO ω)).α) (t := fun ω => tv T ω) hτ0 hτ3 hD.a_le hI hmu
  have m2 := pmNB (S := SS3 s hh gL hgL) hS hgM hgM1 hh (α := fun ω => (F (fstO ω)).α) (t := fun ω => tv T ω) hτ0 hτ3 hD.a_le hI' hmu'
  refine ⟨⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩, hD⟩
  · refine (((hD.ζ_le x).add ((m1 x).mul (NeP.snd_NB (s := s) (lab_pull (h2.ζ_le x))))).congr fun ω => ?_).mono e2
    unfold dZt rT
    rw [rM_Z]; rfl
  · refine (((hD.ζ'_le x).add ((m2 x).mul (NeP.snd_NB (s := s) (lab_pull (h2.ζ'_le x))))).congr fun ω => ?_).mono e2
    unfold dZt' rT
    rw [rM_Z']; rfl
  · refine ((hD.a_le x μ).add (NeP.snd_NB (s := s) (lab_pull (h2.a_le x μ)))).mono (le_trans ?_ e2)
    have : 0 ≤ 12 * 3 ^ 9 * ρ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
    linarith

/-- the solutions for the data of the family. -/
theorem famR (p : Par M N) (hc₀ : p.c₀ = k.c₀) (hgM : 0 ≤ gM) (hgM1 : gM ≤ 1) (f1 : MinF1 p.δ p.Mc gM k) (hd : 2 * k.M₁ ∣ M) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀)
    (hs : SysH N h g s) (hg : 0 ≤ g) (hgL : 0 ≤ gL) (hsum : g / 5 + gL ≤ gM) {F : s.Om → FF M N} {cD : ℝ} (hcD0 : 0 ≤ cD) (hcD1 : 70000 * cD ≤ 1) (hcD2 : cD ≤ k.c₂) (hx : p.x₀ * 5 ^ (N - h) ≤ cD)
    (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F cD) {cE : ℝ} (hcE : cE ≤ k.c₂) {T ρ τ₁ : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hTc : T * (2100 * cD) ≤ τ₁) (hρ1 : 3 * (12 * 3 ^ 9 * ρ) ≤ τ₁) (hτ3 : 6000 * τ₁ ≤ 1)
    (hτ : k.Cm * (2 * τ₁) ≤ cE) (hτ2 : 2 * τ₁ ≤ k.c₂) (hg1 : g ≤ 1) {mu mu' : Si (side M (h + 1)) → ℂ} (hmu : ∀ x, ‖mu x‖ ≤ 1) (hmu' : ∀ x, ‖mu' x‖ ≤ 1) :
    ∃ G : (SS3 s hh gL hgL).Om → FF M N, (∀ ω, dspt p h (F (fstO ω)) (tv T ω) (rT N h mu mu' (F (fstO ω)).α (tv T ω) (lv (2 * ρ / p.ek h) ω)) = G ω) ∧
      (∀ ω, Crit p.K (h + 1) p.x₀ (G ω) (dZt p h (F (fstO ω)) (tv T ω) (rT N h mu mu' (F (fstO ω)).α (tv T ω) (lv (2 * ρ / p.ek h) ω))) (dZt' p h (F (fstO ω)) (tv T ω) (rT N h mu mu' (F (fstO ω)).α (tv T ω) (lv (2 * ρ / p.ek h) ω)))
        (dBt p h (F (fstO ω)) (tv T ω) (rT N h mu mu' (F (fstO ω)).α (tv T ω) (lv (2 * ρ / p.ek h) ω)))) ∧
      FBd N (h + 1) (SS3 s hh gL hgL) G cE := by
  have hh' : h + 1 ≤ N := hh
  have hgL1 : gL ≤ 1 := by linarith
  have hτ0 : 0 ≤ τ₁ := le_trans (by positivity) hρ1
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ cD := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hx
  have hF' : ∀ ω, p.CritF (h + 1) (F ω) := fun ω => (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ (hF ω)).2.2 (h + 1) (Nat.le_succ h) hh
  have h1 := (dbdR (gL := gL) p hs hg hg1 hh he hx0 hgM hgM1 hgL hsum hcD0 (by have a1 := k.lam_le₂ hcD2; have a2 := mul_nonneg lamHi_pos.le hcD0; linarith) hxx hF' (MiP.FBd.mono' (TaP.fbd_up hcD0 hh hFb) (by linarith)) hT hρ hTc hρ1 hτ3 hmu hmu').1
  obtain ⟨G, g1, g2, -⟩ := (f1 M N (h + 1) hd hh' p.K p.x₀ hx0 (hxx.trans hcD2)).1 _ (ss3_H hs hh hgL hsum) _ _ _ (2 * τ₁) (by linarith) hτ2 h1
  refine ⟨G, fun ω => ?_, g1, MiP.FBd.mono' g2 hτ⟩
  unfold dspt
  rw [hc₀]
  exact TaP.solv_eq f1 hd hh' p.K hx0 (hxx.trans hcD2) (g1 ω) (MiP.FBd.mono' (TaP.fbd_pt g2 ω) (hτ.trans (hcE.trans k.c₂_le)))

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {s : Sys (Si (side M N))} {g gM gL : ℝ} {k : MinC}

/-! ## Part 3: the series of the exponent at one cube, in the rotated labels and in `t` (as `OnS.tayT`) -/

set_option maxHeartbeats 4000000 in
/-- **the power series of the exponent at one cube**, in the labels and in `t`. -/
theorem tayR (p : Par M N) (hc₀ : p.c₀ = k.c₀) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (f1 : MinF1 p.δ p.Mc gM k) (ho : MinHol p.δ p.Mc k) (hd : 2 * k.M₁ ∣ M) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀)
    (hs : SysH N h g s) (hg : 0 ≤ g) (hgL : 0 ≤ gL) (hsum : g / 5 + gL ≤ gM) {F : s.Om → FF M N} {cD : ℝ} (hcD0 : 0 ≤ cD) (hcD1 : 70000 * cD ≤ 1) (hcD2 : cD ≤ k.c₂) (hx : p.x₀ * 5 ^ (N - h) ≤ cD)
    (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F cD) {cE CE : ℝ} (hcE : cE ≤ k.c₂) (hL : Loc p gM cE (h + 1) (fun q F => mE (h + 1) p.x₀ F q) (CE * (1 / 5 : ℝ) ^ (N - (h + 1))))
    {T ρ τ₁ : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hTc : T * (2100 * cD) ≤ τ₁) (hρ1 : 3 * (12 * 3 ^ 9 * ρ) ≤ τ₁)
    (hτ : k.Cm * (2 * τ₁) ≤ cE) (hτ2 : 2 * τ₁ ≤ k.c₂) (hτ3 : 6000 * τ₁ ≤ 1) (hg1 : g ≤ 1) {mu mu' : Si (side M (h + 1)) → ℂ} (hmu : ∀ x, ‖mu x‖ ≤ 1) (hmu' : ∀ x, ‖mu' x‖ ≤ 1) (q : Si (side M (h + 1))) :
    ∃ c : (Lb (side M h) ⊕ Unit → ℕ) → s.Om → ℂ, (∀ x, prj N (h + 1) x = q → ∀ α, s.NB x (c α) (2 ^ (univ.filter fun u => α u ≠ 0).card * ((CE + 5) / p.ek h ^ 2) /
        ((ρ / p.ek h) ^ (∑ u, α u) * (wT (TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL)).wt x (univ.filter fun u => α u ≠ 0)))) ∧
      ∀ y : Lb (side M h) ⊕ Unit → ℂ, (∀ u, ‖y u‖ < ρ / p.ek h) → ∀ ω, HasSum (fun α => c α ω * ∏ u, y u ^ α u)
        (ff p h (F ω) (((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) q) := by
  have hh' : h + 1 ≤ N := hh
  have hek := ek_pos p h he
  have hτ0 : 0 ≤ τ₁ := le_trans (by positivity) hρ1
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ cD := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hx
  have hxk := hxx.trans hcD2
  have hgL1 : gL ≤ 1 := by linarith
  have hF' : ∀ ω, p.CritF (h + 1) (F ω) := fun ω => (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ (hF ω)).2.2 (h + 1) (Nat.le_succ h) hh
  obtain ⟨hD1, hD2⟩ := dbdR (gL := gL) p hs hg hg1 hh he hx0 hgM.le hgM1 hgL hsum hcD0 (by have a1 := k.lam_le₂ hcD2; have a2 := mul_nonneg lamHi_pos.le hcD0; linarith) hxx hF' (MiP.FBd.mono' (TaP.fbd_up hcD0 hh hFb) (by linarith)) hT hρ hTc hρ1 hτ3 hmu hmu'
  obtain ⟨G, g1, g2, g3⟩ := famR (gL := gL) p hc₀ hgM.le hgM1 f1 hd hh he hx0 hs hg hgL hsum hcD0 hcD1 hcD2 hx hF hFb hcE hT hρ hTc hρ1 hτ3 hτ hτ2 hg1 hmu hmu'
  have hS := ss3_H (s := s) hs hh hgL hsum
  set w := wT (TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL) with hw
  have hR : 0 < 2 * ρ / p.ek h := by positivity
  set R : ℝ := 2 * ρ / p.ek h with hRd
  have hCr : ∀ ω, p.CritF (h + 1) (G ω) := fun ω => (datEq _ _ M N (h + 1) hh' p.K p.x₀ _ _ _ _ (g2 ω)).2.2 (h + 1) le_rfl hh'
  set l : ℝ := (1 / 5 : ℝ) ^ (N - (h + 1)) with hl
  have hl0 : 0 < l := by positivity
  have hl5 : (5 : ℝ) ^ (N - (h + 1)) * l = 1 := by rw [hl, ← mul_pow]; norm_num
  have hNh : N - h = (N - (h + 1)) + 1 := by omega
  -- the value at the discs of radius `R`
  have hbd : ∀ x, prj N (h + 1) x = q → (s.prod w.discs).NB x (fun ω => ff p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (rT N h mu mu' (F (fstO ω)).α (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω)) q) ((CE + 5) / p.ek h ^ 2) := fun x hxq => by
    have e1 : (s.prod w.discs).NB x (fun ω => mE (h + 1) p.x₀ (dspt p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (rT N h mu mu' (F (fstO ω)).α (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω))) q) (CE * l) := by
      refine (hL.bd _ hS G hCr g3 x).congr fun ω => ?_
      rw [g1 ω, hxq]
    have e2 : (s.prod w.discs).NB x (fun ω => if off (n := side M h) q = 0 then kerE N h (tv (s := s) (hh := hh) (hgL := hgL) T ω • (F (fstO ω)).α) (dZt p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (rT N h mu mu' (F (fstO ω)).α (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω)))
        (dZt' p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (rT N h mu mu' (F (fstO ω)).α (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω))) (fun z => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat h p.x₀ z) (fun z => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat' h p.x₀ z) (bl (n := side M h) q) else 0) (5 * l) := by
      by_cases ho : off (n := side M h) q = 0
      · simp only [ite_eq_left ho]
        set z := bl (n := side M h) q with hz
        have hxz : prj N h x = z := by rw [MiP.prj_lt hh, hxq]; rfl
        have hmv : ∀ (x' : Si (side M N)) {f : (s.prod w.discs).Om → ℂ} {B : ℝ}, prj N h x' = z → (s.prod w.discs).NB x' f B → (s.prod w.discs).NB x f (3 ^ 5 * B) := fun x' f B hx' hf => by
          refine MiP.mv hS hgM.le hgM1 5 ?_ hf
          have h2 := MiP.dT_fib hh.le (x := x) (x' := x') (hx'.trans hxz.symm)
          rw [hNh, pow_succ] at h2; omega
        have hq5 : 24 * (3 ^ 5 * (τ₁ * l)) * 5 ^ (N - (h + 1)) ≤ 1 := by
          calc _ = 5832 * τ₁ * (5 ^ (N - (h + 1)) * l) := by ring
            _ ≤ 1 := by rw [hl5]; linarith
        have c1 : ∀ e : Bo (side M (h + 1)), MiP.bls h e.1 = z → (s.prod w.discs).NB x (fun ω => Qb N (h + 1) (tv (s := s) (hh := hh) (hgL := hgL) T ω • (F (fstO ω)).α) e) (3 ^ 5 * (τ₁ * l)) := fun e hez => by
          obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hh' e.1
          have h2 := hD2.a_le x' e.2
          rw [hx'] at h2
          exact (hmv x' (by rw [MiP.prj_lt hh, hx']; exact hez) h2).congr fun ω => Qb_smul hh' _ _ _
        have c2 : ∀ t : Offs, (s.prod w.discs).NB x (fun ω => dZt p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (rT N h mu mu' (F (fstO ω)).α (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω)) (pt (n := side M h) z t)) (3 ^ 5 * (2 * τ₁ * l)) := fun t => by
          obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hh' (pt (n := side M h) z t)
          have h2 := hD1.ζ_le x'
          rw [hx'] at h2
          exact hmv x' (by rw [MiP.prj_lt hh, hx']; exact AvP.bl_pt (n := side M h) z t) h2
        have c2' : ∀ t : Offs, (s.prod w.discs).NB x (fun ω => dZt' p h (F (fstO ω)) (tv (s := s) (hh := hh) (hgL := hgL) T ω) (rT N h mu mu' (F (fstO ω)).α (tv (s := s) (hh := hh) (hgL := hgL) T ω) (lv (s := s) (hh := hh) (hgL := hgL) R ω)) (pt (n := side M h) z t)) (3 ^ 5 * (2 * τ₁ * l)) := fun t => by
          obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hh' (pt (n := side M h) z t)
          have h2 := hD1.ζ'_le x'
          rw [hx'] at h2
          exact hmv x' (by rw [MiP.prj_lt hh, hx']; exact AvP.bl_pt (n := side M h) z t) h2
        have h3 := dbd_of hs hg hg1 hh.le p.K hcD0 (by have a1 := k.lam_le₂ hcD2; have a2 := mul_nonneg lamHi_pos.le hcD0; linarith) hx0 hx hF hFb
        have e4 : T * (2100 * cD * (1 / 5 : ℝ) ^ (N - h)) ≤ τ₁ * l := by
          have : (1 / 5 : ℝ) ^ (N - h) ≤ l := by rw [hNh, pow_succ]; linarith
          calc _ = T * (2100 * cD) * (1 / 5 : ℝ) ^ (N - h) := by ring
            _ ≤ τ₁ * l := mul_le_mul hTc this (by positivity) hτ0
        have c3 : (s.prod w.discs).NB x (fun ω => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat h p.x₀ z) (τ₁ * l) := by
          have h2 := h3.ζ_le x
          rw [hxz] at h2
          exact ((tv_NB (s := s) (hh := hh) (hgL := hgL) hT x).mul (NeP.fst_NB h2)).mono e4
        have c3' : (s.prod w.discs).NB x (fun ω => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat' h p.x₀ z) (τ₁ * l) := by
          have h2 := h3.ζ'_le x
          rw [hxz] at h2
          exact ((tv_NB (s := s) (hh := hh) (hgL := hgL) hT x).mul (NeP.fst_NB h2)).mono e4
        have hq6 : 5 ^ (N - (h + 1)) * (24 * (3 ^ 5 * (τ₁ * l))) ≤ 1 := by linarith
        have hq7 : 0 ≤ 3 ^ 5 * (τ₁ * l) := by positivity
        have r1 := rsd_NB (S := s.prod w.discs) (h := h) (ζ := fun ω z => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat h p.x₀ z) hq7 c1 hq6 c2 c3
        have r2 := rsd_NB (S := s.prod w.discs) (h := h) (α := fun ω => -(tv (s := s) (hh := hh) (hgL := hgL) T ω • (F (fstO ω)).α)) (ζ := fun ω z => tv (s := s) (hh := hh) (hgL := hgL) T ω * (F (fstO ω)).dat' h p.x₀ z) hq7
          (fun e hez => (c1 e hez).neg.congr fun ω => by rw [AlP.Qb_neg hh']; rfl) hq6 c2' c3'
        have h6 : τ₁ * l + 3 * (3 ^ 5 * (2 * τ₁ * l)) ≤ l := by nlinarith
        have h7 := ((r1.mono h6).mul (r2.mono h6)).const_mul ((5 : ℂ) ^ (N - h))
        refine h7.mono (le_of_eq ?_)
        rw [norm_pow, hNh, pow_succ]
        have : ‖(5 : ℂ)‖ = 5 := by norm_num
        rw [this]
        calc _ = 5 * l * (5 ^ (N - (h + 1)) * l) := by ring
          _ = _ := by rw [hl5, mul_one]
      · simp only [ite_eq_right ho]
        exact (Sys.NB.const x (0 : ℂ)).mono (by rw [norm_zero]; positivity)
    refine ((e1.add e2).const_mul ((p.e₀ ^ 2)⁻¹ : ℝ)).mono (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := ek_inv p h
    calc _ = ((p.e₀ ^ 2)⁻¹ * l) * (CE + 5) := by ring
      _ = _ := by rw [this]; ring
  -- holomorphy
  have hhol : ∀ ω, DifferentiableOn ℂ (fun y : Lb (side M h) ⊕ Unit → ℂ => ff p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) q) (Metric.ball 0 R) := fun ω => by
    have dt : Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => ((T / R : ℝ) : ℂ) * y (Sum.inr ()) := (differentiable_apply (Sum.inr ())).const_mul _
    have dpm : ∀ (c : ℂ) (m : Si (side M (h + 1)) → ℂ) (x : Si (side M (h + 1))), Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => pm N h c m (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) x := fun c m x => (((dt.mul_const _).const_mul c).cexp).const_mul _
    have d1 : ∀ x, Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => dZt p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) x := fun x => by
      have e : (fun y : Lb (side M h) ⊕ Unit → ℂ => dZt p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) x) = fun y => (((T / R : ℝ) : ℂ) * y (Sum.inr ())) * (F ω).dat (h + 1) p.x₀ x + pm N h (-Complex.I) mu (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) x * dsZ (n := side M h) (p.ep h) (fun u => y (Sum.inl u)) x := funext fun y => by
        unfold dZt rT; rw [rM_Z]
      rw [e]
      exact (dt.mul_const _).add ((dpm _ _ x).mul (lin_dZ (n := side M h) _ x))
    have d2 : ∀ x, Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => dZt' p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) x := fun x => by
      have e : (fun y : Lb (side M h) ⊕ Unit → ℂ => dZt' p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) x) = fun y => (((T / R : ℝ) : ℂ) * y (Sum.inr ())) * (F ω).dat' (h + 1) p.x₀ x + pm N h Complex.I mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) x * dsZ' (n := side M h) (p.ep h) (fun u => y (Sum.inl u)) x := funext fun y => by
        unfold dZt' rT; rw [rM_Z']
      rw [e]
      exact (dt.mul_const _).add ((dpm _ _ x).mul (lin_dZ' (n := side M h) _ x))
    have d3 : ∀ b, Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => dBt p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) b := fun b => (dt.mul_const _).add (lin_dB (n := side M h) _ b)
    refine DifferentiableOn.const_mul (DifferentiableOn.add ?_ ?_) _
    · let L := Lb (side M h) ⊕ Unit
      let e := Fintype.equivFin L
      let A : (Fin (Fintype.card L) → ℂ) →ₗ[ℂ] (L → ℂ) := LinearMap.funLeft ℂ ℂ e
      let A' : (L → ℂ) →ₗ[ℂ] (Fin (Fintype.card L) → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
      have hAd : Differentiable ℂ A := (LinearMap.toContinuousLinearMap A).differentiable
      have hAd' : Differentiable ℂ A' := (LinearMap.toContinuousLinearMap A').differentiable
      have hAA : ∀ v, A (A' v) = v := fun v => funext fun u => by
        show v (e.symm (e u)) = v u
        rw [e.symm_apply_apply]
      let Φ : (L → ℂ) → FF M N := fun y => dspt p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u))
      let U : Set (Fin (Fintype.card L) → ℂ) := A ⁻¹' Metric.ball 0 R
      have hU : IsOpen U := Metric.isOpen_ball.preimage hAd.continuous
      have h1 : ∀ z ∈ U, Crit p.K (h + 1) p.x₀ (Φ (A z)) (dZt p h (F ω) (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) fun u => A z (Sum.inl u))) (dZt' p h (F ω) (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) fun u => A z (Sum.inl u)))
          (dBt p h (F ω) (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * A z (Sum.inr ())) fun u => A z (Sum.inl u))) ∧ p.CritF (h + 1) (Φ (A z)) ∧ FBd N (h + 1) (SysPt _) (fun _ => Φ (A z)) cE := fun z hz => by
        have hz' : ∀ u, ‖A z u‖ ≤ R := fun u => (norm_le_pi_norm (A z) u).trans (mem_ball_zero_iff.1 hz).le
        obtain ⟨ω', a1, a2, a3⟩ := hpt (s := s) (T := T) hh hgL hR (A z) hz' ω
        have a4 := g1 ω'
        have a5 := g2 ω'
        rw [a1, a2, a3] at a4 a5
        have a6 : Φ (A z) = G ω' := a4
        rw [a6]
        exact ⟨a5, hCr ω', TaP.fbd_pt g3 ω'⟩
      have h2 := ho M N (h + 1) hd hh' p.K p.x₀ hx0 hxk _ U (fun z => Φ (A z)) _ _ _ hU (fun z hz => ⟨(h1 z hz).1, MiP.FBd.mono' (h1 z hz).2.2 (by
          have := k.small.1; have := k.Cm_le; have := k.c₂_pos; have := k.c₀_pos; nlinarith)⟩)
        (fun y => ⟨((d1 y).comp hAd).differentiableOn, ((d2 y).comp hAd).differentiableOn⟩) (fun b => ((d3 b).comp hAd).differentiableOn)
      have h3 := hL.hol _ U (fun z => Φ (A z)) hU (fun z hz => (h1 z hz).2) h2.1 h2.2 q
      have h4 := h3.comp (s := Metric.ball 0 R) hAd'.differentiableOn fun v hv => by
        show A (A' v) ∈ Metric.ball 0 R
        rwa [hAA]
      refine h4.congr fun v _ => ?_
      show mE (h + 1) p.x₀ (Φ v) q = mE (h + 1) p.x₀ (Φ (A (A' v))) q
      rw [hAA]
    · by_cases ho : off (n := side M h) q = 0
      · simp only [ite_eq_left ho]
        have d4 : Differentiable ℂ fun y : Lb (side M h) ⊕ Unit → ℂ => (((T / R : ℝ) : ℂ) * y (Sum.inr ())) • (F ω).α := differentiable_pi.2 fun b => dt.mul_const _
        exact (kerE_diff hh d4 d1 d2 (fun x => dt.mul_const _) (fun x => dt.mul_const _) _).differentiableOn
      · simp only [ite_eq_right ho]
        exact differentiableOn_const _
  -- the discs of half the radius
  have hR2 : R / 2 = ρ / p.ek h := by rw [hRd]; ring
  have hbd2 : ∀ x, prj N (h + 1) x = q → (s.prod w.discs).NB x (fun ω => (fun (y : Lb (side M h) ⊕ Unit → ℂ) ω => ff p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) q) (discV w (R / 2) ω) (fstO ω)) ((CE + 5) / p.ek h ^ 2) := fun x hxq => by
    refine (TaP.NB_sub (hbd x hxq) fun i => match i with
      | Sum.inl i => fun t => t
      | Sum.inr u => fun t => (⟨(show Disc from t).1 / 2, by
          have := (show Disc from t).2
          rw [norm_div]; have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]; linarith⟩ : Disc)).congr fun ω => ?_
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have q1 : ((T / R : ℝ) : ℂ) * (((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω (Sum.inr ())).1) = (T : ℂ) * ((show Disc from sndO ω (Sum.inr ())).1 / 2) := by push_cast; field_simp
    have q2 : (fun u : Lb (side M h) => ((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω (Sum.inl u)).1) = fun u => (R : ℂ) * ((show Disc from sndO ω (Sum.inl u)).1 / 2) := by funext u; push_cast; ring
    show ff p h (F (fstO ω)) (((T / R : ℝ) : ℂ) * (((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω (Sum.inr ())).1)) (rT N h mu mu' (F (fstO ω)).α (((T / R : ℝ) : ℂ) * (((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω (Sum.inr ())).1)) fun u => ((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω (Sum.inl u)).1) q =
      ff p h (F (fstO ω)) ((T : ℂ) * ((show Disc from sndO ω (Sum.inr ())).1 / 2)) (rT N h mu mu' (F (fstO ω)).α ((T : ℂ) * ((show Disc from sndO ω (Sum.inr ())).1 / 2)) fun u => (R : ℂ) * ((show Disc from sndO ω (Sum.inl u)).1 / 2)) q
    rw [q1, q2]
  obtain ⟨x₁, hx₁⟩ := MiP.fib_ne (M := M) hh' q
  obtain ⟨c, -, hcb, hcs⟩ := TaP.taylorNBx s w R (R / 2) _ (by linarith) (by linarith) (fun y ω => ff p h (F ω) (((T / R : ℝ) : ℂ) * y (Sum.inr ())) (rT N h mu mu' (F ω).α (((T / R : ℝ) : ℂ) * y (Sum.inr ())) fun u => y (Sum.inl u)) q) hhol x₁ (hbd2 x₁ hx₁)
  rw [hR2] at hcs
  refine ⟨c, fun x hxq α => ?_, hcs⟩
  have h9 := hcb x (hbd2 x hxq) α
  rwa [hR2] at h9

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

variable {M N h : ℕ} [NeZero M]
variable [LamR]
variable {s : Sys (Si (side M N))} {g gM gL : ℝ} {k : MinC}

/-! ## Part 4: the coefficients at `t = 1` and `t = 0` (as `OnS.coefE`) -/

/-- **the coefficients of the exponent**: around the family (`cE`) and around zero (`c₀`), with their difference. -/
theorem coefR (p : Par M N) (hc₀ : p.c₀ = k.c₀) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (f1 : MinF1 p.δ p.Mc gM k) (ho : MinHol p.δ p.Mc k) (hd : 2 * k.M₁ ∣ M) (hh : h < N) (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀)
    (hs : SysH N h g s) (hg : 0 ≤ g) (hgL : 0 ≤ gL) (hsum : g / 5 + gL ≤ gM) {F : s.Om → FF M N} {cD : ℝ} (hcD0 : 0 ≤ cD) (hcD1 : 70000 * cD ≤ 1) (hcD2 : cD ≤ k.c₂) (hx : p.x₀ * 5 ^ (N - h) ≤ cD)
    (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F cD) {cE CE : ℝ} (hcE : cE ≤ k.c₂) (hCE : 0 ≤ CE) (hL : Loc p gM cE (h + 1) (fun q F => mE (h + 1) p.x₀ F q) (CE * (1 / 5 : ℝ) ^ (N - (h + 1))))
    {T ρ τ₁ : ℝ} (hT : 4 ≤ T) (hρ : 0 < ρ) (hTc : T * (2100 * cD) ≤ τ₁) (hρ1 : 3 * (12 * 3 ^ 9 * ρ) ≤ τ₁)
    (hτ : k.Cm * (2 * τ₁) ≤ cE) (hτ2 : 2 * τ₁ ≤ k.c₂) (hτ3 : 6000 * τ₁ ≤ 1) (hg1 : g ≤ 1) {mu mu' : Si (side M (h + 1)) → ℂ} (hmu : ∀ x, ‖mu x‖ ≤ 1) (hmu' : ∀ x, ‖mu' x‖ ≤ 1) :
    ∃ cE' c₀ : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ,
      (∀ x α, s.NB x (cE' (prj N (h + 1) x) α) (4 * ((CE + 5) / p.ek h ^ 2) * 54 ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
      (∀ x α, s.NB x (fun ω => cE' (prj N (h + 1) x) α ω - c₀ (prj N (h + 1) x) α ω) (4 * ((CE + 5) / p.ek h ^ 2) * 54 ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)) * (2 / T))) ∧
      ∀ (v : Lb (side M h) → ℂ), (∀ u, ‖v u‖ < ρ / p.ek h) → ∀ q ω, HasSum (fun α : Lb (side M h) → ℕ => cE' q α ω * ∏ u, v u ^ α u) (ff p h (F ω) 1 (rT N h mu mu' (F ω).α 1 v) q) ∧
        HasSum (fun α : Lb (side M h) → ℕ => c₀ q α ω * ∏ u, v u ^ α u) (ff p h (F ω) 0 (rT N h mu mu' (F ω).α 0 v) q) := by
  have hek := ek_pos p h he
  have hT0 : 0 < T := by linarith
  choose c hcb hcs using fun q => tayR (gL := gL) p hc₀ hgM hgM1 f1 ho hd hh he hx0 hs hg hgL hsum hcD0 hcD1 hcD2 hx hF hFb hcE hL hT0.le hρ hTc hρ1 hτ hτ2 hτ3 hg1 hmu hmu' q
  have hrr : 0 < ρ / p.ek h := by positivity
  set r : ℂ := ((2 * ρ / p.ek h / T : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = (ρ / p.ek h) * (2 / T) := by rw [hr, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
  have key : ∀ x α, s.NB x (cT (c (prj N (h + 1) x)) r α) (2 * (2 * ((CE + 5) / p.ek h ^ 2) * 54 ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
      s.NB x (fun ω => cT (c (prj N (h + 1) x)) r α ω - cT (c (prj N (h + 1) x)) 0 α ω) (2 * (2 * ((CE + 5) / p.ek h ^ 2) * 54 ^ (univ.filter fun u => α u ≠ 0).card * (p.ek h / ρ) ^ (∑ u, α u) *
          Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) (univ.filter fun u => α u ≠ 0) : ℝ))) * (2 / T)) := fun x α => by
    refine cT_NB (by positivity) (by positivity) (by rw [div_le_iff₀ hT0]; linarith) fun m => ?_
    have h1 := (hcb (prj N (h + 1) x) x rfl (eE _ (α, m))).const_mul (r ^ m)
    refine (h1.congr fun ω => mul_comm _ _).mono ?_
    rw [eE_sum, norm_pow, hrn]
    set S : Finset (Lb (side M h)) := univ.filter fun u => α u ≠ 0 with hS
    set W := TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL with hW
    have e1 : (wT W).wt x (univ.filter fun u => eE _ (α, m) u ≠ 0) = W.wt x S := by
      show W.wt x (lft _) = _
      rw [eE_lft]
    rw [e1]
    have hW0 : 0 < W.wt x S := zero_lt_one.trans_le (W.one_le x S)
    have hlow : Real.exp (gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) ≤ 27 ^ S.card * W.wt x S := TaP.lbW_low (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL (by linarith) x S
    have hinv : (W.wt x S)⁻¹ ≤ 27 ^ S.card * Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hW0 (Real.exp_pos _), one_mul]
      exact hlow
    have h2 : (2 : ℝ) ^ (univ.filter fun u => eE _ (α, m) u ≠ 0).card ≤ 2 ^ (S.card + 1) := pow_le_pow_right₀ (by norm_num) (eE_card α m)
    have h3 : (p.ek h / ρ) = (ρ / p.ek h)⁻¹ := (inv_div _ _).symm
    set A : ℝ := (CE + 5) / p.ek h ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    set b : ℝ := ρ / p.ek h with hb
    rw [h3]
    calc (b * (2 / T)) ^ m * (2 ^ (univ.filter fun u => eE _ (α, m) u ≠ 0).card * A / (b ^ (∑ u, α u + m) * W.wt x S))
        = 2 ^ (univ.filter fun u => eE _ (α, m) u ≠ 0).card * (A * (b⁻¹) ^ (∑ u, α u) * (2 / T) ^ m) * (W.wt x S)⁻¹ := by rw [mul_pow, pow_add, inv_pow]; field_simp
      _ ≤ 2 ^ (S.card + 1) * (A * (b⁻¹) ^ (∑ u, α u) * (2 / T) ^ m) * (27 ^ S.card * Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hinv (by positivity) (by positivity)
      _ = _ := by rw [show (54 : ℝ) = 2 * 27 by norm_num, mul_pow, pow_succ]; ring
  refine ⟨fun q => cT (c q) r, fun q => cT (c q) 0, fun x α => ((key x α).1).mono (le_of_eq (by ring)), fun x α => ((key x α).2).mono (le_of_eq (by ring)), fun v hv q ω => ⟨?_, ?_⟩⟩
  · have h1 := hcs q (Sum.elim v fun _ => r) (fun i => by
      rcases i with u | u
      · exact hv u
      · show ‖r‖ < _
        rw [hrn]
        have : 2 / T < 1 := by rw [div_lt_one hT0]; linarith
        nlinarith) ω
    have e1 : ((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * (Sum.elim v (fun _ => r) : Lb (side M h) ⊕ Unit → ℂ) (Sum.inr ()) = 1 := by
      show ((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * r = 1
      rw [hr, ← Complex.ofReal_mul]
      have : T / (2 * ρ / p.ek h) * (2 * ρ / p.ek h / T) = 1 := by field_simp
      rw [this, Complex.ofReal_one]
    rw [e1] at h1
    exact cT_sum (c := fun α => c q α ω) h1
  · have h1 := hcs q (Sum.elim v fun _ => 0) (fun i => by
      rcases i with u | u
      · exact hv u
      · show ‖(0 : ℂ)‖ < _
        rw [norm_zero]; exact hrr) ω
    have e1 : ((T / (2 * ρ / p.ek h) : ℝ) : ℂ) * (Sum.elim v (fun _ => (0 : ℂ)) : Lb (side M h) ⊕ Unit → ℂ) (Sum.inr ()) = 0 := mul_zero _
    rw [e1] at h1
    exact cT_sum (c := fun α => c q α ω) h1

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

/-! ## Part 5: the vacuum form in rotated labels -/

section vac
variable {n : ℕ} [NeZero n]

theorem rM_add (m m' : Si (5 * n) → ℂ) (v w : Lb n → ℂ) : rM m m' (v + w) = rM m m' v + rM m m' w := by
  funext u
  rcases u with ⟨x, i⟩ | b
  · fin_cases i
    · show rM m m' _ (Sum.inl (x, 0)) = rM m m' v (Sum.inl (x, 0)) + rM m m' w (Sum.inl (x, 0))
      rw [rM0, rM0, rM0]; simp only [Pi.add_apply]; ring
    · show rM m m' _ (Sum.inl (x, 1)) = rM m m' v (Sum.inl (x, 1)) + rM m m' w (Sum.inl (x, 1))
      rw [rM1, rM1, rM1]; simp only [Pi.add_apply]; ring
  · rfl

def rL (m m' : Si (5 * n) → ℂ) : (Lb n → ℂ) →ₗ[ℂ] (Lb n → ℂ) where
  toFun := rM m m'
  map_add' := rM_add m m'
  map_smul' := fun r v => rM_smul m m' r v

/-- on real labels the rotation by a circle valued function is `Ro`. -/
theorem rM_real [LamR] (θ : Si (5 * n) → Circle) (v : Lb n → ℝ) (u : Lb n) : rM (fun x => (θ x : ℂ)) (fun x => (starRingEnd ℂ) (θ x : ℂ)) (fun u => ((v u : ℝ) : ℂ)) u = ((LaP.Ro θ v u : ℝ) : ℂ) := by
  rcases u with ⟨x, i⟩ | b
  · have h1 := LaP.ro_z θ v x
    have h2 := congrArg (starRingEnd ℂ) h1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at h2
    fin_cases i
    · show rM _ _ _ (Sum.inl (x, 0)) = ((LaP.Ro θ v (Sum.inl (x, 0)) : ℝ) : ℂ)
      rw [rM0, ← h1]
      linear_combination (-1 / 2 : ℂ) * h2
    · show rM _ _ _ (Sum.inl (x, 1)) = ((LaP.Ro θ v (Sum.inl (x, 1)) : ℝ) : ℂ)
      rw [rM1, ← h1]
      linear_combination (-Complex.I / 2 : ℂ) * h2 - ((LaP.Ro θ v (Sum.inl (x, 1)) : ℝ) : ℂ) * Complex.I_sq
  · rfl

/-- the matrix of the rotation. -/
def rA [LamR] (θ : Si (5 * n) → Circle) : Matrix (Lb n) (Lb n) ℝ := Matrix.of fun v u => LaP.Ro θ (fun j => if u = j then 1 else 0) v

theorem rA_mul [LamR] (θ : Si (5 * n) → Circle) (y : Lb n → ℝ) : rA θ *ᵥ y = LaP.Ro θ y := by
  funext v
  have h := congrFun (LinearMap.pi_apply_eq_sum_univ (LaP.Ro θ).toLinearMap y) v
  refine Eq.trans ?_ h.symm
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

theorem rA_mulC [LamR] (θ : Si (5 * n) → Circle) (y : Lb n → ℂ) : (rA θ).map (fun r : ℝ => (r : ℂ)) *ᵥ y = rM (fun x => (θ x : ℂ)) (fun x => (starRingEnd ℂ) (θ x : ℂ)) y := by
  funext v
  have h := congrFun (LinearMap.pi_apply_eq_sum_univ (rL (fun x => (θ x : ℂ)) (fun x => (starRingEnd ℂ) (θ x : ℂ))) y) v
  refine Eq.trans ?_ h.symm
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := rM_real θ (fun j => if u = j then 1 else 0) v
  have h2 : (fun j : Lb n => (((if u = j then (1 : ℝ) else 0 : ℝ)) : ℂ)) = fun j => if u = j then 1 else 0 := by
    funext j; split_ifs <;> simp
  rw [h2] at h1
  show ((rA θ v u : ℝ) : ℂ) * y u = y u * rM _ _ (fun j => if u = j then 1 else 0) v
  rw [h1, mul_comm]; rfl

theorem rA_loc [LamR] (θ : Si (5 * n) → Circle) (v u : Lb n) (h : cbL v ≠ cbL u) : rA θ v u = 0 := by
  have h0 : ∀ j : Lb n, cbL j = cbL v → (if u = j then (1 : ℝ) else 0) = 0 := fun j hj => ite_eq_right fun e => h (by rw [e, hj])
  show LaP.Ro θ (fun j => if u = j then (1 : ℝ) else 0) v = 0
  rcases v with ⟨x, i⟩ | b
  · have h1 := LaP.ro_z θ (fun j => if u = j then 1 else 0) x
    rw [h0 (Sum.inl (x, 0)) rfl, h0 (Sum.inl (x, 1)) rfl] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    fin_cases i
    · exact h2
    · exact h3
  · exact h0 (Sum.inr b) rfl

theorem rA_le [LamR] (θ : Si (5 * n) → Circle) (v u : Lb n) : |rA θ v u| ≤ 1 := by
  have h := LaP.ro_sq θ (fun j => if u = j then (1 : ℝ) else 0)
  have h1 : ∑ j : Lb n, (if u = j then (1 : ℝ) else 0) ^ 2 = 1 := by simp
  rw [h1] at h
  have h2 : rA θ v u ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun w => LaP.Ro θ (fun j => if u = j then (1 : ℝ) else 0) w ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem qfR {L 𝕜 : Type} [Fintype L] [CommSemiring 𝕜] (R H : Matrix L L 𝕜) (y : L → 𝕜) : y ⬝ᵥ ((Rᵀ * H * R) *ᵥ y) = (R *ᵥ y) ⬝ᵥ (H *ᵥ (R *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y Rᵀ, Matrix.vecMul_transpose]

/-- the vacuum form in rotated labels. -/
theorem vacR [LamR] (θ : Si (5 * n) → Circle) {H : Matrix (Lb n) (Lb n) ℝ} {cH CH : ℝ} (h1 : H.IsSymm) (h2 : ∀ y : Lb n → ℝ, cH * (∑ u, y u * y u) ≤ ∑ u, y u * ∑ u', H u u' * y u') (h3 : ∀ y : Lb n → ℝ, ∑ u, y u * ∑ u', H u u' * y u' ≤ CH * ∑ u, y u * y u) :
    ((rA θ)ᵀ * H * rA θ).IsSymm ∧ (∀ y : Lb n → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (((rA θ)ᵀ * H * rA θ) *ᵥ y)) ∧ (∀ y : Lb n → ℝ, y ⬝ᵥ (((rA θ)ᵀ * H * rA θ) *ᵥ y) ≤ CH * (y ⬝ᵥ y)) ∧
      ∀ y : Lb n → ℂ, ∑ u, y u * ∑ u', ((((rA θ)ᵀ * H * rA θ) u u' : ℝ) : ℂ) * y u' =
        ∑ u, rM (fun x => (θ x : ℂ)) (fun x => (starRingEnd ℂ) (θ x : ℂ)) y u * ∑ u', (H u u' : ℂ) * rM (fun x => (θ x : ℂ)) (fun x => (starRingEnd ℂ) (θ x : ℂ)) y u' := by
  have hsq : ∀ y : Lb n → ℝ, (rA θ *ᵥ y) ⬝ᵥ (rA θ *ᵥ y) = y ⬝ᵥ y := fun y => by
    rw [rA_mul]
    have := LaP.ro_sq θ y
    simp only [dotProduct]
    simpa only [pow_two] using this
  refine ⟨?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1.eq, Matrix.mul_assoc]
  · rw [qfR, ← hsq y]; exact h2 _
  · rw [qfR, ← hsq y]; exact h3 _
  · have e : ((rA θ)ᵀ * H * rA θ).map (fun r : ℝ => (r : ℂ)) = ((rA θ).map (fun r : ℝ => (r : ℂ)))ᵀ * H.map (fun r : ℝ => (r : ℂ)) * (rA θ).map (fun r : ℝ => (r : ℂ)) := by
      have h5 := Matrix.map_mul (L := (rA θ)ᵀ * H) (M := rA θ) (f := Complex.ofRealHom)
      have h6 := Matrix.map_mul (L := (rA θ)ᵀ) (M := H) (f := Complex.ofRealHom)
      have h7 : ((rA θ)ᵀ * H * rA θ).map (Complex.ofRealHom) = ((rA θ)ᵀ).map Complex.ofRealHom * H.map Complex.ofRealHom * (rA θ).map Complex.ofRealHom := by rw [h5, h6]
      exact h7
    have h4 := qfR ((rA θ).map (fun r : ℝ => (r : ℂ))) (H.map (fun r : ℝ => (r : ℂ))) y
    rw [← e, rA_mulC] at h4
    exact h4

theorem vacR_dec [LamR] (θ : Si (5 * n) → Circle) {H : Matrix (Lb n) (Lb n) ℝ} {CH ν : ℝ} (hCH : 0 ≤ CH) (h4 : ∀ u u', |H u u'| ≤ CH * Real.exp (-ν * (dT (cbL u) (cbL u') : ℝ))) (hc : ∀ x : Si (5 * n), (univ.filter fun u : Lb n => cbL u = x).card ≤ 5) (u u' : Lb n) :
    |((rA θ)ᵀ * H * rA θ) u u'| ≤ 25 * CH * Real.exp (-ν * (dT (cbL u) (cbL u') : ℝ)) := by
  set E : ℝ := CH * Real.exp (-ν * (dT (cbL u) (cbL u') : ℝ)) with hE
  have hE0 : 0 ≤ E := by positivity
  have e : ((rA θ)ᵀ * H * rA θ) u u' = ∑ v', ∑ v, rA θ v u * H v v' * rA θ v' u' := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; rfl
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h5 : ∀ v', |∑ v, rA θ v u * H v v' * rA θ v' u'| ≤ if cbL v' = cbL u' then 5 * E else 0 := fun v' => by
    split_ifs with hv'
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h6 : ∀ v, |rA θ v u * H v v' * rA θ v' u'| ≤ if cbL v = cbL u then E else 0 := fun v => by
        split_ifs with hv
        · rw [abs_mul, abs_mul]
          have h7 := h4 v v'
          rw [hv, hv'] at h7
          calc _ ≤ 1 * E * 1 := mul_le_mul (mul_le_mul (rA_le θ v u) h7 (abs_nonneg _) zero_le_one) (rA_le θ v' u') (abs_nonneg _) (by linarith)
            _ = E := by ring
        · rw [rA_loc θ v u hv, zero_mul, zero_mul, abs_zero]
      refine (Finset.sum_le_sum fun v _ => h6 v).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc (cbL u)) hE0
    · simp [rA_loc θ v' u' hv']
  refine (Finset.sum_le_sum fun v' _ => h5 v').trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (5 : ℝ) * (5 * E) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc (cbL u')) (by linarith)
    _ = _ := by rw [hE]; ring

end vac

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

variable {M N h : ℕ} [NeZero M]

/-! ## Part 6: the coefficients and the form of the exponent in rotated labels -/

theorem pm_zero (c : ℂ) (mu : Si (side M (h + 1)) → ℂ) (α : Bf M N) : pm N h c mu α 0 = mu := by
  funext x; unfold pm; rw [zero_mul, mul_zero, Complex.exp_zero, mul_one]

theorem rT_zero (mu mu' : Si (side M (h + 1)) → ℂ) (α : Bf M N) (v : Lb (side M h) → ℂ) : rT N h mu mu' α 0 v = rM (n := side M h) mu mu' v := by
  unfold rT; rw [pm_zero, pm_zero]

/-- the phases of a small family. -/
theorem pm1 [LamR] {s : Sys (Si (side M N))} {g gM : ℝ} (p : Par M N) (hh : h < N) (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hx0 : 0 ≤ p.x₀) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hc1 : 6000 * (2100 * c) ≤ 1) (hcL : 70000 * (lamHi * c) ≤ 1) (hx : p.x₀ * 5 ^ (N - h) ≤ c)
    (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F c) {a : ℂ} (ha : ‖a‖ ≤ 1) {mu : Si (side M (h + 1)) → ℂ} (hmu : ∀ x, ‖mu x‖ ≤ 1) (x : Si (side M N)) :
    s.NB x (fun ω => pm N h a mu (F ω).α 1 (prj N (h + 1) x)) 3 := by
  have hs' : SysH N (h + 1) g s := TaP.lip_mono hs (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hg)
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ c := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hx
  have hF' : ∀ ω, p.CritF (h + 1) (F ω) := fun ω => (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ (hF ω)).2.2 (h + 1) (Nat.le_succ h) hh
  have h1 := dbd_of hs' hg hg1 (Nat.succ_le_of_lt hh) p.K hc hcL hx0 hxx hF' (MiP.FBd.mono' (TaP.fbd_up hc hh hFb) (by linarith))
  exact pmNB (S := s) hs' hg hg1 hh (α := fun ω => (F ω).α) (t := fun _ => 1) (τ := 2100 * c) (by positivity) hc1 (fun x μ => (h1.a_le x μ).congr fun ω => one_mul _) ha hmu x

theorem pm1_le [LamR] {s : Sys (Si (side M N))} {g gM : ℝ} (p : Par M N) (hh : h < N) (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hx0 : 0 ≤ p.x₀) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hc1 : 6000 * (2100 * c) ≤ 1) (hcL : 70000 * (lamHi * c) ≤ 1) (hx : p.x₀ * 5 ^ (N - h) ≤ c)
    (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F c) {a : ℂ} (ha : ‖a‖ ≤ 1) {mu : Si (side M (h + 1)) → ℂ} (hmu : ∀ x, ‖mu x‖ ≤ 1) (ω : s.Om) (y : Si (side M (h + 1))) :
    ‖pm N h a mu (F ω).α 1 y‖ ≤ 3 := by
  obtain ⟨x, hx'⟩ := MiP.fib_ne (M := M) (Nat.succ_le_of_lt hh) y
  have h1 := (pm1 (gM := gM) p hh hs hg hg1 hx0 hc hc1 hcL hx hF hFb ha hmu x).norm_le ω
  rwa [hx'] at h1

/-- the terms of order 1 in rotated labels vanish in the sum over the cubes. -/
theorem ord1R [LamR] (p : Par M N) (hh : h < N) {F : FF M N} {m m' : Si (side M (h + 1)) → ℂ} {c : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ) → Crit p.K (h + 1) p.x₀ (p.dsp h F (rM (n := side M h) m m' v)) (dZt p h F 1 (rM (n := side M h) m m' v)) (dZt' p h F 1 (rM (n := side M h) m m' v)) (dBt p h F 1 (rM (n := side M h) m m' v)))
    (hs : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ) → ∀ q, HasSum (fun α => c q α * ∏ u, v u ^ α u) (ff p h F 1 (rM (n := side M h) m m' v) q))
    (hd : ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) F fun u => r * y u) 0 0) (u : Lb (side M h)) : ∑ q, c q (ex1 u) = 0 := by
  refine ray_one (C := fun α => ∑ q, c q α) (Φ := fun v => p.actS h (fun _ _ => 0) F (rM (n := side M h) m m' v)) hρ (fun v hv => ?_) u ?_
  · rw [actS_ff p hh _ F _ (hc v hv), Finset.sum_const_zero, add_zero]
    refine (hasSum_sum fun q _ => hs v hv q).congr_fun fun α => ?_
    rw [Finset.sum_mul]
  · have key : ∀ e : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) F (rM (n := side M h) m m' fun u' => r * e u')) 0 0 := fun e =>
      (hd (rM (n := side M h) m m' e)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => congrArg (p.actS h (fun _ _ => 0) F) (rM_smul (n := side M h) m m' r e))
    exact key _

/-- the terms of order 2 at the zero configuration, in rotated labels. -/
theorem ord2R [LamR] (p : Par M N) (hh : h < N) {m m' : Si (side M (h + 1)) → ℂ} {c : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ) → Crit p.K (h + 1) p.x₀ (p.dsp h ⟨0, 0, 0⟩ (rM (n := side M h) m m' v)) (dZt p h ⟨0, 0, 0⟩ 1 (rM (n := side M h) m m' v)) (dZt' p h ⟨0, 0, 0⟩ 1 (rM (n := side M h) m m' v)) (dBt p h ⟨0, 0, 0⟩ 1 (rM (n := side M h) m m' v)))
    (hs : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ) → ∀ q, HasSum (fun α => c q α * ∏ u, v u ^ α u) (ff p h ⟨0, 0, 0⟩ 1 (rM (n := side M h) m m' v) q))
    (hd : ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ fun u => r * y u) 0 0)
    {H H0 : Matrix (Lb (side M h)) (Lb (side M h)) ℝ} (hH : H0.IsSymm)
    (hl : ∀ y : Lb (side M h) → ℂ, Filter.Tendsto (fun r : ℂ => (p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (fun u => r * y u) - p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ 0) / r ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds (1 / 2 * ∑ u, y u * ∑ u', (H u u' : ℂ) * y u')))
    (hr : ∀ y : Lb (side M h) → ℂ, ∑ u, y u * ∑ u', (H0 u u' : ℂ) * y u' = ∑ u, rM (n := side M h) m m' y u * ∑ u', (H u u' : ℂ) * rM (n := side M h) m m' y u') (u u' : Lb (side M h)) :
    (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, c q (ex2 u u') = (H0 u u' : ℂ) := by
  refine coef_two (C := fun α => ∑ q, c q α) (Φ := fun v => p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (rM (n := side M h) m m' v)) hρ (fun v hv => ?_) (ord1R p hh hρ hc hs hd) hH (fun y => ?_) u u'
  · rw [actS_ff p hh _ _ _ (hc v hv), Finset.sum_const_zero, add_zero]
    refine (hasSum_sum fun q _ => hs v hv q).congr_fun fun α => ?_
    rw [Finset.sum_mul]
  · rw [hr y]
    refine (hl (rM (n := side M h) m m' y)).congr fun r => ?_
    show _ = (p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (rM (n := side M h) m m' fun u => r * y u) - p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (rM (n := side M h) m m' 0)) / r ^ 2
    rw [rM_smul (n := side M h) m m' r y, rM_zero (n := side M h) m m']

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

/-- the claims on the coefficients and the form of the exponent `ff` around the family `F`, in the labels rotated by `θ exp(-i phs F)`. -/
structure FrmR [LamR] {M N : ℕ} [NeZero M] (p : Par M N) (h : ℕ) (gM : ℝ) (s : Sys (Si (side M N))) (F : s.Om → FF M N) (θ : Si (side M (h + 1)) → Circle) (cH CH ν₀ ρ CE K₂ c : ℝ)
    (a : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ) (H0 : Matrix (Lb (side M h)) (Lb (side M h)) ℝ) : Prop where
  bd : ∀ x α, s.NB x (a (prj N (h + 1) x) α) (CE / p.ek h ^ 2 * (54 * (p.ek h / ρ)) ^ SeP.dg α * Real.exp (-(gM / 2) * (netL (n := side M h) (prj N (h + 1) x) (SeP.sp α) : ℝ)))
  sum : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ / p.ek h) → ∀ q ω, HasSum (fun α : Lb (side M h) → ℕ => a q α ω * ∏ u, v u ^ α u) (ff p h (F ω) 1 (rT N h (fun x => (θ x : ℂ)) (fun x => (starRingEnd ℂ) (θ x : ℂ)) (F ω).α 1 v) q)
  one : ∀ ω u, ∑ q, a q (ex1 u) ω = 0
  symm : H0.IsSymm
  low : ∀ y : Lb (side M h) → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H0 *ᵥ y)
  up : ∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (H0 *ᵥ y) ≤ CH * (y ⬝ᵥ y)
  dec : ∀ u u', |H0 u u'| ≤ CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ))
  two : ∀ u u' x, prj N (h + 1) x = cbL u → s.NB x (fun ω => (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, a q (ex2 u u') ω - (H0 u u' : ℂ)) (K₂ * c * Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ)))

theorem prod_dg {L : Type} [Fintype L] (α : L → ℕ) {r : ℝ} (hr : 0 ≤ r) : 54 ^ (univ.filter fun u => α u ≠ 0).card * r ^ (∑ u, α u) ≤ (54 * r) ^ SeP.dg α := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (SeP.sp_le α)) (pow_nonneg hr _)

set_option maxHeartbeats 1600000 in
theorem formR [LamR] {δ Mc gM : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (f1 : MinF1 δ Mc gM k) (f3 : MinF3 δ Mc gM k) (ho : MinHol δ Mc k) :
    ∃ cH CH ν₀ ρ CE K₂ cs : ℝ, 0 < cH ∧ cH ≤ 1 ∧ 1 ≤ CH ∧ 0 < ν₀ ∧ 0 < ρ ∧ 1 ≤ CE ∧ 0 ≤ K₂ ∧ 0 < cs ∧ cs ≤ k.c₂ ∧ 6000 * (2100 * cs) ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ cs →
      ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ : ℝ), p.StepOK δ Mc k c h P₀ → ∀ g : ℝ, 0 ≤ g → g ≤ gM / 8 → ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF h (F ω)) → FBd N h s F c →
        ∀ θ : Si (side M (h + 1)) → Circle, ∃ a H0, FrmR p h gM s F θ cH CH ν₀ ρ CE K₂ c a H0 := by
  obtain ⟨cH, CH, ν₀, csV, hcH, hcH1, hCH, hν₀, hcsV, hcsV2, hV⟩ := vacForm δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨CE, cE, hCE, hcE, hcE2, hEL⟩ := engLoc δ Mc gM k hδ hMc hgM hgM1 f1
  have hCm := k.Cm_le
  have hCm0 : 0 < k.Cm := by linarith
  have hc2 := k.c₂_pos
  have hc1 := k.c₁_pos
  have hc0 := k.c₀_pos
  have hkc : k.c₂ ≤ k.c₀ / 25 := le_trans (by nlinarith) k.small.1
  obtain ⟨τ₁, hτd⟩ : ∃ τ₁, τ₁ = min (cE / (2 * k.Cm)) (min (k.c₂ / 2) (1 / 6000)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ₁ := by rw [hτd]; exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hτ1 : k.Cm * (2 * τ₁) ≤ cE := by
    have : τ₁ ≤ cE / (2 * k.Cm) := hτd.le.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hτ2 : 2 * τ₁ ≤ k.c₂ := by
    have : τ₁ ≤ k.c₂ / 2 := hτd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hτ3 : 6000 * τ₁ ≤ 1 := by
    have : τ₁ ≤ 1 / 6000 := hτd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = τ₁ / (3 * (12 * 3 ^ 9)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; positivity
  have hρ1 : 3 * (12 * 3 ^ 9 * ρ) ≤ τ₁ := by rw [hρd]; exact le_of_eq (by field_simp)
  have hSs : 0 ≤ ToP.Ssh (gM / 2 / 4) := ToP.Ssh_nonneg _
  obtain ⟨cs, hcsd⟩ : ∃ cs : ℝ, cs = min csV (min cE (min k.c₂ (min (1 / 12600000) (τ₁ / 8400)))) := ⟨_, rfl⟩
  have hcs0 : 0 < cs := by
    rw [hcsd]; exact lt_min hcsV (lt_min hcE (lt_min hc2 (lt_min (by norm_num) (by positivity))))
  have s1 : cs ≤ csV := hcsd.le.trans (min_le_left _ _)
  have s1' := hcsd.le.trans (min_le_right _ _)
  have s2 : cs ≤ cE := s1'.trans (min_le_left _ _)
  have s2' := s1'.trans (min_le_right _ _)
  have s3 : cs ≤ k.c₂ := s2'.trans (min_le_left _ _)
  have s3' := s2'.trans (min_le_right _ _)
  have s4 : cs ≤ 1 / 12600000 := s3'.trans (min_le_left _ _)
  have s5 : cs ≤ τ₁ / 8400 := s3'.trans (min_le_right _ _)
  obtain ⟨A₄, hA₄⟩ : ∃ A₄ : ℝ, A₄ = 4 * (CE + 5) := ⟨_, rfl⟩
  have hA₄0 : 0 < A₄ := by rw [hA₄]; linarith
  refine ⟨cH, 25 * CH, ν₀, ρ, A₄, 3 * (2 * (A₄ * 54 ^ 2 * (1 / ρ) ^ 2 * (4200 / τ₁) * ToP.Ssh (gM / 2 / 4))), cs, hcH, hcH1, by linarith, hν₀, hρ, by linarith, by positivity, hcs0, s3, by linarith, ?_⟩
  intro c hc hcs M N h _ hh p P₀ hp g hg hgg s hs F hF hFb θ
  have hcD1 : 70000 * c ≤ 1 := by linarith
  have hcD2 : c ≤ k.c₂ := hcs.trans s3
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = τ₁ / (2100 * c) := ⟨_, rfl⟩
  have hTc : T * (2100 * c) ≤ τ₁ := by rw [hTd]; exact le_of_eq (by field_simp)
  have hT4 : 4 ≤ T := by rw [hTd, le_div_iff₀ (by positivity)]; linarith
  have hT2 : 2 / T = 4200 / τ₁ * c := by rw [hTd]; field_simp; norm_num
  have hek := ek_pos p h hp.e_pos
  have hh' : h + 1 ≤ N := hh
  have hpδ := hp.hδ
  have hpM := hp.hMc
  have hx0 := hp.x_nonneg
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ cE := ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hp.x_le).trans (hcs.trans s2)
  have hL := hEL cE hcE le_rfl M N (h + 1) hp.div hh' p hpδ hpM hp.hc₀ hx0 hxx
  have f1' : MinF1 p.δ p.Mc gM k := by rw [hpδ, hpM]; exact f1
  have f3' : MinF3 p.δ p.Mc gM k := by rw [hpδ, hpM]; exact f3
  have ho' : MinHol p.δ p.Mc k := by rw [hpδ, hpM]; exact ho
  have hg1 : g ≤ 1 := by linarith
  have hmu : ∀ x : Si (side M (h + 1)), ‖((θ x : Circle) : ℂ)‖ ≤ 1 := fun x => by rw [Circle.norm_coe]
  have hmu' : ∀ x : Si (side M (h + 1)), ‖(starRingEnd ℂ) ((θ x : Circle) : ℂ)‖ ≤ 1 := fun x => by rw [RCLike.norm_conj, Circle.norm_coe]
  obtain ⟨cc, c₀, hc1', hc2', hc3'⟩ := coefR (gL := gM / 2) p hp.hc₀ hgM hgM1 f1' ho' hp.div hh hp.e_pos hx0 hs hg (by positivity) (by linarith) hc.le hcD1 hcD2 hp.x_le hF hFb hcE2 (by linarith) hL hT4 hρ hTc hρ1 hτ1 hτ2 hτ3 hg1 hmu hmu'
  rw [show (4 : ℝ) * ((CE + 5) / p.ek h ^ 2) = A₄ / p.ek h ^ 2 by rw [hA₄]; ring] at hc1' hc2'
  -- the vacuum form
  have hp2 : p.StepOK δ Mc k k.c₂ h P₀ := stepOK_mono hp hcD2
  obtain ⟨H, hH1, hH2, hH3, hH4, hH5⟩ := hV M N h hh p P₀ (stepOK_mono hp (hcs.trans s1))
  obtain ⟨v1, v2, v3, v4⟩ := vacR (n := side M h) θ hH1 hH2 hH3
  have v5 := vacR_dec (n := side M h) θ (by linarith : (0 : ℝ) ≤ CH) hH4 (fun x => by have := (DeP.hcb5 (M := M) (h := h) x).1; exact this)
  -- the labels in the window
  obtain ⟨b, hbd⟩ : ∃ b : ℝ, b = min (6 * ρ) (min (c / (12 * k.Cm)) (k.c₁ / 6)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbd]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hb1 : b ≤ 6 * ρ := hbd.le.trans (min_le_left _ _)
  have hb2 : 12 * k.Cm * b ≤ c := by
    have := hbd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hb3 : 6 * b ≤ k.c₁ := by have := hbd.le.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hbk : 0 < b / 6 / p.ek h := by positivity
  have hbk1 : b / 6 / p.ek h ≤ ρ / p.ek h := div_le_div_of_nonneg_right (by linarith) hek.le
  have hsm : ∀ {m m' : Si (side M (h + 1)) → ℂ}, (∀ x, ‖m x‖ ≤ 3) → (∀ x, ‖m' x‖ ≤ 3) → ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < b / 6 / p.ek h) → ∀ u, ‖rM (n := side M h) m m' v u‖ ≤ b / p.ek h := fun hm hm' v hv u =>
    (rM_le (n := side M h) hm hm' (by norm_num) hbk.le (fun u => (hv u).le) u).trans (le_of_eq (by ring))
  have hI : ‖(-Complex.I : ℂ)‖ ≤ 1 := by simp
  have hI' : ‖(Complex.I : ℂ)‖ ≤ 1 := by simp
  have hcc1 : 6000 * (2100 * c) ≤ 1 := by linarith
  have hccL : 70000 * (lamHi * c) ≤ 1 := by have a1 := k.lam_le₂ hcD2; have a2 := mul_nonneg lamHi_pos.le hc.le; linarith
  have w1 := fun ω y => pm1_le (gM := gM) p hh hs hg hg1 hx0 hc.le hcc1 hccL hp.x_le hF hFb hI hmu ω y
  have w2 := fun ω y => pm1_le (gM := gM) p hh hs hg hg1 hx0 hc.le hcc1 hccL hp.x_le hF hFb hI' hmu' ω y
  have hcr := fun ω => fun (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ < b / 6 / p.ek h) =>
    (dspW hgM.le p hp.hc₀ f1' f3' hp.div hh hp.e_pos hx0 hc.le hcD2 hp.x_le (hF ω) (TaP.fbd_pt hFb ω) hb0.le hb2 hb3 _ (hsm (w1 ω) (w2 ω) v hv)).1
  have hcr0 := fun (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ < b / 6 / p.ek h) =>
    (dspW hgM.le p hp.hc₀ f1' f3' hp.div hh hp.e_pos hx0 hc.le hcD2 hp.x_le (VaP.crit0 p hh.le) (VaP.fbd_zero h hc.le) hb0.le hb2 hb3 _ (hsm (fun x => (hmu x).trans (by norm_num)) (fun x => (hmu' x).trans (by norm_num)) v hv)).1
  have hfo : ∀ ω, ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) (F ω) fun u => r * y u) 0 0 := fun ω =>
    firstOrd δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho M N h hh p P₀ hp2 (F ω) (hF ω) (MiP.FBd.mono' (TaP.fbd_pt hFb ω) (by linarith))
  have hfo0 : ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ fun u => r * y u) 0 0 :=
    firstOrd δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho M N h hh p P₀ hp2 _ (VaP.crit0 p hh.le) (VaP.fbd_zero h (by positivity))
  have ho2 : ∀ u u' ω, (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, c₀ q (ex2 u u') ω = ((((rA (n := side M h) θ)ᵀ * H * rA (n := side M h) θ) u u' : ℝ) : ℂ) := fun u u' ω =>
    ord2R (c := fun q α => c₀ q α ω) p hh hbk hcr0 (fun v hv q => by
      have h9 := (hc3' v (fun u => (hv u).trans_le hbk1) q ω).2
      rwa [ff_zero p hh, rT_zero] at h9) hfo0 v1 hH5 v4 u u'
  refine ⟨cc, (rA (n := side M h) θ)ᵀ * H * rA (n := side M h) θ, ?_, ?_, ?_, v1, v2, fun y => ?_, v5, ?_⟩
  · intro x α
    refine (hc1' x α).mono (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h7 := prod_dg α (r := p.ek h / ρ) (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h7 (by positivity)
  · exact fun v hv q ω => (hc3' v hv q ω).1
  · exact fun ω u => ord1R (c := fun q α => cc q α ω) p hh hbk (hcr ω) (fun v hv q => (hc3' v (fun u => (hv u).trans_le hbk1) q ω).1) (hfo ω) u
  · have h7 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact (v3 y).trans (mul_le_mul_of_nonneg_right (by linarith) h7)
  · intro u u' x hx
    have h7 := ord2_NB (gL := gM / 2) (comap_lip hs hg hh) hh (by positivity) (by linarith) (A := A₄ / p.ek h ^ 2) (r := p.ek h / ρ) (θ := 2 / T) (by positivity) (by positivity) (by positivity) hc2' u u'
    have h8 : s.NB (upv N (h + 1) (cbL u)) (fun ω => (@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, (cc q (ex2 u u') ω - c₀ q (ex2 u u') ω)) _ := h7
    have h9 : dT x (upv N (h + 1) (cbL u)) ≤ 1 * 5 ^ (N - h) := by
      have h10 := MiP.dT_fib hh' (x := x) (x' := upv N (h + 1) (cbL u)) ((prj_upv hh _).trans hx.symm)
      have h11 : 5 ^ (N - (h + 1)) ≤ 5 ^ (N - h) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine ((MiP.mv hs hg hg1 1 h9 h8).congr fun ω => ?_).mono (le_of_eq ?_)
    · rw [Finset.sum_sub_distrib, mul_sub, ho2]
    · rw [hT2, show gM / 2 / 4 = gM / 8 by ring]
      field_simp

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

open VeP

section
variable {Q' Q L : Type} [Fintype Q] [Fintype L]

/-- **all orders at least 1**: a function that is a power series in the labels with small coefficients that decay in the network (as `VeP.t3_bd`). -/
theorem t1_bd {d : Q → Q → ℕ} {cb : L → Q} (hcb : ∀ z, (labs cb {z}).card ≤ 5) {S : Sys Q'} {x : Q'} {q : Q} {f : (L → ℝ) → S.Om → ℝ} {a : (L → ℕ) → S.Om → ℂ} {D θ PP gE β lam : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hP : 0 < PP) (hg : 0 ≤ β) (hβ : β ≤ gE)
    (hs : 8 * (θ * PP) ≤ 1) (hl : 128 * (θ * PP) ≤ lam) (hl3 : D * (128 * (θ * PP)) ≤ lam)
    (ha : ∀ α, S.NB x (a α) (D * θ ^ SeP.dg α * Real.exp (-gE * (netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) : ℝ))))
    (hf : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => a α ω * ((SeP.mo η α : ℝ) : ℂ)) ((f η ω : ℝ) : ℂ)) (U : Finset Q) (hU : U.Nonempty) (η : L → ℝ) (hη : ∀ u, |η u| ≤ PP) :
      S.NB x (Mix cb U (fun η ω => ((f η ω : ℝ) : ℂ)) η) (lam ^ U.card * (Real.exp (-β * (nq d q U : ℝ)) * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|))) := by
  have hexp1 : ∀ n : ℕ, Real.exp (-gE * (n : ℝ)) ≤ 1 := fun n => Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  have hfr : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => (a α ω).re * SeP.mo η α) (f η ω) := fun η hη ω => by
    have h1 := Complex.hasSum_re (hf η hη ω)
    simpa [Complex.re_mul_ofReal] using h1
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
        by_contra h6
        refine hα (funext fun u => ?_)
        have h7 : SeP.dg α = 0 := by omega
        exact (Finset.sum_eq_zero_iff.1 h7) u (Finset.mem_univ u)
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
  set C0 : ℝ := D * 2 ^ U.card * (2 * ϑ) ^ U.card * E with hC0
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
    have hmax : U.card ≤ SeP.dg α := hcard
    have hx1 : Real.exp (-gE * (netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) : ℝ)) ≤ Real.exp (-β * (nq d q U : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      have h5 : (nq d q U : ℝ) ≤ netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) := by exact_mod_cast nq_lab hc.2
      have h6 : (0 : ℝ) ≤ nq d q U := Nat.cast_nonneg _
      nlinarith
    have hpow : θ ^ SeP.dg α * PP ^ (SeP.dg α - 1) = PP⁻¹ * ((2 * ϑ) ^ SeP.dg α * (1 / 2) ^ SeP.dg α) := by
      rw [← mul_pow, show 2 * ϑ * (1 / 2) = θ * PP by rw [hϑ]; ring, mul_pow]
      have : PP ^ SeP.dg α = PP ^ (SeP.dg α - 1) * PP := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    have hpow2 : (2 * ϑ) ^ SeP.dg α ≤ (2 * ϑ) ^ U.card := pow_le_pow_of_le_one (by positivity) (by linarith) hmax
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
  have h2 : (2 : ℝ) ^ U.card * 2 ^ (5 * U.card) ≤ 64 ^ U.card := by
    rw [← pow_add, show U.card + 5 * U.card = 6 * U.card by ring, pow_mul]
    exact le_of_eq (by norm_num)
  have h3 : D * (128 * ϑ) ^ U.card ≤ lam ^ U.card := by
    have h4 : U.card = 1 + (U.card - 1) := by omega
    have hl0 : 0 ≤ lam := le_trans (by positivity) hl
    calc D * (128 * ϑ) ^ U.card = D * (128 * ϑ) * (128 * ϑ) ^ (U.card - 1) := by
          conv_lhs => rw [h4, pow_add, pow_one]
          ring
      _ ≤ lam * lam ^ (U.card - 1) := mul_le_mul hl3 (pow_le_pow_left₀ (by positivity) hl _) (by positivity) hl0
      _ = lam ^ U.card := by conv_rhs => rw [h4, pow_add, pow_one]
  calc C0 * 2 ^ (5 * U.card) = D * (2 * ϑ) ^ U.card * (2 ^ U.card * 2 ^ (5 * U.card)) * E := by rw [hC0]; ring
    _ ≤ D * (2 * ϑ) ^ U.card * 64 ^ U.card * E := by gcongr
    _ = D * (128 * ϑ) ^ U.card * E := by
      rw [mul_assoc D, ← mul_pow]; congr 3; ring
    _ ≤ lam ^ U.card * E := mul_le_mul_of_nonneg_right h3 hE0

/-- a power series in the labels is measurable where the labels stay in the box. -/
theorem ser_meas {f : (L → ℝ) → ℝ} {a : (L → ℕ) → ℂ} {PP : ℝ} (hf : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → HasSum (fun α => a α * ((SeP.mo η α : ℝ) : ℂ)) ((f η : ℝ) : ℂ)) {φ : (L → ℝ) → (L → ℝ)} (hφ : Measurable φ) (hb : ∀ η u, |φ η u| ≤ PP) : Measurable fun η => f (φ η) := by
  have hmo : ∀ α : L → ℕ, Measurable fun η : L → ℝ => SeP.mo (φ η) α := fun α => by
    unfold SeP.mo
    refine Finset.measurable_prod _ fun u _ => ?_
    have h1 : Measurable fun η : L → ℝ => φ η u := (measurable_pi_apply u).comp hφ
    exact h1.pow_const _
  have h2 : Measurable fun η => ((f (φ η) : ℝ) : ℂ) := by
    refine measurable_of_tendsto_metrizable' Filter.atTop (f := fun (T : Finset (L → ℕ)) (η : L → ℝ) => ∑ α ∈ T, a α * ((SeP.mo (φ η) α : ℝ) : ℂ)) (fun T => ?_) (tendsto_pi_nhds.2 fun η => hf (φ η) (hb η))
    refine Finset.measurable_sum _ fun α _ => ?_
    have h3 : Measurable fun η : L → ℝ => ((SeP.mo (φ η) α : ℝ) : ℂ) := Complex.measurable_ofReal.comp (hmo α)
    exact h3.const_mul _
  have h4 := Complex.measurable_re.comp h2
  exact h4

end

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

/-! ## Part 8: a local function of the displaced configuration, in rotated labels -/

theorem dsp_rT [LamR] {M N h : ℕ} [NeZero M] (p : Par M N) (F : FF M N) (mu mu' : Si (side M (h + 1)) → ℂ) (v : Lb (side M h) → ℂ) :
    solv p.K (h + 1) p.x₀ p.c₀ (F.dat (h + 1) p.x₀ + (TyR.dgL (pm N h (-Complex.I) mu F.α 1) ∘ₗ TaP.dsZL (n := side M h) (p.ep h)) v) (F.dat' (h + 1) p.x₀ + (TyR.dgL (pm N h Complex.I mu' F.α 1) ∘ₗ TaP.dsZL' (n := side M h) (p.ep h)) v)
      (Qb N (h + 1) F.α + (show Bf M (h + 1) from TaP.dsBL (n := side M h) (p.ep h) v)) = p.dsp h F (rT N h mu mu' F.α 1 v) := by
  unfold Par.dsp
  have e1 : (F.dat (h + 1) p.x₀ + (TyR.dgL (pm N h (-Complex.I) mu F.α 1) ∘ₗ TaP.dsZL (n := side M h) (p.ep h)) v) = fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) (rT N h mu mu' F.α 1 v) x := funext fun x => by
    unfold rT; rw [rM_Z]; rfl
  have e2 : (F.dat' (h + 1) p.x₀ + (TyR.dgL (pm N h Complex.I mu' F.α 1) ∘ₗ TaP.dsZL' (n := side M h) (p.ep h)) v) = fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) (rT N h mu mu' F.α 1 v) x := funext fun x => by
    unfold rT; rw [rM_Z']; rfl
  rw [e1, e2]; rfl

theorem serW [LamR] {δ Mc gM : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (f1 : MinF1 δ Mc gM k) (f3 : MinF3 δ Mc gM k) (ho : MinHol δ Mc k) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 0 < p.e₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ →
      ∀ (gf cf B ρ g gL c : ℝ) (f : Si (side M (h + 1)) → FF M N → ℂ), 0 < gf → gf ≤ gM → 0 < cf → cf ≤ k.c₂ → Loc p gf cf (h + 1) f B → 0 ≤ B → 0 ≤ g → g ≤ 1 → 0 ≤ gL → gL ≤ 1 → g / 5 + gL ≤ gf → 0 < ρ → 3 * (12 * 3 ^ 9 * ρ) ≤ cf / C₁ →
        0 ≤ c → c ≤ cf / 2 → 6000 * (2100 * c) ≤ 1 → p.x₀ * 5 ^ (N - h) ≤ c → ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF h (F ω)) → FBd N h s F c →
          ∀ mu mu' : Si (side M (h + 1)) → ℂ, (∀ x, ‖mu x‖ ≤ 1) → (∀ x, ‖mu' x‖ ≤ 1) → ∀ q : Si (side M (h + 1)), ∃ a : (Lb (side M h) → ℕ) → s.Om → ℂ,
            (∀ x, prj N (h + 1) x = q → ∀ α, s.NB x (a α) (B * (54 * (p.ek h / ρ)) ^ SeP.dg α * Real.exp (-gL * (netL (n := side M h) q (SeP.sp α) : ℝ)))) ∧
            ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ / p.ek h) → ∀ ω, HasSum (fun α : Lb (side M h) → ℕ => a α ω * ∏ u, v u ^ α u) (f q (p.dsp h (F ω) (rT N h mu mu' (F ω).α 1 v))) := by
  obtain ⟨C₁, hC₁, hT⟩ := tayLo δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  refine ⟨C₁, hC₁, ?_⟩
  intro M N h _ hh p hpδ hpM hpc he hd hx0 gf cf B ρ g gL c f hgf hgfM hcf hcf2 hf hB hg hg1 hgL hgL1 hsum hρ hρ1 hc hcc hc1 hx s hs F hF hFb mu mu' hmu hmu' q
  have hh' : h + 1 ≤ N := hh
  have hek := ek_pos p h he
  have hxx : p.x₀ * 5 ^ (N - (h + 1)) ≤ c := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hx0).trans hx
  have hF' : ∀ ω, p.CritF (h + 1) (F ω) := fun ω => (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ (hF ω)).2.2 (h + 1) (Nat.le_succ h) hh
  have hFb' : FBd N (h + 1) s F (cf / 2) := MiP.FBd.mono' (TaP.fbd_up hc hh hFb) (by linarith)
  set w := TaP.lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL with hw
  have hs1 : SysH N (h + 1) gf (s.prod w.discs) := by
    have h1 : w.discs.Lip dT 1 (gL * (1 / 5 : ℝ) ^ (N - (h + 1))) := netWts_lip _ _ _ _ _ _
    have h2 := (prodNB s w.discs (MiP.lft (M := M) hh.le fun _ => 0)).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one hs h1
    rw [one_mul] at h2
    refine TaP.lip_mono h2 ?_
    have e : N - h = (N - (h + 1)) + 1 := by omega
    calc g * (1 / 5 : ℝ) ^ (N - h) + gL * (1 / 5 : ℝ) ^ (N - (h + 1)) = (g / 5 + gL) * (1 / 5 : ℝ) ^ (N - (h + 1)) := by rw [e, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)
  have hR : 0 < 2 * ρ / p.ek h := by positivity
  have hD := TaP.dbd_step (h := h) p he hh hρ hgL hgL1 (le_refl (12 * 3 ^ 9 * ρ))
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have hfin : 3 * (12 * 3 ^ 9 * ρ * (1 / 5 : ℝ) ^ (N - (h + 1))) ≤ cf / C₁ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hρ1 h5.le
  have hcL : 70000 * (lamHi * c) ≤ 1 := by have a1 := k.lam_le₂ (show c ≤ k.c₂ by linarith); have a2 := mul_nonneg lamHi_pos.le hc; linarith
  have m1 := pm1 (gM := gM) p hh hs hg hg1 hx0 hc hc1 hcL hx hF hFb (a := -Complex.I) (by simp) hmu
  have m2 := pm1 (gM := gM) p hh hs hg hg1 hx0 hc hc1 hcL hx hF hFb (a := Complex.I) (by simp) hmu'
  have hDB : DBd N (h + 1) (s.prod w.discs) (fun v => (TyR.dgL (pm N h (-Complex.I) mu (F (fstO v)).α 1) ∘ₗ TaP.dsZL (n := side M h) (p.ep h)) (discV w (2 * ρ / p.ek h) v))
      (fun v => (TyR.dgL (pm N h Complex.I mu' (F (fstO v)).α 1) ∘ₗ TaP.dsZL' (n := side M h) (p.ep h)) (discV w (2 * ρ / p.ek h) v)) (fun v => TaP.dsBL (n := side M h) (p.ep h) (discV w (2 * ρ / p.ek h) v)) (cf / C₁) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
    · exact ((NeP.fst_NB (s' := w.discs) (m1 x)).mul (NeP.snd_NB (s := s) (hD.ζ_le x))).mono hfin
    · exact ((NeP.fst_NB (s' := w.discs) (m2 x)).mul (NeP.snd_NB (s := s) (hD.ζ'_le x))).mono hfin
    · refine (NeP.snd_NB (s := s) (hD.a_le x μ)).mono (le_trans ?_ hfin)
      have : 0 ≤ 12 * 3 ^ 9 * ρ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
      linarith
  obtain ⟨a, -, a1, a2⟩ := hT M N (h + 1) hh' p hpδ hpM hpc hd hx0 (hxx.trans (by linarith)) gf cf B f hgf hgfM hcf hcf2 hf s (Lb (side M h)) w hs1 F hF' hFb'
    (fun ω => TyR.dgL (pm N h (-Complex.I) mu (F ω).α 1) ∘ₗ TaP.dsZL (n := side M h) (p.ep h)) (fun ω => TyR.dgL (pm N h Complex.I mu' (F ω).α 1) ∘ₗ TaP.dsZL' (n := side M h) (p.ep h)) (fun _ => TaP.dsBL (n := side M h) (p.ep h)) (2 * ρ / p.ek h) hR hDB q
  have hR2 : 2 * ρ / p.ek h / 2 = ρ / p.ek h := by ring
  rw [hR2] at a1 a2
  refine ⟨a, fun x hxq α => ?_, fun v hv ω => ?_⟩
  · refine (a1 x hxq α).mono ?_
    set S : Finset (Lb (side M h)) := univ.filter fun u => α u ≠ 0 with hS
    have hW0 : 0 < w.wt x S := zero_lt_one.trans_le (w.one_le x S)
    have hlow : Real.exp (gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) ≤ 27 ^ S.card * w.wt x S := TaP.lbW_low (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL hgL1 x S
    rw [hxq] at hlow
    have hinv : (w.wt x S)⁻¹ ≤ 27 ^ S.card * Real.exp (-gL * (netL (n := side M h) q S : ℝ)) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hW0 (Real.exp_pos _), one_mul]
      exact hlow
    have h3 : (p.ek h / ρ) = (ρ / p.ek h)⁻¹ := (inv_div _ _).symm
    have h7 := prod_dg α (r := p.ek h / ρ) (by positivity)
    calc 2 ^ S.card * B / ((ρ / p.ek h) ^ (∑ u, α u) * w.wt x S) = 2 ^ S.card * (B * (p.ek h / ρ) ^ (∑ u, α u)) * (w.wt x S)⁻¹ := by rw [h3, inv_pow]; field_simp
      _ ≤ 2 ^ S.card * (B * (p.ek h / ρ) ^ (∑ u, α u)) * (27 ^ S.card * Real.exp (-gL * (netL (n := side M h) q S : ℝ))) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = B * (54 ^ S.card * (p.ek h / ρ) ^ (∑ u, α u)) * Real.exp (-gL * (netL (n := side M h) q S : ℝ)) := by rw [show (54 : ℝ) = 2 * 27 by norm_num, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hB) (Real.exp_pos _).le
  · have h1 := a2 v hv ω
    exact Eq.mp (congrArg (fun G => HasSum (fun α : Lb (side M h) → ℕ => a α ω * ∏ u, v u ^ α u) (f q G)) (dsp_rT p (F ω) mu mu' v)) h1

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

/-! ## Part 9: the form and the energies of the hole-free side -/

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {s : Sys (Si (side M g.N))}

/-- the constant part of the phases. -/
def th0 (M : ℕ) [NeZero M] (h : ℕ) (lam : Si (side M h) → ℝ) (x : Si (side M (h + 1))) : Circle := Circle.exp (-(lam (bl (n := side M h) x)))

theorem phs_im [LamR] (hh : h < g.N) {F : FF M g.N} (hF : F.Real) (x : Si (side M (h + 1))) : (phs g.N h F.α x).im = 0 := by
  have hα : MiP.cj F.α = F.α := funext fun b => Complex.conj_eq_iff_im.2 (hF.2 b)
  have h1 := phs_cj hh F.α x
  rw [hα] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- the rotated labels of the step, for real labels at a real configuration. -/
theorem rT_real [LamR] (hh : h < g.N) {F : FF M g.N} (hF : F.Real) (lam : Si (side M h) → ℝ) (η : Lb (side M h) → ℝ) :
    rT g.N h (fun x => (th0 M h lam x : ℂ)) (fun x => (starRingEnd ℂ) (th0 M h lam x : ℂ)) F.α 1 (fun u => ((η u : ℝ) : ℂ)) = fun u => ((LaP.Ro (n := side M h) (P.phR h lam F) η u : ℝ) : ℂ) := by
  have hp : ∀ x, phs g.N h F.α x = (((phs g.N h F.α x).re : ℝ) : ℂ) := fun x => Complex.ext (by simp) (by simp [phs_im hh hF x])
  have e1 : pm g.N h (-Complex.I) (fun x => (th0 M h lam x : ℂ)) F.α 1 = fun x => ((P.phR h lam F x : Circle) : ℂ) := funext fun x => by
    show ((Circle.exp (-(lam (bl (n := side M h) x))) : Circle) : ℂ) * Complex.exp (-Complex.I * (1 * phs g.N h F.α x)) = ((Circle.exp (-(lam (bl (n := side M h) x) + (phs g.N h F.α x).re)) : Circle) : ℂ)
    rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    conv_lhs => rw [hp x]
    congr 1; push_cast; ring
  have e2 : pm g.N h Complex.I (fun x => (starRingEnd ℂ) (th0 M h lam x : ℂ)) F.α 1 = fun x => (starRingEnd ℂ) ((P.phR h lam F x : Circle) : ℂ) := funext fun x => by
    show (starRingEnd ℂ) ((Circle.exp (-(lam (bl (n := side M h) x))) : Circle) : ℂ) * Complex.exp (Complex.I * (1 * phs g.N h F.α x)) = (starRingEnd ℂ) ((Circle.exp (-(lam (bl (n := side M h) x) + (phs g.N h F.α x).re)) : Circle) : ℂ)
    rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
    conv_lhs => rw [hp x]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  unfold rT
  rw [e1, e2]
  exact funext fun u => rM_real (n := side M h) (P.phR h lam F) η u

variable {gM cH CH ν₀ ρ CE K₂ c : ℝ} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {a : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ} {H0 : Matrix (Lb (side M h)) (Lb (side M h)) ℝ}

theorem mo_cast {L : Type} [Fintype L] (η : L → ℝ) (α : L → ℕ) : ∏ u, ((η u : ℝ) : ℂ) ^ α u = ((SeP.mo η α : ℝ) : ℂ) := by
  unfold SeP.mo; push_cast; rfl

theorem win_lt {ek PP ρ : ℝ} (hρ : 0 < ρ) (hek : 0 < ek) (hs : 8 * (54 * (ek / ρ) * PP) ≤ 1) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ PP) (u : Lb (side M h)) : ‖((η u : ℝ) : ℂ)‖ < ρ / ek := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (hη u).trans_lt ?_
  rw [lt_div_iff₀ hek]
  have h1 : ek / ρ * PP * ρ = PP * ek := by field_simp
  have h2 : ek / ρ * PP ≤ 1 / 432 := by linarith
  nlinarith

/-- the energies as real power series in the labels of the step. -/
theorem eH_ser [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) (hη : ∀ u, |η u| ≤ P.PP h) (ω : s.Om) : HasSum (fun α => (((a q α ω).re : ℝ) : ℂ) * ((SeP.mo η α : ℝ) : ℂ)) ((P.eH h lam (F ω) q η : ℝ) : ℂ) := by
  have h1 := H.sum (fun u => ((η u : ℝ) : ℂ)) (win_lt hρ hek hs hη) q ω
  rw [rT_real (P := P) hh (hre ω)] at h1
  have h2 := Complex.hasSum_re h1
  have h3 : HasSum (fun α => (a q α ω).re * SeP.mo η α) (P.eH h lam (F ω) q η) := by
    refine h2.congr_fun fun α => ?_
    rw [mo_cast, Complex.re_mul_ofReal]
  refine (Complex.hasSum_ofReal.2 h3).congr_fun fun α => ?_
  push_cast; rfl

theorem eH_C2 [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 ≤ gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (q : Si (side M (h + 1))) (ω : s.Om) : VeP.C2 (P.eH h lam (F ω) q) ∧ (∀ u, dv1 (P.eH h lam (F ω) q) u = (a q (ex1 u) ω).re) ∧ ∀ u u', dv2 (P.eH h lam (F ω) q) u u' = (@ite ℝ (u = u') (Classical.propDecidable _) 2 1) * (a q (ex2 u u') ω).re := by
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (Nat.succ_le_of_lt hh) q
  refine VeP.ser_C2 (f := P.eH h lam (F ω) q) (A := fun α => (a q α ω).re) (D := CE / P.p.ek h ^ 2) (θ := 54 * (P.p.ek h / ρ)) (r := P.PP h) (by positivity) (by positivity) hPP (by linarith) (fun α => ?_) fun η hη => ?_
  · have h1 := (H.bd x α).norm_le ω
    rw [hx] at h1
    refine (Complex.abs_re_le_norm _).trans (h1.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)))
    have : (0 : ℝ) ≤ (netL (n := side M h) q (SeP.sp α) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := Complex.hasSum_re (eH_ser hh hre H hρ hek hs q η hη ω)
    refine h1.congr_fun fun α => ?_
    show _ = ((((a q α ω).re : ℝ) : ℂ) * ((SeP.mo η α : ℝ) : ℂ)).re
    rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- the form is the real part of the coefficients of order 2. -/
theorem MH_eq [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 ≤ gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (ω : s.Om) (u u' : Lb (side M h)) : P.MH h lam (F ω) u u' = ((@ite ℂ (u = u') (Classical.propDecidable _) 2 1) * ∑ q, a q (ex2 u u') ω).re := by
  have h1 : P.MH h lam (F ω) u u' = ∑ q, (@ite ℝ (u = u') (Classical.propDecidable _) 2 1) * (a q (ex2 u u') ω).re :=
    Finset.sum_congr rfl fun q _ => (eH_C2 hh hre H hgM hCE hρ hek hPP hs q ω).2.2 u u'
  rw [h1, ← Finset.mul_sum, ← Complex.re_sum]
  split_ifs
  · simp
  · simp

/-- the terms of order 1 cancel. -/
theorem dv1_sum [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 ≤ gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (ω : s.Om) (u : Lb (side M h)) : ∑ q, dv1 (P.eH h lam (F ω) q) u = 0 := by
  have h1 : ∑ q, dv1 (P.eH h lam (F ω) q) u = ∑ q, (a q (ex1 u) ω).re := Finset.sum_congr rfl fun q _ => (eH_C2 hh hre H hgM hCE hρ hek hPP hs q ω).2.1 u
  rw [h1, ← Complex.re_sum, H.one, Complex.zero_re]

/-- the Taylor polynomials of order 2 add up to the form. -/
theorem T2_sumH [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 ≤ gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (ω : s.Om) (η : Lb (side M h) → ℝ) : ∑ q, VeP.T2 (P.eH h lam (F ω) q) η = 1 / 2 * (η ⬝ᵥ (P.MH h lam (F ω) *ᵥ η)) := by
  have hd := dv1_sum hh hre H hgM hCE hρ hek hPP hs ω
  have h1 : ∑ q, ∑ u, dv1 (P.eH h lam (F ω) q) u * η u = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [← Finset.sum_mul, hd u, zero_mul]
  have h2 : ∑ q, ∑ u, ∑ u', dv2 (P.eH h lam (F ω) q) u u' * (η u * η u') = η ⬝ᵥ (P.MH h lam (F ω) *ᵥ η) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    show _ = η u * ∑ u', P.MH h lam (F ω) u u' * η u'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [← Finset.sum_mul]
    show (∑ q, dv2 (P.eH h lam (F ω) q) u u') * (η u * η u') = η u * ((∑ q, dv2 (P.eH h lam (F ω) q) u u') * η u')
    ring
  unfold VeP.T2
  rw [Finset.sum_add_distrib, h1, zero_add, ← Finset.mul_sum, h2]

end

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

/-! ## Part 10: the class of the form and its dependence on the parameters -/

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {s : Sys (Si (side M g.N))}

/-- sums over the labels of a function of the cube. -/
theorem lab_sum [LamR] (f : Si (side M (h + 1)) → ℝ) (hf : ∀ q, 0 ≤ f q) : ∑ u : Lb (side M h), f (cbL (n := side M h) u) ≤ 5 * ∑ q, f q := by
  rw [← Finset.sum_fiberwise (univ : Finset (Lb (side M h))) (fun u => (cbL (n := side M h) u : Si (side M (h + 1)))) (fun u => f (cbL (n := side M h) u)), Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have h1 : ∑ u ∈ univ.filter (fun u : Lb (side M h) => (cbL (n := side M h) u : Si (side M (h + 1))) = q), f (cbL (n := side M h) u) = ∑ u ∈ univ.filter (fun u : Lb (side M h) => (cbL (n := side M h) u : Si (side M (h + 1))) = q), f q :=
    Finset.sum_congr rfl fun u hu => congrArg f (Finset.mem_filter.1 hu).2
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have h2 : ((univ.filter fun u : Lb (side M h) => (cbL (n := side M h) u : Si (side M (h + 1))) = q).card : ℝ) ≤ 5 := by
    have h3 : (univ.filter fun u : Lb (side M h) => VeP.cbh M h u = q).card ≤ 5 := (DeP.hcb5 (M := M) (h := h) q).1
    exact_mod_cast h3
  exact mul_le_mul_of_nonneg_right h2 (hf q)

theorem row_sum [LamR] {t : ℝ} (ht : 0 < t) (u : Lb (side M h)) : ∑ u' : Lb (side M h), Real.exp (-t * (dT (cbL (n := side M h) u) (cbL (n := side M h) u') : ℝ)) ≤ 5 * ToP.Ssh t :=
  (lab_sum (M := M) (h := h) (fun q => Real.exp (-t * (dT (cbL (n := side M h) u) q : ℝ))) fun q => (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (ToP.shell (MiP.cubesT (n := side M (h + 1))) ht _) (by norm_num))

variable {gM cH CH ν₀ ρ CE K₂ c : ℝ} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {a : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ} {H0 : Matrix (Lb (side M h)) (Lb (side M h)) ℝ}

/-- the distance of the form to the rotated vacuum form, in the norms. -/
theorem MH_two [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 ≤ gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (u u' : Lb (side M h)) (x : Si (side M g.N)) (hx : prj g.N (h + 1) x = cbL u) : s.NB x (fun ω => ((P.MH h lam (F ω) u u' - H0 u u' : ℝ) : ℂ)) (K₂ * c * Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ))) := by
  refine (TyR.NB_re (H.two u u' x hx)).congr fun ω => ?_
  rw [MH_eq hh hre H hgM hCE hρ hek hPP hs ω u u', Complex.sub_re, Complex.ofReal_re]

theorem MH_symm [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 ≤ gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (ω : s.Om) : (P.MH h lam (F ω)).IsSymm := by
  refine Matrix.IsSymm.ext fun u u' => ?_
  rw [MH_eq hh hre H hgM hCE hρ hek hPP hs ω u' u, MH_eq hh hre H hgM hCE hρ hek hPP hs ω u u', SeP.ex2_comm]
  by_cases e : u = u'
  · subst e; rfl
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

/-- **the class of the form.** -/
theorem MH_cls [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 < gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (hK : 0 ≤ K₂ * c) (hCH : 0 ≤ CH) (ω : s.Om) :
    (∀ y : Lb (side M h) → ℝ, (cH - K₂ * c * (5 * ToP.Ssh (gM / 8))) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.MH h lam (F ω) *ᵥ y)) ∧ (∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (P.MH h lam (F ω) *ᵥ y) ≤ (CH + K₂ * c * (5 * ToP.Ssh (gM / 8))) * (y ⬝ᵥ y)) ∧
      ∀ u u', |P.MH h lam (F ω) u u'| ≤ (CH + K₂ * c) * Real.exp (-(min ν₀ (gM / 8)) * (dT (cbL u) (cbL u') : ℝ)) := by
  have hE : ∀ u u', |(P.MH h lam (F ω) - H0) u u'| ≤ K₂ * c * Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ)) := fun u u' => by
    obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (Nat.succ_le_of_lt hh) (cbL (n := side M h) u)
    have h1 := (MH_two hh hre H hgM.le hCE hρ hek hPP hs u u' x hx).norm_le ω
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have r1 : ∀ u : Lb (side M h), ∑ u', K₂ * c * Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ)) ≤ K₂ * c * (5 * ToP.Ssh (gM / 8)) := fun u => by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (row_sum (by positivity) u) hK
  have r2 : ∀ u' : Lb (side M h), ∑ u, K₂ * c * Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ)) ≤ K₂ * c * (5 * ToP.Ssh (gM / 8)) := fun u' => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) (r1 u')
    rw [MiP.dT_comm]
  have hdec : ∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (P.MH h lam (F ω) *ᵥ y) = y ⬝ᵥ (H0 *ᵥ y) + y ⬝ᵥ ((P.MH h lam (F ω) - H0) *ᵥ y) := fun y => by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  refine ⟨fun y => ?_, fun y => ?_, fun u u' => ?_⟩
  · have h1 := ToP.schur _ _ _ hE r1 r2 y
    have h2 := H.low y
    rw [hdec y]; linarith
  · have h1 := ToP.schur (-(P.MH h lam (F ω) - H0)) _ _ (fun u u' => by rw [Matrix.neg_apply, abs_neg]; exact hE u u') r1 r2 y
    have h2 := H.up y
    rw [Matrix.neg_mulVec, dotProduct_neg] at h1
    rw [hdec y]; linarith
  · have h1 := hE u u'
    have h2 := H.dec u u'
    have h3 : P.MH h lam (F ω) u u' = H0 u u' + (P.MH h lam (F ω) - H0) u u' := by rw [Matrix.sub_apply]; ring
    have hd : (0 : ℝ) ≤ (dT (cbL u) (cbL u') : ℝ) := Nat.cast_nonneg _
    have e1 : Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ)) ≤ Real.exp (-(min ν₀ (gM / 8)) * (dT (cbL u) (cbL u') : ℝ)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hd)
    have e2 : Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ)) ≤ Real.exp (-(min ν₀ (gM / 8)) * (dT (cbL u) (cbL u') : ℝ)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hd)
    rw [h3]
    calc _ ≤ |H0 u u'| + |(P.MH h lam (F ω) - H0) u u'| := abs_add_le _ _
      _ ≤ CH * Real.exp (-(min ν₀ (gM / 8)) * (dT (cbL u) (cbL u') : ℝ)) + K₂ * c * Real.exp (-(min ν₀ (gM / 8)) * (dT (cbL u) (cbL u') : ℝ)) :=
          add_le_add (h2.trans (mul_le_mul_of_nonneg_left e1 hCH)) (h1.trans (mul_le_mul_of_nonneg_left e2 hK))
      _ = _ := by ring

/-- **the dependence of the form on the parameters.** -/
theorem MH_dif [LamR] (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 < gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (hK : 0 ≤ K₂ * c) (ω₀ : s.Om) (u u' : Lb (side M h)) (x : Si (side M g.N)) (hx : prj g.N (h + 1) x = cbL u) :
    s.NB x (fun ω => ((P.MH h lam (F ω) u u' - P.MH h lam (F ω₀) u u' : ℝ) : ℂ)) (2 * (K₂ * c) * Real.exp (-(gM / 8) * (dT (cbL u) (cbL u') : ℝ))) := by
  have h1 := MH_two hh hre H hgM.le hCE hρ hek hPP hs u u' x hx
  have h2 := h1.norm_le ω₀
  refine ((h1.sub (Sys.NB.const x ((P.MH h lam (F ω₀) u u' - H0 u u' : ℝ) : ℂ))).congr fun ω => ?_).mono ?_
  · push_cast; ring
  · linarith

end

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

/-! ## Part 11: the rest of the step and the identity of the exponent -/

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {h : ℕ} {s : Sys (Si (side M g.N))}
variable {gM cH CH ν₀ ρ CE K₂ c : ℝ} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {a : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ} {H0 : Matrix (Lb (side M h)) (Lb (side M h)) ℝ}

theorem labs5 (z : Si (side M (h + 1))) : (labs (VeP.cbh M h) {z}).card ≤ 5 :=
  (Finset.card_le_card fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton.1 (SeP.mem_labs.1 hu)⟩).trans (DeP.hcb5 (M := M) (h := h) z).1

/-- the interactions as real power series in the labels of the step. -/
theorem wH_ser (hh : h < g.N) (hre : ∀ ω, (F ω).Real) {ρ₁ : ℝ} (hρ : 0 < ρ₁) (hek : 0 < P.p.ek h) (hs : 8 * (54 * (P.p.ek h / ρ₁) * P.PP h) ≤ 1) {q : Si (side M (h + 1))} {b : (Lb (side M h) → ℕ) → s.Om → ℂ}
    (hb : ∀ v : Lb (side M h) → ℂ, (∀ u, ‖v u‖ < ρ₁ / P.p.ek h) → ∀ ω, HasSum (fun α : Lb (side M h) → ℕ => b α ω * ∏ u, v u ^ α u) (P.p.WW P.μ₀ (h + 1) q (P.p.dsp h (F ω) (rT g.N h (fun x => (th0 M h lam x : ℂ)) (fun x => (starRingEnd ℂ) (th0 M h lam x : ℂ)) (F ω).α 1 v))))
    (η : Lb (side M h) → ℝ) (hη : ∀ u, |η u| ≤ P.PP h) (ω : s.Om) : HasSum (fun α => (((b α ω).re : ℝ) : ℂ) * ((SeP.mo η α : ℝ) : ℂ)) ((P.wH h lam (F ω) q η : ℝ) : ℂ) := by
  have h1 := hb (fun u => ((η u : ℝ) : ℂ)) (win_lt hρ hek hs hη) ω
  rw [rT_real (P := P) hh (hre ω)] at h1
  have h2 := Complex.hasSum_re h1
  have h3 : HasSum (fun α => (b α ω).re * SeP.mo η α) (P.wH h lam (F ω) q η) := by
    refine h2.congr_fun fun α => ?_
    rw [mo_cast, Complex.re_mul_ofReal]
  refine (Complex.hasSum_ofReal.2 h3).congr_fun fun α => ?_
  push_cast; rfl

/-- **the mixed differences of the rest.** -/
theorem RH_mix (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hγ : 0 ≤ A.γ) (hγM : 69 / 100 * A.γ ≤ gM / 2)
    {l : ℝ} (hl1 : l ≤ 1) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1) (hs2 : 128 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ l) (hs3 : CE / P.p.ek h ^ 2 * (128 * (54 * (P.p.ek h / ρ) * P.PP h)) ^ 3 ≤ l ^ 3)
    {ρ₁ B gL : ℝ} (hρ₁ : 0 < ρ₁) (hB : 0 ≤ B) (hγL : 69 / 100 * A.γ ≤ gL) (hr : 8 * (54 * (P.p.ek h / ρ₁) * P.PP h) ≤ 1) (hr2 : 128 * (54 * (P.p.ek h / ρ₁) * P.PP h) ≤ l) (hr3 : B * (128 * (54 * (P.p.ek h / ρ₁) * P.PP h)) ≤ l)
    {q : Si (side M (h + 1))} {b : (Lb (side M h) → ℕ) → s.Om → ℂ} {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q)
    (hb : ∀ α, s.NB x (b α) (B * (54 * (P.p.ek h / ρ₁)) ^ SeP.dg α * Real.exp (-gL * (netL (n := side M h) q (SeP.sp α) : ℝ))))
    (hbs : ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ ω, HasSum (fun α => (((b α ω).re : ℝ) : ℂ) * ((SeP.mo η α : ℝ) : ℂ)) ((P.wH h lam (F ω) q η : ℝ) : ℂ))
    (U : Finset (Si (side M (h + 1)))) (hU : U.Nonempty) (η : Lb (side M h) → ℝ) (hη : ∀ u, |η u| ≤ P.PP h) :
    s.NB x (VeP.Mix (VeP.cbh M h) U (fun η ω => ((P.RH h lam (F ω) q η : ℝ) : ℂ)) η) (2 * l ^ U.card * VeP.Eb P A h q U η) := by
  have hb1 : ∀ α, s.NB x (fun ω => (((a q α ω).re : ℝ) : ℂ)) (CE / P.p.ek h ^ 2 * (54 * (P.p.ek h / ρ)) ^ SeP.dg α * Real.exp (-(gM / 2) * (netL (n := side M h) q (SeP.sp α) : ℝ))) := fun α => by
    have h1 := H.bd x α
    rw [hx] at h1
    exact TyR.NB_re h1
  have t3 := (VeP.t3_bd (Q := Si (side M (h + 1))) (d := dT) (cb := VeP.cbh M h) labs5 (S := s) (x := x) (q := q) (f := fun η ω => P.eH h lam (F ω) q η) (a := fun α ω => (((a q α ω).re : ℝ) : ℂ)) (D := CE / P.p.ek h ^ 2) (θ := 54 * (P.p.ek h / ρ)) (PP := P.PP h)
    (gE := gM / 2) (β := 69 / 100 * A.γ) (lam := l) (by positivity) (by positivity) hPP (by positivity) hγM hs hl1 hs2 hs3 hb1 fun η hη ω => eH_ser hh hre H hρ hek hs q η hη ω).2 U hU η hη
  have t1 := t1_bd (Q := Si (side M (h + 1))) (d := dT) (cb := VeP.cbh M h) labs5 (S := s) (x := x) (q := q) (f := fun η ω => P.wH h lam (F ω) q η) (a := fun α ω => (((b α ω).re : ℝ) : ℂ)) (D := B) (θ := 54 * (P.p.ek h / ρ₁)) (PP := P.PP h)
    (gE := gL) (β := 69 / 100 * A.γ) (lam := l) hB (by positivity) hPP (by positivity) hγL hr hr2 hr3 (fun α => TyR.NB_re (hb α)) hbs U hU η hη
  refine ((t1.add t3).congr fun ω => ?_).mono (le_of_eq ?_)
  · refine Eq.trans ?_ (VeP.Mix_add (cb := VeP.cbh M h) (U := U) (fun η (ω : s.Om) => ((P.wH h lam (F ω) q η : ℝ) : ℂ)) (fun η ω => ((P.eH h lam (F ω) q η - VeP.T2 (P.eH h lam (F ω) q) η : ℝ) : ℂ)) η ω)
    refine VeP.Mix_congr fun S hS => ?_
    unfold RPar.RH
    push_cast; ring
  · unfold VeP.Eb; ring

/-- **the rest is measurable.** -/
theorem RH_meas (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    {q : Si (side M (h + 1))} {b : (Lb (side M h) → ℕ) → s.Om → ℂ} (hbs : ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ ω, HasSum (fun α => (((b α ω).re : ℝ) : ℂ) * ((SeP.mo η α : ℝ) : ℂ)) ((P.wH h lam (F ω) q η : ℝ) : ℂ))
    {φ : (Lb (side M h) → ℝ) → (Lb (side M h) → ℝ)} (hφ : Measurable φ) (hb : ∀ η u, |φ η u| ≤ P.PP h) (ω : s.Om) : Measurable fun η => P.RH h lam (F ω) q (φ η) := by
  have h1 : Measurable fun η => P.wH h lam (F ω) q (φ η) := ser_meas (a := fun α => (((b α ω).re : ℝ) : ℂ)) (fun η hη => hbs η hη ω) hφ hb
  have h2 : Measurable fun η => P.eH h lam (F ω) q (φ η) := ser_meas (a := fun α => (((a q α ω).re : ℝ) : ℂ)) (fun η hη => eH_ser hh hre H hρ hek hs q η hη ω) hφ hb
  have h3 : Measurable fun η => VeP.T2 (P.eH h lam (F ω) q) (φ η) := (VeP.T2_meas _).comp hφ
  exact h1.add (h2.sub h3)

/-- the exponent of the step is real at real points (as in `OnS.Stp.real`). -/
theorem act_im {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cD P₀ : ℝ} (H : Stp p k gM h cD P₀) {F : FF M N} (hF : p.CritF h F) (hFb : FBd N h (SysPt _) (fun _ => F) cD) (hR : F.Real) {W : Si (side M (h + 1)) → FF M N → ℂ}
    (hW : ∀ G : FF M N, p.CritF (h + 1) G → FBd N (h + 1) (SysPt _) (fun _ => G) cD → G.Real → ∀ q, (W q G).im = 0) (v : Lb (side M h) → ℂ) (hv : ∀ u, ‖v u‖ ≤ 2 * P₀) (hv' : ∀ u, (v u).im = 0) : (p.actS h W F v).im = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := H.dsp hF hFb v hv
  have a5 := a4 hR hv'
  have hd1 : ∀ x, dZt' p h F 1 v x = (starRingEnd ℂ) (dZt p h F 1 v x) := fun x => by
    unfold dZt dZt' dsZ dsZ'
    rw [dat_real hR]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, VaP.conj_im (hv' _), map_one]
    ring
  rw [H.act hF hFb W v hv, Complex.add_im, Complex.im_sum, Complex.im_sum]
  rw [Finset.sum_eq_zero fun q _ => ?_, Finset.sum_eq_zero fun q _ => hW _ a2 a3 a5 q, add_zero]
  unfold ff EE
  rw [Complex.im_ofReal_mul, Complex.add_im, dspt_one, ElP.mE_eq H.hh a2, ElP.enC_real a5, zero_add]
  by_cases ho : off (n := side M h) q = 0
  · rw [ite_eq_left ho, one_smul, kerE_real H.hh hR.2 hd1 (fun z => by rw [one_mul, one_mul]; exact dat_real hR _ z), mul_zero]
  · rw [ite_eq_right ho, Complex.zero_im, mul_zero]

/-- the sharp windows are the windows of the step. -/
theorem win_wn (hc : ∀ r, P.p.chi h r = if |r| ≤ P.P1 h then 1 else 0) (x : Si (side M (h + 1))) (y : Lb (side M h) → ℝ) : P.p.win h x y = P.wn h x y := by
  unfold Par.win RPar.wn
  rw [hc, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases h1 : Real.sqrt (y (Sum.inl (x, 0)) ^ 2 + y (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h
  · rw [ite_eq_left h1, one_mul]
    by_cases h2 : ∀ b : frB (side M h), b.1.1 = x → |y (Sum.inr b)| ≤ P.P1 h
    · rw [ite_eq_left ⟨h1, h2⟩]
      refine Finset.prod_eq_one fun b _ => ?_
      by_cases hb : b.1.1 = x
      · rw [ite_eq_left hb, hc, abs_abs, ite_eq_left (h2 b hb)]
      · rw [ite_eq_right hb]
    · rw [ite_eq_right fun h3 => h2 h3.2]
      push Not at h2
      obtain ⟨b, hb, hb'⟩ := h2
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      rw [ite_eq_left hb, hc, abs_abs, ite_eq_right (not_le.2 hb')]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right fun h3 => h1 h3.1]

end

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

namespace HsP

noncomputable section

attribute [local implicit_reducible] side

open NewLeanP5 (dT)
open OnS

/-! ## Part 12: the integrand of the step in rotated labels -/

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {h : ℕ} {s : Sys (Si (side M g.N))}
variable {gM cH CH ν₀ ρ CE K₂ c : ℝ} {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} {a : Si (side M (h + 1)) → (Lb (side M h) → ℕ) → s.Om → ℂ} {H0 : Matrix (Lb (side M h)) (Lb (side M h)) ℝ}

theorem win_prod (hc : ∀ r, P.p.chi h r = if |r| ≤ P.P1 h then 1 else 0) (Θ : Si (side M (h + 1)) → Circle) (η : Lb (side M h) → ℝ) : ∏ q, P.p.win h q (LaP.Ro (n := side M h) Θ η) = ∏ q, P.wn h q η :=
  Finset.prod_congr rfl fun q _ => (win_wn hc q _).trans (LaP.wn_cov Θ q η)

theorem wg_zero (hc : ∀ r, P.p.chi h r = if |r| ≤ P.P1 h then 1 else 0) (W : Si (side M (h + 1)) → FF M g.N → ℂ) (G : FF M g.N) (Θ : Si (side M (h + 1)) → Circle) (η : Lb (side M h) → ℝ) (h0 : (∏ q, P.wn h q η) = 0) :
    P.p.wgF h W G (LaP.Ro (n := side M h) Θ η) = 0 := by
  unfold Par.wgF
  rw [win_prod hc Θ η, h0, Complex.ofReal_zero, zero_mul]

variable {k : MinC} {cD : ℝ}

theorem wg_im (hc : ∀ r, P.p.chi h r = if |r| ≤ P.P1 h then 1 else 0) (St : Stp P.p k gM h cD (P.P1 h)) {W : Si (side M (h + 1)) → FF M g.N → ℂ} {G : FF M g.N} (hG : P.p.CritF h G) (hGb : FBd g.N h (SysPt _) (fun _ => G) cD) (hR : G.Real)
    (hW : ∀ G : FF M g.N, P.p.CritF (h + 1) G → FBd g.N (h + 1) (SysPt _) (fun _ => G) cD → G.Real → ∀ q, (W q G).im = 0) (y : Lb (side M h) → ℝ) : (P.p.wgF h W G y).im = 0 := by
  unfold Par.wgF
  rcases wgF_cases St.hw y with hw | hv
  · rw [hw]; simp
  · have h1 : (-(P.p.actS h W G (fun u => ((y u : ℝ) : ℂ)) - P.p.actS h W G 0)).im = 0 := by
      rw [Complex.neg_im, Complex.sub_im, act_im St hG hGb hR hW _ hv (fun u => Complex.ofReal_im _), act_im St hG hGb hR hW 0 (zero_le St.hP) (fun u => rfl), sub_zero, neg_zero]
    rw [Complex.im_ofReal_mul, Complex.exp_im, h1, Real.sin_zero, mul_zero, mul_zero]

theorem ro_le (Θ : Si (side M (h + 1)) → Circle) {η : Lb (side M h) → ℝ} {r : ℝ} (hr : 0 ≤ r) (hη : ∀ u, |η u| ≤ 9 / 8 * r) (u : Lb (side M h)) : |LaP.Ro (n := side M h) Θ η u| ≤ 2 * r := by
  rcases u with ⟨x, i⟩ | b
  · have h1 := LaP.ro_two (n := side M h) Θ η x
    have h2 := sq_le_sq' (by linarith [neg_abs_le (η (Sum.inl (x, 0))), hη (Sum.inl (x, 0))]) ((le_abs_self _).trans (hη (Sum.inl (x, 0))))
    have h3 := sq_le_sq' (by linarith [neg_abs_le (η (Sum.inl (x, 1))), hη (Sum.inl (x, 1))]) ((le_abs_self _).trans (hη (Sum.inl (x, 1))))
    have h4 : LaP.Ro (n := side M h) Θ η (Sum.inl (x, i)) ^ 2 ≤ (2 * r) ^ 2 := by
      have h5 : LaP.Ro (n := side M h) Θ η (Sum.inl (x, i)) ^ 2 ≤ LaP.Ro (n := side M h) Θ η (Sum.inl (x, 0)) ^ 2 + LaP.Ro (n := side M h) Θ η (Sum.inl (x, 1)) ^ 2 := by
        fin_cases i
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      nlinarith [sq_nonneg r]
    exact abs_le_of_sq_le_sq h4 (by positivity)
  · show |η (Sum.inr b)| ≤ _
    exact (hη _).trans (by linarith)

/-- the real part of the exponent of the step. -/
theorem act_re (St : Stp P.p k gM h cD (P.P1 h)) {G : FF M g.N} (hG : P.p.CritF h G) (hGb : FBd g.N h (SysPt _) (fun _ => G) cD) (lam : Si (side M h) → ℝ) (η : Lb (side M h) → ℝ) (hv : ∀ u, |LaP.Ro (n := side M h) (P.phR h lam G) η u| ≤ 2 * P.P1 h) :
    (P.p.actS h (P.p.WW P.μ₀ (h + 1)) G fun u => ((LaP.Ro (n := side M h) (P.phR h lam G) η u : ℝ) : ℂ)).re = ∑ q, P.eH h lam G q η + ∑ q, P.wH h lam G q η := by
  rw [St.act hG hGb _ _ fun u => by rw [Complex.norm_real]; exact hv u, Complex.add_re, Complex.re_sum, Complex.re_sum]
  rfl

/-- **the integrand of the step in rotated labels.** -/
theorem wg_id (hh : h < g.N) (hre : ∀ ω, (F ω).Real) (H : FrmR P.p h gM s F (th0 M h lam) cH CH ν₀ ρ CE K₂ c a H0) (hgM : 0 ≤ gM) (hCE : 0 ≤ CE) (hρ : 0 < ρ) (hek : 0 < P.p.ek h) (hPP : 0 < P.PP h) (hs : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1)
    (hc : ∀ r, P.p.chi h r = if |r| ≤ P.P1 h then 1 else 0) (St : Stp P.p k gM h cD (P.P1 h)) (hF : ∀ ω, P.p.CritF h (F ω)) (hFb : FBd g.N h s F cD)
    (hW : ∀ G : FF M g.N, P.p.CritF (h + 1) G → FBd g.N (h + 1) (SysPt _) (fun _ => G) cD → G.Real → ∀ q, (P.p.WW P.μ₀ (h + 1) q G).im = 0) (ω : s.Om) (η : Lb (side M h) → ℝ) (hη : ∀ u, |η u| ≤ P.PP h) :
    (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω) (LaP.Ro (n := side M h) (P.phR h lam (F ω)) η)).re =
      (∏ q, P.wn h q η) * Real.exp (-(1 / 2 * (η ⬝ᵥ (P.MH h lam (F ω) *ᵥ η)) + ∑ q, (P.RH h lam (F ω) q η - P.RH h lam (F ω) q 0))) := by
  have hP1 : 0 ≤ P.P1 h := zero_le_one.trans St.hP
  have hGb := TaP.fbd_pt hFb ω
  have hv := ro_le (M := M) (h := h) (P.phR h lam (F ω)) hP1 hη
  have hv' : ∀ u, ‖((LaP.Ro (n := side M h) (P.phR h lam (F ω)) η u : ℝ) : ℂ)‖ ≤ 2 * P.P1 h := fun u => by rw [Complex.norm_real]; exact hv u
  have e0 : (0 : Lb (side M h) → ℂ) = fun u => ((LaP.Ro (n := side M h) (P.phR h lam (F ω)) 0 u : ℝ) : ℂ) := by
    funext u
    have h1 : LaP.Ro (n := side M h) (P.phR h lam (F ω)) 0 = 0 := map_zero _
    rw [h1]; simp
  have i1 := act_im St (hF ω) hGb (hre ω) hW _ hv' fun u => Complex.ofReal_im _
  have i0 := act_im St (hF ω) hGb (hre ω) hW 0 (zero_le St.hP) fun u => rfl
  have r1 := act_re St (hF ω) hGb lam η hv
  have r0 := act_re St (hF ω) hGb lam 0 (ro_le (M := M) (h := h) (P.phR h lam (F ω)) hP1 fun u => by rw [Pi.zero_apply, abs_zero]; positivity)
  rw [← e0] at r0
  unfold Par.wgF
  rw [win_prod hc]
  rw [Complex.re_ofReal_mul, Complex.exp_re, Complex.neg_im, Complex.sub_im, i1, i0, sub_zero, neg_zero, Real.cos_zero, mul_one, Complex.neg_re, Complex.sub_re, r1, r0]
  congr 2
  have hT := T2_sumH hh hre H hgM hCE hρ hek hPP hs ω η
  rw [← hT]
  unfold RPar.RH
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, VeP.T2_zero, Finset.sum_const_zero]
  ring

end

end

end HsP

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

attribute [local implicit_reducible] side

/-! ## Part 13: the statement -/

set_option maxHeartbeats 1600000 in
open HsP NewLeanP5 in
/-- **the hole-free side of a step**: around any family of references, in the labels of the step, the hole-free integrand has data of the class. -/
theorem holSide [LamR] : HolSide := by
  intro δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨cH, CH, ν₀, ρ, CE, K₂, cs, hcH, hcH1, hCH, hν₀, hρ, hCE, hK₂, hcs, hcs2, hcs3, hFr⟩ := formR hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨C₁, hC₁, hSW⟩ := serW hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = 5 * ToP.Ssh (gM / 8) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSd]; exact mul_nonneg (by norm_num) (ToP.Ssh_nonneg _)
  refine ⟨cH / 2, CH + 1, min ν₀ (gM / 8), by positivity, by linarith, by linarith, lt_min hν₀ (by positivity), 1, one_pos, fun A hA e1 e2 e3 e4 _ lm ε₂ hlm hε₂ => ?_⟩
  subst e1 e2 e3 e4
  have hγ := hA.γ_pos
  have hγM := hA.γ_le
  have hc2 := A.k.c₂_pos
  have hc1 := A.k.c₁_pos
  have hCm := A.k.Cm_le
  have hCm0 : 0 < A.k.Cm := by linarith
  have hCW := hA.CW_le
  have hC10 : 0 < C₁ := by linarith
  obtain ⟨cf, hcfd⟩ : ∃ cf : ℝ, cf = min A.cD A.k.c₂ := ⟨_, rfl⟩
  have hcf0 : 0 < cf := by rw [hcfd]; exact lt_min hA.cD_pos hc2
  have hcf1 : cf ≤ A.cD := hcfd.le.trans (min_le_left _ _)
  have hcf2 : cf ≤ A.k.c₂ := hcfd.le.trans (min_le_right _ _)
  obtain ⟨ρ₁, hρ₁d⟩ : ∃ ρ₁ : ℝ, ρ₁ = cf / C₁ / (3 * (12 * 3 ^ 9)) := ⟨_, rfl⟩
  have hρ₁ : 0 < ρ₁ := by rw [hρ₁d]; positivity
  have hρ₁1 : 3 * (12 * 3 ^ 9 * ρ₁) ≤ cf / C₁ := by rw [hρ₁d]; exact le_of_eq (by field_simp)
  obtain ⟨l, hld⟩ : ∃ l : ℝ, l = min lm 1 := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hld]; exact lt_min hlm one_pos
  have hl1 : l ≤ 1 := hld.le.trans (min_le_right _ _)
  have hllm : l ≤ lm := hld.le.trans (min_le_left _ _)
  have hmn : 0 < min cH ε₂ := lt_min hcH hε₂
  refine ⟨1, 1, le_rfl, le_rfl, fun K hK => ⟨min cs (min (cf / 2) (min cH ε₂ / (2 * ((K₂ + 1) * (S + 1))))), lt_min hcs (lt_min (by positivity) (by positivity)), fun cR hcR hcR' => ?_⟩⟩
  have c1 : cR ≤ cs := hcR'.trans (min_le_left _ _)
  have c1' := hcR'.trans (min_le_right _ _)
  have c2 : cR ≤ cf / 2 := c1'.trans (min_le_left _ _)
  have c3 : 2 * ((K₂ + 1) * (S + 1)) * cR ≤ min cH ε₂ := by
    have h1 := c1'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hKc : 0 ≤ K₂ * cR := by positivity
  have hKS : 0 ≤ K₂ * cR * S := by positivity
  have hSc : 0 ≤ S * cR := by positivity
  have c4 : K₂ * cR * S + K₂ * cR ≤ min cH ε₂ / 2 := by nlinarith
  have c5 : K₂ * cR * S ≤ cH / 2 := by linarith [min_le_left cH ε₂]
  have c6 : 2 * (K₂ * cR) ≤ ε₂ := by linarith [min_le_right cH ε₂]
  have c7 : K₂ * cR ≤ 1 := by linarith [min_le_left cH ε₂]
  have hK0 : 0 < K := by linarith
  obtain ⟨η₀, hη0, hη1, hc⟩ := VeP.small_ex [(1, cR), (24 * A.k.Cm * K ^ 2, cR), (12 * K ^ 2, A.k.c₁), (7776 * K ^ 2 / ρ, l), (CE * (7776 * K ^ 2 / ρ) ^ 3, l ^ 3), (7776 * K ^ 2 / ρ₁, l), (A.CW * (7776 * K ^ 2 / ρ₁), l), (1000, 1)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨one_pos, hcR⟩, ⟨by positivity, hcR⟩, ⟨by positivity, hc1⟩, ⟨by positivity, hl0⟩, ⟨by positivity, by positivity⟩, ⟨by positivity, hl0⟩, ⟨by positivity, hl0⟩, ⟨by norm_num, one_pos⟩⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hc
  refine ⟨η₀, hη0, fun M κ _ g P hP => ?_⟩
  intro h hh s hs lam F hRf ω₀
  have hP1 := TyR.Good_mono hη0 hη1 hP
  obtain ⟨hPK, -⟩ := DeP.num_one hK hP1 hh
  have B := AdS.bn hK hη0 n8 hP hh
  have hP1e : P.P1 h = K ^ 2 * P.pk (h + 1) := hP.P1_eq h
  have hPPe : P.PP h = 9 / 8 * (K ^ 2 * P.pk (h + 1)) := by unfold RPar.PP; rw [hP1e]
  have hLe := fun m hm => TyR.L_small hη1 hη0 hP (i := h + 1) hh (m := m) hm
  have heh : P.p.eh (h + 1) = P.p.ek h := rfl
  rw [heh] at hLe
  have hek : 0 < P.p.ek h := B.E0
  have hp1 : 1 ≤ P.pk (h + 1) := B.p1
  have hepk3 : P.pk (h + 1) ^ 3 * P.p.ek h ≤ η₀ := by
    have := hLe 24 (by norm_num)
    unfold RPar.pk; rw [← pow_mul]; exact this
  have hepk1 : P.pk (h + 1) * P.p.ek h ≤ η₀ := hLe 8 (by norm_num)
  have hepk0 : 0 ≤ P.pk (h + 1) * P.p.ek h := by positivity
  have hP11 : 1 ≤ P.P1 h := hK.trans hPK
  have hPP : 0 < P.PP h := by unfold RPar.PP; linarith
  have hxh : P.p.x₀ * 5 ^ (g.N - h) ≤ cR := by
    have h1 : P.p.x₀ * 5 ^ (g.N - h) ≤ P.p.xh 0 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le
    exact h1.trans (hP.x_le.trans (by linarith))
  have hwin := TyR.sharp_win hP1 h (by linarith)
  have hSO : P.p.StepOK A.δ A.Mc A.k cR h (P.P1 h) := ⟨hP.hδ, hP.hMc, hP.hc₀, hP.e_pos, hP.x_pos.le, hxh, hP.div, hwin⟩
  have f1' : MinF1 P.p.δ P.p.Mc A.gM A.k := by rw [hP.hδ, hP.hMc]; exact f1
  have f3' : MinF3 P.p.δ P.p.Mc A.gM A.k := by rw [hP.hδ, hP.hMc]; exact f3
  have ho' : MinHol P.p.δ P.p.Mc A.k := by rw [hP.hδ, hP.hMc]; exact ho
  have w2 : 12 * A.k.Cm * (2 * P.P1 h * P.p.ek h) ≤ cR := by
    refine le_trans ?_ n2
    rw [hP1e]
    calc _ = 24 * A.k.Cm * K ^ 2 * (P.pk (h + 1) * P.p.ek h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hepk1 (by positivity)
  have w3 : 6 * (2 * P.P1 h * P.p.ek h) ≤ A.k.c₁ := by
    refine le_trans ?_ n3
    rw [hP1e]
    calc _ = 12 * K ^ 2 * (P.pk (h + 1) * P.p.ek h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hepk1 (by positivity)
  have hSt : OnS.Stp P.p A.k A.gM h cR (P.P1 h) := ⟨hh, hgM.le, hP.hc₀, f1', f3', ho', hP.div, hP.e_pos, hP.x_pos.le, hcR, c1.trans hcs2, hxh, hP11, hwin, w2, w3⟩
  -- the numbers of the series
  have key : ∀ r : ℝ, 0 < r → 128 * (54 * (P.p.ek h / r) * P.PP h) = 7776 * K ^ 2 / r * (P.pk (h + 1) * P.p.ek h) := fun r hr => by rw [hPPe]; field_simp; norm_num
  have q2 : 128 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ l := by
    rw [key ρ hρ]; exact (mul_le_mul_of_nonneg_left hepk1 (by positivity)).trans n4
  have q1 : 8 * (54 * (P.p.ek h / ρ) * P.PP h) ≤ 1 := by
    have : 0 ≤ 54 * (P.p.ek h / ρ) * P.PP h := by positivity
    linarith
  have q3 : CE / P.p.ek h ^ 2 * (128 * (54 * (P.p.ek h / ρ) * P.PP h)) ^ 3 ≤ l ^ 3 := by
    rw [key ρ hρ]
    calc _ = CE * (7776 * K ^ 2 / ρ) ^ 3 * (P.pk (h + 1) ^ 3 * P.p.ek h) := by field_simp
      _ ≤ CE * (7776 * K ^ 2 / ρ) ^ 3 * η₀ := mul_le_mul_of_nonneg_left hepk3 (by positivity)
      _ ≤ _ := n5
  have r2 : 128 * (54 * (P.p.ek h / ρ₁) * P.PP h) ≤ l := by
    rw [key ρ₁ hρ₁]; exact (mul_le_mul_of_nonneg_left hepk1 (by positivity)).trans n6
  have r1 : 8 * (54 * (P.p.ek h / ρ₁) * P.PP h) ≤ 1 := by
    have : 0 ≤ 54 * (P.p.ek h / ρ₁) * P.PP h := by positivity
    linarith
  have r3 : A.CW * (128 * (54 * (P.p.ek h / ρ₁) * P.PP h)) ≤ l := by
    rw [key ρ₁ hρ₁, ← mul_assoc]; exact (mul_le_mul_of_nonneg_left hepk1 (by positivity)).trans n7
  -- the coefficients
  obtain ⟨a, H0, H⟩ := hFr cR hcR c1 M g.N h hh P.p (P.P1 h) hSO (9 / 10 * A.γ) (by positivity) (by linarith) s hs F hRf.cr hRf.bd (th0 M h lam)
  have hWL : Loc P.p A.γ cf (h + 1) (P.p.WW P.μ₀ (h + 1)) A.CW := TyR.Loc_mono (hP.flow (h + 1) hh).1 hcf1
  have hWr : ∀ G : FF M g.N, P.p.CritF (h + 1) G → FBd g.N (h + 1) (SysPt _) (fun _ => G) cR → G.Real → ∀ q, (P.p.WW P.μ₀ (h + 1) q G).im = 0 := fun G hG hGb hGR q => hWL.real G hG (MiP.FBd.mono' hGb (by linarith)) hGR q
  have hγ1 : A.γ ≤ 1 := by linarith
  choose b hb1 hb2 using hSW M g.N h hh P.p hP.hδ hP.hMc hP.hc₀ hP.e_pos hP.div hP.x_pos.le A.γ cf A.CW ρ₁ (9 / 10 * A.γ) (8 / 10 * A.γ) cR (P.p.WW P.μ₀ (h + 1)) hγ (by linarith) hcf0 hcf2 hWL (by linarith) (by positivity) (by linarith) (by positivity) (by linarith) (by linarith) hρ₁ hρ₁1
    hcR.le c2 (by linarith) hxh s hs F hRf.cr hRf.bd (fun x => (th0 M h lam x : ℂ)) (fun x => (starRingEnd ℂ) (th0 M h lam x : ℂ)) (fun x => by rw [Circle.norm_coe]) (fun x => by rw [RCLike.norm_conj, Circle.norm_coe])
  have hbs := fun q => wH_ser (P := P) (lam := lam) (F := F) hh hRf.re hρ₁ hek r1 (hb2 q)
  have hCE0 : 0 ≤ CE := by linarith
  have hchi := hP.chi h
  obtain ⟨k1, k2, k3⟩ := MH_cls hh hRf.re H hgM hCE0 hρ hek hPP q1 hKc (by linarith) ω₀
  rw [← hSd] at k1 k2
  have hyy : ∀ y : Lb (side M h) → ℝ, 0 ≤ y ⬝ᵥ y := fun y => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨⟨MH_symm hh hRf.re H hgM.le hCE0 hρ hek hPP q1 ω₀, fun y => ?_, fun y => ?_⟩, fun u u' => ?_, fun u u' x hx => ?_, fun q φ hφ hb ω => ?_, fun q U hU η hη x hx => ?_, fun η ω hη => ?_, fun η ω h0 => ?_, fun η ω => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith) (hyy y)).trans (k1 y)
  · exact (k2 y).trans (mul_le_mul_of_nonneg_right (by linarith) (hyy y))
  · exact (k3 u u').trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · refine (MH_dif hh hRf.re H hgM hCE0 hρ hek hPP q1 hKc ω₀ u u' x hx).mono (mul_le_mul c6 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hε₂.le)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · exact RH_meas hh hRf.re H hρ hek q1 (hbs q) hφ hb ω
  · have hE : 0 ≤ VeP.Eb P A h q U η := mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.2 hPP.le) (VeP.sum_abs_nn _ _))
    refine (RH_mix (A := A) hh hRf.re H hCE0 hρ hek hPP hγ.le (by linarith) hl1 q1 q2 q3 hρ₁ (by linarith) (by linarith) r1 r2 r3 hx (hb1 q x hx) (hbs q) U hU η hη).mono (mul_le_mul_of_nonneg_right ?_ hE)
    have h1 : l ^ U.card ≤ lm ^ U.card := pow_le_pow_left₀ hl0.le hllm _
    have h2 : 0 ≤ lm ^ U.card := by positivity
    linarith
  · exact wg_id hh hRf.re H hgM.le hCE0 hρ hek hPP q1 hchi hSt hRf.cr hRf.bd hWr ω η hη
  · rw [wg_zero hchi _ (F ω) (P.phR h lam (F ω)) η h0, Complex.zero_re]
  · exact wg_im hchi hSt (hRf.cr ω) (TaP.fbd_pt hRf.bd ω) (hRf.re ω) hWr _

end

end PaperLean

#print axioms PaperLean.holSide
