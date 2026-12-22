import PaperSer
import PaperToolProof
import PaperPolyProof
import PaperIrrProof
import PaperStepOneProof
import PaperCooProof
import PaperElpProof
import PaperTayRProof

/-!
# The flow of the interactions through all heights with one bound, the choice of the counterterm

`flowSum : FlowSum` and `flowHF : FlowHF` (module `PaperLoci`), no hypotheses.

* Part 1: constant configurations solve the critical equations with constant data `dc c = c + (25^κ/a_κ) 4 lamR (c² - x₀²) c` and no angles; the vacuum is the case `c = x₀`, its data are `x₀` at all heights.
* Part 2: the class `Loc` is closed under sums, real multiples, values at the vacuum, and under the sum over the 125 cubes below (`loc_down`, gauge functions by `gaugeSol`); the products of the data (`loc_zz`).
* Part 3: the coefficients of second order are linear, real, translation covariant; the subtracted quadratic term is in the class (`loc_G`).
* Part 4: `aX (∑_t z_(h+1)(pt q t)) = 125 (d_(h+1)/d_h)²`, `d_h = 1 - 4 lamR 25^κ x₀²/a_κ`, by the chain rule on constant fields.
* Part 5: a uniformly bounded family of holomorphic functions that is continuous in a real parameter has continuous derivatives (uniform limit of difference quotients); so the coefficients are continuous in the counterterm.
* Part 6: the recursion and its explicit form `W_h = m_h (z_h - x₀²) + RR_h` (`WW_form`), `RR_h` the sum of the irrelevant parts of all heights above.
* Part 7: one torus with all constants (`Su`): bound of `RR_h` (`RR_NB`: the factor of one height is `125 · 3 · 5^(-4) = 3/5`), the invariant (`inv_all`), continuity (`cont`), the recursion of the coefficient, `choice` by `shoot`.
* Part 8: the two statements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace FlP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT)

/-! ## Part 1: constant configurations, the vacuum -/

section const
variable {M N : ℕ} [NeZero M]

/-- the configuration with a constant field and no angles. -/
def Fc (M N : ℕ) [NeZero M] (c : ℂ) : FF M N := ⟨fun _ => c, fun _ => c, 0⟩

/-- `25^κ/a_κ`, `0` at `κ = 0`. -/
def bt (N h : ℕ) : ℝ := (25 : ℝ) ^ (N - h) / pin (N - h)

/-- the data of the constant field `c`. -/
def dc [LamR] (N h : ℕ) (x₀ : ℝ) (c : ℂ) : ℂ := c + (bt N h : ℂ) * (4 * lamR * (c * c - (x₀ : ℂ) ^ 2) * c)

theorem lapA_const {n : ℕ} (c : ℂ) (x : Si n) : lapA (0 : Bo n → ℂ) (fun _ => c) x = 0 := by
  unfold lapA
  refine Finset.sum_eq_zero fun μ _ => ?_
  simp only [Pi.zero_apply, mul_zero, Complex.exp_zero, one_mul]; ring

theorem mea_const {h : ℕ} (hh : h ≤ N) (c : ℂ) (y : Si (side M h)) : mea N h (0 : Bf M N) (fun _ => c) y = c := by
  unfold mea
  have h1 : (univ.filter fun x : Si (side M N) => prj N h x = y).card = 125 ^ (N - h) := MiP.card_fib hh y
  simp only [VaP.th_zero hh, mul_zero, Complex.exp_zero, one_mul, Finset.sum_const, h1, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow]; norm_num

theorem dat_const [LamR] {h : ℕ} (hh : h ≤ N) (x₀ : ℝ) (c : ℂ) (y : Si (side M h)) : (Fc M N c).dat h x₀ y = dc N h x₀ c ∧ (Fc M N c).dat' h x₀ y = dc N h x₀ c := by
  have e : (fun x : Si (side M N) => c + ((25 : ℝ) ^ (N - h) / pin (N - h) : ℝ) * (lapA (0 : Bf M N) (fun _ => c) x + 4 * lamR * (c * c - (x₀ : ℂ) ^ 2) * c)) = fun _ => dc N h x₀ c := funext fun x => by
    rw [lapA_const, zero_add]; rfl
  have key : PaperLean.dat N h x₀ (0 : Bf M N) (fun _ => c) (fun _ => c) y = dc N h x₀ c := by
    unfold PaperLean.dat
    rw [e, mea_const hh]
  refine ⟨key, ?_⟩
  show PaperLean.dat N h x₀ (-(0 : Bf M N)) (fun _ => c) (fun _ => c) y = _
  rw [neg_zero, key]

theorem dc_vac [LamR] (N h : ℕ) (x₀ : ℝ) : dc N h x₀ (x₀ : ℂ) = x₀ := by unfold dc; ring

theorem pin_ge {κ : ℕ} (hκ : 1 ≤ κ) : 48 / 25 ≤ pin κ := by
  have h1 : (1 / 25 : ℝ) ^ κ ≤ (1 / 25) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hκ
  have h2 : (0 : ℝ) < (1 / 25 : ℝ) ^ κ := by positivity
  unfold pin
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem bt_top (N : ℕ) : bt N N = 0 := by simp [bt, EnG.pin_zero]

theorem crit_const [LamR] {δ Mc : ℝ} (K : GKer M N δ Mc) {h : ℕ} (hh : h ≤ N) (x₀ : ℝ) (c : ℂ) : Crit K h x₀ (Fc M N c) (fun _ => dc N h x₀ c) (fun _ => dc N h x₀ c) 0 where
  avg := VaP.Qb_zero hh
  top e x := by
    subst e
    have : dc h h x₀ c = c := by unfold dc; rw [bt_top]; simp
    exact ⟨this, this⟩
  sca hlt x := by
    have hp := pin_ge (show 1 ≤ N - h by omega)
    have hp0 : (pin (N - h) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have key : eqS h x₀ (0 : Bf M N) (fun _ => c) (fun _ => c) (fun _ => dc N h x₀ c) x = 0 := by
      unfold eqS
      rw [lapA_const, mea_const hh, VaP.th_zero hh, mul_zero, Complex.exp_zero, one_mul, zero_add]
      unfold dc bt
      push_cast
      have h25 : (25 : ℂ) ^ (N - h) ≠ 0 := pow_ne_zero _ (by norm_num)
      have e1 : ((1 / 25 : ℂ)) ^ (N - h) = ((25 : ℂ) ^ (N - h))⁻¹ := by rw [one_div, inv_pow]
      rw [e1]
      field_simp
      ring
    refine ⟨key, ?_⟩
    show eqS h x₀ (-(0 : Bf M N)) (fun _ => c) (fun _ => c) (fun _ => dc N h x₀ c) x = 0
    rw [neg_zero]; exact key
  lnd b := by
    have h1 : curJ h (Fc M N c) (fun _ => dc N h x₀ c) (fun _ => dc N h x₀ c) = 0 := by
      funext e
      have e0 : (Fc M N c).α = 0 := rfl
      have e1 : (Fc M N c).ψ = fun _ => c := rfl
      have e2 : (Fc M N c).ψ' = fun _ => c := rfl
      unfold curJ
      rw [e0, e1, e2, neg_zero]
      simp only [VaP.th_zero hh, Pi.zero_apply, mul_zero, Complex.exp_zero, mul_one, sub_self, zero_add, Finset.sum_const_zero]
    rw [h1]
    show (0 : ℂ) = _
    simp [GKer.HH, GKer.DD]

theorem fbd_const {h : ℕ} {c : ℂ} {cD : ℝ} (hcD : 0 ≤ cD) (hc : ‖c‖ ≤ cD * lu N h) (s : Sys (Si (side M N))) : FBd N h s (fun _ => Fc M N c) cD := by
  have h1 := mul_nonneg hcD (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) (N - h))
  have h2 := mul_nonneg hcD (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 25) (N - h))
  have hz : ∀ (q : Si (side M N)) {z : ℂ} {B : ℝ}, ‖z‖ ≤ B → s.NB q (fun _ => z) B := fun q z B h => (Sys.NB.const q z).mono h
  have e : ∀ b : Bo (side M N), dif (0 : Bf M N) (fun _ => c) b = 0 := fun b => by simp [dif]
  refine ⟨fun x => hz _ hc, fun x => hz _ hc, fun b => hz _ ?_, fun b => hz _ ?_, fun b => hz _ ?_, fun b ν => hz _ ?_⟩
  · show ‖dif (0 : Bf M N) (fun _ => c) b‖ ≤ _
    rw [e, norm_zero]; exact h2
  · show ‖dif (-(0 : Bf M N)) (fun _ => c) b‖ ≤ _
    rw [neg_zero, e, norm_zero]; exact h2
  · show ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]; exact h1
  · show ‖(0 : ℂ) - 0‖ ≤ _
    rw [sub_zero, norm_zero]; exact h2

theorem critF_const [LamR] (p : Par M N) {h : ℕ} (hh : h ≤ N) (c : ℂ) : p.CritF h (Fc M N c) := (datEq _ _ M N h hh p.K p.x₀ _ _ _ _ (crit_const p.K hh p.x₀ c)).2.2 h le_rfl hh

theorem vac_eq (p : Par M N) : p.vac = Fc M N (p.x₀ : ℂ) := rfl

theorem lu_mul_le {h : ℕ} {x cD : ℝ} (hx : x * 5 ^ (N - h) ≤ cD) : x ≤ cD * lu N h := by
  have h1 := mul_le_mul_of_nonneg_right hx (MiP.lu_pos (N := N) (h := h)).le
  have h2 := MiP.lu_mul (N := N) (h := h)
  calc x = x * 5 ^ (N - h) * lu N h := by rw [mul_assoc, mul_comm (5 ^ (N - h) : ℝ), h2, mul_one]
    _ ≤ _ := h1

theorem vac_crit [LamR] (p : Par M N) {h : ℕ} (hh : h ≤ N) : p.CritF h p.vac := critF_const p hh _
theorem vac_fbd (p : Par M N) {h : ℕ} {cD : ℝ} (hx0 : 0 ≤ p.x₀) (hx : p.x₀ * 5 ^ (N - h) ≤ cD) (s : Sys (Si (side M N))) : FBd N h s (fun _ => p.vac) cD :=
  fbd_const ((mul_nonneg hx0 (by positivity)).trans hx) (by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact lu_mul_le hx) s
theorem vac_dat [LamR] (p : Par M N) {h : ℕ} (hh : h ≤ N) (y : Si (side M h)) : p.vac.dat h p.x₀ y = p.x₀ ∧ p.vac.dat' h p.x₀ y = p.x₀ := by
  obtain ⟨h1, h2⟩ := dat_const (M := M) hh p.x₀ (p.x₀ : ℂ) y
  exact ⟨h1.trans (dc_vac _ _ _), h2.trans (dc_vac _ _ _)⟩
end const

/-! ## Part 2: the class of local functions: sums, real multiples, values at the vacuum, one height finer -/

section locs
variable {M N : ℕ} [NeZero M] {p : Par M N} {g cD : ℝ} {l h : ℕ}

theorem loc_mono [LamR] {f : Si (side M l) → FF M N → ℂ} {B B' : ℝ} (H : Loc p g cD l f B) (hB : B ≤ B') : Loc p g cD l f B' :=
  ⟨fun s hs F hF hFb x => (H.bd s hs F hF hFb x).mono hB, H.hol, H.gauge, H.conj, H.trans, H.real⟩

theorem loc_add [LamR] {f f' : Si (side M l) → FF M N → ℂ} {B B' : ℝ} (H : Loc p g cD l f B) (H' : Loc p g cD l f' B') : Loc p g cD l (fun q F => f q F + f' q F) (B + B') where
  bd s hs F hF hFb x := (H.bd s hs F hF hFb x).add (H'.bd s hs F hF hFb x)
  hol n U F hU hF h1 h2 q := (H.hol n U F hU hF h1 h2 q).add (H'.hol n U F hU hF h1 h2 q)
  gauge F F' lam h1 h2 h3 h4 h5 h6 q := congrArg₂ (· + ·) (H.gauge F F' lam h1 h2 h3 h4 h5 h6 q) (H'.gauge F F' lam h1 h2 h3 h4 h5 h6 q)
  conj F h1 h2 q := congrArg₂ (· + ·) (H.conj F h1 h2 q) (H'.conj F h1 h2 q)
  trans F v h1 h2 q := congrArg₂ (· + ·) (H.trans F v h1 h2 q) (H'.trans F v h1 h2 q)
  real F h1 h2 h3 q := by rw [Complex.add_im, H.real F h1 h2 h3 q, H'.real F h1 h2 h3 q, add_zero]

theorem loc_smul [LamR] {f : Si (side M l) → FF M N → ℂ} {B : ℝ} (c : ℂ) (hc : c.im = 0) (H : Loc p g cD l f B) : Loc p g cD l (fun q F => c * f q F) (‖c‖ * B) where
  bd s hs F hF hFb x := (H.bd s hs F hF hFb x).const_mul c
  hol n U F hU hF h1 h2 q := (H.hol n U F hU hF h1 h2 q).const_mul c
  gauge F F' lam h1 h2 h3 h4 h5 h6 q := congrArg (c * ·) (H.gauge F F' lam h1 h2 h3 h4 h5 h6 q)
  conj F h1 h2 q := congrArg (c * ·) (H.conj F h1 h2 q)
  trans F v h1 h2 q := congrArg (c * ·) (H.trans F v h1 h2 q)
  real F h1 h2 h3 q := by rw [Complex.mul_im, H.real F h1 h2 h3 q, hc]; ring

theorem loc_sub [LamR] {f f' : Si (side M l) → FF M N → ℂ} {B B' : ℝ} (H : Loc p g cD l f B) (H' : Loc p g cD l f' B') : Loc p g cD l (fun q F => f q F - f' q F) (B + B') := by
  have h1 := loc_add H (loc_smul (-1) (by simp) H')
  rw [norm_neg, norm_one, one_mul] at h1
  have e : (fun q F => f q F - f' q F) = fun q F => f q F + -1 * f' q F := by funext q F; ring
  rw [e]; exact h1

theorem loc_zero [LamR] {B : ℝ} (hB : 0 ≤ B) : Loc p g cD l (fun _ _ => 0) B where
  bd s hs F hF hFb x := (Sys.NB.const x 0).mono (by rw [norm_zero]; exact hB)
  hol n U F hU hF h1 h2 q := differentiableOn_const _
  gauge F F' lam h1 h2 h3 h4 h5 h6 q := rfl
  conj F h1 h2 q := rfl
  trans F v h1 h2 q := rfl
  real F h1 h2 h3 q := rfl

theorem vac_real (p : Par M N) : p.vac.Real := ⟨fun x => by show (p.x₀ : ℂ) = _; exact (Complex.conj_ofReal _).symm, fun b => rfl⟩

theorem loc_vac [LamR] {f : Si (side M l) → FF M N → ℂ} {B : ℝ} (hl : l ≤ N) (hx0 : 0 ≤ p.x₀) (hx : p.x₀ * 5 ^ (N - l) ≤ cD) (H : Loc p g cD l f B) : Loc p g cD l (fun q _ => f q p.vac) B where
  bd s hs F hF hFb x := H.bd s hs (fun _ => p.vac) (fun _ => vac_crit p hl) (vac_fbd p hx0 hx s) x
  hol n U F hU hF h1 h2 q := differentiableOn_const _
  gauge F F' lam h1 h2 h3 h4 h5 h6 q := rfl
  conj F h1 h2 q := rfl
  trans F v h1 h2 q := H.trans p.vac v (vac_crit p hl) (vac_fbd p hx0 hx _) q
  real F h1 h2 h3 q := H.real p.vac (vac_crit p hl) (vac_fbd p hx0 hx _) (vac_real p) q

/-- the sum over the 125 cubes under a cube. -/
def sm (h : ℕ) (f : Si (side M (h + 1)) → FF M N → ℂ) (q : Si (side M h)) (F : FF M N) : ℂ := ∑ t : Offs, f (pt (n := side M h) q t) F

theorem critF_up [LamR] {F : FF M N} (hh : h ≤ l) (hl : l ≤ N) (hF : p.CritF h F) : p.CritF l F := (datEq _ _ M N h (hh.trans hl) p.K p.x₀ F _ _ _ hF).2.2 l hh hl

theorem fbd_up {s : Sys (Si (side M N))} {F : s.Om → FF M N} (hh : h ≤ l) (hcD : 0 ≤ cD) (H : FBd N h s F cD) : FBd N l s F cD := IrP.fbdH hh hcD H

theorem card_offs : (univ : Finset Offs).card = 125 := by simp [Offs]

/-- the norm at a cube from the norm at a cube below it: the factor `3`. -/
theorem nb_fib {s : Sys (Si (side M N))} (hs : SysH N l g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hlh : l ≤ h) (hh : h ≤ N) {x z : Si (side M N)} (hxz : prj N h z = prj N h x) {F : s.Om → ℂ} {B : ℝ} (H : s.NB z F B) : s.NB x F (3 * B) := by
  have h1 := H.move hs x z zero_le_one
  refine h1.mono (mul_le_mul_of_nonneg_right ?_ H.nonneg)
  rw [one_mul]
  have h2 : (dT x z : ℝ) ≤ 5 ^ (N - h) := by exact_mod_cast MiP.dT_fib hh hxz
  have h3 : (5 : ℝ) ^ (N - h) ≤ 5 ^ (N - l) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (1 / 5 : ℝ) ^ (N - l) * 5 ^ (N - l) = 1 := by rw [← mul_pow]; norm_num
  have h5 : g * (1 / 5 : ℝ) ^ (N - l) * (dT x z : ℝ) ≤ 1 := by
    calc g * (1 / 5 : ℝ) ^ (N - l) * (dT x z : ℝ) ≤ 1 * (1 / 5 : ℝ) ^ (N - l) * 5 ^ (N - l) := by gcongr; exact h2.trans h3
      _ = 1 := by rw [one_mul, h4]
  exact (Real.exp_le_exp.2 h5).trans MiP.exp1_le

/-- the bound of a sum over the cubes below. -/
theorem sm_NB {s : Sys (Si (side M N))} (hs : SysH N l g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hlh : l ≤ h) (hh : h < N) {f : Si (side M (h + 1)) → s.Om → ℂ} {B : ℝ} (H : ∀ x, s.NB x (fun ω => f (prj N (h + 1) x) ω) B) (x : Si (side M N)) :
    s.NB x (fun ω => ∑ t : Offs, f (pt (n := side M h) (prj N h x) t) ω) (125 * (3 * B)) := by
  have h1 : ∀ t ∈ (univ : Finset Offs), s.NB x (fun ω => f (pt (n := side M h) (prj N h x) t) ω) (3 * B) := fun t _ => by
    obtain ⟨z, hz⟩ := MiP.fib_ne (M := M) (N := N) (i := h + 1) hh (pt (n := side M h) (prj N h x) t)
    have h2 := H z
    rw [hz] at h2
    refine nb_fib hs hg hg1 hlh hh.le ?_ h2
    rw [MiP.prj_lt hh z, hz]
    exact AvP.bl_pt (n := side M h) _ _
  refine (Sys.NB.sum univ h1).mono (le_of_eq ?_)
  rw [Finset.sum_const, card_offs, nsmul_eq_mul]; norm_num

/-- translations: from one unit vector to all. -/
theorem trans_all [LamR] (hh : h ≤ N) {f : Si (side M h) → FF M N → ℂ}
    (H1 : ∀ (ν : Fin 3) (F : FF M N), p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → ∀ q, f (q + ev _ ν) (F.shift (OnS.wF N h ν)) = f q F) : OnS.TInv p cD h f := by
  have hone : ∀ (ν : Fin 3) (F : FF M N), p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD →
      p.CritF h (F.shift (upv N h (ev _ ν))) ∧ FBd N h (SysPt _) (fun _ => F.shift (upv N h (ev _ ν))) cD ∧ ∀ q, f (q + ev _ ν) (F.shift (upv N h (ev _ ν))) = f q F := fun ν F hF hFb => by
    have e0 : OnS.wI (M := M) h h ν = ev _ ν := by show 5 ^ (h - h) • ev _ ν = _; rw [Nat.sub_self, pow_zero, one_smul]
    have e1 : upv N h (ev (side M h) ν) = OnS.wF N h ν := by rw [← e0]; exact OnS.upv_wI le_rfl hh
    rw [e1]
    exact ⟨OnS.critF_sh hh hF, OnS.fbd_sh _ hFb, H1 ν F hF hFb⟩
  let P : Si (side M h) → Prop := fun v => ∀ F : FF M N, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → p.CritF h (F.shift (upv N h v)) ∧ FBd N h (SysPt _) (fun _ => F.shift (upv N h v)) cD ∧ ∀ q, f (q + v) (F.shift (upv N h v)) = f q F
  have hadd : ∀ v w, P v → P w → P (v + w) := fun v w hv hw F hF hFb => by
    obtain ⟨a1, a2, a3⟩ := hv F hF hFb
    obtain ⟨b1, b2, b3⟩ := hw _ a1 a2
    rw [ElP.upv_add hh, ElP.shift_add]
    exact ⟨b1, b2, fun q => by rw [← add_assoc, b3, a3]⟩
  have hzero : P 0 := fun F hF hFb => by
    have e : F.shift (upv N h (0 : Si (side M h))) = F := by
      rw [ElP.upv_zero]
      refine FF.ext (funext fun x => ?_) (funext fun x => ?_) (funext fun b => ?_)
      · show F.ψ (x - 0) = F.ψ x; rw [sub_zero]
      · show F.ψ' (x - 0) = F.ψ' x; rw [sub_zero]
      · show F.α (b.1 - 0, b.2) = F.α b; rw [sub_zero]
    rw [e]
    exact ⟨hF, hFb, fun q => by rw [add_zero]⟩
  have hsm : ∀ ν (j : ℕ), P (j • ev _ ν) := fun ν j => by
    induction j with
    | zero => rw [zero_nsmul]; exact hzero
    | succ j ih => rw [succ_nsmul]; exact hadd _ _ ih (hone ν)
  have hall : ∀ v, P v := fun v => by
    rw [ElP.vec_eq v]
    exact hadd _ _ (hadd _ _ (hsm 0 _) (hsm 1 _)) (hsm 2 _)
  exact fun F v hF hFb q => (hall v F hF hFb).2.2 q

/-- gauge functions of the height `h` are realised by fine gauge functions (`GaugeSol` for one kernel). -/
def GS [LamR] (p : Par M N) (h : ℕ) (cD : ℝ) : Prop := ∀ (F F' : FF M N) (lam : Si (side M h) → ℝ), p.CritF h F → p.CritF h F' → FBd N h (SysPt _) (fun _ => F) cD → FBd N h (SysPt _) (fun _ => F') cD →
    (∀ y, F'.dat h p.x₀ y = Complex.exp (-Complex.I * lam y) * F.dat h p.x₀ y ∧ F'.dat' h p.x₀ y = Complex.exp (Complex.I * lam y) * F.dat' h p.x₀ y) →
    (∀ b, Qb N h F'.α b = Qb N h F.α b + ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) → ∃ l : Si (side M N) → ℝ, F' = ElP.gtr F fun x => (l x : ℂ)

/-- **one height finer**: the sum over the cubes below of a function of the height `h+1` is a function of the height `h`. -/
theorem loc_down [LamR] (hg : 0 ≤ g) (hg1 : g ≤ 1) (hcD : 0 ≤ cD) (hh : h < N) (hG : GS p h cD) {f : Si (side M (h + 1)) → FF M N → ℂ} {B : ℝ} (H : Loc p g cD (h + 1) f B) : Loc p g cD h (sm h f) (375 * B) where
  bd s hs F hF hFb x := by
    have h1 : ∀ x, s.NB x (fun ω => f (prj N (h + 1) x) (F ω)) B := fun x => H.bd s (IrP.sysH_up (Nat.le_succ h) hh hs (mul_le_of_le_one_right hg MiP.lu_le)) F (fun ω => critF_up (Nat.le_succ h) hh (hF ω)) (fbd_up (Nat.le_succ h) hcD hFb) x
    exact (sm_NB hs hg hg1 le_rfl hh (f := fun y ω => f y (F ω)) h1 x).mono (le_of_eq (by ring))
  hol n U F hU hF h1 h2 q := DifferentiableOn.fun_sum fun t _ => H.hol n U F hU (fun z hz => ⟨critF_up (Nat.le_succ h) hh (hF z hz).1, fbd_up (Nat.le_succ h) hcD (hF z hz).2⟩) h1 h2 _
  gauge F F' lam h1 h2 h3 h4 h5 h6 q := by
    obtain ⟨l, hl⟩ := hG F F' lam h1 h2 h3 h4 h5 h6
    set lc : Sc M N := fun x => (l x : ℂ) with hlc
    set lam' : Si (side M (h + 1)) → ℝ := fun x => (1 / 125 : ℝ) ^ (N - (h + 1)) * ∑ x' ∈ univ.filter (fun x' : Si (side M N) => prj N (h + 1) x' = x), l x' with hlam
    have h7 : ∀ x, AlP.Mn N (h + 1) lc x = (lam' x : ℂ) := fun x => by
      rw [AlP.Mn_eq lc _ hh, hlam, hlc]; push_cast; rfl
    refine Finset.sum_congr rfl fun t _ => H.gauge F F' lam' (critF_up (Nat.le_succ h) hh h1) (critF_up (Nat.le_succ h) hh h2) (fbd_up (Nat.le_succ h) hcD h3) (fbd_up (Nat.le_succ h) hcD h4) (fun y => ?_) (fun b => ?_) _
    · have := OnS.dat_gtr hh p.x₀ F lc y
      rw [h7, ← hl] at this; exact this
    · have e1 : F'.α = F.α + AlP.gr lc := by rw [hl]; rfl
      have e2 : Qb N (h + 1) (F.α + AlP.gr lc) b = Qb N (h + 1) F.α b + Qb N (h + 1) (AlP.gr lc) b := by
        rw [← AlP.QbL_apply (N := N) (h := h + 1) hh, map_add, AlP.QbL_apply, AlP.QbL_apply]; rfl
      have e3 : Qb N (h + 1) (AlP.gr lc) b = (1 / 5 : ℂ) ^ (N - (h + 1)) * (AlP.Mn N (h + 1) lc (b.1 + ev _ b.2) - AlP.Mn N (h + 1) lc b.1) := congrFun (AlP.Qb_gr lc (h + 1) hh) b
      rw [e1, e2, e3, h7, h7]; push_cast; rfl
  conj F h1 h2 q := Finset.sum_congr rfl fun t _ => H.conj F (critF_up (Nat.le_succ h) hh h1) (fbd_up (Nat.le_succ h) hcD h2) _
  trans := trans_all hh.le fun ν F hF hFb q => Finset.sum_congr rfl fun t _ => by
    have e0 : OnS.wI (M := M) h h ν = ev _ ν := by show 5 ^ (h - h) • ev _ ν = _; rw [Nat.sub_self, pow_zero, one_smul]
    have e2 := (OnS.blkI M h ν).p q t
    rw [e0] at e2
    rw [e2]
    have h3 := H.trans F (OnS.wI (M := M) h (h + 1) ν) (critF_up (Nat.le_succ h) hh hF) (fbd_up (Nat.le_succ h) hcD hFb) (pt (n := side M h) q t)
    rwa [OnS.upv_wI (Nat.le_succ h) hh] at h3
  real F h1 h2 h3 q := by
    unfold sm
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun t _ => H.real F (critF_up (Nat.le_succ h) hh h1) (fbd_up (Nat.le_succ h) hcD h2) h3 _

/-- the product of the scalar data at a site. -/
def zz [LamR] (p : Par M N) (i : ℕ) (q : Si (side M i)) (F : FF M N) : ℂ := F.dat' i p.x₀ q * F.dat i p.x₀ q

theorem zz_vac [LamR] (hl : l ≤ N) (q : Si (side M l)) : zz p l q p.vac = (p.x₀ : ℂ) ^ 2 := by
  unfold zz; rw [(vac_dat p hl q).1, (vac_dat p hl q).2]; ring

theorem loc_zz [LamR] (hl : l ≤ N) {C : ℝ}
    (hd : ∀ s : Sys (Si (side M N)), SysH N l g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF l (F ω)) → FBd N l s F cD → ∀ x, s.NB x (fun ω => (F ω).dat l p.x₀ (prj N l x)) (C * lu N l) ∧ s.NB x (fun ω => (F ω).dat' l p.x₀ (prj N l x)) (C * lu N l)) :
    Loc p g cD l (zz p l) (C ^ 2 * (1 / 25 : ℝ) ^ (N - l)) where
  bd s hs F hF hFb x := by
    obtain ⟨a1, a2⟩ := hd s hs F hF hFb x
    exact (a2.mul a1).mono (le_of_eq (by rw [MiP.lu_sq]; ring))
  hol n U F hU hF h1 h2 q := by
    have hv : DifferentiableOn ℂ (fun z => MiP.ofF (F z)) U := OnS.ofF_hol h1 h2
    have e3 : ∀ z, F z = (⟨(MiP.ofF (F z)).1, (MiP.ofF (F z)).2.1, (MiP.ofF (F z)).2.2⟩ : FF M N) := fun z => rfl
    have b1 : DifferentiableOn ℂ (fun z => (F z).dat l p.x₀ q) U :=
      ((TyR.dat_dV (M := M) (N := N) (j := l) p.x₀ q).1.comp_differentiableOn hv).congr fun z _ => congrArg (fun G : FF M N => G.dat l p.x₀ q) (e3 z)
    have b2 : DifferentiableOn ℂ (fun z => (F z).dat' l p.x₀ q) U :=
      ((TyR.dat_dV (M := M) (N := N) (j := l) p.x₀ q).2.comp_differentiableOn hv).congr fun z _ => congrArg (fun G : FF M N => G.dat' l p.x₀ q) (e3 z)
    exact b2.mul b1
  gauge F F' lam h1 h2 h3 h4 h5 h6 q := by
    unfold zz
    rw [(h5 q).1, (h5 q).2]
    have : Complex.exp (Complex.I * lam q) * Complex.exp (-Complex.I * lam q) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination F.dat' l p.x₀ q * F.dat l p.x₀ q * this
  conj F h1 h2 q := by
    unfold zz; rw [ElP.dat_conj, ElP.dat'_conj, mul_comm]
  trans := trans_all hl fun ν F hF hFb q => by
    have e0 : OnS.wI (M := M) l l ν = ev _ ν := by show 5 ^ (l - l) • ev _ ν = _; rw [Nat.sub_self, pow_zero, one_smul]
    obtain ⟨a1, a2⟩ := OnS.dat_sh (h := l) (ν := ν) le_rfl hl p.x₀ F q
    rw [e0] at a1 a2
    exact congrArg₂ (· * ·) a2 a1
  real F h1 h2 h3 q := by
    unfold zz
    rw [OnS.dat_real h3, mul_comm, Complex.mul_conj]; exact Complex.ofReal_im _
end locs

end

end FlP
end PaperLean

namespace PaperLean
namespace FlP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT)
open IrP (tt gq Cx Ph Qf dl d2 Sm)

/-! ## Part 3: the coefficients of second order: linearity, the sum over the sites -/

section coef
variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD : ℝ} {l : ℕ} {f f' : Si (side M l) → FF M N → ℂ} {B B' : ℝ}

theorem d2_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {Φ Ψ : E → ℂ} (hΦ : DifferentiableOn ℂ Φ U) (hΨ : DifferentiableOn ℂ Ψ U) (c : ℂ) (v w : E) :
    d2 (fun e => Φ e + c * Ψ e) v w = d2 Φ v w + c * d2 Ψ v w := by
  have h1 : (fderiv ℂ fun e => Φ e + c * Ψ e) =ᶠ[𝓝 0] fun e => fderiv ℂ Φ e + c • fderiv ℂ Ψ e := by
    filter_upwards [hU.mem_nhds h0] with e he
    have a1 := (hΦ.differentiableAt (hU.mem_nhds he)).hasFDerivAt
    have a2 := (hΨ.differentiableAt (hU.mem_nhds he)).hasFDerivAt
    exact (a1.add (a2.const_mul c)).fderiv
  have a1 := ((IrP.fd_diff hU hΦ).differentiableAt (hU.mem_nhds h0)).hasFDerivAt
  have a2 := ((IrP.fd_diff hU hΨ).differentiableAt (hU.mem_nhds h0)).hasFDerivAt
  unfold IrP.d2
  have e : fderiv ℂ (fun e => fderiv ℂ Φ e + c • fderiv ℂ Ψ e) 0 = _ := (a1.add (a2.const_smul c)).fderiv
  rw [h1.fderiv_eq, e]
  rfl

theorem cx_of (H : Cx p k gM g cD l f B) (h : Loc p g cD l f' B') : Cx p k gM g cD l f' B' := { H with loc := h }

theorem kq_lin (H : Cx p k gM g cD l f B) (H' : Cx p k gM g cD l f' B') {c : ℂ} (hc : c.im = 0) (q x : Si (side M l)) :
    p.kq l (fun q F => f q F + c * f' q F) q x = p.kq l f q x + c * p.kq l f' q x := by
  have H'' := cx_of H (loc_add H.loc (loc_smul c hc H'.loc))
  rw [H''.kq_eq, H.kq_eq, H'.kq_eq]
  exact d2_lin Metric.isOpen_ball H.mem0 (H.Ph_diff q) (H'.Ph_diff q) c _ _

theorem aX_lin (H : Cx p k gM g cD l f B) (H' : Cx p k gM g cD l f' B') {c : ℂ} (hc : c.im = 0) :
    p.aX l (fun q F => f q F + c * f' q F) = p.aX l f + c * p.aX l f' := by
  unfold Par.aX
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => kq_lin H H' hc q 0

theorem aX_real (H : Cx p k gM g cD l f B) : (p.aX l f).im = 0 := by
  unfold Par.aX
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun q _ => H.kq_real q 0

theorem kq_shv (H : Cx p k gM g cD l f B) (v q x : Si (side M l)) : p.kq l f (q + v) (x + v) = p.kq l f q x := by
  have h1 : ∀ ν (j : ℕ) (q x : Si (side M l)), p.kq l f (q + j • ev _ ν) (x + j • ev _ ν) = p.kq l f q x := fun ν j => by
    induction j with
    | zero => intro q x; rw [zero_nsmul, add_zero, add_zero]
    | succ j ih => intro q x; rw [succ_nsmul, ← add_assoc, ← add_assoc, H.kq_sh, ih]
  rw [ElP.vec_eq v, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, h1, h1, h1]

/-- the relevant coefficient as a sum over the sites. -/
theorem aX_row (H : Cx p k gM g cD l f B) : p.aX l f = Qf p l f 0 (fun _ => 1) (fun _ => 1) := by
  rw [H.Qf_one]
  unfold Par.aX
  rw [← Equiv.sum_comp (Equiv.neg (Si (side M l))) fun x => p.kq l f 0 x * 1]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 := kq_shv H (-q) q 0
  rw [add_neg_cancel, zero_add] at h1
  rw [mul_one, ← h1]; rfl

theorem aX_ray (H : Cx p k gM g cD l f B) : p.aX l f = deriv (deriv fun t : ℂ => gq p l f 0 (fun _ => t) (fun _ => t) 0) 0 / 2 := by
  have h1 := H.ray 0 (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at h1
  rw [h1, aX_row H]; ring

/-- the subtracted quadratic term is a local function. -/
theorem loc_G (H : Cx p k gM g cD l f B) {C : ℝ} (hC : 0 < C)
    (hd : ∀ s : Sys (Si (side M N)), SysH N l g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF l (F ω)) → FBd N l s F cD → ∀ x, s.NB x (fun ω => (F ω).dat l p.x₀ (prj N l x)) (C * lu N l) ∧ s.NB x (fun ω => (F ω).dat' l p.x₀ (prj N l x)) (C * lu N l)) :
    Loc p g cD l (fun q F => ∑ x, p.kq l f q x * zz p l x F) (16 * B * C ^ 2 / tt k cD ^ 2) := by
  have Z := loc_zz H.hl hd
  refine ⟨fun s hs F hF hFb x => H.sumZ hs hC (fun x => (hd s hs F hF hFb x).1) (fun x => (hd s hs F hF hFb x).2) x, fun n U F hU hF h1 h2 q => DifferentiableOn.fun_sum fun x _ => (Z.hol n U F hU hF h1 h2 x).const_mul _,
    fun F F' lam h1 h2 h3 h4 h5 h6 q => Finset.sum_congr rfl fun x _ => ?_, fun F h1 h2 q => Finset.sum_congr rfl fun x _ => ?_, fun F v h1 h2 q => ?_, fun F h1 h2 h3 q => ?_⟩
  · rw [Z.gauge F F' lam h1 h2 h3 h4 h5 h6 x]
  · rw [Z.conj F h1 h2 x]
  · rw [← Equiv.sum_comp (Equiv.addRight v) fun x => p.kq l f (q + v) x * zz p l x (F.shift (upv N l v))]
    refine Finset.sum_congr rfl fun x _ => ?_
    show p.kq l f (q + v) (x + v) * zz p l (x + v) _ = _
    rw [kq_shv H, Z.trans F v h1 h2 x]
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun x _ => by rw [Complex.mul_im, H.kq_real, Z.real F h1 h2 h3 x]; ring
end coef

/-! ## Part 4: the number of the relevant part: constant fields -/

section number
variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD : ℝ} {h : ℕ} {B : ℝ}

/-- the derivative of the data of a constant field at `0`. -/
def dd (N h : ℕ) (x₀ : ℝ) : ℝ := 1 - 4 * lamR * bt N h * x₀ ^ 2

theorem dc_deriv (N h : ℕ) (x₀ : ℝ) (c : ℂ) : HasDerivAt (dc N h x₀) ((dd N h x₀ : ℂ) + 12 * (lamR : ℂ) * (bt N h : ℂ) * c ^ 2) c := by
  have h1 : dc N h x₀ = fun c => (dd N h x₀ : ℂ) * c + 4 * (lamR : ℂ) * (bt N h : ℂ) * c ^ 3 := by
    funext c; unfold dc dd; push_cast; ring
  rw [h1]
  have h2 := ((hasDerivAt_id c).const_mul (dd N h x₀ : ℂ)).add ((hasDerivAt_pow 3 c).const_mul (4 * (lamR : ℂ) * (bt N h : ℂ)))
  refine h2.congr_deriv ?_
  push_cast; ring

theorem dd_bd {x₀ cD : ℝ} (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - h) ≤ cD) (hcD : lamHi * cD ≤ 1 / 2) : 9 / 10 ≤ dd N h x₀ ∧ dd N h x₀ ≤ 1 := by
  unfold dd bt
  rcases Nat.eq_zero_or_pos (N - h) with h0 | h0
  · rw [h0, EnG.pin_zero]; norm_num
  · have hp := pin_ge h0
    have h1 : 0 ≤ x₀ * 5 ^ (N - h) := by positivity
    have h2 : (25 : ℝ) ^ (N - h) * x₀ ^ 2 = (x₀ * 5 ^ (N - h)) ^ 2 := by rw [MiP.lu25]; ring
    have h3 : 8 * lamR * ((25 : ℝ) ^ (N - h) * x₀ ^ 2) ≤ 1 / 4 := by
      rw [h2]
      have a1 : 8 * lamR ≤ lamHi ^ 2 := le_lamHi.trans (by nlinarith [one_le_lamHi])
      have a2 : lamHi * (x₀ * 5 ^ (N - h)) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hx lamHi_pos.le).trans hcD
      have a3 : (lamHi * (x₀ * 5 ^ (N - h))) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) a2 2
      rw [mul_pow] at a3
      have a4 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (x₀ * 5 ^ (N - h)))
      linarith
    have h4 : 0 ≤ 8 * lamR * ((25 : ℝ) ^ (N - h) * x₀ ^ 2) := by positivity
    have hp0 : 0 < pin (N - h) := by linarith
    have h5 : 4 * lamR * ((25 : ℝ) ^ (N - h) / pin (N - h)) * x₀ ^ 2 = 8 * lamR * ((25 : ℝ) ^ (N - h) * x₀ ^ 2) / (2 * pin (N - h)) := by field_simp; ring
    rw [h5]
    have h6 : 8 * lamR * ((25 : ℝ) ^ (N - h) * x₀ ^ 2) / (2 * pin (N - h)) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h7 : 0 ≤ 8 * lamR * ((25 : ℝ) ^ (N - h) * x₀ ^ 2) / (2 * pin (N - h)) := div_nonneg h4 (by linarith)
    constructor <;> linarith

/-- the relevant coefficient of the products of the data one height finer. -/
theorem aX_zz (H : Cx p k gM g cD h (sm h (zz p (h + 1))) B) (hh : h < N) (hcD : cD ≤ 1 / 2) : p.aX h (sm h (zz p (h + 1))) = ((125 * (dd N (h + 1) p.x₀ / dd N h p.x₀) ^ 2 : ℝ) : ℂ) := by
  have hD := (dd_bd H.hx0 H.hx (by have a1 := k.lam_le₂ H.hcD2; have a2 := mul_nonneg lamHi_pos.le H.hcD.le; linarith)).1
  have hD0 : (dd N h p.x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  rw [aX_ray H]
  set G : ℂ → ℂ := fun t => gq p h (sm h (zz p (h + 1))) 0 (fun _ => t) (fun _ => t) 0 with hG
  have hr := H.rad
  set r : ℝ := tt k cD * lu N h with hrdef
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 r) := H.hol Metric.isOpen_ball (fun e he => ⟨fun _ => (mem_ball_zero_iff.1 he).le, fun _ => (mem_ball_zero_iff.1 he).le, fun _ => by show ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; exact hr.le⟩)
    (fun _ => differentiableOn_id) (fun _ => differentiableOn_id) (fun _ => differentiableOn_const _) 0
  have hGd2 : DifferentiableOn ℂ (deriv G) (Metric.ball 0 r) := hGd.deriv Metric.isOpen_ball
  have hc0 : dc N h p.x₀ 0 = 0 := by unfold dc; simp
  have hcont : Filter.Tendsto (dc N h p.x₀) (𝓝 0) (𝓝 0) := by
    have := (dc_deriv N h p.x₀ 0).continuousAt.tendsto
    rwa [hc0] at this
  -- the value on constant fields
  have hval : (fun c => G (dc N h p.x₀ c)) =ᶠ[𝓝 0] fun c => 125 * dc N (h + 1) p.x₀ c ^ 2 := by
    have hR : 0 < cD * lu N h := mul_pos H.hcD MiP.lu_pos
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with c hc
    have h1 := H.val (crit_const p.K hh.le p.x₀ c) (fbd_const H.hcD.le (mem_ball_zero_iff.1 hc).le _) 0
    have h2 : sm h (zz p (h + 1)) 0 (Fc M N c) = 125 * dc N (h + 1) p.x₀ c ^ 2 := by
      unfold sm zz
      have : ∀ t ∈ (univ : Finset Offs), (Fc M N c).dat' (h + 1) p.x₀ (pt (n := side M h) 0 t) * (Fc M N c).dat (h + 1) p.x₀ (pt (n := side M h) 0 t) = dc N (h + 1) p.x₀ c ^ 2 := fun t _ => by
        obtain ⟨e1, e2⟩ := dat_const (M := M) (N := N) (h := h + 1) hh p.x₀ c (pt (n := side M h) 0 t)
        rw [e1, e2]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, card_offs, nsmul_eq_mul]; norm_num
    exact h1.trans h2
  have hb : ∀ᶠ c in 𝓝 (0 : ℂ), dc N h p.x₀ c ∈ Metric.ball (0 : ℂ) r := hcont (Metric.ball_mem_nhds _ hr)
  -- first derivatives
  have hL : (deriv fun c => G (dc N h p.x₀ c)) =ᶠ[𝓝 0] fun c => deriv G (dc N h p.x₀ c) * ((dd N h p.x₀ : ℂ) + 12 * (lamR : ℂ) * (bt N h : ℂ) * c ^ 2) := by
    filter_upwards [hb] with c hc
    exact ((hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hc)).hasDerivAt.comp c (dc_deriv N h p.x₀ c)).deriv
  have hRr : (deriv fun c => 125 * dc N (h + 1) p.x₀ c ^ 2) = fun c => 250 * (dc N (h + 1) p.x₀ c * ((dd N (h + 1) p.x₀ : ℂ) + 12 * (lamR : ℂ) * (bt N (h + 1) : ℂ) * c ^ 2)) := by
    funext c
    refine (((dc_deriv N (h + 1) p.x₀ c).pow 2).const_mul 125).deriv.trans ?_
    push_cast; ring
  have hpol : ∀ i, HasDerivAt (fun c : ℂ => (dd N i p.x₀ : ℂ) + 12 * (lamR : ℂ) * (bt N i : ℂ) * c ^ 2) 0 0 := fun i => by
    have := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (12 * (lamR : ℂ) * (bt N i : ℂ))).const_add (dd N i p.x₀ : ℂ)
    exact this.congr_deriv (by simp)
  have hc1 : dc N (h + 1) p.x₀ 0 = 0 := by unfold dc; simp
  -- second derivatives at 0
  have h0r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have s1 : deriv (deriv fun c => G (dc N h p.x₀ c)) 0 = deriv (deriv G) 0 * (dd N h p.x₀ : ℂ) ^ 2 := by
    rw [hL.deriv_eq]
    have a0 : HasDerivAt (deriv G) (deriv (deriv G) 0) (dc N h p.x₀ 0) := by rw [hc0]; exact (hGd2.differentiableAt (Metric.isOpen_ball.mem_nhds h0r)).hasDerivAt
    have a1 := (a0.comp (0 : ℂ) (dc_deriv N h p.x₀ 0)).mul (hpol h)
    refine a1.deriv.trans ?_
    ring
  have s2 : deriv (deriv fun c => G (dc N h p.x₀ c)) 0 = 250 * (dd N (h + 1) p.x₀ : ℂ) ^ 2 := by
    rw [hval.deriv.deriv_eq, hRr]
    have a1 := ((dc_deriv N (h + 1) p.x₀ 0).mul (hpol (h + 1))).const_mul (250 : ℂ)
    refine a1.deriv.trans ?_
    rw [hc1]; ring
  have s3 : deriv (deriv G) 0 = 250 * (dd N (h + 1) p.x₀ : ℂ) ^ 2 / (dd N h p.x₀ : ℂ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hD0), ← s1, s2]
  rw [s3]; push_cast; field_simp; ring
end number

/-! ## Part 5: continuity of derivatives in a real parameter -/

section conty

/-- the derivative of a uniformly bounded family of holomorphic functions is continuous in the parameter if the functions are. -/
theorem cont_deriv {S : Set ℝ} {φ : ℝ → ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ) (h1 : ∀ r ∈ S, DifferentiableOn ℂ (φ r) (Metric.ball 0 ρ)) (h2 : ∀ r ∈ S, ∀ y, ‖y‖ < ρ → ‖φ r y‖ ≤ B) (h3 : ∀ y, ‖y‖ < ρ → ContinuousOn (fun r => φ r y) S) :
    ContinuousOn (fun r => deriv (φ r) 0) S := by
  rcases S.eq_empty_or_nonempty with he | ⟨r₀, hr₀⟩
  · rw [he]; exact continuousOn_empty _
  have hB : 0 ≤ B := (norm_nonneg _).trans (h2 r₀ hr₀ 0 (by rw [norm_zero]; exact hρ))
  set y : ℕ → ℂ := fun n => ((1 / (2 * ((n : ℝ) + 1)) * (ρ / 2) : ℝ) : ℂ) with hy
  have hyn : ∀ n, ‖y n‖ = 1 / (2 * ((n : ℝ) + 1)) * (ρ / 2) := fun n => by rw [hy, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hθ : ∀ n : ℕ, 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := fun n => by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hyr : ∀ n, ‖y n‖ < ρ := fun n => by rw [hyn]; nlinarith [hθ n]
  have hy0 : ∀ n, y n ≠ 0 := fun n => by rw [← norm_pos_iff, hyn]; positivity
  have hlim : TendstoUniformlyOn (fun n r => (φ r (y n) - φ r 0) / y n) (fun r => deriv (φ r) 0) Filter.atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Filter.Tendsto (fun n : ℕ => 4 * B / ρ * (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 (4 * B / ρ * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn r hr
    have h4 := IrP.num2 hρ (h1 r hr) (h2 r hr) (θ := 1 / (2 * ((n : ℝ) + 1))) (by positivity) (hθ n) (y := y n) (le_of_eq (hyn n))
    have e : deriv (φ r) 0 - (φ r (y n) - φ r 0) / y n = -((φ r (y n) - φ r 0 - deriv (φ r) 0 * y n) / y n) := by field_simp [hy0 n]; ring
    rw [dist_eq_norm, e, norm_neg, norm_div, hyn]
    refine lt_of_le_of_lt ?_ hn
    rw [div_le_iff₀ (by positivity)]
    refine h4.trans (le_of_eq ?_)
    field_simp
  refine hlim.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_))
  exact ((h3 _ (hyr n)).sub (h3 0 (by rw [norm_zero]; exact hρ))).div_const _

/-- the same for the second derivative at `0`. -/
theorem cont_deriv2 {S : Set ℝ} {φ : ℝ → ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ) (h1 : ∀ r ∈ S, DifferentiableOn ℂ (φ r) (Metric.ball 0 ρ)) (h2 : ∀ r ∈ S, ∀ y, ‖y‖ < ρ → ‖φ r y‖ ≤ B) (h3 : ∀ y, ‖y‖ < ρ → ContinuousOn (fun r => φ r y) S) :
    ContinuousOn (fun r => deriv (deriv (φ r)) 0) S := by
  have hsub : ∀ z : ℂ, ‖z‖ < ρ / 2 → ∀ y : ℂ, ‖y‖ < ρ / 2 → ‖z + y‖ < ρ := fun z hz y hy => (norm_add_le _ _).trans_lt (by linarith)
  have hsh : ∀ r z, deriv (fun y => φ r (z + y)) 0 = deriv (φ r) z := fun r z => by rw [deriv_comp_const_add, add_zero]
  have hdiff : ∀ r ∈ S, ∀ z : ℂ, ‖z‖ < ρ / 2 → DifferentiableOn ℂ (fun y => φ r (z + y)) (Metric.ball 0 (ρ / 2)) := fun r hr z hz =>
    (h1 r hr).comp ((differentiable_id.const_add z).differentiableOn) fun y hy => mem_ball_zero_iff.2 (hsub z hz y (mem_ball_zero_iff.1 hy))
  refine cont_deriv (φ := fun r => deriv (φ r)) (ρ := ρ / 2) (B := B / (ρ / 4)) (by positivity) (fun r hr => ((h1 r hr).deriv Metric.isOpen_ball).mono (Metric.ball_subset_ball (by linarith))) (fun r hr z hz => ?_) fun z hz => ?_
  · rw [← hsh]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun y hy => ?_
    · refine ((hdiff r hr z hz).mono ?_).diffContOnCl
      rw [closure_ball _ (by positivity : ρ / 4 ≠ 0)]
      exact Metric.closedBall_subset_ball (by linarith)
    · have hy' : ‖y‖ = ρ / 4 := by rwa [mem_sphere_zero_iff_norm] at hy
      exact h2 r hr _ (hsub z hz y (by rw [hy']; linarith))
  · have := cont_deriv (S := S) (φ := fun r y => φ r (z + y)) (ρ := ρ / 2) (B := B) (by positivity) (fun r hr => hdiff r hr z hz) (fun r hr y hy => h2 r hr _ (hsub z hz y hy)) fun y hy => h3 _ (hsub z hz y hy)
    exact this.congr fun r _ => (hsh r z).symm

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD : ℝ} {l : ℕ} {B : ℝ}

/-- the coefficients depend continuously on a parameter if the function does. -/
theorem kq_cont {S : Set ℝ} {f : ℝ → Si (side M l) → FF M N → ℂ} (H : ∀ r ∈ S, Cx p k gM g cD l (f r) B)
    (hf : ∀ (F : FF M N) q, p.CritF l F → FBd N l (SysPt _) (fun _ => F) cD → ContinuousOn (fun r => f r q F) S) (q x : Si (side M l)) : ContinuousOn (fun r => p.kq l (f r) q x) S := by
  rcases S.eq_empty_or_nonempty with he | ⟨r₀, hr₀⟩
  · rw [he]; exact continuousOn_empty _
  have H0 := H r₀ hr₀
  have hr := H0.rad
  -- one direction
  have key : ∀ u v : Sc M l, (∀ y, ‖u y‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) → ContinuousOn (fun r => Qf p l (f r) q v u) S := fun u v hu hv => by
    have hsm : ∀ t : ℂ, ‖t‖ < tt k cD * lu N l → Sm N l (tt k cD) (fun y => t * u y) (fun y => t * v y) (0 : Bf M l) := fun t ht =>
      ⟨fun y => by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hu y)).trans ht.le, fun y => by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hv y)).trans ht.le, fun _ => by rw [Pi.zero_apply, norm_zero]; exact hr.le⟩
    have h1 := cont_deriv2 (S := S) (φ := fun r t => gq p l (f r) q (fun y => t * u y) (fun y => t * v y) 0) (ρ := tt k cD * lu N l) (B := B) hr
      (fun r hr' => (H r hr').hol Metric.isOpen_ball (fun e he => hsm e (mem_ball_zero_iff.1 he)) (fun y => (differentiable_id.mul_const _).differentiableOn) (fun y => (differentiable_id.mul_const _).differentiableOn) (fun _ => differentiableOn_const _) q)
      (fun r hr' t ht => by
        obtain ⟨z, hz⟩ := MiP.fib_ne (M := M) (N := N) H0.hl q
        have h2 := (H r hr').nb (MiP.sysPt_H H0.hg.le) ((H r hr').dbd (hsm t ht)) z
        rw [hz] at h2
        exact ElP.pt_norm h2)
      (fun t ht => by
        obtain ⟨a1, a2, -⟩ := H0.sol (hsm t ht)
        exact hf _ q (H0.critF a1) a2)
    refine (h1.div_const 2).congr fun r hr' => ?_
    dsimp only
    rw [(H r hr').ray q u v]; ring
  refine (key (fun _ => 1) (dl x) (fun _ => by simp) fun y => ?_).congr fun r hr' => (H r hr').kq_eq q x
  show ‖(Pi.single x (1 : ℂ) : Sc M l) y‖ ≤ 1
  by_cases hy : y = x
  · rw [hy, Pi.single_eq_same]; simp
  · rw [Pi.single_eq_of_ne hy, norm_zero]; exact zero_le_one

theorem aX_cont {S : Set ℝ} {f : ℝ → Si (side M l) → FF M N → ℂ} (H : ∀ r ∈ S, Cx p k gM g cD l (f r) B)
    (hf : ∀ (F : FF M N) q, p.CritF l F → FBd N l (SysPt _) (fun _ => F) cD → ContinuousOn (fun r => f r q F) S) : ContinuousOn (fun r => p.aX l (f r)) S :=
  continuousOn_finsetSum _ fun q _ => kq_cont H hf q 0
end conty

end

end FlP
end PaperLean

namespace PaperLean
namespace FlP

noncomputable section

open MiP (lu)
open NewLeanP5 (dT)
open IrP (tt gq Cx Ph Qf dl d2 Sm)

/-! ## Part 6: the recursion and its explicit form -/

section flow
variable {M N : ℕ} [NeZero M] (p : Par M N) (μ : ℝ)

/-- the function whose second order part is extracted at the step to the height `h`. -/
def ffn [LamR] (h : ℕ) : Si (side M h) → FF M N → ℂ := fun q F => p.SS h (p.WW μ (h + 1)) q F + p.mm μ (h + 1) * sm h (zz p (h + 1)) q F

theorem mm_top [LamR] : p.mm μ N = μ := by unfold Par.mm; rw [Nat.sub_self]; rfl
theorem WW_top [LamR] (q : Si (side M N)) (F : FF M N) : p.WW μ N q F = μ * (zz p N q F - (p.x₀ : ℂ) ^ 2) := by unfold Par.WW; rw [Nat.sub_self]; rfl
theorem mm_lt [LamR] {h : ℕ} (hh : h < N) : p.mm μ h = p.aX h (ffn p μ h) := by
  have e : N - h = (N - (h + 1)) + 1 := by omega
  unfold Par.mm; rw [e]; rfl
theorem WW_lt [LamR] {h : ℕ} (hh : h < N) (q : Si (side M h)) (F : FF M N) : p.WW μ h q F = sm h (p.WW μ (h + 1)) q F + (p.SS h (p.WW μ (h + 1)) q F - p.SS h (p.WW μ (h + 1)) q p.vac) -
    ∑ x, p.kq h (ffn p μ h) q x * (zz p h x F - (p.x₀ : ℂ) ^ 2) + p.mm μ h * (zz p h q F - (p.x₀ : ℂ) ^ 2) := by
  have e : N - h = (N - (h + 1)) + 1 := by omega
  rw [mm_lt p μ hh]
  unfold Par.WW; rw [e]; rfl

/-- the irrelevant parts of all heights above `h`, summed over the cubes under a cube, minus their values at the vacuum. -/
def RRn [LamR] : ℕ → (h : ℕ) → Si (side M h) → FF M N → ℂ
  | 0, _ => fun _ _ => 0
  | n + 1, h => fun q F => sm h (RRn n (h + 1)) q F + (p.irr h (ffn p μ h) q F - p.irr h (ffn p μ h) q p.vac)
def RR [LamR] (h : ℕ) : Si (side M h) → FF M N → ℂ := RRn p μ (N - h) h

theorem RR_top [LamR] : RR p μ N = fun _ _ => 0 := by unfold RR; rw [Nat.sub_self]; rfl
theorem RR_lt [LamR] {h : ℕ} (hh : h < N) (q : Si (side M h)) (F : FF M N) : RR p μ h q F = sm h (RR p μ (h + 1)) q F + (p.irr h (ffn p μ h) q F - p.irr h (ffn p μ h) q p.vac) := by
  have e : N - h = (N - (h + 1)) + 1 := by omega
  unfold RR; rw [e]; rfl

/-- **the explicit form of the interactions.** -/
theorem WW_form [LamR] : ∀ n h : ℕ, h + n = N → ∀ (q : Si (side M h)) (F : FF M N), p.WW μ h q F = p.mm μ h * (zz p h q F - (p.x₀ : ℂ) ^ 2) + RR p μ h q F
  | 0, h, e, q, F => by
    have e' : h = N := by omega
    subst e'
    rw [WW_top, mm_top, RR_top, add_zero]
  | n + 1, h, e, q, F => by
    have hh : h < N := by omega
    have ih := WW_form n (h + 1) (by omega)
    have hv := fun x : Si (side M h) => zz_vac (p := p) hh.le x
    have hv1 := fun x : Si (side M (h + 1)) => zz_vac (p := p) (l := h + 1) hh x
    have e1 : sm h (p.WW μ (h + 1)) q F = p.mm μ (h + 1) * (sm h (zz p (h + 1)) q F - sm h (zz p (h + 1)) q p.vac) + sm h (RR p μ (h + 1)) q F := by
      unfold sm
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have a := ih (pt (n := side M h) q t) F
      rw [← hv1 (pt (n := side M h) q t)] at a; exact a
    have e2 : ∀ G : FF M N, p.irr h (ffn p μ h) q G = p.SS h (p.WW μ (h + 1)) q G + p.mm μ (h + 1) * sm h (zz p (h + 1)) q G - ffn p μ h q ⟨0, 0, 0⟩ - ∑ x, p.kq h (ffn p μ h) q x * zz p h x G := fun G => rfl
    have e3 : ∑ x, p.kq h (ffn p μ h) q x * (zz p h x F - (p.x₀ : ℂ) ^ 2) = ∑ x, p.kq h (ffn p μ h) q x * zz p h x F - ∑ x, p.kq h (ffn p μ h) q x * zz p h x p.vac := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hv]; ring
    rw [WW_lt p μ hh, RR_lt p μ hh, e1, e2, e2, e3]
    ring
end flow

/-! ## Part 7: one torus with all constants -/

/-- the hypotheses for one torus and one set of parameters: `Cd` bounds the data, `Cs` the densities of a step, `CE` the extraction, `CI` the irrelevant parts. -/
structure Su [LamR] {M N : ℕ} [NeZero M] (p : Par M N) (k : MinC) (gM g cD Cd Cs CE CI Cw : ℝ) : Prop where
  f1 : MinF1 p.δ p.Mc gM k
  ho : MinHol p.δ p.Mc k
  hg : 0 < g
  hgM : g ≤ gM
  hgM1 : gM ≤ 1
  hcD : 0 < cD
  hcD2 : cD ≤ k.c₂
  hcD3 : cD ≤ 1 / 2
  hc₀ : p.c₀ = k.c₀
  hd : 2 * k.M₁ ∣ M
  hx0 : 0 ≤ p.x₀
  hx : p.x₀ * 5 ^ N ≤ cD
  hCd : 0 < Cd
  hCs : 0 ≤ Cs
  hCE : 0 ≤ CE
  hCI : 0 ≤ CI
  hCw : CE * Cs * (2 * Cd ^ 2) + 5 * CI * (Cs + 375 * (CE * Cs) * Cd ^ 2) ≤ Cw
  gs : ∀ h, h < N → GS p h cD
  dat : ∀ l, l ≤ N → ∀ s : Sys (Si (side M N)), SysH N l g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF l (F ω)) → FBd N l s F cD → ∀ x, s.NB x (fun ω => (F ω).dat l p.x₀ (prj N l x)) (Cd * lu N l) ∧ s.NB x (fun ω => (F ω).dat' l p.x₀ (prj N l x)) (Cd * lu N l)
  ste : ∀ h, h < N → ∀ W : Si (side M (h + 1)) → FF M N → ℂ, Loc p g cD (h + 1) W Cw → Loc p g cD h (p.SS h W) Cs
  stc : ∀ h, h < N → ∀ (S : Set ℝ) (W : ℝ → Si (side M (h + 1)) → FF M N → ℂ), (∀ r ∈ S, Loc p g cD (h + 1) (W r) Cw) →
    (∀ (F : FF M N) q, p.CritF (h + 1) F → FBd N (h + 1) (SysPt _) (fun _ => F) cD → ContinuousOn (fun r => W r q F) S) →
      ∀ (F : FF M N) q, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → ContinuousOn (fun r => p.SS h (W r) q F) S
  ext : ∀ l, l ≤ N → ∀ (f : Si (side M l) → FF M N → ℂ) (B : ℝ), Loc p g cD l f B → ‖p.aX l f‖ ≤ CE * B * 25 ^ (N - l)
  irr : ∀ h l, h ≤ l → l ≤ N → ∀ (f : Si (side M l) → FF M N → ℂ) (B : ℝ), Loc p g cD l f B → ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF h (F ω)) → FBd N h s F cD →
    ∀ x, s.NB x (fun ω => p.irr l f (prj N l x) (F ω)) (CI * B * (1 / 5 : ℝ) ^ (4 * (l - h)))

namespace Su
variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM g cD Cd Cs CE CI Cw : ℝ} (H : Su p k gM g cD Cd Cs CE CI Cw) {μ : ℝ}
include H

theorem hxl (l : ℕ) : p.x₀ * 5 ^ (N - l) ≤ cD := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (Nat.sub_le N l)) H.hx0).trans H.hx
theorem hg1 : g ≤ 1 := H.hgM.trans H.hgM1
theorem cx {l : ℕ} (hl : l ≤ N) {f : Si (side M l) → FF M N → ℂ} {B : ℝ} (h : Loc p g cD l f B) : Cx p k gM g cD l f B :=
  ⟨H.f1, H.ho, H.hg, H.hgM, H.hgM1, H.hcD, H.hcD2, hl, H.hc₀, H.hd, H.hx0, H.hxl l, h⟩
theorem zz {l : ℕ} (hl : l ≤ N) : Loc p g cD l (FlP.zz p l) (Cd ^ 2 * (1 / 25 : ℝ) ^ (N - l)) := loc_zz hl (H.dat l hl)
theorem zzv {l : ℕ} (hl : l ≤ N) : Loc p g cD l (fun q F => FlP.zz p l q F - (p.x₀ : ℂ) ^ 2) (Cd ^ 2 * (1 / 25 : ℝ) ^ (N - l) + Cd ^ 2 * (1 / 25 : ℝ) ^ (N - l)) := by
  have h1 := loc_sub (H.zz hl) (loc_vac hl H.hx0 (H.hxl l) (H.zz hl))
  simpa only [zz_vac hl] using h1
theorem yy {h : ℕ} (hh : h < N) : Loc p g cD h (sm h (FlP.zz p (h + 1))) (375 * (Cd ^ 2 * (1 / 25 : ℝ) ^ (N - (h + 1)))) :=
  loc_down H.hg.le H.hg1 H.hcD.le hh (H.gs h hh) (H.zz hh)

/-- the bound of the function `ffn`, of the coefficients. -/
theorem M_nn : 0 ≤ CE * Cs := mul_nonneg H.hCE H.hCs
theorem Bf_nn : 0 ≤ Cs + 375 * (CE * Cs) * Cd ^ 2 := add_nonneg H.hCs (mul_nonneg (mul_nonneg (by norm_num) H.M_nn) (sq_nonneg _))

theorem norm_of {z : ℂ} {b : ℝ} (h1 : z.im = 0) (h2 : |z.re| ≤ b) : ‖z‖ ≤ b := by
  have : z = (z.re : ℂ) := Complex.ext rfl (by rw [h1]; rfl)
  rw [this, Complex.norm_real]; exact h2

theorem loc_ff {h : ℕ} (hh : h < N) (hS : Loc p g cD h (p.SS h (p.WW μ (h + 1))) Cs) (h1 : (p.mm μ (h + 1)).im = 0) (h2 : |(p.mm μ (h + 1)).re| ≤ CE * Cs * 25 ^ (N - (h + 1))) :
    Loc p g cD h (ffn p μ h) (Cs + 375 * (CE * Cs) * Cd ^ 2) := by
  refine loc_mono (loc_add hS (loc_smul _ h1 (H.yy hh))) (add_le_add le_rfl ?_)
  have h3 := H.norm_of h1 h2
  have h4 : (25 : ℝ) ^ (N - (h + 1)) * (1 / 25 : ℝ) ^ (N - (h + 1)) = 1 := by rw [← mul_pow]; norm_num
  calc ‖p.mm μ (h + 1)‖ * (375 * (Cd ^ 2 * (1 / 25 : ℝ) ^ (N - (h + 1)))) ≤ CE * Cs * 25 ^ (N - (h + 1)) * (375 * (Cd ^ 2 * (1 / 25 : ℝ) ^ (N - (h + 1)))) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 375 * (CE * Cs) * Cd ^ 2 * ((25 : ℝ) ^ (N - (h + 1)) * (1 / 25 : ℝ) ^ (N - (h + 1))) := by ring
    _ = _ := by rw [h4, mul_one]

/-- **the irrelevant parts of all heights above `h`**, on configurations that are critical at a height `j ≤ h`. -/
theorem RR_NB {B : ℝ} (hB : 0 ≤ B) : ∀ n h : ℕ, h + n = N → (∀ l, h ≤ l → l < N → Loc p g cD l (ffn p μ l) B) → ∀ j, j ≤ h → ∀ s : Sys (Si (side M N)), SysH N j g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF j (F ω)) → FBd N j s F cD →
    ∀ x, s.NB x (fun ω => RR p μ h (prj N h x) (F ω)) (5 * CI * B * (1 / 5 : ℝ) ^ (4 * (h - j)))
  | 0, h, e, hf, j, hj, s, hs, F, hF, hFb, x => by
    have e' : h = N := by omega
    subst e'
    rw [RR_top]
    exact (Sys.NB.const x 0).mono (by rw [norm_zero]; have := H.hCI; positivity)
  | n + 1, h, e, hf, j, hj, s, hs, F, hF, hFb, x => by
    have hh : h < N := by omega
    have ih := RR_NB hB n (h + 1) (by omega) (fun l h1 h2 => hf l (by omega) h2) j (by omega) s hs F hF hFb
    have a1 := sm_NB hs H.hg.le H.hg1 hj hh (f := fun y ω => RR p μ (h + 1) y (F ω)) ih x
    have a2 := H.irr j h hj hh.le _ _ (hf h le_rfl hh) s hs F hF hFb x
    have a3 := H.irr j h hj hh.le _ _ (hf h le_rfl hh) s hs (fun _ => p.vac) (fun _ => vac_crit p (hj.trans hh.le)) (vac_fbd p H.hx0 (H.hxl j) s) x
    refine ((a1.add (a2.sub a3)).congr fun ω => RR_lt p μ hh _ _).mono (le_of_eq ?_)
    have e4 : 4 * (h + 1 - j) = 4 * (h - j) + 4 := by omega
    rw [e4, pow_add]; ring

/-- the invariant of the flow at the height `h`. -/
structure Inv (p : Par M N) (g cD Cd Cs CE Cw μ : ℝ) (h : ℕ) : Prop where
  W : Loc p g cD h (p.WW μ h) Cw
  im : (p.mm μ h).im = 0
  ff : ∀ l, h ≤ l → l < N → Loc p g cD l (ffn p μ l) (Cs + 375 * (CE * Cs) * Cd ^ 2)

theorem W_bd {h : ℕ} (hh : h ≤ N) (hf : ∀ l, h ≤ l → l < N → Loc p g cD l (ffn p μ l) (Cs + 375 * (CE * Cs) * Cd ^ 2)) (h1 : (p.mm μ h).im = 0) (h2 : |(p.mm μ h).re| ≤ CE * Cs * 25 ^ (N - h)) (s : Sys (Si (side M N))) (hs : SysH N h g s)
    (F : s.Om → FF M N) (hF : ∀ ω, p.CritF h (F ω)) (hFb : FBd N h s F cD) (x : Si (side M N)) : s.NB x (fun ω => p.WW μ h (prj N h x) (F ω)) Cw := by
  have a1 := H.RR_NB H.Bf_nn (N - h) h (by omega) hf h le_rfl s hs F hF hFb x
  have a2 := ((H.zzv hh).bd s hs F hF hFb x).const_mul (p.mm μ h)
  refine ((a2.add a1).congr fun ω => WW_form p μ (N - h) h (by omega) _ _).mono (le_trans (add_le_add ?_ (le_of_eq ?_)) H.hCw)
  · have h3 := H.norm_of h1 h2
    have h4 : (25 : ℝ) ^ (N - h) * (1 / 25 : ℝ) ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    calc CE * Cs * 25 ^ (N - h) * (Cd ^ 2 * (1 / 25 : ℝ) ^ (N - h) + Cd ^ 2 * (1 / 25 : ℝ) ^ (N - h)) = CE * Cs * (2 * Cd ^ 2) * ((25 : ℝ) ^ (N - h) * (1 / 25 : ℝ) ^ (N - h)) := by ring
      _ = _ := by rw [h4, mul_one]
  · rw [Nat.sub_self, mul_zero, pow_zero, mul_one]

theorem inv_top (h2 : |μ| ≤ CE * Cs) : Inv p g cD Cd Cs CE Cw μ N := by
  have h1 : (p.mm μ N).im = 0 := by rw [mm_top]; exact Complex.ofReal_im _
  have h2' : |(p.mm μ N).re| ≤ CE * Cs * 25 ^ (N - N) := by rw [mm_top, Nat.sub_self, pow_zero, mul_one]; exact h2
  have hf : ∀ l, N ≤ l → l < N → Loc p g cD l (ffn p μ l) (Cs + 375 * (CE * Cs) * Cd ^ 2) := fun l a b => absurd b (by omega)
  have h3 : p.WW μ N = fun q F => (μ : ℂ) * (FlP.zz p N q F - (p.x₀ : ℂ) ^ 2) := by funext q F; exact WW_top p μ q F
  have h4 := loc_smul (μ : ℂ) (Complex.ofReal_im _) (H.zzv le_rfl)
  rw [← h3] at h4
  exact ⟨⟨H.W_bd le_rfl hf h1 h2', h4.hol, h4.gauge, h4.conj, h4.trans, h4.real⟩, h1, hf⟩

/-- what holds at the step from the height `h+1` before the bound of the new coefficient is known. -/
theorem inv_pre {h : ℕ} (hh : h < N) (I : Inv p g cD Cd Cs CE Cw μ (h + 1)) (h2 : |(p.mm μ (h + 1)).re| ≤ CE * Cs * 25 ^ (N - (h + 1))) :
    Loc p g cD h (p.SS h (p.WW μ (h + 1))) Cs ∧ Loc p g cD h (ffn p μ h) (Cs + 375 * (CE * Cs) * Cd ^ 2) ∧ (p.mm μ h).im = 0 := by
  have hS := H.ste h hh _ I.W
  have hf := H.loc_ff hh hS I.im h2
  exact ⟨hS, hf, by rw [mm_lt p μ hh]; exact aX_real (H.cx hh.le hf)⟩

theorem inv_step {h : ℕ} (hh : h < N) (I : Inv p g cD Cd Cs CE Cw μ (h + 1)) (h2 : |(p.mm μ (h + 1)).re| ≤ CE * Cs * 25 ^ (N - (h + 1))) (h3 : |(p.mm μ h).re| ≤ CE * Cs * 25 ^ (N - h)) :
    Inv p g cD Cd Cs CE Cw μ h := by
  obtain ⟨hS, hf, him⟩ := H.inv_pre hh I h2
  have hff : ∀ l, h ≤ l → l < N → Loc p g cD l (ffn p μ l) (Cs + 375 * (CE * Cs) * Cd ^ 2) := fun l a b => by
    rcases Nat.eq_or_lt_of_le a with e | e
    · subst e; exact hf
    · exact I.ff l e b
  have G := loc_G (H.cx hh.le hf) H.hCd (H.dat h hh.le)
  have L := loc_add (loc_sub (loc_add (loc_down H.hg.le H.hg1 H.hcD.le hh (H.gs h hh) I.W) (loc_sub hS (loc_vac hh.le H.hx0 (H.hxl h) hS))) (loc_sub G (loc_vac hh.le H.hx0 (H.hxl h) G))) (loc_smul _ him (H.zzv hh.le))
  have e : p.WW μ h = fun q F => sm h (p.WW μ (h + 1)) q F + (p.SS h (p.WW μ (h + 1)) q F - p.SS h (p.WW μ (h + 1)) q p.vac) -
      (∑ x, p.kq h (ffn p μ h) q x * FlP.zz p h x F - ∑ x, p.kq h (ffn p μ h) q x * FlP.zz p h x p.vac) + p.mm μ h * (FlP.zz p h q F - (p.x₀ : ℂ) ^ 2) := by
    funext q F
    rw [WW_lt p μ hh, ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun x _ => by rw [zz_vac hh.le]; ring
  rw [← e] at L
  exact ⟨⟨H.W_bd hh.le hff him h3, L.hol, L.gauge, L.conj, L.trans, L.real⟩, him, hff⟩

/-- the set of counterterms for which the coefficients of the heights `≥ h` are bounded. -/
def SM (p : Par M N) (CE Cs : ℝ) (h : ℕ) : Set ℝ := {μ | ∀ i, h ≤ i → i ≤ N → |(p.mm μ i).re| ≤ CE * Cs * 25 ^ (N - i)}

theorem inv_all : ∀ n h : ℕ, h + n = N → ∀ μ ∈ SM p CE Cs h, Inv p g cD Cd Cs CE Cw μ h
  | 0, h, e, μ, hμ => by
    have e' : h = N := by omega
    subst e'
    refine H.inv_top ?_
    have := hμ h le_rfl le_rfl
    rwa [mm_top, Nat.sub_self, pow_zero, mul_one, Complex.ofReal_re] at this
  | n + 1, h, e, μ, hμ => H.inv_step (by omega) (inv_all n (h + 1) (by omega) μ fun i a b => hμ i (by omega) b) (hμ (h + 1) (by omega) (by omega)) (hμ h le_rfl (by omega))

theorem sm_sub {h : ℕ} : SM p CE Cs h ⊆ SM p CE Cs (h + 1) := fun μ hμ i a b => hμ i (by omega) b

/-- **continuity in the counterterm.** -/
theorem cont : ∀ n h : ℕ, h + n = N → ContinuousOn (fun μ => p.mm μ h) (SM p CE Cs (h + 1)) ∧ ∀ (F : FF M N) q, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → ContinuousOn (fun μ => p.WW μ h q F) (SM p CE Cs (h + 1))
  | 0, h, e => by
    have e' : h = N := by omega
    subst e'
    have h1 : ∀ S : Set ℝ, ContinuousOn (fun μ : ℝ => (μ : ℂ)) S := fun S => Complex.continuous_ofReal.continuousOn
    refine ⟨(h1 _).congr fun μ _ => mm_top p μ, fun F q _ _ => ((h1 _).mul continuousOn_const).congr fun μ _ => WW_top p μ q F⟩
  | n + 1, h, e => by
    have hh : h < N := by omega
    obtain ⟨c1, c2⟩ := cont n (h + 1) (by omega)
    set S := SM p CE Cs (h + 1) with hS
    have c1' : ContinuousOn (fun μ => p.mm μ (h + 1)) S := c1.mono H.sm_sub
    have hI : ∀ μ ∈ S, Inv p g cD Cd Cs CE Cw μ (h + 1) := H.inv_all n (h + 1) (by omega)
    have hpre := fun μ (hμ : μ ∈ S) => H.inv_pre hh (hI μ hμ) (hμ (h + 1) le_rfl hh)
    have cS : ∀ (F : FF M N) q, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → ContinuousOn (fun μ => p.SS h (p.WW μ (h + 1)) q F) S :=
      H.stc h hh S (fun μ => p.WW μ (h + 1)) (fun μ hμ => (hI μ hμ).W) fun F q hF hFb => (c2 F q hF hFb).mono H.sm_sub
    have cf : ∀ (F : FF M N) q, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → ContinuousOn (fun μ => ffn p μ h q F) S := fun F q hF hFb => (cS F q hF hFb).add (c1'.mul continuousOn_const)
    have hC : ∀ μ ∈ S, Cx p k gM g cD h (ffn p μ h) (Cs + 375 * (CE * Cs) * Cd ^ 2) := fun μ hμ => H.cx hh.le (hpre μ hμ).2.1
    have cm : ContinuousOn (fun μ => p.mm μ h) S := (aX_cont hC cf).congr fun μ _ => mm_lt p μ hh
    refine ⟨cm, fun F q hF hFb => ?_⟩
    have cW : ContinuousOn (fun μ => sm h (p.WW μ (h + 1)) q F) S := continuousOn_finsetSum _ fun t _ => (c2 F _ (critF_up (Nat.le_succ h) hh hF) (fbd_up (Nat.le_succ h) H.hcD.le hFb)).mono H.sm_sub
    exact (((cW.add ((cS F q hF hFb).sub (cS p.vac q (vac_crit p hh.le) (vac_fbd p H.hx0 (H.hxl h) _)))).sub
      (continuousOn_finsetSum _ fun x _ => (kq_cont hC cf q x).mul continuousOn_const)).add (cm.mul continuousOn_const)).congr fun μ _ => WW_lt p μ hh q F

/-- the recursion of the relevant coefficient. -/
theorem mm_rec {h : ℕ} (hh : h < N) (hμ : μ ∈ SM p CE Cs (h + 1)) : (p.mm μ h).re = (p.aX h (p.SS h (p.WW μ (h + 1)))).re + (p.mm μ (h + 1)).re * (125 * (dd N (h + 1) p.x₀ / dd N h p.x₀) ^ 2) := by
  have I := H.inv_all (N - (h + 1)) (h + 1) (by omega) μ hμ
  obtain ⟨hS, -, -⟩ := H.inv_pre hh I (hμ (h + 1) le_rfl hh)
  have e : p.aX h (ffn p μ h) = p.aX h (p.SS h (p.WW μ (h + 1))) + p.mm μ (h + 1) * p.aX h (sm h (FlP.zz p (h + 1))) := aX_lin (H.cx hh.le hS) (H.cx hh.le (H.yy hh)) I.im
  rw [mm_lt p μ hh, e, aX_zz (H.cx hh.le (H.yy hh)) hh H.hcD3, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **the choice of the counterterm.** -/
theorem choice (hM : 0 < CE * Cs) : ∃ μ : ℝ, |μ| ≤ CE * Cs ∧ p.mm μ 0 = 0 ∧ ∀ h, h ≤ N → Loc p g cD h (p.WW μ h) Cw ∧ ‖p.mm μ h‖ ≤ CE * Cs * 25 ^ (N - h) := by
  set a : ℕ → ℝ := fun j => if j < N then 5 * (dd N (N - j) p.x₀ / dd N (N - (j + 1)) p.x₀) ^ 2 else 4 with ha
  set m : ℕ → ℝ → ℝ := fun j x => (p.mm x (N - j)).re / 25 ^ j with hm
  have hset : ∀ j, j ≤ N → ∀ x, (∀ i ≤ j, |m i x| ≤ CE * Cs) → x ∈ SM p CE Cs (N - j) := fun j hj x hx i h1 h2 => by
    have h3 := hx (N - i) (by omega)
    have h4 : N - (N - i) = i := by omega
    rw [hm] at h3
    dsimp only at h3
    rw [h4, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 25 ^ (N - i)), div_le_iff₀ (by positivity)] at h3
    exact h3
  have hdN : ∀ j, 9 / 10 ≤ dd N j p.x₀ ∧ dd N j p.x₀ ≤ 1 := fun j => dd_bd H.hx0 (H.hxl j) (by have a1 := k.lam_le₂ H.hcD2; have a2 := mul_nonneg lamHi_pos.le H.hcD.le; linarith)
  have h4a : ∀ j, 4 ≤ a j := fun j => by
    show 4 ≤ if j < N then _ else _
    split_ifs with hj
    · have h1 := (hdN (N - j)).1
      have h2 := (hdN (N - (j + 1))).2
      have h3 := (hdN (N - (j + 1))).1
      have h4 : 9 / 10 ≤ dd N (N - j) p.x₀ / dd N (N - (j + 1)) p.x₀ := by rw [le_div_iff₀ (by linarith)]; nlinarith
      nlinarith
    · exact le_rfl
  have hm0 : ∀ x, m 0 x = x := fun x => by
    show (p.mm x (N - 0)).re / 25 ^ 0 = x
    rw [Nat.sub_zero, mm_top, pow_zero, div_one, Complex.ofReal_re]
  have hw : ∀ j, j < N → (∀ x, (∀ i ≤ j, |m i x| ≤ CE * Cs) → |m (j + 1) x - a j * m j x| ≤ CE * Cs) ∧ ContinuousOn (fun x => m (j + 1) x - a j * m j x) {x | ∀ i ≤ j, |m i x| ≤ CE * Cs} := fun j hj => by
    set h := N - (j + 1) with hh'
    have hh : h < N := by omega
    have e1 : N - j = h + 1 := by omega
    have e2 : N - h = j + 1 := by omega
    have haj : a j = 5 * (dd N (h + 1) p.x₀ / dd N h p.x₀) ^ 2 := by
      show (if j < N then _ else _) = _
      rw [if_pos hj, e1]
    constructor
    · intro x hx
      have hxS := hset j hj.le x hx
      rw [e1] at hxS
      have h1 := H.mm_rec hh hxS
      have h2 : m (j + 1) x - a j * m j x = (p.aX h (p.SS h (p.WW x (h + 1)))).re / 25 ^ (j + 1) := by
        show (p.mm x h).re / 25 ^ (j + 1) - a j * ((p.mm x (N - j)).re / 25 ^ j) = _
        rw [e1, h1, haj, pow_succ]; field_simp; ring
      rw [h2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 25 ^ (j + 1)), div_le_iff₀ (by positivity)]
      have I := H.inv_all (N - (h + 1)) (h + 1) (by omega) x hxS
      have h3 := H.ext h hh.le _ _ (H.inv_pre hh I (hxS (h + 1) le_rfl hh)).1
      rw [e2] at h3
      exact (Complex.abs_re_le_norm _).trans h3
    · have c1 := (H.cont (N - h) h (by omega)).1
      have c2 := ((H.cont (N - (h + 1)) (h + 1) (by omega)).1).mono H.sm_sub
      have hsub : {x | ∀ i ≤ j, |m i x| ≤ CE * Cs} ⊆ SM p CE Cs (h + 1) := fun x hx => by have := hset j hj.le x hx; rwa [e1] at this
      have c3 : ContinuousOn (fun x => (p.mm x h).re / 25 ^ (j + 1) - a j * ((p.mm x (h + 1)).re / 25 ^ j)) (SM p CE Cs (h + 1)) :=
        ((Complex.continuous_re.comp_continuousOn c1).div_const _).sub (((Complex.continuous_re.comp_continuousOn c2).div_const _).const_smul (a j))
      refine (c3.mono hsub).congr fun x _ => ?_
      show (p.mm x h).re / 25 ^ (j + 1) - a j * ((p.mm x (N - j)).re / 25 ^ j) = _
      rw [e1]
  obtain ⟨x, hx, hx0⟩ := shoot N (CE * Cs) (CE * Cs) a m (fun j x => m (j + 1) x - a j * m j x) H.M_nn le_rfl hM h4a hm0 (fun j x => by ring) hw
  have hS : ∀ h, h ≤ N → x ∈ SM p CE Cs h := fun h hh => by
    have := hset (N - h) (by omega) x fun i hi => hx i (by omega)
    rwa [show N - (N - h) = h by omega] at this
  have hI := fun h (hh : h ≤ N) => H.inv_all (N - h) h (by omega) x (hS h hh)
  refine ⟨x, ?_, ?_, fun h hh => ⟨(hI h hh).W, H.norm_of (hI h hh).im (hS h hh h le_rfl hh)⟩⟩
  · have := hS N le_rfl N le_rfl le_rfl
    rwa [mm_top, Nat.sub_self, pow_zero, mul_one, Complex.ofReal_re] at this
  · have h1 : (p.mm x (N - N)).re / 25 ^ N = 0 := hx0
    rw [Nat.sub_self, div_eq_zero_iff] at h1
    exact Complex.ext (h1.resolve_right (by positivity)) (hI 0 (Nat.zero_le _)).im

end Su

end

end FlP
end PaperLean

namespace PaperLean

noncomputable section

/-! ## Part 8: the statements -/

namespace FlP
open MiP (lu)

/-- `GaugeSol` for one kernel gives fine gauge functions. -/
theorem gs_of [LamR] {M N h : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cg cD : ℝ} (hgM : 0 < gM)
    (hG : ∃ Lam : (Si (side M h) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ),
      (∀ lam b, p.K.HH h (fun b => ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) b = ((Lam lam (b.1 + ev _ b.2) - Lam lam b.1 : ℝ) : ℂ)) ∧
      (∀ lam y, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), Lam lam x = 125 ^ (N - h) * lam y) ∧
      (2 * k.M₁ ∣ M → ∀ (x₀ c : ℝ), 0 ≤ x₀ → 0 ≤ c → c ≤ cg → x₀ * 5 ^ (N - h) ≤ c → ∀ (lam : Si (side M h) → ℝ) (F F' : FF M N),
        Crit p.K h x₀ F (F.dat h x₀) (F.dat' h x₀) (Qb N h F.α) → Crit p.K h x₀ F' (F'.dat h x₀) (F'.dat' h x₀) (Qb N h F'.α) → FBd N h (SysPt _) (fun _ => F) c → FBd N h (SysPt _) (fun _ => F') c →
        (∀ y, F'.dat h x₀ y = Complex.exp (-Complex.I * lam y) * F.dat h x₀ y ∧ F'.dat' h x₀ y = Complex.exp (Complex.I * lam y) * F.dat' h x₀ y) →
        (∀ b, Qb N h F'.α b = Qb N h F.α b + ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) →
          (∀ x, F'.ψ x = Complex.exp (-Complex.I * Lam lam x) * F.ψ x) ∧ (∀ x, F'.ψ' x = Complex.exp (Complex.I * Lam lam x) * F.ψ' x) ∧
          ∀ b, F'.α b = F.α b + (Lam lam (b.1 + ev _ b.2) - Lam lam b.1 : ℝ)))
    (hd : 2 * k.M₁ ∣ M) (hx0 : 0 ≤ p.x₀) (hcD : 0 ≤ cD) (hcg : cD ≤ cg) (hx : p.x₀ * 5 ^ (N - h) ≤ cD) : GS p h cD := by
  intro F F' lam hF hF' hFb hFb' hd' ha
  obtain ⟨Lam, -, -, h3⟩ := hG
  obtain ⟨g1, g2, g3⟩ := h3 hd p.x₀ cD hx0 hcD hcg hx lam F F' hF hF' hFb hFb' hd' ha
  refine ⟨Lam lam, ?_⟩
  set l : Sc M N := fun x => (Lam lam x : ℂ) with hl
  refine FF.ext (funext fun x => g1 x) (funext fun x => ?_) (funext fun b => ?_)
  · rw [g2]; exact (ElP.gsc_neg l F.ψ' x).symm
  · rw [g3]; show _ = F.α b + (l (b.1 + ev _ b.2) - l b.1); rw [hl]; push_cast; rfl
end FlP

open FlP in
/-- **the sum over all cubes.** -/
theorem flowSum [LamR] : FlowSum := by
  intro δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho g cD hg hggM hcD hcD2 M N h _ hh p P₀ μ₀ hp hS F hF hFb
  obtain ⟨B, hS⟩ := hS
  have f1' : MinF1 p.δ p.Mc gM k := by rw [hp.hδ, hp.hMc]; exact f1
  obtain ⟨C, hC, hY⟩ := TyR.lc3_dat hδ hMc hgM hgM1 k
  have L := (TyR.Lc3.of_loc hh.le hS).add (hY M N h hh p hp.hδ hp.hMc hp.x_nonneg (hp.x_le.trans hcD2) g cD hg hggM hcD hcD2 (p.mm μ₀ (h + 1)))
  have hCm : 0 < k.Cm := zero_lt_one.trans_le k.Cm_le
  have hsum : ∀ x, ∑ q, p.kq h (ffn p μ₀ h) q x = p.aX h (ffn p μ₀ h) :=
    TyR.kq_rule (f := ffn p μ₀ h) hgM f1' hp.hc₀ hp.div hh.le hp.x_nonneg (hp.x_le.trans hcD2) L (div_pos hcD hCm) ((div_le_self hcD.le k.Cm_le).trans hcD2) (le_of_eq (by field_simp))
  have e1 : ∑ q, sm h (p.WW μ₀ (h + 1)) q F = ∑ q, p.WW μ₀ (h + 1) q F := (EnG.sum_blocks (n := side M h) fun q => p.WW μ₀ (h + 1) q F).symm
  have e2 : ∑ q, ∑ x, p.kq h (ffn p μ₀ h) q x * (zz p h x F - (p.x₀ : ℂ) ^ 2) = ∑ q, p.mm μ₀ h * (zz p h q F - (p.x₀ : ℂ) ^ 2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hsum, mm_lt p μ₀ hh]
  rw [Finset.sum_congr rfl fun q _ => WW_lt p μ₀ hh q F, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2]
  ring

open FlP in
/-- **the choice of the counterterm and the interactions of all heights.** -/
theorem flowHF [LamR] : FlowHF := by
  intro δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨g, hg, hg64, hstep⟩ := stepOne osgood δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨cs, hcs, hcs2, hstep⟩ := hstep g hg le_rfl
  obtain ⟨cg, hcg, hcg2, hGS⟩ := gaugeSol δ Mc gM k hδ hMc hgM hgM1 f1
  obtain ⟨Cd, hCd, hdat⟩ := CoP.dat_bd (δ := δ) (Mc := Mc) (gM := gM) hδ hMc hgM hgM1 k
  have hggM : g ≤ gM := by linarith
  set cD : ℝ := min cs (min cg (1 / 2)) with hcDdef
  have hcD : 0 < cD := lt_min hcs (lt_min hcg (by norm_num))
  have u1 : cD ≤ cs := min_le_left _ _
  have u2 : cD ≤ cg := (min_le_right _ _).trans (min_le_left _ _)
  have u3 : cD ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have u4 : cD ≤ k.c₂ := u1.trans hcs2
  obtain ⟨ε, Pm, Cs, hε, hPm, hCs, hst⟩ := hstep cD hcD u1
  obtain ⟨CE, hCE, hE⟩ := extract δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho g cD hg hggM hcD u4
  obtain ⟨CI, hCI, hI⟩ := irrDecay δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho g cD hg hggM hcD u4
  have hCE0 : 0 < CE := by linarith
  have hCs0 : 0 < Cs := by linarith
  have hCI0 : 0 < CI := by linarith
  have hCD0 : 0 < Cd * cD := mul_pos (by linarith) hcD
  set Cw : ℝ := 1 + CE * Cs + (CE * Cs * (2 * (Cd * cD) ^ 2) + 5 * CI * (Cs + 375 * (CE * Cs) * (Cd * cD) ^ 2)) with hCw
  have hM : 0 < CE * Cs := by positivity
  have hw0 : 0 < CE * Cs * (2 * (Cd * cD) ^ 2) + 5 * CI * (Cs + 375 * (CE * Cs) * (Cd * cD) ^ 2) := by positivity
  have hCw1 : 1 ≤ Cw := by rw [hCw]; linarith
  have hCwM : CE * Cs ≤ Cw := by rw [hCw]; linarith
  refine ⟨g, cD, Cw, ε / (1 + Cw), Pm, hg, hg64, hcD, u4, hCw1, by positivity, hPm, fun M N _ p P₀ hp => ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨0, by rw [abs_zero]; linarith, by rw [mm_top]; exact Complex.ofReal_zero, fun h hh => ?_⟩
    have h0 : h = 0 := by omega
    subst h0
    have e : p.WW 0 0 = fun _ _ => 0 := by funext q F; rw [WW_top, Complex.ofReal_zero, zero_mul]
    exact ⟨by rw [e]; exact loc_zero (by linarith), by rw [mm_top, Complex.ofReal_zero, norm_zero]; positivity⟩
  · obtain ⟨hp0, -, -⟩ := hp 0 hN
    have hδ' := hp0.hδ
    have hMc' := hp0.hMc
    have hx : p.x₀ * 5 ^ N ≤ cD := hp0.x_le
    have hxl : ∀ l, p.x₀ * 5 ^ (N - l) ≤ cD := fun l => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (Nat.sub_le N l)) hp0.x_nonneg).trans hx
    -- the smallness of a step with the bound `Cw`
    have hsm : ∀ h, h < N → (P₀ h ^ 3 + Cw * P₀ h) * p.ek h ≤ ε := fun h hh => by
      obtain ⟨a1, a2, a3⟩ := hp h hh
      have hP1 : 1 ≤ P₀ h := hPm.trans a2
      have hek : 0 < p.ek h := mul_pos a1.e_pos (by positivity)
      have h1 : P₀ h ≤ P₀ h ^ 3 := le_self_pow₀ hP1 (by norm_num)
      have h2 : P₀ h ^ 3 * p.ek h * (1 + Cw) ≤ ε := (le_div_iff₀ (by linarith)).1 a3
      calc (P₀ h ^ 3 + Cw * P₀ h) * p.ek h ≤ (P₀ h ^ 3 + Cw * P₀ h ^ 3) * p.ek h := by gcongr
        _ = P₀ h ^ 3 * p.ek h * (1 + Cw) := by ring
        _ ≤ ε := h2
    have S : Su p k gM g cD (Cd * cD) Cs CE CI Cw :=
      { f1 := by rw [hδ', hMc']; exact f1
        ho := by rw [hδ', hMc']; exact ho
        hg := hg
        hgM := hggM
        hgM1 := hgM1
        hcD := hcD
        hcD2 := u4
        hcD3 := u3
        hc₀ := hp0.hc₀
        hd := hp0.div
        hx0 := hp0.x_nonneg
        hx := hx
        hCd := hCD0
        hCs := hCs0.le
        hCE := hCE0.le
        hCI := hCI0.le
        hCw := by rw [hCw]; linarith
        gs := fun h hh => by
          have hG := hGS M N h hh.le
          rw [← hδ', ← hMc'] at hG
          exact gs_of hgM (hG p.K) hp0.div hp0.x_nonneg hcD.le u2 (hxl h)
        dat := fun l hl s hs F hF hFb x => by
          have hD := hdat M N l hl
          rw [← hδ', ← hMc'] at hD
          obtain ⟨a1, a2, -⟩ := hD p.K p.x₀ hp0.x_nonneg ((hxl l).trans u4) s (CoP.sys_mono hs hggM) F cD hcD.le (u4.trans k.c₂_le) hF hFb l le_rfl hl x 0
          exact ⟨a1, a2⟩
        ste := fun h hh W hW => by
          obtain ⟨a1, a2, a3⟩ := hp h hh
          exact (hst M N h hh p (P₀ h) a1 a2).1 W Cw (by linarith) (hsm h hh) hW
        stc := fun h hh S' W hW hWc => by
          obtain ⟨a1, a2, a3⟩ := hp h hh
          exact (hst M N h hh p (P₀ h) a1 a2).2 S' W Cw (by linarith) (hsm h hh) hW hWc
        ext := fun l hl f B hf => (hE M N l hl p hδ' hMc' hp0.hc₀ hp0.div hp0.x_nonneg (hxl l) f B hf).1
        irr := fun h l hhl hl f B hf => hI M N l h hhl hl p hδ' hMc' hp0.hc₀ hp0.div hp0.x_nonneg (hxl h) f B hf }
    obtain ⟨μ, b1, b2, b3⟩ := S.choice hM
    exact ⟨μ, b1.trans hCwM, b2, fun h hh => ⟨(b3 h hh).1, (b3 h hh).2.trans (mul_le_mul_of_nonneg_right hCwM (by positivity))⟩⟩

end

end PaperLean

#print axioms PaperLean.flowSum
#print axioms PaperLean.flowHF
