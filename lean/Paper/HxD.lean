import HxC

/-! # HExOf, part D: the formulas (R), (T), (L), (K), (H) on one torus -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

/-- the inverses of the two operators at one height: `Y y` solves `(-Δ + a Q'*Q') Y = 1` on the cube `y`; `G` inverts `-Δ + Q*Q`. -/
structure Sol (M N h : ℕ) [NeZero M] where
  Y : Si (side M h) → Si (side M N) → ℝ
  hY : ∀ y x, opF h (Y y) x = if prj N h x = y then 1 else 0
  G : (Bo (side M N) → ℝ) → Bo (side M N) → ℝ
  lnG : Ln G
  hG : ∀ u, opB h (G u) = u

section Alg
variable {M N : ℕ} [NeZero M] {h : ℕ}

theorem sol_ex (q : QbF) (hh : h < N) {c₀ : ℝ} (hc : 0 < c₀) (C : CoAt c₀ M N h) : Nonempty (Sol M N h) := by
  obtain ⟨G1, _, g2⟩ := solv (lnF (M := M) (N := N) (h := h)) (opF_inj hh)
  obtain ⟨G, k1, k2⟩ := solv (lnB (M := M) (N := N) (h := h) q hh.le) (opB_inj q hh hc C)
  exact ⟨⟨fun y => G1 fun x => if prj N h x = y then 1 else 0, fun y x => by rw [g2], G, k1, k2⟩⟩

/-- the scalar product of the fine functions. -/
def ip (N h : ℕ) {ι : Type} [Fintype ι] (f g : ι → ℝ) : ℝ := wt N h * ∑ x, f x * g x
theorem ip_comm {ι : Type} [Fintype ι] (f g : ι → ℝ) : ip N h f g = ip N h g f := by unfold ip; congr 1; exact sum_congr rfl fun x _ => mul_comm _ _
theorem ip_self {ι : Type} [Fintype ι] (f : ι → ℝ) : ip N h f f = nS N h f := by unfold ip nS; simp only [sq]
theorem ip_sum {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ℝ) (F : κ → ι → ℝ) (g : ι → ℝ) : ip N h (fun x => ∑ k, a k * F k x) g = ∑ k, a k * ip N h (F k) g := by
  unfold ip
  simp only [sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, mul_sum univ _ (a k)]; congr 1; exact sum_congr rfl fun x _ => mul_assoc _ _ _
theorem ip_sum' {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ℝ) (F : κ → ι → ℝ) (g : ι → ℝ) : ip N h g (fun x => ∑ k, a k * F k x) = ∑ k, a k * ip N h g (F k) := by
  rw [ip_comm, ip_sum]; exact sum_congr rfl fun k _ => by rw [ip_comm]
theorem ip_add {ι : Type} [Fintype ι] (f f' g : ι → ℝ) : ip N h (fun x => f x + f' x) g = ip N h f g + ip N h f' g := by
  unfold ip; rw [← mul_add, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun x _ => add_mul _ _ _
theorem ip_sub {ι : Type} [Fintype ι] (f f' g : ι → ℝ) : ip N h (fun x => f x - f' x) g = ip N h f g - ip N h f' g := by
  unfold ip; rw [← mul_sub, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun x _ => sub_mul _ _ _
/-- Cauchy-Schwarz. -/
theorem ip_cs {ι : Type} [Fintype ι] (f g : ι → ℝ) : ip N h f g ^ 2 ≤ nS N h f * nS N h g := by
  unfold ip nS
  have := sum_mul_sq_le_sq_mul_sq univ f g
  have hw := (wt_pos N h).le
  calc _ = wt N h ^ 2 * (∑ x, f x * g x) ^ 2 := by ring
    _ ≤ wt N h ^ 2 * ((∑ x, f x ^ 2) * ∑ x, g x ^ 2) := by gcongr
    _ = _ := by ring

theorem div_ip (A : Bo (side M N) → ℝ) (f : Si (side M N) → ℝ) : ip N h (divr h A) f = ip N h A (gr1 h f) := by unfold ip; rw [adj]
theorem fB_symm (A β : Bo (side M N) → ℝ) : fB h A β = fB h β A := by
  unfold fB
  congr 1
  · congr 1; exact sum_congr rfl fun x _ => sum_congr rfl fun ν _ => mul_comm _ _
  · exact sum_congr rfl fun x _ => mul_comm _ _

namespace Sol
variable (S : Sol M N h)

/-- `Y ω`. -/
def Yo (om : Si (side M h) → ℝ) (x : Si (side M N)) : ℝ := ∑ y, om y * S.Y y x
theorem opF_Yo (om : Si (side M h) → ℝ) (x : Si (side M N)) : opF h (S.Yo om) x = om (prj N h x) := by
  have h1 := lnF (M := M) (N := N) (h := h) |>.sum univ om S.Y
  have h2 := congrFun h1 x
  have h3 : opF h (S.Yo om) x = ∑ y, om y * opF h (S.Y y) x := h2
  rw [h3]; simp [S.hY]

/-- a function that agrees after `opF` is the same. -/
theorem F_ext (hh : h < N) {f g : Si (side M N) → ℝ} (H : ∀ x, opF h f x = opF h g x) : f = g := by
  have := opF_inj hh (fun x => f x - g x) fun x => by rw [lnF.sub]; simp [H]
  funext x; linarith [this x]
theorem B_ext (q : QbF) (hh : h < N) {c₀ : ℝ} (hc : 0 < c₀) (C : CoAt c₀ M N h) {f g : Bo (side M N) → ℝ} (H : ∀ x, opB h f x = opB h g x) : f = g := by
  have := opB_inj q hh hc C (fun x => f x - g x) fun x => by rw [(lnB q hh.le).sub]; simp [H]
  funext x; linarith [this x]

/-- `⟨Yω, Δλ⟩ = 0` if the block means of `λ` are 0. -/
theorem Y_lap (hh : h ≤ N) (om : Si (side M h) → ℝ) {lam : Si (side M N) → ℝ} (hl : mnS h lam = 0) : ip N h (S.Yo om) (lapS h lam) = 0 := by
  have h1 : lapS h lam = opF h lam := funext fun x => by unfold opF; rw [hl]; simp
  unfold ip
  rw [h1, ← opF_symm]
  simp only [opF_Yo]
  rw [mn_adj, hl]; simp

/-- the block means of a function by `Y`. -/
theorem mn_eq (f : Si (side M N) → ℝ) (y : Si (side M h)) : mnS h f y = ip N h (S.Y y) (opF h f) := by
  unfold ip
  rw [← opF_symm]
  simp only [S.hY]
  have := mn_adj (N := N) (h := h) f (Pi.single y 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at this
  rw [← this]; congr 1; exact sum_congr rfl fun x _ => by split_ifs <;> simp

/-- `N = Y*Y`. -/
def mN (y y' : Si (side M h)) : ℝ := ip N h (S.Y y) (S.Y y')
theorem mN_symm (y y') : S.mN y y' = S.mN y' y := ip_comm _ _
theorem mN_app (om : Si (side M h) → ℝ) (y : Si (side M h)) : ∑ y', S.mN y y' * om y' = ip N h (S.Y y) (S.Yo om) := by
  have := ip_sum' (N := N) (h := h) om S.Y (S.Y y)
  unfold Yo; rw [this]; exact sum_congr rfl fun y' _ => mul_comm _ _
theorem mN_q (om : Si (side M h) → ℝ) : ∑ y, om y * ∑ y', S.mN y y' * om y' = nS N h (S.Yo om) := by
  simp only [mN_app]
  rw [← ip_self, ← ip_sum]; rfl

theorem mN_inj (hh : h < N) (om : Si (side M h) → ℝ) (H : ∀ y, ∑ y', S.mN y y' * om y' = 0) : ∀ y, om y = 0 := by
  have h1 := S.mN_q om
  simp only [H, mul_zero, sum_const_zero] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left (wt_pos N h).ne'
  have h3 : ∀ x, S.Yo om x = 0 := fun x => pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (S.Yo om x)).1 h2 x (mem_univ x))
  have h4 : S.Yo om = fun _ => 0 := funext h3
  have h5 : (fun x => om (prj N h x)) = fun _ => 0 := funext fun x => by rw [← S.opF_Yo om x, h4, lnF.zero]
  have h6 := mn_pb (N := N) hh.le om
  rw [h5, lnMn.zero] at h6
  exact fun y => (congrFun h6 y).symm

theorem lnN : Ln fun (om : Si (side M h) → ℝ) y => ∑ y', S.mN y y' * om y' :=
  ⟨fun f g => funext fun y => by simp only [mul_add, sum_add_distrib], fun c f => funext fun y => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring⟩

/-- **(R)**: `g = Δλ + Yα` with `Q'λ = 0`. -/
theorem split (hh : h < N) (g : Si (side M N) → ℝ) : ∃ (al : Si (side M h) → ℝ) (lam : Si (side M N) → ℝ), mnS h lam = 0 ∧ (∀ x, g x = lapS h lam x + S.Yo al x) := by
  obtain ⟨Ni, _, n2⟩ := solv S.lnN (S.mN_inj hh)
  obtain ⟨Fi, _, f2⟩ := solv (lnF (M := M) (N := N) (h := h)) (opF_inj hh)
  set al := Ni fun y => ip N h (S.Y y) g with hal
  have h1 : ∀ y, ip N h (S.Y y) (S.Yo al) = ip N h (S.Y y) g := fun y => by rw [← mN_app]; exact congrFun (n2 _) y
  set lam := Fi fun x => g x - S.Yo al x with hlam
  have h2 : opF h lam = fun x => g x - S.Yo al x := f2 _
  have h3 : mnS h lam = 0 := funext fun y => by
    rw [S.mn_eq, h2, ip_comm, ip_sub, ip_comm, ip_comm (S.Yo al), h1, sub_self]; rfl
  refine ⟨al, lam, h3, fun x => ?_⟩
  have h4 := congrFun h2 x
  unfold opF at h4; rw [h3] at h4
  simp only [Pi.zero_apply, mul_zero, add_zero] at h4
  rw [h4]; ring

/-! ## (T) -/

/-- `G d Y`. -/
def A0 (y : Si (side M h)) : Bo (side M N) → ℝ := S.G (gr1 h (S.Y y))
def mT (y y' : Si (side M h)) : ℝ := S.mN y y' - ip N h (S.Y y) (divr h (S.A0 y'))

theorem G_fB (q : QbF) (hh : h ≤ N) (u β : Bo (side M N) → ℝ) : fB h (S.G u) β = ip N h u β := by
  rw [← opB_wk q hh, S.hG]; rfl
theorem Ydiv (y : Si (side M h)) (A : Bo (side M N) → ℝ) : ip N h (S.Y y) (divr h A) = ip N h (gr1 h (S.Y y)) A := by rw [ip_comm, div_ip, ip_comm]
theorem Yodiv (om : Si (side M h) → ℝ) (A : Bo (side M N) → ℝ) : ip N h (S.Yo om) (divr h A) = ip N h (gr1 h (S.Yo om)) A := by rw [ip_comm, div_ip, ip_comm]
theorem mT_symm (q : QbF) (hh : h ≤ N) (y y') : S.mT y y' = S.mT y' y := by
  unfold mT; rw [S.mN_symm]; congr 1
  unfold A0
  rw [Ydiv, Ydiv, ← S.G_fB q hh, ← S.G_fB q hh, fB_symm]

/-- `G d Y ω`. -/
theorem A0_sum (om : Si (side M h) → ℝ) : S.G (gr1 h (S.Yo om)) = fun b => ∑ y, om y * S.A0 y b := by
  have h1 : gr1 h (S.Yo om) = fun b => ∑ y, om y * gr1 h (S.Y y) b := lnGr.sum univ om S.Y
  rw [h1]; exact S.lnG.sum univ om _

theorem mT_app (om : Si (side M h) → ℝ) (y : Si (side M h)) : ∑ y', S.mT y y' * om y' = ip N h (S.Y y) (S.Yo om) - ip N h (S.Y y) (divr h (S.G (gr1 h (S.Yo om)))) := by
  have h1 : divr h (fun b => ∑ y, om y * S.A0 y b) = fun x => ∑ y, om y * divr h (S.A0 y) x := lnDiv.sum univ om _
  rw [A0_sum, h1, ip_sum', ← mN_app, ← sum_sub_distrib]
  exact sum_congr rfl fun y' _ => by unfold mT; ring
theorem mT_q (om : Si (side M h) → ℝ) : ∑ y, om y * ∑ y', S.mT y y' * om y' = nS N h (S.Yo om) - ip N h (S.Yo om) (divr h (S.G (gr1 h (S.Yo om)))) := by
  simp only [mT_app, mul_sub, sum_sub_distrib]
  rw [← ip_self, ← ip_sum, ← ip_sum]; rfl

/-- **`T ≥ c₁ N`**, the floor from the coercivity: `s² - s⁴/t² ≥ c₁ s²`. -/
theorem mT_floor (q : QbF) (hh : h < N) {c₀ : ℝ} (hc : 0 < c₀) (C : CoAt c₀ M N h) (hQ : ∀ A : Bo (side M N) → ℝ, ∑ e : Bo (side M h), Qr h A e ^ 2 ≤ 2 * nS N h A) (om : Si (side M h) → ℝ) :
    1 / (2 * c₀ + 1) * nS N h (S.Yo om) ≤ ∑ y, om y * ∑ y', S.mT y y' * om y' := by
  rw [mT_q]
  set f := S.Yo om with hf
  set A := S.G (gr1 h f) with hA
  set s := ip N h f (divr h A) with hs
  have a1 : fB h A A = s := (S.G_fB q hh.le (gr1 h f) A).trans (S.Yodiv om A).symm
  obtain ⟨al, lam, l1, l2⟩ := S.split hh (divr h A)
  have l3 : ip N h (S.Yo al) (lapS h lam) = 0 := S.Y_lap hh.le al l1
  have l2' : divr h A = fun x => lapS h lam x + S.Yo al x := funext l2
  have b1 : nS N h (divr h A) = nS N h (lapS h lam) + nS N h (S.Yo al) := by
    rw [← ip_self, l2', ip_add, ip_comm, ip_comm (S.Yo al), ip_add, ip_add, l3, ip_comm (lapS h lam) (S.Yo al), l3, ip_self, ip_self]; ring
  have b2 : s = ip N h f (S.Yo al) := by
    rw [hs, l2', ip_comm, ip_add, ip_comm, hf, S.Y_lap hh.le om l1, zero_add, ip_comm]
  have b3 : s ^ 2 ≤ nS N h f * nS N h (S.Yo al) := by rw [b2]; exact ip_cs _ _
  have c1 := C A lam l1 fun la hla => by
    have : ip N h (S.Yo al) (lapS h la) = 0 := S.Y_lap hh.le al hla
    have h2 := (mul_eq_zero.1 this).resolve_left (wt_pos N h).ne'
    rw [← h2]; exact sum_congr rfl fun x _ => by rw [l2 x]; ring
  have c2 := fB_self (h := h) A
  have c3 : fB h A A = nS N h (curr h A) + nS N h (divr h A) + ∑ e : Bo (side M h), Qr h A e ^ 2 := by
    rw [fB_id]; unfold nS; simp only [sq]
  have c4 := hQ A
  have d1 : 0 ≤ ∑ ν, nS N h (DnB h ν A) := sum_nonneg fun ν _ => nS0 _
  have d2 := nS0 (N := N) (h := h) A
  have d3 := nS0 (N := N) (h := h) f
  have d4 := nS0 (N := N) (h := h) (S.Yo al)
  have d5 : 0 ≤ ∑ e : Bo (side M h), Qr h A e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  -- s ≤ 2 c₀ (s - ‖g‖²)
  have e1 : s ≤ 2 * c₀ * (s - nS N h (S.Yo al)) := by
    have : nS N h (curr h A) + nS N h (lapS h lam) + ∑ e : Bo (side M h), Qr h A e ^ 2 = s - nS N h (S.Yo al) := by rw [← a1, c3, b1]; ring
    rw [this] at c1
    nlinarith
  have e0 : 0 ≤ s := by rw [← a1, c2]; linarith
  set t := nS N h f
  set g := nS N h (S.Yo al)
  have hp : 0 < 2 * c₀ + 1 := by linarith
  rw [one_div, inv_mul_le_iff₀ hp]
  rcases e0.eq_or_lt with h0 | h0
  · rw [← h0]; nlinarith
  · -- (2c₀+1) g ≤ 2 c₀ s, s² ≤ t g
    have e2 : (2 * c₀ + 1) * s ≤ 2 * c₀ * t := by
      have : 2 * c₀ * g ≤ (2 * c₀ - 1) * s := by linarith
      have h3 : (2 * c₀ + 1) * s * s ≤ 2 * c₀ * t * s := by
        have h4 : (2 * c₀ + 1) * g ≤ 2 * c₀ * s := by
          have : g ≤ s := by nlinarith
          nlinarith
        calc _ = (2 * c₀ + 1) * s ^ 2 := by ring
          _ ≤ (2 * c₀ + 1) * (t * g) := by gcongr
          _ = t * ((2 * c₀ + 1) * g) := by ring
          _ ≤ t * (2 * c₀ * s) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 h0
    nlinarith

theorem mT_ceil (q : QbF) (hh : h ≤ N) (om : Si (side M h) → ℝ) : ∑ y, om y * ∑ y', S.mT y y' * om y' ≤ nS N h (S.Yo om) := by
  rw [mT_q]
  have : ip N h (S.Yo om) (divr h (S.G (gr1 h (S.Yo om)))) = fB h (S.G (gr1 h (S.Yo om))) (S.G (gr1 h (S.Yo om))) := by rw [S.G_fB q hh, Yodiv]
  rw [this, fB_self]
  have d1 : 0 ≤ ∑ ν, nS N h (DnB h ν (S.G (gr1 h (S.Yo om)))) := sum_nonneg fun ν _ => nS0 _
  have d5 : 0 ≤ ∑ e : Bo (side M h), Qr h (S.G (gr1 h (S.Yo om))) e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

end Sol

end Alg

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.sol_ex
#print axioms PaperLean.LitG.Sol.mT_floor
#print axioms PaperLean.LitG.Sol.mT_ceil
