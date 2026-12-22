import HxD

/-! # HExOf, part E: the solution for a source `J`, the matrix `K`, the minimisers -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

/-- a matrix with a floor is invertible. -/
theorem unit_floor {L : Type} [Fintype L] [DecidableEq L] (B : Matrix L L ℝ) {c : ℝ} (hc : 0 < c) (h : ∀ y : L → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) : IsUnit B.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h1 := h (x - y)
  have h2 : B *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hxy
  rw [h2, dotProduct_zero] at h1
  have h3 : (x - y) ⬝ᵥ (x - y) = 0 := le_antisymm (by nlinarith) (by simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((x - y) i))
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)

theorem inv_app {L : Type} [Fintype L] [DecidableEq L] (B : Matrix L L ℝ) (h : IsUnit B.det) (v : L → ℝ) (i : L) : ∑ j, B i j * ∑ k, B⁻¹ j k * v k = v i := by
  have h1 : B *ᵥ (B⁻¹ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
  exact congrFun h1 i

section Alg
variable {M N : ℕ} [NeZero M] {h : ℕ}

/-- the average of a gradient. -/
theorem Qr_gr (hh : h ≤ N) {lam : Si (side M N) → ℝ} (hl : mnS h lam = 0) : Qr h (gr1 h lam) = 0 := funext fun e => by
  have h0 : AlP.Mn N h (fun x => (lam x : ℂ)) = 0 := funext fun y => by
    rw [AlP.Mn_eq _ h hh]
    have := congrFun hl y
    unfold mnS at this
    have h2 : (((1 / 125 : ℝ) ^ (N - h) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), lam x : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := congrArg _ this
    push_cast at h2; simpa using h2
  have h1 : (fun b => ((gr1 h lam b : ℝ) : ℂ)) = ((5 : ℂ) ^ (N - h)) • AlP.gr fun x => (lam x : ℂ) := funext fun b => by
    simp only [Pi.smul_apply, smul_eq_mul, AlP.gr, gr1, Dn]; push_cast; ring
  unfold Qr
  rw [h1, ← AlP.QbL_apply hh, map_smul, AlP.QbL_apply hh, AlP.Qb_gr _ h hh, h0]
  simp [AlP.gr]

namespace Sol
variable (S : Sol M N h)

def Tm : Matrix (Si (side M h)) (Si (side M h)) ℝ := Matrix.of S.mT
/-- the multiplier of the gauge condition for the source `J`. -/
def omJ (J : Bo (side M h) → ℝ) (y : Si (side M h)) : ℝ := ∑ y', S.Tm⁻¹ y y' * ip N h (S.Y y') (divr h (S.G (Qs h J)))
/-- the solution for the source `J`. -/
def AJ (J : Bo (side M h) → ℝ) : Bo (side M N) → ℝ := S.G fun b => Qs h J b + gr1 h (S.Yo (S.omJ J)) b

theorem lnYo : Ln S.Yo := ⟨fun f g => funext fun x => by unfold Yo; simp only [add_mul, sum_add_distrib], fun c f => funext fun x => by unfold Yo; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring⟩
theorem ipLin {ι : Type} [Fintype ι] (u : ι → ℝ) (c : ℝ) (f g : ι → ℝ) : ip N h u (fun x => f x + g x) = ip N h u f + ip N h u g ∧ ip N h u (fun x => c * f x) = c * ip N h u f := by
  constructor
  · rw [ip_comm, ip_add, ip_comm, ip_comm g]
  · unfold ip; rw [mul_left_comm, mul_sum univ _ c]; congr 1; exact sum_congr rfl fun x _ => by ring
theorem lnOm : Ln S.omJ :=
  ⟨fun f g => funext fun y => by
    unfold omJ; rw [lnQs.add, S.lnG.add, lnDiv.add]; simp only [(ipLin (N := N) (h := h) _ 0 _ _).1, mul_add, sum_add_distrib],
   fun c f => funext fun y => by
    unfold omJ; rw [lnQs.mul, S.lnG.mul, lnDiv.mul]; simp only [(ipLin (N := N) (h := h) _ c _ (fun _ => 0)).2]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring⟩
theorem lnAJ : Ln S.AJ :=
  ⟨fun f g => by
    unfold AJ; rw [lnQs.add, S.lnOm.add, S.lnYo.add, lnGr.add, ← S.lnG.add]; congr 1; funext b; ring,
   fun c f => by
    unfold AJ; rw [lnQs.mul, S.lnOm.mul, S.lnYo.mul, lnGr.mul, ← S.lnG.mul]; congr 1; funext b; ring⟩

theorem p1 (J : Bo (side M h) → ℝ) : opB h (S.AJ J) = fun b => Qs h J b + gr1 h (S.Yo (S.omJ J)) b := S.hG _

theorem AJ_eq (J : Bo (side M h) → ℝ) : S.AJ J = fun b => S.G (Qs h J) b + ∑ y, S.omJ J y * S.A0 y b := by
  unfold AJ; rw [S.lnG.add, S.A0_sum]

theorem Tm_om (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) (y : Si (side M h)) : ∑ y', S.mT y y' * S.omJ J y' = ip N h (S.Y y) (divr h (S.G (Qs h J))) :=
  inv_app S.Tm hT (fun y' => ip N h (S.Y y') (divr h (S.G (Qs h J)))) y

/-- `Y*d*A = N ω`. -/
theorem Y_AJ (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) (y : Si (side M h)) : ip N h (S.Y y) (divr h (S.AJ J)) = ∑ y', S.mN y y' * S.omJ J y' := by
  have h1 : divr h (S.AJ J) = fun x => divr h (S.G (Qs h J)) x + divr h (S.G (gr1 h (S.Yo (S.omJ J)))) x := by
    unfold AJ; rw [S.lnG.add, lnDiv.add]
  rw [h1, (ipLin (N := N) (h := h) _ 0 _ _).1, ← S.Tm_om hT, mT_app, mN_app]; ring

theorem Y_lap1 (hh : h ≤ N) {lam : Si (side M N) → ℝ} (hl : mnS h lam = 0) (y : Si (side M h)) : ip N h (S.Y y) (lapS h lam) = 0 := by
  have h1 := S.Y_lap hh (Pi.single y 1) hl
  have h2 : S.Yo (Pi.single y 1) = S.Y y := funext fun x => by unfold Yo; simp [Pi.single_apply]
  rwa [h2] at h1

/-- `d*A = Δλ + Yω`. -/
theorem div_AJ (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) : ∃ lam : Si (side M N) → ℝ, mnS h lam = 0 ∧ divr h (S.AJ J) = fun x => lapS h lam x + S.Yo (S.omJ J) x := by
  obtain ⟨al, lam, l1, l2⟩ := S.split hh (divr h (S.AJ J))
  have l2' : divr h (S.AJ J) = fun x => lapS h lam x + S.Yo al x := funext l2
  have t4 : al = S.omJ J := by
    have := S.mN_inj hh (fun y => al y - S.omJ J y) fun y => by
      have h1 := S.Y_AJ hT J y
      rw [l2', (ipLin (N := N) (h := h) _ 0 _ _).1, S.Y_lap1 hh.le l1, zero_add, ← mN_app] at h1
      simp only [mul_sub, sum_sub_distrib]; rw [h1, sub_self]
    funext y; linarith [this y]
  exact ⟨lam, l1, by rw [l2', t4]⟩

/-- the form at a gradient `dλ`, `Q'λ = 0`. -/
theorem fB_gr (q : QbF) (hh : h < N) (J : Bo (side M h) → ℝ) {lam : Si (side M N) → ℝ} (l1 : mnS h lam = 0) : fB h (S.AJ J) (gr1 h lam) = 0 := by
  have t5 : ip N h (S.Yo (S.omJ J)) (lapS h lam) = 0 := S.Y_lap hh.le _ l1
  have h1 := Qs_adj q hh.le J (gr1 h lam)
  rw [Qr_gr hh.le l1] at h1
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h1
  have h2 : ip N h (gr1 h (S.Yo (S.omJ J))) (gr1 h lam) = 0 := by rw [← Yodiv, divr_gr, t5]
  have h3 := ip_add (N := N) (h := h) (Qs h J) (gr1 h (S.Yo (S.omJ J))) (gr1 h lam)
  have h4 : ip N h (Qs h J) (gr1 h lam) = 0 := h1
  rw [h2, h4, add_zero] at h3
  rw [← opB_wk q hh.le, p1]
  exact h3

/-- **(L)**: the divergence of the solution is `Y ω`; no part of the form `Δλ`, `Q'λ = 0`, is left. -/
theorem p2 (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) : divr h (S.AJ J) = S.Yo (S.omJ J) := by
  obtain ⟨lam, l1, l2⟩ := S.div_AJ hh hT J
  have t5 : ip N h (S.Yo (S.omJ J)) (lapS h lam) = 0 := S.Y_lap hh.le _ l1
  have t6 := S.fB_gr q hh J l1
  rw [fB_id, curr_gr, divr_gr, Qr_gr hh.le l1] at t6
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero, zero_add] at t6
  have t7 : ip N h (divr h (S.AJ J)) (lapS h lam) = 0 := t6
  rw [l2, ip_add, t5, add_zero, ip_self] at t7
  have t8 : ∀ x, lapS h lam x = 0 := fun x => pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (lapS h lam x)).1 ((mul_eq_zero.1 t7).resolve_left (wt_pos N h).ne') x (mem_univ x))
  rw [l2]; funext x; rw [t8, zero_add]

/-- the Euler equation. -/
theorem p3 (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) (β : Bo (side M N) → ℝ) :
    ip N h (curr h (S.AJ J)) (curr h β) + ∑ e, Qr h (S.AJ J) e * Qr h β e = ∑ e, J e * Qr h β e := by
  have h1 := opB_wk q hh.le (S.AJ J) β
  rw [p1, fB_id, S.p2 q hh hT J] at h1
  have h3 := ip_add (N := N) (h := h) (Qs h J) (gr1 h (S.Yo (S.omJ J))) β
  have h4 : ip N h (Qs h J) β = ∑ e, J e * Qr h β e := Qs_adj q hh.le J β
  rw [h4, ← Yodiv] at h3
  unfold ip at h3 ⊢
  linarith

/-! ## the matrix `K` -/

/-- `K = Q 𝓛⁻¹ Q*`. -/
def Km : Matrix (Bo (side M h)) (Bo (side M h)) ℝ := Matrix.of fun e e' => Qr h (S.AJ (Pi.single e' 1)) e

theorem AJ_sum (J : Bo (side M h) → ℝ) : S.AJ J = fun b => ∑ e, J e * S.AJ (Pi.single e 1) b := by
  have h1 : J = fun e' => ∑ e, J e * (Pi.single e 1 : Bo (side M h) → ℝ) e' := funext fun e' => by simp [Pi.single_apply]
  have h2 := S.lnAJ.sum univ J fun e => (Pi.single e 1 : Bo (side M h) → ℝ)
  rw [← h2]; exact congrArg _ h1
theorem omJ_sum (J : Bo (side M h) → ℝ) : S.omJ J = fun b => ∑ e, J e * S.omJ (Pi.single e 1) b := by
  have h1 : J = fun e' => ∑ e, J e * (Pi.single e 1 : Bo (side M h) → ℝ) e' := funext fun e' => by simp [Pi.single_apply]
  have h2 := S.lnOm.sum univ J fun e => (Pi.single e 1 : Bo (side M h) → ℝ)
  rw [← h2]; exact congrArg _ h1

theorem Km_app (q : QbF) (hh : h ≤ N) (J : Bo (side M h) → ℝ) (e : Bo (side M h)) : ∑ e', S.Km e e' * J e' = Qr h (S.AJ J) e := by
  have h1 := congrFun ((lnQr (M := M) q hh).sum univ J fun e => S.AJ (Pi.single e 1)) e
  rw [S.AJ_sum J, h1]
  exact sum_congr rfl fun e' _ => mul_comm _ _

theorem Km_e (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (e e') : S.Km e e' = ip N h (curr h (S.AJ (Pi.single e 1))) (curr h (S.AJ (Pi.single e' 1))) + ∑ e'', Qr h (S.AJ (Pi.single e 1)) e'' * Qr h (S.AJ (Pi.single e' 1)) e'' := by
  rw [S.p3 q hh hT]; simp [Km, Pi.single_apply]
theorem Km_symm (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (e e') : S.Km e e' = S.Km e' e := by
  rw [S.Km_e q hh hT, S.Km_e q hh hT, ip_comm]; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _

theorem Km_q (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) : J ⬝ᵥ (S.Km *ᵥ J) = nS N h (curr h (S.AJ J)) + ∑ e, Qr h (S.AJ J) e ^ 2 := by
  have h1 := S.p3 q hh hT J (S.AJ J)
  rw [ip_self] at h1
  simp only [sq]
  rw [h1]
  exact sum_congr rfl fun e _ => congrArg _ (S.Km_app q hh.le J e)

theorem Km_ceil (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) : J ⬝ᵥ (S.Km *ᵥ J) ≤ J ⬝ᵥ J := by
  have h1 := S.Km_q q hh hT J
  have h2 : J ⬝ᵥ (S.Km *ᵥ J) = ∑ e, J e * Qr h (S.AJ J) e := sum_congr rfl fun e _ => congrArg _ (S.Km_app q hh.le J e)
  have h3 := nS0 (N := N) (h := h) (curr h (S.AJ J))
  have h4 : ∑ e, J e * Qr h (S.AJ J) e ≤ (J ⬝ᵥ J) / 2 + (∑ e, Qr h (S.AJ J) e ^ 2) / 2 := by
    unfold dotProduct
    rw [← add_div, ← sum_add_distrib, sum_div]
    exact sum_le_sum fun e _ => by nlinarith [sq_nonneg (J e - Qr h (S.AJ J) e)]
  linarith

theorem Km_floor (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) {c₁ : ℝ} (hc : 0 < c₁) (hQ : ∀ A : Bo (side M N) → ℝ, ∑ e : Bo (side M h), Qr h A e ^ 2 ≤ 2 * nS N h A)
    (hB : ∀ J : Bo (side M h) → ℝ, ∃ φ : Bo (side M N) → ℝ, ∑ e, J e ^ 2 ≤ ∑ e, J e * Qr h φ e ∧ ∑ ν, nS N h (DnB h ν φ) + nS N h φ ≤ c₁ * ∑ e, J e ^ 2) (J : Bo (side M h) → ℝ) :
    1 / (2 * c₁) * (J ⬝ᵥ J) ≤ J ⬝ᵥ (S.Km *ᵥ J) := by
  obtain ⟨φ, f1, f2⟩ := hB J
  have h1 := S.Km_q q hh hT J
  rw [← S.p3 q hh hT J φ] at f1
  set x := J ⬝ᵥ (S.Km *ᵥ J)
  have hJ : J ⬝ᵥ J = ∑ e, J e ^ 2 := by unfold dotProduct; simp only [sq]
  rw [hJ]
  set j := ∑ e, J e ^ 2
  have hj : 0 ≤ j := sum_nonneg fun _ _ => sq_nonneg _
  set a := nS N h (curr h (S.AJ J))
  set b := ∑ e, Qr h (S.AJ J) e ^ 2
  set a' := nS N h (curr h φ)
  set b' := ∑ e : Bo (side M h), Qr h φ e ^ 2
  have g1 : a' + b' ≤ 2 * c₁ * j := by
    have e1 := fB_self (h := h) φ
    have e2 : fB h φ φ = a' + nS N h (divr h φ) + b' := by rw [fB_id]; unfold a' b' nS; simp only [sq]
    have e3 := hQ φ
    have e4 := nS0 (N := N) (h := h) (divr h φ)
    have e5 := nS0 (N := N) (h := h) φ
    have e6 : 0 ≤ ∑ ν, nS N h (DnB h ν φ) := sum_nonneg fun ν _ => nS0 _
    linarith
  have k1 := ip_cs (N := N) (h := h) (curr h (S.AJ J)) (curr h φ)
  have k2 := sum_mul_sq_le_sq_mul_sq univ (Qr h (S.AJ J)) (Qr (M := M) (N := N) h φ)
  set u := ip N h (curr h (S.AJ J)) (curr h φ)
  set v := ∑ e, Qr h (S.AJ J) e * Qr h φ e
  have p1 : 0 ≤ a := nS0 _
  have p2 : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have p3 : 0 ≤ a' := nS0 _
  have p4 : 0 ≤ b' := sum_nonneg fun _ _ => sq_nonneg _
  have k3 : (u + v) ^ 2 ≤ (a + b) * (a' + b') := by
    have : 2 * (u * v) ≤ a * b' + b * a' := by
      have e1 : (2 * (u * v)) ^ 2 ≤ (a * b' + b * a') ^ 2 := by
        have : u ^ 2 * v ^ 2 ≤ (a * a') * (b * b') := mul_le_mul k1 k2 (sq_nonneg _) (by positivity)
        nlinarith [sq_nonneg (a * b' - b * a')]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq e1 (by positivity))
    nlinarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  rcases hj.eq_or_lt with h0 | h0
  · rw [← h0, h1]; positivity
  · have k4 : j * j ≤ 2 * c₁ * x * j := by
      calc j * j ≤ (u + v) ^ 2 := by nlinarith
        _ ≤ (a + b) * (a' + b') := k3
        _ ≤ (a + b) * (2 * c₁ * j) := by gcongr
        _ = _ := by rw [h1]; ring
    exact le_of_mul_le_mul_right k4 h0

/-! ## the minimisers -/

/-- the sources of the minimisers. -/
def Jb (b' e : Bo (side M h)) : ℝ := S.Km⁻¹ e b'
def Hb (b : Bo (side M N)) (b' : Bo (side M h)) : ℝ := S.AJ (S.Jb b') b

theorem Qr_Hb (q : QbF) (hh : h ≤ N) (hK : IsUnit S.Km.det) (b' : Bo (side M h)) : Qr h (S.AJ (S.Jb b')) = Pi.single b' 1 := funext fun e => by
  rw [← S.Km_app q hh]
  have := inv_app S.Km hK (Pi.single b' 1) e
  rw [← this]
  exact sum_congr rfl fun e' _ => by simp [Jb, Pi.single_apply]

end Sol

end Alg

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.Sol.p2
#print axioms PaperLean.LitG.Sol.Km_floor
#print axioms PaperLean.LitG.Sol.Qr_Hb
