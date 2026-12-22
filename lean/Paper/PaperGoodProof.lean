import PaperTopG
import PaperGeoProof

/-!
# Good parameters exist: proof of `GoodEx`

`L i = l + i (log 5)/2`, `rh i = 25 ⌈1.4 K L(max i 1)/25⌉`, `e₀ = exp(-l)/√(5^N)`, `x₀ = δ₀/5^N`, sharp windows `K² L^8`; the counterterm is a choice from the flow without regions that depends on the torus and on the number of steps only; the pavings are those of `PavEx`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace GoP

/-! ## numbers -/

def Lr (l : ℝ) (i : ℕ) : ℝ := l + i * (Real.log 5 / 2)
def rhN (K l : ℝ) (i : ℕ) : ℕ := 25 * ⌈7 / 5 * K * Lr l (max i 1) / 25⌉₊

theorem log5 : 0 < Real.log 5 / 2 := by have := Real.log_pos (show (1 : ℝ) < 5 by norm_num); positivity
theorem log5_le : Real.log 5 / 2 ≤ 1 := by
  have h : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  linarith

theorem Lr_ge (l : ℝ) (i : ℕ) : l ≤ Lr l i := by unfold Lr; have := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) log5.le; linarith
theorem Lr_mono (l : ℝ) {i j : ℕ} (h : i ≤ j) : Lr l i ≤ Lr l j := by
  unfold Lr
  have h1 : (i : ℝ) ≤ j := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_right h1 log5.le
  linarith
theorem Lr_lin {l : ℝ} (hl : 0 ≤ l) {i : ℕ} (hi : 1 ≤ i) : Lr l i ≤ i * Lr l 1 := by
  unfold Lr
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  push_cast
  nlinarith

theorem sqrt5_pow (N : ℕ) : Real.sqrt (5 ^ N) = Real.sqrt 5 ^ N := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by norm_num)]

/-- the coupling of the height `i`. -/
theorem eh_eq (l : ℝ) {N i : ℕ} (hi : i ≤ N) : Higgs3dCurv.ef l N * Real.sqrt 5 ^ (N - i) = Real.exp (-Lr l i) := by
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  unfold Higgs3dCurv.ef
  rw [sqrt5_pow]
  have h1 : Real.sqrt 5 ^ N = Real.sqrt 5 ^ (N - i) * Real.sqrt 5 ^ i := by rw [← pow_add]; congr 1; omega
  have h2 : Real.sqrt 5 ^ i = Real.exp (i * (Real.log 5 / 2)) := by
    rw [Real.exp_nat_mul, ← Real.log_sqrt (by norm_num), Real.exp_log h5]
  rw [h1, h2]
  unfold Lr
  rw [neg_add, Real.exp_add, Real.exp_neg (i * (Real.log 5 / 2))]
  have h3 := (pow_pos h5 (N - i)).ne'
  have h4 := (Real.exp_pos (i * (Real.log 5 / 2))).ne'
  field_simp

theorem LL_eq (l : ℝ) {N i : ℕ} (hi : i ≤ N) : -Real.log (Higgs3dCurv.ef l N * Real.sqrt 5 ^ (N - i)) = Lr l i := by
  rw [eh_eq l hi, Real.log_exp, neg_neg]

theorem ef_pos (l : ℝ) (N : ℕ) : 0 < Higgs3dCurv.ef l N := by unfold Higgs3dCurv.ef; positivity

section Rh

variable {K l : ℝ} (hK : 1 ≤ K) (hl : 100 ≤ l)
include hK hl

theorem rh_low (i : ℕ) : 7 / 5 * K * Lr l (max i 1) ≤ (rhN K l i : ℝ) := by
  unfold rhN
  have h := Nat.le_ceil (7 / 5 * K * Lr l (max i 1) / 25)
  push_cast
  linarith

theorem rh_up (i : ℕ) : (rhN K l i : ℝ) ≤ 7 / 5 * K * Lr l (max i 1) + 25 := by
  unfold rhN
  have h0 : 0 ≤ Lr l (max i 1) := by have := Lr_ge l (max i 1); linarith
  have h := Nat.ceil_lt_add_one (show 0 ≤ 7 / 5 * K * Lr l (max i 1) / 25 by positivity)
  push_cast
  linarith

theorem rh_mono (i : ℕ) : rhN K l i ≤ rhN K l (i + 1) := by
  unfold rhN
  refine Nat.mul_le_mul_left 25 (Nat.ceil_le_ceil ?_)
  have h := Lr_mono l (show max i 1 ≤ max (i + 1) 1 by omega)
  have h1 : 0 ≤ 7 / 5 * K := by linarith
  have := mul_le_mul_of_nonneg_left h h1
  linarith

theorem rh1_ge : 140 ≤ rhN K l 1 := by
  have h := rh_low hK hl 1
  have h1 := Lr_ge l (max 1 1)
  have h2 : (140 : ℝ) ≤ (rhN K l 1 : ℝ) := by nlinarith
  exact_mod_cast h2

theorem rh_lin (i : ℕ) : rhN K l i ≤ max i 1 * rhN K l 1 + 25 := by
  have h1 := rh_up hK hl i
  have h2 := rh_low hK hl 1
  have h3 := Lr_lin (l := l) (by linarith) (show 1 ≤ max i 1 by omega)
  have h4 : 7 / 5 * K * Lr l (max i 1) ≤ (max i 1 : ℕ) * (7 / 5 * K * Lr l (max 1 1)) := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 7 / 5 * K by linarith)
    calc _ ≤ _ := this
      _ = _ := by rw [max_self]; ring
  have h5 : ((max i 1 : ℕ) : ℝ) * (7 / 5 * K * Lr l (max 1 1)) ≤ (max i 1 : ℕ) * (rhN K l 1 : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h6 : (rhN K l i : ℝ) ≤ ((max i 1 * rhN K l 1 + 25 : ℕ) : ℝ) := by push_cast; push_cast at h4 h5; linarith
  exact_mod_cast h6

end Rh

theorem le_pow5 (i : ℕ) : max i 1 ≤ 5 ^ i := by
  have h : i < 5 ^ i := Nat.lt_pow_self (by norm_num)
  have : 1 ≤ 5 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem sq_le_pow5 (i : ℕ) : max i 1 * max i 1 ≤ 5 ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [max_eq_left hi]
    induction i, hi using Nat.le_induction with
    | base => norm_num
    | succ i hi ih => rw [pow_succ]; nlinarith

theorem side_eq (M h : ℕ) : side M h = M * 5 ^ h := by
  induction h with
  | zero => simp [side]
  | succ h ih => show 5 * side M h = _; rw [ih, pow_succ]; ring

/-- the number of the torus that is needed. -/
def Mz (r : ℕ) : ℕ := (r + 50) * (r + 50) + 100 * (r + 50)

theorem arith {a r m p M : ℕ} (h1 : a ≤ m * r + 25) (h2 : m ≤ p) (h3 : m * m ≤ p) (hm : 1 ≤ m) (hM : (r + 50) * (r + 50) + 100 * (r + 50) ≤ M) :
    a * (a + 25) ≤ p * M ∧ 100 * a ≤ p * M ∧ 4 * (a + 25) ≤ p * M := by
  have h5 : a + 25 ≤ m * (r + 50) := by nlinarith
  have hM1 : (r + 50) * (r + 50) ≤ M := (Nat.le_add_right _ _).trans hM
  have hM2 : 100 * (r + 50) ≤ M := (Nat.le_add_left _ _).trans hM
  have h6 : a * (a + 25) ≤ (m * (r + 50)) * (m * (r + 50)) := Nat.mul_le_mul ((Nat.le_add_right _ _).trans h5) h5
  have h7 : (m * m) * ((r + 50) * (r + 50)) ≤ p * M := Nat.mul_le_mul h3 hM1
  have h6' : (m * (r + 50)) * (m * (r + 50)) = (m * m) * ((r + 50) * (r + 50)) := by ring
  have h8 : m * (100 * (r + 50)) ≤ p * M := Nat.mul_le_mul h2 hM2
  have h8' : 100 * (m * (r + 50)) = m * (100 * (r + 50)) := by ring
  have h9 : 100 * (a + 25) ≤ 100 * (m * (r + 50)) := Nat.mul_le_mul_left _ h5
  rw [h8'] at h9
  have h10 := h9.trans h8
  refine ⟨h6.trans (h6'.trans_le h7), ?_, ?_⟩
  · exact (Nat.mul_le_mul_left 100 (Nat.le_add_right a 25)).trans h10
  · exact (Nat.mul_le_mul_right (a + 25) (show 4 ≤ 100 by norm_num)).trans h10

theorem side_ok {K l : ℝ} (hK : 1 ≤ K) (hl : 100 ≤ l) {M : ℕ} (hM : Mz (rhN K l 1) ≤ M) (i : ℕ) :
    rhN K l i * (rhN K l i + 25) ≤ side M i ∧ 100 * rhN K l i ≤ side M i ∧ 4 * (rhN K l i + 25) ≤ side M i := by
  rw [side_eq, mul_comm M]
  exact arith (rh_lin hK hl i) (le_pow5 i) (sq_le_pow5 i) (by omega) hM

theorem kap_ok {K l : ℝ} (hK : 1 ≤ K) (hl : 100 ≤ l) (h : ℕ) : 2 * (rhN K l (h + 1) + 25) / 5 ^ (h + 1) + 2 ≤ rhN K l 1 := by
  have h1 := rh_lin hK hl (h + 1)
  have h2 := rh1_ge hK hl
  have h3 : max (h + 1) 1 ≤ 5 ^ h := by
    have : h < 5 ^ h := Nat.lt_pow_self (by norm_num)
    omega
  set r := rhN K l 1
  have h4 : 2 * (rhN K l (h + 1) + 25) ≤ 5 ^ h * (2 * (r + 50)) := by
    have h5 : 1 ≤ 5 ^ h := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have h6 : 2 * (rhN K l (h + 1) + 25) / 5 ^ (h + 1) ≤ 2 * (r + 50) / 5 := by
    refine (Nat.div_le_div_right h4).trans (le_of_eq ?_)
    rw [pow_succ, Nat.mul_div_mul_left _ _ (by positivity)]
  omega

/-! ## large `l` -/

theorem small_of (c ε a : ℝ) (m : ℕ) (hε : 0 < ε) (ha : 0 < a) : ∃ l₀ : ℝ, ∀ L : ℝ, l₀ ≤ L → c * (L ^ m * Real.exp (-(L * a))) ≤ ε := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (|c| * (a⁻¹) ^ m)
  rw [mul_zero] at h1
  obtain ⟨x₀, hx⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨max 0 (x₀ / a), fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_left _ _).trans hL
  have h2 := hx (L * a) (by have := (le_max_right 0 (x₀ / a)).trans hL; rwa [div_le_iff₀ ha] at this)
  have h3 : |c| * (a⁻¹) ^ m * ((L * a) ^ m * Real.exp (-(L * a))) = |c| * (L ^ m * Real.exp (-(L * a))) := by
    rw [mul_pow, inv_pow]; field_simp
  rw [h3] at h2
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans h2.le

theorem connS_mono {M : ℕ} [NeZero M] {r r' : ℕ} (h : r ≤ r') {S : Finset (Si M)} (hS : ConnS r S) : ConnS r' S :=
  ⟨hS.1, fun z hz y hy => Relation.ReflTransGen.mono (r := fun u v => u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT u v ≤ r) (fun _ _ h' => ⟨h'.1, h'.2.1, h'.2.2.trans h⟩) z y (hS.2 z hz y hy)⟩

/-! ## the parameters -/

def Lf (l : ℝ) (N i : ℕ) : ℝ := -Real.log (Higgs3dCurv.ef l N * Real.sqrt 5 ^ (N - i))
def Pf (K l : ℝ) (N h : ℕ) : ℝ := K ^ 2 * Lf l N (h + 1) ^ 8

def parF [LamR] (A : RBase) (K l δ₀ : ℝ) {M N : ℕ} [NeZero M] (G : GKer M N A.δ A.Mc) : Par M N where
  δ := A.δ
  Mc := A.Mc
  K := G
  c₀ := A.k.c₀
  e₀ := Higgs3dCurv.ef l N
  x₀ := δ₀ / 5 ^ N
  chi := fun h r => if |r| ≤ Pf K l N h then 1 else 0

theorem flow_ex [LamR] (A : RBase) (hFA : FlowA A) {K δ₀ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ₀) (hδ' : δ₀ ≤ A.cD) : ∃ l₀ : ℝ, ∀ l : ℝ, l₀ ≤ l → ∀ (M N : ℕ) [NeZero M] (G : GKer M N A.δ A.Mc), 2 * A.k.M₁ ∣ M →
    ∃ μ : ℝ, |μ| ≤ A.CW ∧ ∀ h, h ≤ N → Loc (parF A K l δ₀ G) A.γ A.cD h ((parF A K l δ₀ G).WW μ h) A.CW ∧ ‖(parF A K l δ₀ G).mm μ h‖ ≤ A.CW * 25 ^ (N - h) := by
  obtain ⟨ε₁, Pm, hε, hPm, H⟩ := hFA
  obtain ⟨l₁, hl₁⟩ := small_of (27 / 125 * K ^ 6) ε₁ 1 24 hε one_pos
  refine ⟨max l₁ (max 1 (2 * Pm)), fun l hl M N _ G hd => ?_⟩
  have h1 : l₁ ≤ l := (le_max_left _ _).trans hl
  have h2 : 1 ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have h3 : 2 * Pm ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  obtain ⟨μ, a1, _, a3⟩ := H M N (parF A K l δ₀ G) (fun h => 3 / 5 * Pf K l N h) (fun h hh => by
    have b1 : Lf l N (h + 1) = Lr l (h + 1) := LL_eq l hh
    have b2 : l ≤ Lr l (h + 1) := Lr_ge l _
    have b3 : Pf K l N h = K ^ 2 * Lr l (h + 1) ^ 8 := by unfold Pf; rw [b1]
    have b4 : 1 ≤ Lr l (h + 1) := h2.trans b2
    have b5 : Lr l (h + 1) ≤ Pf K l N h := by
      rw [b3]
      calc Lr l (h + 1) ≤ Lr l (h + 1) ^ 8 := le_self_pow₀ b4 (by norm_num)
        _ ≤ K ^ 2 * Lr l (h + 1) ^ 8 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK)
    have b6 : 0 < Pf K l N h := by linarith
    refine ⟨{ hδ := rfl, hMc := rfl, hc₀ := rfl, e_pos := ef_pos l N, x_nonneg := by show 0 ≤ δ₀ / 5 ^ N; positivity, x_le := ?_, div := hd, win := { meas := ?_, range := ?_, one := ?_, zero := ?_ } }, by linarith, ?_⟩
    · show δ₀ / 5 ^ N * 5 ^ (N - h) ≤ A.cD
      refine le_trans ?_ hδ'
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) hδ.le
    · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const measurable_const
    · intro r
      show 0 ≤ (if |r| ≤ Pf K l N h then (1 : ℝ) else 0) ∧ (if |r| ≤ Pf K l N h then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · intro r hr
      show (if |r| ≤ Pf K l N h then (1 : ℝ) else 0) = 1
      rw [if_pos (by linarith)]
    · intro r hr
      show (if |r| ≤ Pf K l N h then (1 : ℝ) else 0) = 0
      rw [if_neg (by linarith)]
    · have b7 : (parF A K l δ₀ G).ek h = Real.exp (-Lr l (h + 1)) := eh_eq l hh
      show (3 / 5 * Pf K l N h) ^ 3 * (parF A K l δ₀ G).ek h ≤ ε₁
      rw [b7, b3]
      have b8 := hl₁ (Lr l (h + 1)) (h1.trans b2)
      rw [mul_one] at b8
      calc _ = 27 / 125 * K ^ 6 * (Lr l (h + 1) ^ 24 * Real.exp (-Lr l (h + 1))) := by ring
        _ ≤ ε₁ := b8)
  exact ⟨μ, a1, a3⟩

/-- the geometry with given pavings and boxes. -/
def geoF {M N r : ℕ} [NeZero M] (hr : 1 ≤ r) (p : ∀ h, Paving M h r) (bx : Fin 2 → Finset (Si (side M N))) (hbx : ∀ i, (bx i).Nonempty ∧ ConnS 1 ((bx i).image (up M N))) : Geom M r where
  N := N
  p := p
  bx := fun i h => if e : N = h then e ▸ bx i else ∅
  bx_ne := fun i => by simpa using (hbx i).1
  ρf := 2
  ρw := 4 * r
  r := r
  r_pos := hr
  κ_le := le_rfl
  bx_conn := fun i => by
    have h := connS_mono hr (hbx i).2
    simpa using h

theorem geoF_bx {M N r : ℕ} [NeZero M] (hr : 1 ≤ r) (p : ∀ h, Paving M h r) (bx : Fin 2 → Finset (Si (side M N))) (hbx : ∀ i, (bx i).Nonempty ∧ ConnS 1 ((bx i).image (up M N))) (i : Fin 2) :
    (geoF hr p bx hbx).bx i N = bx i := by
  show (if e : N = N then e ▸ bx i else ∅) = bx i
  simp

def rparF [LamR] (A : RBase) (K cR l δ₀ μ : ℝ) {M N r : ℕ} [NeZero M] (hr : 1 ≤ r) (p : ∀ h, Paving M h r) (bx : Fin 2 → Finset (Si (side M N))) (hbx : ∀ i, (bx i).Nonempty ∧ ConnS 1 ((bx i).image (up M N)))
    (G : GKer M N A.δ A.Mc) : RPar (geoF hr p bx hbx) where
  p := parF A K l δ₀ G
  s := fun h => rhN K l (h + 1) / 10 - 6
  rh := rhN K l
  P1 := Pf K l N
  c₇ := K * cR
  μ₀ := μ

end GoP

/-- **Good parameters exist.** -/
theorem goodEx [LamR] : GoodEx := by
  intro A hOK hGK hFA K cR η hK hcR hη δ₀ hδ hδη hδc
  obtain ⟨l₁, H₁⟩ := GoP.flow_ex A hFA hK hδ hδc
  obtain ⟨l₂, H₂⟩ := GoP.small_of 1 η (1 / 4) 100 hη (by norm_num)
  refine ⟨max (max l₁ l₂) (max 100 (1 / η)), fun l hl => ?_⟩
  have h1 : l₁ ≤ l := ((le_max_left _ _).trans (le_max_left _ _)).trans hl
  have h2 : l₂ ≤ l := ((le_max_right _ _).trans (le_max_left _ _)).trans hl
  have h3 : 100 ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have h4 : 1 / η ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have hk1 : 0 < A.k.M₁ := A.k.M₁_pos
  -- the counterterm
  have hμ : ∀ N M : ℕ, ∃ μ : ℝ, ∀ (hM : NeZero M) (hd : 2 * A.k.M₁ ∣ M), |μ| ≤ A.CW ∧
      ∀ h, h ≤ N → Loc (GoP.parF A K l δ₀ (Classical.choice (hGK M N hd))) A.γ A.cD h ((GoP.parF A K l δ₀ (Classical.choice (hGK M N hd))).WW μ h) A.CW ∧ ‖(GoP.parF A K l δ₀ (Classical.choice (hGK M N hd))).mm μ h‖ ≤ A.CW * 25 ^ (N - h) := by
    intro N M
    by_cases h : NeZero M ∧ 2 * A.k.M₁ ∣ M
    · haveI := h.1
      obtain ⟨μ, a1, a2⟩ := H₁ l h1 M N (Classical.choice (hGK M N h.2)) h.2
      exact ⟨μ, fun _ _ => ⟨a1, a2⟩⟩
    · exact ⟨0, fun hM hd => absurd ⟨hM, hd⟩ h⟩
  choose μc hμc using hμ
  set r := GoP.rhN K l 1 with hr
  have hr140 : 140 ≤ r := GoP.rh1_ge hK h3
  refine ⟨fun _ => GoP.Mz r, μc, fun n M _ hd hM => ?_⟩
  have hd2 : 2 * A.k.M₁ ∣ M := (Dvd.intro 25 (by ring)).trans hd
  have hd25 : 25 ∣ M := (Dvd.intro (2 * A.k.M₁) (by ring)).trans hd
  have hF := hμc (n + 1) M inferInstance hd2
  refine ⟨hF.1, fun bx hbx => ?_⟩
  have hs := fun i => GoP.side_ok hK h3 hM i
  have hpv : ∀ h, ∃ p : Paving M h r, PavM p (GoP.rhN K l (h + 1)) := fun h => by
    refine pavEx M h (GoP.rhN K l (h + 1)) r hd25 (Dvd.intro _ rfl) ?_ (hs (h + 1)).1 (hs (h + 1)).2.2 (GoP.kap_ok hK h3 h)
    have b1 := GoP.rh_low hK h3 (h + 1)
    have b2 := GoP.Lr_ge l (max (h + 1) 1)
    have b0 : 0 < GoP.Lr l (max (h + 1) 1) := by linarith
    have b4 : 0 < 7 / 5 * K * GoP.Lr l (max (h + 1) 1) := mul_pos (by linarith) b0
    have b3 : (0 : ℝ) < GoP.rhN K l (h + 1) := lt_of_lt_of_le b4 b1
    exact_mod_cast b3
  choose p hp using hpv
  let G := Classical.choice (hGK M (n + 1) hd2)
  have hr1 : 1 ≤ r := by omega
  have hLL : ∀ i, i ≤ n + 1 → GoP.Lf l (n + 1) i = GoP.Lr l i := fun i hi => GoP.LL_eq l hi
  have hx : δ₀ / 5 ^ (n + 1) * 5 ^ (n + 1 - 0) = δ₀ := by rw [Nat.sub_zero]; field_simp
  refine ⟨r, GoP.geoF hr1 p bx hbx, GoP.rparF A K cR l δ₀ (μc (n + 1) M) hr1 p bx hbx G, rfl, GoP.geoF_bx hr1 p bx hbx, ?_, hx, ?_, rfl, rfl, fun hne => ?_⟩
  · exact
      { hδ := rfl
        hMc := rfl
        hc₀ := rfl
        e_pos := GoP.ef_pos l (n + 1)
        x_pos := by show 0 < δ₀ / 5 ^ (n + 1); positivity
        x_le := by show δ₀ / 5 ^ (n + 1) * 5 ^ (n + 1 - 0) ≤ η; rw [hx]; exact hδη
        div := hd2
        flow := hF.2
        μ_le := hF.1
        chi := fun _ _ => rfl
        P1_eq := fun _ => rfl
        c₇_eq := rfl
        L_large := fun i hi => by
          show 1 / η ≤ GoP.Lf l (n + 1) i
          rw [hLL i hi]; exact h4.trans (GoP.Lr_ge l i)
        small := fun i hi => by
          show GoP.Lf l (n + 1) i ^ 100 * Real.exp (-(GoP.Lf l (n + 1) i / 4)) ≤ η
          rw [hLL i hi]
          have b1 := H₂ (GoP.Lr l i) (h2.trans (GoP.Lr_ge l i))
          rw [one_mul, mul_one_div] at b1
          exact b1
        rh_dvd := fun i => Dvd.intro _ rfl
        rh_mono := GoP.rh_mono hK h3
        rh_low := fun i h5 hi => by
          show K * GoP.Lf l (n + 1) i ≤ (GoP.rhN K l i : ℝ)
          have b1 := GoP.rh_low hK h3 i
          have b2 := GoP.Lr_ge l i
          rw [max_eq_left h5] at b1
          rw [hLL i hi]
          nlinarith
        rh_up := fun i h5 hi => by
          show (GoP.rhN K l i : ℝ) ≤ 2 * K * GoP.Lf l (n + 1) i
          have b1 := GoP.rh_up hK h3 i
          have b2 := GoP.Lr_ge l i
          rw [max_eq_left h5] at b1
          rw [hLL i hi]
          nlinarith
        rh_zero := ⟨rfl, rfl⟩
        s_eq := fun _ => rfl
        pav := fun h _ => hp h
        ρf_eq := rfl
        ρw_eq := rfl
        side_le := fun i _ => ⟨(hs i).1, (hs i).2.1⟩ }
  · show GoP.Lf l (n + 1) 0 = l
    rw [hLL 0 (Nat.zero_le _)]
    unfold GoP.Lr; simp
  · refine ⟨fun i j hij => ?_, by show r ≤ 40 * r; omega⟩
    have e : ∀ i, (GoP.geoF hr1 p bx hbx).bx i (GoP.geoF hr1 p bx hbx).N = bx i := GoP.geoF_bx hr1 p bx hbx
    rw [e i, e j]
    have h01 : Disjoint ((bx 0).image (up M (n + 1))) ((bx 1).image (up M (n + 1))) := Finset.disjoint_left.2 fun z hz hz' => hne z hz z hz' rfl
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h01.symm
    · exact absurd rfl hij

end

end PaperLean

#print axioms PaperLean.goodEx
