import PaperPriC

/-!
# Prices of the components (`PriceC`), part D: the price of a datum, the data near a cube
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace PrP

open NewLeanP5 ShipGas
open DaP

/-! ## numbers -/

/-- a power against the exponential. -/
theorem pow_exp (C : ℝ) (m : ℕ) : ∃ l₀ : ℝ, ∀ l : ℝ, l₀ ≤ l → C * l ^ m ≤ Real.exp l := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul |C|
  rw [mul_zero] at h1
  obtain ⟨x₀, hx⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds one_pos))
  refine ⟨max x₀ 0, fun l hl => ?_⟩
  have h2 := hx l ((le_max_left _ _).trans hl)
  have h3 : 0 ≤ l := (le_max_right _ _).trans hl
  have h4 : |C| * (l ^ m * Real.exp (-l)) * Real.exp l = |C| * l ^ m := by rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h5 : |C| * l ^ m ≤ Real.exp l := by rw [← h4]; nlinarith [Real.exp_pos l]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans h5

/-- a big exponent beats a polynomial. -/
theorem beat {c C L : ℝ} {p q : ℕ} (hc : 0 < c) (hL : 1 ≤ L) (hC : C / c ≤ L) (hpq : p + 1 ≤ q) (hC0 : 0 ≤ C) : C * L ^ p ≤ c * L ^ q := by
  rw [div_le_iff₀ hc] at hC
  have h1 : L ^ (p + 1) ≤ L ^ q := pow_le_pow_right₀ hL hpq
  calc C * L ^ p ≤ L * c * L ^ p := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = c * L ^ (p + 1) := by ring
    _ ≤ c * L ^ q := mul_le_mul_of_nonneg_left h1 hc.le

theorem fac_exp (N : ℕ) : ((N : ℝ) + 1) ^ 11 ≤ 3 * 39916800 * 125 ^ N := by
  have h1 : ((N : ℝ) + 1) ^ 11 / (Nat.factorial 11 : ℝ) ≤ Real.exp ((N : ℝ) + 1) := Real.pow_div_factorial_le_exp _ (by positivity) 11
  have h2 : (Nat.factorial 11 : ℝ) = 39916800 := by norm_num [Nat.factorial]
  rw [h2, div_le_iff₀ (by norm_num)] at h1
  have h3 : Real.exp ((N : ℝ) + 1) ≤ 3 * 125 ^ N := by
    rw [Real.exp_add, mul_comm]
    have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h5 : Real.exp (N : ℝ) ≤ 125 ^ N := by
      have h6 : Real.exp (N : ℝ) = Real.exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
      rw [h6]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) N
    exact mul_le_mul h4 h5 (Real.exp_pos _).le (by norm_num)
  calc ((N : ℝ) + 1) ^ 11 ≤ Real.exp ((N : ℝ) + 1) * 39916800 := h1
    _ ≤ 3 * 125 ^ N * 39916800 := mul_le_mul_of_nonneg_right h3 (by norm_num)
    _ = _ := by ring

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the enlarged regions. -/
def sp (d : Dat g) : Finset (Si M) := enl (footD g d) (40 * g.r)

/-- the price of a box; of a datum. -/
def bet (g : Geom M κ) (K₁ ε : ℝ) (i : Fin 2) : ℝ := ε / (4 * (2 * (g.r : ℝ) + 3) ^ 3) * Real.exp (-((K₁ + 1) * ((sp (dB g i)).card : ℝ) * ((g.r : ℝ) + 1)))
def aP [LamR] (P : RPar g) (K₁ ε : ℝ) (d : Dat g) : ℝ := match (show (Σ h : Fin g.N, StD g h) ⊕ A0Var M ⊕ Fin 2 from d) with
  | Sum.inl _ => Real.exp (-(gain P d / 2))
  | Sum.inr (Sum.inl _) => Real.exp (-(gain P d / 2))
  | Sum.inr (Sum.inr i) => bet g K₁ ε i

/-- the factor of the mark. -/
def bfc (g : Geom M κ) (E : ℝ) (d : Dat g) : ℝ := match (show (Σ h : Fin g.N, StD g h) ⊕ A0Var M ⊕ Fin 2 from d) with
  | Sum.inr (Sum.inr _) => E
  | _ => 1

section Pr

variable {P : RPar g} {K : ℝ} (H : Nm P K) {K₁ ε : ℝ} (hε : 0 < ε) (hK1 : 0 ≤ K₁)

theorem aP_S [LamR] (b : Fin g.N) (t : StD g b) : aP P K₁ ε (dS b t) = Real.exp (-(gain P (dS b t) / 2)) := rfl
theorem aP_L [LamR] (u : A0Var M) : aP P K₁ ε (dL g u) = Real.exp (-(gain P (dL g u) / 2)) := rfl
theorem aP_B [LamR] (i : Fin 2) : aP P K₁ ε (dB g i) = bet g K₁ ε i := rfl

include hε in
theorem bet_pos (i : Fin 2) : 0 < bet g K₁ ε i := by unfold bet; positivity

include hε in
theorem aP_pos [LamR] (d : Dat g) : 0 < aP P K₁ ε d := by
  rcases dat_cases d with ⟨b, t, rfl⟩ | ⟨u, rfl⟩ | ⟨i, rfl⟩
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · exact bet_pos hε i

include H in
theorem r_le [LamR] : ((g.r : ℝ) + 1 ≤ 8 * K * P.LL 0) ∧ (2 * (g.r : ℝ) + 3 ≤ 12 * K * P.LL 0) ∧ P.LL 1 ≤ 2 * P.LL 0 ∧ ((g.r : ℝ) + 1 ≤ 4 * K * P.LL 1) ∧ 2 * (g.r : ℝ) + 3 ≤ 6 * K * P.LL 1 := by
  have h1 := H.up 0 H.N1
  have h2 : (100 : ℝ) ≤ P.rh 1 := by exact_mod_cast H.rn.big 1
  have h3 := H.L1 0 (Nat.zero_le _)
  have h4 := H.Ls 0
  have h5 : P.LL 1 ≤ 2 * P.LL 0 := by have : P.LL (0 + 1) = P.LL 1 := rfl; linarith
  have h1' : (P.rh 1 : ℝ) ≤ 2 * K * P.LL 1 := h1
  have hK := H.Kb
  have h6 : 2 * K * P.LL 1 ≤ 2 * K * (2 * P.LL 0) := mul_le_mul_of_nonneg_left h5 (by linarith)
  rw [H.r]
  refine ⟨?_, ?_, h5, ?_, ?_⟩ <;> nlinarith

include H in
/-- the enlarged regions of the data of a step and of a failed label. -/
theorem sp_S [LamR] (b : Fin g.N) (t : StD g b) : ((sp (dS b t)).card : ℝ) ≤ (418 * K * P.LL 1) ^ 3 := by
  have h3 := Nr_card (S_foot H b t (40 * g.r))
  rw [card_singleton, one_mul] at h3
  have h4 := vol_1 H 209 (Rd P 0 + g.ρw + 40 * g.r) (by have h := H.rn.big 1; have e : Rd P 0 = 60 * P.rh 1 := rfl; rw [H.w, H.r, e]; omega)
  refine le_trans (by unfold sp; exact_mod_cast h3) (h4.trans (le_of_eq ?_))
  norm_num

include H in
theorem sp_L [LamR] (u : A0Var M) : ((sp (dL g u)).card : ℝ) ≤ (418 * K * P.LL 1) ^ 3 := by
  have h3 := Nr_card (L_nr H u (40 * g.r))
  rw [card_singleton, one_mul] at h3
  have h4 := vol_1 H 209 (2 + g.ρw + 40 * g.r) (by have h := H.rn.big 1; rw [H.w, H.r]; omega)
  refine le_trans (by unfold sp; exact_mod_cast h3) (h4.trans (le_of_eq ?_))
  norm_num

include H in
theorem sp_B [LamR] (i : Fin 2) {v : ℕ} (hv : (Tb' g i).card ≤ v) : ((sp (dB g i)).card : ℝ) ≤ v * (418 * K * P.LL 1) ^ 3 := by
  have h4 := B_card H i hv (40 * g.r) 209 (by have h := H.rn.big 1; have e : Rd P 0 = 60 * P.rh 1 := rfl; rw [H.w, H.r, e]; omega)
  refine h4.trans (le_of_eq ?_)
  norm_num

include H hε hK1 in
/-- **the price of a datum pays its cost.** -/
theorem pay [LamR] {Ct δ₀ : ℝ} (hCt : 0 ≤ Ct) (hd : 0 < δ₀) (hx : P.p.xh 0 = δ₀) {v : ℕ} (hv1 : 1 ≤ v) (hv : ∀ i, (Tb' g i).card ≤ v)
    (l1 : Ct ^ 12 * (258 * (258 * K) ^ 3) / (lamLo * (15 / 112000)) ≤ P.LL 0) (l2 : Ct ^ 12 * (5 * (516 * K) ^ 3) / (lamLo * δ₀ ^ 2 / 1200) ≤ P.LL 0)
    (l3 : (Ct ^ 12 * (10 * (258 * K) ^ 3 * (3 * 39916800)) + (K₁ + 1) * (836 * K) ^ 3 * (8 * K) + 4 * (12 * K) ^ 3 / ε) * P.LL 0 ^ 11 ≤ Real.exp (P.LL 0)) (d : Dat g) :
    Real.exp (-gain P d + Ct ^ 12 * cst P d) ≤ bfc g (Real.exp (Real.exp (P.LL 0) * (v : ℝ) * 125 ^ (2 * g.N))) d * aP P K₁ ε d := by
  have hK := H.Kb
  have h01 := H.L1 0 (Nat.zero_le _)
  have hC12 : 0 ≤ Ct ^ 12 := by positivity
  rcases dat_cases d with ⟨b, t, rfl⟩ | ⟨u, rfl⟩ | ⟨i, rfl⟩
  · show _ ≤ 1 * aP P K₁ ε (dS b t)
    rw [one_mul, aP_S]
    refine Real.exp_le_exp.2 ?_
    have hL : P.LL 0 ≤ P.LL ((b : ℕ) + 1) := LL_le H (Nat.zero_le _)
    have h1 := mul_le_mul_of_nonneg_left (S_cst H b t) hC12
    have h2 : Ct ^ 12 * (258 * (258 * K) ^ 3) * P.LL ((b : ℕ) + 1) ^ 11 ≤ lamLo * (15 / 112000) * P.LL ((b : ℕ) + 1) ^ 16 := beat (by positivity) (h01.trans hL) (l1.trans hL) (by norm_num) (by positivity)
    have h3 : gain P (dS b t) = lamLo * (15 / 56000) * P.LL ((b : ℕ) + 1) ^ 16 := by rw [gain_S]; unfold RPar.pk; ring
    rw [h3]
    have h4 : Ct ^ 12 * (258 * (258 * K) ^ 3 * P.LL ((b : ℕ) + 1) ^ 11) = Ct ^ 12 * (258 * (258 * K) ^ 3) * P.LL ((b : ℕ) + 1) ^ 11 := by ring
    linarith
  · show _ ≤ 1 * aP P K₁ ε (dL g u)
    rw [one_mul, aP_L]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left (L_cst H u) hC12
    have h2 : Ct ^ 12 * (5 * (516 * K) ^ 3) * P.LL 0 ^ 4 ≤ lamLo * δ₀ ^ 2 / 1200 * P.LL 0 ^ 8 := beat (by positivity) h01 l2 (by norm_num) (by positivity)
    have h3 : gain P (dL g u) = lamLo * δ₀ ^ 2 / 600 * P.LL 0 ^ 8 := by rw [gain_L, hx]; unfold RPar.Pw; ring
    rw [h3]
    have h4 : Ct ^ 12 * (5 * (516 * K) ^ 3 * P.LL 0 ^ 4) = Ct ^ 12 * (5 * (516 * K) ^ 3) * P.LL 0 ^ 4 := by ring
    linarith
  · show _ ≤ Real.exp (Real.exp (P.LL 0) * (v : ℝ) * 125 ^ (2 * g.N)) * aP P K₁ ε (dB g i)
    rw [aP_B, gain_B, neg_zero, zero_add]
    obtain ⟨r1, r2, r3, _, _⟩ := r_le H
    have hv1' : (1 : ℝ) ≤ v := by exact_mod_cast hv1
    have hp : (1 : ℝ) ≤ 125 ^ (2 * g.N) := one_le_pow₀ (by norm_num)
    have hL11 : (1 : ℝ) ≤ P.LL 0 ^ 11 := one_le_pow₀ h01
    set V : ℝ := v * 125 ^ (2 * g.N) with hV
    have hV1 : 1 ≤ V := by rw [hV]; nlinarith
    have hvV : (v : ℝ) ≤ V := by rw [hV]; nlinarith
    -- the cost
    have hLN : P.LL g.N ≤ P.LL 0 * ((g.N : ℝ) + 1) := by
      have h2 : ∀ k : ℕ, P.LL k ≤ P.LL 0 + k := fun k => by
        induction k with
        | zero => simp
        | succ k ih => have := H.Ls k; push_cast; linarith
      have h3 := h2 g.N
      have h4 : (0 : ℝ) ≤ g.N := Nat.cast_nonneg _
      nlinarith
    have c1 : cst P (dB g i) ≤ 10 * (258 * K) ^ 3 * (3 * 39916800) * (V * P.LL 0 ^ 11) := by
      refine (B_cst H i (hv i)).trans ?_
      have h2 : P.LL g.N ^ 11 ≤ P.LL 0 ^ 11 * (3 * 39916800 * 125 ^ g.N) := by
        calc P.LL g.N ^ 11 ≤ (P.LL 0 * ((g.N : ℝ) + 1)) ^ 11 := pow_le_pow_left₀ (by have := H.L1 g.N le_rfl; linarith) hLN 11
          _ = P.LL 0 ^ 11 * ((g.N : ℝ) + 1) ^ 11 := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (fac_exp g.N) (by positivity)
      calc 10 * (258 * K) ^ 3 * (v * 125 ^ g.N * P.LL g.N ^ 11) ≤ 10 * (258 * K) ^ 3 * (v * 125 ^ g.N * (P.LL 0 ^ 11 * (3 * 39916800 * 125 ^ g.N))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        _ = _ := by rw [hV, two_mul, pow_add]; ring
    -- the size of the region
    have c2 : (K₁ + 1) * ((sp (dB g i)).card : ℝ) * ((g.r : ℝ) + 1) ≤ (K₁ + 1) * (836 * K) ^ 3 * (8 * K) * (V * P.LL 0 ^ 11) := by
      have h2 := sp_B H i (hv i)
      have h3 : (418 * K * P.LL 1) ^ 3 ≤ (836 * K * P.LL 0) ^ 3 := pow_le_pow_left₀ (by have := H.L1 1 H.N1; positivity) (by nlinarith) 3
      have h4 : ((sp (dB g i)).card : ℝ) ≤ V * (836 * K * P.LL 0) ^ 3 := h2.trans (mul_le_mul hvV h3 (by have := H.L1 1 H.N1; positivity) (by linarith))
      have h5 : P.LL 0 ^ 4 ≤ P.LL 0 ^ 11 := pow_le_pow_right₀ h01 (by norm_num)
      calc (K₁ + 1) * ((sp (dB g i)).card : ℝ) * ((g.r : ℝ) + 1) ≤ (K₁ + 1) * (V * (836 * K * P.LL 0) ^ 3) * (8 * K * P.LL 0) := mul_le_mul (mul_le_mul_of_nonneg_left h4 (by linarith)) r1 (by positivity) (by positivity)
        _ = (K₁ + 1) * (836 * K) ^ 3 * (8 * K) * (V * P.LL 0 ^ 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by linarith)) (by positivity)
    -- the small factor
    have c3 : Real.log (4 * (2 * (g.r : ℝ) + 3) ^ 3 / ε) ≤ 4 * (12 * K) ^ 3 / ε * (V * P.LL 0 ^ 11) := by
      have h2 : 0 < 4 * (2 * (g.r : ℝ) + 3) ^ 3 / ε := by positivity
      refine (Real.log_le_sub_one_of_pos h2).trans ?_
      have h3 : (2 * (g.r : ℝ) + 3) ^ 3 ≤ (12 * K) ^ 3 * (V * P.LL 0 ^ 11) := by
        calc (2 * (g.r : ℝ) + 3) ^ 3 ≤ (12 * K * P.LL 0) ^ 3 := pow_le_pow_left₀ (by positivity) r2 3
          _ = (12 * K) ^ 3 * P.LL 0 ^ 3 := mul_pow _ _ _
          _ ≤ (12 * K) ^ 3 * (V * P.LL 0 ^ 11) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h5 : P.LL 0 ^ 3 ≤ P.LL 0 ^ 11 := pow_le_pow_right₀ h01 (by norm_num)
              nlinarith
      have h4 : 4 * (2 * (g.r : ℝ) + 3) ^ 3 / ε ≤ 4 * (12 * K) ^ 3 / ε * (V * P.LL 0 ^ 11) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hε.le
      linarith
    have key : Ct ^ 12 * cst P (dB g i) + (K₁ + 1) * ((sp (dB g i)).card : ℝ) * ((g.r : ℝ) + 1) + Real.log (4 * (2 * (g.r : ℝ) + 3) ^ 3 / ε) ≤ Real.exp (P.LL 0) * (v : ℝ) * 125 ^ (2 * g.N) := by
      have h2 := mul_le_mul_of_nonneg_left c1 hC12
      have h3 := mul_le_mul_of_nonneg_right l3 (show 0 ≤ V by linarith)
      calc _ ≤ (Ct ^ 12 * (10 * (258 * K) ^ 3 * (3 * 39916800)) + (K₁ + 1) * (836 * K) ^ 3 * (8 * K) + 4 * (12 * K) ^ 3 / ε) * P.LL 0 ^ 11 * V := by
            have e : (Ct ^ 12 * (10 * (258 * K) ^ 3 * (3 * 39916800)) + (K₁ + 1) * (836 * K) ^ 3 * (8 * K) + 4 * (12 * K) ^ 3 / ε) * P.LL 0 ^ 11 * V =
              Ct ^ 12 * (10 * (258 * K) ^ 3 * (3 * 39916800) * (V * P.LL 0 ^ 11)) + (K₁ + 1) * (836 * K) ^ 3 * (8 * K) * (V * P.LL 0 ^ 11) + 4 * (12 * K) ^ 3 / ε * (V * P.LL 0 ^ 11) := by ring
            rw [e]
            linarith
        _ ≤ Real.exp (P.LL 0) * V := h3
        _ = _ := by rw [hV]; ring
    unfold bet
    have h5 : ε / (4 * (2 * (g.r : ℝ) + 3) ^ 3) = Real.exp (-Real.log (4 * (2 * (g.r : ℝ) + 3) ^ 3 / ε)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [h5, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

end Pr

end PrP

end

end PaperLean
