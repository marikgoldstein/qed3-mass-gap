import PaperPriD

/-!
# Prices of the components (`PriceC`), part E: the sum over the data near a cube
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace PrP

open NewLeanP5 ShipGas
open DaP

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

theorem half_sum (N : ℕ) : ∑ b : Fin N, (1 / 2 : ℝ) ^ ((b : ℕ) + 1) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1)) N]
  have h : ∀ n : ℕ, ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  linarith

/-- the sum over the data, by kinds. -/
theorem sum_dat (f : Dat g → ℝ) : ∑ d, f d = ∑ b : Fin g.N, ∑ t : StD g b, f (dS b t) + ∑ u, f (dL g u) + ∑ i, f (dB g i) := by
  have h1 : ∑ d, f d = ∑ p : (Σ h : Fin g.N, StD g h), f (Sum.inl p) + ∑ q : A0Var M ⊕ Fin 2, f (Sum.inr q) := Fintype.sum_sum_type (fun d : (Σ h : Fin g.N, StD g h) ⊕ A0Var M ⊕ Fin 2 => f d)
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sigma, add_assoc]
  rfl

section Near

variable {P : RPar g} {K : ℝ} (H : Nm P K) {K₁ ε : ℝ} (hε : 0 < ε) (hK1 : 0 ≤ K₁)

/-- the radius of the enlarged regions. -/
def Rs (P : RPar g) : ℕ := 104 * P.rh 1

theorem bal_card (z : Si M) (R : ℕ) : (univ.filter fun x : Si M => dT z x ≤ R).card ≤ (2 * R + 1) ^ 3 := (cubesD M).ball z R

include H in
theorem Rs_vol [LamR] : (((2 * Rs P + 1) ^ 3 : ℕ) : ℝ) ≤ (418 * K * P.LL 1) ^ 3 := by
  have h4 := vol_1 H 209 (Rs P) (by have h := H.rn.big 1; unfold Rs; omega)
  refine h4.trans (le_of_eq ?_)
  norm_num

include H in
theorem near_S [LamR] (z : Si M) (b : Fin g.N) : ((univ.filter fun t : StD g b => z ∈ sp (dS b t)).card : ℝ) ≤ 17 * 125 ^ ((b : ℕ) + 1) * (418 * K * P.LL 1) ^ 3 := by
  have h1 : (univ.filter fun t : StD g b => z ∈ sp (dS b t)) ⊆ univ.filter fun t : StD g b => up M ((b : ℕ) + 1) (tSit g b t) ∈ univ.filter fun x : Si M => dT z x ≤ Rs P := fun t ht => by
    refine mem_flt.2 ⟨mem_univ _, mem_flt.2 ⟨mem_univ _, ?_⟩⟩
    obtain ⟨y, hy, h2⟩ := S_foot H b t (40 * g.r) z (mem_flt.1 ht).2
    rw [mem_singleton.1 hy] at h2
    refine h2.trans (le_of_eq ?_)
    have e : Rd P 0 = 60 * P.rh 1 := rfl
    rw [e, H.w, H.r]
    unfold Rs
    ring
  have h2 := (card_le_card h1).trans (card_t (b : ℕ) (univ.filter fun x : Si M => dT z x ≤ Rs P))
  have h3 : (((univ.filter fun x : Si M => dT z x ≤ Rs P).card : ℕ) : ℝ) ≤ (418 * K * P.LL 1) ^ 3 := le_trans (by exact_mod_cast bal_card z (Rs P)) (Rs_vol H)
  have h4 : ((univ.filter fun t : StD g b => z ∈ sp (dS b t)).card : ℝ) ≤ 17 * (125 ^ ((b : ℕ) + 1) * ((univ.filter fun x : Si M => dT z x ≤ Rs P).card : ℝ)) := by exact_mod_cast h2
  refine h4.trans ?_
  calc 17 * (125 ^ ((b : ℕ) + 1) * ((univ.filter fun x : Si M => dT z x ≤ Rs P).card : ℝ)) ≤ 17 * (125 ^ ((b : ℕ) + 1) * (418 * K * P.LL 1) ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by norm_num)
    _ = _ := by ring

include H in
theorem near_L [LamR] (z : Si M) : ((univ.filter fun u : A0Var M => z ∈ sp (dL g u)).card : ℝ) ≤ 4 * (418 * K * P.LL 1) ^ 3 := by
  have h1 : (univ.filter fun u : A0Var M => z ∈ sp (dL g u)) ⊆ lab (univ.filter fun x : Si M => dT z x ≤ Rs P) := fun u hu => by
    refine (IsP.mem_lab _ _).2 (mem_flt.2 ⟨mem_univ _, ?_⟩)
    obtain ⟨y, hy, h2⟩ := L_nr H u (40 * g.r) z (mem_flt.1 hu).2
    rw [mem_singleton.1 hy] at h2
    refine h2.trans ?_
    have h3 := H.rn.big 1
    rw [H.w, H.r]
    unfold Rs
    omega
  have h2 := card_le_card h1
  rw [TcP.card_lab4] at h2
  have h3 : (((univ.filter fun x : Si M => dT z x ≤ Rs P).card : ℕ) : ℝ) ≤ (418 * K * P.LL 1) ^ 3 := le_trans (by exact_mod_cast bal_card z (Rs P)) (Rs_vol H)
  have h4 : ((univ.filter fun u : A0Var M => z ∈ sp (dL g u)).card : ℝ) ≤ 4 * ((univ.filter fun x : Si M => dT z x ≤ Rs P).card : ℝ) := by exact_mod_cast h2
  linarith

/-- the constants. -/
def CW (K K₁ : ℝ) : ℝ := (K₁ + 1) * (418 * K) ^ 3 * (4 * K)
def CP (K ε : ℝ) : ℝ := 17 * (418 * K) ^ 3 * (4 * (6 * K) ^ 3) / ε
def CL (K ε : ℝ) : ℝ := 4 * (836 * K) ^ 3 * (4 * (12 * K) ^ 3) / ε

include H hε hK1 in
/-- **the data near a cube.** -/
theorem near_sum [LamR] {δ₀ : ℝ} (hd : 0 < δ₀) (hx : P.p.xh 0 = δ₀) (l1 : (12 + CP K ε + CW K K₁) / (lamLo * (15 / 112000)) ≤ P.LL 0) (l2 : (CL K ε + 16 * CW K K₁) / (lamLo * δ₀ ^ 2 / 1200) ≤ P.LL 0) (z : Si M) :
    ∑ d ∈ univ.filter (fun d : Dat g => z ∈ sp d), aP P K₁ ε d * Real.exp ((K₁ + 1) * ((sp d).card : ℝ) * ((g.r : ℝ) + 1)) ≤ ε / (2 * (g.r : ℝ) + 3) ^ 3 := by
  have hK := H.Kb
  have h01 := H.L1 0 (Nat.zero_le _)
  have h11 := H.L1 1 H.N1
  obtain ⟨r1, r2, r3, r4, r5⟩ := r_le H
  have hCW : 0 ≤ CW K K₁ := by unfold CW; positivity
  have hCP : 0 ≤ CP K ε := by unfold CP; positivity
  have hCL : 0 ≤ CL K ε := by unfold CL; positivity
  set R3 : ℝ := (2 * (g.r : ℝ) + 3) ^ 3 with hR3
  have hR0 : 0 < R3 := by positivity
  rw [sum_filter, sum_dat]
  -- the size of the exponent
  have hW : ∀ S : ℝ, S ≤ (418 * K * P.LL 1) ^ 3 → 0 ≤ S → (K₁ + 1) * S * ((g.r : ℝ) + 1) ≤ CW K K₁ * P.LL 1 ^ 4 := fun S hS hS0 => by
    calc (K₁ + 1) * S * ((g.r : ℝ) + 1) ≤ (K₁ + 1) * (418 * K * P.LL 1) ^ 3 * (4 * K * P.LL 1) := mul_le_mul (mul_le_mul_of_nonneg_left hS (by linarith)) r4 (by positivity) (by positivity)
      _ = _ := by unfold CW; ring
  -- steps
  have s1 : ∀ b : Fin g.N, ∑ t : StD g b, (if z ∈ sp (dS b t) then aP P K₁ ε (dS b t) * Real.exp ((K₁ + 1) * ((sp (dS b t)).card : ℝ) * ((g.r : ℝ) + 1)) else 0) ≤ ε / (4 * R3) * (1 / 2) ^ ((b : ℕ) + 1) := by
    intro b
    set L := P.LL ((b : ℕ) + 1) with hL
    have hL0 : P.LL 0 ≤ L := LL_le H (Nat.zero_le _)
    have hL1 : P.LL 1 ≤ L := LL_le H (by omega)
    have hL1' : 1 ≤ L := h01.trans hL0
    have hbL : ((b : ℕ) : ℝ) + 1 ≤ 2 * L := by have := H.Lh ((b : ℕ) + 1) b.2; push_cast at this; linarith
    rw [← sum_filter]
    have t1 : ∀ t ∈ univ.filter (fun t : StD g b => z ∈ sp (dS b t)), aP P K₁ ε (dS b t) * Real.exp ((K₁ + 1) * ((sp (dS b t)).card : ℝ) * ((g.r : ℝ) + 1)) ≤ Real.exp (-(lamLo * (15 / 112000) * L ^ 16) + CW K K₁ * L ^ 4) := fun t _ => by
      rw [aP_S, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : gain P (dS b t) = lamLo * (15 / 56000) * L ^ 16 := by rw [gain_S]; unfold RPar.pk; ring
      have h4 := hW _ (sp_S H b t) (Nat.cast_nonneg _)
      have h5 : CW K K₁ * P.LL 1 ^ 4 ≤ CW K K₁ * L ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL1 4) hCW
      rw [h3]; linarith
    refine (sum_le_card_nsmul _ _ _ t1).trans ?_
    rw [nsmul_eq_mul]
    have t2 := near_S H z b
    have t3 : 17 * 125 ^ ((b : ℕ) + 1) * (418 * K * P.LL 1) ^ 3 * 2 ^ ((b : ℕ) + 1) * (4 * R3 / ε) ≤ Real.exp (lamLo * (15 / 112000) * L ^ 16 - CW K K₁ * L ^ 4) := by
      have a1 : (125 : ℝ) ^ ((b : ℕ) + 1) * 2 ^ ((b : ℕ) + 1) ≤ Real.exp (12 * L) := by
        rw [← mul_pow]
        have a2 : (125 * 2 : ℝ) ≤ Real.exp 6 := by
          have a3 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
          rw [a3]
          have a4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (125 * 2 : ℝ) ≤ 2.7 ^ 6 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) a4 6
        calc (125 * 2 : ℝ) ^ ((b : ℕ) + 1) ≤ Real.exp 6 ^ ((b : ℕ) + 1) := pow_le_pow_left₀ (by norm_num) a2 _
          _ = Real.exp (6 * (((b : ℕ) : ℝ) + 1)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      have a5 : 17 * (418 * K * P.LL 1) ^ 3 * (4 * R3 / ε) ≤ CP K ε * L ^ 6 := by
        have a6 : (418 * K * P.LL 1) ^ 3 ≤ (418 * K * L) ^ 3 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL1 (by positivity)) 3
        have a7 : R3 ≤ (6 * K * L) ^ 3 := pow_le_pow_left₀ (by positivity) (r5.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))) 3
        calc 17 * (418 * K * P.LL 1) ^ 3 * (4 * R3 / ε) ≤ 17 * (418 * K * L) ^ 3 * (4 * (6 * K * L) ^ 3 / ε) := mul_le_mul (mul_le_mul_of_nonneg_left a6 (by norm_num)) (div_le_div_of_nonneg_right (by linarith) hε.le) (by positivity) (by positivity)
          _ = _ := by unfold CP; ring
      have a8 : CP K ε * L ^ 6 ≤ Real.exp (CP K ε * L ^ 6) := by have := Real.add_one_le_exp (CP K ε * L ^ 6); linarith
      have a9 : (12 + CP K ε + CW K K₁) * L ^ 6 ≤ lamLo * (15 / 112000) * L ^ 16 := beat (by positivity) hL1' (l1.trans hL0) (by norm_num) (by linarith)
      have b1 : L ≤ L ^ 6 := le_self_pow₀ hL1' (by norm_num)
      have b2 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL1' (by norm_num)
      calc 17 * 125 ^ ((b : ℕ) + 1) * (418 * K * P.LL 1) ^ 3 * 2 ^ ((b : ℕ) + 1) * (4 * R3 / ε) = (125 ^ ((b : ℕ) + 1) * 2 ^ ((b : ℕ) + 1)) * (17 * (418 * K * P.LL 1) ^ 3 * (4 * R3 / ε)) := by ring
        _ ≤ Real.exp (12 * L) * Real.exp (CP K ε * L ^ 6) := mul_le_mul a1 (a5.trans a8) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (12 * L + CP K ε * L ^ 6) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    have t4 : Real.exp (-(lamLo * (15 / 112000) * L ^ 16) + CW K K₁ * L ^ 4) = (Real.exp (lamLo * (15 / 112000) * L ^ 16 - CW K K₁ * L ^ 4))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have t5 : 0 < Real.exp (lamLo * (15 / 112000) * L ^ 16 - CW K K₁ * L ^ 4) := Real.exp_pos _
    rw [t4]
    refine (mul_le_mul_of_nonneg_right t2 (inv_pos.2 t5).le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ t5]
    have t6 : ε / (4 * R3) * (1 / 2) ^ ((b : ℕ) + 1) * (17 * 125 ^ ((b : ℕ) + 1) * (418 * K * P.LL 1) ^ 3 * 2 ^ ((b : ℕ) + 1) * (4 * R3 / ε)) = 17 * 125 ^ ((b : ℕ) + 1) * (418 * K * P.LL 1) ^ 3 := by
      have e1 : (1 / 2 : ℝ) ^ ((b : ℕ) + 1) * 2 ^ ((b : ℕ) + 1) = 1 := by rw [← mul_pow]; norm_num
      have e2 : ε / (4 * R3) * (4 * R3 / ε) = 1 := by field_simp
      calc _ = 17 * 125 ^ ((b : ℕ) + 1) * (418 * K * P.LL 1) ^ 3 * ((1 / 2 : ℝ) ^ ((b : ℕ) + 1) * 2 ^ ((b : ℕ) + 1)) * (ε / (4 * R3) * (4 * R3 / ε)) := by ring
        _ = _ := by rw [e1, e2]; ring
    rw [← t6]
    exact mul_le_mul_of_nonneg_left t3 (by positivity)
  -- labels
  have s2 : ∑ u : A0Var M, (if z ∈ sp (dL g u) then aP P K₁ ε (dL g u) * Real.exp ((K₁ + 1) * ((sp (dL g u)).card : ℝ) * ((g.r : ℝ) + 1)) else 0) ≤ ε / (4 * R3) := by
    rw [← sum_filter]
    have t1 : ∀ u ∈ univ.filter (fun u : A0Var M => z ∈ sp (dL g u)), aP P K₁ ε (dL g u) * Real.exp ((K₁ + 1) * ((sp (dL g u)).card : ℝ) * ((g.r : ℝ) + 1)) ≤ Real.exp (-(lamLo * δ₀ ^ 2 / 1200 * P.LL 0 ^ 8) + 16 * CW K K₁ * P.LL 0 ^ 4) := fun u _ => by
      rw [aP_L, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : gain P (dL g u) = lamLo * δ₀ ^ 2 / 600 * P.LL 0 ^ 8 := by rw [gain_L, hx]; unfold RPar.Pw; ring
      have h4 := hW _ (sp_L H u) (Nat.cast_nonneg _)
      have h5 : CW K K₁ * P.LL 1 ^ 4 ≤ CW K K₁ * (2 * P.LL 0) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) r3 4) hCW
      have h6 : CW K K₁ * (2 * P.LL 0) ^ 4 = 16 * CW K K₁ * P.LL 0 ^ 4 := by ring
      rw [h3]; linarith
    refine (sum_le_card_nsmul _ _ _ t1).trans ?_
    rw [nsmul_eq_mul]
    have t2 := near_L H z
    have t5 : 0 < Real.exp (lamLo * δ₀ ^ 2 / 1200 * P.LL 0 ^ 8 - 16 * CW K K₁ * P.LL 0 ^ 4) := Real.exp_pos _
    have t4 : Real.exp (-(lamLo * δ₀ ^ 2 / 1200 * P.LL 0 ^ 8) + 16 * CW K K₁ * P.LL 0 ^ 4) = (Real.exp (lamLo * δ₀ ^ 2 / 1200 * P.LL 0 ^ 8 - 16 * CW K K₁ * P.LL 0 ^ 4))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have t3 : 4 * (418 * K * P.LL 1) ^ 3 * (4 * R3 / ε) ≤ Real.exp (lamLo * δ₀ ^ 2 / 1200 * P.LL 0 ^ 8 - 16 * CW K K₁ * P.LL 0 ^ 4) := by
      have a5 : 4 * (418 * K * P.LL 1) ^ 3 * (4 * R3 / ε) ≤ CL K ε * P.LL 0 ^ 6 := by
        have a6 : (418 * K * P.LL 1) ^ 3 ≤ (836 * K * P.LL 0) ^ 3 := pow_le_pow_left₀ (by positivity) (by nlinarith) 3
        have a7 : R3 ≤ (12 * K * P.LL 0) ^ 3 := pow_le_pow_left₀ (by positivity) r2 3
        calc 4 * (418 * K * P.LL 1) ^ 3 * (4 * R3 / ε) ≤ 4 * (836 * K * P.LL 0) ^ 3 * (4 * (12 * K * P.LL 0) ^ 3 / ε) := mul_le_mul (mul_le_mul_of_nonneg_left a6 (by norm_num)) (div_le_div_of_nonneg_right (by linarith) hε.le) (by positivity) (by positivity)
          _ = _ := by unfold CL; ring
      have a8 : CL K ε * P.LL 0 ^ 6 ≤ Real.exp (CL K ε * P.LL 0 ^ 6) := by have := Real.add_one_le_exp (CL K ε * P.LL 0 ^ 6); linarith
      have a9 : (CL K ε + 16 * CW K K₁) * P.LL 0 ^ 6 ≤ lamLo * δ₀ ^ 2 / 1200 * P.LL 0 ^ 8 := beat (by positivity) h01 l2 (by norm_num) (by linarith)
      have b2 : P.LL 0 ^ 4 ≤ P.LL 0 ^ 6 := pow_le_pow_right₀ h01 (by norm_num)
      exact (a5.trans a8).trans (Real.exp_le_exp.2 (by nlinarith))
    rw [t4]
    refine (mul_le_mul_of_nonneg_right t2 (inv_pos.2 t5).le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ t5]
    have t6 : ε / (4 * R3) * (4 * (418 * K * P.LL 1) ^ 3 * (4 * R3 / ε)) = 4 * (418 * K * P.LL 1) ^ 3 := by field_simp
    rw [← t6]
    exact mul_le_mul_of_nonneg_left t3 (by positivity)
  -- boxes
  have s3 : ∑ i : Fin 2, (if z ∈ sp (dB g i) then aP P K₁ ε (dB g i) * Real.exp ((K₁ + 1) * ((sp (dB g i)).card : ℝ) * ((g.r : ℝ) + 1)) else 0) ≤ 2 * (ε / (4 * R3)) := by
    have t1 : ∀ i : Fin 2, (if z ∈ sp (dB g i) then aP P K₁ ε (dB g i) * Real.exp ((K₁ + 1) * ((sp (dB g i)).card : ℝ) * ((g.r : ℝ) + 1)) else 0) ≤ ε / (4 * R3) := fun i => by
      split_ifs
      · rw [aP_B]
        unfold bet
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      · positivity
    refine (sum_le_sum fun i _ => t1 i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have s4 : ∑ b : Fin g.N, ε / (4 * R3) * (1 / 2 : ℝ) ^ ((b : ℕ) + 1) ≤ ε / (4 * R3) := by
    rw [← mul_sum]
    calc _ ≤ ε / (4 * R3) * 1 := mul_le_mul_of_nonneg_left (half_sum g.N) (by positivity)
      _ = _ := mul_one _
  have s5 : ε / (4 * R3) + ε / (4 * R3) + 2 * (ε / (4 * R3)) = ε / R3 := by field_simp; ring
  have s6 := (sum_le_sum fun b _ => s1 b).trans s4
  linarith

end Near

end PrP

end

end PaperLean
