import PaperPriB

/-!
# Prices of the components (`PriceC`), part C: the costs in numbers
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

/-- the numbers of the geometry. -/
structure Nm (P : RPar g) (K : ℝ) : Prop where
  rn : Rn P
  Kb : 100 ≤ K
  N1 : 1 ≤ g.N
  L1 : ∀ h, h ≤ g.N → 1 ≤ P.LL h
  Lm : ∀ i, P.LL i ≤ P.LL (i + 1)
  Ls : ∀ i, P.LL (i + 1) ≤ P.LL i + 1
  Lh : ∀ h, h ≤ g.N → P.LL 0 + h / 2 ≤ P.LL h
  up : ∀ h, h < g.N → (P.rh (h + 1) : ℝ) ≤ 2 * K * P.LL (h + 1)
  w : g.ρw = 4 * P.rh 1
  r : g.r = P.rh 1
  f : g.ρf = 2

theorem nm_ok [LamR] {P : RPar g} {A : RBase} {K cR η : ℝ} (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) (hK : 100 ≤ K) (hN : 1 ≤ g.N) : Nm P K := by
  have H1 := H.mono h0 h1
  have hL1 : ∀ h, h ≤ g.N → 1 ≤ P.LL h := fun h hh => GeP.LL_ge H1 hh
  have hbig : ∀ h, 100 ≤ P.rh h := by
    have h6 := H.rh_low 1 le_rfl hN
    have h7 : (100 : ℝ) ≤ P.rh 1 := le_trans (by nlinarith [hL1 1 hN]) h6
    have h8 : 100 ≤ P.rh 1 := by exact_mod_cast h7
    have h9 : 100 ≤ P.rh 0 := by rw [H.rh_zero.1]; exact h8
    intro h
    induction h with
    | zero => exact h9
    | succ h ih => exact ih.trans (H.rh_mono h)
  have hs : 1 / 2 ≤ Real.log (Real.sqrt 5) := by
    rw [Real.log_sqrt (by norm_num)]
    have h2 : 1 ≤ Real.log 5 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  refine ⟨⟨H.pav, hbig, fun h h2 h3 => ?_⟩, hK, hN, hL1, ScP.LL_mono H, FsP.LL_succ H1, fun h hh => ?_, fun h hh => H.rh_up (h + 1) (by omega) hh, ?_, H.rh_zero.2, H.ρf_eq⟩
  · have a1 := H.rh_up (h + 1) (by omega) h3
    have a2 := H.rh_low h h2 (by omega)
    have a3 := FsP.LL_succ H1 h
    have a4 := hL1 h (by omega)
    have a5 : (P.rh (h + 1) : ℝ) ≤ 4 * P.rh h := by nlinarith
    exact_mod_cast a5
  · rw [GeP.LL_eq H1 0, GeP.LL_eq H1 h]
    have h3 : ((g.N - 0 : ℕ) : ℝ) = ((g.N - h : ℕ) : ℝ) + h := by exact_mod_cast (show g.N - 0 = g.N - h + h by omega)
    rw [h3]
    have h4 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    nlinarith
  · rw [H.ρw_eq, H.rh_zero.2]

section Sizes

variable {P : RPar g} {K : ℝ} (H : Nm P K)

include H

theorem LL_le {i j : ℕ} (h : i ≤ j) : P.LL i ≤ P.LL j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (H.Lm _)

/-- the volume of the ball at the height `h`. -/
theorem vol_h [LamR] {h : ℕ} (hh : h < g.N) : (((2 * Rd P h + 1) ^ 3 : ℕ) : ℝ) ≤ (258 * K * P.LL (h + 1)) ^ 3 := by
  have h1 := H.up h hh
  have h2 : (100 : ℝ) ≤ P.rh (h + 1) := by exact_mod_cast H.rn.big (h + 1)
  have h3 := H.L1 (h + 1) hh
  have h4 := H.Kb
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  unfold Rd
  push_cast
  nlinarith

/-- the volume of a ball of radius `a rh 1`. -/
theorem vol_1 (a : ℕ) (R : ℕ) (hR : 2 * R + 1 ≤ a * P.rh 1) : (((2 * R + 1) ^ 3 : ℕ) : ℝ) ≤ (2 * a * K * P.LL 1) ^ 3 := by
  have h1 : (P.rh 1 : ℝ) ≤ 2 * K * P.LL 1 := H.up 0 H.N1
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have h2 : ((2 * R + 1 : ℕ) : ℝ) ≤ a * P.rh 1 := by exact_mod_cast hR
  push_cast at h2
  have h3 : (a : ℝ) * P.rh 1 ≤ a * (2 * K * P.LL 1) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg a)
  linarith

/-! ### data of a step -/

theorem S_nr [LamR] (b : Fin g.N) (t : StD g b) {h : ℕ} (hh : h ≤ (b : ℕ)) : ∃ c : Si (side M h), up M h c = up M ((b : ℕ) + 1) (tSit g b t) ∧ Nr (Rd P h) (fT (dS b t) (g.N - h) h) {c} := by
  have h1 := fT_nr H.rn b t (tSit g b t) (bth_nr H.rn b.2 t) ((b : ℕ) - h) (by omega)
  have e : (b : ℕ) - ((b : ℕ) - h) = h := by omega
  rw [e] at h1
  exact h1

theorem S_cN [LamR] (b : Fin g.N) (t : StD g b) (h : ℕ) (hh : h ≤ g.N) : cN (dS b t) h ≤ if h ≤ (b : ℕ) then (258 * K * P.LL ((b : ℕ) + 1)) ^ 3 else 0 := by
  unfold cN
  split_ifs with h1
  · obtain ⟨c, _, h2⟩ := S_nr H b t h1
    have h3 : (((fT (dS b t) (g.N - h) h).card : ℕ) : ℝ) ≤ (((2 * Rd P h + 1) ^ 3 : ℕ) : ℝ) := by
      have := Nr_card h2
      rw [card_singleton, one_mul] at this
      exact_mod_cast this
    refine h3.trans ((vol_h H (by have := b.2; omega)).trans ?_)
    have h4 := LL_le H (show h + 1 ≤ (b : ℕ) + 1 by omega)
    have h5 := H.L1 (h + 1) (by have := b.2; omega)
    have h6 := H.Kb
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h4 (by positivity)) 3
  · rw [fT_above b t _ h (by omega), card_empty, Nat.cast_zero]

theorem S_foot [LamR] (b : Fin g.N) (t : StD g b) (j : ℕ) : Nr (Rd P 0 + g.ρw + j) (enl (footD g (dS b t)) j) {up M ((b : ℕ) + 1) (tSit g b t)} := by
  obtain ⟨c, h1, h2⟩ := S_nr H b t (Nat.zero_le _)
  have h3 : (c : Si M) = up M ((b : ℕ) + 1) (tSit g b t) := h1
  rw [footD_step, ← h3]
  exact Nr_enl (Nr_enl h2 _) _

theorem S_card [LamR] (b : Fin g.N) (t : StD g b) : ((footD g (dS b t)).card : ℝ) ≤ (258 * K * P.LL 1) ^ 3 := by
  have h1 := S_foot H b t 0
  have h2 : footD g (dS b t) ⊆ enl (footD g (dS b t)) 0 := SbP.sub_enl _ _
  have h3 := (card_le_card h2).trans (Nr_card h1)
  rw [card_singleton, one_mul] at h3
  have h4 := vol_1 H 129 (Rd P 0 + g.ρw + 0) (by have h := H.rn.big 1; have e : Rd P 0 = 60 * P.rh 1 := rfl; rw [H.w, e]; omega)
  refine le_trans (by exact_mod_cast h3) (h4.trans (le_of_eq ?_))
  norm_num

/-- the cost of a datum of a step. -/
theorem S_cst [LamR] (b : Fin g.N) (t : StD g b) : cst P (dS b t) ≤ 258 * (258 * K) ^ 3 * P.LL ((b : ℕ) + 1) ^ 11 := by
  have hb := b.2
  set L := P.LL ((b : ℕ) + 1) with hL
  have hK := H.Kb
  have hL0 : P.LL 0 ≤ L := LL_le H (Nat.zero_le _)
  have hL1 : P.LL 1 ≤ L := LL_le H (by omega)
  have h01 := H.L1 0 (Nat.zero_le _)
  have h11 := H.L1 1 H.N1
  have hL1' : 1 ≤ L := h01.trans hL0
  have hbL : ((b : ℕ) : ℝ) + 1 ≤ 2 * L := by
    have := H.Lh ((b : ℕ) + 1) hb
    push_cast at this
    linarith
  have q0 : 0 ≤ (258 * K) ^ 3 := by positivity
  have t1 : (1 + 4 * P.LL 0) * ((footD g (dS b t)).card : ℝ) ≤ (5 * L) * ((258 * K) ^ 3 * L ^ 3) := by
    refine mul_le_mul (by linarith) ((S_card H b t).trans ?_) (Nat.cast_nonneg _) (by linarith)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL1 (by positivity)) 3
  have t2 : P.Pw ^ 2 * cN (dS b t) 0 ≤ L ^ 8 * ((258 * K) ^ 3 * L ^ 3) := by
    have h1 := S_cN H b t 0 (Nat.zero_le _)
    rw [if_pos (Nat.zero_le _), mul_pow] at h1
    refine mul_le_mul ?_ h1 (Nat.cast_nonneg _) (by positivity)
    unfold RPar.Pw
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by linarith) hL0 _
  have t3 : ∑ h ∈ range g.N, P.LL (h + 1) * (125 * cN (dS b t) h + cN (dS b t) (h + 1)) ≤ 2 * L * (L * (126 * ((258 * K) ^ 3 * L ^ 3))) := by
    have h1 : ∀ h ∈ range g.N, P.LL (h + 1) * (125 * cN (dS b t) h + cN (dS b t) (h + 1)) ≤ if h ≤ (b : ℕ) then L * (126 * ((258 * K) ^ 3 * L ^ 3)) else 0 := by
      intro h hh
      have hh := mem_range.1 hh
      have a1 := S_cN H b t h hh.le
      have a2 := S_cN H b t (h + 1) hh
      have a3 := H.L1 (h + 1) hh
      split_ifs with h2
      · rw [if_pos h2, mul_pow] at a1
        have a4 : cN (dS b t) (h + 1) ≤ (258 * K) ^ 3 * L ^ 3 := by
          split_ifs at a2
          · rwa [mul_pow] at a2
          · exact a2.trans (by positivity)
        have a5 : 0 ≤ cN (dS b t) h := Nat.cast_nonneg _
        have a6 : 0 ≤ cN (dS b t) (h + 1) := Nat.cast_nonneg _
        exact mul_le_mul (LL_le H (by omega)) (by linarith) (by positivity) (by linarith)
      · rw [if_neg h2] at a1
        rw [if_neg (by omega)] at a2
        have a5 : 0 ≤ cN (dS b t) h := Nat.cast_nonneg _
        have a6 : 0 ≤ cN (dS b t) (h + 1) := Nat.cast_nonneg _
        have a7 : 125 * cN (dS b t) h + cN (dS b t) (h + 1) = 0 := by linarith
        rw [a7, mul_zero]
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : ((range g.N).filter fun h => h ≤ (b : ℕ)).card ≤ (b : ℕ) + 1 := by
      refine (card_le_card (t := range ((b : ℕ) + 1)) fun h hh => mem_range.2 ?_).trans (le_of_eq (card_range _))
      have := (mem_filter.1 hh).2; omega
    have h3 : (((range g.N).filter fun h => h ≤ (b : ℕ)).card : ℝ) ≤ ((b : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    exact h3.trans hbL
  unfold cst
  have p4 : L ^ 4 ≤ L ^ 11 := pow_le_pow_right₀ hL1' (by norm_num)
  have p5 : L ^ 5 ≤ L ^ 11 := pow_le_pow_right₀ hL1' (by norm_num)
  have e1 : (5 * L) * ((258 * K) ^ 3 * L ^ 3) = 5 * (258 * K) ^ 3 * L ^ 4 := by ring
  have e2 : L ^ 8 * ((258 * K) ^ 3 * L ^ 3) = (258 * K) ^ 3 * L ^ 11 := by ring
  have e3 : 2 * L * (L * (126 * ((258 * K) ^ 3 * L ^ 3))) = 252 * (258 * K) ^ 3 * L ^ 5 := by ring
  have f1 : 5 * (258 * K) ^ 3 * L ^ 4 ≤ 5 * (258 * K) ^ 3 * L ^ 11 := mul_le_mul_of_nonneg_left p4 (by positivity)
  have f2 : 252 * (258 * K) ^ 3 * L ^ 5 ≤ 252 * (258 * K) ^ 3 * L ^ 11 := mul_le_mul_of_nonneg_left p5 (by positivity)
  rw [e1] at t1
  rw [e2] at t2
  rw [e3] at t3
  linarith

/-! ### failed labels -/

theorem L_nr (u : A0Var M) (j : ℕ) : Nr (2 + g.ρw + j) (enl (footD g (dL g u)) j) {own u} := by
  rw [footD_lab, H.f]
  have h1 : Nr 0 ({own u} : Finset (Si M)) {own u} := fun x hx => ⟨own u, mem_singleton_self _, by rw [mem_singleton.1 hx, MiP.dT_self]⟩
  have h2 := Nr_enl (Nr_enl (Nr_enl h1 2) g.ρw) j
  exact Nr_mono h2 (Subset.refl _) (by omega)

theorem L_card [LamR] (u : A0Var M) : ((footD g (dL g u)).card : ℝ) ≤ (258 * K * P.LL 1) ^ 3 := by
  have h1 := L_nr H u 0
  have h2 : footD g (dL g u) ⊆ enl (footD g (dL g u)) 0 := SbP.sub_enl _ _
  have h3 := (card_le_card h2).trans (Nr_card h1)
  rw [card_singleton, one_mul] at h3
  have h4 := vol_1 H 129 (2 + g.ρw + 0) (by have h := H.rn.big 1; rw [H.w]; omega)
  refine le_trans (by exact_mod_cast h3) (h4.trans (le_of_eq ?_))
  norm_num

/-- the cost of a failed label. -/
theorem L_cst [LamR] (u : A0Var M) : cst P (dL g u) ≤ 5 * (516 * K) ^ 3 * P.LL 0 ^ 4 := by
  have h0 : ∀ h, cN (dL g u) h = 0 := fun h => by unfold cN; rw [fT_lab, card_empty, Nat.cast_zero]
  have h01 := H.L1 0 (Nat.zero_le _)
  have h11 := H.L1 1 H.N1
  have h1 : P.LL 1 ≤ 2 * P.LL 0 := by have := H.Ls 0; linarith
  have hK := H.Kb
  unfold cst
  simp only [h0, mul_zero, add_zero, sum_const_zero]
  calc (1 + 4 * P.LL 0) * ((footD g (dL g u)).card : ℝ) ≤ (5 * P.LL 0) * (258 * K * (2 * P.LL 0)) ^ 3 := by
        refine mul_le_mul (by linarith) ((L_card H u).trans ?_) (Nat.cast_nonneg _) (by linarith)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity)) 3
    _ = _ := by ring

/-! ### boxes -/

/-- the cubes that a box meets. -/
def Tb' (g : Geom M κ) (i : Fin 2) : Finset (Si M) := (g.bx i g.N).image (up M g.N)

theorem B_nr [LamR] (i : Fin 2) {h : ℕ} (hh : h ≤ g.N) : Nr (Rd P h) (fT (dB g i) (g.N - h) h) (univ.filter fun y : Si (side M h) => up M h y ∈ Tb' g i) := by
  have h1 := fT_nr_box H.rn i (Tb' g i) (fun x hx => mem_image_of_mem _ hx) (g.N - h) (by omega)
  have e : g.N - (g.N - h) = h := by omega
  rw [e] at h1
  exact h1

theorem B_top [LamR] (i : Fin 2) (h : ℕ) (hh : h = g.N) : ((fT (dB g i) (g.N - h) h).card : ℕ) ≤ 125 ^ h * (Tb' g i).card := by
  subst hh
  rw [← card_up (Tb' g i) g.N]
  refine card_le_card fun x hx => mem_flt.2 ⟨mem_univ _, ?_⟩
  have h1 : fT (dB g i) (g.N - g.N) g.N = g.bx i g.N := by rw [Nat.sub_self]; rfl
  rw [h1] at hx
  exact mem_image_of_mem _ hx

theorem B_cN [LamR] (i : Fin 2) {v : ℕ} (hv : (Tb' g i).card ≤ v) (h : ℕ) (hh : h ≤ g.N) : cN (dB g i) h ≤ v * 125 ^ h * (258 * K * P.LL g.N) ^ 3 := by
  have hK := H.Kb
  have hLN := H.L1 g.N le_rfl
  unfold cN
  rcases Nat.lt_or_ge h g.N with h1 | h1
  · have h2 := Nr_card (B_nr H i hh)
    rw [card_up] at h2
    have h3 : (((fT (dB g i) (g.N - h) h).card : ℕ) : ℝ) ≤ (125 ^ h * ((Tb' g i).card : ℝ)) * (((2 * Rd P h + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h2
    refine h3.trans ?_
    have h4 : (((2 * Rd P h + 1) ^ 3 : ℕ) : ℝ) ≤ (258 * K * P.LL g.N) ^ 3 := (vol_h H h1).trans (pow_le_pow_left₀ (by have := H.L1 (h + 1) h1; positivity) (mul_le_mul_of_nonneg_left (LL_le H h1) (by positivity)) 3)
    have h5 : ((Tb' g i).card : ℝ) ≤ v := by exact_mod_cast hv
    calc _ ≤ (125 ^ h * (v : ℝ)) * (258 * K * P.LL g.N) ^ 3 := mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) h4 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  · have h2 := B_top H i h (by omega)
    have h3 : (((fT (dB g i) (g.N - h) h).card : ℕ) : ℝ) ≤ 125 ^ h * ((Tb' g i).card : ℝ) := by exact_mod_cast h2
    have h5 : ((Tb' g i).card : ℝ) ≤ v := by exact_mod_cast hv
    have h6 : (1 : ℝ) ≤ (258 * K * P.LL g.N) ^ 3 := one_le_pow₀ (by nlinarith)
    calc _ ≤ 125 ^ h * (v : ℝ) := h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      _ = v * 125 ^ h * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

theorem B_foot [LamR] (i : Fin 2) (j : ℕ) : Nr (Rd P 0 + g.ρw + j) (enl (footD g (dB g i)) j) (Tb' g i) := by
  have h1 := B_nr H i (Nat.zero_le _)
  rw [footD_box]
  refine Nr_enl (Nr_enl ?_ _) _
  intro x hx
  obtain ⟨z, hz, h2⟩ := h1 x hx
  exact ⟨z, (mem_flt.1 hz).2, h2⟩

theorem B_card [LamR] (i : Fin 2) {v : ℕ} (hv : (Tb' g i).card ≤ v) (j a : ℕ) (hj : 2 * (Rd P 0 + g.ρw + j) + 1 ≤ a * P.rh 1) : ((enl (footD g (dB g i)) j).card : ℝ) ≤ v * (2 * a * K * P.LL 1) ^ 3 := by
  have h3 := Nr_card (B_foot H i j)
  have h4 := vol_1 H a (Rd P 0 + g.ρw + j) hj
  have h5 : ((Tb' g i).card : ℝ) ≤ v := by exact_mod_cast hv
  calc ((enl (footD g (dB g i)) j).card : ℝ) ≤ ((Tb' g i).card : ℝ) * (((2 * (Rd P 0 + g.ρw + j) + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h3
    _ ≤ _ := mul_le_mul h5 h4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- the cost of a box. -/
theorem B_cst [LamR] (i : Fin 2) {v : ℕ} (hv : (Tb' g i).card ≤ v) : cst P (dB g i) ≤ 10 * (258 * K) ^ 3 * (v * 125 ^ g.N * P.LL g.N ^ 11) := by
  have hK := H.Kb
  set L := P.LL g.N with hL
  have hL0 : P.LL 0 ≤ L := LL_le H (Nat.zero_le _)
  have hL1 : P.LL 1 ≤ L := LL_le H H.N1
  have h01 := H.L1 0 (Nat.zero_le _)
  have h11 := H.L1 1 H.N1
  have hL1' : 1 ≤ L := h01.trans hL0
  have hNL : (g.N : ℝ) ≤ 2 * L := by have := H.Lh g.N le_rfl; linarith
  have q0 : 0 ≤ (258 * K) ^ 3 := by positivity
  have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hp : (1 : ℝ) ≤ 125 ^ g.N := one_le_pow₀ (by norm_num)
  have t1 : (1 + 4 * P.LL 0) * ((footD g (dB g i)).card : ℝ) ≤ (5 * L) * (v * ((258 * K) ^ 3 * L ^ 3)) := by
    refine mul_le_mul (by linarith) ?_ (Nat.cast_nonneg _) (by linarith)
    have h1 := B_card H i hv 0 129 (by have h := H.rn.big 1; have e : Rd P 0 = 60 * P.rh 1 := rfl; rw [H.w, e]; omega)
    have h2 : ((footD g (dB g i)).card : ℝ) ≤ ((enl (footD g (dB g i)) 0).card : ℝ) := by exact_mod_cast card_le_card (SbP.sub_enl _ _)
    refine h2.trans (h1.trans (mul_le_mul_of_nonneg_left ?_ v0))
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : 2 * ((129 : ℕ) : ℝ) * K * P.LL 1 = 258 * K * P.LL 1 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left hL1 (by positivity)
  have t2 : P.Pw ^ 2 * cN (dB g i) 0 ≤ L ^ 8 * (v * ((258 * K) ^ 3 * L ^ 3)) := by
    have h1 := B_cN H i hv 0 (Nat.zero_le _)
    rw [pow_zero, mul_one, mul_pow] at h1
    refine mul_le_mul ?_ h1 (Nat.cast_nonneg _) (by positivity)
    unfold RPar.Pw
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by linarith) hL0 _
  have t3 : ∑ h ∈ range g.N, P.LL (h + 1) * (125 * cN (dB g i) h + cN (dB g i) (h + 1)) ≤ 2 * L * (L * (2 * (v * 125 ^ g.N * ((258 * K) ^ 3 * L ^ 3)))) := by
    have h1 : ∀ h ∈ range g.N, P.LL (h + 1) * (125 * cN (dB g i) h + cN (dB g i) (h + 1)) ≤ L * (2 * (v * 125 ^ g.N * ((258 * K) ^ 3 * L ^ 3))) := by
      intro h hh
      have hh := mem_range.1 hh
      have a1 := B_cN H i hv h hh.le
      have a2 := B_cN H i hv (h + 1) hh
      have a3 := H.L1 (h + 1) hh
      rw [mul_pow] at a1 a2
      have a5 : 0 ≤ cN (dB g i) h := Nat.cast_nonneg _
      have a6 : 0 ≤ cN (dB g i) (h + 1) := Nat.cast_nonneg _
      have a7 : (125 : ℝ) ^ (h + 1) ≤ 125 ^ g.N := pow_le_pow_right₀ (by norm_num) hh
      have a8 : (v : ℝ) * 125 ^ (h + 1) * ((258 * K) ^ 3 * L ^ 3) ≤ v * 125 ^ g.N * ((258 * K) ^ 3 * L ^ 3) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a7 v0) (by positivity)
      have a9 : 125 * ((v : ℝ) * 125 ^ h * ((258 * K) ^ 3 * L ^ 3)) = v * 125 ^ (h + 1) * ((258 * K) ^ 3 * L ^ 3) := by rw [pow_succ]; ring
      refine mul_le_mul (LL_le H hh) ?_ (by positivity) (by linarith)
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hNL (by positivity)
  unfold cst
  set V : ℝ := v * 125 ^ g.N with hV
  have hvV : (v : ℝ) ≤ V := by rw [hV]; nlinarith
  have hV0 : 0 ≤ V := by positivity
  have p4 : L ^ 4 ≤ L ^ 11 := pow_le_pow_right₀ hL1' (by norm_num)
  have p5 : L ^ 5 ≤ L ^ 11 := pow_le_pow_right₀ hL1' (by norm_num)
  have f1 : (5 * L) * (v * ((258 * K) ^ 3 * L ^ 3)) ≤ 5 * (258 * K) ^ 3 * (V * L ^ 11) := by
    calc (5 * L) * (v * ((258 * K) ^ 3 * L ^ 3)) = 5 * (258 * K) ^ 3 * (v * L ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hvV p4 (by positivity) hV0) (by positivity)
  have f2 : L ^ 8 * (v * ((258 * K) ^ 3 * L ^ 3)) ≤ (258 * K) ^ 3 * (V * L ^ 11) := by
    calc L ^ 8 * (v * ((258 * K) ^ 3 * L ^ 3)) = (258 * K) ^ 3 * (v * L ^ 11) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvV (by positivity)) q0
  have f3 : 2 * L * (L * (2 * (V * ((258 * K) ^ 3 * L ^ 3)))) ≤ 4 * (258 * K) ^ 3 * (V * L ^ 11) := by
    calc 2 * L * (L * (2 * (V * ((258 * K) ^ 3 * L ^ 3)))) = 4 * (258 * K) ^ 3 * (V * L ^ 5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p5 hV0) (by positivity)
  linarith

end Sizes

end PrP

end

end PaperLean
