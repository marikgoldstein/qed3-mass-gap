import PaperOneE

/-!
# The density of one structure, assembly, part F: the integrand at given held variables, integers and live labels
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace OsP

section Integrand

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (K : ℝ) (n : ℕ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (σ : Fam g) (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1)

/-- the kernel of a step, typed by the heights. -/
theorem kr_h {i : ℕ} (Z : Yy (side M (i + 1))) (y : Yy (side M i)) (S : Finset (Si (side M i))) : kr (n := side M i) Z y = (∏ y₁ ∈ S, (Real.pi⁻¹ * Real.exp (-kerX (n := side M i) y Z y₁))) * ∏ y₁ ∈ univ \ S, (Real.pi⁻¹ * Real.exp (-kerX (n := side M i) y Z y₁)) :=
  kr_split (n := side M i) Z y S

/-- the observables of a family. -/
def Xm (F : Pl (5 * side M n) → ℝ) : ℂ := ∏ i ∈ (Str.joinF σ).mks, X i F
/-- the integers of the components. -/
abbrev Lf : Type := ∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1} → ℤ
/-- the factors with integers. -/
def Bz [LamR] (l : Lf n σ) : ℂ := ∏ c : ↥σ, P.zC n c.1 y (seI (w c) (l c)) K X

/-- the statements `FactS`, `TopSum`, `WinEq` at one family. -/
structure At [LamR] (P : RPar g) (K : ℝ) (n : ℕ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (σ : Fam g) (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1) (v : ∀ i : Fin (n + 1), LX (i : ℕ) (HO σ i)) : Prop where
  s1 : ∀ h, h < n → P.thS K h (RRs (Str.joinF σ) (h + 1)) (Dps (Str.joinF σ) (h + 1)) ((Str.joinF σ).t h) (Ya P n σ y w v (h + 1)) (Ya P n σ y w v h) = tP P K n σ y w h * P.wnS K h (HO σ h) (Ya P n σ y w v (h + 1)) (Ya P n σ y w v h)
  s2 : ∀ h, h ≤ n → ∏ y₁ ∈ RR σ h, (Real.pi⁻¹ * Real.exp (-kerX (n := side M h) (Ya P n σ y w v h) (Ya P n σ y w v (h + 1)) y₁)) = kP P n σ y w h
  t1 : tTop P K n (Str.joinF σ) (Xm n X σ) (Ya P n σ y w v (n + 1)) (Ya P n σ y w v n) = ((e0 P n * topE P σ (n + 1) (Ya P n σ y w v (n + 1)) * P.wnS K n (HO σ n) (Ya P n σ y w v (n + 1)) (Ya P n σ y w v n) : ℝ) : ℂ) * ∑' l, Bz P K n X σ y w l
  t2 : TTop P K n (Str.joinF σ) (Xm n X σ) (Ya P n σ y w v (n + 1)) (Ya P n σ y w v n) = ENNReal.ofReal (e0 P n * topE P σ (n + 1) (Ya P n σ y w v (n + 1)) * P.wnS K n (HO σ n) (Ya P n σ y w v (n + 1)) (Ya P n σ y w v n)) * ∑' l, ‖Bz P K n X σ y w l‖ₑ

variable {P K n X σ y w} {q : ∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)} {v : ∀ i : Fin (n + 1), LX (i : ℕ) (HO σ i)}

variable [LamR]
variable (hq : ∀ h : Fin (n + 1), exH (q h) = glu n σ w h) (hA : At P K n X σ y w v)
  (hW : ∀ i, i < n + 1 → ∀ (y : Yy (side M i)) (p : HX i (HO σ i) × LX i (HO σ i)), P.wnG i (HO σ i) y (exL p.2) ≠ 0 → P.wnS K i (HO σ i) (P.cnX i (HO σ i) y p) y = 1)

include hq hA hW

theorem gg_lt {i : ℕ} (hi : i < n) : gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) =
    (cst P i (RR σ i) : ℂ) * ((tP P K n σ y w i * kP P n σ y w i : ℝ) : ℂ) * ((bT P n σ y w (q := q) (v := v) i : ℝ) : ℂ) := by
  have hk := kr_h (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i) (RR σ i)
  rw [hA.s2 i (by omega)] at hk
  rw [gg_eq _ hq (by omega), bT_eq hq (by omega), th_lt P K n _ _ hi, hk]
  show (cst P i (RR σ i) : ℂ) * (((P.thS K i (RRs (Str.joinF σ) (i + 1)) (Dps (Str.joinF σ) (i + 1)) ((Str.joinF σ).t i) (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i) : ℝ) : ℂ) * _ * _) = _
  rw [hA.s1 i hi]
  exact alg1 _ _ _ _ _ _ (win_mul hW hq (by omega))

theorem GG_lt {i : ℕ} (hi : i < n) : GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) =
    ENNReal.ofReal (cst P i (RR σ i)) * ‖((tP P K n σ y w i * kP P n σ y w i : ℝ) : ℂ)‖ₑ * ENNReal.ofReal (bT P n σ y w (q := q) (v := v) i) := by
  have hk := kr_h (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i) (RR σ i)
  rw [hA.s2 i (by omega)] at hk
  rw [GG_eq _ hq (by omega), bT_eq hq (by omega), Th_lt P K n _ _ hi, hk]
  show ENNReal.ofReal (cst P i (RR σ i)) * (‖((P.thS K i (RRs (Str.joinF σ) (i + 1)) (Dps (Str.joinF σ) (i + 1)) ((Str.joinF σ).t i) (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i) : ℝ) : ℂ)‖ₑ * _ * _) = _
  rw [hA.s1 i hi]
  exact alg2 (win_mul hW hq (by omega)) (wnS_nn _ _) (kP_nn i) (wnG_nn _ _)

theorem gg_n : gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) n (Ya P n σ y w v n) (Ta n σ q v n) =
    (cst P n (RR σ n) : ℂ) * ((e0 P n : ℂ) * (∑' l, Bz P K n X σ y w l) * (kP P n σ y w n : ℂ)) * ((bT P n σ y w (q := q) (v := v) n : ℝ) : ℂ) * (topE P σ (n + 1) (Ya P n σ y w v (n + 1)) : ℂ) := by
  have hk := kr_h (Ya P n σ y w v (n + 1)) (Ya P n σ y w v n) (RR σ n)
  rw [hA.s2 n le_rfl] at hk
  rw [gg_eq _ hq (by omega), bT_eq hq (by omega), th_n, hk]
  refine Eq.trans ?_ (alg3 _ _ _ _ _ _ _ _ (win_mul hW hq (by omega)))
  exact congrArg (fun z : ℂ => (cst P n (RR σ n) : ℂ) * (z * _ * _)) hA.t1

theorem GG_n : GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) n (Ya P n σ y w v n) (Ta n σ q v n) =
    ENNReal.ofReal (cst P n (RR σ n)) * (ENNReal.ofReal (e0 P n) * (∑' l, ‖Bz P K n X σ y w l‖ₑ) * ENNReal.ofReal (kP P n σ y w n)) * ENNReal.ofReal (bT P n σ y w (q := q) (v := v) n) * ENNReal.ofReal (topE P σ (n + 1) (Ya P n σ y w v (n + 1))) := by
  have hk := kr_h (Ya P n σ y w v (n + 1)) (Ya P n σ y w v n) (RR σ n)
  rw [hA.s2 n le_rfl] at hk
  rw [GG_eq _ hq (by omega), bT_eq hq (by omega), Th_n, hk]
  refine Eq.trans ?_ (alg4 _ (win_mul hW hq (by omega)) (Real.exp_pos _).le (Real.exp_pos _).le (wnS_nn _ _) (kP_nn n) (wnG_nn _ _))
  exact congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (cst P n (RR σ n)) * (z * _ * _)) hA.t2

omit hA hW in
theorem Bv_Ya : Bv P σ (n + 1) y (zp σ (q, v)) = (∏ i ∈ range (n + 1), bT P n σ y w (q := q) (v := v) i) * topE P σ (n + 1) (Ya P n σ y w v (n + 1)) := by
  have h1 : Bv P σ (n + 1) y (zp σ (q, v)) = (∏ i ∈ range (n + 1), brT P σ (n + 1) i (Pa P n σ y q v i) (Ta n σ q v i)) * topE P σ (n + 1) (Pa P n σ y q v (n + 1)) := rfl
  rw [h1, Pa_Ya hq _ le_rfl]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [Pa_Ya hq i (by have := mem_range.1 hi; omega)]
  rfl

/-- **the integrand of the chain** is a constant, times the sum over the integers of the product of the factors of the components, times the factors of the components without integers, times the live factor. -/
theorem prP_gg : prP (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) (n + 1)) (t00 (HO σ)) (n + 1) (gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1)) (fun _ => 1) y (zp σ (q, v)) =
    (((∏ h ∈ range (n + 1), cst P h (RR σ h)) * e0 P n : ℝ) : ℂ) * ((∑' l, Bz P K n X σ y w l) * (Dt P K n σ y w : ℂ)) * ((Bv P σ (n + 1) y (zp σ (q, v)) : ℝ) : ℂ) := by
  have h1 : prP (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) (n + 1)) (t00 (HO σ)) (n + 1) (gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1)) (fun _ => 1) y (zp σ (q, v)) =
      (∏ i ∈ range (n + 1), gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Pa P n σ y q v i) (Ta n σ q v i)) * 1 := rfl
  have h2 : ∏ i ∈ range (n + 1), gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Pa P n σ y q v i) (Ta n σ q v i) =
      ∏ i ∈ range (n + 1), gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) := prod_congr rfl fun i hi => by rw [Pa_Ya hq i (by have := mem_range.1 hi; omega)]
  have h3 : ∏ i ∈ range n, gg P (HO σ) (RR σ) (th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) =
      ∏ i ∈ range n, ((cst P i (RR σ i) : ℂ) * ((tP P K n σ y w i * kP P n σ y w i : ℝ) : ℂ) * ((bT P n σ y w (q := q) (v := v) i : ℝ) : ℂ)) := prod_congr rfl fun i hi => gg_lt hq hA hW (mem_range.1 hi)
  rw [h1, h2, prod_range_succ, h3, gg_n hq hA hW, prod_mul_distrib, prod_mul_distrib, Bv_Ya hq]
  unfold Dt
  rw [prod_range_succ (fun h => cst P h (RR σ h)), prod_range_succ (fun h => kP P n σ y w h), prod_range_succ (fun i => bT P n σ y w i)]
  push_cast
  rw [prod_mul_distrib]
  ring

theorem prP_GG (he : ∀ i, 0 ≤ P.p.eh i) : prP (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) (n + 1)) (t00 (HO σ)) (n + 1) (GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1)) (fun _ => 1) y (zp σ (q, v)) =
    ENNReal.ofReal ((∏ h ∈ range (n + 1), cst P h (RR σ h)) * e0 P n) * ((∑' l, ‖Bz P K n X σ y w l‖ₑ) * ‖(Dt P K n σ y w : ℂ)‖ₑ) * ENNReal.ofReal (Bv P σ (n + 1) y (zp σ (q, v))) := by
  have h1 : prP (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) (n + 1)) (t00 (HO σ)) (n + 1) (GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1)) (fun _ => 1) y (zp σ (q, v)) =
      (∏ i ∈ range (n + 1), GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Pa P n σ y q v i) (Ta n σ q v i)) * 1 := rfl
  have h2 : ∏ i ∈ range (n + 1), GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Pa P n σ y q v i) (Ta n σ q v i) =
      ∏ i ∈ range (n + 1), GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) := prod_congr rfl fun i hi => by rw [Pa_Ya hq i (by have := mem_range.1 hi; omega)]
  have h3 : ∏ i ∈ range n, GG' P (HO σ) (RR σ) (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) =
      ∏ i ∈ range n, (ENNReal.ofReal (cst P i (RR σ i)) * ‖((tP P K n σ y w i * kP P n σ y w i : ℝ) : ℂ)‖ₑ * ENNReal.ofReal (bT P n σ y w (q := q) (v := v) i)) := prod_congr rfl fun i hi => GG_lt hq hA hW (mem_range.1 hi)
  have hb : ∀ i, 0 ≤ bT P n σ y w (q := q) (v := v) i := fun i => brT_nn P σ _ _ _ _
  have h4 : ‖(Dt P K n σ y w : ℂ)‖ₑ = (∏ i ∈ range n, ‖((tP P K n σ y w i * kP P n σ y w i : ℝ) : ℂ)‖ₑ) * ENNReal.ofReal (kP P n σ y w n) := by
    rw [← en_prod, ← RpP.en_real (kP_nn n), ← enorm_mul]
    congr 1
    unfold Dt
    rw [prod_range_succ (fun h => kP P n σ y w h)]
    push_cast
    rw [prod_mul_distrib]
    ring
  rw [h1, h2, prod_range_succ, h3, GG_n hq hA hW, prod_mul_distrib, prod_mul_distrib, Bv_Ya hq, h4, ENNReal.ofReal_mul (prod_nonneg fun i _ => cst_nn he _ _), ENNReal.ofReal_mul (prod_nonneg fun i _ => hb i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => cst_nn he _ _), ENNReal.ofReal_prod_of_nonneg (fun i _ => hb i), prod_range_succ (fun h => ENNReal.ofReal (cst P h (RR σ h))), prod_range_succ (fun i => ENNReal.ofReal (bT P n σ y w i))]
  ring

end Integrand

end OsP

end

end PaperLean
