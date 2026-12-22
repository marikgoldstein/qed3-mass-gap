import PaperOneB
import PaperSumProof

/-!
# The density of one structure, assembly, part C: the factors of the steps
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace OsP

section Win

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

theorem Theta_win [LamR] {K : ℝ} (chi : El (side M h) → ℝ) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (W' : Finset (El (side M h)) → ℝ) (Rm : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (ht : ((g.p h).geo Rm).IsStr t)
    (h0 : ((g.p h).geo Rm).Theta (P.numS K h chi Y Y' W') t ≠ 0) : P.wnS K h (hold (g.p h) Rm t) Y Y' = 1 := by
  have h1 := ((Geo.edge _ _ ((g.p h).geo Rm) (P.numS K h chi Y Y' W') t ht).1 h0).2
  refine prod_eq_one fun x hx => ?_
  have h2 : (g.p h).pav x ∉ ((g.p h).geo Rm).rem' t.1 t.2.1 t.2.2 := fun h' => (mem_sdiff.1 hx).2 ((SbP.mem_hold _ _ _ _).2 h')
  have h3 : ∏ x' ∈ univ.filter (fun x' => (g.p h).pav x' = (g.p h).pav x), P.winL h (K ^ 2 * P.pk (h + 1)) Y Y' x' ≠ 0 := h1 _ h2
  have h4 := prod_ne_zero_iff.1 h3 x (ScP.mem_flt.2 ⟨mem_univ _, rfl⟩)
  unfold RPar.winL at h4 ⊢
  by_contra h5
  split_ifs at h4 h5
  · exact h5 rfl
  · exact h4 rfl

theorem thS_win [LamR] {K : ℝ} (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (h0 : P.thS K h Rm Dp t Y Y' ≠ 0) : P.wnS K h (hold (g.p h) Rm t) Y Y' = 1 := by
  unfold RPar.thS at h0
  split_ifs at h0 with h1 h2
  · rw [mul_one] at h0; exact Theta_win _ Y Y' _ Rm t h1 h0
  · rw [mul_zero] at h0; exact absurd rfl h0
  · exact absurd rfl h0

theorem thZ_win [LamR] {K : ℝ} (Rm : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (Y : Yy (5 * side M h)) (m : Cl (5 * side M h)) (Y' : Yy (side M h)) (h0 : P.thZ K h Rm t Y m Y' ≠ 0) : P.wnS K h (hold (g.p h) Rm t) Y Y' = 1 := by
  unfold RPar.thZ at h0
  split_ifs at h0 with h1
  · exact Theta_win _ Y Y' _ Rm t h1 h0
  · exact absurd rfl h0

theorem thS_le [LamR] {K : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1)) (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) : |P.thS K h Rm Dp t Y Y'| ≤ 1 := by
  unfold RPar.thS
  split_ifs with h1 h2
  · rw [mul_one]
    refine ScP.Theta_le _ _ (fun e => ?_) (fun V q => ScP.num_ws hK hp he _ Y Y' _ V q) (fun _ => ⟨zero_le_one, le_rfl⟩) t h1
    show 0 ≤ P.chiS h Y Y'.1 e ∧ P.chiS h Y Y'.1 e ≤ 1
    rcases ScP.chiS_01 (P := P) Y Y'.1 e with h3 | h3 <;> rw [h3] <;> norm_num
  · rw [mul_zero, abs_zero]; exact zero_le_one
  · rw [abs_zero]; exact zero_le_one

theorem thZ_le [LamR] {K : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1)) (Rm : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) (Y : Yy (5 * side M h)) (m : Cl (5 * side M h)) (Y' : Yy (side M h)) : |P.thZ K h Rm t Y m Y'| ≤ 1 := by
  unfold RPar.thZ
  split_ifs with h1
  · refine ScP.Theta_le _ _ (fun e => ?_) (fun V q => ScP.num_ws hK hp he _ Y Y' _ V q) (fun V => ?_) t h1
    · show 0 ≤ P.chiZ h Y m.1 Y'.1 e ∧ P.chiZ h Y m.1 Y'.1 e ≤ 1
      rcases ScP.chiZ_01 (P := P) Y m.1 Y'.1 e with h3 | h3 <;> rw [h3] <;> norm_num
    · show 0 ≤ (if _ then (1 : ℝ) else 0) ∧ (if _ then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
  · rw [abs_zero]; exact zero_le_one

end Win

section Spec

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (K : ℝ) (n : ℕ) (s : Str g.p) (Xb : (Pl (5 * side M n) → ℝ) → ℂ)

/-- the weight of the model with the observable. -/
def gZ [LamR] (Z : Yy (5 * side M n)) (m : Cl (5 * side M n)) : ℂ := (wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Z (curvC P.p.e₀ Z.2 m.1) : ℂ) * Xb (curvC P.p.e₀ Z.2 m.1)
def tTop [LamR] (Z : Yy (5 * side M n)) (y : Yy (side M n)) : ℂ := ∑' m, gZ P n Xb Z m * ((P.thZ K n (RRs s (n + 1)) (s.t n) Z m y : ℝ) : ℂ)
def TTop [LamR] (Z : Yy (5 * side M n)) (y : Yy (side M n)) : ℝ≥0∞ := ∑' m, ‖gZ P n Xb Z m * ((P.thZ K n (RRs s (n + 1)) (s.t n) Z m y : ℝ) : ℂ)‖ₑ

/-- the factors of all steps. -/
def th [LamR] (i : ℕ) : Yy (5 * side M i) → Yy (side M i) → ℂ := if h : i = n then h ▸ tTop P K n s Xb else if i < n then fun Z y => ((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y : ℝ) : ℂ) else fun _ _ => 0
def Th [LamR] (i : ℕ) : Yy (5 * side M i) → Yy (side M i) → ℝ≥0∞ := if h : i = n then h ▸ TTop P K n s Xb else if i < n then fun Z y => ‖((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y : ℝ) : ℂ)‖ₑ else fun _ _ => 0

theorem th_n [LamR] : th P K n s Xb n = tTop P K n s Xb := by unfold th; rw [dif_pos rfl]
theorem Th_n [LamR] : Th P K n s Xb n = TTop P K n s Xb := by unfold Th; rw [dif_pos rfl]
theorem th_lt [LamR] {i : ℕ} (hi : i < n) : th P K n s Xb i = fun Z y => ((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y : ℝ) : ℂ) := by unfold th; rw [dif_neg (by omega), if_pos hi]; rfl
theorem Th_lt [LamR] {i : ℕ} (hi : i < n) : Th P K n s Xb i = fun Z y => ‖((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y : ℝ) : ℂ)‖ₑ := by unfold Th; rw [dif_neg (by omega), if_pos hi]; rfl
theorem th_gt [LamR] {i : ℕ} (hi : n < i) : th P K n s Xb i = fun _ _ => 0 := by unfold th; rw [dif_neg (by omega), if_neg (by omega)]
theorem Th_gt [LamR] {i : ℕ} (hi : n < i) : Th P K n s Xb i = fun _ _ => 0 := by unfold Th; rw [dif_neg (by omega), if_neg (by omega)]

/-- **the chain is the density of the structure.** -/
theorem Fd_eq [LamR] : Fd (th P K n s Xb) (n + 1) 0 = P.dnsS K s n (P.fstS K s n Xb) := by
  have h0 : (Fd (th P K n s Xb) 1 n : Yy (side M n) → ℂ) = P.fstS K s n Xb := by
    funext y
    show ∫ Y : Yy (5 * side M n), (1 : ℂ) * (th P K n s Xb n (eff y Y) y * (kr (eff y Y) y : ℂ)) ∂(volY (5 * side M n)) = _
    rw [th_n]
    unfold RPar.fstS stepOpZ
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show (1 : ℂ) * (tTop P K n s Xb (eff y Y) y * (kr (eff y Y) y : ℂ)) = _
    rw [one_mul]
    rfl
  have h1 : ∀ k i, i + k = n → P.dnsS K s i (Fd (th P K n s Xb) (k + 1) i) = P.dnsS K s n (P.fstS K s n Xb) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have e : i = n := by omega
      subst e
      rw [h0]
    | succ k ih =>
      intro i hi
      rw [← ih (i + 1) (by omega)]
      show P.dnsS K s i (Fd (th P K n s Xb) (k + 1 + 1) i) = P.dnsS K s i (stepOp (n := side M i) (Fd (th P K n s Xb) (k + 1) (i + 1)) (P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i)))
      congr 1
      funext y
      show ∫ Y : Yy (5 * side M i), Fd (th P K n s Xb) (k + 1) (i + 1) (eff y Y) * (th P K n s Xb i (eff y Y) y * (kr (eff y Y) y : ℂ)) ∂(volY (5 * side M i)) = _
      unfold stepOp
      refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
      show Fd (th P K n s Xb) (k + 1) (i + 1) (eff y Y) * (th P K n s Xb i (eff y Y) y * (kr (eff y Y) y : ℂ)) = Fd (th P K n s Xb) (k + 1) (i + 1) (eff y Y) * ((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) (eff y Y) y * kr (eff y Y) y : ℝ) : ℂ)
      rw [th_lt P K n s Xb (show i < n by omega)]
      push_cast
      rfl
  exact h1 n 0 (by omega)

variable {P K n s Xb}

theorem ms_gZ [LamR] (hX : Measurable Xb) (m : Cl (5 * side M n)) : Measurable fun Z : Yy (5 * side M n) => gZ P n Xb Z m := by
  have h1 := StP.meas_wgt0 (n := 5 * side M n) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) m.1
  have h2 := hX.comp (StP.meas_curvC (n := 5 * side M n) P.p.e₀ m.1)
  exact (Complex.measurable_ofReal.comp h1).mul h2

theorem en_thS [LamR] {i : ℕ} (hK : 1 ≤ K) (hp : 0 ≤ P.pk (i + 1)) (he : 0 ≤ P.p.eh (i + 1)) (Rm Dp : Finset (Si (side M (i + 1)))) (t : Trip (g.p i)) (Y : Yy (side M (i + 1))) (Y' : Yy (side M i)) : ‖((P.thS K i Rm Dp t Y Y' : ℝ) : ℂ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (thS_le hK hp he Rm Dp t Y Y')

theorem en_thZ [LamR] (hK : 1 ≤ K) (hp : 0 ≤ P.pk (n + 1)) (he : 0 ≤ P.p.eh (n + 1)) (Rm : Finset (Si (side M (n + 1)))) (t : Trip (g.p n)) (Y : Yy (5 * side M n)) (m : Cl (5 * side M n)) (Y' : Yy (side M n)) : ‖((P.thZ K n Rm t Y m Y' : ℝ) : ℂ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (thZ_le hK hp he Rm t Y m Y')

/-- the properties of the factors that the chain needs. -/
theorem th_ok [LamR] (hN : g.N = n + 1) (L : ∀ h, h < g.N → ScP.Law P h) (hK : 1 ≤ K) (hp : ∀ h, h < g.N → 0 ≤ P.pk (h + 1)) (he : ∀ i, 0 ≤ P.p.eh i) (hX : Measurable Xb)
    (σ : (Si (5 * side M n) → Circle) → Yy (5 * side M n) → Cl (5 * side M n) ≃ Cl (5 * side M n)) (hσ : ∀ lam Y m, curvC P.p.e₀ (guC lam Y.2) (σ lam Y m).1 = curvC P.p.e₀ Y.2 m.1) :
    (∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => th P K n s Xb i p.1 p.2) ∧ (∀ i, Measurable fun p : Yy (5 * side M i) × Yy (side M i) => Th P K n s Xb i p.1 p.2) ∧
    (∀ i Z y, ‖th P K n s Xb i Z y‖ₑ ≤ Th P K n s Xb i Z y) ∧
    (∀ i, i < n + 1 → ∀ (Z : Yy (5 * side M i)) y, th P K n s Xb i Z y * (P.wnS K i (hold (g.p i) (RRs s (i + 1)) (s.t i)) Z y : ℂ) = th P K n s Xb i Z y) ∧
    (∀ i, i < n + 1 → ∀ (Z : Yy (5 * side M i)) y, Th P K n s Xb i Z y * ENNReal.ofReal (P.wnS K i (hold (g.p i) (RRs s (i + 1)) (s.t i)) Z y) = Th P K n s Xb i Z y) ∧
    (∀ i (lam : Si (side M i) → Circle) Z y, Th P K n s Xb i (gY (fun x => lam (bl x)) Z) (gY lam y) = Th P K n s Xb i Z y) ∧
    (∀ i, i < n → ∀ Z y, Th P K n s Xb i Z y ≤ 1) ∧ ∀ Z y, Th P K n s Xb n Z y ≤ ∑' m, ‖gZ P n Xb Z m‖ₑ := by
  have hnN : n < g.N := by omega
  have fS : ∀ i, i < n → Fac (n := side M i) (P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i)) := fun i hi => ScP.thS_fac (L i (by omega)) hK (hp i (by omega)) (he _) _ _ _
  have fZ : FacZ σ (P.thZ K n (RRs s (n + 1)) (s.t n)) := ScP.thZ_fac (L n hnN) hK (hp n hnN) (he _) σ hσ _ _
  have hgi : ∀ (lam : Si (5 * side M n) → Circle) Z m, gZ P n Xb (gY lam Z) (σ lam Z m) = gZ P n Xb Z m := by
    intro lam Z m
    have h4 : wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (gY lam Z) (curvC P.p.e₀ Z.2 m.1) = wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Z (curvC P.p.e₀ Z.2 m.1) := StP.wgt0_gY _ _ _ lam Z _
    show (wgt0 _ _ _ (gY lam Z) (curvC P.p.e₀ (guC lam Z.2) (σ lam Z m).1) : ℂ) * Xb (curvC P.p.e₀ (guC lam Z.2) (σ lam Z m).1) = _
    rw [hσ lam Z m, h4]
    rfl
  have mT : ∀ m, Measurable fun p : Yy (5 * side M n) × Yy (side M n) => gZ P n Xb p.1 m * ((P.thZ K n (RRs s (n + 1)) (s.t n) p.1 m p.2 : ℝ) : ℂ) := fun m =>
    ((ms_gZ hX m).comp measurable_fst).mul (Complex.measurable_ofReal.comp (fZ.meas m))
  refine ⟨fun i => ?_, fun i => ?_, fun i Z y => ?_, fun i hi Z y => ?_, fun i hi Z y => ?_, fun i lam Z y => ?_, fun i hi Z y => ?_, fun Z y => ?_⟩
  · rcases lt_trichotomy i n with h | h | h
    · rw [th_lt P K n s Xb h]; exact Complex.measurable_ofReal.comp (fS i h).meas
    · subst h; rw [th_n]; exact Measurable.tsum mT
    · rw [th_gt P K n s Xb h]; exact measurable_const
  · rcases lt_trichotomy i n with h | h | h
    · rw [Th_lt P K n s Xb h]; exact (Complex.measurable_ofReal.comp (fS i h).meas).enorm
    · subst h; rw [Th_n]; exact Measurable.tsum fun m => (mT m).enorm
    · rw [Th_gt P K n s Xb h]; exact measurable_const
  · rcases lt_trichotomy i n with h | h | h
    · rw [th_lt P K n s Xb h, Th_lt P K n s Xb h]
    · subst h; rw [th_n, Th_n]; exact enorm_tsum_le_tsum_enorm
    · rw [th_gt P K n s Xb h, Th_gt P K n s Xb h]; simp
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [th_lt P K n s Xb h]
      show ((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y : ℝ) : ℂ) * _ = ((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y : ℝ) : ℂ)
      by_cases h0 : P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y = 0
      · rw [h0]; simp
      · rw [thS_win _ _ _ Z y h0]; simp
    · subst h
      rw [th_n]
      show (∑' m, gZ P i Xb Z m * ((P.thZ K i (RRs s (i + 1)) (s.t i) Z m y : ℝ) : ℂ)) * _ = _
      rw [← tsum_mul_right]
      refine tsum_congr fun m => ?_
      by_cases h0 : P.thZ K i (RRs s (i + 1)) (s.t i) Z m y = 0
      · rw [h0]; simp
      · rw [thZ_win _ _ Z m y h0]; simp
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [Th_lt P K n s Xb h]
      show ‖((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y : ℝ) : ℂ)‖ₑ * _ = ‖((P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y : ℝ) : ℂ)‖ₑ
      by_cases h0 : P.thS K i (RRs s (i + 1)) (Dps s (i + 1)) (s.t i) Z y = 0
      · rw [h0]; simp
      · rw [thS_win _ _ _ Z y h0]; simp
    · subst h
      rw [Th_n]
      show (∑' m, ‖gZ P i Xb Z m * ((P.thZ K i (RRs s (i + 1)) (s.t i) Z m y : ℝ) : ℂ)‖ₑ) * _ = _
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun m => ?_
      by_cases h0 : P.thZ K i (RRs s (i + 1)) (s.t i) Z m y = 0
      · rw [h0]; simp
      · rw [thZ_win _ _ Z m y h0]; simp
  · rcases lt_trichotomy i n with h | h | h
    · rw [Th_lt P K n s Xb h]
      exact congrArg (fun r : ℝ => ‖(r : ℂ)‖ₑ) ((fS i h).coarse lam Z y)
    · subst h
      rw [Th_n]
      show ∑' m, ‖gZ P i Xb (gY (fun x => lam (bl x)) Z) m * ((P.thZ K i (RRs s (i + 1)) (s.t i) (gY (fun x => lam (bl x)) Z) m (gY lam y) : ℝ) : ℂ)‖ₑ = ∑' m, ‖gZ P i Xb Z m * ((P.thZ K i (RRs s (i + 1)) (s.t i) Z m y : ℝ) : ℂ)‖ₑ
      rw [← (σ (fun x => lam (bl x)) Z).tsum_eq]
      exact tsum_congr fun m => by rw [hgi, fZ.coarse lam]
    · rw [Th_gt P K n s Xb h]
  · rw [Th_lt P K n s Xb hi]
    exact en_thS hK (hp i (by omega)) (he _) _ _ _ Z y
  · rw [Th_n]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [enorm_mul]
    exact mul_le_of_le_one_right' (en_thZ hK (hp n hnN) (he _) _ _ Z m y)

/-- the weight is integrable and invariant. -/
theorem F0_ok [LamR] (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) (hX : Measurable Xb) {CB : ℝ} (hXb : ∀ F, ‖Xb F‖ ≤ CB)
    (σ : (Si (5 * side M n) → Circle) → Yy (5 * side M n) → Cl (5 * side M n) ≃ Cl (5 * side M n)) (hσ : ∀ lam Y m, curvC P.p.e₀ (guC lam Y.2) (σ lam Y m).1 = curvC P.p.e₀ Y.2 m.1) :
    (Measurable fun Z : Yy (5 * side M n) => ∑' m, ‖gZ P n Xb Z m‖ₑ) ∧ (GInv fun Z : Yy (5 * side M n) => ∑' m, ‖gZ P n Xb Z m‖ₑ) ∧ ∫⁻ Z, ∑' m, ‖gZ P n Xb Z m‖ₑ ∂(volY (5 * side M n)) ≠ ⊤ := by
  have hCB : 0 ≤ CB := (norm_nonneg _).trans (hXb 0)
  refine ⟨Measurable.tsum fun m => (ms_gZ hX m).enorm, fun lam Z => ?_, ?_⟩
  · show ∑' m, ‖gZ P n Xb (gY lam Z) m‖ₑ = ∑' m, ‖gZ P n Xb Z m‖ₑ
    rw [← (σ lam Z).tsum_eq]
    refine tsum_congr fun m => ?_
    have h4 : wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (gY lam Z) (curvC P.p.e₀ Z.2 m.1) = wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Z (curvC P.p.e₀ Z.2 m.1) := StP.wgt0_gY _ _ _ lam Z _
    have h5 : gZ P n Xb (gY lam Z) (σ lam Z m) = gZ P n Xb Z m := by
      show (wgt0 _ _ _ (gY lam Z) (curvC P.p.e₀ (guC lam Z.2) (σ lam Z m).1) : ℂ) * Xb (curvC P.p.e₀ (guC lam Z.2) (σ lam Z m).1) = _
      rw [hσ lam Z m, h4]
      rfl
    rw [h5]
  · have h4 := StP.lint_sE_ne_top (n := 5 * side M n) (SuP.cfP P he hx) rfl
    have h5 : ∀ Y, ∑' m, ‖gZ P n Xb Y m‖ₑ ≤ ENNReal.ofReal CB * StP.sE (SuP.cfP P he hx).γ (SuP.cfP P he hx).lam (SuP.cfP P he hx).ρ0 (SuP.cfP P he hx).δm Y := by
      intro Y
      unfold StP.sE
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun m => ?_
      rw [← ENNReal.ofReal_mul hCB, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      show ‖(wgt0 _ _ _ Y _ : ℂ) * Xb _‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (StP.wgt0_nonneg _ _ _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hXb _) (StP.wgt0_nonneg _ _ _ _ _)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h5)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h4

end Spec

end OsP

end

end PaperLean
