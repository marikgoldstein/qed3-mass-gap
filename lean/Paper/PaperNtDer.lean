import PaperNTs
import PaperRtwo

/-!
# A source whose time profile is the derivative of a small function (E2): `SrcDeriv`

The curvature `F = dB + 2π m/γ` is closed (`curv_closed`), because `m` is closed. In `Φ(tsrc φ' ψ)` the derivative `φ'` is the difference quotient of `φ` plus an error `r = O(ε)` (`quot_close`); a summation by parts in time, the closedness, and a summation by parts in space give the same linear functional with the coefficients `bco`: `r ψ ψ` in the plane (0,1), `φ ψ ψ'` in the planes (0,2) and (1,2) (`parts`). On a large torus the cut of `valMinAbs` is not seen (`no_cut`).
So `|Z - 1| ≤ (∑ bco²)^(1/2)` by the Gaussian bound of the second moment (`Zbox_diff`), and `∑ bco² ≤ (ε ∑ r²) K² + 2 (ε ∑ φ²) K K' ≤ B² (K² + 2 (2|L| + δ₀) K K')` when `ε` is small (`sum_bco`, `err_sum`, `quot_sum`, `few`).
The first part of the file (sums over the torus, Riemann sums) is the same as in the file for `SrcCont`.
-/

set_option autoImplicit false

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open scoped BigOperators Classical

namespace PaperLean
namespace DerP

noncomputable section

/-! ## the box functional and the second moment -/

theorem exp_diff (x y : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have h : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    congr 2 <;> ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- the coefficients of the smeared curvature. -/
def cof (ε : ℝ) {n : ℕ} (f : Source) (p : HiggsIF.Plaq (ZMod n)) : ℝ := Real.sqrt ε ^ 3 * f (centre ε p) p.2.1.1 p.2.1.2

/-- two box functionals differ at most by the `ℓ²` norm of the coefficients of the difference; the coefficients may be changed as long as the linear functional is the same on the curvatures. -/
theorem Zbox_diff [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] (he : Even n) (f g : Source) (b : HiggsIF.Plaq (ZMod n) → ℝ)
    (h : ∀ (γ : ℝ) (B : HiggsIF.Bond (ZMod n) → ℝ) (m : HiggsIF.Plaq (ZMod n) → ℤ), HiggsIF.IsClosedForm m →
      ∑ p, cof (eps δ₀ N) (f - g) p * HiggsIF.curv γ B m p = ∑ p, b p * HiggsIF.curv γ B m p) :
    ‖Zbox δ₀ ℓ δm N n f - Zbox δ₀ ℓ δm N n g‖ ≤ Real.sqrt (∑ p, b p ^ 2) := by
  rw [R2.Zbox_eq δ₀ ℓ δm hδ, R2.Zbox_eq δ₀ ℓ δm hδ]
  refine (TorusLib.torusJensen _ n (R2.obs δ₀ N n f) (R2.obs δ₀ N n g) (cof (eps δ₀ N) (f - g)) (R2.obs_meas δ₀ N n f) (R2.obs_meas δ₀ N n g)
    ⟨1, fun ω => ⟨(R2.obs_norm δ₀ N n f ω).le, (R2.obs_norm δ₀ N n g ω).le⟩⟩ fun ω => ?_).trans ?_
  · refine (exp_diff _ _).trans (le_of_eq ?_)
    congr 1
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [cof, Pi.sub_apply]; ring
  · refine Real.sqrt_le_sqrt ?_
    refine le_trans (le_of_eq ?_) (interface_proved.gaussianMoments (goalCoeffs δ₀ ℓ N δm hδ) n he b).2.1
    unfold HiggsIF.torusExp HiggsIF.torusIntegral
    congr 1
    refine tsum_congr fun m => ?_
    simp only [h _ _ m.1 m.2]

/-! ## sums over the torus -/

theorem sum_dir (g : HiggsIF.Dir2 → ℝ) : ∑ d, g d = g HiggsIF.d01 + g HiggsIF.d02 + g HiggsIF.d12 := by
  have h : (univ : Finset HiggsIF.Dir2) = {HiggsIF.d01, HiggsIF.d02, HiggsIF.d12} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

theorem sum_plaq {n : ℕ} [NeZero n] (g : HiggsIF.Plaq (ZMod n) → ℝ) :
    ∑ p, g p = ∑ x : HiggsIF.Site (ZMod n), (g (x, HiggsIF.d01) + g (x, HiggsIF.d02) + g (x, HiggsIF.d12)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_dir fun d => g (x, d)

theorem sum_site {n : ℕ} [NeZero n] (u v w : ZMod n → ℝ) :
    ∑ x : HiggsIF.Site (ZMod n), u (x 0) * v (x 1) * w (x 2) = (∑ k, u k) * (∑ k, v k) * ∑ k, w k := by
  have h := prod_univ_sum (fun _ : Fin 3 => (univ : Finset (ZMod n))) (fun i k => (![u, v, w] : Fin 3 → ZMod n → ℝ) i k)
  rw [Fintype.piFinset_univ] at h
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact h.symm

theorem sum_vm {n : ℕ} [NeZero n] (F : ℤ → ℝ) : ∑ k : ZMod n, F k.valMinAbs = ∑ i ∈ (univ : Finset (ZMod n)).image ZMod.valMinAbs, F i := by
  rw [sum_image fun a _ b _ h => ZMod.injective_valMinAbs h]

/-! ## Riemann sums -/

theorem riem {G : ℝ → ℝ} (h0 : ∀ t, 0 ≤ G t) (hi : Integrable G) {R Λ : ℝ} (hR0 : 0 ≤ R) (hR : ∀ t, G t ≠ 0 → |t| ≤ R) (hΛ : 0 ≤ Λ)
    (hL : ∀ s t, |G s - G t| ≤ Λ * |s - t|) {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (S : Finset ℤ) :
    ε * ∑ k ∈ S, G (ε * (k + s)) ≤ (∫ t, G t) + Λ * ε * (2 * (R + ε)) := by
  let I : Set ℝ := Set.Icc (-(R + ε)) (R + ε)
  let H : ℝ → ℝ := fun t => G t + I.indicator (fun _ => Λ * ε) t
  have hI : Integrable (I.indicator fun _ => Λ * ε) := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp [I]))
  have hH : Integrable H := hi.add hI
  have hH0 : ∀ t, 0 ≤ H t := fun t => add_nonneg (h0 t) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  let J : ℤ → Set ℝ := fun k => Set.Ioc (ε * k) (ε * (k + 1))
  have hJ : ∀ k ∈ S, ε * G (ε * (k + s)) ≤ ∫ t in J k, H t := by
    intro k _
    have h1 : ∫ t in J k, (fun _ => G (ε * (k + s))) t = ε * G (ε * (k + s)) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (by nlinarith)]
      ring
    rw [← h1]
    refine setIntegral_mono_on (integrableOn_const (by simp [J])) hH.integrableOn measurableSet_Ioc fun t ht => ?_
    show G (ε * (k + s)) ≤ G t + I.indicator (fun _ => Λ * ε) t
    by_cases hz : G (ε * (k + s)) = 0
    · rw [hz]; exact hH0 t
    · have h2 := hR _ hz
      have h3 : |ε * (k + s) - t| ≤ ε := by
        rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
      have h4 : t ∈ I := by
        have h5 := abs_le.1 h2
        have h6 := abs_le.1 h3
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
      rw [Set.indicator_of_mem h4]
      have h5 := (abs_le.1 (hL (ε * (k + s)) t)).2
      have h6 : Λ * |ε * (k + s) - t| ≤ Λ * ε := mul_le_mul_of_nonneg_left h3 hΛ
      linarith
  rw [mul_sum]
  refine (sum_le_sum hJ).trans ?_
  have hd : Set.PairwiseDisjoint (S : Set ℤ) J := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun t ha hb => ?_
    rcases lt_trichotomy a b with h | h | h
    · have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      nlinarith [ha.1, ha.2, hb.1, hb.2]
    · exact hab h
    · have h1 : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      nlinarith [ha.1, ha.2, hb.1, hb.2]
  rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hd fun k _ => hH.integrableOn]
  refine (setIntegral_le_integral hH (ae_of_all _ hH0)).trans (le_of_eq ?_)
  show ∫ t, (G t + I.indicator (fun _ => Λ * ε) t) = _
  rw [integral_add hi hI, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

/-- the data of a smooth function with compact support that the sums need. -/
theorem smo_data {f : ℝ → ℝ} (hf : Smo f) : ∃ R Λ : ℝ, 0 ≤ R ∧ 0 ≤ Λ ∧ (∀ t, f t ≠ 0 → |t| ≤ R) ∧ ∀ s t, |f s - f t| ≤ Λ * |s - t| := by
  obtain ⟨Λ, hΛ⟩ := hf.1.lipschitzWith_of_hasCompactSupport hf.2 (by simp)
  obtain ⟨R, hR⟩ := hf.2.isBounded.subset_closedBall 0
  refine ⟨max R 0, Λ, le_max_right _ _, Λ.2, fun t ht => ?_, fun s t => ?_⟩
  · have h := hR (subset_tsupport _ ht)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have h := hΛ.dist_le_mul s t
    rwa [Real.dist_eq, Real.dist_eq] at h

theorem smo_sq {f : ℝ → ℝ} (hf : Smo f) : Smo (fun t => f t ^ 2) :=
  ⟨hf.1.pow 2, hf.2.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)⟩

theorem smo_sub {f g : ℝ → ℝ} (hf : Smo f) (hg : Smo g) : Smo (fun t => f t - g t) := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem int_smo {f : ℝ → ℝ} (h : Smo f) : Integrable f := h.1.continuous.integrable_of_hasCompactSupport h.2

/-- the Riemann sums of `f²` over the torus. -/
theorem riem_sq {f : ℝ → ℝ} (hf : Smo f) : ∃ R Λ : ℝ, 0 ≤ R ∧ 0 ≤ Λ ∧ ∀ ε : ℝ, 0 < ε → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (n : ℕ) [NeZero n],
    ε * ∑ k : ZMod n, f (ε * (k.valMinAbs + s)) ^ 2 ≤ (∫ t, f t ^ 2) + Λ * ε * (2 * (R + ε)) := by
  obtain ⟨R, Λ, hR0, hΛ0, hR, hΛ⟩ := smo_data (smo_sq hf)
  refine ⟨R, Λ, hR0, hΛ0, fun ε hε s h0 h1 n _ => ?_⟩
  rw [sum_vm fun k => f (ε * (k + s)) ^ 2]
  exact riem (fun t => sq_nonneg _) (int_smo (smo_sq hf)) hR0 hR hΛ0 hΛ hε h0 h1 _

theorem eps_le (δ₀ : ℝ) (hδ : 0 < δ₀) (N : ℕ) : eps δ₀ N ≤ δ₀ := div_le_self hδ.le (one_le_pow₀ (by norm_num))

theorem eps_pos' (δ₀ : ℝ) (hδ : 0 < δ₀) (N : ℕ) : 0 < eps δ₀ N := by unfold eps; positivity

theorem eps_lim (δ₀ : ℝ) : Tendsto (eps δ₀) atTop (𝓝 0) := by
  unfold eps
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-! ## the coefficients of `tsrc` -/

theorem cof_01 (ε : ℝ) {n : ℕ} (φ ψ : ℝ → ℝ) (x : HiggsIF.Site (ZMod n)) :
    cof ε (tsrc φ ψ) (x, HiggsIF.d01) = Real.sqrt ε ^ 3 * (φ (ε * (x 2).valMinAbs) * ψ (ε * ((x 0).valMinAbs + 1 / 2)) * ψ (ε * ((x 1).valMinAbs + 1 / 2))) := by
  have e0 : centre ε ((x, HiggsIF.d01) : Plaq n) 0 = ε * ((x 0).valMinAbs + 1 / 2) := by simp [centre, HiggsIF.d01]; ring
  have e1 : centre ε ((x, HiggsIF.d01) : Plaq n) 1 = ε * ((x 1).valMinAbs + 1 / 2) := by simp [centre, HiggsIF.d01]; ring
  have e2 : centre ε ((x, HiggsIF.d01) : Plaq n) 2 = ε * (x 2).valMinAbs := by simp [centre, HiggsIF.d01]
  unfold cof tsrc
  rw [e0, e1, e2]
  simp [HiggsIF.d01]

theorem cof_02 (ε : ℝ) {n : ℕ} (φ ψ : ℝ → ℝ) (x : HiggsIF.Site (ZMod n)) : cof ε (tsrc φ ψ) (x, HiggsIF.d02) = 0 := by
  simp [cof, tsrc, HiggsIF.d02]

theorem cof_12 (ε : ℝ) {n : ℕ} (φ ψ : ℝ → ℝ) (x : HiggsIF.Site (ZMod n)) : cof ε (tsrc φ ψ) (x, HiggsIF.d12) = 0 := by
  simp [cof, tsrc, HiggsIF.d12]

theorem sqrt_six {ε : ℝ} (h : 0 ≤ ε) : (Real.sqrt ε ^ 3) ^ 2 = ε ^ 3 := by
  rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt h]

theorem sum_cof {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} [NeZero n] (φ ψ : ℝ → ℝ) : ∑ p : HiggsIF.Plaq (ZMod n), cof ε (tsrc φ ψ) p ^ 2 =
    (ε * ∑ k : ZMod n, φ (ε * (k.valMinAbs + 0)) ^ 2) * (ε * ∑ k : ZMod n, ψ (ε * (k.valMinAbs + 1 / 2)) ^ 2) ^ 2 := by
  rw [sum_plaq]
  have h : ∀ x : HiggsIF.Site (ZMod n), cof ε (tsrc φ ψ) (x, HiggsIF.d01) ^ 2 + cof ε (tsrc φ ψ) (x, HiggsIF.d02) ^ 2 + cof ε (tsrc φ ψ) (x, HiggsIF.d12) ^ 2 =
      ε ^ 3 * (ψ (ε * ((x 0).valMinAbs + 1 / 2)) ^ 2 * ψ (ε * ((x 1).valMinAbs + 1 / 2)) ^ 2 * φ (ε * ((x 2).valMinAbs + 0)) ^ 2) := by
    intro x
    rw [cof_01, cof_02, cof_12, mul_pow, sqrt_six hε, add_zero]; ring
  rw [sum_congr rfl fun x _ => h x, ← mul_sum,
    sum_site (fun k : ZMod n => ψ (ε * (k.valMinAbs + 1 / 2)) ^ 2) (fun k => ψ (ε * (k.valMinAbs + 1 / 2)) ^ 2) fun k => φ (ε * (k.valMinAbs + 0)) ^ 2]
  ring

/-! ## the curvature is closed: summation by parts on the torus -/

theorem curv_closed {n : ℕ} (γ : ℝ) (B : HiggsIF.Bond (ZMod n) → ℝ) (m : HiggsIF.Plaq (ZMod n) → ℤ) (hm : HiggsIF.IsClosedForm m) (x : HiggsIF.Site (ZMod n)) :
    (HiggsIF.curv γ B m (x + HiggsIF.unitVec _ 0, HiggsIF.d12) - HiggsIF.curv γ B m (x, HiggsIF.d12)) -
      (HiggsIF.curv γ B m (x + HiggsIF.unitVec _ 1, HiggsIF.d02) - HiggsIF.curv γ B m (x, HiggsIF.d02)) +
      (HiggsIF.curv γ B m (x + HiggsIF.unitVec _ 2, HiggsIF.d01) - HiggsIF.curv γ B m (x, HiggsIF.d01)) = 0 := by
  have h : (HiggsIF.dPlaq m x : ℝ) = 0 := by rw [hm x]; simp
  unfold HiggsIF.dPlaq at h
  push_cast at h
  have e1 : x + HiggsIF.unitVec (ZMod n) 0 + HiggsIF.unitVec (ZMod n) 1 = x + HiggsIF.unitVec (ZMod n) 1 + HiggsIF.unitVec (ZMod n) 0 := add_right_comm _ _ _
  have e2 : x + HiggsIF.unitVec (ZMod n) 0 + HiggsIF.unitVec (ZMod n) 2 = x + HiggsIF.unitVec (ZMod n) 2 + HiggsIF.unitVec (ZMod n) 0 := add_right_comm _ _ _
  have e3 : x + HiggsIF.unitVec (ZMod n) 1 + HiggsIF.unitVec (ZMod n) 2 = x + HiggsIF.unitVec (ZMod n) 2 + HiggsIF.unitVec (ZMod n) 1 := add_right_comm _ _ _
  simp only [HiggsIF.curv, HiggsIF.dBond, HiggsIF.d01, HiggsIF.d02, HiggsIF.d12] at h ⊢
  rw [e1, e2, e3]
  linear_combination (2 * Real.pi / γ) * h

theorem uv_self {n : ℕ} (x : HiggsIF.Site (ZMod n)) (i : Fin 3) : (x + HiggsIF.unitVec (ZMod n) i) i = x i + 1 := by simp [HiggsIF.unitVec]
theorem uv_ne {n : ℕ} (x : HiggsIF.Site (ZMod n)) {i k : Fin 3} (h : k ≠ i) : (x + HiggsIF.unitVec (ZMod n) i) k = x k := by simp [HiggsIF.unitVec, h]

/-- the coefficients after the summation by parts: the error of the difference quotient in the plane (0,1), the space derivatives in the planes (0,2) and (1,2). -/
def bco (c ε : ℝ) {n : ℕ} (D P Q : ZMod n → ℝ) (p : HiggsIF.Plaq (ZMod n)) : ℝ :=
  if p.2 = HiggsIF.d01 then c * ((D (p.1 2) - (P (p.1 2 + 1) - P (p.1 2)) / ε) * Q (p.1 0) * Q (p.1 1))
  else if p.2 = HiggsIF.d02 then c * (P (p.1 2 + 1) * Q (p.1 0) * ((Q (p.1 1 + 1 - 1) - Q (p.1 1 - 1)) / ε))
  else -(c * (P (p.1 2 + 1) * ((Q (p.1 0 + 1 - 1) - Q (p.1 0 - 1)) / ε) * Q (p.1 1)))

theorem parts {n : ℕ} [NeZero n] (c ε : ℝ) (D P Q : ZMod n → ℝ) (F : HiggsIF.Plaq (ZMod n) → ℝ)
    (hF : ∀ x, (F (x + HiggsIF.unitVec _ 0, HiggsIF.d12) - F (x, HiggsIF.d12)) - (F (x + HiggsIF.unitVec _ 1, HiggsIF.d02) - F (x, HiggsIF.d02)) +
      (F (x + HiggsIF.unitVec _ 2, HiggsIF.d01) - F (x, HiggsIF.d01)) = 0) :
    ∑ x : HiggsIF.Site (ZMod n), c * (D (x 2) * Q (x 0) * Q (x 1)) * F (x, HiggsIF.d01) = ∑ p, bco c ε D P Q p * F p := by
  rw [sum_plaq]
  have h1 : ∑ x : HiggsIF.Site (ZMod n), P (x 2) * Q (x 0) * Q (x 1) * F (x, HiggsIF.d01) =
      ∑ x : HiggsIF.Site (ZMod n), P (x 2 + 1) * Q (x 0) * Q (x 1) * F (x + HiggsIF.unitVec _ 2, HiggsIF.d01) := by
    rw [← Equiv.sum_comp (Equiv.addRight (HiggsIF.unitVec (ZMod n) 2))]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [uv_self, uv_ne x (by decide : (0 : Fin 3) ≠ 2), uv_ne x (by decide : (1 : Fin 3) ≠ 2)]
  have h2 : ∑ x : HiggsIF.Site (ZMod n), P (x 2 + 1) * Q (x 0) * Q (x 1 - 1) * F (x, HiggsIF.d02) =
      ∑ x : HiggsIF.Site (ZMod n), P (x 2 + 1) * Q (x 0) * Q (x 1) * F (x + HiggsIF.unitVec _ 1, HiggsIF.d02) := by
    rw [← Equiv.sum_comp (Equiv.addRight (HiggsIF.unitVec (ZMod n) 1))]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [uv_self, uv_ne x (by decide : (0 : Fin 3) ≠ 1), uv_ne x (by decide : (2 : Fin 3) ≠ 1), add_sub_cancel_right]
  have h3 : ∑ x : HiggsIF.Site (ZMod n), P (x 2 + 1) * Q (x 0 - 1) * Q (x 1) * F (x, HiggsIF.d12) =
      ∑ x : HiggsIF.Site (ZMod n), P (x 2 + 1) * Q (x 0) * Q (x 1) * F (x + HiggsIF.unitVec _ 0, HiggsIF.d12) := by
    rw [← Equiv.sum_comp (Equiv.addRight (HiggsIF.unitVec (ZMod n) 0))]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [uv_self, uv_ne x (by decide : (1 : Fin 3) ≠ 0), uv_ne x (by decide : (2 : Fin 3) ≠ 0), add_sub_cancel_right]
  rw [← sub_eq_zero, ← sum_sub_distrib] at h1 h2 h3
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have h4 := congrArg (fun t => c / ε * t) (show _ = (0 : ℝ) from by
    have := congrArg₂ (fun a b => a + b) (congrArg₂ (fun a b => a - b) h3 h2) h1
    simpa only [sub_zero, add_zero] using this)
  simp only [mul_zero] at h4
  rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum] at h4
  rw [← neg_eq_zero, ← h4, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hx := hF x
  have n1 : HiggsIF.d02 ≠ HiggsIF.d01 := by decide
  have n2 : HiggsIF.d12 ≠ HiggsIF.d01 := by decide
  have n3 : HiggsIF.d12 ≠ HiggsIF.d02 := by decide
  simp only [bco, ite_true, n1, n2, n3, if_false, add_sub_cancel_right]
  linear_combination (c / ε * (P (x 2 + 1) * Q (x 0) * Q (x 1))) * hx

theorem sum_bco {ε : ℝ} (hε : 0 < ε) {n : ℕ} [NeZero n] (D P Q : ZMod n → ℝ) : ∑ p, bco (Real.sqrt ε ^ 3) ε D P Q p ^ 2 =
    (ε * ∑ k, (D k - (P (k + 1) - P k) / ε) ^ 2) * (ε * ∑ k, Q k ^ 2) ^ 2 +
      2 * ((ε * ∑ k, P k ^ 2) * (ε * ∑ k, Q k ^ 2) * (ε * ∑ k, ((Q (k + 1) - Q k) / ε) ^ 2)) := by
  have n1 : HiggsIF.d02 ≠ HiggsIF.d01 := by decide
  have n2 : HiggsIF.d12 ≠ HiggsIF.d01 := by decide
  have n3 : HiggsIF.d12 ≠ HiggsIF.d02 := by decide
  rw [sum_plaq]
  have h : ∀ x : HiggsIF.Site (ZMod n), bco (Real.sqrt ε ^ 3) ε D P Q (x, HiggsIF.d01) ^ 2 + bco (Real.sqrt ε ^ 3) ε D P Q (x, HiggsIF.d02) ^ 2 +
        bco (Real.sqrt ε ^ 3) ε D P Q (x, HiggsIF.d12) ^ 2 =
      ε ^ 3 * (Q (x 0) ^ 2 * Q (x 1) ^ 2 * (D (x 2) - (P (x 2 + 1) - P (x 2)) / ε) ^ 2) +
      ε ^ 3 * (Q (x 0) ^ 2 * ((Q (x 1 + 1 - 1) - Q (x 1 - 1)) / ε) ^ 2 * P (x 2 + 1) ^ 2) +
      ε ^ 3 * (((Q (x 0 + 1 - 1) - Q (x 0 - 1)) / ε) ^ 2 * Q (x 1) ^ 2 * P (x 2 + 1) ^ 2) := by
    intro x
    simp only [bco, ite_true, n1, n2, n3, if_false]
    rw [← sqrt_six hε.le]; ring
  rw [sum_congr rfl fun x _ => h x, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_site (fun k => Q k ^ 2) (fun k => Q k ^ 2) fun k => (D k - (P (k + 1) - P k) / ε) ^ 2,
    sum_site (fun k => Q k ^ 2) (fun k => ((Q (k + 1 - 1) - Q (k - 1)) / ε) ^ 2) fun k => P (k + 1) ^ 2,
    sum_site (fun k => ((Q (k + 1 - 1) - Q (k - 1)) / ε) ^ 2) (fun k => Q k ^ 2) fun k => P (k + 1) ^ 2]
  have e1 : ∑ k : ZMod n, P (k + 1) ^ 2 = ∑ k, P k ^ 2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun k => P k ^ 2
  have e2 : ∑ k : ZMod n, ((Q (k + 1 - 1) - Q (k - 1)) / ε) ^ 2 = ∑ k, ((Q (k + 1) - Q k) / ε) ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n))]
    refine sum_congr rfl fun k _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, add_sub_cancel_right]
  rw [e1, e2]; ring

/-! ## the cut of `valMinAbs` is not seen -/

theorem vm_succ {n : ℕ} [NeZero n] (k : ZMod n) : (k + 1).valMinAbs = k.valMinAbs + 1 ∨
    ((k + 1).valMinAbs = k.valMinAbs + 1 - n ∧ (n : ℤ) < (k.valMinAbs + 1) * 2) := by
  have h := ZMod.valMinAbs_mem_Ioc k
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  by_cases h1 : (k.valMinAbs + 1) * 2 ≤ n
  · left
    refine (ZMod.valMinAbs_spec _ _).2 ⟨by simp, ?_, h1⟩
    have := h.1; omega
  · right
    refine ⟨(ZMod.valMinAbs_spec _ _).2 ⟨by simp, ?_, ?_⟩, by omega⟩
    · have := h.2; omega
    · have := h.2; omega

theorem no_cut {f : ℝ → ℝ} {R : ℝ} (hR : ∀ t, f t ≠ 0 → |t| ≤ R) {ε : ℝ} (hε : 0 < ε) {n : ℕ} [NeZero n] (hn : R < ε * ((n : ℝ) / 2 - 2)) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (k : ZMod n) : f (ε * ((k + 1).valMinAbs + s)) = f (ε * (k.valMinAbs + 1 + s)) := by
  rcases vm_succ k with h | ⟨h, h2⟩
  · rw [h]; push_cast; rfl
  · have hk := (ZMod.valMinAbs_mem_Ioc k).2
    have r1 : (n : ℝ) < (k.valMinAbs + 1) * 2 := by exact_mod_cast h2
    have r2 : (k.valMinAbs : ℝ) * 2 ≤ n := by exact_mod_cast hk
    have z : ∀ t : ℝ, R < |t| → f t = 0 := fun t ht => by
      by_contra hne; exact absurd (hR t hne) (not_le.2 ht)
    rw [h, z, z]
    · refine lt_of_lt_of_le hn (le_trans ?_ (le_abs_self _))
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      linarith
    · refine lt_of_lt_of_le hn (le_trans ?_ (neg_le_abs _))
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      push_cast
      linarith

/-! ## sums with few terms -/

theorem few {G : ℤ → ℝ} {A R ε : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hε : 0 < ε) (h1 : ∀ k, G k ≤ A) (h2 : ∀ k, G k ≠ 0 → |ε * k| ≤ R) (S : Finset ℤ) :
    ε * ∑ k ∈ S, G k ≤ A * (2 * R + ε) := by
  have hsub : S.filter (fun k : ℤ => |ε * (k : ℝ)| ≤ R) ⊆ Finset.Icc ⌈-(R / ε)⌉ ⌊R / ε⌋ := by
    intro k hk
    have h := abs_le.1 (mem_filter.1 hk).2
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    constructor
    · rw [neg_le, le_div_iff₀ hε]; linarith [h.1]
    · rw [le_div_iff₀ hε]; linarith [h.2]
  have h3 : ∑ k ∈ S, G k ≤ ∑ k ∈ S.filter (fun k : ℤ => |ε * (k : ℝ)| ≤ R), G k := by
    rw [sum_filter]
    refine sum_le_sum fun k _ => ?_
    split_ifs with h
    · exact le_rfl
    · by_contra hne
      exact h (h2 k fun h0 => hne (by rw [h0]))
  have h4 : ((S.filter fun k : ℤ => |ε * (k : ℝ)| ≤ R).card : ℝ) ≤ 2 * (R / ε) + 1 := by
    have h5 := card_le_card hsub
    rw [Int.card_Icc] at h5
    have hq : 0 ≤ R / ε := by positivity
    have h6 : ((⌊R / ε⌋ + 1 - ⌈-(R / ε)⌉).toNat : ℤ) = ⌊R / ε⌋ + 1 - ⌈-(R / ε)⌉ := by
      refine Int.toNat_of_nonneg ?_
      have a1 : 0 ≤ ⌊R / ε⌋ := Int.floor_nonneg.2 hq
      have a2 : ⌈-(R / ε)⌉ ≤ 0 := Int.ceil_le.2 (by simpa using hq)
      omega
    have h7 : (((⌊R / ε⌋ + 1 - ⌈-(R / ε)⌉).toNat : ℕ) : ℝ) = (⌊R / ε⌋ : ℝ) + 1 - (⌈-(R / ε)⌉ : ℝ) := by exact_mod_cast h6
    have h8 : ((S.filter fun k : ℤ => |ε * (k : ℝ)| ≤ R).card : ℝ) ≤ (((⌊R / ε⌋ + 1 - ⌈-(R / ε)⌉).toNat : ℕ) : ℝ) := by exact_mod_cast h5
    have h9 := Int.floor_le (R / ε)
    have h10 := Int.le_ceil (-(R / ε))
    linarith
  have h5 : ∑ k ∈ S.filter (fun k : ℤ => |ε * (k : ℝ)| ≤ R), G k ≤ (2 * (R / ε) + 1) * A := by
    refine (sum_le_card_nsmul _ _ A fun k _ => h1 k).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h4 hA
  calc ε * ∑ k ∈ S, G k ≤ ε * ((2 * (R / ε) + 1) * A) := mul_le_mul_of_nonneg_left (h3.trans h5) hε.le
    _ = A * (2 * R + ε) := by field_simp

theorem few_torus {G : ℤ → ℝ} {A R ε : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hε : 0 < ε) (h1 : ∀ k, G k ≤ A) (h2 : ∀ k, G k ≠ 0 → |ε * k| ≤ R) (n : ℕ) [NeZero n] :
    ε * ∑ k : ZMod n, G k.valMinAbs ≤ A * (2 * R + ε) := by
  rw [sum_vm G]; exact few hA hR hε h1 h2 _

theorem smo_deriv {f : ℝ → ℝ} (hf : Smo f) : Smo (deriv f) := ⟨(contDiff_infty_iff_deriv.1 hf.1).2, hf.2.deriv⟩

/-- the difference quotient of a smooth function is close to the derivative. -/
theorem quot_close {f : ℝ → ℝ} (hf : Smo f) {Λ : ℝ} (hΛ : ∀ s t, |deriv f s - deriv f t| ≤ Λ * |s - t|) (h0 : 0 ≤ Λ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |deriv f t - (f (t + ε) - f t) / ε| ≤ Λ * ε := by
  have hd : Differentiable ℝ f := hf.1.differentiable (by simp)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f (by linarith : t < t + ε) hd.continuous.continuousOn hd.differentiableOn
  rw [show t + ε - t = ε by ring] at he
  rw [← he]
  refine (hΛ t c).trans (mul_le_mul_of_nonneg_left ?_ h0)
  rw [abs_le]; constructor <;> linarith [hc.1, hc.2]

/-- the sum of the squares of the errors. -/
theorem err_sum {f : ℝ → ℝ} (hf : Smo f) {R Λ : ℝ} (hR0 : 0 ≤ R) (h0 : 0 ≤ Λ) (hR : ∀ t, f t ≠ 0 → |t| ≤ R) (hR' : ∀ t, deriv f t ≠ 0 → |t| ≤ R)
    (hΛ : ∀ s t, |deriv f s - deriv f t| ≤ Λ * |s - t|) {ε : ℝ} (hε : 0 < ε) (n : ℕ) [NeZero n] (hn : R < ε * ((n : ℝ) / 2 - 2)) :
    ε * ∑ k : ZMod n, (deriv f (ε * k.valMinAbs) - (f (ε * ((k + 1).valMinAbs + 0)) - f (ε * (k.valMinAbs + 0))) / ε) ^ 2 ≤ (Λ * ε) ^ 2 * (2 * (R + ε) + ε) := by
  have e : ∀ k : ZMod n, (deriv f (ε * k.valMinAbs) - (f (ε * ((k + 1).valMinAbs + 0)) - f (ε * (k.valMinAbs + 0))) / ε) ^ 2 =
      (fun i : ℤ => (deriv f (ε * i) - (f (ε * i + ε) - f (ε * i)) / ε) ^ 2) k.valMinAbs := by
    intro k
    rw [no_cut hR hε hn le_rfl zero_le_one k]
    simp only [add_zero, mul_add, mul_one]
  rw [sum_congr rfl fun k _ => e k]
  refine few_torus (G := fun i : ℤ => (deriv f (ε * i) - (f (ε * i + ε) - f (ε * i)) / ε) ^ 2) (A := (Λ * ε) ^ 2) (R := R + ε) (sq_nonneg _) (by linarith) hε (fun k => ?_) (fun k hk => ?_) n
  · show (deriv f (ε * k) - (f (ε * k + ε) - f (ε * k)) / ε) ^ 2 ≤ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (quot_close hf hΛ h0 hε _) 2
  · by_contra h
    push Not at h
    refine hk ?_
    show (deriv f (ε * k) - (f (ε * k + ε) - f (ε * k)) / ε) ^ 2 = 0
    have z1 : deriv f (ε * k) = 0 := by by_contra h1; linarith [hR' _ h1]
    have z2 : f (ε * k) = 0 := by by_contra h1; linarith [hR _ h1]
    have z3 : f (ε * k + ε) = 0 := by
      by_contra h1
      have h2 := hR _ h1
      have h3 := abs_sub_abs_le_abs_sub (ε * (k : ℝ)) (ε * k + ε)
      rw [show ε * (k : ℝ) - (ε * k + ε) = -ε by ring, abs_neg, abs_of_pos hε] at h3
      linarith
    rw [z1, z2, z3]; simp

/-- the sum of the squares of the difference quotients. -/
theorem quot_sum {f : ℝ → ℝ} {R Λ : ℝ} (hR0 : 0 ≤ R) (h0 : 0 ≤ Λ) (hR : ∀ t, f t ≠ 0 → |t| ≤ R)
    (hΛ : ∀ s t, |f s - f t| ≤ Λ * |s - t|) {ε : ℝ} (hε : 0 < ε) (n : ℕ) [NeZero n] (hn : R < ε * ((n : ℝ) / 2 - 2)) :
    ε * ∑ k : ZMod n, ((f (ε * ((k + 1).valMinAbs + 1 / 2)) - f (ε * (k.valMinAbs + 1 / 2))) / ε) ^ 2 ≤ Λ ^ 2 * (2 * (R + 2 * ε) + ε) := by
  have e : ∀ k : ZMod n, ((f (ε * ((k + 1).valMinAbs + 1 / 2)) - f (ε * (k.valMinAbs + 1 / 2))) / ε) ^ 2 =
      (fun i : ℤ => ((f (ε * i + 3 / 2 * ε) - f (ε * i + ε / 2)) / ε) ^ 2) k.valMinAbs := by
    intro k
    rw [no_cut hR hε hn (by norm_num) (by norm_num) k]
    show _ = ((f (ε * k.valMinAbs + 3 / 2 * ε) - f (ε * k.valMinAbs + ε / 2)) / ε) ^ 2
    congr 4 <;> congr 1 <;> ring
  rw [sum_congr rfl fun k _ => e k]
  refine few_torus (G := fun i : ℤ => ((f (ε * i + 3 / 2 * ε) - f (ε * i + ε / 2)) / ε) ^ 2) (A := Λ ^ 2) (R := R + 2 * ε) (sq_nonneg _) (by linarith) hε (fun k => ?_) (fun k hk => ?_) n
  · show ((f (ε * k + 3 / 2 * ε) - f (ε * k + ε / 2)) / ε) ^ 2 ≤ _
    rw [← sq_abs, abs_div, abs_of_pos hε]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀ hε]
    refine (hΛ _ _).trans (le_of_eq ?_)
    rw [show ε * (k : ℝ) + 3 / 2 * ε - (ε * k + ε / 2) = ε by ring, abs_of_pos hε]
  · by_contra h
    push Not at h
    refine hk ?_
    show ((f (ε * k + 3 / 2 * ε) - f (ε * k + ε / 2)) / ε) ^ 2 = 0
    have z : ∀ s : ℝ, 0 ≤ s → s ≤ 2 * ε → f (ε * k + s) = 0 := by
      intro s hs0 hs1
      by_contra h1
      have h2 := hR _ h1
      have h3 := abs_sub_abs_le_abs_sub (ε * (k : ℝ)) (ε * k + s)
      rw [show ε * (k : ℝ) - (ε * k + s) = -s by ring, abs_neg, abs_of_nonneg hs0] at h3
      linarith
    rw [z _ (by linarith) (by linarith), z _ (by linarith) (by linarith)]; simp

end

end DerP

open DerP in
/-- **E2.** -/
theorem srcDeriv [LamR] : SrcDeriv := by
  intro δ₀ ℓ hδ j hj hje δm L ψ hψ
  obtain ⟨R, Λ, hR0, hΛ0, hsum⟩ := riem_sq hψ
  obtain ⟨R₁, Λ₁, hR1, hΛ1, hRψ, hΛψ⟩ := smo_data hψ
  have hψ0 : 0 ≤ ∫ t, ψ t ^ 2 := integral_nonneg fun t => sq_nonneg _
  let K : ℝ := (∫ t, ψ t ^ 2) + Λ * δ₀ * (2 * (R + δ₀))
  let K' : ℝ := Λ₁ ^ 2 * (2 * (R₁ + 2 * δ₀) + δ₀)
  have hK : 0 ≤ K := by positivity
  have hK' : 0 ≤ K' := by positivity
  refine ⟨Real.sqrt (K ^ 2 + 2 * ((2 * |L| + δ₀) * K * K')), Real.sqrt_nonneg _, fun φ hφ hsupp B hB hφB => ?_⟩
  obtain ⟨R₂, Λ₂, hR2, hΛ2, hR2', hΛ2'⟩ := smo_data (smo_deriv hφ)
  obtain ⟨R₃, -, hR3, -, hR3', -⟩ := smo_data hφ
  let M : ℝ := max R₂ R₃
  -- the lattice spacing is small
  have hlim : Tendsto (fun N => (Λ₂ * eps δ₀ N) ^ 2 * (2 * (M + eps δ₀ N) + eps δ₀ N)) atTop (𝓝 ((Λ₂ * 0) ^ 2 * (2 * (M + 0) + 0))) :=
    (((eps_lim δ₀).const_mul Λ₂).pow 2).mul ((((eps_lim δ₀).const_add M).const_mul 2).add (eps_lim δ₀))
  rw [mul_zero, zero_pow two_ne_zero, zero_mul] at hlim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show (0 : ℝ) < B ^ 2 by positivity))
  refine ⟨N₁, fun N hN => ?_⟩
  have hε := eps_pos' δ₀ hδ N
  have hle := eps_le δ₀ hδ N
  -- the torus is large
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * ((max M R₁) / eps δ₀ N + 2))
  refine ⟨n₁, fun n hn hadm => ?_⟩
  haveI : NeZero n := ⟨admissible_ne_zero j N n hj hadm⟩
  have hn2 : max M R₁ < eps δ₀ N * ((n : ℝ) / 2 - 2) := by
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (max M R₁) / eps δ₀ N < (n : ℝ) / 2 - 2 := by linarith
    rwa [div_lt_iff₀ hε, mul_comm] at h2
  let D : ZMod n → ℝ := fun k => deriv φ (eps δ₀ N * k.valMinAbs)
  let P : ZMod n → ℝ := fun k => φ (eps δ₀ N * (k.valMinAbs + 0))
  let Q : ZMod n → ℝ := fun k => ψ (eps δ₀ N * (k.valMinAbs + 1 / 2))
  have hz : Zbox δ₀ ℓ (δm N n) N n 0 = 1 := R2.Zbox_zero δ₀ ℓ (δm N n) hδ N n (NeZero.ne n)
  rw [← hz]
  refine (Zbox_diff δ₀ ℓ (δm N n) hδ N n (admissible_even j N n hje hadm) _ _ (bco (Real.sqrt (eps δ₀ N) ^ 3) (eps δ₀ N) D P Q) fun γ A m hm => ?_).trans ?_
  · rw [← parts (Real.sqrt (eps δ₀ N) ^ 3) (eps δ₀ N) D P Q _ (curv_closed γ A m hm), sum_plaq, sub_zero]
    refine sum_congr rfl fun x _ => ?_
    rw [cof_01, cof_02, cof_12]
    show _ = Real.sqrt (eps δ₀ N) ^ 3 * (deriv φ (eps δ₀ N * (x 2).valMinAbs) * ψ (eps δ₀ N * ((x 0).valMinAbs + 1 / 2)) * ψ (eps δ₀ N * ((x 1).valMinAbs + 1 / 2))) * _
    ring
  rw [sum_bco hε]
  have b1 : eps δ₀ N * ∑ k, (D k - (P (k + 1) - P k) / eps δ₀ N) ^ 2 ≤ B ^ 2 := by
    refine (err_sum hφ (R := M) (hR2.trans (le_max_left _ _)) hΛ2 (fun t ht => (hR3' t ht).trans (le_max_right _ _)) (fun t ht => (hR2' t ht).trans (le_max_left _ _))
      hΛ2' hε n (lt_of_le_of_lt (le_max_left _ _) hn2)).trans (hN₁ N hN).le
  have b2 : eps δ₀ N * ∑ k, Q k ^ 2 ≤ K := by
    refine (hsum (eps δ₀ N) hε (1 / 2) (by norm_num) (by norm_num) n).trans ?_
    show _ ≤ (∫ t, ψ t ^ 2) + Λ * δ₀ * (2 * (R + δ₀))
    gcongr
  have b3 : eps δ₀ N * ∑ k, P k ^ 2 ≤ B ^ 2 * (2 * |L| + δ₀) := by
    refine (few_torus (G := fun k => φ (eps δ₀ N * (k + 0)) ^ 2) (sq_nonneg B) (abs_nonneg L) hε (fun k => ?_) (fun k hk => ?_) n).trans ?_
    · show φ (eps δ₀ N * (k + 0)) ^ 2 ≤ B ^ 2
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφB _) 2
    · have h1 : φ (eps δ₀ N * (k + 0)) ≠ 0 := fun h => hk (by show φ (eps δ₀ N * (k + 0)) ^ 2 = 0; rw [h]; simp)
      have h2 := hsupp _ h1
      rw [add_zero] at h2
      rw [abs_of_nonneg h2.1]
      exact h2.2.trans (le_abs_self L)
    · gcongr
  have b4 : eps δ₀ N * ∑ k, ((Q (k + 1) - Q k) / eps δ₀ N) ^ 2 ≤ K' := by
    refine (quot_sum hR1 hΛ1 hRψ hΛψ hε n (lt_of_le_of_lt (le_max_right _ _) hn2)).trans ?_
    show _ ≤ Λ₁ ^ 2 * (2 * (R₁ + 2 * δ₀) + δ₀)
    gcongr
  have p2 : 0 ≤ eps δ₀ N * ∑ k, Q k ^ 2 := mul_nonneg hε.le (sum_nonneg fun _ _ => sq_nonneg _)
  have p3 : 0 ≤ eps δ₀ N * ∑ k, P k ^ 2 := mul_nonneg hε.le (sum_nonneg fun _ _ => sq_nonneg _)
  have p4 : 0 ≤ eps δ₀ N * ∑ k, ((Q (k + 1) - Q k) / eps δ₀ N) ^ 2 := mul_nonneg hε.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hC : 0 ≤ K ^ 2 + 2 * ((2 * |L| + δ₀) * K * K') := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e : (Real.sqrt (K ^ 2 + 2 * ((2 * |L| + δ₀) * K * K')) * B) ^ 2 = (K ^ 2 + 2 * ((2 * |L| + δ₀) * K * K')) * B ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
  rw [e]
  have t1 := mul_le_mul b1 (pow_le_pow_left₀ p2 b2 2) (sq_nonneg _) (sq_nonneg B)
  have t2 := mul_le_mul (mul_le_mul b3 b2 p2 (by positivity)) b4 p4 (by positivity)
  linarith

end PaperLean

#print axioms PaperLean.srcDeriv
