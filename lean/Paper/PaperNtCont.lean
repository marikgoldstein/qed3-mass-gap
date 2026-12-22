import PaperNTs
import PaperRtwo

/-!
# Continuity in the mean square norm of the time profile (E1): `SrcCont`

`|E exp(iΦ(f)) - E exp(iΦ(g))| ≤ (E Φ(f - g)²)^(1/2) ≤ (∑ a_p²)^(1/2)`, `a_p` the coefficients of `Φ(f - g)` (`Zbox_diff`, from `TorusLib.torusJensen` and the Gaussian bound of the second moment, `HiggsIF.GaussianMoments`).
For the sources `tsrc φ ψ` the sum is the product of three one-dimensional sums `ε ∑ φ(ε k)²`, `ε ∑ ψ(ε(k + 1/2))²` (`sum_cof`), and each is at most the integral plus `Λ ε (2 (R + ε))` (`riem`), uniformly in the side of the torus.
The constant is `C = ∫ ψ² + 2 Λ δ₀ (R + δ₀)`, `R` and `Λ` the support and the Lipschitz constant of `ψ²`.
-/

set_option autoImplicit false

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open scoped BigOperators Classical

namespace PaperLean
namespace ContP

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

end

end ContP

open ContP in
/-- **E1.** -/
theorem srcCont [LamR] : SrcCont := by
  intro δ₀ ℓ hδ j hj hje δm ψ hψ
  obtain ⟨R, Λ, hR, hΛ, hsum⟩ := riem_sq hψ
  have hψ0 : 0 ≤ ∫ t, ψ t ^ 2 := integral_nonneg fun t => sq_nonneg _
  refine ⟨(∫ t, ψ t ^ 2) + Λ * δ₀ * (2 * (R + δ₀)), by positivity, fun φ₁ φ₂ h₁ h₂ B hB hint => ?_⟩
  obtain ⟨R', Λ', hR', hΛ', hsum'⟩ := riem_sq (smo_sub h₁ h₂)
  -- the lattice spacing is small
  have hlim : Tendsto (fun N => (∫ t, (φ₁ t - φ₂ t) ^ 2) + Λ' * eps δ₀ N * (2 * (R' + eps δ₀ N))) atTop
      (𝓝 ((∫ t, (φ₁ t - φ₂ t) ^ 2) + Λ' * 0 * (2 * (R' + 0)))) :=
    ((((eps_lim δ₀).const_mul Λ').mul (((eps_lim δ₀).const_add R').const_mul 2))).const_add _
  rw [mul_zero, zero_mul, add_zero] at hlim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually_lt_const hint)
  refine ⟨N₁, fun N hN => ⟨0, fun n _ hadm => ?_⟩⟩
  haveI : NeZero n := ⟨admissible_ne_zero j N n hj hadm⟩
  have hε := eps_pos' δ₀ hδ N
  have hle := eps_le δ₀ hδ N
  refine (Zbox_diff δ₀ ℓ (δm N n) hδ N n (admissible_even j N n hje hadm) _ _ (cof (eps δ₀ N) (tsrc φ₁ ψ - tsrc φ₂ ψ)) fun _ _ _ _ => rfl).trans ?_
  have e : tsrc φ₁ ψ - tsrc φ₂ ψ = tsrc (fun t => φ₁ t - φ₂ t) ψ := by
    funext x i k; simp only [tsrc, Pi.sub_apply]; ring
  rw [e, sum_cof hε.le]
  have b1 := (hsum' (eps δ₀ N) hε 0 le_rfl zero_le_one n).trans (hN₁ N hN).le
  have b2 : eps δ₀ N * ∑ k : ZMod n, ψ (eps δ₀ N * (k.valMinAbs + 1 / 2)) ^ 2 ≤ (∫ t, ψ t ^ 2) + Λ * δ₀ * (2 * (R + δ₀)) := by
    refine (hsum (eps δ₀ N) hε (1 / 2) (by norm_num) (by norm_num) n).trans ?_
    gcongr
  have p2 : 0 ≤ eps δ₀ N * ∑ k : ZMod n, ψ (eps δ₀ N * (k.valMinAbs + 1 / 2)) ^ 2 := mul_nonneg hε.le (sum_nonneg fun _ _ => sq_nonneg _)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (p2.trans b2) hB.le, ?_⟩
  rw [show (((∫ t, ψ t ^ 2) + Λ * δ₀ * (2 * (R + δ₀))) * B) ^ 2 = B ^ 2 * ((∫ t, ψ t ^ 2) + Λ * δ₀ * (2 * (R + δ₀))) ^ 2 by ring]
  exact mul_le_mul b1 (pow_le_pow_left₀ p2 b2 2) (sq_nonneg _) (sq_nonneg _)

end PaperLean

#print axioms PaperLean.srcCont
