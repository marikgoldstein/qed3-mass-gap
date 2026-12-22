import PaperOneD

/-!
# The density of one structure, assembly, part E: the integrand; the exchange of the integers and the live labels
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace OsP

/-! ## the exchange of the integrals -/

section Fub

variable {Ω L V : Type} [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace V] [Countable L] [MeasurableSingletonClass L]

/-- the regrouping of three variables. -/
theorem mp_re (μ : Measure Ω) [SigmaFinite μ] (ν : Measure V) [SigmaFinite ν] :
    MeasurePreserving (fun p : (Ω × V) × L => (((p.1.1, p.2), p.1.2) : (Ω × L) × V)) ((μ.prod ν).prod (Measure.count : Measure L)) ((μ.prod (Measure.count : Measure L)).prod ν) := by
  have a1 := measurePreserving_prodAssoc μ ν (Measure.count : Measure L)
  have a2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := (Measure.count : Measure L)))
  have a3 := (measurePreserving_prodAssoc μ (Measure.count : Measure L) ν).symm
  exact a3.comp (a2.comp a1)

/-- **exchange**: a function `Z` of `q` and an integer label, a nonnegative function `B` of `q` and the live labels, `G` the integral of `B` where it is finite. -/
theorem fub (μ : Measure Ω) [SigmaFinite μ] (ν : Measure V) [SigmaFinite ν] (Z : Ω × L → ℂ) (hZ : Measurable Z) (B : Ω × V → ℝ) (hB : Measurable B) (hB0 : ∀ p, 0 ≤ B p) (G : Ω → ℝ)
    (hG : ∀ q, ∫⁻ v, ENNReal.ofReal (B (q, v)) ∂ν ≠ ⊤ → ((G q : ℝ) : ℂ) = ∫ v, ((B (q, v) : ℝ) : ℂ) ∂ν) (hfin : ∫⁻ p, (∑' l, ‖Z (p.1, l)‖ₑ) * ENNReal.ofReal (B p) ∂(μ.prod ν) ≠ ⊤) :
    Integrable (fun p : Ω × L => Z p * ((G p.1 : ℝ) : ℂ)) (μ.prod Measure.count) ∧ ∫ p, (∑' l, Z (p.1, l)) * ((B p : ℝ) : ℂ) ∂(μ.prod ν) = ∫ p, Z p * ((G p.1 : ℝ) : ℂ) ∂(μ.prod Measure.count) := by
  have he := mp_re (L := L) μ ν
  let J : (Ω × L) × V → ℂ := fun p => Z p.1 * ((B (p.1.1, p.2) : ℝ) : ℂ)
  have hb1 : Measurable fun p : (Ω × L) × V => ((p.1.1, p.2) : Ω × V) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hJm : Measurable J := (hZ.comp measurable_fst).mul (Complex.measurable_ofReal.comp (hB.comp hb1))
  have hJe : ∀ p, ‖J p‖ₑ = ‖Z p.1‖ₑ * ENNReal.ofReal (B (p.1.1, p.2)) := fun p => by
    show ‖Z p.1 * ((B (p.1.1, p.2) : ℝ) : ℂ)‖ₑ = _
    rw [enorm_mul, RpP.en_real (hB0 _)]
  have hJ : Integrable J ((μ.prod (Measure.count : Measure L)).prod ν) := by
    refine ⟨hJm.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖J p‖ₑ ∂_ < ⊤
    rw [← he.lintegral_comp hJm.enorm]
    have h1 : Measurable fun p : (Ω × V) × L => ‖J ((p.1.1, p.2), p.1.2)‖ₑ := hJm.enorm.comp he.measurable
    rw [lintegral_prod _ h1.aemeasurable]
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_top_iff_ne_top.2 hfin)
    refine lintegral_congr fun p => ?_
    rw [lintegral_count, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun l => hJe _
  -- the integral over the live labels
  have h2 : (fun p : Ω × L => ∫ v, J (p, v) ∂ν) =ᵐ[μ.prod Measure.count] fun p => Z p * ((G p.1 : ℝ) : ℂ) := by
    filter_upwards [hJ.prod_right_ae] with p hp
    show ∫ v, Z p * ((B (p.1, v) : ℝ) : ℂ) ∂ν = _
    rw [integral_const_mul]
    by_cases h0 : Z p = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hG p.1 ?_]
      have h3 : Integrable (fun v => ((B (p.1, v) : ℝ) : ℂ)) ν := (integrable_const_mul_iff (IsUnit.mk0 _ h0) _).1 hp
      have h4 := h3.2
      refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun v => ?_)) h4)
      exact (RpP.en_real (hB0 _)).symm
  refine ⟨hJ.integral_prod_left.congr h2, ?_⟩
  rw [← integral_congr_ae h2, ← integral_prod J hJ]
  have h5 : ∫ p, J p ∂((μ.prod (Measure.count : Measure L)).prod ν) = ∫ p : (Ω × V) × L, J ((p.1.1, p.2), p.1.2) ∂((μ.prod ν).prod (Measure.count : Measure L)) := by
    rw [← he.map_eq, integral_map he.measurable.aemeasurable hJm.aestronglyMeasurable]
  have h6 : Integrable (fun p : (Ω × V) × L => J ((p.1.1, p.2), p.1.2)) ((μ.prod ν).prod (Measure.count : Measure L)) := (he.integrable_comp hJm.aestronglyMeasurable).2 hJ
  rw [h5, integral_prod _ h6]
  refine integral_congr_ae ?_
  filter_upwards [h6.prod_right_ae] with p hp
  show _ = ∫ l, J ((p.1, l), p.2) ∂(Measure.count : Measure L)
  rw [integral_countable' hp, ← tsum_mul_right]
  refine tsum_congr fun l => ?_
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

end Fub

/-! ## algebra of one step -/

section Alg

theorem alg1 (c a S k b G : ℝ) (h : S * G = G) : (c : ℂ) * (((a * S : ℝ) : ℂ) * ((k * b : ℝ) : ℂ) * (G : ℂ)) = (c : ℂ) * ((a * k : ℝ) : ℂ) * ((G * b : ℝ) : ℂ) := by
  have h1 : (c : ℂ) * (((a * S : ℝ) : ℂ) * ((k * b : ℝ) : ℂ) * (G : ℂ)) = ((c * (a * k * b) * (S * G) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h]; push_cast; ring

theorem en_abs (x : ℝ) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal |x| := by rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

theorem alg2 {c a S k b G : ℝ} (h : S * G = G) (hS : 0 ≤ S) (hk : 0 ≤ k) (hG : 0 ≤ G) : ENNReal.ofReal c * (‖((a * S : ℝ) : ℂ)‖ₑ * ENNReal.ofReal (k * b) * ENNReal.ofReal G) = ENNReal.ofReal c * ‖((a * k : ℝ) : ℂ)‖ₑ * ENNReal.ofReal (G * b) := by
  have h1 : ENNReal.ofReal S * ENNReal.ofReal G = ENNReal.ofReal G := by rw [← ENNReal.ofReal_mul hS, h]
  rw [en_abs, en_abs, abs_mul, abs_mul, abs_of_nonneg hS, abs_of_nonneg hk, ENNReal.ofReal_mul (abs_nonneg a), ENNReal.ofReal_mul (abs_nonneg a), ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hG]
  calc _ = ENNReal.ofReal c * ENNReal.ofReal |a| * ENNReal.ofReal k * ENNReal.ofReal b * (ENNReal.ofReal S * ENNReal.ofReal G) := by ring
    _ = _ := by rw [h1]; ring

theorem alg3 (c e T S k b G : ℝ) (Z : ℂ) (h : S * G = G) : (c : ℂ) * (((e * T * S : ℝ) : ℂ) * Z * ((k * b : ℝ) : ℂ) * (G : ℂ)) = (c : ℂ) * ((e : ℂ) * Z * (k : ℂ)) * ((G * b : ℝ) : ℂ) * (T : ℂ) := by
  have h1 : (c : ℂ) * (((e * T * S : ℝ) : ℂ) * Z * ((k * b : ℝ) : ℂ) * (G : ℂ)) = ((c * e * T * k * b * (S * G) : ℝ) : ℂ) * Z := by push_cast; ring
  rw [h1, h]; push_cast; ring

theorem alg4 {c e T S k b G : ℝ} (Z : ℝ≥0∞) (h : S * G = G) (he : 0 ≤ e) (hT : 0 ≤ T) (hS : 0 ≤ S) (hk : 0 ≤ k) (hG : 0 ≤ G) :
    ENNReal.ofReal c * (ENNReal.ofReal (e * T * S) * Z * ENNReal.ofReal (k * b) * ENNReal.ofReal G) = ENNReal.ofReal c * (ENNReal.ofReal e * Z * ENNReal.ofReal k) * ENNReal.ofReal (G * b) * ENNReal.ofReal T := by
  have h1 : ENNReal.ofReal S * ENNReal.ofReal G = ENNReal.ofReal G := by rw [← ENNReal.ofReal_mul hS, h]
  rw [ENNReal.ofReal_mul (mul_nonneg he hT), ENNReal.ofReal_mul he, ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hG]
  calc _ = ENNReal.ofReal c * ENNReal.ofReal e * ENNReal.ofReal T * Z * ENNReal.ofReal k * ENNReal.ofReal b * (ENNReal.ofReal S * ENNReal.ofReal G) := by ring
    _ = _ := by rw [h1]; ring

/-- the kernel as a product over a set of coarse sites and over the others. -/
theorem kr_split {n : ℕ} [NeZero n] (Z : Yy (5 * n)) (y : Yy n) (S : Finset (Si n)) :
    kr Z y = (∏ y₁ ∈ S, (Real.pi⁻¹ * Real.exp (-kerX y Z y₁))) * ∏ y₁ ∈ univ \ S, (Real.pi⁻¹ * Real.exp (-kerX y Z y₁)) := by
  rw [mul_comm, prod_sdiff (subset_univ S)]
  unfold kr kerD kerX
  exact prod_congr rfl fun x _ => by rw [one_div]

end Alg

/-! ## the integrand -/

section Integrand

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (K : ℝ) (n : ℕ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (σ : Fam g) (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1)
  (q : ∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) (v : ∀ i : Fin (n + 1), LX (i : ℕ) (HO σ i))

/-- the variables of a step; the fields of the family; the path. -/
def Ta (i : ℕ) : TT (HO σ) i := exT (TT (HO σ)) (t00 (HO σ)) (n + 1) (zp σ (q, v)) i
def Va (i : ℕ) : Lb (side M i) → ℝ := exL (exT (fun i => LX i (HO σ i)) (l00 σ) (n + 1) v i)
def Ya [LamR] (i : ℕ) : Yy (side M i) := P.fldV σ (glu n σ w) y (Va n σ v) i
def Pa [LamR] (i : ℕ) : Yy (side M i) := pth (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) (n + 1)) y (exT (TT (HO σ)) (t00 (HO σ)) (n + 1) (zp σ (q, v))) i

variable {P K n X σ y w q v}

theorem cnX_Ya [LamR] (hq : ∀ h : Fin (n + 1), exH (q h) = glu n σ w h) {i : ℕ} (hi : i < n + 1) : P.cnX i (HO σ i) (Ya P n σ y w v i) (Ta n σ q v i) = Ya P n σ y w v (i + 1) := by
  have h1 : Ya P n σ y w v (i + 1) = P.cn i σ (Ya P n σ y w v i) (glu n σ w) (exL (exT (fun i => LX i (HO σ i)) (l00 σ) (n + 1) v i)) := rfl
  rw [h1, cn_eq]
  have h2 : Ta n σ q v i = (exT (fun i => HX i (HO σ i)) (h00 σ) (n + 1) q i, exT (fun i => LX i (HO σ i)) (l00 σ) (n + 1) v i) := exT_zp σ (q, v) i
  have h3 : exT (fun i => HX i (HO σ i)) (h00 σ) (n + 1) q i = q ⟨i, hi⟩ := dif_pos hi
  have h4 : reH (glu n σ w i) = q ⟨i, hi⟩ := by
    have h5 := hq ⟨i, hi⟩
    exact (congrArg reH h5.symm).trans (reH_exH _)
  rw [h2, h3, h4]

theorem Pa_Ya [LamR] (hq : ∀ h : Fin (n + 1), exH (q h) = glu n σ w h) : ∀ i, i ≤ n + 1 → Pa P n σ y q v i = Ya P n σ y w v i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have h1 : Pa P n σ y q v (i + 1) = phi P (HO σ) (n + 1) i (Pa P n σ y q v i) (Ta n σ q v i) := rfl
    rw [h1, ih (by omega)]
    have h2 : phi P (HO σ) (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) = P.cnX i (HO σ i) (Ya P n σ y w v i) (Ta n σ q v i) := if_pos (by omega)
    rw [h2]
    exact cnX_Ya hq (by omega)

variable (P K n σ y w)

/-- the products over the components. -/
def tP [LamR] (i : ℕ) : ℝ := ∏ c : ↥σ, P.tC n c.1 y (w c) K i
def kP [LamR] (i : ℕ) : ℝ := ∏ c : ↥σ, P.kC n c.1 y (w c) i
def Dt [LamR] : ℝ := (∏ h ∈ range (n + 1), kP P n σ y w h) * ∏ h ∈ range n, tP P K n σ y w h
def e0 : ℝ := Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (5 * side M n)))
def bT [LamR] (i : ℕ) : ℝ := brT P σ (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i)

variable {P K n σ y w}

theorem kP_nn [LamR] (i : ℕ) : 0 ≤ kP P n σ y w i := prod_nonneg fun c _ => prod_nonneg fun _ _ => by positivity
theorem cst_nn (he : ∀ i, 0 ≤ P.p.eh i) (h : ℕ) (R : Finset (Si (side M h))) : 0 ≤ cst P h R := pow_nonneg (div_nonneg (he _) (by positivity)) _

theorem bT_eq [LamR] (hq : ∀ h : Fin (n + 1), exH (q h) = glu n σ w h) {i : ℕ} (hi : i < n + 1) : bT P n σ y w (q := q) (v := v) i =
    P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2) * ∏ y₁ ∈ univ \ RR σ i, (Real.pi⁻¹ * Real.exp (-kerX (n := side M i) (Ya P n σ y w v i) (Ya P n σ y w v (i + 1)) y₁)) := by
  let f2 : Yy (side M (i + 1)) → ℝ := fun Z => P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2) * ∏ y₁ ∈ univ \ RR σ i, (Real.pi⁻¹ * Real.exp (-kerX (n := side M i) (Ya P n σ y w v i) Z y₁))
  have h1 : bT P n σ y w (q := q) (v := v) i = f2 (P.cnX i (HO σ i) (Ya P n σ y w v i) (Ta n σ q v i)) := if_pos hi
  rw [h1, cnX_Ya hq hi]

/-- where the windows of `GG` are not 0 the others are 1. -/
theorem win_mul [LamR] (hW : ∀ i, i < n + 1 → ∀ (y : Yy (side M i)) (p : HX i (HO σ i) × LX i (HO σ i)), P.wnG i (HO σ i) y (exL p.2) ≠ 0 → P.wnS K i (HO σ i) (P.cnX i (HO σ i) y p) y = 1)
    (hq : ∀ h : Fin (n + 1), exH (q h) = glu n σ w h) {i : ℕ} (hi : i < n + 1) :
    P.wnS K i (HO σ i) (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i) * P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2) = P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2) := by
  by_cases h0 : P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2) = 0
  · rw [h0, mul_zero]
  · have h1 := hW i hi (Ya P n σ y w v i) (Ta n σ q v i) h0
    rw [cnX_Ya hq hi] at h1
    rw [h1, one_mul]

variable (θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℂ) (Θ : ∀ i, Yy (5 * side M i) → Yy (side M i) → ℝ≥0∞)

theorem gg_eq [LamR] (hq : ∀ h : Fin (n + 1), exH (q h) = glu n σ w h) {i : ℕ} (hi : i < n + 1) : gg P (HO σ) (RR σ) θ (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) =
    (cst P i (RR σ i) : ℂ) * (θ i (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i) * (kr (n := side M i) (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i) : ℂ) * (P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2) : ℂ)) := by
  let f : Yy (side M (i + 1)) → ℂ := fun Z => (cst P i (RR σ i) : ℂ) * (θ i Z (Ya P n σ y w v i) * (kr (n := side M i) Z (Ya P n σ y w v i) : ℂ) * (P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2) : ℂ))
  have h1 : gg P (HO σ) (RR σ) θ (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) = f (P.cnX i (HO σ i) (Ya P n σ y w v i) (Ta n σ q v i)) := if_pos hi
  rw [h1, cnX_Ya hq hi]

theorem GG_eq [LamR] (hq : ∀ h : Fin (n + 1), exH (q h) = glu n σ w h) {i : ℕ} (hi : i < n + 1) : GG' P (HO σ) (RR σ) Θ (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) =
    ENNReal.ofReal (cst P i (RR σ i)) * (Θ i (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i) * ENNReal.ofReal (kr (n := side M i) (Ya P n σ y w v (i + 1)) (Ya P n σ y w v i)) * ENNReal.ofReal (P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2))) := by
  let f : Yy (side M (i + 1)) → ℝ≥0∞ := fun Z => ENNReal.ofReal (cst P i (RR σ i)) * (Θ i Z (Ya P n σ y w v i) * ENNReal.ofReal (kr (n := side M i) Z (Ya P n σ y w v i)) * ENNReal.ofReal (P.wnG i (HO σ i) (Ya P n σ y w v i) (exL (Ta n σ q v i).2)))
  have h1 : GG' P (HO σ) (RR σ) Θ (n + 1) i (Ya P n σ y w v i) (Ta n σ q v i) = f (P.cnX i (HO σ i) (Ya P n σ y w v i) (Ta n σ q v i)) := if_pos hi
  rw [h1, cnX_Ya hq hi]

end Integrand

end OsP

end

end PaperLean
