import PaperOneC
import PaperUnrProof

/-!
# The density of one structure, assembly, part D: the integral over the live labels as a chain; the fields along the chain
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace OsP

/-! ## the chain for real nonnegative factors -/

section ChainR

variable (S T : ℕ → Type) [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (T i)] (τ : ∀ i, Measure (T i)) (Φ : ∀ i, S i → T i → S (i + 1)) (b : ∀ i, S i → T i → ℝ) (G : ∀ i, S i → ℝ)

def Adn : (k i : ℕ) → S i → ℝ≥0∞
  | 0, i => fun y => ENNReal.ofReal (G i y)
  | k + 1, i => fun y => ∫⁻ t, ENNReal.ofReal (b i y t) * Adn k (i + 1) (Φ i y t) ∂(τ i)

/-- **the chain for real nonnegative factors**, where the integral with values in `[0, ∞]` is finite. -/
theorem chain_r [∀ i, SigmaFinite (τ i)] (N : ℕ) (hΦ : ∀ i, Measurable fun p : S i × T i => Φ i p.1 p.2) (d : ∀ i, T i) (hb : ∀ i, Measurable fun p : S i × T i => b i p.1 p.2) (hb0 : ∀ i y t, 0 ≤ b i y t)
    (hG : Measurable (G N)) (hG0 : ∀ y, 0 ≤ G N y) (hr : ∀ i, i < N → ∀ y, G i y = ∫ t, b i y t * G (i + 1) (Φ i y t) ∂(τ i)) (y : S 0)
    (hfin : ∫⁻ t : (∀ i : Fin N, T i), ENNReal.ofReal (prP S T Φ d N b (G N) y t) ∂(Measure.pi fun i : Fin N => τ i) ≠ ⊤) :
    ((G 0 y : ℝ) : ℂ) = ∫ t : (∀ i : Fin N, T i), ((prP S T Φ d N b (G N) y t : ℝ) : ℂ) ∂(Measure.pi fun i : Fin N => τ i) := by
  have hAN : Adn S T τ Φ b G (N - N) N = fun y => ENNReal.ofReal (G N y) := by rw [Nat.sub_self]; rfl
  have hr' : ∀ i, i < N → ∀ y, Adn S T τ Φ b G (N - i) i y = ∫⁻ t, ENNReal.ofReal (b i y t) * Adn S T τ Φ b G (N - (i + 1)) (i + 1) (Φ i y t) ∂(τ i) := by
    intro i hi y'
    have e : N - i = (N - (i + 1)) + 1 := by omega
    rw [e]; rfl
  have hGb : ∀ i, Measurable fun p : S i × T i => ENNReal.ofReal (b i p.1 p.2) := fun i => (hb i).ennreal_ofReal
  have hAm : Measurable (Adn S T τ Φ b G (N - N) N) := by rw [hAN]; exact hG.ennreal_ofReal
  have c1 := chain_l N S T τ Φ hΦ d (fun i y t => ENNReal.ofReal (b i y t)) hGb (fun i => Adn S T τ Φ b G (N - i) i) hAm hr' y
  have hBl : ∀ t : (∀ i : Fin N, T i), prP S T Φ d N (fun i y t => ENNReal.ofReal (b i y t)) (Adn S T τ Φ b G (N - N) N) y t = ENNReal.ofReal (prP S T Φ d N b (G N) y t) := by
    intro t
    rw [hAN]
    unfold prP
    rw [ENNReal.ofReal_mul (prod_nonneg fun _ _ => hb0 _ _ _), ENNReal.ofReal_prod_of_nonneg fun _ _ => hb0 _ _ _]
  have hA0 : Adn S T τ Φ b G (N - 0) 0 y ≠ ⊤ := by
    have h1 := c1.trans (lintegral_congr hBl)
    intro h2
    exact hfin (h1.symm.trans h2)
  have c2 := (chain_b N S T τ Φ hΦ d (fun i y t => ENNReal.ofReal (b i y t)) hGb (fun i => Adn S T τ Φ b G (N - i) i) hAm hr' (fun i y t => ((b i y t : ℝ) : ℂ)) (fun i => Complex.measurable_ofReal.comp (hb i)) (fun i y t => le_of_eq (RpP.en_real (hb0 i y t)))
    (fun i y => ((G i y : ℝ) : ℂ)) (Complex.measurable_ofReal.comp hG) (fun y' => by rw [hAN]; exact le_of_eq (RpP.en_real (hG0 y'))) (fun i hi y' _ => by
      show ((G i y' : ℝ) : ℂ) = ∫ t, ((b i y' t : ℝ) : ℂ) * ((G (i + 1) (Φ i y' t) : ℝ) : ℂ) ∂(τ i)
      rw [hr i hi y', ← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => Complex.ofReal_mul _ _)) y hA0).2
  refine c2.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  show (∏ i ∈ range N, ((b i (pth S T Φ y (exT T d N t) i) (exT T d N t i) : ℝ) : ℂ)) * ((G N (pth S T Φ y (exT T d N t) N) : ℝ) : ℂ) = (((∏ i ∈ range N, b i (pth S T Φ y (exT T d N t) i) (exT T d N t i)) * G N (pth S T Φ y (exT T d N t) N) : ℝ) : ℂ)
  rw [Complex.ofReal_mul, Complex.ofReal_prod]

end ChainR

section GGc

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (σ : Fam g)

/-- held labels as held variables. -/
def reH {h : ℕ} {H : Finset (Si (side M (h + 1)))} (q : (Si (side M (h + 1)) → ℂ) × (frB (side M h) → ℝ)) : HX h H := (fun x => q.1 x.1, fun b => q.2 b.1)

theorem reH_exH {h : ℕ} {H : Finset (Si (side M (h + 1)))} (q : HX h H) : reH (exH q) = q := by
  refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
  · show (if e : x.1 ∈ H then q.1 ⟨x.1, e⟩ else 0) = _; rw [dif_pos x.2]
  · show (if e : b.1.1.1 ∈ H then q.2 ⟨b.1, e⟩ else 0) = _; rw [dif_pos b.2]

/-- the configuration of a step of the family in terms of its held variables. -/
theorem cn_eq [LamR] (W : Wd M) (i : ℕ) (y : Yy (side M i)) (v : LX i (HO σ i)) : P.cn i σ y W (exL v) = P.cnX i (HO σ i) y (reH (W i), v) := by
  rw [cnX_eq]
  refine (cnf_held P.p (P.s i) P.c₇ W (W i) rfl y (exL v)).trans ?_
  have h1 : ∀ x, (if x ∈ HO σ i then (W i).1 x else P.p.zc i (P.s i) P.c₇ y x + ((exL v (Sum.inl (x, 0)) : ℂ) + Complex.I * (exL v (Sum.inl (x, 1)) : ℂ))) =
      if x ∈ HO σ i then (exH (reH (H := HO σ i) (W i))).1 x else P.p.zc i (P.s i) P.c₇ y x + ((exL v (Sum.inl (x, 0)) : ℂ) + Complex.I * (exL v (Sum.inl (x, 1)) : ℂ)) := by
    intro x
    by_cases hx : x ∈ HO σ i
    · rw [if_pos hx, if_pos hx]; show _ = if e : x ∈ HO σ i then (W i).1 x else 0; rw [dif_pos hx]
    · rw [if_neg hx, if_neg hx]
  have h2 : ∀ b : frB (side M i), (if b.1.1 ∈ HO σ i then (W i).2 b else P.p.tc i (P.s i) P.c₇ y b + P.p.ek i * exL v (Sum.inr b)) =
      if b.1.1 ∈ HO σ i then (exH (reH (H := HO σ i) (W i))).2 b else P.p.tc i (P.s i) P.c₇ y b + P.p.ek i * exL v (Sum.inr b) := by
    intro b
    by_cases hx : b.1.1 ∈ HO σ i
    · rw [if_pos hx, if_pos hx]; show _ = if e : b.1.1 ∈ HO σ i then (W i).2 b else 0; rw [dif_pos hx]
    · rw [if_neg hx, if_neg hx]
  exact Prod.ext (funext h1) (congrArg (fun f => fib y.2 (lnk f)) (funext h2))

/-- the live factor of a step: windows of the live sites and the kernels at the coarse sites that are not removed. -/
def brT [LamR] (N i : ℕ) (y : Yy (side M i)) (t : TT (HO σ) i) : ℝ :=
  if i < N then P.wnG i (HO σ i) y (exL t.2) * ∏ y₁ ∈ univ \ RR σ i, (Real.pi⁻¹ * Real.exp (-kerX y (P.cnX i (HO σ i) y t) y₁)) else 0
/-- the weight of the live part at the finest level. -/
def topE [LamR] (i : ℕ) (y : Yy (side M i)) : ℝ := Real.exp (-∑ q ∈ univ \ RR σ i, ((P.topF i).mS σ y (fun _ => (fun _ => 0, fun _ => 0)) q + (P.topF i).WS σ y (fun _ => (fun _ => 0, fun _ => 0)) q))

theorem brT_nn [LamR] (N i : ℕ) (y : Yy (side M i)) (t : TT (HO σ) i) : 0 ≤ brT P σ N i y t := by
  unfold brT
  split_ifs
  · exact mul_nonneg (wnG_nn _ _) (prod_nonneg fun _ _ => by positivity)
  · exact le_rfl

theorem ms_kerX {n : ℕ} [NeZero n] (q : Si n) : Measurable fun p : Yy n × Yy (5 * n) => kerX p.1 p.2 q := by
  have h1 : Measurable fun p : Yy n × Yy (5 * n) => p.1.1 q := (measurable_pi_apply q).comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun p : Yy n × Yy (5 * n) => cl p.2.2 := AvP.meas_cl.comp (measurable_snd.comp measurable_snd)
  have h3 : Measurable fun p : Yy n × Yy (5 * n) => p.2.1 := measurable_fst.comp measurable_snd
  have h4 := (AvP.meas_avz q).comp (h2.prodMk h3)
  have h5 := (h1.sub h4).norm.pow_const 2
  exact h5

theorem ms_brT [LamR] {N : ℕ} (L : ∀ h, h < N → ScP.Law P h) (i : ℕ) : Measurable fun p : Yy (side M i) × TT (HO σ) i => brT P σ N i p.1 p.2 := by
  unfold brT
  by_cases hi : i < N
  · simp only [if_pos hi]
    have h1 := ms_wnG (H := HO σ i) (L i hi)
    have h2 := ms_cnX (H := HO σ i) (L i hi)
    refine h1.mul (Finset.measurable_prod _ fun y₁ _ => ?_)
    have h3 : Measurable fun p : Yy (side M i) × TT (HO σ) i => ((p.1, P.cnX i (HO σ i) p.1 p.2) : Yy (side M i) × Yy (5 * side M i)) := measurable_fst.prodMk h2
    have h4 := (ms_kerX (n := side M i) y₁).comp h3
    exact (Real.measurable_exp.comp h4.neg).const_mul _
  · simp only [if_neg hi]; exact measurable_const

theorem ms_topE [LamR] (i : ℕ) : Measurable (topE P σ i) := by
  unfold topE RPar.topF
  refine Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _ fun q _ => Measurable.add (Measurable.add (Measurable.add ?_ ?_) ?_) ?_))
  · refine (Finset.measurable_sum _ fun μ _ => ?_).const_mul _
    have h1 : Measurable fun y : Yy (side M i) => covD (cl y.2) y.1 (q, μ) := ((ScP.ms_linkC _).mul (ScP.ms_site _)).sub (ScP.ms_site _)
    exact h1.norm.pow_const 2
  · exact (((((ScP.ms_site q).norm.pow_const 2).sub_const _).pow_const 2).const_mul _)
  · refine (Finset.measurable_sum _ fun r _ => ?_).const_mul _
    exact ((Complex.measurable_arg.comp (ScP.ms_plaq r)).div_const _).pow_const 2
  · exact (((ScP.ms_site q).norm.pow_const 2).const_mul _ |>.sub_const _).const_mul _

/-- the variables of the steps from held and live variables. -/
def zp {N : ℕ} (p : (∀ i : Fin N, HX i (HO σ i)) × (∀ i : Fin N, LX i (HO σ i))) : ∀ i : Fin N, TT (HO σ) i := fun i => (p.1 i, p.2 i)
/-- the held labels from the held variables. -/
def h00 (i : ℕ) : HX i (HO σ i) := (fun _ => 0, fun _ => 0)
def l00 (i : ℕ) : LX i (HO σ i) := fun _ => 0
def Wq {N : ℕ} (q : ∀ i : Fin N, HX i (HO σ i)) : Wd M := fun i => exH (exT (fun i => HX i (HO σ i)) (h00 σ) N q i)

theorem exT_zp {N : ℕ} (p : (∀ i : Fin N, HX i (HO σ i)) × (∀ i : Fin N, LX i (HO σ i))) (i : ℕ) :
    exT (TT (HO σ)) (t00 (HO σ)) N (zp σ p) i = (exT (fun i => HX i (HO σ i)) (h00 σ) N p.1 i, exT (fun i => LX i (HO σ i)) (l00 σ) N p.2 i) := by
  unfold exT
  by_cases h : i < N
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; rfl

/-- the product of the live factors along the path. -/
def Bv [LamR] (N : ℕ) (y : Yy (side M 0)) (t : ∀ i : Fin N, TT (HO σ) i) : ℝ := prP (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) N) (t00 (HO σ)) N (brT P σ N) (topE P σ N) y t

theorem Bv_nn [LamR] (N : ℕ) (y : Yy (side M 0)) (t : ∀ i : Fin N, TT (HO σ) i) : 0 ≤ Bv P σ N y t := mul_nonneg (prod_nonneg fun _ _ => brT_nn P σ N _ _ _) (Real.exp_pos _).le

theorem ms_phi [LamR] {N : ℕ} (L : ∀ h, h < N → ScP.Law P h) (H : ∀ h, Finset (Si (side M (h + 1)))) (i : ℕ) : Measurable fun p : Yy (side M i) × TT H i => phi P H N i p.1 p.2 := by
  unfold phi
  by_cases hi : i < N
  · simp only [if_pos hi]; exact ms_cnX (H := H i) (L i hi)
  · simp only [if_neg hi]; exact measurable_const

theorem ms_zp {N : ℕ} : Measurable (zp (N := N) σ) := measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

theorem ms_Bv [LamR] {N : ℕ} (L : ∀ h, h < N → ScP.Law P h) (y : Yy (side M 0)) : Measurable (Bv P σ N y) := by
  have h1 := ms_prP (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) N) (ms_phi P L (HO σ)) (t00 (HO σ)) N (brT P σ N) (ms_brT P σ L) (topE P σ N) (ms_topE P σ N)
  have h2 := h1.comp (measurable_prodMk_left (x := y))
  exact h2

/-- the configurations and the factors of the live variables, for given held variables. -/
def phV [LamR] {N : ℕ} (q : ∀ i : Fin N, HX i (HO σ i)) (i : ℕ) (y : Yy (side M i)) (v : LX i (HO σ i)) : Yy (side M (i + 1)) := phi P (HO σ) N i y (exT (fun i => HX i (HO σ i)) (h00 σ) N q i, v)
def brV [LamR] {N : ℕ} (q : ∀ i : Fin N, HX i (HO σ i)) (i : ℕ) (y : Yy (side M i)) (v : LX i (HO σ i)) : ℝ := brT P σ N i y (exT (fun i => HX i (HO σ i)) (h00 σ) N q i, v)

theorem ms_pair {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (z : Z) : Measurable fun p : X × Y => ((p.1, (z, p.2)) : X × (Z × Y)) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

theorem ms_phV [LamR] {N : ℕ} (L : ∀ h, h < N → ScP.Law P h) (q : ∀ i : Fin N, HX i (HO σ i)) (i : ℕ) : Measurable fun p : Yy (side M i) × LX i (HO σ i) => phV P σ q i p.1 p.2 := by
  have h1 := (ms_phi P L (HO σ) i).comp (ms_pair (X := Yy (side M i)) (Y := LX i (HO σ i)) (exT (fun i => HX i (HO σ i)) (h00 σ) N q i))
  exact h1
theorem ms_brV [LamR] {N : ℕ} (L : ∀ h, h < N → ScP.Law P h) (q : ∀ i : Fin N, HX i (HO σ i)) (i : ℕ) : Measurable fun p : Yy (side M i) × LX i (HO σ i) => brV P σ q i p.1 p.2 := by
  have h1 := (ms_brT P σ L i).comp (ms_pair (X := Yy (side M i)) (Y := LX i (HO σ i)) (exT (fun i => HX i (HO σ i)) (h00 σ) N q i))
  exact h1

theorem pth_V [LamR] {N : ℕ} (q : ∀ i : Fin N, HX i (HO σ i)) (y : Yy (side M 0)) (v : ∀ i : Fin N, LX i (HO σ i)) (i : ℕ) :
    pth (fun i => Yy (side M i)) (fun i => LX i (HO σ i)) (phV P σ q) y (exT (fun i => LX i (HO σ i)) (l00 σ) N v) i = pth (fun i => Yy (side M i)) (TT (HO σ)) (phi P (HO σ) N) y (exT (TT (HO σ)) (t00 (HO σ)) N (zp σ (q, v))) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show phi P (HO σ) N i (pth _ _ (phV P σ q) y _ i) (exT (fun i => HX i (HO σ i)) (h00 σ) N q i, exT (fun i => LX i (HO σ i)) (l00 σ) N v i) = phi P (HO σ) N i (pth _ _ (phi P (HO σ) N) y _ i) (exT (TT (HO σ)) (t00 (HO σ)) N (zp σ (q, v)) i)
    rw [ih, exT_zp]

theorem Bv_eq [LamR] {N : ℕ} (q : ∀ i : Fin N, HX i (HO σ i)) (y : Yy (side M 0)) (v : ∀ i : Fin N, LX i (HO σ i)) :
    Bv P σ N y (zp σ (q, v)) = prP (fun i => Yy (side M i)) (fun i => LX i (HO σ i)) (phV P σ q) (l00 σ) N (brV P σ q) (topE P σ N) y v := by
  unfold Bv prP
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) ?_
  · show brT P σ N i _ _ = brT P σ N i (pth _ _ (phV P σ q) y _ i) (exT (fun i => HX i (HO σ i)) (h00 σ) N q i, exT (fun i => LX i (HO σ i)) (l00 σ) N v i)
    rw [pth_V, exT_zp]
  · show topE P σ N _ = topE P σ N (pth _ _ (phV P σ q) y _ N)
    rw [pth_V]

theorem GG_rec [LamR] {N : ℕ} (q : ∀ i : Fin N, HX i (HO σ i)) (i : ℕ) (hi : i < N) (y : Yy (side M i)) :
    P.GG σ (Wq σ q) (N - i) i y = ∫ v : LX i (HO σ i), brV P σ q i y v * P.GG σ (Wq σ q) (N - (i + 1)) (i + 1) (phV P σ q i y v) := by
  have e : N - i = (N - (i + 1)) + 1 := by omega
  rw [e]
  have h2 : P.GG σ (Wq σ q) ((N - (i + 1)) + 1) i y = ∫ v : LX i (HO σ i), (P.wnG i (HO σ i) y (exL v) * ∏ y₁ ∈ univ \ RR σ i, (Real.pi⁻¹ * Real.exp (-kerX y (P.cn i σ y (Wq σ q) (exL v)) y₁))) * P.GG σ (Wq σ q) (N - (i + 1)) (i + 1) (P.cn i σ y (Wq σ q) (exL v)) := rfl
  rw [h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have h3 : P.cn i σ y (Wq σ q) (exL v) = P.cnX i (HO σ i) y (exT (fun i => HX i (HO σ i)) (h00 σ) N q i, v) := by
    rw [cn_eq]
    show P.cnX i (HO σ i) y (reH (exH (exT (fun i => HX i (HO σ i)) (h00 σ) N q i)), v) = _
    rw [reH_exH]
  have h4 : phV P σ q i y v = P.cnX i (HO σ i) y (exT (fun i => HX i (HO σ i)) (h00 σ) N q i, v) := if_pos hi
  have h5 : brV P σ q i y v = P.wnG i (HO σ i) y (exL v) * ∏ y₁ ∈ univ \ RR σ i, (Real.pi⁻¹ * Real.exp (-kerX y (P.cnX i (HO σ i) y (exT (fun i => HX i (HO σ i)) (h00 σ) N q i, v)) y₁)) := if_pos hi
  show (P.wnG i (HO σ i) y (exL v) * ∏ y₁ ∈ univ \ RR σ i, (Real.pi⁻¹ * Real.exp (-kerX y (P.cn i σ y (Wq σ q) (exL v)) y₁))) * P.GG σ (Wq σ q) (N - (i + 1)) (i + 1) (P.cn i σ y (Wq σ q) (exL v)) = brV P σ q i y v * P.GG σ (Wq σ q) (N - (i + 1)) (i + 1) (phV P σ q i y v)
  rw [h5, h4, h3]

theorem GG_top [LamR] {N : ℕ} (q : ∀ i : Fin N, HX i (HO σ i)) : P.GG σ (Wq σ q) (N - N) N = topE P σ N := by
  rw [Nat.sub_self]; rfl

/-- **`GG` as one integral over all live labels**, for given held variables, where the integral with values in `[0, ∞]` is finite. -/
theorem GG_b [LamR] {N : ℕ} (L : ∀ h, h < N → ScP.Law P h) (q : ∀ i : Fin N, HX i (HO σ i)) (y : Yy (side M 0))
    (hfin : ∫⁻ v : (∀ i : Fin N, LX i (HO σ i)), ENNReal.ofReal (Bv P σ N y (zp σ (q, v))) ∂(Measure.pi fun _ => volume) ≠ ⊤) :
    ((P.GG σ (Wq σ q) N 0 y : ℝ) : ℂ) = ∫ v : (∀ i : Fin N, LX i (HO σ i)), ((Bv P σ N y (zp σ (q, v)) : ℝ) : ℂ) ∂(Measure.pi fun _ => volume) := by
  have ht := GG_top P σ q
  have h1 := chain_r (fun i => Yy (side M i)) (fun i => LX i (HO σ i)) (fun _ => volume) (phV P σ q) (brV P σ q) (fun i => P.GG σ (Wq σ q) (N - i) i) N (ms_phV P σ L q) (l00 σ) (ms_brV P σ L q) (fun i y v => brT_nn P σ N i y _)
    (by rw [ht]; exact ms_topE P σ N) (fun y' => by rw [ht]; exact (Real.exp_pos _).le) (fun i hi y' => GG_rec P σ q i hi y') y
  rw [ht] at h1
  simp only [← Bv_eq] at h1
  have h2 := h1 hfin
  rw [Nat.sub_zero] at h2
  exact h2

end GGc

end OsP

end

end PaperLean
