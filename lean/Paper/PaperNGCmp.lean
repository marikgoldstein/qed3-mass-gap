import PaperNGlow
import PaperNtG
import PaperNtMdl
import PaperNtFree
import PaperNtU
import PaperPriE

/-!
# `cmpOf : CmpOf` (module PaperNGlow): the comparison of the measures and the rarity of components

From `BulkW` and the library: `CmpT`. With `l = LL 0`, `lam = lamS P = exp(-l²/2)`, `W = exp(l²)`, `κ₀ = κ'/16`, `β = κ₀/8`, `H = Σ_z h_z`, `N(σ) = Σ_{c ∈ σ} |W c|`:
1. `famJ` : Jensen's inequality for a finite sum of integrals (`1 + x ≤ exp x`); no sigma type is needed.
2. `main` : for an exponent `E` and a bounded `H`: `ν*(H) - a/lam ≤` the true mean of `H`, and `β ν*(N) ≤ a + 2 lam sup |H|`, from bounds `a` for the logarithms of the
   partition functions with the signed densities, the absolute values, and the absolute values times `exp(β N)`.
3. `bad_mean`, `markov`, `ball_low`, `supp_low` : `Σ_z ν*(bad z) ≤ (2 rA + 1)³ ν*(N)`; the bad cubes are few; `|S c| ≥ (r + 1)³ ≥ l³`.
4. `low_true` : Jensen's inequality in the model, and `|∫ dnn U| ≤ ∫ |dnn| U` (`IntSumU` with `U = exp(-lam H)`); `mass_eq` : `IntSumU` with `U = 1`.
5. `num` : the numbers for `l` large, from `l³⁸ exp(-l) → 0`.
6. `point`, `cmpOf` : one point of the construction; the choice of the constants, as in `uniformNT` (`bounds_of` with the observables 1, `v = M³`).
Not used: `SchwarzLog`, `Even M`, `exp (LL 0) ≤ M` (the clause `side_le` of `RPar.Good` gives `100 r ≤ M`).
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGloc

namespace CmpP

/-! ## 1. Jensen's inequality for a finite sum of integrals -/

theorem famJ {S : Type} (s : Finset S) (X : S → Type) [∀ i, MeasureSpace (X i)] (w G : ∀ i, X i → ℝ) {B : ℝ}
    (hw : ∀ i ∈ s, Integrable (w i)) (hw0 : ∀ i ∈ s, ∀ x, 0 ≤ w i x) (hG : ∀ i ∈ s, Measurable (G i)) (hB : ∀ i ∈ s, ∀ x, |G i x| ≤ B)
    (hZ : 0 < ∑ i ∈ s, ∫ x, w i x) :
    Real.exp ((∑ i ∈ s, ∫ x, w i x * G i x) / ∑ i ∈ s, ∫ x, w i x) * ∑ i ∈ s, ∫ x, w i x ≤ ∑ i ∈ s, ∫ x, w i x * Real.exp (G i x) := by
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = ∑ i ∈ s, ∫ x, w i x := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (∑ i ∈ s, ∫ x, w i x * G i x) / ∑ i ∈ s, ∫ x, w i x := ⟨_, rfl⟩
  rw [← hm, ← hZd]
  rw [← hZd] at hZ hm
  have h1 : ∀ i ∈ s, Integrable fun x => w i x * G i x := fun i hi =>
    (hw i hi).mul_bdd (c := B) (hG i hi).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hB i hi x)
  have h2 : ∀ i ∈ s, Integrable fun x => w i x * Real.exp (G i x) := fun i hi =>
    (hw i hi).mul_bdd (c := Real.exp B) (Real.measurable_exp.comp (hG i hi)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB i hi x)))
  have h3 : ∀ i ∈ s, Real.exp m * ((1 - m) * ∫ x, w i x) + Real.exp m * ∫ x, w i x * G i x ≤ ∫ x, w i x * Real.exp (G i x) := fun i hi => by
    have e1 : Real.exp m * ((1 - m) * ∫ x, w i x) + Real.exp m * ∫ x, w i x * G i x = ∫ x, (Real.exp m * ((1 - m) * w i x) + Real.exp m * (w i x * G i x)) := by
      rw [integral_add (((hw i hi).const_mul _).const_mul _) ((h1 i hi).const_mul _)]
      simp only [integral_const_mul]
    rw [e1]
    refine integral_mono ((((hw i hi).const_mul _).const_mul _).add ((h1 i hi).const_mul _)) (h2 i hi) fun x => ?_
    show Real.exp m * ((1 - m) * w i x) + Real.exp m * (w i x * G i x) ≤ w i x * Real.exp (G i x)
    have h4 : 1 + (G i x - m) ≤ Real.exp (G i x - m) := by linarith [Real.add_one_le_exp (G i x - m)]
    have h5 : Real.exp m * Real.exp (G i x - m) = Real.exp (G i x) := by rw [← Real.exp_add]; congr 1; ring
    have h6 : 0 ≤ w i x * Real.exp m := mul_nonneg (hw0 i hi x) (Real.exp_pos _).le
    calc _ = w i x * Real.exp m * (1 + (G i x - m)) := by ring
      _ ≤ w i x * Real.exp m * Real.exp (G i x - m) := mul_le_mul_of_nonneg_left h4 h6
      _ = _ := by rw [mul_assoc, h5]
  have h7 := sum_le_sum h3
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hZd] at h7
  have h8 : ∑ i ∈ s, ∫ x, w i x * G i x = m * Z := by rw [hm, div_mul_cancel₀ _ hZ.ne']
  rw [h8] at h7
  linarith

/-! ## 2. the positive measure of an exponent -/

section Abs

variable {R : ℕ} [NeZero R] {K : Comps R}

/-- the weight, the mean, the number of the cubes of the components. -/
def wK (E : Expo K) (lam : ℝ) (H : ∀ σ : Finset K.C, Pnt K σ → ℝ) (σ : Finset K.C) (p : Pnt K σ) : ℝ := ‖E.dnn σ p‖ * Real.exp (-(lam * H σ p))
def Zw (E : Expo K) (lam : ℝ) (H : ∀ σ : Finset K.C, Pnt K σ → ℝ) : ℝ := ∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p
def nuK (E : Expo K) (lam : ℝ) (H F : ∀ σ : Finset K.C, Pnt K σ → ℝ) : ℝ := (∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p * F σ p) / Zw E lam H
def Nc (σ : Finset K.C) : ℝ := ∑ c ∈ σ, ((K.W c).card : ℝ)

theorem Nc_nonneg (σ : Finset K.C) : 0 ≤ Nc (K := K) σ := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem fam_sep {σ : Finset K.C} (h : σ ∈ K.fam ∅) : K.Sep σ := (mem_filter.1 h).2.1

/-- a bounded measurable function of the family and of the point. -/
structure Bm (H : ∀ σ : Finset K.C, Pnt K σ → ℝ) (B : ℝ) : Prop where
  ms : ∀ σ, Measurable (H σ)
  bd : ∀ σ p, |H σ p| ≤ B

variable {E : Expo K} {lam B : ℝ} {H : ∀ σ : Finset K.C, Pnt K σ → ℝ}

theorem wK_int (hE : E.Conv) (hP : 0 ≤ E.P) (hl : 0 ≤ lam) (hH : Bm H B) {σ : Finset K.C} (hσ : σ ∈ K.fam ∅) : Integrable (wK E lam H σ) := by
  refine (TiP.dnn_int E hE hP (fam_sep hσ)).norm.mul_bdd (c := Real.exp (lam * B)) (Real.measurable_exp.comp ((hH.ms σ).const_mul lam).neg).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ?_
  have h := (abs_le.1 (hH.bd σ p)).1
  nlinarith

theorem wK_nonneg (σ : Finset K.C) (p : Pnt K σ) : 0 ≤ wK E lam H σ p := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem wF_int (hE : E.Conv) (hP : 0 ≤ E.P) (hl : 0 ≤ lam) (hH : Bm H B) {F : ∀ σ : Finset K.C, Pnt K σ → ℝ} {B' : ℝ} (hF : Bm F B') {σ : Finset K.C} (hσ : σ ∈ K.fam ∅) :
    Integrable fun p => wK E lam H σ p * F σ p :=
  (wK_int hE hP hl hH hσ).mul_bdd (c := B') (hF.ms σ).aestronglyMeasurable (Filter.Eventually.of_forall fun p => hF.bd σ p)

/-- the sum of the integrals of the exponent with absolute values. -/
theorem abst_sum (hE : E.Conv) (hP : 0 ≤ E.P) {β : ℝ} : ‖∑ σ ∈ K.fam ∅, (E.abst β).intStr σ‖ = ∑ σ ∈ K.fam ∅, ∫ p, ‖E.dnn σ p‖ * Real.exp (β * Nc σ) := by
  have e1 : ∀ σ ∈ K.fam ∅, (E.abst β).intStr σ = ((∫ p, ‖E.dnn σ p‖ * Real.exp (β * Nc σ) : ℝ) : ℂ) := fun σ hσ => by
    rw [TiP.intStr_eq _ (NTUnit.abst_conv β hE) hP (fam_sep hσ), ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show (E.abst β).dnn σ p = ((‖E.dnn σ p‖ * Real.exp (β * Nc σ) : ℝ) : ℂ)
    rw [TiP.abst_dnn, mul_comm]
    rfl
  rw [sum_congr rfl e1, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg]
  exact sum_nonneg fun σ _ => integral_nonneg fun p => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

/-- **the comparison and the mean number of the cubes of the components.** `T` : the true mass, `mt` : the true mean. -/
theorem main (hE : E.Conv) (hP : 0 ≤ E.P) (hl : 0 < lam) (hH : Bm H B) {T mt a β : ℝ} (hT : 0 < T)
    (h1 : Real.exp (-(lam * mt)) * T ≤ Zw E lam H)
    (h0 : Real.log ‖∑ σ ∈ K.fam ∅, (E.abst 0).intStr σ‖ - Real.log T ≤ a)
    (hb : Real.log ‖∑ σ ∈ K.fam ∅, (E.abst β).intStr σ‖ - Real.log ‖∑ σ ∈ K.fam ∅, (E.abst 0).intStr σ‖ ≤ a) :
    0 < Zw E lam H ∧ nuK E lam H H - a / lam ≤ mt ∧ β * nuK E lam H (fun σ _ => Nc σ) ≤ a + 2 * (lam * B) := by
  have hZ : 0 < Zw E lam H := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hT) h1
  have hB0 : lam * B = lam * B := rfl
  obtain ⟨Z0, hZ0⟩ : ∃ Z0, Z0 = ∑ σ ∈ K.fam ∅, ∫ p, ‖E.dnn σ p‖ := ⟨_, rfl⟩
  have e0 : ‖∑ σ ∈ K.fam ∅, (E.abst 0).intStr σ‖ = Z0 := by
    rw [abst_sum hE hP, hZ0]
    refine sum_congr rfl fun σ _ => ?_
    simp
  obtain ⟨Zb, hZb⟩ : ∃ Zb, Zb = ∑ σ ∈ K.fam ∅, ∫ p, ‖E.dnn σ p‖ * Real.exp (β * Nc σ) := ⟨_, rfl⟩
  rw [abst_sum hE hP, ← hZb, e0] at hb
  rw [e0] at h0
  have hdi : ∀ σ ∈ K.fam ∅, Integrable fun p => ‖E.dnn σ p‖ := fun σ hσ => (TiP.dnn_int E hE hP (fam_sep hσ)).norm
  -- lower and upper bounds with the size of the tilt
  have hbd : ∀ σ p, -(lam * B) ≤ -(lam * H σ p) ∧ -(lam * H σ p) ≤ lam * B := fun σ p => by
    have h := abs_le.1 (hH.bd σ p)
    constructor <;> nlinarith
  have hlow : Real.exp (-(lam * B)) * Z0 ≤ Zw E lam H := by
    unfold Zw
    rw [hZ0, mul_sum]
    refine sum_le_sum fun σ hσ => ?_
    rw [← integral_const_mul]
    refine integral_mono ((hdi σ hσ).const_mul _) (wK_int hE hP hl.le hH hσ) fun p => ?_
    show Real.exp (-(lam * B)) * ‖E.dnn σ p‖ ≤ ‖E.dnn σ p‖ * Real.exp (-(lam * H σ p))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hbd σ p).1) (norm_nonneg _)
  have hZ0p : 0 < Z0 := by
    have hup : Zw E lam H ≤ Real.exp (lam * B) * Z0 := by
      unfold Zw
      rw [hZ0, mul_sum]
      refine sum_le_sum fun σ hσ => ?_
      rw [← integral_const_mul]
      refine integral_mono (wK_int hE hP hl.le hH hσ) ((hdi σ hσ).const_mul _) fun p => ?_
      show ‖E.dnn σ p‖ * Real.exp (-(lam * H σ p)) ≤ Real.exp (lam * B) * ‖E.dnn σ p‖
      rw [mul_comm (Real.exp (lam * B))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hbd σ p).2) (norm_nonneg _)
    have h2 := lt_of_lt_of_le hZ hup
    exact (pos_iff_pos_of_mul_pos h2).1 (Real.exp_pos _)
  refine ⟨hZ, ?_, ?_⟩
  · have hJ := famJ (K.fam ∅) (fun σ => Pnt K σ) (fun σ => wK E lam H σ) (fun σ p => lam * H σ p) (B := lam * B) (fun σ hσ => wK_int hE hP hl.le hH hσ) (fun σ _ p => wK_nonneg σ p)
      (fun σ _ => (hH.ms σ).const_mul lam) (fun σ _ p => by rw [abs_mul, abs_of_pos hl]; exact mul_le_mul_of_nonneg_left (hH.bd σ p) hl.le) hZ
    have e1 : ∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p * Real.exp (lam * H σ p) = Z0 := by
      rw [hZ0]
      refine sum_congr rfl fun σ _ => integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show ‖E.dnn σ p‖ * Real.exp (-(lam * H σ p)) * Real.exp (lam * H σ p) = ‖E.dnn σ p‖
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have e2 : (∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p * (lam * H σ p)) / ∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p = lam * nuK E lam H H := by
      unfold nuK Zw
      rw [← mul_div_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show wK E lam H σ p * (lam * H σ p) = lam * (wK E lam H σ p * H σ p)
      ring
    rw [e1, e2] at hJ
    have hJ' : Real.exp (lam * nuK E lam H H) * Zw E lam H ≤ Z0 := hJ
    have h2 : Real.exp (lam * nuK E lam H H + -(lam * mt)) * T ≤ Z0 := by
      rw [Real.exp_add, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hJ'
    have h3 := Real.log_le_log (mul_pos (Real.exp_pos _) hT) h2
    rw [Real.log_mul (Real.exp_pos _).ne' hT.ne', Real.log_exp] at h3
    have h4 : lam * (nuK E lam H H - a / lam) ≤ lam * mt := by
      have : lam * (nuK E lam H H - a / lam) = lam * nuK E lam H H - a := by field_simp
      rw [this]; linarith
    exact le_of_mul_le_mul_left h4 hl
  · obtain ⟨BN, hBN⟩ : ∃ BN : ℝ, ∀ σ ∈ K.fam ∅, |β * Nc σ| ≤ BN := by
      refine ⟨∑ σ ∈ K.fam ∅, |β * Nc σ|, fun σ hσ => ?_⟩
      exact single_le_sum (f := fun σ => |β * Nc σ|) (fun _ _ => abs_nonneg _) hσ
    have hJ := famJ (K.fam ∅) (fun σ => Pnt K σ) (fun σ => wK E lam H σ) (fun σ _ => β * Nc σ) (B := BN) (fun σ hσ => wK_int hE hP hl.le hH hσ) (fun σ _ p => wK_nonneg σ p)
      (fun σ _ => measurable_const) (fun σ hσ p => hBN σ hσ) hZ
    have e2 : (∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p * (β * Nc σ)) / ∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p = β * nuK E lam H (fun σ _ => Nc σ) := by
      unfold nuK Zw
      rw [← mul_div_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show wK E lam H σ p * (β * Nc σ) = β * (wK E lam H σ p * Nc σ)
      ring
    rw [e2] at hJ
    have hJ' : Real.exp (β * nuK E lam H (fun σ _ => Nc σ)) * Zw E lam H ≤ ∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p * Real.exp (β * Nc σ) := hJ
    have h5 : ∑ σ ∈ K.fam ∅, ∫ p, wK E lam H σ p * Real.exp (β * Nc σ) ≤ Real.exp (lam * B) * Zb := by
      rw [hZb, mul_sum]
      refine sum_le_sum fun σ hσ => ?_
      rw [← integral_const_mul]
      refine integral_mono ((wK_int hE hP hl.le hH hσ).mul_const _) (((hdi σ hσ).mul_const _).const_mul _) fun p => ?_
      show ‖E.dnn σ p‖ * Real.exp (-(lam * H σ p)) * Real.exp (β * Nc σ) ≤ Real.exp (lam * B) * (‖E.dnn σ p‖ * Real.exp (β * Nc σ))
      have h6 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hbd σ p).2) (norm_nonneg (E.dnn σ p))
      calc _ ≤ ‖E.dnn σ p‖ * Real.exp (lam * B) * Real.exp (β * Nc σ) := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
        _ = _ := by ring
    have h7 : Real.exp (β * nuK E lam H (fun σ _ => Nc σ)) * (Real.exp (-(lam * B)) * Z0) ≤ Real.exp (lam * B) * Zb :=
      (mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le).trans (hJ'.trans h5)
    have hZbp : 0 < Zb := by
      have h8 : 0 < Real.exp (lam * B) * Zb := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hZ0p)) h7
      exact (pos_iff_pos_of_mul_pos h8).1 (Real.exp_pos _)
    have h9 := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hZ0p)) h7
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _) hZ0p).ne', Real.log_mul (Real.exp_pos _).ne' hZ0p.ne', Real.log_mul (Real.exp_pos _).ne' hZbp.ne', Real.log_exp, Real.log_exp, Real.log_exp] at h9
    linarith

end Abs

section Lin

variable {R : ℕ} [NeZero R] {K : Comps R} {E : Expo K} {lam B : ℝ} {H : ∀ σ : Finset K.C, Pnt K σ → ℝ}

theorem nuK_sum (hE : E.Conv) (hP : 0 ≤ E.P) (hl : 0 ≤ lam) (hH : Bm H B) {ι : Type} (t : Finset ι) (F : ι → ∀ σ : Finset K.C, Pnt K σ → ℝ) {B' : ℝ} (hF : ∀ z, Bm (F z) B') :
    ∑ z ∈ t, nuK E lam H (F z) = nuK E lam H fun σ p => ∑ z ∈ t, F z σ p := by
  unfold nuK
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun σ hσ => ?_
  rw [← integral_finsetSum t fun z _ => wF_int hE hP hl hH (hF z) hσ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  exact (mul_sum _ _ _).symm

theorem nuK_mono (hE : E.Conv) (hP : 0 ≤ E.P) (hl : 0 ≤ lam) (hH : Bm H B) (hZ : 0 < Zw E lam H) {F G : ∀ σ : Finset K.C, Pnt K σ → ℝ} {B₁ B₂ : ℝ} (hF : Bm F B₁) (hG : Bm G B₂)
    (h : ∀ σ p, F σ p ≤ G σ p) : nuK E lam H F ≤ nuK E lam H G := by
  unfold nuK
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ hσ => ?_) hZ.le
  exact integral_mono (wF_int hE hP hl hH hF hσ) (wF_int hE hP hl hH hG hσ) fun p => mul_le_mul_of_nonneg_left (h σ p) (wK_nonneg σ p)

theorem nuK_const (hZ : 0 < Zw E lam H) (c : ℝ) : nuK E lam H (fun _ _ => c) = c := by
  unfold nuK
  simp only [integral_mul_const]
  rw [← sum_mul]
  exact mul_div_cancel_left₀ c hZ.ne'

theorem nuK_smul (c : ℝ) (F : ∀ σ : Finset K.C, Pnt K σ → ℝ) : nuK E lam H (fun σ p => c * F σ p) = c * nuK E lam H F := by
  unfold nuK
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show wK E lam H σ p * (c * F σ p) = c * (wK E lam H σ p * F σ p)
  ring

theorem Bm_const (f : Finset K.C → ℝ) : ∃ B' : ℝ, Bm (K := K) (fun σ _ => f σ) B' :=
  ⟨∑ σ, |f σ|, fun _ => measurable_const, fun σ _ => single_le_sum (f := fun σ => |f σ|) (fun _ _ => abs_nonneg _) (mem_univ σ)⟩

/-! ## 3. the bad cubes -/

/-- the cubes in a ball. -/
theorem ball_card (u : Cube R) (r : ℕ) : (univ.filter fun z : Cube R => u ∈ Ball z r).card ≤ (2 * r + 1) ^ 3 := by
  have h := PrP.bal_card (M := R) u r
  refine le_trans (card_le_card fun z hz => ?_) h
  have h1 : u ∈ Ball z r := (mem_filter.1 hz).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have h2 : dT z u ≤ r := (mem_filter.1 h1).2
  rw [SbP.dT_comm]
  exact h2

/-- the indicator that `𝒲(σ)` meets the ball around `z`. -/
def bdK (r : ℕ) (z : Cube R) : ∀ σ : Finset K.C, Pnt K σ → ℝ := fun σ _ => if Disjoint (K.WW σ) (Ball z r) then 0 else 1

theorem bdK_Bm (r : ℕ) (z : Cube R) : Bm (K := K) (bdK r z) 1 :=
  ⟨fun _ => measurable_const, fun σ _ => by unfold bdK; split_ifs <;> simp⟩

theorem bdK_sum (r : ℕ) (σ : Finset K.C) (p : Pnt K σ) : ∑ z, bdK r z σ p ≤ (((2 * r + 1) ^ 3 : ℕ) : ℝ) * Nc σ := by
  have h1 : ∀ z : Cube R, bdK r z σ p ≤ ∑ u ∈ K.WW σ, if u ∈ Ball z r then (1 : ℝ) else 0 := fun z => by
    have h0 : ∀ u ∈ K.WW σ, (0 : ℝ) ≤ if u ∈ Ball z r then (1 : ℝ) else 0 := fun u _ => by split_ifs <;> norm_num
    unfold bdK
    split_ifs with h
    · exact sum_nonneg h0
    · obtain ⟨u, hu, hu'⟩ := not_disjoint_iff.1 h
      have h2 := single_le_sum h0 hu
      rw [ite_eq_left hu'] at h2
      exact h2
  refine (sum_le_sum fun z _ => h1 z).trans ?_
  rw [sum_comm]
  have h3 : ∀ u ∈ K.WW σ, ∑ z : Cube R, (if u ∈ Ball z r then (1 : ℝ) else 0) ≤ (((2 * r + 1) ^ 3 : ℕ) : ℝ) := fun u _ => by
    rw [sum_boole]
    exact_mod_cast ball_card u r
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold Nc
  have h4 : (K.WW σ).card ≤ ∑ c ∈ σ, (K.W c).card := card_biUnion_le
  exact_mod_cast h4

/-- **the mean of the indicators, summed over the cubes.** -/
theorem bad_mean (hE : E.Conv) (hP : 0 ≤ E.P) (hl : 0 ≤ lam) (hH : Bm H B) (hZ : 0 < Zw E lam H) (r : ℕ) :
    ∑ z, nuK E lam H (bdK r z) ≤ (((2 * r + 1) ^ 3 : ℕ) : ℝ) * nuK E lam H (fun σ _ => Nc σ) := by
  rw [nuK_sum hE hP hl hH univ (fun z => bdK r z) (fun z => bdK_Bm r z), ← nuK_smul]
  obtain ⟨B₂, h2⟩ := Bm_const (K := K) fun σ => (((2 * r + 1) ^ 3 : ℕ) : ℝ) * Nc σ
  refine nuK_mono hE hP hl hH hZ (B₁ := (Fintype.card (Cube R) : ℝ)) ⟨fun σ => Finset.measurable_sum _ fun z _ => (bdK_Bm r z).ms σ, fun σ p => ?_⟩ h2 fun σ p => bdK_sum r σ p
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => (bdK_Bm (K := K) r z).bd σ p).trans ?_)
  simp

theorem bad_nonneg (hE : E.Conv) (hP : 0 ≤ E.P) (hl : 0 ≤ lam) (hH : Bm H B) (hZ : 0 < Zw E lam H) (r : ℕ) (z : Cube R) : 0 ≤ nuK E lam H (bdK r z) := by
  have h := nuK_mono hE hP hl hH hZ (F := fun _ _ => 0) (G := bdK r z) (B₁ := 0) ⟨fun _ => measurable_const, fun _ _ => by simp⟩ (bdK_Bm r z) fun σ p => by unfold bdK; split_ifs <;> norm_num
  rwa [nuK_const hZ] at h

/-- Markov's inequality on a finite set. -/
theorem markov {ι : Type} [Fintype ι] (b : ι → ℝ) {t X : ℝ} (hb : ∀ z, 0 ≤ b z) (hs : ∑ z, b z ≤ X) : ((univ.filter fun z => t < b z).card : ℝ) * t ≤ X := by
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (filter_subset (fun z => t < b z) univ) fun z _ _ => hb z).trans hs)
  rw [← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun z hz => (mem_filter.1 hz).2.le

end Lin

/-! ## 4. the size of the supports -/

theorem ball_low {M : ℕ} [NeZero M] (y : Si M) {k r : ℕ} (hk : k ≤ r) (hM : k < M) : (k + 1) ^ 3 ≤ (univ.filter fun z : Si M => dT z y ≤ r).card := by
  have h1 : Fintype.card (Fin 3 → Fin (k + 1)) = (k + 1) ^ 3 := by simp
  rw [← h1, ← card_univ]
  refine card_le_card_of_injOn (fun f : Fin 3 → Fin (k + 1) => (fun i => y i + ((f i : ℕ) : ZMod M) : Si M)) (fun f _ => ?_) fun f _ f' _ h => ?_
  · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, Finset.sup_le fun i _ => ?_⟩)
    refine (MiP.cd_cast ((f i : ℕ) : ℤ) (by push_cast; ring)).trans ?_
    have := (f i).2
    simp only [Int.natAbs_natCast]
    omega
  · funext i
    have h2 : y i + ((f i : ℕ) : ZMod M) = y i + ((f' i : ℕ) : ZMod M) := congrFun h i
    have h3 := add_left_cancel h2
    have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h3
    rw [Nat.mod_eq_of_lt (by have := (f i).2; omega), Nat.mod_eq_of_lt (by have := (f' i).2; omega)] at h4
    exact Fin.ext h4

theorem supp_low {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (n sR : ℕ) (hB : GeomB g sR) {k : ℕ} (hk : k ≤ sR) (hM : k < M) (c : (P.cmp n sR hB).C) :
    (k + 1) ^ 3 ≤ ((P.cmp n sR hB).S c).card := by
  obtain ⟨y, hy⟩ := (P.cmp n sR hB).W_ne c
  refine (ball_low y hk hM).trans (card_le_card fun z hz => ?_)
  exact mem_filter.2 ⟨mem_univ _, y, hy, (mem_filter.1 hz).2⟩

/-! ## 5. the function `h_z` -/

/-- the bound of `h_z`. -/
def Bh (Pw : ℝ) : ℝ := (4 * Pw) ^ 4 + 18 * (4 * Pw) ^ 2

theorem Bh_nonneg (Pw : ℝ) : 0 ≤ Bh Pw := by unfold Bh; positivity

section Mod

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

theorem fh_ms (z : Si M) : Measurable (fh P z) := by
  have h : Measurable (fz P z) := (FlP.ms_arg (M := M) z).div_const _
  exact Measurable.ite (measurableSet_le h.abs measurable_const) h measurable_const

theorem hq_ms (q : ℝ) (z : Si M) : Measurable (hq P q z) := ((fh_ms z).pow_const 4).sub (((fh_ms z).pow_const 2).const_mul _)

theorem Pw_nonneg : 0 ≤ P.Pw := by unfold RPar.Pw; positivity

theorem hq_bd {q : ℝ} (hq' : qOK q) (z : Si M) (v : Bo (side M 0) → Circle) : |hq P q z v| ≤ Bh P.Pw := by
  have hP := Pw_nonneg (P := P)
  have h1 : |fh P z v| ≤ 4 * P.Pw := by
    unfold fh
    split_ifs with h
    · exact h
    · rw [abs_zero]; positivity
  have h2 : fh P z v ^ 2 ≤ (4 * P.Pw) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : fh P z v ^ 4 ≤ (4 * P.Pw) ^ 4 := by
    calc fh P z v ^ 4 = (fh P z v ^ 2) ^ 2 := by ring
      _ ≤ ((4 * P.Pw) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ = _ := by ring
  have h4 : 0 ≤ fh P z v ^ 4 := by positivity
  have h5 : 0 ≤ fh P z v ^ 2 := sq_nonneg _
  have h6 : 6 * q * fh P z v ^ 2 ≤ 18 * (4 * P.Pw) ^ 2 := by
    have := mul_le_mul (show 6 * q ≤ 18 by linarith [hq'.2]) h2 h5 (by norm_num)
    exact this
  have h7 : 0 ≤ 6 * q * fh P z v ^ 2 := mul_nonneg (by linarith [hq'.1]) h5
  have h8 : 0 ≤ (4 * P.Pw) ^ 4 := by positivity
  have h9 : 0 ≤ 18 * (4 * P.Pw) ^ 2 := by positivity
  unfold hq Bh
  rw [abs_le]
  constructor <;> linarith

theorem hq_gu (q : ℝ) (z : Si M) (lam : Si (side M 0) → Circle) (v : Bo (side M 0) → Circle) : hq P q z (guC lam v) = hq P q z v := by
  have h : fz P z (guC lam v) = fz P z v := by
    unfold fz
    exact congrArg (fun a => Complex.arg a / P.p.eh 0) (ScP.plaq_gu (n := side M 0) lam v (z, HiggsIF.d01))
  unfold hq fh
  rw [h]

variable {n sR : ℕ} {hB : GeomB g sR}

theorem cf_ms (σ : Finset (P.cmp n sR hB).C) : Measurable fun p : Pnt (P.cmp n sR hB) σ => (cfP' P σ p).2 :=
  measurable_pi_iff.2 fun b => Circle.exp.continuous.measurable.comp ((FlP.ms_labF σ (Sum.inr b)).const_mul _)

theorem hS_Bm {q : ℝ} (hq' : qOK q) (z : Si M) : Bm (K := P.cmp n sR hB) (hS P q z) (Bh P.Pw) :=
  ⟨fun σ => (hq_ms q z).comp (cf_ms σ), fun _ _ => hq_bd hq' z _⟩

theorem card_Si : (Fintype.card (Si M) : ℝ) = (M : ℝ) ^ 3 := by
  have : Fintype.card (Si M) = M ^ 3 := by
    show Fintype.card (Fin 3 → ZMod M) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [this]; push_cast; ring

/-- the sum of the functions `h_z`. -/
def HS (P : RPar g) (q : ℝ) : ∀ σ : Finset (P.cmp n sR hB).C, Pnt (P.cmp n sR hB) σ → ℝ := fun σ p => ∑ z : Si M, hS P q z σ p

theorem sum_bd {q : ℝ} (hq' : qOK q) (v : Bo (side M 0) → Circle) : |∑ z : Si M, hq P q z v| ≤ (M : ℝ) ^ 3 * Bh P.Pw := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => hq_bd hq' z v).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, card_Si]

theorem HS_Bm {q : ℝ} (hq' : qOK q) : Bm (K := P.cmp n sR hB) (HS P q) ((M : ℝ) ^ 3 * Bh P.Pw) :=
  ⟨fun σ => Finset.measurable_sum _ fun z _ => (hS_Bm hq' z).ms σ, fun _ _ => sum_bd hq' _⟩

variable {E : Expo (P.cmp n sR hB)}

theorem nuS_eq (q : ℝ) (F : ∀ σ : Finset (P.cmp n sR hB).C, Pnt (P.cmp n sR hB) σ → ℝ) : nuS P E q F = nuK E (lamS P) (HS P q) F := rfl

/-- the mass of the model is the sum over the families. -/
theorem mass_eq [LamR] (hE : E.Conv) (hP : 0 ≤ E.P) (hI : FlP.IntUAt P n E) : ‖∑ σ ∈ (P.cmp n sR hB).fam ∅, E.intStr σ‖ = (mdR P n).real Set.univ := by
  have h2 := hI (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩ fun _ _ => rfl
  have h3 : ∫ _q, (1 : ℝ) ∂(FlP.mdP P n) = (FlP.mdP P n).real Set.univ := by simp
  rw [h3] at h2
  have e2 : (((mdR P n).real Set.univ : ℝ) : ℂ) = ∑ σ ∈ (P.cmp n sR hB).fam ∅, E.intStr σ := by
    refine h2.trans (sum_congr rfl fun σ hσ => ?_)
    rw [TiP.intStr_eq E hE hP (fam_sep hσ)]
    simp only [Complex.ofReal_one, mul_one]
  rw [← e2, Complex.norm_real]
  exact Real.norm_of_nonneg measureReal_nonneg

/-- **Jensen's inequality in the model.** -/
theorem low_true [LamR] (hI : FlP.IntUAt P n E) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) (hm : 0 < (mdR P n).real Set.univ) {q lam : ℝ} (hq' : qOK q) (hl : 0 ≤ lam) :
    Real.exp (-(lam * ∑ z, meanMd P n fun x => hq P q z (avN (n + 1) x.1.2))) * (mdR P n).real Set.univ ≤ Zw E lam (HS P q) := by
  have : IsFiniteMeasure (mdR P n) := FlP.fin_mdP (n := n) he hx
  have hmz : ∀ z, Measurable fun x : Yy (side M (n + 1)) × Cl (side M (n + 1)) => hq P q z (avN (n + 1) x.1.2) := fun z => (hq_ms q z).comp FlP.ms_av
  have hiz : ∀ z, Integrable (fun x : Yy (side M (n + 1)) × Cl (side M (n + 1)) => hq P q z (avN (n + 1) x.1.2)) (mdR P n) := fun z =>
    Integrable.of_bound (hmz z).aestronglyMeasurable (Bh P.Pw) (Filter.Eventually.of_forall fun x => hq_bd hq' z _)
  have hUm : Measurable fun v : Bo (side M 0) → Circle => ∑ z : Si M, hq P q z v := Finset.measurable_sum _ fun z _ => hq_ms q z
  have hJ := FlP.jensen (mdR P n) hm (f := fun x => -(lam * ∑ z, hq P q z (avN (n + 1) x.1.2))) (((Finset.measurable_sum _ fun z _ => hmz z).const_mul lam).neg) (C := lam * ((M : ℝ) ^ 3 * Bh P.Pw)) fun x => by
    rw [abs_neg, abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left (sum_bd hq' _) hl
  have e1 : ((mdR P n).real Set.univ)⁻¹ * ∫ x, -(lam * ∑ z, hq P q z (avN (n + 1) x.1.2)) ∂(mdR P n) = -(lam * ∑ z, meanMd P n fun x => hq P q z (avN (n + 1) x.1.2)) := by
    rw [integral_neg, integral_const_mul, integral_finsetSum _ fun z _ => hiz z]
    unfold meanMd
    rw [← sum_div]
    ring
  rw [e1] at hJ
  refine hJ.trans ?_
  -- the exponential of the tilt is a function of the averaged links
  have h1 := hI (fun v => Real.exp (-(lam * ∑ z : Si M, hq P q z v))) (Real.measurable_exp.comp (hUm.const_mul lam).neg) ⟨Real.exp (lam * ((M : ℝ) ^ 3 * Bh P.Pw)), fun v => by
      rw [Real.abs_exp]
      refine Real.exp_le_exp.2 ?_
      have := (abs_le.1 (sum_bd (P := P) hq' v)).1
      nlinarith⟩ fun lam' v => by simp only [hq_gu]
  have h2 : ‖((∫ x, Real.exp (-(lam * ∑ z, hq P q z (avN (n + 1) x.1.2))) ∂(mdR P n) : ℝ) : ℂ)‖ = ∫ x, Real.exp (-(lam * ∑ z, hq P q z (avN (n + 1) x.1.2))) ∂(mdR P n) := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg (integral_nonneg fun x => (Real.exp_pos _).le)
  rw [← h2]
  refine (le_of_eq (congrArg norm h1)).trans ((norm_sum_le _ _).trans (sum_le_sum fun σ _ => (norm_integral_le_integral_norm _).trans (le_of_eq ?_)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show ‖E.dnn σ p * _‖ = ‖E.dnn σ p‖ * _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

end Mod

/-! ## 6. numbers -/

/-- the constant of the numbers. -/
def Dn (κ₀ C : ℝ) : ℝ := 27 * (8 / κ₀ + 1) * (2 * C + 1088)

theorem num_ex (κ₀ C : ℝ) : ∃ l₀ : ℝ, 16 ≤ l₀ ∧ 4 / κ₀ ≤ l₀ ∧ ∀ l : ℝ, l₀ ≤ l → 544 * Dn κ₀ C * l ^ 38 * Real.exp (-l) ≤ 1 / 2 := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 38).const_mul (544 * Dn κ₀ C)
  rw [mul_zero] at h1
  obtain ⟨x₀, hx⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨max (max 16 (4 / κ₀)) x₀, (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), fun l hl => ?_⟩
  have h2 := hx l ((le_max_right _ _).trans hl)
  rw [mul_assoc]
  exact h2.le

theorem num {κ₀ C l V : ℝ} (hκ : 0 < κ₀) (hC : 0 ≤ C) (hl : 16 ≤ l) (hV : 0 ≤ V) (hD : 544 * Dn κ₀ C * l ^ 38 * Real.exp (-l) ≤ 1 / 2) :
    2 * (C * V / Real.exp (l ^ 2)) / Real.exp (-(l ^ 2 / 2)) ≤ Real.exp (-l) ^ 3 * V ∧
    ∀ (x k : ℝ) (r : ℕ), 0 ≤ k → (r : ℝ) ≤ l ^ 2 → κ₀ / 8 * x ≤ 2 * (C * V / Real.exp (l ^ 2)) + 2 * (Real.exp (-(l ^ 2 / 2)) * (V * Bh (l ^ 4))) →
      k * Real.exp (-(l ^ 2 / 16)) ≤ (((2 * r + 1) ^ 3 : ℕ) : ℝ) * x → 2 * k ≤ V ∧ k * Bh (l ^ 4) ≤ Real.exp (-l) ^ 3 * V := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hl38 : 1 ≤ l ^ 38 := one_le_pow₀ hl1
  have hk8 : 0 < 8 / κ₀ := by positivity
  have hDpos : 0 < Dn κ₀ C := by unfold Dn; positivity
  have hD1 : 2 * C ≤ Dn κ₀ C := by
    unfold Dn
    have h1 : 1 ≤ 27 * (8 / κ₀ + 1) := by linarith
    have h2 : 0 ≤ 2 * C + 1088 := by positivity
    nlinarith
  have hD2 : 27 * (8 / κ₀) * (2 * C + 1088) ≤ Dn κ₀ C := by
    unfold Dn
    have h2 : 0 ≤ 2 * C + 1088 := by positivity
    nlinarith
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-l) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  rw [← he] at hD ⊢
  have hexp : Real.exp (-(7 * l ^ 2 / 16)) ≤ e * e ^ 3 := by
    have : e * e ^ 3 = Real.exp (-(4 * l)) := by rw [he, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [this]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hinv : (Real.exp (l ^ 2))⁻¹ = Real.exp (-(l ^ 2 / 2)) * Real.exp (-(l ^ 2 / 2)) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  obtain ⟨s, hs⟩ : ∃ s, s = Real.exp (-(l ^ 2 / 2)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.exp_pos _
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have hsE : s ≤ e * e ^ 3 := le_trans (by rw [hs]; exact Real.exp_le_exp.2 (by nlinarith)) hexp
  have hsS : s = Real.exp (-(7 * l ^ 2 / 16)) * Real.exp (-(l ^ 2 / 16)) := by rw [hs, ← Real.exp_add]; congr 1; ring
  have h2a : 2 * (C * V / Real.exp (l ^ 2)) = 2 * C * V * (s * s) := by rw [div_eq_mul_inv, hinv, ← hs]; ring
  rw [h2a, ← hs]
  have hDe : Dn κ₀ C * e ≤ 1 / 2 := by
    have : Dn κ₀ C * e ≤ 544 * Dn κ₀ C * l ^ 38 * e := by
      refine mul_le_mul_of_nonneg_right ?_ he0.le
      nlinarith
    linarith
  constructor
  · have h1 : 2 * C * V * (s * s) / s = 2 * C * V * s := by field_simp
    rw [h1]
    calc 2 * C * V * s ≤ 2 * C * V * (e * e ^ 3) := mul_le_mul_of_nonneg_left hsE (by positivity)
      _ = (2 * C * e) * (e ^ 3 * V) := by ring
      _ ≤ 1 * (e ^ 3 * V) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := mul_le_mul_of_nonneg_right hD1 he0.le
          linarith
      _ = _ := one_mul _
  · intro x k r hk hr hx hkx
    have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
    have hr3 : (((2 * r + 1) ^ 3 : ℕ) : ℝ) ≤ 27 * l ^ 6 := by
      push_cast
      calc (2 * (r : ℝ) + 1) ^ 3 ≤ (3 * l ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = _ := by ring
    have hB : Bh (l ^ 4) ≤ 544 * l ^ 16 := by
      unfold Bh
      have h1 : l ^ 8 ≤ l ^ 16 := pow_le_pow_right₀ hl1 (by norm_num)
      have h2 : (4 * l ^ 4) ^ 4 + 18 * (4 * l ^ 4) ^ 2 = 256 * l ^ 16 + 288 * l ^ 8 := by ring
      rw [h2]; linarith
    have hB0 := Bh_nonneg (l ^ 4)
    have hl16 : 1 ≤ l ^ 16 := one_le_pow₀ hl1
    -- the bound of `x`
    have hx1 : κ₀ / 8 * x ≤ (2 * C + 1088) * l ^ 16 * V * s := by
      refine hx.trans ?_
      have h1 : 2 * C * V * (s * s) ≤ 2 * C * V * s * l ^ 16 := by
        have h3 : s * s ≤ s * l ^ 16 := mul_le_mul_of_nonneg_left (hs1.trans hl16) hs0.le
        calc _ ≤ 2 * C * V * (s * l ^ 16) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by ring
      have h2 : 2 * (s * (V * Bh (l ^ 4))) ≤ 2 * (s * (V * (544 * l ^ 16))) := by gcongr
      calc _ ≤ 2 * C * V * s * l ^ 16 + 2 * (s * (V * (544 * l ^ 16))) := add_le_add h1 h2
        _ = _ := by ring
    have hx2 : x ≤ 8 / κ₀ * ((2 * C + 1088) * l ^ 16 * V * s) := by
      have h1 := mul_le_mul_of_nonneg_left hx1 hk8.le
      have h2 : 8 / κ₀ * (κ₀ / 8 * x) = x := by field_simp
      rwa [h2] at h1
    have hx0 : 0 ≤ 8 / κ₀ * ((2 * C + 1088) * l ^ 16 * V * s) := by positivity
    have hk1 : k * Real.exp (-(l ^ 2 / 16)) ≤ (Dn κ₀ C * l ^ 22 * V * Real.exp (-(7 * l ^ 2 / 16))) * Real.exp (-(l ^ 2 / 16)) := by
      refine hkx.trans ?_
      calc (((2 * r + 1) ^ 3 : ℕ) : ℝ) * x ≤ (((2 * r + 1) ^ 3 : ℕ) : ℝ) * (8 / κ₀ * ((2 * C + 1088) * l ^ 16 * V * s)) := mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg _)
        _ ≤ 27 * l ^ 6 * (8 / κ₀ * ((2 * C + 1088) * l ^ 16 * V * s)) := mul_le_mul_of_nonneg_right hr3 hx0
        _ = 27 * (8 / κ₀) * (2 * C + 1088) * (l ^ 22 * V * s) := by ring
        _ ≤ Dn κ₀ C * (l ^ 22 * V * s) := mul_le_mul_of_nonneg_right hD2 (by positivity)
        _ = _ := by rw [hsS]; ring
    have hk2 : k ≤ Dn κ₀ C * l ^ 22 * V * (e * e ^ 3) :=
      (le_of_mul_le_mul_right hk1 (Real.exp_pos _)).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have he1 : e ≤ 1 := by rw [he]; exact Real.exp_le_one_iff.2 (by linarith)
    have he3 : e ^ 3 ≤ 1 := pow_le_one₀ he0.le he1
    have h22 : l ^ 22 ≤ l ^ 38 := pow_le_pow_right₀ hl1 (by norm_num)
    constructor
    · have h1 : Dn κ₀ C * l ^ 22 * V * (e * e ^ 3) ≤ Dn κ₀ C * l ^ 38 * V * (e * 1) := by gcongr
      have h2 : Dn κ₀ C * l ^ 38 * V * (e * 1) = (544 * Dn κ₀ C * l ^ 38 * e) * V / 544 := by ring
      have h3 := mul_le_mul_of_nonneg_right hD hV
      rw [h2] at h1
      linarith
    · calc k * Bh (l ^ 4) ≤ Dn κ₀ C * l ^ 22 * V * (e * e ^ 3) * (544 * l ^ 16) := mul_le_mul hk2 hB hB0 (by positivity)
        _ = (544 * Dn κ₀ C * l ^ 38 * e) * (e ^ 3 * V) := by ring
        _ ≤ 1 / 2 * (e ^ 3 * V) := mul_le_mul_of_nonneg_right hD (by positivity)
        _ ≤ e ^ 3 * V := by have : 0 ≤ e ^ 3 * V := by positivity
                            linarith

/-! ## 7. one point of the construction -/

section Point

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n : ℕ} {hB : GeomB g (40 * g.r)} {E : Expo (P.cmp n (40 * g.r) hB)}

theorem point [LamR] {κ₀ C : ℝ} (hκ : 0 < κ₀) (hC : 0 ≤ C) (hE : E.Conv) (hPE : E.P = P.Pw) (hI : FlP.IntUAt P n E) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀)
    (hl : 16 ≤ P.LL 0) (hl4 : 4 / κ₀ ≤ P.LL 0) (hD : 544 * Dn κ₀ C * P.LL 0 ^ 38 * Real.exp (-P.LL 0) ≤ 1 / 2) (hr : P.LL 0 ≤ (g.r : ℝ)) (hrM : 100 * g.r ≤ M) (hee : P.p.eh 0 = Real.exp (-P.LL 0))
    (hBk : ∀ (s₀ : ℕ) (W : ℝ), (∀ c, s₀ ≤ ((P.cmp n (40 * g.r) hB).S c).card) → 2 ≤ W → W ≤ Real.exp (κ₀ * s₀ / 4) →
      0 < (E.intStr ∅).re ∧
      |Real.log ‖∑ σ ∈ (P.cmp n (40 * g.r) hB).fam ∅, E.intStr σ‖ - Real.log ‖E.intStr ∅‖| ≤ C * (M : ℝ) ^ 3 / W ∧
      ∀ β : ℝ, 0 ≤ β → β ≤ κ₀ / 8 → |Real.log ‖∑ σ ∈ (P.cmp n (40 * g.r) hB).fam ∅, (E.abst β).intStr σ‖ - Real.log ‖E.intStr ∅‖| ≤ C * (M : ℝ) ^ 3 / W)
    {q : ℝ} (hq : qOK q) :
    ∃ Zb : Finset (Si M), 2 * (Zb.card : ℝ) ≤ (M : ℝ) ^ 3 ∧ (∀ z ∉ Zb, nuS P E q (badS P z) ≤ Real.exp (-(P.LL 0 ^ 2 / 16))) ∧
      -(P.p.eh 0 ^ 3 * (M : ℝ) ^ 3) ≤ ∑ z ∈ Zb, (nuS P E q (hS P q z) + 3 * q ^ 2) ∧
      ∑ z, nuS P E q (hS P q z) - P.p.eh 0 ^ 3 * (M : ℝ) ^ 3 ≤ ∑ z, meanMd P n fun x => NGloc.hq P q z (avN (n + 1) x.1.2) := by
  obtain ⟨l, hld⟩ : ∃ l, l = P.LL 0 := ⟨_, rfl⟩
  have hPw : P.Pw = l ^ 4 := by rw [hld]; rfl
  have hlam : lamS P = Real.exp (-(l ^ 2 / 2)) := by rw [hld]; rfl
  have hrA : ((rA P : ℕ) : ℝ) ≤ l ^ 2 := by rw [hld]; exact Nat.floor_le (sq_nonneg _)
  rw [← hld] at hl hl4 hD hr hee ⊢
  have hP0 : 0 ≤ E.P := by rw [hPE]; exact Pw_nonneg
  have hl0 : 0 < lamS P := Real.exp_pos _
  obtain ⟨V, hV⟩ : ∃ V, V = (M : ℝ) ^ 3 := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  obtain ⟨-, hm, -⟩ := mdlMean (side M (n + 1)) (SuP.cfP P he hx) rfl
  have hm' : 0 < (mdR P n).real Set.univ := hm
  -- the bulk statement with `W = exp (l²)`
  have hrpos : 0 < g.r := by
    have : (0 : ℝ) < (g.r : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨-, b1, b2⟩ := hBk ((g.r + 1) ^ 3) (Real.exp (l ^ 2)) (fun c => supp_low P n (40 * g.r) hB (by omega) (by omega) c)
    (by nlinarith [Real.add_one_le_exp (l ^ 2)]) (Real.exp_le_exp.2 (by
      have h1 : l ^ 3 ≤ ((g.r : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h2 : 4 ≤ κ₀ * l := by rw [div_le_iff₀ hκ] at hl4; linarith
      have h3 : κ₀ * l ^ 3 ≤ κ₀ * ((g.r : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left h1 hκ.le
      have h4 : 4 * l ^ 2 ≤ κ₀ * l * l ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      push_cast
      nlinarith))
  rw [mass_eq hE hP0 hI, ← hV] at b1
  rw [← hV] at b2
  have c0 := abs_le.1 (b2 0 le_rfl (by positivity))
  have c1 := abs_le.1 (b2 (κ₀ / 8) (by positivity) le_rfl)
  have c2 := abs_le.1 b1
  have hH : Bm (K := P.cmp n (40 * g.r) hB) (HS P q) (V * Bh P.Pw) := by rw [hV]; exact HS_Bm hq
  obtain ⟨hZ, m1, m2⟩ := main (β := κ₀ / 8) (a := 2 * (C * V / Real.exp (l ^ 2))) hE hP0 hl0 hH hm' (low_true hI he hx hm' hq hl0.le) (by linarith [c0.2, c2.1]) (by linarith [c1.2, c0.1])
  obtain ⟨n1, n2⟩ := num hκ hC hl hV0 hD
  rw [← hlam] at n1 n2
  rw [hPw] at m2
  -- the bad cubes
  have hbs := bad_mean hE hP0 hl0.le hH hZ (rA P)
  have hb0 := bad_nonneg hE hP0 hl0.le hH hZ (rA P)
  have hmk := markov (fun z : Cube M => nuK E (lamS P) (HS P q) (bdK (rA P) z)) (t := Real.exp (-(l ^ 2 / 16))) hb0 hbs
  obtain ⟨k1, k2⟩ := n2 _ _ (rA P) (Nat.cast_nonneg _) hrA m2 hmk
  refine ⟨univ.filter fun z : Cube M => Real.exp (-(l ^ 2 / 16)) < nuK E (lamS P) (HS P q) (bdK (rA P) z), ?_, fun z hz => ?_, ?_, ?_⟩
  · rw [← hV]; exact k1
  · by_contra h
    exact hz (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
  · have h1 : ∀ z : Si M, -Bh (l ^ 4) ≤ nuS P E q (hS P q z) + 3 * q ^ 2 := fun z => by
      have h2 := nuK_mono hE hP0 hl0.le hH hZ (F := fun _ _ => -Bh P.Pw) (G := hS P q z) (B₁ := Bh P.Pw) ⟨fun _ => measurable_const, fun _ _ => by rw [abs_neg, abs_of_nonneg (Bh_nonneg _)]⟩ (hS_Bm hq z) fun σ p => (abs_le.1 ((hS_Bm hq z).bd σ p)).1
      rw [nuK_const hZ, hPw] at h2
      have h3 : 0 ≤ 3 * q ^ 2 := by positivity
      rw [nuS_eq]
      linarith
    have h4 := card_nsmul_le_sum (univ.filter fun z : Cube M => Real.exp (-(l ^ 2 / 16)) < nuK E (lamS P) (HS P q) (bdK (rA P) z)) (fun z => nuS P E q (hS P q z) + 3 * q ^ 2) (-Bh (l ^ 4)) fun z _ => h1 z
    refine le_trans ?_ h4
    rw [nsmul_eq_mul, hee, ← hV]
    linarith
  · have h1 : ∑ z, nuS P E q (hS P q z) = nuK E (lamS P) (HS P q) (HS P q) := nuK_sum hE hP0 hl0.le hH univ (fun z => hS P q z) fun z => hS_Bm hq z
    rw [h1, hee, ← hV]
    linarith

end Point

end CmpP

/-! ## 8. the choice of the constants -/

theorem k6_spec {γ Ct : ℝ} (h1 : 0 ≤ 4 * Ct) (h2 : 0 < γ / 4000) : ∃ Cq : ℝ, 0 < k6 γ Ct ∧ 1 ≤ Cq ∧
    ∀ (R : ℕ) [NeZero R] (K : Comps R) (L : Local K) (adm : Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → Prop) (P θ : ℝ), 0 ≤ P → 0 ≤ θ → θ ≤ 1 → IsAdm K P adm → L.Hyp adm P (4 * Ct) θ (γ / 4000) 1 →
        (∀ A, A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ P) → |Sec6.dRes L A x| ≤ (Cq * θ) ^ A.card * Real.exp (-k6 γ Ct * (treeLen A : ℝ))) ∧
        ∀ σ q A, K.Sep σ → K.IsTie σ q A → ∀ x w, adm σ x w → (∀ u ∈ lab A, |x u| ≤ P) →
          |Sec6.dTie L (k6 γ Ct) q A (K.hit σ q) x w| ≤ Cq ^ q.card * (Cq * θ) ^ A.card * Real.exp (-k6 γ Ct * (treeLen (q ∪ A) : ℝ)) := by
  have e : k6 γ Ct = Classical.choose (section6E (C₀ := 4 * Ct) (c₀ := γ / 4000) (κ := 1) h1 h2 one_pos) := by
    unfold k6; exact dite_eq_left ⟨h1, h2⟩
  obtain ⟨Cq, a1, a2, a3⟩ := Classical.choose_spec (section6E (C₀ := 4 * Ct) (c₀ := γ / 4000) (κ := 1) h1 h2 one_pos)
  rw [← e] at a1 a3
  exact ⟨Cq, a1, a2, fun R _ K L => (a3 R K L).2.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 1600000 in
/-- **`CmpT` from the library and `BulkW`.** -/
theorem cmpOf [LamR] : CmpOf := by
  intro _ hBW hIU h4 h6 h7 h8 h9 δ Mc gM k hδ hMc hg0 hg1 F1 F3 hol
  obtain ⟨γ₀, hγ₀, H⟩ := (((((TPre.tg hIU).and (TPre.tg h4)).and (TPre.tg h6)).and (TPre.tg h7)).and (TPre.tg h8)).and (TPre.tg h9) δ Mc gM k hδ hMc hg0 hg1 F1 F3 hol
  refine ⟨γ₀, hγ₀, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₀, hK₀, H⟩ := H A hA e1 e2 e3 e4 hγ
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H K hK
  refine ⟨c₀, hc₀, fun cR hc hc' => ?_⟩
  obtain ⟨η₀, hη₀, H⟩ := H cR hc hc'
  refine ⟨η₀, hη₀, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₀, hC₀, H⟩ := H δ₀ hd hd'
  refine ⟨max C₀ (max 2 (lamLo * δ₀ ^ 2 / 150)), hC₀.trans (le_max_left _ _), fun Ct hCt a b _ _ => ?_⟩
  have hCt1 : C₀ ≤ Ct := (le_max_left _ _).trans hCt
  have hCt2 : 2 ≤ Ct := ((le_max_left _ _).trans (le_max_right _ _)).trans hCt
  have hCt3 : lamLo * δ₀ ^ 2 / 150 ≤ Ct := ((le_max_right _ _).trans (le_max_right _ _)).trans hCt
  have hCt0 : 0 < Ct := by linarith
  have hγA := hA.γ_pos
  obtain ⟨Cq, hκ', hCq, hS6⟩ := k6_spec (γ := A.γ) (Ct := Ct) (by linarith) (by positivity)
  obtain ⟨κ', hκd⟩ : ∃ κ', κ' = k6 A.γ Ct := ⟨_, rfl⟩
  rw [← hκd] at hκ' hS6
  have hCq0 : 0 < Cq := by linarith
  have hκ0 : 0 < κ' / 16 := by positivity
  have hcls : Cls (lamLo * δ₀ ^ 2 / 150) Ct (1 / Ct) κ' Cq (κ' / 16) (1 / Ct) :=
    ⟨by positivity, hCt3, by linarith, by positivity, hκ', hCq, hκ0, le_rfl, by positivity, one_div_le_one_div_of_le (by norm_num) hCt2⟩
  obtain ⟨τ, C, hτ, hC, hBk⟩ := hBW (Kd := Ct) hcls
  let u1 : PP := ⟨(1, 1), one_pos, one_pos⟩
  obtain ⟨l₂, H⟩ := H Ct hCt1 (((((u1, u1), u1), u1), ⟨(κ', Cq⁻¹), hκ', inv_pos.2 hCq0⟩), ⟨(κ' / 16, τ), hκ0, hτ⟩)
  have hε : 0 < min τ 1 / Cq := div_pos (lt_min hτ one_pos) hCq0
  obtain ⟨l₃, hl₃, hsm⟩ := tht_small (Ct ^ 2) (min τ 1 / Cq) hε
  obtain ⟨l₄, hl₄, hl₄', hnum⟩ := CmpP.num_ex (κ' / 16) C
  refine ⟨max (max l₂ l₃) (max (1 / τ) l₄), fun M κ _ g P hP hx hlP => ?_⟩
  have hℓ2 : l₂ ≤ P.LL 0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hlP
  have hℓ3 : l₃ ≤ P.LL 0 := ((le_max_right _ _).trans (le_max_left _ _)).trans hlP
  have hℓ4 : 1 / τ ≤ P.LL 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hlP
  have hℓ6 : l₄ ≤ P.LL 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hlP
  have hℓ5 : 1 ≤ P.LL 0 := by linarith
  intro n hN hB _ _ L E hE q hq
  have hE' : IsExp P n A.γ K P.Pw κ' Ct (fun _ _ => 1) L E := by rw [hκd]; exact hE
  obtain ⟨⟨⟨⟨⟨G1, G4⟩, G6⟩, G7⟩, G8⟩, G9⟩ := H M κ g P hP hx hℓ2
  have x2 : ∀ (i : Fin 2) (G : Pl (5 * side M n) → ℝ), ‖(fun (_ : Fin 2) (_ : Pl (5 * side M n) → ℝ) => (1 : ℂ)) i G‖ ≤ 1 := fun i G => by simp
  have hOX : ObsX (g := g) n (fun _ _ => (1 : ℂ)) := ⟨fun _ => measurable_const, fun i => ⟨1, x2 i⟩, fun _ _ _ _ => rfl⟩
  have hConv : E.Conv := G6 n hN (40 * g.r) hB _ hOX κ' L E hE'
  have hbox : ∀ i, ((g.bx i g.N).image (up M g.N)).card ≤ Fintype.card (Si M) := fun i => card_le_univ _
  obtain ⟨he0, hPw, hthE, hr0⟩ := coup P hP (hK₀.trans hK) hN (P.LL 0) rfl Ct
  have hth : P.tht Ct ≤ min τ 1 / Cq := by rw [hthE]; exact hsm (P.LL 0) hℓ3
  have hth' : Cq * P.tht Ct ≤ min τ 1 := by rw [le_div_iff₀ hCq0] at hth; rw [mul_comm]; exact hth
  have hth0 : 0 ≤ P.tht Ct := by rw [hthE]; positivity
  have hth1 : P.tht Ct ≤ 1 := (le_mul_of_one_le_left hth0 hCq).trans (hth'.trans (min_le_right _ _))
  have hr : 1 / τ ≤ (g.r : ℝ) := hℓ4.trans (hr0 hℓ5)
  have hPwt : 1 / τ ≤ P.Pw := by
    rw [hPw]
    exact hℓ4.trans (le_self_pow₀ hℓ5 (by norm_num))
  have hbd := bounds_of (κ₀ := κ' / 16) P hCt2 hκ' hCq hτ hN hS6 (fun _ _ => 1) 1 (Fintype.card (Si M)) hOX x2 hbox
    L E hE' hConv (by linarith) he0.le hPwt hr (hth'.trans (min_le_left _ _)) hth1 (G4 n hN (40 * g.r) hB _ κ' L E hE') G7
    (G8 n hN (40 * g.r) hB _ (fun _ => 1) hOX x2 (inv_le_one_of_one_le₀ hCq) L E hE' hConv) (G9 n hN hB E (fun _ => 1) (Fintype.card (Si M)) hbox)
  rw [hx] at hbd
  have hee : P.p.eh 0 = Real.exp (-P.LL 0) := by
    unfold RPar.LL; rw [neg_neg, Real.exp_log he0]
  have hrM : 100 * g.r ≤ M := by
    have h := (hP.side_le 0 (Nat.zero_le _)).2
    rw [hP.rh_zero.1, ← hP.rh_zero.2] at h
    exact h
  exact CmpP.point hκ0 hC hConv hE.Pw_eq (G1 n hN (40 * g.r) hB _ hOX κ' L E hE') hP.e_pos hP.x_pos (hl₄.trans hℓ6) (hl₄'.trans hℓ6) (hnum _ hℓ6) (hr0 hℓ5) hrM hee
    (hBk M (P.cmp n (40 * g.r) hB) E _ hConv hbd) hq

end NGloc

end

end PaperLean

#print axioms PaperLean.NGloc.cmpOf
