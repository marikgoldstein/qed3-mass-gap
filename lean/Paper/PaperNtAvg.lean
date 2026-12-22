import PaperNTs

/-!
# `avgLow : MdlMean → AvgLow` (module PaperNTs)

1. deterministic part (`det`): if `|e · average|` is at most 1/100 at all plaquettes over the four corners, at every height (`Sm`), the angle of the averaged
links is `e` times the average (`EnP.omg_avu` at every height, `ScP.prin_eq` at the finest one).
2. the averages of a height are linear functionals of the curvature; one step multiplies the square of the norm by at most 5 (`Lin`, `lin_qav`).
3. the eighth moment (`GaussianMoments`) and the union over at most `12 · 125^i` plaquettes at the height `i` (`tail`, `union`).
4. `MdlMean` for the indicator of the event.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace NtA

/-! ## the deterministic part -/

/-- the averages of all heights are small over the set `X`. -/
def Sm {M : ℕ} [NeZero M] (X : Finset (Si M)) (e : ℝ) : (i : ℕ) → (Pl (side M i) → ℝ) → Prop
  | 0, F => ∀ p ∈ plaqsIn (n := side M 0) (under X 0), |e * F p| ≤ 1 / 100
  | i + 1, F => (∀ p ∈ plaqsIn (n := side M (i + 1)) (under X (i + 1)), |e * F p| ≤ 1 / 100) ∧ Sm X e i (qav (n := side M i) F)

theorem Sm_top {M : ℕ} [NeZero M] {X : Finset (Si M)} {e : ℝ} : ∀ {i : ℕ} {F : Pl (side M i) → ℝ}, Sm X e i F →
    ∀ p ∈ plaqsIn (n := side M i) (under X i), |e * F p| ≤ 1 / 100
  | 0, _, h => h
  | _ + 1, _, h => h.1

/-- one step: the angle of the averaged links is the average of the angles. -/
theorem det_step {n : ℕ} [NeZero n] {S : Finset (Si n)} {e : ℝ} {u : Bo (5 * n) → Circle} {F : Pl (5 * n) → ℝ}
    (hs : ∀ p ∈ plaqsIn (EnP.up S), |e * F p| ≤ 1 / 100) (hu : ∀ p ∈ plaqsIn (EnP.up S), Complex.arg (plaqU (cl u) p) = e * F p)
    {p : Pl n} (hp : p ∈ plaqsIn S) : Complex.arg (plaqU (cl (avuC u)) p) = e * qav F p := by
  have h1 : cl (avuC u) = avu (cl u) := by funext b; exact AvP.avuC_coe u b
  have h2 := EnP.omg_avu (u := cl u) (AvP.cl_norm u) (S := S) (B := 1 / 100) (by norm_num) le_rfl
    (fun p hp => by show |Complex.arg _| ≤ _; rw [hu p hp]; exact hs p hp) hp
  rw [h1]
  refine h2.trans ?_
  unfold EnP.mn qav EnP.rect
  rw [mul_left_comm, Finset.mul_sum _ _ e]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h3 := EnP.sq_cor hp t (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have h4 := EnP.cor_lt h3 p.2.2
  unfold EnP.sg
  rw [dif_pos p.2.2]
  exact hu _ h4

/-- **the deterministic part.** -/
theorem det {M : ℕ} [NeZero M] {X : Finset (Si M)} {e : ℝ} : ∀ (i : ℕ) (u : Bo (side M i) → Circle) (F : Pl (side M i) → ℝ), Sm X e i F →
    (∀ p ∈ plaqsIn (n := side M i) (under X i), Complex.arg (plaqU (cl u) p) = e * F p) →
    ∀ p ∈ plaqsIn (n := side M 0) (under X 0), Complex.arg (plaqU (cl (avN i u)) p) = e * qavN i F p
  | 0, _, _, _, h => h
  | i + 1, u, F, hs, h => by
    refine det i (avuC (n := side M i) u) (qav (n := side M i) F) hs.2 fun p hp => ?_
    refine det_step (n := side M i) (S := under X i) ?_ ?_ hp
    · rw [← EnP.under_succ]; exact hs.1
    · rw [← EnP.under_succ]; exact h

/-! ## the averages as linear functionals -/

/-- every linear combination of the fields `Φ` is a linear functional of the curvature, with the square of the norm at most `A` times larger. -/
def Lin {L n : ℕ} [NeZero L] [NeZero n] (A : ℝ) (Φ : (Pl L → ℝ) → Pl n → ℝ) : Prop := ∀ v : Pl n → ℝ, ∃ a : Pl L → ℝ,
  (∀ F, ∑ p, v p * Φ F p = ∑ q, a q * F q) ∧ ∑ q, a q ^ 2 ≤ A * ∑ p, v p ^ 2

theorem lin_id {L : ℕ} [NeZero L] : Lin (L := L) 1 fun F => F := fun v => ⟨v, fun _ => rfl, by rw [one_mul]⟩

/-- the coefficients of one step. -/
def cst {n : ℕ} (v : Pl n → ℝ) (q : Pl (5 * n)) : ℝ :=
  1 / 125 * ∑ i ∈ range 5, ∑ j ∈ range 5, v (bl (q.1 - (i • ev (5 * n) q.2.1.1 + j • ev (5 * n) q.2.1.2)), q.2)

theorem sum_pl {m : ℕ} [NeZero m] (f : Pl m → ℝ) : ∑ p, f p = ∑ d : HiggsIF.Dir2, ∑ x : Si m, f (x, d) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem sum4 {α β : Type} [Fintype α] [Fintype β] (s t : Finset ℕ) (f : α → β → ℕ → ℕ → ℝ) :
    ∑ y, ∑ x, ∑ i ∈ s, ∑ j ∈ t, f y x i j = ∑ i ∈ s, ∑ j ∈ t, ∑ y, ∑ x, f y x i j := by
  have h1 : ∀ y, ∑ x, ∑ i ∈ s, ∑ j ∈ t, f y x i j = ∑ i ∈ s, ∑ j ∈ t, ∑ x, f y x i j := fun y => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem cst_eq {n : ℕ} [NeZero n] (v : Pl n → ℝ) (G : Pl (5 * n) → ℝ) : ∑ p, v p * qav G p = ∑ q, cst v q * G q := by
  rw [sum_pl, sum_pl]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : ∀ i j : ℕ, ∑ y : Si n, ∑ t : Offs, v (y, d) * G (pt y t + i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2, d) =
      ∑ x : Si (5 * n), v (bl (x - (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2)), d) * G (x, d) := fun i j => by
    rw [← EnP.sum_shift (fun x : Si (5 * n) => v (bl (x - (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2)), d) * G (x, d)) (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2),
      ← EnP.sum_yt]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
    rw [add_sub_cancel_right, AvP.bl_pt, add_assoc]
  calc ∑ y : Si n, v (y, d) * qav G (y, d)
      = ∑ y : Si n, ∑ t : Offs, ∑ i ∈ range 5, ∑ j ∈ range 5, 1 / 125 * (v (y, d) * G (pt y t + i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2, d)) := by
        simp only [qav, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i ∈ range 5, ∑ j ∈ range 5, 1 / 125 * ∑ x : Si (5 * n), v (bl (x - (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2)), d) * G (x, d) := by
        rw [sum4]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← h1]
        simp only [Finset.mul_sum]
    _ = ∑ x : Si (5 * n), cst v (x, d) * G (x, d) := by
        simp only [cst, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

theorem cst_sq {n : ℕ} [NeZero n] (v : Pl n → ℝ) : ∑ q, cst v q ^ 2 ≤ 5 * ∑ p, v p ^ 2 := by
  rw [sum_pl, sum_pl, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have h1 : ∀ x : Si (5 * n), cst v (x, d) ^ 2 ≤ 1 / 625 * ∑ i ∈ range 5, ∑ j ∈ range 5, v (bl (x - (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2)), d) ^ 2 := fun x => by
    unfold cst
    rw [mul_pow, ← Finset.sum_product', ← Finset.sum_product']
    have h := sq_sum_le_card_mul_sum_sq (s := range 5 ×ˢ range 5) (f := fun ij : ℕ × ℕ => v (bl (x - (ij.1 • ev (5 * n) d.1.1 + ij.2 • ev (5 * n) d.1.2)), d))
    rw [card_product, card_range] at h
    push_cast at h
    nlinarith
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ i j : ℕ, ∑ x : Si (5 * n), v (bl (x - (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2)), d) ^ 2 = 125 * ∑ y : Si n, v (y, d) ^ 2 := fun i j => by
    rw [← EnP.sum_shift (fun x : Si (5 * n) => v (bl (x - (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2)), d) ^ 2) (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2),
      ← EnP.sum_yt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [add_sub_cancel_right, AvP.bl_pt, sum_const, card_univ, EnP.card_offs, nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∀ i ∈ range 5, ∑ x : Si (5 * n), ∑ j ∈ range 5, v (bl (x - (i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2)), d) ^ 2 = 625 * ∑ y : Si n, v (y, d) ^ 2 := fun i _ => by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h2 i j, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl h3, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem lin_qav {L n : ℕ} [NeZero L] [NeZero n] {A : ℝ} (hA : 0 ≤ A) {Φ : (Pl L → ℝ) → Pl (5 * n) → ℝ} (h : Lin A Φ) : Lin (5 * A) fun F => qav (Φ F) := fun v => by
  obtain ⟨a, h1, h2⟩ := h (cst v)
  refine ⟨a, fun F => by rw [cst_eq, h1], h2.trans ?_⟩
  have := mul_le_mul_of_nonneg_left (cst_sq v) hA
  linarith

theorem lin_one {L n : ℕ} [NeZero L] [NeZero n] {A : ℝ} {Φ : (Pl L → ℝ) → Pl n → ℝ} (h : Lin A Φ) (p : Pl n) : ∃ a : Pl L → ℝ, (∀ F, Φ F p = ∑ q, a q * F q) ∧ ∑ q, a q ^ 2 ≤ A := by
  obtain ⟨a, h1, h2⟩ := h (Pi.single p 1)
  refine ⟨a, fun F => ?_, ?_⟩
  · rw [← h1]; simp [Pi.single_apply]
  · refine h2.trans (le_of_eq ?_)
    simp [Pi.single_apply]

/-! ## the probabilities -/

section Prob

variable (c : HiggsIF.Coeffs) (L : ℕ) [NeZero L]

/-- the eighth power of a linear functional is integrable. -/
theorem int_pow (a : Pl L → ℝ) (k : ℕ) : Integrable (fun ω : HiggsIF.Cfg (ZMod L) => (∑ p, a p * ω.1 p) ^ k) (TorusLibF.muT L c) := by
  have hm : Measurable fun ω : HiggsIF.Cfg (ZMod L) => ∑ p, a p * ω.1 p :=
    Finset.measurable_sum _ fun p _ => measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)
  have h1 := MomentsP8.integrable_exp_lin L c a
  have h2 := MomentsP8.integrable_exp_lin L c fun p => -a p
  refine ((h1.add h2).const_mul (k.factorial : ℝ)).mono' (hm.pow_const k).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h3 : ∑ p, -a p * ω.1 p = -∑ p, a p * ω.1 p := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
  simp only [Pi.add_apply, h3]
  generalize ∑ p, a p * ω.1 p = x
  have h4 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  have h5 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ h5] at h4
  rw [norm_pow, Real.norm_eq_abs]
  refine h4.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ h5.le
  rcases abs_cases x with h | h <;> rw [h.1]
  · linarith [Real.exp_pos (-x)]
  · linarith [Real.exp_pos x]

/-- the constant of the eighth moment. -/
def K8 : ℝ := ((2 * 4).factorial : ℝ) * (Real.exp 1 / 8) ^ 4

theorem K8_pos : 0 < K8 := by unfold K8; positivity

theorem mom8 (hL : Even L) (a : Pl L → ℝ) : ∫ ω, (∑ p, a p * ω.1 p) ^ 8 ∂(TorusLibF.muT L c) ≤ K8 * (∑ p, a p ^ 2) ^ 4 * (TorusLibF.muT L c).real Set.univ := by
  have h := ((interface_proved.gaussianMoments c L hL a).2.2 4 (by norm_num))
  rw [TorusLibF.torusExp_eq L c _ (int_pow c L a (2 * 4)), smul_eq_mul, inv_mul_le_iff₀ (TorusLibF.muT_real_pos L c)] at h
  refine h.trans (le_of_eq ?_)
  unfold K8
  push_cast
  ring

/-- the tail of one linear functional. -/
theorem tail (hL : Even L) (a : Pl L → ℝ) {e A : ℝ} (he : 0 < e) (hA : ∑ p, a p ^ 2 ≤ A) :
    (TorusLibF.muT L c).real {ω | 1 / 100 < |e * ∑ p, a p * ω.1 p|} ≤ (100 * e) ^ 8 * K8 * A ^ 4 * (TorusLibF.muT L c).real Set.univ := by
  have hi : Integrable (fun ω : HiggsIF.Cfg (ZMod L) => (100 * e) ^ 8 * (∑ p, a p * ω.1 p) ^ 8) (TorusLibF.muT L c) := (int_pow c L a 8).const_mul _
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all (TorusLibF.muT L c) fun ω => by positivity) hi 1
  rw [one_mul, integral_const_mul] at h1
  have h0 : 0 ≤ ∑ p, a p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h2 : (TorusLibF.muT L c).real {ω | 1 / 100 < |e * ∑ p, a p * ω.1 p|} ≤ (TorusLibF.muT L c).real {ω | 1 ≤ (100 * e) ^ 8 * (∑ p, a p * ω.1 p) ^ 8} := by
    refine measureReal_mono fun ω hω => ?_
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [← mul_pow, ← (show Even 8 by decide).pow_abs, mul_assoc, abs_mul, abs_of_pos (show (0 : ℝ) < 100 by norm_num)]
    exact one_le_pow₀ (by linarith)
  refine (h2.trans h1).trans ?_
  have h3 := mul_le_mul_of_nonneg_left (mom8 c L hL a) (show 0 ≤ (100 * e) ^ 8 by positivity)
  refine h3.trans ?_
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ K8_pos.le
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  exact pow_le_pow_left₀ h0 hA 4

theorem card_plaqs {m : ℕ} [NeZero m] (S : Finset (Si m)) : ((plaqsIn S).card : ℝ) ≤ 3 * S.card := by
  have h1 : plaqsIn S ⊆ S ×ˢ (univ : Finset HiggsIF.Dir2) := fun p hp => mem_product.mpr ⟨(EnP.mem_plaqsIn.mp hp).1, mem_univ _⟩
  have h2 := card_le_card h1
  have h3 : (univ : Finset HiggsIF.Dir2).card = 3 := by decide
  rw [card_product, h3] at h2
  have : ((plaqsIn S).card : ℝ) ≤ S.card * 3 := by exact_mod_cast h2
  linarith

theorem card_und {M : ℕ} [NeZero M] (X : Finset (Si M)) : ∀ i, ((under X i).card : ℝ) = 125 ^ i * X.card
  | 0 => by
    show ((X.card : ℕ) : ℝ) = 125 ^ 0 * X.card
    simp
  | i + 1 => by
    have h := EnP.card_up (n := side M i) (under X i)
    rw [← EnP.under_succ] at h
    exact h.trans (by rw [card_und X i, pow_succ]; ring)

/-- **the union** over the plaquettes and the heights. -/
theorem union (hL : Even L) {M : ℕ} [NeZero M] {X : Finset (Si M)} (hX : (X.card : ℝ) ≤ 4) {e : ℝ} (he : 0 < e) :
    ∀ (i : ℕ) {A : ℝ} (_ : 0 ≤ A) {Φ : (Pl L → ℝ) → Pl (side M i) → ℝ} (_ : Lin A Φ),
      (TorusLibF.muT L c).real {ω | ¬ Sm X e i (Φ ω.1)} ≤ (100 * e) ^ 8 * K8 * A ^ 4 * (15 * 625 ^ i - 3 * 125 ^ i) * (TorusLibF.muT L c).real Set.univ := by
  have one : ∀ (i : ℕ) {A : ℝ} (_ : 0 ≤ A) {Φ : (Pl L → ℝ) → Pl (side M i) → ℝ} (_ : Lin A Φ),
      (TorusLibF.muT L c).real {ω | ¬ ∀ p ∈ plaqsIn (n := side M i) (under X i), |e * Φ ω.1 p| ≤ 1 / 100} ≤
        12 * 125 ^ i * ((100 * e) ^ 8 * K8 * A ^ 4 * (TorusLibF.muT L c).real Set.univ) := by
    intro i A hA Φ h
    have h1 : {ω : HiggsIF.Cfg (ZMod L) | ¬ ∀ p ∈ plaqsIn (n := side M i) (under X i), |e * Φ ω.1 p| ≤ 1 / 100} ⊆
        ⋃ p ∈ plaqsIn (n := side M i) (under X i), {ω | 1 / 100 < |e * Φ ω.1 p|} := fun ω hω => by
      simp only [Set.mem_setOf_eq, not_forall, not_le] at hω
      obtain ⟨p, hp, h2⟩ := hω
      exact Set.mem_biUnion hp h2
    refine (measureReal_mono h1 (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    have h2 : ∀ p ∈ plaqsIn (n := side M i) (under X i), (TorusLibF.muT L c).real {ω | 1 / 100 < |e * Φ ω.1 p|} ≤
        (100 * e) ^ 8 * K8 * A ^ 4 * (TorusLibF.muT L c).real Set.univ := fun p _ => by
      obtain ⟨a, ha, ha2⟩ := lin_one h p
      simp only [ha]
      exact tail c L hL a he ha2
    refine (Finset.sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by have := K8_pos; positivity) measureReal_nonneg)
    have h3 := card_plaqs (m := side M i) (under X i)
    rw [card_und] at h3
    have h4 : (0 : ℝ) ≤ 125 ^ i := by positivity
    nlinarith
  intro i
  induction i with
  | zero =>
    intro A hA Φ h
    refine (one 0 hA h).trans (le_of_eq ?_)
    ring
  | succ i ih =>
    intro A hA Φ h
    have h1 := one (i + 1) hA h
    have h2 := ih (A := 5 * A) (by positivity) (lin_qav (n := side M i) hA h)
    have h3 : {ω : HiggsIF.Cfg (ZMod L) | ¬ Sm X e (i + 1) (Φ ω.1)} ⊆
        {ω | ¬ ∀ p ∈ plaqsIn (n := side M (i + 1)) (under X (i + 1)), |e * Φ ω.1 p| ≤ 1 / 100} ∪ {ω | ¬ Sm X e i (qav (n := side M i) (Φ ω.1))} := fun ω hω => by
      simp only [Set.mem_union, Set.mem_setOf_eq] at hω ⊢
      by_contra h4
      rw [not_or, not_not, not_not] at h4
      exact hω h4
    refine (measureReal_mono h3).trans ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
    refine le_of_eq ?_
    ring

end Prob

/-! ## the measurability -/

theorem meas_qav {n : ℕ} : Measurable fun G : Pl (5 * n) → ℝ => qav G := by
  refine measurable_pi_iff.mpr fun p => ?_
  unfold qav
  refine Measurable.const_mul (Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => measurable_pi_apply (X := fun _ : Pl (5 * n) => ℝ) _) _

theorem meas_all {m : ℕ} (S : Finset (Pl m)) (e : ℝ) : MeasurableSet {F : Pl m → ℝ | ∀ p ∈ S, |e * F p| ≤ 1 / 100} := by
  have h : {F : Pl m → ℝ | ∀ p ∈ S, |e * F p| ≤ 1 / 100} = ⋂ p ∈ S, {F | |e * F p| ≤ 1 / 100} := by ext F; simp
  rw [h]
  exact Finset.measurableSet_biInter _ fun p _ => measurableSet_le (Measurable.const_mul (measurable_pi_apply (X := fun _ : Pl m => ℝ) p) e).abs measurable_const

theorem meas_Sm {M : ℕ} [NeZero M] (X : Finset (Si M)) (e : ℝ) : ∀ i : ℕ, MeasurableSet {F : Pl (side M i) → ℝ | Sm X e i F}
  | 0 => meas_all (plaqsIn (n := side M 0) (under X 0)) e
  | i + 1 => (meas_all (plaqsIn (n := side M (i + 1)) (under X (i + 1))) e).inter ((meas_qav (n := side M i)) (meas_Sm X e i))

theorem side_even {M : ℕ} (h : Even M) : ∀ i, Even (side M i)
  | 0 => h
  | i + 1 => (side_even h i).mul_left 5

end NtA

namespace NtA

/-- the four corners of the unit plaquette `(z, d)`. -/
def cor4 {n : ℕ} (P : Pl n) : Finset (Si n) := {P.1, P.1 + ev n P.2.1.1, P.1 + ev n P.2.1.2, P.1 + ev n P.2.1.1 + ev n P.2.1.2}

theorem cor4_card {n : ℕ} (P : Pl n) : ((cor4 P).card : ℝ) ≤ 4 := by
  have : (cor4 P).card ≤ 4 := card_le_four
  exact_mod_cast this

theorem mem_cor4 {n : ℕ} [NeZero n] (P : Pl n) : P ∈ plaqsIn (cor4 P) := EnP.mem_plaqsIn.mpr (by simp [cor4])

/-- where all averages are small the angle is the average. -/
theorem good {M N : ℕ} [NeZero M] {e : ℝ} (he : 0 < e) (P : Pl (side M 0)) (u : Bo (side M N) → Circle) (m : Pl (side M N) → ℤ)
    (h : Sm (M := M) (cor4 P) e N (curvC e u m)) : Complex.arg (plaqU (cl (avN N u)) P) = e * qavN N (curvC e u m) P := by
  refine det N u (curvC e u m) h (fun p hp => ?_) P (mem_cor4 (n := side M 0) P)
  have h1 := Sm_top h p hp
  have h2 := ScP.prin_eq (t := 1 / 100 / e) he (by rw [div_mul_cancel₀ _ he.ne']; linarith [Real.pi_gt_three]) u m p (by
    rw [le_div_iff₀ he, mul_comm, ← abs_of_pos he, ← abs_mul, abs_of_pos he]; exact h1)
  rw [h2]
  field_simp

theorem ef_pos (l : ℝ) (N : ℕ) : 0 < Higgs3dCurv.ef l N := by unfold Higgs3dCurv.ef; positivity

theorem ef8 (l : ℝ) (N : ℕ) : Higgs3dCurv.ef l N ^ 8 * 625 ^ N = Real.exp (-(8 * l)) := by
  have h1 : Real.sqrt (5 ^ N) ^ 8 = 625 ^ N := by
    rw [show 8 = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [Higgs3dCurv.ef, div_pow, h1, div_mul_cancel₀ _ (by positivity), ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end NtA

/-- **C1.** -/
theorem avgLow (hMdl : MdlMean) : AvgLow := by
  have hK := NtA.K8_pos
  refine ⟨120 * (100 ^ 8 * NtA.K8), fun l hl N M _ hM h2M lam ρ0 dm hlam hρ z => ?_⟩
  let c : HiggsIF.Coeffs := ⟨Higgs3dCurv.ef l N, lam, ρ0, 1, dm, NtA.ef_pos l N, hlam, hρ, zero_le_one⟩
  have he := NtA.ef_pos l N
  obtain ⟨hfin, -, hG⟩ := hMdl (side M N) c rfl
  change IsFiniteMeasure (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm) at hfin
  set P : Pl (side M 0) := (z, HiggsIF.d01) with hP
  let B : Set (Pl (side M N) → ℝ) := {F | ¬ NtA.Sm (M := M) (NtA.cor4 P) (Higgs3dCurv.ef l N) N F}
  have hB : MeasurableSet B := (NtA.meas_Sm (M := M) (NtA.cor4 P) (Higgs3dCurv.ef l N) N).compl
  have h1 := hG (B.indicator fun _ => 1) (measurable_const.indicator hB) ⟨1, fun F => by
    by_cases h : F ∈ B <;> simp [h]⟩
  -- the left side
  have hBm : MeasurableSet {q : Yy (side M N) × Cl (side M N) | curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1 ∈ B} :=
    (measurable_from_prod_countable_left fun m => StP.meas_curvC (Higgs3dCurv.ef l N) m.1) hB
  have h2 : ∫ q, B.indicator (fun _ => (1 : ℝ)) (curvC c.γ q.1.2 q.2.1) ∂(mdl (side M N) c.γ c.lam c.ρ0 c.δm) =
      (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm).real {q | curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1 ∈ B} := by
    rw [← integral_indicator_one hBm]
    rfl
  -- the right side
  have hBm' : MeasurableSet {ω : HiggsIF.Cfg (ZMod (side M N)) | ω.1 ∈ B} := measurable_fst hB
  have hint : Integrable (fun ω : HiggsIF.Cfg (ZMod (side M N)) => B.indicator (fun _ => (1 : ℝ)) ω.1) (TorusLibF.muT (side M N) c) :=
    (integrable_const (1 : ℝ)).indicator hBm'
  have h3 : HiggsIF.torusExp (ZMod (side M N)) c (fun ω => B.indicator (fun _ => (1 : ℝ)) ω.1) =
      ((TorusLibF.muT (side M N) c).real Set.univ)⁻¹ * (TorusLibF.muT (side M N) c).real {ω | ω.1 ∈ B} := by
    rw [TorusLibF.torusExp_eq _ c _ hint, smul_eq_mul, ← integral_indicator_one hBm']
    rfl
  have h4 := NtA.union c (side M N) (NtA.side_even hM N) (NtA.cor4_card P) he N (A := 1) zero_le_one NtA.lin_id
  have hpos := TorusLibF.muT_real_pos (side M N) c
  have h5 : HiggsIF.torusExp (ZMod (side M N)) c (fun ω => B.indicator (fun _ => (1 : ℝ)) ω.1) ≤ 1 / 8 := by
    rw [h3, inv_mul_le_iff₀ hpos, mul_comm]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    have h6 := NtA.ef8 l N
    have h7 : Real.exp (-(8 * l)) * (8 * l + 1) ≤ 1 := by
      calc Real.exp (-(8 * l)) * (8 * l + 1) ≤ Real.exp (-(8 * l)) * Real.exp (8 * l) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h8 : (0 : ℝ) ≤ 3 * 125 ^ N := by positivity
    have h9 : 0 ≤ (100 * Higgs3dCurv.ef l N) ^ 8 * NtA.K8 := by positivity
    calc (100 * Higgs3dCurv.ef l N) ^ 8 * NtA.K8 * 1 ^ 4 * (15 * 625 ^ N - 3 * 125 ^ N)
        ≤ (100 * Higgs3dCurv.ef l N) ^ 8 * NtA.K8 * (15 * 625 ^ N) := by rw [one_pow, mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) h9
      _ = 15 * (100 ^ 8 * NtA.K8) * (Higgs3dCurv.ef l N ^ 8 * 625 ^ N) := by rw [mul_pow]; ring
      _ = 1 / 8 * (Real.exp (-(8 * l)) * (120 * (100 ^ 8 * NtA.K8))) := by rw [h6]; ring
      _ ≤ 1 / 8 * 1 := by
        refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h7) (by norm_num)
        have : 0 < 120 * (100 ^ 8 * NtA.K8) := by positivity
        linarith
      _ = 1 / 8 := by ring
  have h10 : {q : Yy (side M N) × Cl (side M N) | Complex.arg (plaqU (cl (avN N q.1.2)) (z, HiggsIF.d01)) ≠
      Higgs3dCurv.ef l N * qavN N (curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1) (z, HiggsIF.d01)} ⊆ {q | curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1 ∈ B} := fun q hq => by
    intro h
    exact hq (NtA.good he P q.1.2 q.2.1 h)
  refine (measureReal_mono h10 (measure_ne_top _ _)).trans ?_
  rw [← h2, h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h5 measureReal_nonneg

end

end PaperLean

#print axioms PaperLean.avgLow
