import ShipBase.B3

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

noncomputable section

namespace RecB.GenPK111.MCE

open Finset

open scoped Classical

variable {n : ℕ}

def mono (d : Fin n → ℕ) (u : Fin n → ℂ) : ℂ := ∏ i, u i ^ d i

def dsupp (d : Fin n → ℕ) : Finset (Fin n) := univ.filter (fun i => d i ≠ 0)

def dsum (d : Fin n → ℕ) : ℕ := ∑ i, d i

def indN (S : Finset (Fin n)) : Fin n → ℕ := fun i => if i ∈ S then 1 else 0

def ind (x : ℂ) (C : Finset (Fin n)) : Fin n → ℂ := fun i => if i ∈ C then x else 0

lemma norm_mono_le (d : Fin n → ℕ) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) : ‖mono d u‖ ≤ 1 := by
  unfold mono
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hu i)

lemma norm_ind_le (x : ℂ) (hx : ‖x‖ ≤ 1) (C : Finset (Fin n)) : ∀ i, ‖ind x C i‖ ≤ 1 := by
  intro i
  unfold ind
  split_ifs
  · exact hx
  · simp

lemma mono_ind (d : Fin n → ℕ) (x : ℂ) (C : Finset (Fin n)) :
    mono d (ind x C) = if dsupp d ⊆ C then x ^ dsum d else 0 := by
  unfold mono ind dsum
  split_ifs with h
  · rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i _
    split_ifs with hi
    · rfl
    · have : d i = 0 := by
        by_contra hne
        exact hi (h (by simp [dsupp, hne]))
      simp [this]
  · rw [not_subset] at h
    obtain ⟨i, hi, hiC⟩ := h
    apply prod_eq_zero (mem_univ i)
    rw [if_neg hiC]
    have : d i ≠ 0 := by simpa [dsupp] using hi
    exact zero_pow this

lemma dsum_eq_sum_supp (d : Fin n → ℕ) : dsum d = ∑ i ∈ dsupp d, d i := by
  unfold dsum
  rw [← Finset.sum_subset (subset_univ (dsupp d))]
  intro i _ hi
  simpa [dsupp] using hi

lemma card_le_dsum {d : Fin n → ℕ} {S : Finset (Fin n)} (hS : dsupp d = S) : S.card ≤ dsum d := by
  rw [dsum_eq_sum_supp, hS, card_eq_sum_ones]
  apply sum_le_sum
  intro i hi
  have : i ∈ dsupp d := by rw [hS]; exact hi
  have : d i ≠ 0 := by simpa [dsupp] using this
  omega

lemma eq_indN_of {d : Fin n → ℕ} {S : Finset (Fin n)} (hS : dsupp d = S) (h : dsum d ≤ S.card) :
    d = indN S := by
  have hpos : ∀ j ∈ S, 1 ≤ d j := by
    intro j hj
    have : j ∈ dsupp d := by rw [hS]; exact hj
    have : d j ≠ 0 := by simpa [dsupp] using this
    omega
  funext i
  unfold indN
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    by_contra hne
    have h2 : 2 ≤ d i := by have := hpos i hi; omega
    have hlt : S.card < dsum d := by
      rw [dsum_eq_sum_supp, hS, card_eq_sum_ones]
      exact sum_lt_sum (fun j hj => hpos j hj) ⟨i, hi, by omega⟩
    omega
  · rw [if_neg hi]
    have : i ∉ dsupp d := by rw [hS]; exact hi
    simpa [dsupp] using this

lemma dsupp_indN (S : Finset (Fin n)) : dsupp (indN S) = S := by
  ext i
  simp [dsupp, indN]

lemma dsum_indN (S : Finset (Fin n)) : dsum (indN S) = S.card := by
  unfold dsum indN
  rw [Finset.sum_ite_mem, univ_inter, card_eq_sum_ones]

variable {κ : Type*}

def Hs (w : κ → ℂ) (d : κ → Fin n → ℕ) (S : Finset (Fin n)) (x : ℂ) : ℂ :=
  ∑' K, if dsupp (d K) = S then w K * x ^ dsum (d K) else 0

def coef (w : κ → ℂ) (d : κ → Fin n → ℕ) (S : Finset (Fin n)) : ℂ :=
  ∑' K, if d K = indN S then w K else 0

lemma summable_Hs (w : κ → ℂ) (d : κ → Fin n → ℕ) (hw : Summable (fun K => ‖w K‖)) (S : Finset (Fin n))
    (x : ℂ) (hx : ‖x‖ ≤ 1) :
    Summable (fun K => if dsupp (d K) = S then w K * x ^ dsum (d K) else 0) := by
  refine Summable.of_norm_bounded hw (fun K => ?_)
  split_ifs
  · rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  · simp

lemma summable_coef (w : κ → ℂ) (d : κ → Fin n → ℕ) (hw : Summable (fun K => ‖w K‖)) (S : Finset (Fin n)) :
    Summable (fun K => if d K = indN S then w K else 0) := by
  refine Summable.of_norm_bounded hw (fun K => ?_)
  split_ifs
  · exact le_rfl
  · simp

lemma series_ind (w : κ → ℂ) (d : κ → Fin n → ℕ) (hw : Summable (fun K => ‖w K‖)) (x : ℂ) (hx : ‖x‖ ≤ 1)
    (C : Finset (Fin n)) :
    ∑' K, w K * mono (d K) (ind x C) = ∑ S ∈ C.powerset, Hs w d S x := by
  unfold Hs
  rw [← Summable.tsum_finsetSum (fun S _ => summable_Hs w d hw S x hx)]
  apply tsum_congr
  intro K
  rw [mono_ind, Finset.sum_ite_eq]
  simp only [mem_powerset]
  split_ifs <;> simp

theorem Hs_eq_of_series_eq {κ' : Type*} (w : κ → ℂ) (d : κ → Fin n → ℕ) (w' : κ' → ℂ) (d' : κ' → Fin n → ℕ)
    (hw : Summable (fun K => ‖w K‖)) (hw' : Summable (fun K => ‖w' K‖)) (x : ℂ) (hx : ‖x‖ ≤ 1)
    (h : ∀ C : Finset (Fin n), ∑' K, w K * mono (d K) (ind x C) = ∑' K, w' K * mono (d' K) (ind x C)) :
    ∀ S, Hs w d S x = Hs w' d' S x := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    have h1 := h S
    rw [series_ind w d hw x hx, series_ind w' d' hw' x hx,
      ← Finset.add_sum_erase _ _ (mem_powerset_self S), ← Finset.add_sum_erase _ _ (mem_powerset_self S)] at h1
    have h2 : ∑ T ∈ S.powerset.erase S, Hs w d T x = ∑ T ∈ S.powerset.erase S, Hs w' d' T x := by
      apply sum_congr rfl
      intro T hT
      apply ih T
      rw [mem_erase, mem_powerset] at hT
      exact lt_of_le_of_ne hT.2 hT.1
    rw [h2] at h1
    exact add_right_cancel h1

lemma Hs_sub_coef_le (w : κ → ℂ) (d : κ → Fin n → ℕ) (hw : Summable (fun K => ‖w K‖)) (S : Finset (Fin n))
    (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖Hs w d S (x : ℂ) - (x : ℂ) ^ S.card * coef w d S‖ ≤ x ^ (S.card + 1) * ∑' K, ‖w K‖ := by
  have hxn : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  unfold Hs coef
  rw [← (summable_coef w d hw S).tsum_mul_left ((x : ℂ) ^ S.card), ← Summable.tsum_sub (summable_Hs w d hw S _ hxn)
    ((summable_coef w d hw S).mul_left _)]
  · have hb : ∀ K, ‖(if dsupp (d K) = S then w K * (x : ℂ) ^ dsum (d K) else 0) -
        (x : ℂ) ^ S.card * (if d K = indN S then w K else 0)‖ ≤ x ^ (S.card + 1) * ‖w K‖ := by
      intro K
      by_cases hK : d K = indN S
      · have h1 : dsupp (d K) = S := by rw [hK, dsupp_indN]
        have h2 : dsum (d K) = S.card := by rw [hK, dsum_indN]
        rw [if_pos h1, if_pos hK, h2, mul_comm, sub_self, norm_zero]
        positivity
      · rw [if_neg hK, mul_zero, sub_zero]
        split_ifs with h1
        · have hge : S.card + 1 ≤ dsum (d K) := by
            have := card_le_dsum h1
            by_contra hlt
            exact hK (eq_indN_of h1 (by omega))
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact pow_le_pow_of_le_one hx0.le hx1 hge
        · rw [norm_zero]
          positivity
    calc ‖∑' K, ((if dsupp (d K) = S then w K * (x : ℂ) ^ dsum (d K) else 0) -
          (x : ℂ) ^ S.card * (if d K = indN S then w K else 0))‖
        ≤ ∑' K, ‖(if dsupp (d K) = S then w K * (x : ℂ) ^ dsum (d K) else 0) -
          (x : ℂ) ^ S.card * (if d K = indN S then w K else 0)‖ := by
          apply norm_tsum_le_tsum_norm
          exact Summable.of_nonneg_of_le (fun K => norm_nonneg _) hb (hw.mul_left _)
      _ ≤ ∑' K, x ^ (S.card + 1) * ‖w K‖ := by
          apply Summable.tsum_le_tsum hb
          · exact Summable.of_nonneg_of_le (fun K => norm_nonneg _) hb (hw.mul_left _)
          · exact hw.mul_left _
      _ = x ^ (S.card + 1) * ∑' K, ‖w K‖ := Summable.tsum_mul_left _ hw

theorem coef_eq_of_series_eq {κ' : Type*} (w : κ → ℂ) (d : κ → Fin n → ℕ) (w' : κ' → ℂ) (d' : κ' → Fin n → ℕ)
    (hw : Summable (fun K => ‖w K‖)) (hw' : Summable (fun K => ‖w' K‖))
    (h : ∀ u : Fin n → ℂ, (∀ i, ‖u i‖ ≤ 1) → ∑' K, w K * mono (d K) u = ∑' K, w' K * mono (d' K) u)
    (S : Finset (Fin n)) : coef w d S = coef w' d' S := by
  set M := ∑' K, ‖w K‖ + ∑' K, ‖w' K‖ with hM
  have hM0 : 0 ≤ M := add_nonneg (tsum_nonneg (fun _ => norm_nonneg _)) (tsum_nonneg (fun _ => norm_nonneg _))
  have key : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖coef w d S - coef w' d' S‖ ≤ x * M := by
    intro x hx0 hx1
    have hxn : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
    have hH := Hs_eq_of_series_eq w d w' d' hw hw' (x : ℂ) hxn (fun C => h _ (norm_ind_le _ hxn C)) S
    have e1 := Hs_sub_coef_le w d hw S x hx0 hx1
    have e2 := Hs_sub_coef_le w' d' hw' S x hx0 hx1
    rw [hH] at e1
    have hpow : 0 < x ^ S.card := pow_pos hx0 _
    have e3 : ‖(x : ℂ) ^ S.card * (coef w d S - coef w' d' S)‖ ≤ x ^ (S.card + 1) * M := by
      calc ‖(x : ℂ) ^ S.card * (coef w d S - coef w' d' S)‖
          = ‖(Hs w' d' S x - (x : ℂ) ^ S.card * coef w' d' S) -
              (Hs w' d' S x - (x : ℂ) ^ S.card * coef w d S)‖ := by ring_nf
        _ ≤ ‖Hs w' d' S x - (x : ℂ) ^ S.card * coef w' d' S‖ +
              ‖Hs w' d' S x - (x : ℂ) ^ S.card * coef w d S‖ := norm_sub_le _ _
        _ ≤ x ^ (S.card + 1) * ∑' K, ‖w' K‖ + x ^ (S.card + 1) * ∑' K, ‖w K‖ := add_le_add e2 e1
        _ = x ^ (S.card + 1) * M := by rw [hM]; ring
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, pow_succ] at e3
    have := le_of_mul_le_mul_left (by linarith [e3] : x ^ S.card * ‖coef w d S - coef w' d' S‖ ≤ x ^ S.card * (x * M)) hpow
    exact this
  by_contra hne
  have hpos : 0 < ‖coef w d S - coef w' d' S‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set δ := ‖coef w d S - coef w' d' S‖ with hδ
  set x : ℝ := min 1 (δ / (2 * (M + 1))) with hx
  have hx0 : 0 < x := lt_min one_pos (div_pos hpos (by linarith))
  have hx1 : x ≤ 1 := min_le_left _ _
  have hk := key x hx0 hx1
  have hx2 : x ≤ δ / (2 * (M + 1)) := min_le_right _ _
  have : x * M < δ := by
    calc x * M ≤ δ / (2 * (M + 1)) * M := mul_le_mul_of_nonneg_right hx2 hM0
      _ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  linarith

end RecB.GenPK111.MCE

end
