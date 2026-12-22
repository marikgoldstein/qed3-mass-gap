import ShipBase.B3
import NewLean.Lib.PolymerGas
import NewLean.Lib.PolymerGasCumulant
import RecB.GenPK111.MCE

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

set_option linter.deprecated false

noncomputable section

namespace RecB.GenPK111.G4E

open Finset

open scoped Classical

open RecB.GenPK111.MCE

section Core

variable {P : Type*} [Fintype P] (S : PolymerGas.PolymerSystem P) {n : ℕ} (I : P → Finset (Fin n)) (ρ : P → ℂ)

def zt (t : Fin n → ℂ) (X : P) : ℂ := (∏ i ∈ I X, t i) * ρ X

def zB (B : Finset (Fin n)) : ℂ :=
  ∑ A ∈ univ.filter (fun A : Finset P => S.Compatible A ∧ A.biUnion I = B), ∏ X ∈ A, ρ X

def deg {k : ℕ} (X : Fin k → P) : Fin n → ℕ := fun i => (univ.filter (fun j => i ∈ I (X j))).card

def cw (p : Σ k : ℕ, Fin k → P) : ℂ := (S.ursell p.2 : ℂ) * ∏ j, ρ (p.2 j)

def cl (D : Finset (Fin n)) : ℂ :=
  ∑' p : (Σ k : ℕ, Fin k → P), if deg I p.2 = indN D then cw S ρ p else 0

def Lser (u : Fin n → ℂ) : ℂ := ∑' p : (Σ k : ℕ, Fin k → P), cw S ρ p * mono (deg I p.2) u

def Z0' (i₀ : Fin n) (u : Fin n → ℂ) : ℂ :=
  ∑ B : Finset (Fin n), if i₀ ∉ B then (∏ i ∈ B, u i) * zB S I ρ B else 0

def Z1 (i₀ : Fin n) (u : Fin n → ℂ) : ℂ :=
  ∑ B : Finset (Fin n), if i₀ ∉ B then (∏ i ∈ B, u i) * zB S I ρ (insert i₀ B) else 0

def L1 (i₀ : Fin n) (u : Fin n → ℂ) : ℂ :=
  ∑' p : (Σ k : ℕ, Fin k → P),
    if deg I p.2 i₀ = 1 then cw S ρ p * mono (Function.update (deg I p.2) i₀ 0) u else 0

lemma prod_zt {k : ℕ} (u : Fin n → ℂ) (X : Fin k → P) :
    ∏ j, zt I ρ u (X j) = (∏ j, ρ (X j)) * mono (deg I X) u := by
  unfold zt mono deg
  rw [prod_mul_distrib, mul_comm]
  congr 1
  have h1 : ∀ j, ∏ i ∈ I (X j), u i = ∏ i, (if i ∈ I (X j) then u i else 1) := by
    intro j
    rw [← prod_filter]
    congr 1
    ext i
    simp
  simp_rw [h1]
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter, prod_const]

lemma zt_one : zt I ρ (fun _ => 1) = ρ := by
  funext X
  simp [zt]

lemma Z_zt_eq (hdisj : ∀ A : Finset P, S.Compatible A → ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint (I X) (I Y))
    (t : Fin n → ℂ) : S.Z (zt I ρ t) = ∑ B : Finset (Fin n), (∏ i ∈ B, t i) * zB S I ρ B := by
  unfold PolymerGas.PolymerSystem.Z zB zt
  rw [← Finset.sum_fiberwise (s := univ.filter S.Compatible) (g := fun A => A.biUnion I)]
  apply sum_congr rfl
  intro B _
  rw [mul_sum, Finset.filter_filter]
  apply sum_congr rfl
  intro A hA
  simp only [mem_filter, mem_univ, true_and] at hA
  rw [prod_mul_distrib]
  congr 1
  rw [← hA.2, prod_biUnion]
  exact fun X hX Y hY hXY => hdisj A hA.1 X hX Y hY hXY

lemma ml_split (c : Finset (Fin n) → ℂ) (i₀ : Fin n) (u : Fin n → ℂ) (x : ℂ) :
    ∑ B : Finset (Fin n), (∏ i ∈ B, Function.update u i₀ x i) * c B =
      (∑ B : Finset (Fin n), if i₀ ∉ B then (∏ i ∈ B, u i) * c B else 0) +
        x * ∑ B : Finset (Fin n), if i₀ ∉ B then (∏ i ∈ B, u i) * c (insert i₀ B) else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun B => i₀ ∈ B), add_comm]
  congr 1
  · rw [sum_filter]
    apply sum_congr rfl
    intro B _
    by_cases h : i₀ ∈ B
    · simp [h]
    · have hp : ∏ i ∈ B, Function.update u i₀ x i = ∏ i ∈ B, u i :=
        prod_congr rfl (fun i hi => Function.update_of_ne (fun h' : i = i₀ => h (h' ▸ hi)) x u)
      simp [h, hp]
  · have e : ∀ B : Finset (Fin n), x * (if i₀ ∉ B then (∏ i ∈ B, u i) * c (insert i₀ B) else 0) =
        if i₀ ∉ B then x * ((∏ i ∈ B, u i) * c (insert i₀ B)) else 0 := by
      intro B
      split_ifs <;> simp
    rw [mul_sum, sum_congr rfl (fun B _ => e B), ← sum_filter]
    apply Finset.sum_nbij' (fun B => B.erase i₀) (fun B => insert i₀ B)
    · intro B _
      simp only [mem_filter, mem_univ, true_and]
      exact Finset.notMem_erase i₀ B
    · intro B _
      simp only [mem_filter, mem_univ, true_and]
      exact mem_insert_self i₀ B
    · intro B hB
      simp only [mem_filter, mem_univ, true_and] at hB
      exact insert_erase hB
    · intro B hB
      simp only [mem_filter, mem_univ, true_and] at hB
      exact erase_insert hB
    · intro B hB
      simp only [mem_filter, mem_univ, true_and] at hB
      rw [insert_erase hB, ← Finset.mul_prod_erase B (fun i => Function.update u i₀ x i) hB,
        Function.update_self, mul_assoc]
      congr 2
      apply prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (ne_of_mem_erase hi)]

lemma Z_update (hdisj : ∀ A : Finset P, S.Compatible A → ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint (I X) (I Y))
    (i₀ : Fin n) (u : Fin n → ℂ) (x : ℂ) :
    S.Z (zt I ρ (Function.update u i₀ x)) = Z0' S I ρ i₀ u + x * Z1 S I ρ i₀ u := by
  rw [Z_zt_eq S I ρ hdisj, ml_split]
  rfl

lemma Z_of_zero (hdisj : ∀ A : Finset P, S.Compatible A → ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint (I X) (I Y))
    (i₀ : Fin n) (u : Fin n → ℂ) (hu0 : u i₀ = 0) : S.Z (zt I ρ u) = Z0' S I ρ i₀ u := by
  have h := Z_update S I ρ hdisj i₀ u 0
  have hu' : Function.update u i₀ 0 = u := Function.update_eq_self_iff.2 hu0.symm
  rw [zero_mul, add_zero, hu'] at h
  exact h

lemma mono_update (d : Fin n → ℕ) (u : Fin n → ℂ) (i₀ : Fin n) (x : ℂ) :
    mono d (Function.update u i₀ x) = x ^ d i₀ * mono (Function.update d i₀ 0) u := by
  unfold mono
  rw [← Finset.mul_prod_erase univ _ (mem_univ i₀),
    ← Finset.mul_prod_erase univ (fun i => u i ^ Function.update d i₀ 0 i) (mem_univ i₀)]
  simp only [Function.update_self, pow_zero, one_mul]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hi)]

lemma eq_of_small (a b : ℂ) (C x₀ : ℝ) (hx₀ : 0 < x₀) (h : ∀ x : ℝ, 0 < x → x ≤ x₀ → ‖a - b‖ ≤ x * C) :
    a = b := by
  by_contra hne
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hC : 0 ≤ C := by
    have := h x₀ hx₀ le_rfl
    by_contra hC
    push_neg at hC
    have : x₀ * C < 0 := mul_neg_of_pos_of_neg hx₀ hC
    linarith [norm_nonneg (a - b)]
  set x := min x₀ (‖a - b‖ / (2 * (C + 1))) with hx
  have hx0 : 0 < x := lt_min hx₀ (div_pos hpos (by linarith))
  have hk := h x hx0 (min_le_left _ _)
  have hx2 : x ≤ ‖a - b‖ / (2 * (C + 1)) := min_le_right _ _
  have : x * C < ‖a - b‖ := by
    calc x * C ≤ ‖a - b‖ / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right hx2 hC
      _ < ‖a - b‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  linarith

lemma mono_indN (B : Finset (Fin n)) (u : Fin n → ℂ) : mono (indN B) u = ∏ i ∈ B, u i := by
  unfold mono indN
  rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ B)]
  have h1 : ∏ i ∈ univ.filter (fun i => i ∈ B), u i ^ (if i ∈ B then 1 else 0) = ∏ i ∈ B, u i := by
    rw [show univ.filter (fun i => i ∈ B) = B by ext i; simp]
    apply prod_congr rfl
    intro i hi
    rw [if_pos hi, pow_one]
  have h2 : ∏ i ∈ univ.filter (fun i => ¬ i ∈ B), u i ^ (if i ∈ B then 1 else 0) = 1 := by
    apply prod_eq_one
    intro i hi
    rw [mem_filter] at hi
    rw [if_neg hi.2, pow_zero]
  rw [h1, h2, mul_one]

lemma mono_add (d e : Fin n → ℕ) (u : Fin n → ℂ) : mono (d + e) u = mono d u * mono e u := by
  unfold mono
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Pi.add_apply, pow_add]

lemma indN_injective : Function.Injective (indN (n := n)) := by
  intro B C h
  ext i
  have := congrFun h i
  by_cases h1 : i ∈ B <;> by_cases h2 : i ∈ C <;> simp_all [indN]

lemma indN_add_eq_iff (B T : Finset (Fin n)) (e : Fin n → ℕ) :
    indN B + e = indN T ↔ B ⊆ T ∧ e = indN (T \ B) := by
  constructor
  · intro h
    have hi : ∀ i, (if i ∈ B then 1 else 0) + e i = if i ∈ T then 1 else 0 := fun i => by
      have := congrFun h i
      simpa [indN] using this
    refine ⟨fun i hiB => ?_, funext fun i => ?_⟩
    · have := hi i
      rw [if_pos hiB] at this
      by_contra hT
      rw [if_neg hT] at this
      omega
    · have := hi i
      unfold indN
      by_cases hB : i ∈ B <;> by_cases hT : i ∈ T <;> simp_all <;> omega
  · rintro ⟨hBT, rfl⟩
    funext i
    simp only [Pi.add_apply, indN, mem_sdiff]
    by_cases hB : i ∈ B <;> by_cases hT : i ∈ T <;> simp_all
    exact absurd (hBT hB) hT

lemma deg_upd_iff (d : Fin n → ℕ) (i₀ : Fin n) (U : Finset (Fin n)) (hU : i₀ ∉ U) :
    (d i₀ = 1 ∧ Function.update d i₀ 0 = indN U) ↔ d = indN (insert i₀ U) := by
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp [indN, h1]
    · have := congrFun h2 i
      rw [Function.update_of_ne hi] at this
      rw [this]
      simp [indN, hi]
  · rintro rfl
    refine ⟨by simp [indN], funext fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      simp [indN, hU]
    · rw [Function.update_of_ne hi]
      simp [indN, hi]

lemma Z1_update (i₀ : Fin n) (u : Fin n → ℂ) (y : ℂ) : Z1 S I ρ i₀ (Function.update u i₀ y) = Z1 S I ρ i₀ u := by
  unfold Z1
  apply sum_congr rfl
  intro B _
  by_cases h : i₀ ∈ B
  · simp [h]
  · have hp : ∏ i ∈ B, Function.update u i₀ y i = ∏ i ∈ B, u i :=
      prod_congr rfl (fun i hi => Function.update_of_ne (fun h' : i = i₀ => h (h' ▸ hi)) y u)
    simp [h, hp]

lemma Z0'_update (i₀ : Fin n) (u : Fin n → ℂ) (y : ℂ) : Z0' S I ρ i₀ (Function.update u i₀ y) = Z0' S I ρ i₀ u := by
  unfold Z0'
  apply sum_congr rfl
  intro B _
  by_cases h : i₀ ∈ B
  · simp [h]
  · have hp : ∏ i ∈ B, Function.update u i₀ y i = ∏ i ∈ B, u i :=
      prod_congr rfl (fun i hi => Function.update_of_ne (fun h' : i = i₀ => h (h' ▸ hi)) y u)
    simp [h, hp]

lemma L1_update (i₀ : Fin n) (u : Fin n → ℂ) (y : ℂ) : L1 S I ρ i₀ (Function.update u i₀ y) = L1 S I ρ i₀ u := by
  unfold L1
  apply tsum_congr
  intro p
  split_ifs
  · rw [mono_update, Function.update_self, pow_zero, one_mul, Function.update_idem]
  · rfl

variable {S I ρ}

section KPfacts

variable (rh : P → ℂ) (a : P → ℝ) (hKP : S.KP rh a)
  (hdom : ∀ u : Fin n → ℂ, (∀ i, ‖u i‖ ≤ 1) → ∀ X, ‖zt I ρ u X‖ ≤ ‖rh X‖)

include hKP hdom

lemma kp_u (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) : S.KP (zt I ρ u) a := hKP.mono (hdom u hu)

lemma summable_cw : Summable (fun p : (Σ k : ℕ, Fin k → P) => ‖cw S ρ p‖) := by
  have h := (kp_u rh a hKP hdom (fun _ => 1) (fun _ => by simp)).summable_sigma.1
  rw [zt_one] at h
  exact h

lemma clusterSum_eq (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) : S.clusterSum (zt I ρ u) = Lser S I ρ u := by
  rw [(kp_u rh a hKP hdom u hu).summable_sigma.2]
  unfold Lser cw
  apply tsum_congr
  intro p
  rw [prod_zt, mul_assoc]

lemma exp_Lser (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) : Complex.exp (Lser S I ρ u) = S.Z (zt I ρ u) := by
  rw [← clusterSum_eq rh a hKP hdom u hu]
  exact (PolymerGas.PolymerSystem.kotecky_preiss (kp_u rh a hKP hdom u hu)).2.2.1

lemma Z_ne (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) : S.Z (zt I ρ u) ≠ 0 :=
  (PolymerGas.PolymerSystem.kotecky_preiss (kp_u rh a hKP hdom u hu)).1

lemma summable_cw_mono (d : (Σ k : ℕ, Fin k → P) → Fin n → ℕ) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Summable (fun p => cw S ρ p * mono (d p) u) := by
  refine Summable.of_norm_bounded (summable_cw rh a hKP hdom) (fun p => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_mono_le _ _ hu)

lemma Lser_diff (i₀ : Fin n) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (hu0 : u i₀ = 0) (x : ℝ) (hx0 : 0 < x)
    (hx1 : x ≤ 1) :
    ‖Lser S I ρ (Function.update u i₀ (x : ℂ)) - Lser S I ρ u - (x : ℂ) * L1 S I ρ i₀ u‖ ≤
      x ^ 2 * ∑' p, ‖cw S ρ p‖ := by
  have hxn : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  set v := Function.update u i₀ (x : ℂ) with hvdef
  have hv : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    by_cases h : i = i₀
    · subst h; rw [hvdef, Function.update_self]; exact hxn
    · rw [hvdef, Function.update_of_ne h]; exact hu i
  have hu' : Function.update u i₀ 0 = u := Function.update_eq_self_iff.2 hu0.symm
  have hsum_v := summable_cw_mono rh a hKP hdom (fun p => deg I p.2) v hv
  have hsum_u := summable_cw_mono rh a hKP hdom (fun p => deg I p.2) u hu
  have hsum_1 : Summable (fun p : (Σ k : ℕ, Fin k → P) =>
      if deg I p.2 i₀ = 1 then cw S ρ p * mono (Function.update (deg I p.2) i₀ 0) u else 0) := by
    refine Summable.of_norm_bounded (summable_cw rh a hKP hdom) (fun p => ?_)
    split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_mono_le _ _ hu)
    · simp
  have hb : ∀ p : (Σ k : ℕ, Fin k → P), ‖cw S ρ p * mono (deg I p.2) v - cw S ρ p * mono (deg I p.2) u -
      (x : ℂ) * (if deg I p.2 i₀ = 1 then cw S ρ p * mono (Function.update (deg I p.2) i₀ 0) u else 0)‖ ≤
        x ^ 2 * ‖cw S ρ p‖ := by
    intro p
    set d := deg I p.2 with hd
    have e1 : mono d v = (x : ℂ) ^ d i₀ * mono (Function.update d i₀ 0) u := mono_update d u i₀ _
    have e2 : mono d u = (0 : ℂ) ^ d i₀ * mono (Function.update d i₀ 0) u := by
      conv_lhs => rw [← hu']
      exact mono_update d u i₀ 0
    rw [e1, e2]
    obtain hD | hD | hD : d i₀ = 0 ∨ d i₀ = 1 ∨ 2 ≤ d i₀ := by omega
    · rw [hD, if_neg (by omega)]
      simp only [pow_zero, one_mul, sub_self, mul_zero, sub_zero, norm_zero]
      positivity
    · rw [hD, if_pos rfl]
      simp only [pow_one, zero_mul, mul_zero, sub_zero]
      rw [show cw S ρ p * ((x : ℂ) * mono (Function.update d i₀ 0) u) -
          (x : ℂ) * (cw S ρ p * mono (Function.update d i₀ 0) u) = 0 by ring, norm_zero]
      positivity
    · rw [if_neg (by omega), zero_pow (by omega : d i₀ ≠ 0)]
      simp only [zero_mul, mul_zero, sub_zero]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      have hm : ‖mono (Function.update d i₀ 0) u‖ ≤ 1 := norm_mono_le _ _ hu
      have hxD : x ^ d i₀ ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 hD
      have hxD0 : 0 ≤ x ^ d i₀ := pow_nonneg hx0.le _
      calc ‖cw S ρ p‖ * (x ^ d i₀ * ‖mono (Function.update d i₀ 0) u‖)
          ≤ ‖cw S ρ p‖ * (x ^ 2 * 1) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact mul_le_mul hxD hm (norm_nonneg _) (by positivity)
        _ = x ^ 2 * ‖cw S ρ p‖ := by ring
  unfold Lser L1
  rw [← Summable.tsum_sub hsum_v hsum_u, ← hsum_1.tsum_mul_left,
    ← Summable.tsum_sub (hsum_v.sub hsum_u) (hsum_1.mul_left _)]
  have hsb : Summable (fun p : (Σ k : ℕ, Fin k → P) => x ^ 2 * ‖cw S ρ p‖) := (summable_cw rh a hKP hdom).mul_left _
  calc ‖∑' p, (cw S ρ p * mono (deg I p.2) v - cw S ρ p * mono (deg I p.2) u -
        (x : ℂ) * (if deg I p.2 i₀ = 1 then cw S ρ p * mono (Function.update (deg I p.2) i₀ 0) u else 0))‖
      ≤ ∑' p, ‖cw S ρ p * mono (deg I p.2) v - cw S ρ p * mono (deg I p.2) u -
        (x : ℂ) * (if deg I p.2 i₀ = 1 then cw S ρ p * mono (Function.update (deg I p.2) i₀ 0) u else 0)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsb)
    _ ≤ ∑' p, x ^ 2 * ‖cw S ρ p‖ :=
        Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsb) hsb
    _ = x ^ 2 * ∑' p, ‖cw S ρ p‖ := Summable.tsum_mul_left _ (summable_cw rh a hKP hdom)

lemma norm_L1_le (i₀ : Fin n) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖L1 S I ρ i₀ u‖ ≤ ∑' p, ‖cw S ρ p‖ := by
  have hb : ∀ p : (Σ k : ℕ, Fin k → P),
      ‖if deg I p.2 i₀ = 1 then cw S ρ p * mono (Function.update (deg I p.2) i₀ 0) u else 0‖ ≤ ‖cw S ρ p‖ := by
    intro p
    split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_mono_le _ _ hu)
    · simp
  unfold L1
  calc _ ≤ _ := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (summable_cw rh a hKP hdom))
    _ ≤ _ := Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (summable_cw rh a hKP hdom))
        (summable_cw rh a hKP hdom)

theorem first_order (hdisj : ∀ A : Finset P, S.Compatible A → ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint (I X) (I Y))
    (i₀ : Fin n) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (hu0 : u i₀ = 0) :
    Z1 S I ρ i₀ u = Z0' S I ρ i₀ u * L1 S I ρ i₀ u := by
  set M := ∑' p, ‖cw S ρ p‖ with hM
  have hM0 : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  have hL1 := norm_L1_le rh a hKP hdom i₀ u hu
  set Z0 := Z0' S I ρ i₀ u with hZ0
  set Z1v := Z1 S I ρ i₀ u with hZ1v
  set L := L1 S I ρ i₀ u with hL
  apply eq_of_small _ _ (‖Z0‖ * (4 * M ^ 2 + M)) (min 1 (1 / (2 * M + 2))) (lt_min one_pos (by positivity))
  intro x hx0 hx
  have hx1 : x ≤ 1 := hx.trans (min_le_left _ _)
  have hx2 : x * (2 * M + 2) ≤ 1 := by
    have h3 : x ≤ 1 / (2 * M + 2) := hx.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  set v := Function.update u i₀ (x : ℂ) with hvdef
  have hv : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    by_cases h : i = i₀
    · subst h; rw [hvdef, Function.update_self, hxn]; exact hx1
    · rw [hvdef, Function.update_of_ne h]; exact hu i
  have hZv : S.Z (zt I ρ v) = Z0 + x * Z1v := Z_update S I ρ hdisj i₀ u _
  have hZu : S.Z (zt I ρ u) = Z0 := Z_of_zero S I ρ hdisj i₀ u hu0
  have hEv := exp_Lser rh a hKP hdom v hv
  have hEu := exp_Lser rh a hKP hdom u hu
  set y := Lser S I ρ v - Lser S I ρ u with hy
  have hey : Complex.exp y * Z0 = Z0 + x * Z1v := by
    have h0 : Complex.exp y * Complex.exp (Lser S I ρ u) = Complex.exp (Lser S I ρ v) := by
      rw [← Complex.exp_add, hy, sub_add_cancel]
    rw [hEu, hZu, hEv, hZv] at h0
    exact h0
  have hdiff : ‖y - x * L‖ ≤ x ^ 2 * M := Lser_diff rh a hKP hdom i₀ u hu hu0 x hx0 hx1
  have hyle : ‖y‖ ≤ x * (2 * M) := by
    have h1 : ‖y‖ ≤ ‖y - x * L‖ + ‖(x : ℂ) * L‖ := by
      calc ‖y‖ = ‖(y - x * L) + x * L‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_mul, hxn] at h1
    have h2 : x ^ 2 * M ≤ x * M := by
      have : x ^ 2 ≤ x := by nlinarith
      exact mul_le_mul_of_nonneg_right this hM0
    nlinarith
  have hy1 : ‖y‖ ≤ 1 := by nlinarith
  have hexp := Complex.norm_exp_sub_one_sub_id_le hy1
  have key : (x : ℂ) * (Z1v - Z0 * L) = Z0 * (Complex.exp y - 1 - y) + Z0 * (y - x * L) := by
    linear_combination (-1 : ℂ) * hey
  have hkey : x * ‖Z1v - Z0 * L‖ ≤ ‖Z0‖ * (x ^ 2 * (4 * M ^ 2 + M)) := by
    have h1 : ‖(x : ℂ) * (Z1v - Z0 * L)‖ ≤ ‖Z0‖ * ‖Complex.exp y - 1 - y‖ + ‖Z0‖ * ‖y - x * L‖ := by
      rw [key]
      calc _ ≤ ‖Z0 * (Complex.exp y - 1 - y)‖ + ‖Z0 * (y - x * L)‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul]
    rw [norm_mul, hxn] at h1
    have h2 : ‖Complex.exp y - 1 - y‖ ≤ (x * (2 * M)) ^ 2 :=
      hexp.trans (pow_le_pow_left₀ (norm_nonneg _) hyle 2)
    have hZ0n := norm_nonneg Z0
    calc x * ‖Z1v - Z0 * L‖ ≤ ‖Z0‖ * ‖Complex.exp y - 1 - y‖ + ‖Z0‖ * ‖y - x * L‖ := h1
      _ ≤ ‖Z0‖ * (x * (2 * M)) ^ 2 + ‖Z0‖ * (x ^ 2 * M) := by gcongr
      _ = ‖Z0‖ * (x ^ 2 * (4 * M ^ 2 + M)) := by ring
  have : ‖Z1v - Z0 * L‖ ≤ x * (‖Z0‖ * (4 * M ^ 2 + M)) := by
    have hx' : 0 < x := hx0
    have h3 : x * ‖Z1v - Z0 * L‖ ≤ x * (x * (‖Z0‖ * (4 * M ^ 2 + M))) := by
      calc x * ‖Z1v - Z0 * L‖ ≤ ‖Z0‖ * (x ^ 2 * (4 * M ^ 2 + M)) := hkey
        _ = x * (x * (‖Z0‖ * (4 * M ^ 2 + M))) := by ring
    exact le_of_mul_le_mul_left h3 hx'
  exact this

theorem recursion (hdisj : ∀ A : Finset P, S.Compatible A → ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint (I X) (I Y))
    (i₀ : Fin n) (S' : Finset (Fin n)) (hS' : i₀ ∉ S') :
    zB S I ρ (insert i₀ S') = ∑ B ∈ S'.powerset, zB S I ρ B * cl S I ρ (insert i₀ (S' \ B)) := by
  obtain ⟨f, hf⟩ : ∃ f : Finset (Fin n) → ℂ, f = fun B => if i₀ ∉ B then zB S I ρ B else 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Σ k : ℕ, Fin k → P) → ℂ, g = fun p => if deg I p.2 i₀ = 1 then cw S ρ p else 0 :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : (Σ k : ℕ, Fin k → P) → Fin n → ℕ, e = fun p => Function.update (deg I p.2) i₀ 0 :=
    ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : Finset (Fin n) → ℂ, w₁ = fun B => if i₀ ∉ B then zB S I ρ (insert i₀ B) else 0 :=
    ⟨_, rfl⟩
  have hsg : Summable (fun p => ‖g p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by simp only [hg]; split_ifs <;> simp)
      (summable_cw rh a hKP hdom)
  have hsf : Summable (fun B => ‖f B‖) := (hasSum_fintype _).summable
  have hsw₁ : Summable (fun B => ‖w₁ B‖) := (hasSum_fintype _).summable
  have hsw₂ : Summable (fun x : Finset (Fin n) × (Σ k : ℕ, Fin k → P) => ‖f x.1 * g x.2‖) :=
    Summable.mul_norm hsf hsg
  have hser : ∀ u : Fin n → ℂ, (∀ i, ‖u i‖ ≤ 1) →
      ∑' B, w₁ B * mono (indN B) u =
        ∑' x : Finset (Fin n) × (Σ k : ℕ, Fin k → P), f x.1 * g x.2 * mono (indN x.1 + e x.2) u := by
    intro u hu
    set u' := Function.update u i₀ 0 with hu'def
    have hu' : ∀ i, ‖u' i‖ ≤ 1 := by
      intro i
      by_cases h : i = i₀
      · subst h; rw [hu'def, Function.update_self]; simp
      · rw [hu'def, Function.update_of_ne h]; exact hu i
    have hfo := first_order rh a hKP hdom hdisj i₀ u' hu' (by rw [hu'def, Function.update_self])
    rw [hu'def, Z1_update, Z0'_update, L1_update] at hfo
    have hL : ∑' B, w₁ B * mono (indN B) u = Z1 S I ρ i₀ u := by
      rw [tsum_fintype]
      unfold Z1
      apply sum_congr rfl
      intro B _
      rw [mono_indN]
      simp only [hw₁]
      split_ifs <;> ring
    have hF : Summable (fun B => ‖f B * mono (indN B) u‖) := (hasSum_fintype _).summable
    have hG : Summable (fun p => ‖g p * mono (e p) u‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun p => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_mono_le _ _ hu)) hsg
    have h2 : ∑' B, f B * mono (indN B) u = Z0' S I ρ i₀ u := by
      rw [tsum_fintype]
      unfold Z0'
      apply sum_congr rfl
      intro B _
      rw [mono_indN]
      simp only [hf]
      split_ifs <;> ring
    have h3 : ∑' p, g p * mono (e p) u = L1 S I ρ i₀ u := by
      unfold L1
      apply tsum_congr
      intro p
      simp only [hg, he]
      split_ifs <;> ring
    have hR : ∑' x : Finset (Fin n) × (Σ k : ℕ, Fin k → P), f x.1 * g x.2 * mono (indN x.1 + e x.2) u =
        Z0' S I ρ i₀ u * L1 S I ρ i₀ u := by
      rw [← h2, ← h3, tsum_mul_tsum_of_summable_norm hF hG]
      apply tsum_congr
      intro x
      rw [mono_add]
      ring
    rw [hL, hR, hfo]
  have hc : coef w₁ (fun B : Finset (Fin n) => indN B) S' =
      coef (fun x : Finset (Fin n) × (Σ k : ℕ, Fin k → P) => f x.1 * g x.2) (fun x => indN x.1 + e x.2) S' :=
    @coef_eq_of_series_eq n (Finset (Fin n)) (Finset (Fin n) × (Σ k : ℕ, Fin k → P)) w₁ (fun B => indN B)
      (fun x => f x.1 * g x.2) (fun x => indN x.1 + e x.2) hsw₁ hsw₂ hser S'
  have hcL : coef w₁ (fun B => indN B) S' = zB S I ρ (insert i₀ S') := by
    unfold coef
    rw [tsum_eq_single S']
    · simp only [hw₁, if_pos hS']
      simp
    · intro B hB
      rw [if_neg (fun h => hB (indN_injective h))]
  have hcR : coef (fun x : Finset (Fin n) × (Σ k : ℕ, Fin k → P) => f x.1 * g x.2) (fun x => indN x.1 + e x.2) S' =
      ∑ B ∈ S'.powerset, zB S I ρ B * cl S I ρ (insert i₀ (S' \ B)) := by
    unfold coef
    have hsum : Summable (fun x : Finset (Fin n) × (Σ k : ℕ, Fin k → P) =>
        if indN x.1 + e x.2 = indN S' then f x.1 * g x.2 else 0) :=
      Summable.of_norm_bounded hsw₂ (fun x => by
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _)
    rw [Summable.tsum_prod hsum, tsum_fintype]
    rw [← Finset.sum_subset (subset_univ S'.powerset)]
    · apply sum_congr rfl
      intro B hB
      rw [mem_powerset] at hB
      have hi₀B : i₀ ∉ B := fun h => hS' (hB h)
      have hU : i₀ ∉ S' \ B := fun h => hS' (mem_sdiff.1 h).1
      unfold cl
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      simp only [hf, hg, he, if_pos hi₀B]
      by_cases hc1 : indN B + Function.update (deg I p.2) i₀ 0 = indN S'
      · rw [if_pos hc1]
        have h1 : Function.update (deg I p.2) i₀ 0 = indN (S' \ B) := ((indN_add_eq_iff _ _ _).1 hc1).2
        by_cases h2 : deg I p.2 i₀ = 1
        · have h3 : deg I p.2 = indN (insert i₀ (S' \ B)) := (deg_upd_iff _ i₀ _ hU).1 ⟨h2, h1⟩
          rw [if_pos h2, if_pos h3]
        · have h3 : deg I p.2 ≠ indN (insert i₀ (S' \ B)) := fun h => h2 ((deg_upd_iff _ i₀ _ hU).2 h).1
          rw [if_neg h2, if_neg h3]
      · rw [if_neg hc1]
        have h3 : deg I p.2 ≠ indN (insert i₀ (S' \ B)) := by
          intro h
          apply hc1
          rw [indN_add_eq_iff]
          exact ⟨hB, ((deg_upd_iff _ i₀ _ hU).2 h).2⟩
        rw [if_neg h3, mul_zero]
    · intro B _ hB
      rw [mem_powerset] at hB
      have : ∀ p : (Σ k : ℕ, Fin k → P), ¬ (indN B + e p = indN S') :=
        fun p h => hB ((indN_add_eq_iff _ _ _).1 h).1
      simp [this]
  rw [hcL, hcR] at hc
  exact hc

theorem cl_eq_cumOf (hdisj : ∀ A : Finset P, S.Compatible A → ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint (I X) (I Y))
    (hZ0 : zB S I ρ ∅ ≠ 0) :
    ∀ D : Finset (Fin n), D.Nonempty → cl S I ρ D = PolymerGas.cumOf (fun B => zB S I ρ B / zB S I ρ ∅) D := by
  set m : Finset (Fin n) → ℂ := fun B => zB S I ρ B / zB S I ρ ∅ with hm
  have hm0 : m ∅ = 1 := by simp only [hm]; exact div_self hZ0
  intro D
  induction D using Finset.strongInduction with
  | H D ih =>
    intro hD
    obtain ⟨i₀, hi₀⟩ := hD
    have hS' : i₀ ∉ D.erase i₀ := Finset.notMem_erase i₀ D
    have hDS : insert i₀ (D.erase i₀) = D := insert_erase hi₀
    have hrec := recursion rh a hKP hdom hdisj i₀ (D.erase i₀) hS'
    rw [hDS] at hrec
    have hrec' : m D = ∑ B ∈ (D.erase i₀).powerset, m B * cl S I ρ (insert i₀ ((D.erase i₀) \ B)) := by
      simp only [hm]
      rw [hrec, sum_div]
      apply sum_congr rfl
      intro B _
      ring
    set Fl := D.powerset.filter (fun J => i₀ ∈ J) with hFl
    have hset1 : ∀ B ∈ (D.erase i₀).powerset, D \ insert i₀ ((D.erase i₀) \ B) = B := by
      intro B hB
      rw [mem_powerset] at hB
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨hxD, hx⟩
        by_contra hxB
        apply hx
        right
        refine ⟨⟨?_, hxD⟩, hxB⟩
        rintro rfl
        apply hx
        left
        rfl
      · intro hxB
        have hxe := hB hxB
        rw [mem_erase] at hxe
        refine ⟨hxe.2, ?_⟩
        rintro (h | ⟨_, h⟩)
        · exact hxe.1 h
        · exact h hxB
    have hset2 : ∀ J ∈ Fl, insert i₀ ((D.erase i₀) \ (D \ J)) = J := by
      intro J hJ
      simp only [hFl, mem_filter, mem_powerset] at hJ
      ext x
      simp only [mem_insert, mem_sdiff, mem_erase]
      constructor
      · rintro (rfl | ⟨⟨_, hxD⟩, hx⟩)
        · exact hJ.2
        · by_contra hxJ
          exact hx ⟨hxD, hxJ⟩
      · intro hxJ
        by_cases hx : x = i₀
        · left; exact hx
        · right
          exact ⟨⟨hx, hJ.1 hxJ⟩, fun h => h.2 hxJ⟩
    have hre : ∑ B ∈ (D.erase i₀).powerset, m B * cl S I ρ (insert i₀ ((D.erase i₀) \ B)) =
        ∑ J ∈ Fl, cl S I ρ J * m (D \ J) := by
      apply Finset.sum_nbij' (fun B => insert i₀ ((D.erase i₀) \ B)) (fun J => D \ J)
      · intro B hB
        simp only [hFl, mem_filter, mem_powerset, mem_insert_self, and_true]
        intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact hi₀
        · exact mem_of_mem_erase (mem_sdiff.1 hx).1
      · intro J hJ
        simp only [hFl, mem_filter, mem_powerset] at hJ
        rw [mem_powerset]
        intro x hx
        rw [mem_sdiff] at hx
        exact mem_erase.2 ⟨fun h => hx.2 (h ▸ hJ.2), hx.1⟩
      · intro B hB
        exact hset1 B hB
      · intro J hJ
        exact hset2 J hJ
      · intro B hB
        rw [hset1 B hB, mul_comm]
    have hcr : ∑ J ∈ Fl, PolymerGas.cumOf m J * m (D \ J) = m D := by
      rw [hFl]
      convert PolymerGas.cumOf_recursion m hm0 D i₀ hi₀ using 4 <;> (try (ext; simp))
    have hDmem : D ∈ Fl := by simp [hFl, hi₀]
    have hsplit : ∀ F : Finset (Fin n) → ℂ, ∑ J ∈ Fl, F J * m (D \ J) = F D + ∑ J ∈ Fl.erase D, F J * m (D \ J) := by
      intro F
      rw [← Finset.add_sum_erase _ _ hDmem, Finset.sdiff_self, hm0, mul_one]
    have hIH : ∑ J ∈ Fl.erase D, cl S I ρ J * m (D \ J) = ∑ J ∈ Fl.erase D, PolymerGas.cumOf m J * m (D \ J) := by
      apply sum_congr rfl
      intro J hJ
      rw [mem_erase] at hJ
      simp only [hFl, mem_filter, mem_powerset] at hJ
      rw [ih J (lt_of_le_of_ne hJ.2.1 hJ.1) ⟨i₀, hJ.2.2⟩]
    have h1 : cl S I ρ D + ∑ J ∈ Fl.erase D, cl S I ρ J * m (D \ J) = m D :=
      ((hsplit (cl S I ρ)).symm.trans hre.symm).trans hrec'.symm
    have h2 : PolymerGas.cumOf m D + ∑ J ∈ Fl.erase D, PolymerGas.cumOf m J * m (D \ J) = m D :=
      (hsplit (PolymerGas.cumOf m)).symm.trans hcr
    rw [hIH] at h1
    linear_combination h1 - h2

theorem core (hdisj : ∀ A : Finset P, S.Compatible A → ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint (I X) (I Y)) :
    zB S I ρ ∅ ≠ 0 ∧ Summable (fun p : (Σ k : ℕ, Fin k → P) => ‖cw S ρ p‖) ∧
      ∀ D : Finset (Fin n), D.Nonempty →
        cl S I ρ D = PolymerGas.cumOf (fun B => zB S I ρ B / zB S I ρ ∅) D := by
  have hZ0 : zB S I ρ ∅ ≠ 0 := by
    have h := Z_ne rh a hKP hdom (fun _ => 0) (fun _ => by simp)
    rw [Z_zt_eq S I ρ hdisj] at h
    rwa [Finset.sum_eq_single (∅ : Finset (Fin n)) (fun B _ hB => by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hB
        rw [prod_eq_zero hi rfl, zero_mul]) (fun h0 => absurd (mem_univ _) h0), prod_empty, one_mul] at h
  exact ⟨hZ0, summable_cw rh a hKP hdom, cl_eq_cumOf rh a hKP hdom hdisj hZ0⟩

end KPfacts

end Core

end RecB.GenPK111.G4E

end
