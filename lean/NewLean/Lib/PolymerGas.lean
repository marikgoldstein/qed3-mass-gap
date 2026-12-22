import ShipBase.B3
import NewLean.Lib.PolymerGasCluster
import NewLean.Lib.PolymerGasDob
import NewLean.Lib.PolymerGasLog

open Finset SimpleGraph

namespace PolymerGas

namespace PolymerSystem

open scoped Classical

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

noncomputable section

variable {P : Type*} [Fintype P] (S : PolymerSystem P)

def KP (z : P → ℂ) (a : P → ℝ) : Prop :=
  (∀ X, 0 ≤ a X) ∧ ∀ X, ∑ Y ∈ univ.filter (fun Y => S.inc X Y), ‖z Y‖ * Real.exp (a Y) ≤ a X

def absTerm (ρ : P → ℝ) (n : ℕ) : ℝ :=
  ∑ X : Fin n → P, |S.ursell X| * ∏ i, ρ (X i)

variable {S}

lemma KP.dobrushin_cond {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) (X : P) :
    ‖z X‖ * ∏ Y ∈ univ.filter (fun Y => S.inc X Y), (1 + ‖z Y‖ * Real.exp (a Y)) ≤
      ‖z X‖ * Real.exp (a X) := by
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ∏ Y ∈ univ.filter (fun Y => S.inc X Y), (1 + ‖z Y‖ * Real.exp (a Y))
      ≤ ∏ Y ∈ univ.filter (fun Y => S.inc X Y), Real.exp (‖z Y‖ * Real.exp (a Y)) := by
        apply prod_le_prod₀ (fun Y _ => by positivity) (fun Y _ => ?_)
        have := Real.add_one_le_exp (‖z Y‖ * Real.exp (a Y))
        linarith
    _ = Real.exp (∑ Y ∈ univ.filter (fun Y => S.inc X Y), ‖z Y‖ * Real.exp (a Y)) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (a X) := Real.exp_le_exp.2 (h.2 X)

lemma KP.dob {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) (Λ : Finset P) :
    0 < S.Zon Λ (fun X => -‖z X‖) ∧
    (∀ A ⊆ Λ, S.Zon A (fun X => -‖z X‖) ≤
      S.Zon Λ (fun X => -‖z X‖) * ∏ Y ∈ Λ \ A, (1 + ‖z Y‖ * Real.exp (a Y))) ∧
    (∀ w : P → ℂ, (∀ X, ‖w X‖ ≤ ‖z X‖) → ∀ A ⊆ Λ,
      ‖S.Zon A w‖ * S.Zon Λ (fun X => -‖z X‖) ≤ S.Zon A (fun X => -‖z X‖) * ‖S.Zon Λ w‖) :=
  S.dobrushin (fun X => ‖z X‖) (fun X => ‖z X‖ * Real.exp (a X)) (fun _ => norm_nonneg _)
    (fun _ => by positivity) h.dobrushin_cond Λ

theorem KP.Zon_lower {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) (Λ : Finset P) {w : P → ℂ}
    (hw : ∀ X, ‖w X‖ ≤ ‖z X‖) :
    0 < S.Zon Λ (fun X => -‖z X‖) ∧ S.Zon Λ (fun X => -‖z X‖) ≤ ‖S.Zon Λ w‖ :=
  S.norm_Zon_ge (fun X => ‖z X‖) (fun X => ‖z X‖ * Real.exp (a X)) (fun _ => norm_nonneg _)
    (fun _ => by positivity) h.dobrushin_cond Λ w hw

theorem KP.Z_ne_zero {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) {w : P → ℂ}
    (hw : ∀ X, ‖w X‖ ≤ ‖z X‖) : S.Z w ≠ 0 := by
  rw [Z_eq_Zon]
  intro h0
  have := h.Zon_lower univ hw
  rw [h0, norm_zero] at this
  linarith [this.1, this.2]

lemma KP.mono {z z' : P → ℂ} {a : P → ℝ} (h : S.KP z a) (hz : ∀ X, ‖z' X‖ ≤ ‖z X‖) :
    S.KP z' a := by
  refine ⟨h.1, fun X => le_trans ?_ (h.2 X)⟩
  apply sum_le_sum
  intro Y _
  exact mul_le_mul_of_nonneg_right (hz Y) (Real.exp_pos _).le

theorem cluster_expansion_of_ne_zero (z : P → ℂ)
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → S.Z (fun X => t * z X) ≠ 0) :
    Summable (fun n => ‖S.clusterTerm z n‖) ∧ Complex.exp (S.clusterSum z) = S.Z z := by
  have := log_poly_of_recursion (S.Zpoly z) (S.clusterTerm z) (coeff_Zpoly_zero z)
    (fun t ht => by rw [eval_Zpoly]; exact h t ht) (clusterTerm_zero z)
    (fun N hN => mayer_recursion z N hN)
  refine ⟨this.1, ?_⟩
  rw [clusterSum, this.2, eval_Zpoly]
  simp

lemma abs_ursell {n : ℕ} (X : Fin n → P) : |S.ursell X| = (-1) ^ (n - 1) * S.ursell X := by
  unfold ursell
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [abs_div, abs_of_pos hf, ← Int.cast_abs, abs_connSum, Fintype.card_fin]
  push_cast
  ring

lemma norm_term (z : P → ℂ) {n : ℕ} (X : Fin n → P) :
    ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖ = |S.ursell X| * ∏ i, ‖z (X i)‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]

lemma absTerm_nonneg (ρ : P → ℝ) (hρ : ∀ X, 0 ≤ ρ X) (n : ℕ) : 0 ≤ S.absTerm ρ n :=
  sum_nonneg (fun X _ => mul_nonneg (abs_nonneg _) (prod_nonneg (fun i _ => hρ _)))

lemma absTerm_eq (ρ : P → ℝ) (n : ℕ) :
    (S.absTerm ρ n : ℂ) = - S.clusterTerm (fun X => -(ρ X : ℂ)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [clusterTerm_zero]
    unfold absTerm ursell
    simp [connSum_of_isEmpty]
  unfold absTerm clusterTerm
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro X _
  rw [abs_ursell]
  have : ∏ i, (-(ρ (X i) : ℂ)) = (-1) ^ n * ∏ i, (ρ (X i) : ℂ) := by
    rw [prod_neg, card_univ, Fintype.card_fin]
  rw [this]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  push_cast
  simp only [pow_succ]
  ring

theorem KP.absTerm_summable {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) (ρ : P → ℝ)
    (hρ0 : ∀ X, 0 ≤ ρ X) (hρ : ∀ X, ρ X ≤ ‖z X‖) :
    Summable (S.absTerm ρ) ∧
      Real.exp (-∑' n, S.absTerm ρ n) = S.Zon univ (fun X => -ρ X) := by
  set w : P → ℂ := fun X => -(ρ X : ℂ) with hw
  have hne : ∀ t : ℂ, ‖t‖ ≤ 1 → S.Z (fun X => t * w X) ≠ 0 := by
    intro t ht
    apply h.Z_ne_zero
    intro X
    rw [hw, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ0 X)]
    calc ‖t‖ * ρ X ≤ 1 * ρ X := mul_le_mul_of_nonneg_right ht (hρ0 X)
      _ = ρ X := one_mul _
      _ ≤ ‖z X‖ := hρ X
  obtain ⟨hs, hexp⟩ := cluster_expansion_of_ne_zero w hne
  have hnorm : ∀ n, ‖S.clusterTerm w n‖ = S.absTerm ρ n := by
    intro n
    have := S.absTerm_eq ρ n
    rw [← hw] at this
    rw [show S.clusterTerm w n = -(S.absTerm ρ n : ℂ) by rw [this, neg_neg], norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (absTerm_nonneg ρ hρ0 n)]
  have hsum : Summable (S.absTerm ρ) := by
    simpa [hnorm] using hs
  refine ⟨hsum, ?_⟩
  have hZ : S.Z w = ((S.Zon univ (fun X => -ρ X) : ℝ) : ℂ) := by
    rw [Z_eq_Zon]
    have := Zon_map (S := S) Complex.ofRealHom (fun X => -ρ X) univ
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_neg] at this
    rw [this]
  have hcs : S.clusterSum w = -((∑' n, S.absTerm ρ n : ℝ) : ℂ) := by
    rw [clusterSum, Complex.ofReal_tsum, ← tsum_neg]
    apply tsum_congr
    intro n
    rw [S.absTerm_eq ρ n, ← hw, neg_neg]
  rw [hcs, hZ, ← Complex.ofReal_neg, ← Complex.ofReal_exp] at hexp
  exact_mod_cast hexp

lemma prod_one_add_le_exp_sum (s : Finset P) (f : P → ℝ) (hf : ∀ X, 0 ≤ f X) :
    ∏ X ∈ s, (1 + f X) ≤ Real.exp (∑ X ∈ s, f X) := by
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun X _ => by linarith [hf X]) (fun X _ => ?_)
  have := Real.add_one_le_exp (f X)
  linarith

lemma absTerm_sub_pinned (z : P → ℂ) (X0 : P) (n : ℕ) :
    S.absTerm (fun Y => ‖z Y‖) n -
      S.absTerm (fun Y => if Y ∈ S.compatPart univ X0 then ‖z Y‖ else 0) n =
    ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, S.inc X0 (X i)),
      ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖ := by
  unfold absTerm
  rw [← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro X _
  rw [norm_term]
  by_cases hX : ∃ i, S.inc X0 (X i)
  · rw [if_pos hX]
    obtain ⟨i, hi⟩ := hX
    have : ∏ j, (if X j ∈ S.compatPart univ X0 then ‖z (X j)‖ else 0) = 0 := by
      apply prod_eq_zero (mem_univ i)
      rw [if_neg]
      simp [compatPart, hi]
    rw [this, mul_zero, sub_zero]
  · rw [if_neg hX]
    simp only [not_exists] at hX
    have : ∏ j, (if X j ∈ S.compatPart univ X0 then ‖z (X j)‖ else 0) = ∏ j, ‖z (X j)‖ := by
      apply prod_congr rfl
      intro j _
      rw [if_pos]
      simp [compatPart, hX j]
    rw [this, sub_self]

theorem kotecky_preiss {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) :
    S.Z z ≠ 0 ∧
    Summable (fun n => ∑ X : Fin n → P, ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖) ∧
    Complex.exp (S.clusterSum z) = S.Z z ∧
    (∑' n, ∑ X : Fin n → P, ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖) ≤
      ∑ X, ‖z X‖ * Real.exp (a X) ∧
    ∀ X0 : P,
      Summable (fun n => ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, S.inc X0 (X i)),
        ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖) ∧
      (∑' n, ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, S.inc X0 (X i)),
        ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖) ≤ a X0 := by
  set ρ : P → ℝ := fun Y => ‖z Y‖ with hρdef
  have habs : ∀ n, ∑ X : Fin n → P, ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖ = S.absTerm ρ n := by
    intro n
    unfold absTerm
    exact sum_congr rfl (fun X _ => norm_term z X)
  obtain ⟨hs, hexp⟩ := h.absTerm_summable ρ (fun _ => norm_nonneg _) (fun _ => le_rfl)
  obtain ⟨hpos, hratio, -⟩ := h.dob univ
  set μ : P → ℝ := fun Y => ‖z Y‖ * Real.exp (a Y) with hμdef
  have hμ0 : ∀ Y, 0 ≤ μ Y := fun Y => by positivity

  refine ⟨h.Z_ne_zero (fun _ => le_rfl), ?_, ?_, ?_, ?_⟩
  · convert hs using 1
    exact funext habs
  · refine (cluster_expansion_of_ne_zero z (fun t ht => h.Z_ne_zero (fun X => ?_))).2
    rw [norm_mul]
    calc ‖t‖ * ‖z X‖ ≤ 1 * ‖z X‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = ‖z X‖ := one_mul _

  · simp_rw [habs]
    have h1 := hratio ∅ (empty_subset _)
    rw [Zon_empty, sdiff_empty] at h1
    have h2 := prod_one_add_le_exp_sum univ μ hμ0
    have h3 : Real.exp (∑' n, S.absTerm ρ n) ≤ Real.exp (∑ X, μ X) := by
      have e1 : Real.exp (∑' n, S.absTerm ρ n) * S.Zon univ (fun X => -‖z X‖) = 1 := by
        rw [← hexp, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have : Real.exp (∑' n, S.absTerm ρ n) ≤ ∏ Y ∈ univ, (1 + μ Y) := by
        calc Real.exp (∑' n, S.absTerm ρ n) = Real.exp (∑' n, S.absTerm ρ n) * 1 := (mul_one _).symm
          _ ≤ Real.exp (∑' n, S.absTerm ρ n) *
              (S.Zon univ (fun X => -‖z X‖) * ∏ Y ∈ univ, (1 + μ Y)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = ∏ Y ∈ univ, (1 + μ Y) := by rw [← mul_assoc, e1, one_mul]
      exact this.trans h2
    exact Real.exp_le_exp.1 h3

  · intro X0
    set M := S.compatPart univ X0 with hM
    set ρ' : P → ℝ := fun Y => if Y ∈ M then ‖z Y‖ else 0 with hρ'
    have hρ'0 : ∀ Y, 0 ≤ ρ' Y := fun Y => by simp only [hρ']; split_ifs <;> simp
    have hρ'le : ∀ Y, ρ' Y ≤ ‖z Y‖ := fun Y => by simp only [hρ']; split_ifs <;> simp
    obtain ⟨hs', hexp'⟩ := h.absTerm_summable ρ' hρ'0 hρ'le
    have hterm : ∀ n, ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, S.inc X0 (X i)),
        ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖ = S.absTerm ρ n - S.absTerm ρ' n := by
      intro n
      rw [absTerm_sub_pinned]
    simp_rw [hterm]
    refine ⟨hs.sub hs', ?_⟩
    rw [hs.tsum_sub hs']

    have hZM : S.Zon univ (fun X => -ρ' X) = S.Zon M (fun X => -‖z X‖) := by
      have := Zon_restrict (S := S) (fun X => -‖z X‖) M univ
      rw [univ_inter] at this
      rw [← this]
      apply Zon_congr
      intro X _
      simp only [hρ']
      split_ifs <;> simp
    rw [hZM] at hexp'
    have h1 := hratio M (subset_univ _)
    have hsd : univ \ M = univ.filter (fun Y => S.inc X0 Y) := by
      ext Y; simp [hM, compatPart]
    rw [hsd] at h1
    have h2 := prod_one_add_le_exp_sum (univ.filter (fun Y => S.inc X0 Y)) μ hμ0
    have hKP := h.2 X0

    have hTT : Real.exp (∑' n, S.absTerm ρ n - ∑' n, S.absTerm ρ' n) ≤
        Real.exp (∑ Y ∈ univ.filter (fun Y => S.inc X0 Y), μ Y) := by
      have e1 : Real.exp (∑' n, S.absTerm ρ n) * S.Zon univ (fun X => -‖z X‖) = 1 := by
        rw [← hexp, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [sub_eq_add_neg, Real.exp_add, hexp']
      calc Real.exp (∑' n, S.absTerm ρ n) * S.Zon M (fun X => -‖z X‖)
          ≤ Real.exp (∑' n, S.absTerm ρ n) * (S.Zon univ (fun X => -‖z X‖) *
              ∏ Y ∈ univ.filter (fun Y => S.inc X0 Y), (1 + μ Y)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = ∏ Y ∈ univ.filter (fun Y => S.inc X0 Y), (1 + μ Y) := by
            rw [← mul_assoc, e1, one_mul]
        _ ≤ _ := h2
    exact (Real.exp_le_exp.1 hTT).trans hKP

theorem KP.summable_sigma {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) :
    Summable (fun p : (Σ n : ℕ, Fin n → P) => ‖(S.ursell p.2 : ℂ) * ∏ i, z (p.2 i)‖) ∧
    S.clusterSum z = ∑' p : (Σ n : ℕ, Fin n → P), (S.ursell p.2 : ℂ) * ∏ i, z (p.2 i) := by
  have hs := (kotecky_preiss h).2.1
  have hsig : Summable (fun p : (Σ n : ℕ, Fin n → P) => ‖(S.ursell p.2 : ℂ) * ∏ i, z (p.2 i)‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => Summable.of_finite, ?_⟩
    simpa [tsum_fintype] using hs
  refine ⟨hsig, ?_⟩
  rw [(Summable.of_norm hsig).tsum_sigma' (fun n => Summable.of_finite), clusterSum]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  rfl

theorem KP.restrict_bound {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) (M : Finset P) :
    Summable (fun n => ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, X i ∉ M),
      ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖) ∧
    (∑' n, ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, X i ∉ M),
      ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖) ≤ ∑ Y ∈ univ \ M, ‖z Y‖ * Real.exp (a Y) := by
  set ρ : P → ℝ := fun Y => ‖z Y‖ with hρdef
  set ρ' : P → ℝ := fun Y => if Y ∈ M then ‖z Y‖ else 0 with hρ'
  set μ : P → ℝ := fun Y => ‖z Y‖ * Real.exp (a Y) with hμdef
  have hμ0 : ∀ Y, 0 ≤ μ Y := fun Y => by positivity
  obtain ⟨hs, hexp⟩ := h.absTerm_summable ρ (fun _ => norm_nonneg _) (fun _ => le_rfl)
  obtain ⟨-, hratio, -⟩ := h.dob univ
  have hρ'0 : ∀ Y, 0 ≤ ρ' Y := fun Y => by simp only [hρ']; split_ifs <;> simp
  have hρ'le : ∀ Y, ρ' Y ≤ ‖z Y‖ := fun Y => by simp only [hρ']; split_ifs <;> simp
  obtain ⟨hs', hexp'⟩ := h.absTerm_summable ρ' hρ'0 hρ'le
  have hterm : ∀ n, ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, X i ∉ M),
      ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖ = S.absTerm ρ n - S.absTerm ρ' n := by
    intro n
    unfold absTerm
    rw [← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro X _
    rw [norm_term]
    by_cases hX : ∃ i, X i ∉ M
    · rw [if_pos hX]
      obtain ⟨i, hi⟩ := hX
      have : ∏ j, ρ' (X j) = 0 := by
        apply prod_eq_zero (mem_univ i)
        simp only [hρ', if_neg hi]
      rw [this, mul_zero, sub_zero]
    · rw [if_neg hX]
      simp only [not_exists, not_not] at hX
      have : ∏ j, ρ' (X j) = ∏ j, ‖z (X j)‖ := by
        apply prod_congr rfl
        intro j _
        simp only [hρ', if_pos (hX j)]
      rw [this, sub_self]
  simp_rw [hterm]
  refine ⟨hs.sub hs', ?_⟩
  rw [hs.tsum_sub hs']
  have hZM : S.Zon univ (fun X => -ρ' X) = S.Zon M (fun X => -‖z X‖) := by
    have := Zon_restrict (S := S) (fun X => -‖z X‖) M univ
    rw [univ_inter] at this
    rw [← this]
    apply Zon_congr
    intro X _
    simp only [hρ']
    split_ifs <;> simp
  rw [hZM] at hexp'
  have h1 := hratio M (subset_univ _)
  have h2 := prod_one_add_le_exp_sum (univ \ M) μ hμ0
  have hTT : Real.exp (∑' n, S.absTerm ρ n - ∑' n, S.absTerm ρ' n) ≤
      Real.exp (∑ Y ∈ univ \ M, μ Y) := by
    have e1 : Real.exp (∑' n, S.absTerm ρ n) * S.Zon univ (fun X => -‖z X‖) = 1 := by
      rw [← hexp, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [sub_eq_add_neg, Real.exp_add, hexp']
    calc Real.exp (∑' n, S.absTerm ρ n) * S.Zon M (fun X => -‖z X‖)
        ≤ Real.exp (∑' n, S.absTerm ρ n) * (S.Zon univ (fun X => -‖z X‖) *
            ∏ Y ∈ univ \ M, (1 + μ Y)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = ∏ Y ∈ univ \ M, (1 + μ Y) := by rw [← mul_assoc, e1, one_mul]
      _ ≤ _ := h2
  exact Real.exp_le_exp.1 hTT

theorem KP.contains_bound {z : P → ℂ} {a : P → ℝ} (h : S.KP z a) (X0 : P) :
    Summable (fun n => ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, X i = X0),
      ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖) ∧
    (∑' n, ∑ X ∈ univ.filter (fun X : Fin n → P => ∃ i, X i = X0),
      ‖(S.ursell X : ℂ) * ∏ i, z (X i)‖) ≤ ‖z X0‖ * Real.exp (a X0) := by
  have hb := h.restrict_bound (univ.erase X0)
  have hset : ∀ n, univ.filter (fun X : Fin n → P => ∃ i, X i = X0) =
      univ.filter (fun X : Fin n → P => ∃ i, X i ∉ univ.erase X0) := by
    intro n
    ext X
    simp
  simp_rw [hset]
  refine ⟨hb.1, hb.2.trans (le_of_eq ?_)⟩
  rw [show univ \ univ.erase X0 = {X0} by ext Y; simp, sum_singleton]

lemma connected_of_connSum_ne_zero {V : Type*} [Fintype V] {H : SimpleGraph V}
    (h : connSum H ≠ 0) : H.Connected := by
  by_contra hc
  apply h
  unfold connSum
  apply sum_eq_zero
  intro G hG
  simp only [mem_filter, mem_univ, true_and] at hG
  exact absurd (hG.2.mono hG.1) hc

lemma connected_of_ursell_ne_zero {n : ℕ} {X : Fin n → P} (h : S.ursell X ≠ 0) :
    (S.incGraph X).Connected := by
  apply connected_of_connSum_ne_zero
  intro h0
  apply h
  unfold ursell
  rw [h0]
  simp

end

end PolymerSystem

end PolymerGas
