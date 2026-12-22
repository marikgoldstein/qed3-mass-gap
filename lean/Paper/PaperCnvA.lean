import PaperLastA
import PaperSixE
import PaperAsm

/-!
# Convergence (`ConvT`), part A: the residues and the ties are bounded
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace CvP

open NewLeanP5 ShipGas Sec6

section Abs

variable {R : ℕ} [NeZero R] {K : Comps R}

theorem hit_transv {σ : Finset K.C} (hσ : K.Sep σ) {J : Finset K.C} (hJ : J ⊆ σ) {q : Finset (Cube R)} (hq : q ∈ transv K.W J) : K.hit σ q = J := by
  obtain ⟨h1, h2⟩ := (mem_transv K.W).1 hq
  ext c
  constructor
  · intro hc
    obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hc2
    obtain ⟨c', hc', hz2⟩ := mem_biUnion.1 (h1 hz')
    by_contra hn
    have hne : c ≠ c' := fun h => hn (h ▸ hc')
    exact disjoint_left.1 (K.sep_disj c c' (hσ c hc1 c' (hJ hc') hne)) hz hz2
  · intro hc
    refine mem_filter.2 ⟨hJ hc, fun hd => ?_⟩
    have h3 := h2 c hc
    have h4 : q ∩ K.W c = ∅ := disjoint_iff_inter_eq_empty.1 hd.symm
    rw [h4, card_empty] at h3
    omega

/-- the ties for any rate are bounded by the ties for the rate of Section 8. -/
theorem tie_bd (L : Local K) (κ₀ κ₁ : ℝ) {σ : Finset K.C} (hσ : K.Sep σ) {q A : Finset (Cube R)} (ht : K.IsTie σ q A) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) (b : Finset (Cube R) → ℝ)
    (hb : ∀ q', K.IsTie σ q' A → |dTie L κ₁ q' A (K.hit σ q') x w| ≤ b q') : |dTie L κ₀ q A (K.hit σ q) x w| ≤ ∑ q' ∈ transv K.W (K.hit σ q), b q' := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  set J := K.hit σ q with hJ
  have hJσ : J ⊆ σ := filter_subset _ _
  have hJs : K.Sep J := fun c hc c' hc' hn => hσ c (hJσ hc) c' (hJσ hc') hn
  have hAJ : Disjoint A (K.WW J) := disjoint_of_subset_right (biUnion_subset_biUnion_of_subset_left _ hJσ) t5
  have h1 : |dTie L κ₀ q A J x w| ≤ |gg L J A x w| := by
    unfold dTie
    split_ifs with hc
    · rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      have hp := Bw_sum_pos κ₀ A hJs
      have hB : 0 ≤ Bw κ₀ A q := (Real.exp_pos _).le
      rw [abs_div, abs_of_pos hp, abs_of_nonneg hB, div_le_one hp]
      exact single_le_sum (f := fun q' => Bw κ₀ A q') (fun q' _ => (Real.exp_pos _).le) hc.2.2
    · rw [abs_zero]; exact abs_nonneg _
  refine h1.trans ?_
  rw [← dTie_sum L κ₁ hJs hAJ x w]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q' hq' => ?_)
  have h2 := hit_transv hσ hJσ hq'
  have h3 := transv_card hJs hq'
  have h4 : K.IsTie σ q' A := by
    refine ⟨?_, ?_, ?_, ?_, t5⟩
    · rw [← card_pos, h3, hJ, t4]; exact card_pos.2 t1
    · rw [h3, hJ, t4]; exact t2
    · exact ((mem_transv K.W).1 hq').1.trans (biUnion_subset_biUnion_of_subset_left _ hJσ)
    · rw [h2, h3]
  have h5 := hb q' h4
  rw [h2] at h5
  exact h5

end Abs

/-- **the second and the third clause of the convergence.** -/
theorem res_tie [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {γ K κ' Ct c₀ : ℝ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ct X L E)
    (hCt : 1 ≤ Ct) (hc₀ : 0 < c₀) (hPw : 0 ≤ P.Pw) (hth0 : 0 ≤ P.tht Ct) (hth1 : P.tht Ct ≤ 1)
    (hL : IsAdm (P.cmp n sR hB) (P.PL Ct) (admF P n K (P.PL Ct)) ∧ L.Hyp (admF P n K (P.PL Ct)) (P.PL Ct) (4 * Ct) (P.tht Ct) c₀ 1 ∧ ∀ σ, (P.cmp n sR hB).Sep σ → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → admF P n K (P.PL Ct) σ x w) :
    (∀ A, A.Nonempty → ∃ B : ℝ, ∀ x, (∀ u ∈ lab A, |x u| ≤ E.P) → |E.gR A x| ≤ B) ∧
      ∀ σ q A, (P.cmp n sR hB).Sep σ → (P.cmp n sR hB).IsTie σ q A → ∃ B : ℝ, ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ u ∈ lab A, |x u| ≤ E.P) → |E.gT q A ((P.cmp n sR hB).hit σ q) x w| ≤ B := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨κ₁, Cq, _, _, hS⟩ := section6E (C₀ := 4 * Ct) (c₀ := c₀) (κ := 1) (by linarith) hc₀ one_pos
  have hPL : P.Pw ≤ P.PL Ct := by unfold RPar.PL; exact le_mul_of_one_le_left hPw hCt
  obtain ⟨b1, b2⟩ := (hS M (P.cmp n sR hB) L).2.2.2.2.2.2.2.2 (admF P n K (P.PL Ct)) (P.PL Ct) (P.tht Ct) (hPw.trans hPL) hth0 hth1 h1 h2
  refine ⟨fun A hA => ⟨(Cq * P.tht Ct) ^ A.card * Real.exp (-κ₁ * (treeLen A : ℝ)), fun x hx => ?_⟩, fun σ q A hσ ht => ⟨∑ q' ∈ transv (P.cmp n sR hB).W ((P.cmp n sR hB).hit σ q), Cq ^ q'.card * (Cq * P.tht Ct) ^ A.card * Real.exp (-κ₁ * (treeLen (q' ∪ A) : ℝ)), fun x w hw hx => ?_⟩⟩
  · rw [hE.gR]
    exact b1 A hA x fun u hu => ((hx u hu).trans (le_of_eq hE.Pw_eq)).trans hPL
  · rw [hE.gT]
    exact tie_bd L κ' κ₁ hσ ht x w (fun q' => Cq ^ q'.card * (Cq * P.tht Ct) ^ A.card * Real.exp (-κ₁ * (treeLen (q' ∪ A) : ℝ))) fun q' ht' => b2 σ q' A hσ ht' x w (h3 σ hσ x w hw) fun u hu => ((hx u hu).trans (le_of_eq hE.Pw_eq)).trans hPL

end CvP

end

end PaperLean
