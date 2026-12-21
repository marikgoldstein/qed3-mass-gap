import PaperSection6Proof

/-!
# Section 8 with the functions of (7.1) named

`section6E` : the statement of `Section6` for the functions `Sec6.dSing`, `Sec6.dRes`, `Sec6.dTie` themselves, with one more clause: `g(∅, A)` vanishes if the labels vanish over one cube of `A` (used in Theorem C, T9).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

/-- **Section 8, with named functions.** -/
def Section6E : Prop :=
  ∀ {C₀ c₀ κ : ℝ}, 0 ≤ C₀ → 0 < c₀ → 0 < κ → ∃ κ' Cq : ℝ, 0 < κ' ∧ 1 ≤ Cq ∧
    ∀ (R : ℕ) [NeZero R] (K : Comps R) (L : Local K),
      (∀ σ, K.Sep σ → ∀ x w, L.tot σ x w = L.tot ∅ (fun _ => 0) w
        + ∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A (K.WW σ), Sec6.dRes L A x
        + ∑ c ∈ σ, Sec6.dSing L c x (w c)
        + ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, Sec6.dTie L κ' p.1 p.2 (K.hit σ p.1) x w) ∧
      (∀ c w x x', (∀ u ∈ lab (K.W c) \ K.H c, x u = x' u) → Sec6.dSing L c x w = Sec6.dSing L c x' w) ∧
      (∀ A x x', (∀ u ∈ lab A, x u = x' u) → Sec6.dRes L A x = Sec6.dRes L A x') ∧
      (∀ q A J x x' w w', (∀ u ∈ lab (K.WW J ∪ A) \ K.HH J, x u = x' u) → (∀ c ∈ J, w c = w' c) → Sec6.dTie L κ' q A J x w = Sec6.dTie L κ' q A J x' w') ∧
      (∀ c, Measurable fun p : (A0Var R → ℝ) × K.Om c => Sec6.dSing L c p.1 p.2) ∧ (∀ A, Measurable (Sec6.dRes L A)) ∧
      (∀ q A J, Measurable fun p : (A0Var R → ℝ) × (∀ c, K.Om c) => Sec6.dTie L κ' q A J p.1 p.2) ∧
      (∀ A x, (∃ z ∈ A, ∀ u ∈ lab {z}, x u = 0) → Sec6.dRes L A x = 0) ∧
      ∀ (adm : Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → Prop) (P θ : ℝ), 0 ≤ P → 0 ≤ θ → θ ≤ 1 → IsAdm K P adm → L.Hyp adm P C₀ θ c₀ κ →
        (∀ A, A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ P) → |Sec6.dRes L A x| ≤ (Cq * θ) ^ A.card * Real.exp (-κ' * (treeLen A : ℝ))) ∧
        ∀ σ q A, K.Sep σ → K.IsTie σ q A → ∀ x w, adm σ x w → (∀ u ∈ lab A, |x u| ≤ P) →
          |Sec6.dTie L κ' q A (K.hit σ q) x w| ≤ Cq ^ q.card * (Cq * θ) ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ))

namespace Sec6

theorem dRes_zero {R : ℕ} [NeZero R] {K : Comps R} (L : Local K) (A : Finset (Cube R)) (x : A0Var R → ℝ) (h : ∃ z ∈ A, ∀ u ∈ lab {z}, x u = 0) : dRes L A x = 0 := by
  obtain ⟨z, hz, hx⟩ := h
  unfold dRes
  rw [gg_eq, alt_empty]
  have h0 : ∀ B : Finset (Cube R), z ∉ B → onC (K.WW ∅ ∪ insert z B) x = onC (K.WW ∅ ∪ B) x := by
    intro B hB
    funext u
    unfold onC
    by_cases hu : own u = z
    · have h1 : x u = 0 := hx u (by simp [lab, hu])
      simp [h1]
    · simp [Finset.mem_union, Finset.mem_insert, hu]
  rw [← Finset.insert_erase hz, alt_insert (Finset.notMem_erase z A), alt_congr (g := fun A' => L.tot ∅ (onC (K.WW ∅ ∪ A') x) (arbw K)), sub_self]
  intro B hB
  show L.tot ∅ (onC (K.WW ∅ ∪ insert z B) x) (arbw K) = _
  rw [h0 B fun h => Finset.notMem_erase z A (hB h)]

theorem mainE : Section6E := by
  intro C₀ c₀ κ hC₀ hc₀ hκ
  have hκ' : 0 < min c₀ κ / 2 := half_pos (lt_min hc₀ hκ)
  set κ' := min c₀ κ / 2 with hκ'd
  have h1 : 2 * κ' ≤ c₀ := by have := min_le_left c₀ κ; rw [hκ'd]; linarith
  have h2 : κ' ≤ κ := by have := min_le_right c₀ κ; rw [hκ'd]; linarith
  obtain ⟨Cl, hCl0, hCl⟩ := Sec8.lattice_sum (half_pos hκ')
  have hC1 : 1 ≤ max C₀ 1 := le_max_right _ _
  have hM : 1 ≤ max 1 (C₀ * Cl) := le_max_left _ _
  set C := max C₀ 1 with hCd
  set M := max 1 (C₀ * Cl) with hMd
  have hC : C₀ ≤ C := le_max_left _ _
  have hD : C₀ * Cl ≤ M := le_max_right _ _
  refine ⟨κ', 2 * C * M, hκ', by nlinarith, ?_⟩
  intro R _ K L
  refine ⟨fun σ hσ x w => formula L κ' hσ x w, ?_, ?_, ?_, ?_, ?_, ?_, fun A x h => dRes_zero L A x h, ?_⟩
  · intro c w x x' h
    refine gg_reads L (Sep_single c) (Finset.disjoint_empty_left _) (fun u hu => h u ?_) fun _ _ => rfl
    simpa [Comps.WW, Comps.HH] using hu
  · intro A x x' h
    refine gg_reads L (Sep_empty K) (by rw [WW_empty]; exact Finset.disjoint_empty_right _) (fun u hu => h u ?_) fun _ _ => rfl
    simpa [Comps.WW, Comps.HH] using hu
  · intro q A J x x' w w' h h'
    unfold dTie
    split_ifs with h3
    · rw [gg_reads L h3.1 h3.2.1 h h']
    · rfl
  · exact dSing_meas L
  · exact dRes_meas L
  · intro q A J
    unfold dTie
    split_ifs
    · exact (gg_meas L J A).mul_const _
    · exact measurable_const
  · intro adm P θ hP hθ0 hθ1 hA hH
    -- the common bound
    have hb : ∀ {J : Finset K.C}, K.Sep J → ∀ {A : Finset (Cube R)}, Disjoint A (K.WW J) → (A.Nonempty ∨ 2 ≤ J.card) → ∀ (w : ∀ c, K.Om c)
        {x : A0Var R → ℝ}, (∀ u ∈ lab A, |x u| ≤ P) → adm J x w →
        |gg L J A x w| ≤ (2 * C * M) ^ J.card * (2 * C * M * θ) ^ A.card * ∑ q ∈ transv K.W J, Bw κ' A q := by
      intro J hJ A hAJ h3 w x hxA hadm
      refine (gg_bound hH hA hP hC₀ hC hC1 hθ0 hθ1 hκ' h1 h2 (fun x => hCl R x) hJ hAJ h3 w hxA hadm).trans ?_
      refine const_le hC1 hD hM hθ0 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_
      rcases h3 with h | h
      · have := Finset.card_pos.mpr h; omega
      · omega
    refine ⟨?_, ?_⟩
    · intro A hAn x hx
      have := hb (Sep_empty K) (A := A) (by rw [WW_empty]; exact Finset.disjoint_empty_right _) (Or.inl hAn) (arbw K) hx (hA.empty x _)
      rw [transv_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Bw, Finset.empty_union] at this
      exact this
    · intro σ q A hσ ht x w hadm hx
      have hJσ : K.hit σ q ⊆ σ := Finset.filter_subset _ _
      obtain ⟨_, h4, h5, h6, h7⟩ := ht
      have hq := (tie_iff hσ hJσ q).mpr ⟨h5, h6, rfl⟩
      have hJ := Sep_mono hσ hJσ
      have hAJ := h7.mono_right (WW_mono hJσ)
      have h8 := hb hJ hAJ (by
        rcases Finset.eq_empty_or_nonempty A with h | h
        · right; rw [h6]; rw [h, Finset.card_empty] at h4; exact h4
        · exact Or.inl h) w hx (hA.mono σ _ x w hJσ hadm)
      have h9 := Bw_sum_pos κ' A hJ
      rw [dTie, if_pos ⟨hJ, hAJ, hq⟩, abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le h9.le : 0 ≤ Bw κ' A q / _)]
      refine (mul_le_mul_of_nonneg_right h8 (div_nonneg (Real.exp_pos _).le h9.le)).trans (le_of_eq ?_)
      rw [h6, mul_assoc, mul_div_cancel₀ _ h9.ne']


end Sec6

/-- **Section 8 with named functions.** -/
theorem section6E : Section6E := Sec6.mainE

end

end PaperLean

#print axioms PaperLean.section6E
