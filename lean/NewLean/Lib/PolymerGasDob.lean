import ShipBase.B3
import NewLean.Lib.PolymerGasBasic

open Finset

open scoped Classical

namespace PolymerGas.PolymerSystem

variable {P : Type*} [Fintype P] (S : PolymerSystem P)

lemma dob_key_prod (μ : P → ℝ) (hμ : ∀ X, 0 ≤ μ X) (Λ : Finset P) (X : P) :
    (1 + μ X) * ∏ Y ∈ Λ.erase X \ S.compatPart Λ X, (1 + μ Y) ≤
      ∏ Y ∈ univ.filter (fun Y => S.inc X Y), (1 + μ Y) := by
  have hXn : X ∉ Λ.erase X \ S.compatPart Λ X := by simp
  rw [← prod_insert (f := fun Y => 1 + μ Y) hXn]
  apply prod_le_prod_of_subset_of_one_le₀
  · intro Y hY
    simp only [mem_insert, mem_sdiff, mem_erase, compatPart, mem_filter, mem_univ, true_and,
      not_and, not_not] at hY ⊢
    rcases hY with rfl | ⟨⟨_, hYΛ⟩, h⟩
    · exact S.inc_refl _
    · exact h hYΛ
  · intro i _; linarith [hμ i]
  · intro i _ _; linarith [hμ i]

theorem dobrushin (ρ μ : P → ℝ) (hρ : ∀ X, 0 ≤ ρ X) (hμ : ∀ X, 0 ≤ μ X)
    (hD : ∀ X, ρ X * ∏ Y ∈ univ.filter (fun Y => S.inc X Y), (1 + μ Y) ≤ μ X)
    (Λ : Finset P) :
    0 < S.Zon Λ (fun X => -ρ X) ∧
    (∀ A ⊆ Λ, S.Zon A (fun X => -ρ X) ≤ S.Zon Λ (fun X => -ρ X) * ∏ Y ∈ Λ \ A, (1 + μ Y)) ∧
    (∀ w : P → ℂ, (∀ X, ‖w X‖ ≤ ρ X) → ∀ A ⊆ Λ,
      ‖S.Zon A w‖ * S.Zon Λ (fun X => -ρ X) ≤ S.Zon A (fun X => -ρ X) * ‖S.Zon Λ w‖) := by
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
  set z : P → ℝ := fun X => -ρ X with hz

  have step : ∀ X ∈ Λ, 0 < S.Zon Λ z ∧ S.Zon (Λ.erase X) z ≤ S.Zon Λ z * (1 + μ X) ∧
      ∀ w : P → ℂ, (∀ X, ‖w X‖ ≤ ρ X) →
        ‖S.Zon (Λ.erase X) w‖ * S.Zon Λ z ≤ S.Zon (Λ.erase X) z * ‖S.Zon Λ w‖ := by
    intro X hX
    have hΛ' : Λ.erase X ⊂ Λ := erase_ssubset hX
    have hM : S.compatPart Λ X ⊆ Λ.erase X := compatPart_subset Λ X
    obtain ⟨h1, h2, h3⟩ := ih _ hΛ'
    have hrec : S.Zon Λ z = S.Zon (Λ.erase X) z + z X * S.Zon (S.compatPart Λ X) z :=
      Zon_recursion z hX
    have hzX : z X = -ρ X := rfl
    set q := ∏ Y ∈ Λ.erase X \ S.compatPart Λ X, (1 + μ Y) with hq
    have hkey : ρ X * (q * (1 + μ X)) ≤ μ X := by
      have := dob_key_prod S μ hμ Λ X
      calc ρ X * (q * (1 + μ X)) = ρ X * ((1 + μ X) * q) := by ring
        _ ≤ ρ X * ∏ Y ∈ univ.filter (fun Y => S.inc X Y), (1 + μ Y) :=
            mul_le_mul_of_nonneg_left this (hρ X)
        _ ≤ μ X := hD X
    have hZM : S.Zon (S.compatPart Λ X) z ≤ S.Zon (Λ.erase X) z * q := h2 _ hM
    have hρX := hρ X
    have hμX := hμ X
    have hmain : S.Zon (Λ.erase X) z ≤ S.Zon Λ z * (1 + μ X) := by
      rw [hrec, hzX]
      have e1 : ρ X * S.Zon (S.compatPart Λ X) z * (1 + μ X) ≤
          ρ X * (S.Zon (Λ.erase X) z * q) * (1 + μ X) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hZM hρX
      have e2 : ρ X * (S.Zon (Λ.erase X) z * q) * (1 + μ X) ≤ S.Zon (Λ.erase X) z * μ X := by
        have := mul_le_mul_of_nonneg_left hkey h1.le
        nlinarith
      nlinarith
    refine ⟨?_, hmain, ?_⟩
    · by_contra hneg
      push Not at hneg
      have : S.Zon Λ z * (1 + μ X) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
      linarith
    · intro w hw
      have hrecw : S.Zon Λ w = S.Zon (Λ.erase X) w + w X * S.Zon (S.compatPart Λ X) w :=
        Zon_recursion w hX
      have hnorm : ‖S.Zon (Λ.erase X) w‖ - ρ X * ‖S.Zon (S.compatPart Λ X) w‖ ≤ ‖S.Zon Λ w‖ := by
        rw [hrecw]
        have t1 : ‖S.Zon (Λ.erase X) w‖ ≤ ‖S.Zon (Λ.erase X) w + w X * S.Zon (S.compatPart Λ X) w‖
            + ‖w X * S.Zon (S.compatPart Λ X) w‖ := by
          simpa using norm_sub_le (S.Zon (Λ.erase X) w + w X * S.Zon (S.compatPart Λ X) w)
            (w X * S.Zon (S.compatPart Λ X) w)
        have t2 : ‖w X * S.Zon (S.compatPart Λ X) w‖ ≤ ρ X * ‖S.Zon (S.compatPart Λ X) w‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hw X) (norm_nonneg _)
        linarith
      have hIH := h3 w hw _ hM
      rw [hrec, hzX]

      have a1 : (‖S.Zon (Λ.erase X) w‖ - ρ X * ‖S.Zon (S.compatPart Λ X) w‖) * S.Zon (Λ.erase X) z
          ≤ ‖S.Zon Λ w‖ * S.Zon (Λ.erase X) z := mul_le_mul_of_nonneg_right hnorm h1.le
      have a2 : ρ X * (‖S.Zon (S.compatPart Λ X) w‖ * S.Zon (Λ.erase X) z) ≤
          ρ X * (S.Zon (S.compatPart Λ X) z * ‖S.Zon (Λ.erase X) w‖) :=
        mul_le_mul_of_nonneg_left hIH hρX
      nlinarith
  rcases Λ.eq_empty_or_nonempty with hempty | ⟨X0, hX0⟩
  · subst hempty
    refine ⟨by rw [Zon_empty]; exact one_pos, ?_, ?_⟩
    · intro A hA
      rw [subset_empty] at hA
      subst hA
      simp
    · intro w _ A hA
      rw [subset_empty] at hA
      subst hA
      rw [mul_comm]
  · refine ⟨(step X0 hX0).1, ?_, ?_⟩
    · intro A hA
      by_cases hAΛ : A = Λ
      · subst hAΛ; simp
      · obtain ⟨X, hXΛ, hXA⟩ : ∃ X ∈ Λ, X ∉ A := by
          by_contra hc
          push Not at hc
          exact hAΛ (Subset.antisymm hA hc)
        have hA' : A ⊆ Λ.erase X := fun Y hY => mem_erase.2 ⟨fun h => hXA (h ▸ hY), hA hY⟩
        obtain ⟨hpos, hstep, -⟩ := step X hXΛ
        obtain ⟨_, h2, -⟩ := ih _ (erase_ssubset hXΛ)
        have hsd : Λ \ A = insert X (Λ.erase X \ A) := by
          ext Y
          simp only [mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨hY, hYA⟩
            by_cases h : Y = X
            · exact Or.inl h
            · exact Or.inr ⟨⟨h, hY⟩, hYA⟩
          · rintro (rfl | ⟨⟨_, hY⟩, hYA⟩)
            · exact ⟨hXΛ, hXA⟩
            · exact ⟨hY, hYA⟩
        have hXn : X ∉ Λ.erase X \ A := by simp
        rw [hsd, prod_insert hXn]
        have hqn : 0 ≤ ∏ Y ∈ Λ.erase X \ A, (1 + μ Y) :=
          prod_nonneg (fun i _ => by linarith [hμ i])
        calc S.Zon A z ≤ S.Zon (Λ.erase X) z * ∏ Y ∈ Λ.erase X \ A, (1 + μ Y) := h2 A hA'
          _ ≤ (S.Zon Λ z * (1 + μ X)) * ∏ Y ∈ Λ.erase X \ A, (1 + μ Y) :=
              mul_le_mul_of_nonneg_right hstep hqn
          _ = S.Zon Λ z * ((1 + μ X) * ∏ Y ∈ Λ.erase X \ A, (1 + μ Y)) := by ring
    · intro w hw A hA
      by_cases hAΛ : A = Λ
      · subst hAΛ; rw [mul_comm]
      · obtain ⟨X, hXΛ, hXA⟩ : ∃ X ∈ Λ, X ∉ A := by
          by_contra hc
          push Not at hc
          exact hAΛ (Subset.antisymm hA hc)
        have hA' : A ⊆ Λ.erase X := fun Y hY => mem_erase.2 ⟨fun h => hXA (h ▸ hY), hA hY⟩
        obtain ⟨hpos, -, hstep⟩ := step X hXΛ
        obtain ⟨h1, -, h3⟩ := ih _ (erase_ssubset hXΛ)
        have hApos : 0 < S.Zon A z :=
          (ih A (Finset.ssubset_of_subset_of_ssubset hA' (erase_ssubset hXΛ))).1
        have b1 := h3 w hw A hA'
        have b2 := hstep w hw

        have c1 : ‖S.Zon A w‖ * S.Zon (Λ.erase X) z * S.Zon Λ z ≤
            S.Zon A z * ‖S.Zon (Λ.erase X) w‖ * S.Zon Λ z :=
          mul_le_mul_of_nonneg_right b1 hpos.le
        have c2 : S.Zon A z * (‖S.Zon (Λ.erase X) w‖ * S.Zon Λ z) ≤
            S.Zon A z * (S.Zon (Λ.erase X) z * ‖S.Zon Λ w‖) :=
          mul_le_mul_of_nonneg_left b2 hApos.le
        have c3 : (‖S.Zon A w‖ * S.Zon Λ z) * S.Zon (Λ.erase X) z ≤
            (S.Zon A z * ‖S.Zon Λ w‖) * S.Zon (Λ.erase X) z := by nlinarith
        exact le_of_mul_le_mul_right c3 h1

theorem norm_Zon_ge (ρ μ : P → ℝ) (hρ : ∀ X, 0 ≤ ρ X) (hμ : ∀ X, 0 ≤ μ X)
    (hD : ∀ X, ρ X * ∏ Y ∈ univ.filter (fun Y => S.inc X Y), (1 + μ Y) ≤ μ X)
    (Λ : Finset P) (w : P → ℂ) (hw : ∀ X, ‖w X‖ ≤ ρ X) :
    0 < S.Zon Λ (fun X => -ρ X) ∧ S.Zon Λ (fun X => -ρ X) ≤ ‖S.Zon Λ w‖ := by
  obtain ⟨h1, -, h3⟩ := S.dobrushin ρ μ hρ hμ hD Λ
  refine ⟨h1, ?_⟩
  have := h3 w hw ∅ (empty_subset _)
  simpa [Zon_empty] using this

end PolymerGas.PolymerSystem
