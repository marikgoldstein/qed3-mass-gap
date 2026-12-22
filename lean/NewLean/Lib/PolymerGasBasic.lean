import ShipBase.B3

open Finset

namespace PolymerGas

open scoped Classical

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

noncomputable section

structure PolymerSystem (P : Type*) where

  inc : P → P → Prop
  inc_symm : ∀ X Y, inc X Y → inc Y X
  inc_refl : ∀ X, inc X X

namespace PolymerSystem

variable {P : Type*} [Fintype P] (S : PolymerSystem P)

def Compatible (A : Finset P) : Prop := ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → ¬ S.inc X Y

def Zon {R : Type*} [CommRing R] (Λ : Finset P) (z : P → R) : R :=
  ∑ A ∈ Λ.powerset.filter S.Compatible, ∏ X ∈ A, z X

def Z {R : Type*} [CommRing R] (z : P → R) : R :=
  ∑ A ∈ univ.filter S.Compatible, ∏ X ∈ A, z X

variable {S}

variable {R : Type*} [CommRing R]

lemma Z_eq_Zon (z : P → R) : S.Z z = S.Zon univ z := by
  simp [Z, Zon]

lemma compatible_empty : S.Compatible ∅ := by simp [Compatible]

lemma Zon_empty (z : P → R) : S.Zon ∅ z = 1 := by
  rw [Zon, powerset_empty, sum_filter, sum_singleton, if_pos compatible_empty, prod_empty]

lemma compatible_insert_iff {X : P} {A : Finset P} (hX : X ∉ A) :
    S.Compatible (insert X A) ↔ S.Compatible A ∧ ∀ Y ∈ A, ¬ S.inc X Y := by
  constructor
  · intro h
    refine ⟨fun Y hY W hW hYW => h Y (mem_insert_of_mem hY) W (mem_insert_of_mem hW) hYW,
      fun Y hY => h X (mem_insert_self _ _) Y (mem_insert_of_mem hY) ?_⟩
    rintro rfl; exact hX hY
  · rintro ⟨hA, hXA⟩ Y hY W hW hYW
    rw [mem_insert] at hY hW
    rcases hY with rfl | hY <;> rcases hW with rfl | hW
    · exact absurd rfl hYW
    · exact hXA W hW
    · exact fun h => hXA Y hY (S.inc_symm _ _ h)
    · exact hA Y hY W hW hYW

def compatPart (S : PolymerSystem P) (Λ : Finset P) (X : P) : Finset P :=
  Λ.filter (fun Y => ¬ S.inc X Y)

lemma compatPart_subset (Λ : Finset P) (X : P) : S.compatPart Λ X ⊆ Λ.erase X := by
  intro Y hY
  simp only [compatPart, mem_filter] at hY
  refine mem_erase.2 ⟨?_, hY.1⟩
  rintro rfl; exact hY.2 (S.inc_refl _)

theorem Zon_recursion (z : P → R) {Λ : Finset P} {X : P} (hX : X ∈ Λ) :
    S.Zon Λ z = S.Zon (Λ.erase X) z + z X * S.Zon (S.compatPart Λ X) z := by
  have hΛ : Λ = insert X (Λ.erase X) := (insert_erase hX).symm
  have hXn : X ∉ Λ.erase X := notMem_erase _ _
  unfold Zon
  rw [sum_filter, sum_filter, sum_filter]
  conv_lhs => rw [hΛ]
  rw [sum_powerset_insert hXn]
  congr 1
  rw [mul_sum]
  symm
  apply sum_subset_zero_on_sdiff (powerset_mono.2 (compatPart_subset Λ X))
  · intro A hA
    rw [mem_sdiff, mem_powerset, mem_powerset] at hA
    obtain ⟨hA, hA'⟩ := hA
    have hXA : X ∉ A := fun h => hXn (hA h)
    rw [if_neg]
    rw [compatible_insert_iff hXA]
    rintro ⟨_, h⟩
    apply hA'
    intro Y hY
    simp only [compatPart, mem_filter]
    exact ⟨mem_of_mem_erase (hA hY), h Y hY⟩
  · intro A hA
    rw [mem_powerset] at hA
    have hA' : A ⊆ Λ.erase X := hA.trans (compatPart_subset Λ X)
    have hXA : X ∉ A := fun h => hXn (hA' h)
    have hinc : ∀ Y ∈ A, ¬ S.inc X Y := by
      intro Y hY
      have := hA hY
      simp only [compatPart, mem_filter] at this
      exact this.2
    by_cases hc : S.Compatible A
    · rw [if_pos hc, if_pos ((compatible_insert_iff hXA).2 ⟨hc, hinc⟩), prod_insert hXA]
    · rw [if_neg hc, if_neg (fun h => hc ((compatible_insert_iff hXA).1 h).1), mul_zero]

lemma Zon_restrict (z : P → R) (Λ Λ' : Finset P) :
    S.Zon Λ' (fun X => if X ∈ Λ then z X else 0) = S.Zon (Λ' ∩ Λ) z := by
  unfold Zon
  rw [sum_filter, sum_filter]
  symm
  apply sum_subset_zero_on_sdiff (powerset_mono.2 inter_subset_left)
  · intro A hA
    rw [mem_sdiff, mem_powerset, mem_powerset] at hA
    obtain ⟨hA, hA'⟩ := hA
    split_ifs
    · obtain ⟨Y, hY, hY'⟩ := not_subset.1 hA'
      apply prod_eq_zero hY
      rw [if_neg]
      intro h; exact hY' (mem_inter.2 ⟨hA hY, h⟩)
    · rfl
  · intro A hA
    rw [mem_powerset, subset_inter_iff] at hA
    split_ifs
    · apply prod_congr rfl
      intro Y hY
      simp [hA.2 hY]
    · rfl

lemma Zon_congr {z w : P → R} {Λ : Finset P} (h : ∀ X ∈ Λ, z X = w X) :
    S.Zon Λ z = S.Zon Λ w := by
  unfold Zon
  apply sum_congr rfl
  intro A hA
  rw [mem_filter, mem_powerset] at hA
  exact prod_congr rfl (fun X hX => h X (hA.1 hX))

lemma Zon_map {R' : Type*} [CommRing R'] (f : R →+* R') (z : P → R) (Λ : Finset P) :
    f (S.Zon Λ z) = S.Zon Λ (fun X => f (z X)) := by
  simp [Zon, map_sum, map_prod]

end PolymerSystem

end

end PolymerGas
