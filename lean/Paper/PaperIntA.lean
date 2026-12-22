import PaperExpG
import PaperFactProof
import PaperStrSumProof
import PaperSixE
import PaperGeoProof

/-!
# The sum over the families of components: `IntSum`, part A: labels, cutoffs and densities of a family
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace IsP

open NewLeanP5 ShipGas

section Lab

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

theorem mem_lab (T : Finset (Cube M)) (u : A0Var M) : u ∈ lab T ↔ own u ∈ T := by simp [lab]

variable {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c)

/-- the cubes near a component, its removed cubes. -/
abbrev Wc (c : (P.cmp n sR hB).C) : Finset (Cube M) := c.1.WW g
abbrev Rc (c : (P.cmp n sR hB).C) : Finset (Cube M) := c.1.RN g.N g.bx g.ρf

theorem Rc_sub (c : (P.cmp n sR hB).C) : Rc c ⊆ Wc c := SbP.RN_WW c.1

include hσ

theorem W_one {c c' : (P.cmp n sR hB).C} (hc : c ∈ σ) (hc' : c' ∈ σ) {q : Cube M} (h1 : q ∈ Wc c) (h2 : q ∈ Wc c') : c = c' := by
  by_contra hn
  exact Finset.disjoint_left.1 ((P.cmp n sR hB).sep_disj c c' (hσ c hc c' hc' hn)) h1 h2

omit hσ in
theorem mem_HH (u : A0Var M) : u ∈ (P.cmp n sR hB).HH σ ↔ ∃ c ∈ σ, own u ∈ Rc c := by
  unfold Comps.HH
  rw [mem_biUnion]
  exact exists_congr fun c => and_congr_right fun _ => mem_lab _ u
omit hσ in
theorem mem_WW (q : Cube M) : q ∈ (P.cmp n sR hB).WW σ ↔ ∃ c ∈ σ, q ∈ Wc c := mem_biUnion

/-- the labels of a family over the removed cubes of a component. -/
theorem labF_in {c : (P.cmp n sR hB).C} (hc : c ∈ σ) {u : A0Var M} (h : u ∈ lab (Rc c)) : labF P n σ x w u = (w c).2 ⟨u, h⟩ := by
  unfold labF
  have h1 : u ∈ (P.cmp n sR hB).HH σ := (mem_HH u).2 ⟨c, hc, (mem_lab _ u).1 h⟩
  rw [if_pos h1, zero_add, sum_eq_single c]
  · exact dif_pos h
  · intro c' hc' hn
    refine dif_neg fun h' => hn (W_one hσ hc' hc (Rc_sub c' ((mem_lab _ u).1 h')) (Rc_sub c ((mem_lab _ u).1 h)))
  · exact fun h' => absurd hc h'

omit hσ in
theorem labF_out {u : A0Var M} (h : u ∉ (P.cmp n sR hB).HH σ) : labF P n σ x w u = x u := by
  unfold labF
  rw [if_neg h, sum_eq_zero, add_zero]
  exact fun c hc => dif_neg fun h' => h ((mem_HH u).2 ⟨c, hc, (mem_lab _ u).1 h'⟩)

/-- the labels that the factor of a component reads. -/
def zcl (c : (P.cmp n sR hB).C) (x : A0Var M → ℝ) (wc : (P.cmp n sR hB).Om c) : A0Var M → ℝ := fun u => if h : u ∈ lab (c.1.RN g.N g.bx g.ρf) then wc.2 ⟨u, h⟩ else if u ∈ lab (c.1.WW g) then x u else 0

theorem zcl_eq {c : (P.cmp n sR hB).C} (hc : c ∈ σ) {u : A0Var M} (h : own u ∈ Wc c) : zcl c x (w c) u = labF P n σ x w u := by
  unfold zcl
  by_cases h1 : u ∈ lab (c.1.RN g.N g.bx g.ρf)
  · rw [dif_pos h1]; exact (labF_in hσ x w hc h1).symm
  · rw [dif_neg h1, if_pos ((mem_lab _ u).2 h)]
    refine (labF_out x w fun h2 => h1 ?_).symm
    obtain ⟨c', hc', h3⟩ := (mem_HH u).1 h2
    rw [W_one hσ hc hc' h (Rc_sub c' h3)]
    exact (mem_lab _ u).2 h3

/-- products over the components of products over sets of labels near them. -/
theorem prod_un {α : Type} [DecidableEq α] (a : (P.cmp n sR hB).C → Finset α) (f : α → ℝ) (hd : ∀ c ∈ σ, ∀ c' ∈ σ, c ≠ c' → ∀ e ∈ a c, e ∉ a c') : ∏ c ∈ σ, ∏ e ∈ a c, f e = ∏ e ∈ σ.biUnion a, f e :=
  (prod_biUnion fun c hc c' hc' hn => disjoint_left.2 (hd c hc c' hc' hn)).symm

omit hσ in
theorem sum_un {α : Type} [DecidableEq α] (a : (P.cmp n sR hB).C → Finset α) (f : α → ℝ) (hd : ∀ c ∈ σ, ∀ c' ∈ σ, c ≠ c' → ∀ e ∈ a c, e ∉ a c') : ∑ c ∈ σ, ∑ e ∈ a c, f e = ∑ e ∈ σ.biUnion a, f e :=
  (sum_biUnion fun c hc c' hc' hn => disjoint_left.2 (hd c hc c' hc' hn)).symm

/-- **the cutoffs**: those of the components and those of the labels away from them are the cutoffs of all labels. -/
theorem cut_eq (Pw : ℝ) : (∏ c ∈ σ, ((∏ u ∈ c.1.fl, (1 - chU Pw (zcl c x (w c)) u)) * ∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU Pw (zcl c x (w c)) u)) * ∏ u ∈ univ \ lab ((P.cmp n sR hB).WW σ), chU Pw x u =
    (∏ u ∈ σ.biUnion (fun c => c.1.fl), (1 - chU Pw (labF P n σ x w) u)) * ∏ u ∈ univ \ σ.biUnion (fun c => c.1.fl), chU Pw (labF P n σ x w) u := by
  have hfl : ∀ c : (P.cmp n sR hB).C, ∀ u ∈ c.1.fl, own u ∈ Wc c := fun c u hu => SbP.fl_WW c.1 hu
  have e1 : ∀ c ∈ σ, (∏ u ∈ c.1.fl, (1 - chU Pw (zcl c x (w c)) u)) * ∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU Pw (zcl c x (w c)) u =
      (∏ u ∈ c.1.fl, (1 - chU Pw (labF P n σ x w) u)) * ∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU Pw (labF P n σ x w) u := by
    intro c hc
    refine congrArg₂ (· * ·) (prod_congr rfl fun u hu => ?_) (prod_congr rfl fun u hu => ?_)
    · unfold chU; rw [zcl_eq hσ x w hc (hfl c u hu)]
    · unfold chU; rw [zcl_eq hσ x w hc ((mem_lab _ u).1 (mem_sdiff.1 hu).1)]
  rw [prod_congr rfl e1, prod_mul_distrib, prod_un hσ (fun c => c.1.fl) (fun u => 1 - chU Pw (labF P n σ x w) u) fun c hc c' hc' hn u hu hu' => hn (W_one hσ hc hc' (hfl c u hu) (hfl c' u hu')),
    prod_un hσ (fun c => lab (c.1.WW g) \ c.1.fl) (fun u => chU Pw (labF P n σ x w) u) fun c hc c' hc' hn u hu hu' => hn (W_one hσ hc hc' ((mem_lab _ u).1 (mem_sdiff.1 hu).1) ((mem_lab _ u).1 (mem_sdiff.1 hu').1)), mul_assoc]
  refine congrArg₂ (· * ·) rfl ?_
  have e2 : ∏ u ∈ univ \ lab ((P.cmp n sR hB).WW σ), chU Pw x u = ∏ u ∈ univ \ lab ((P.cmp n sR hB).WW σ), chU Pw (labF P n σ x w) u := by
    refine prod_congr rfl fun u hu => ?_
    unfold chU
    rw [labF_out x w fun h => (mem_sdiff.1 hu).2 ?_]
    obtain ⟨c, hc, h1⟩ := (mem_HH u).1 h
    exact (mem_lab _ u).2 ((mem_WW _).2 ⟨c, hc, Rc_sub c h1⟩)
  rw [e2, ← prod_union]
  · refine prod_congr ?_ fun _ _ => rfl
    ext u
    simp only [mem_union, mem_biUnion, mem_sdiff, mem_univ, true_and, mem_lab, mem_WW]
    constructor
    · rintro (⟨c, hc, h1, h2⟩ | h1)
      · rintro ⟨c', hc', h3⟩
        exact h2 (W_one hσ hc hc' h1 (hfl c' u h3) ▸ h3)
      · rintro ⟨c', hc', h3⟩
        exact h1 ⟨c', hc', hfl c' u h3⟩
    · intro h1
      by_cases h2 : ∃ c ∈ σ, own u ∈ Wc c
      · obtain ⟨c, hc, h3⟩ := h2
        exact Or.inl ⟨c, hc, h3, fun h4 => h1 ⟨c, hc, h4⟩⟩
      · exact Or.inr h2
  · refine disjoint_left.2 fun u hu hu' => ?_
    obtain ⟨c, hc, h1⟩ := mem_biUnion.1 hu
    exact (mem_sdiff.1 hu').2 ((mem_lab _ u).2 ((mem_WW _).2 ⟨c, hc, (mem_lab _ u).1 (mem_sdiff.1 h1).1⟩))

/-- the density of the removed labels. -/
theorem den_eq (ρ : ℝ) : ∏ c ∈ σ, ∏ q ∈ c.1.RN g.N g.bx g.ρf, (1 + zcl c x (w c) (Sum.inl q) / ρ) = ∏ q ∈ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), (1 + labF P n σ x w (Sum.inl q) / ρ) := by
  refine Eq.trans ?_ (prod_un hσ (fun c => c.1.RN g.N g.bx g.ρf) (fun q => 1 + labF P n σ x w (Sum.inl q) / ρ) fun c hc c' hc' hn q hq hq' => hn (W_one hσ hc hc' (Rc_sub c hq) (Rc_sub c' hq')))
  exact prod_congr rfl fun c hc => prod_congr rfl fun q hq => by rw [zcl_eq hσ x w hc (show own (Sum.inl q : A0Var M) ∈ Wc c from Rc_sub c hq)]

end Lab

end IsP

end

end PaperLean
