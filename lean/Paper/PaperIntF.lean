import PaperIntE
import PaperOneStrProof
import PaperVertProof

/-!
# The sum over the families of components: `IntSum`, part F: the integral of one family
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace IsP

open NewLeanP5 ShipGas

section Fam

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

/-- the numbers of the unit lattice that are used. -/
structure Nums (P : RPar g) (K : ℝ) : Prop where
  e_pos : 0 < P.p.eh 0
  r_pos : 0 < P.rho
  Pw_one : 1 ≤ P.Pw
  Pw_le : 4 * P.Pw ≤ 2 * K * P.pk 1
  sm : P.p.xh 0 + P.p.eh 0 * P.Pw ≤ 1
  sq : Real.sqrt (P.p.eh 0) ≤ P.p.xh 0
  Pw_r : P.Pw < P.rho
  Pw_pi : P.Pw < Real.pi / P.p.eh 0
  s_le : P.s 0 + 1 ≤ g.ρw

/-- the identity (C0) at the held data of a family where no region factor vanishes. -/
theorem idC_of [LamR] (hQ : Nums P K) (hN0 : 0 < g.N) {S : Fam g} (hS : IsFam g S)
    (hheld : ∀ (y : Yy (side M 0)) (w : ∀ c : ↥S, HV n c.1), (∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ S, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS S 0) → P.cdc 0 (2 * K * P.pk 1) y e) →
      (∀ c : ↥S, P.Rgc n c.1 y (w c) K X ≠ 0) → P.OKw K S (glu n S w) g.N 0 y ∧ P.OKz K S y)
    (hstart : ∀ (w : Wd M) (z : A0Var M → ℝ), (∀ u, u ∉ S.biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ P.Pw) → P.OKw K S w g.N 0 (conf (P.p.eh 0) P.rho z) → P.OKz K S (conf (P.p.eh 0) P.rho z) → P.IdC 0 S w (conf (P.p.eh 0) P.rho z))
    (z : A0Var M → ℝ) (hr : ∀ q, -P.rho < z (Sum.inl q)) (hz : ∀ u, u ∉ S.biUnion (fun c => lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ P.Pw) (w : ∀ c : ↥S, HV n c.1) (hR : ∀ c : ↥S, P.Rgc n c.1 (conf (P.p.eh 0) P.rho z) (w c) K X ≠ 0) :
    P.IdC 0 S (glu n S w) (conf (P.p.eh 0) P.rho z) := by
  suffices hnear : ∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ S, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS S 0) → P.cdc 0 (2 * K * P.pk 1) (conf (P.p.eh 0) P.rho z) e by
    obtain ⟨h1, h2⟩ := hheld (conf (P.p.eh 0) P.rho z) w hnear hR
    exact hstart _ z hz h1 h2
  intro e _ hd
  by_cases hc : ∃ c ∈ S, ¬ Disjoint (crn e) (ovR 0 c)
  · obtain ⟨c, hc, h3⟩ := hc
    have h4 := hR ⟨c, hc⟩
    rw [Rgc_eq] at h4
    have h5 := right_ne_zero_of_mul h4
    have h6 : P.uC c (conf (P.p.eh 0) P.rho z) K ≠ 0 := by
      intro h7
      exact h5 (by rw [h7, mul_zero, Complex.ofReal_zero])
    unfold RPar.uC at h6
    have h8 := (ite_ne_right_iff.1 h6).1
    refine h8 e (disjoint_left.2 fun q hq hq' => disjoint_left.1 hd hq ?_) h3
    have h9 : dpS S 0 = deepS S 0 := if_pos hN0
    rw [h9]
    exact (FsP.Dps_fam hS hN0 q).2 ⟨c, hc, hq'⟩
  · push Not at hc
    refine FsP.small_cdc hQ.e_pos hQ.Pw_one hQ.Pw_le hQ.sm hQ.sq z hr e fun q hq => ?_
    have h3 : ∀ u : A0Var M, own u = q → |z u| ≤ P.Pw := fun u hu => hz u fun h4 => by
      obtain ⟨c, hc', h5⟩ := mem_biUnion.1 h4
      have h6 : (q : Si (side M 0)) ∈ ovR 0 c := (FsP.mem_ovR0 c q).2 (by rw [← hu]; exact (mem_lab _ u).1 h5)
      exact disjoint_left.1 (hc c hc') hq h6
    exact ⟨h3 (Sum.inl q) rfl, fun μ => h3 (Sum.inr (q, μ)) rfl⟩

variable {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ)

/-- the removed labels of a component. -/
abbrev Tc (c : ↥σ) : Finset (A0Var M) := lab (c.1.1.RN g.N g.bx g.ρf)

theorem ht1 : ∀ u, u ∉ univ \ (P.cmp n sR hB).HH σ → ∃ c : ↥σ, u ∈ Tc c := fun u hu => by
  have h1 : u ∈ (P.cmp n sR hB).HH σ := by by_contra h; exact hu (mem_sdiff.2 ⟨mem_univ _, h⟩)
  obtain ⟨c, hc, h2⟩ := (mem_HH u).1 h1
  exact ⟨⟨c, hc⟩, (mem_lab _ u).2 h2⟩
theorem ht2 : ∀ c : ↥σ, ∀ u ∈ Tc c, u ∉ univ \ (P.cmp n sR hB).HH σ := fun c u hu h => (mem_sdiff.1 h).2 ((mem_HH u).2 ⟨c.1, c.2, (mem_lab _ u).1 hu⟩)
include hσ in
theorem ht3 : ∀ (c c' : ↥σ) u, u ∈ Tc c → u ∈ Tc c' → c = c' := fun c c' u h h' => Subtype.ext (W_one hσ c.2 c'.2 (Rc_sub c.1 ((mem_lab _ u).1 h)) (Rc_sub c'.1 ((mem_lab _ u).1 h')))

/-- the regrouping for a family. -/
def TF : (↥(univ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, HV n c.1.1 × RLb (g := g) c.1.1) ≃ᵐ (A0Var M → ℝ) × (∀ c : ↥σ, HV n c.1.1) := Tb (H := fun c : ↥σ => HV n c.1.1) ht1 ht2 (ht3 hσ)

theorem TF_lab (p : (↥(univ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, HV n c.1.1 × RLb (g := g) c.1.1)) :
    labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2) = (TF hσ p).1 := by
  funext u
  have h0 : (TF hσ p).1 = T3b ht1 ht2 (ht3 hσ) (p.1, fun c => (p.2 c).2) := rfl
  rw [h0]
  by_cases hu : u ∈ univ \ (P.cmp n sR hB).HH σ
  · rw [labF_out _ _ (mem_sdiff.1 hu).2, T3b_O ht1 ht2 (ht3 hσ) _ ⟨u, hu⟩]
    exact dif_pos hu
  · obtain ⟨c, hc⟩ := ht1 u hu
    rw [T3b_T ht1 ht2 (ht3 hσ) _ c ⟨u, hc⟩, labF_in hσ _ _ c.2 hc, extw_mem p.2 c.2]

theorem TF_snd (p : (↥(univ \ (P.cmp n sR hB).HH σ) → ℝ) × (∀ c : ↥σ, HV n c.1.1 × RLb (g := g) c.1.1)) (c : ↥σ) : (TF hσ p).2 c = (p.2 c).1 := rfl

theorem rgR_meas (c : Str g.p) : MeasurableSet (P.rgR c) := by
  have h : P.rgR c = ⋂ u : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)}, {x | (∀ y, u.1 = Sum.inl y → -P.rho < x u) ∧ ∀ b, u.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < x u ∧ x u ≤ Real.pi / P.p.eh 0} := by
    ext x; simp only [RPar.rgR, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iInter fun u => ?_
  have hm := measurable_pi_apply (X := fun _ : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)} => ℝ) u
  rcases hu : u.1 with y | b
  · refine (congrArg MeasurableSet ?_).mpr (measurableSet_lt measurable_const hm : MeasurableSet {x : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)} → ℝ | -P.rho < x u})
    ext x
    exact ⟨fun h => h.1 y rfl, fun h => ⟨fun _ _ => h, fun b hb => (by cases hb)⟩⟩
  · refine (congrArg MeasurableSet ?_).mpr ((measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const) : MeasurableSet ({x : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)} → ℝ | -(Real.pi / P.p.eh 0) < x u} ∩ {x | x u ≤ Real.pi / P.p.eh 0}))
    ext x
    exact ⟨fun h => h.2 b rfl, fun h => ⟨fun y hy => (by cases hy), fun _ _ => h⟩⟩

/-- the labels whose removed part lies in the ranges. -/
def RHs (σ : Finset (P.cmp n sR hB).C) : Set (A0Var M → ℝ) := {y | ∀ c : ↥σ, (fun u : {u // u ∈ Tc c} => y u.1) ∈ P.rgR c.1.1}

theorem mp_TF : MeasurePreserving (TF hσ) ((volume : Measure (↥(univ \ (P.cmp n sR hB).HH σ) → ℝ)).prod (volume : Measure (∀ c : ↥σ, (P.cmp n sR hB).Om c.1)))
    (((volume : Measure (A0Var M → ℝ)).restrict (RHs σ)).prod (Measure.pi fun c : ↥σ => mHV n c.1.1)) :=
  mp_Tb (H := fun c : ↥σ => HV n c.1.1) ht1 ht2 (ht3 hσ) (fun c => mHV n c.1.1) (fun c => P.rgR c.1.1) fun c => rgR_meas c.1.1

theorem range_sub : rangeL (n := M) (P.p.eh 0) P.rho ⊆ RHs σ := fun y hy c u => ⟨fun q hq => by have h := hy.1 q; rw [← hq] at h; exact h, fun b hb => by have h := hy.2 b; rw [← hb] at h; exact h⟩

end Fam

end IsP

end

end PaperLean
