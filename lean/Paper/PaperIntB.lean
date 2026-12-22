import PaperIntA

/-!
# The sum over the families of components: `IntSum`, part B: the exponent and the constants
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace IsP

open NewLeanP5 ShipGas

/-- a sum of terms that vanish on a set. -/
theorem sum_out {α : Type} [Fintype α] [DecidableEq α] (T : Finset α) (f : α → ℝ) [DecidablePred fun q => q ∈ T] : ∑ q, (if q ∈ T then 0 else f q) = ∑ q ∈ univ \ T, f q := by
  rw [← sum_sdiff (subset_univ T), sum_eq_zero (s := T) fun q hq => if_pos hq, add_zero]
  exact sum_congr rfl fun q hq => if_neg (mem_sdiff.1 hq).2

section Exp

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}
  {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c)

include hσ

theorem isF : IsFam g (famS P n σ) := (sep_isFam g (P.omS n) sR hB σ).1 hσ

theorem RR_S {h : ℕ} (hh : h ≤ g.N) : RR (famS P n σ) h = σ.biUnion fun c => RR (g := g) {c.1} h := by
  rw [GeP.RR_union (isF hσ) hh]
  exact image_biUnion

theorem HO_S {h : ℕ} (hh : h < g.N) : HO (famS P n σ) h = σ.biUnion fun c => HO (g := g) {c.1} h := by
  rw [GeP.HO_union (isF hσ) hh]
  exact image_biUnion

omit hσ in
/-- the removed cubes contain the removed sites of the unit lattice. -/
theorem RR0_sub (c : (P.cmp n sR hB).C) : (RR (g := g) {c.1} 0 : Finset (Si M)) ⊆ Rc c := by
  rw [GeP.RR_single]
  exact subset_union_left

theorem RR_dis {h : ℕ} (hh : h < g.N) {c c' : (P.cmp n sR hB).C} (hc : c ∈ σ) (hc' : c' ∈ σ) (hn : c ≠ c') {y : Si (side M h)} (hy : y ∈ RR (g := g) {c.1} h) (hy' : y ∈ RR (g := g) {c'.1} h) : False :=
  FsP.RR_disj (isF hσ) hh (mem_image_of_mem _ hc) (mem_image_of_mem _ hc') (fun e => hn (Subtype.ext e)) hy hy'

theorem HO_dis {h : ℕ} (hh : h < g.N) {c c' : (P.cmp n sR hB).C} (hc : c ∈ σ) (hc' : c' ∈ σ) (hn : c ≠ c') {y : Si (side M (h + 1))} (hy : y ∈ HO (g := g) {c.1} h) (hy' : y ∈ HO (g := g) {c'.1} h) : False :=
  FsP.HO_disj (isF hσ) hh (mem_image_of_mem _ hc) (mem_image_of_mem _ hc') (fun e => hn (Subtype.ext e)) hy hy'

/-- the held sites that are not removed before, of a family. -/
theorem HR_S {i : ℕ} (hi : i < g.N) : HO (famS P n σ) i \ RR (famS P n σ) (i + 1) = σ.biUnion fun c => HO (g := g) {c.1} i \ RR (g := g) {c.1} (i + 1) := by
  rw [HO_S hσ hi, RR_S hσ (show i + 1 ≤ g.N by omega)]
  ext q
  simp only [mem_sdiff, mem_biUnion]
  constructor
  · rintro ⟨⟨c, hc, h1⟩, h2⟩
    exact ⟨c, hc, h1, fun h3 => h2 ⟨c, hc, h3⟩⟩
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨⟨c, hc, h1⟩, ?_⟩
    rintro ⟨c', hc', h3⟩
    by_cases hn : c = c'
    · subst hn; exact h2 h3
    · exact HO_dis hσ hi hc hc' hn h1 (UnR.RR_sub_HO _ i h3)

/-- **the terms of the second kind** add up to the terms that were taken out, at all held sites. -/
theorem sum_Vb [LamR] (hup : ∀ c ∈ σ, ∀ i, i < g.N → ∀ q₁ ∈ HO (g := g) {c.1} i, up M (i + 1) q₁ ∈ RR (g := g) {c.1} 0) :
    ∑ c, ∑ q, VbF P n c q σ x w = ∑ i ∈ range g.N, ∑ q₁ ∈ HO (famS P n σ) i \ RR (famS P n σ) (i + 1), (P.Fh 0).tS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) i q₁ := by
  have e1 : ∑ c, ∑ q, VbF P n c q σ x w = ∑ c ∈ σ, ∑ i ∈ range g.N, ∑ q₁ ∈ HO (g := g) {c.1} i \ RR (g := g) {c.1} (i + 1), (P.Fh 0).tS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) i q₁ := by
    rw [← sum_subset (subset_univ σ)]
    · refine sum_congr rfl fun c hc => ?_
      have e2 : ∀ q, VbF P n c q σ x w = ∑ i ∈ range g.N, ∑ q₁ ∈ (HO (g := g) {c.1} i \ RR (g := g) {c.1} (i + 1)).filter (fun q₁ => up M (i + 1) q₁ = q), (P.Fh 0).tS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) i q₁ := by
        intro q
        unfold VbF
        by_cases hq : q ∈ c.1.RN g.N g.bx g.ρf
        · rw [if_pos ⟨hc, hq⟩]
        · rw [if_neg fun h => hq h.2]
          refine (sum_eq_zero fun i hi => ?_).symm
          refine sum_eq_zero fun q₁ hq₁ => ?_
          have h1 := ScP.mem_flt.1 hq₁
          refine absurd ?_ hq
          rw [← h1.2]
          exact RR0_sub c (hup c hc i (mem_range.1 hi) q₁ (mem_sdiff.1 h1.1).1)
      rw [sum_congr rfl fun q _ => e2 q, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      exact sum_fiberwise_of_maps_to (fun q₁ _ => mem_univ (up M (i + 1) q₁)) _
    · intro c _ hc
      refine sum_eq_zero fun q _ => ?_
      unfold VbF
      exact if_neg fun h => hc h.1
  rw [e1, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  refine (sum_un (fun c : (P.cmp n sR hB).C => HO (g := g) {c.1} i \ RR (g := g) {c.1} (i + 1)) (fun q₁ => (P.Fh 0).tS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) i q₁) fun c hc c' hc' hn q hq hq' => HO_dis hσ hi hc hc' hn (mem_sdiff.1 hq).1 (mem_sdiff.1 hq').1).trans ?_
  rw [HR_S hσ hi]

omit hσ in
/-- the second order parts add up to the form. -/
theorem sum_Qq [LamR] (y : A0Var M → ℝ) : ∑ q, P.Qq q y = 1 / 2 * (y ⬝ᵥ (P.HsF *ᵥ y)) := by
  unfold RPar.Qq RPar.HsF
  rw [← mul_sum]
  congr 1
  simp only [dotProduct, mulVec, of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun q _ => by ring

omit hσ in
/-- **the terms of the first kind.** -/
theorem sum_Va [LamR] (hx : ∀ u ∈ (P.cmp n sR hB).HH σ, x u = 0) : ∑ q, VaF P n q σ x w =
    ∑ q ∈ univ \ RR (famS P n σ) 0, ((P.Fh 0).mS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q + (P.Fh 0).WS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q) - ∑ q ∈ univ \ RR (famS P n σ) 0, P.v0 q
      - 1 / 2 * (x ⬝ᵥ (P.HsF *ᵥ x)) - ∑ q ∈ univ \ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), Real.log (1 + x (Sum.inl q) / P.rho) := by
  have hx' : (fun u => if u ∈ (P.cmp n sR hB).HH σ then 0 else x u) = x := funext fun u => by split_ifs with h; exacts [(hx u h).symm, rfl]
  have e0 : ∀ q, VaF P n q σ x w = (if q ∈ RR (famS P n σ) 0 then 0 else ((P.Fh 0).mS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q + (P.Fh 0).WS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q) - P.v0 q) - P.Qq q x -
      if q ∈ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf) then 0 else Real.log (1 + x (Sum.inl q) / P.rho) := by
    intro q
    unfold VaF
    rw [hx']
  rw [sum_congr rfl fun q _ => e0 q, sum_sub_distrib, sum_sub_distrib, sum_Qq]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ rfl) ?_
  · refine Eq.trans ?_ (sum_sub_distrib _ _)
    exact @sum_out (Si (side M 0)) _ _ (RR (famS P n σ) 0) (fun q => ((P.Fh 0).mS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q + (P.Fh 0).WS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q) - P.v0 q) (fun q => Classical.propDecidable _)
  · exact sum_out _ fun q => Real.log (1 + x (Sum.inl q) / P.rho)

omit hσ in
/-- the empty family at the vacuum has the exponent 0. -/
theorem tot_empty [LamR] {L : Local (P.cmp n sR hB)} (hL : ∀ σ x w, L.tot σ x w = ∑ q, VaF P n q σ x w + ∑ c, ∑ q, VbF P n c q σ x w) : L.tot ∅ (fun _ => 0) w = 0 := by
  rw [hL, sum_eq_zero (f := fun c => ∑ q, VbF P n c q ∅ (fun _ => 0) w) fun c _ => sum_eq_zero fun q _ => if_neg fun h => absurd h.1 (notMem_empty c), add_zero]
  have h1 : famS P n (∅ : Finset (P.cmp n sR hB).C) = ∅ := image_empty _
  have h2 : heldF P n (∅ : Finset (P.cmp n sR hB).C) w = fun _ => 0 := by
    funext h
    refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
    · rfl
    · rfl
  have h3 : cfgF P n (∅ : Finset (P.cmp n sR hB).C) (fun _ => 0) w = P.vac0 := by
    have h4 : labF P n (∅ : Finset (P.cmp n sR hB).C) (fun _ => 0) w = 0 := funext fun u => by
      unfold labF
      rw [sum_empty, add_zero, ite_self]
      rfl
    exact congrArg (conf (n := M) (P.p.eh 0) P.rho) h4
  rw [sum_Va (σ := ∅) (fun _ => 0) w fun _ _ => rfl, h1, h2, h3]
  have h4 : (fun _ => 0 : A0Var M → ℝ) ⬝ᵥ (P.HsF *ᵥ fun _ => 0) = 0 := by simp [dotProduct]
  rw [h4]
  have h5 : ∀ q : Si (side M 0), (P.Fh 0).mS ∅ P.vac0 (fun _ => 0) q + (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q = P.v0 q := fun _ => rfl
  simp only [h5, zero_div, add_zero, Real.log_one, sum_const_zero]
  ring

/-- **the exponent of a family.** -/
theorem act_eq [LamR] {κ' Ck γ K Pw : ℝ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K Pw κ' Ck X L E)
    (hup : ∀ c ∈ σ, ∀ i, i < g.N → ∀ q₁ ∈ HO (g := g) {c.1} i, up M (i + 1) q₁ ∈ RR (g := g) {c.1} 0) (hx : ∀ u ∈ (P.cmp n sR hB).HH σ, x u = 0) :
    E.act σ x w = P.q0F + ∑ q ∈ univ \ RR (famS P n σ) 0, ((P.Fh 0).mS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q + (P.Fh 0).WS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q) - ∑ q ∈ univ \ RR (famS P n σ) 0, P.v0 q
      - ∑ q ∈ univ \ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), Real.log (1 + x (Sum.inl q) / P.rho)
      + ∑ i ∈ range g.N, ∑ q₁ ∈ HO (famS P n σ) i \ RR (famS P n σ) (i + 1), (P.Fh 0).tS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) i q₁ := by
  have h1 := Sec6.formula L κ' hσ x w
  rw [tot_empty w hE.tot, hE.tot σ x w, sum_Va x w hx, sum_Vb hσ x w hup, zero_add] at h1
  unfold Expo.act
  rw [hE.q0, hE.Hs, hE.gR, hE.gS, hE.gT]
  linarith

/-! ## the constants -/

/-- the constant of the identity and the Jacobians of the steps are the constants of the coarse sites that are not removed. -/
theorem cst_Ch [LamR] (P : RPar g) (S : Fam g) : (∏ h ∈ range g.N, (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR S h).card)) * P.Cst S g.N 0 = ∏ h ∈ range g.N, ∏ q ∈ univ \ RR S h, P.Ch h q := by
  have h1 : ∀ k h, P.Cst S k h = ∏ i ∈ range k, ∏ q ∈ univ \ RR S (h + i), (Real.pi⁻¹ * (2 * Real.pi) ^ 249 * Real.exp (-P.vS (h + i) q)) := by
    intro k
    induction k with
    | zero => intro h; rfl
    | succ k ih =>
      intro h
      show P.Cst S k (h + 1) * _ = _
      rw [ih (h + 1), prod_range_succ']
      congr 1
      refine prod_congr rfl fun i _ => ?_
      have e : h + 1 + i = h + (i + 1) := by omega
      rw [e]
  rw [h1 g.N 0, ← prod_mul_distrib]
  refine prod_congr rfl fun h _ => ?_
  have e : 0 + h = h := by omega
  rw [e, pow_mul, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  unfold RPar.Ch
  ring

omit hσ in
theorem Ch_pos [LamR] (he : ∀ i, 0 < P.p.eh i) (h : ℕ) (q : Si (side M h)) : 0 < P.Ch h q := by
  unfold RPar.Ch
  have := he (h + 1)
  positivity

omit hσ in
/-- the constant of the exponent. -/
theorem q0_exp [LamR] (P : RPar g) (he : ∀ i, 0 < P.p.eh i) (hr : 0 < P.rho) : Real.exp (-P.q0F) =
    Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (side M g.N))) * (∏ h ∈ range g.N, ∏ q, P.Ch h q) * J0 (P.p.eh 0) P.rho ^ Fintype.card (Cube M) * Real.exp (-∑ q, P.v0 q) := by
  unfold RPar.q0F
  rw [neg_neg]
  refine Real.exp_log (mul_pos (mul_pos (mul_pos (Real.exp_pos _) ?_) ?_) (Real.exp_pos _))
  · exact prod_pos fun h _ => prod_pos fun q _ => Ch_pos (P := P) he h q
  · have h1 := he 0
    have : 0 < J0 (P.p.eh 0) P.rho := by unfold J0; positivity
    positivity

/-- the constants of the removed sites of a family. -/
theorem inv_Ch [LamR] : ∏ c ∈ σ, ∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹ = ∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹ := by
  rw [prod_comm]
  refine prod_congr rfl fun h hh => ?_
  have hh := mem_range.1 hh
  refine (prod_un hσ (fun c : (P.cmp n sR hB).C => RR (g := g) {c.1} h) (fun q => (P.Ch h q)⁻¹) fun c hc c' hc' hn q hq hq' => RR_dis hσ hh hc hc' hn hq hq').trans ?_
  rw [RR_S hσ hh.le]

theorem exp_v0 [LamR] (hN : 0 < g.N) : ∏ c ∈ σ, ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q) = Real.exp (∑ q ∈ RR (famS P n σ) 0, P.v0 q) := by
  refine Eq.trans ?_ (Real.exp_sum _ _).symm
  refine (prod_un hσ (fun c : (P.cmp n sR hB).C => RR (g := g) {c.1} 0) (fun q => Real.exp (P.v0 q)) fun c hc c' hc' hn q hq hq' => RR_dis hσ hN hc hc' hn hq hq').trans ?_
  rw [RR_S hσ hN.le]

end Exp

end IsP

end

end PaperLean
