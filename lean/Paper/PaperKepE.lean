import PaperKepD

/-!
# The integral of what is kept (`KepInt`), part E: the pointwise bound
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

open NewLeanP5 ShipGas

attribute [local implicit_reducible] side

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} (hN : g.N = n + 1) (hσ : (P.cmp n sR hB).Sep σ) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c)

/-- the held variables of a component without the integers. -/
def aw (w : ∀ c, (P.cmp n sR hB).Om c) (c : (P.cmp n sR hB).C) : HA n c.1 := (w c).1.1

/-- the tower over the configuration of a family. -/
def tw [LamR] (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (h : ℕ) : Yy (side M h) := P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ x w) h

include hN hσ

/-- the held scalars of a family at the sites of a component. -/
theorem held_at {c : (P.cmp n sR hB).C} (hc : c ∈ σ) {h : ℕ} (hh : h < g.N) {y : Si (side M (h + 1))} (hy : y ∈ HO (g := g) {c.1} h) : (heldF P n σ w h).1 y = zc (aw w c) h y := by
  show ∑ c' ∈ σ, (gluc n c'.1 (w c').1 h).1 y = _
  rw [sum_eq_single c]
  · rfl
  · intro c' hc' hn
    exact dif_neg fun e => IsP.HO_dis hσ hh hc' hc hn e.2 hy
  · intro h'; exact absurd hc h'

theorem tw_at [LamR] {c : (P.cmp n sR hB).C} (hc : c ∈ σ) {h : ℕ} (hh : h < g.N) {y : Si (side M (h + 1))} (hy : y ∈ HO (g := g) {c.1} h) : (tw σ x w (h + 1)).1 y = zc (aw w c) h y := by
  have h1 : y ∈ HO (famS P n σ) h := by rw [IsP.HO_S hσ hh]; exact mem_biUnion.2 ⟨c, hc, hy⟩
  refine Eq.trans ?_ (held_at hN hσ w hc hh hy)
  exact if_pos h1

/-- the average over a removed coarse site. -/
theorem avz_at [LamR] {c : (P.cmp n sR hB).C} (hc : c ∈ σ) {h : ℕ} (hh : h < g.N) {y : Si (side M h)} (hy : y ∈ RR (g := g) {c.1} h) : avz (n := side M h) (cl (tw σ x w (h + 1)).2) (tw σ x w (h + 1)).1 y = mn (aw w c) h y := by
  have h1 : (tw σ x w (h + 1)).2 = fib (n := side M h) (tw σ x w h).2 (lnk (n := side M h) (TyR.raw P h (famS P n σ) (tw σ x w h) (heldF P n σ w) fun u => P.shf h (famS P n σ) (tw σ x w h) (heldF P n σ w) u + (0 : Lb (side M h) → ℝ) u)) := rfl
  rw [h1]
  refine (FsP.avz_fib (n := side M h) _ _ _ y).trans ?_
  unfold mn
  congr 1
  refine sum_congr rfl fun t _ => ?_
  refine tw_at hN hσ x w hc hh ((UnR.mem_HO_iff _ hh _).2 ?_)
  have h2 : bl (n := side M h) (pt (n := side M h) y t) = y := AvP.bl_pt (n := side M h) y t
  rw [h2]
  exact hy

/-- the exponent of a kernel at a removed coarse site. -/
theorem ker_at [LamR] {c : (P.cmp n sR hB).C} (hc : c ∈ σ) {h : ℕ} (hh : h < g.N) {y : Si (side M h)} (hy : y ∈ RR (g := g) {c.1} h) :
    Real.pi⁻¹ * Real.exp (-(1 / 2) * kerX (n := side M h) (tw σ x w h) (tw σ x w (h + 1)) y) = gk (mn (aw w c) h y) ((tw σ x w h).1 y) := by
  unfold kerX gk
  rw [avz_at hN hσ x w hc hh hy]

omit hN hσ in
/-- on the unit lattice. -/
theorem tw0 [LamR] (y : Si M) : (tw σ x w 0).1 y = ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ) := rfl

/-! ### the products over the components -/

theorem prod_RR (f : ∀ h, Si (side M h) → ℝ) : ∏ h ∈ range g.N, ∏ y ∈ RR (famS P n σ) h, f h y = ∏ c ∈ σ, ∏ h ∈ range g.N, ∏ y ∈ RR (g := g) {c.1} h, f h y := by
  rw [prod_comm]
  refine prod_congr rfl fun h hh => ?_
  have hh := mem_range.1 hh
  rw [IsP.RR_S hσ hh.le]
  refine prod_biUnion fun c hc c' hc' hn => disjoint_left.2 fun y hy hy' => IsP.RR_dis hσ hh hc hc' hn hy hy'

theorem prod_HO (f : Si (side M (n + 1)) → ℝ) : ∏ y ∈ HO (famS P n σ) n, f y = ∏ c ∈ σ, ∏ y ∈ HO (g := g) {c.1} n, f y := by
  rw [IsP.HO_S hσ (by omega)]
  refine prod_biUnion fun c hc c' hc' hn => disjoint_left.2 fun y hy hy' => IsP.HO_dis hσ (by omega) hc hc' hn hy hy'

omit hN in
theorem prod_RN (f : Si M → ℝ) : ∏ y ∈ RNf (famS P n σ), f y = ∏ c ∈ σ, ∏ y ∈ c.1.RN g.N g.bx g.ρf, f y := by
  have h1 : RNf (famS P n σ) = σ.biUnion fun c => c.1.RN g.N g.bx g.ρf := by
    unfold RNf famS
    exact image_biUnion
  rw [h1]
  exact prod_biUnion fun c hc c' hc' hn => disjoint_left.2 fun y hy hy' => hn (IsP.W_one hσ hc hc' (SbP.RN_WW c.1 hy) (SbP.RN_WW c'.1 hy'))

omit hN hσ in
/-- the deep sites are removed. -/
theorem deep_RR (S : Fam g) {h ρ : ℕ} (hp : PavM (g.p h) ρ) (hh : h < g.N) : dpS S h ⊆ RR S h := by
  have h1 : dpS S h = deepS S h := by
    cases h with
    | zero => exact if_pos hh
    | succ h => exact if_pos hh
  rw [h1, UnR.RR_lt S hh]
  unfold deepS
  refine image_subset_image fun y hy => ?_
  by_contra hc
  have h2 := GeP.far_lay hp hc (j := 1) (by norm_num) hy
  rw [MiP.dT_self] at h2
  omega

/-! ### one component -/

section One

omit hσ

omit hN in
/-- the factors in `[0, 1]` may be dropped. -/
theorem prod_drop {α : Type} [DecidableEq α] {T T' : Finset α} (h : T' ⊆ T) (f : α → ℝ) (h0 : ∀ y ∈ T, 0 ≤ f y) (h1 : ∀ y ∈ T, f y ≤ 1) : ∏ y ∈ T, f y ≤ ∏ y ∈ T', f y := by
  rw [← prod_sdiff h]
  have h2 : ∏ y ∈ T \ T', f y ≤ 1 := Finset.prod_le_one₀ (fun y hy => h0 y (mem_sdiff.1 hy).1) fun y hy => h1 y (mem_sdiff.1 hy).1
  have h3 : 0 ≤ ∏ y ∈ T', f y := prod_nonneg fun y hy => h0 y (h hy)
  nlinarith

variable {c : Str g.p} (a : HA n c) (D : ∀ h, Finset (Si (side M h))) (B : ℕ → ℝ) (K e R : ℝ) (v0 : Si M → ℂ)

/-- the value at a removed coarse site of the height `h`. -/
def vl : (h : ℕ) → Si (side M h) → ℂ
  | 0 => v0
  | h + 1 => zc a h

/-- the factors of one component: kernels at the removed coarse sites and the quartic term. -/
theorem one_c [LamR] (hD : ∀ j, j < n → ∀ y ∈ HO (g := g) {c} j, y ∈ D (j + 1) → y ∈ RR (g := g) {c} (j + 1)) (hz : ∀ j, j < n → ∀ y ∈ HO (g := g) {c} j, y ∉ D (j + 1) → ‖zc a j y‖ ≤ B (j + 1)) :
    ENNReal.ofReal ((∏ h ∈ range g.N, ∏ y ∈ RR (g := g) {c} h, gk (mn a h y) (vl a v0 h y)) * ∏ y ∈ HO (g := g) {c} n, qk K e R (zc a n y)) ≤
      (∏ h, fh n c D B K e R h a) * ENNReal.ofReal (∏ y ∈ (RR (g := g) {c} 0).filter (fun y => y ∈ D 0), gk (mn a 0 y) (v0 y)) := by
  have g0 : ∀ m z, 0 ≤ gk m z := gk_nn
  have q0 : ∀ z, 0 ≤ qk K e R z := fun z => (Real.exp_pos _).le
  -- the heights from 1 on
  have h1 : ∀ j ∈ range n, ∏ y ∈ RR (g := g) {c} (j + 1), gk (mn a (j + 1) y) (zc a j y) ≤ ∏ y ∈ HO (g := g) {c} j, ph n c D B a j y := by
    intro j hj
    have hj := mem_range.1 hj
    have h2 : (HO (g := g) {c} j).filter (fun y => y ∈ D (j + 1)) ⊆ RR (g := g) {c} (j + 1) := fun y hy => hD j hj y (mem_filter.1 hy).1 (mem_filter.1 hy).2
    refine (prod_drop h2 _ (fun y _ => g0 _ _) fun y _ => gk_le _ _).trans (le_of_eq ?_)
    rw [prod_filter]
    refine prod_congr rfl fun y hy => ?_
    unfold ph
    by_cases hd : y ∈ D (j + 1)
    · rw [if_pos hd, if_pos hd]
    · rw [if_neg hd, if_neg hd, if_pos (hz j hj y hy hd)]
  have h2 : ∏ y ∈ RR (g := g) {c} 0, gk (mn a 0 y) (v0 y) ≤ ∏ y ∈ (RR (g := g) {c} 0).filter (fun y => y ∈ D 0), gk (mn a 0 y) (v0 y) := prod_drop (filter_subset _ _) _ (fun y _ => g0 _ _) fun y _ => gk_le _ _
  have h3 : ∏ h ∈ range g.N, ∏ y ∈ RR (g := g) {c} h, gk (mn a h y) (vl a v0 h y) = (∏ j ∈ range n, ∏ y ∈ RR (g := g) {c} (j + 1), gk (mn a (j + 1) y) (zc a j y)) * ∏ y ∈ RR (g := g) {c} 0, gk (mn a 0 y) (v0 y) := by
    rw [hN, prod_range_succ']
    rfl
  have p0 : ∀ j y, 0 ≤ ph n c D B a j y := fun j y => by
    unfold ph
    split_ifs
    · exact g0 _ _
    · exact zero_le_one
    · exact le_rfl
  have h4 : ∏ h, fh n c D B K e R h a = ENNReal.ofReal ((∏ j ∈ range n, ∏ y ∈ HO (g := g) {c} j, ph n c D B a j y) * ∏ y ∈ HO (g := g) {c} n, qk K e R (zc a n y)) := by
    have h5 : ∀ h : Fin (n + 1), fh n c D B K e R h a = ENNReal.ofReal (∏ y ∈ HO (g := g) {c} (h : ℕ), if (h : ℕ) < n then ph n c D B a h y else qk K e R (zc a h y)) := fun h => by
      unfold fh
      rw [ENNReal.ofReal_prod_of_nonneg fun y _ => ?_, ← prod_coe_sort (HO (g := g) {c} (h : ℕ))]
      split_ifs
      · exact p0 _ _
      · exact q0 _
    rw [prod_congr rfl fun h _ => h5 h, Fin.prod_univ_eq_prod_range (fun h => ENNReal.ofReal (∏ y ∈ HO (g := g) {c} h, if h < n then ph n c D B a h y else qk K e R (zc a h y))) (n + 1), prod_range_succ,
      ENNReal.ofReal_mul (prod_nonneg fun j _ => prod_nonneg fun y _ => p0 j y), ENNReal.ofReal_prod_of_nonneg fun j _ => prod_nonneg fun y _ => p0 j y]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      simp only [if_pos (mem_range.1 hj)]
    · simp only [if_neg (lt_irrefl n)]
  rw [h4, h3, ← ENNReal.ofReal_mul (mul_nonneg (prod_nonneg fun j _ => prod_nonneg fun y _ => p0 j y) (prod_nonneg fun y _ => q0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 := prod_le_prod₀ (fun j _ => prod_nonneg fun y _ => g0 _ _) h1
  have n1 : 0 ≤ ∏ y ∈ (RR (g := g) {c} 0).filter (fun y => y ∈ D 0), gk (mn a 0 y) (v0 y) := prod_nonneg fun y _ => g0 _ _
  have n2 : 0 ≤ ∏ y ∈ HO (g := g) {c} n, qk K e R (zc a n y) := prod_nonneg fun y _ => q0 _
  have n3 : 0 ≤ ∏ j ∈ range n, ∏ y ∈ HO (g := g) {c} j, ph n c D B a j y := prod_nonneg fun j _ => prod_nonneg fun y _ => p0 j y
  have n4 : 0 ≤ ∏ y ∈ RR (g := g) {c} 0, gk (mn a 0 y) (v0 y) := prod_nonneg fun y _ => g0 _ _
  have h7 := mul_le_mul_of_nonneg_right (mul_le_mul h6 h2 n4 n3) n2
  refine h7.trans (le_of_eq ?_)
  ring

end One

end KeP

end

end PaperLean
