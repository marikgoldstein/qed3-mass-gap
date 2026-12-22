import PaperKepF

/-!
# The integral of what is kept (`KepInt`), part G: the pointwise bound of a family
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

open NewLeanP5 ShipGas

attribute [local implicit_reducible] side

/-- the bound of a component. -/
def Fc [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (n : ℕ) (K : ℝ) (D : ∀ h, Finset (Si (side M h))) (c : Str g.p) (a : HA n c) : ℝ≥0∞ :=
  (∏ h : Fin (n + 1), fh n c D (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h a) * ENNReal.ofReal (2 ^ (c.RN g.N g.bx g.ρf).card)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C}

/-- the removed labels of a component at the deep sites. -/
abbrev Dl (σ : Finset (P.cmp n sR hB).C) (c : (P.cmp n sR hB).C) : Set {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)} := {u | own u.1 ∈ dpS (famS P n σ) 0}

/-- the removed variables from the held variables `v`, the labels `q` at the deep sites, the fixed labels `z`. -/
def wd (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (v : ∀ c : ↥σ, HV n c.1.1) (q : ∀ c : ↥σ, Dl σ c.1 → ℝ) (c : (P.cmp n sR hB).C) : (P.cmp n sR hB).Om c :=
  if hc : c ∈ σ then (v ⟨c, hc⟩, fun u => if hu : u ∈ Dl σ c then q ⟨c, hc⟩ ⟨u, hu⟩ else z c u) else (Classical.arbitrary _, z c)

/-- the labels are in their ranges. -/
def Rg (P : RPar g) (σ : Finset (P.cmp n sR hB).C) (q : ∀ c : ↥σ, Dl σ c.1 → ℝ) : Prop := ∀ (c : ↥σ) (u : Dl σ c.1), (∀ y, u.1.1 = Sum.inl y → -P.rho < q c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q c u ∧ q c u ≤ Real.pi / P.p.eh 0

variable (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (v : ∀ c : ↥σ, HV n c.1.1) (q : ∀ c : ↥σ, Dl σ c.1 → ℝ)

theorem wd_in {c : (P.cmp n sR hB).C} (hc : c ∈ σ) : wd z v q c = (v ⟨c, hc⟩, fun u => if hu : u ∈ Dl σ c then q ⟨c, hc⟩ ⟨u, hu⟩ else z c u) := dif_pos hc

theorem aw_wd (c : ↥σ) : aw (wd z v q) c.1 = (v c).1 := congrArg (fun p => p.1.1) (wd_in z v q c.2)

/-- the products over the deep labels of a component. -/
theorem prod_Dl {β : Type} [CommMonoid β] (c : (P.cmp n sR hB).C) (F : A0Var M → β) : ∏ u ∈ Tl (c.1.RN g.N g.bx g.ρf) (dpS (famS P n σ) 0), F u = ∏ u : Dl σ c, F u.1.1 := by
  symm
  refine prod_nbij (fun u : Dl σ c => u.1.1) (fun u _ => ?_) (fun u _ u' _ h => ?_) (fun u hu => ?_) fun u _ => rfl
  · exact mem_filter.2 ⟨mem_univ _, (IsP.mem_lab _ _).1 u.1.2, u.2⟩
  · exact Subtype.ext (Subtype.ext h)
  · have hu := (mem_filter.1 hu).2
    exact ⟨⟨⟨u, (IsP.mem_lab _ _).2 hu.1⟩, hu.2⟩, mem_univ _, rfl⟩

variable (hN : g.N = n + 1) (hσ : (P.cmp n sR hB).Sep σ) (x : A0Var M → ℝ)

/-- the factors of a component: kernels and quartic term; density of the removed labels; curvature with integers. -/
def Uc [LamR] (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (K : ℝ) (c : (P.cmp n sR hB).C) : ℝ :=
  (∏ h ∈ range g.N, ∏ y ∈ RR (g := g) {c.1} h, gk (mn (aw w c) h y) (vl (aw w c) (fun y => ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ)) h y)) * ∏ y ∈ HO (g := g) {c.1} n, qk K P.p.e₀ (P.p.x₀ / P.p.e₀) (zc (aw w c) n y)
def Vc (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (c : (P.cmp n sR hB).C) : ℝ := ∏ y ∈ c.1.RN g.N g.bx g.ρf, |1 + labF P n σ x w (Sum.inl y) / P.rho|
def Wc3 [LamR] (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (c : (P.cmp n sR hB).C) : ℝ := ∏ r ∈ Pfc n c.1, Real.exp (-(P.ftr n c.1 (cfgF P n σ x w) (w c).1 r ^ 2 / 4))

theorem Uc_nn [LamR] (w : ∀ c, (P.cmp n sR hB).Om c) (K : ℝ) (c : (P.cmp n sR hB).C) : 0 ≤ Uc σ x w K c := mul_nonneg (prod_nonneg fun h _ => prod_nonneg fun y _ => gk_nn _ _) (prod_nonneg fun y _ => (Real.exp_pos _).le)
theorem Vc_nn (w : ∀ c, (P.cmp n sR hB).Om c) (c : (P.cmp n sR hB).C) : 0 ≤ Vc σ x w c := prod_nonneg fun y _ => abs_nonneg _
theorem Wc3_nn [LamR] (w : ∀ c, (P.cmp n sR hB).Om c) (c : (P.cmp n sR hB).C) : 0 ≤ Wc3 σ x w c := prod_nonneg fun y _ => (Real.exp_pos _).le

include hN hσ

theorem kk1 [LamR] (w : ∀ c, (P.cmp n sR hB).Om c) (K : ℝ) : (∏ h ∈ range g.N, ∏ y ∈ RR (famS P n σ) h, Real.pi⁻¹ * Real.exp (-(1 / 2) * kerX (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ x w) h) (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ x w) (h + 1)) y)) *
    Real.exp (-∑ y ∈ HO (famS P n σ) n, (lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ x w) (n + 1)).1 y‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 - K * P.p.e₀ ^ 2 * ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ x w) (n + 1)).1 y‖ ^ 2)) = ∏ c ∈ σ, Uc σ x w K c := by
  unfold Uc
  rw [prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [prod_RR hN hσ]
    refine prod_congr rfl fun c hc => prod_congr rfl fun h hh => prod_congr rfl fun y hy => ?_
    have hh := mem_range.1 hh
    refine (ker_at hN hσ x w hc hh hy).trans ?_
    congr 1
    cases h with
    | zero => rfl
    | succ h => exact tw_at hN hσ x w hc (by omega) (UnR.RR_sub_HO _ h hy)
  · rw [← sum_neg_distrib, Real.exp_sum, prod_HO hN hσ]
    refine prod_congr rfl fun c hc => prod_congr rfl fun y hy => ?_
    have h1 := tw_at hN hσ x w hc (by omega) hy
    unfold tw at h1
    rw [h1]
    rfl

omit hN hσ in
theorem kk3 [LamR] (w : ∀ c, (P.cmp n sR hB).Om c) : Real.exp (-∑ c ∈ σ, ∑ r ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ x w) (w c).1 r ^ 2 / 4) = ∏ c ∈ σ, Wc3 σ x w c := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun c _ => ?_
  unfold Wc3
  rw [← sum_neg_distrib, Real.exp_sum]

omit hN in
theorem kk4 (w : ∀ c, (P.cmp n sR hB).Om c) : ∏ y ∈ RNf (famS P n σ), (1 + labF P n σ x w (Sum.inl y) / P.rho) ≤ ∏ c ∈ σ, Vc σ x w c := by
  unfold Vc
  rw [← prod_RN hσ fun y => |1 + labF P n σ x w (Sum.inl y) / P.rho|, ← abs_prod]
  exact le_abs_self _

theorem kep_le [LamR] (w : ∀ c, (P.cmp n sR hB).Om c) (K : ℝ) (hO : P.OKw K (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ x w) ∧ P.OKz K (famS P n σ) (cfgF P n σ x w)) :
    kepF P n σ x w K ≤ (∏ c ∈ σ, Uc σ x w K c * Vc σ x w c) * ∏ c ∈ σ, Wc3 σ x w c := by
  have e1 : kepF P n σ x w K = (∏ c ∈ σ, Uc σ x w K c) * (∏ c ∈ σ, Wc3 σ x w c) * ∏ y ∈ RNf (famS P n σ), (1 + labF P n σ x w (Sum.inl y) / P.rho) := by
    unfold kepF
    simp only [if_pos hO, mul_one]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (kk1 hN hσ x w K) (kk3 x w)) rfl
  rw [e1, prod_mul_distrib]
  have := mul_le_mul_of_nonneg_left (kk4 hσ x w) (mul_nonneg (prod_nonneg fun c (_ : c ∈ σ) => Uc_nn (σ := σ) x w K c) (prod_nonneg fun c (_ : c ∈ σ) => Wc3_nn (σ := σ) x w c))
  refine this.trans (le_of_eq ?_)
  ring

omit hN in
theorem lab_wd (c : ↥σ) (u : Dl σ c.1) : labF P n σ x (wd z v q) u.1.1 = q c u := by
  rw [IsP.labF_in hσ x (wd z v q) c.2 u.1.2, wd_in z v q c.2]
  exact dif_pos u.2

/-- one component. -/
theorem comp_le [LamR] {K : ℝ} (hpav : ∀ h, h < g.N → ∃ ρ, PavM (g.p h) ρ) (he : ∀ i, 0 < P.p.eh i) (he1 : ∀ i, i ≤ g.N → P.p.eh i ≤ 1) (hx : ∀ i, 0 < P.p.xh i) (hx1 : ∀ i, P.p.xh i ≤ 1) (hρ : 0 < P.rho)
    (hz2 : ∀ y₀ : Yy (side M 0), ∀ y, P.p.cndX 0 (2 * K * P.pk 1) y₀ y → ‖y₀.1 y‖ ≤ 2 * P.rho) (hR : Rg P σ q)
    (hO : P.OKw K (famS P n σ) (heldF P n σ (wd z v q)) g.N 0 (cfgF P n σ x (wd z v q)) ∧ P.OKz K (famS P n σ) (cfgF P n σ x (wd z v q))) (c : ↥σ) :
    ENNReal.ofReal (Uc σ x (wd z v q) K c.1 * Vc σ x (wd z v q) c.1) ≤ Fc P n K (dpS (famS P n σ)) c.1.1 (v c).1 * ∏ u : Dl σ c.1, ENNReal.ofReal (gl P (v c).1 u.1.1 (q c u)) := by
  have h0N : 0 < g.N := by omega
  have hc := c.2
  have a1 : aw (wd z v q) c.1 = (v c).1 := aw_wd z v q c
  have c1 : ∀ j, j < n → ∀ y ∈ HO (g := g) {c.1.1} j, y ∈ dpS (famS P n σ) (j + 1) → y ∈ RR (g := g) {c.1.1} (j + 1) := fun j hj y hy hd => by
    obtain ⟨ρ, hp⟩ := hpav (j + 1) (by omega)
    have h2 := deep_RR (famS P n σ) hp (by omega) hd
    rw [IsP.RR_S hσ (by omega)] at h2
    obtain ⟨c', hc', h3⟩ := mem_biUnion.1 h2
    have h4 : c' = c.1 := by
      by_contra hn
      exact IsP.HO_dis hσ (show j < g.N by omega) hc' hc hn (UnR.RR_sub_HO _ j h3) hy
    rw [← h4]; exact h3
  have c2 : ∀ j, j < n → ∀ y ∈ HO (g := g) {c.1.1} j, y ∉ dpS (famS P n σ) (j + 1) → ‖zc (v c).1 j y‖ ≤ Bd P K (j + 1) := fun j hj y hy hd => by
    have h2 : y ∈ HO (famS P n σ) j := by rw [IsP.HO_S hσ (by omega)]; exact mem_biUnion.2 ⟨c.1, hc, hy⟩
    have h3 := okw_bd (famS P n σ) (heldF P n σ (wd z v q)) he he1 hx hx1 g.N 0 (by omega) _ hO.1 j (Nat.zero_le _) (by omega) y h2 hd
    rw [held_at hN hσ (wd z v q) hc (by omega) hy, a1] at h3
    exact h3
  have c3 : ∀ y ∈ c.1.1.RN g.N g.bx g.ρf, y ∈ dpS (famS P n σ) 0 → y ∈ (RR (g := g) {c.1.1} 0 : Finset (Si M)) := fun y hy hd => by
    obtain ⟨ρ, hp⟩ := hpav 0 h0N
    have h2 := deep_RR (famS P n σ) hp h0N hd
    rw [IsP.RR_S hσ h0N.le] at h2
    obtain ⟨c', hc', h3⟩ := mem_biUnion.1 h2
    obtain rfl := IsP.W_one hσ hc' hc (SbP.RN_WW c'.1 (IsP.RR0_sub c' h3)) (SbP.RN_WW c.1.1 hy)
    exact h3
  have c4 : ∀ u : A0Var M, own u ∈ c.1.1.RN g.N g.bx g.ρf → own u ∈ dpS (famS P n σ) 0 → (∀ y, u = Sum.inl y → -P.rho < labF P n σ x (wd z v q) u) ∧ ∀ b, u = Sum.inr b → -(Real.pi / P.p.eh 0) < labF P n σ x (wd z v q) u ∧ labF P n σ x (wd z v q) u ≤ Real.pi / P.p.eh 0 := fun u hu hd => by
    have h2 : u ∈ lab (c.1.1.RN g.N g.bx g.ρf) := (IsP.mem_lab _ _).2 hu
    have e2 := lab_wd z v q hσ x c ⟨⟨u, h2⟩, hd⟩
    have h3 := hR c ⟨⟨u, h2⟩, hd⟩
    rw [← e2] at h3
    exact h3
  have c5 : ∀ y ∈ c.1.1.RN g.N g.bx g.ρf, y ∉ dpS (famS P n σ) 0 → |1 + labF P n σ x (wd z v q) (Sum.inl y) / P.rho| ≤ 2 := fun y hy hd => by
    have h2 : y ∈ (famS P n σ).biUnion fun c => ovR 0 c := mem_biUnion.2 ⟨c.1.1, mem_image_of_mem _ hc, mem_filter.2 ⟨mem_univ _, hy⟩⟩
    have h3 := hz2 _ y (hO.2.1 y h2 hd)
    have h4 : ‖(cfgF P n σ x (wd z v q)).1 y‖ = |P.rho + labF P n σ x (wd z v q) (Sum.inl y)| := Complex.norm_real _
    rw [h4] at h3
    have h5 : 1 + labF P n σ x (wd z v q) (Sum.inl y) / P.rho = (P.rho + labF P n σ x (wd z v q) (Sum.inl y)) / P.rho := by field_simp
    rw [h5, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    exact h3
  have b1 := one_c hN (v c).1 (dpS (famS P n σ)) (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) (fun y => ((P.rho + labF P n σ x (wd z v q) (Sum.inl y) : ℝ) : ℂ)) (c := c.1.1) c1 c2
  have b2 := lab_c hρ (v c).1 (c.1.1.RN g.N g.bx g.ρf) (dpS (famS P n σ) 0) (RR (g := g) {c.1.1} 0) c3 (labF P n σ x (wd z v q)) c4 c5
  have b3 : 0 ≤ ∏ y ∈ (RR (g := g) {c.1.1} 0).filter (fun y => y ∈ dpS (famS P n σ) 0), gk (mn (v c).1 0 y) ((P.rho + labF P n σ x (wd z v q) (Sum.inl y) : ℝ) : ℂ) := prod_nonneg fun y _ => gk_nn _ _
  have b4 : ENNReal.ofReal (Uc σ x (wd z v q) K c.1) ≤ (∏ h : Fin (n + 1), fh n c.1.1 (dpS (famS P n σ)) (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h (v c).1) * ENNReal.ofReal (∏ y ∈ (RR (g := g) {c.1.1} 0).filter (fun y => y ∈ dpS (famS P n σ) 0), gk (mn (v c).1 0 y) ((P.rho + labF P n σ x (wd z v q) (Sum.inl y) : ℝ) : ℂ)) := by
    unfold Uc
    rw [a1]
    exact b1
  rw [ENNReal.ofReal_mul (Uc_nn x _ K c.1)]
  refine (mul_le_mul_left b4 _).trans ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul b3]
  have b5 : (∏ y ∈ (RR (g := g) {c.1.1} 0).filter (fun y => y ∈ dpS (famS P n σ) 0), gk (mn (v c).1 0 y) ((P.rho + labF P n σ x (wd z v q) (Sum.inl y) : ℝ) : ℂ)) * Vc σ x (wd z v q) c.1 ≤ 2 ^ (c.1.1.RN g.N g.bx g.ρf).card * ∏ u ∈ Tl (c.1.1.RN g.N g.bx g.ρf) (dpS (famS P n σ) 0), gl P (v c).1 u (labF P n σ x (wd z v q) u) := by
    rw [mul_comm]; exact b2
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal b5) _).trans (le_of_eq ?_)
  unfold Fc
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun u _ => gl_nn hρ _ _ _, prod_Dl c.1 fun u => ENNReal.ofReal (gl P (v c).1 u (labF P n σ x (wd z v q) u)), mul_assoc]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (prod_congr rfl fun u _ => ?_))
  rw [lab_wd z v q hσ x c u]

/-- **the pointwise bound.** -/
theorem ptw [LamR] {K : ℝ} (hpav : ∀ h, h < g.N → ∃ ρ, PavM (g.p h) ρ) (he : ∀ i, 0 < P.p.eh i) (he1 : ∀ i, i ≤ g.N → P.p.eh i ≤ 1) (hx : ∀ i, 0 < P.p.xh i) (hx1 : ∀ i, P.p.xh i ≤ 1) (hρ : 0 < P.rho)
    (hz2 : ∀ y₀ : Yy (side M 0), ∀ y, P.p.cndX 0 (2 * K * P.pk 1) y₀ y → ‖y₀.1 y‖ ≤ 2 * P.rho) :
    ENNReal.ofReal (if Rg P σ q then kepF P n σ x (wd z v q) K else 0) ≤
      (∏ c : ↥σ, (Fc P n K (dpS (famS P n σ)) c.1.1 (v c).1 * ∏ u : Dl σ c.1, ENNReal.ofReal (gl P (v c).1 u.1.1 (q c u)))) *
        ∏ c : ↥σ, ∏ r : {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1}, ENNReal.ofReal (Real.exp (-(P.ftr n c.1.1 (cfgF P n σ x (wd z v q)) (v c) r.1 ^ 2 / 4))) := by
  by_cases hR : Rg P σ q
  swap
  · rw [if_neg hR, ENNReal.ofReal_zero]; exact bot_le
  rw [if_pos hR]
  by_cases hO : P.OKw K (famS P n σ) (heldF P n σ (wd z v q)) g.N 0 (cfgF P n σ x (wd z v q)) ∧ P.OKz K (famS P n σ) (cfgF P n σ x (wd z v q))
  swap
  · have : kepF P n σ x (wd z v q) K = 0 := by unfold kepF; simp only [if_neg hO, mul_zero, zero_mul]
    rw [this, ENNReal.ofReal_zero]; exact bot_le
  refine (ENNReal.ofReal_le_ofReal (kep_le hN hσ x (wd z v q) K hO)).trans ?_
  rw [ENNReal.ofReal_mul (prod_nonneg fun c _ => mul_nonneg (Uc_nn x _ K c) (Vc_nn x _ c)), ENNReal.ofReal_prod_of_nonneg fun c _ => mul_nonneg (Uc_nn x _ K c) (Vc_nn x _ c), ENNReal.ofReal_prod_of_nonneg fun c _ => Wc3_nn x _ c, ← prod_coe_sort σ, ← prod_coe_sort σ]
  refine mul_le_mul' (prod_le_prod' fun c _ => comp_le z v q hN hσ x hpav he he1 hx hx1 hρ hz2 hR hO c) (le_of_eq (prod_congr rfl fun c _ => ?_))
  unfold Wc3
  rw [ENNReal.ofReal_prod_of_nonneg fun r _ => (Real.exp_pos _).le, ← prod_coe_sort (Pfc n c.1.1)]
  refine prod_congr rfl fun r _ => ?_
  have e3 : (wd z v q c.1).1 = v c := congrArg Prod.fst (wd_in z v q c.2)
  rw [e3]

end KeP

end

end PaperLean
