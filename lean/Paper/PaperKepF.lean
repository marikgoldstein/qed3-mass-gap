import PaperKepE

/-!
# The integral of what is kept (`KepInt`), part F: what the conditions give, the removed labels
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

open NewLeanP5 ShipGas

attribute [local implicit_reducible] side

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

/-- the bound of a held site that is not deep. -/
def Bd (P : RPar g) (K : ℝ) (i : ℕ) : ℝ := (1 + K ^ 4 * P.pk i) / P.p.eh i

theorem Bd_nn (K : ℝ) (i : ℕ) (he : 0 < P.p.eh i) : 0 ≤ Bd P K i := by
  unfold Bd RPar.pk
  have : 0 ≤ P.LL i ^ 8 := by positivity
  positivity

theorem cndX_le {i : ℕ} {t : ℝ} {Y : Yy (side M i)} {x : Si (side M i)} (he : 0 < P.p.eh i) (he1 : P.p.eh i ≤ 1) (hx : 0 < P.p.xh i) (hx1 : P.p.xh i ≤ 1) (ht : 0 ≤ t) (h : P.p.cndX i t Y x) : ‖Y.1 x‖ ≤ (1 + t) / P.p.eh i := by
  have hs : 0 < Real.sqrt (P.p.eh i) := Real.sqrt_pos.2 he
  have hs1 : P.p.eh i ≤ Real.sqrt (P.p.eh i) := by
    have h1 := Real.sq_sqrt he.le
    have h2 : Real.sqrt (P.p.eh i) ≤ 1 := Real.sqrt_le_one.2 he1
    nlinarith
  rw [le_div_iff₀ he]
  unfold Par.cndX at h
  split_ifs at h with hc
  · have h1 : ‖Y.1 x‖ - P.p.xh i / P.p.eh i ≤ t / P.p.xh i := by
      rw [le_div_iff₀ hx, mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hx.le).trans h
    have h2 : t / P.p.xh i * P.p.eh i ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hx]
      exact mul_le_mul_of_nonneg_left (hs1.trans hc) ht
    have h3 : P.p.xh i / P.p.eh i * P.p.eh i = P.p.xh i := div_mul_cancel₀ _ he.ne'
    nlinarith
  · have h1 : ‖Y.1 x‖ * P.p.eh i ≤ Real.sqrt (P.p.eh i) * ‖Y.1 x‖ := by nlinarith [norm_nonneg (Y.1 x)]
    linarith

/-- **the held scalars at the sites that are not deep are bounded.** -/
theorem okw_bd [LamR] {K : ℝ} (S : Fam g) (W : Wd M) (he : ∀ i, 0 < P.p.eh i) (he1 : ∀ i, i ≤ g.N → P.p.eh i ≤ 1) (hx : ∀ i, 0 < P.p.xh i) (hx1 : ∀ i, P.p.xh i ≤ 1) :
    ∀ (m h : ℕ), m + h = g.N → ∀ y : Yy (side M h), P.OKw K S W m h y → ∀ j, h ≤ j → j + 1 < g.N → ∀ z ∈ HO S j, z ∉ dpS S (j + 1) → ‖(W j).1 z‖ ≤ Bd P K (j + 1) := by
  intro m
  induction m with
  | zero => intro h hm y _ j h1 h2; omega
  | succ m ih =>
    intro h hm y hO j h1 h2 z hz hd
    unfold RPar.OKw at hO
    obtain ⟨_, _, h3, h4⟩ := hO
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · have q1 : Disjoint (ste (Sum.inl z : El (side M h))) (dpS S (h + 1)) := by
        rw [disjoint_left]
        intro z' hz'
        rw [mem_singleton.1 hz']
        exact hd
      have q2 : ¬ (if h + 1 < g.N then ¬ Disjoint (ste (Sum.inl z : El (side M h))) (dpS S (h + 1)) else (Sum.inl z : El (side M h)) ∈ ((Str.joinF S).t h).1 ∨ ¬ Disjoint (ste (Sum.inl z : El (side M h))) (RR S (h + 1))) := by
        rw [if_pos h2, not_not]; exact q1
      have h5 := h3 (Sum.inl z) (fun z' hz' => by rw [mem_singleton.1 hz']; exact hz) q2 (fun y₁ hc => by cases hc)
      have h6 : P.p.cndX (h + 1) (K ^ 4 * P.pk (h + 1)) (P.cn h S y W 0) z := h5
      have q3 : 0 ≤ P.pk (h + 1) := by unfold RPar.pk; positivity
      have h7 := cndX_le (he _) (he1 _ h2.le) (hx _) (hx1 _) (by positivity) h6
      have h8 : (P.cn h S y W 0).1 z = (W h).1 z := if_pos hz
      rw [h8] at h7
      exact h7
    · exact ih (h + 1) (by omega) _ h4 j h1 h2 z hz hd

/-! ## the removed labels of a component -/

section Labs

variable {n : ℕ} {c : Str g.p}

/-- the factor of a removed label at a deep site. -/
def gl (P : RPar g) (a : HA n c) (u : A0Var M) (s : ℝ) : ℝ := match u with
  | Sum.inl y => g0 P.rho (mn a 0 y) s
  | Sum.inr _ => if -(Real.pi / P.p.eh 0) < s ∧ s ≤ Real.pi / P.p.eh 0 then 1 else 0

/-- the integral over it. -/
def Gl (P : RPar g) (a : HA n c) (u : A0Var M) : ℝ≥0∞ := match u with
  | Sum.inl y => G0 P.rho (mn a 0 y)
  | Sum.inr _ => ENNReal.ofReal (2 * Real.pi / P.p.eh 0)

theorem gl_nn (hρ : 0 < P.rho) (a : HA n c) (u : A0Var M) (s : ℝ) : 0 ≤ gl P a u s := by
  rcases u with y | b
  · exact g0_nn hρ _ _
  · show 0 ≤ ite _ _ _
    split_ifs <;> norm_num

theorem gl_ms (a : HA n c) (u : A0Var M) : Measurable (gl P a u) := by
  rcases u with y | b
  · exact (g0_ms P.rho).comp measurable_prodMk_left
  · exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const

theorem gl_int (he : 0 < P.p.eh 0) (a : HA n c) (u : A0Var M) : ∫⁻ s : ℝ, ENNReal.ofReal (gl P a u s) ≤ Gl P a u := by
  rcases u with y | b
  · exact le_rfl
  · have h1 : ∀ s : ℝ, ENNReal.ofReal (gl P a (Sum.inr b) s) = (Set.Ioc (-(Real.pi / P.p.eh 0)) (Real.pi / P.p.eh 0)).indicator (fun _ => 1) s := fun s => by
      show ENNReal.ofReal (ite _ _ _) = _
      by_cases h : -(Real.pi / P.p.eh 0) < s ∧ s ≤ Real.pi / P.p.eh 0
      · rw [if_pos h, Set.indicator_of_mem (show s ∈ Set.Ioc _ _ from h), ENNReal.ofReal_one]
      · rw [if_neg h, Set.indicator_of_notMem (show s ∉ Set.Ioc _ _ from h), ENNReal.ofReal_zero]
    rw [lintegral_congr h1, lintegral_indicator_const measurableSet_Ioc, one_mul, Real.volume_Ioc]
    show _ ≤ ENNReal.ofReal _
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring

/-- the removed labels at the deep sites of a set of cubes. -/
def Tl (R D0 : Finset (Si M)) : Finset (A0Var M) := univ.filter fun u => own u ∈ R ∧ own u ∈ D0

theorem prod_Tl {β : Type} [CommMonoid β] (R D0 : Finset (Si M)) (F : A0Var M → β) : ∏ u ∈ Tl R D0, F u = (∏ y ∈ R.filter (fun y => y ∈ D0), F (Sum.inl y)) * ∏ b ∈ univ.filter (fun b : Bo M => b.1 ∈ R ∧ b.1 ∈ D0), F (Sum.inr b) := by
  unfold Tl
  rw [prod_filter]
  have h1 : (∏ u : A0Var M, if own u ∈ R ∧ own u ∈ D0 then F u else 1) = (∏ y : Si M, if y ∈ R ∧ y ∈ D0 then F (Sum.inl y) else 1) * ∏ b : Bo M, if b.1 ∈ R ∧ b.1 ∈ D0 then F (Sum.inr b) else 1 := Fintype.prod_sum_type _
  rw [h1, ← prod_filter, ← prod_filter]
  congr 1
  refine prod_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_univ, true_and]

/-- **the density of the removed labels and the kernels at the deep sites of the unit lattice.** -/
theorem lab_c (hρ : 0 < P.rho) (a : HA n c) (R D0 R0 : Finset (Si M)) (hR0 : ∀ y ∈ R, y ∈ D0 → y ∈ R0) (s : A0Var M → ℝ) (h1 : ∀ u, own u ∈ R → own u ∈ D0 → (∀ y, u = Sum.inl y → -P.rho < s u) ∧ ∀ b, u = Sum.inr b → -(Real.pi / P.p.eh 0) < s u ∧ s u ≤ Real.pi / P.p.eh 0)
    (h2 : ∀ y ∈ R, y ∉ D0 → |1 + s (Sum.inl y) / P.rho| ≤ 2) :
    (∏ y ∈ R, |1 + s (Sum.inl y) / P.rho|) * ∏ y ∈ R0.filter (fun y => y ∈ D0), gk (mn a 0 y) ((P.rho + s (Sum.inl y) : ℝ) : ℂ) ≤ 2 ^ R.card * ∏ u ∈ Tl R D0, gl P a u (s u) := by
  have e1 : ∏ u ∈ Tl R D0, gl P a u (s u) = (∏ y ∈ R.filter (fun y => y ∈ D0), (1 + s (Sum.inl y) / P.rho)) * ∏ y ∈ R.filter (fun y => y ∈ D0), gk (mn a 0 y) ((P.rho + s (Sum.inl y) : ℝ) : ℂ) := by
    rw [prod_Tl, prod_eq_one (s := univ.filter fun b : Bo M => b.1 ∈ R ∧ b.1 ∈ D0), mul_one, ← prod_mul_distrib]
    · refine prod_congr rfl fun y hy => ?_
      have hy := mem_filter.1 hy
      exact if_pos ((h1 (Sum.inl y) hy.1 hy.2).1 y rfl)
    · intro b hb
      have hb := (mem_filter.1 hb).2
      exact if_pos ((h1 (Sum.inr b) hb.1 hb.2).2 b rfl)
  have e2 : ∏ y ∈ R0.filter (fun y => y ∈ D0), gk (mn a 0 y) ((P.rho + s (Sum.inl y) : ℝ) : ℂ) ≤ ∏ y ∈ R.filter (fun y => y ∈ D0), gk (mn a 0 y) ((P.rho + s (Sum.inl y) : ℝ) : ℂ) :=
    prod_drop (fun y hy => mem_filter.2 ⟨hR0 y (mem_filter.1 hy).1 (mem_filter.1 hy).2, (mem_filter.1 hy).2⟩) _ (fun y _ => gk_nn _ _) fun y _ => gk_le _ _
  have p1 : ∀ y ∈ R.filter (fun y => y ∈ D0), 0 ≤ 1 + s (Sum.inl y) / P.rho := fun y hy => by
    have hy := mem_filter.1 hy
    have h3 := (h1 (Sum.inl y) hy.1 hy.2).1 y rfl
    have : -1 < s (Sum.inl y) / P.rho := by rw [lt_div_iff₀ hρ]; linarith
    linarith
  have e3 : ∏ y ∈ R, |1 + s (Sum.inl y) / P.rho| ≤ 2 ^ R.card * ∏ y ∈ R.filter (fun y => y ∈ D0), (1 + s (Sum.inl y) / P.rho) := by
    rw [← prod_filter_mul_prod_filter_not R (fun y => y ∈ D0), mul_comm, prod_congr rfl fun y hy => abs_of_nonneg (p1 y hy)]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg p1)
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun y hy => h2 y (mem_filter.1 hy).1 (mem_filter.1 hy).2).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) (card_filter_le _ _)
  have n1 : 0 ≤ ∏ y ∈ R0.filter (fun y => y ∈ D0), gk (mn a 0 y) ((P.rho + s (Sum.inl y) : ℝ) : ℂ) := prod_nonneg fun y _ => gk_nn _ _
  rw [e1]
  calc _ ≤ (2 ^ R.card * ∏ y ∈ R.filter (fun y => y ∈ D0), (1 + s (Sum.inl y) / P.rho)) * ∏ y ∈ R0.filter (fun y => y ∈ D0), gk (mn a 0 y) ((P.rho + s (Sum.inl y) : ℝ) : ℂ) := mul_le_mul_of_nonneg_right e3 n1
    _ ≤ (2 ^ R.card * ∏ y ∈ R.filter (fun y => y ∈ D0), (1 + s (Sum.inl y) / P.rho)) * ∏ y ∈ R.filter (fun y => y ∈ D0), gk (mn a 0 y) ((P.rho + s (Sum.inl y) : ℝ) : ℂ) := mul_le_mul_of_nonneg_left e2 (mul_nonneg (by positivity) (prod_nonneg p1))
    _ = _ := by ring

end Labs

end KeP

end

end PaperLean
