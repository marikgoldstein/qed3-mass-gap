import PaperKepIntProof

/-!
# Convergence (`ConvT`), part B: what is kept of one component is dominated by an integrable function of the removed variables
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace CvP

open NewLeanP5 ShipGas KeP

attribute [local implicit_reducible] side

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

/-- the factor of a removed label: a deep site, another site, a bond. -/
def gq (P : RPar g) {c : Str g.p} (D0 : Finset (Si M)) (a : HA n c) (u : A0Var M) (s : ℝ) : ℝ := match u with
  | Sum.inl y => if y ∈ D0 then |1 + s / P.rho| * gk (mn a 0 y) ((P.rho + s : ℝ) : ℂ) else if |P.rho + s| ≤ 2 * P.rho then 2 else 0
  | Sum.inr _ => 1

/-- the range of a label. -/
def rS (P : RPar g) (u : A0Var M) : Set ℝ := match u with
  | Sum.inl _ => Set.Ioi (-P.rho)
  | Sum.inr _ => Set.Ioc (-(Real.pi / P.p.eh 0)) (Real.pi / P.p.eh 0)

/-- the integral of the factor over the range. -/
def Gq (P : RPar g) {c : Str g.p} (D0 : Finset (Si M)) (a : HA n c) (u : A0Var M) : ℝ≥0∞ := match u with
  | Sum.inl y => if y ∈ D0 then G0 P.rho (mn a 0 y) else ENNReal.ofReal (8 * P.rho)
  | Sum.inr _ => ENNReal.ofReal (2 * Real.pi / P.p.eh 0)

theorem gq_nn {c : Str g.p} (D0 : Finset (Si M)) (a : HA n c) (u : A0Var M) (s : ℝ) : 0 ≤ gq P D0 a u s := by
  rcases u with y | b
  · show 0 ≤ ite _ _ _
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (gk_nn _ _)
    · norm_num
    · exact le_rfl
  · exact zero_le_one

/-- jointly measurable in the held scalars and the label. -/
theorem gq_ms {c : Str g.p} (D0 : Finset (Si M)) (u : A0Var M) : Measurable fun p : HA n c × ℝ => gq P D0 p.1 u p.2 := by
  rcases u with y | b
  · show Measurable fun p : HA n c × ℝ => ite _ _ _
    by_cases hy : y ∈ D0
    · simp only [if_pos hy]
      have h1 : Measurable fun p : HA n c × ℝ => |1 + p.2 / P.rho| := (measurable_const.add (measurable_snd.div_const _)).abs
      have h2 : Measurable fun p : HA n c × ℝ => (mn p.1 0 y, ((P.rho + p.2 : ℝ) : ℂ)) := ((mn_ms 0 y).comp measurable_fst).prodMk (Complex.measurable_ofReal.comp (measurable_const.add measurable_snd))
      exact h1.mul (LaP.ms_comp gk_ms h2 fun p => rfl)
    · simp only [if_neg hy]
      exact Measurable.ite (measurableSet_le (measurable_const.add measurable_snd).abs measurable_const) measurable_const measurable_const
  · exact measurable_const

theorem rS_ms (u : A0Var M) : MeasurableSet (rS P u) := by
  rcases u with y | b
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc

theorem gq_int {c : Str g.p} (hρ : 0 < P.rho) (D0 : Finset (Si M)) (a : HA n c) (u : A0Var M) : ∫⁻ s in rS P u, ENNReal.ofReal (gq P D0 a u s) ≤ Gq P D0 a u := by
  rw [← lintegral_indicator (rS_ms u)]
  rcases u with y | b
  · by_cases hy : y ∈ D0
    · have e : Gq P D0 a (Sum.inl y) = G0 P.rho (mn a 0 y) := if_pos hy
      rw [e]
      refine lintegral_mono fun s => ?_
      by_cases hs : -P.rho < s
      · rw [Set.indicator_of_mem (show s ∈ rS P (Sum.inl y : A0Var M) from hs)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have h1 : 0 ≤ 1 + s / P.rho := by
          have : -1 < s / P.rho := by rw [lt_div_iff₀ hρ]; linarith
          linarith
        have e1 : gq P D0 a (Sum.inl y) s = |1 + s / P.rho| * gk (mn a 0 y) ((P.rho + s : ℝ) : ℂ) := if_pos hy
        rw [e1, abs_of_nonneg h1]
        exact (if_pos hs).symm
      · rw [Set.indicator_of_notMem (show s ∉ rS P (Sum.inl y : A0Var M) from hs)]; exact bot_le
    · have e : Gq P D0 a (Sum.inl y) = ENNReal.ofReal (8 * P.rho) := if_neg hy
      rw [e]
      have h1 : ∀ s : ℝ, (rS P (Sum.inl y : A0Var M)).indicator (fun s => ENNReal.ofReal (gq P D0 a (Sum.inl y) s)) s ≤ (Set.Icc (-3 * P.rho) P.rho).indicator (fun _ => 2) s := fun s => by
        refine (Set.indicator_le_self' (fun _ _ => bot_le) s).trans ?_
        have e1 : gq P D0 a (Sum.inl y) s = if |P.rho + s| ≤ 2 * P.rho then 2 else 0 := if_neg hy
        rw [e1]
        by_cases hs : |P.rho + s| ≤ 2 * P.rho
        · have h2 := abs_le.1 hs
          rw [if_pos hs, Set.indicator_of_mem (show s ∈ Set.Icc (-3 * P.rho) P.rho from ⟨by linarith [h2.1], by linarith [h2.2]⟩)]
          norm_num
        · rw [if_neg hs, ENNReal.ofReal_zero]; exact bot_le
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
      have h3 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h1 : ∀ s : ℝ, (rS P (Sum.inr b : A0Var M)).indicator (fun s => ENNReal.ofReal (gq P D0 a (Sum.inr b) s)) s = (Set.Ioc (-(Real.pi / P.p.eh 0)) (Real.pi / P.p.eh 0)).indicator (fun _ => 1) s := fun s => by
      have e1 : (fun s => ENNReal.ofReal (gq P D0 a (Sum.inr b) s)) = fun _ => 1 := funext fun s => ENNReal.ofReal_one
      rw [e1]; rfl
    rw [lintegral_congr h1, lintegral_indicator_const measurableSet_Ioc, one_mul, Real.volume_Ioc]
    show _ ≤ ENNReal.ofReal _
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- the measure of the removed labels is a product. -/
theorem mRL_pi (c : Str g.p) : P.mRL c = Measure.pi fun u : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)} => (volume : Measure ℝ).restrict (rS P u.1) := by
  unfold RPar.mRL
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  congr 1
  ext s
  simp only [RPar.rgR, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun u => ?_
  rcases hu : u.1 with y | b
  · constructor
    · intro h; exact h.1 y rfl
    · intro h; exact ⟨fun y' hy' => h, fun b hb => (by cases hb)⟩
  · constructor
    · intro h; exact h.2 b rfl
    · intro h; exact ⟨fun y hy => (by cases hy), fun b' hb' => h⟩

/-- the dominating function of a component. -/
def Dm [LamR] (P : RPar g) (n : ℕ) (K : ℝ) (D : ∀ h, Finset (Si (side M h))) (c : Str g.p) (w : HV n c × RLb (g := g) c) : ℝ≥0∞ :=
  ((∏ h : Fin (n + 1), fh n c D (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h w.1.1) * ∏ u : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)}, ENNReal.ofReal (gq P (D 0) w.1.1 u.1 (w.2 u))) *
    ∏ r : {r : Pl (5 * side M n) // r ∈ Pfc n c}, ENNReal.ofReal (Real.exp (11 - |((w.1.2 r : ℤ) : ℝ)|))

theorem Dm_ms [LamR] (K : ℝ) (D : ∀ h, Finset (Si (side M h))) (c : Str g.p) : Measurable (Dm P n K D c) := by
  unfold Dm
  have a1 : Measurable fun w : HV n c × RLb (g := g) c => (w.1.1 : HA n c) := measurable_fst.comp measurable_fst
  have a2 : Measurable fun w : HV n c × RLb (g := g) c => w.1.2 := measurable_snd.comp measurable_fst
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact Finset.measurable_prod _ fun h _ => (fh_ms n c D (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h).comp a1
  · refine Finset.measurable_prod _ fun u _ => Measurable.ennreal_ofReal ?_
    exact LaP.ms_comp (gq_ms (D 0) u.1) (a1.prodMk ((measurable_pi_apply u).comp measurable_snd)) fun w => rfl
  · exact Finset.measurable_prod _ fun r _ => (measurable_from_top (f := fun k : ℤ => ENNReal.ofReal (Real.exp (11 - |(k : ℝ)|)))).comp ((measurable_pi_apply r).comp a2)

theorem Dm_fin [LamR] (K : ℝ) (D : ∀ h, Finset (Si (side M h))) (c : Str g.p) (w : HV n c × RLb (g := g) c) : Dm P n K D c w ≠ ⊤ := by
  unfold Dm fh
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
  · exact ENNReal.prod_ne_top fun h _ => ENNReal.prod_ne_top fun x _ => ENNReal.ofReal_ne_top
  · exact ENNReal.prod_ne_top fun u _ => ENNReal.ofReal_ne_top
  · exact ENNReal.prod_ne_top fun r _ => ENNReal.ofReal_ne_top

/-! ### its integral is finite -/

theorem ang_int (n : ℕ) (c : Str g.p) : ∫⁻ l : ({r : Pl (5 * side M n) // r ∈ Pfc n c} → ℤ), ∏ r, ENNReal.ofReal (Real.exp (11 - |((l r : ℤ) : ℝ)|)) ∂mL n c ≤ ∏ _r : {r : Pl (5 * side M n) // r ∈ Pfc n c}, ENNReal.ofReal (Real.exp 11 * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)) := by
  refine prd (fun _ => ℤ) (fun _ => Measure.count) (fun _ k => ENNReal.ofReal (Real.exp (11 - |((k : ℤ) : ℝ)|))) _ (fun _ => measurable_from_top) (fun _ => ?_) ⟨fun _ => 0⟩
  rw [lintegral_count]
  have h1 : ∀ k : ℤ, Real.exp (11 - |(k : ℝ)|) = Real.exp 11 * Real.exp (-|(k : ℝ)|) := fun k => by rw [← Real.exp_add]; ring_nf
  simp only [h1]
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (sum_abs.mul_left _)]

theorem gq_ms1 {c : Str g.p} (D0 : Finset (Si M)) (a : HA n c) (u : A0Var M) : Measurable fun s : ℝ => gq P D0 a u s :=
  LaP.ms_comp (gq_ms (P := P) (n := n) (c := c) D0 u) (measurable_prodMk_left (x := a)) fun s => rfl

/-- the labels, for fixed scalars. -/
theorem lab_int (hρ : 0 < P.rho) (D0 : Finset (Si M)) (c : Str g.p) (a : HA n c) : ∫⁻ s : RLb (g := g) c, ∏ u, ENNReal.ofReal (gq P D0 a u.1 (s u)) ∂P.mRL c ≤ ∏ u : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)}, Gq P D0 a u.1 := by
  rw [mRL_pi]
  exact prd (ι := {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)}) (fun _ => ℝ) (fun u => (volume : Measure ℝ).restrict (rS P u.1)) (fun u s => ENNReal.ofReal (gq P D0 a u.1 s)) (fun u => Gq P D0 a u.1) (fun u => (gq_ms1 D0 a u.1).ennreal_ofReal) (fun u => gq_int hρ D0 a u.1) ⟨fun _ => 0⟩

/-- the product of the integrals of the labels. -/
theorem Gq_prod (D0 : Finset (Si M)) (c : Str g.p) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a : HA n c, ∏ u : {u : A0Var M // u ∈ lab (c.RN g.N g.bx g.ρf)}, Gq P D0 a u.1 ≤ C * ∏ y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => y ∈ D0), G0 P.rho (mn a 0 y) := by
  refine ⟨(∏ _y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => ¬ y ∈ D0), ENNReal.ofReal (8 * P.rho)) * ∏ _b ∈ univ.filter (fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf), ENNReal.ofReal (2 * Real.pi / P.p.eh 0), ?_, fun a => le_of_eq ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
  · rw [prod_coe_sort (lab (c.RN g.N g.bx g.ρf)) fun u => Gq P D0 a u]
    have h1 : ∏ u ∈ lab (c.RN g.N g.bx g.ρf), Gq P D0 a u = (∏ y ∈ c.RN g.N g.bx g.ρf, Gq P D0 a (Sum.inl y)) * ∏ b ∈ univ.filter (fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf), Gq P D0 a (Sum.inr b) := by
      unfold lab
      rw [prod_filter]
      have h2 : (∏ u : A0Var M, if own u ∈ c.RN g.N g.bx g.ρf then Gq P D0 a u else 1) = (∏ y : Si M, if y ∈ c.RN g.N g.bx g.ρf then Gq P D0 a (Sum.inl y) else 1) * ∏ b : Bo M, if b.1 ∈ c.RN g.N g.bx g.ρf then Gq P D0 a (Sum.inr b) else 1 := Fintype.prod_sum_type _
      rw [h2, prod_ite_mem, univ_inter, ← prod_filter]
    rw [h1, ← prod_filter_mul_prod_filter_not (c.RN g.N g.bx g.ρf) (fun y => y ∈ D0)]
    have h3 : ∏ y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => y ∈ D0), Gq P D0 a (Sum.inl y) = ∏ y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => y ∈ D0), G0 P.rho (mn a 0 y) := prod_congr rfl fun y hy => if_pos (mem_filter.1 hy).2
    have h4 : ∏ y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => ¬ y ∈ D0), Gq P D0 a (Sum.inl y) = ∏ _y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => ¬ y ∈ D0), ENNReal.ofReal (8 * P.rho) := prod_congr rfl fun y hy => if_neg (mem_filter.1 hy).2
    rw [h3, h4]
    show _ * _ * (∏ _b ∈ univ.filter (fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf), ENNReal.ofReal (2 * Real.pi / P.p.eh 0)) = _
    ring

theorem cs_top [LamR] (B : ℕ → ℝ) (K e : ℝ) (h : ℕ) : cs n B K e h ≠ ⊤ := by unfold cs; split_ifs <;> exact ENNReal.ofReal_ne_top

/-- **the dominating function is integrable.** -/
theorem Dm_int [LamR] {K : ℝ} (hK0 : 0 ≤ K) (D : ∀ h, Finset (Si (side M h))) (c : Str g.p) (he : ∀ i, 0 < P.p.eh i) (hρ : 0 < P.rho) (e0 : 0 < P.p.e₀) (e1 : P.p.e₀ ≤ 1) (x0 : 0 ≤ P.p.x₀) (x1 : P.p.x₀ ≤ 1) :
    ∫⁻ w, Dm P n K D c w ∂((mHV n c).prod (P.mRL c)) ≠ ⊤ := by
  haveI : SigmaFinite (P.mRL c) := by unfold RPar.mRL; infer_instance
  obtain ⟨C, hC, hG⟩ := Gq_prod (P := P) (n := n) (D 0) c
  set Zi : ℝ≥0∞ := ∏ _r : {r : Pl (5 * side M n) // r ∈ Pfc n c}, ENNReal.ofReal (Real.exp 11 * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)) with hZi
  set F : HA n c → ℝ≥0∞ := fun a => (∏ h : Fin (n + 1), fh n c D (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h a) * ∏ y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => y ∈ D 0), G0 P.rho (mn a 0 y) with hF
  have mF1 : Measurable fun a : HA n c => ∏ h : Fin (n + 1), fh n c D (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h a := Finset.measurable_prod _ fun h _ => fh_ms n c D _ _ _ _ h
  have mF : Measurable F := mF1.mul (Finset.measurable_prod _ fun y _ => (G0_ms P.rho).comp (mn_ms 0 y))
  -- the labels
  have h1 : ∀ v : HV n c, ∫⁻ s, Dm P n K D c (v, s) ∂P.mRL c ≤ C * F v.1 * ∏ r : {r : Pl (5 * side M n) // r ∈ Pfc n c}, ENNReal.ofReal (Real.exp (11 - |((v.2 r : ℤ) : ℝ)|)) := fun v => by
    have a1 : Measurable fun s : RLb (g := g) c => ∏ u, ENNReal.ofReal (gq P (D 0) v.1 u.1 (s u)) := Finset.measurable_prod _ fun u _ => ((gq_ms1 (D 0) v.1 u.1).comp (measurable_pi_apply u)).ennreal_ofReal
    unfold Dm
    show ∫⁻ s : RLb (g := g) c, ((∏ h : Fin (n + 1), fh n c D (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h v.1) * ∏ u, ENNReal.ofReal (gq P (D 0) v.1 u.1 (s u))) * ∏ r : {r : Pl (5 * side M n) // r ∈ Pfc n c}, ENNReal.ofReal (Real.exp (11 - |((v.2 r : ℤ) : ℝ)|)) ∂P.mRL c ≤ _
    rw [lintegral_mul_const _ (a1.const_mul _), lintegral_const_mul _ a1]
    refine mul_le_mul_left ?_ _
    refine (mul_le_mul_right ((lab_int hρ (D 0) c v.1).trans (hG v.1)) _).trans (le_of_eq ?_)
    rw [hF, mul_left_comm]
    congr!
  rw [lintegral_prod _ (Dm_ms K D c).aemeasurable]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
  -- the scalars and the integers
  have mZ : Measurable fun l : ({r : Pl (5 * side M n) // r ∈ Pfc n c} → ℤ) => ∏ r, ENNReal.ofReal (Real.exp (11 - |((l r : ℤ) : ℝ)|)) := Finset.measurable_prod _ fun r _ => (measurable_from_top (f := fun k : ℤ => ENNReal.ofReal (Real.exp (11 - |(k : ℝ)|)))).comp (measurable_pi_apply r)
  have mT : Measurable fun v : HA n c × ({r : Pl (5 * side M n) // r ∈ Pfc n c} → ℤ) => C * F v.1 * ∏ r, ENNReal.ofReal (Real.exp (11 - |((v.2 r : ℤ) : ℝ)|)) := ((mF.comp measurable_fst).const_mul C).mul (mZ.comp measurable_snd)
  rw [mHV_eq, lintegral_prod _ mT.aemeasurable]
  have h2 : ∀ a : HA n c, ∫⁻ l, C * F a * ∏ r, ENNReal.ofReal (Real.exp (11 - |((l r : ℤ) : ℝ)|)) ∂mL n c ≤ C * F a * Zi := fun a => by
    rw [lintegral_const_mul _ mZ]
    exact mul_le_mul_right (ang_int n c) _
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h2)
  rw [lintegral_mul_const _ (mF.const_mul C), lintegral_const_mul _ mF]
  have hR : 0 ≤ P.p.x₀ / P.p.e₀ := div_nonneg x0 e0.le
  have hR1 : P.p.e₀ * (P.p.x₀ / P.p.e₀) ≤ 1 := by rw [mul_div_cancel₀ _ e0.ne']; exact x1
  have h3 := F3_int (n := n) (c := c) (D := D) (B := Bd P K) hK0 e0 e1 hR hR1 (fun h => Bd_nn K h (he h)) hρ ((c.RN g.N g.bx g.ρf).filter fun y => y ∈ D 0)
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ne_top_of_le_ne_top ?_ h3)) (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun h _ => ENNReal.prod_ne_top fun _ _ => cs_top _ _ _ _) (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)

/-! ### the pointwise bound -/

section Pt

variable {σ : Finset (P.cmp n sR hB).C} (hN : g.N = n + 1) (hσ : (P.cmp n sR hB).Sep σ) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c)
include hN hσ

/-- `kep_le` with absolute values. -/
theorem kep_abs [LamR] (K : ℝ) (hO : P.OKw K (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ x w) ∧ P.OKz K (famS P n σ) (cfgF P n σ x w)) :
    |kepF P n σ x w K| = (∏ c ∈ σ, Uc σ x w K c * Vc σ x w c) * ∏ c ∈ σ, Wc3 σ x w c := by
  have e1 : kepF P n σ x w K = (∏ c ∈ σ, Uc σ x w K c) * (∏ c ∈ σ, Wc3 σ x w c) * ∏ y ∈ RNf (famS P n σ), (1 + labF P n σ x w (Sum.inl y) / P.rho) := by
    unfold kepF
    simp only [if_pos hO, mul_one]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (kk1 hN hσ x w K) (kk3 x w)) rfl
  have e2 : |∏ y ∈ RNf (famS P n σ), (1 + labF P n σ x w (Sum.inl y) / P.rho)| = ∏ c ∈ σ, Vc σ x w c := by
    unfold Vc
    rw [← prod_RN hσ fun y => |1 + labF P n σ x w (Sum.inl y) / P.rho|, ← abs_prod]
  rw [e1, abs_mul, e2, abs_of_nonneg (mul_nonneg (prod_nonneg fun c (_ : c ∈ σ) => Uc_nn (σ := σ) x w K c) (prod_nonneg fun c (_ : c ∈ σ) => Wc3_nn (σ := σ) x w c)), prod_mul_distrib]
  ring

/-- one component, without the ranges of the labels. -/
theorem comp_dm [LamR] {K : ℝ} (hpav : ∀ h, h < g.N → ∃ ρ, PavM (g.p h) ρ) (he : ∀ i, 0 < P.p.eh i) (he1 : ∀ i, i ≤ g.N → P.p.eh i ≤ 1) (hx : ∀ i, 0 < P.p.xh i) (hx1 : ∀ i, P.p.xh i ≤ 1) (hρ : 0 < P.rho) (e0 : 0 < P.p.e₀) (e1 : P.p.e₀ ≤ 1)
    (hz2 : ∀ y₀ : Yy (side M 0), ∀ y, P.p.cndX 0 (2 * K * P.pk 1) y₀ y → ‖y₀.1 y‖ ≤ 2 * P.rho)
    (hO : P.OKw K (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ x w) ∧ P.OKz K (famS P n σ) (cfgF P n σ x w)) {c : (P.cmp n sR hB).C} (hc : c ∈ σ) :
    ENNReal.ofReal (Uc σ x w K c * Vc σ x w c * Wc3 σ x w c) ≤ Dm P n K (dpS (famS P n σ)) c.1 (w c) := by
  have h0N : 0 < g.N := by omega
  have c1 : ∀ j, j < n → ∀ y ∈ HO (g := g) {c.1} j, y ∈ dpS (famS P n σ) (j + 1) → y ∈ RR (g := g) {c.1} (j + 1) := fun j hj y hy hd => by
    obtain ⟨ρ, hp⟩ := hpav (j + 1) (by omega)
    have h2 := deep_RR (famS P n σ) hp (by omega) hd
    rw [IsP.RR_S hσ (by omega)] at h2
    obtain ⟨c', hc', h3⟩ := mem_biUnion.1 h2
    have h4 : c' = c := by
      by_contra hn
      exact IsP.HO_dis hσ (show j < g.N by omega) hc' hc hn (UnR.RR_sub_HO _ j h3) hy
    rw [← h4]; exact h3
  have c2 : ∀ j, j < n → ∀ y ∈ HO (g := g) {c.1} j, y ∉ dpS (famS P n σ) (j + 1) → ‖zc (aw w c) j y‖ ≤ Bd P K (j + 1) := fun j hj y hy hd => by
    have h2 : y ∈ HO (famS P n σ) j := by rw [IsP.HO_S hσ (by omega)]; exact mem_biUnion.2 ⟨c, hc, hy⟩
    have h3 := okw_bd (famS P n σ) (heldF P n σ w) he he1 hx hx1 g.N 0 (by omega) _ hO.1 j (Nat.zero_le _) (by omega) y h2 hd
    rw [held_at hN hσ w hc (by omega) hy] at h3
    exact h3
  have c3 : ∀ y ∈ c.1.RN g.N g.bx g.ρf, y ∈ dpS (famS P n σ) 0 → y ∈ (RR (g := g) {c.1} 0 : Finset (Si M)) := fun y hy hd => by
    obtain ⟨ρ, hp⟩ := hpav 0 h0N
    have h2 := deep_RR (famS P n σ) hp h0N hd
    rw [IsP.RR_S hσ h0N.le] at h2
    obtain ⟨c', hc', h3⟩ := mem_biUnion.1 h2
    obtain rfl := IsP.W_one hσ hc' hc (SbP.RN_WW c'.1 (IsP.RR0_sub c' h3)) (SbP.RN_WW c.1 hy)
    exact h3
  have c5 : ∀ y ∈ c.1.RN g.N g.bx g.ρf, y ∉ dpS (famS P n σ) 0 → |P.rho + labF P n σ x w (Sum.inl y)| ≤ 2 * P.rho := fun y hy hd => by
    have h2 : y ∈ (famS P n σ).biUnion fun c => ovR 0 c := mem_biUnion.2 ⟨c.1, mem_image_of_mem _ hc, mem_filter.2 ⟨mem_univ _, hy⟩⟩
    have h3 := hz2 _ y (hO.2.1 y h2 hd)
    have h4 : ‖(cfgF P n σ x w).1 y‖ = |P.rho + labF P n σ x w (Sum.inl y)| := Complex.norm_real _
    rw [h4] at h3
    exact h3
  have b1 := one_c hN (aw w c) (dpS (famS P n σ)) (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) (fun y => ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ)) (c := c.1) c1 c2
  -- the labels
  have b2 : (∏ y ∈ (RR (g := g) {c.1} 0).filter (fun y => y ∈ dpS (famS P n σ) 0), gk (mn (aw w c) 0 y) ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ)) * Vc σ x w c ≤ ∏ u : {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)}, gq P (dpS (famS P n σ) 0) (aw w c) u.1 ((w c).2 u) := by
    have k1 : ∏ u : {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)}, gq P (dpS (famS P n σ) 0) (aw w c) u.1 ((w c).2 u) = ∏ u ∈ lab (c.1.RN g.N g.bx g.ρf), gq P (dpS (famS P n σ) 0) (aw w c) u (labF P n σ x w u) := by
      rw [← prod_coe_sort (lab (c.1.RN g.N g.bx g.ρf))]
      refine prod_congr rfl fun u _ => ?_
      rw [IsP.labF_in hσ x w hc u.2]
    have k2 : ∏ u ∈ lab (c.1.RN g.N g.bx g.ρf), gq P (dpS (famS P n σ) 0) (aw w c) u (labF P n σ x w u) = ∏ y ∈ c.1.RN g.N g.bx g.ρf, gq P (dpS (famS P n σ) 0) (aw w c) (Sum.inl y) (labF P n σ x w (Sum.inl y)) := by
      unfold lab
      rw [prod_filter]
      have h2 : (∏ u : A0Var M, if own u ∈ c.1.RN g.N g.bx g.ρf then gq P (dpS (famS P n σ) 0) (aw w c) u (labF P n σ x w u) else 1) = (∏ y : Si M, if y ∈ c.1.RN g.N g.bx g.ρf then gq P (dpS (famS P n σ) 0) (aw w c) (Sum.inl y) (labF P n σ x w (Sum.inl y)) else 1) * ∏ b : Bo M, if b.1 ∈ c.1.RN g.N g.bx g.ρf then (1 : ℝ) else 1 := Fintype.prod_sum_type _
      rw [h2, prod_ite_mem, univ_inter]
      simp only [ite_self, prod_const_one, mul_one]
    rw [k1, k2]
    unfold Vc
    have k3 : ∏ y ∈ (RR (g := g) {c.1} 0).filter (fun y => y ∈ dpS (famS P n σ) 0), gk (mn (aw w c) 0 y) ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ) ≤ ∏ y ∈ (c.1.RN g.N g.bx g.ρf).filter (fun y => y ∈ dpS (famS P n σ) 0), gk (mn (aw w c) 0 y) ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ) :=
      prod_drop (fun y hy => mem_filter.2 ⟨c3 y (mem_filter.1 hy).1 (mem_filter.1 hy).2, (mem_filter.1 hy).2⟩) _ (fun y _ => gk_nn _ _) fun y _ => gk_le _ _
    refine (mul_le_mul_of_nonneg_right k3 (prod_nonneg fun y _ => abs_nonneg _)).trans ?_
    rw [prod_filter]
    refine (le_of_eq (prod_mul_distrib (s := c.1.RN g.N g.bx g.ρf) (f := fun y : Si M => if y ∈ dpS (famS P n σ) 0 then gk (mn (aw w c) 0 y) ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ) else 1) (g := fun y : Si M => |1 + labF P n σ x w (Sum.inl y) / P.rho|)).symm).trans ?_
    refine Finset.prod_le_prod₀ (fun y _ => mul_nonneg (by split_ifs; exacts [gk_nn _ _, zero_le_one]) (abs_nonneg _)) fun y hy => ?_
    by_cases hd : y ∈ dpS (famS P n σ) 0
    · rw [if_pos hd]
      have e2 : gq P (dpS (famS P n σ) 0) (aw w c) (Sum.inl y) (labF P n σ x w (Sum.inl y)) = |1 + labF P n σ x w (Sum.inl y) / P.rho| * gk (mn (aw w c) 0 y) ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ) := if_pos hd
      rw [e2, mul_comm]
    · rw [if_neg hd, one_mul]
      have h3 := c5 y hy hd
      have e2 : gq P (dpS (famS P n σ) 0) (aw w c) (Sum.inl y) (labF P n σ x w (Sum.inl y)) = 2 := (if_neg hd).trans (if_pos h3)
      rw [e2]
      have h5 : 1 + labF P n σ x w (Sum.inl y) / P.rho = (P.rho + labF P n σ x w (Sum.inl y)) / P.rho := by field_simp
      rw [h5, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
      exact h3
  have b3 : 0 ≤ ∏ y ∈ (RR (g := g) {c.1} 0).filter (fun y => y ∈ dpS (famS P n σ) 0), gk (mn (aw w c) 0 y) ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ) := prod_nonneg fun y _ => gk_nn _ _
  have b4 : ENNReal.ofReal (Uc σ x w K c * Vc σ x w c) ≤ (∏ h : Fin (n + 1), fh n c.1 (dpS (famS P n σ)) (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h (aw w c)) * ∏ u : {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)}, ENNReal.ofReal (gq P (dpS (famS P n σ) 0) (aw w c) u.1 ((w c).2 u)) := by
    rw [ENNReal.ofReal_mul (Uc_nn x w K c)]
    have b5 : ENNReal.ofReal (Uc σ x w K c) ≤ (∏ h : Fin (n + 1), fh n c.1 (dpS (famS P n σ)) (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h (aw w c)) * ENNReal.ofReal (∏ y ∈ (RR (g := g) {c.1} 0).filter (fun y => y ∈ dpS (famS P n σ) 0), gk (mn (aw w c) 0 y) ((P.rho + labF P n σ x w (Sum.inl y) : ℝ) : ℂ)) := b1
    refine (mul_le_mul_left b5 _).trans ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul b3]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal b2) _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_prod_of_nonneg fun u _ => gq_nn _ _ _ _]
  -- the integers
  have b6 : ENNReal.ofReal (Wc3 σ x w c) ≤ ∏ r : {r : Pl (5 * side M n) // r ∈ Pfc n c.1}, ENNReal.ofReal (Real.exp (11 - |(((w c).1.2 r : ℤ) : ℝ)|)) := by
    unfold Wc3
    rw [ENNReal.ofReal_prod_of_nonneg fun r _ => (Real.exp_pos _).le, ← prod_coe_sort (Pfc n c.1)]
    refine prod_le_prod' fun r _ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : P.ftr n c.1 (cfgF P n σ x w) (w c).1 r.1 = P.fpr n c.1 (cfgF P n σ x w) (w c).1 r.1 + 2 * Real.pi / P.p.e₀ * (((w c).1.2 r : ℤ) : ℝ) := by
      unfold RPar.ftr; rw [dif_pos r.2]
    rw [h1]
    set f := P.fpr n c.1 (cfgF P n σ x w) (w c).1 r.1 with hf
    set l : ℝ := (((w c).1.2 r : ℤ) : ℝ) with hl
    have h2 : |f| ≤ Real.pi / P.p.e₀ := by
      rw [hf]; unfold RPar.fpr
      rw [abs_div, abs_of_pos e0]
      exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) e0.le
    have h3 : 3 ≤ Real.pi / P.p.e₀ := by rw [le_div_iff₀ e0]; nlinarith [Real.pi_gt_three]
    set t := Real.pi / P.p.e₀ with ht
    have e2 : 2 * Real.pi / P.p.e₀ * l = 2 * t * l := by rw [ht]; ring
    rw [e2]
    have h4 := abs_le.1 h2
    rcases le_total 0 l with h5 | h5
    · rw [abs_of_nonneg h5]
      rcases le_total l 1 with h6 | h6
      · nlinarith [sq_nonneg (f + 2 * t * l)]
      · have h7 : t * (2 * l - 1) ≤ f + 2 * t * l := by nlinarith [h4.1]
        have h8 : 3 * (2 * l - 1) ≤ f + 2 * t * l := by nlinarith
        nlinarith
    · rw [abs_of_nonpos h5]
      rcases le_total (-1) l with h6 | h6
      · nlinarith [sq_nonneg (f + 2 * t * l)]
      · have h7 : f + 2 * t * l ≤ t * (2 * l + 1) := by nlinarith [h4.2]
        have h8 : f + 2 * t * l ≤ 3 * (2 * l + 1) := by nlinarith
        nlinarith
  rw [ENNReal.ofReal_mul (mul_nonneg (Uc_nn x w K c) (Vc_nn x w c))]
  exact mul_le_mul' b4 b6

end Pt

end CvP

end

end PaperLean
