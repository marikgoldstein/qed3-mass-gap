import PaperCnvD

/-!
# Convergence (`ConvT`), part E: the bound of one component, the theorem
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace CvP

open NewLeanP5 ShipGas KeP

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

/-- the removed variables of a component, with arbitrary values for the others. -/
def wu (c : (P.cmp n sR hB).C) (w : (P.cmp n sR hB).Om c) : ∀ c', (P.cmp n sR hB).Om c' := Function.update (fun c' => Classical.arbitrary _) c w
theorem wu_at (c : (P.cmp n sR hB).C) (w : (P.cmp n sR hB).Om c) : wu c w c = w := Function.update_self _ _ _

theorem sep1 (c : (P.cmp n sR hB).C) : (P.cmp n sR hB).Sep {c} := Sec6.Sep_single c

theorem mem_WW1 (c : (P.cmp n sR hB).C) (q : Cube M) : q ∈ (P.cmp n sR hB).WW {c} ↔ q ∈ c.1.WW g := by
  rw [IsP.mem_WW]
  exact ⟨fun ⟨c', h1, h2⟩ => by rwa [mem_singleton.1 h1] at h2, fun h => ⟨c, mem_singleton_self _, h⟩⟩
theorem mem_HH1 (c : (P.cmp n sR hB).C) (u : A0Var M) : u ∈ (P.cmp n sR hB).HH {c} ↔ own u ∈ c.1.RN g.N g.bx g.ρf := by
  rw [IsP.mem_HH]
  exact ⟨fun ⟨c', h1, h2⟩ => by rwa [mem_singleton.1 h1] at h2, fun h => ⟨c, mem_singleton_self _, h⟩⟩

/-- the facts that are used at given parameters. -/
structure Cv [LamR] (P : RPar g) (n : ℕ) (K Ct : ℝ) : Prop where
  hN : g.N = n + 1
  K1 : 1 ≤ K
  Ct1 : 1 ≤ Ct
  e0 : 0 < P.p.e₀
  e1 : P.p.e₀ ≤ 1
  x0 : 0 ≤ P.p.x₀
  x1 : P.p.x₀ ≤ 1
  he : ∀ i, 0 < P.p.eh i
  he1 : ∀ i, i ≤ g.N → P.p.eh i ≤ 1
  hx : ∀ i, 0 < P.p.xh i
  hx1 : ∀ i, P.p.xh i ≤ 1
  hp : ∀ h, h < g.N → 0 ≤ P.pk (h + 1)
  hs : P.s 0 + 1 ≤ g.ρw
  hμ : |P.μ₀| ≤ K
  hρ : 0 < P.rho
  hPw : 1 ≤ P.Pw
  hPr : P.Pw ≤ P.rho
  hpav : ∀ h, h < g.N → ∃ ρ, PavM (g.p h) ρ
  hz2 : ∀ y₀ : Yy (side M 0), ∀ y, P.p.cndX 0 (2 * K * P.pk 1) y₀ y → ‖y₀.1 y‖ ≤ 2 * P.rho
  hvac : ∀ q : Cube M, (P.Fh 0).mS ∅ P.vac0 (fun _ => 0) q = 0
  hup : ∀ c : Str g.p, IsComp g c → ∀ i, i < g.N → ∀ q₁ ∈ HO (g := g) {c} i, up M (i + 1) q₁ ∈ RR (g := g) {c} 0
  hint : ∀ σ : Fam g, IsFam g σ → σ.Nonempty → ∀ (w : Wd M) (z : A0Var M → ℝ), (∀ u, own u ∉ RNf σ → ∃ q ∈ WWf σ, |z u| ≤ P.PL Ct * Real.exp (-(dT (own u) q : ℝ) / Ct)) → P.OKw K σ w g.N 0 (conf (P.p.eh 0) P.rho z) → P.OKz K σ (conf (P.p.eh 0) P.rho z) →
    -(Ct ^ 8 * (WWf σ).card + 2 * K * ∑ h ∈ range g.N, ((HO σ h).card : ℝ) + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO σ n \ RR σ (n + 1), ‖(P.tow σ w (conf (P.p.eh 0) P.rho z) (n + 1)).1 q‖ ^ 2) ≤
      ∑ q ∈ univ \ RR σ 0, ((P.Fh 0).WS σ (conf (P.p.eh 0) P.rho z) w q - (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q) + ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).WS σ (P.tow σ w (conf (P.p.eh 0) P.rho z) (i + 1)) w q

section One

variable [LamR]
variable {K Ct : ℝ} (H : Cv P n K Ct) {γ κ' : ℝ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ct X L E)
include H hE

/-- the terms of the component at the labels `yc`. -/
theorem red (c : (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : (P.cmp n sR hB).Om c) : E.Phi c x w = E.Phi c (yc c.1 x) w ∧ E.gS c x w = E.gS c (yc c.1 x) w := by
  have h : ∀ u ∈ lab ((P.cmp n sR hB).W c) \ (P.cmp n sR hB).H c, x u = yc c.1 x u := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
    have h3 : own u ∈ c.1.WW g := (IsP.mem_lab _ u).1 h1
    have h4 : own u ∉ c.1.RN g.N g.bx g.ρf := fun h => h2 ((IsP.mem_lab _ u).2 h)
    exact (if_pos ⟨h3, h4⟩).symm
  exact ⟨E.Phi_reads c w _ _ h, E.gS_reads c w _ _ h⟩

theorem yc_le (c : (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : (P.cmp n sR hB).Om c) (h0 : E.Phi c x w ≠ 0) (u : A0Var M) : |yc c.1 x u| ≤ P.Pw := by
  unfold yc
  split_ifs with h
  · have h1 := E.Phi_win c x w h0 u (mem_sdiff.2 ⟨(IsP.mem_lab _ u).2 h.1, fun h2 => h.2 ((IsP.mem_lab _ u).1 h2)⟩)
    rwa [hE.Pw_eq] at h1
  · rw [abs_zero]; linarith [H.hPw]

/-- **the exponent of the term of one component.** -/
theorem gS1 (c : (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : (P.cmp n sR hB).Om c) (h0 : E.Phi c x w ≠ 0)
    (hok : P.OKw K (famS P n {c}) (heldF P n {c} (wu c w)) g.N 0 (cfgF P n {c} (yc c.1 x) (wu c w)) ∧ P.OKz K (famS P n {c}) (cfgF P n {c} (yc c.1 x) (wu c w))) :
    -∑ c' ∈ ({c} : Finset (P.cmp n sR hB).C), E.gS c' (yc c.1 x) (wu c w c') ≤ -P.Etw (famS P n {c}) (heldF P n {c} (wu c w)) (cfgF P n {c} (yc c.1 x) (wu c w)) +
      (1 / 2 * ∑ u, ∑ v, |P.HsF u v| * P.Pw ^ 2 + (2 * Ct ^ 8 + 2) * ((P.cmp n sR hB).WW {c}).card + 2 * K * ∑ h ∈ range g.N, ((HO (famS P n {c}) h).card : ℝ)) +
      |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n {c}) n \ RR (famS P n {c}) (n + 1), PtP.zHO P n {c} (yc c.1 x) (wu c w) q := by
  have hσ := sep1 c
  have hW := yc_le H hE c x w h0
  have hPL : P.Pw ≤ P.PL Ct := by unfold RPar.PL; exact le_mul_of_one_le_left (by linarith [H.hPw]) H.Ct1
  have hy0 : ∀ u, own u ∉ c.1.WW g → yc c.1 x u = 0 := fun u hu => if_neg fun h => hu h.1
  have hyH : ∀ u ∈ (P.cmp n sR hB).HH {c}, yc c.1 x u = 0 := fun u hu => if_neg fun h => h.2 ((mem_HH1 c u).1 hu)
  have hne : ((P.cmp n sR hB).WW {c}).Nonempty := by
    obtain ⟨z, hz⟩ := (P.cmp n sR hB).W_ne c
    exact ⟨z, (mem_WW1 c z).2 hz⟩
  have hC8 : 0 ≤ Ct ^ 8 := by have := H.Ct1; positivity
  -- the interactions
  have hint := H.hint (famS P n {c}) (IsP.isF hσ) ⟨c.1, mem_image_of_mem _ (mem_singleton_self c)⟩ (heldF P n {c} (wu c w)) (labF P n {c} (yc c.1 x) (wu c w)) (fun u hu => by
    rw [PtP.WWf_S]
    have h1 : u ∉ (P.cmp n sR hB).HH {c} := fun h => hu (by
      rw [PtP.RNf_S]
      exact mem_biUnion.2 ⟨c, mem_singleton_self _, (mem_HH1 c u).1 h⟩)
    rw [IsP.labF_out _ _ h1]
    by_cases h2 : own u ∈ c.1.WW g
    · refine ⟨own u, (mem_WW1 c _).2 h2, ?_⟩
      rw [MiP.dT_self, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      exact (hW u).trans hPL
    · obtain ⟨z, hz⟩ := hne
      refine ⟨z, hz, ?_⟩
      rw [hy0 u h2, abs_zero]
      exact mul_nonneg ((by linarith [H.hPw] : (0 : ℝ) ≤ P.Pw).trans hPL) (Real.exp_pos _).le) hok.1 hok.2
  rw [PtP.WWf_S] at hint
  -- no residues, no ties
  have hoff : PtP.offW {c} (yc c.1 x) = fun _ => 0 := by
    funext u
    unfold PtP.offW
    split_ifs with h
    · rfl
    · exact hy0 u fun h2 => h ((IsP.mem_lab _ u).2 ((mem_WW1 c _).2 h2))
  have hfar : |L.tot ∅ (PtP.offW {c} (yc c.1 x)) (wu c w)| ≤ Ct ^ 8 * ((P.cmp n sR hB).WW {c}).card := by
    rw [hoff, IsP.tot_empty (wu c w) hE.tot, abs_zero]
    exact mul_nonneg hC8 (Nat.cast_nonneg _)
  have htie : ∑ p : Finset (Cube M) × Finset (Cube M) with (P.cmp n sR hB).IsTie {c} p.1 p.2, |E.gT p.1 p.2 ((P.cmp n sR hB).hit {c} p.1) (yc c.1 x) (wu c w)| ≤ ((P.cmp n sR hB).WW {c}).card := by
    refine le_trans (le_of_eq (sum_eq_zero fun p hp => ?_)) (Nat.cast_nonneg _)
    obtain ⟨t1, t2, t3, t4, t5⟩ := (mem_filter.1 hp).2
    have h1 : ((P.cmp n sR hB).hit {c} p.1).card ≤ 1 := (card_le_card (filter_subset _ _)).trans (le_of_eq (card_singleton c))
    obtain ⟨z, hz⟩ : p.2.Nonempty := by rw [← card_pos]; omega
    have h2 : Sec6.gg L ((P.cmp n sR hB).hit {c} p.1) p.2 (yc c.1 x) (wu c w) = 0 := gg_zero L _ _ _ _ ⟨z, hz, fun u hu => hy0 u fun h3 => by
      have h4 : own u = z := mem_singleton.1 ((IsP.mem_lab _ u).1 hu)
      rw [h4] at h3
      exact disjoint_left.1 t5 hz ((mem_WW1 c z).2 h3)⟩
    rw [hE.gT]
    unfold Sec6.dTie
    split_ifs
    · rw [h2, zero_mul, abs_zero]
    · exact abs_zero
  have hlog : ∑ q ∈ univ \ ({c} : Finset (P.cmp n sR hB).C).biUnion (fun c => c.1.RN g.N g.bx g.ρf), Real.log (1 + yc c.1 x (Sum.inl q) / P.rho) ≤ ((P.cmp n sR hB).WW {c}).card := by
    have h1 : ∀ q : Cube M, Real.log (1 + yc c.1 x (Sum.inl q) / P.rho) ≤ if q ∈ (P.cmp n sR hB).WW {c} then 1 else 0 := fun q => by
      by_cases hq : q ∈ (P.cmp n sR hB).WW {c}
      · rw [if_pos hq]
        have h2 := hW (Sum.inl q)
        have h3 : |yc c.1 x (Sum.inl q) / P.rho| ≤ 1 := by rw [abs_div, abs_of_pos H.hρ, div_le_one H.hρ]; exact h2.trans H.hPr
        have h4 := abs_le.1 h3
        rcases eq_or_lt_of_le (show 0 ≤ 1 + yc c.1 x (Sum.inl q) / P.rho by linarith [h4.1]) with h5 | h5
        · rw [← h5, Real.log_zero]; norm_num
        · linarith [Real.log_le_sub_one_of_pos h5, h4.2]
      · rw [if_neg hq, hy0 (Sum.inl q) fun h => hq ((mem_WW1 c q).2 h), zero_div, add_zero, Real.log_one]
    have h6 : ∀ q : Cube M, 0 ≤ (if q ∈ (P.cmp n sR hB).WW {c} then (1 : ℝ) else 0) := fun q => by split_ifs <;> norm_num
    refine (sum_le_sum fun q _ => h1 q).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => h6 q).trans (le_of_eq ?_))
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have key := PtP.gS_exp (x := yc c.1 x) (y := yc c.1 x) (wu c w) hσ hE (fun u _ => rfl) hyH (fun c' hc' i hi q₁ hq₁ => by rw [mem_singleton.1 hc'] at hq₁ ⊢; exact H.hup c.1 c.2 i hi q₁ hq₁) H.hvac hint hfar htie hlog
  have hq := quad_bd P.HsF (yc c.1 x) (by linarith [H.hPw] : (0 : ℝ) ≤ P.Pw) hW
  refine key.trans ?_
  linarith

/-- **the bound of one component.** -/
theorem comp_pt {cX : Fin 2 → ℝ} (hX : ObsX (g := g) n X) (hcX : ∀ i F, ‖X i F‖ ≤ cX i)
    (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X)
    (hadm : ∀ σ, (P.cmp n sR hB).Sep σ → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → admF P n K (P.PL Ct) σ x w) (c : (P.cmp n sR hB).C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x w, ‖E.Phi c x w‖ * Real.exp (-E.gS c x w) ≤ C * (Dm P n K (dpS (famS P n {c})) c.1 w).toReal := by
  have hσ := sep1 c
  have hCh0 : 0 < ∏ h ∈ range g.N, ∏ q ∈ RR (famS P n {c}) h, (P.Ch h q)⁻¹ := prod_pos fun h _ => prod_pos fun q _ => inv_pos.2 (IsP.Ch_pos (P := P) H.he h q)
  refine ⟨(∏ c' ∈ ({c} : Finset (P.cmp n sR hB).C), ∏ i ∈ c'.1.mks, max 1 (cX i)) * Real.exp ((1 / 2 * ∑ u, ∑ v, |P.HsF u v| * P.Pw ^ 2 + (2 * Ct ^ 8 + 2) * ((P.cmp n sR hB).WW {c}).card + 2 * K * ∑ h ∈ range g.N, ((HO (famS P n {c}) h).card : ℝ)) - 0 / 2 +
      |P.μ₀| * P.p.x₀ ^ 2 * (RR (famS P n {c}) (n + 1)).card + Real.log (∏ h ∈ range g.N, ∏ q ∈ RR (famS P n {c}) h, (P.Ch h q)⁻¹) + ∑ q ∈ RR (famS P n {c}) 0, P.v0 q),
    mul_nonneg (prod_nonneg fun c' _ => prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le, fun x w => ?_⟩
  by_cases h0 : E.Phi c x w = 0
  · rw [h0, norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (prod_nonneg fun c' _ => prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le) ENNReal.toReal_nonneg
  obtain ⟨r1, r2⟩ := red H hE c x w
  have h1 : admF P n K (P.PL Ct) {c} (yc c.1 x) (wu c w) := hadm {c} hσ _ _ fun c' hc' => by
    rw [mem_singleton.1 hc', wu_at, ← r1]; exact h0
  have hok := And.intro h1.2.1 h1.2.2.1
  have hgS := gS1 H hE c x w h0 hok
  have hG : (0 : ℝ) ≤ P.Etw (famS P n {c}) (heldF P n {c} (wu c w)) (cfgF P n {c} (yc c.1 x) (wu c w)) + ∑ h ∈ range g.N, ∑ y₁ ∈ RR (famS P n {c}) h, kerX (P.tow (famS P n {c}) (heldF P n {c} (wu c w)) (cfgF P n {c} (yc c.1 x) (wu c w)) h) (P.tow (famS P n {c}) (heldF P n {c} (wu c w)) (cfgF P n {c} (yc c.1 x) (wu c w)) (h + 1)) y₁ +
      1 / 2 * ∑ c' ∈ ({c} : Finset (P.cmp n sR hB).C), ∑ q ∈ (Pfc n c'.1).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR (famS P n {c}) (n + 1)), (P.ftr n c'.1 (cfgF P n {c} (yc c.1 x) (wu c w)) (wu c w c').1 q ^ 2 - P.fpr n c'.1 (cfgF P n {c} (yc c.1 x) (wu c w)) (wu c w c').1 q ^ 2) :=
    add_nonneg (add_nonneg (Etw_nn _ _ _) (sum_nonneg fun h _ => sum_nonneg fun y _ => sq_nonneg _)) (mul_nonneg (by norm_num) (sum_nonneg fun c' _ => sum_nonneg fun q _ => ftr_ge c'.1 _ _ H.e0 q))
  have key := core_abs (x := yc c.1 x) (y := yc c.1 x) (wu c w) hσ H.hN H.K1 H.e0 H.he H.hp H.hs H.hμ hX hcX hread hE (fun u _ => rfl) hok hG hgS (le_of_eq (Real.exp_log hCh0).symm) le_rfl
  rw [prod_singleton, wu_at, ← r1, ← r2] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun c' _ => prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le))
  -- what is kept is dominated
  have h2 := kep_abs H.hN hσ (yc c.1 x) (wu c w) K hok
  rw [prod_singleton, prod_singleton] at h2
  have h3 := comp_dm H.hN hσ (yc c.1 x) (wu c w) H.hpav H.he H.he1 H.hx H.hx1 H.hρ H.e0 H.e1 H.hz2 hok (mem_singleton_self c)
  rw [← h2, wu_at] at h3
  exact (ENNReal.ofReal_le_iff_le_toReal (Dm_fin K _ c.1 w)).1 h3

end One

/-- the facts for good parameters. -/
theorem cv_ok [LamR] {A : RBase} {K cR η δ₀ Ct l1 l2 : ℝ} (hG : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1 / 4) (hK : 100 ≤ K) (hKC : A.CW ≤ K) (hd : 0 < δ₀) (hxd : P.p.xh 0 = δ₀) (hCt : 1 ≤ Ct) (hN : g.N = n + 1)
    (hl1 : ∀ l : ℝ, l1 ≤ l → 2 * K * 256 / δ₀ ^ 2 * l ^ 8 ≤ Real.exp l) (hl2 : ∀ l : ℝ, l2 ≤ l → 1 / δ₀ ^ 2 * l ^ 0 ≤ Real.exp l) (hl : max (-2 * Real.log δ₀) (max l1 l2) ≤ P.LL 0)
    (hvac : ∀ (w : Wd M) (q : Cube M), (P.Fh 0).mS ∅ P.vac0 w q = 0)
    (hint : ∀ n, g.N = n + 1 → ∀ σ : Fam g, IsFam g σ → σ.Nonempty → ∀ (w : Wd M) (z : A0Var M → ℝ), let y₀ : Yy (side M 0) := conf (P.p.eh 0) P.rho z
      (∀ u, own u ∉ RNf σ → ∃ q ∈ WWf σ, |z u| ≤ P.PL Ct * Real.exp (-(dT (own u) q : ℝ) / Ct)) → P.OKw K σ w g.N 0 y₀ → P.OKz K σ y₀ →
        -(Ct ^ 8 * (WWf σ).card + 2 * K * ∑ h ∈ range g.N, ((HO σ h).card : ℝ) + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO σ n \ RR σ (n + 1), ‖(P.tow σ w y₀ (n + 1)).1 q‖ ^ 2) ≤
          ∑ q ∈ univ \ RR σ 0, ((P.Fh 0).WS σ y₀ w q - (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q) + ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q) : Cv P n K Ct := by
  have hη1 : η ≤ 1 := by linarith
  have hN1 : 1 ≤ g.N := by omega
  have hQ := IsP.nums_ok hG h0 h1 hK hd hxd ((le_max_left _ _).trans hl) hN1
  have G1 := hG.mono h0 hη1
  have he : ∀ i, 0 < P.p.eh i := ScP.eh_pos hG
  have hL : ∀ i, i ≤ g.N → 1 ≤ P.LL i := fun i hi => ScP.LL_one hG h0 hη1 hi
  have he1 : ∀ i, i ≤ g.N → P.p.eh i ≤ 1 := fun i hi => by
    rw [eh_LL (he i)]
    exact Real.exp_le_one_iff.2 (by have := hL i hi; linarith)
  have hx : ∀ i, 0 < P.p.xh i := fun i => by have := hG.x_pos; unfold Par.xh; positivity
  have hx0 : ∀ i, P.p.xh i ≤ P.p.xh 0 := fun i => by
    unfold Par.xh
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hG.x_pos.le
  have hx1 : ∀ i, P.p.xh i ≤ 1 := fun i => (hx0 i).trans (hG.x_le.trans hη1)
  have hs0 : g.N - (n + 1) = 0 := by omega
  have e0 : P.p.e₀ = P.p.eh (n + 1) := by unfold Par.eh; rw [hs0, pow_zero, mul_one]
  have x0 : P.p.x₀ = P.p.xh (n + 1) := by unfold Par.xh; rw [hs0, pow_zero, mul_one]
  have q1 := hl1 (P.LL 0) (((le_max_left _ _).trans (le_max_right _ _)).trans hl)
  have q2 := hl2 (P.LL 0) (((le_max_right _ _).trans (le_max_right _ _)).trans hl)
  rw [pow_zero, mul_one] at q2
  have hE' : P.p.eh 0 * Real.exp (P.LL 0) = 1 := by rw [eh_LL (he 0), ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hd2 : 0 < δ₀ ^ 2 := by positivity
  have r1 : 2 * K * P.pk 1 * P.p.eh 0 ≤ δ₀ ^ 2 := by
    have a0 := hL 0 (Nat.zero_le _)
    have a1 : P.LL 1 ≤ 2 * P.LL 0 := by have := FsP.LL_succ G1 0; have h' : P.LL (0 + 1) = P.LL 1 := rfl; linarith
    have a2 : P.pk 1 ≤ 256 * P.LL 0 ^ 8 := by
      unfold RPar.pk
      calc P.LL 1 ^ 8 ≤ (2 * P.LL 0) ^ 8 := pow_le_pow_left₀ (by have := hL 1 hN1; linarith) a1 8
        _ = _ := by ring
    have a3 : 2 * K * 256 * P.LL 0 ^ 8 ≤ δ₀ ^ 2 * Real.exp (P.LL 0) := by
      have : 2 * K * 256 / δ₀ ^ 2 * P.LL 0 ^ 8 = 2 * K * 256 * P.LL 0 ^ 8 / δ₀ ^ 2 := by ring
      rw [this, div_le_iff₀ hd2] at q1
      linarith
    calc 2 * K * P.pk 1 * P.p.eh 0 ≤ (2 * K * 256 * P.LL 0 ^ 8) * P.p.eh 0 := by
          refine mul_le_mul_of_nonneg_right ?_ (he 0).le
          have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * K by linarith)
          linarith
      _ ≤ (δ₀ ^ 2 * Real.exp (P.LL 0)) * P.p.eh 0 := mul_le_mul_of_nonneg_right a3 (he 0).le
      _ = δ₀ ^ 2 := by rw [mul_assoc, mul_comm (Real.exp _), hE', mul_one]
  have p1 : 1 ≤ K := by linarith
  have p2 : P.p.e₀ ≤ 1 := by rw [e0]; exact he1 _ (by omega)
  have p3 : P.p.x₀ ≤ 1 := by rw [x0]; exact hx1 _
  have p4 : ∀ h, h < g.N → 0 ≤ P.pk (h + 1) := fun h _ => by unfold RPar.pk; positivity
  refine Cv.mk hN p1 hCt hG.e_pos p2 hG.x_pos.le p3 he he1 hx hx1 p4 hQ.s_le (hG.μ_le.trans hKC) hQ.r_pos hQ.Pw_one hQ.Pw_r.le (fun h hh => ⟨_, hG.pav h hh⟩) (fun y₀ y h => ?_) (fun q => hvac _ q) (fun c hc i hi q₁ hq₁ => ?_) (hint n hN)
  · unfold Par.cndX at h
    rw [if_pos hQ.sq, hxd] at h
    have h1 : ‖y₀.1 y‖ - δ₀ / P.p.eh 0 ≤ δ₀ / P.p.eh 0 := by
      have h2 : δ₀ * (‖y₀.1 y‖ - δ₀ / P.p.eh 0) ≤ 2 * K * P.pk 1 := (mul_le_mul_of_nonneg_left (le_abs_self _) hd.le).trans h
      have h3 : 2 * K * P.pk 1 ≤ δ₀ * (δ₀ / P.p.eh 0) := by
        rw [← mul_div_assoc, le_div_iff₀ (he 0)]
        nlinarith
      exact le_of_mul_le_mul_left (h2.trans h3) hd
    unfold RPar.rho
    rw [hxd]
    linarith
  · exact (geoDist M κ g P.rh hG.pav hG.rh_mono (IsP.rh_25 hG h0 hη1 hK hN1) _ (HoP.isFam_one hc) i hi).2.2.2.2.2.2.2.1 q₁ hq₁

end CvP

open CvP KeP NewLeanP5 ShipGas in
/-- **T8.** Convergence. -/
theorem convT [LamR] : ConvT := by
  refine TPre.use (RLem.and vacZero heldRd) (TPre.and locThm interBd) fun A hA => ⟨max 100 A.CW, (by norm_num : (1 : ℝ) ≤ 100).trans (le_max_left _ _), fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1 / 4, by norm_num, fun δ₀ hd _ => ⟨1, le_rfl, fun Ct hCt a b _ _ => ?_⟩⟩⟩⟩
  obtain ⟨l1, hl1⟩ := PrP.pow_exp (2 * K * 256 / δ₀ ^ 2) 8
  obtain ⟨l2, hl2⟩ := PrP.pow_exp (1 / δ₀ ^ 2) 0
  obtain ⟨l3, hl31, hl3⟩ := tht_small (Ct ^ 2) 1 one_pos
  refine ⟨max l3 (max (-2 * Real.log δ₀) (max l1 l2)), fun M κ _ g P hG hxd hl H H' => ?_⟩
  obtain ⟨hvac, hheld⟩ := H
  obtain ⟨hloc, hint⟩ := H'
  intro n hN sR hB X hX κ' L E hE
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hK
  have hCv : Cv P n K Ct := cv_ok hG (by norm_num) le_rfl hK100 ((le_max_right _ _).trans hK) hd hxd hCt hN hl1 hl2 ((le_max_right _ _).trans hl) hvac hint
  have hL := hloc n hN sR hB X κ' L E hE
  obtain ⟨_, _, hthE, _⟩ := coup P hG hCv.K1 hN (P.LL 0) rfl Ct
  have hth1 : P.tht Ct ≤ 1 := by rw [hthE]; exact hl3 _ ((le_max_left _ _).trans hl)
  have hth0 : 0 ≤ P.tht Ct := by rw [hthE]; positivity
  have hγ : 0 < A.γ / 4000 := by have := hA.γ_pos; positivity
  obtain ⟨hres, htie⟩ := res_tie hE hCt hγ (by linarith [hCv.hPw]) hth0 hth1 hL
  choose cX hcX using hX.bdd
  refine ⟨fun c => ?_, hres, htie⟩
  obtain ⟨C, hC, hb⟩ := comp_pt hCv hE hX hcX (fun c hc => ((hheld n hN X hX.meas).2 c hc).1 hX.reads) hL.2.2 c
  refine ⟨fun w => C * (Dm P n K (dpS (famS P n {c})) c.1 w).toReal, ?_, hb⟩
  show Integrable (fun w : HV n c.1 × RLb (g := g) c.1 => C * (Dm P n K (dpS (famS P n {c})) c.1 w).toReal) ((mHV n c.1).prod (P.mRL c.1))
  exact (integrable_toReal_of_lintegral_ne_top (Dm_ms K _ c.1).aemeasurable (Dm_int (by linarith) _ c.1 hCv.he hCv.hρ hCv.e0 hCv.e1 hCv.x0 hCv.x1)).const_mul C

end

end PaperLean

#print axioms PaperLean.convT
