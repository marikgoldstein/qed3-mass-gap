import PaperLastA

/-!
# `FarTot`: the exponent of the empty structure at labels that decay away from a set

`farTot : FarTot` (Paper/PaperThCG.lean), no hypotheses (`LocHyp` is not used). Helpers in `PaperLean.FaP`:

1. Part A (copy of what `InterBd` uses): `osc` : two values of a function of a system; `ssh_le`, `near_ex`, `sum_D` : distances from a set and sums of `exp(-D/C)`; `wt_lab` : the weights of the switches of the labels with the numbers `exp(D/Ct)`.
2. Part B: `vS` : the labels with one switch for every cube; `adm_lab` : they are admissible at the height 0 (`StartF`); `en_lab` : in the norms, the energy on the torus minus its second order part (`LhP.tay_main`) and minus the hole-free energy (`C1P.Nu.val`).
3. Part C: `tm_NB` : the term of a cube has the norm `Ct` (`IndC1`); `far_pt` : all switches on minus all off; `VaF_e` : this difference is the local term; `far_fin` : the sum over the cubes.
4. Part D: `f0T` : the facts at the height 0 (`LhP.F0`, `LhP.F1`), with the choice of the constants of `locHyp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FaP

section partA
open NewLeanP5

/-! ## general facts -/

/-- two values of a function of a system, if every parameter has a large weight at `q`. -/
theorem osc {Q : Type} {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B W₀ : ℝ} (h : s.NB q F B) (hW : ∀ i : s.I, W₀ ≤ s.wt q {i}) (hW0 : 0 < W₀) (ω ω' : s.Om) : ‖F ω - F ω'‖ ≤ 2 * B / W₀ := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  rw [le_div_iff₀ hW0, h3, h3, ← Finset.sum_sub_distrib]
  calc ‖∑ T, (f T ω - f T ω')‖ * W₀ ≤ (∑ T, ‖f T ω - f T ω'‖) * W₀ := mul_le_mul_of_nonneg_right (norm_sum_le _ _) hW0.le
    _ ≤ ∑ T, 2 * (s.wt q T * b T) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun T _ => ?_
      rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · rw [(h1 ∅).2 ω ω' fun i hi => absurd hi (Finset.notMem_empty i), sub_self, norm_zero, zero_mul]
        exact mul_nonneg two_pos.le (mul_nonneg (zero_le_one.trans (s.one_le _ _)) (h1 ∅).1)
      · have h5 : W₀ ≤ s.wt q T := (hW i).trans (s.wt_mono _ _ _ (Finset.singleton_subset_iff.2 hi))
        have h6 : ‖f T ω - f T ω'‖ ≤ 2 * b T := (norm_sub_le _ _).trans (by linarith [h2 T ω, h2 T ω'])
        calc _ ≤ (2 * b T) * s.wt q T := mul_le_mul h6 h5 hW0.le (by linarith [(h1 T).1])
          _ = _ := by ring
    _ = 2 * ∑ T, s.wt q T * b T := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * B := by linarith

/-- the sums over the shells with a small rate. -/
theorem ssh_le {C : ℝ} (hC : 1 ≤ C) : ToP.Ssh (1 / C) ≤ 1600 * C ^ 4 := by
  have hC0 : 0 < C := by linarith
  set t : ℝ := 1 / C with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hC0]; exact hC
  have htC : t * C = 1 := by rw [ht]; field_simp
  have hq0 : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
  have hq1 : Real.exp (-(t / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hterm : ∀ r : ℕ, (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-t * r) ≤ 384 * C ^ 3 * Real.exp (t / 4) * Real.exp (-(t / 2)) ^ r := fun r => by
    have hx : 0 ≤ t * (2 * (r : ℝ) + 1) / 4 := by positivity
    have h1 := Real.pow_div_factorial_le_exp _ hx 3
    have h2 : (t * (2 * (r : ℝ) + 1) / 4) ^ 3 ≤ 6 * Real.exp (t * (2 * (r : ℝ) + 1) / 4) := by
      rw [div_le_iff₀ (by positivity)] at h1
      have : ((3).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [this] at h1; linarith
    have h3 : (2 * (r : ℝ) + 1) ^ 3 ≤ 384 * C ^ 3 * Real.exp (t * (2 * (r : ℝ) + 1) / 4) := by
      have e : (2 * (r : ℝ) + 1) ^ 3 = 64 * C ^ 3 * (t * (2 * (r : ℝ) + 1) / 4) ^ 3 := by
        have : C ^ 3 * t ^ 3 = 1 := by rw [← mul_pow, mul_comm, htC, one_pow]
        calc _ = (C ^ 3 * t ^ 3) * (2 * (r : ℝ) + 1) ^ 3 := by rw [this, one_mul]
          _ = _ := by ring
      rw [e]
      calc _ ≤ 64 * C ^ 3 * (6 * Real.exp (t * (2 * (r : ℝ) + 1) / 4)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, mul_assoc, mul_assoc (384 * C ^ 3), ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hs := (summable_geometric_of_lt_one hq0.le hq1).mul_left (384 * C ^ 3 * Real.exp (t / 4))
  have h4 := (ToP.Ssh_summable ht0).tsum_le_tsum hterm hs
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1] at h4
  have h5 : (1 - Real.exp (-(t / 2)))⁻¹ ≤ 3 * C := by
    have h6 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have h7 : Real.exp (-(t / 2)) ≤ (1 + t / 2)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h6
    have h8 : (3 * C)⁻¹ ≤ 1 - Real.exp (-(t / 2)) := by
      have h9 : (3 * C)⁻¹ = t / 3 := by rw [ht]; field_simp
      have h10 : (1 + t / 2)⁻¹ ≤ 1 - t / 3 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      rw [h9]; linarith
    calc _ ≤ ((3 * C)⁻¹)⁻¹ := inv_anti₀ (by positivity) h8
      _ = _ := inv_inv _
  have h11 : Real.exp (t / 4) ≤ 4 / 3 := by
    have h12 := Real.exp_bound_div_one_sub_of_interval (x := t / 4) (by positivity) (by linarith)
    refine h12.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h0 : ToP.Ssh t = ∑' r : ℕ, (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-t * r) := rfl
  rw [h0]
  refine h4.trans ?_
  calc _ ≤ 384 * C ^ 3 * (4 / 3) * (3 * C) := mul_le_mul (mul_le_mul_of_nonneg_left h11 (by positivity)) h5 (inv_nonneg.2 (by linarith)) (by positivity)
    _ = 1536 * C ^ 4 := by ring
    _ ≤ _ := by nlinarith [pow_pos hC0 4]

variable {M κ : ℕ} [NeZero M]

/-- the distance from a set. -/
theorem near_ex {W : Finset (Cube M)} (hW : W.Nonempty) : ∃ D : Cube M → ℕ, (∀ q, ∃ w ∈ W, D q = dT q w) ∧ ∀ q, ∀ w ∈ W, D q ≤ dT q w := by
  have h : ∀ q : Cube M, ∃ w ∈ W, ∀ w' ∈ W, dT q w ≤ dT q w' := fun q => Finset.exists_min_image W (dT q) hW
  choose w hw hw' using h
  exact ⟨fun q => dT q (w q), fun q => ⟨w q, hw q, rfl⟩, hw'⟩

theorem sum_D {W : Finset (Cube M)} {D : Cube M → ℕ} (hD : ∀ q, ∃ w ∈ W, D q = dT q w) {C : ℝ} (hC : 1 ≤ C) : ∑ q, Real.exp (-(D q : ℝ) / C) ≤ 1600 * C ^ 4 * W.card := by
  have hC0 : 0 < C := by linarith
  have h1 : ∀ q : Cube M, Real.exp (-(D q : ℝ) / C) ≤ ∑ w ∈ W, Real.exp (-(1 / C) * (dT w q : ℝ)) := fun q => by
    obtain ⟨w, hw, e⟩ := hD q
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun w => Real.exp (-(1 / C) * (dT w q : ℝ))) (fun w _ => (Real.exp_pos _).le) hw)
    rw [e, MiP.dT_comm q w]; congr 1; ring
  refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => 1600 * C ^ 4) fun w _ => ?_).trans (le_of_eq ?_)
  · exact (ToP.shell (cubesD M) (by positivity) w).trans (ssh_le hC)
  · rw [Finset.sum_const, nsmul_eq_mul]; ring

variable [LamR]
variable {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Ct : ℝ}

theorem fam_e : IsFam g (∅ : Fam g) := ⟨fun s hs => absurd hs (Finset.notMem_empty _), fun s hs => absurd hs (Finset.notMem_empty _)⟩
theorem HO_e {h : ℕ} (hh : h < g.N) : HO (∅ : Fam g) h = ∅ := by rw [GeP.HO_union fam_e hh, Finset.biUnion_empty]
theorem RR_e {h : ℕ} (hh : h ≤ g.N) : RR (∅ : Fam g) h = ∅ := by rw [GeP.RR_union fam_e hh, Finset.biUnion_empty]

/-! ## weights -/

/-- the system of the labels of `StartF`. -/
abbrev swZ (g : Geom M κ) (Z : Finset (Cube M)) (a : ↥Z → ℝ) (r : ℝ) (ha : ∀ q, 1 ≤ a q) (hr : 0 ≤ r) : Wts (Si (side M g.N)) ↥Z :=
  swL (g := g) 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a r (fun q => ovC_ne q.1) ha hr

theorem swZ_sys {Z : Finset (Cube M)} {a : ↥Z → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {ha : ∀ q, 1 ≤ a q} {hr : 0 ≤ γ / 3} (J : Fam g) (hr' : 0 ≤ γ / 20) : AdmSys γ 0 (swZ g Z a (γ / 3) ha hr).swi J (γ / 20) hr' := by
  have h : SysH g.N 0 (1 / 3 * γ) (swZ g Z a (γ / 3) ha hr).swi := by
    have h1 := netWts_lip (d := dT) (pl := fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a (γ / 3 * (1 / 5 : ℝ) ^ (g.N - 0)) (fun q => ovC_ne q.1) ha (by positivity) (fun _ => Bool)
    refine TaP.lip_mono h1 (le_of_eq ?_); ring
  exact C3P.sys_reg hγ (by norm_num) (by norm_num) h J hr'

theorem wt_inl {h : ℕ} {s : Sys (Si (side M g.N))} {J : Fam g} {r : ℝ} {hr : 0 ≤ r} (x : Si (side M g.N)) (i : s.I) : s.wt x {i} ≤ (sysJ h s J r hr).wt x {(Sum.inl i : s.I ⊕ ↥J)} := by
  have e : lft ({Sum.inl i} : Finset (s.I ⊕ ↥J)) = {i} := by ext j; simp [lft]
  show _ ≤ s.wt x (lft ({Sum.inl i} : Finset (s.I ⊕ ↥J))) * (regW h J r hr).wt x (rgt ({Sum.inl i} : Finset (s.I ⊕ ↥J)))
  rw [e]
  exact le_mul_of_one_le_right (zero_le_one.trans (s.one_le _ _)) ((regW h J r hr).one_le _ _)

/-- distances seen from the unit lattice. -/
theorem d_low {x z : Si (side M g.N)} {q : Si (side M 0)} (hx : prj g.N 0 x = q) : ((dT (M := M) q (up M g.N z) : ℕ) : ℝ) - 1 ≤ (1 / 5 : ℝ) ^ (g.N - 0) * (dT x z : ℝ) := by
  have h1 := TaP.dT_prj_low (M := M) (Nat.zero_le g.N) x z
  have h2 : prj g.N 0 z = up M g.N z := ShQ.up_prj (Nat.zero_le g.N) z
  rw [hx, h2] at h1
  have h3 : (5 : ℝ) ^ (g.N - 0) * (dT (M := M) q (up M g.N z) : ℝ) + 1 ≤ (dT x z : ℝ) + 5 ^ (g.N - 0) := by exact_mod_cast h1
  have h4 : (0 : ℝ) < 5 ^ (g.N - 0) := by positivity
  have h5 : (1 / 5 : ℝ) ^ (g.N - 0) = (5 ^ (g.N - 0))⁻¹ := by rw [one_div, inv_pow]
  rw [h5, inv_mul_eq_div, le_div_iff₀ h4]
  linarith

/-- the weight of the switch of the labels of a cube, with the numbers `exp(D/Ct)`. -/
theorem wt_lab {W : Finset (Cube M)} {D : Cube M → ℕ} (hD0 : ∀ q, ∃ w ∈ W, D q = dT q w) (hD : ∀ q, ∀ w ∈ W, D q ≤ dT q w) {Z : Finset (Cube M)} {a : ↥Z → ℝ} {r : ℝ} {ha : ∀ q, 1 ≤ a q} {hr : 0 ≤ r} (hr1 : 1 / Ct ≤ r) (hC : 1 ≤ Ct)
    (haD : ∀ q, a q = Real.exp ((D q.1 : ℝ) / Ct)) {q : Si (side M 0)} {x : Si (side M g.N)} (hx : prj g.N 0 x = q) (q' : ↥Z) : Real.exp ((D q : ℝ) / Ct - 1) ≤ (swZ g Z a r ha hr).swi.wt x {q'} := by
  let pl : ↥Z → Finset (Si (side M g.N)) := fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ
  have e : (swZ g Z a r ha hr).swi.wt x {q'} = (∏ i ∈ ({q'} : Finset ↥Z), a i) * Real.exp (r * (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT pl x {q'} : ℝ)) := rfl
  rw [e, Finset.prod_singleton, haD, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  obtain ⟨z, hz, h1⟩ := netLow (Q := Si (side M g.N)) dT pl MiP.cubesT (fun q => ovC_ne q.1) x {q'} q' (Finset.mem_singleton_self q')
  have h2 : pl q' = ovC (g := g) q'.1 := by
    obtain ⟨y, hy⟩ := VaP.prj_surj (M := M) (N := g.N) 0 (Nat.zero_le _) (show Si (side M 0) from q'.1)
    exact if_pos ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← ShQ.up_prj (Nat.zero_le g.N) y, hy]; rfl⟩⟩
  have hz2 : z ∈ ovC (g := g) q'.1 := by rw [← h2]; exact hz
  have h3 : up M g.N z = q'.1 := by
    unfold ovC at hz2
    exact (Finset.mem_filter.1 hz2).2
  obtain ⟨w₀, hw₀, e₀⟩ := hD0 q'.1
  have h4 : D q ≤ dT (M := M) q q'.1 + D q'.1 := (hD q w₀ hw₀).trans (by rw [e₀]; exact MiP.dT_tri (n := M) q q'.1 w₀)
  have h5 := d_low (z := z) hx
  rw [h3] at h5
  have h6 : (dT x z : ℝ) ≤ netp dT pl x {q'} := by exact_mod_cast h1
  have h7 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT pl x {q'} : ℝ) := by positivity
  have h8 : (D q : ℝ) ≤ (dT (M := M) q q'.1 : ℕ) + D q'.1 := by exact_mod_cast h4
  have h9 : (D q : ℝ) - 1 - D q'.1 ≤ (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT pl x {q'} : ℝ) := by
    have := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - 0) by positivity)
    linarith
  have hC0 : 0 < Ct := by linarith
  have h10 : 1 / Ct ≤ 1 := by rw [div_le_one hC0]; exact hC
  have h11 : 0 < 1 / Ct := by positivity
  have h12 : 1 / Ct * ((D q : ℝ) - 1 - D q'.1) ≤ r * ((1 / 5 : ℝ) ^ (g.N - 0) * (netp dT pl x {q'} : ℝ)) := (mul_le_mul_of_nonneg_left h9 h11.le).trans (mul_le_mul_of_nonneg_right hr1 h7)
  have h13 : 1 / Ct * ((D q : ℝ) - 1 - D q'.1) = (D q : ℝ) / Ct - 1 / Ct - (D q'.1 : ℝ) / Ct := by ring
  rw [h13] at h12
  have h14 : r * (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT pl x {q'} : ℝ) = r * ((1 / 5 : ℝ) ^ (g.N - 0) * (netp dT pl x {q'} : ℝ)) := by ring
  rw [h14]; linarith

end partA

section partB
open NewLeanP5 LhP

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

/-- the labels of a state: the labels of a cube are 0 if its switch is off. -/
def vS (x : A0Var M → ℝ) (b : ↥(univ : Finset (Cube M)) → Bool) (u : A0Var M) : ℝ := if b ⟨own u, Finset.mem_univ _⟩ = true then x u else 0

theorem vS_on (x : A0Var M → ℝ) : vS x (fun _ => true) = x := funext fun u => if_pos rfl
theorem vS_off (x : A0Var M → ℝ) : vS x (fun _ => false) = 0 := funext fun u => if_neg Bool.false_ne_true
theorem vS_le (x : A0Var M → ℝ) (b : ↥(univ : Finset (Cube M)) → Bool) (u : A0Var M) : |vS x b u| ≤ |x u| := by
  unfold vS; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

variable [LamR]
variable {A : RBase} {K cR Ct Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ}

/-- a function of the labels of one cube, in the norms. -/
theorem lab_NB {a : ↥(univ : Finset (Cube M)) → ℝ} {r : ℝ} {ha : ∀ q, 1 ≤ a q} {hr : 0 ≤ r} {x : A0Var M → ℝ} (u : A0Var M) {p : Si (side M g.N)} (hp : prj g.N 0 p = own u) (φ : ℝ → ℝ) {m B : ℝ} (h0 : |φ 0| ≤ m) (h1 : |φ (x u)| ≤ m) (hB : a ⟨own u, Finset.mem_univ _⟩ * m ≤ B) :
    (swZ g univ a r ha hr).swi.NB p (fun b => ((φ (vS x (fun q => (b q : Bool)) u) : ℝ) : ℂ)) B := by
  refine (StF.nb_sw (g := g) (a := a) (r := r) (ha := ha) (hr := hr) ⟨own u, Finset.mem_univ _⟩ hp (fun b => φ (vS x b u)) (B := m) (fun b => ?_) fun b b' hb => ?_).mono hB
  · unfold vS; split_ifs
    · exact h1
    · exact h0
  · unfold vS; rw [hb]

/-- the admissible family of the labels, without regions. -/
theorem adm_lab (H : F0 P A K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (w : Wd M) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ P.PL Ct) {a : ↥(univ : Finset (Cube M)) → ℝ} (ha : ∀ q, 1 ≤ a q) (hr : 0 ≤ A.γ / 3) (hax : ∀ u, a ⟨own u, Finset.mem_univ _⟩ * |x u| ≤ P.PL Ct) :
    P.Adm K cR 1 0 (swZ g univ a (A.γ / 3) ha hr).swi ∅ ∅ w fun b _ => conf (P.p.eh 0) P.rho (vS x fun q => (b q : Bool)) := by
  have h := H.B.st ∅ ∅ (by rw [Finset.union_empty]; exact fam_e) (Finset.disjoint_empty_left _) w x (fun u _ => hx u)
  rw [Finset.union_empty] at h
  have hw : P.OKw K (∅ : Fam g) w g.N 0 (conf (P.p.eh 0) P.rho x) := okw_empty w g.N 0 (Nat.zero_add _) _
  have ho : P.OKz K (∅ : Fam g) (conf (P.p.eh 0) P.rho x) := okz_iff.2 fun e he => by
    obtain ⟨z, -, hz⟩ := he
    exact absurd hz (Finset.notMem_empty z)
  have h2 := (h hw ho).2 univ (fun c hc => absurd hc (Finset.notMem_empty _)) a ha hr fun q u hu => by
    obtain ⟨q, hq⟩ := q
    subst hu
    exact ((hax u).trans H.PLV).trans H.aV
  convert h2 using 4 with b k
  funext u
  unfold vS
  by_cases hb : (b ⟨own u, Finset.mem_univ _⟩ : Bool) = true
  · refine (if_pos hb).trans (if_neg ?_).symm
    rintro (⟨c, -, -⟩ | ⟨⟨q, hq⟩, h3, h4⟩)
    · exact absurd c.2 (Finset.notMem_empty _)
    · subst h4; exact Bool.false_ne_true (h3.symm.trans hb)
  · refine (if_neg hb).trans (if_pos (Or.inr ⟨⟨own u, Finset.mem_univ _⟩, ?_, rfl⟩)).symm
    exact Bool.eq_false_iff.2 hb

/-- the energy of the critical configuration on the torus and its second order part, against the hole-free energy. -/
theorem en_lab (H : F0 P A K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ P.PL Ct) {a : ↥(univ : Finset (Cube M)) → ℝ} {ha : ∀ q, 1 ≤ a q} {hr : 0 ≤ A.γ / 3} (hax : ∀ u, a ⟨own u, Finset.mem_univ _⟩ * |x u| ≤ P.PL Ct)
    {q : Cube M} {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    (swZ g univ a (A.γ / 3) ha hr).swi.NB p (fun b => ((enR P.p (P.p.eh 0) q (vS x fun q => (b q : Bool)) - qdR P.p (P.p.eh 0) q (vS x fun q => (b q : Bool)) : ℝ) : ℂ)) CT ∧
    (swZ g univ a (A.γ / 3) ha hr).swi.NB p (fun b => ((enR P.p (P.p.eh 0) q (vS x fun q => (b q : Bool)) - P.eLh 0 (conf (P.p.eh 0) P.rho (vS x fun q => (b q : Bool))) q : ℝ) : ℂ)) 1 := by
  have hγ := H.γ0
  have hγ1 := H.γ1
  have hS0 : SysH g.N 0 (A.γ / 3) (swZ g univ a (A.γ / 3) ha hr).swi :=
    netWts_lip (d := dT) (pl := fun q : ↥(univ : Finset (Cube M)) => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a (A.γ / 3 * (1 / 5 : ℝ) ^ (g.N - 0)) (fun q => ovC_ne q.1) ha (by positivity) (fun _ => Bool)
  have hS : SysH g.N 0 A.gM (swZ g univ a (A.γ / 3) ha hr).swi := CoP.sys_mono hS0 (by linarith)
  have hE := (H.E.X.cE 0 (Nat.zero_le _)).loc
  have hv : ∀ (u : A0Var M) (p : Si (side M g.N)), prj g.N 0 p = own u → (swZ g univ a (A.γ / 3) ha hr).swi.NB p (fun b => ((vS x (fun q => (b q : Bool)) u : ℝ) : ℂ)) (RPar.aa P K Ct * P.PL Ct) := fun u p hp =>
    lab_NB u hp (fun t => t) (m := |x u|) (by rw [abs_zero]; exact abs_nonneg _) le_rfl ((hax u).trans H.PLV)
  have hvP : ∀ b u, |vS x b u| ≤ P.PL Ct := fun b u => (vS_le x b u).trans (hx u)
  have hV := H.V0
  have h1 : P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * (RPar.aa P K Ct * P.PL Ct) ≤ A.k.c₂ := by
    refine le_trans ?_ H.t1
    have h2 : RPar.aa P K Ct * P.PL Ct ≤ 2 * T * (RPar.aa P K Ct * P.PL Ct) := by nlinarith [H.T2]
    have := mul_le_mul_of_nonneg_left h2 H.e0.le
    linarith
  have h1' : P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * P.PL Ct ≤ A.k.c₂ := by
    have := mul_le_mul_of_nonneg_left H.PLV H.e0.le
    linarith
  constructor
  · exact (tay_main H.ba0 hE H.E.N.good.e_pos hS H.e0.le H.V0 H.T2 H.t1 H.t2 (v := fun (b : (swZ g univ a (A.γ / 3) ha hr).swi.Om) => vS x fun q => (b q : Bool)) hv hp).1.mono H.t4
  · obtain ⟨a1, -, a3⟩ := Fv_fam H.ba0 hS H.e0.le hV.le h1 (v := fun (b : (swZ g univ a (A.γ / 3) ha hr).swi.Om) u => ((vS x (fun q => (b q : Bool)) u : ℝ) : ℂ)) hv
    have hR : AdS.Rf P.p 0 (swZ g univ a (A.γ / 3) ha hr).swi (fun b => Fv P.p (P.p.eh 0) fun u => ((vS x (fun q => (b q : Bool)) u : ℝ) : ℂ)) cR :=
      ⟨a1, fun b => Fv_real H.ba0 H.e0.le hV.le h1 fun u => (hvP _ u).trans H.PLV, MiP.FBd.mono' a3 H.t3⟩
    have hc : ∀ (b : (swZ g univ a (A.γ / 3) ha hr).swi.Om) (r : Pl (side M g.N)), dT (prj g.N 0 r.1) (q : Si (side M 0)) ≤ P.rh 0 / 2 → ‖cur (Fv P.p (P.p.eh 0) fun u => ((vS x (fun q => (b q : Bool)) u : ℝ) : ℂ)).α r‖ ≤ P.Omg K 0 * (1 / 25 : ℝ) ^ (g.N - 0) := fun b r _ =>
      (cur_lab H.ba0 H.F3' H.e0.le H.PL0 H.c1 H.c2 h1' (v := fun u => ((vS x (fun q => (b q : Bool)) u : ℝ) : ℂ)) (fun u => by rw [Complex.norm_real]; exact hvP _ u) r).trans (mul_le_mul_of_nonneg_right H.c3 (by positivity))
    have hrf : ∀ (b : (swZ g univ a (A.γ / 3) ha hr).swi.Om), P.IsRef 0 (Fv P.p (P.p.eh 0) fun u => ((vS x (fun q => (b q : Bool)) u : ℝ) : ℂ)) (conf (P.p.eh 0) P.rho (vS x fun q => (b q : Bool))) (fun _ => 0) (q : Si (side M 0)) (P.rh 0) := fun b =>
      isRef_lab H.ba0 H.e0 H.PL0 h1' (hvP _) fun u _ => rfl
    have v1 := (H.E.N.val (Nat.zero_le _) H.E.N.ok.gM_pos le_rfl hE hS hR hc hrf).2.2 (A.gM / 2) (by linarith) (by linarith) (CoP.sys_mono hS0 (by linarith)) p hp
    refine ((C1P.nb_div H.E.N.good.e_pos v1).congr fun b => ?_).mono H.c4
    refine congrArg (fun t : ℝ => (t : ℂ)) ?_
    rw [Complex.sub_re, sub_div]
    rfl

end partB

section partC
open NewLeanP5 LhP

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Ct Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ}

/-- the term of a cube for the empty structure at given labels. -/
def tm (P : RPar g) (w : Wd M) (q : Cube M) (z : A0Var M → ℝ) : ℝ :=
  (P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho z) w q + (P.Fh 0).mS ∅ (conf (P.p.eh 0) P.rho z) w q - qdR P.p (P.p.eh 0) q z - Real.log (1 + z (Sum.inl q) / P.rho)

/-- the term of a cube with the switches of the labels, in the norms. -/
theorem tm_NB (H : F0 P A K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (N : F1 P A K Ct CT) (w : Wd M) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ P.PL Ct) {a : ↥(univ : Finset (Cube M)) → ℝ} {ha : ∀ q, 1 ≤ a q} {hr : 0 ≤ A.γ / 3} (hax : ∀ u, a ⟨own u, Finset.mem_univ _⟩ * |x u| ≤ P.PL Ct)
    {q : Cube M} {p : Si (side M g.N)} (hp : prj g.N 0 p = (q : Si (side M 0))) :
    (sysJ 0 (swZ g univ a (A.γ / 3) ha hr).swi (∅ : Fam g) (A.γ / 20) H.γ20).NB p (fun ω => ((tm P w q (vS x fun q => (ordO ω q : Bool)) : ℝ) : ℂ)) Ct := by
  have hN0 := H.B.N0
  have hq0 : (q : Si (side M 0)) ∉ RR (∅ : Fam g) 0 := by rw [RR_e (Nat.zero_le _)]; exact Finset.notMem_empty _
  have hmiss : ∀ x', dT x' (q : Si (side M 0)) ≤ P.rh 0 → x' ∉ dpS (∅ : Fam g) 0 := C1P.miss0 H.E.N.good (fun i => ?_) hN0 hq0
  swap
  · have h1 := H.E.N.rh100 1 hN0
    have h2 : ∀ i, 1 ≤ P.rh (i + 1) := fun i => by
      induction i with
      | zero => show 1 ≤ P.rh 1; omega
      | succ i ih => exact ih.trans (H.E.N.good.rh_mono (i + 1))
    cases i with
    | zero => rw [H.E.N.good.rh_zero.1]; omega
    | succ i => exact h2 i
  have hs := swZ_sys (g := g) (a := a) (ha := ha) (hr := hr) H.γ0.le (∅ : Fam g) H.γ20
  have hI := H.ind.C1 ∅ ∅ w _ (A.γ / 20) H.γ20 _ (by rw [Finset.union_empty]; exact fam_e) (Finset.disjoint_empty_left _) hs (adm_lab H w hx ha hr hax) (q : Si (side M 0)) hq0 (fun c hc => absurd hc (Finset.notMem_empty _)) hmiss p hp
  obtain ⟨i1, -, i3⟩ := hI
  obtain ⟨i3, -⟩ := i3 fun z hz => by rw [RR_e (Nat.zero_le _)] at hz; exact absurd hz (Finset.notMem_empty _)
  obtain ⟨e1, e2⟩ := en_lab H hx (ha := ha) (hr := hr) hax hp
  have l1 := NeP.fst_NB (s' := (regW 0 (∅ : Fam g) (A.γ / 20) H.γ20).swi) e1
  have l2 := NeP.fst_NB (s' := (regW 0 (∅ : Fam g) (A.γ / 20) H.γ20).swi) e2
  have hlog : (swZ g univ a (A.γ / 3) ha hr).swi.NB p (fun b => ((Real.log (1 + vS x (fun q => (b q : Bool)) (Sum.inl q) / P.rho) : ℝ) : ℂ)) 1 := by
    have hr0 := H.r0
    refine lab_NB (Sum.inl q : A0Var M) hp (fun t => Real.log (1 + t / P.rho)) (m := 2 * (|x (Sum.inl q)| / P.rho)) ?_ ?_ ?_
    · simp only [zero_div, add_zero, Real.log_one, abs_zero]; positivity
    · have h1 : |x (Sum.inl q) / P.rho| = |x (Sum.inl q)| / P.rho := by rw [abs_div, abs_of_pos hr0]
      rw [← h1]
      refine log_le ?_
      rw [h1]
      exact (div_le_div_of_nonneg_right (hx _) hr0.le).trans H.r1
    · have h1 := hax (Sum.inl q : A0Var M)
      have h2 := div_le_div_of_nonneg_right h1 hr0.le
      have h3 := H.r1
      calc _ = 2 * (a ⟨own (Sum.inl q : A0Var M), Finset.mem_univ _⟩ * |x (Sum.inl q)| / P.rho) := by ring
        _ ≤ 1 := by linarith
  have l3 := NeP.fst_NB (s' := (regW 0 (∅ : Fam g) (A.γ / 20) H.γ20).swi) hlog
  have hep := H.ep1
  have hCF := N.CF
  have hK := N.K1
  refine ((((i1.add i3).add (l1.sub l2)).sub l3).congr fun ω => ?_).mono (?_ : K + RPar.ep0 P A K + (CT + 1) + 1 ≤ Ct)
  · have e0 : stK (∅ : Fam g) ∅ (kapO ω) = ∅ := LaP.stK_empty _ _
    rw [e0, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    refine congrArg (fun t : ℝ => (t : ℂ)) ?_
    unfold tm
    have key : ∀ W m e E Q l : ℝ, W + m - Q - l = W + (m - e) + (E - Q - (E - e)) - l := fun W m e E Q l => by ring
    exact key _ _ _ _ _ _
  · linarith

/-- **the term of a cube for the empty structure**: it decays with the labels. -/
theorem far_pt (H : F0 P A K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (N : F1 P A K Ct CT) (hC3 : 1 / Ct ≤ A.γ / 3) {W : Finset (Cube M)} {D : Cube M → ℕ} (hD0 : ∀ q, ∃ w ∈ W, D q = dT q w) (hD : ∀ q, ∀ w ∈ W, D q ≤ dT q w) (w : Wd M) {x : A0Var M → ℝ}
    (hx : ∀ u, |x u| ≤ P.PL Ct * Real.exp (-(D (own u) : ℝ) / Ct)) (q : Cube M) : |tm P w q x - tm P w q 0| ≤ 6 * Ct * Real.exp (-(D q : ℝ) / Ct) := by
  have hC1 : 1 ≤ Ct := by linarith [N.Ct4]
  have hC0 : 0 < Ct := by linarith
  have hr : 0 ≤ A.γ / 3 := H.γ3
  have hx' : ∀ u, |x u| ≤ P.PL Ct := fun u => (hx u).trans (mul_le_of_le_one_right H.PL0 (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hC0.le)))
  have hax : ∀ u : A0Var M, Real.exp ((D (own u) : ℝ) / Ct) * |x u| ≤ P.PL Ct := fun u => by
    refine le_trans (mul_le_mul_of_nonneg_left (hx u) (Real.exp_pos _).le) (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
  obtain ⟨p, hp⟩ := VaP.prj_surj (M := M) (N := g.N) 0 (Nat.zero_le _) (q : Si (side M 0))
  have ha : ∀ q : ↥(univ : Finset (Cube M)), 1 ≤ Real.exp ((D q.1 : ℝ) / Ct) := fun q => Real.one_le_exp (by positivity)
  have h := tm_NB H N w hx' (a := fun q => Real.exp ((D q.1 : ℝ) / Ct)) (ha := ha) (hr := hr) hax hp
  let S := (swZ g univ (fun q => Real.exp ((D q.1 : ℝ) / Ct)) (A.γ / 3) ha hr).swi
  let ω₁ : (sysJ 0 S (∅ : Fam g) (A.γ / 20) H.γ20).Om := pairO (fun _ => true) (fun _ => true)
  let ω₀ : (sysJ 0 S (∅ : Fam g) (A.γ / 20) H.γ20).Om := pairO (fun _ => false) (fun _ => false)
  have hwt : ∀ i, Real.exp ((D q : ℝ) / Ct - 1) ≤ (sysJ 0 S (∅ : Fam g) (A.γ / 20) H.γ20).wt p {i} := by
    rintro (i | c)
    · exact (wt_lab hD0 hD (r := A.γ / 3) hC3 hC1 (fun _ => rfl) hp i).trans (wt_inl p i)
    · exact absurd c.2 (Finset.notMem_empty _)
  have h1 := osc h hwt (Real.exp_pos _) ω₁ ω₀
  have h2 : ‖((tm P w q (vS x fun _ => true) : ℝ) : ℂ) - ((tm P w q (vS x fun _ => false) : ℝ) : ℂ)‖ ≤ 2 * Ct / Real.exp ((D q : ℝ) / Ct - 1) := h1
  rw [vS_on, vS_off, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  refine h2.trans ?_
  have e : -((D q : ℝ) / Ct - 1) = 1 + -(D q : ℝ) / Ct := by ring
  rw [div_eq_mul_inv, ← Real.exp_neg, e, Real.exp_add]
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos (-(D q : ℝ) / Ct)
  have h5 : Real.exp 1 * Real.exp (-(D q : ℝ) / Ct) ≤ 3 * Real.exp (-(D q : ℝ) / Ct) := mul_le_mul_of_nonneg_right (by linarith) h4.le
  calc _ ≤ 2 * Ct * (3 * Real.exp (-(D q : ℝ) / Ct)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- the local term of the first kind for the empty structure. -/
theorem VaF_e (hee : 0 < P.p.eh 0) (n : ℕ) {sR : ℕ} {hB : GeomB g sR} (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (q : Cube M) :
    VaF P n q ∅ x w = tm P (heldF P n ∅ w) q x - tm P (heldF P n ∅ w) q 0 := by
  have e1 : famS P n (∅ : Finset (P.cmp n sR hB).C) = ∅ := Finset.image_empty _
  have hH : ∀ u : A0Var M, u ∉ (P.cmp n sR hB).HH ∅ := fun u hu => by
    obtain ⟨c, hc, -⟩ := (IsP.mem_HH u).1 hu
    exact absurd hc (Finset.notMem_empty c)
  have e2 : cfgF P n (∅ : Finset (P.cmp n sR hB).C) x w = conf (P.p.eh 0) P.rho x := congrArg (conf (n := M) (P.p.eh 0) P.rho) (funext fun u => IsP.labF_out x w (hH u))
  have e3 : (fun u => if u ∈ (P.cmp n sR hB).HH (∅ : Finset (P.cmp n sR hB).C) then 0 else x u) = x := funext fun u => if_neg (hH u)
  have e4 := LaP.Fh_rd P (Nat.zero_le g.N) (∅ : Fam g) fam_e P.vac0 (heldF P n (∅ : Finset (P.cmp n sR hB).C) w) (fun _ => 0) (fun i _ hi x hx => by rw [HO_e hi] at hx; exact absurd hx (Finset.notMem_empty _))
  have hR : (q : Si (side M 0)) ∉ RR (∅ : Fam g) 0 := by rw [RR_e (Nat.zero_le _)]; exact Finset.notMem_empty _
  have e5 : qdR P.p (P.p.eh 0) q 0 = 0 := by unfold qdR; simp
  have e6 : tm P (heldF P n (∅ : Finset (P.cmp n sR hB).C) w) q 0 = P.v0 q := by
    unfold tm RPar.v0
    rw [e5]
    have h1 : Real.log (1 + (0 : A0Var M → ℝ) (Sum.inl q) / P.rho) = 0 := by simp
    rw [h1, sub_zero, sub_zero, add_comm]
    exact congrArg₂ (· + ·) (congrFun e4.1 q) (congrFun e4.2.1 q)
  rw [e6]
  unfold VaF tm
  rw [e1, e2, e3, Finset.biUnion_empty, if_neg (Finset.notMem_empty q), Qq_eq hee]
  have h2 : (if (q : Si (side M 0)) ∈ RR (∅ : Fam g) 0 then 0 else (P.Fh 0).mS ∅ (conf (P.p.eh 0) P.rho x) (heldF P n (∅ : Finset (P.cmp n sR hB).C) w) q + (P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho x) (heldF P n (∅ : Finset (P.cmp n sR hB).C) w) q - P.v0 q) =
      (P.Fh 0).mS ∅ (conf (P.p.eh 0) P.rho x) (heldF P n (∅ : Finset (P.cmp n sR hB).C) w) q + (P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho x) (heldF P n (∅ : Finset (P.cmp n sR hB).C) w) q - P.v0 q := if_neg hR
  refine (congrArg (fun t => t - qdR P.p (P.p.eh 0) q x - Real.log (1 + x (Sum.inl q) / P.rho)) h2).trans ?_
  ring

/-- the claim for given parameters. -/
theorem far_fin (H : F0 P A K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (N : F1 P A K Ct CT) (hC : max 25 (3 / A.γ) ≤ Ct) : ∀ n, g.N = n + 1 → ∀ (sR : ℕ) (hB : GeomB g sR) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (κ' : ℝ) (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)), IsExp P n A.γ K P.Pw κ' Ct X L E →
    ∀ (W : Finset (Cube M)) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c), W.Nonempty → (∀ u ∈ ShipGas.lab W, x u = 0) → decL (P.PL Ct) Ct W x → |L.tot ∅ x w| ≤ Ct ^ 8 * W.card := by
  intro n hn sR hB X κ' L E hE W x w hW _ hx
  have hγ := H.γ0
  have hC1 : 1 ≤ Ct := by linarith [N.Ct4]
  have hC0 : 0 < Ct := by linarith
  have hC3 : 1 / Ct ≤ A.γ / 3 := by
    have h1 := (le_max_right _ _).trans hC
    rw [div_le_iff₀ hγ] at h1
    rw [div_le_div_iff₀ hC0 (by norm_num)]; linarith
  obtain ⟨D, hD0, hD⟩ := near_ex hW
  have hx' : ∀ u, |x u| ≤ P.PL Ct * Real.exp (-(D (own u) : ℝ) / Ct) := fun u => by
    obtain ⟨q, hq, h⟩ := hx u
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) H.PL0)
    have h1 : (D (own u) : ℝ) ≤ (dT (own u) q : ℝ) := by exact_mod_cast hD _ q hq
    exact div_le_div_of_nonneg_right (neg_le_neg h1) hC0.le
  have h0 : ∑ c, ∑ q, VbF P n c q ∅ x w = 0 := Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun q _ => if_neg fun h => absurd h.1 (Finset.notMem_empty c)
  rw [hE.tot, h0, add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => (le_of_eq (congrArg abs (VaF_e H.e0 n x w q))).trans (far_pt H N hC3 hD0 hD (heldF P n ∅ w) hx' q)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_D hD0 hC1) (by positivity)).trans ?_
  have h25 : 25 ≤ Ct := (le_max_left _ _).trans hC
  have h3 : (25 : ℝ) ^ 3 ≤ Ct ^ 3 := pow_le_pow_left₀ (by norm_num) h25 3
  have h5 : 0 ≤ Ct ^ 5 * (W.card : ℝ) := by positivity
  calc 6 * Ct * (1600 * Ct ^ 4 * (W.card : ℝ)) = 9600 * (Ct ^ 5 * (W.card : ℝ)) := by ring
    _ ≤ Ct ^ 3 * (Ct ^ 5 * (W.card : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) h5
    _ = _ := by ring

end partC

section partD
/-- all facts at the height 0 (`LhP.F0`, `LhP.F1`), with some numbers. -/
def F0E [LamR] (A : RBase) (K cR Ct : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) : Prop :=
  0 < g.N → ∃ Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ, LhP.F0 P A K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T ∧ LhP.F1 P A K Ct CT

/-- the facts at the height 0 hold: the choice of the constants of `locHyp`. -/
theorem f0T [LamR] : TPre fun A K cR Ct _ _ => fun {_ _} _ {_} P => F0E A K cR Ct P := by
  refine TPre.use ((RLem.and regThm heldRd).and C1P.bas) startF fun A hA => ?_
  obtain ⟨B, V, m, τ₁, ρv, hBk, hBg, C⟩ := ShQ.cls A.δ A.Mc A.gM A.k hA.δ_pos hA.Mc_le hA.gM_pos hA.gM_le hA.F1 hA.F3 hA.hol
  obtain ⟨Cp, c₁, hCp, hc1, hc₁, hcm⟩ := C1P.cmpG hA.δ_pos hA.Mc_le hA.gM_pos hA.gM_le hA.F1
  have e3' : A.gM = B.gM := hBg.symm
  have e4' : A.k = B.k := hBk.symm
  obtain ⟨K₄, b4, HF1⟩ := ShQ.fls C A hA rfl rfl e3' e4'
  obtain ⟨cD₀, Cc, Ce, cR₁, η₁, x1, x2, hCe, x4, x5, x6, HX⟩ := LaP.ctx_ex A hA hA.δ_pos hA.Mc_le
  have hγ := hA.γ_pos
  have hCp0 : 0 < Cp := by linarith
  have hCm := A.k.Cm_le
  have hc0 := A.k.c₀_pos
  have hc2 := A.k.c₂_pos
  have hc1' := A.k.c₁_pos
  have hcD0 : 0 < min cD₀ B.cs := lt_min x1 C.cs0
  have hcb0 : 0 < min c₁ (min cD₀ B.cs) / Cp := div_pos (lt_min hc1 hcD0) hCp0
  have hcbC : Cp * (min c₁ (min cD₀ B.cs) / Cp) = min c₁ (min cD₀ B.cs) := by field_simp
  refine ⟨max K₄ (max 100 (2000 / A.γ)), b4.trans (le_max_left _ _), fun K hK => ?_⟩
  have k0 := (le_max_left _ _).trans hK
  have k6 : 100 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k7 : 2000 ≤ A.γ * K := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
    rw [div_le_iff₀ hγ] at this; linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨r₄, c4, HF2⟩ := HF1 K k0
  clear HF1
  obtain ⟨ζ, z0, z1, hz⟩ := C1P.cr_ex (K := K) (S := 0) C.Cd1 C.Cc1 hCm hcb0 hcD0 (by linarith) le_rfl
  refine ⟨min r₄ (min (cR₁ / K) ζ), lt_min c4 (lt_min (by positivity) z0), fun cR h0 hcR => ?_⟩
  have hq := hz cR h0 ((hcR.trans (min_le_right _ _)).trans (min_le_right _ _))
  have y5 : cR ≤ cR₁ / K := (hcR.trans (min_le_right _ _)).trans (min_le_left _ _)
  obtain ⟨ξ, v0, v1, hv⟩ := C1P.eta_ex (K := K) (c5 := 0) (c6 := 0) (c7 := 0) (c8 := 0) hγ (by linarith) hcb0 hcD0 hCm le_rfl le_rfl le_rfl le_rfl
  -- the numbers
  generalize hcDd : min cD₀ B.cs = cD at hcD0 hcb0 hcbC hz hq hv
  generalize hcbd : min c₁ cD / Cp = cb at hcb0 hcbC hz hq hv
  have hcD1 : cD ≤ cD₀ := by rw [← hcDd]; exact min_le_left _ _
  have ht0 : 0 < min (A.k.c₂ / 2) (cD / (2 * A.k.Cm)) := lt_min (by positivity) (by positivity)
  generalize htd : min (A.k.c₂ / 2) (cD / (2 * A.k.Cm)) = t₀ at ht0
  have ht1 : t₀ ≤ A.k.c₂ / 2 := by rw [← htd]; exact min_le_left _ _
  have ht2 : A.k.Cm * t₀ ≤ cD / 2 := by
    have h3 : t₀ ≤ cD / (2 * A.k.Cm) := by rw [← htd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  obtain ⟨η, d4, d5, HF3⟩ := HF2 cR h0 (hcR.trans (min_le_left _ _)) (min (min η₁ ξ) (min (1 / 4) (min (A.k.c₀ / 5) (min t₀ (cR / (2 * A.k.Cm))))))
    (lt_min (lt_min x5 v0) (lt_min (by norm_num) (lt_min (by positivity) (lt_min ht0 (by positivity)))))
  clear HF2
  have o1 : η ≤ η₁ := d5.trans ((min_le_left _ _).trans (min_le_left _ _))
  have o2 : η ≤ ξ := d5.trans ((min_le_left _ _).trans (min_le_right _ _))
  have o3 := d5.trans (min_le_right _ _)
  have o4 : η ≤ 1 / 4 := o3.trans (min_le_left _ _)
  have o5 : η ≤ A.k.c₀ / 5 := o3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have o6 : η ≤ t₀ := o3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have o7 : η ≤ cR / (2 * A.k.Cm) := o3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨η, d4, fun δ₀ hδ hδ' => ⟨max 4 (2 * K + 32 * Ce * K ^ 6 / t₀ ^ 3 + 5), le_max_of_le_left (by norm_num), fun Ct hCt a b _ _ => ?_⟩⟩
  have hCt4 : 4 ≤ Ct := (le_max_left _ _).trans hCt
  have hCe0 : 0 < Ce := by linarith
  have hCt0 : 0 < Ct := by linarith
  -- one number that is larger than all that is needed
  have p1 : 0 ≤ K ^ 2 := by positivity
  have p3 : 0 ≤ 4 * K ^ 2 / t₀ := by positivity
  have p4 : 0 ≤ 2 * A.k.Cm * K ^ 2 / cR := by positivity
  have p5 : 0 ≤ Ct / A.k.c₁ := by positivity
  have p6 : 0 ≤ 2 * Ct / δ₀ := by positivity
  have p7 : 0 ≤ 2 * K ^ 2 / δ₀ := by positivity
  have p8 : 0 ≤ Cp * Ce := by positivity
  have p9 : 0 ≤ 8 * Ce * K ^ 4 / t₀ ^ 2 := by positivity
  obtain ⟨W, hW0, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ : ∃ W : ℝ, 0 < W ∧ K ^ 2 ≤ W ∧ Ct ≤ W ∧ 4 * K ^ 2 / t₀ ≤ W ∧ 2 * A.k.Cm * K ^ 2 / cR ≤ W ∧ Ct / A.k.c₁ ≤ W ∧ 2 * Ct / δ₀ ≤ W ∧ 2 * K ^ 2 / δ₀ ≤ W ∧ Cp * Ce ≤ W ∧ 8 * Ce * K ^ 4 / t₀ ^ 2 ≤ W :=
    ⟨K ^ 2 + Ct + 4 * K ^ 2 / t₀ + 2 * A.k.Cm * K ^ 2 / cR + Ct / A.k.c₁ + 2 * Ct / δ₀ + 2 * K ^ 2 / δ₀ + Cp * Ce + 8 * Ce * K ^ 4 / t₀ ^ 2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨l₁, hl₁⟩ := GoP.small_of 1 W⁻¹ (1 / 6) 4 (inv_pos.2 hW0) (by norm_num)
  refine ⟨max l₁ (max K (max (2 * A.k.Cm * Ct) (-2 * Real.log δ₀))), fun M κ _ g P hP hx hl Hr Hs => ?_⟩
  obtain ⟨⟨hreg, hheld⟩, hbas⟩ := Hr
  intro hN0
  have l0 := (le_max_right _ _).trans hl
  have l1 : K ≤ P.LL 0 := (le_max_left _ _).trans l0
  have l2 : 2 * A.k.Cm * Ct ≤ P.LL 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans l0
  have l3 : -2 * Real.log δ₀ ≤ P.LL 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans l0
  have l4 := hl₁ (P.LL 0) ((le_max_left _ _).trans hl)
  obtain ⟨ad, rg, sh, kr⟩ := hbas
  have F := HF3 M κ g P hP 0 hN0
  have X := HX K k6 cR h0 y5 η d4 o1 M κ g P hP
  obtain ⟨u1, u2, u3, -⟩ := hv η d4 o2
  obtain ⟨En, -, -⟩ := C1P.env (Cp := Cp) (c₁ := c₁) (cb := cb) (cD := cD) hA C e3' e4' hcm hCp hc₁ d4 (o2.trans v1) hP F X ad sh rg hcD0 hcD1 hcb0 (hcbC.le.trans (min_le_left _ _)) (hcbC.le.trans (min_le_right _ _)) k6 k7 hq.1 hq.2.1 hq.2.2.1 u1 u2 u3
  have hBs : LhP.Bs P A K cR Ct A.k A.gM B.cs := ⟨hN0, by rw [e3', e4']; exact F.al.G, hP.ρw_eq, hP.rh_zero.1.trans hP.rh_zero.2.symm, Hs, by unfold RPar.PL RPar.Pw; positivity⟩
  have hd' : A.k.Cm * δ₀ ≤ cR / 2 := by
    have h3 := hδ'.trans o7
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  have hd'' : A.k.Cm * δ₀ ≤ cD / 2 := (mul_le_mul_of_nonneg_left (hδ'.trans o6) (by linarith)).trans ht2
  obtain ⟨T, H, N⟩ := LhP.f0_ex En hBs (hreg hN0 0 (Nat.zero_le _)) hCp hCe k6 k7 h0 hδ hx ht0 (by linarith [hδ'.trans o6]) (by rw [mul_add]; linarith) (hδ'.trans o5) hd' hCt4 ((le_max_right _ _).trans hCt) (by linarith) l1 l2 hW0
    (le_trans (le_of_eq (by rw [one_mul]; congr 2; ring)) l4) w1 w2 w3 w4 w5 w6 w7 w8 w9
  exact ⟨_, _, _, _, _, _, _, _, _, _, H, N⟩

end partD

end FaP

/-- **FarTot**: the exponent of the empty structure at labels that vanish over `W` and decay away from it. -/
theorem farTot [LamR] : FarTot := by
  refine TPre.use C1P.bas FaP.f0T fun A hA => ⟨1, le_rfl, fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun δ₀ _ _ => ?_⟩⟩⟩
  refine ⟨max 25 (3 / A.γ), (by norm_num : (1 : ℝ) ≤ 25).trans (le_max_left _ _), fun Ct hCt a b _ _ => ⟨0, fun M κ _ g P hP hx hL _ hF => ?_⟩⟩
  intro n hn
  obtain ⟨Cd, Cp, c₁, cb, cD, Cc, Ce, cs, CT, T, H, N⟩ := hF (by omega)
  exact FaP.far_fin H N hCt n hn

end

end PaperLean

#print axioms PaperLean.farTot
