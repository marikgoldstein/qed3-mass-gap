import PaperThCG
import PaperRegSum
import PaperStartFProof
import PaperAdmProof
import PaperShfProof
import PaperIntSumProof
import PaperPriD

/-!
# `InterBd`: the interactions of a family of structures against the vacuum

`interBd : InterBd` (Paper/PaperThCG.lean), no hypotheses. Helpers in `PaperLean.IbP`:

1. `osc` : two values of a function of a system, if every parameter has a large weight; `ssh_le`, `near_ex`, `sum_D` : the distance from a set of cubes and the sums of `exp(-D/C)`.
2. `okw_e`, `okz_e` : the conditions of the held data for the empty family; `wt_reg`, `wt_lab` : the weights of the switches of the regions and of the labels.
3. `Fx` : the facts used (`StartF`, `TowBd`, `RegLaw`, `RegAllN`, numbers); `Fx.ws_pt` : the interaction at one configuration; `Fx.on_off` : all switches on minus all off, for the interaction and for the energy minus the hole-free energy.
4. `Fx.stepA` : the regions; `Fx.stepB` : the labels against the vacuum; `Fx.cube`, `Fx.tower`, `Fx.main`; `pl_ex`, `fx_of`, `stB_of`, `lmB` : the numbers and the lemmas.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace IbP

open NewLeanP5

section partA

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

/-- the conditions of the held data for the empty family. -/
theorem okw_e (w : Wd M) : ∀ (n h : ℕ), h + n = g.N → ∀ y : Yy (side M h), P.OKw K (∅ : Fam g) w n h y
  | 0, _, _, _ => trivial
  | n + 1, h, hn, y => by
    have hh : h < g.N := by omega
    have hO : outS (∅ : Fam g) h = ∅ := by rw [((famUnion M κ g ∅ fam_e).2 h hh).2.2.2.2, Finset.biUnion_empty]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun e he => ?_, okw_e w n (h + 1) (by omega) _⟩
    · rw [HO_e hh] at hx; exact absurd hx (Finset.notMem_empty _)
    · rw [hO] at hx; exact absurd hx (Finset.notMem_empty _)
    · obtain ⟨x, hx⟩ := ste_ne e
      have := he hx
      rw [HO_e hh] at this; exact absurd this (Finset.notMem_empty _)

theorem okz_e (y : Yy (side M 0)) : P.OKz K (∅ : Fam g) y := by
  have e : ((∅ : Fam g).biUnion fun c => ovR 0 c) = ∅ := Finset.biUnion_empty
  unfold RPar.OKz
  rw [e]
  refine ⟨fun x hx => absurd hx (Finset.notMem_empty _), fun b hb => ?_, fun q hq => ?_⟩
  · rcases hb with hb | hb <;> exact absurd hb (Finset.notMem_empty _)
  · obtain ⟨i, j, h⟩ := hq; exact absurd h (Finset.notMem_empty _)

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

theorem wt_inr {h : ℕ} {s : Sys (Si (side M g.N))} {J : Fam g} {r : ℝ} {hr : 0 ≤ r} (x : Si (side M g.N)) (c : ↥J) :
    Real.exp (r * (1 / 5 : ℝ) ^ (g.N - h) * (netp dT (fun c : ↥J => plW c.1) x {c} : ℝ)) ≤ (sysJ h s J r hr).wt x {(Sum.inr c : s.I ⊕ ↥J)} := by
  have e : rgt ({Sum.inr c} : Finset (s.I ⊕ ↥J)) = {c} := by ext j; simp [rgt]
  show _ ≤ s.wt x (lft ({Sum.inr c} : Finset (s.I ⊕ ↥J))) * (regW h J r hr).wt x (rgt ({Sum.inr c} : Finset (s.I ⊕ ↥J)))
  rw [e]
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (zero_le_one.trans ((regW h J r hr).one_le _ _)) (s.one_le _ _))
  show _ = (∏ _c ∈ ({c} : Finset ↥J), (1 : ℝ)) * Real.exp _
  rw [Finset.prod_const_one, one_mul]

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

/-- the weight of the switch of a component. -/
theorem wt_reg {W : Finset (Cube M)} {D : Cube M → ℕ} (hD : ∀ q, ∀ w ∈ W, D q ≤ dT q w) {s : Sys (Si (side M g.N))} {J : Fam g} (hF : IsFam g J) (hW : ∀ c ∈ J, c.WW g ⊆ W) {r : ℝ} {hr : 0 ≤ r} (hr1 : 1 / Ct ≤ r) (hC : 1 ≤ Ct)
    {q : Si (side M 0)} {x : Si (side M g.N)} (hx : prj g.N 0 x = q) (c : ↥J) : Real.exp ((D q : ℝ) / Ct - 1) ≤ (sysJ 0 s J r hr).wt x {(Sum.inr c : s.I ⊕ ↥J)} := by
  refine le_trans (Real.exp_le_exp.2 ?_) (wt_inr x c)
  obtain ⟨z, hz, h1⟩ := netLow (Q := Si (side M g.N)) dT (fun c : ↥J => plW c.1) MiP.cubesT (fun c => plW_ne c.1) x {c} c (Finset.mem_singleton_self c)
  have h2 : (plW c.1) = ovW g.N c.1 := by
    unfold plW
    obtain ⟨u, hu⟩ := (hF.1 c.1 c.2).2.1
    obtain ⟨y, hy⟩ := VaP.prj_surj (M := M) (N := g.N) 0 (Nat.zero_le _) (show Si (side M 0) from u)
    rw [if_pos ⟨y, VeP.mem_ovW.2 (by rw [← ShQ.up_prj (Nat.zero_le g.N) y, hy]; exact hu)⟩]
  have h3 : up M g.N z ∈ W := hW c.1 c.2 (VeP.mem_ovW.1 (h2 ▸ hz))
  have h4 := hD q _ h3
  have h5 := d_low (z := z) hx
  have h6 : (dT x z : ℝ) ≤ netp dT (fun c : ↥J => plW c.1) x {c} := by exact_mod_cast h1
  have h7 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT (fun c : ↥J => plW c.1) x {c} : ℝ) := by positivity
  have h8 : (D q : ℝ) ≤ (dT (M := M) q (up M g.N z) : ℕ) := by exact_mod_cast h4
  have h9 : (D q : ℝ) - 1 ≤ (1 / 5 : ℝ) ^ (g.N - 0) * (netp dT (fun c : ↥J => plW c.1) x {c} : ℝ) := by
    have := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - 0) by positivity)
    linarith
  have hC0 : 0 < Ct := by linarith
  have h10 : 1 / Ct ≤ 1 := by rw [div_le_one hC0]; exact hC
  have h11 : 0 < 1 / Ct := by positivity
  calc (D q : ℝ) / Ct - 1 ≤ 1 / Ct * ((D q : ℝ) - 1) := by rw [mul_sub, mul_one, one_div_mul_eq_div]; linarith
    _ ≤ 1 / Ct * ((1 / 5 : ℝ) ^ (g.N - 0) * (netp dT (fun c : ↥J => plW c.1) x {c} : ℝ)) := mul_le_mul_of_nonneg_left h9 h11.le
    _ ≤ r * ((1 / 5 : ℝ) ^ (g.N - 0) * (netp dT (fun c : ↥J => plW c.1) x {c} : ℝ)) := mul_le_mul_of_nonneg_right hr1 h7
    _ = _ := by ring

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

variable {M κ : ℕ} [NeZero M]

/-! ## the facts that are used -/

/-- the labels with the states of the switches. -/
def zsw (g : Geom M κ) (Z : Finset (Cube M)) (J : Fam g) (z : A0Var M → ℝ) (b : ↥Z → Bool) (k : ↥J → Bool) (u : A0Var M) : ℝ :=
  if (∃ c : ↥J, k c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ own u = q.1 then 0 else z u

variable [LamR]
variable {g : Geom M κ} (P : RPar g) (A : RBase) (K cR Ct : ℝ)

/-- what is used of `StartF`, `TowBd`, `RegLaw`. -/
def StB : Prop := ∀ (K₁ J : Fam g), IsFam g (K₁ ∪ J) → Disjoint K₁ J → ∀ (w : Wd M) (z : A0Var M → ℝ),
  (∀ u, u ∉ (K₁ ∪ J).biUnion (fun c => ShipGas.lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ P.PL Ct) → P.OKw K (K₁ ∪ J) w g.N 0 (conf (P.p.eh 0) P.rho z) → P.OKz K (K₁ ∪ J) (conf (P.p.eh 0) P.rho z) →
    (P.Adm K cR 1 0 (SysPt _) (K₁ ∪ J) ∅ w (fun _ _ => conf (P.p.eh 0) P.rho z) ∧ P.RefU K 0 (K₁ ∪ J) (conf (P.p.eh 0) P.rho z)) ∧
    ∀ Z : Finset (Cube M), (∀ c ∈ K₁ ∪ J, Disjoint Z (c.WW g)) → ∀ (a : ↥Z → ℝ) (ha : ∀ q, 1 ≤ a q) (hr : 0 ≤ A.γ / 3), (∀ (q : ↥Z) u, own u = q.1 → a q * |z u| ≤ (Real.sqrt (P.p.eh 0))⁻¹) →
      P.Adm K cR 1 0 (swZ g Z a (A.γ / 3) ha hr).swi K₁ J w fun b k => conf (P.p.eh 0) P.rho (zsw g Z J z b k)
def TwB : Prop := ∀ (σ : Fam g) (w : Wd M) (y₀ : Yy (side M 0)), IsFam g σ → P.Adm K cR 1 0 (SysPt _) σ ∅ w (fun _ _ => y₀) → P.RefU K 0 σ y₀ → ∀ i, i ≤ g.N → P.Adm K cR 1 i (SysPt _) σ ∅ w (fun _ _ => P.tow σ w y₀ i)
def RdB : Prop := ∀ (y : Yy (side M 0)) (w w' : Wd M) q, (P.Fh 0).mS ∅ y w q = (P.Fh 0).mS ∅ y w' q ∧ (P.Fh 0).WS ∅ y w q = (P.Fh 0).WS ∅ y w' q

structure Fx : Prop where
  A0 : A.OK
  hP : P.Good A K cR 1
  K1 : 1 ≤ K
  KW : A.CW ≤ K
  N1 : 1 ≤ g.N
  ind : ∀ h, h ≤ g.N → P.RegInd A K cR h
  st : StB P A K cR Ct
  tw : TwB P K cR
  rd : RdB P
  C1 : 1 ≤ Ct
  Cg : 1 / Ct ≤ A.γ / 20
  PL0 : 0 ≤ P.PL Ct
  PLs : P.PL Ct ≤ (Real.sqrt (P.p.eh 0))⁻¹

variable {P A K cR Ct}

theorem Fx.rh1 (F : Fx P A K cR Ct) : ∀ i, 1 ≤ P.rh i := fun i => by
  have h1 := GeP.rh_ge F.K1 F.hP le_rfl F.N1
  have h2 : ∀ i, 1 ≤ P.rh (i + 1) := fun i => by
    induction i with
    | zero => show 1 ≤ P.rh 1; omega
    | succ i ih => exact ih.trans (F.hP.rh_mono (i + 1))
  cases i with
  | zero => rw [F.hP.rh_zero.1]; omega
  | succ i => exact h2 i

theorem Fx.g0 (F : Fx P A K cR Ct) : 0 < A.γ := F.A0.γ_pos

/-- the interaction of a family at an admissible configuration, at a site that is not removed. -/
theorem Fx.ws_pt (F : Fx P A K cR Ct) {σ : Fam g} (hF : IsFam g σ) {w : Wd M} {i : ℕ} (hi : i < g.N) {y : Yy (side M i)} (hY : P.Adm K cR 1 i (SysPt _) σ ∅ w (fun _ _ => y)) {q : Si (side M i)} (hq : q ∉ RR σ i) : |(P.Fh i).WS σ y w q| ≤ K := by
  have hγ := F.g0
  have hF' : IsFam g (σ ∪ ∅) := by rw [Finset.union_empty]; exact hF
  have hs : AdmSys A.γ i (SysPt (Si (side M g.N))) (∅ : Fam g) (A.γ / 20) (by positivity) := C3P.sys_reg (a := 0) hγ.le le_rfl (by norm_num) (MiP.sysPt_H (by rw [zero_mul])) ∅ (by positivity)
  obtain ⟨x, hx⟩ := VaP.prj_surj (M := M) (N := g.N) i hi.le q
  have h := ((F.ind i hi.le).C1 σ ∅ w (SysPt _) (A.γ / 20) (by positivity) (fun _ _ => y) hF' (Finset.disjoint_empty_right _) hs hY q hq (fun c hc => absurd hc (Finset.notMem_empty _)) (C1P.miss0 F.hP F.rh1 hi hq) x hx).1
  have h1 := h.norm_le (pairO (fun e => nomatch e) fun c => absurd c.2 (Finset.notMem_empty _))
  rw [LaP.stK_empty, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

/-- **on minus off**, for the labels of the cubes of `Z` and the regions of `J`, at a cube that is not over the regions. -/
theorem Fx.on_off (F : Fx P A K cR Ct) {J : Fam g} (hF : IsFam g J) {w : Wd M} {W : Finset (Cube M)} {D : Cube M → ℕ} (hD0 : ∀ q, ∃ w ∈ W, D q = dT q w) (hD : ∀ q, ∀ w ∈ W, D q ≤ dT q w) (hW : ∀ c ∈ J, c.WW g ⊆ W)
    {Z : Finset (Cube M)} {a : ↥Z → ℝ} {ha : ∀ q, 1 ≤ a q} {hr : 0 ≤ A.γ / 3} (haD : ∀ q, a q = Real.exp ((D q.1 : ℝ) / Ct)) {Y : (swZ g Z a (A.γ / 3) ha hr).swi.Om → (↥J → Bool) → Yy (side M 0)}
    (hY : P.Adm K cR 1 0 (swZ g Z a (A.γ / 3) ha hr).swi ∅ J w Y) {q : Si (side M 0)} (hq : ∀ c ∈ J, q ∉ ovW 0 c) :
    |(P.Fh 0).WS J (Y (fun _ => true) fun _ => true) w q - (P.Fh 0).WS ∅ (Y (fun _ => false) fun _ => false) w q| ≤ 6 * K * Real.exp (-(D q : ℝ) / Ct) ∧
    |((P.Fh 0).mS J (Y (fun _ => true) fun _ => true) w q - P.eLh 0 (Y (fun _ => true) fun _ => true) q) - ((P.Fh 0).mS ∅ (Y (fun _ => false) fun _ => false) w q - P.eLh 0 (Y (fun _ => false) fun _ => false) q)| ≤
      6 * Real.exp (-(A.γ / 200) * (K * P.LL 0)) * Real.exp (-(D q : ℝ) / Ct) := by
  have hγ := F.g0
  have hF' : IsFam g (∅ ∪ J) := by rw [Finset.empty_union]; exact hF
  have hr' : 0 ≤ A.γ / 20 := by positivity
  have hs := swZ_sys (g := g) (a := a) (ha := ha) (hr := hr) hγ.le J hr'
  obtain ⟨x, hx⟩ := VaP.prj_surj (M := M) (N := g.N) 0 (Nat.zero_le _) q
  have hq0 : q ∉ RR (∅ : Fam g) 0 := by rw [RR_e (Nat.zero_le _)]; exact Finset.notMem_empty _
  have h := (F.ind 0 (Nat.zero_le _)).C1 ∅ J w _ (A.γ / 20) hr' Y hF' (Finset.disjoint_empty_left _) hs hY q hq0 hq (C1P.miss0 F.hP F.rh1 F.N1 hq0) x hx
  have hwt : ∀ i, Real.exp ((D q : ℝ) / Ct - 1) ≤ (sysJ 0 (swZ g Z a (A.γ / 3) ha hr).swi J (A.γ / 20) hr').wt x {i} := by
    rintro (i | c)
    · exact (wt_lab hD0 hD (r := A.γ / 3) (F.Cg.trans (by linarith)) F.C1 haD hx i).trans (wt_inl x i)
    · exact wt_reg hD hF hW F.Cg F.C1 hx c
  have hon : stK (∅ : Fam g) J (fun _ => true) = J := by
    ext c; rw [AdS.mem_stK]
    exact ⟨fun h => h.elim (fun h => absurd h (Finset.notMem_empty _)) fun ⟨c', _, e⟩ => e ▸ c'.2, fun h => Or.inr ⟨⟨c, h⟩, rfl, rfl⟩⟩
  have hoff : stK (∅ : Fam g) J (fun _ => false) = ∅ := TyR.stK_off _ _
  have hexp : ∀ B : ℝ, 0 ≤ B → 2 * B / Real.exp ((D q : ℝ) / Ct - 1) ≤ 6 * B * Real.exp (-(D q : ℝ) / Ct) := fun B hB => by
    have e : -((D q : ℝ) / Ct - 1) = 1 + -(D q : ℝ) / Ct := by ring
    rw [div_eq_mul_inv, ← Real.exp_neg, e, Real.exp_add]
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_pos (-(D q : ℝ) / Ct)
    have h5 : Real.exp 1 * Real.exp (-(D q : ℝ) / Ct) ≤ 3 * Real.exp (-(D q : ℝ) / Ct) := mul_le_mul_of_nonneg_right (by linarith) h4.le
    calc _ ≤ 2 * B * (3 * Real.exp (-(D q : ℝ) / Ct)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  let ω₁ : (sysJ 0 (swZ g Z a (A.γ / 3) ha hr).swi J (A.γ / 20) hr').Om := pairO (fun _ => true) (fun _ => true)
  let ω₀ : (sysJ 0 (swZ g Z a (A.γ / 3) ha hr).swi J (A.γ / 20) hr').Om := pairO (fun _ => false) (fun _ => false)
  have k1 : kapO ω₁ = fun _ => true := rfl
  have k0 : kapO ω₀ = fun _ => false := rfl
  have o1 : ordO ω₁ = fun _ => true := rfl
  have o0 : ordO ω₀ = fun _ => false := rfl
  constructor
  · have h1 := osc h.1 hwt (Real.exp_pos _) ω₁ ω₀
    simp only [k1, k0, o1, o0, hon, hoff] at h1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans (hexp K (by linarith [F.K1]))
  · have h2 := (h.2.2 fun z hz => by rw [RR_e (Nat.zero_le _)] at hz; exact absurd hz (Finset.notMem_empty _)).1
    have h1 := osc h2 hwt (Real.exp_pos _) ω₁ ω₀
    simp only [k1, k0, o1, o0, hon, hoff] at h1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans (hexp _ (Real.exp_pos _).le)

/-- the labels without the removed ones. -/
def zof (σ : Fam g) (z : A0Var M → ℝ) (u : A0Var M) : ℝ := if own u ∈ RNf σ then 0 else z u

theorem mem_RNf {σ : Fam g} {u : A0Var M} : u ∈ σ.biUnion (fun c => ShipGas.lab (c.RN g.N g.bx g.ρf)) ↔ own u ∈ RNf σ := by
  unfold RNf
  simp only [Finset.mem_biUnion]
  exact exists_congr fun c => and_congr_right fun _ => StF.mem_lab' _ _

/-- the start for the empty family: every configuration of small labels. -/
theorem Fx.adm_e (F : Fx P A K cR Ct) (w : Wd M) {z : A0Var M → ℝ} (hz : ∀ u, |z u| ≤ P.PL Ct) :
    P.Adm K cR 1 0 (SysPt _) ∅ ∅ w (fun _ _ => conf (P.p.eh 0) P.rho z) ∧ ∀ (a : ↥(univ : Finset (Cube M)) → ℝ) (ha : ∀ q, 1 ≤ a q) (hr : 0 ≤ A.γ / 3), (∀ (q : ↥(univ : Finset (Cube M))) u, own u = q.1 → a q * |z u| ≤ (Real.sqrt (P.p.eh 0))⁻¹) →
      P.Adm K cR 1 0 (swZ g univ a (A.γ / 3) ha hr).swi ∅ ∅ w fun b k => conf (P.p.eh 0) P.rho (zsw g univ ∅ z b k) := by
  have h := F.st ∅ ∅ (by rw [Finset.union_empty]; exact fam_e) (Finset.disjoint_empty_left _) w z (fun u _ => hz u)
  rw [Finset.union_empty] at h
  obtain ⟨h1, h2⟩ := h (okw_e w g.N 0 (Nat.zero_add _) _) (okz_e _)
  exact ⟨h1.1, h2 univ fun c hc => absurd hc (Finset.notMem_empty _)⟩

/-- step (b): the labels against the vacuum, without regions. -/
theorem Fx.stepB (F : Fx P A K cR Ct) {W : Finset (Cube M)} {D : Cube M → ℕ} (hD0 : ∀ q, ∃ w ∈ W, D q = dT q w) (hD : ∀ q, ∀ w ∈ W, D q ≤ dT q w) (w : Wd M) {z : A0Var M → ℝ} (hz : ∀ u, |z u| ≤ P.PL Ct * Real.exp (-(D (own u) : ℝ) / Ct)) (q : Si (side M 0)) :
    |(P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho z) w q - (P.Fh 0).WS ∅ P.vac0 w q| ≤ 6 * K * Real.exp (-(D q : ℝ) / Ct) ∧
    |((P.Fh 0).mS ∅ (conf (P.p.eh 0) P.rho z) w q - P.eLh 0 (conf (P.p.eh 0) P.rho z) q) - ((P.Fh 0).mS ∅ P.vac0 w q - P.eLh 0 P.vac0 q)| ≤ 6 * Real.exp (-(A.γ / 200) * (K * P.LL 0)) * Real.exp (-(D q : ℝ) / Ct) := by
  have hC0 : 0 < Ct := by linarith [F.C1]
  have hz' : ∀ u, |z u| ≤ P.PL Ct := fun u => (hz u).trans (mul_le_of_le_one_right F.PL0 (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hC0.le)))
  have hr : 0 ≤ A.γ / 3 := by linarith [F.g0]
  have h := (F.adm_e w hz').2 (fun q => Real.exp ((D q.1 : ℝ) / Ct)) (fun q => Real.one_le_exp (by positivity)) hr fun q u hu => by
    refine le_trans (mul_le_mul_of_nonneg_left (hz u) (Real.exp_pos _).le) (le_trans (le_of_eq ?_) F.PLs)
    rw [hu, mul_left_comm, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
  have h1 := F.on_off fam_e hD0 hD (fun c hc => absurd hc (Finset.notMem_empty _)) (fun _ => rfl) h (q := q) fun c hc => absurd hc (Finset.notMem_empty _)
  have e1 : zsw g univ ∅ z (fun _ => true) (fun _ => true) = z := by
    funext u
    refine if_neg ?_
    rintro (⟨c, -, -⟩ | ⟨q, hq, -⟩)
    · exact absurd c.2 (Finset.notMem_empty _)
    · exact Bool.false_ne_true (Eq.symm hq)
  have e0 : zsw g univ ∅ z (fun _ => false) (fun _ => false) = 0 := by
    funext u
    exact if_pos (Or.inr ⟨⟨own u, Finset.mem_univ _⟩, rfl, rfl⟩)
  have key : ∀ z₁ z₀ : A0Var M → ℝ, z₁ = z → z₀ = 0 → (|(P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho z₁) w q - (P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho z₀) w q| ≤ 6 * K * Real.exp (-(D q : ℝ) / Ct) ∧
      |((P.Fh 0).mS ∅ (conf (P.p.eh 0) P.rho z₁) w q - P.eLh 0 (conf (P.p.eh 0) P.rho z₁) q) - ((P.Fh 0).mS ∅ (conf (P.p.eh 0) P.rho z₀) w q - P.eLh 0 (conf (P.p.eh 0) P.rho z₀) q)| ≤ 6 * Real.exp (-(A.γ / 200) * (K * P.LL 0)) * Real.exp (-(D q : ℝ) / Ct)) →
      |(P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho z) w q - (P.Fh 0).WS ∅ P.vac0 w q| ≤ 6 * K * Real.exp (-(D q : ℝ) / Ct) ∧
    |((P.Fh 0).mS ∅ (conf (P.p.eh 0) P.rho z) w q - P.eLh 0 (conf (P.p.eh 0) P.rho z) q) - ((P.Fh 0).mS ∅ P.vac0 w q - P.eLh 0 P.vac0 q)| ≤ 6 * Real.exp (-(A.γ / 200) * (K * P.LL 0)) * Real.exp (-(D q : ℝ) / Ct) :=
    fun z₁ z₀ h2 h3 h4 => by rw [h2, h3] at h4; exact h4
  exact key _ _ e1 e0 h1

/-- step (a): the regions and the removed labels, all on minus all off. -/
theorem Fx.stepA (F : Fx P A K cR Ct) {σ : Fam g} (hF : IsFam g σ) {D : Cube M → ℕ} (hD0 : ∀ q, ∃ w ∈ WWf σ, D q = dT q w) (hD : ∀ q, ∀ w ∈ WWf σ, D q ≤ dT q w) {w : Wd M} {z : A0Var M → ℝ} (hz : ∀ u, own u ∉ RNf σ → |z u| ≤ P.PL Ct)
    (hw : P.OKw K σ w g.N 0 (conf (P.p.eh 0) P.rho z)) (ho : P.OKz K σ (conf (P.p.eh 0) P.rho z)) {q : Si (side M 0)} (hq : q ∉ WWf σ) :
    |(P.Fh 0).WS σ (conf (P.p.eh 0) P.rho z) w q - (P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho (zof σ z)) w q| ≤ 6 * K * Real.exp (-(D q : ℝ) / Ct) := by
  have hr : 0 ≤ A.γ / 3 := by linarith [F.g0]
  have h0 := F.st ∅ σ (by rw [Finset.empty_union]; exact hF) (Finset.disjoint_empty_left _) w z
  rw [Finset.empty_union] at h0
  have h := (h0 (fun u hu => hz u fun h => hu (mem_RNf.2 h)) hw ho).2 ∅ (fun c _ => Finset.disjoint_empty_left _) (fun q => absurd q.2 (Finset.notMem_empty _)) (fun q => absurd q.2 (Finset.notMem_empty _)) hr fun q => absurd q.2 (Finset.notMem_empty _)
  have h1 := (F.on_off hF hD0 hD (fun c hc => Finset.subset_biUnion_of_mem (fun c : Str g.p => c.WW g) hc) (fun q => absurd q.2 (Finset.notMem_empty _)) h (q := q) fun c hc hn =>
    hq (Finset.mem_biUnion.2 ⟨c, hc, VeP.mem_ovW.1 hn⟩)).1
  have e1 : zsw g ∅ σ z (fun _ => true) (fun _ => true) = z := by
    funext u
    refine if_neg ?_
    rintro (⟨c, hc, -⟩ | ⟨q, -, -⟩)
    · exact Bool.false_ne_true (Eq.symm hc)
    · exact absurd q.2 (Finset.notMem_empty _)
  have e0 : zsw g ∅ σ z (fun _ => false) (fun _ => false) = zof σ z := by
    funext u
    unfold zof
    by_cases hu : own u ∈ RNf σ
    · rw [if_pos hu]
      obtain ⟨c, hc, h2⟩ := Finset.mem_biUnion.1 hu
      exact if_pos (Or.inl ⟨⟨c, hc⟩, rfl, (StF.mem_lab' _ _).2 h2⟩)
    · rw [if_neg hu]
      refine if_neg ?_
      rintro (⟨c, -, hc⟩ | ⟨q, -, -⟩)
      · exact hu (Finset.mem_biUnion.2 ⟨c.1, c.2, (StF.mem_lab' _ _).1 hc⟩)
      · exact absurd q.2 (Finset.notMem_empty _)
  have key : ∀ z₁ z₀ : A0Var M → ℝ, z₁ = z → z₀ = zof σ z → |(P.Fh 0).WS σ (conf (P.p.eh 0) P.rho z₁) w q - (P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho z₀) w q| ≤ 6 * K * Real.exp (-(D q : ℝ) / Ct) →
      |(P.Fh 0).WS σ (conf (P.p.eh 0) P.rho z) w q - (P.Fh 0).WS ∅ (conf (P.p.eh 0) P.rho (zof σ z)) w q| ≤ 6 * K * Real.exp (-(D q : ℝ) / Ct) := fun z₁ z₀ h2 h3 h4 => by rw [h2, h3] at h4; exact h4
  exact key _ _ e1 e0 h1

end partB

section partC

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Ct : ℝ}

theorem zof_le (hC : 0 < Ct) (hPL : 0 ≤ P.PL Ct) {σ : Fam g} {D : Cube M → ℕ} (hD : ∀ q, ∀ w ∈ WWf σ, D q ≤ dT q w) {z : A0Var M → ℝ} (hz : ∀ u, own u ∉ RNf σ → ∃ q ∈ WWf σ, |z u| ≤ P.PL Ct * Real.exp (-(dT (own u) q : ℝ) / Ct)) (u : A0Var M) :
    |zof σ z u| ≤ P.PL Ct * Real.exp (-(D (own u) : ℝ) / Ct) := by
  unfold zof
  split_ifs with hu
  · rw [abs_zero]; exact mul_nonneg hPL (Real.exp_pos _).le
  · obtain ⟨q, hq, h⟩ := hz u hu
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hPL)
    have h1 : (D (own u) : ℝ) ≤ (dT (own u) q : ℝ) := by exact_mod_cast hD _ q hq
    exact div_le_div_of_nonneg_right (neg_le_neg h1) hC.le

/-- the bound at a cube. -/
def fC (K Ct : ℝ) (W : Finset (Cube M)) (D : Cube M → ℕ) (q : Cube M) : ℝ := (if q ∈ W then 2 * K else 0) + 12 * K * Real.exp (-(D q : ℝ) / Ct)

theorem fC_nn (hK : 0 ≤ K) (W : Finset (Cube M)) (D : Cube M → ℕ) (q : Cube M) : 0 ≤ fC K Ct W D q := add_nonneg (by split_ifs <;> positivity) (by positivity)

theorem fC_in {W : Finset (Cube M)} {D : Cube M → ℕ} {q : Cube M} (h : q ∈ W) : fC K Ct W D q = 2 * K + 12 * K * Real.exp (-(D q : ℝ) / Ct) := by unfold fC; rw [if_pos h]
theorem fC_out {W : Finset (Cube M)} {D : Cube M → ℕ} {q : Cube M} (h : q ∉ W) : fC K Ct W D q = 0 + 12 * K * Real.exp (-(D q : ℝ) / Ct) := by unfold fC; rw [if_neg h]

theorem fC_sum {W : Finset (Cube M)} {D : Cube M → ℕ} (hK : 0 ≤ K) (hC : 1 ≤ Ct) (hCK : 2 * K + 19200 * K * Ct ^ 4 ≤ Ct ^ 8) (hD : ∀ q, ∃ w ∈ W, D q = dT q w) : ∑ q, fC K Ct W D q ≤ Ct ^ 8 * W.card := by
  unfold fC
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h5 := mul_le_mul_of_nonneg_left (sum_D hD hC) (show 0 ≤ 12 * K by positivity)
  have h7 := mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg (α := ℝ) W.card)
  linarith

/-- one cube of the unit lattice. -/
theorem Fx.cube (F : Fx P A K cR Ct) {σ : Fam g} (hF : IsFam g σ) {D : Cube M → ℕ} (hD0 : ∀ q, ∃ w ∈ WWf σ, D q = dT q w) (hD : ∀ q, ∀ w ∈ WWf σ, D q ≤ dT q w) {w : Wd M} {z : A0Var M → ℝ}
    (hz : ∀ u, own u ∉ RNf σ → ∃ q ∈ WWf σ, |z u| ≤ P.PL Ct * Real.exp (-(dT (own u) q : ℝ) / Ct)) (hw : P.OKw K σ w g.N 0 (conf (P.p.eh 0) P.rho z)) (ho : P.OKz K σ (conf (P.p.eh 0) P.rho z)) {q : Si (side M 0)} (hq : q ∉ RR σ 0) :
    -fC K Ct (WWf σ) D q ≤ (P.Fh 0).WS σ (conf (P.p.eh 0) P.rho z) w q - (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q := by
  have hC0 : 0 < Ct := by linarith [F.C1]
  have hK0 : 0 < K := by linarith [F.K1]
  have hN : 0 < g.N := F.N1
  have hz1 : ∀ u, own u ∉ RNf σ → |z u| ≤ P.PL Ct := fun u hu => by
    obtain ⟨q', _, h⟩ := hz u hu
    exact h.trans (mul_le_of_le_one_right F.PL0 (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hC0.le)))
  have he := mul_pos (mul_pos (show (0 : ℝ) < 12 by norm_num) hK0) (Real.exp_pos (-(D q : ℝ) / Ct))
  by_cases hqW : q ∈ WWf σ
  · refine le_trans (le_of_eq (congrArg Neg.neg (fC_in hqW))) ?_
    have h1 : P.Adm K cR 1 0 (SysPt _) σ ∅ w (fun _ _ => conf (P.p.eh 0) P.rho z) := by
      have h0 := F.st σ ∅ (by rw [Finset.union_empty]; exact hF) (Finset.disjoint_empty_right _) w z
      rw [Finset.union_empty] at h0
      exact (h0 (fun u hu => hz1 u fun h => hu (mem_RNf.2 h)) hw ho).1.1
    have h2 := F.ws_pt hF hN h1 hq
    have h3 : P.Adm K cR 1 0 (SysPt _) ∅ ∅ (fun _ => 0) (fun _ _ => P.vac0) := (F.adm_e (fun _ => 0) (z := 0) fun u => by show |(0 : ℝ)| ≤ _; rw [abs_zero]; exact F.PL0).1
    have h4 := F.ws_pt fam_e hN h3 (q := q) (by rw [RR_e (Nat.zero_le _)]; exact Finset.notMem_empty _)
    have h5 := abs_le.1 h2
    have h6 := abs_le.1 h4
    linarith [h5.1, h6.2]
  · refine le_trans (le_of_eq (congrArg Neg.neg (fC_out hqW))) ?_
    have h1 := abs_le.1 (F.stepA hF hD0 hD hz1 hw ho hqW)
    have h2 := abs_le.1 (F.stepB hD0 hD w (zof_le hC0 F.PL0 hD hz) q).1
    have h3 := (F.rd P.vac0 w (fun _ => 0) q).2
    have key : ∀ a b c d X : ℝ, -(6 * K * X) ≤ a - b → -(6 * K * X) ≤ b - c → c = d → -(0 + 12 * K * X) ≤ a - d := fun a b c d X k1 k2 k3 => by linarith
    exact key _ _ _ _ _ h1.1 h2.1 h3

/-- the interactions at the held sites along the tower. -/
theorem Fx.tower (F : Fx P A K cR Ct) {n : ℕ} (hn : g.N = n + 1) {σ : Fam g} (hF : IsFam g σ) {w : Wd M} {y₀ : Yy (side M 0)} (hT : ∀ i, i ≤ g.N → P.Adm K cR 1 i (SysPt _) σ ∅ w (fun _ _ => P.tow σ w y₀ i)) :
    -(K * ∑ h ∈ range g.N, ((HO σ h).card : ℝ) + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO σ n \ RR σ (n + 1), ‖(P.tow σ w y₀ (n + 1)).1 q‖ ^ 2) ≤ ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q := by
  have hK0 : 0 < K := by linarith [F.K1]
  have hcard : ∀ i, K * ((HO σ i \ RR σ (i + 1)).card : ℝ) ≤ K * ((HO σ i).card : ℝ) := fun i => mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hK0.le
  have h1 : ∀ i ∈ range n, -(K * ((HO σ i).card : ℝ)) ≤ ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q := fun i hi => by
    have hi' : i + 1 < g.N := by have := Finset.mem_range.1 hi; omega
    have h2 : ∑ q ∈ HO σ i \ RR σ (i + 1), (-K) ≤ ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q := Finset.sum_le_sum fun q hq =>
      (abs_le.1 (F.ws_pt hF hi' (hT (i + 1) hi'.le) (Finset.mem_sdiff.1 hq).2)).1
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith [hcard i]
  have htop : ∀ h, h = g.N → ∀ (y : Yy (side M h)) q, (P.Fh h).WS σ y w q = P.μ₀ * (P.p.e₀ ^ 2 * ‖y.1 q‖ ^ 2 - P.p.x₀ ^ 2) := by
    rintro h rfl y q
    rw [LaP.Fh_top]; rfl
  have hx1 : P.p.x₀ ^ 2 ≤ 1 := by
    have h2 : P.p.x₀ ≤ P.p.xh 0 := by unfold Par.xh; exact le_mul_of_one_le_right F.hP.x_pos.le (one_le_pow₀ (by norm_num))
    have h3 := h2.trans F.hP.x_le
    have h4 := F.hP.x_pos
    nlinarith
  have h5 : -(K * ((HO σ n).card : ℝ) + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO σ n \ RR σ (n + 1), ‖(P.tow σ w y₀ (n + 1)).1 q‖ ^ 2) ≤ ∑ q ∈ HO σ n \ RR σ (n + 1), (P.Fh (n + 1)).WS σ (P.tow σ w y₀ (n + 1)) w q := by
    have h2 : ∑ q ∈ HO σ n \ RR σ (n + 1), (-K - |P.μ₀| * P.p.e₀ ^ 2 * ‖(P.tow σ w y₀ (n + 1)).1 q‖ ^ 2) ≤ ∑ q ∈ HO σ n \ RR σ (n + 1), (P.Fh (n + 1)).WS σ (P.tow σ w y₀ (n + 1)) w q := Finset.sum_le_sum fun q _ => by
      rw [htop (n + 1) hn.symm]
      have h3 : |P.μ₀| * P.p.x₀ ^ 2 ≤ K := (mul_le_of_le_one_right (abs_nonneg _) hx1).trans (F.hP.μ_le.trans F.KW)
      have h4 := mul_le_mul_of_nonneg_right (neg_abs_le P.μ₀) (show 0 ≤ P.p.e₀ ^ 2 * ‖(P.tow σ w y₀ (n + 1)).1 q‖ ^ 2 by positivity)
      have h6 := mul_le_mul_of_nonneg_right (le_abs_self P.μ₀) (sq_nonneg P.p.x₀)
      nlinarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
    linarith [hcard n]
  have hs : ∀ f : ℕ → ℝ, ∑ i ∈ range g.N, f i = ∑ i ∈ range n, f i + f n := fun f => by rw [hn, Finset.sum_range_succ]
  rw [hs, hs]
  have h7 := Finset.sum_le_sum h1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h7
  linarith

theorem Fx.main (F : Fx P A K cR Ct) (hCK : 2 * K + 19200 * K * Ct ^ 4 ≤ Ct ^ 8) {n : ℕ} (hn : g.N = n + 1) {σ : Fam g} (hF : IsFam g σ) (hne : σ.Nonempty) {w : Wd M} {z : A0Var M → ℝ}
    (hz : ∀ u, own u ∉ RNf σ → ∃ q ∈ WWf σ, |z u| ≤ P.PL Ct * Real.exp (-(dT (own u) q : ℝ) / Ct)) {y₀ : Yy (side M 0)} (hy : y₀ = conf (P.p.eh 0) P.rho z) (hw : P.OKw K σ w g.N 0 y₀) (ho : P.OKz K σ y₀) :
    -(Ct ^ 8 * (WWf σ).card + 2 * K * ∑ h ∈ range g.N, ((HO σ h).card : ℝ) + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO σ n \ RR σ (n + 1), ‖(P.tow σ w y₀ (n + 1)).1 q‖ ^ 2) ≤
      ∑ q ∈ univ \ RR σ 0, ((P.Fh 0).WS σ y₀ w q - (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q) + ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q := by
  subst hy
  have hC0 : 0 < Ct := by linarith [F.C1]
  have hK0 : 0 < K := by linarith [F.K1]
  have hWne : (WWf σ).Nonempty := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨u, hu⟩ := (hF.1 c hc).2.1
    exact ⟨u, Finset.mem_biUnion.2 ⟨c, hc, hu⟩⟩
  obtain ⟨D, hD0, hD⟩ := near_ex hWne
  have hz1 : ∀ u, own u ∉ RNf σ → |z u| ≤ P.PL Ct := fun u hu => by
    obtain ⟨q', _, h⟩ := hz u hu
    exact h.trans (mul_le_of_le_one_right F.PL0 (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hC0.le)))
  have hT : ∀ i, i ≤ g.N → P.Adm K cR 1 i (SysPt _) σ ∅ w (fun _ _ => P.tow σ w (conf (P.p.eh 0) P.rho z) i) := by
    have h0 := F.st σ ∅ (by rw [Finset.union_empty]; exact hF) (Finset.disjoint_empty_right _) w z
    rw [Finset.union_empty] at h0
    have h1 := (h0 (fun u hu => hz1 u fun h => hu (mem_RNf.2 h)) hw ho).1
    exact F.tw σ w _ hF h1.1 h1.2
  have h1 := F.tower hn hF hT
  have h2 : ∑ q ∈ univ \ RR σ 0, -fC K Ct (WWf σ) D q ≤ ∑ q ∈ univ \ RR σ 0, ((P.Fh 0).WS σ (conf (P.p.eh 0) P.rho z) w q - (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q) :=
    Finset.sum_le_sum fun q hq => F.cube hF hD0 hD hz hw ho (Finset.mem_sdiff.1 hq).2
  have h3 : ∑ q ∈ univ \ RR σ 0, fC K Ct (WWf σ) D q ≤ ∑ q : Si (side M 0), fC K Ct (WWf σ) D q := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun q _ _ => fC_nn hK0.le _ _ _
  have h4 : ∑ q : Si (side M 0), fC K Ct (WWf σ) D q ≤ Ct ^ 8 * (WWf σ).card := fC_sum hK0.le F.C1 hCK hD0
  have h8 : 0 ≤ K * ∑ h ∈ range g.N, ((HO σ h).card : ℝ) := mul_nonneg hK0.le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have h2' : -∑ q ∈ univ \ RR σ 0, fC K Ct (WWf σ) D q ≤ _ := (le_of_eq (Finset.sum_neg_distrib _).symm).trans h2
  have key : ∀ S0 S1 H X G G' T : ℝ, -(K * H + X) ≤ S1 → -G ≤ S0 → G ≤ G' → G' ≤ T → 0 ≤ K * H → -(T + 2 * K * H + X) ≤ S0 + S1 := fun S0 S1 H X G G' T k1 k2 k3 k4 k5 => by linarith
  exact key _ _ _ _ _ _ _ h1 h2' h3 h4 h8

/-- the numbers of the labels. -/
theorem pl_ex (Ct : ℝ) (hC : 1 ≤ Ct) : ∃ l₁ : ℝ, 0 ≤ l₁ ∧ ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), 0 < P.p.e₀ → l₁ ≤ P.LL 0 → 0 ≤ P.PL Ct ∧ P.PL Ct ≤ (Real.sqrt (P.p.eh 0))⁻¹ := by
  obtain ⟨l₀, h⟩ := PrP.pow_exp (16 * Ct) 4
  refine ⟨max 0 (2 * l₀), le_max_left _ _, fun M κ _ g P he hL => ?_⟩
  have h1 : 0 ≤ P.LL 0 := (le_max_left _ _).trans hL
  have h2 := h (P.LL 0 / 2) (by linarith [(le_max_right (0 : ℝ) (2 * l₀)).trans hL])
  have h3 : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  have h4 : P.p.eh 0 = Real.exp (-(P.LL 0 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * -(P.LL 0 / 2) = Real.log (P.p.eh 0) := by unfold RPar.LL; push_cast; ring
    rw [this, Real.exp_log h3]
  refine ⟨mul_nonneg (by linarith) (pow_nonneg h1 4), ?_⟩
  rw [h4, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg, neg_neg]
  refine le_trans (le_of_eq ?_) h2
  unfold RPar.PL RPar.Pw; ring

/-- the facts from the lemmas. -/
theorem fx_of (hA : A.OK) (hK : max 1 A.CW ≤ K) (hC : max (20 / A.γ) (max 1 (20000 * K)) ≤ Ct) (hP : P.Good A K cR 1) (hN : 1 ≤ g.N) (h1 : 0 ≤ P.PL Ct ∧ P.PL Ct ≤ (Real.sqrt (P.p.eh 0))⁻¹) (hI : ∀ h, h ≤ g.N → P.RegInd A K cR h)
    (hS : StB P A K cR Ct) (hT : TwB P K cR) (hR : RdB P) : Fx P A K cR Ct ∧ 2 * K + 19200 * K * Ct ^ 4 ≤ Ct ^ 8 := by
  have hγ := hA.γ_pos
  have hC1 : 1 ≤ Ct := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have hC2 : 20000 * K ≤ Ct := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have hC0 : 0 < Ct := by linarith
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  refine ⟨⟨hA, hP, hK1, (le_max_right _ _).trans hK, hN, hI, hS, hT, hR, hC1, ?_, h1.1, h1.2⟩, ?_⟩
  · have h2 := (le_max_left _ _).trans hC
    rw [div_le_iff₀ hγ] at h2
    rw [div_le_div_iff₀ hC0 (by norm_num)]; linarith
  · have h4 : 1 ≤ Ct ^ 4 := one_le_pow₀ hC1
    have h5 : Ct ≤ Ct ^ 4 := le_self_pow₀ hC1 (by norm_num)
    have h6 : 2 * K ≤ 2 * K * Ct ^ 4 := le_mul_of_one_le_right (by linarith) h4
    have h7 : 20000 * K * Ct ^ 4 ≤ Ct ^ 4 * Ct ^ 4 := mul_le_mul_of_nonneg_right (hC2.trans h5) (by linarith)
    have h8 : Ct ^ 4 * Ct ^ 4 = Ct ^ 8 := by ring
    have h9 : 0 ≤ K * Ct ^ 4 := by positivity
    linarith

theorem stB_of (hS : ∀ (K₁ J : Fam g), IsFam g (K₁ ∪ J) → Disjoint K₁ J → ∀ (w : Wd M) (z : A0Var M → ℝ),
  (∀ u, u ∉ (K₁ ∪ J).biUnion (fun c => ShipGas.lab (c.RN g.N g.bx g.ρf)) → |z u| ≤ P.PL Ct) → P.OKw K (K₁ ∪ J) w g.N 0 (conf (P.p.eh 0) P.rho z) → P.OKz K (K₁ ∪ J) (conf (P.p.eh 0) P.rho z) →
    (P.Adm K cR 1 0 (SysPt _) (K₁ ∪ J) ∅ w (fun _ _ => conf (P.p.eh 0) P.rho z) ∧ P.RefU K 0 (K₁ ∪ J) (conf (P.p.eh 0) P.rho z)) ∧
    ∀ Z : Finset (Cube M), (∀ c ∈ K₁ ∪ J, Disjoint Z (c.WW g)) → ∀ (a : ↥Z → ℝ) (ha : ∀ q, 1 ≤ a q) (hr : 0 ≤ A.γ / 3), (∀ (q : ↥Z) u, own u = q.1 → a q * |z u| ≤ (Real.sqrt (P.p.eh 0))⁻¹) →
      P.Adm K cR 1 0 (swL 0 (fun q : ↥Z => if (ovC (g := g) q.1).Nonempty then ovC (g := g) q.1 else univ) a (A.γ / 3) (fun q => ovC_ne q.1) ha hr).swi K₁ J w
        fun b k => conf (P.p.eh 0) P.rho fun u => if (∃ c : ↥J, k c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ own u = q.1 then 0 else z u) : StB P A K cR Ct := by
  intro K₁ J hU hd w z h1 h2 h3
  refine ⟨(hS K₁ J hU hd w z h1 h2 h3).1, fun Z hZ a ha hr haz => ?_⟩
  have h := (hS K₁ J hU hd w z h1 h2 h3).2 Z hZ a ha hr haz
  convert h using 4 with b k
  funext u
  unfold zsw
  by_cases h3 : (∃ c : ↥J, k c = false ∧ u ∈ ShipGas.lab (c.1.RN g.N g.bx g.ρf)) ∨ ∃ q : ↥Z, b q = false ∧ own u = q.1
  · exact (if_pos h3).trans (if_pos h3).symm
  · exact (if_neg h3).trans (if_neg h3).symm

/-- the lemmas of the form `RLem` that are used. -/
def LmB (A : RBase) (K cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) : Prop := RdB P ∧ TwB P K cR ∧ (1 ≤ g.N → ∀ h, h ≤ g.N → P.RegInd A K cR h)

theorem lmB : RLem fun A K cR => fun {_ _} _ {_} P => LmB A K cR P := by
  have h := LaP.rlem_and regLaw (LaP.rlem_and (towBd shiftBd) regThm)
  intro δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₁, hγ₁, G1⟩ := h δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₁, hγ₁, fun A hA hAδ hAM hAg hAk hAγ κ₁ ε e1 e2 => ?_⟩
  obtain ⟨Cd, K₁, b1, hK₁, G2⟩ := G1 A hA hAδ hAM hAg hAk hAγ κ₁ ε e1 e2
  refine ⟨Cd, K₁, b1, hK₁, fun K hK => ?_⟩
  obtain ⟨cR₁, hcR₁, G3⟩ := G2 K hK
  refine ⟨cR₁, hcR₁, fun cR hcR hcR' => ?_⟩
  obtain ⟨η₁, hη₁, G4⟩ := G3 cR hcR hcR'
  refine ⟨η₁, hη₁, fun M κ _ g P hP => ?_⟩
  obtain ⟨c1, c2, c3⟩ := G4 M κ g P hP
  refine ⟨fun y w w' q => ?_, fun σ w y₀ hF h1 h2 i hi => (c2 σ w y₀ hF h1 h2 i hi).1, c3⟩
  refine ((c1 0 (Nat.zero_le _) ∅).2.1 fam_e y w w' fun i _ hi x hx => ?_).1 q
  rw [HO_e hi] at hx; exact absurd hx (Finset.notMem_empty _)

end partC

end IbP

/-- **S12, InterBd**: the interactions of a family of structures against the vacuum. -/
theorem interBd [LamR] : InterBd := by
  refine TPre.use IbP.lmB startF fun A hA => ⟨max 1 A.CW, le_max_left _ _, fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun δ₀ _ _ => ?_⟩⟩⟩
  refine ⟨max (20 / A.γ) (max 1 (20000 * K)), (le_max_left _ _).trans (le_max_right _ _), fun Ct hCt a b _ _ => ?_⟩
  obtain ⟨l₁, _, hl⟩ := IbP.pl_ex Ct ((le_max_left _ _).trans ((le_max_right _ _).trans hCt))
  refine ⟨l₁, fun M κ _ g P hP hx hL hB hS => ?_⟩
  intro n hn σ hF hne w z y₀ hz hw ho
  obtain ⟨F, hCK⟩ := IbP.fx_of hA hK hCt hP (by omega) (hl M κ g P hP.e_pos hL) (hB.2.2 (by omega)) (IbP.stB_of hS) hB.2.1 hB.1
  exact F.main hCK hn hF hne hz rfl hw ho

end

end PaperLean

#print axioms PaperLean.interBd
