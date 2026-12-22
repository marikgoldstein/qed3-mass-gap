import PaperPtProof
import PaperCnvB

/-!
# Convergence (`ConvT`), part C: the pointwise bound of the region factors for all removed variables (the inequality of `PtP.core` with absolute values)
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace CvP

open NewLeanP5 ShipGas

section Cmp

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR}
  {σ : Finset (P.cmp n sR hB).C} {x y : A0Var M → ℝ} (w : ∀ c, (P.cmp n sR hB).Om c) {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

theorem den_abs (hσ : (P.cmp n sR hB).Sep σ) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (ρ : ℝ) : ∏ c ∈ σ, ∏ q ∈ c.1.RN g.N g.bx g.ρf, |1 + IsP.zcl c x (w c) (Sum.inl q) / ρ| = ∏ q ∈ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), |1 + labF P n σ x w (Sum.inl q) / ρ| := by
  rw [← abs_prod, ← IsP.den_eq hσ x w ρ, abs_prod]
  exact prod_congr rfl fun c _ => (abs_prod _ _).symm

/-- the real factor of a component is at most the densities times the constants. -/
theorem phR_abs [LamR] (he : ∀ i, 0 < P.p.eh i) (c : (P.cmp n sR hB).C) (z : A0Var M → ℝ) :
    |IsP.phR P n sR hB c z| ≤ (∏ q ∈ c.1.RN g.N g.bx g.ρf, |1 + z (Sum.inl q) / P.rho|) * (∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹) * ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q) := by
  have a1 : ∀ u, 0 ≤ chU P.Pw z u ∧ chU P.Pw z u ≤ 1 := fun u => by rcases IsP.chU_01 P.Pw z u with h | h <;> rw [h] <;> norm_num
  have b1 : 0 ≤ (∏ u ∈ c.1.fl, (1 - chU P.Pw z u)) * ∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU P.Pw z u := mul_nonneg (prod_nonneg fun u _ => sub_nonneg.2 (a1 u).2) (prod_nonneg fun u _ => (a1 u).1)
  have b2 : (∏ u ∈ c.1.fl, (1 - chU P.Pw z u)) * ∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU P.Pw z u ≤ 1 :=
    mul_le_one₀ (Finset.prod_le_one₀ (fun u _ => sub_nonneg.2 (a1 u).2) fun u _ => by linarith [(a1 u).1]) (prod_nonneg fun u _ => (a1 u).1) (Finset.prod_le_one₀ (fun u _ => (a1 u).1) fun u _ => (a1 u).2)
  have b4 : 0 ≤ ∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹ := prod_nonneg fun h _ => prod_nonneg fun q _ => (inv_pos.2 (IsP.Ch_pos (P := P) he h q)).le
  have b5 : 0 ≤ ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q) := prod_nonneg fun q _ => (Real.exp_pos _).le
  unfold IsP.phR
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg b1, abs_of_nonneg b4, abs_of_nonneg b5, abs_prod]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ b4) b5
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) b2

/-- **the product of the factors `Φ_c`** at an extension of the labels. -/
theorem phi_abs [LamR] (hσ : (P.cmp n sR hB).Sep σ) (hN : g.N = n + 1) (hK : 1 ≤ K) (he : ∀ i, 0 < P.p.eh i) (hp : ∀ h, h < g.N → 0 ≤ P.pk (h + 1)) (hs : P.s 0 + 1 ≤ g.ρw) {cX : Fin 2 → ℝ} (hX : ObsX (g := g) n X) (hcX : ∀ i F, ‖X i F‖ ≤ cX i)
    (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X)
    {γ κ' Ck : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u) :
    ∏ c ∈ σ, ‖E.Phi c x (w c)‖ ≤ (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i)) * ((∏ c : ↥(famS P n σ), TsP.e2 P n c.1 (cfgF P n σ y w) (EwP.wS σ w c)) * ∏ c : ↥(famS P n σ), ∏ h ∈ range (n + 1), P.kC n c.1 (cfgF P n σ y w) (EwP.wS σ w c) h) *
      ((∏ q ∈ RNf (famS P n σ), |1 + labF P n σ y w (Sum.inl q) / P.rho|) * (∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹) * Real.exp (∑ q ∈ RR (famS P n σ) 0, P.v0 q)) := by
  have hS : IsFam g (famS P n σ) := IsP.isF hσ
  have h1 : ∀ c ∈ σ, ‖E.Phi c x (w c)‖ ≤ ((∏ i ∈ c.1.mks, max 1 (cX i)) * (TsP.e2 P n c.1 (cfgF P n σ y w) (w c).1 * ∏ h ∈ range (n + 1), P.kC n c.1 (cfgF P n σ y w) (w c).1 h)) *
      ((∏ q ∈ c.1.RN g.N g.bx g.ρf, |1 + IsP.zcl c y (w c) (Sum.inl q) / P.rho|) * (∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹) * ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q)) := fun c hc => by
    have a1 : E.Phi c x (w c) = E.Phi c y (w c) := E.Phi_reads c (w c) x y fun u hu => (hxy u ((IsP.mem_lab _ u).2 (mem_biUnion.2 ⟨c, hc, (IsP.mem_lab _ u).1 (mem_sdiff.1 hu).1⟩))).symm
    rw [a1, hE.Phi, IsP.Phi_eq, IsP.Rgc_z hσ y w hread hs hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have a2 := PtP.Rgc_le (P := P) (y₀ := cfgF P n σ y w) (v := (w c).1) hK hN hp (fun h _ => (he (h + 1)).le) (fun h hh => by rw [GeP.RR_single]; exact c.2.1.1 h hh) hcX
    have a3 := phR_abs (P := P) (n := n) (hB := hB) he c (IsP.zcl c y (w c))
    refine mul_le_mul a2 a3 (abs_nonneg _) (mul_nonneg (prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)) (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun h _ => PtP.kC_nn h)))
  refine (Finset.prod_le_prod₀ (fun c _ => norm_nonneg _) h1).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, den_abs hσ y w P.rho, IsP.inv_Ch hσ, IsP.exp_v0 hσ (by omega)]
  have h5 : ∀ f : ∀ c : Str g.p, HV n c → ℝ, ∏ c : ↥(famS P n σ), f c.1 (EwP.wS σ w c) = ∏ c ∈ σ, f c.1 (w c).1 := fun f => by
    rw [← (IsP.eS σ).prod_comp, ← prod_coe_sort σ]
    exact prod_congr rfl fun c _ => by unfold EwP.wS; rw [IsP.eV_apply]; rfl
  rw [h5 fun c v => TsP.e2 P n c (cfgF P n σ y w) v, h5 fun c v => ∏ h ∈ range (n + 1), P.kC n c (cfgF P n σ y w) v h]
  rw [PtP.RNf_S]

/-- **everything together**: the pointwise bound with the costs as numbers. -/
theorem core_abs [LamR] (hσ : (P.cmp n sR hB).Sep σ) (hN : g.N = n + 1) (hK : 1 ≤ K) (he0 : 0 < P.p.e₀) (he : ∀ i, 0 < P.p.eh i) (hp : ∀ h, h < g.N → 0 ≤ P.pk (h + 1)) (hs : P.s 0 + 1 ≤ g.ρw) (hμ : |P.μ₀| ≤ K) {cX : Fin 2 → ℝ} (hX : ObsX (g := g) n X) (hcX : ∀ i F, ‖X i F‖ ≤ cX i)
    (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X)
    {γ κ' Ck Co C1 C2 G : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u)
    (hok : P.OKw K (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ y w) ∧ P.OKz K (famS P n σ) (cfgF P n σ y w))
    (hG : G ≤ P.Etw (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) + ∑ h ∈ range g.N, ∑ y₁ ∈ RR (famS P n σ) h, kerX (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) h) (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (h + 1)) y₁ +
      1 / 2 * ∑ c ∈ σ, ∑ q ∈ (Pfc n c.1).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR (famS P n σ) (n + 1)), (P.ftr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2 - P.fpr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2))
    (hgS : -∑ c ∈ σ, E.gS c x (w c) ≤ -P.Etw (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) + Co + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), PtP.zHO P n σ y w q)
    (hCh : ∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹ ≤ Real.exp C1) (hv0 : ∑ q ∈ RR (famS P n σ) 0, P.v0 q ≤ C2) :
    ∏ c ∈ σ, (‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c))) ≤ (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i)) * Real.exp (Co - G / 2 + |P.μ₀| * P.p.x₀ ^ 2 * (RR (famS P n σ) (n + 1)).card + C1 + C2) * |kepF P n σ y w K| := by
  have hS : IsFam g (famS P n σ) := IsP.isF hσ
  have hg : glu n (famS P n σ) (EwP.wS σ w) = heldF P n σ w := EwP.glu_S w
  have hh : n < g.N := by omega
  have h1 := phi_abs w hσ hN hK he hp hs hX hcX hread hE hxy
  have h2 := PtP.kC_prod (P := P) (w := EwP.wS σ w) (y₀ := cfgF P n σ y w) hS hN
  -- the bound of the energies
  have e1 : ∑ c ∈ σ, ∑ q ∈ (Pfc n c.1).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR (famS P n σ) (n + 1)), (P.ftr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2 - P.fpr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2) =
      ∑ c : ↥(famS P n σ), ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 (cfgF P n σ y w) (EwP.wS σ w c) q ^ 2 - P.fpr n c.1 (cfgF P n σ y w) (EwP.wS σ w c) q ^ 2) := by
    rw [EwP.sum_S (P := P) (n := n) (σ := σ) w fun c v => ∑ q ∈ TsP.PB n c, (P.ftr n c (cfgF P n σ y w) v q ^ 2 - P.fpr n c (cfgF P n σ y w) v q ^ 2)]
    refine sum_congr rfl fun c hc => sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl
    refine ScP.mem_flt.trans (Iff.trans ?_ TsP.mem_PB.symm)
    exact and_congr_right fun hq => not_congr (TsP.base_iff hS hh ⟨c.1, mem_image_of_mem _ hc⟩ hq)
  have e2 : ∑ c : ↥(famS P n σ), ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ y w) (EwP.wS σ w c) q ^ 2 / 4 = ∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2 / 4 :=
    EwP.sum_S (P := P) (n := n) (σ := σ) w fun c v => ∑ q ∈ Pfc n c, P.ftr n c (cfgF P n σ y w) v q ^ 2 / 4
  rw [e1] at hG
  have h3 := PtP.en_exp (P := P) (n := n) (w := EwP.wS σ w) (y₀ := cfgF P n σ y w) (G := G) hS hN he0 (by unfold PtP.KerI; rw [hg]; exact hG)
  rw [hg, e2] at h3
  rw [h2, hg] at h1
  -- names
  set CX := ∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i) with hCX
  set A1 := ∏ h ∈ range g.N, ∏ y₁ ∈ RR (famS P n σ) h, Real.pi⁻¹ * Real.exp (-(1 / 2) * kerX (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) h) (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (h + 1)) y₁) with hA1
  set RN := ∏ q ∈ RNf (famS P n σ), |1 + labF P n σ y w (Sum.inl q) / P.rho| with hRN
  set CC := ∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹ with hCC
  set E2 := ∏ c : ↥(famS P n σ), TsP.e2 P n c.1 (cfgF P n σ y w) (EwP.wS σ w c) with hE2
  set F4 := ∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2 / 4 with hF4
  set Q4 := ∑ q ∈ HO (famS P n σ) n, lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 with hQ4
  set KI := PtP.KerI P n (famS P n σ) (EwP.wS σ w) (cfgF P n σ y w) with hKI
  set Ew := P.Etw (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) with hEw
  have k1 : 0 ≤ CX := prod_nonneg fun c _ => prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)
  have k2 : 0 ≤ A1 := prod_nonneg fun h _ => prod_nonneg fun q _ => mul_nonneg (inv_pos.2 Real.pi_pos).le (Real.exp_pos _).le
  have k3 : 0 ≤ RN := prod_nonneg fun q _ => abs_nonneg _
  have k4 : 0 ≤ CC := prod_nonneg fun h _ => prod_nonneg fun q _ => (inv_pos.2 (IsP.Ch_pos (P := P) he h q)).le
  have k5 : 0 ≤ E2 := prod_nonneg fun c _ => (Real.exp_pos _).le
  -- what is kept
  have h4 : |kepF P n σ y w K| = A1 * Real.exp (-(Q4 - ∑ q ∈ HO (famS P n σ) n, K * P.p.e₀ ^ 2 * PtP.zHO P n σ y w q)) * Real.exp (-F4) * RN := by
    have h40 : kepF P n σ y w K = A1 * Real.exp (-(Q4 - ∑ q ∈ HO (famS P n σ) n, K * P.p.e₀ ^ 2 * PtP.zHO P n σ y w q)) * Real.exp (-F4) * ∏ q ∈ RNf (famS P n σ), (1 + labF P n σ y w (Sum.inl q) / P.rho) := by
      unfold kepF
      dsimp only
      rw [if_pos hok, mul_one]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl) rfl
      rw [hQ4, ← sum_sub_distrib]
      rfl
    rw [h40, abs_mul, abs_prod, abs_of_nonneg (mul_nonneg (mul_nonneg k2 (Real.exp_pos _).le) (Real.exp_pos _).le)]
  -- the counterterm
  have hsub : RR (famS P n σ) (n + 1) ⊆ HO (famS P n σ) n := UnR.RR_sub_HO _ n
  have h5 : |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), PtP.zHO P n σ y w q - ∑ q ∈ RR (famS P n σ) (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 - P.p.x₀ ^ 2) ≤
      ∑ q ∈ HO (famS P n σ) n, K * P.p.e₀ ^ 2 * PtP.zHO P n σ y w q + |P.μ₀| * P.p.x₀ ^ 2 * (RR (famS P n σ) (n + 1)).card := by
    have hz0 : ∀ q, 0 ≤ PtP.zHO P n σ y w q := fun q => sq_nonneg _
    have hee : 0 ≤ P.p.e₀ ^ 2 := sq_nonneg _
    have b1 : -∑ q ∈ RR (famS P n σ) (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 - P.p.x₀ ^ 2) ≤ ∑ q ∈ RR (famS P n σ) (n + 1), (K * P.p.e₀ ^ 2 * PtP.zHO P n σ y w q + |P.μ₀| * P.p.x₀ ^ 2) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun q _ => ?_
      have b2 : -P.μ₀ * (P.p.e₀ ^ 2 * PtP.zHO P n σ y w q) ≤ K * (P.p.e₀ ^ 2 * PtP.zHO P n σ y w q) := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hμ) (mul_nonneg hee (hz0 q))
      have b3 : P.μ₀ * P.p.x₀ ^ 2 ≤ |P.μ₀| * P.p.x₀ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      have b4 : PtP.zHO P n σ y w q = ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 := rfl
      rw [← b4]
      linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at b1
    have b5 : |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), PtP.zHO P n σ y w q ≤ ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), K * P.p.e₀ ^ 2 * PtP.zHO P n σ y w q := by
      rw [mul_sum]
      exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hee) (hz0 q)
    have b6 := sum_sdiff hsub (f := fun q => K * P.p.e₀ ^ 2 * PtP.zHO P n σ y w q)
    linarith
  set Mu := ∑ q ∈ RR (famS P n σ) (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 - P.p.x₀ ^ 2) with hMu
  set Zh := |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), PtP.zHO P n σ y w q with hZh
  set Zk := ∑ q ∈ HO (famS P n σ) n, K * P.p.e₀ ^ 2 * PtP.zHO P n σ y w q with hZk
  set X0 := |P.μ₀| * P.p.x₀ ^ 2 * ((RR (famS P n σ) (n + 1)).card : ℝ) with hX0
  have h6 : ∏ c ∈ σ, (‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c))) = (∏ c ∈ σ, ‖E.Phi c x (w c)‖) * Real.exp (-∑ c ∈ σ, E.gS c x (w c)) := by
    rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]
  rw [h6, h4]
  calc (∏ c ∈ σ, ‖E.Phi c x (w c)‖) * Real.exp (-∑ c ∈ σ, E.gS c x (w c))
      ≤ (CX * (E2 * (A1 * Real.exp (-(1 / 2) * KI))) * (RN * CC * Real.exp (∑ q ∈ RR (famS P n σ) 0, P.v0 q))) * Real.exp (-Ew + Co + Zh) :=
        mul_le_mul h1 (Real.exp_le_exp.2 hgS) (Real.exp_pos _).le (mul_nonneg (mul_nonneg k1 (mul_nonneg k5 (mul_nonneg k2 (Real.exp_pos _).le))) (mul_nonneg (mul_nonneg k3 k4) (Real.exp_pos _).le))
    _ = CX * A1 * RN * (E2 * Real.exp (-(1 / 2) * KI) * Real.exp (-Ew)) * (CC * Real.exp (∑ q ∈ RR (famS P n σ) 0, P.v0 q)) * Real.exp (Co + Zh) := by
        rw [show -Ew + Co + Zh = -Ew + (Co + Zh) by ring, Real.exp_add (-Ew)]; ring
    _ ≤ CX * A1 * RN * Real.exp (-(G / 2) - Q4 - F4 - Mu) * (Real.exp C1 * Real.exp C2) * Real.exp (Co + Zh) := by
        have m1 : 0 ≤ CX * A1 * RN := mul_nonneg (mul_nonneg k1 k2) k3
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h3 m1) (mul_le_mul hCh (Real.exp_le_exp.2 hv0) (Real.exp_pos _).le (Real.exp_pos _).le) (mul_nonneg k4 (Real.exp_pos _).le) (mul_nonneg m1 (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = CX * A1 * RN * Real.exp (-(G / 2) - Q4 - F4 - Mu + (C1 + C2) + (Co + Zh)) := by rw [Real.exp_add _ (Co + Zh), Real.exp_add _ (C1 + C2), Real.exp_add C1 C2]; ring
    _ ≤ CX * A1 * RN * Real.exp ((Co - G / 2 + X0 + C1 + C2) + -(Q4 - Zk) + -F4) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg (mul_nonneg k1 k2) k3)
        linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

end Cmp

end CvP

end

end PaperLean

#print axioms PaperLean.CvP.core_abs
