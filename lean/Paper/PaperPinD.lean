import PaperPinC

/-!
# The pinned mass of a family (`ThmC0`), part D: the integrand at one point
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace TcP

open NewLeanP5 ShipGas

section Pt

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

/-- the conditioned form in the three parts; the retained labels. -/
def Q3 [LamR] (P : RPar g) (n sR : ℕ) (hB : GeomB g sR) (σ : Finset (P.cmp n sR hB).C) : Matrix (V1 σ ⊕ V2 σ ⊕ V3 σ) (V1 σ ⊕ V2 σ ⊕ V3 σ) ℝ := (Qw P.HsF (Lw σ)).submatrix (rr σ) (rr σ)
def O3 (σ : Finset (P.cmp n sR hB).C) : Finset (V1 σ ⊕ V2 σ ⊕ V3 σ) := univ.filter fun a => (rr σ a).1 ∉ (P.cmp n sR hB).HH σ

theorem mem_O3 (a : V1 σ ⊕ V2 σ ⊕ V3 σ) : a ∈ O3 σ ↔ (rr σ a).1 ∉ (P.cmp n sR hB).HH σ := ScP.mem_flt.trans (and_iff_right (mem_univ _))

/-- the retained labels in the three parts. -/
theorem cut_x (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (a : V1 σ ⊕ V2 σ ⊕ V3 σ) : cutO (O3 σ) q a = xq q (rr σ a).1 := by
  unfold cutO
  by_cases h : a ∈ O3 σ
  · rw [if_pos h, xq_in q (mem_sdiff.2 ⟨(rr σ a).2, (mem_O3 a).1 h⟩), Yq_rr]
  · rw [if_neg h, xq_out q fun h' => h ((mem_O3 a).2 (mem_sdiff.1 h').2)]

theorem quad_x [LamR] (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) : cutO (O3 σ) q ⬝ᵥ (Q3 P n sR hB σ *ᵥ cutO (O3 σ) q) = (fun u : ↥(Lw σ) => xq q u.1) ⬝ᵥ (Qw P.HsF (Lw σ) *ᵥ fun u : ↥(Lw σ) => xq q u.1) := by
  have h1 : cutO (O3 σ) q = fun a => xq q (rr σ a).1 := funext (cut_x q)
  rw [h1]
  unfold dotProduct mulVec dotProduct Q3
  rw [← (rr σ).sum_comp]
  refine sum_congr rfl fun a _ => congrArg _ ?_
  rw [← (rr σ).sum_comp]
  rfl

theorem sum_V1 (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) : ∑ a : V1 σ, q (Sum.inl a) ^ 2 = ∑ u ∈ V1f P n σ, xq q u ^ 2 := by
  rw [← sum_coe_sort (V1f P n σ)]
  refine sum_congr rfl fun a _ => ?_
  have h1 := (mem_V1f σ a.1).1 a.2
  rw [xq_in q (mem_sdiff.2 ⟨h1.1, h1.2.1⟩)]
  exact congrArg (· ^ 2) (Yq_rr q (Sum.inl a)).symm

theorem card_V : Fintype.card (V1 σ ⊕ V2 σ ⊕ V3 σ) = Fintype.card ↥(Lw σ) := Fintype.card_congr (rr σ)

theorem det_Q3 [LamR] : (Q3 P n sR hB σ).det = (Qw P.HsF (Lw σ)).det := by unfold Q3; rw [det_submatrix_equiv_self]

/-- the factor in front of what is kept. -/
def coe3 [LamR] (P : RPar g) (n sR : ℕ) (hB : GeomB g sR) (σ : Finset (P.cmp n sR hB).C) (lam : ℝ) (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) : ℝ :=
  (2 * Real.pi * lam) ^ (-(Fintype.card (V1 σ ⊕ V2 σ ⊕ V3 σ) : ℝ) / 2) * (Q3 P n sR hB σ).det ^ ((1 : ℝ) / 2) *
    Real.exp ((1 - 1 / lam) / 2 * (cutO (O3 σ) q ⬝ᵥ (Q3 P n sR hB σ *ᵥ cutO (O3 σ) q)) - lamLo * P.p.xh 0 ^ 2 / 300 / 2 * ∑ a : V1 σ, q (Sum.inl a) ^ 2)

/-- the exponent that does not depend on the labels. -/
def G00 [LamR] (P : RPar g) (n sR : ℕ) (hB : GeomB g sR) (σ : Finset (P.cmp n sR hB).C) : ℝ := ∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h + lamLo * P.p.xh 0 ^ 2 / 600 * (P.Pw ^ 2 * (flF P n σ).card)

/-- **the integrand at one point**: where the removed labels lie in their ranges. -/
theorem one_pt [LamR] (hσ : (P.cmp n sR hB).Sep σ) {κ' Ck γ CX B0 : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hs : P.HsF.PosDef) (hx0 : 0 < P.p.xh 0) (he : 0 < P.p.eh 0) (hsq : Real.sqrt (P.p.eh 0) ≤ P.p.xh 0)
    (hPB : P.Pw ≤ Real.pi / P.p.eh 0) (hnum : 2 * K * P.pk 1 * P.p.eh 0 ≤ Real.pi * P.p.xh 0) (hCX : 0 ≤ CX) {lam : ℝ} (hl : 1 ≤ lam)
    (hpt : ∀ (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c), (∀ u, u ∉ lab ((P.cmp n sR hB).WW σ) ∨ u ∈ (P.cmp n sR hB).HH σ → x u = 0) → (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ c ∈ σ, (w c).2 ∈ P.rgR c.1) →
      ∏ c ∈ σ, (‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c))) ≤ CX * Real.exp (1 / 2 * ((fun u : ↥(Lw σ) => x u) ⬝ᵥ (Qw P.HsF (Lw σ) *ᵥ fun u : ↥(Lw σ) => x u)) - gainF P n σ x + B0) * kepF P n σ x w K)
    (q : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) (v : ∀ c : ↥σ, HV n c.1.1) (hq : ∀ c ∈ σ, ∀ u : {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)}, okR P u.1 (Yq q u.1)) :
    ENNReal.ofReal (PRF1P.pdens (lam • (P.HsF⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(Lw σ) ↥(Lw σ) ℝ)) (fun u => xq q u.1) * ∏ c ∈ σ, (‖E.Phi c (xq q) (wQ q v c)‖ * Real.exp (-E.gS c (xq q) (wQ q v c)))) ≤
      (reg76 (O3 σ) P.Pw (Real.pi / P.p.eh 0)).indicator (fun q => ENNReal.ofReal (CX * Real.exp (B0 - G00 P n sR hB σ)) * ENNReal.ofReal (coe3 P n sR hB σ lam q) * kE K q v) q := by
  have hl0 : 0 < lam := by linarith
  have hrg : ∀ c ∈ σ, (wQ q v c).2 ∈ P.rgR c.1 := fun c hc => by
    rw [wQ_in q v hc]
    exact fun u => hq c hc u
  by_cases h0 : ∃ c ∈ σ, E.Phi c (xq q) (wQ q v c) = 0
  · obtain ⟨c, hc, h1⟩ := h0
    rw [prod_eq_zero hc (by rw [h1, norm_zero, zero_mul]), mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  push Not at h0
  have hprod : 0 < ∏ c ∈ σ, (‖E.Phi c (xq q) (wQ q v c)‖ * Real.exp (-E.gS c (xq q) (wQ q v c))) := prod_pos fun c hc => mul_pos (norm_pos_iff.2 (h0 c hc)) (Real.exp_pos _)
  have h1 := hpt (xq q) (wQ q v) (fun u hu => xq_out q fun h => hu.elim (fun h' => h' (mem_sdiff.1 h).1) (mem_sdiff.1 h).2) h0 hrg
  have hkpos : 0 < kepF P n σ (xq q) (wQ q v) K := by
    by_contra h2
    have h3 : CX * Real.exp (1 / 2 * ((fun u : ↥(Lw σ) => xq q u) ⬝ᵥ (Qw P.HsF (Lw σ) *ᵥ fun u : ↥(Lw σ) => xq q u)) - gainF P n σ (xq q) + B0) * kepF P n σ (xq q) (wQ q v) K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h2)
    linarith
  -- the conditions of the unit lattice hold
  have hokz : P.OKz K (famS P n σ) (cfgF P n σ (xq q) (wQ q v)) := by
    by_contra h2
    refine hkpos.ne' ?_
    rw [kepF_eq]
    unfold kepG
    rw [if_neg fun h => h2 h.2, mul_zero, zero_mul]
  -- the labels lie in the region
  have hret : ∀ u, u ∈ Lw σ → u ∉ (P.cmp n sR hB).HH σ → |Yq q u| ≤ P.Pw := fun u hu hu' => by
    obtain ⟨c, hc, h2⟩ := (IsP.mem_WW _).1 ((IsP.mem_lab _ _).1 hu)
    have h3 := E.Phi_win c (xq q) (wQ q v c) (h0 c hc) u (mem_sdiff.2 ⟨(IsP.mem_lab _ _).2 h2, fun h => hu' ((IsP.mem_HH _).2 ⟨c, hc, (IsP.mem_lab _ _).1 h⟩)⟩)
    rw [hE.Pw_eq, xq_in q (mem_sdiff.2 ⟨hu, hu'⟩)] at h3
    exact h3
  have hreg : q ∈ reg76 (O3 σ) P.Pw (Real.pi / P.p.eh 0) := by
    refine ⟨fun a ha => ?_, fun a => ?_⟩
    · have h2 := hret _ (rr σ a).2 ((mem_O3 a).1 ha)
      rwa [Yq_rr] at h2
    · have h2 : Yq q a.1 = q (Sum.inr (Sum.inr a)) := Yq_rr q (Sum.inr (Sum.inr a))
      rw [← h2]
      by_cases hu : a.1 ∈ (P.cmp n sR hB).HH σ
      · obtain ⟨c, hc, h3⟩ := (IsP.mem_HH _).1 hu
        have h4 := hq c hc ⟨a.1, (IsP.mem_lab _ _).2 h3⟩
        have h5 : own a.1 ∉ dpS (famS P n σ) 0 := fun h => a.2.2.2 ⟨hu, h⟩
        have h6 : labF P n σ (xq q) (wQ q v) a.1 = Yq q a.1 := by
          refine (IsP.labF_in hσ _ _ hc ((IsP.mem_lab _ _).2 h3)).trans ?_
          rw [wQ_in q v hc]
        have h7 : ∀ u : A0Var M, u = a.1 → |Yq q u| ≤ Real.pi / P.p.eh 0 := by
          intro u hu'
          rw [← hu'] at h4 h5 h6 h3
          rcases u with y | b
          · have h8 := h4.1 y rfl
            have h9 : (y : Si (side M 0)) ∈ (famS P n σ).biUnion fun c => ovR 0 c := mem_biUnion.2 ⟨c.1, mem_image_of_mem _ hc, (FsP.mem_ovR0 c.1 y).2 h3⟩
            have h10 := hokz.1 y h9 h5
            unfold Par.cndX at h10
            rw [if_pos hsq] at h10
            have h11 : ‖(cfgF P n σ (xq q) (wQ q v)).1 y‖ = P.rho + Yq q (Sum.inl y) := by
              show ‖((P.rho + labF P n σ (xq q) (wQ q v) (Sum.inl y) : ℝ) : ℂ)‖ = _
              rw [h6, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
            have h12 : ‖(cfgF P n σ (xq q) (wQ q v)).1 y‖ - P.p.xh 0 / P.p.eh 0 = Yq q (Sum.inl y) := by rw [h11]; unfold RPar.rho; ring
            rw [h12] at h10
            rw [le_div_iff₀ he]
            have h13 : P.p.xh 0 * (|Yq q (Sum.inl y)| * P.p.eh 0) ≤ P.p.xh 0 * Real.pi := by
              calc P.p.xh 0 * (|Yq q (Sum.inl y)| * P.p.eh 0) = (P.p.xh 0 * |Yq q (Sum.inl y)|) * P.p.eh 0 := by ring
                _ ≤ 2 * K * P.pk 1 * P.p.eh 0 := mul_le_mul_of_nonneg_right h10 he.le
                _ ≤ Real.pi * P.p.xh 0 := hnum
                _ = _ := mul_comm _ _
            exact le_of_mul_le_mul_left h13 hx0
          · have h8 := h4.2 b rfl
            exact abs_le.2 ⟨h8.1.le, h8.2⟩
        exact h7 _ rfl
      · exact (hret _ a.2.1 hu).trans hPB
  rw [Set.indicator_of_mem hreg]
  have hok : ∀ a : V2 σ, okR P a.1 (q (Sum.inr (Sum.inl a))) := fun a => by
    obtain ⟨c, hc, h2⟩ := (IsP.mem_HH _).1 a.2.1
    have h3 := hq c hc ⟨a.1, (IsP.mem_lab _ _).2 h2⟩
    rwa [Yq_2] at h3
  have hdet : 0 < (Qw P.HsF (Lw σ)).det := (Qw_pos (W := Lw σ) hs).inv.det_pos
  have hc0 : 0 ≤ coe3 P n sR hB σ lam q := by unfold coe3; rw [det_Q3]; positivity
  unfold kE
  rw [if_pos hok, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hc0)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [pdens_eq hs hl0]
  have hgain : gainF P n σ (xq q) = G00 P n sR hB σ + lamLo * P.p.xh 0 ^ 2 / 600 * ∑ a : V1 σ, q (Sum.inl a) ^ 2 := by
    unfold gainF G00
    rw [sum_V1]
    ring
  set Qx := (fun u : ↥(Lw σ) => xq q u.1) ⬝ᵥ (Qw P.HsF (Lw σ) *ᵥ fun u : ↥(Lw σ) => xq q u.1) with hQx
  have hpd : 0 ≤ (2 * Real.pi * lam) ^ (-(Fintype.card ↥(Lw σ) : ℝ) / 2) * (Qw P.HsF (Lw σ)).det ^ ((1 : ℝ) / 2) * Real.exp (-(1 / (2 * lam)) * Qx) := by positivity
  refine (mul_le_mul_of_nonneg_left h1 hpd).trans (le_of_eq ?_)
  unfold coe3
  rw [card_V, det_Q3, quad_x, hgain, ← hQx]
  have h2 : Real.exp (-(1 / (2 * lam)) * Qx) * Real.exp (1 / 2 * Qx - (G00 P n sR hB σ + lamLo * P.p.xh 0 ^ 2 / 600 * ∑ a : V1 σ, q (Sum.inl a) ^ 2) + B0) =
      Real.exp (B0 - G00 P n sR hB σ) * Real.exp ((1 - 1 / lam) / 2 * Qx - lamLo * P.p.xh 0 ^ 2 / 300 / 2 * ∑ a : V1 σ, q (Sum.inl a) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc _ = CX * ((2 * Real.pi * lam) ^ (-(Fintype.card ↥(Lw σ) : ℝ) / 2) * (Qw P.HsF (Lw σ)).det ^ ((1 : ℝ) / 2)) * (Real.exp (-(1 / (2 * lam)) * Qx) * Real.exp (1 / 2 * Qx - (G00 P n sR hB σ + lamLo * P.p.xh 0 ^ 2 / 600 * ∑ a : V1 σ, q (Sum.inl a) ^ 2) + B0)) * kepF P n σ (xq q) (wQ q v) K := by ring
    _ = _ := by rw [h2]; ring

end Pt

end TcP

end

end PaperLean
