import PaperNTs

/-!
# A2 and A3 of `PaperNTs`: `UnitBulk`, `AbstOK`, `BoundsMono`

`unitBulk` : Section 10 (`goodOfBounds`) makes the pieces a good gas of the class `(μ/Λ, Λ Kd, ν, κ₀, η)`; Theorem B and `ZB_rescale` give the sum of the
integrals as `Z0` times its partition function; then `GasBulk`.
`abstOK` : `fc` of the new exponent is `exp (lam |W c|) fc`; the factor goes into the price `pc`, and `|W c| ≤ |S c|`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NTUnit

variable {R : ℕ} [NeZero R] {K : Comps R}

theorem abst_norm (E : Expo K) (lam : ℝ) (c : K.C) (x : A0Var R → ℝ) (w : K.Om c) :
    ‖(E.abst lam).Phi c x w‖ = ‖E.Phi c x w‖ * Real.exp (lam * ((K.W c).card : ℝ)) := by
  show ‖((‖E.Phi c x w‖ * Real.exp (lam * ((K.W c).card : ℝ)) : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]

theorem abst_ne {E : Expo K} {lam : ℝ} {c : K.C} {x : A0Var R → ℝ} {w : K.Om c} (h : (E.abst lam).Phi c x w ≠ 0) : E.Phi c x w ≠ 0 := fun h0 => by
  refine h (norm_eq_zero.1 ?_)
  rw [abst_norm, h0, norm_zero, zero_mul]

theorem abst_fc (E : Expo K) (lam : ℝ) (c : K.C) (x : A0Var R → ℝ) : (E.abst lam).fc c x = Real.exp (lam * ((K.W c).card : ℝ)) * E.fc c x := by
  unfold Expo.fc
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show ‖(E.abst lam).Phi c x w‖ * Real.exp (-E.gS c x w) = _
  rw [abst_norm]
  ring

theorem abst_conv {E : Expo K} (lam : ℝ) (h : E.Conv) : (E.abst lam).Conv where
  comp c := by
    obtain ⟨m, hm, hb⟩ := h.comp c
    refine ⟨fun w => Real.exp (lam * ((K.W c).card : ℝ)) * m w, hm.const_mul _, fun x w => ?_⟩
    rw [abst_norm]
    show ‖E.Phi c x w‖ * Real.exp (lam * ((K.W c).card : ℝ)) * Real.exp (-E.gS c x w) ≤ _
    calc ‖E.Phi c x w‖ * Real.exp (lam * ((K.W c).card : ℝ)) * Real.exp (-E.gS c x w) = Real.exp (lam * ((K.W c).card : ℝ)) * (‖E.Phi c x w‖ * Real.exp (-E.gS c x w)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb x w) (Real.exp_pos _).le
  res := h.res
  tie σ q A hσ hT := by
    obtain ⟨B, hB⟩ := h.tie σ q A hσ hT
    exact ⟨B, fun x w h1 h2 => hB x w (fun c hc => abst_ne (h1 c hc)) h2⟩

theorem pinMass_const (Q : Matrix (A0Var R) (A0Var R) ℝ) (W H : Finset (A0Var R)) (lam a : ℝ) (f : (A0Var R → ℝ) → ℝ) :
    pinMass Q W H lam (fun x => a * f x) = a * pinMass Q W H lam f := by
  unfold pinMass PRF1P.pexp
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

theorem abst_bounds {E : Expo K} {lam μ Λ Kd ν κ' Cq κ₀ η τ : ℝ} {cm : Fin 2 → ℝ} (h0 : 0 ≤ lam) (hη : 0 < η) (hl : lam ≤ κ₀ / 2) (h : E.Bounds μ Λ Kd ν κ' Cq κ₀ η τ cm) :
    (E.abst lam).Bounds μ Λ Kd ν κ' Cq (κ₀ / 2) η τ cm where
  symm := h.symm
  floor := h.floor
  ceil := h.ceil
  decay := h.decay
  P_large := h.P_large
  sep_far := h.sep_far
  small := by
    obtain ⟨θ, a1, a2, a3, a4⟩ := h.small
    exact ⟨θ, a1, a2, a3, fun σ q A hσ hT x w h1 h2 => a4 σ q A hσ hT x w (fun c hc => abst_ne (h1 c hc)) h2⟩
  cm_nonneg := h.cm_nonneg
  comps := by
    obtain ⟨pc, len, b1, b2, b3, b4⟩ := h.comps
    refine ⟨fun c => Real.exp (lam * ((K.W c).card : ℝ)) * pc c, len, fun c => mul_nonneg (Real.exp_pos _).le (b1 c), fun σ hσ l hl1 hl2 => ?_, b3, fun z => ?_⟩
    · have e1 : (fun x => ∏ c ∈ σ, (E.abst lam).fc c x) = fun x => (∏ c ∈ σ, Real.exp (lam * ((K.W c).card : ℝ))) * ∏ c ∈ σ, E.fc c x := funext fun x => by
        rw [← prod_mul_distrib]; exact prod_congr rfl fun c _ => abst_fc E lam c x
      have e2 : ∏ c ∈ σ, ((∏ i ∈ K.mark c, cm i) * (Real.exp (lam * ((K.W c).card : ℝ)) * pc c)) = (∏ c ∈ σ, Real.exp (lam * ((K.W c).card : ℝ))) * ∏ c ∈ σ, ((∏ i ∈ K.mark c, cm i) * pc c) := by
        rw [← prod_mul_distrib]; exact prod_congr rfl fun c _ => by ring
      rw [e1, e2, pinMass_const]
      exact mul_le_mul_of_nonneg_left (b2 σ hσ l hl1 hl2) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
    · refine le_trans (Finset.sum_le_sum fun c _ => ?_) (b4 z)
      have hW : ((K.W c).card : ℝ) ≤ ((K.S c).card : ℝ) := by exact_mod_cast card_le_card (K.W_sub c)
      have hL : (0 : ℝ) ≤ (len c : ℝ) := Nat.cast_nonneg _
      have hW0 : (0 : ℝ) ≤ ((K.W c).card : ℝ) := Nat.cast_nonneg _
      have e3 : Real.exp (lam * ((K.W c).card : ℝ)) * Real.exp (κ₀ / 2 * (((K.S c).card : ℝ) + (len c : ℝ))) ≤ Real.exp (κ₀ * (((K.S c).card : ℝ) + (len c : ℝ))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hk : 0 ≤ κ₀ / 2 := h0.trans hl
        have c1 : lam * ((K.W c).card : ℝ) ≤ κ₀ / 2 * ((K.S c).card : ℝ) := mul_le_mul hl hW hW0 hk
        have c2 : 0 ≤ κ₀ / 2 * (len c : ℝ) := mul_nonneg hk hL
        linarith
      have e4 : 0 ≤ pc c * (1 + 2 * η) ^ (2 * (K.W c).card) := mul_nonneg (b1 c) (by positivity)
      calc Real.exp (lam * ((K.W c).card : ℝ)) * pc c * (1 + 2 * η) ^ (2 * (K.W c).card) * Real.exp (κ₀ / 2 * (((K.S c).card : ℝ) + (len c : ℝ)))
          = pc c * (1 + 2 * η) ^ (2 * (K.W c).card) * (Real.exp (lam * ((K.W c).card : ℝ)) * Real.exp (κ₀ / 2 * (((K.S c).card : ℝ) + (len c : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e3 e4

end NTUnit

/-- **A2.** -/
theorem unitBulk (h : GasBulk) : UnitBulk := by
  intro μ Λ Kd ν κ' Cq κ₀ η hc
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hc.Λ_one
  obtain ⟨D, ε, hε, hD⟩ := h (μ := μ / Λ) (K := Λ * Kd) (ν := ν) (κ₀ := κ₀) (η := η) (div_pos hc.μ_pos hΛ0) hc.ν_pos hc.κ₀_pos hc.η_pos
  obtain ⟨τ, hτ, hG⟩ := goodOfBounds (Kd := Kd) hc.μ_pos hc.μ_le hc.Λ_one hc.ν_pos hc.κ'_pos hc.Cq_one hc.κ₀_pos hc.κ₀_le hc.η_pos hc.η_le hε D
  refine ⟨τ, hτ, fun R _ K E cm hC hB => ?_⟩
  obtain ⟨a, len, hGood⟩ := hG R K E cm hC hB
  have hpd : E.Hs.PosDef := posDef_of_floor hc.μ_pos hB.symm hB.floor
  have hZ : 0 < E.Z0 := mul_pos (Real.exp_pos _) (gauss_pos hpd)
  have h1 := hD R (Piece K) _ _ _ _ cm a len hGood
  rw [ZB_rescale E hΛ0 hpd] at h1
  have h2 : ‖∑ σ ∈ K.fam ∅, E.intStr σ‖ = E.Z0 * ‖ZB D E.Hs (psupp K) (prem K) E.phi ∅‖ := by
    rw [theoremB R K E hC hpd D ∅, norm_mul, Complex.norm_real]
    congr 1
    exact Real.norm_of_nonneg hZ.le
  rw [h2]
  refine ⟨hZ, ?_, ?_⟩
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1.1 hZ.le
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1.2 hZ.le

/-- **A3, first part.** -/
theorem abstOK : AbstOK := fun _ _ _ _ lam h0 hc =>
  ⟨NTUnit.abst_conv lam hc, fun _ _ _ _ _ _ _ _ _ _ hη hl hB => NTUnit.abst_bounds h0 hη hl hB⟩

/-- **A3, second part.** -/
theorem boundsMono : BoundsMono := fun _ _ _ _ _ _ _ _ _ _ _ _ τ τ' _ hτ hle h =>
  have hle' : 1 / τ' ≤ 1 / τ := one_div_le_one_div_of_le hτ hle
  { symm := h.symm
    floor := h.floor
    ceil := h.ceil
    decay := h.decay
    P_large := hle'.trans h.P_large
    sep_far := fun c c' hs z hz y hy => hle'.trans (h.sep_far c c' hs z hz y hy)
    small := by
      obtain ⟨θ, a1, a2, a3⟩ := h.small
      exact ⟨θ, a1, a2.trans hle, a3⟩
    cm_nonneg := h.cm_nonneg
    comps := by
      obtain ⟨pc, len, b1, b2, b3, b4⟩ := h.comps
      exact ⟨pc, len, b1, b2, b3, fun z => (b4 z).trans hle⟩ }

end

end PaperLean

#print axioms PaperLean.unitBulk
#print axioms PaperLean.abstOK
#print axioms PaperLean.boundsMono
