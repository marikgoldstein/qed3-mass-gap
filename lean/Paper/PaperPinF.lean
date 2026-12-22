import PaperPinE

/-!
# The pinned mass of a family (`ThmC0`), part F: numbers, the empty family
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace TcP

open NewLeanP5 ShipGas

section Num

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR} (σ : Finset (P.cmp n sR hB).C)

/-- every cube carries four labels. -/
theorem card_lab4 (T : Finset (Cube M)) : (lab T).card = 4 * T.card := by
  have h1 : (lab T).card = ∑ u : A0Var M, if own u ∈ T then 1 else 0 := by unfold lab; rw [card_filter]
  rw [h1, Fintype.sum_sum_type]
  have h2 : ∑ y : HiggsIF.Site (ZMod M), (if own (Sum.inl y : A0Var M) ∈ T then 1 else 0) = T.card := by
    show ∑ y : Cube M, (if y ∈ T then 1 else 0) = T.card
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  have h3 : ∑ b : HiggsIF.Bond (ZMod M), (if own (Sum.inr b : A0Var M) ∈ T then 1 else 0) = 3 * T.card := by
    show ∑ b : Cube M × Fin 3, (if b.1 ∈ T then 1 else 0) = 3 * T.card
    rw [Fintype.sum_prod_type]
    have e : ∀ x : Cube M, ∑ _μ : Fin 3, (if x ∈ T then 1 else 0) = if x ∈ T then 3 else 0 := fun x => by split_ifs <;> simp
    refine (sum_congr rfl fun x _ => e x).trans ?_
    rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, smul_eq_mul, mul_comm]
  rw [h2, h3]; ring

/-- the retained labels without energy are bonds that end at a removed site. -/
theorem ret_bond {u : A0Var M} (hu : u ∈ Lw σ) (h1 : u ∉ V1f P n σ) (h2 : u ∉ (P.cmp n sR hB).HH σ) : ∃ b, u = Sum.inr b ∧ (b.1 + ev M b.2 : Si M) ∈ RR (famS P n σ) 0 := by
  by_contra h
  push Not at h
  exact h1 ((mem_V1f σ u).2 ⟨hu, h2, fun b hb => h b hb⟩)

/-- the bonds that end in a set. -/
def Eb (T : Finset (Si M)) : Finset (A0Var M) := univ.filter fun u : A0Var M => ∃ b, u = Sum.inr b ∧ (b.1 + ev M b.2 : Si M) ∈ T
theorem mem_Eb (T : Finset (Si M)) (u : A0Var M) : u ∈ Eb T ↔ ∃ b, u = Sum.inr b ∧ (b.1 + ev M b.2 : Si M) ∈ T := ScP.mem_flt.trans (and_iff_right (mem_univ _))

theorem card_bond (T : Finset (Si M)) : (Eb T).card ≤ 3 * T.card := by
  have h1 : Eb T ⊆ (T ×ˢ (univ : Finset (Fin 3))).image fun p => (Sum.inr (p.1 - ev M p.2, p.2) : A0Var M) := by
    intro u hu
    obtain ⟨b, rfl, hb⟩ := (mem_Eb T u).1 hu
    refine mem_image.2 ⟨(b.1 + ev M b.2, b.2), mem_product.2 ⟨hb, mem_univ _⟩, ?_⟩
    have h2 : (b.1 + ev M b.2 : Si M) - ev M b.2 = b.1 := add_sub_cancel_right _ _
    show (Sum.inr ((b.1 + ev M b.2 : Si M) - ev M b.2, b.2) : A0Var M) = Sum.inr b
    rw [h2]
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]

theorem card_V2 : Fintype.card (V2 σ) ≤ ((P.cmp n sR hB).HH σ).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun a : V2 σ => (⟨a.1, a.2.1⟩ : ↥((P.cmp n sR hB).HH σ))) fun a b h => Subtype.ext (congrArg (fun t : ↥((P.cmp n sR hB).HH σ) => t.1) h)

/-- removed labels and bonds that end at a removed site. -/
def Ub : Finset (A0Var M) := (P.cmp n sR hB).HH σ ∪ Eb (RR (famS P n σ) 0 : Finset (Si (side M 0)))

theorem V3_Ub (a : V3 σ) : a.1 ∈ Ub σ := by
  by_cases h : a.1 ∈ (P.cmp n sR hB).HH σ
  · exact mem_union_left _ h
  · exact mem_union_right _ ((mem_Eb _ _).2 (ret_bond σ a.2.1 a.2.2.1 h))

theorem card_Ub : (Ub σ).card ≤ ((P.cmp n sR hB).HH σ).card + 3 * (RR (famS P n σ) 0).card := by
  unfold Ub
  refine (card_union_le _ _).trans ?_
  exact Nat.add_le_add_left (card_bond (M := M) (RR (famS P n σ) 0)) _

def V3i (a : V3 σ) : ↥(Ub σ) := ⟨a.1, V3_Ub σ a⟩
theorem V3i_inj : Function.Injective (V3i σ) := fun a b h => Subtype.ext (congrArg (fun t : ↥(Ub σ) => t.1) h)

theorem card_V3 : Fintype.card (V3 σ) ≤ ((P.cmp n sR hB).HH σ).card + 3 * (RR (famS P n σ) 0).card := by
  have h1 : Fintype.card (V3 σ) ≤ Fintype.card ↥(Ub σ) := Fintype.card_le_of_injective (V3i σ) (V3i_inj σ)
  have h2 : Fintype.card ↥(Ub σ) = (Ub σ).card := Fintype.card_coe (Ub σ)
  rw [h2] at h1
  exact h1.trans (card_Ub σ)

theorem card_O23 : (O23 (O3 σ)).card ≤ 3 * (RR (famS P n σ) 0).card := by
  refine le_trans ?_ (card_bond (RR (famS P n σ) 0))
  refine card_le_card_of_injOn (fun a => (rr σ a).1) (fun a ha => ?_) fun a _ b _ h => (rr σ).injective (Subtype.ext h)
  have h1 := mem_filter.1 (mem_coe.1 ha)
  have h2 := (mem_O3 a).1 h1.1
  rcases a with a | a | a
  · exact absurd h1.2 (by simp)
  · exact absurd a.2.1 h2
  · exact mem_coe.2 ((mem_Eb _ _).2 (ret_bond σ a.2.1 a.2.2.1 h2))

/-- the form in the three parts keeps symmetry, floor and ceiling. -/
theorem Q3_ok [LamR] (hs : P.HsF.PosDef) (hsy : P.HsF.IsSymm) {c C : ℝ} (hc : 0 < c) (hf : ∀ y : A0Var M → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.HsF *ᵥ y)) (hC : ∀ y : A0Var M → ℝ, y ⬝ᵥ (P.HsF *ᵥ y) ≤ C * (y ⬝ᵥ y)) :
    (Q3 P n sR hB σ).IsSymm ∧ (∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q3 P n sR hB σ *ᵥ y)) ∧ ∀ y, y ⬝ᵥ (Q3 P n sR hB σ *ᵥ y) ≤ C * (y ⬝ᵥ y) := by
  have h0 : ∀ (y : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) a, y ((rr σ).symm (rr σ a)) = y a := fun y a => congrArg y ((rr σ).symm_apply_apply a)
  have h1 : ∀ y : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ, y ⬝ᵥ (Q3 P n sR hB σ *ᵥ y) = (fun u => y ((rr σ).symm u)) ⬝ᵥ (Qw P.HsF (Lw σ) *ᵥ fun u => y ((rr σ).symm u)) := by
    intro y
    show ∑ a, y a * ∑ b, Qw P.HsF (Lw σ) (rr σ a) (rr σ b) * y b = ∑ u, y ((rr σ).symm u) * ∑ v, Qw P.HsF (Lw σ) u v * y ((rr σ).symm v)
    rw [← (rr σ).sum_comp (fun u => y ((rr σ).symm u) * ∑ v, Qw P.HsF (Lw σ) u v * y ((rr σ).symm v))]
    refine sum_congr rfl fun a _ => congrArg₂ (· * ·) (h0 y a).symm ?_
    rw [← (rr σ).sum_comp (fun v => Qw P.HsF (Lw σ) (rr σ a) v * y ((rr σ).symm v))]
    exact sum_congr rfl fun b _ => congrArg _ (h0 y b).symm
  have h2 : ∀ y : V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ, y ⬝ᵥ y = (fun u => y ((rr σ).symm u)) ⬝ᵥ fun u => y ((rr σ).symm u) := by
    intro y
    show ∑ a, y a * y a = ∑ u, y ((rr σ).symm u) * y ((rr σ).symm u)
    rw [← (rr σ).sum_comp (fun u => y ((rr σ).symm u) * y ((rr σ).symm u))]
    exact sum_congr rfl fun a _ => congrArg₂ (· * ·) (h0 y a).symm (h0 y a).symm
  refine ⟨?_, fun y => ?_, fun y => ?_⟩
  · have h3 := Qw_symm (W := Lw σ) hsy
    ext i j
    exact congrFun (congrFun h3 (rr σ i)) (rr σ j)
  · rw [h1, h2]
    exact Sec8.marg_floor hs hc hf (Lw σ) _
  · rw [h1, h2]
    exact Qw_ceil hs hsy hC _

/-- the numbers of the labels against the costs. -/
theorem N_le (hL : 1 ≤ P.LL 0) (hL' : ∀ h, h ≤ g.N → 0 ≤ P.LL h) (he : P.p.eh 0 = Real.exp (-P.LL 0)) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) :
    (Fintype.card (V1 σ ⊕ V2 σ ⊕ V3 σ) : ℝ) + P.LL 0 * Fintype.card (V2 σ) + Fintype.card (V3 σ) * Real.log (Real.pi / P.p.eh 0) + τ * P.Pw ^ 2 * (O23 (O3 σ)).card ≤ 12 * costF P n σ := by
  have h1 : (Fintype.card (V1 σ ⊕ V2 σ ⊕ V3 σ) : ℝ) = 4 * ((P.cmp n sR hB).WW σ).card := by
    rw [card_V, Fintype.card_coe, card_lab4]; push_cast; ring
  have h2 : (Fintype.card (V2 σ) : ℝ) ≤ ((P.cmp n sR hB).HH σ).card := by exact_mod_cast card_V2 σ
  have h3 : (Fintype.card (V3 σ) : ℝ) ≤ ((P.cmp n sR hB).HH σ).card + 3 * (RR (famS P n σ) 0).card := by exact_mod_cast card_V3 σ
  have h4 : ((O23 (O3 σ)).card : ℝ) ≤ 3 * (RR (famS P n σ) 0).card := by exact_mod_cast card_O23 σ
  have h5 : Real.log (Real.pi / P.p.eh 0) ≤ 3 * P.LL 0 := by
    rw [he, Real.log_div Real.pi_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h6 : Real.log Real.pi ≤ 2 := by
      have h7 := Real.log_le_sub_one_of_pos Real.pi_pos
      have h8 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
      have h9 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    linarith
  have h5' : 0 ≤ Real.log (Real.pi / P.p.eh 0) := Real.log_nonneg (by rw [he, le_div_iff₀ (Real.exp_pos _), one_mul]; exact (Real.exp_le_one_iff.2 (by linarith)).trans (by linarith [Real.pi_gt_three]))
  have hPw : P.LL 0 ≤ P.Pw ^ 2 := by
    unfold RPar.Pw
    rw [← pow_mul]
    exact le_self_pow₀ hL (by norm_num)
  have hP0 : 0 ≤ P.Pw ^ 2 := sq_nonneg _
  have w0 : (0 : ℝ) ≤ ((P.cmp n sR hB).WW σ).card := Nat.cast_nonneg _
  have w1 : (0 : ℝ) ≤ ((P.cmp n sR hB).HH σ).card := Nat.cast_nonneg _
  have w2 : (0 : ℝ) ≤ (RR (famS P n σ) 0).card := Nat.cast_nonneg _
  have w3 : (0 : ℝ) ≤ Fintype.card (V3 σ) := Nat.cast_nonneg _
  have hc : ((P.cmp n sR hB).WW σ).card + P.LL 0 * ((P.cmp n sR hB).HH σ).card + P.Pw ^ 2 * (RR (famS P n σ) 0).card ≤ costF P n σ := by
    unfold costF
    have : 0 ≤ ∑ h ∈ range g.N, P.LL (h + 1) * (((HO (famS P n σ) h).card : ℝ) + (RR (famS P n σ) (h + 1)).card) := sum_nonneg fun h hh => mul_nonneg (hL' _ (mem_range.1 hh)) (by positivity)
    linarith
  have t1 : P.LL 0 * (Fintype.card (V2 σ) : ℝ) ≤ P.LL 0 * ((P.cmp n sR hB).HH σ).card := mul_le_mul_of_nonneg_left h2 (by linarith)
  have t2 : (Fintype.card (V3 σ) : ℝ) * Real.log (Real.pi / P.p.eh 0) ≤ (((P.cmp n sR hB).HH σ).card + 3 * (RR (famS P n σ) 0).card) * (3 * P.LL 0) := mul_le_mul h3 h5 h5' (by positivity)
  have t3 : τ * P.Pw ^ 2 * ((O23 (O3 σ)).card : ℝ) ≤ P.Pw ^ 2 * (3 * (RR (famS P n σ) 0).card) := by
    calc τ * P.Pw ^ 2 * ((O23 (O3 σ)).card : ℝ) ≤ 1 * P.Pw ^ 2 * (3 * (RR (famS P n σ) 0).card) := mul_le_mul (mul_le_mul_of_nonneg_right hτ hP0) h4 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have t4 : P.LL 0 * ((RR (famS P n σ) 0).card : ℝ) ≤ P.Pw ^ 2 * (RR (famS P n σ) 0).card := mul_le_mul_of_nonneg_right hPw w2
  have t5 : 0 ≤ P.LL 0 * (((P.cmp n sR hB).HH σ).card : ℝ) := mul_nonneg (by linarith) w1
  rw [h1]
  nlinarith

end Num

end TcP

end

end PaperLean
