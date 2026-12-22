import PaperKepH
import PaperPriD
import PaperTopSumProof

/-!
# The integral of what is kept (`KepInt`), part I: the constants, the theorem
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

open NewLeanP5 ShipGas

attribute [local implicit_reducible] side

/-! ## numbers -/

def Gk (K : ℝ) : ℝ := (1 + K ^ 4) * 40320
def Lk [LamR] (K : ℝ) : ℝ := 6 * Gk K ^ 2 + 4 + (Cq K + 2) + 9 * Real.log Ci + 30

theorem Gk_one {K : ℝ} : 1 ≤ Gk K := by unfold Gk; have : 0 ≤ K ^ 4 := by positivity
                                        nlinarith
theorem Cq_nn [LamR] (K : ℝ) : 0 ≤ Cq K := by unfold Cq; have := Real.pi_pos; positivity
theorem lCi : 0 ≤ Real.log Ci := Real.log_nonneg Ci_one

section Num

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

theorem eh_LL {i : ℕ} (he : 0 < P.p.eh i) : P.p.eh i = Real.exp (-P.LL i) := by unfold RPar.LL; rw [neg_neg, Real.exp_log he]

theorem cs_le [LamR] {K : ℝ} (n : ℕ) (hN : g.N = n + 1) (he : ∀ i, 0 < P.p.eh i) (hL : ∀ i, i ≤ g.N → 1 ≤ P.LL i) (e0 : P.p.e₀ = P.p.eh (n + 1)) {h : ℕ} (hh : h < n + 1) :
    cs n (Bd P K) K P.p.e₀ h ≤ ENNReal.ofReal (Real.exp ((6 * Gk K ^ 2 + 4 + (Cq K + 2)) * P.LL (h + 1))) := by
  have hG := Gk_one (K := K)
  have hC := Cq_nn K
  have hL1 := hL (h + 1) (by omega)
  unfold cs
  split_ifs with hn
  · refine ENNReal.ofReal_le_ofReal ?_
    set L := P.LL (h + 1) with hLd
    have h1 : L ^ 8 ≤ 40320 * Real.exp L := by
      have := Real.pow_div_factorial_le_exp L (by linarith) 8
      have h2 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
      rw [h2, div_le_iff₀ (by norm_num)] at this
      linarith
    have h2 : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
    have h3 : 1 + K ^ 4 * L ^ 8 ≤ Gk K * Real.exp L := by
      unfold Gk
      have : 0 ≤ K ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 this]
    have h4 : Bd P K (h + 1) ≤ Gk K * Real.exp (2 * L) := by
      unfold Bd RPar.pk
      rw [eh_LL (he _), ← hLd, div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
      have e1 : 2 * L + -L = L := by ring
      rw [e1]; exact h3
    have h5 : 0 ≤ Bd P K (h + 1) := Bd_nn K _ (he _)
    have h6 : Bd P K (h + 1) ^ 2 ≤ Gk K ^ 2 * Real.exp (4 * L) := by
      calc Bd P K (h + 1) ^ 2 ≤ (Gk K * Real.exp (2 * L)) ^ 2 := pow_le_pow_left₀ h5 h4 2
        _ = Gk K ^ 2 * Real.exp (4 * L) := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h7 : 1 ≤ Real.exp (4 * L) := Real.one_le_exp (by linarith)
    have hπ : Real.pi ≤ 4 := Real.pi_le_four
    have h8 : 2 + Real.pi * Bd P K (h + 1) ^ 2 ≤ 6 * Gk K ^ 2 * Real.exp (4 * L) := by
      have a1 : Real.pi * Bd P K (h + 1) ^ 2 ≤ 4 * (Gk K ^ 2 * Real.exp (4 * L)) := mul_le_mul hπ h6 (sq_nonneg _) (by norm_num)
      have a2 : 1 ≤ Gk K ^ 2 := one_le_pow₀ hG
      nlinarith [mul_le_mul a2 h7 zero_le_one (by linarith)]
    refine h8.trans ?_
    have h9 : 6 * Gk K ^ 2 ≤ Real.exp (6 * Gk K ^ 2 * L) := by
      have a1 := Real.add_one_le_exp (6 * Gk K ^ 2 * L)
      have a2 : 6 * Gk K ^ 2 * 1 ≤ 6 * Gk K ^ 2 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
      linarith
    calc 6 * Gk K ^ 2 * Real.exp (4 * L) ≤ Real.exp (6 * Gk K ^ 2 * L) * Real.exp (4 * L) := mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le
      _ = Real.exp ((6 * Gk K ^ 2 + 4) * L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · refine ENNReal.ofReal_le_ofReal ?_
    have hh' : h = n := by omega
    subst hh'
    set L := P.LL (h + 1) with hLd
    rw [e0, eh_LL (he _), ← hLd, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    have h9 : Cq K ≤ Real.exp (Cq K * L) := by
      have a1 := Real.add_one_le_exp (Cq K * L)
      have a2 : Cq K * 1 ≤ Cq K * L := mul_le_mul_of_nonneg_left hL1 hC
      linarith
    calc Cq K * Real.exp (-(((2 : ℕ) : ℝ) * -L)) ≤ Real.exp (Cq K * L) * Real.exp (-(((2 : ℕ) : ℝ) * -L)) := mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le
      _ = Real.exp ((Cq K + 2) * L) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))

/-- the cost of a component. -/
def kst (P : RPar g) (n : ℕ) (c : Str g.p) : ℝ := ∑ h ∈ range (n + 1), P.LL (h + 1) * ((HO (g := g) {c} h).card : ℝ) + ((c.WW g).card : ℝ) + P.LL 0 * (4 * ((c.RN g.N g.bx g.ρf).card : ℝ))

/-- a product of equal factors. -/
theorem pr_le {ι : Type} (T : Finset ι) {C : ℝ≥0∞} {t : ℝ} (h : C ≤ ENNReal.ofReal (Real.exp t)) : ∏ _i ∈ T, C ≤ ENNReal.ofReal (Real.exp (t * T.card)) := by
  rw [prod_const]
  refine (pow_le_pow_left' h _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]

theorem card_pfc {n : ℕ} (hh : n < g.N) (c : Str g.p) : (Pfc n c).card ≤ 9 * (HO (g := g) {c} n).card := by
  have h1 : Pfc n c ⊆ ((HO (g := g) {c} n) ×ˢ (univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2})) := fun q hq => mem_product.2 ⟨TsP.pfc_held hh c hq (by show q.1 ∈ ({q.1, _, _, _} : Finset _); exact mem_insert_self _ _), mem_univ _⟩
  refine (card_le_card h1).trans ?_
  rw [card_product, mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  rw [card_univ]
  exact (Fintype.card_subtype_le _).trans (by simp)

theorem Kc_le [LamR] {K : ℝ} (n : ℕ) (hN : g.N = n + 1) (he : ∀ i, 0 < P.p.eh i) (hL : ∀ i, i ≤ g.N → 1 ≤ P.LL i) (e0 : P.p.e₀ = P.p.eh (n + 1)) (hρ : 1 ≤ P.rho) (D0 : Finset (Si M)) (c : Str g.p) :
    Kc P n K D0 c ≤ ENNReal.ofReal (Real.exp (Lk K * kst P n c)) := by
  have hG := Gk_one (K := K)
  have hC := Cq_nn K
  have hl := lCi
  have hL0 := hL 0 (Nat.zero_le _)
  have hLn := hL (n + 1) (by omega)
  set Λ₁ := 6 * Gk K ^ 2 + 4 + (Cq K + 2) with hΛ
  have hΛ0 : 0 ≤ Λ₁ := by positivity
  set s1 : ℝ := ∑ h ∈ range (n + 1), P.LL (h + 1) * ((HO (g := g) {c} h).card : ℝ) with hs1
  set r : ℝ := ((c.RN g.N g.bx g.ρf).card : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  -- heights
  have t1 : ∏ h : Fin (n + 1), ∏ _x : {x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h}, cs n (Bd P K) K P.p.e₀ h ≤ ENNReal.ofReal (Real.exp (Λ₁ * s1)) := by
    have a1 : ∀ h : Fin (n + 1), ∏ _x : {x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h}, cs n (Bd P K) K P.p.e₀ h ≤ ENNReal.ofReal (Real.exp (Λ₁ * (P.LL (h + 1) * ((HO (g := g) {c} h).card : ℝ)))) := fun h => by
      refine (pr_le univ (cs_le n hN he hL e0 h.2)).trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_coe, mul_assoc]
    refine (prod_le_prod' fun h _ => a1 h).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_prod_of_nonneg fun h _ => (Real.exp_pos _).le, ← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun h => Λ₁ * (P.LL (h + 1) * ((HO (g := g) {c} h).card : ℝ))) (n + 1), ← mul_sum]
  have t2 : ∏ _y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => y ∈ D0), ENNReal.ofReal (1 / (Real.pi * P.rho)) ≤ 1 := by
    refine prod_le_one' fun y _ => ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one (by have := Real.pi_pos; positivity)]
    nlinarith [Real.pi_gt_three]
  have t3 : ENNReal.ofReal (2 ^ (c.RN g.N g.bx g.ρf).card) ≤ ENNReal.ofReal (Real.exp r) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (2 : ℝ) ^ (c.RN g.N g.bx g.ρf).card ≤ Real.exp 1 ^ (c.RN g.N g.bx g.ρf).card := pow_le_pow_left₀ (by norm_num) a1 _
      _ = Real.exp r := by rw [← Real.exp_nat_mul, mul_one]
  have t4 : ∏ _b ∈ univ.filter (fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf ∧ b.1 ∈ D0), ENNReal.ofReal (2 * Real.pi / P.p.eh 0) ≤ ENNReal.ofReal (Real.exp (9 * P.LL 0 * r)) := by
    have a1 : ENNReal.ofReal (2 * Real.pi / P.p.eh 0) ≤ ENNReal.ofReal (Real.exp (3 * P.LL 0)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [eh_LL (he 0), div_eq_mul_inv, ← Real.exp_neg, neg_neg]
      have b1 : 2 * Real.pi ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2]
      calc 2 * Real.pi * Real.exp (P.LL 0) ≤ Real.exp 2 * Real.exp (P.LL 0) := mul_le_mul_of_nonneg_right b1 (Real.exp_pos _).le
        _ = Real.exp (2 + P.LL 0) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    refine (pr_le _ a1).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have b2 : (univ.filter fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf ∧ b.1 ∈ D0).card ≤ 3 * (c.RN g.N g.bx g.ρf).card := by
      have b3 : (univ.filter fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf ∧ b.1 ∈ D0) ⊆ (c.RN g.N g.bx g.ρf) ×ˢ (univ : Finset (Fin 3)) := fun b hb => mem_product.2 ⟨(mem_filter.1 hb).2.1, mem_univ _⟩
      refine (card_le_card b3).trans (le_of_eq ?_)
      rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    have b4 : ((univ.filter fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf ∧ b.1 ∈ D0).card : ℝ) ≤ 3 * r := by rw [hr]; exact_mod_cast b2
    calc 3 * P.LL 0 * ((univ.filter fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf ∧ b.1 ∈ D0).card : ℝ) ≤ 3 * P.LL 0 * (3 * r) := mul_le_mul_of_nonneg_left b4 (by linarith)
      _ = _ := by ring
  have t5 : ENNReal.ofReal Ci ^ (Pfc n c).card ≤ ENNReal.ofReal (Real.exp (9 * Real.log Ci * s1)) := by
    rw [← ENNReal.ofReal_pow (by linarith [Ci_one])]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : ∀ k : ℕ, Ci ^ k = Real.exp (Real.log Ci * k) := fun k => by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith [Ci_one])]
    rw [a1]
    refine Real.exp_le_exp.2 ?_
    have a2 : ((Pfc n c).card : ℝ) ≤ 9 * ((HO (g := g) {c} n).card : ℝ) := by exact_mod_cast card_pfc (by omega) c
    have a3 : ((HO (g := g) {c} n).card : ℝ) ≤ s1 := by
      have b1 : P.LL (n + 1) * ((HO (g := g) {c} n).card : ℝ) ≤ s1 := single_le_sum (f := fun h => P.LL (h + 1) * ((HO (g := g) {c} h).card : ℝ)) (fun h hh => mul_nonneg (by have := hL (h + 1) (by have := mem_range.1 hh; omega); linarith) (Nat.cast_nonneg _)) (mem_range.2 (Nat.lt_succ_self n))
      have b2 : (0 : ℝ) ≤ ((HO (g := g) {c} n).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc Real.log Ci * (Pfc n c).card ≤ Real.log Ci * (9 * s1) := mul_le_mul_of_nonneg_left (by linarith) hl
      _ = _ := by ring
  have hWR : r ≤ ((c.WW g).card : ℝ) := by rw [hr]; exact_mod_cast card_le_card (SbP.RN_WW c)
  have hs0 : 0 ≤ s1 := sum_nonneg fun h hh => mul_nonneg (by have := hL (h + 1) (by have := mem_range.1 hh; omega); linarith) (Nat.cast_nonneg _)
  unfold Kc
  calc _ ≤ (ENNReal.ofReal (Real.exp (Λ₁ * s1)) * 1) * (ENNReal.ofReal (Real.exp r) * ENNReal.ofReal (Real.exp (9 * P.LL 0 * r))) * ENNReal.ofReal (Real.exp (9 * Real.log Ci * s1)) := mul_le_mul' (mul_le_mul' (mul_le_mul' t1 t2) (mul_le_mul' t3 t4)) t5
    _ = ENNReal.ofReal (Real.exp (Λ₁ * s1 + (r + 9 * P.LL 0 * r) + 9 * Real.log Ci * s1)) := by
        rw [mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have e1 : Lk K = Λ₁ + 9 * Real.log Ci + 30 := rfl
        unfold kst
        rw [e1, ← hs1, ← hr]
        have q1 : 0 ≤ P.LL 0 * r := mul_nonneg (by linarith) hr0
        have q2 : 0 ≤ (Λ₁ + 9 * Real.log Ci) * (((c.WW g).card : ℝ) + P.LL 0 * (4 * r)) := mul_nonneg (by positivity) (by linarith)
        nlinarith

/-- the costs of the components add up to at most the cost of the family. -/
theorem kst_sum {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} (hN : g.N = n + 1) (hσ : (P.cmp n sR hB).Sep σ) (hL : ∀ i, i ≤ g.N → 1 ≤ P.LL i) : ∑ c : ↥σ, kst P n c.1.1 ≤ costF P n σ := by
  have h1 : ∑ c : ↥σ, kst P n c.1.1 = ∑ h ∈ range (n + 1), P.LL (h + 1) * ∑ c ∈ σ, ((HO (g := g) {c.1} h).card : ℝ) + ∑ c ∈ σ, ((c.1.WW g).card : ℝ) + P.LL 0 * ∑ c ∈ σ, (4 * ((c.1.RN g.N g.bx g.ρf).card : ℝ)) := by
    rw [sum_coe_sort σ fun c => kst P n c.1]
    unfold kst
    rw [sum_add_distrib, sum_add_distrib, sum_comm, mul_sum]
    congr 2
    exact sum_congr rfl fun h _ => (mul_sum _ _ _).symm
  have h2 : ∀ h ∈ range (n + 1), P.LL (h + 1) * ∑ c ∈ σ, ((HO (g := g) {c.1} h).card : ℝ) = P.LL (h + 1) * ((HO (famS P n σ) h).card : ℝ) := fun h hh => by
    have hh := mem_range.1 hh
    congr 1
    rw [IsP.HO_S hσ (by omega), card_biUnion fun c hc c' hc' hn => disjoint_left.2 fun y hy hy' => IsP.HO_dis hσ (by omega) hc hc' hn hy hy']
    push_cast; rfl
  have h3 : ∑ c ∈ σ, ((c.1.WW g).card : ℝ) = (((P.cmp n sR hB).WW σ).card : ℝ) := by
    have e : (P.cmp n sR hB).WW σ = σ.biUnion fun c => c.1.WW g := rfl
    rw [e, card_biUnion fun c hc c' hc' hn => disjoint_left.2 fun y hy hy' => hn (IsP.W_one hσ hc hc' hy hy')]
    push_cast; rfl
  have h4 : ∑ c ∈ σ, (4 * ((c.1.RN g.N g.bx g.ρf).card : ℝ)) = (((P.cmp n sR hB).HH σ).card : ℝ) := by
    have e : (P.cmp n sR hB).HH σ = σ.biUnion fun c => lab (c.1.RN g.N g.bx g.ρf) := rfl
    rw [e, card_biUnion fun c hc c' hc' hn => disjoint_left.2 fun u hu hu' => hn (IsP.W_one hσ hc hc' (SbP.RN_WW c.1 ((IsP.mem_lab _ _).1 hu)) (SbP.RN_WW c'.1 ((IsP.mem_lab _ _).1 hu')))]
    push_cast
    refine sum_congr rfl fun c _ => ?_
    have := TcP.card_lab4 (M := M) (c.1.RN g.N g.bx g.ρf)
    rw [this]; push_cast; rfl
  rw [h1, sum_congr rfl h2, h3, h4]
  unfold costF
  rw [hN]
  have h5 : ∑ h ∈ range (n + 1), P.LL (h + 1) * ((HO (famS P n σ) h).card : ℝ) ≤ ∑ h ∈ range (n + 1), P.LL (h + 1) * (((HO (famS P n σ) h).card : ℝ) + ((RR (famS P n σ) (h + 1)).card : ℝ)) := sum_le_sum fun h hh => by
    have hh := mem_range.1 hh
    have := hL (h + 1) (by omega)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : (0 : ℝ) ≤ ((RR (famS P n σ) (h + 1)).card : ℝ) := Nat.cast_nonneg _
    linarith
  have h6 : 0 ≤ P.Pw ^ 2 * ((RR (famS P n σ) 0).card : ℝ) := by positivity
  linarith

end Num

/-- **the integral of what is kept**, for a family. -/
theorem kep_core [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} {A : RBase} {K cR η₁ δ₀ Ct l1 l2 l3 : ℝ} (hN : g.N = n + 1) (hσ : (P.cmp n sR hB).Sep σ) (hK : 100 ≤ K) (d2 : 0 < η₁) (d3 : η₁ ≤ 1) (hd : 0 < δ₀)
    (hl1 : ∀ l : ℝ, l1 ≤ l → 2 * K * 256 / δ₀ ^ 2 * l ^ 8 ≤ Real.exp l) (hl2 : ∀ l : ℝ, l2 ≤ l → 1 / δ₀ ^ 2 * l ^ 0 ≤ Real.exp l) (hl3 : ∀ l : ℝ, l3 ≤ l → 1 / δ₀ * l ^ 0 ≤ Real.exp l)
    (hCt : max 1 (Lk K) ≤ Ct) (hG : P.Good A K cR η₁) (hxd : P.p.xh 0 = δ₀) (hl : max l1 (max l2 l3) ≤ P.LL 0) (hms : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K) (x : A0Var M → ℝ) (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) :
    ∫⁻ v : (∀ c : ↥σ, HV n c.1.1), (∫⁻ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), Ph P n σ z x K v q) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ ENNReal.ofReal (Real.exp (Ct ^ 9 * costF P n σ)) := by
  -- numbers
  have hK0 : 0 ≤ K := by linarith
  have G1 := hG.mono d2 d3
  have he : ∀ i, 0 < P.p.eh i := ScP.eh_pos hG
  have hL : ∀ i, i ≤ g.N → 1 ≤ P.LL i := fun i hi => ScP.LL_one hG d2 d3 hi
  have he1 : ∀ i, i ≤ g.N → P.p.eh i ≤ 1 := fun i hi => by
    rw [eh_LL (he i)]
    exact Real.exp_le_one_iff.2 (by have := hL i hi; linarith)
  have hx : ∀ i, 0 < P.p.xh i := fun i => by have := hG.x_pos; unfold Par.xh; positivity
  have hx0 : ∀ i, P.p.xh i ≤ P.p.xh 0 := fun i => by
    unfold Par.xh
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hG.x_pos.le
  have hx1 : ∀ i, P.p.xh i ≤ 1 := fun i => (hx0 i).trans (hG.x_le.trans d3)
  have hs0 : g.N - (n + 1) = 0 := by omega
  have e0 : P.p.e₀ = P.p.eh (n + 1) := by unfold Par.eh; rw [hs0, pow_zero, mul_one]
  have x0 : P.p.x₀ = P.p.xh (n + 1) := by unfold Par.xh; rw [hs0, pow_zero, mul_one]
  have q1 := hl1 (P.LL 0) ((le_max_left _ _).trans hl)
  have q2 := hl2 (P.LL 0) (((le_max_left _ _).trans (le_max_right _ _)).trans hl)
  have q3 := hl3 (P.LL 0) (((le_max_right _ _).trans (le_max_right _ _)).trans hl)
  rw [pow_zero, mul_one] at q2 q3
  have hE : P.p.eh 0 = Real.exp (-P.LL 0) := eh_LL (he 0)
  have hE' : P.p.eh 0 * Real.exp (P.LL 0) = 1 := by rw [hE, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hd2 : 0 < δ₀ ^ 2 := by positivity
  have r2 : P.p.eh 0 ≤ δ₀ ^ 2 := by
    rw [div_le_iff₀ hd2] at q2
    have := mul_le_mul_of_nonneg_left q2 (he 0).le
    nlinarith
  have r3 : P.p.eh 0 ≤ δ₀ := by
    rw [div_le_iff₀ hd] at q3
    have := mul_le_mul_of_nonneg_left q3 (he 0).le
    nlinarith
  have hρ1 : 1 ≤ P.rho := by unfold RPar.rho; rw [hxd, le_div_iff₀ (he 0), one_mul]; exact r3
  have r1 : 2 * K * P.pk 1 * P.p.eh 0 ≤ δ₀ ^ 2 := by
    have a0 := hL 0 (Nat.zero_le _)
    have a1 : P.LL 1 ≤ 2 * P.LL 0 := by have := FsP.LL_succ G1 0; have h' : P.LL (0 + 1) = P.LL 1 := rfl; linarith
    have a2 : P.pk 1 ≤ 256 * P.LL 0 ^ 8 := by
      unfold RPar.pk
      calc P.LL 1 ^ 8 ≤ (2 * P.LL 0) ^ 8 := pow_le_pow_left₀ (by have := hL 1 (by omega); linarith) a1 8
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
  have hz2 : ∀ y₀ : Yy (side M 0), ∀ y, P.p.cndX 0 (2 * K * P.pk 1) y₀ y → ‖y₀.1 y‖ ≤ 2 * P.rho := fun y₀ y h => by
    unfold Par.cndX at h
    have hs : Real.sqrt (P.p.eh 0) ≤ P.p.xh 0 := by
      rw [hxd]
      exact Real.sqrt_le_iff.2 ⟨hd.le, r2⟩
    rw [if_pos hs, hxd] at h
    have h1 : ‖y₀.1 y‖ - δ₀ / P.p.eh 0 ≤ δ₀ / P.p.eh 0 := by
      have h2 : δ₀ * (‖y₀.1 y‖ - δ₀ / P.p.eh 0) ≤ 2 * K * P.pk 1 := (mul_le_mul_of_nonneg_left (le_abs_self _) hd.le).trans h
      have h3 : 2 * K * P.pk 1 ≤ δ₀ * (δ₀ / P.p.eh 0) := by
        rw [← mul_div_assoc, le_div_iff₀ (he 0)]
        nlinarith
      exact le_of_mul_le_mul_left (h2.trans h3) hd
    unfold RPar.rho
    rw [hxd]
    linarith
  have hpav : ∀ h, h < g.N → ∃ ρ, PavM (g.p h) ρ := fun h hh => ⟨_, hG.pav h hh⟩
  have T := tot z x hN hσ hK0 hms hpav he he1 hx hx1 (by linarith) hz2 (by rw [e0]; exact he _) (by rw [e0]; exact he1 _ (by omega)) hG.x_pos.le (by rw [x0]; exact hx1 _)
  refine T.trans ?_
  have S1 : ∏ c : ↥σ, Kc P n K (dpS (famS P n σ) 0) c.1.1 ≤ ∏ c : ↥σ, ENNReal.ofReal (Real.exp (Lk K * kst P n c.1.1)) := prod_le_prod' fun c _ => Kc_le n hN he hL e0 hρ1 _ c.1.1
  refine S1.trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun c _ => (Real.exp_pos _).le, ← Real.exp_sum, ← mul_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have c0 : 0 ≤ costF P n σ := by
    have hk : 0 ≤ ∑ c : ↥σ, kst P n c.1.1 := sum_nonneg fun c _ => by
      unfold kst
      have a0 := hL 0 (Nat.zero_le _)
      have : 0 ≤ ∑ h ∈ range (n + 1), P.LL (h + 1) * ((HO (g := g) {c.1.1} h).card : ℝ) := sum_nonneg fun h hh => mul_nonneg (by have := hL (h + 1) (by have := mem_range.1 hh; omega); linarith) (Nat.cast_nonneg _)
      positivity
    exact hk.trans (kst_sum hN hσ hL)
  have c1 : 0 ≤ Lk K := by unfold Lk; have := Cq_nn K; have := lCi; positivity
  have c2 : 1 ≤ Ct := (le_max_left _ _).trans hCt
  have c3 : Lk K ≤ Ct ^ 9 := ((le_max_right _ _).trans hCt).trans (le_self_pow₀ c2 (by norm_num))
  exact (mul_le_mul_of_nonneg_left (kst_sum hN hσ hL) c1).trans (mul_le_mul_of_nonneg_right c3 c0)


end KeP

end

end PaperLean
