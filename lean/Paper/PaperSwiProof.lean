import PaperStepV
import PaperStepVProof
import PaperNetProof
import PaperToolProof
import PaperPolyProof

/-!
# One step with switches, and the floor from local floors: proofs

`stepSwitchV : StepSwitchV` (module `PaperStepV`), without hypothesis: the data at the states of the switches are interpolated multi-affinely (`SwP.ip`, `SwP.Gw`); on every box of size `1/n` of `[0,1]^J` the interpolated data satisfy
`SDatV.OK` with the real form at the centre of the box (`SwP.box_data`), so `stepIntegralV` holds there; `boxSwitch` brings the norms of the densities back to the corners, where the interpolated integrand is the given one (`SwP.Gw_cor`).
`locFloor : LocFloor` (module `PaperSwi`): localisation with the weights `exp(-lam d(q,·))`, normalised (`SwP.tw`) and cut off at the distance `R` (`SwP.bw`); the overlap of the weights of two labels is at least `1 - lam d - 2 δ` (`SwP.bw_corr_ge`),
so the error of the localisation (`SwP.ims`) is small by the Schur test.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace SwP

/-! ## the floor from local floors -/

section loc

variable {Q L : Type} [Fintype Q]

/-- the weight of the cube `q` at the label `u`, not normalised. -/
def aw (d : Q → Q → ℕ) (cb : L → Q) (lam : ℝ) (q : Q) (u : L) : ℝ := Real.exp (-lam * (d q (cb u) : ℝ))
/-- the sum of the squares of the weights. -/
def Nw (d : Q → Q → ℕ) (cb : L → Q) (lam : ℝ) (u : L) : ℝ := ∑ q, aw d cb lam q u ^ 2
/-- the normalised weight. -/
def tw (d : Q → Q → ℕ) (cb : L → Q) (lam : ℝ) (q : Q) (u : L) : ℝ := aw d cb lam q u / Real.sqrt (Nw d cb lam u)
/-- the normalised weight, cut off at the distance `R`. -/
def bw (d : Q → Q → ℕ) (cb : L → Q) (lam : ℝ) (R : ℕ) (q : Q) (u : L) : ℝ := if d q (cb u) ≤ R then tw d cb lam q u else 0
/-- the part beyond the distance `R`. -/
def rw (d : Q → Q → ℕ) (cb : L → Q) (lam : ℝ) (R : ℕ) (q : Q) (u : L) : ℝ := if d q (cb u) ≤ R then 0 else aw d cb lam q u

variable {d : Q → Q → ℕ} {cb : L → Q} {lam : ℝ}

theorem Nw_ge (hQ : Cubes Q d) (u : L) : 1 ≤ Nw d cb lam u := by
  have h1 : aw d cb lam (cb u) u ^ 2 = 1 := by simp [aw, hQ.self]
  rw [← h1]
  exact Finset.single_le_sum (f := fun q => aw d cb lam q u ^ 2) (fun q _ => sq_nonneg _) (Finset.mem_univ (cb u))

omit [Fintype Q] in
theorem aw_pos (q : Q) (u : L) : 0 < aw d cb lam q u := Real.exp_pos _

theorem tw_nonneg (q : Q) (u : L) : 0 ≤ tw d cb lam q u := div_nonneg (aw_pos q u).le (Real.sqrt_nonneg _)

theorem tw_le (hQ : Cubes Q d) (q : Q) (u : L) : tw d cb lam q u ≤ aw d cb lam q u :=
  div_le_self (aw_pos q u).le (Real.one_le_sqrt.2 (Nw_ge hQ u))

omit [Fintype Q] in
theorem aw_le_one (hl : 0 ≤ lam) (q : Q) (u : L) : aw d cb lam q u ≤ 1 := by
  unfold aw
  rw [Real.exp_le_one_iff]
  nlinarith [mul_nonneg hl (Nat.cast_nonneg (α := ℝ) (d q (cb u)))]

/-- the weights of two labels overlap. -/
theorem tw_corr (hQ : Cubes Q d) (hl : 0 ≤ lam) (u u' : L) : Real.exp (-lam * (d (cb u) (cb u') : ℝ)) ≤ ∑ q, tw d cb lam q u * tw d cb lam q u' := by
  set e := Real.exp (-lam * (d (cb u) (cb u') : ℝ)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 : ∀ q, e * aw d cb lam q u ≤ aw d cb lam q u' := fun q => by
    rw [he]; unfold aw
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h : (d q (cb u') : ℝ) ≤ d q (cb u) + d (cb u) (cb u') := by exact_mod_cast hQ.tri _ _ _
    nlinarith [mul_le_mul_of_nonneg_left h hl]
  have h2 : ∀ q, e * aw d cb lam q u' ≤ aw d cb lam q u := fun q => by
    rw [he]; unfold aw
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h : (d q (cb u) : ℝ) ≤ d q (cb u') + d (cb u) (cb u') := by
      have := hQ.tri q (cb u') (cb u)
      rw [hQ.symm (cb u') (cb u)] at this
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_left h hl]
  have h3 : e * (Nw d cb lam u + Nw d cb lam u') / 2 ≤ ∑ q, aw d cb lam q u * aw d cb lam q u' := by
    unfold Nw
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun q _ => ?_
    have h4 := mul_le_mul_of_nonneg_left (h1 q) (aw_pos (d := d) (cb := cb) (lam := lam) q u).le
    have h5 := mul_le_mul_of_nonneg_left (h2 q) (aw_pos (d := d) (cb := cb) (lam := lam) q u').le
    nlinarith
  have n1 : 0 < Nw d cb lam u := lt_of_lt_of_le one_pos (Nw_ge hQ u)
  have n2 : 0 < Nw d cb lam u' := lt_of_lt_of_le one_pos (Nw_ge hQ u')
  have s1 := Real.sqrt_pos.2 n1
  have s2 := Real.sqrt_pos.2 n2
  have h4 : ∑ q, tw d cb lam q u * tw d cb lam q u' = (∑ q, aw d cb lam q u * aw d cb lam q u') / (Real.sqrt (Nw d cb lam u) * Real.sqrt (Nw d cb lam u')) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold tw
    rw [div_mul_div_comm]
  rw [h4, le_div_iff₀ (mul_pos s1 s2)]
  refine le_trans ?_ h3
  have h5 := sq_nonneg (Real.sqrt (Nw d cb lam u) - Real.sqrt (Nw d cb lam u'))
  have h6 := Real.sq_sqrt n1.le
  have h7 := Real.sq_sqrt n2.le
  have h8 : Real.sqrt (Nw d cb lam u) * Real.sqrt (Nw d cb lam u') ≤ (Nw d cb lam u + Nw d cb lam u') / 2 := by nlinarith
  calc _ ≤ e * ((Nw d cb lam u + Nw d cb lam u') / 2) := mul_le_mul_of_nonneg_left h8 he0.le
    _ = _ := by ring

theorem tw_sq (hQ : Cubes Q d) (u : L) : ∑ q, tw d cb lam q u * tw d cb lam q u = 1 := by
  have n1 : 0 < Nw d cb lam u := lt_of_lt_of_le one_pos (Nw_ge hQ u)
  have h : ∀ q, tw d cb lam q u * tw d cb lam q u = aw d cb lam q u ^ 2 / Nw d cb lam u := fun q => by
    unfold tw
    rw [div_mul_div_comm, Real.mul_self_sqrt n1.le, sq]
  simp_rw [h]
  rw [← Finset.sum_div]
  exact div_self n1.ne'

/-- the sum of the parts beyond `R`. -/
theorem rw_sum (hQ : Cubes Q d) (hl : 0 < lam) (R : ℕ) (u : L) : ∑ q, rw d cb lam R q u ≤ Real.exp (-(lam / 2) * R) * ToP.Ssh (lam / 2) := by
  refine le_trans (Finset.sum_le_sum (g := fun q => Real.exp (-(lam / 2) * R) * Real.exp (-(lam / 2) * (d (cb u) q : ℝ))) fun q _ => ?_) ?_
  · unfold rw
    split_ifs with h
    · positivity
    · unfold aw
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : (R : ℝ) ≤ d q (cb u) := by exact_mod_cast (not_le.1 h).le
      rw [hQ.symm (cb u) q]
      nlinarith [mul_le_mul_of_nonneg_left h1 hl.le]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ToP.shell hQ (by positivity) (cb u)) (Real.exp_pos _).le

theorem bw_corr_le (hQ : Cubes Q d) (R : ℕ) (u u' : L) : ∑ q, bw d cb lam R q u * bw d cb lam R q u' ≤ 1 := by
  have h : ∀ q v, 0 ≤ bw d cb lam R q v ∧ bw d cb lam R q v ≤ tw d cb lam q v := fun q v => by
    unfold bw
    split_ifs
    · exact ⟨tw_nonneg q v, le_rfl⟩
    · exact ⟨le_rfl, tw_nonneg q v⟩
  have h1 : ∑ q, bw d cb lam R q u * bw d cb lam R q u' ≤ ∑ q, (tw d cb lam q u * tw d cb lam q u / 2 + tw d cb lam q u' * tw d cb lam q u' / 2) := by
    refine Finset.sum_le_sum fun q _ => ?_
    have h2 := mul_le_mul (h q u).2 (h q u').2 (h q u').1 (tw_nonneg q u)
    nlinarith [sq_nonneg (tw d cb lam q u - tw d cb lam q u')]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, tw_sq hQ, tw_sq hQ] at h1
  linarith

theorem bw_corr_ge (hQ : Cubes Q d) (hl : 0 < lam) (R : ℕ) (u u' : L) :
    1 - lam * (d (cb u) (cb u') : ℝ) - 2 * (Real.exp (-(lam / 2) * R) * ToP.Ssh (lam / 2)) ≤ ∑ q, bw d cb lam R q u * bw d cb lam R q u' := by
  have h1 : ∑ q, tw d cb lam q u * tw d cb lam q u' ≤ ∑ q, (bw d cb lam R q u * bw d cb lam R q u' + rw d cb lam R q u + rw d cb lam R q u') := by
    refine Finset.sum_le_sum fun q _ => ?_
    have a1 := tw_le (lam := lam) (cb := cb) hQ q u
    have a2 := tw_le (lam := lam) (cb := cb) hQ q u'
    have a3 := aw_le_one (d := d) (cb := cb) hl.le q u
    have a4 := aw_le_one (d := d) (cb := cb) hl.le q u'
    have a5 := tw_nonneg (d := d) (cb := cb) (lam := lam) q u
    have a6 := tw_nonneg (d := d) (cb := cb) (lam := lam) q u'
    have a7 := aw_pos (d := d) (cb := cb) (lam := lam) q u
    have a8 := aw_pos (d := d) (cb := cb) (lam := lam) q u'
    unfold bw rw
    split_ifs
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  have h2 := tw_corr (cb := cb) hQ hl.le u u'
  have h3 := rw_sum (cb := cb) hQ hl R u
  have h4 := rw_sum (cb := cb) hQ hl R u'
  have h5 := Real.add_one_le_exp (-lam * (d (cb u) (cb u') : ℝ))
  linarith

variable [Fintype L]

/-- the form is the sum of the localised forms and an error. -/
theorem ims (H : Matrix L L ℝ) (b : Q → L → ℝ) (y : L → ℝ) :
    y ⬝ᵥ (H *ᵥ y) = ∑ q, (fun u => b q u * y u) ⬝ᵥ (H *ᵥ fun u => b q u * y u) + y ⬝ᵥ ((Matrix.of fun u u' => H u u' * (1 - ∑ q, b q u * b q u')) *ᵥ y) := by
  have e : ∀ (M : Matrix L L ℝ) (x : L → ℝ), x ⬝ᵥ (M *ᵥ x) = ∑ u, ∑ u', x u * (M u u' * x u') := fun M x => by
    unfold Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  simp_rw [e]
  rw [Finset.sum_comm (s := (univ : Finset Q)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset Q)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u' _ => ?_
  have h : ∑ q, b q u * y u * (H u u' * (b q u' * y u')) = y u * H u u' * y u' * ∑ q, b q u * b q u' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [h, Matrix.of_apply]
  ring

/-- a vector in a ball sees the local form. -/
theorem ball_floor (hQ : Cubes Q d) {n₀ R : ℕ} {ε cH : ℝ} (hε : 0 ≤ ε) (hn : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) (H Hq : Matrix L L ℝ) (q : Q)
    (h1 : ∀ y : L → ℝ, (∀ u, R < d q (cb u) → y u = 0) → cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Hq *ᵥ y)) (h2 : ∀ u u', d q (cb u) ≤ R → d q (cb u') ≤ R → |H u u' - Hq u u'| ≤ ε)
    (y : L → ℝ) (hy : ∀ u, R < d q (cb u) → y u = 0) : (cH - ε * (n₀ * (2 * (R : ℝ) + 1) ^ 3)) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y) := by
  have hc : ((univ.filter fun u => d q (cb u) ≤ R).card : ℝ) ≤ n₀ * (2 * (R : ℝ) + 1) ^ 3 := by
    have h3 : (univ.filter fun u => d q (cb u) ≤ R).card ≤ n₀ * (univ.filter fun q' => d q q' ≤ R).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := cb) (fun u hu => ?_) n₀ fun q' _ => ?_
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩
      · refine le_trans (Finset.card_le_card fun u hu => ?_) (hn q')
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩
    have h4 := h3.trans (Nat.mul_le_mul_left n₀ (hQ.ball q R))
    exact_mod_cast h4
  set E : Matrix L L ℝ := Matrix.of fun u u' => if d q (cb u) ≤ R ∧ d q (cb u') ≤ R then H u u' - Hq u u' else 0 with hE
  set e : L → L → ℝ := fun u u' => if d q (cb u) ≤ R ∧ d q (cb u') ≤ R then ε else 0 with he
  have hrow : ∀ u, ∑ u', e u u' ≤ ε * (n₀ * (2 * (R : ℝ) + 1) ^ 3) := fun u => by
    refine le_trans (Finset.sum_le_sum (g := fun u' => if d q (cb u') ≤ R then ε else 0) fun u' _ => ?_) ?_
    · simp only [he]
      split_ifs with a1 a2 a2
      · exact le_rfl
      · exact absurd a1.2 a2
      · exact hε
      · exact le_rfl
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hc hε
  have hs := ToP.schur E e (ε * (n₀ * (2 * (R : ℝ) + 1) ^ 3)) (fun u u' => by
      simp only [hE, he, Matrix.of_apply]
      split_ifs with a1
      · exact h2 u u' a1.1 a1.2
      · simp) hrow (fun u' => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) (hrow u')
      simp only [he, and_comm]) y
  have h3 : y ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (Hq *ᵥ y) + y ⬝ᵥ (E *ᵥ y) := by
    unfold Matrix.mulVec dotProduct
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases a2 : d q (cb u) ≤ R
    · rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [hE, Matrix.of_apply]
      split_ifs with a1
      · ring
      · rw [hy u' (not_le.1 fun a3 => a1 ⟨a2, a3⟩)]; ring
    · rw [hy u (not_le.1 a2)]; ring
  have h4 := h1 y hy
  rw [h3, sub_mul]
  linarith

omit [Fintype L] in
/-- the entries of the error. -/
theorem err_bound (hQ : Cubes Q d) (hl : 0 < lam) {CH ν₀ δ : ℝ} (hν : 0 < ν₀) (hC : 0 ≤ CH) (R : ℕ) (hδ : Real.exp (-(lam / 2) * R) * ToP.Ssh (lam / 2) ≤ δ) (H : Matrix L L ℝ)
    (hH : ∀ u u', |H u u'| ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) (u u' : L) :
    |H u u' * (1 - ∑ q, bw d cb lam R q u * bw d cb lam R q u')| ≤ (lam * (2 / ν₀) + 2 * δ) * CH * Real.exp (-(ν₀ / 2) * (d (cb u) (cb u') : ℝ)) := by
  have h1 := bw_corr_le (cb := cb) (lam := lam) hQ R u u'
  have h2 := bw_corr_ge (cb := cb) hQ hl R u u'
  have hδ0 : 0 ≤ δ := le_trans (mul_nonneg (Real.exp_pos _).le (ToP.Ssh_nonneg _)) hδ
  set r : ℝ := (d (cb u) (cb u') : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have h3 : 2 / ν₀ * Real.exp (ν₀ / 2 * r) ≥ r := by
    have := Real.add_one_le_exp (ν₀ / 2 * r)
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hν]
    nlinarith
  have h4 : 1 ≤ Real.exp (ν₀ / 2 * r) := Real.one_le_exp (by positivity)
  have h5 : |1 - ∑ q, bw d cb lam R q u * bw d cb lam R q u'| ≤ (lam * (2 / ν₀) + 2 * δ) * Real.exp (ν₀ / 2 * r) := by
    rw [abs_of_nonneg (by linarith)]
    have h6 := mul_le_mul_of_nonneg_left h3 hl.le
    have h7 := mul_le_mul_of_nonneg_left h4 hδ0
    nlinarith
  rw [abs_mul]
  calc _ ≤ CH * Real.exp (-ν₀ * r) * ((lam * (2 / ν₀) + 2 * δ) * Real.exp (ν₀ / 2 * r)) := mul_le_mul (hH u u') h5 (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
    _ = (lam * (2 / ν₀) + 2 * δ) * CH * (Real.exp (-ν₀ * r) * Real.exp (ν₀ / 2 * r)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end loc

end SwP

theorem locFloor : LocFloor := by
  intro cH CH ν₀ n₀ hc hC hν
  set A : ℝ := CH * (n₀ * ToP.Ssh (ν₀ / 2)) with hA
  have hA0 : 0 ≤ A := mul_nonneg hC.le (mul_nonneg (Nat.cast_nonneg _) (ToP.Ssh_nonneg _))
  set lam : ℝ := cH * ν₀ / (16 * (A + 1)) with hlam
  have hl : 0 < lam := by positivity
  set δ : ℝ := min (1 / 16) (cH / (16 * (A + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ2 : δ * A ≤ cH / 16 := by
    have h1 : δ ≤ cH / (16 * (A + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hlA : lam * (2 / ν₀) * A ≤ cH / 8 := by
    have h1 : lam * (2 / ν₀) = cH / (8 * (A + 1)) := by rw [hlam]; field_simp; ring
    rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, Real.exp (-(lam / 2) * R) * ToP.Ssh (lam / 2) ≤ δ := by
    have hS := ToP.Ssh_nonneg (lam / 2)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := δ / (ToP.Ssh (lam / 2) + 1)) (y := Real.exp (-(lam / 2))) (by positivity) (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hn
    have h1 : Real.exp (-(lam / 2) * n) = Real.exp (-(lam / 2)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]
    nlinarith [pow_pos (Real.exp_pos (-(lam / 2))) n]
  set B : ℝ := n₀ * (2 * (R : ℝ) + 1) ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨R, cH / (8 * (B + 1)), by positivity, ?_⟩
  intro Q L _ _ d cb hQ hn H _ hH hloc y
  have hεB : cH / (8 * (B + 1)) * B ≤ cH / 8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hy0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun u _ => mul_self_nonneg (y u)
  -- the localised forms
  have h1 : ∀ q, 7 / 8 * cH * ((fun u => SwP.bw d cb lam R q u * y u) ⬝ᵥ fun u => SwP.bw d cb lam R q u * y u) ≤
      (fun u => SwP.bw d cb lam R q u * y u) ⬝ᵥ (H *ᵥ fun u => SwP.bw d cb lam R q u * y u) := fun q => by
    obtain ⟨Hq, a1, a2⟩ := hloc q
    refine le_trans ?_ (SwP.ball_floor (cb := cb) hQ (by positivity) hn H Hq q a1 a2 _ fun u hu => ?_)
    · refine mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun u _ => mul_self_nonneg _)
    · have h2 : SwP.bw d cb lam R q u = 0 := ite_eq_right (not_le.2 hu)
      show SwP.bw d cb lam R q u * y u = 0
      rw [h2, zero_mul]
  have h2 : ∑ q, ((fun u => SwP.bw d cb lam R q u * y u) ⬝ᵥ fun u => SwP.bw d cb lam R q u * y u) = ∑ u, (∑ q, SwP.bw d cb lam R q u * SwP.bw d cb lam R q u) * (y u * y u) := by
    unfold dotProduct
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h3 : 7 / 8 * (y ⬝ᵥ y) ≤ ∑ u, (∑ q, SwP.bw d cb lam R q u * SwP.bw d cb lam R q u) * (y u * y u) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
    have h4 := SwP.bw_corr_ge (cb := cb) hQ hl R u u
    rw [hQ.self, Nat.cast_zero, mul_zero] at h4
    linarith
  -- the error
  have hrow : ∀ u, ∑ u', (lam * (2 / ν₀) + 2 * δ) * CH * Real.exp (-(ν₀ / 2) * (d (cb u) (cb u') : ℝ)) ≤ cH / 4 := fun u => by
    rw [← Finset.mul_sum]
    have h4 := ToP.labels (cb := cb) hQ hn (half_pos hν) (cb u)
    calc _ ≤ (lam * (2 / ν₀) + 2 * δ) * CH * (n₀ * ToP.Ssh (ν₀ / 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = lam * (2 / ν₀) * A + 2 * (δ * A) := by rw [hA]; ring
      _ ≤ _ := by linarith
  have h5 := ToP.schur (Matrix.of fun u u' => H u u' * (1 - ∑ q, SwP.bw d cb lam R q u * SwP.bw d cb lam R q u')) _ (cH / 4)
    (fun u u' => SwP.err_bound (cb := cb) hQ hl hν hC.le R hR H hH u u') hrow (fun u' => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) (hrow u')
      rw [hQ.symm (cb u) (cb u')]) y
  rw [SwP.ims H (SwP.bw d cb lam R) y]
  have h6 := Finset.sum_le_sum fun q (_ : q ∈ (univ : Finset Q)) => h1 q
  rw [← Finset.mul_sum, h2] at h6
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 7 / 8 * cH by positivity)
  nlinarith [mul_nonneg hc.le hy0]


namespace SwP

/-! ## interpolation of the data of a step -/

section ipol

variable {Q J : Type} [Fintype J] {s : Sys Q}

/-- the parameters of `s` and a state of the switches. -/
def pr (w : Wts Q J) (ω : s.Om) (K : J → Bool) : (s.prod w.swi).Om := pairO (s' := w.swi) ω K

theorem pr_self (w : Wts Q J) (ω : (s.prod w.swi).Om) : pr w (fstO ω) (swiV w ω) = ω := by
  funext i
  rcases i with i | i <;> rfl

/-- the interpolation of a function of the parameters and of the switches. -/
def ip (w : Wts Q J) (f : (s.prod w.swi).Om → ℂ) (x : J → ℝ) (ω : s.Om) : ℂ := multi (fun K => f (pr w ω K)) x

/-- the point of `[0,1]^J` of a state of the switches. -/
def cor (K : J → Bool) : J → ℝ := fun j => if K j then 1 else 0

omit [Fintype J] in
theorem cor_mem (K : J → Bool) (j : J) : 0 ≤ cor K j ∧ cor K j ≤ 1 := by
  unfold cor
  split_ifs <;> norm_num

theorem multi_const (c : ℂ) (x : J → ℝ) : multi (fun _ : J → Bool => c) x = c := by
  rw [NeP.multi_eq, ← Finset.sum_mul, ← Complex.ofReal_sum, NeP.pw_sum, Complex.ofReal_one, one_mul]

theorem multi_cor (f : (J → Bool) → ℂ) (K : J → Bool) : multi f (cor K) = f K := by
  have h := (interp (⟨PEmpty, inferInstance, fun _ => Unit, fun _ _ => 1, fun _ => rfl, fun _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ => by norm_num⟩ : Sys Unit)
    (⟨fun _ _ => 1, fun _ => rfl, fun _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ => by norm_num⟩ : Wts Unit J) () (fun K _ => f K) 0).1 K (fun i => i.elim)
  exact h

theorem ip_cor (w : Wts Q J) (f : (s.prod w.swi).Om → ℂ) (K : J → Bool) (ω : s.Om) : ip w f (cor K) ω = f (pr w ω K) := multi_cor _ K

theorem ip_const (w : Wts Q J) (f : (s.prod w.swi).Om → ℂ) (c : ℂ) (h : ∀ ω, f ω = c) (x : J → ℝ) (ω : s.Om) : ip w f x ω = c := by
  unfold ip
  simp_rw [h]
  exact multi_const c x

theorem ip_norm (w : Wts Q J) (f : (s.prod w.swi).Om → ℂ) (b : ℝ) (h : ∀ ω, ‖f ω‖ ≤ b) {x : J → ℝ} (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (ω : s.Om) : ‖ip w f x ω‖ ≤ b :=
  NeP.multi_norm (fun _ => h _) hx

theorem ip_reads (w : Wts Q J) (f : (s.prod w.swi).Om → ℂ) (T : Finset (s.I ⊕ J)) (h : (s.prod w.swi).Reads T f) {x x' : J → ℝ} {ω ω' : s.Om}
    (hω : ∀ i ∈ lft T, ω i = ω' i) (hx : ∀ j ∈ rgt T, x j = x' j) : ip w f x ω = ip w f x' ω' := by
  have e1 : (fun K => f (pr w ω K)) = fun K => f (pr w ω' K) := funext fun K => h _ _ fun i hi => by
    rcases i with i | i
    · exact hω i (NeP.mem_lft.2 hi)
    · rfl
  unfold ip
  rw [e1]
  refine NeP.multi_reads (S := rgt T) (fun K K' hK => h _ _ fun i hi => ?_) hx
  rcases i with i | i
  · rfl
  · exact hK i (NeP.mem_rgt.2 hi)

theorem ip_box_reads (w : Wts Q J) (f : (s.prod w.swi).Om → ℂ) (T : Finset (s.I ⊕ J)) (h : (s.prod w.swi).Reads T f) (τ : ℝ) (z : J → ℝ) :
    (s.prod (w.box τ z)).Reads T fun ω => ip w f (boxV w τ z ω) (fstO ω) := fun _ _ hω =>
  ip_reads w f T h (fun i hi => hω (Sum.inl i) (NeP.mem_lft.1 hi)) fun j hj => congrArg Subtype.val (hω (Sum.inr j) (NeP.mem_rgt.1 hj))

theorem boxV_mem (w : Wts Q J) (τ : ℝ) (z : J → ℝ) (ω : (s.prod (w.box τ z)).Om) (j : J) : 0 ≤ boxV w τ z ω j ∧ boxV w τ z ω j ≤ 1 :=
  (show Box τ z j from sndO ω j).2.2

theorem ip_NB (w : Wts Q J) (f : (s.prod w.swi).Om → ℂ) {q : Q} {B : ℝ} (h : (s.prod w.swi).NB q f B) {τ : ℝ} (hτ : 0 ≤ τ) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) :
    (s.prod (w.box τ z)).NB q (fun ω => ip w f (boxV w τ z ω) (fstO ω)) B :=
  (interp s w q (fun K ω => f (pr w ω K)) B).2.1 (h.congr fun ω => congrArg f (pr_self w ω)) τ z hτ hz

/-- the real numbers of a form at the corners, interpolated. -/
def rl (h : (J → Bool) → ℝ) (z : J → ℝ) : ℝ := ∑ K, NeP.pw z K * h K

theorem rl_multi (h : (J → Bool) → ℝ) (z : J → ℝ) : ((rl h z : ℝ) : ℂ) = multi (fun K => ((h K : ℝ) : ℂ)) z := by
  rw [NeP.multi_eq]
  unfold rl
  push_cast
  rfl

theorem rl_le (h : (J → Bool) → ℝ) (b : ℝ) (hb : ∀ K, h K ≤ b) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) : rl h z ≤ b := by
  refine (Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (hb K) (NeP.pw_nonneg hz K)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, NeP.pw_sum, one_mul]

theorem le_rl (h : (J → Bool) → ℝ) (b : ℝ) (hb : ∀ K, b ≤ h K) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) : b ≤ rl h z := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (hb K) (NeP.pw_nonneg hz K))
  rw [← Finset.sum_mul, NeP.pw_sum, one_mul]

variable {L : Type} [Fintype L]

theorem rl_form (HK : (J → Bool) → Matrix L L ℝ) (z : J → ℝ) (y : L → ℝ) :
    y ⬝ᵥ ((Matrix.of fun u u' => rl (fun K => HK K u u') z) *ᵥ y) = rl (fun K => y ⬝ᵥ (HK K *ᵥ y)) z := by
  have e : ∀ M : Matrix L L ℝ, y ⬝ᵥ (M *ᵥ y) = ∑ u, ∑ u', y u * (M u u' * y u') := fun M => by
    unfold Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  unfold rl
  simp_rw [e, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (J → Bool)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset (J → Bool)))]
  exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun K _ => by ring

end ipol

section step

variable {Q L : Type} [Fintype Q] [Fintype L] {J : Type} [Fintype J] {s : Sys Q} {w : Wts Q J}

/-- the interpolated integrand. -/
def Gw (D : SDatKV s w L) (y : L → ℝ) (x : J → ℝ) (ω : s.Om) : ℂ :=
  (∏ q, ∑ T, ip w (D.x.X q T y) x ω) * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (multi (fun K => ((D.HK K u u' : ℝ) : ℂ)) x + ∑ T, ip w (D.x.H1 T u u') x ω) * ((y u * y u' : ℝ) : ℂ) + ∑ A, ip w (D.x.V A y) x ω))

theorem Gw_cor (D : SDatKV s w L) (y : L → ℝ) (K : J → Bool) (ω : s.Om) : Gw D y (cor K) ω = D.wgt y (pr w ω K) := by
  unfold Gw SDatKV.wgt
  simp_rw [ip_cor, multi_cor]
  rfl

/-- the data on a small box. -/
theorem box_data (D : SDatKV s w L) {w₂ : Wts Q J} {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hD : D.OK w₂ d cb cH CH ν₀ γ κ₁ P₀ P ε) (hC : 0 ≤ CH) (h6 : 6 * γ ≤ ν₀)
    {τ : ℝ} (hτ : 0 ≤ τ) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) :
    ∃ x : SDatV (s.prod (w.box τ z)) L, x.OK d cb cH CH ν₀ γ κ₁ P₀ P (ε + τ * CH) ∧ ∀ y ω, x.wgt y ω = Gw D y (boxV w τ z ω) (fstO ω) := by
  have hdif : ∀ u u', (s.prod (w.box τ z)).NB (cb u) (fun ω => multi (fun K => ((D.HK K u u' : ℝ) : ℂ)) (boxV w τ z ω) - multi (fun K => ((D.HK K u u' : ℝ) : ℂ)) z)
      (τ * (CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ)))) := fun u u' =>
    (interp s w (cb u) (fun K _ => ((D.HK K u u' : ℝ) : ℂ)) (CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ)))).2.2 w₂ (hD.w₂_le (cb u)) (NeP.snd_NB (s := s) (hD.decay u u')) τ z hτ hz
  choose g b g1 g2 g3 g4 using hdif
  have hB := hD.rest.base
  have hN := hD.rest.net
  refine ⟨{ H := Matrix.of fun u u' => rl (fun K => D.HK K u u') z
            H1 := fun T u u' ω => ip w (D.x.H1 T u u') (boxV w τ z ω) (fstO ω) + g u u' T ω
            h1 := fun T u u' => D.x.h1 T u u' + b u u' T
            V := fun A y ω => ip w (D.x.V A y) (boxV w τ z ω) (fstO ω)
            vb := D.x.vb
            len := D.x.len
            X := fun q T y ω => ip w (D.x.X q T y) (boxV w τ z ω) (fstO ω)
            xb := D.x.xb }, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun y ω => ?_⟩
  · refine { symm := ?_, floor := fun y => ?_, ceil := fun y => ?_, decay := fun u u' => ?_, H1_reads := fun T u u' => ?_, H1_le := fun T u u' ω => ?_, h1_sum := fun u u' => ?_, X_reads := fun q T y => ?_,
             X_local := fun q T ω y y' hy => ?_, X_meas := fun q T ω => ?_, X_one := fun q T y ω hy => ?_, X_zero := fun q T y ω hy => ?_, xb_nonneg := hB.xb_nonneg, X_le := fun q T y ω => ?_, X_weight := hB.X_weight }
    · ext u u'
      show rl _ z = rl _ z
      congr 1
      funext K
      exact (hD.symm K).apply u u'
    · rw [rl_form]
      exact le_rl _ _ (fun K => hD.floor K y) hz
    · rw [rl_form]
      exact rl_le _ _ (fun K => hD.ceil K y) hz
    · have h1 : ∀ K, |D.HK K u u'| ≤ CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ)) := fun K => by
        have h2 := (hD.decay u u').norm_le K
        rwa [Complex.norm_real, Real.norm_eq_abs] at h2
      exact abs_le.2 ⟨le_rl _ _ (fun K => (abs_le.1 (h1 K)).1) hz, rl_le _ _ (fun K => (abs_le.1 (h1 K)).2) hz⟩
    · intro ω ω' hω
      exact congrArg₂ (· + ·) (ip_box_reads w _ T (hB.H1_reads T u u') τ z ω ω' hω) ((g1 u u' T).2 ω ω' hω)
    · exact (norm_add_le _ _).trans (add_le_add (ip_norm w _ _ (hB.H1_le T u u') (boxV_mem w τ z ω) _) (g2 u u' T ω))
    · have h1 : ∑ T, (s.prod (w.box τ z)).wt (cb u) T * (D.x.h1 T u u' + b u u' T) = ∑ T, (s.prod w.swi).wt (cb u) T * D.x.h1 T u u' + ∑ T, (s.prod (w.box τ z)).wt (cb u) T * b u u' T := by
        rw [Finset.sum_congr rfl fun T _ => mul_add _ _ _, Finset.sum_add_distrib]
        rfl
      show ∑ T, (s.prod (w.box τ z)).wt (cb u) T * (D.x.h1 T u u' + b u u' T) ≤ _
      rw [h1, add_mul]
      refine add_le_add (hB.h1_sum u u') ((g4 u u').trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hτ hC)
      have h2 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) (d (cb u) (cb u')))
      linarith
    · exact ip_box_reads w _ T (hB.X_reads q T y) τ z
    · show ip w _ _ _ = ip w _ _ _
      congr 1
      funext ω'
      exact hB.X_local q T ω' y y' hy
    · show Measurable fun y => multi (fun K => D.x.X q T y (pr w (fstO ω) K)) _
      unfold multi
      exact Finset.measurable_sum _ fun K _ => (hB.X_meas q T _).const_mul _
    · exact ip_const w _ _ (fun ω' => hB.X_one q T y ω' hy) _ _
    · exact ip_const w _ _ (fun ω' => hB.X_zero q T y ω' hy) _ _
    · exact ip_norm w _ _ (hB.X_le q T y) (boxV_mem w τ z ω) _
  · exact { vb_nonneg := hN.vb_nonneg, graph := hN.graph, V_sum := fun q => (hN.V_sum q).trans (le_add_of_nonneg_right (mul_nonneg hτ hC)) }
  · intro y ω
    exact ip_const w _ _ (fun ω' => hD.rest.V_empty y ω') _ _
  · intro A ω y y' hy
    show ip w _ _ _ = ip w _ _ _
    congr 1
    funext ω'
    exact hD.rest.V_local A ω' y y' hy
  · intro A ω
    show Measurable fun y => multi (fun K => D.x.V A y (pr w (fstO ω) K)) _
    unfold multi
    exact Finset.measurable_sum _ fun K _ => (hD.rest.V_meas A _).const_mul _
  · intro A hA
    obtain ⟨q, hq, h1⟩ := hD.rest.V_NB A hA
    exact ⟨q, hq, fun y hy => ip_NB w _ (h1 y hy) hτ hz⟩
  · unfold SDatV.wgt Gw
    have h1 : ∀ u u', (((rl (fun K => D.HK K u u') z : ℝ) : ℂ) + ∑ T, (ip w (D.x.H1 T u u') (boxV w τ z ω) (fstO ω) + g u u' T ω)) =
        multi (fun K => ((D.HK K u u' : ℝ) : ℂ)) (boxV w τ z ω) + ∑ T, ip w (D.x.H1 T u u') (boxV w τ z ω) (fstO ω) := fun u u' => by
      have h2 : multi (fun K => ((D.HK K u u' : ℝ) : ℂ)) (boxV w τ z ω) - multi (fun K => ((D.HK K u u' : ℝ) : ℂ)) z = ∑ T, g u u' T ω := g3 u u' ω
      have h3 : ∀ a b c e : ℂ, a - b = e → b + (c + e) = a + c := fun a b c e h => by rw [← h]; ring
      rw [Finset.sum_add_distrib, rl_multi]
      exact h3 _ _ _ _ h2
    show _ * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (((rl (fun K => D.HK K u u') z : ℝ) : ℂ) + ∑ T, (ip w (D.x.H1 T u u') (boxV w τ z ω) (fstO ω) + g u u' T ω)) * ((y u * y u' : ℝ) : ℂ) + _)) = _
    simp_rw [h1]
    rfl

end step

end SwP

theorem stepSwitchV : StepSwitchV := by
  intro cH CH ν₀ n₀ hc hc1 hC hν
  obtain ⟨ν₁, hν₁, H⟩ := stepIntegralV cH CH ν₀ n₀ hc hc1 hC hν
  refine ⟨min ν₁ ν₀, lt_min hν₁ hν, fun γ hγ hγ8 => ?_⟩
  obtain ⟨κ₁, ε₀, Pm, C₀, hκ, hε₀, hPm, hC₀, H⟩ := H 1 γ le_rfl hγ (hγ8.trans (min_le_left _ _))
  have h6 : 6 * γ ≤ ν₀ := by linarith [hγ8.trans (min_le_right ν₁ ν₀)]
  have hC0 : 0 ≤ CH := zero_le_one.trans hC
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * CH / ε₀)
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hnC : 1 / ((m + 1 : ℕ) : ℝ) * CH ≤ ε₀ / 2 := by
    rw [div_le_iff₀ hε₀] at hm
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn0]
    push_cast
    nlinarith
  refine ⟨κ₁, ε₀ / 2, Pm, C₀, m + 1, hκ, half_pos hε₀, hPm, hC₀, hn, ?_⟩
  intro Q L _ _ d cb hQ hcb s J _ w w' w₂ C' hL _ hC' D P₀ P ε hP hPP hε hεε hD
  have hτ : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
  -- the step on every small box
  have key : ∀ z : J → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) → StepOut (s.prod (w.box (1 / ((m + 1 : ℕ) : ℝ)) z)) cb
      (fun y ω => SwP.Gw D y (boxV w (1 / ((m + 1 : ℕ) : ℝ)) z ω) (fstO ω)) C₀ := fun z hz => by
    obtain ⟨x, hx, hG⟩ := SwP.box_data D hD hC0 h6 hτ hz
    have h1 := H Q L d cb hQ hcb (s.prod (w.box (1 / ((m + 1 : ℕ) : ℝ)) z)) hL x P₀ P (ε + 1 / ((m + 1 : ℕ) : ℝ) * CH) hP hPP (add_nonneg hε (mul_nonneg hτ hC0)) (by linarith) hx
    have h2 : x.wgt = fun y ω => SwP.Gw D y (boxV w (1 / ((m + 1 : ℕ) : ℝ)) z ω) (fstO ω) := funext fun y => funext fun ω => hG y ω
    rwa [h2] at h1
  -- the point of a box at a corner
  have hcor : ∀ ω : (s.prod w.swi).Om, ∃ ω' : (s.prod (w.box (1 / ((m + 1 : ℕ) : ℝ)) (SwP.cor (swiV w ω)))).Om,
      ∀ y, SwP.Gw D y (boxV w (1 / ((m + 1 : ℕ) : ℝ)) (SwP.cor (swiV w ω)) ω') (fstO ω') = D.wgt y ω := fun ω =>
    ⟨pairO (fstO ω) fun j => (⟨SwP.cor (swiV w ω) j, by rw [sub_self, abs_zero]; exact hτ, SwP.cor_mem _ j⟩ : Box (1 / ((m + 1 : ℕ) : ℝ)) (SwP.cor (swiV w ω)) j), fun y =>
      (SwP.Gw_cor D y (swiV w ω) (fstO ω)).trans (congrArg (D.wgt y) (SwP.pr_self w ω))⟩
  refine ⟨fun t ht ω => ?_, fun ω => ?_, fun q => ?_⟩
  · obtain ⟨ω', h1⟩ := hcor ω
    have h2 := (key _ (SwP.cor_mem (swiV w ω))).1 t ht ω'
    simp only [h1] at h2
    exact h2
  · obtain ⟨ω', h1⟩ := hcor ω
    have h2 := (key _ (SwP.cor_mem (swiV w ω))).2.1 ω'
    simp only [h1] at h2
    exact h2
  · have h1 := boxSwitch s w w' q (m + 1) C₀ C' hn (hC' q) (fun x ω => densF cb (fun y => SwP.Gw D y x ω) q) fun z hz => (key z hz).2.2 q
    rw [mul_comm C₀ C']
    refine h1.congr fun ω => ?_
    show densF cb _ q = densF cb _ q
    congr 1
    funext y
    exact (SwP.Gw_cor D y (swiV w' ω) (fstO ω)).symm

end

end PaperLean

#print axioms PaperLean.stepSwitchV
#print axioms PaperLean.locFloor
