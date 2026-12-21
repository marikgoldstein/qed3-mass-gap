import PaperNTs
import PaperRtwo
import PaperNtLim
import PaperNtDer

/-!
# The box functional stays away from the modulus 1 (E3): `SrcLow`

`X = ∑ wXP ω`, the average of the curvature, has a second moment `≥ c₁` in all large boxes (`FlucAt`). Its weights are a product of two tents on `[0, 2]` and a slab.
With `ψ = α τ(·/δ₀)`, `τ` a smooth function close to the tent (`smooth_tent`), `α² = s/√δ₀³`, and a plateau `χ` with short ends, `Φ(tsrc χ ψ) = s Y`, `Y = ∑ bb ω` (`cof_psi`), and the coefficients of `Y` are close to `wXP` in `ℓ²`, uniformly in the level and in the box (`dd_sq`), by counting lattice points in intervals.
So `E Y² ≥ c₁/4` (`second`), and the Gaussian bounds of the moments give `E Y = 0`, `E Y² ≤ 800`, `E Y⁴ ≤ 12 · 800²`. Taylor's formula (`exp_three`) gives `|E exp(i s Y)| ≤ 1 - s² c₁/8 + 2 s³ (K + Q)` (`char_low`), which is `≤ 1 - s² c₁/16` for one small `s`.
Sections up to `char_low`: prover N2. The measure of the torus and the assembly: prover N3.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace NtL

/-! ## the tent and a smooth function close to it -/

/-- the tent on `[0, 2]`. -/
def Tn (u : ℝ) : ℝ := max 0 (min u (2 - u))

theorem Tn_lip (u v : ℝ) : |Tn u - Tn v| ≤ |u - v| := by
  unfold Tn
  rw [abs_le]
  constructor <;>
  · rcases max_cases 0 (min u (2 - u)) with h1 | h1 <;> rcases max_cases 0 (min v (2 - v)) with h2 | h2 <;>
    rcases min_cases u (2 - u) with h3 | h3 <;> rcases min_cases v (2 - v) with h4 | h4 <;> rcases abs_cases (u - v) with h5 | h5 <;> linarith

theorem Tn_out {u : ℝ} (h : u ≤ 0 ∨ 2 ≤ u) : Tn u = 0 := by
  unfold Tn
  refine max_eq_left ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem Tn_cont : Continuous Tn := by unfold Tn; fun_prop

theorem Tn_01 (u : ℝ) : 0 ≤ Tn u ∧ Tn u ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  rcases min_cases u (2 - u) with h | h <;> linarith

/-- a smooth function close to the tent. -/
theorem smooth_tent {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : ∃ τ : ℝ → ℝ, Smo τ ∧ (∀ u, |τ u - Tn u| ≤ ε) ∧ ∀ u, (u < -1 ∨ 3 < u) → τ u = 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let τ : ℝ → ℝ := convolution (φ.normed volume) Tn (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hz : ∀ u, (u < -1 ∨ 3 < u) → τ u = 0 := fun u hu => by
    have h2 : Tn u = 0 := Tn_out (by rcases hu with h | h; exacts [Or.inl (by linarith), Or.inr (by linarith)])
    have h3 := ContDiffBump.dist_normed_convolution_le (φ := φ) (μ := volume) (g := Tn) (x₀ := u) (ε := 0) Tn_cont.aestronglyMeasurable fun x hx => by
      have h4 : |x - u| < ε := by have := Metric.mem_ball.mp hx; rwa [Real.dist_eq] at this
      have h5 := abs_lt.mp h4
      rw [h2, Tn_out (by rcases hu with h | h; exacts [Or.inl (by linarith), Or.inr (by linarith)]), dist_self]
    have h6 := dist_le_zero.mp h3
    exact h6.trans h2
  refine ⟨τ, ⟨?_, ?_⟩, fun u => ?_, hz⟩
  · exact HasCompactSupport.contDiff_convolution_left _ φ.hasCompactSupport_normed φ.contDiff_normed Tn_cont.locallyIntegrable
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 3)) fun u hu => hz u ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    exact hu
  · rw [← Real.dist_eq]
    refine ContDiffBump.dist_normed_convolution_le (φ := φ) Tn_cont.aestronglyMeasurable fun x hx => ?_
    have h4 : |x - u| < ε := by have := Metric.mem_ball.mp hx; rwa [Real.dist_eq] at this
    rw [Real.dist_eq]
    exact (Tn_lip x u).trans h4.le

/-! ## sums over one coordinate -/

variable {n : ℕ} [NeZero n]

/-- the number of classes whose smallest representative is in an interval. -/
theorem cardR {α β : ℝ} (h : α ≤ β + 1) : ((univ.filter fun x : ZMod n => α ≤ (x.valMinAbs : ℝ) ∧ (x.valMinAbs : ℝ) ≤ β).card : ℝ) ≤ β - α + 1 := by
  have h1 : (univ.filter fun x : ZMod n => α ≤ (x.valMinAbs : ℝ) ∧ (x.valMinAbs : ℝ) ≤ β).card ≤ (Finset.Icc ⌈α⌉ ⌊β⌋).card := by
    refine card_le_card_of_injOn (fun x => x.valMinAbs) (fun x hx => ?_) (ZMod.injective_valMinAbs.injOn)
    have h2 := (mem_filter.mp hx).2
    exact mem_coe.mpr (mem_Icc.mpr ⟨Int.ceil_le.mpr h2.1, Int.le_floor.mpr h2.2⟩)
  have h3 : ((Finset.Icc ⌈α⌉ ⌊β⌋).card : ℝ) ≤ β - α + 1 := by
    rw [Int.card_Icc]
    have h4 := Int.floor_le β
    have h5 := Int.le_ceil α
    have h6 : (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℤ) : ℝ) = ((⌊β⌋ + 1 - ⌈α⌉).toNat : ℝ) := by push_cast; rfl
    rw [← h6, Int.toNat_eq_max, Int.cast_max]
    push_cast
    exact max_le (by linarith) (by linarith)
  exact (Nat.cast_le.mpr h1).trans h3

/-- the sum of the squares of a bounded function with support in an interval. -/
theorem sumR {f : ZMod n → ℝ} {B α β : ℝ} (h : α ≤ β + 1) (hB : ∀ x, |f x| ≤ B) (hs : ∀ x, f x ≠ 0 → α ≤ (x.valMinAbs : ℝ) ∧ (x.valMinAbs : ℝ) ≤ β) :
    ∑ x, f x ^ 2 ≤ B ^ 2 * (β - α + 1) := by
  have h1 : ∑ x, f x ^ 2 = ∑ x ∈ univ.filter fun x : ZMod n => α ≤ (x.valMinAbs : ℝ) ∧ (x.valMinAbs : ℝ) ≤ β, f x ^ 2 := by
    refine (Finset.sum_subset (filter_subset _ _) fun x _ hx => ?_).symm
    by_contra h2
    exact hx (mem_filter.mpr ⟨mem_univ _, hs x fun h3 => h2 (by rw [h3]; norm_num)⟩)
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun x _ => sq_le_sq' (abs_le.mp (hB x)).1 (abs_le.mp (hB x)).2).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (cardR h) (sq_nonneg _)

theorem sum3 (f0 f1 f2 : ZMod n → ℝ) : ∑ x : Si n, f0 (x 0) * f1 (x 1) * f2 (x 2) = (∑ x, f0 x) * (∑ x, f1 x) * ∑ x, f2 x := by
  have h := Finset.prod_univ_sum (fun _ : Fin 3 => (univ : Finset (ZMod n))) fun i x => ![f0, f1, f2] i x
  rw [Fintype.piFinset_univ] at h
  simp only [Fin.prod_univ_three] at h
  exact h.symm

/-! ## the four functions of one coordinate -/

/-- the smallest representative. -/
theorem vma (x : ZMod n) : (x.val ≤ n / 2 ∧ (x.valMinAbs : ℝ) = x.val) ∨ (n / 2 < x.val ∧ (x.valMinAbs : ℝ) = (x.val : ℝ) - n) := by
  rw [ZMod.valMinAbs_def_pos]
  split_ifs with h
  · exact Or.inl ⟨h, by push_cast; rfl⟩
  · exact Or.inr ⟨not_le.mp h, by push_cast; rfl⟩

variable {N : ℕ} (hn : 4 * 5 ^ N ≤ n)
include hn

theorem vma' (x : ZMod n) : (x.val ≤ n / 2 ∧ (x.valMinAbs : ℝ) = x.val) ∨ (2 * 5 ^ N ≤ x.val ∧ (x.valMinAbs : ℝ) ≤ -1) := by
  rcases vma x with h | h
  · exact Or.inl h
  · refine Or.inr ⟨by omega, ?_⟩
    have h1 : (x.val : ℝ) + 1 ≤ n := by exact_mod_cast ZMod.val_lt x
    rw [h.2]; linarith

omit hn in
theorem L1 : (1 : ℝ) ≤ 5 ^ N := one_le_pow₀ (by norm_num)

omit hn in
/-- the tent of the lattice in real terms. -/
theorem tnt_real (r : ℕ) : tnt N r = max 0 (min ((r : ℝ) + 1) (2 * 5 ^ N - 1 - r)) / 5 ^ N := by
  unfold tnt
  congr 1
  have hp : 0 < 5 ^ N := by positivity
  by_cases h : r + 1 ≤ 2 * 5 ^ N
  · rw [Nat.cast_min]
    have e : ((2 * 5 ^ N - 1 - r : ℕ) : ℝ) = 2 * 5 ^ N - 1 - r := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    push_cast
    have h1 : (r : ℝ) + 1 ≤ 2 * 5 ^ N := by exact_mod_cast h
    exact (max_eq_right (le_min (by positivity) (by linarith))).symm
  · rw [show min (r + 1) (2 * 5 ^ N - 1 - r) = 0 by omega]
    have h1 : 2 * (5 : ℝ) ^ N ≤ r := by exact_mod_cast (show 2 * 5 ^ N ≤ r by omega)
    rw [Nat.cast_zero]
    exact (max_eq_left ((min_le_right _ _).trans (by linarith))).symm

omit hn in
theorem tnt_01 (r : ℕ) : 0 ≤ tnt N r ∧ tnt N r ≤ 1 := by
  have h0 := L1 (N := N)
  rw [tnt_real]
  refine ⟨by positivity, (div_le_one (by linarith)).mpr (max_le (by linarith) ?_)⟩
  rcases min_cases ((r : ℝ) + 1) (2 * 5 ^ N - 1 - r) with h | h <;> linarith

omit hn in
theorem tnt_out {r : ℕ} (h : 2 * 5 ^ N ≤ r) : tnt N r = 0 := by
  unfold tnt
  rw [show min (r + 1) (2 * 5 ^ N - 1 - r) = 0 by omega]
  simp

/-- the tent of the lattice against the tent at the middle of the bond. -/
theorem tnt_near (x : ZMod n) : |tnt N x.val - Tn (((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N)| ≤ 1 / 5 ^ N := by
  have h0 := L1 (N := N)
  have h00 : (0 : ℝ) < 5 ^ N := by linarith
  rcases vma' hn x with h | h
  · rw [tnt_real, h.2]
    have e : Tn (((x.val : ℝ) + 1 / 2) / 5 ^ N) = max 0 (min ((x.val : ℝ) + 1 / 2) (2 * 5 ^ N - (x.val + 1 / 2))) / 5 ^ N := by
      unfold Tn
      rw [← max_div_div_right h00.le, ← min_div_div_right h00.le, zero_div, sub_div, mul_div_cancel_right₀ _ h00.ne']
    rw [e, ← sub_div, abs_div, abs_of_pos h00]
    refine div_le_div_of_nonneg_right ?_ h00.le
    rw [abs_le]
    constructor <;>
    · rcases max_cases 0 (min ((x.val : ℝ) + 1) (2 * 5 ^ N - 1 - x.val)) with h1 | h1 <;> rcases max_cases 0 (min ((x.val : ℝ) + 1 / 2) (2 * 5 ^ N - (x.val + 1 / 2))) with h2 | h2 <;>
      rcases min_cases ((x.val : ℝ) + 1) (2 * 5 ^ N - 1 - x.val) with h3 | h3 <;> rcases min_cases ((x.val : ℝ) + 1 / 2) (2 * 5 ^ N - (x.val + 1 / 2)) with h4 | h4 <;> linarith
  · rw [tnt_out h.1, Tn_out (Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) h00.le))]
    simp

/-- the sum of the squares of the lattice tent. -/
theorem sum_t : ∑ x : ZMod n, tnt N x.val ^ 2 ≤ 3 * 5 ^ N := by
  have h0 := L1 (N := N)
  refine (sumR (B := 1) (α := 0) (β := 2 * 5 ^ N) (by linarith) (fun x => ?_) fun x hx => ?_).trans (by linarith)
  · rw [abs_of_nonneg (tnt_01 _).1]; exact (tnt_01 _).2
  · have h1 : ¬ 2 * 5 ^ N ≤ x.val := fun h => hx (tnt_out h)
    rcases vma' hn x with h | h
    · rw [h.2]
      have h2 : (x.val : ℝ) ≤ 2 * 5 ^ N := by exact_mod_cast (not_le.mp h1).le
      exact ⟨by positivity, h2⟩
    · exact absurd h.1 h1

omit hn in
/-- the sum of the squares of the smooth function. -/
theorem sum_tau {τ : ℝ → ℝ} (h1 : ∀ u, |τ u| ≤ 2) (h2 : ∀ u, (u < -1 ∨ 3 < u) → τ u = 0) :
    ∑ x : ZMod n, τ (((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N) ^ 2 ≤ 20 * 5 ^ N := by
  have h0 := L1 (N := N)
  have h00 : (0 : ℝ) < 5 ^ N := by linarith
  refine (sumR (B := 2) (α := -5 ^ N - 1 / 2) (β := 3 * 5 ^ N - 1 / 2) (by linarith) (fun x => h1 _) fun x hx => ?_).trans (by linarith)
  have h3 : ¬ (((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N < -1 ∨ 3 < ((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N) := fun h => hx (h2 _ h)
  rw [not_or, not_lt, not_lt, le_div_iff₀ h00, div_le_iff₀ h00] at h3
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- the sum of the squares of the difference. -/
theorem sum_dt {τ : ℝ → ℝ} {ε : ℝ} (h1 : ∀ u, |τ u - Tn u| ≤ ε) (h2 : ∀ u, (u < -1 ∨ 3 < u) → τ u = 0) :
    ∑ x : ZMod n, (tnt N x.val - τ (((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N)) ^ 2 ≤ 6 * 5 ^ N * (ε + 1 / 5 ^ N) ^ 2 := by
  have h0 := L1 (N := N)
  have h00 : (0 : ℝ) < 5 ^ N := by linarith
  refine (sumR (B := ε + 1 / 5 ^ N) (α := -5 ^ N - 1 / 2) (β := 3 * 5 ^ N) (by linarith) (fun x => ?_) fun x hx => ?_).trans ?_
  · have h3 := tnt_near hn x
    have h4 := h1 (((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N)
    rw [abs_sub_comm] at h4
    have h5 := abs_sub_le (tnt N x.val) (Tn (((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N)) (τ (((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N))
    linarith
  · by_contra h3
    refine hx ?_
    have h4 : (x.valMinAbs : ℝ) < -5 ^ N - 1 / 2 ∨ 3 * 5 ^ N < (x.valMinAbs : ℝ) := by
      rw [not_and_or, not_le, not_le] at h3; exact h3
    have h5 : tnt N x.val = 0 := by
      refine tnt_out ?_
      rcases vma' hn x with h | h
      · rcases h4 with h4 | h4
        · rw [h.2] at h4
          have : (0 : ℝ) ≤ x.val := by positivity
          linarith
        · rw [h.2] at h4
          have : 3 * 5 ^ N < x.val := by exact_mod_cast h4
          omega
      · exact h.1
    have h6 : τ (((x.valMinAbs : ℝ) + 1 / 2) / 5 ^ N) = 0 := by
      refine h2 _ ?_
      rcases h4 with h4 | h4
      · left; rw [div_lt_iff₀ h00]; linarith
      · right; rw [lt_div_iff₀ h00]; linarith
    rw [h5, h6, sub_zero]
  · have : 0 ≤ (ε + 1 / 5 ^ N) ^ 2 := sq_nonneg _
    nlinarith

/-- the slab. -/
def slb (N : ℕ) {n : ℕ} (x : ZMod n) : ℝ := if x.val < 5 ^ N then 1 else 0

omit hn in
theorem plat_out {δ θ : ℝ} {χ : ℝ → ℝ} (hχ : IsPlat δ θ χ) {t : ℝ} (h : t ≤ 0 ∨ δ ≤ t) : χ t = 0 := by
  by_contra h1
  have h2 := hχ.supp (subset_tsupport χ h1)
  rcases h with h | h
  · exact absurd h2.1 (not_lt.mpr h)
  · exact absurd h2.2 (not_lt.mpr h)

omit hn in
theorem sum_chi {δ θ : ℝ} (hδ : 0 < δ) {χ : ℝ → ℝ} (hχ : IsPlat δ θ χ) : ∑ x : ZMod n, χ (δ / 5 ^ N * x.valMinAbs) ^ 2 ≤ 2 * 5 ^ N := by
  have h0 := L1 (N := N)
  have h00 : (0 : ℝ) < 5 ^ N := by linarith
  refine (sumR (B := 1) (α := 0) (β := 5 ^ N) (by linarith) (fun x => ?_) fun x hx => ?_).trans (by linarith)
  · rw [abs_of_nonneg (hχ.range _).1]; exact (hχ.range _).2
  · have h1 : ¬ (δ / 5 ^ N * x.valMinAbs ≤ 0 ∨ δ ≤ δ / 5 ^ N * x.valMinAbs) := fun h => hx (plat_out hχ h)
    rw [not_or, not_le, not_le] at h1
    have h2 : 0 < δ / 5 ^ N := by positivity
    refine ⟨((mul_pos_iff_of_pos_left h2).mp h1.1).le, ?_⟩
    have h3 : δ / 5 ^ N * x.valMinAbs < δ / 5 ^ N * 5 ^ N := by rw [div_mul_cancel₀ _ h00.ne']; exact h1.2
    exact (lt_of_mul_lt_mul_left h3 h2.le).le

/-- the slab against the plateau: only the pieces of length `θ` at the two ends. -/
theorem sum_ds {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) {χ : ℝ → ℝ} (hχ : IsPlat δ (κ * δ) χ) :
    ∑ x : ZMod n, (slb N x - χ (δ / 5 ^ N * x.valMinAbs)) ^ 2 ≤ 2 * (κ * 5 ^ N + 1) := by
  have h0 := L1 (N := N)
  have h00 : (0 : ℝ) < 5 ^ N := by linarith
  have h2 : 0 < δ / 5 ^ N := by positivity
  let I1 := univ.filter fun x : ZMod n => 0 ≤ (x.valMinAbs : ℝ) ∧ (x.valMinAbs : ℝ) ≤ κ * 5 ^ N
  let I2 := univ.filter fun x : ZMod n => 5 ^ N - κ * 5 ^ N ≤ (x.valMinAbs : ℝ) ∧ (x.valMinAbs : ℝ) ≤ 5 ^ N
  have hκ5 : 0 < κ * 5 ^ N := by positivity
  have c1 : (I1.card : ℝ) ≤ κ * 5 ^ N + 1 := (cardR (by linarith)).trans (by linarith)
  have c2 : (I2.card : ℝ) ≤ κ * 5 ^ N + 1 := (cardR (by linarith)).trans (by linarith)
  have h1 : ∀ x : ZMod n, (slb N x - χ (δ / 5 ^ N * x.valMinAbs)) ^ 2 ≤ (if x ∈ I1 then 1 else 0) + if x ∈ I2 then 1 else 0 := fun x => by
    have hr := hχ.range (δ / 5 ^ N * x.valMinAbs)
    have p1 : (0 : ℝ) ≤ if x ∈ I1 then 1 else 0 := by split_ifs <;> norm_num
    have p2 : (0 : ℝ) ≤ if x ∈ I2 then 1 else 0 := by split_ifs <;> norm_num
    by_cases hv : x.val < 5 ^ N
    · have hx : (x.valMinAbs : ℝ) = x.val := by
        rcases vma' hn x with h | h
        · exact h.2
        · omega
      have hv' : (x.val : ℝ) ≤ 5 ^ N := by exact_mod_cast hv.le
      have hv0 : (0 : ℝ) ≤ x.val := by positivity
      rw [slb, ite_eq_left hv]
      have hs : (1 - χ (δ / 5 ^ N * x.valMinAbs)) ^ 2 ≤ 1 := by nlinarith
      by_cases h3 : x ∈ I1
      · rw [ite_eq_left h3]; linarith
      by_cases h4 : x ∈ I2
      · rw [ite_eq_left h4]; linarith
      have h5 : κ * 5 ^ N < x.val := by
        by_contra h; exact h3 (mem_filter.mpr ⟨mem_univ _, by rw [hx]; exact ⟨hv0, not_lt.mp h⟩⟩)
      have h6 : (x.val : ℝ) < 5 ^ N - κ * 5 ^ N := by
        by_contra h; exact h4 (mem_filter.mpr ⟨mem_univ _, by rw [hx]; exact ⟨not_lt.mp h, hv'⟩⟩)
      have e1 : δ / 5 ^ N * (κ * 5 ^ N) = κ * δ := by field_simp
      have e2 : δ / 5 ^ N * (5 ^ N - κ * 5 ^ N) = δ - κ * δ := by field_simp
      rw [hx, hχ.one _ (by rw [← e1]; exact mul_le_mul_of_nonneg_left h5.le h2.le) (by rw [← e2]; exact mul_le_mul_of_nonneg_left h6.le h2.le)]
      norm_num
      linarith
    · rw [slb, ite_eq_right hv, plat_out hχ]
      · norm_num; linarith
      · rcases vma' hn x with h | h
        · right
          have h7 : (5 : ℝ) ^ N ≤ x.valMinAbs := by rw [h.2]; exact_mod_cast not_lt.mp hv
          have h8 := mul_le_mul_of_nonneg_left h7 h2.le
          rwa [div_mul_cancel₀ _ h00.ne'] at h8
        · left
          exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith [h.2])
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith

/-! ## the two functionals -/

omit hn

/-- the coefficients of the source, without the factor `s`. -/
def bb (δ : ℝ) (N : ℕ) (χ τ : ℝ → ℝ) (p : Pl n) : ℝ :=
  if p.2 = HiggsIF.d01 then (Real.sqrt 5 ^ (3 * N))⁻¹ * (τ (((p.1 0).valMinAbs + 1 / 2) / 5 ^ N) * τ (((p.1 1).valMinAbs + 1 / 2) / 5 ^ N) * χ (δ / 5 ^ N * (p.1 2).valMinAbs)) else 0

theorem sum_d01 (f : Pl n → ℝ) (h : ∀ x d, d ≠ HiggsIF.d01 → f (x, d) = 0) : ∑ p, f p = ∑ x : Si n, f (x, HiggsIF.d01) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_eq_single HiggsIF.d01 (fun d _ hd => h x d hd) fun h => absurd (mem_univ _) h

theorem sq5 (N : ℕ) : ((Real.sqrt 5 ^ (3 * N))⁻¹) ^ 2 = 1 / (5 ^ N) ^ 3 := by
  rw [inv_pow, ← pow_mul, mul_comm (3 * N) 2, pow_mul, Real.sq_sqrt (by norm_num), one_div, ← pow_mul, mul_comm 3 N]

theorem wX_eq (N : ℕ) (x : Si n) : wXP N (x, HiggsIF.d01) = (Real.sqrt 5 ^ (3 * N))⁻¹ * (tnt N (x 0).val * tnt N (x 1).val * slb N (x 2)) := by
  unfold wXP slb
  simp only [true_and]
  split_ifs <;> ring

/-- the square of the norm of the coefficients of the source. -/
theorem bb_sq {δ θ : ℝ} (hδ : 0 < δ) {χ τ : ℝ → ℝ} (hχ : IsPlat δ θ χ) (h1 : ∀ u, |τ u| ≤ 2) (h2 : ∀ u, (u < -1 ∨ 3 < u) → τ u = 0) :
    ∑ p : Pl n, bb δ N χ τ p ^ 2 ≤ 800 := by
  have h00 : (0 : ℝ) < 5 ^ N := by positivity
  rw [sum_d01 _ fun x d hd => by simp [bb, hd]]
  simp only [bb, ite_true, mul_pow]
  rw [← Finset.mul_sum, sq5, sum3 (fun x : ZMod n => τ ((x.valMinAbs + 1 / 2) / 5 ^ N) ^ 2) (fun x : ZMod n => τ ((x.valMinAbs + 1 / 2) / 5 ^ N) ^ 2) fun x : ZMod n => χ (δ / 5 ^ N * x.valMinAbs) ^ 2]
  have a1 := sum_tau (n := n) (N := N) h1 h2
  have a2 := sum_chi (n := n) (N := N) hδ hχ
  have b1 : 0 ≤ ∑ x : ZMod n, τ ((x.valMinAbs + 1 / 2) / 5 ^ N) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have b2 : 0 ≤ ∑ x : ZMod n, χ (δ / 5 ^ N * x.valMinAbs) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h3 := mul_le_mul (mul_le_mul a1 a1 b1 (by positivity)) a2 b2 (by positivity)
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  refine h3.trans (le_of_eq ?_)
  ring

include hn in
/-- the square of the norm of the difference. -/
theorem dd_sq {δ κ ε : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) {χ τ : ℝ → ℝ} (hχ : IsPlat δ (κ * δ) χ) (h1 : ∀ u, |τ u| ≤ 2) (h2 : ∀ u, (u < -1 ∨ 3 < u) → τ u = 0)
    (h3 : ∀ u, |τ u - Tn u| ≤ ε) :
    ∑ p : Pl n, (wXP N p - bb δ N χ τ p) ^ 2 ≤ 54 * (κ + 1 / 5 ^ N) + 828 * (ε + 1 / 5 ^ N) ^ 2 := by
  have h00 : (0 : ℝ) < 5 ^ N := by positivity
  rw [sum_d01 _ fun x d hd => by simp [bb, wXP, hd]]
  simp only [wX_eq]
  simp only [bb, ite_true, ← mul_sub, mul_pow]
  rw [← Finset.mul_sum, sq5, one_div, inv_mul_le_iff₀ (by positivity)]
  let t : ZMod n → ℝ := fun x => tnt N x.val
  let u : ZMod n → ℝ := fun x => τ ((x.valMinAbs + 1 / 2) / 5 ^ N)
  let c : ZMod n → ℝ := fun x => χ (δ / 5 ^ N * x.valMinAbs)
  have a1 : ∑ x, t x ^ 2 ≤ 3 * 5 ^ N := sum_t hn
  have a2 : ∑ x, u x ^ 2 ≤ 20 * 5 ^ N := sum_tau (n := n) (N := N) h1 h2
  have a3 : ∑ x, c x ^ 2 ≤ 2 * 5 ^ N := sum_chi (n := n) (N := N) hδ hχ
  have a4 : ∑ x, (t x - u x) ^ 2 ≤ 6 * 5 ^ N * (ε + 1 / 5 ^ N) ^ 2 := sum_dt hn h3 h2
  have a5 : ∑ x, (slb N x - c x) ^ 2 ≤ 2 * (κ * 5 ^ N + 1) := sum_ds hn hδ hκ hχ
  have b1 : 0 ≤ ∑ x, t x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have b2 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have b3 : 0 ≤ ∑ x, c x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have b4 : 0 ≤ ∑ x, (t x - u x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have b5 : 0 ≤ ∑ x, (slb N x - c x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have e : ∀ x : Si n, (t (x 0) * t (x 1) * slb N (x 2) - u (x 0) * u (x 1) * c (x 2)) ^ 2 ≤
      3 * (t (x 0) ^ 2 * t (x 1) ^ 2 * (slb N (x 2) - c (x 2)) ^ 2) + 3 * ((t (x 0) - u (x 0)) ^ 2 * t (x 1) ^ 2 * c (x 2) ^ 2) + 3 * (u (x 0) ^ 2 * (t (x 1) - u (x 1)) ^ 2 * c (x 2) ^ 2) := fun x => by
    generalize t (x 0) = p; generalize t (x 1) = q; generalize u (x 0) = p'; generalize u (x 1) = q'; generalize slb N (x 2) = r; generalize c (x 2) = r'
    have h : p * q * r - p' * q' * r' = p * q * (r - r') + (p - p') * q * r' + p' * (q - q') * r' := by ring
    rw [h]
    generalize hA : p * q * (r - r') = A
    generalize hB : (p - p') * q * r' = B
    generalize hC : p' * (q - q') * r' = C
    have e1 : p ^ 2 * q ^ 2 * (r - r') ^ 2 = A ^ 2 := by rw [← hA]; ring
    have e2 : (p - p') ^ 2 * q ^ 2 * r' ^ 2 = B ^ 2 := by rw [← hB]; ring
    have e3 : p' ^ 2 * (q - q') ^ 2 * r' ^ 2 = C ^ 2 := by rw [← hC]; ring
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C)]
  refine (Finset.sum_le_sum fun x _ => e x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum3 (fun x => t x ^ 2) (fun x => t x ^ 2) fun x => (slb N x - c x) ^ 2, sum3 (fun x => (t x - u x) ^ 2) (fun x => t x ^ 2) fun x => c x ^ 2,
    sum3 (fun x => u x ^ 2) (fun x => (t x - u x) ^ 2) fun x => c x ^ 2]
  have q0 : 0 ≤ 6 * 5 ^ N * (ε + 1 / 5 ^ N) ^ 2 := by positivity
  have g1 := mul_le_mul (mul_le_mul a1 a1 b1 (by positivity)) a5 b5 (by positivity)
  have g2 := mul_le_mul (mul_le_mul a4 a1 b1 q0) a3 b3 (by positivity)
  have g3 := mul_le_mul (mul_le_mul a2 a4 b4 (by positivity)) a3 b3 (by positivity)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left g1 zero_le_three) (mul_le_mul_of_nonneg_left g2 zero_le_three)) (mul_le_mul_of_nonneg_left g3 zero_le_three)).trans (le_of_eq ?_)
  have h5 : κ * 5 ^ N + 1 = 5 ^ N * (κ + 1 / 5 ^ N) := by field_simp
  rw [h5]
  ring

/-! ## the characteristic function of a variable with a second moment -/

theorem exp_three (x : ℝ) : ‖Complex.exp (Complex.I * x) - (1 + Complex.I * x - (x : ℂ) ^ 2 / 2)‖ ≤ 4 * |x| ^ 3 := by
  have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt |x| 1 with h | h
  · have h1 := Complex.exp_bound (x := Complex.I * x) (by rw [hn]; exact h) (n := 3) (by norm_num)
    have h2 : ∑ m ∈ range 3, (Complex.I * (x : ℂ)) ^ m / (m.factorial : ℂ) = 1 + Complex.I * x - (x : ℂ) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, mul_pow, Complex.I_sq]; ring
    rw [h2, hn] at h1
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    norm_num [Nat.factorial]
  · have h1 : ‖Complex.exp (Complex.I * x)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(x : ℂ) ^ 2 / 2‖ = |x| ^ 2 / 2 := by simp
    refine (norm_sub_le _ _).trans ?_
    have h3 := norm_sub_le (1 + Complex.I * (x : ℂ)) ((x : ℂ) ^ 2 / 2)
    have h4 := norm_add_le (1 : ℂ) (Complex.I * (x : ℂ))
    rw [hn, norm_one] at h4
    rw [h2] at h3
    rw [h1]
    nlinarith [sq_nonneg (|x| - 1), mul_pos (show 0 < |x| by linarith) (show 0 < |x| by linarith)]

theorem char_low {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {Y : Ω → ℝ} (hm : Measurable Y) (i1 : Integrable Y ν)
    (i2 : Integrable (fun ω => Y ω ^ 2) ν) (i4 : Integrable (fun ω => Y ω ^ 4) ν) {K Q m s : ℝ} (e1 : ∫ ω, Y ω ∂ν = 0) (e2 : ∫ ω, Y ω ^ 2 ∂ν ≤ K)
    (e2' : m ≤ ∫ ω, Y ω ^ 2 ∂ν) (e4 : ∫ ω, Y ω ^ 4 ∂ν ≤ Q) (hs : 0 < s) (hs1 : s ^ 2 * K ≤ 2) :
    ‖∫ ω, Complex.exp (Complex.I * ((s * Y ω : ℝ) : ℂ)) ∂ν‖ ≤ 1 - s ^ 2 * m / 2 + 2 * s ^ 3 * (K + Q) := by
  have hE : Integrable (fun ω => Complex.exp (Complex.I * ((s * Y ω : ℝ) : ℂ))) ν := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun ω => ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hP : Integrable (fun ω => (1 : ℂ) + Complex.I * ((s * Y ω : ℝ) : ℂ) - ((s * Y ω : ℝ) : ℂ) ^ 2 / 2) ν := by
    have h1 : Integrable (fun ω => Complex.I * ((s * Y ω : ℝ) : ℂ)) ν := ((i1.const_mul s).ofReal (𝕜 := ℂ)).const_mul Complex.I
    have h2 : Integrable (fun ω => (((s ^ 2 / 2) * Y ω ^ 2 : ℝ) : ℂ)) ν := (i2.const_mul (s ^ 2 / 2)).ofReal (𝕜 := ℂ)
    refine (((integrable_const (1 : ℂ)).add h1).sub h2).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast
    ring
  have h1 : ∫ ω, ((1 : ℂ) + Complex.I * ((s * Y ω : ℝ) : ℂ) - ((s * Y ω : ℝ) : ℂ) ^ 2 / 2) ∂ν = ((1 - s ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂ν : ℝ) : ℂ) := by
    have g1 : Integrable (fun ω => Complex.I * ((s * Y ω : ℝ) : ℂ)) ν := ((i1.const_mul s).ofReal (𝕜 := ℂ)).const_mul Complex.I
    have g2 : Integrable (fun ω => (((s ^ 2 / 2) * Y ω ^ 2 : ℝ) : ℂ)) ν := (i2.const_mul (s ^ 2 / 2)).ofReal (𝕜 := ℂ)
    have g3 : (fun ω => (1 : ℂ) + Complex.I * ((s * Y ω : ℝ) : ℂ) - ((s * Y ω : ℝ) : ℂ) ^ 2 / 2) =
        fun ω => ((1 : ℂ) + Complex.I * ((s * Y ω : ℝ) : ℂ)) - (((s ^ 2 / 2) * Y ω ^ 2 : ℝ) : ℂ) := by funext ω; push_cast; ring
    have g4 : Integrable (fun ω => (1 : ℂ) + Complex.I * ((s * Y ω : ℝ) : ℂ)) ν := (integrable_const (1 : ℂ)).add g1
    rw [g3, integral_sub g4 g2, integral_add (integrable_const (1 : ℂ)) g1, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul, integral_const_mul, e1]
    simp
  have h2 : ‖∫ ω, Complex.exp (Complex.I * ((s * Y ω : ℝ) : ℂ)) ∂ν - ((1 - s ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂ν : ℝ) : ℂ)‖ ≤ 2 * s ^ 3 * (K + Q) := by
    rw [← h1, ← integral_sub hE hP]
    refine (norm_integral_le_of_norm_le (g := fun ω => 2 * s ^ 3 * (Y ω ^ 2 + Y ω ^ 4)) ((i2.add i4).const_mul _) (ae_of_all _ fun ω => ?_)).trans ?_
    · refine (exp_three (s * Y ω)).trans ?_
      rw [abs_mul, abs_of_pos hs, mul_pow]
      have h3 : |Y ω| ^ 3 ≤ (Y ω ^ 2 + Y ω ^ 4) / 2 := by
        have h4 : |Y ω| ^ 2 = Y ω ^ 2 := sq_abs _
        have h5 : |Y ω| ^ 4 = Y ω ^ 4 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, h4, ← pow_mul]
        rw [← h4, ← h5]
        nlinarith [mul_nonneg (sq_nonneg |Y ω|) (sq_nonneg (|Y ω| - 1))]
      have h4 : 0 < s ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]
    · rw [integral_const_mul, integral_add i2 i4]
      exact mul_le_mul_of_nonneg_left (add_le_add e2 e4) (by positivity)
  have h3 : ‖((1 - s ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂ν : ℝ) : ℂ)‖ ≤ 1 - s ^ 2 * m / 2 := by
    have h4 : s ^ 2 * ∫ ω, Y ω ^ 2 ∂ν ≤ s ^ 2 * K := mul_le_mul_of_nonneg_left e2 (sq_nonneg s)
    have h5 : s ^ 2 * m ≤ s ^ 2 * ∫ ω, Y ω ^ 2 ∂ν := mul_le_mul_of_nonneg_left e2' (sq_nonneg s)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h4 := norm_sub_norm_le (∫ ω, Complex.exp (Complex.I * ((s * Y ω : ℝ) : ℂ)) ∂ν) ((1 - s ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂ν : ℝ) : ℂ)
  linarith

end NtL

namespace LowP

open NtL Higgs3dCurv HiggsBridge Filter Topology

/-! ## linear functionals of the curvature in the probability measure of the torus -/

section Mom

variable (n : ℕ) [NeZero n] (c : HiggsIF.Coeffs) (y : HiggsIF.Plaq (ZMod n) → ℝ)

/-- the linear functional. -/
def lin (ω : HiggsIF.Cfg (ZMod n)) : ℝ := ∑ p, y p * ω.1 p

theorem lin_meas : Measurable (lin n y) := Finset.measurable_sum _ fun p _ => measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)

theorem int2 : Integrable (fun ω => lin n y ω ^ 2) (TorusLibF.muT n c) := TorusLibF.integrable_lin_sq n c y

theorem int1 : Integrable (lin n y) (TorusLibF.muT n c) := by
  refine ((integrable_const (1 : ℝ)).add (int2 n c y)).mono' (lin_meas n y).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  show ‖lin n y ω‖ ≤ 1 + lin n y ω ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (lin n y ω), sq_nonneg (|lin n y ω| - 1), abs_nonneg (lin n y ω)]

theorem int4 : Integrable (fun ω => lin n y ω ^ 4) (TorusLibF.muT n c) := by
  have h1 := MomentsP8.integrable_exp_lin n c y
  have h2 := MomentsP8.integrable_exp_lin n c (fun p => -y p)
  refine ((h1.add h2).const_mul 24).mono' ((lin_meas n y).pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  show ‖lin n y ω ^ 4‖ ≤ 24 * (Real.exp (lin n y ω) + Real.exp (∑ p, -y p * ω.1 p))
  have e : ∑ p, -y p * ω.1 p = -lin n y ω := by
    unfold lin; rw [← sum_neg_distrib]; exact sum_congr rfl fun p _ => by ring
  rw [e, Real.norm_eq_abs, abs_pow]
  have h := Real.pow_div_factorial_le_exp |lin n y ω| (abs_nonneg _) 4
  have h3 : Real.exp |lin n y ω| ≤ Real.exp (lin n y ω) + Real.exp (-lin n y ω) := by
    rcases abs_cases (lin n y ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-lin n y ω)]
    · linarith [Real.exp_pos (lin n y ω)]
  have e4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [e4, div_le_iff₀ (by norm_num)] at h
  linarith

/-- the probability measure of the model on the torus. -/
def nuP : Measure (HiggsIF.Cfg (ZMod n)) := (TorusLibF.muT n c Set.univ)⁻¹ • TorusLibF.muT n c

instance : IsProbabilityMeasure (nuP n c) := by
  refine ⟨?_⟩
  unfold nuP
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (TorusLibF.muT_univ_ne_zero n c) (measure_ne_top _ _)

variable {n c} in
theorem int_nu {E : Type*} [NormedAddCommGroup E] {F : HiggsIF.Cfg (ZMod n) → E} (hF : Integrable F (TorusLibF.muT n c)) : Integrable F (nuP n c) :=
  hF.smul_measure (ENNReal.inv_ne_top.2 (TorusLibF.muT_univ_ne_zero n c))

variable {n c} in
theorem tor_nu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : HiggsIF.Cfg (ZMod n) → E} (hF : Integrable F (TorusLibF.muT n c)) :
    HiggsIF.torusExp (ZMod n) c F = ∫ ω, F ω ∂(nuP n c) := by
  rw [TorusLibF.torusExp_eq n c F hF, nuP, integral_smul_measure, ENNReal.toReal_inv]; rfl

/-- the second moment of a close functional. -/
theorem second (he : Even n) (a : HiggsIF.Plaq (ZMod n) → ℝ) {c₁ : ℝ} (ha : c₁ ≤ HiggsIF.torusExp (ZMod n) c fun ω => lin n a ω ^ 2) (hd : ∑ p, (a p - y p) ^ 2 ≤ c₁ / 4) :
    c₁ / 4 ≤ ∫ ω, lin n y ω ^ 2 ∂(nuP n c) := by
  have h := (interface_proved.gaussianMoments c n he fun p => a p - y p).2.1
  change HiggsIF.torusExp (ZMod n) c (fun ω => lin n (fun p => a p - y p) ω ^ 2) ≤ _ at h
  have h := h.trans hd
  rw [tor_nu (int2 n c _)] at h ha
  have i : ∫ ω, lin n a ω ^ 2 ∂(nuP n c) ≤ ∫ ω, (2 * lin n y ω ^ 2 + 2 * lin n (fun p => a p - y p) ω ^ 2) ∂(nuP n c) := by
    refine integral_mono (int_nu (int2 n c a)) (((int_nu (int2 n c y)).const_mul 2).add ((int_nu (int2 n c _)).const_mul 2)) fun ω => ?_
    show lin n a ω ^ 2 ≤ 2 * lin n y ω ^ 2 + 2 * lin n (fun p => a p - y p) ω ^ 2
    have e : lin n (fun p => a p - y p) ω = lin n a ω - lin n y ω := by
      unfold lin; rw [← sum_sub_distrib]; exact sum_congr rfl fun p _ => by ring
    rw [e]
    nlinarith [sq_nonneg (lin n a ω - 2 * lin n y ω)]
  rw [integral_add ((int_nu (int2 n c y)).const_mul 2) ((int_nu (int2 n c _)).const_mul 2), integral_const_mul, integral_const_mul] at i
  linarith

/-- the fourth moment. -/
theorem fourth (he : Even n) {M : ℝ} (hM : ∑ p, y p ^ 2 ≤ M) : ∫ ω, lin n y ω ^ 4 ∂(nuP n c) ≤ 12 * M ^ 2 := by
  have g := (interface_proved.gaussianMoments c n he y).2.2 2 (by norm_num)
  change HiggsIF.torusExp (ZMod n) c (fun ω => lin n y ω ^ 4) ≤ _ at g
  rw [tor_nu (int4 n c y)] at g
  refine g.trans ?_
  have S0 : 0 ≤ ∑ p, y p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize ∑ p, y p ^ 2 = S at hM S0
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_pos 1
  have e2 : Real.exp 1 ^ 2 ≤ 8 := by nlinarith
  have e3 : (((2 * 2 : ℕ).factorial : ℕ) : ℝ) * (Real.exp 1 * S / (2 * ((2 : ℕ) : ℝ))) ^ 2 = 3 / 2 * (Real.exp 1 ^ 2 * S ^ 2) := by
    have : (((2 * 2 : ℕ).factorial : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [this]; push_cast; ring
  rw [e3]
  have e5 := mul_le_mul e2 (pow_le_pow_left₀ S0 hM 2) (sq_nonneg _) (by norm_num)
  linarith

/-- the bound of the characteristic function on the torus. -/
theorem torus_low (he : Even n) {M m s : ℝ} (hM : ∑ p, y p ^ 2 ≤ M) (hm : m ≤ ∫ ω, lin n y ω ^ 2 ∂(nuP n c)) (hs : 0 < s) (hs1 : s ^ 2 * M ≤ 2) :
    ‖HiggsIF.torusExp (ZMod n) c fun ω => Complex.exp (Complex.I * ((s * lin n y ω : ℝ) : ℂ))‖ ≤ 1 - s ^ 2 * m / 2 + 2 * s ^ 3 * (M + 12 * M ^ 2) := by
  obtain ⟨g1, g2, -⟩ := interface_proved.gaussianMoments c n he y
  change HiggsIF.torusExp (ZMod n) c (lin n y) = 0 at g1
  change HiggsIF.torusExp (ZMod n) c (fun ω => lin n y ω ^ 2) ≤ _ at g2
  rw [tor_nu (int1 n c y)] at g1
  rw [tor_nu (int2 n c y)] at g2
  have hE : Measurable fun ω => Complex.exp (Complex.I * ((s * lin n y ω : ℝ) : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul (lin_meas n y))))
  rw [tor_nu (TorusLibF.integrable_of_bdd n c _ hE ⟨1, fun ω => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]⟩)]
  exact char_low (lin_meas n y) (int_nu (int1 n c y)) (int_nu (int2 n c y)) (int_nu (int4 n c y)) g1 (g2.trans hM) hm (fourth n c y he hM) hs hs1

end Mom

/-! ## the source -/

theorem sqrt_eps {δ₀ : ℝ} (hδ : 0 < δ₀) (N : ℕ) : Real.sqrt (eps δ₀ N) ^ 3 = Real.sqrt δ₀ ^ 3 * (Real.sqrt 5 ^ (3 * N))⁻¹ := by
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, sq5, DerP.sqrt_six (DerP.eps_pos' δ₀ hδ N).le, DerP.sqrt_six hδ.le, eps, div_pow, div_eq_mul_one_div]

/-- the profile. -/
def psi (δ₀ s : ℝ) (τ : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (s / Real.sqrt δ₀ ^ 3) * τ (δ₀⁻¹ * t)

theorem psi_smo {δ₀ s : ℝ} (hδ : 0 < δ₀) {τ : ℝ → ℝ} (h : Smo τ) : Smo (psi δ₀ s τ) := by
  have h1 := LimP.smo_aff h (inv_ne_zero hδ.ne') 0
  simp only [sub_zero] at h1
  exact LimP.smo_cmul (Real.sqrt (s / Real.sqrt δ₀ ^ 3)) h1

theorem cof_psi {δ₀ s : ℝ} (hδ : 0 < δ₀) (hs : 0 < s) (χ τ : ℝ → ℝ) (N n : ℕ) [NeZero n] (p : HiggsIF.Plaq (ZMod n)) :
    DerP.cof (eps δ₀ N) (tsrc χ (psi δ₀ s τ)) p = s * bb δ₀ N χ τ p := by
  have n1 : HiggsIF.d02 ≠ HiggsIF.d01 := by decide
  have n2 : HiggsIF.d12 ≠ HiggsIF.d01 := by decide
  obtain ⟨x, d⟩ := p
  have hd : d = HiggsIF.d01 ∨ d = HiggsIF.d02 ∨ d = HiggsIF.d12 := by revert d; decide
  rcases hd with rfl | rfl | rfl
  · rw [DerP.cof_01, sqrt_eps hδ]
    simp only [bb, ite_true, psi]
    have a2 : Real.sqrt (s / Real.sqrt δ₀ ^ 3) * Real.sqrt (s / Real.sqrt δ₀ ^ 3) = s / Real.sqrt δ₀ ^ 3 := Real.mul_self_sqrt (by positivity)
    have r : ∀ t : ℝ, δ₀⁻¹ * (eps δ₀ N * t) = t / 5 ^ N := fun t => by unfold eps; field_simp
    rw [r, r, show eps δ₀ N = δ₀ / 5 ^ N from rfl]
    have hd : Real.sqrt δ₀ ^ 3 ≠ 0 := by positivity
    generalize χ (δ₀ / 5 ^ N * (x 2).valMinAbs) = A
    generalize τ (((x 0).valMinAbs + 1 / 2) / 5 ^ N) = B
    generalize τ (((x 1).valMinAbs + 1 / 2) / 5 ^ N) = D
    calc _ = (Real.sqrt (s / Real.sqrt δ₀ ^ 3) * Real.sqrt (s / Real.sqrt δ₀ ^ 3)) * Real.sqrt δ₀ ^ 3 * ((Real.sqrt 5 ^ (3 * N))⁻¹ * (B * D * A)) := by ring
      _ = _ := by rw [a2, div_mul_cancel₀ _ hd]
  · rw [DerP.cof_02]; simp [bb, n1]
  · rw [DerP.cof_12]; simp [bb, n2]

theorem Zbox_psi (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) {s : ℝ} (hs : 0 < s) (χ τ : ℝ → ℝ) (N n : ℕ) [NeZero n] : Zbox δ₀ ℓ δm N n (tsrc χ (psi δ₀ s τ)) =
    HiggsIF.torusExp (ZMod n) (goalCoeffs δ₀ ℓ N δm hδ) fun ω => Complex.exp (Complex.I * ((s * lin n (bb δ₀ N χ τ) ω : ℝ) : ℂ)) := by
  rw [R2.Zbox_eq δ₀ ℓ δm hδ]
  congr 1
  funext ω
  unfold R2.obs
  congr 3
  unfold lin
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← cof_psi hδ hs χ τ N n p]
  rfl

end LowP

open LowP NtL Higgs3dCurv HiggsBridge Filter Topology in
/-- **E3.** -/
theorem srcLow : SrcLow := by
  intro δ₀ hδ ℓ j hj hje δm N₀ n₀ c₁ hc₁ hF
  let κ : ℝ := min 1 (c₁ / 4000)
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ c₁ / 4000 := min_le_right _ _
  let s : ℝ := min (1 / 800) (c₁ / 1000000000)
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 800 := min_le_left _ _
  have hs2 : s ≤ c₁ / 1000000000 := min_le_right _ _
  obtain ⟨τ, t1, t2, t3⟩ := smooth_tent (ε := κ / 2) (by positivity) (by linarith)
  have t4 : ∀ u, |τ u| ≤ 2 := fun u => by
    have a := abs_le.1 (t2 u)
    have b := Tn_01 u
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨psi δ₀ s τ, κ / 2 * δ₀, s ^ 2 * c₁ / 16, psi_smo hδ t1, by positivity, by positivity, fun χ hχ => ?_⟩
  -- the level
  have hlim : Tendsto (fun N : ℕ => 1 / (5 : ℝ) ^ N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show 0 < κ / 2 by positivity))
  refine ⟨max N₀ N₁, fun N hN => ⟨max (n₀ N) (4 * 5 ^ N), fun n hn hadm => ?_⟩⟩
  haveI : NeZero n := ⟨admissible_ne_zero j N n hj hadm⟩
  have he := admissible_even j N n hje hadm
  have h1 := hF N ((le_max_left _ _).trans hN) n hadm ((le_max_left _ _).trans hn)
  have h2 : ∑ p : Pl n, (wXP N p - bb δ₀ N χ τ p) ^ 2 ≤ c₁ / 4 := by
    refine (dd_sq ((le_max_right _ _).trans hn) hδ (show 0 < κ / 2 by positivity) hχ t4 t3 t2).trans ?_
    have r1 := (hN₁ N ((le_max_right _ _).trans hN)).le
    have r0 : 0 ≤ 1 / (5 : ℝ) ^ N := by positivity
    have r2 : (κ / 2 + 1 / (5 : ℝ) ^ N) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have r3 : κ ^ 2 ≤ κ := by nlinarith
    linarith
  have h3 := second n (goalCoeffs δ₀ ℓ N (δm N n) hδ) (bb δ₀ N χ τ) he (wXP N) h1 h2
  show ‖Zbox δ₀ ℓ (δm N n) N n (tsrc χ (psi δ₀ s τ))‖ ≤ 1 - s ^ 2 * c₁ / 16
  rw [Zbox_psi δ₀ ℓ (δm N n) hδ hs]
  refine (torus_low n _ _ he (bb_sq hδ hχ t4 t3) h3 hs (by nlinarith)).trans ?_
  have h4 : s ^ 2 * s ≤ s ^ 2 * (c₁ / 1000000000) := mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
  have h5 : 0 ≤ s ^ 2 * c₁ := by positivity
  nlinarith

end

end PaperLean

#print axioms PaperLean.srcLow
