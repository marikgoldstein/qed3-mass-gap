import PaperUnG
import PaperUnL2

/-!
# The elementary pieces of `LitGauge`: `QbF`, `PoiM`, `PoiT`, `Bub0`, `Bub1` PROVED

* positions in a unit cube (`pos`, `prj_shift`, `pos_shift`, `pos_sub`), sums over the fine lattice;
* `qbF` : the composed average of a bond field is a mean over the points of a cube and the points of a line; its kernel is the tent of two cubes;
* `poiM`, `poiT` : Poincare inequalities, from `Balaban.blockPoincare_latticeEnergy` (S. Armstrong, balaban-lean, Apache-2.0) and one comparison of the two means;
* `bub0`, `bub1` : products of piecewise linear profiles of the position. For `bub1` the profile in the direction of the bond lives in the upper half of the cube, where the own cube has more than half of the tent.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

namespace El

variable {M N : ℕ} [NeZero M]

/-! ## positions in a unit cube -/

/-- the position of a fine point in its unit cube, in the direction `i`. -/
def pos (N h : ℕ) (x : Si (side M N)) (i : Fin 3) : ℕ := (x i).val % 5 ^ (N - h)

theorem pos_lt {h : ℕ} (x : Si (side M N)) (i : Fin 3) : pos N h x i < 5 ^ (N - h) := Nat.mod_lt _ (by positivity)

theorem cast_div {n m l : ℕ} (hn : n = m * l) (u : ℕ) : ((((u : ZMod n)).val / l : ℕ) : ZMod m) = ((u / l : ℕ) : ZMod m) := by
  rw [ZMod.val_natCast, hn, Nat.mod_mul_left_div_self, ZMod.natCast_mod]

theorem prj_val {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) (i : Fin 3) : prj N h x i = (((x i).val / 5 ^ (N - h) : ℕ) : ZMod (side M h)) := by
  rw [Unc.L2P.prj_eq hh]; rfl

theorem ev_apply (n : ℕ) (μ i : Fin 3) : ev n μ i = if i = μ then 1 else 0 := by
  show (Pi.single μ 1 : Si n) i = _
  rw [Pi.single_apply]

theorem add_apply (x : Si (side M N)) (μ : Fin 3) (j : ℕ) (i : Fin 3) :
    (x + j • ev (side M N) μ : Si (side M N)) i = if i = μ then (((x i).val + j : ℕ) : ZMod (side M N)) else x i := by
  rw [Pi.add_apply, Pi.smul_apply, ev_apply]
  split_ifs with h
  · rw [nsmul_eq_mul, mul_one, Nat.cast_add, ZMod.natCast_zmod_val]
  · rw [smul_zero, add_zero]

theorem prj_shift {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) (μ : Fin 3) (j : ℕ) :
    prj N h (x + j • ev _ μ) = prj N h x + ((pos N h x μ + j) / 5 ^ (N - h)) • ev _ μ := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, ev_apply, prj_val hh, prj_val hh, add_apply]
  split_ifs with e
  · subst e
    rw [cast_div (Unc.L2P.side_sub hh), nsmul_eq_mul, mul_one, ← Nat.cast_add]
    congr 1
    have h1 := Nat.div_add_mod (x i).val (5 ^ (N - h))
    conv_lhs => rw [← h1, add_assoc]
    exact Nat.mul_add_div (by positivity) _ _
  · rw [smul_zero, add_zero]

theorem pos_shift {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) (μ : Fin 3) (j : ℕ) (i : Fin 3) :
    pos N h (x + j • ev _ μ) i = if i = μ then (pos N h x i + j) % 5 ^ (N - h) else pos N h x i := by
  unfold pos
  rw [add_apply]
  split_ifs with e
  · rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Dvd.intro_left _ (Unc.L2P.side_sub hh).symm), Nat.mod_add_mod]
  · rfl

theorem prj_step {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) (μ : Fin 3) :
    prj N h (x + ev _ μ) = prj N h x + ((pos N h x μ + 1) / 5 ^ (N - h)) • ev _ μ := by simpa using prj_shift hh x μ 1

theorem pos_step {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) (μ i : Fin 3) :
    pos N h (x + ev _ μ) i = if i = μ then (pos N h x i + 1) % 5 ^ (N - h) else pos N h x i := by simpa using pos_shift hh x μ 1 i

/-- the offsets of a point of the sub-cube with offset `o`. -/
theorem pos_sub {h : ℕ} (hh : h < N) {x : Si (side M N)} {y : Si (side M h)} {o : Offs} (hx : prj N (h + 1) x = MiP.pts h y o) (i : Fin 3) :
    (o i : ℕ) * 5 ^ (N - (h + 1)) ≤ pos N h x i ∧ pos N h x i < ((o i : ℕ) + 1) * 5 ^ (N - (h + 1)) := by
  have h0 : MiP.ofs h (prj N (h + 1) x) = o := by rw [hx, MiP.ofs_pts]
  have h1 : (o i : ℕ) = (prj N (h + 1) x i).val % 5 := by rw [← h0]; rfl
  have h2 : (prj N (h + 1) x i).val = (x i).val / 5 ^ (N - (h + 1)) := by
    rw [prj_val (show h + 1 ≤ N from hh)]
    refine ZMod.val_natCast_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Unc.L2P.side_sub (show h + 1 ≤ N from hh)]
    exact ZMod.val_lt _
  have h3 : 5 ^ (N - h) = 5 ^ (N - (h + 1)) * 5 := by rw [← pow_succ]; congr 1; omega
  have h4 : pos N h x i / 5 ^ (N - (h + 1)) = (o i : ℕ) := by
    unfold pos
    rw [h3, Nat.mod_mul_right_div_self, h1, h2]
  have hp : 0 < 5 ^ (N - (h + 1)) := by positivity
  refine ⟨by rw [← h4]; exact Nat.div_mul_le_self _ _, ?_⟩
  rw [← Nat.div_lt_iff_lt_mul hp, h4]
  exact Nat.lt_succ_self _

/-! ## sums over the fine lattice -/

theorem wt_pos (N h : ℕ) : 0 < wt N h := by unfold wt; positivity

theorem wt_card (N h : ℕ) : wt N h * 125 ^ (N - h) = 1 := by unfold wt; rw [← mul_pow]; norm_num

theorem card_fil {h : ℕ} (hh : h ≤ N) (y : Si (side M h)) : ((univ.filter fun x : Si (side M N) => prj N h x = y).card : ℝ) = 125 ^ (N - h) := by exact_mod_cast MiP.card_fib hh y

theorem sum_fil {h : ℕ} (f : Si (side M N) → ℝ) : ∑ y : Si (side M h), ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x = ∑ x, f x := Finset.sum_fiberwise _ _ _

/-- sums of functions of the unit cube. -/
theorem sum_prj {h : ℕ} (hh : h ≤ N) (G : Si (side M h) → ℝ) : wt N h * ∑ x : Si (side M N), G (prj N h x) = ∑ y, G y := by
  rw [← sum_fil (h := h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G y) fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul, card_fil hh, ← mul_assoc, wt_card, one_mul]

/-- a mean over a unit cube. -/
theorem mean_sq {h : ℕ} (hh : h ≤ N) (y : Si (side M h)) (f : Si (side M N) → ℝ) :
    (wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x) ^ 2 ≤ wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := univ.filter fun x : Si (side M N) => prj N h x = y) (f := f)
  rw [card_fil hh] at h1
  have h2 := wt_card N h
  have h3 := wt_pos N h
  calc _ = wt N h * (wt N h * (∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x) ^ 2) := by ring
    _ ≤ wt N h * (wt N h * (125 ^ (N - h) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x ^ 2)) := by gcongr
    _ = wt N h * ((wt N h * 125 ^ (N - h)) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x ^ 2) := by ring
    _ = _ := by rw [h2, one_mul]

theorem sum_shift {E : Type*} [AddCommMonoid E] (v : Si (side M N)) (f : Si (side M N) → E) : ∑ x, f (x + v) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight v) f

/-! ## the average as a mean over lines -/

theorem sum_range_mul' {E : Type*} [AddCommMonoid E] (a b : ℕ) (f : ℕ → E) : ∑ J ∈ range (a * b), f J = ∑ s ∈ range a, ∑ j ∈ range b, f (s * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem sum_fib_shift {E : Type*} [AddCommMonoid E] {i : ℕ} (hi : i ≤ N) (z : Si (side M i)) (s : ℕ) (μ : Fin 3) (f : Si (side M N) → E) :
    ∑ x ∈ MiP.fib N i (z + s • ev _ μ), f x = ∑ x ∈ MiP.fib N i z, f (x + (s * 5 ^ (N - i)) • ev _ μ) := by
  refine (Finset.sum_equiv (Equiv.addRight ((s * 5 ^ (N - i)) • ev (side M N) μ)) (fun x => ?_) fun x _ => rfl).symm
  rw [MiP.mem_fib, MiP.mem_fib, Equiv.coe_addRight, MiP.prj_adds hi]
  exact (add_left_inj _).symm

/-- the composed average as the mean over the points of the cube and the points of a line. -/
theorem Qb_line {h : ℕ} (hh : h ≤ N) (A : Bf M N) (y : Si (side M h)) (μ : Fin 3) :
    Qb N h A (y, μ) = (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ MiP.fib N h y, (1 / 5 : ℂ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), A (x + j • ev _ μ, μ) := by
  induction hk : N - h generalizing h with
  | zero =>
    have : h = N := by omega
    subst this
    rw [MiP.fib_self, MiP.Qb_self]; simp
  | succ k ih =>
    have hhN : h < N := by omega
    have hk' : N - (h + 1) = k := by omega
    rw [MiP.Qb_lt' hhN, MiP.sum_fib hhN, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl fun s _ => ih (h := h + 1) (by omega) (MiP.pts h y t + s • ev _ μ) hk']
    rw [Finset.sum_congr rfl fun s _ => by rw [sum_fib_shift (show h + 1 ≤ N by omega), hk']]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, show 5 ^ (k + 1) = 5 * 5 ^ k by rw [pow_succ, mul_comm], sum_range_mul']
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by rw [add_assoc, ← add_smul]]
    rw [pow_succ, pow_succ]
    ring

/-- a mean with the tent is a mean over lines. -/
theorem tent_line {h : ℕ} (μ : Fin 3) (y : Si (side M h)) (f : Si (side M N) → ℝ) :
    ∑ x, tent h μ y x * f x = ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), f (x + j • ev _ μ) := by
  have h1 : ∀ x : Si (side M N), tent h μ y x * f x = (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), if prj N h (x - j • ev _ μ) = y then f x else 0 := by
    intro x
    unfold tent
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := univ.filter _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_shift (j • ev (side M N) μ), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_sub_cancel_right]

theorem Qr_line {h : ℕ} (hh : h ≤ N) (A : Bo (side M N) → ℝ) (y : Si (side M h)) (μ : Fin 3) :
    Qr h A (y, μ) = wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), A (x + j • ev _ μ, μ) := by
  unfold Qr wt
  rw [Qb_line hh]
  have e : ∀ r : ℝ, ∀ z : ℂ, z = (r : ℂ) → z.re = r := fun r z hz => by rw [hz, Complex.ofReal_re]
  refine e _ _ ?_
  push_cast
  rfl

theorem tent_supp {h : ℕ} (hh : h ≤ N) {μ : Fin 3} {y : Si (side M h)} {x : Si (side M N)} (hx : tent h μ y x ≠ 0) : prj N h x = y ∨ prj N h x = y + ev _ μ := by
  by_contra hc
  push Not at hc
  refine hx ?_
  unfold tent
  rw [Finset.sum_eq_zero, mul_zero]
  intro j hj
  rw [Finset.mem_range] at hj
  refine ite_eq_right fun e => ?_
  have h1 := prj_shift hh (x - j • ev _ μ) μ j
  rw [sub_add_cancel, e] at h1
  have h2 := pos_lt (h := h) (x - j • ev (side M N) μ) μ
  have h3 : (pos N h (x - j • ev _ μ) μ + j) / 5 ^ (N - h) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  interval_cases h4 : (pos N h (x - j • ev _ μ) μ + j) / 5 ^ (N - h)
  · exact hc.1 (by rw [h1, zero_smul, add_zero])
  · exact hc.2 (by rw [h1, one_smul])

theorem fifth_pow (k : ℕ) : (1 / 5 : ℝ) ^ k * 5 ^ k = 1 := by rw [← mul_pow]; norm_num

theorem tent_nn {h : ℕ} (μ : Fin 3) (y : Si (side M h)) (x : Si (side M N)) : 0 ≤ tent h μ y x := by
  unfold tent
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

theorem tent_sum {h : ℕ} (μ : Fin 3) (x : Si (side M N)) : ∑ y : Si (side M h), tent h μ y x = 1 := by
  unfold tent
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact fifth_pow _

/-- **the average as a mean over lines.** -/
theorem qbF : QbF := by
  intro M N h _ hh
  refine ⟨fun A y μ => ?_, fun A y μ => Qr_line hh A y μ, fun μ x => ⟨fun y => ⟨tent_nn μ y x, ?_, tent_supp hh⟩, tent_sum μ x⟩⟩
  · rw [Qr_line hh, tent_line μ y fun x => A (x, μ)]
  · rw [← tent_sum (h := h) μ x]
    exact Finset.single_le_sum (f := fun y => tent h μ y x) (fun y _ => tent_nn μ y x) (Finset.mem_univ y)

/-! ## Poincare inequalities -/

theorem nS_Dn {h : ℕ} (ν : Fin 3) (f : Si (side M N) → ℝ) : nS N h (Dn h ν f) = wt N h * ((5 : ℝ) ^ (N - h)) ^ 2 * ∑ x, (f (x + ev _ ν) - f x) ^ 2 := by
  unfold nS Dn
  rw [mul_assoc, Finset.mul_sum (a := ((5 : ℝ) ^ (N - h)) ^ 2)]
  simp only [mul_pow]

theorem nS_nn {h : ℕ} {ι : Type} [Fintype ι] (f : ι → ℝ) : 0 ≤ nS N h f := mul_nonneg (wt_pos N h).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem poi_mean {h : ℕ} (hh : h ≤ N) (f : Si (side M N) → ℝ) : nS N h f ≤ 3 / 2 * ∑ ν, nS N h (Dn h ν f) + ∑ y : Si (side M h), mnS h f y ^ 2 := by
  have hl : side M N = 5 ^ (N - h) * side M h := by rw [Unc.L2P.side_sub hh, mul_comm]
  have h0 : 0 < 5 ^ (N - h) := by positivity
  have h1 := Balaban.sum_sq_eq_sum_sq_sub_add (d := 3) hl h0 f
  have h2 := Balaban.blockPoincare_latticeEnergy (d := 3) hl h0 f
  have h3 : ∀ x, Balaban.blockProjection (5 ^ (N - h)) (side M h) f x = mnS h f (prj N h x) := by
    intro x
    rw [Balaban.blockProjection_apply, Balaban.blockAverage_apply, ← Unc.L2P.fib_eq hh, ← Unc.L2P.prj_eq hh, ← Unc.L2P.pow_cast]
    rfl
  have h4 : ∑ ν, nS N h (Dn h ν f) = wt N h * ((5 : ℝ) ^ (N - h)) ^ 2 * Balaban.latticeEnergy (d := 3) (ℓ := side M N) f := by
    rw [Finset.sum_congr rfl fun ν _ => nS_Dn ν f, ← Finset.mul_sum, Finset.sum_comm]
    rfl
  have h5 := sum_prj hh (M := M) (N := N) (h := h) fun y => mnS h f y ^ 2
  have h6 : nS N h f = wt N h * ∑ x, (f x - Balaban.blockProjection (5 ^ (N - h)) (side M h) f x) ^ 2 + ∑ y : Si (side M h), mnS h f y ^ 2 := by
    unfold nS
    rw [h1, mul_add]
    simp only [h3]
    rw [h5]
  rw [h6, h4]
  have h7 := mul_le_mul_of_nonneg_left h2 (wt_pos N h).le
  push_cast at h7
  linarith

/-- **Poincare inequality for the block mean.** -/
theorem poiM : PoiM := by
  refine ⟨3 / 2, by norm_num, fun M N h _ hh f => ?_⟩
  have h1 := poi_mean hh f
  have h2 : 0 ≤ ∑ y : Si (side M h), mnS h f y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- a shift by `j` steps costs at most `j` differences. -/
theorem shift_sq (μ : Fin 3) (f : Si (side M N) → ℝ) (j : ℕ) : ∑ x, (f (x + j • ev _ μ) - f x) ^ 2 ≤ (j : ℝ) ^ 2 * ∑ x, (f (x + ev _ μ) - f x) ^ 2 := by
  have h1 : ∀ x, f (x + j • ev _ μ) - f x = ∑ i ∈ range j, (f (x + i • ev _ μ + ev _ μ) - f (x + i • ev _ μ)) := by
    intro x
    have := Finset.sum_range_sub (fun i => f (x + i • ev _ μ)) j
    simp only [zero_smul, add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, one_smul, add_assoc]
  have h2 : ∀ x, (f (x + j • ev _ μ) - f x) ^ 2 ≤ j * ∑ i ∈ range j, (f (x + i • ev _ μ + ev _ μ) - f (x + i • ev _ μ)) ^ 2 := by
    intro x
    rw [h1 x]
    have h3 := sq_sum_le_card_mul_sum_sq (s := range j) (f := fun i => f (x + i • ev _ μ + ev _ μ) - f (x + i • ev _ μ))
    rw [Finset.card_range] at h3
    exact h3
  have h4 : ∀ i : ℕ, ∑ x, (f (x + i • ev _ μ + ev _ μ) - f (x + i • ev _ μ)) ^ 2 = ∑ x, (f (x + ev _ μ) - f x) ^ 2 := fun i => by
    exact sum_shift (i • ev (side M N) μ) (fun x => (f (x + ev _ μ) - f x) ^ 2)
  calc ∑ x, (f (x + j • ev _ μ) - f x) ^ 2 ≤ ∑ x, (j : ℝ) * ∑ i ∈ range j, (f (x + i • ev _ μ + ev _ μ) - f (x + i • ev _ μ)) ^ 2 := Finset.sum_le_sum fun x _ => h2 x
    _ = (j : ℝ) * ∑ i ∈ range j, ∑ x, (f (x + i • ev _ μ + ev _ μ) - f (x + i • ev _ μ)) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (j : ℝ) * ∑ _i ∈ range j, ∑ x, (f (x + ev _ μ) - f x) ^ 2 := by simp only [h4]
    _ = (j : ℝ) ^ 2 * ∑ x, (f (x + ev _ μ) - f x) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- the block mean and the tent mean differ by differences in the direction `μ`. -/
theorem mean_tent {h : ℕ} (hh : h ≤ N) (μ : Fin 3) (f : Si (side M N) → ℝ) :
    ∑ y : Si (side M h), (mnS h f y - wt N h * ∑ x, tent h μ y x * f x) ^ 2 ≤ nS N h (Dn h μ f) := by
  set l : ℕ := 5 ^ (N - h) with hl
  have hl0 : (0 : ℝ) < l := by rw [hl]; positivity
  have hlr : (l : ℝ) = 5 ^ (N - h) := by rw [hl]; push_cast; rfl
  have hli : (1 / 5 : ℝ) ^ (N - h) = (l : ℝ)⁻¹ := by rw [hlr, one_div, inv_pow]
  have h1 : ∀ y : Si (side M h), (mnS h f y - wt N h * ∑ x, tent h μ y x * f x) ^ 2 ≤
      wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), (l : ℝ)⁻¹ * ∑ j ∈ range l, (f (x + j • ev _ μ) - f x) ^ 2 := by
    intro y
    have h2 : mnS h f y - wt N h * ∑ x, tent h μ y x * f x = wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), (l : ℝ)⁻¹ * ∑ j ∈ range l, (f x - f (x + j • ev _ μ)) := by
      rw [tent_line, hli]
      show wt N h * _ - _ = _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hl0.ne', one_mul]
    rw [h2]
    refine (mean_sq hh y _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (wt_pos N h).le)
    have h3 := sq_sum_le_card_mul_sum_sq (s := range l) (f := fun j => f x - f (x + j • ev _ μ))
    rw [Finset.card_range] at h3
    rw [mul_pow]
    calc _ ≤ (l : ℝ)⁻¹ ^ 2 * (l * ∑ j ∈ range l, (f x - f (x + j • ev _ μ)) ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (l : ℝ)⁻¹ * ∑ j ∈ range l, (f x - f (x + j • ev _ μ)) ^ 2 := by field_simp
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum, sum_fil (h := h) fun x => (l : ℝ)⁻¹ * ∑ j ∈ range l, (f (x + j • ev _ μ) - f x) ^ 2, ← Finset.mul_sum, Finset.sum_comm, nS_Dn, ← hlr, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (wt_pos N h).le
  have h4 : ∑ j ∈ range l, ∑ x, (f (x + j • ev _ μ) - f x) ^ 2 ≤ ∑ _j ∈ range l, (l : ℝ) ^ 2 * ∑ x, (f (x + ev _ μ) - f x) ^ 2 := by
    refine Finset.sum_le_sum fun j hj => (shift_sq μ f j).trans ?_
    have h5 : (j : ℝ) ≤ l := by exact_mod_cast (Finset.mem_range.1 hj).le
    have h6 : 0 ≤ ∑ x, (f (x + ev _ μ) - f x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  calc _ ≤ (l : ℝ)⁻¹ * (l * ((l : ℝ) ^ 2 * ∑ x, (f (x + ev _ μ) - f x) ^ 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- **Poincare inequality for the tents.** -/
theorem poiT : PoiT := by
  refine ⟨4, by norm_num, fun M N h _ hh μ f => ?_⟩
  have h1 := poi_mean hh f
  have h2 := mean_tent hh μ f
  have h3 : nS N h (Dn h μ f) ≤ ∑ ν, nS N h (Dn h ν f) := Finset.single_le_sum (f := fun ν => nS N h (Dn h ν f)) (fun ν _ => nS_nn _) (Finset.mem_univ μ)
  have h4 : ∑ y : Si (side M h), mnS h f y ^ 2 ≤ 2 * ∑ y : Si (side M h), (mnS h f y - wt N h * ∑ x, tent h μ y x * f x) ^ 2 + 2 * ∑ y : Si (side M h), (wt N h * ∑ x, tent h μ y x * f x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    nlinarith [sq_nonneg (mnS h f y - 2 * (wt N h * ∑ x, tent h μ y x * f x))]
  have h5 : 0 ≤ ∑ y : Si (side M h), (wt N h * ∑ x, tent h μ y x * f x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : 0 ≤ nS N h (Dn h μ f) := nS_nn _
  rw [mul_add]
  linarith

/-! ## bubbles: products of profiles of the position in the unit cube -/

/-- a profile on the positions `0, …, l-1`: between 0 and 1, steps and end values at most `c/l`. -/
structure Prof (l : ℕ) (c : ℝ) (f : ℕ → ℝ) : Prop where
  nn : ∀ t, 0 ≤ f t
  le : ∀ t, f t ≤ 1
  lip : ∀ t, t + 1 < l → |f (t + 1) - f t| ≤ c / l
  z0 : f 0 ≤ c / l
  z1 : ∀ t, t + 1 = l → f t ≤ c / l

def bub (N h : ℕ) (f : Fin 3 → ℕ → ℝ) (x : Si (side M N)) : ℝ := ∏ i, f i (pos N h x i)

section
variable {h : ℕ} {c : ℝ} {f : Fin 3 → ℕ → ℝ}

theorem bub_nn (hf : ∀ i, Prof (5 ^ (N - h)) c (f i)) (x : Si (side M N)) : 0 ≤ bub N h f x := Finset.prod_nonneg fun i _ => (hf i).nn _
theorem bub_le (hf : ∀ i, Prof (5 ^ (N - h)) c (f i)) (x : Si (side M N)) : bub N h f x ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hf i).nn _) fun i _ => (hf i).le _

/-- one step of a bubble times a function of the cube. -/
theorem bub_step (hh : h ≤ N) (hc : 0 ≤ c) (hf : ∀ i, Prof (5 ^ (N - h)) c (f i)) (J : Si (side M h) → ℝ) (x : Si (side M N)) (ν : Fin 3) :
    |J (prj N h (x + ev _ ν)) * bub N h f (x + ev _ ν) - J (prj N h x) * bub N h f x| ≤ c / (5 ^ (N - h) : ℕ) * (|J (prj N h x)| + |J (prj N h (x + ev _ ν))|) := by
  set l := 5 ^ (N - h) with hl
  have hl0 : 0 < l := by rw [hl]; positivity
  set R := ∏ i ∈ univ.erase ν, f i (pos N h x i) with hR
  have hR0 : 0 ≤ R := Finset.prod_nonneg fun i _ => (hf i).nn _
  have hR1 : R ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hf i).nn _) fun i _ => (hf i).le _
  have e0 : bub N h f x = f ν (pos N h x ν) * R := (Finset.mul_prod_erase univ (fun i => f i (pos N h x i)) (Finset.mem_univ ν)).symm
  have e1 : bub N h f (x + ev _ ν) = f ν ((pos N h x ν + 1) % l) * R := by
    unfold bub
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ ν), pos_step hh, ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [pos_step hh, ite_eq_right (Finset.ne_of_mem_erase hi)]
  have hp : pos N h x ν < l := pos_lt x ν
  have hcl : 0 ≤ c / (l : ℝ) := by positivity
  rcases Nat.lt_or_ge (pos N h x ν + 1) l with h1 | h1
  · have e2 : prj N h (x + ev _ ν) = prj N h x := by rw [prj_step hh, Nat.div_eq_of_lt h1, zero_smul, add_zero]
    rw [e0, e1, e2, Nat.mod_eq_of_lt h1]
    have h2 : J (prj N h x) * (f ν (pos N h x ν + 1) * R) - J (prj N h x) * (f ν (pos N h x ν) * R) = J (prj N h x) * ((f ν (pos N h x ν + 1) - f ν (pos N h x ν)) * R) := by ring
    rw [h2, abs_mul, abs_mul, abs_of_nonneg hR0]
    have h3 : |f ν (pos N h x ν + 1) - f ν (pos N h x ν)| * R ≤ c / l * 1 := mul_le_mul ((hf ν).lip _ h1) hR1 hR0 hcl
    nlinarith [abs_nonneg (J (prj N h x)), mul_le_mul_of_nonneg_left h3 (abs_nonneg (J (prj N h x))), mul_nonneg hcl (abs_nonneg (J (prj N h x)))]
  · have e2 : pos N h x ν + 1 = l := by omega
    rw [e0, e1, e2, Nat.mod_self]
    have a0 : f ν 0 * R ≤ c / l * 1 := mul_le_mul (hf ν).z0 hR1 hR0 hcl
    have a1 : f ν (pos N h x ν) * R ≤ c / l * 1 := mul_le_mul ((hf ν).z1 _ e2) hR1 hR0 hcl
    have b0 : 0 ≤ f ν 0 * R := mul_nonneg ((hf ν).nn _) hR0
    have b1 : 0 ≤ f ν (pos N h x ν) * R := mul_nonneg ((hf ν).nn _) hR0
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (J (prj N h (x + ev _ ν))) _, abs_mul (J (prj N h x)) _, abs_of_nonneg b0, abs_of_nonneg b1]
    nlinarith [mul_le_mul_of_nonneg_left a0 (abs_nonneg (J (prj N h (x + ev _ ν)))), mul_le_mul_of_nonneg_left a1 (abs_nonneg (J (prj N h x)))]

/-- the energy of a bubble field. -/
theorem bub_energy (hh : h ≤ N) (hc : 0 ≤ c) (hf : ∀ i, Prof (5 ^ (N - h)) c (f i)) (J : Si (side M h) → ℝ) :
    ∑ ν, nS N h (Dn h ν fun x : Si (side M N) => J (prj N h x) * bub N h f x) + nS N h (fun x : Si (side M N) => J (prj N h x) * bub N h f x) ≤ (12 * c ^ 2 + 1) * ∑ y, J y ^ 2 := by
  have hw := wt_pos N h
  have h1 : ∀ ν, nS N h (Dn h ν fun x : Si (side M N) => J (prj N h x) * bub N h f x) ≤ 4 * c ^ 2 * ∑ y, J y ^ 2 := by
    intro ν
    have h2 : ∀ x : Si (side M N), (Dn h ν (fun x : Si (side M N) => J (prj N h x) * bub N h f x) x) ^ 2 ≤ 2 * c ^ 2 * (J (prj N h x) ^ 2 + J (prj N h (x + ev _ ν)) ^ 2) := by
      intro x
      have h3 := bub_step hh hc hf J x ν
      have h4 : |Dn h ν (fun x : Si (side M N) => J (prj N h x) * bub N h f x) x| ≤ c * (|J (prj N h x)| + |J (prj N h (x + ev _ ν))|) := by
        unfold Dn
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 ^ (N - h))]
        have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 5 ^ (N - h))
        refine h5.trans (le_of_eq ?_)
        push_cast
        field_simp
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [sq_abs] at h6
      refine h6.trans ?_
      rw [mul_pow]
      have h7 : (|J (prj N h x)| + |J (prj N h (x + ev _ ν))|) ^ 2 ≤ 2 * (J (prj N h x) ^ 2 + J (prj N h (x + ev _ ν)) ^ 2) := by
        rw [← sq_abs (J (prj N h x)), ← sq_abs (J (prj N h (x + ev _ ν)))]
        nlinarith [sq_nonneg (|J (prj N h x)| - |J (prj N h (x + ev _ ν))|)]
      nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg c)]
    unfold nS
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h2 x) hw.le).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_shift (ev (side M N) ν) fun x => J (prj N h x) ^ 2]
    have h8 := sum_prj hh (M := M) (N := N) (h := h) fun y => J y ^ 2
    rw [← h8]; ring
  have h9 : nS N h (fun x : Si (side M N) => J (prj N h x) * bub N h f x) ≤ ∑ y, J y ^ 2 := by
    have h8 := sum_prj hh (M := M) (N := N) (h := h) fun y => J y ^ 2
    rw [← h8]
    unfold nS
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hw.le
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (bub_nn hf x) (bub_le hf x))
  have h10 : ∑ ν : Fin 3, nS N h (Dn h ν fun x : Si (side M N) => J (prj N h x) * bub N h f x) ≤ ∑ _ν : Fin 3, 4 * c ^ 2 * ∑ y, J y ^ 2 := Finset.sum_le_sum fun ν _ => h1 ν
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h10
  push_cast at h10
  linarith

end

/-! ## the two profiles -/

theorem cl_nn (a : ℝ) : 0 ≤ max 0 a := le_max_left _ _

/-- the symmetric profile. -/
def q0 (l : ℕ) (t : ℕ) : ℝ := max 0 (min (((t : ℝ) + 1) / l) (1 - (t : ℝ) / l))
/-- the profile in the upper half. -/
def q1 (l : ℕ) (t : ℕ) : ℝ := max 0 (min (min 1 (10 * (((t : ℝ) + 1) / l) - 5)) (5 * (1 - (t : ℝ) / l)))

theorem q0_prof {l : ℕ} (hl : 0 < l) : Prof l 10 (q0 l) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨fun t => le_max_left _ _, fun t => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · unfold q0
    refine max_le zero_le_one ((min_le_right _ _).trans ?_)
    have : 0 ≤ (t : ℝ) / l := by positivity
    linarith
  · unfold q0
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
    · push_cast
      rw [show ((t : ℝ) + 1 + 1) / l - ((t : ℝ) + 1) / l = 1 / l by ring, abs_of_pos (by positivity)]
      gcongr; norm_num
    · push_cast
      rw [show 1 - ((t : ℝ) + 1) / l - (1 - (t : ℝ) / l) = -(1 / l) by ring, abs_neg, abs_of_pos (by positivity)]
      gcongr; norm_num
  · unfold q0
    refine max_le (by positivity) ((min_le_left _ _).trans ?_)
    push_cast
    gcongr; norm_num
  · unfold q0
    refine max_le (by positivity) ((min_le_right _ _).trans ?_)
    have h1 : (l : ℝ) = t + 1 := by exact_mod_cast ht.symm
    rw [show 1 - (t : ℝ) / l = 1 / l by field_simp; linarith]
    gcongr; norm_num

theorem q1_prof {l : ℕ} (hl : 5 ≤ l) : Prof l 10 (q1 l) := by
  have hl0 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hl' : (0 : ℝ) < l := by linarith
  refine ⟨fun t => le_max_left _ _, fun t => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · unfold q1
    exact max_le zero_le_one ((min_le_left _ _).trans (min_le_left _ _))
  · unfold q1
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)) ?_))
    · rw [sub_self, abs_zero]; positivity
    · push_cast
      rw [show 10 * (((t : ℝ) + 1 + 1) / l) - 5 - (10 * (((t : ℝ) + 1) / l) - 5) = 10 / l by ring, abs_of_pos (by positivity)]
    · push_cast
      rw [show 5 * (1 - ((t : ℝ) + 1) / l) - 5 * (1 - (t : ℝ) / l) = -(5 / l) by ring, abs_neg, abs_of_pos (by positivity)]
      gcongr; norm_num
  · unfold q1
    refine max_le (by positivity) ((min_le_left _ _).trans ((min_le_right _ _).trans ?_))
    push_cast
    have : 1 / (l : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hl0
    have h2 : 0 ≤ 10 / (l : ℝ) := by positivity
    rw [zero_add]
    linarith
  · unfold q1
    refine max_le (by positivity) ((min_le_right _ _).trans ?_)
    have h1 : (l : ℝ) = t + 1 := by exact_mod_cast ht.symm
    rw [show 1 - (t : ℝ) / l = 1 / l by field_simp; linarith]
    rw [show 5 * (1 / (l : ℝ)) = 5 / l by ring]
    gcongr; norm_num

theorem q0_low {l' t : ℕ} (hl : 0 < l') (h1 : 2 * l' ≤ t) (h2 : t < 3 * l') : 2 / 5 ≤ q0 (5 * l') t := by
  have hl' : (0 : ℝ) < l' := by exact_mod_cast hl
  have a1 : (2 : ℝ) * l' ≤ t := by exact_mod_cast h1
  have a2 : (t : ℝ) + 1 ≤ 3 * l' := by exact_mod_cast h2
  unfold q0
  push_cast
  refine le_max_of_le_right (le_min ?_ ?_)
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith

theorem q1_low {l' t : ℕ} (hl : 0 < l') (h1 : 3 * l' ≤ t) (h2 : t < 4 * l') : 1 ≤ q1 (5 * l') t := by
  have hl' : (0 : ℝ) < l' := by exact_mod_cast hl
  have a1 : (3 : ℝ) * l' ≤ t := by exact_mod_cast h1
  have a2 : (t : ℝ) + 1 ≤ 4 * l' := by exact_mod_cast h2
  have b1 : 3 / 5 ≤ ((t : ℝ) + 1) / (5 * l') := by rw [le_div_iff₀ (by positivity)]; linarith
  have b2 : (t : ℝ) / (5 * l') ≤ 4 / 5 := by rw [div_le_iff₀ (by positivity)]; linarith
  unfold q1
  push_cast
  refine le_max_of_le_right (le_min (le_min le_rfl ?_) ?_) <;> linarith

theorem q1_supp {l t : ℕ} (h : q1 l t ≠ 0) : 1 / 2 ≤ ((t : ℝ) + 1) / l := by
  by_contra hc
  push Not at hc
  refine h ?_
  unfold q1
  refine max_eq_left ((min_le_left _ _).trans ((min_le_right _ _).trans ?_))
  linarith

/-! ## a function with given block means -/

/-- a sum over a unit cube is at least the sum over one of its sub-cubes. -/
theorem sub_low {h : ℕ} (hh : h < N) (y : Si (side M h)) (o : Offs) (F : Si (side M N) → ℝ) (hF : ∀ x, 0 ≤ F x) (v : ℝ) (hv : ∀ x, prj N (h + 1) x = MiP.pts h y o → v ≤ F x) :
    1 / 125 * v ≤ wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), F x := by
  have h1 : ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N (h + 1) x = MiP.pts h y o), F x ≤ ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), F x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hF x
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [MiP.prj_lt hh, hx.2, MiP.bls_pts]
  have h2 := Finset.card_nsmul_le_sum (univ.filter fun x : Si (side M N) => prj N (h + 1) x = MiP.pts h y o) F v fun x hx => hv x (Finset.mem_filter.1 hx).2
  rw [nsmul_eq_mul, card_fil (show h + 1 ≤ N from hh)] at h2
  have h3 : wt N h * 125 ^ (N - (h + 1)) = 1 / 125 := by
    have := wt_card N h
    rw [show N - h = N - (h + 1) + 1 by omega, pow_succ] at this
    linarith
  calc 1 / 125 * v = wt N h * (125 ^ (N - (h + 1)) * v) := by rw [← h3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) (wt_pos N h).le

theorem five_pow {h : ℕ} (hh : h < N) : 5 ^ (N - h) = 5 * 5 ^ (N - (h + 1)) := by rw [← pow_succ']; congr 1; omega

theorem bub0 : Bub0 := by
  refine ⟨1201 * (15625 / 8) ^ 2, by norm_num, fun M N h _ hh l => ?_⟩
  have hhN := hh.le
  set k := 5 ^ (N - (h + 1)) with hk
  have hk0 : 0 < k := by rw [hk]; positivity
  have e5 : 5 ^ (N - h) = 5 * k := five_pow hh
  let f : Fin 3 → ℕ → ℝ := fun _ => q0 (5 ^ (N - h))
  have hf : ∀ i, Prof (5 ^ (N - h)) 10 (f i) := fun i => q0_prof (by positivity)
  let m : Si (side M h) → ℝ := fun y => mnS h (bub (M := M) N h f) y
  have hm : ∀ y, 8 / 15625 ≤ m y := by
    intro y
    have h1 := sub_low hh y (fun _ => 2) (bub N h f) (bub_nn hf) (8 / 125) fun x hx => by
      have h2 : ∀ i, 2 / 5 ≤ f i (pos N h x i) := fun i => by
        obtain ⟨p1, p2⟩ := pos_sub hh hx i
        show 2 / 5 ≤ q0 (5 ^ (N - h)) _
        rw [e5]
        exact q0_low hk0 p1 p2
      unfold bub
      rw [Fin.prod_univ_three]
      have a0 := h2 0
      have a1 := h2 1
      have a2 := h2 2
      have b1 : (4 : ℝ) / 25 ≤ f 0 (pos N h x 0) * f 1 (pos N h x 1) := by nlinarith
      nlinarith
    calc (8 : ℝ) / 15625 = 1 / 125 * (8 / 125) := by norm_num
      _ ≤ _ := h1
  have hm0 : ∀ y, 0 < m y := fun y => lt_of_lt_of_le (by norm_num) (hm y)
  refine ⟨fun x => (l (prj N h x) / m (prj N h x)) * bub N h f x, ?_, ?_⟩
  · funext y
    show wt N h * _ = _
    rw [Finset.sum_congr rfl (g := fun x => l y / m y * bub N h f x) fun x hx => by beta_reduce; rw [(Finset.mem_filter.1 hx).2], ← Finset.mul_sum, mul_left_comm]
    show l y / m y * m y = l y
    rw [div_mul_cancel₀ _ (hm0 y).ne']
  · refine (bub_energy hhN (by norm_num) hf fun y => l y / m y).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h3 : (l y / m y) ^ 2 ≤ (15625 / 8) ^ 2 * l y ^ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos (hm0 y) 2)]
      have h4 : (8 / 15625 : ℝ) ^ 2 ≤ m y ^ 2 := pow_le_pow_left₀ (by norm_num) (hm y) 2
      nlinarith [sq_nonneg (l y), mul_le_mul_of_nonneg_left h4 (sq_nonneg (l y))]
    calc _ ≤ (12 * 10 ^ 2 + 1) * ((15625 / 8) ^ 2 * l y ^ 2) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = _ := by ring

/-! ## a bond field whose averages see `J` -/

/-- the weight of the own cube in the tent is at least `(position + 1)/l`. -/
theorem tent_low {h : ℕ} (hh : h ≤ N) (μ : Fin 3) (x : Si (side M N)) : ((pos N h x μ : ℝ) + 1) / (5 ^ (N - h) : ℕ) ≤ tent h μ (prj N h x) x := by
  have hp : pos N h x μ < 5 ^ (N - h) := pos_lt x μ
  have h1 : ∀ j ∈ range (pos N h x μ + 1), (if prj N h (x - j • ev _ μ) = prj N h x then (1 : ℝ) else 0) = 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine ite_eq_left ?_
    obtain ⟨z, hz⟩ : ∃ z, z = x - j • ev (side M N) μ := ⟨_, rfl⟩
    have e : x = z + j • ev _ μ := by rw [hz, sub_add_cancel]
    rw [← hz]
    have h2 := pos_shift hh z μ j μ
    rw [← e, ite_eq_left rfl] at h2
    have h4 : pos N h z μ < 5 ^ (N - h) := pos_lt z μ
    have h3 : pos N h z μ + j < 5 ^ (N - h) := by
      by_contra hc
      push Not at hc
      rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    have h5 := prj_shift hh z μ j
    rw [← e, Nat.div_eq_of_lt h3, zero_smul, add_zero] at h5
    exact h5.symm
  have h2 : ((pos N h x μ : ℝ) + 1) ≤ ∑ j ∈ range (5 ^ (N - h)), if prj N h (x - j • ev _ μ) = prj N h x then (1 : ℝ) else 0 := by
    calc ((pos N h x μ : ℝ) + 1) = ∑ _j ∈ range (pos N h x μ + 1), (1 : ℝ) := by simp
      _ = ∑ j ∈ range (pos N h x μ + 1), if prj N h (x - j • ev _ μ) = prj N h x then (1 : ℝ) else 0 := (Finset.sum_congr rfl h1).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hp) fun _ _ _ => by split_ifs <;> norm_num
  have h3 : (1 / 5 : ℝ) ^ (N - h) = ((5 ^ (N - h) : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div, inv_pow]
  unfold tent
  rw [h3, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem tent_form {h : ℕ} (hh : h ≤ N) (μ : Fin 3) (J : Si (side M h) → ℝ) (x : Si (side M N)) (τ : ℝ) (hτ : τ ≤ tent h μ (prj N h x) x) :
    (3 * τ - 1) / 2 * J (prj N h x) ^ 2 - (1 - τ) / 2 * J (prj N h x - ev _ μ) ^ 2 ≤ J (prj N h x) * ∑ y, tent h μ y x * J y := by
  set a := J (prj N h x) with ha
  set b := J (prj N h x - ev _ μ) with hb
  have h1 : ∀ y, -(1 / 2 * (a ^ 2 + b ^ 2)) * tent h μ y x + (if y = prj N h x then (a ^ 2 + 1 / 2 * (a ^ 2 + b ^ 2)) * tent h μ (prj N h x) x else 0) ≤ a * (tent h μ y x * J y) := by
    intro y
    have h0 := tent_nn μ y x
    split_ifs with e
    · subst e
      rw [← ha]
      apply le_of_eq; ring
    · by_cases h2 : tent h μ y x = 0
      · rw [h2]; simp
      · have h3 : prj N h x = y + ev _ μ := (tent_supp hh h2).resolve_left fun h => e h.symm
        have h4 : J y = b := by rw [hb, h3, add_sub_cancel_right]
        rw [h4, add_zero]
        nlinarith [mul_nonneg h0 (sq_nonneg (a + b))]
  have h2 := Finset.sum_le_sum fun y (_ : y ∈ (univ : Finset (Si (side M h)))) => h1 y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, tent_sum, Finset.sum_ite_eq' univ (prj N h x), ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum] at h2
  have h3 : 0 ≤ a ^ 2 + 1 / 2 * (a ^ 2 + b ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hτ h3]

/-- functions of the position do not see a shift by one unit cube. -/
theorem shift_cube {h : ℕ} (hh : h ≤ N) (μ : Fin 3) (w : Si (side M N) → ℝ) (hw : ∀ x x' : Si (side M N), (∀ i, pos N h x i = pos N h x' i) → w x = w x') (H : Si (side M h) → ℝ) :
    ∑ x : Si (side M N), w x * H (prj N h x - ev _ μ) = ∑ x : Si (side M N), w x * H (prj N h x) := by
  rw [← sum_shift (5 ^ (N - h) • ev (side M N) μ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MiP.prj_add hh, add_sub_cancel_right, hw _ x fun i => ?_]
  rw [pos_shift hh]
  split_ifs
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (pos_lt x i)]
  · rfl

theorem bub1 : Bub1 := by
  refine ⟨1201 * (15625 / 4) ^ 2, by norm_num, fun M N h _ hh J => ?_⟩
  have hhN := hh.le
  obtain ⟨k, hk⟩ : ∃ k, k = 5 ^ (N - (h + 1)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have e5 : 5 ^ (N - h) = 5 * k := by rw [hk]; exact five_pow hh
  have h5l : 5 ≤ 5 ^ (N - h) := by rw [e5]; omega
  let F : Fin 3 → Fin 3 → ℕ → ℝ := fun μ i => if i = μ then q1 (5 ^ (N - h)) else q0 (5 ^ (N - h))
  have hF : ∀ μ i, Prof (5 ^ (N - h)) 10 (F μ i) := fun μ i => by
    show Prof _ _ (if i = μ then q1 (5 ^ (N - h)) else q0 (5 ^ (N - h)))
    split_ifs
    · exact q1_prof h5l
    · exact q0_prof (by positivity)
  refine ⟨fun b => (15625 / 4 * J (prj N h b.1, b.2)) * bub N h (F b.2) b.1, ?_, ?_⟩
  · -- the averages see `J`
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun μ _ => ?_
    let τ : Si (side M N) → ℝ := fun x => ((pos N h x μ : ℝ) + 1) / (5 ^ (N - h) : ℕ)
    let Θ : Si (side M N) → ℝ := fun x => bub N h (F μ) x
    have hΘ : ∀ x, 0 ≤ Θ x := fun x => bub_nn (hF μ) x
    have hw := wt_pos N h
    have a1 : ∑ y, J (y, μ) * Qr h (fun b : Bo (side M N) => (15625 / 4 * J (prj N h b.1, b.2)) * bub N h (F b.2) b.1) (y, μ) =
        15625 / 4 * (wt N h * ∑ x, Θ x * (J (prj N h x, μ) * ∑ y, tent h μ y x * J (y, μ))) := by
      rw [Finset.sum_congr rfl fun y _ => by rw [(qbF M N h hhN).1]]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    have a2 : ∀ x, Θ x * ((3 * τ x - 1) / 2 * J (prj N h x, μ) ^ 2 - (1 - τ x) / 2 * J (prj N h x - ev _ μ, μ) ^ 2) ≤ Θ x * (J (prj N h x, μ) * ∑ y, tent h μ y x * J (y, μ)) :=
      fun x => mul_le_mul_of_nonneg_left (tent_form hhN μ (fun y => J (y, μ)) x (τ x) (tent_low hhN μ x)) (hΘ x)
    have a3 := shift_cube hhN μ (fun x : Si (side M N) => Θ x * ((1 - τ x) / 2)) (fun x x' hx => by
      show bub N h (F μ) x * ((1 - ((pos N h x μ : ℝ) + 1) / (5 ^ (N - h) : ℕ)) / 2) = bub N h (F μ) x' * ((1 - ((pos N h x' μ : ℝ) + 1) / (5 ^ (N - h) : ℕ)) / 2)
      unfold bub
      rw [hx μ, Finset.prod_congr rfl fun i _ => by rw [hx i]]) fun y => J (y, μ) ^ 2
    have a4 : ∑ x, Θ x * ((3 * τ x - 1) / 2 * J (prj N h x, μ) ^ 2 - (1 - τ x) / 2 * J (prj N h x - ev _ μ, μ) ^ 2) = ∑ x, Θ x * (2 * τ x - 1) * J (prj N h x, μ) ^ 2 := by
      have b1 : ∑ x, Θ x * ((3 * τ x - 1) / 2 * J (prj N h x, μ) ^ 2 - (1 - τ x) / 2 * J (prj N h x - ev _ μ, μ) ^ 2) =
          ∑ x, Θ x * ((3 * τ x - 1) / 2) * J (prj N h x, μ) ^ 2 - ∑ x, Θ x * ((1 - τ x) / 2) * J (prj N h x - ev _ μ, μ) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [b1, a3, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have a5 : ∀ x, 0 ≤ Θ x * (2 * τ x - 1) := by
      intro x
      by_cases h0 : F μ μ (pos N h x μ) = 0
      · have : Θ x = 0 := Finset.prod_eq_zero (Finset.mem_univ μ) h0
        rw [this, zero_mul]
      · have h1 : F μ μ = q1 (5 ^ (N - h)) := ite_eq_left rfl
        rw [h1] at h0
        have h2 : 1 / 2 ≤ τ x := q1_supp h0
        exact mul_nonneg (hΘ x) (by linarith)
    have a6 : ∀ y : Si (side M h), 4 / 15625 ≤ wt N h * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), Θ x * (2 * τ x - 1) := by
      intro y
      have c1 := sub_low hh y (fun i => if i = μ then 3 else 2) (fun x => Θ x * (2 * τ x - 1)) a5 (4 / 125) fun x hx => by
        have d0 := pos_sub hh hx
        have d1 : 3 * k ≤ pos N h x μ ∧ pos N h x μ < 4 * k := by have := d0 μ; rw [← hk] at this; simpa using this
        have d2 : ∀ i, i ≠ μ → 2 / 5 ≤ F μ i (pos N h x i) := fun i hi => by
          have := d0 i
          rw [← hk] at this
          simp only [hi, ite_false] at this
          have e1 : F μ i = q0 (5 ^ (N - h)) := ite_eq_right hi
          rw [e1, e5]
          exact q0_low hk0 this.1 this.2
        have d3 : 1 ≤ F μ μ (pos N h x μ) := by
          have e1 : F μ μ = q1 (5 ^ (N - h)) := ite_eq_left rfl
          rw [e1, e5]
          exact q1_low hk0 d1.1 d1.2
        have d4 : 4 / 25 ≤ Θ x := by
          show 4 / 25 ≤ bub N h (F μ) x
          unfold bub
          rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ μ)]
          have d5 : (2 / 5 : ℝ) ^ 2 ≤ ∏ i ∈ univ.erase μ, F μ i (pos N h x i) := by
            have := Finset.prod_le_prod₀ (s := univ.erase μ) (f := fun _ => (2 / 5 : ℝ)) (g := fun i => F μ i (pos N h x i)) (fun _ _ => by norm_num) (fun i hi => d2 i (Finset.ne_of_mem_erase hi))
            rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin] at this
          nlinarith
        have d6 : 3 / 5 ≤ τ x := by
          show 3 / 5 ≤ ((pos N h x μ : ℝ) + 1) / (5 ^ (N - h) : ℕ)
          rw [e5]
          have f1 : (3 : ℝ) * k ≤ pos N h x μ := by exact_mod_cast d1.1
          have f2 : (0 : ℝ) < k := by exact_mod_cast hk0
          push_cast
          rw [le_div_iff₀ (by positivity)]
          linarith
        nlinarith
      calc (4 : ℝ) / 15625 = 1 / 125 * (4 / 125) := by norm_num
        _ ≤ _ := c1
    have a7 : 4 / 15625 * ∑ y, J (y, μ) ^ 2 ≤ wt N h * ∑ x, Θ x * (2 * τ x - 1) * J (prj N h x, μ) ^ 2 := by
      have e1 : ∑ x, Θ x * (2 * τ x - 1) * J (prj N h x, μ) ^ 2 = ∑ y : Si (side M h), ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), Θ x * (2 * τ x - 1) * J (prj N h x, μ) ^ 2 :=
        (sum_fil (h := h) fun x => Θ x * (2 * τ x - 1) * J (prj N h x, μ) ^ 2).symm
      rw [e1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Finset.sum_congr rfl (g := fun x => Θ x * (2 * τ x - 1) * J (y, μ) ^ 2) fun x hx => by rw [(Finset.mem_filter.1 hx).2], ← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (a6 y) (sq_nonneg _)
    rw [a1]
    have a8 : wt N h * ∑ x, Θ x * (2 * τ x - 1) * J (prj N h x, μ) ^ 2 ≤ wt N h * ∑ x, Θ x * (J (prj N h x, μ) * ∑ y, tent h μ y x * J (y, μ)) := by
      rw [← a4]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => a2 x) hw.le
    linarith
  · -- the energy
    have b1 : ∀ μ, ∑ ν, nS N h (Dn h ν fun x : Si (side M N) => (15625 / 4 * J (prj N h x, μ)) * bub N h (F μ) x) + nS N h (fun x : Si (side M N) => (15625 / 4 * J (prj N h x, μ)) * bub N h (F μ) x) ≤
        (12 * 10 ^ 2 + 1) * ∑ y, (15625 / 4 * J (y, μ)) ^ 2 := fun μ => bub_energy hhN (by norm_num) (hF μ) fun y => 15625 / 4 * J (y, μ)
    have b2 : ∀ g : Bo (side M N) → ℝ, nS N h g = ∑ μ, nS N h (fun x : Si (side M N) => g (x, μ)) := fun g => by
      unfold nS
      rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun ν _ => b2 _, b2, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun μ _ => b1 μ).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

end El

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.El.qbF
#print axioms PaperLean.LitG.El.poiM
#print axioms PaperLean.LitG.El.poiT
#print axioms PaperLean.LitG.El.bub0
#print axioms PaperLean.LitG.El.bub1
