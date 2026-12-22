import PaperEner
import PaperAvProof

/-!
# Proofs of the four statements of the module `PaperEner` (the energy from below, Lemmas 9.1 and 9.2 of the paper, pointwise)

`energyP`, `energyB`, `energyOrigins`, `energyFloor`. The helper lemmas are in the namespace `PaperLean.EnP`:
strips and loops (S1), sets and counting, curvature of the averaged links (S2), covariant difference of an average (S3), the tower with Lemma P and Lemma B at all heights,
the defect of the modulus in one step, Lemmas X+ and X- over one site, the origins and the floor.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace PaperLean

namespace EnP

noncomputable section

/-! ## signed angles of plaquettes and strips -/

/-- `exp(i θ)`. -/
def cx (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem cx_add (a b : ℝ) : cx (a + b) = cx a * cx b := by
  unfold cx; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cx_zero : cx 0 = 1 := by simp [cx]

theorem cx_ne (a : ℝ) : cx a ≠ 0 := Complex.exp_ne_zero _

theorem cx_neg (a : ℝ) : cx (-a) = (cx a)⁻¹ := by
  unfold cx; rw [← Complex.exp_neg]; congr 1; push_cast; ring

theorem cx_norm (a : ℝ) : ‖cx a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem cx_arg {w : ℂ} (hw : ‖w‖ = 1) : cx (Complex.arg w) = w := by
  have := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at this
  exact this

theorem arg_cx {a : ℝ} (h1 : -Real.pi < a) (h2 : a ≤ Real.pi) : Complex.arg (cx a) = a := by
  unfold cx
  rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩]

theorem cx_inj {a b : ℝ} (h : cx a = cx b) (hab : |a - b| < 2 * Real.pi) : a = b := by
  have h1 : cx (a - b) = 1 := by rw [sub_eq_add_neg, cx_add, cx_neg, h, mul_inv_cancel₀ (cx_ne b)]
  unfold cx at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 : a - b = k * (2 * Real.pi) := by
    have h3 : ((a - b : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hk]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
  rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have h4 : |(k : ℝ)| < 1 := by
    by_contra h5
    have := mul_le_mul_of_nonneg_right (not_lt.mp h5) Real.two_pi_pos.le
    linarith
  have h5 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.mp this
  rw [h5] at h2; simp at h2; linarith

/-- the signed extension of a function of plaquettes to ordered pairs of directions. -/
def sg {m : ℕ} (G : Pl m → ℝ) (z : Si m) (ν μ : Fin 3) : ℝ :=
  if h : ν < μ then G (z, ⟨(ν, μ), h⟩) else if h : μ < ν then -G (z, ⟨(μ, ν), h⟩) else 0

/-- the symmetric extension. -/
def sy {m : ℕ} (G : Pl m → ℝ) (z : Si m) (ν μ : Fin 3) : ℝ :=
  if h : ν < μ then G (z, ⟨(ν, μ), h⟩) else if h : μ < ν then G (z, ⟨(μ, ν), h⟩) else 0

/-- the angle of a plaquette. -/
def omg {m : ℕ} (u : Bo m → ℂ) (p : Pl m) : ℝ := Complex.arg (plaqU u p)

theorem norm_plaqU {m : ℕ} {u : Bo m → ℂ} (hu : ∀ b, ‖u b‖ = 1) (p : Pl m) : ‖plaqU u p‖ = 1 := by
  simp [plaqU, hu]

theorem u_ne {m : ℕ} {u : Bo m → ℂ} (hu : ∀ b, ‖u b‖ = 1) (b : Bo m) : u b ≠ 0 := by
  intro h; have := hu b; rw [h, norm_zero] at this; exact zero_ne_one this

/-- the commutation of two links. -/
theorem comm_plaq {m : ℕ} {u : Bo m → ℂ} (hu : ∀ b, ‖u b‖ = 1) (z : Si m) (ν μ : Fin 3) :
    u (z, ν) * u (z + ev m ν, μ) = cx (sg (omg u) z ν μ) * (u (z, μ) * u (z + ev m μ, ν)) := by
  have n1 := u_ne hu (z, ν)
  have n2 := u_ne hu (z, μ)
  have n3 := u_ne hu (z + ev m ν, μ)
  have n4 := u_ne hu (z + ev m μ, ν)
  unfold sg
  split_ifs with h1 h2
  · rw [omg, cx_arg (norm_plaqU hu _)]
    simp only [plaqU]
    field_simp
  · rw [cx_neg, omg, cx_arg (norm_plaqU hu _)]
    simp only [plaqU]
    field_simp
  · have : ν = μ := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst this
    rw [cx_zero, one_mul]

/-- the sum of the signed angles over the `s × r` rectangle at `x`. -/
def rect {m : ℕ} (a : Si m → Fin 3 → Fin 3 → ℝ) (x : Si m) (ν : Fin 3) (s : ℕ) (μ : Fin 3) (r : ℕ) : ℝ :=
  ∑ k ∈ range s, ∑ i ∈ range r, a (x + k • ev m ν + i • ev m μ) ν μ

theorem strip_one {m : ℕ} {u : Bo m → ℂ} (hu : ∀ b, ‖u b‖ = 1) (x : Si m) (ν μ : Fin 3) (r : ℕ) :
    u (x, ν) * run u (x + ev m ν) μ r =
      cx (∑ i ∈ range r, sg (omg u) (x + i • ev m μ) ν μ) * (run u x μ r * u (x + r • ev m μ, ν)) := by
  induction r with
  | zero => simp [AvP.run_zero, cx_zero]
  | succ r ih =>
    rw [AvP.run_succ, AvP.run_succ, sum_range_succ, cx_add, ← mul_assoc, ih]
    have h := comm_plaq hu (x + r • ev m μ) ν μ
    have e1 : x + r • ev m μ + ev m ν = x + ev m ν + r • ev m μ := by abel
    have e2 : x + r • ev m μ + ev m μ = x + (r + 1) • ev m μ := by rw [succ_nsmul, add_assoc]
    rw [e1, e2] at h
    linear_combination (cx (∑ i ∈ range r, sg (omg u) (x + i • ev m μ) ν μ) * run u x μ r) * h

/-- the two ways around a rectangle. -/
theorem rect_comm {m : ℕ} {u : Bo m → ℂ} (hu : ∀ b, ‖u b‖ = 1) (x : Si m) (ν : Fin 3) (s : ℕ) (μ : Fin 3) (r : ℕ) :
    run u x ν s * run u (x + s • ev m ν) μ r = cx (rect (sg (omg u)) x ν s μ r) * (run u x μ r * run u (x + r • ev m μ) ν s) := by
  induction s with
  | zero => simp [AvP.run_zero, cx_zero, rect]
  | succ s ih =>
    have h := strip_one hu (x + s • ev m ν) ν μ r
    have e1 : x + s • ev m ν + ev m ν = x + (s + 1) • ev m ν := by rw [succ_nsmul, add_assoc]
    have e2 : x + s • ev m ν + r • ev m μ = x + r • ev m μ + s • ev m ν := by abel
    rw [e1, e2] at h
    unfold rect at ih ⊢
    rw [AvP.run_succ, AvP.run_succ, sum_range_succ, cx_add]
    linear_combination (run u x ν s) * h + cx (∑ i ∈ range r, sg (omg u) (x + s • ev m ν + i • ev m μ) ν μ) * u (x + r • ev m μ + s • ev m ν, ν) * ih

/-! ## the path of a transport -/

/-- the offset at which the leg in the direction `ν` of the path to the offset `t` begins. -/
def lb (t : Offs) (ν : Fin 3) : Offs := fun i => if i ≤ ν then 0 else t i

theorem lb0 (t : Offs) : lb t 0 = ![0, t 1, t 2] := by funext i; fin_cases i <;> simp [lb]
theorem lb1 (t : Offs) : lb t 1 = ![0, 0, t 2] := by funext i; fin_cases i <;> simp [lb]
theorem lb2 (t : Offs) : lb t 2 = fun _ => 0 := by funext i; fin_cases i <;> simp [lb]

theorem lb_self (t : Offs) (ν : Fin 3) : lb t ν ν = 0 := by simp [lb]

/-- the angle of the strips between the paths to `t` in the blocks of `b.1` and of the neighbour. -/
def el {n : ℕ} (a : Si (5 * n) → Fin 3 → Fin 3 → ℝ) (b : Bo n) (t : Offs) : ℝ :=
  ∑ ν : Fin 3, rect a (pt b.1 (lb t ν)) ν (t ν) b.2 5

theorem end2 {n : ℕ} [NeZero n] (y : Si n) (t : Offs) : pt y (lb t 2) + (t 2 : ℕ) • ev (5 * n) 2 = pt y (lb t 1) := by
  rw [lb2, lb1]; exact AvP.corner_leg2 y t
theorem end1 {n : ℕ} [NeZero n] (y : Si n) (t : Offs) : pt y (lb t 1) + (t 1 : ℕ) • ev (5 * n) 1 = pt y (lb t 0) := by
  rw [lb1, lb0, ← AvP.corner_leg2]; exact AvP.corner_leg21 y t
theorem end0 {n : ℕ} [NeZero n] (y : Si n) (t : Offs) : pt y (lb t 0) + (t 0 : ℕ) • ev (5 * n) 0 = pt y t := by
  rw [lb0, ← AvP.corner_leg21]; exact AvP.corner_legs y t

theorem trans_lb {n : ℕ} [NeZero n] (u : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) :
    trans u y t = run u (pt y (lb t 2)) 2 (t 2) * run u (pt y (lb t 1)) 1 (t 1) * run u (pt y (lb t 0)) 0 (t 0) := by
  rw [AvP.trans_pt, lb0, lb1, lb2]

/-- **S1**, the strips: the transport along the path and the run, in the two orders. -/
theorem trans_comm {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (b : Bo n) (t : Offs) :
    trans u b.1 t * run u (pt b.1 t) b.2 5 = cx (el (sg (omg u)) b t) * (run u (corner b.1) b.2 5 * trans u (b.1 + ev n b.2) t) := by
  obtain ⟨y, μ⟩ := b
  have h2 := rect_comm hu (pt y (lb t 2)) 2 (t 2) μ 5
  have h1 := rect_comm hu (pt y (lb t 1)) 1 (t 1) μ 5
  have h0 := rect_comm hu (pt y (lb t 0)) 0 (t 0) μ 5
  rw [end2, ← AvP.pt_shift] at h2
  rw [end1, ← AvP.pt_shift] at h1
  rw [end0, ← AvP.pt_shift] at h0
  have hc : corner y = pt y (lb t 2) := by rw [lb2]; rfl
  simp only
  rw [trans_lb, trans_lb, hc, el, Fin.sum_univ_three, cx_add, cx_add]
  simp only
  linear_combination (run u (pt y (lb t 2)) 2 (t 2) * run u (pt y (lb t 1)) 1 (t 1)) * h0 +
    (cx (rect (sg (omg u)) (pt y (lb t 0)) 0 (t 0) μ 5) * run u (pt y (lb t 2)) 2 (t 2) * run u (pt (y + ev n μ) (lb t 0)) 0 (t 0)) * h1 +
    (cx (rect (sg (omg u)) (pt y (lb t 0)) 0 (t 0) μ 5) * cx (rect (sg (omg u)) (pt y (lb t 1)) 1 (t 1) μ 5) * run u (pt (y + ev n μ) (lb t 1)) 1 (t 1) *
      run u (pt (y + ev n μ) (lb t 0)) 0 (t 0)) * h2

theorem loop_el {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (b : Bo n) (t : Offs) :
    loop u b t = cx (el (sg (omg u)) b t) := by
  have h1 := AvP.trans_ne (u_ne hu) (b.1 + ev n b.2) t
  have h2 := AvP.run_ne (u_ne hu) (corner b.1) b.2 5
  unfold loop
  rw [trans_comm hu]
  field_simp

theorem lnb_cx {a : ℝ} (h : |a| < Real.pi) : lnb (cx a) = (a : ℂ) * Complex.I := by
  have h1 := abs_lt.mp h
  have h2 := arg_cx h1.1 h1.2.le
  unfold lnb
  rw [ite_eq_right (by rw [h2]; exact ne_of_lt h1.2)]
  apply Complex.ext
  · rw [Complex.log_re, cx_norm]; simp
  · rw [Complex.log_im, h2]; simp

/-- the mean over the offsets. -/
def mn (f : Offs → ℝ) : ℝ := 1 / 125 * ∑ t : Offs, f t

/-- **S1**: the average of the links as a run times the mean of the strips. -/
theorem avu_el {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (b : Bo n)
    (hs : ∀ t, |el (sg (omg u)) b t| < Real.pi) :
    avu u b = run u (corner b.1) b.2 5 * cx (mn fun t => el (sg (omg u)) b t) := by
  unfold avu
  congr 1
  simp only [loop_el hu, fun t => lnb_cx (hs t)]
  unfold cx mn
  congr 1
  push_cast
  rw [← sum_mul]; ring

/-- **(1)** of S1. -/
theorem avu_trans {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (b : Bo n)
    (hs : ∀ t, |el (sg (omg u)) b t| < Real.pi) (t : Offs) :
    avu u b * trans u (b.1 + ev n b.2) t = trans u b.1 t * run u (pt b.1 t) b.2 5 *
      cx ((mn fun t => el (sg (omg u)) b t) - el (sg (omg u)) b t) := by
  rw [trans_comm hu, avu_el hu b hs, sub_eq_add_neg, cx_add, cx_neg]
  have := cx_ne (el (sg (omg u)) b t)
  field_simp

end

end EnP

end PaperLean

namespace PaperLean

namespace EnP

noncomputable section

/-! ## sets of sites, bonds, plaquettes -/

/-- the fine sites over a set of coarse sites. -/
def up {n : ℕ} [NeZero n] (S : Finset (Si n)) : Finset (Si (5 * n)) := by
  classical
  exact univ.filter fun x => bl x ∈ S

theorem mem_up {n : ℕ} [NeZero n] {S : Finset (Si n)} {x : Si (5 * n)} : x ∈ up S ↔ bl x ∈ S := by simp [up]

theorem mem_bondsIn {n : ℕ} [NeZero n] {S : Finset (Si n)} {b : Bo n} : b ∈ bondsIn S ↔ b.1 ∈ S ∧ b.1 + ev n b.2 ∈ S := by simp [bondsIn]

theorem mem_plaqsIn {n : ℕ} [NeZero n] {S : Finset (Si n)} {p : Pl n} : p ∈ plaqsIn S ↔
    p.1 ∈ S ∧ p.1 + ev n p.2.1.1 ∈ S ∧ p.1 + ev n p.2.1.2 ∈ S ∧ p.1 + ev n p.2.1.1 + ev n p.2.1.2 ∈ S := by simp [plaqsIn]

theorem pt_mem_up {n : ℕ} [NeZero n] {S : Finset (Si n)} {y : Si n} {t : Offs} : pt y t ∈ up S ↔ y ∈ S := by rw [mem_up, AvP.bl_pt]

/-- a walk of at most five bonds. -/
theorem walk {n : ℕ} [NeZero n] (y : Si n) (t : Offs) (μ : Fin 3) (i : ℕ) (hi : i ≤ 5) :
    ∃ t' : Offs, pt y t + i • ev (5 * n) μ = pt y t' ∨ pt y t + i • ev (5 * n) μ = pt (y + ev n μ) t' := by
  have ht := (t μ).isLt
  by_cases h : (t μ : ℕ) + i < 5
  · exact ⟨_, Or.inl (AvP.pt_step y t μ i h)⟩
  · exact ⟨_, Or.inr (AvP.pt_step' y t μ i (by omega) (by omega))⟩

theorem walk_mem {n : ℕ} [NeZero n] {S : Finset (Si n)} {y : Si n} {μ : Fin 3} (h0 : y ∈ S) (h1 : y + ev n μ ∈ S) (t : Offs) (i : ℕ) (hi : i ≤ 5) :
    pt y t + i • ev (5 * n) μ ∈ up S := by
  obtain ⟨t', h | h⟩ := walk y t μ i hi
  · rw [h, pt_mem_up]; exact h0
  · rw [h, pt_mem_up]; exact h1

theorem walk2_mem {n : ℕ} [NeZero n] {S : Finset (Si n)} {y : Si n} {μ ν : Fin 3} (h0 : y ∈ S) (h1 : y + ev n μ ∈ S) (h2 : y + ev n ν ∈ S)
    (h3 : y + ev n μ + ev n ν ∈ S) (t : Offs) (i k : ℕ) (hi : i ≤ 5) (hk : k ≤ 5) :
    pt y t + i • ev (5 * n) μ + k • ev (5 * n) ν ∈ up S := by
  obtain ⟨t', h | h⟩ := walk y t μ i hi
  · rw [h]; exact walk_mem h0 h2 t' k hk
  · rw [h]; exact walk_mem h1 h3 t' k hk

/-- a point of a leg of the path to `t`. -/
theorem leg_pt {n : ℕ} [NeZero n] (y : Si n) (t : Offs) (ν : Fin 3) (k : ℕ) (hk : k ≤ t ν) :
    ∃ t' : Offs, pt y (lb t ν) + k • ev (5 * n) ν = pt y t' := by
  have ht := (t ν).isLt
  exact ⟨_, AvP.pt_step y (lb t ν) ν k (by rw [lb_self]; simp; omega)⟩

theorem strip_mem {n : ℕ} [NeZero n] {S : Finset (Si n)} {b : Bo n} (hb : b ∈ bondsIn S) (t : Offs) (ν : Fin 3) (k i : ℕ) (hk : k ≤ t ν) (hi : i ≤ 5) :
    pt b.1 (lb t ν) + k • ev (5 * n) ν + i • ev (5 * n) b.2 ∈ up S := by
  obtain ⟨t', h⟩ := leg_pt b.1 t ν k hk
  rw [h]
  exact walk_mem (mem_bondsIn.mp hb).1 (mem_bondsIn.mp hb).2 t' i hi

/-- the four corners of a plaquette with ordered directions. -/
def Cor {m : ℕ} (A : Finset (Si m)) (z : Si m) (ν μ : Fin 3) : Prop := z ∈ A ∧ z + ev m ν ∈ A ∧ z + ev m μ ∈ A ∧ z + ev m ν + ev m μ ∈ A

theorem cor_of {m : ℕ} {A : Finset (Si m)} (x : Si m) (ν μ : Fin 3) (k i : ℕ)
    (h : ∀ k' i', k' ≤ k + 1 → i' ≤ i + 1 → x + k' • ev m ν + i' • ev m μ ∈ A) : Cor A (x + k • ev m ν + i • ev m μ) ν μ := by
  have e1 : x + k • ev m ν + i • ev m μ + ev m ν = x + (k + 1) • ev m ν + i • ev m μ := by rw [succ_nsmul]; abel
  have e2 : x + k • ev m ν + i • ev m μ + ev m μ = x + k • ev m ν + (i + 1) • ev m μ := by rw [succ_nsmul]; abel
  have e3 : x + k • ev m ν + i • ev m μ + ev m ν + ev m μ = x + (k + 1) • ev m ν + (i + 1) • ev m μ := by rw [succ_nsmul, succ_nsmul]; abel
  exact ⟨h k i (by omega) (by omega), by rw [e1]; exact h _ _ le_rfl (by omega), by rw [e2]; exact h _ _ (by omega) le_rfl,
    by rw [e3]; exact h _ _ le_rfl le_rfl⟩

/-- the indicator of a set of plaquettes times a function. -/
def ind {ι : Type} (A : Finset ι) (G : ι → ℝ) : ι → ℝ := by
  classical
  exact fun p => if p ∈ A then G p else 0

theorem ind_mem {ι : Type} {A : Finset ι} {G : ι → ℝ} {p : ι} (h : p ∈ A) : ind A G p = G p := by simp [ind, h]

theorem ind_nonneg {ι : Type} (A : Finset ι) {G : ι → ℝ} (hG : ∀ p, 0 ≤ G p) (p : ι) : 0 ≤ ind A G p := by
  unfold ind; split_ifs <;> simp [hG]

theorem sum_ind {ι : Type} [Fintype ι] (A : Finset ι) (G : ι → ℝ) : ∑ p, ind A G p = ∑ p ∈ A, G p := by
  classical
  simp [ind, sum_ite_mem]

theorem cor_lt {m : ℕ} [NeZero m] {A : Finset (Si m)} {z : Si m} {ν μ : Fin 3} (h : Cor A z ν μ) (hl : ν < μ) :
    ((z, ⟨(ν, μ), hl⟩) : Pl m) ∈ plaqsIn A := mem_plaqsIn.mpr h

theorem cor_gt {m : ℕ} [NeZero m] {A : Finset (Si m)} {z : Si m} {ν μ : Fin 3} (h : Cor A z ν μ) (hl : μ < ν) :
    ((z, ⟨(μ, ν), hl⟩) : Pl m) ∈ plaqsIn A := mem_plaqsIn.mpr ⟨h.1, h.2.2.1, h.2.1, by rw [add_right_comm]; exact h.2.2.2⟩

theorem sg_bound {m : ℕ} [NeZero m] {A : Finset (Si m)} {G : Pl m → ℝ} {B : ℝ} (hB : 0 ≤ B) (hG : ∀ p ∈ plaqsIn A, |G p| ≤ B)
    {z : Si m} {ν μ : Fin 3} (h : Cor A z ν μ) : |sg G z ν μ| ≤ if ν = μ then 0 else B := by
  unfold sg
  split_ifs with h1 h2 h3 h4 h5
  · exact absurd h2 (ne_of_lt h1)
  · exact hG _ (cor_lt h h1)
  · exact absurd h4.symm (ne_of_lt h3)
  · rw [abs_neg]; exact hG _ (cor_gt h h3)
  · simp
  · simpa using hB

theorem sg_sq {m : ℕ} [NeZero m] {A : Finset (Si m)} {G : Pl m → ℝ} {z : Si m} {ν μ : Fin 3} (h : Cor A z ν μ) :
    sg G z ν μ ^ 2 = sy (ind (plaqsIn A) fun p => G p ^ 2) z ν μ := by
  unfold sg sy
  split_ifs with h1 h2
  · rw [ind_mem (cor_lt h h1)]
  · rw [ind_mem (cor_gt h h2)]; ring
  · simp

theorem sy_nonneg {m : ℕ} {G : Pl m → ℝ} (hG : ∀ p, 0 ≤ G p) (z : Si m) (ν μ : Fin 3) : 0 ≤ sy G z ν μ := by
  unfold sy; split_ifs <;> simp [hG]

theorem sum_dir2 (f : HiggsIF.Dir2 → ℝ) : ∑ d : HiggsIF.Dir2, f d = f HiggsIF.d01 + f HiggsIF.d02 + f HiggsIF.d12 := by
  have : (univ : Finset HiggsIF.Dir2) = {HiggsIF.d01, HiggsIF.d02, HiggsIF.d12} := by decide
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- the sum over the ordered pairs of directions counts each plaquette twice. -/
theorem sum_sy {m : ℕ} [NeZero m] (G : Pl m → ℝ) : ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ z : Si m, sy G z ν μ = 2 * ∑ p : Pl m, G p := by
  have h : ∑ p : Pl m, G p = ∑ z : Si m, (G (z, HiggsIF.d01) + G (z, HiggsIF.d02) + G (z, HiggsIF.d12)) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun z _ => sum_dir2 _
  rw [h]
  simp only [Fin.sum_univ_three, sum_add_distrib]
  simp [sy, HiggsIF.d01, HiggsIF.d02, HiggsIF.d12]
  ring

/-! ## sums over blocks -/

theorem sum_yt {n : ℕ} [NeZero n] (φ : Si (5 * n) → ℝ) : ∑ y : Si n, ∑ t : Offs, φ (pt y t) = ∑ x, φ x := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun p => pt p.1 p.2, fun x => (bl x, off x), fun p => ?_, fun x => AvP.pt_bl_off x⟩ _ _ fun p => rfl
  simp [AvP.bl_pt, AvP.off_pt]

theorem sum_shift {m : ℕ} [NeZero m] (φ : Si m → ℝ) (a : Si m) : ∑ x, φ (x + a) = ∑ x, φ x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem sum_yt_shift {n : ℕ} [NeZero n] (φ : Si (5 * n) → ℝ) (a : Si (5 * n)) : ∑ y : Si n, ∑ t : Offs, φ (pt y t + a) = ∑ x, φ x := by
  rw [sum_yt fun x => φ (x + a), sum_shift]

/-- the strips of one leg: every plaquette occurs at most once. -/
theorem sum_strip {n : ℕ} [NeZero n] {φ : Si (5 * n) → ℝ} (hφ : ∀ x, 0 ≤ φ x) (t : Offs) {ν μ : Fin 3} (hne : ν ≠ μ) :
    ∑ y : Si n, ∑ k ∈ range (t ν), ∑ i ∈ range 5, φ (pt y (lb t ν) + k • ev (5 * n) ν + i • ev (5 * n) μ) ≤ ∑ x, φ x := by
  set a : ℕ := (lb t ν μ : ℕ) with ha
  have ha5 : a < 5 := (lb t ν μ).isLt
  rw [← sum_yt_shift φ (a • ev (5 * n) μ)]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_product']
  have ht := (t ν).isLt
  let e : ℕ × ℕ → Offs := fun q => Function.update (Function.update (lb t ν) ν (Fin.ofNat 5 q.1)) μ (Fin.ofNat 5 q.2)
  refine sum_le_sum_of_injOn e ?_ (subset_univ _) ?_ fun _ _ _ => hφ _
  · rintro ⟨k, i⟩ hq ⟨k', i'⟩ hq' h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hq hq'
    have h1 := congrFun h μ
    have h2 := congrFun h ν
    simp only [e, Function.update_self] at h1 h2
    rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_self, Function.update_self] at h2
    have h1' := congrArg Fin.val h1
    have h2' := congrArg Fin.val h2
    simp only [Fin.val_ofNat] at h1' h2'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1' h2'
    rw [h1', h2']
  · rintro ⟨k, i⟩ hq
    simp only [mem_product, mem_range] at hq
    refine le_of_eq (congrArg φ ?_)
    funext j
    rw [AvP.add_smul_ev, AvP.add_smul_ev, AvP.add_smul_ev]
    simp only [e, pt]
    have hk : k % 5 = k := Nat.mod_eq_of_lt (by omega)
    have hi : i % 5 = i := Nat.mod_eq_of_lt (by omega)
    by_cases h1 : j = μ
    · subst h1
      simp only [Function.update_self, ite_true, Fin.val_ofNat, hi]
      rw [ite_eq_right hne.symm, ← ha]; push_cast; ring
    · rw [Function.update_of_ne h1, ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : j = ν
      · subst h2
        simp [lb_self, hk]
      · rw [Function.update_of_ne h2, ite_eq_right h2]; simp

end

end EnP

end PaperLean

namespace PaperLean

namespace EnP

noncomputable section

/-! ## S1, the bound of the strips; S2, the curvature of the averaged links -/

theorem abs_sum_le {ι : Type} (s : Finset ι) (f : ι → ℝ) {B : ℝ} (h : ∀ i ∈ s, |f i| ≤ B) : |∑ i ∈ s, f i| ≤ s.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]

theorem rect_bound {m : ℕ} {a : Si m → Fin 3 → Fin 3 → ℝ} {x : Si m} {ν μ : Fin 3} {s r : ℕ} {B : ℝ}
    (h : ∀ k < s, ∀ i < r, |a (x + k • ev m ν + i • ev m μ) ν μ| ≤ B) : |rect a x ν s μ r| ≤ s * (r * B) := by
  unfold rect
  have := abs_sum_le (range s) (fun k => ∑ i ∈ range r, a (x + k • ev m ν + i • ev m μ) ν μ) (B := r * B) fun k hk => by
    have := abs_sum_le (range r) (fun i => a (x + k • ev m ν + i • ev m μ) ν μ) (B := B) fun i hi => h k (mem_range.mp hk) i (mem_range.mp hi)
    rwa [card_range] at this
  rwa [card_range] at this

/-- the points of the strips of a bond in `S` are corners of plaquettes over `S`. -/
theorem strip_cor {n : ℕ} [NeZero n] {S : Finset (Si n)} {b : Bo n} (hb : b ∈ bondsIn S) (t : Offs) (ν : Fin 3) {k i : ℕ} (hk : k < t ν) (hi : i < 5) :
    Cor (up S) (pt b.1 (lb t ν) + k • ev (5 * n) ν + i • ev (5 * n) b.2) ν b.2 :=
  cor_of _ _ _ _ _ fun k' i' hk' hi' => strip_mem hb t ν k' i' (by omega) (by omega)

theorem el_bound {n : ℕ} [NeZero n] {S : Finset (Si n)} {G : Pl (5 * n) → ℝ} {B : ℝ} (hB : 0 ≤ B) (hG : ∀ p ∈ plaqsIn (up S), |G p| ≤ B)
    {b : Bo n} (hb : b ∈ bondsIn S) (t : Offs) : |el (sg G) b t| ≤ 40 * B := by
  have h : ∀ ν : Fin 3, |rect (sg G) (pt b.1 (lb t ν)) ν (t ν) b.2 5| ≤ 20 * if ν = b.2 then 0 else B := fun ν => by
    have h1 := rect_bound (a := sg G) (x := pt b.1 (lb t ν)) (ν := ν) (μ := b.2) (s := t ν) (r := 5) (B := if ν = b.2 then 0 else B)
      fun k hk i hi => sg_bound hB hG (strip_cor hb t ν hk hi)
    refine h1.trans ?_
    have h2 : ((t ν : ℕ) : ℝ) ≤ 4 := by exact_mod_cast AvP.le4 (t ν)
    have h3 : (0 : ℝ) ≤ if ν = b.2 then 0 else B := by split_ifs <;> simp [hB]
    push_cast
    nlinarith
  unfold el
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ν _ => h ν).trans ?_)
  rw [Fin.sum_univ_three]
  obtain ⟨y, μ⟩ := b
  fin_cases μ <;> simp <;> linarith

theorem mn_bound {f : Offs → ℝ} {B : ℝ} (h : ∀ t, |f t| ≤ B) : |mn f| ≤ B := by
  unfold mn
  rw [abs_mul]
  have := abs_sum_le univ f fun t _ => h t
  rw [card_univ, show Fintype.card Offs = 125 by simp [Offs]] at this
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 125)]
  push_cast at this
  linarith

theorem mn_const (a : ℝ) : (mn fun _ => a) = a := by
  unfold mn
  rw [sum_const, card_univ, show Fintype.card Offs = 125 by simp [Offs], nsmul_eq_mul]
  push_cast; ring

theorem mn_add (f g : Offs → ℝ) : (mn fun t => f t + g t) = mn f + mn g := by
  unfold mn; rw [sum_add_distrib, mul_add]
theorem mn_sub (f g : Offs → ℝ) : (mn fun t => f t - g t) = mn f - mn g := by
  unfold mn; rw [sum_sub_distrib, mul_sub]
theorem mn_mono {f g : Offs → ℝ} (h : ∀ t, f t ≤ g t) : mn f ≤ mn g := by
  unfold mn; exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h t) (by norm_num)

theorem mn_sq (f : Offs → ℝ) : mn f ^ 2 ≤ mn fun t => f t ^ 2 := by
  unfold mn
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Offs)) (f := f)
  rw [card_univ, show Fintype.card Offs = 125 by simp [Offs]] at this
  push_cast at this
  rw [mul_pow]
  nlinarith

/-- the square loops in the fine lattice, the averaged plaquettes. -/
theorem sq_loops {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (y : Si n) (α β : Fin 3) (t : Offs) :
    cx (rect (sg (omg u)) (corner y) α 5 β 5 + (el (sg (omg u)) (y, α) t + el (sg (omg u)) (y + ev n α, β) t -
      el (sg (omg u)) (y + ev n β, α) t - el (sg (omg u)) (y, β) t)) = cx (rect (sg (omg u)) (pt y t) α 5 β 5) := by
  have h1 := trans_comm hu (y, α) t
  have h2 := trans_comm hu (y + ev n α, β) t
  have h3 := trans_comm hu (y + ev n β, α) t
  have h4 := trans_comm hu (y, β) t
  have r0 := rect_comm hu (corner y) α 5 β 5
  have rt := rect_comm hu (pt y t) α 5 β 5
  rw [← AvP.pt_shift, ← AvP.pt_shift] at rt
  rw [← AvP.corner_shift, ← AvP.corner_shift] at r0
  simp only at h1 h2 h3 h4
  rw [add_right_comm y (ev n β) (ev n α)] at h3
  rw [cx_add, sub_eq_add_neg, sub_eq_add_neg, cx_add, cx_add, cx_add, cx_neg, cx_neg]
  have n1 := AvP.trans_ne (u_ne hu) y t
  have n2 := AvP.trans_ne (u_ne hu) (y + ev n α) t
  have n3 := AvP.trans_ne (u_ne hu) (y + ev n β) t
  have n4 := AvP.trans_ne (u_ne hu) (y + ev n α + ev n β) t
  have m1 := AvP.run_ne (u_ne hu) (pt y t) α 5
  have m2 := AvP.run_ne (u_ne hu) (pt (y + ev n α) t) β 5
  have m3 := AvP.run_ne (u_ne hu) (pt (y + ev n β) t) α 5
  have m4 := AvP.run_ne (u_ne hu) (pt y t) β 5
  have k1 := AvP.run_ne (u_ne hu) (corner y) α 5
  have k2 := AvP.run_ne (u_ne hu) (corner (y + ev n α)) β 5
  have k3 := AvP.run_ne (u_ne hu) (corner (y + ev n β)) α 5
  have k4 := AvP.run_ne (u_ne hu) (corner y) β 5
  have c3 := cx_ne (el (sg (omg u)) (y + ev n β, α) t)
  have c4 := cx_ne (el (sg (omg u)) (y, β) t)
  -- solve every relation for its angle
  have e1 : cx (el (sg (omg u)) (y, α) t) = trans u y t * run u (pt y t) α 5 / (run u (corner y) α 5 * trans u (y + ev n α) t) := by
    rw [h1]; field_simp
  have e2 : cx (el (sg (omg u)) (y + ev n α, β) t) = trans u (y + ev n α) t * run u (pt (y + ev n α) t) β 5 /
      (run u (corner (y + ev n α)) β 5 * trans u (y + ev n α + ev n β) t) := by rw [h2]; field_simp
  have e3 : cx (el (sg (omg u)) (y + ev n β, α) t) = trans u (y + ev n β) t * run u (pt (y + ev n β) t) α 5 /
      (run u (corner (y + ev n β)) α 5 * trans u (y + ev n α + ev n β) t) := by rw [h3]; field_simp
  have e4 : cx (el (sg (omg u)) (y, β) t) = trans u y t * run u (pt y t) β 5 / (run u (corner y) β 5 * trans u (y + ev n β) t) := by
    rw [h4]; field_simp
  have e5 : cx (rect (sg (omg u)) (corner y) α 5 β 5) = run u (corner y) α 5 * run u (corner (y + ev n α)) β 5 /
      (run u (corner y) β 5 * run u (corner (y + ev n β)) α 5) := by rw [r0]; field_simp
  have e6 : cx (rect (sg (omg u)) (pt y t) α 5 β 5) = run u (pt y t) α 5 * run u (pt (y + ev n α) t) β 5 /
      (run u (pt y t) β 5 * run u (pt (y + ev n β) t) α 5) := by rw [rt]; field_simp
  rw [e1, e2, e3, e4, e5, e6]
  field_simp

theorem sq_cor {n : ℕ} [NeZero n] {S : Finset (Si n)} {P : Pl n} (hP : P ∈ plaqsIn S) (t : Offs) {k i : ℕ} (hk : k < 5) (hi : i < 5) :
    Cor (up S) (pt P.1 t + k • ev (5 * n) P.2.1.1 + i • ev (5 * n) P.2.1.2) P.2.1.1 P.2.1.2 := by
  have h := mem_plaqsIn.mp hP
  exact cor_of _ _ _ _ _ fun k' i' hk' hi' => walk2_mem h.1 h.2.1 h.2.2.1 h.2.2.2 t k' i' (by omega) (by omega)

/-- **S2.** -/
theorem omg_avu {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) {S : Finset (Si n)} {B : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1 / 100)
    (hG : ∀ p ∈ plaqsIn (up S), |omg u p| ≤ B) {P : Pl n} (hP : P ∈ plaqsIn S) :
    omg (avu u) P = mn fun t => rect (sg (omg u)) (pt P.1 t) P.2.1.1 5 P.2.1.2 5 := by
  have hpi := Real.pi_gt_three
  have hP' := mem_plaqsIn.mp hP
  obtain ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩ := P
  simp only at hP' hαβ ⊢
  have b1 : ((y, α) : Bo n) ∈ bondsIn S := mem_bondsIn.mpr ⟨hP'.1, hP'.2.1⟩
  have b2 : ((y + ev n α, β) : Bo n) ∈ bondsIn S := mem_bondsIn.mpr ⟨hP'.2.1, hP'.2.2.2⟩
  have b3 : ((y + ev n β, α) : Bo n) ∈ bondsIn S := mem_bondsIn.mpr ⟨hP'.2.2.1, by rw [add_right_comm]; exact hP'.2.2.2⟩
  have b4 : ((y, β) : Bo n) ∈ bondsIn S := mem_bondsIn.mpr ⟨hP'.1, hP'.2.2.1⟩
  have hR : ∀ t, |rect (sg (omg u)) (pt y t) α 5 β 5| ≤ 25 * B := fun t => by
    have := rect_bound (a := sg (omg u)) (x := pt y t) (ν := α) (μ := β) (s := 5) (r := 5) (B := B) fun k hk i hi => by
      have h1 := sg_bound hB hG (sq_cor hP t hk hi)
      rw [ite_eq_right (ne_of_lt hαβ)] at h1
      exact h1
    push_cast at this; linarith
  have s : ∀ {b : Bo n}, b ∈ bondsIn S → ∀ t, |el (sg (omg u)) b t| < Real.pi := fun hb t => by
    have := el_bound hB hG hb t; linarith
  have key : ∀ t, rect (sg (omg u)) (corner y) α 5 β 5 + (el (sg (omg u)) (y, α) t + el (sg (omg u)) (y + ev n α, β) t -
      el (sg (omg u)) (y + ev n β, α) t - el (sg (omg u)) (y, β) t) = rect (sg (omg u)) (pt y t) α 5 β 5 := fun t => by
    refine cx_inj (sq_loops hu y α β t) ?_
    have a0 := abs_le.mp (hR fun _ => 0)
    have a1 := abs_le.mp (hR t)
    have a2 := abs_le.mp (el_bound hB hG b1 t)
    have a3 := abs_le.mp (el_bound hB hG b2 t)
    have a4 := abs_le.mp (el_bound hB hG b3 t)
    have a5 := abs_le.mp (el_bound hB hG b4 t)
    change _ ≤ rect (sg (omg u)) (corner y) α 5 β 5 ∧ rect (sg (omg u)) (corner y) α 5 β 5 ≤ _ at a0
    rw [abs_lt]
    constructor <;> linarith
  have hM : rect (sg (omg u)) (corner y) α 5 β 5 + ((mn fun t => el (sg (omg u)) (y, α) t) + (mn fun t => el (sg (omg u)) (y + ev n α, β) t) -
      (mn fun t => el (sg (omg u)) (y + ev n β, α) t) - (mn fun t => el (sg (omg u)) (y, β) t)) = mn fun t => rect (sg (omg u)) (pt y t) α 5 β 5 := by
    rw [← mn_add, ← mn_sub, ← mn_sub, ← mn_const (rect (sg (omg u)) (corner y) α 5 β 5), ← mn_add]
    congr 1; funext t; rw [← key t]
  have hb := abs_le.mp (mn_bound hR)
  rw [← arg_cx (a := mn fun t => rect (sg (omg u)) (pt y t) α 5 β 5) (by linarith) (by linarith), ← hM]
  change Complex.arg (plaqU (avu u) (y, ⟨(α, β), hαβ⟩)) = Complex.arg _
  congr 1
  simp only [plaqU]
  rw [avu_el hu _ (s b1), avu_el hu _ (s b2), avu_el hu _ (s b3), avu_el hu _ (s b4)]
  have r0 := rect_comm hu (corner y) α 5 β 5
  rw [← AvP.corner_shift, ← AvP.corner_shift] at r0
  rw [cx_add, sub_eq_add_neg, sub_eq_add_neg, cx_add, cx_add, cx_add, cx_neg, cx_neg]
  have k3 := AvP.run_ne (u_ne hu) (corner (y + ev n β)) α 5
  have k4 := AvP.run_ne (u_ne hu) (corner y) β 5
  have c3 := cx_ne (mn fun t => el (sg (omg u)) (y + ev n β, α) t)
  have c4 := cx_ne (mn fun t => el (sg (omg u)) (y, β) t)
  simp only
  generalize cx (mn fun t => el (sg (omg u)) (y + ev n β, α) t) = C3 at *
  generalize cx (mn fun t => el (sg (omg u)) (y, β) t) = C4 at *
  generalize cx (mn fun t => el (sg (omg u)) (y, α) t) = C1 at *
  generalize cx (mn fun t => el (sg (omg u)) (y + ev n α, β) t) = C2 at *
  generalize cx (rect (sg (omg u)) (corner y) α 5 β 5) = C0 at *
  field_simp
  linear_combination C1 * C2 * r0

theorem rect_sq {m : ℕ} (a : Si m → Fin 3 → Fin 3 → ℝ) (x : Si m) (ν : Fin 3) (s : ℕ) (μ : Fin 3) (r : ℕ) :
    rect a x ν s μ r ^ 2 ≤ (s * r : ℝ) * ∑ k ∈ range s, ∑ i ∈ range r, a (x + k • ev m ν + i • ev m μ) ν μ ^ 2 := by
  unfold rect
  rw [← sum_product', ← sum_product']
  refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
  rw [card_product, card_range, card_range]; push_cast; rfl

/-- **S2**, the sum over the plaquettes: the curvature energy of one step. -/
theorem curv_step {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) {S : Finset (Si n)} {B : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1 / 100)
    (hG : ∀ p ∈ plaqsIn (up S), |omg u p| ≤ B) :
    ∑ P ∈ plaqsIn S, omg (avu u) P ^ 2 ≤ 5 * ∑ p ∈ plaqsIn (up S), omg u p ^ 2 := by
  set Φ : Pl (5 * n) → ℝ := ind (plaqsIn (up S)) fun p => omg u p ^ 2 with hΦ
  have hΦ0 : ∀ p, 0 ≤ Φ p := ind_nonneg _ fun p => sq_nonneg _
  let W : Pl n → ℝ := fun P => 1 / 5 * ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ t : Offs, Φ (pt P.1 t + (k • ev (5 * n) P.2.1.1 + i • ev (5 * n) P.2.1.2), P.2)
  have hW : ∀ P ∈ plaqsIn S, omg (avu u) P ^ 2 ≤ W P := fun P hP => by
    rw [omg_avu hu hB hB' hG hP]
    refine (mn_sq _).trans ?_
    have h1 : ∀ t : Offs, rect (sg (omg u)) (pt P.1 t) P.2.1.1 5 P.2.1.2 5 ^ 2 ≤
        25 * ∑ k ∈ range 5, ∑ i ∈ range 5, Φ (pt P.1 t + (k • ev (5 * n) P.2.1.1 + i • ev (5 * n) P.2.1.2), P.2) := fun t => by
      refine (rect_sq _ _ _ _ _ _).trans ?_
      rw [show ((5 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) = 25 by norm_num]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => sum_le_sum fun i hi => le_of_eq ?_) (by norm_num)
      rw [sg_sq (sq_cor hP t (mem_range.mp hk) (mem_range.mp hi)), ← add_assoc]
      unfold sy
      rw [dite_eq_left P.2.2]
    refine (mn_mono h1).trans (le_of_eq ?_)
    simp only [mn, W]
    rw [← mul_sum, sum_comm, ← mul_assoc]
    norm_num
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
  have hW0 : ∀ P, 0 ≤ W P := fun P => mul_nonneg (by norm_num) (sum_nonneg fun k _ => sum_nonneg fun i _ => sum_nonneg fun t _ => hΦ0 _)
  refine (sum_le_sum hW).trans ((sum_le_univ_sum_of_nonneg hW0).trans (le_of_eq ?_))
  rw [← sum_ind (plaqsIn (up S)), Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [W]
  rw [← mul_sum, sum_comm]
  have h2 : ∀ k ∈ range 5, ∑ y : Si n, ∑ i ∈ range 5, ∑ t : Offs, Φ (pt y t + (k • ev (5 * n) d.1.1 + i • ev (5 * n) d.1.2), d) = 5 * ∑ x, Φ (x, d) := fun k _ => by
    rw [sum_comm, sum_congr rfl fun i _ => sum_yt_shift (fun x => Φ (x, d)) (k • ev (5 * n) d.1.1 + i • ev (5 * n) d.1.2)]
    simp
  rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

end

end EnP

end PaperLean

namespace PaperLean

namespace EnP

noncomputable section

/-! ## S3: the covariant difference of an average -/

/-- the constant of the averages. -/
def cQ : ℂ := ((Real.sqrt 5 / 125 : ℝ) : ℂ)

/-- the operator `T`: the averaged covariant difference. -/
def Tav {n : ℕ} (u : Bo (5 * n) → ℂ) (v : Bo (5 * n) → ℂ) (b : Bo n) : ℂ :=
  cQ * ∑ t : Offs, trans u b.1 t * ∑ i ∈ range 5, run u (pt b.1 t) b.2 i * v (pt b.1 t + i • ev (5 * n) b.2, b.2)

/-- the angle `-η`. -/
def eta {n : ℕ} (u : Bo (5 * n) → ℂ) (b : Bo n) (t : Offs) : ℝ := (mn fun t => el (sg (omg u)) b t) - el (sg (omg u)) b t

/-- the operator `R`: the remainder from the curvature. -/
def Rem {n : ℕ} (u : Bo (5 * n) → ℂ) (h : Si (5 * n) → ℂ) (b : Bo n) : ℂ :=
  cQ * ∑ t : Offs, trans u b.1 t * run u (pt b.1 t) b.2 5 * (cx (eta u b t) - 1) * h (pt (b.1 + ev n b.2) t)

theorem telescope {m : ℕ} (u : Bo m → ℂ) (h : Si m → ℂ) (x : Si m) (μ : Fin 3) (s : ℕ) :
    run u x μ s * h (x + s • ev m μ) - h x = ∑ i ∈ range s, run u x μ i * covD u h (x + i • ev m μ, μ) := by
  induction s with
  | zero => simp [AvP.run_zero]
  | succ s ih =>
    rw [sum_range_succ, ← ih, AvP.run_succ]
    have e2 : x + s • ev m μ + ev m μ = x + (s + 1) • ev m μ := by rw [succ_nsmul, add_assoc]
    simp only [covD, e2]
    ring

/-- **S3**, the identity. -/
theorem covD_avz {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) (b : Bo n)
    (hs : ∀ t, |el (sg (omg u)) b t| < Real.pi) :
    covD (avu u) (avz u h) b = Tav u (covD u h) b + Rem u h b := by
  have e : ∀ t : Offs, avu u b * (trans u (b.1 + ev n b.2) t * h (pt (b.1 + ev n b.2) t)) - trans u b.1 t * h (pt b.1 t) =
      trans u b.1 t * ∑ i ∈ range 5, run u (pt b.1 t) b.2 i * covD u h (pt b.1 t + i • ev (5 * n) b.2, b.2) +
      trans u b.1 t * run u (pt b.1 t) b.2 5 * (cx (eta u b t) - 1) * h (pt (b.1 + ev n b.2) t) := fun t => by
    rw [← telescope, ← mul_assoc, avu_trans hu b hs, ← AvP.pt_shift]
    unfold eta
    ring
  unfold covD Tav Rem
  unfold covD at e
  simp only [avz]
  rw [← mul_add, ← sum_add_distrib, ← sum_congr rfl fun t _ => e t, sum_sub_distrib, ← mul_sum]
  unfold cQ
  ring

theorem cQ_sq : ‖cQ‖ ^ 2 = 1 / 3125 := by
  unfold cQ
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem card_offs : Fintype.card Offs = 125 := by simp [Offs]

theorem norm_sum_sq {ι : Type} (s : Finset ι) (f : ι → ℂ) : ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 := norm_sum_le s f
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖f i‖)
  have h3 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h3.trans h2

theorem av_sq (f : Offs → ℂ) : ‖cQ * ∑ t : Offs, f t‖ ^ 2 ≤ 1 / 25 * ∑ t : Offs, ‖f t‖ ^ 2 := by
  have h := norm_sum_sq univ f
  rw [card_univ, card_offs] at h
  push_cast at h
  rw [norm_mul, mul_pow, cQ_sq]
  nlinarith

/-- **S3 (i)**, for functions of the fine bonds. -/
theorem Tav_le {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (v : Bo (5 * n) → ℂ) (S : Finset (Si n)) :
    ∑ b ∈ bondsIn S, ‖Tav u v b‖ ^ 2 ≤ ∑ b ∈ bondsIn (up S), ‖v b‖ ^ 2 := by
  set V : Bo (5 * n) → ℝ := ind (bondsIn (up S)) fun b => ‖v b‖ ^ 2 with hV
  have hV0 : ∀ b, 0 ≤ V b := ind_nonneg _ fun b => sq_nonneg _
  let W : Bo n → ℝ := fun b => 1 / 5 * ∑ i ∈ range 5, ∑ t : Offs, V (pt b.1 t + i • ev (5 * n) b.2, b.2)
  have hW : ∀ b ∈ bondsIn S, ‖Tav u v b‖ ^ 2 ≤ W b := fun b hb => by
    have hb' := mem_bondsIn.mp hb
    refine (av_sq _).trans ?_
    have h1 : ∀ t : Offs, ‖trans u b.1 t * ∑ i ∈ range 5, run u (pt b.1 t) b.2 i * v (pt b.1 t + i • ev (5 * n) b.2, b.2)‖ ^ 2 ≤
        5 * ∑ i ∈ range 5, V (pt b.1 t + i • ev (5 * n) b.2, b.2) := fun t => by
      rw [norm_mul, AvP.norm_trans hu, one_mul]
      refine (norm_sum_sq _ _).trans (le_of_eq ?_)
      rw [card_range]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [norm_mul, AvP.norm_run hu, one_mul, hV, ind_mem]
      refine mem_bondsIn.mpr ⟨walk_mem hb'.1 hb'.2 t i (by omega), ?_⟩
      have := walk_mem hb'.1 hb'.2 t (i + 1) (by omega)
      rwa [succ_nsmul, ← add_assoc] at this
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h1 t) (by norm_num)).trans (le_of_eq ?_)
    simp only [W]
    rw [← mul_sum, sum_comm, ← mul_assoc]; norm_num
  have hW0 : ∀ b, 0 ≤ W b := fun b => mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun t _ => hV0 _)
  refine (sum_le_sum hW).trans ((sum_le_univ_sum_of_nonneg hW0).trans (le_of_eq ?_))
  rw [← sum_ind (bondsIn (up S)), Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun μ _ => ?_
  simp only [W]
  rw [← mul_sum, sum_comm, sum_congr rfl fun i _ => sum_yt_shift (fun x => V (x, μ)) (i • ev (5 * n) μ)]
  simp [hV]

/-- **S3 (ii)**. -/
theorem avz_le {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) (S : Finset (Si n)) :
    ∑ y ∈ S, ‖avz u h y‖ ^ 2 ≤ 1 / 25 * ∑ x ∈ up S, ‖h x‖ ^ 2 := by
  set V : Si (5 * n) → ℝ := ind (up S) fun x => ‖h x‖ ^ 2 with hV
  have hV0 : ∀ b, 0 ≤ V b := ind_nonneg _ fun b => sq_nonneg _
  have hW : ∀ y ∈ S, ‖avz u h y‖ ^ 2 ≤ 1 / 25 * ∑ t : Offs, V (pt y t) := fun y hy => by
    refine (av_sq _).trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [norm_mul, AvP.norm_trans hu, one_mul, hV, ind_mem (pt_mem_up.mpr hy)]
  refine (sum_le_sum hW).trans ((sum_le_univ_sum_of_nonneg fun y => mul_nonneg (by norm_num) (sum_nonneg fun t _ => hV0 _)).trans (le_of_eq ?_))
  rw [← mul_sum, sum_yt, hV, sum_ind]

theorem cx_sub_one (a : ℝ) : ‖cx a - 1‖ ≤ |a| := by
  unfold cx
  rw [mul_comm, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem Rem_sq {n : ℕ} {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) (b : Bo n) :
    ‖Rem u h b‖ ^ 2 ≤ 1 / 25 * ∑ t : Offs, eta u b t ^ 2 * ‖h (pt (b.1 + ev n b.2) t)‖ ^ 2 := by
  refine (av_sq _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by norm_num))
  rw [norm_mul, norm_mul, norm_mul, AvP.norm_trans hu, AvP.norm_run hu, one_mul, one_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs (eta u b t)]
  exact pow_le_pow_left₀ (norm_nonneg _) (cx_sub_one _) 2

/-- **S3 (iii)**. -/
theorem Rem_le {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) {S : Finset (Si n)} {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ p ∈ plaqsIn (up S), |omg u p| ≤ B) :
    ∑ b ∈ bondsIn S, ‖Rem u h b‖ ^ 2 ≤ 768 * B ^ 2 * ∑ x ∈ up S, ‖h x‖ ^ 2 := by
  set V : Si (5 * n) → ℝ := ind (up S) fun x => ‖h x‖ ^ 2 with hV
  have hV0 : ∀ b, 0 ≤ V b := ind_nonneg _ fun b => sq_nonneg _
  have hW : ∀ b ∈ bondsIn S, ‖Rem u h b‖ ^ 2 ≤ 256 * B ^ 2 * ∑ t : Offs, V (pt (b.1 + ev n b.2) t) := fun b hb => by
    refine (Rem_sq hu h b).trans ?_
    have h1 : ∀ t : Offs, eta u b t ^ 2 * ‖h (pt (b.1 + ev n b.2) t)‖ ^ 2 ≤ 6400 * B ^ 2 * V (pt (b.1 + ev n b.2) t) := fun t => by
      rw [hV, ind_mem (pt_mem_up.mpr (mem_bondsIn.mp hb).2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have a1 := abs_le.mp (mn_bound fun t => el_bound hB hG hb t)
      have a2 := abs_le.mp (el_bound hB hG hb t)
      have a3 : |eta u b t| ≤ 80 * B := by
        unfold eta; rw [abs_le]; constructor <;> linarith
      rw [← sq_abs]
      calc |eta u b t| ^ 2 ≤ (80 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a3 2
        _ = 6400 * B ^ 2 := by ring
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h1 t) (by norm_num)).trans (le_of_eq ?_)
    rw [← mul_sum]; ring
  refine (sum_le_sum hW).trans ((sum_le_univ_sum_of_nonneg fun b => mul_nonneg (by positivity) (sum_nonneg fun t _ => hV0 _)).trans (le_of_eq ?_))
  rw [Fintype.sum_prod_type_right]
  have h2 : ∀ μ : Fin 3, ∑ y : Si n, 256 * B ^ 2 * ∑ t : Offs, V (pt (y + ev n μ) t) = 256 * B ^ 2 * ∑ x ∈ up S, ‖h x‖ ^ 2 := fun μ => by
    rw [← mul_sum, sum_shift (fun y => ∑ t : Offs, V (pt y t)), sum_yt, hV, sum_ind]
  rw [sum_congr rfl fun μ _ => h2 μ]
  simp; ring

theorem eta_sq {n : ℕ} (u : Bo (5 * n) → ℂ) (b : Bo n) : ∑ t : Offs, eta u b t ^ 2 ≤ ∑ t : Offs, el (sg (omg u)) b t ^ 2 := by
  set f : Offs → ℝ := fun t => el (sg (omg u)) b t with hf
  have h1 : ∑ t : Offs, eta u b t ^ 2 = ∑ t : Offs, f t ^ 2 - 125 * mn f ^ 2 := by
    have : ∀ t, eta u b t ^ 2 = f t ^ 2 - 2 * mn f * f t + mn f ^ 2 := fun t => by unfold eta; ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, card_offs, nsmul_eq_mul]
    have h2 : ∑ t : Offs, f t = 125 * mn f := by unfold mn; ring
    rw [h2]; push_cast; ring
  rw [h1]
  have := sq_nonneg (mn f)
  linarith

theorem el_sq {n : ℕ} [NeZero n] {S : Finset (Si n)} {G : Pl (5 * n) → ℝ} {b : Bo n} (hb : b ∈ bondsIn S) (t : Offs) :
    el (sg G) b t ^ 2 ≤ 40 * ∑ ν ∈ univ.filter (fun ν => ν ≠ b.2), ∑ k ∈ range (t ν), ∑ i ∈ range 5,
      sy (ind (plaqsIn (up S)) fun p => G p ^ 2) (pt b.1 (lb t ν) + k • ev (5 * n) ν + i • ev (5 * n) b.2) ν b.2 := by
  have h0 : el (sg G) b t = ∑ ν ∈ univ.filter (fun ν => ν ≠ b.2), rect (sg G) (pt b.1 (lb t ν)) ν (t ν) b.2 5 := by
    unfold el
    refine (sum_filter_of_ne (p := fun ν : Fin 3 => ν ≠ b.2) ?_).symm
    intro ν _ h hν
    refine h ?_
    subst hν
    unfold rect
    exact sum_eq_zero fun k _ => sum_eq_zero fun i _ => by simp [sg]
  have hc : ((univ.filter (fun ν : Fin 3 => ν ≠ b.2)).card : ℝ) = 2 := by
    have : ∀ μ : Fin 3, (univ.filter (fun ν : Fin 3 => ν ≠ μ)).card = 2 := by decide
    rw [this]; norm_num
  rw [h0]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [hc, mul_sum, mul_sum]
  refine sum_le_sum fun ν _ => ?_
  have h1 := rect_sq (sg G) (pt b.1 (lb t ν)) ν (t ν) b.2 5
  have h2 : ((t ν : ℕ) : ℝ) ≤ 4 := by exact_mod_cast AvP.le4 (t ν)
  have h3 : ∑ k ∈ range (t ν), ∑ i ∈ range 5, sg G (pt b.1 (lb t ν) + k • ev (5 * n) ν + i • ev (5 * n) b.2) ν b.2 ^ 2 =
      ∑ k ∈ range (t ν), ∑ i ∈ range 5, sy (ind (plaqsIn (up S)) fun p => G p ^ 2) (pt b.1 (lb t ν) + k • ev (5 * n) ν + i • ev (5 * n) b.2) ν b.2 :=
    sum_congr rfl fun k hk => sum_congr rfl fun i hi => sg_sq (strip_cor hb t ν (mem_range.mp hk) (mem_range.mp hi))
  rw [← h3]
  have h4 : 0 ≤ ∑ k ∈ range (t ν), ∑ i ∈ range 5, sg G (pt b.1 (lb t ν) + k • ev (5 * n) ν + i • ev (5 * n) b.2) ν b.2 ^ 2 :=
    sum_nonneg fun k _ => sum_nonneg fun i _ => sq_nonneg _
  push_cast at h1
  nlinarith

/-- the strips of all bonds: every plaquette occurs at most twice for every offset. -/
theorem sum_el {n : ℕ} [NeZero n] (S : Finset (Si n)) (G : Pl (5 * n) → ℝ) (t : Offs) :
    ∑ b ∈ bondsIn S, el (sg G) b t ^ 2 ≤ 80 * ∑ p ∈ plaqsIn (up S), G p ^ 2 := by
  set Φ : Pl (5 * n) → ℝ := ind (plaqsIn (up S)) fun p => G p ^ 2 with hΦ
  have hΦ0 : ∀ p, 0 ≤ Φ p := ind_nonneg _ fun p => sq_nonneg _
  refine (sum_le_sum fun b hb => el_sq hb t).trans ?_
  refine (sum_le_univ_sum_of_nonneg fun b => mul_nonneg (by norm_num) (sum_nonneg fun ν _ => sum_nonneg fun k _ => sum_nonneg fun i _ => sy_nonneg hΦ0 _ _ _)).trans ?_
  rw [Fintype.sum_prod_type_right]
  have h1 : ∀ μ : Fin 3, ∑ y : Si n, 40 * ∑ ν ∈ univ.filter (fun ν => ν ≠ μ), ∑ k ∈ range (t ν), ∑ i ∈ range 5,
      sy Φ (pt y (lb t ν) + k • ev (5 * n) ν + i • ev (5 * n) μ) ν μ ≤ 40 * ∑ ν : Fin 3, ∑ z, sy Φ z ν μ := fun μ => by
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (sum_le_sum fun ν hν => sum_strip (φ := fun z => sy Φ z ν μ) (fun z => sy_nonneg hΦ0 _ _ _) t (mem_filter.mp hν).2).trans ?_
    exact sum_le_univ_sum_of_nonneg fun ν => sum_nonneg fun z _ => sy_nonneg hΦ0 _ _ _
  refine (sum_le_sum fun μ _ => h1 μ).trans (le_of_eq ?_)
  rw [← mul_sum, sum_sy, hΦ, sum_ind]; ring

/-- **S3 (iv)**, with the constant 400 for the squares. -/
theorem Rem_le' {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) {S : Finset (Si n)} {H : ℝ}
    (hH : ∀ x ∈ up S, ‖h x‖ ≤ H) :
    ∑ b ∈ bondsIn S, ‖Rem u h b‖ ^ 2 ≤ 400 * H ^ 2 * ∑ p ∈ plaqsIn (up S), omg u p ^ 2 := by
  have hW : ∀ b ∈ bondsIn S, ‖Rem u h b‖ ^ 2 ≤ 1 / 25 * H ^ 2 * ∑ t : Offs, el (sg (omg u)) b t ^ 2 := fun b hb => by
    refine (Rem_sq hu h b).trans ?_
    have h1 : ∀ t : Offs, eta u b t ^ 2 * ‖h (pt (b.1 + ev n b.2) t)‖ ^ 2 ≤ eta u b t ^ 2 * H ^ 2 := fun t =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hH _ (pt_mem_up.mpr (mem_bondsIn.mp hb).2)) 2) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h1 t) (by norm_num)).trans ?_
    rw [← sum_mul]
    have h2 := mul_le_mul_of_nonneg_right (eta_sq u b) (sq_nonneg H)
    linarith
  refine (sum_le_sum hW).trans ?_
  rw [← mul_sum, sum_comm]
  have h3 := sum_le_sum fun (t : Offs) (_ : t ∈ univ) => sum_el S (omg u) t
  rw [sum_const, card_univ, card_offs, nsmul_eq_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 / 25 * H ^ 2)
  refine h4.trans (le_of_eq ?_)
  push_cast; ring

end

end EnP

end PaperLean

namespace PaperLean

namespace EnP

noncomputable section

/-! ## the norm of a function on a finite set -/

/-- the square root of the sum of the squares. -/
def nS {ι : Type} (s : Finset ι) (f : ι → ℂ) : ℝ := Real.sqrt (∑ i ∈ s, ‖f i‖ ^ 2)

theorem nS_nonneg {ι : Type} (s : Finset ι) (f : ι → ℂ) : 0 ≤ nS s f := Real.sqrt_nonneg _

theorem nS_sq {ι : Type} (s : Finset ι) (f : ι → ℂ) : nS s f ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem nS_le {ι : Type} {s : Finset ι} {f : ι → ℂ} {A : ℝ} (hA : 0 ≤ A) (h : ∑ i ∈ s, ‖f i‖ ^ 2 ≤ A ^ 2) : nS s f ≤ A := by
  unfold nS; rw [← Real.sqrt_sq hA]; exact Real.sqrt_le_sqrt h

theorem nS_add {ι : Type} (s : Finset ι) (f g : ι → ℂ) : nS s (fun i => f i + g i) ≤ nS s f + nS s g := by
  refine nS_le (add_nonneg (nS_nonneg _ _) (nS_nonneg _ _)) ?_
  have h1 : ∑ i ∈ s, ‖f i + g i‖ ^ 2 ≤ ∑ i ∈ s, (‖f i‖ ^ 2 + 2 * (‖f i‖ * ‖g i‖) + ‖g i‖ ^ 2) := sum_le_sum fun i _ => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2
    linarith
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) fun i => ‖g i‖
  rw [← nS_sq s f, ← nS_sq s g] at h1 h2
  have h3 : ∑ i ∈ s, ‖f i‖ * ‖g i‖ ≤ nS s f * nS s g :=
    abs_le_of_sq_le_sq' (by rw [mul_pow]; exact h2) (mul_nonneg (nS_nonneg _ _) (nS_nonneg _ _)) |>.2
  nlinarith

theorem nS_congr {ι : Type} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, f i = g i) : nS s f = nS s g := by
  unfold nS; rw [sum_congr rfl fun i hi => by rw [h i hi]]

theorem nS_neg {ι : Type} (s : Finset ι) (f : ι → ℂ) : nS s (fun i => -f i) = nS s f := by simp [nS]

theorem covD_add {m : ℕ} (u : Bo m → ℂ) (f g : Si m → ℂ) : covD u (fun x => f x + g x) = fun b => covD u f b + covD u g b := by
  funext b; simp only [covD]; ring

/-- the trivial bound of the covariant difference: every site has six bonds. -/
theorem covD_le {m : ℕ} [NeZero m] {u : Bo m → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si m → ℂ) (S : Finset (Si m)) :
    ∑ b ∈ bondsIn S, ‖covD u h b‖ ^ 2 ≤ 12 * ∑ x ∈ S, ‖h x‖ ^ 2 := by
  set V : Si m → ℝ := ind S fun x => ‖h x‖ ^ 2 with hV
  have hV0 : ∀ b, 0 ≤ V b := ind_nonneg _ fun b => sq_nonneg _
  have hW : ∀ b ∈ bondsIn S, ‖covD u h b‖ ^ 2 ≤ 2 * V (b.1 + ev m b.2) + 2 * V b.1 := fun b hb => by
    have hb' := mem_bondsIn.mp hb
    rw [hV, ind_mem hb'.1, ind_mem hb'.2]
    have h1 : ‖covD u h b‖ ≤ ‖h (b.1 + ev m b.2)‖ + ‖h b.1‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hu, one_mul]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖h (b.1 + ev m b.2)‖ - ‖h b.1‖)]
  refine (sum_le_sum hW).trans ((sum_le_univ_sum_of_nonneg fun b => add_nonneg (mul_nonneg (by norm_num) (hV0 _)) (mul_nonneg (by norm_num) (hV0 _))).trans (le_of_eq ?_))
  rw [Fintype.sum_prod_type_right]
  have h2 : ∀ μ : Fin 3, ∑ y : Si m, (2 * V (y + ev m μ) + 2 * V y) = 4 * ∑ x ∈ S, ‖h x‖ ^ 2 := fun μ => by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_shift V, hV, sum_ind]; ring
  rw [sum_congr rfl fun μ _ => h2 μ]
  simp; ring

theorem Rem_add {n : ℕ} (u : Bo (5 * n) → ℂ) (w h : Si (5 * n) → ℂ) (b : Bo n) : Rem u (fun x => w x + h x) b = Rem u w b + Rem u h b := by
  unfold Rem; rw [← mul_add, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun t _ => by ring

theorem avz_add {n : ℕ} (u : Bo (5 * n) → ℂ) (w h : Si (5 * n) → ℂ) (y : Si n) : avz u (fun x => w x + h x) y = avz u w y + avz u h y := by
  unfold avz; rw [← mul_add, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun t _ => by ring

/-! ## the tower -/

theorem down {m : ℕ} {P : ℕ → Prop} (h0 : P m) (hs : ∀ i, i < m → P (i + 1) → P i) : ∀ i, i ≤ m → P i := by
  have h : ∀ k i, i + k = m → P i := fun k => by
    induction k with
    | zero => intro i hi; rw [show i = m by omega]; exact h0
    | succ k ih => intro i hi; exact hs i (by omega) (ih (i + 1) (by omega))
  exact fun i hi => h (m - i) i (by omega)

theorem under_succ {n : ℕ} [NeZero n] (X : Finset (Si n)) (i : ℕ) : under X (i + 1) = up (n := side n i) (under X i) := by
  classical
  ext x
  have h : x ∈ under X (i + 1) ↔ bl (n := side n i) x ∈ under X i := by
    rw [under]
    refine Iff.trans mem_filter ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  exact h.trans mem_up.symm

section Tower

variable {n m : ℕ} [NeZero n] {c : Tow n m} {e ρ : ℝ} {th ph : ℕ → ℝ} {X : Finset (Si n)}

theorem unit_all (H : c.OK e ρ th ph X) : ∀ i, i ≤ m → ∀ b, ‖c.u i b‖ = 1 := by
  refine down H.unit fun i hi ih b => ?_
  rw [H.avg i hi]
  exact AvP.norm_avu (n := side n i) ih b

theorem small_up (H : c.OK e ρ th ph X) {i : ℕ} (hi : i < m) : ∀ p ∈ plaqsIn (up (n := side n i) (under X i)), |omg (m := 5 * side n i) (c.u (i + 1)) p| ≤ th (i + 1) := by
  rw [← under_succ]
  exact H.small (i + 1) (by omega) (by omega)

theorem th_le (H : c.OK e ρ th ph X) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ m) : th i ≤ 1 / 100 :=
  (single_le_sum (fun j _ => H.th_nonneg j) (mem_Icc.mpr ⟨h1, hi⟩)).trans H.th_sum

theorem Cur_nonneg (c : Tow n m) (X : Finset (Si n)) : 0 ≤ c.Cur X := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
theorem Kin_nonneg (c : Tow n m) (X : Finset (Si n)) : 0 ≤ c.Kin X := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
theorem Ker_nonneg (c : Tow n m) (X : Finset (Si n)) : 0 ≤ c.Ker X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
theorem Pot_nonneg (c : Tow n m) (e ρ : ℝ) (X : Finset (Si n)) : 0 ≤ c.Pot e ρ X := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem s5 (i : ℕ) : (Real.sqrt 5 ^ i) ^ 2 = 5 ^ i := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
theorem s5pos (i : ℕ) : 0 < Real.sqrt 5 ^ i := pow_pos (Real.sqrt_pos.mpr (by norm_num)) i

/-- **Lemma P** at all heights. -/
theorem curv_all (H : c.OK e ρ th ph X) (hm : 1 ≤ m) : ∀ i, i ≤ m → ∑ p ∈ plaqsIn (under X i), omg (c.u i) p ^ 2 ≤ 2 * (e ^ 2 / 5 ^ i) * c.Cur X := by
  have he := H.e_pos
  refine down ?_ fun i hi ih => ?_
  · refine le_of_eq ?_
    unfold Tow.Cur
    have h1 : ∀ p ∈ plaqsIn (under X m), omg (c.u m) p ^ 2 = e ^ 2 / 5 ^ m * c.F p ^ 2 := fun p hp => by
      rw [H.curv hm p hp]
      show _ = e ^ 2 / 5 ^ m * (omg (c.u m) p / _) ^ 2
      rw [div_pow, div_pow, s5]
      have := he.ne'
      field_simp
    rw [sum_congr rfl h1, ← mul_sum]; ring
  · have h1 := curv_step (n := side n i) (unit_all H (i + 1) hi) (S := under X i) (H.th_nonneg (i + 1)) (th_le H (by omega) hi) (small_up H hi)
    rw [← H.avg i hi, ← under_succ] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans (le_of_eq ?_))
    rw [pow_succ (5 : ℝ) i]; field_simp

/-- the energy of the kernels from the height `i` on. -/
def Ks (c : Tow n m) (X : Finset (Si n)) (i : ℕ) : ℝ := ∑ j ∈ Ico i m, ∑ y ∈ under X j, ‖c.g j y‖ ^ 2

theorem Ks_nonneg (c : Tow n m) (X : Finset (Si n)) (i : ℕ) : 0 ≤ Ks c X i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem Ks_le (c : Tow n m) (X : Finset (Si n)) (i : ℕ) : Ks c X i ≤ c.Ker X := by
  unfold Ks Tow.Ker
  refine sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- the induction of **Lemma B**: the field of the height `i` as the average of the finest field plus the averages of the residuals. -/
theorem grad_ind (H : c.OK e ρ th ph X) : ∀ i, i ≤ m → ∃ w h : Si (side n i) → ℂ, (c.z i = fun x => w x + h x) ∧
    ∑ x ∈ under X i, ‖h x‖ ^ 2 ≤ 25 / 24 * Ks c X i ∧
    nS (bondsIn (under X i)) (covD (c.u i) w) ≤ Real.sqrt (2 * c.Kin X) + 29 * Real.sqrt (c.Cur X) * ∑ j ∈ Ico (i + 1) (m + 1), ph j +
      29 * Real.sqrt (c.Ker X) * ∑ j ∈ Ico (i + 1) (m + 1), th j := by
  have he := H.e_pos
  refine down ?_ fun i hi ih => ?_
  · refine ⟨c.z m, fun _ => 0, by simp, by simp [Ks], ?_⟩
    simp only [Ico_self, sum_empty, mul_zero, add_zero]
    refine Real.sqrt_le_sqrt (le_of_eq ?_)
    unfold Tow.Kin; ring
  · obtain ⟨w, h, hz, hh, hw⟩ := ih
    have hu := unit_all H (i + 1) hi
    have hG := small_up H hi
    have hB := H.th_nonneg (i + 1)
    have hB' := th_le H (i := i + 1) (by omega) hi
    have hpi := Real.pi_gt_three
    refine ⟨avz (n := side n i) (c.u (i + 1)) w, fun y => avz (n := side n i) (c.u (i + 1)) h y + c.g i y, ?_, ?_, ?_⟩
    · funext y
      have h1 : avz (n := side n i) (c.u (i + 1)) (c.z (i + 1)) y = avz (n := side n i) (c.u (i + 1)) w y + avz (n := side n i) (c.u (i + 1)) h y := by
        rw [hz]; exact avz_add (n := side n i) _ _ _ _
      show c.z i y = avz (n := side n i) (c.u (i + 1)) w y + (avz (n := side n i) (c.u (i + 1)) h y + (c.z i y - avz (n := side n i) (c.u (i + 1)) (c.z (i + 1)) y))
      rw [h1]; ring
    · have h1 := avz_le (n := side n i) hu h (under X i)
      rw [← under_succ] at h1
      have h2 : Ks c X i = ∑ y ∈ under X i, ‖c.g i y‖ ^ 2 + Ks c X (i + 1) := by
        unfold Ks; rw [sum_eq_sum_Ico_succ_bot hi]
      have h3 : ∀ y ∈ under X i, ‖avz (n := side n i) (c.u (i + 1)) h y + c.g i y‖ ^ 2 ≤ 25 * ‖avz (n := side n i) (c.u (i + 1)) h y‖ ^ 2 + 25 / 24 * ‖c.g i y‖ ^ 2 := fun y _ => by
        have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (avz (n := side n i) (c.u (i + 1)) h y) (c.g i y)) 2
        nlinarith [sq_nonneg (24 * ‖avz (n := side n i) (c.u (i + 1)) h y‖ - ‖c.g i y‖)]
      refine (sum_le_sum h3).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2]
      have h5 := h1.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
      linarith
    · have hs : ∀ b ∈ bondsIn (under X i), ∀ t, |el (n := side n i) (sg (omg (m := 5 * side n i) (c.u (i + 1)))) b t| < Real.pi := fun b hb t => by
        have := el_bound (n := side n i) hB hG hb t
        linarith
      have h1 : nS (bondsIn (under X i)) (covD (c.u i) (avz (n := side n i) (c.u (i + 1)) w)) = nS (bondsIn (under X i)) (fun b =>
          (Tav (n := side n i) (c.u (i + 1)) (covD (c.u (i + 1)) w) b + Rem (n := side n i) (c.u (i + 1)) (c.z (i + 1)) b) + -Rem (n := side n i) (c.u (i + 1)) h b) := by
        refine nS_congr fun b hb => ?_
        rw [H.avg i hi, covD_avz (n := side n i) hu w b (hs b hb)]
        have e1 : Rem (n := side n i) (c.u (i + 1)) (c.z (i + 1)) b = Rem (n := side n i) (c.u (i + 1)) w b + Rem (n := side n i) (c.u (i + 1)) h b := by
          rw [hz]; exact Rem_add (n := side n i) _ _ _ _
        rw [e1]; ring
      rw [h1]
      have a1 : nS (bondsIn (under X i)) (Tav (n := side n i) (c.u (i + 1)) (covD (c.u (i + 1)) w)) ≤ nS (bondsIn (under X (i + 1))) (covD (c.u (i + 1)) w) := by
        unfold nS
        rw [under_succ]
        exact Real.sqrt_le_sqrt (Tav_le (n := side n i) hu _ (under X i))
      have a2 : nS (bondsIn (under X i)) (Rem (n := side n i) (c.u (i + 1)) (c.z (i + 1))) ≤ 29 * Real.sqrt (c.Cur X) * ph (i + 1) := by
        refine nS_le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (H.ph_nonneg _)) ?_
        have b1 := Rem_le' (n := side n i) hu (c.z (i + 1)) (S := under X i) (H := ph (i + 1) * (Real.sqrt 5 ^ (i + 1) / e)) fun x hx => by
          rw [← under_succ] at hx
          have b2 := H.field (i + 1) (by omega) hi x hx
          have b3 := s5pos (i + 1)
          rw [← mul_div_assoc, le_div_iff₀ he]
          rw [div_mul_eq_mul_div, div_le_iff₀ b3] at b2
          linarith
        rw [← under_succ] at b1
        refine b1.trans ?_
        have b4 := mul_le_mul_of_nonneg_left (curv_all H (by omega) (i + 1) hi) (by positivity : (0 : ℝ) ≤ 400 * (ph (i + 1) * (Real.sqrt 5 ^ (i + 1) / e)) ^ 2)
        refine b4.trans ?_
        rw [mul_pow, div_pow, s5, mul_pow, mul_pow, Real.sq_sqrt (Cur_nonneg c X)]
        have b5 : 400 * (ph (i + 1) ^ 2 * (5 ^ (i + 1) / e ^ 2)) * (2 * (e ^ 2 / 5 ^ (i + 1)) * c.Cur X) = 800 * (ph (i + 1) ^ 2 * c.Cur X) := by
          have := he.ne'
          field_simp; ring
        rw [b5]
        have := mul_nonneg (sq_nonneg (ph (i + 1))) (Cur_nonneg c X)
        nlinarith
      have a3 : nS (bondsIn (under X i)) (fun b => -Rem (n := side n i) (c.u (i + 1)) h b) ≤ 29 * Real.sqrt (c.Ker X) * th (i + 1) := by
        rw [nS_neg]
        refine nS_le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hB) ?_
        have b1 := Rem_le (n := side n i) hu h (S := under X i) hB hG
        rw [← under_succ] at b1
        refine b1.trans ?_
        have b2 : ∑ x ∈ under X (i + 1), ‖h x‖ ^ 2 ≤ 25 / 24 * c.Ker X := hh.trans (mul_le_mul_of_nonneg_left (Ks_le c X (i + 1)) (by norm_num))
        refine (mul_le_mul_of_nonneg_left b2 (by positivity)).trans ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Ker_nonneg c X)]
        have := mul_nonneg (sq_nonneg (th (i + 1))) (Ker_nonneg c X)
        nlinarith
      have a4 := nS_add (bondsIn (under X i)) (fun b => Tav (n := side n i) (c.u (i + 1)) (covD (c.u (i + 1)) w) b + Rem (n := side n i) (c.u (i + 1)) (c.z (i + 1)) b)
        (fun b => -Rem (n := side n i) (c.u (i + 1)) h b)
      have a5 := nS_add (bondsIn (under X i)) (Tav (n := side n i) (c.u (i + 1)) (covD (c.u (i + 1)) w)) (Rem (n := side n i) (c.u (i + 1)) (c.z (i + 1)))
      rw [sum_eq_sum_Ico_succ_bot (show i + 1 < m + 1 by omega) ph, sum_eq_sum_Ico_succ_bot (show i + 1 < m + 1 by omega) th]
      linarith

theorem ico_le (H : c.OK e ρ th ph X) (i : ℕ) : ∑ j ∈ Ico (i + 1) (m + 1), ph j ≤ 1 / 80 ∧ ∑ j ∈ Ico (i + 1) (m + 1), th j ≤ 1 / 100 := by
  have h : Ico (i + 1) (m + 1) ⊆ Icc 1 m := fun j hj => by
    have := mem_Ico.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  exact ⟨(sum_le_sum_of_subset_of_nonneg h fun j _ _ => H.ph_nonneg j).trans H.ph_sum,
    (sum_le_sum_of_subset_of_nonneg h fun j _ _ => H.th_nonneg j).trans H.th_sum⟩

/-- **Lemma B** at all heights. -/
theorem grad_all (H : c.OK e ρ th ph X) (i : ℕ) (hi : i ≤ m) : ∑ b ∈ bondsIn (under X i), ‖covD (c.u i) (c.z i) b‖ ^ 2 ≤ 17 * c.En e ρ X := by
  obtain ⟨w, h, hz, hh, hw⟩ := grad_ind H i hi
  obtain ⟨p1, p2⟩ := ico_le H i
  have hK := Ker_nonneg c X
  have hC := Cur_nonneg c X
  have hV := Kin_nonneg c X
  have hP := Pot_nonneg c e ρ X
  have h1 : nS (bondsIn (under X i)) (covD (c.u i) h) ≤ 3.54 * Real.sqrt (c.Ker X) := by
    refine nS_le (by positivity) ((covD_le (unit_all H i hi) h (under X i)).trans ?_)
    rw [mul_pow, Real.sq_sqrt hK]
    have := hh.trans (mul_le_mul_of_nonneg_left (Ks_le c X i) (by norm_num))
    linarith
  have h2 := nS_add (bondsIn (under X i)) (covD (c.u i) w) (covD (c.u i) h)
  rw [← covD_add, ← hz] at h2
  set a := Real.sqrt (2 * c.Kin X) with ha
  set s := Real.sqrt (c.Cur X) with hs
  set k := Real.sqrt (c.Ker X) with hk
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have k0 : 0 ≤ k := Real.sqrt_nonneg _
  have a2 : a ^ 2 = 2 * c.Kin X := Real.sq_sqrt (by linarith)
  have s2 : s ^ 2 = c.Cur X := Real.sq_sqrt hC
  have k2 : k ^ 2 = c.Ker X := Real.sq_sqrt hK
  have h3 : nS (bondsIn (under X i)) (covD (c.u i) (c.z i)) ≤ a + 0.3625 * s + 3.83 * k := by
    have q1 := mul_le_mul_of_nonneg_left p1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 29) s0)
    have q2 := mul_le_mul_of_nonneg_left p2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 29) k0)
    linarith
  rw [← nS_sq]
  refine (pow_le_pow_left₀ (nS_nonneg _ _) h3 2).trans ?_
  unfold Tow.En
  nlinarith [sq_nonneg (0.3625 * a - 2 * s), sq_nonneg (3.83 * a - 2 * k), sq_nonneg (3.83 * s - 0.3625 * k)]

end Tower

end

end EnP

theorem energyP : EnergyP := by
  intro n m _ c e ρ th ph X H
  cases m with
  | zero => exact le_of_eq (by unfold Tow.Cur Tow.fT; rw [← mul_assoc]; norm_num; rfl)
  | succ m =>
    have h := EnP.curv_all H (by omega) 0 (by omega)
    have he := H.e_pos
    have h1 : ∀ p ∈ plaqsIn X, c.fT e p ^ 2 = 1 / e ^ 2 * EnP.omg (c.u 0) p ^ 2 := fun p _ => by
      show (EnP.omg (c.u 0) p / e) ^ 2 = _
      rw [div_pow]; ring
    rw [sum_congr rfl h1, ← mul_sum]
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / e ^ 2)
    refine h2.trans (le_of_eq ?_)
    rw [pow_zero]
    have := he.ne'
    field_simp

theorem energyB : EnergyB := by
  intro n m _ c e ρ th ph X H
  exact EnP.grad_all H 0 (Nat.zero_le m)

end PaperLean

namespace PaperLean

namespace EnP

noncomputable section

/-! ## one step for the modulus -/

/-- sums over the fine sites over a set. -/
theorem sum_up {n : ℕ} [NeZero n] (S : Finset (Si n)) (φ : Si (5 * n) → ℝ) : ∑ x ∈ up S, φ x = ∑ y ∈ S, ∑ t : Offs, φ (pt y t) := by
  rw [← sum_ind (up S), ← sum_yt, ← sum_ind S]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ S
  · rw [ind_mem h]; exact sum_congr rfl fun t _ => ind_mem (pt_mem_up.mpr h)
  · have h1 : ind S (fun y => ∑ t : Offs, φ (pt y t)) y = 0 := by simp [ind, h]
    rw [h1]
    exact sum_eq_zero fun t _ => by
      have : pt y t ∉ up S := fun h2 => h (pt_mem_up.mp h2)
      simp [ind, this]

/-- the positive part of `(r² - s²)/r`. -/
def Fp (r s : ℝ) : ℝ := max (r ^ 2 - s ^ 2) 0 / r

theorem Fp_nonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ Fp r s := div_nonneg (le_max_right _ _) hr.le

theorem Fp_ge {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : r - s ≤ Fp r s := by
  unfold Fp
  rw [le_div_iff₀ hr]
  by_cases h : s ≤ r
  · exact le_trans (by nlinarith) (le_max_left _ _)
  · exact le_trans (by nlinarith [not_le.mp h]) (le_max_right _ _)

theorem Fp_lip {r s s' d : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hs' : 0 ≤ s') (hd : 0 ≤ d) (h : s' ≤ s + d) : Fp r s ≤ Fp r s' + 2 * d := by
  unfold Fp
  rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
  refine max_le ?_ (add_nonneg (le_max_right _ _) (by positivity))
  by_cases h1 : s' ≤ r
  · have := le_max_left (r ^ 2 - s' ^ 2) 0
    by_cases h2 : s ≤ r
    · nlinarith
    · have h2 := not_le.mp h2
      nlinarith [mul_nonneg hd hr.le]
  · have h1 := not_le.mp h1
    have := le_max_right (r ^ 2 - s' ^ 2) 0
    by_cases h2 : s ≤ r
    · nlinarith
    · have h2 := not_le.mp h2
      nlinarith [mul_nonneg hd hr.le]

theorem Fp_scale {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (s : ℝ) : Fp (a * r) (a * s) = a * Fp r s := by
  unfold Fp
  have h : max ((a * r) ^ 2 - (a * s) ^ 2) 0 = a ^ 2 * max (r ^ 2 - s ^ 2) 0 := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg a), mul_zero]; congr 1; ring
  rw [h]; field_simp

theorem var_real (f : Offs → ℝ) (a : ℝ) : 1 / 125 * ∑ t, f t ^ 2 - (1 / 125 * ∑ t, f t) ^ 2 ≤ 1 / 125 * ∑ t, (f t - a) ^ 2 := by
  have h : ∑ t, (f t - a) ^ 2 = ∑ t, f t ^ 2 - 2 * a * ∑ t, f t + 125 * a ^ 2 := by
    have : ∀ t, (f t - a) ^ 2 = f t ^ 2 - 2 * a * f t + a ^ 2 := fun t => by ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, card_offs, nsmul_eq_mul]; push_cast; ring
  rw [h]
  nlinarith [sq_nonneg (1 / 125 * ∑ t, f t - a)]

theorem nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- the mean of the squares minus the square of the mean. -/
theorem var_le (f : Offs → ℂ) (a : ℂ) :
    1 / 125 * ∑ t, ‖f t‖ ^ 2 - ‖((1 / 125 : ℝ) : ℂ) * ∑ t, f t‖ ^ 2 ≤ 1 / 125 * ∑ t, ‖f t - a‖ ^ 2 := by
  have h1 := var_real (fun t => (f t).re) a.re
  have h2 := var_real (fun t => (f t).im) a.im
  simp only [nsq, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum, Complex.sub_re, Complex.sub_im, sum_add_distrib]
  linarith

/-- the squares of the differences along the path to `t`. -/
def pathS {n : ℕ} (v : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) : ℝ :=
  ∑ ν : Fin 3, ∑ k ∈ range (t ν), ‖v (pt y (lb t ν) + k • ev (5 * n) ν, ν)‖ ^ 2

theorem leg_le {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) (y : Si n) (t : Offs) (ν : Fin 3) :
    ‖run u (pt y (lb t ν)) ν (t ν) * h (pt y (lb t ν) + (t ν : ℕ) • ev (5 * n) ν) - h (pt y (lb t ν))‖ ^ 2 ≤
      4 * ∑ k ∈ range (t ν), ‖covD u h (pt y (lb t ν) + k • ev (5 * n) ν, ν)‖ ^ 2 := by
  rw [telescope]
  refine (norm_sum_sq _ _).trans ?_
  rw [card_range]
  have h2 : ((t ν : ℕ) : ℝ) ≤ 4 := by exact_mod_cast AvP.le4 (t ν)
  have h3 : ∑ k ∈ range (t ν), ‖run u (pt y (lb t ν)) ν k * covD u h (pt y (lb t ν) + k • ev (5 * n) ν, ν)‖ ^ 2 =
      ∑ k ∈ range (t ν), ‖covD u h (pt y (lb t ν) + k • ev (5 * n) ν, ν)‖ ^ 2 :=
    sum_congr rfl fun k _ => by rw [norm_mul, AvP.norm_run hu, one_mul]
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ => sq_nonneg _)

theorem path_le {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) (y : Si n) (t : Offs) :
    ‖trans u y t * h (pt y t) - h (corner y)‖ ^ 2 ≤ 12 * pathS (covD u h) y t := by
  have h2 := leg_le hu h y t 2
  have h1 := leg_le hu h y t 1
  have h0 := leg_le hu h y t 0
  rw [end2] at h2
  rw [end1] at h1
  rw [end0] at h0
  have hc : corner y = pt y (lb t 2) := by rw [lb2]; rfl
  rw [hc, trans_lb]
  set r2 := run u (pt y (lb t 2)) 2 (t 2)
  set r1 := run u (pt y (lb t 1)) 1 (t 1)
  set r0 := run u (pt y (lb t 0)) 0 (t 0)
  have n2 : ‖r2‖ = 1 := AvP.norm_run hu _ _ _
  have n1 : ‖r1‖ = 1 := AvP.norm_run hu _ _ _
  have e : r2 * r1 * r0 * h (pt y t) - h (pt y (lb t 2)) = r2 * r1 * (r0 * h (pt y t) - h (pt y (lb t 0))) + r2 * (r1 * h (pt y (lb t 0)) - h (pt y (lb t 1))) +
      (r2 * h (pt y (lb t 1)) - h (pt y (lb t 2))) := by ring
  rw [e]
  have h3 : ‖r2 * r1 * (r0 * h (pt y t) - h (pt y (lb t 0))) + r2 * (r1 * h (pt y (lb t 0)) - h (pt y (lb t 1))) +
      (r2 * h (pt y (lb t 1)) - h (pt y (lb t 2)))‖ ≤ ‖r0 * h (pt y t) - h (pt y (lb t 0))‖ + ‖r1 * h (pt y (lb t 0)) - h (pt y (lb t 1))‖ +
      ‖r2 * h (pt y (lb t 1)) - h (pt y (lb t 2))‖ := by
    refine (norm_add₃_le).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, n1, n2]; ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  unfold pathS
  rw [Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖r0 * h (pt y t) - h (pt y (lb t 0))‖ - ‖r1 * h (pt y (lb t 0)) - h (pt y (lb t 1))‖),
    sq_nonneg (‖r0 * h (pt y t) - h (pt y (lb t 0))‖ - ‖r2 * h (pt y (lb t 1)) - h (pt y (lb t 2))‖),
    sq_nonneg (‖r1 * h (pt y (lb t 0)) - h (pt y (lb t 1))‖ - ‖r2 * h (pt y (lb t 1)) - h (pt y (lb t 2))‖)]

/-- the bonds of a path are among the bonds of the block. -/
theorem pathS_le {n : ℕ} [NeZero n] (v : Bo (5 * n) → ℂ) {S : Finset (Si n)} {y : Si n} (hy : y ∈ S) (t : Offs) :
    pathS v y t ≤ ∑ ν : Fin 3, ∑ s : Offs, ind (bondsIn (up S)) (fun b => ‖v b‖ ^ 2) (pt y s, ν) := by
  unfold pathS
  refine sum_le_sum fun ν _ => ?_
  have ht := (t ν).isLt
  refine sum_le_sum_of_injOn (fun k : ℕ => Function.update (lb t ν) ν (Fin.ofNat 5 k)) ?_ (subset_univ _) ?_ fun _ _ _ => ind_nonneg _ (fun _ => sq_nonneg _) _
  · intro k hk k' hk' h
    have hk := mem_range.mp (mem_coe.mp hk)
    have hk' := mem_range.mp (mem_coe.mp hk')
    have h1 := congrArg Fin.val (congrFun h ν)
    simp only [Function.update_self, Fin.val_ofNat] at h1
    omega
  · intro k hk
    have hk := mem_range.mp hk
    have e1 : ∀ k, k ≤ (t ν : ℕ) → pt y (lb t ν) + k • ev (5 * n) ν = pt y (Function.update (lb t ν) ν (Fin.ofNat 5 k)) := fun k hk => by
      rw [AvP.pt_step y (lb t ν) ν k (by rw [lb_self]; simp; omega)]
      congr 2
      apply Fin.ext
      have h0 : (lb t ν ν : ℕ) = 0 := by rw [lb_self]; rfl
      show (lb t ν ν : ℕ) + k = k % 5
      omega
    rw [e1 k hk.le, ind_mem]
    refine mem_bondsIn.mpr ⟨pt_mem_up.mpr hy, ?_⟩
    have h2 := e1 (k + 1) (by omega)
    rw [succ_nsmul, ← add_assoc, e1 k hk.le] at h2
    simp only
    rw [h2]; exact pt_mem_up.mpr hy

theorem sum_block {n : ℕ} [NeZero n] (v : Bo (5 * n) → ℂ) (S : Finset (Si n)) :
    ∑ y ∈ S, ∑ ν : Fin 3, ∑ s : Offs, ind (bondsIn (up S)) (fun b => ‖v b‖ ^ 2) (pt y s, ν) ≤ ∑ b ∈ bondsIn (up S), ‖v b‖ ^ 2 := by
  have h0 := ind_nonneg (bondsIn (up S)) (G := fun b => ‖v b‖ ^ 2) fun _ => sq_nonneg _
  refine (sum_le_univ_sum_of_nonneg fun y => sum_nonneg fun ν _ => sum_nonneg fun s _ => h0 _).trans (le_of_eq ?_)
  rw [sum_comm, ← sum_ind (bondsIn (up S)), Fintype.sum_prod_type_right]
  exact sum_congr rfl fun ν _ => sum_yt fun x => ind (bondsIn (up S)) (fun b => ‖v b‖ ^ 2) (x, ν)

theorem sq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem sq5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

/-- the modulus defect in one step. -/
theorem defect_pt {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) {S : Finset (Si n)} {y : Si n} (hy : y ∈ S)
    (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Fp (Real.sqrt 5 * r) ‖w‖ ≤ Real.sqrt 5 / 125 * ∑ t, Fp r ‖h (pt y t)‖ + 2 * ‖w - avz u h y‖ +
      Real.sqrt 5 / r * 12 * ∑ ν : Fin 3, ∑ s : Offs, ind (bondsIn (up S)) (fun b => ‖covD u h b‖ ^ 2) (pt y s, ν) := by
  set f : Offs → ℂ := fun t => trans u y t * h (pt y t) with hf
  set a : ℂ := ((1 / 125 : ℝ) : ℂ) * ∑ t, f t with ha
  set Z := ∑ ν : Fin 3, ∑ s : Offs, ind (bondsIn (up S)) (fun b => ‖covD u h b‖ ^ 2) (pt y s, ν) with hZ
  have hs := sq5pos
  have e1 : avz u h y = ((Real.sqrt 5 : ℝ) : ℂ) * a := by unfold avz; rw [ha, hf]; push_cast; ring
  have e2 : ‖avz u h y‖ = Real.sqrt 5 * ‖a‖ := by rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h1 : Fp (Real.sqrt 5 * r) ‖w‖ ≤ Fp (Real.sqrt 5 * r) ‖avz u h y‖ + 2 * ‖w - avz u h y‖ := by
    refine Fp_lip (mul_pos hs hr) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_
    have := norm_sub_norm_le (avz u h y) w
    rw [norm_sub_rev] at this
    linarith
  rw [e2, Fp_scale hr hs] at h1
  have h2 : 1 / 125 * ∑ t, ‖f t - h (corner y)‖ ^ 2 ≤ 12 * Z := by
    have h3 : ∀ t, ‖f t - h (corner y)‖ ^ 2 ≤ 12 * Z := fun t => (path_le hu h y t).trans (mul_le_mul_of_nonneg_left (pathS_le _ hy t) (by norm_num))
    have h4 := sum_le_sum fun (t : Offs) (_ : t ∈ univ) => h3 t
    rw [sum_const, card_univ, card_offs, nsmul_eq_mul] at h4
    push_cast at h4; linarith
  have h5 := var_le f (h (corner y))
  have h6 : ∀ t, ‖f t‖ = ‖h (pt y t)‖ := fun t => by rw [hf]; simp only; rw [norm_mul, AvP.norm_trans hu, one_mul]
  simp only [h6] at h5
  have h7 : Fp r ‖a‖ ≤ 1 / 125 * ∑ t, Fp r ‖h (pt y t)‖ + 12 * Z / r := by
    have h8 : 1 / 125 * ∑ t, (r ^ 2 - ‖h (pt y t)‖ ^ 2) ≤ 1 / 125 * ∑ t, max (r ^ 2 - ‖h (pt y t)‖ ^ 2) 0 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => le_max_left _ _) (by norm_num)
    have h9 : 0 ≤ 1 / 125 * ∑ t, max (r ^ 2 - ‖h (pt y t)‖ ^ 2) 0 := mul_nonneg (by norm_num) (sum_nonneg fun t _ => le_max_right _ _)
    have h10 : 0 ≤ 1 / 125 * ∑ t, ‖f t - h (corner y)‖ ^ 2 := mul_nonneg (by norm_num) (sum_nonneg fun t _ => sq_nonneg _)
    rw [sum_sub_distrib, sum_const, card_univ, card_offs, nsmul_eq_mul] at h8
    push_cast at h8
    unfold Fp
    rw [← sum_div, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right (max_le ?_ (by linarith)) hr.le
    linarith
  have h11 := mul_le_mul_of_nonneg_left h7 hs.le
  have h12 : Real.sqrt 5 * (1 / 125 * ∑ t, Fp r ‖h (pt y t)‖ + 12 * Z / r) = Real.sqrt 5 / 125 * ∑ t, Fp r ‖h (pt y t)‖ + Real.sqrt 5 / r * 12 * Z := by
    field_simp
  linarith

/-- the modulus defect in one step, summed. -/
theorem defect_step {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) (S : Finset (Si n)) (w : Si n → ℂ) {r : ℝ} (hr : 0 < r) :
    ∑ y ∈ S, Fp (Real.sqrt 5 * r) ‖w y‖ ≤ Real.sqrt 5 / 125 * ∑ x ∈ up S, Fp r ‖h x‖ + 2 * ∑ y ∈ S, ‖w y - avz u h y‖ +
      Real.sqrt 5 / r * 12 * ∑ b ∈ bondsIn (up S), ‖covD u h b‖ ^ 2 := by
  refine (sum_le_sum fun y hy => defect_pt hu h hy (w y) hr).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_up S fun x => Fp r ‖h x‖]
  have := sq5pos
  have h1 := mul_le_mul_of_nonneg_left (sum_block (covD u h) S) (by positivity : 0 ≤ Real.sqrt 5 / r * 12)
  linarith

/-- the modulus in one step, summed. -/
theorem mod_step {n : ℕ} [NeZero n] {u : Bo (5 * n) → ℂ} (hu : ∀ b, ‖u b‖ = 1) (h : Si (5 * n) → ℂ) (S : Finset (Si n)) (w : Si n → ℂ) :
    ∑ y ∈ S, ‖w y‖ ≤ Real.sqrt 5 / 125 * ∑ x ∈ up S, ‖h x‖ + ∑ y ∈ S, ‖w y - avz u h y‖ := by
  rw [sum_up S fun x => ‖h x‖, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h1 : ‖avz u h y‖ ≤ Real.sqrt 5 / 125 * ∑ t, ‖h (pt y t)‖ := by
    unfold avz
    have := sq5pos
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun t _ => ?_))) (by positivity)
    rw [norm_mul, AvP.norm_trans hu, one_mul]
  have h2 := norm_add_le (avz u h y) (w y - avz u h y)
  rw [add_sub_cancel] at h2
  linarith

end

end EnP

end PaperLean

namespace PaperLean

namespace EnP

noncomputable section

section Tower

variable {n m : ℕ} [NeZero n] {c : Tow n m} {e ρ : ℝ} {th ph : ℕ → ℝ} {X : Finset (Si n)}

/-! ## subsets of the top lattice -/

/-- the top site over a site. -/
def tp {n : ℕ} : ∀ i, Si (side n i) → Si n
  | 0 => fun x => x
  | i + 1 => fun x => tp i (bl (n := side n i) x)

theorem mem_under {n : ℕ} [NeZero n] (X : Finset (Si n)) : ∀ i (x : Si (side n i)), x ∈ under X i ↔ tp i x ∈ X
  | 0, _ => Iff.rfl
  | i + 1, x => by
    rw [under_succ]
    exact mem_up.trans (mem_under X i _)

theorem under_mono {Y : Finset (Si n)} (h : Y ⊆ X) (i : ℕ) : under Y i ⊆ under X i := fun x hx => (mem_under X i x).mpr (h ((mem_under Y i x).mp hx))

theorem bondsIn_mono {k : ℕ} [NeZero k] {A B : Finset (Si k)} (h : A ⊆ B) : bondsIn A ⊆ bondsIn B := fun _ hb =>
  mem_bondsIn.mpr ⟨h (mem_bondsIn.mp hb).1, h (mem_bondsIn.mp hb).2⟩

theorem plaqsIn_mono {k : ℕ} [NeZero k] {A B : Finset (Si k)} (h : A ⊆ B) : plaqsIn A ⊆ plaqsIn B := fun p hp => by
  have := mem_plaqsIn.mp hp
  exact mem_plaqsIn.mpr ⟨h this.1, h this.2.1, h this.2.2.1, h this.2.2.2⟩

theorem OK_mono (H : c.OK e ρ th ph X) {Y : Finset (Si n)} (h : Y ⊆ X) : c.OK e ρ th ph Y where
  e_pos := H.e_pos
  rho_pos := H.rho_pos
  unit := H.unit
  avg := H.avg
  th_nonneg := H.th_nonneg
  ph_nonneg := H.ph_nonneg
  small i h1 h2 p hp := H.small i h1 h2 p (plaqsIn_mono (under_mono h i) hp)
  th_sum := H.th_sum
  curv h1 p hp := H.curv h1 p (plaqsIn_mono (under_mono h m) hp)
  field i h1 h2 x hx := H.field i h1 h2 x (under_mono h i hx)
  ph_sum := H.ph_sum

omit [NeZero n] in
theorem sum_pieces {ι : Type} {f : ι → ℝ} (hf : ∀ a, 0 ≤ f a) (S : Finset (Si n)) (A : Finset ι) (B : Si n → Finset ι) (t : ι → Si n)
    (hB : ∀ x ∈ S, B x ⊆ A) (ht : ∀ x ∈ S, ∀ a ∈ B x, t a = x) : ∑ x ∈ S, ∑ a ∈ B x, f a ≤ ∑ a ∈ A, f a := by
  classical
  rw [← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hB) fun a _ _ => hf a
  · intro x hx y hy hxy
    refine disjoint_left.mpr fun a ha hb => hxy ?_
    rw [← ht x hx a ha, ht y hy a hb]

/-- the energies of the towers over different sites add up to at most the energy of the set. -/
theorem En_sum (c : Tow n m) (e ρ : ℝ) {S X : Finset (Si n)} (h : S ⊆ X) : ∑ x ∈ S, c.En e ρ {x} ≤ c.En e ρ X := by
  have hs : ∀ x ∈ S, ({x} : Finset (Si n)) ⊆ X := fun x hx => singleton_subset_iff.mpr (h hx)
  have ht : ∀ i, ∀ x ∈ S, ∀ a ∈ under ({x} : Finset (Si n)) i, tp i a = x := fun i x _ a ha => mem_singleton.mp ((mem_under _ i a).mp ha)
  have h1 : ∑ x ∈ S, c.Kin {x} ≤ c.Kin X := by
    unfold Tow.Kin
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pieces (fun _ => sq_nonneg _) S _ (fun x => bondsIn (under {x} m)) (fun b => tp m b.1)
      (fun x hx => bondsIn_mono (under_mono (hs x hx) m)) fun x hx _ hb => ht m x hx _ (mem_bondsIn.mp hb).1) (by norm_num)
  have h2 : ∑ x ∈ S, c.Pot e ρ {x} ≤ c.Pot e ρ X := by
    unfold Tow.Pot
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pieces (fun _ => sq_nonneg _) S _ (fun x => under {x} m) (tp m)
      (fun x hx => under_mono (hs x hx) m) fun x hx _ hb => ht m x hx _ hb) (by positivity)
  have h3 : ∑ x ∈ S, c.Cur {x} ≤ c.Cur X := by
    unfold Tow.Cur
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pieces (fun _ => sq_nonneg _) S _ (fun x => plaqsIn (under {x} m)) (fun b => tp m b.1)
      (fun x hx => plaqsIn_mono (under_mono (hs x hx) m)) fun x hx _ hb => ht m x hx _ (mem_plaqsIn.mp hb).1) (by norm_num)
  have h4 : ∑ x ∈ S, c.Ker {x} ≤ c.Ker X := by
    unfold Tow.Ker
    rw [sum_comm]
    exact sum_le_sum fun i _ => sum_pieces (fun _ => sq_nonneg _) S _ (fun x => under {x} i) (tp i)
      (fun x hx => under_mono (hs x hx) i) fun x hx _ hb => ht i x hx _ hb
  unfold Tow.En
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  linarith

theorem En_nonneg (c : Tow n m) (e ρ : ℝ) (X : Finset (Si n)) : 0 ≤ c.En e ρ X :=
  add_nonneg (add_nonneg (add_nonneg (Kin_nonneg c X) (Pot_nonneg c e ρ X)) (Cur_nonneg c X)) (Ker_nonneg c X)

/-! ## the modulus along the tower over one site -/

theorem card_up {n : ℕ} [NeZero n] (S : Finset (Si n)) : ((up S).card : ℝ) = 125 * S.card := by
  have h := sum_up S fun _ => 1
  simp only [sum_const, card_univ, card_offs, nsmul_eq_mul, mul_one] at h
  rw [h]; push_cast; ring

theorem card_under (x : Si n) : ∀ i, ((under ({x} : Finset (Si n)) i).card : ℝ) = 125 ^ i
  | 0 => by
    show ((({x} : Finset (Si n)).card : ℕ) : ℝ) = 125 ^ 0
    simp
  | i + 1 => by
    have h := card_up (n := side n i) (under {x} i)
    rw [← under_succ] at h
    exact h.trans (by rw [card_under x i, pow_succ]; ring)

/-- the weighted sum of the residuals. -/
def Gs (c : Tow n m) (x : Si n) (i : ℕ) : ℝ := ∑ j ∈ range i, (1 / 5 : ℝ) ^ j * Real.sqrt (∑ y ∈ under {x} j, ‖c.g j y‖ ^ 2)

theorem q_mul (j : ℕ) : (Real.sqrt 5 / 125) ^ j * (5 * Real.sqrt 5) ^ j = (1 / 5 : ℝ) ^ j := by
  rw [← mul_pow]; congr 1
  have := sq5; nlinarith

theorem res_le (c : Tow n m) (x : Si n) (j : ℕ) :
    (Real.sqrt 5 / 125) ^ j * ∑ y ∈ under {x} j, ‖c.g j y‖ ≤ (1 / 5 : ℝ) ^ j * Real.sqrt (∑ y ∈ under {x} j, ‖c.g j y‖ ^ 2) := by
  have h5 := sq5pos
  have h1 : ∑ y ∈ under {x} j, ‖c.g j y‖ ≤ (5 * Real.sqrt 5) ^ j * Real.sqrt (∑ y ∈ under {x} j, ‖c.g j y‖ ^ 2) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    rw [card_under, ← pow_mul, mul_comm j 2, pow_mul, mul_pow, sq5]; norm_num
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, q_mul]

theorem geom25 (m : ℕ) : ∑ j ∈ range m, (1 / 25 : ℝ) ^ j ≤ 25 / 24 := by
  have h : ∑ j ∈ range m, (1 / 25 : ℝ) ^ j = 25 / 24 * (1 - (1 / 25) ^ m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 25) ^ m := by positivity
  linarith

theorem Gs_sq (c : Tow n m) (x : Si n) : Gs c x m ^ 2 ≤ 25 / 24 * c.Ker {x} := by
  unfold Gs Tow.Ker
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h1 : ∑ j ∈ range m, ((1 / 5 : ℝ) ^ j) ^ 2 = ∑ j ∈ range m, (1 / 25 : ℝ) ^ j := sum_congr rfl fun j _ => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : ∑ j ∈ range m, Real.sqrt (∑ y ∈ under {x} j, ‖c.g j y‖ ^ 2) ^ 2 = ∑ j ∈ range m, ∑ y ∈ under {x} j, ‖c.g j y‖ ^ 2 :=
    sum_congr rfl fun j _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (geom25 m) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- **S4**: the modulus at the top. -/
theorem mod_ind (H : c.OK e ρ th ph X) (x : Si n) : ∀ i, i ≤ m → ‖c.z 0 x‖ ≤ (Real.sqrt 5 / 125) ^ i * ∑ y ∈ under {x} i, ‖c.z i y‖ + Gs c x i
  | 0, _ => by
    have h : ∑ y ∈ under {x} 0, ‖c.z 0 y‖ = ‖c.z 0 x‖ := sum_singleton (fun y : Si n => ‖c.z 0 y‖) x
    rw [h]; simp [Gs]
  | i + 1, hi => by
    have h1 := mod_ind H x i (by omega)
    have h2 : ∑ y ∈ under {x} i, ‖c.z i y‖ ≤ Real.sqrt 5 / 125 * ∑ y ∈ under {x} (i + 1), ‖c.z (i + 1) y‖ + ∑ y ∈ under {x} i, ‖c.g i y‖ := by
      have h := mod_step (n := side n i) (unit_all H (i + 1) hi) (c.z (i + 1)) (under {x} i) (c.z i)
      rw [← under_succ] at h
      exact h
    have h5 := sq5pos
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (Real.sqrt 5 / 125) ^ i)
    have h4 := res_le c x i
    have h6 : Gs c x (i + 1) = Gs c x i + (1 / 5 : ℝ) ^ i * Real.sqrt (∑ y ∈ under {x} i, ‖c.g i y‖ ^ 2) := by unfold Gs; rw [sum_range_succ]
    rw [h6, pow_succ (Real.sqrt 5 / 125) i, mul_assoc]
    rw [mul_add] at h3
    linarith

/-- the defect at the top. -/
theorem defect_ind (H : c.OK e ρ th ph X) {x : Si n} (hx : x ∈ X) : ∀ i, i ≤ m → Fp ρ ‖c.z 0 x‖ ≤
    (Real.sqrt 5 / 125) ^ i * ∑ y ∈ under {x} i, Fp (ρ / Real.sqrt 5 ^ i) ‖c.z i y‖ + 2 * Gs c x i + 1020 / ρ * c.En e ρ {x} * ∑ j ∈ range i, (1 / 25 : ℝ) ^ j
  | 0, _ => by
    have h : ∑ y ∈ under {x} 0, Fp (ρ / Real.sqrt 5 ^ 0) ‖c.z 0 y‖ = Fp ρ ‖c.z 0 x‖ :=
      (sum_singleton (fun y : Si n => Fp (ρ / Real.sqrt 5 ^ 0) ‖c.z 0 y‖) x).trans (by rw [pow_zero, div_one])
    rw [h]; simp [Gs]
  | i + 1, hi => by
    have h1 := defect_ind H hx i (by omega)
    have h5 := sq5pos
    have hρ := H.rho_pos
    have hr : 0 < ρ / Real.sqrt 5 ^ (i + 1) := div_pos hρ (s5pos _)
    have hu := unit_all H (i + 1) hi
    have e1 : Real.sqrt 5 * (ρ / Real.sqrt 5 ^ (i + 1)) = ρ / Real.sqrt 5 ^ i := by rw [pow_succ]; field_simp
    have h2 : ∑ y ∈ under {x} i, Fp (ρ / Real.sqrt 5 ^ i) ‖c.z i y‖ ≤ Real.sqrt 5 / 125 * ∑ y ∈ under {x} (i + 1), Fp (ρ / Real.sqrt 5 ^ (i + 1)) ‖c.z (i + 1) y‖ +
        2 * ∑ y ∈ under {x} i, ‖c.g i y‖ + Real.sqrt 5 / (ρ / Real.sqrt 5 ^ (i + 1)) * 12 * ∑ b ∈ bondsIn (under {x} (i + 1)), ‖covD (c.u (i + 1)) (c.z (i + 1)) b‖ ^ 2 := by
      have h := defect_step (n := side n i) hu (c.z (i + 1)) (under {x} i) (c.z i) hr
      rw [← under_succ, e1] at h
      exact h
    have Hx := OK_mono H (singleton_subset_iff.mpr hx)
    have h7 := grad_all Hx (i + 1) hi
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (Real.sqrt 5 / 125) ^ i)
    have h4 := res_le c x i
    have h6 : Gs c x (i + 1) = Gs c x i + (1 / 5 : ℝ) ^ i * Real.sqrt (∑ y ∈ under {x} i, ‖c.g i y‖ ^ 2) := by unfold Gs; rw [sum_range_succ]
    have h8 : (Real.sqrt 5 / 125) ^ i * (Real.sqrt 5 / (ρ / Real.sqrt 5 ^ (i + 1)) * 12 * (17 * c.En e ρ {x})) = 1020 / ρ * c.En e ρ {x} * (1 / 25 : ℝ) ^ i := by
      have e2 : (Real.sqrt 5 / 125) ^ i * Real.sqrt 5 ^ i = (1 / 25 : ℝ) ^ i := by
        rw [← mul_pow]; congr 1; have := sq5; nlinarith
      rw [← e2, pow_succ (Real.sqrt 5) i]
      field_simp
      rw [sq5]; ring
    have h9 : (Real.sqrt 5 / 125) ^ i * (Real.sqrt 5 / (ρ / Real.sqrt 5 ^ (i + 1)) * 12 * ∑ b ∈ bondsIn (under {x} (i + 1)), ‖covD (c.u (i + 1)) (c.z (i + 1)) b‖ ^ 2) ≤
        1020 / ρ * c.En e ρ {x} * (1 / 25 : ℝ) ^ i := by
      rw [← h8]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 ?_) (by positivity)
      have := s5pos (i + 1)
      positivity
    rw [h6, pow_succ (Real.sqrt 5 / 125) i, mul_assoc, sum_range_succ, mul_add (1020 / ρ * c.En e ρ {x})]
    rw [mul_add, mul_add] at h3
    linarith

/-- the mean of the squares at the finest level. -/
theorem q_sq (m : ℕ) : ((Real.sqrt 5 / 125) ^ m) ^ 2 * 125 ^ m = (1 / 25 : ℝ) ^ m := by
  rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow, div_pow, sq5]; norm_num

/-- **Lemma X+.** -/
theorem lemma_Xp (H : c.OK e ρ th ph X) (x : Si n) (hs : ρ < ‖c.z 0 x‖) :
    0.23 * (‖c.z 0 x‖ - ρ) ^ 2 ≤ c.En e ρ {x} ∨ e ^ 2 / 8 * (ρ * (‖c.z 0 x‖ - ρ) + (‖c.z 0 x‖ - ρ) ^ 2 / 4) ^ 2 ≤ c.En e ρ {x} := by
  have he := H.e_pos
  have hρ := H.rho_pos
  set s := ‖c.z 0 x‖ - ρ with hsd
  have hs0 : 0 < s := sub_pos.mpr hs
  have h1 := mod_ind H x m le_rfl
  have h2 := Gs_sq c x
  have k1 := Kin_nonneg c {x}
  have k2 := Cur_nonneg c {x}
  have k3 := Ker_nonneg c {x}
  have k4 := Pot_nonneg c e ρ {x}
  by_cases hG : s / 2 ≤ Gs c x m
  · left
    have h3 : (s / 2) ^ 2 ≤ Gs c x m ^ 2 := pow_le_pow_left₀ (by positivity) hG 2
    unfold Tow.En
    nlinarith
  · right
    have hG := not_le.mp hG
    set A := ∑ y ∈ under {x} m, ‖c.z m y‖ with hA
    set Q := (Real.sqrt 5 / 125) ^ m with hQ
    have h3 : ρ + s / 2 ≤ Q * A := by linarith
    have h4 : A ^ 2 ≤ 125 ^ m * ∑ y ∈ under {x} m, ‖c.z m y‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := under {x} m) (f := fun y => ‖c.z m y‖)
      rwa [card_under] at this
    have h5 : (ρ + s / 2) ^ 2 ≤ (1 / 25 : ℝ) ^ m * ∑ y ∈ under {x} m, ‖c.z m y‖ ^ 2 := by
      calc (ρ + s / 2) ^ 2 ≤ (Q * A) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = Q ^ 2 * A ^ 2 := by ring
        _ ≤ Q ^ 2 * (125 ^ m * ∑ y ∈ under {x} m, ‖c.z m y‖ ^ 2) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = _ := by rw [← mul_assoc, q_sq]
    have h6 : ∑ y ∈ under {x} m, (‖c.z m y‖ ^ 2 - ρ ^ 2 / 5 ^ m) = ∑ y ∈ under {x} m, ‖c.z m y‖ ^ 2 - 25 ^ m * ρ ^ 2 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_under, show (125 : ℝ) ^ m = 25 ^ m * 5 ^ m by rw [← mul_pow]; norm_num]
      field_simp
    have h7 := sq_sum_le_card_mul_sum_sq (s := under {x} m) (f := fun y => ‖c.z m y‖ ^ 2 - ρ ^ 2 / 5 ^ m)
    rw [card_under, h6] at h7
    have h8 : (25 : ℝ) ^ m * (ρ * s + s ^ 2 / 4) ≤ ∑ y ∈ under {x} m, ‖c.z m y‖ ^ 2 - 25 ^ m * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 25 ^ m)
      rw [← mul_assoc, ← mul_pow] at this
      norm_num at this
      nlinarith
    have h9 := (pow_le_pow_left₀ (by positivity) h8 2).trans h7
    have h10 : e ^ 2 / 8 * (ρ * s + s ^ 2 / 4) ^ 2 ≤ c.Pot e ρ {x} := by
      unfold Tow.Pot
      have e1 : (125 : ℝ) ^ m = 5 ^ m * 25 ^ m := by rw [← mul_pow]; norm_num
      have e2 : ((25 : ℝ) ^ m * (ρ * s + s ^ 2 / 4)) ^ 2 = 5 ^ m * 25 ^ m * (5 ^ m * (ρ * s + s ^ 2 / 4) ^ 2) := by
        have : (25 : ℝ) ^ m = 5 ^ m * 5 ^ m := by rw [← mul_pow]; norm_num
        rw [this]; ring
      rw [e1, e2] at h9
      have h11 := le_of_mul_le_mul_left h9 (by positivity)
      have h12 := mul_le_mul_of_nonneg_left h11 (by positivity : (0 : ℝ) ≤ e ^ 2 / 5 ^ m / 8)
      refine le_trans (le_of_eq ?_) h12
      field_simp
    unfold Tow.En
    linarith

/-- **Lemma X-.** -/
theorem lemma_Xm (H : c.OK e ρ th ph X) {x : Si n} (hx : x ∈ X) :
    e * ρ * Fp ρ ‖c.z 0 x‖ ≤ Real.sqrt (8 * c.Pot e ρ {x}) + 2.06 * (e * ρ) * Real.sqrt (c.Ker {x}) + 1070 * e * c.En e ρ {x} := by
  have he := H.e_pos
  have hρ := H.rho_pos
  have h1 := defect_ind H hx m le_rfl
  have hE := En_nonneg c e ρ {x}
  have h2 : Gs c x m ≤ 1.03 * Real.sqrt (c.Ker {x}) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (Ker_nonneg c {x})]
    have := Gs_sq c x
    have := Ker_nonneg c {x}
    linarith
  set r := ρ / Real.sqrt 5 ^ m with hr
  have hr0 : 0 < r := div_pos hρ (s5pos m)
  have hr2 : r ^ 2 = ρ ^ 2 / 5 ^ m := by rw [hr, div_pow, s5]
  have h3 : e * ρ * ((Real.sqrt 5 / 125) ^ m * ∑ y ∈ under {x} m, Fp r ‖c.z m y‖) ≤ Real.sqrt (8 * c.Pot e ρ {x}) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h4 := sq_sum_le_card_mul_sum_sq (s := under {x} m) (f := fun y => Fp r ‖c.z m y‖)
    rw [card_under] at h4
    have h5 : ∀ y ∈ under {x} m, Fp r ‖c.z m y‖ ^ 2 ≤ 1 / r ^ 2 * (‖c.z m y‖ ^ 2 - ρ ^ 2 / 5 ^ m) ^ 2 := fun y _ => by
      unfold Fp
      rw [div_pow, ← hr2, div_eq_mul_one_div, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : max (r ^ 2 - ‖c.z m y‖ ^ 2) 0 ≤ |r ^ 2 - ‖c.z m y‖ ^ 2| := max_le (le_abs_self _) (abs_nonneg _)
      have := pow_le_pow_left₀ (le_max_right _ _) this 2
      rw [sq_abs] at this
      refine this.trans (le_of_eq (by ring))
    have h6 := h4.trans (mul_le_mul_of_nonneg_left (sum_le_sum h5) (by positivity))
    rw [← mul_sum] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (e * ρ) ^ 2 * ((Real.sqrt 5 / 125) ^ m) ^ 2)
    rw [mul_pow, mul_pow]
    rw [mul_pow] at h7
    refine le_trans (le_of_eq (by ring)) (h7.trans (le_of_eq ?_))
    have e1 := q_sq m
    unfold Tow.Pot
    rw [hr2]
    set Z := ∑ y ∈ under {x} m, (‖c.z m y‖ ^ 2 - ρ ^ 2 / 5 ^ m) ^ 2
    have e3 : (1 / 25 : ℝ) ^ m * 5 ^ m * 5 ^ m = 1 := by rw [← mul_pow, ← mul_pow]; norm_num
    calc e ^ 2 * ρ ^ 2 * ((Real.sqrt 5 / 125) ^ m) ^ 2 * (125 ^ m * (1 / (ρ ^ 2 / 5 ^ m) * Z))
        = e ^ 2 * ρ ^ 2 * (((Real.sqrt 5 / 125) ^ m) ^ 2 * 125 ^ m) * (1 / (ρ ^ 2 / 5 ^ m) * Z) := by ring
      _ = e ^ 2 * ((1 / 25 : ℝ) ^ m * 5 ^ m * 5 ^ m) / 5 ^ m * Z := by rw [e1]; field_simp
      _ = 8 * (e ^ 2 / 5 ^ m / 8 * Z) := by rw [e3]; ring
  have h8 := mul_le_mul_of_nonneg_left (geom25 m) (by positivity : 0 ≤ 1020 / ρ * c.En e ρ {x})
  have h9 : Fp ρ ‖c.z 0 x‖ ≤ (Real.sqrt 5 / 125) ^ m * ∑ y ∈ under {x} m, Fp r ‖c.z m y‖ + 2.06 * Real.sqrt (c.Ker {x}) + 1020 / ρ * c.En e ρ {x} * (25 / 24) := by
    linarith
  have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ e * ρ)
  have h11 : e * ρ * (1020 / ρ * c.En e ρ {x} * (25 / 24)) = 1062.5 * (e * c.En e ρ {x}) := by field_simp; norm_num; ring
  have h12 := mul_nonneg he.le hE
  rw [mul_add, mul_add, h11] at h10
  linarith

end Tower

end

end EnP

end PaperLean

namespace PaperLean

namespace EnP

noncomputable section

section Tower

variable {n m : ℕ} [NeZero n] {c : Tow n m} {e ρ : ℝ} {th ph : ℕ → ℝ} {X : Finset (Si n)}

theorem En_parts (c : Tow n m) (e ρ : ℝ) (X : Finset (Si n)) : c.Pot e ρ X + c.Ker X ≤ c.En e ρ X ∧ c.Cur X ≤ c.En e ρ X := by
  have k1 := Kin_nonneg c X
  have k2 := Cur_nonneg c X
  have k3 := Ker_nonneg c X
  have k4 := Pot_nonneg c e ρ X
  unfold Tow.En
  constructor <;> linarith

/-- the two square roots of Lemma X-. -/
theorem two_roots (c : Tow n m) (e ρ : ℝ) (X : Finset (Si n)) (a : ℝ) :
    (Real.sqrt (8 * c.Pot e ρ X) + a * Real.sqrt (c.Ker X)) ^ 2 ≤ (8 + a ^ 2) * c.En e ρ X := by
  have k3 := Ker_nonneg c X
  have k4 := Pot_nonneg c e ρ X
  have h := (En_parts c e ρ X).1
  have h2 : (8 + a ^ 2) * (c.Pot e ρ X + c.Ker X) ≤ (8 + a ^ 2) * c.En e ρ X := mul_le_mul_of_nonneg_left h (by positivity)
  refine le_trans ?_ h2
  set p := Real.sqrt (8 * c.Pot e ρ X) with hp
  set k := Real.sqrt (c.Ker X) with hk
  have p2 : p ^ 2 = 8 * c.Pot e ρ X := Real.sq_sqrt (by positivity)
  have k2 : k ^ 2 = c.Ker X := Real.sq_sqrt k3
  have e1 : c.Pot e ρ X = p ^ 2 / 8 := by rw [p2]; ring
  rw [e1, ← k2]
  nlinarith [sq_nonneg (a * p - 8 * k)]

/-- the energy of the tower over a site at which the condition of the modulus fails. -/
theorem site_E1 (H : c.OK e ρ th ph X) {x : Si n} (hx : x ∈ X) {t : ℝ} (ht : 15 ≤ t) (hte : t ≤ 1 / (10 ^ 4 * e)) (h1 : e * ρ ≤ 1)
    (hc : if Real.sqrt e ≤ e * ρ then 9 / 10 * t ≤ e * ρ * |‖c.z 0 x‖ - ρ| else 9 / 10 * t ≤ Real.sqrt e * ‖c.z 0 x‖) :
    45 / 1000 * t ^ 2 ≤ c.En e ρ {x} := by
  have he := H.e_pos
  have hρ := H.rho_pos
  have hE := En_nonneg c e ρ {x}
  have hξ : 0 < e * ρ := mul_pos he hρ
  have hte' : 10 ^ 4 * (e * t) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hte; linarith
  split_ifs at hc with hs
  · by_cases hr : ρ < ‖c.z 0 x‖
    · have h2 := lemma_Xp H x hr
      set s := ‖c.z 0 x‖ - ρ with hsd
      have hs0 : 0 < s := sub_pos.mpr hr
      rw [abs_of_pos hs0] at hc
      rcases h2 with h2 | h2
      · have h3 : 9 / 10 * t ≤ s := by nlinarith
        have h4 := pow_le_pow_left₀ (by positivity) h3 2
        nlinarith
      · have h4 := pow_le_pow_left₀ (by positivity) hc 2
        have h5 : (ρ * s) ^ 2 ≤ (ρ * s + s ^ 2 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg s]) 2
        have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ e ^ 2 / 8)
        have h7 : e ^ 2 / 8 * (ρ * s) ^ 2 = (e * ρ * s) ^ 2 / 8 := by ring
        nlinarith
    · have hr := not_lt.mp hr
      rw [abs_of_nonpos (by linarith)] at hc
      have h2 := lemma_Xm H hx
      have h3 := mul_le_mul_of_nonneg_left (Fp_ge hρ (norm_nonneg (c.z 0 x))) hξ.le
      have h4 : 2.06 * (e * ρ) * Real.sqrt (c.Ker {x}) ≤ 2.06 * Real.sqrt (c.Ker {x}) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      by_cases h5 : 1 / 10 * t ≤ 1070 * e * c.En e ρ {x}
      · -- `10⁴ t² ≤ 10700 E`
        have h6 : e * (10 ^ 4 * t ^ 2) ≤ e * (10700 * c.En e ρ {x}) := by nlinarith
        have h7 := le_of_mul_le_mul_left h6 he
        nlinarith
      · have h5 := not_le.mp h5
        have h6 : 8 / 10 * t ≤ Real.sqrt (8 * c.Pot e ρ {x}) + 2.06 * Real.sqrt (c.Ker {x}) := by linarith
        have h7 := (pow_le_pow_left₀ (by positivity) h6 2).trans (two_roots c e ρ {x} _)
        nlinarith
  · have hs := not_le.mp hs
    set w := Real.sqrt e with hw
    have hw0 : 0 < w := Real.sqrt_pos.mpr he
    have hw2 : w ^ 2 = e := Real.sq_sqrt he.le
    have h2 : w * ρ < 1 := by
      by_contra h3
      have h3 := not_lt.mp h3
      have := mul_le_mul_of_nonneg_left h3 hw0.le
      rw [← hw2] at hs
      linarith
    set s := ‖c.z 0 x‖ - ρ with hsd
    have h3 : 8 / 10 * t ≤ w * s := by rw [hsd, mul_sub]; linarith
    have hs0 : 0 < s := by
      by_contra h
      nlinarith [mul_nonneg hw0.le (sub_nonneg.mpr (not_lt.mp h))]
    have h4 : 64 / 100 * t ^ 2 ≤ e * s ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h3 2
      rw [mul_pow, mul_pow, hw2] at this
      linarith
    have he1 : e ≤ 1 := by nlinarith
    rcases lemma_Xp H x (sub_pos.mp hs0) with h5 | h5
    · have : e * s ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      linarith [sq_nonneg t]
    · have h6 : (s ^ 2 / 4) ^ 2 ≤ (ρ * s + s ^ 2 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith [mul_pos hρ hs0]) 2
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ e ^ 2 / 8)
      have h8 : e ^ 2 / 8 * (s ^ 2 / 4) ^ 2 = (e * s ^ 2) ^ 2 / 128 := by ring
      have h9 := pow_le_pow_left₀ (by positivity) h4 2
      have h10 : 225 * t ^ 2 ≤ (t ^ 2) ^ 2 := by
        have : 225 ≤ t ^ 2 := by nlinarith
        rw [sq (t ^ 2)]; exact mul_le_mul_of_nonneg_right this (sq_nonneg t)
      nlinarith

/-- the energy of the tower over a site from below in the label of the site. -/
theorem site_F (H : c.OK e ρ th ph X) {x : Si n} (hx : x ∈ X) (h1 : e * ρ ≤ 1 / 20) :
    (e * ρ) ^ 2 * (‖c.z 0 x‖ - ρ) ^ 2 ≤ 22 * c.En e ρ {x} := by
  have he := H.e_pos
  have hρ := H.rho_pos
  have hE := En_nonneg c e ρ {x}
  have hξ : 0 < e * ρ := mul_pos he hρ
  have hξ2 : (e * ρ) ^ 2 ≤ 1 / 400 := by nlinarith
  by_cases hr : ρ < ‖c.z 0 x‖
  · have h2 := lemma_Xp H x hr
    set s := ‖c.z 0 x‖ - ρ with hsd
    have hs0 : 0 < s := sub_pos.mpr hr
    rcases h2 with h2 | h2
    · nlinarith [sq_nonneg s]
    · have h5 : (ρ * s) ^ 2 ≤ (ρ * s + s ^ 2 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg s]) 2
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ e ^ 2 / 8)
      have h7 : e ^ 2 / 8 * (ρ * s) ^ 2 = (e * ρ) ^ 2 * s ^ 2 / 8 := by ring
      linarith
  · have hr := not_lt.mp hr
    have h2 := lemma_Xm H hx
    have h3 := mul_le_mul_of_nonneg_left (Fp_ge hρ (norm_nonneg (c.z 0 x))) hξ.le
    have h4 : 2.06 * (e * ρ) * Real.sqrt (c.Ker {x}) ≤ 0.2 * Real.sqrt (c.Ker {x}) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    set E := c.En e ρ {x} with hEd
    set q := Real.sqrt E with hq
    have q0 : 0 ≤ q := Real.sqrt_nonneg _
    have q2 : q ^ 2 = E := Real.sq_sqrt hE
    have h7 : Real.sqrt (8 * c.Pot e ρ {x}) + 0.2 * Real.sqrt (c.Ker {x}) ≤ 3 * q := by
      refine abs_le_of_sq_le_sq' ((two_roots c e ρ {x} _).trans ?_) (by positivity) |>.2
      rw [mul_pow, q2]; linarith
    set s := ρ - ‖c.z 0 x‖ with hsd
    have hs0 : 0 ≤ s := by linarith
    have e1 : (‖c.z 0 x‖ - ρ) ^ 2 = s ^ 2 := by rw [hsd]; ring
    rw [e1, ← mul_pow, ← q2]
    have h8 : e * ρ * s ≤ 3 * q + 1070 * e * q ^ 2 := by rw [q2]; linarith
    by_cases h9 : 1070 * e * q ≤ 1
    · have h10 : e * ρ * s ≤ 4 * q := by nlinarith
      have := pow_le_pow_left₀ (by positivity) h10 2
      nlinarith
    · have h9 := not_le.mp h9
      have h10 : s ≤ ρ := by have := norm_nonneg (c.z 0 x); linarith
      -- `(ξ s)² ≤ ξ² ρ² = ξ⁴ / e²`
      have h11 : e * (e * ρ * s) ≤ 1 / 400 := by
        have : e * (e * ρ * s) ≤ e * (e * ρ * ρ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10 hξ.le) he.le
        nlinarith
      have h12 : e * (e * ρ * s) ≤ e * (4 * q) := by nlinarith
      have h13 := le_of_mul_le_mul_left h12 he
      have := pow_le_pow_left₀ (by positivity) h13 2
      nlinarith

/-- the covariant difference from below in the angle. -/
theorem covD_angle {u a b : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (ha : ρ / 2 ≤ ‖a‖) (hb : ρ / 2 ≤ ‖b‖) :
    ρ ^ 2 * Complex.arg (u * b * (starRingEnd ℂ) a) ^ 2 ≤ Real.pi ^ 2 * ‖u * b - a‖ ^ 2 := by
  set w := u * b * (starRingEnd ℂ) a with hw
  have hn : ‖w‖ = ‖b‖ * ‖a‖ := by rw [hw, norm_mul, norm_mul, hu, one_mul, RCLike.norm_conj]
  have h1 : ‖u * b - a‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 - 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, norm_mul, hu, one_mul]
  have h2 : w.re = ‖b‖ * ‖a‖ * Real.cos (Complex.arg w) := by rw [← hn, Complex.norm_mul_cos_arg]
  have h3 := Real.cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi w)
  have hpi := Real.pi_pos
  set θ := Complex.arg w
  have h4 : ρ ^ 2 / 4 ≤ ‖b‖ * ‖a‖ := by nlinarith
  have h5 : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by linarith
  have h6 : 2 * θ ^ 2 ≤ Real.pi ^ 2 * (1 - Real.cos θ) := by
    have := mul_le_mul_of_nonneg_left h5 (sq_nonneg Real.pi)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at this
    exact this
  rw [h1, h2]
  have h7 : 0 ≤ Real.pi ^ 2 * (1 - Real.cos θ) := le_trans (by positivity) h6
  have h8 := mul_le_mul h4 h6 (by positivity) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (‖b‖ - ‖a‖))]

/-- every site is an end of six bonds. -/
theorem sum_ends {k : ℕ} [NeZero k] {φ : Si k → ℝ} (hφ : ∀ x, 0 ≤ φ x) (S : Finset (Si k)) :
    ∑ b ∈ bondsIn S, (φ b.1 + φ (b.1 + ev k b.2)) ≤ 6 * ∑ x ∈ S, φ x := by
  have hV0 := ind_nonneg S hφ
  have hW : ∀ b ∈ bondsIn S, φ b.1 + φ (b.1 + ev k b.2) = ind S φ b.1 + ind S φ (b.1 + ev k b.2) := fun b hb => by
    rw [ind_mem (mem_bondsIn.mp hb).1, ind_mem (mem_bondsIn.mp hb).2]
  rw [sum_congr rfl hW]
  refine (sum_le_univ_sum_of_nonneg fun b => add_nonneg (hV0 _) (hV0 _)).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type_right]
  have h2 : ∀ μ : Fin 3, ∑ y : Si k, (ind S φ y + ind S φ (y + ev k μ)) = 2 * ∑ x ∈ S, φ x := fun μ => by
    rw [sum_add_distrib, sum_shift (ind S φ), sum_ind]; ring
  rw [sum_congr rfl fun μ _ => h2 μ]
  simp; ring

/-- the energy from below in the label of a bond. -/
theorem bond_F (H : c.OK e ρ th ph X) (h1 : e * ρ ≤ 1 / 20) {P : ℝ} (hP : 0 < P) (hP' : P ≤ e * ρ / (3 * e)) {b : Bo n} (hb : b ∈ bondsIn X) :
    (e * ρ) ^ 2 * min (bondLab e (c.u 0) (c.z 0) b ^ 2) (P ^ 2) ≤ Real.pi ^ 2 * ‖covD (c.u 0) (c.z 0) b‖ ^ 2 +
      88 / 9 * (c.En e ρ {b.1} + c.En e ρ {b.1 + ev n b.2}) := by
  have he := H.e_pos
  have hρ := H.rho_pos
  have hb' := mem_bondsIn.mp hb
  have hE1 := En_nonneg c e ρ {b.1}
  have hE2 := En_nonneg c e ρ {b.1 + ev n b.2}
  have hP2 : P ≤ ρ / 3 := by rwa [mul_comm 3 e, mul_div_mul_left _ _ he.ne'] at hP'
  have hs : ∀ x ∈ X, ‖c.z 0 x‖ < ρ / 2 → (e * ρ) ^ 2 * P ^ 2 ≤ 88 / 9 * c.En e ρ {x} := fun x hx hr => by
    have h2 := site_F H hx h1
    have h3 : 9 / 4 * P ^ 2 ≤ (‖c.z 0 x‖ - ρ) ^ 2 := by nlinarith [norm_nonneg (c.z 0 x)]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (e * ρ))
    linarith
  have hm : (e * ρ) ^ 2 * min (bondLab e (c.u 0) (c.z 0) b ^ 2) (P ^ 2) ≤ (e * ρ) ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
  have hD := mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ‖covD (c.u 0) (c.z 0) b‖)
  by_cases h2 : ‖c.z 0 b.1‖ < ρ / 2
  · have := hs _ hb'.1 h2; linarith
  · by_cases h3 : ‖c.z 0 (b.1 + ev n b.2)‖ < ρ / 2
    · have := hs _ hb'.2 h3; linarith
    · have h4 := covD_angle (unit_all H 0 (Nat.zero_le m) b) hρ (not_lt.mp h2) (not_lt.mp h3)
      have h5 : (e * ρ) ^ 2 * bondLab e (c.u 0) (c.z 0) b ^ 2 = ρ ^ 2 * Complex.arg (c.u 0 b * c.z 0 (b.1 + ev n b.2) * (starRingEnd ℂ) (c.z 0 b.1)) ^ 2 := by
        show (e * ρ) ^ 2 * (Complex.arg (c.u 0 b * c.z 0 (b.1 + ev n b.2) * (starRingEnd ℂ) (c.z 0 b.1)) / e) ^ 2 = _
        have := he.ne'
        generalize Complex.arg (c.u 0 b * c.z 0 (b.1 + ev n b.2) * (starRingEnd ℂ) (c.z 0 b.1)) = θ
        field_simp
      have h6 : (e * ρ) ^ 2 * min (bondLab e (c.u 0) (c.z 0) b ^ 2) (P ^ 2) ≤ (e * ρ) ^ 2 * bondLab e (c.u 0) (c.z 0) b ^ 2 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
      have h7 : Real.pi ^ 2 * ‖c.u 0 b * c.z 0 (b.1 + ev n b.2) - c.z 0 b.1‖ ^ 2 = Real.pi ^ 2 * ‖covD (c.u 0) (c.z 0) b‖ ^ 2 := rfl
      linarith

end Tower

end

end EnP

theorem energyOrigins : EnergyOrigins := by
  intro n m _ c e ρ th ph X H t ht hte h1 Sx Sb Sp hSx hSb hSp hx hb hp
  have hE := EnP.En_nonneg c e ρ X
  have a1 : (Sx.card : ℝ) * (45 / 1000 * t ^ 2) ≤ c.En e ρ X := by
    have h2 := card_nsmul_le_sum Sx (fun x => c.En e ρ {x}) _ fun x hxS => EnP.site_E1 H (hSx hxS) ht hte h1 (hx x hxS)
    rw [nsmul_eq_mul] at h2
    exact h2.trans (EnP.En_sum c e ρ hSx)
  have a2 : (Sb.card : ℝ) * (9 / 10 * t) ^ 2 ≤ 17 * c.En e ρ X := by
    have h2 := card_nsmul_le_sum Sb (fun b => ‖covD (c.u 0) (c.z 0) b‖ ^ 2) _ fun b hbS => pow_le_pow_left₀ (by linarith) (hb b hbS) 2
    rw [nsmul_eq_mul] at h2
    exact h2.trans ((sum_le_sum_of_subset_of_nonneg hSb fun _ _ _ => sq_nonneg _).trans (energyB n m c e ρ th ph X H))
  have a3 : (Sp.card : ℝ) * (9 / 10 * t) ^ 2 ≤ 2 * c.En e ρ X := by
    have h2 := card_nsmul_le_sum Sp (fun p => c.fT e p ^ 2) ((9 / 10 * t) ^ 2) fun p hpS => by
      have := pow_le_pow_left₀ (by linarith) (hp p hpS) 2
      rwa [sq_abs] at this
    rw [nsmul_eq_mul] at h2
    refine (h2.trans ((sum_le_sum_of_subset_of_nonneg hSp fun _ _ _ => sq_nonneg _).trans (energyP n m c e ρ th ph X H))).trans ?_
    have := (EnP.En_parts c e ρ X).2
    linarith
  linarith

theorem energyFloor : EnergyFloor := by
  intro n m _ c e ρ th ph X H h1 P hP hP'
  have hE := EnP.En_nonneg c e ρ X
  have hξ := sq_nonneg (e * ρ)
  have hs := EnP.En_sum c e ρ (Subset.refl X)
  have a1 : (e * ρ) ^ 2 * ∑ x ∈ X, (‖c.z 0 x‖ - ρ) ^ 2 ≤ 22 * c.En e ρ X := by
    rw [mul_sum]
    refine (sum_le_sum fun x hx => EnP.site_F H hx h1).trans ?_
    rw [← mul_sum]; linarith
  have a2 : (e * ρ) ^ 2 * ∑ b ∈ (bondsIn X).filter (fun b : Bo n => c.z 0 (b.1 : Si n) ≠ 0 ∧ c.z 0 ((b.1 + ev n b.2 : Si n)) ≠ 0),
      min (bondLab e (c.u 0) (c.z 0) b ^ 2) (P ^ 2) ≤ (Real.pi ^ 2 * 17 + 88 / 9 * 6) * c.En e ρ X := by
    rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => mul_nonneg hξ (le_min (sq_nonneg _) (sq_nonneg _))).trans ?_
    refine (sum_le_sum fun b hb => EnP.bond_F H h1 hP hP' hb).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h2 := EnP.sum_ends (φ := fun x : Si n => c.En e ρ {x}) (fun x => EnP.En_nonneg c e ρ {x}) X
    have h3 : ∑ b ∈ bondsIn X, ‖covD (c.u 0) (c.z 0) b‖ ^ 2 ≤ 17 * c.En e ρ X := energyB n m c e ρ th ph X H
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg Real.pi)
    linarith
  have h5 : Real.pi ^ 2 ≤ 10 := by
    have h6 := Real.pi_lt_d2
    have h7 := Real.pi_pos
    nlinarith
  have h8 := mul_le_mul_of_nonneg_right h5 hE
  linarith

end PaperLean

#print axioms PaperLean.energyP
#print axioms PaperLean.energyB
#print axioms PaperLean.energyOrigins
#print axioms PaperLean.energyFloor
