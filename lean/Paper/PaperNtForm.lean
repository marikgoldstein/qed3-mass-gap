import PaperNTs

/-!
# `avgForm : AvgForm` (module PaperNTs)

1. `qavN_eq`: the average down to the unit lattice is `125^(-N)` times the sum of `G` over the points `5^N z + t + i e + j e'`, `t ∈ [0,5^N)³`,
   `i, j < 5^N` (induction on `N`; the digits in base 5).
2. in the plane (0,1) the point depends on `t₀ + i`, `t₁ + j`, `t₂`; the number of pairs with a given sum is the tent (`tent_sum`).
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace NtF

/-! ## the iterated average as a sum over a box -/

abbrev Q5 := ℕ × ℕ × ℕ × ℕ × ℕ

def box (L : ℕ) : Finset Q5 := range L ×ˢ range L ×ˢ range L ×ˢ range L ×ˢ range L

/-- the displacement: three offsets and the two sides of the plaquette. -/
def vec {n : ℕ} (d : HiggsIF.Dir2) (q : Q5) : Si n :=
  q.1 • ev n 0 + q.2.1 • ev n 1 + q.2.2.1 • ev n 2 + q.2.2.2.1 • ev n d.1.1 + q.2.2.2.2 • ev n d.1.2

theorem corner_add {n : ℕ} [NeZero n] (y w : Si n) : corner (y + w) = corner y + corner w := by
  funext i
  have h1 := AvP.five_val (n := n) ((y i).val + (w i).val)
  have h2 : (((y i).val + (w i).val : ℕ) : ZMod n) = (y + w) i := by
    rw [Pi.add_apply, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h2] at h1
  simp only [corner, pt, Pi.add_apply, show ((0 : Fin 5) : ℕ) = 0 from rfl, add_zero] at h1 ⊢
  rw [h1]
  push_cast
  ring

theorem corner_zero {n : ℕ} [NeZero n] : corner (0 : Si n) = 0 := by
  funext i
  simp [corner, pt]

theorem corner_ev {n : ℕ} [NeZero n] (k : ℕ) (μ : Fin 3) : corner (k • ev n μ) = (5 * k) • ev (5 * n) μ := by
  induction k with
  | zero => simp [corner_zero]
  | succ k ih =>
    have h := AvP.corner_shift (0 : Si n) μ
    rw [zero_add, corner_zero, zero_add] at h
    rw [succ_nsmul, corner_add, ih, h, ← add_nsmul]
    congr 1

theorem corner_vec {n : ℕ} [NeZero n] (d : HiggsIF.Dir2) (q : Q5) :
    corner (vec (n := n) d q) = vec d (5 * q.1, 5 * q.2.1, 5 * q.2.2.1, 5 * q.2.2.2.1, 5 * q.2.2.2.2) := by
  simp only [vec, corner_add, corner_ev]

theorem vec_add {n : ℕ} (d : HiggsIF.Dir2) (a b c i j a' b' c' i' j' : ℕ) :
    vec (n := n) d (a, b, c, i, j) + vec d (a', b', c', i', j') = vec d (a + a', b + b', c + c', i + i', j + j') := by
  simp only [vec, add_nsmul]
  abel

theorem pt_corner {n : ℕ} [NeZero n] (y : Si n) (t : Offs) :
    pt y t = corner y + ((t 0 : ℕ) • ev (5 * n) 0 + (t 1 : ℕ) • ev (5 * n) 1 + (t 2 : ℕ) • ev (5 * n) 2) := by
  rw [← AvP.corner_legs]
  abel

theorem off_sum (f : ℕ → ℕ → ℕ → ℝ) : ∑ t : Offs, f (t 0) (t 1) (t 2) = ∑ a ∈ range 5, ∑ b ∈ range 5, ∑ c ∈ range 5, f a b c := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun t : Offs => (((t 0 : ℕ), (t 1 : ℕ)), (t 2 : ℕ)))
    (fun r => ![⟨r.1.1 % 5, Nat.mod_lt _ (by norm_num)⟩, ⟨r.1.2 % 5, Nat.mod_lt _ (by norm_num)⟩, ⟨r.2 % 5, Nat.mod_lt _ (by norm_num)⟩]) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [mem_product, mem_range]
    exact ⟨⟨(t 0).isLt, (t 1).isLt⟩, (t 2).isLt⟩
  · intro _ _; exact mem_univ _
  · intro t _
    funext i
    fin_cases i <;> exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
  · intro r hr
    simp only [mem_product, mem_range] at hr
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact Nat.mod_eq_of_lt hr.1.1
    · exact Nat.mod_eq_of_lt hr.1.2
    · exact Nat.mod_eq_of_lt hr.2
  · intro t _; rfl

theorem qav_eq {n : ℕ} [NeZero n] (G : Pl (5 * n) → ℝ) (y : Si n) (d : HiggsIF.Dir2) : qav G (y, d) = 1 / 125 * ∑ r ∈ box 5, G (corner y + vec d r, d) := by
  unfold qav box
  congr 1
  simp only [pt_corner]
  rw [off_sum fun a b c => ∑ i ∈ range 5, ∑ j ∈ range 5, G (corner y + (a • ev (5 * n) 0 + b • ev (5 * n) 1 + c • ev (5 * n) 2) + i • ev (5 * n) d.1.1 + j • ev (5 * n) d.1.2, d)]
  simp only [Finset.sum_product, vec, add_assoc]

/-- digits in base 5. -/
theorem box_mul (L : ℕ) (f : Q5 → ℝ) : ∑ q ∈ box L, ∑ r ∈ box 5, f (5 * q.1 + r.1, 5 * q.2.1 + r.2.1, 5 * q.2.2.1 + r.2.2.1, 5 * q.2.2.2.1 + r.2.2.2.1, 5 * q.2.2.2.2 + r.2.2.2.2) =
    ∑ q ∈ box (L * 5), f q := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x : Q5 × Q5 => (5 * x.1.1 + x.2.1, 5 * x.1.2.1 + x.2.2.1, 5 * x.1.2.2.1 + x.2.2.2.1, 5 * x.1.2.2.2.1 + x.2.2.2.2.1, 5 * x.1.2.2.2.2 + x.2.2.2.2.2))
    (fun s : Q5 => ((s.1 / 5, s.2.1 / 5, s.2.2.1 / 5, s.2.2.2.1 / 5, s.2.2.2.2 / 5), (s.1 % 5, s.2.1 % 5, s.2.2.1 % 5, s.2.2.2.1 % 5, s.2.2.2.2 % 5))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b, c, d, e⟩, ⟨a', b', c', d', e'⟩⟩ h
    simp only [box, mem_product, mem_range] at h ⊢
    omega
  · rintro ⟨a, b, c, d, e⟩ h
    simp only [box, mem_product, mem_range] at h ⊢
    omega
  · rintro ⟨⟨a, b, c, d, e⟩, ⟨a', b', c', d', e'⟩⟩ h
    simp only [box, mem_product, mem_range] at h ⊢
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨a, b, c, d, e⟩ h
    simp only [Prod.mk.injEq]
    omega
  · intro _ _; rfl

/-- the site `5^i w` of the lattice at height `i`. -/
def emb {M : ℕ} : (i : ℕ) → Si (side M 0) → Si (side M i)
  | 0, w => w
  | i + 1, w => corner (n := side M i) (emb i w)

theorem emb_zero {M : ℕ} [NeZero M] : ∀ i : ℕ, emb (M := M) i 0 = 0
  | 0 => rfl
  | i + 1 => (congrArg (corner (n := side M i)) (emb_zero i)).trans corner_zero

/-- **the iterated average.** -/
theorem qavN_eq {M : ℕ} [NeZero M] : ∀ (N : ℕ) (G : Pl (side M N) → ℝ) (z : Si (side M 0)) (d : HiggsIF.Dir2),
    qavN N G (z, d) = (1 / 125) ^ N * ∑ q ∈ box (5 ^ N), G (emb N z + vec d q, d)
  | 0, G, z, d => by
    have h : box (5 ^ 0) = {(0, 0, 0, 0, 0)} := by decide
    rw [h, sum_singleton]
    simp [qavN, vec, emb]
  | N + 1, G, z, d => by
    refine (qavN_eq N (qav (n := side M N) G) z d).trans ?_
    have h1 : ∀ q : Q5, qav (n := side M N) G (emb N z + vec d q, d) = 1 / 125 * ∑ r ∈ box 5, G (emb (N + 1) z + vec d (5 * q.1 + r.1, 5 * q.2.1 + r.2.1, 5 * q.2.2.1 + r.2.2.1, 5 * q.2.2.2.1 + r.2.2.2.1, 5 * q.2.2.2.2 + r.2.2.2.2), d) := fun q => by
      refine (qav_eq (n := side M N) G _ d).trans ?_
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 2
      rw [corner_add, corner_vec, add_assoc]
      show corner (emb N z) + _ = corner (emb N z) + _
      exact congrArg _ (vec_add (n := 5 * side M N) d _ _ _ _ _ _ _ _ _ _)
    rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.mul_sum, box_mul (5 ^ N) fun q => G (emb (N + 1) z + vec d q, d), pow_succ, pow_succ, mul_assoc]

/-! ## the tents -/

/-- the number of pairs `(t, i)` in `[0, L)²` with `t + i = r`. -/
def tn (L r : ℕ) : ℕ := min (r + 1) (2 * L - 1 - r)

theorem tent_card (L r : ℕ) : ((range L ×ˢ range L).filter fun x : ℕ × ℕ => x.1 + x.2 = r).card = tn L r := by
  have h : ((range L ×ˢ range L).filter fun x : ℕ × ℕ => x.1 + x.2 = r) = (Finset.Ico (r + 1 - L) (min (r + 1) L)).image fun t => (t, r - t) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_range, mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨a, by omega, rfl, by omega⟩
    · rintro ⟨t, h1, rfl, rfl⟩
      omega
  rw [h, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, Nat.card_Ico]
  unfold tn
  omega

theorem tent_sum (L n : ℕ) (hn : 2 * L ≤ n) (f : ℕ → ℝ) : ∑ t ∈ range L, ∑ i ∈ range L, f (t + i) = ∑ r ∈ range n, (tn L r : ℝ) * f r := by
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (t := range n) (g := fun x : ℕ × ℕ => x.1 + x.2)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f r) fun x hx => by rw [(mem_filter.mp hx).2], sum_const, tent_card, nsmul_eq_mul]
  · intro x hx
    simp only [mem_product, mem_range] at hx ⊢
    omega

theorem slab_sum (L n : ℕ) (hn : L ≤ n) (f : ℕ → ℝ) : ∑ r ∈ range L, f r = ∑ r ∈ range n, if r < L then f r else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  omega

/-- the site with given coordinates. -/
def mkS (n a b c : ℕ) : Si n := ![(a : ZMod n), (b : ZMod n), (c : ZMod n)]

theorem sum_si {n : ℕ} [NeZero n] (f : Si n → ℝ) : ∑ x, f x = ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, f (mkS n a b c) := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x : Si n => (((x 0).val, (x 1).val), (x 2).val)) (fun r => mkS n r.1.1 r.1.2 r.2) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp only [mem_product, mem_range]
    exact ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ZMod.val_lt _⟩
  · intro _ _; exact mem_univ _
  · intro x _
    funext i
    fin_cases i <;> exact ZMod.natCast_zmod_val _
  · intro r hr
    simp only [mem_product, mem_range] at hr
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact ZMod.val_cast_of_lt hr.1.1
    · exact ZMod.val_cast_of_lt hr.1.2
    · exact ZMod.val_cast_of_lt hr.2
  · intro x _
    congr 1
    funext i
    fin_cases i <;> exact (ZMod.natCast_zmod_val _).symm

theorem vec01 {n : ℕ} (q : Q5) : vec (n := n) HiggsIF.d01 q = mkS n (q.1 + q.2.2.2.1) (q.2.1 + q.2.2.2.2) q.2.2.1 := by
  funext i
  unfold vec
  rw [AvP.add_smul_ev, AvP.add_smul_ev, AvP.add_smul_ev, AvP.add_smul_ev, Pi.smul_apply]
  fin_cases i <;> simp [mkS, HiggsIF.d01, ev, HiggsIF.unitVec]

/-- the sum over the box as a sum over the sites with the weights. -/
theorem box_tents (L n : ℕ) (hn : 2 * L ≤ n) (g : ℕ → ℕ → ℕ → ℝ) :
    ∑ q ∈ box L, g (q.1 + q.2.2.2.1) (q.2.1 + q.2.2.2.2) q.2.2.1 =
      ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, if c < L then (tn L a : ℝ) * (tn L b : ℝ) * g a b c else 0 := by
  have e1 : ∀ a i : ℕ, ∑ b ∈ range L, ∑ c ∈ range L, ∑ j ∈ range L, g (a + i) (b + j) c = ∑ b ∈ range n, (tn L b : ℝ) * ∑ c ∈ range L, g (a + i) b c := fun a i => by
    rw [← tent_sum L n hn fun b => ∑ c ∈ range L, g (a + i) b c]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have e2 : ∀ a : ℕ, ∑ b ∈ range L, ∑ c ∈ range L, ∑ i ∈ range L, ∑ j ∈ range L, g (a + i) (b + j) c = ∑ i ∈ range L, ∑ b ∈ range n, (tn L b : ℝ) * ∑ c ∈ range L, g (a + i) b c := fun a => by
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => e1 a i
  unfold box
  simp only [Finset.sum_product]
  rw [Finset.sum_congr rfl fun a _ => e2 a, tent_sum L n hn fun a => ∑ b ∈ range n, (tn L b : ℝ) * ∑ c ∈ range L, g a b c]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [slab_sum L n (by omega) fun c => g a b c, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · ring
  · ring

theorem const_eq (N : ℕ) (a b : ℝ) : (Real.sqrt 5 ^ N)⁻¹ * ((1 / 125) ^ N * (a * b)) = (Real.sqrt 5 ^ (3 * N))⁻¹ * (a / 5 ^ N * (b / 5 ^ N)) := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h1 : (5 : ℝ) ^ N = (Real.sqrt 5 ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, h]
  have h2 : (125 : ℝ) ^ N = (Real.sqrt 5 ^ N) ^ 6 := by rw [← pow_mul, mul_comm, pow_mul, show Real.sqrt 5 ^ 6 = (Real.sqrt 5 ^ 2) ^ 3 by ring, h]; norm_num
  have h3 : Real.sqrt 5 ^ (3 * N) = (Real.sqrt 5 ^ N) ^ 3 := by rw [← pow_mul, mul_comm]
  have h4 : (0 : ℝ) < Real.sqrt 5 ^ N := by positivity
  rw [one_div, inv_pow, h1, h2, h3]
  field_simp

end NtF

/-- **C2.** -/
theorem avgForm : AvgForm := by
  intro N M _ hM G
  have hn : 3 * 5 ^ N ≤ side M N := by rw [sideEq]; exact Nat.mul_le_mul_right _ hM
  have hp : 0 < 5 ^ N := by positivity
  rw [NtF.qavN_eq, NtF.emb_zero]
  simp only [zero_add, NtF.vec01]
  rw [NtF.box_tents (5 ^ N) (side M N) (by omega) fun a b c => G (NtF.mkS (side M N) a b c, HiggsIF.d01)]
  have h1 : ∑ p, wXP N p * G p = ∑ x : Si (side M N), wXP N (x, HiggsIF.d01) * G (x, HiggsIF.d01) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_eq_single HiggsIF.d01 (fun d _ hd => ?_) fun h => absurd (mem_univ _) h
    simp [wXP, hd]
  rw [h1, NtF.sum_si, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have va : (NtF.mkS (side M N) a b c 0).val = a := ZMod.val_cast_of_lt (mem_range.mp ha)
  have vb : (NtF.mkS (side M N) a b c 1).val = b := ZMod.val_cast_of_lt (mem_range.mp hb)
  have vc : (NtF.mkS (side M N) a b c 2).val = c := ZMod.val_cast_of_lt (mem_range.mp hc)
  unfold wXP
  simp only [va, vb, vc, true_and]
  split_ifs with h
  · have h2 := NtF.const_eq N (NtF.tn (5 ^ N) a) (NtF.tn (5 ^ N) b)
    rw [show tnt N a = (NtF.tn (5 ^ N) a : ℝ) / 5 ^ N from rfl, show tnt N b = (NtF.tn (5 ^ N) b : ℝ) / 5 ^ N from rfl, ← h2]
    ring
  · ring

end

end PaperLean

#print axioms PaperLean.avgForm
