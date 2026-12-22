import PaperMini
import PaperAvProof

/-!
# Lemma 6.3: the exact algebra of the composed averages

The four algebraic statements of the module `PaperMini`: `MinF2` (a critical configuration of the height `h` is critical at the height `h+1`), `MinWeak` (the variational equation), `RsdEq` (the residual of the one-step
kernel), `HatLinks` (the averages of the links `exp(i α)` in the angle variables). No estimates.

* Parts 1, 2: one averaging step, all heights: gradients, block means, phases, linearity.
* Part 3: the gauge minimisers `H_h B`; one step of the decomposition of the bond fields without averages into fields `H_(h+1) B` and gradients (`dec`); uniqueness of the minimiser in the gauge (`lan_uniq`).
* Part 4: the operator `𝒟`, the scalar equations and the current at two heights; `minF2`.
* Part 5: conservation of the current; `minWeak`, `rsdEq`.
* Part 6: the averages of links; `hatLinks`.

`side` is made implicitly reducible locally (elaboration only): the sites of the height `h+1` are the sites of the fine lattice of one step over the height `h`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

/-! # Part 1 -/

namespace AlP

noncomputable section

/-! ## one step -/

/-- the gradient of a function, the block mean. -/
def gr {n : ℕ} (f : Si n → ℂ) : Bo n → ℂ := fun b => f (b.1 + ev n b.2) - f b.1
def mn {n : ℕ} (f : Si (5 * n) → ℂ) (y : Si n) : ℂ := (1 / 125 : ℂ) * ∑ t : Offs, f (pt y t)

/-- the sites of the fine lattice as pairs. -/
def bE (n : ℕ) [NeZero n] : Si n × Offs ≃ Si (5 * n) where
  toFun p := pt p.1 p.2
  invFun x := (bl x, off x)
  left_inv p := by simp [AvP.bl_pt, AvP.off_pt]
  right_inv x := AvP.pt_bl_off x

theorem sum_bl {n : ℕ} [NeZero n] (f : Si (5 * n) → ℂ) : ∑ x, f x = ∑ y : Si n, ∑ t : Offs, f (pt y t) := by
  rw [← (bE n).sum_comp f, Fintype.sum_prod_type]; rfl

theorem card_offs : (Fintype.card Offs : ℂ) = 125 := by simp [Offs]

/-- telescoping along a line. -/
theorem line_gr {n : ℕ} (f : Si n → ℂ) (x : Si n) (μ : Fin 3) (s : ℕ) : ∑ j ∈ range s, gr f (x + j • ev n μ, μ) = f (x + s • ev n μ) - f x := by
  have h := Finset.sum_range_sub (fun j : ℕ => f (x + j • ev n μ)) s
  simp only [zero_smul, add_zero] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  simp only [gr]
  rw [add_assoc, ← succ_nsmul]

theorem treeS_gr {n : ℕ} [NeZero n] (f : Si (5 * n) → ℂ) (y : Si n) (t : Offs) : treeS (gr f) y t = f (pt y t) - f (corner y) := by
  unfold treeS
  rw [line_gr, line_gr, line_gr, AvP.corner_legs]; ring

theorem qbar_gr {n : ℕ} [NeZero n] (f : Si (5 * n) → ℂ) : qbar (gr f) = fun b => (1 / 5 : ℂ) * gr (mn f) b := by
  funext b
  unfold qbar
  simp only [line_gr, ← AvP.pt_shift]
  simp only [gr, mn, sum_sub_distrib]
  ring

theorem tw_gr {n : ℕ} [NeZero n] (f : Si (5 * n) → ℂ) (x : Si (5 * n)) : tw (gr f) x = f x - mn f (bl x) := by
  unfold tw
  simp only [treeS_gr, AvP.pt_bl_off, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_offs, mn]
  ring

/-- the linear maps. -/
def qbarL (n : ℕ) : (Bo (5 * n) → ℂ) →ₗ[ℂ] (Bo n → ℂ) where
  toFun := qbar
  map_add' A B := by funext b; simp only [qbar, Pi.add_apply, sum_add_distrib]; ring
  map_smul' c A := by funext b; simp only [qbar, Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]; ring

def treeL {n : ℕ} (y : Si n) (t : Offs) : (Bo (5 * n) → ℂ) →ₗ[ℂ] ℂ where
  toFun c := treeS c y t
  map_add' A B := by simp only [treeS, Pi.add_apply, sum_add_distrib]; ring
  map_smul' c A := by simp only [treeS, Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]; ring

def twL {n : ℕ} (x : Si (5 * n)) : (Bo (5 * n) → ℂ) →ₗ[ℂ] ℂ := treeL (bl x) (off x) - (1 / 125 : ℂ) • ∑ t : Offs, treeL (bl x) t

theorem twL_apply {n : ℕ} (x : Si (5 * n)) (c : Bo (5 * n) → ℂ) : twL x c = tw c x := by
  simp only [twL, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]; rfl

theorem tw_cmul {n : ℕ} (c : ℂ) (A : Bo (5 * n) → ℂ) (x : Si (5 * n)) : tw (fun b => c * A b) x = c * tw A x := by
  have h := (twL x).map_smul c A
  rw [twL_apply, twL_apply, smul_eq_mul] at h
  exact h

theorem mn_tw {n : ℕ} [NeZero n] (c : Bo (5 * n) → ℂ) : mn (tw c) = 0 := by
  funext y
  simp only [mn, tw, AvP.bl_pt, AvP.off_pt, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_offs, Pi.zero_apply]
  ring

/-- one more bond of the tree, for sums. -/
theorem treeS_step {n : ℕ} [NeZero n] (c : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) (μ : Fin 3) (h : (t μ : ℕ) + 1 < 5)
    (h0 : ∀ i, i < μ → (t i : ℕ) = 0) : treeS c y (Function.update t μ ⟨t μ + 1, h⟩) = treeS c y t + c (pt y t, μ) := by
  have e := AvP.corner_legs y t
  unfold treeS
  fin_cases μ
  · simp only [Fin.zero_eta, Function.update_self]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    rw [sum_range_succ, ← e]; ring
  · have h0' : (t 0 : ℕ) = 0 := h0 0 (by decide)
    simp only [Fin.mk_one, Function.update_self]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    rw [h0', zero_smul, add_zero] at e
    rw [h0', range_zero, sum_empty, sum_empty, sum_range_succ, ← e]; ring
  · have h0' : (t 0 : ℕ) = 0 := h0 0 (by decide)
    have h1' : (t 1 : ℕ) = 0 := h0 1 (by decide)
    simp only [Fin.reduceFinMk, Function.update_self]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    rw [h0', h1', zero_smul, zero_smul, add_zero, add_zero] at e
    rw [h0', h1', range_zero, sum_empty, sum_empty, sum_empty, sum_empty, sum_range_succ, ← e]; ring

/-- on the trees the gradient of the tree sums is the field. -/
theorem gr_tw_tree {n : ℕ} [NeZero n] (c : Bo (5 * n) → ℂ) (b : Bo (5 * n)) (hb : b ∈ treeB n) : gr (tw c) b = c b := by
  obtain ⟨x, μ⟩ := b
  obtain ⟨h3, h0⟩ := hb
  simp only at h3 h0
  have hx := AvP.pt_bl_off x
  have h5 : ((off x μ : Fin 5) : ℕ) + 1 < 5 := by omega
  have hs := AvP.pt_step (bl x) (off x) μ 1 h5
  rw [one_smul, hx] at hs
  have ht := treeS_step c (bl x) (off x) μ h5 h0
  rw [hx] at ht
  simp only [gr, tw]
  rw [hs, AvP.bl_pt, AvP.off_pt, ht]; ring

theorem cur_gr {n : ℕ} (f : Si n → ℂ) (p : Pl n) : cur (gr f) p = 0 := by
  simp only [cur, gr]
  rw [show p.1 + ev n p.2.1.1 + ev n p.2.1.2 = p.1 + ev n p.2.1.2 + ev n p.2.1.1 by abel]; ring

def curL {n : ℕ} (p : Pl n) : (Bo n → ℂ) →ₗ[ℂ] ℂ where
  toFun A := cur A p
  map_add' A B := by simp only [cur, Pi.add_apply]; ring
  map_smul' c A := by simp only [cur, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- summation by parts. -/
theorem sum_shift {n : ℕ} [NeZero n] (f : Si n → ℂ) (μ : Fin 3) : ∑ x, f (x - ev n μ) = ∑ x, f x :=
  (Equiv.subRight (ev n μ)).sum_comp f

theorem sum_bo {n : ℕ} [NeZero n] (f : Bo n → ℂ) : ∑ b, f b = ∑ μ : Fin 3, ∑ x, f (x, μ) := by
  rw [Fintype.sum_prod_type, sum_comm]

theorem parts {n : ℕ} [NeZero n] (k : Bo n → ℂ) (l : Si n → ℂ) : ∑ b, k b * gr l b = ∑ x, l x * dvg k x := by
  rw [sum_bo]
  simp only [dvg, mul_sum]
  rw [sum_comm (s := (univ : Finset (Si n)))]
  refine sum_congr rfl fun μ _ => ?_
  have h := sum_shift (fun x => k (x, μ) * l (x + ev n μ)) μ
  simp only [sub_add_cancel] at h
  simp only [gr, mul_sub, sum_sub_distrib]
  rw [← h]
  congr 1 <;> exact sum_congr rfl fun x _ => by ring

theorem dvg_gr {n : ℕ} (l : Si n → ℂ) (x : Si n) : dvg (gr l) x = lapA 0 l x := by
  simp only [dvg, gr, lapA, Pi.zero_apply, mul_zero, Complex.exp_zero, one_mul, sub_add_cancel]
  exact sum_congr rfl fun μ _ => by ring

end

end AlP

/-! # Part 2 -/

namespace AlP

noncomputable section

attribute [local implicit_reducible] side

/-! ## all heights -/

variable {M N : ℕ} [NeZero M]

/-- downward induction. -/
theorem down {N : ℕ} {P : ℕ → Prop} (base : P N) (step : ∀ h, h < N → P (h + 1) → P h) : ∀ h, h ≤ N → P h := by
  intro h hh
  exact Nat.decreasingInduction' (fun k hk _ ih => step k hk ih) hh base

theorem prj_lt {h : ℕ} (hh : h < N) (x : Si (side M N)) : prj N h x = bl (n := side M h) (prj N (h + 1) x) := desc_lt _ N _ hh
theorem prj_self (x : Si (side M N)) : prj N N x = x := by
  unfold prj; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Si (side M i)) N x
theorem Qb_lt {h : ℕ} (hh : h < N) (α : Bf M N) : Qb N h α = qbar (n := side M h) (Qb N (h + 1) α) := desc_lt _ N _ hh
theorem Qb_self (α : Bf M N) : Qb N N α = α := by
  unfold Qb; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Bf M i) N α

/-- the block means of all heights. -/
def Mn (N h : ℕ) (l : Sc M N) : Sc M h := desc (F := fun i => Sc M i) (fun i l => mn (n := side M i) l) N (emb N l) h
theorem Mn_lt {h : ℕ} (hh : h < N) (l : Sc M N) : Mn N h l = mn (n := side M h) (Mn N (h + 1) l) := desc_lt _ N _ hh
theorem Mn_self (l : Sc M N) : Mn N N l = l := by
  unfold Mn; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Sc M i) N l

theorem mn_zero {n : ℕ} : mn (0 : Si (5 * n) → ℂ) = 0 := by funext y; simp [mn]
theorem qbar_zero {n : ℕ} : qbar (0 : Bo (5 * n) → ℂ) = 0 := (qbarL n).map_zero

theorem Mn_ker {h : ℕ} (l : Sc M N) : ∀ i, i ≤ h → h ≤ N → Mn N h l = 0 → Mn N i l = 0 := by
  intro i hi hN h0
  refine down (N := h) (P := fun i => Mn N i l = 0) h0 (fun k hk ih => ?_) i hi
  rw [Mn_lt (by omega), ih]; exact mn_zero

theorem Qb_ker {h : ℕ} (β : Bf M N) : ∀ i, i ≤ h → h ≤ N → Qb N h β = 0 → Qb N i β = 0 := by
  intro i hi hN h0
  refine down (N := h) (P := fun i => Qb N i β = 0) h0 (fun k hk ih => ?_) i hi
  rw [Qb_lt (by omega), ih]; exact qbar_zero

/-- the fibre of a site of height `h` is the union of the fibres of the sites of its block. -/
theorem fib_sum {h : ℕ} (hh : h < N) (f : Sc M N) (y : Si (side M h)) :
    ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f x =
      ∑ t : Offs, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N (h + 1) x = pt (n := side M h) y t), f x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [prj_lt hh]
  generalize prj N (h + 1) x = z
  by_cases hz : bl (n := side M h) z = y
  · subst hz
    rw [ite_eq_left rfl, sum_eq_single (off (n := side M h) z)]
    · rw [ite_eq_left (AvP.pt_bl_off (n := side M h) z).symm]
    · intro t _ ht
      rw [ite_eq_right]
      intro e
      apply ht
      rw [e]; exact (AvP.off_pt (n := side M h) _ t).symm
    · intro h1; exact absurd (mem_univ _) h1
  · rw [ite_eq_right hz]
    symm
    refine sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro e
    apply hz
    rw [e]; exact AvP.bl_pt (n := side M h) y t

theorem Mn_eq (l : Sc M N) : ∀ h, h ≤ N → ∀ y, Mn N h l y = (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), l x := by
  refine down ?_ ?_
  · intro y
    simp only [prj_self, Mn_self, Nat.sub_self, pow_zero, one_mul]
    rw [filter_eq' univ y, ite_eq_left (mem_univ _), sum_singleton]
  · intro h hh ih y
    rw [Mn_lt hh, fib_sum hh]
    have e : N - h = N - (h + 1) + 1 := by omega
    rw [e, pow_succ, mul_assoc, mul_left_comm, mul_sum]
    show (1 / 125 : ℂ) * ∑ t : Offs, Mn N (h + 1) l (pt (n := side M h) y t) = _
    congr 1
    exact sum_congr rfl fun t _ => ih _

theorem Mn_fib {h : ℕ} (hh : h ≤ N) (l : Sc M N) (h0 : Mn N h l = 0) (y : Si (side M h)) : ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), l x = 0 := by
  have h1 := Mn_eq l h hh y
  rw [h0] at h1
  have h2 : (1 / 125 : ℂ) ^ (N - h) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h1.symm).resolve_left h2

theorem Mn_lift {j : ℕ} (hj : j ≤ N) (m : Sc M j) : Mn N j (fun x => m (prj N j x)) = m := by
  funext y
  rw [Mn_eq _ j hj]
  have : ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N j x = y), m (prj N j x) = ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N j x = y), m y :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [this]
  have h1 := Mn_eq (M := M) (N := N) (fun _ => (1 : ℂ)) j hj y
  have h2 : ∀ i, i ≤ N → Mn (M := M) N i (fun _ => (1 : ℂ)) = fun _ => 1 := by
    refine down (by rw [Mn_self]) fun k hk ih => ?_
    rw [Mn_lt hk, ih]; funext y; simp only [mn, sum_const, card_univ, nsmul_eq_mul, card_offs]; norm_num
  rw [h2 j hj] at h1
  have h3 : ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N j x = y), m y = m y * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N j x = y), (1 : ℂ) := by
    rw [mul_sum]; simp
  rw [h3, mul_left_comm, ← h1, mul_one]

/-! ## linearity -/

theorem QbL_ex : ∀ h, h ≤ N → ∃ L : Bf M N →ₗ[ℂ] Bf M h, ∀ α, L α = Qb N h α := by
  refine down ⟨LinearMap.id, fun α => (Qb_self α).symm⟩ ?_
  rintro h hh ⟨L, hL⟩
  exact ⟨(qbarL (side M h)).comp L, fun α => by rw [Qb_lt hh, ← hL]; rfl⟩

def QbL {h : ℕ} (hh : h ≤ N) : Bf M N →ₗ[ℂ] Bf M h := (QbL_ex h hh).choose
theorem QbL_apply {h : ℕ} (hh : h ≤ N) (α : Bf M N) : QbL hh α = Qb N h α := (QbL_ex h hh).choose_spec α

theorem Qb_gr (l : Sc M N) : ∀ h, h ≤ N → Qb N h (gr l) = fun b => (1 / 5 : ℂ) ^ (N - h) * gr (Mn N h l) b := by
  refine down ?_ ?_
  · rw [Qb_self, Mn_self]; simp
  · intro h hh ih
    have e : N - h = N - (h + 1) + 1 := by omega
    rw [Qb_lt hh, ih, Mn_lt hh]
    have h1 := (qbarL (side M h)).map_smul ((1 / 5 : ℂ) ^ (N - (h + 1))) (gr (n := 5 * side M h) (Mn N (h + 1) l))
    refine Eq.trans h1 ?_
    show (1 / 5 : ℂ) ^ (N - (h + 1)) • qbar (n := side M h) (gr (n := 5 * side M h) (Mn N (h + 1) l)) = _
    rw [qbar_gr]
    funext b
    rw [e, pow_succ, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem th_self (α : Bf M N) (x : Si (side M N)) : th N N α x = 0 := by simp [th]
theorem th_lt {h : ℕ} (hh : h < N) (α : Bf M N) (x : Si (side M N)) : th N h α x = th N (h + 1) α x + phs N h α (prj N (h + 1) x) := by
  unfold th phs
  rw [sum_eq_sum_Ico_succ_bot hh, add_comm]

theorem thL_ex (x : Si (side M N)) : ∀ h, h ≤ N → ∃ L : Bf M N →ₗ[ℂ] ℂ, ∀ α, L α = th N h α x := by
  refine down ⟨0, fun α => by rw [th_self]; rfl⟩ ?_
  rintro h hh ⟨L, hL⟩
  refine ⟨L + (5 : ℂ) ^ (N - (h + 1)) • (twL (n := side M h) (prj N (h + 1) x)).comp (QbL (h := h + 1) hh), fun α => ?_⟩
  rw [th_lt hh, ← hL, phs]
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, QbL_apply, twL_apply]

def thL {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) : Bf M N →ₗ[ℂ] ℂ := (thL_ex x h hh).choose
theorem thL_apply {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) (α : Bf M N) : thL hh x α = th N h α x := (thL_ex x h hh).choose_spec α

theorem Qb_neg {h : ℕ} (hh : h ≤ N) (α : Bf M N) : Qb N h (-α) = -Qb N h α := by simp only [← QbL_apply hh, map_neg]
theorem th_neg {h : ℕ} (hh : h ≤ N) (α : Bf M N) (x : Si (side M N)) : th N h (-α) x = -th N h α x := by simp only [← thL_apply hh, map_neg]
theorem phs_neg {h : ℕ} (hh : h < N) (α : Bf M N) (x : Si (side M (h + 1))) : phs N h (-α) x = -phs N h α x := by
  unfold phs
  rw [Qb_neg (h := h + 1) hh, ← twL_apply, map_neg, twL_apply]; ring

/-- the phases of a gradient. -/
theorem th_gr (l : Sc M N) (x : Si (side M N)) : ∀ h, h ≤ N → th N h (gr l) x = l x - Mn N h l (prj N h x) := by
  refine down ?_ ?_
  · rw [th_self, Mn_self, prj_self, sub_self]
  · intro h hh ih
    rw [th_lt hh, ih, prj_lt hh, Mn_lt hh]
    unfold phs
    rw [Qb_gr l (h + 1) hh]
    have h1 : tw (n := side M h) (fun b : Bo (side M (h + 1)) => (1 / 5 : ℂ) ^ (N - (h + 1)) * gr (Mn N (h + 1) l) b) (prj N (h + 1) x) = (1 / 5 : ℂ) ^ (N - (h + 1)) * (Mn N (h + 1) l (prj N (h + 1) x) - mn (n := side M h) (Mn N (h + 1) l) (bl (n := side M h) (prj N (h + 1) x))) := by
      rw [← tw_gr (n := side M h)]
      exact tw_cmul (n := side M h) _ _ _
    have h2 : (5 : ℂ) ^ (N - (h + 1)) * (1 / 5 : ℂ) ^ (N - (h + 1)) = 1 := by rw [← mul_pow]; norm_num
    rw [h1, ← mul_assoc, h2, one_mul]; ring

/-- the phases of a bond field without averages do not see the average. -/
theorem th_ker {h : ℕ} (hh : h < N) (β : Bf M N) (h0 : Qb N (h + 1) β = 0) (x : Si (side M N)) : th N h β x = th N (h + 1) β x := by
  rw [th_lt hh]; unfold phs
  rw [h0, ← twL_apply, map_zero]
  ring

theorem th_sum {h : ℕ} (hh : h ≤ N) (β : Bf M N) (x : Si (side M N)) : ∑ e, th N h (Pi.single e 1) x * β e = th N h β x := by
  simp only [← thL_apply hh]
  have h1 : β = ∑ e, β e • (Pi.single e 1 : Bf M N) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h1]
  rw [map_sum]
  exact sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-! ## the composed means -/

theorem mea_lt {h : ℕ} (hh : h < N) (α : Bf M N) (ψ : Sc M N) (y : Si (side M h)) :
    mea N h α ψ y = (1 / 125 : ℂ) * ∑ t : Offs, Complex.exp (Complex.I * phs N h α (pt (n := side M h) y t)) * mea N (h + 1) α ψ (pt (n := side M h) y t) := by
  unfold mea
  rw [fib_sum hh]
  have e : N - h = N - (h + 1) + 1 := by omega
  rw [e, pow_succ, mul_assoc, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [th_lt hh, (mem_filter.mp hx).2, mul_add, Complex.exp_add]; ring

theorem mea_self (α : Bf M N) (ψ : Sc M N) (y : Si (side M N)) : mea N N α ψ y = ψ y := by
  unfold mea
  simp only [prj_self, th_self, Nat.sub_self, pow_zero, one_mul, mul_zero, Complex.exp_zero]
  rw [filter_eq' univ y, ite_eq_left (mem_univ _), sum_singleton]

theorem sig_succ (κ : ℕ) : sig (κ + 1) = 1 + sig κ / 25 := by
  unfold sig
  rw [sum_range_succ', sum_div]
  simp only [pow_succ, pow_zero]
  have h : ∑ i ∈ range κ, (1 / 25 : ℝ) ^ i * (1 / 25) = ∑ i ∈ range κ, (1 / 25 : ℝ) ^ i / 25 := sum_congr rfl fun i _ => by ring
  rw [h]; ring

theorem sig_pos (κ : ℕ) : 0 < sig (κ + 1) := by
  rw [sig_succ]
  have : 0 ≤ sig κ := sum_nonneg fun i _ => by positivity
  positivity

theorem pin_sig (κ : ℕ) : pin (κ + 1) * sig (κ + 1) = 2 := by
  have h1 : sig (κ + 1) * (1 - 1 / 25) = 1 - (1 / 25 : ℝ) ^ (κ + 1) := by
    have := geom_sum_mul (1 / 25 : ℝ) (κ + 1)
    unfold sig; linarith
  have h2 : (1 / 25 : ℝ) ^ (κ + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h3 : 1 - (1 / 25 : ℝ) ^ (κ + 1) ≠ 0 := by linarith
  unfold pin
  rw [div_mul_eq_mul_div, div_eq_iff h3, ← h1]; ring

end

end AlP

/-! # Part 3 -/

namespace AlP

noncomputable section

attribute [local implicit_reducible] side

variable {M N : ℕ} [NeZero M] {δ Mc : ℝ}

/-! ## the gauge minimisers -/

theorem Mn_add {h : ℕ} (hh : h ≤ N) (l l' : Sc M N) : Mn N h (l + l') = Mn N h l + Mn N h l' := by
  funext y
  simp only [Pi.add_apply, Mn_eq _ h hh, sum_add_distrib, mul_add]

theorem gr_add {n : ℕ} (l l' : Si n → ℂ) : gr (l + l') = gr l + gr l' := by
  funext b; simp only [gr, Pi.add_apply]; ring

/-- the pairing of the curvatures with a fixed field, linear in the other. -/
def prL (β : Bf M N) : Bf M N →ₗ[ℂ] ℂ := ∑ p, cur β p • curL p
theorem prL_apply (β A : Bf M N) : prL β A = ∑ p, cur A p * cur β p := by
  simp only [prL, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun p _ => mul_comm _ _
theorem prL_comm (β A : Bf M N) : prL β A = prL A β := by
  rw [prL_apply, prL_apply]; exact sum_congr rfl fun p _ => mul_comm _ _

def dvL {n : ℕ} (x : Si n) : (Bo n → ℂ) →ₗ[ℂ] ℂ where
  toFun A := dvg A x
  map_add' A B := by simp only [dvg, Pi.add_apply]; rw [← sum_add_distrib]; exact sum_congr rfl fun μ _ => by ring
  map_smul' c A := by simp only [dvg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [mul_sum]; exact sum_congr rfl fun μ _ => by ring

theorem HH_sum (K : GKer M N δ Mc) (h : ℕ) (a : Bf M h) : K.HH h a = ∑ e, a e • (fun b => (K.H h b e : ℂ)) := by
  funext b
  simp only [GKer.HH, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun e _ => mul_comm _ _

def HHL (K : GKer M N δ Mc) (h : ℕ) : Bf M h →ₗ[ℂ] Bf M N where
  toFun := K.HH h
  map_add' A B := by funext b; simp only [GKer.HH, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c A := by
    funext b; simp only [GKer.HH, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun e _ => by ring

theorem HHL_apply (K : GKer M N δ Mc) (h : ℕ) (a : Bf M h) : HHL K h a = K.HH h a := rfl

theorem sum_single {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℂ) : ∑ e, a e • (Pi.single e 1 : ι → ℂ) = a := by
  funext b; simp [Finset.sum_apply, Pi.single_apply]

theorem lan_HH (K : GKer M N δ Mc) {h : ℕ} (hh : h ≤ N) (a : Bf M h) : IsLan N h (K.HH h a) a where
  avg := by
    rw [← QbL_apply hh, HH_sum, map_sum]
    simp only [map_smul, QbL_apply, (K.lan h hh _).avg]
    exact sum_single a
  mini β hβ := by
    rw [← prL_apply, HH_sum, map_sum]
    refine sum_eq_zero fun e _ => ?_
    rw [map_smul, prL_apply, (K.lan h hh e).mini β hβ, smul_zero]
  gauge l hl := by
    have h1 : ∀ A : Bf M N, ∑ x, dvg A x * lapA 0 l x = (∑ x, lapA 0 l x • dvL x) A := by
      intro A
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun p _ => mul_comm _ _
    rw [h1, HH_sum, map_sum]
    refine sum_eq_zero fun e _ => ?_
    rw [map_smul, ← h1, (K.lan h hh e).gauge l hl, smul_zero]

/-- the space of the propagator of the height `h+1`: average 0, zero on the trees. -/
def Sp {n : ℕ} (B : Bo (5 * n) → ℂ) : Prop := qbar B = 0 ∧ ∀ b ∈ treeB n, B b = 0

/-- **one step of the decomposition of the fields without averages**. -/
theorem dec (K : GKer M N δ Mc) {h : ℕ} (hh : h < N) (β : Bf M N) (h0 : Qb N h β = 0) :
    ∃ (B : Bf M (h + 1)) (l : Sc M N), Sp (n := side M h) B ∧ Mn N h l = 0 ∧ Qb N (h + 1) (β - K.HH (h + 1) B - gr l) = 0 := by
  have hh' : h + 1 ≤ N := hh
  set B0 : Bf M (h + 1) := Qb N (h + 1) β with hB0
  set m : Sc M (h + 1) := fun z => (5 : ℂ) ^ (N - (h + 1)) * tw (n := side M h) B0 z with hm
  have h55 : (1 / 5 : ℂ) ^ (N - (h + 1)) * (5 : ℂ) ^ (N - (h + 1)) = 1 := by rw [← mul_pow]; norm_num
  have hl := Mn_lift (N := N) hh' m
  have hg : Qb N (h + 1) (gr fun x => m (prj N (h + 1) x)) = gr (tw (n := side M h) B0) := by
    rw [Qb_gr _ _ hh', hl]
    funext b
    have : gr m b = (5 : ℂ) ^ (N - (h + 1)) * gr (tw (n := side M h) B0) b := by simp only [gr, hm]; exact (mul_sub _ _ _).symm
    rw [this, ← mul_assoc, h55, one_mul]
  have hq : qbar (n := side M h) B0 = 0 := by rw [hB0, ← Qb_lt hh]; exact h0
  refine ⟨B0 - gr (n := side M (h + 1)) (tw (n := side M h) B0), fun x => m (prj N (h + 1) x), ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := (qbarL (side M h)).map_sub B0 (gr (tw (n := side M h) B0))
    have h2 : qbarL (side M h) (gr (tw (n := side M h) B0)) = 0 := by
      show qbar (n := side M h) (gr (tw (n := side M h) B0)) = 0
      rw [qbar_gr, mn_tw]; funext b; simp [gr]
    have h3 : qbarL (side M h) B0 = 0 := hq
    rw [h2, h3, sub_zero] at h1
    exact h1
  · intro b hb
    rw [Pi.sub_apply, gr_tw_tree (n := side M h) B0 b hb, sub_self]
  · rw [Mn_lt hh, hl]
    funext y
    have h1 := congrFun (mn_tw (n := side M h) B0) y
    simp only [mn, Pi.zero_apply] at h1
    simp only [mn, hm, ← mul_sum, Pi.zero_apply]
    rw [mul_left_comm, h1, mul_zero]
  · rw [← QbL_apply hh', map_sub, map_sub, QbL_apply, QbL_apply, QbL_apply, hg, (lan_HH K hh' _).avg, ← hB0, sub_sub_cancel]
    exact sub_self _

/-- the column of the propagator. -/
def Cc (K : GKer M N δ Mc) (j : ℕ) (b' : Bo (side M j)) : Bf M j := fun b => (K.C j b b' : ℂ)

theorem Cc_sp (K : GKer M N δ Mc) {j : ℕ} (hj : j < N) (b' : Bo (side M (j + 1))) : Sp (n := side M j) (Cc K (j + 1) b') :=
  ⟨K.C_avg j hj b', fun b hb => by rw [Cc, K.C_tree j hj b' b hb, Complex.ofReal_zero]⟩

theorem C_inv' (K : GKer M N δ Mc) {j : ℕ} (hj : j < N) {B : Bf M (j + 1)} (hB : Sp (n := side M j) B) (b' : Bo (side M (j + 1))) :
    (1 / 5 : ℂ) ^ (N - (j + 1)) * prL (K.HH (j + 1) (Cc K (j + 1) b')) (K.HH (j + 1) B) = B b' := by
  have h := K.C_inv j hj B hB.1 hB.2 b'
  rw [prL_apply, ← h]
  congr 1
  push_cast; ring

/-- the fields `H B` of the height `j+1` have no averages at the heights `≤ j`. -/
theorem HH_ker (K : GKer M N δ Mc) {j : ℕ} (hj : j < N) {B : Bf M (j + 1)} (hB : qbar (n := side M j) B = 0) : ∀ i, i ≤ j → Qb N i (K.HH (j + 1) B) = 0 := by
  intro i hi
  refine Qb_ker _ i hi hj.le ?_
  rw [Qb_lt hj, (lan_HH K (h := j + 1) hj B).avg]; exact hB

theorem closed_gr (K : GKer M N δ Mc) : ∀ h, h ≤ N → ∀ D : Bf M N, Qb N h D = 0 → (∀ p, cur D p = 0) → ∃ l : Sc M N, Mn N h l = 0 ∧ D = gr l := by
  refine down ?_ ?_
  · intro D h0 _
    rw [Qb_self] at h0
    exact ⟨0, by rw [Mn_self], by rw [h0]; funext b; simp [gr]⟩
  · intro h hh ih D h0 hc
    obtain ⟨B, l, hB, hl, hq⟩ := dec K hh D h0
    have hB0 : B = 0 := by
      funext b'
      rw [← C_inv' K hh hB b']
      have h1 := (lan_HH K (h := h + 1) hh (Cc K (h + 1) b')).mini _ hq
      rw [← prL_apply, prL_comm, map_sub, map_sub, prL_apply _ D, prL_apply _ (gr l)] at h1
      have h2 : ∑ p, cur D p * cur (K.HH (h + 1) (Cc K (h + 1) b')) p = 0 := sum_eq_zero fun p _ => by rw [hc, zero_mul]
      have h3 : ∑ p, cur (gr l) p * cur (K.HH (h + 1) (Cc K (h + 1) b')) p = 0 := sum_eq_zero fun p _ => by rw [cur_gr, zero_mul]
      rw [h2, h3, zero_sub, sub_zero, neg_eq_zero] at h1
      rw [h1, mul_zero]; rfl
    have hH : K.HH (h + 1) B = 0 := by rw [hB0, ← HHL_apply, map_zero]
    rw [hH, sub_zero] at hq
    obtain ⟨l', hl', hD⟩ := ih _ hq fun p => by
      have h1 := (curL p).map_sub D (gr l)
      have h2 : curL p D = 0 := hc p
      have h3 : curL p (gr l) = 0 := cur_gr l p
      rw [h2, h3, sub_zero] at h1; exact h1
    refine ⟨l + l', ?_, ?_⟩
    · rw [Mn_add hh.le, hl, Mn_ker l' h (Nat.le_succ h) hh hl', add_zero]
    · rw [gr_add, ← hD]; abel

/-! ## uniqueness of the minimiser in the gauge -/

theorem Qb_conj (α : Bf M N) : ∀ h, h ≤ N → Qb N h (fun b => (starRingEnd ℂ) (α b)) = fun b => (starRingEnd ℂ) (Qb N h α b) := by
  refine down (by rw [Qb_self, Qb_self]) fun h hh ih => ?_
  rw [Qb_lt hh, ih, Qb_lt hh]
  funext b
  simp only [qbar, map_mul, map_sum, map_div₀, map_one, map_ofNat]

theorem zero_of_sq {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∑ i, f i * (starRingEnd ℂ) (f i) = 0) : ∀ i, f i = 0 := by
  simp only [Complex.mul_conj] at h
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
  intro i
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (f i)).mp h i (mem_univ i))

theorem lan_uniq (K : GKer M N δ Mc) {h : ℕ} (hh : h ≤ N) (D : Bf M N) (hD : IsLan N h D 0) : D = 0 := by
  have hc : ∀ p, cur D p = 0 := by
    refine zero_of_sq _ ?_
    have h1 := hD.mini (fun b => (starRingEnd ℂ) (D b)) (by rw [Qb_conj D h hh, hD.avg]; funext b; simp)
    rw [← h1]
    exact sum_congr rfl fun p _ => by simp only [cur, map_sub, map_add]
  obtain ⟨l, hl, rfl⟩ := closed_gr K h hh D hD.avg hc
  have hlap : ∀ x, lapA 0 l x = 0 := by
    refine zero_of_sq _ ?_
    have h1 := hD.gauge (fun x => (starRingEnd ℂ) (l x)) (fun y => by rw [← map_sum, Mn_fib hh l hl y, map_zero])
    rw [← h1]
    refine sum_congr rfl fun x _ => ?_
    rw [dvg_gr]
    congr 1
    simp only [lapA, map_sum, map_sub, map_mul, map_ofNat, Pi.zero_apply, mul_zero, Complex.exp_zero, map_one]
  refine funext (zero_of_sq _ ?_)
  have h1 := parts (gr l) (fun x => (starRingEnd ℂ) (l x))
  simp only [dvg_gr, hlap, mul_zero, sum_const_zero] at h1
  rw [← h1]
  exact sum_congr rfl fun b _ => by simp only [gr, map_sub]

end

end AlP

/-! # Part 4 -/

namespace AlP

noncomputable section

attribute [local implicit_reducible] side

variable {M N : ℕ} [NeZero M] {δ Mc : ℝ}

/-! ## the operator of the propagators of all heights -/

/-- the pairing with a current. -/
def Jp (J : Bf M N) : Bf M N →ₗ[ℂ] ℂ := ∑ b, J b • LinearMap.proj b
theorem Jp_apply (J β : Bf M N) : Jp J β = ∑ b, J b * β b := by
  simp only [Jp, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]

def SS (K : GKer M N δ Mc) (j : ℕ) (J : Bf M N) : Bf M (j + 1) := fun e => ∑ e', (K.C (j + 1) e e' : ℂ) * ∑ b', (K.H (j + 1) b' e' : ℂ) * J b'

theorem SS_sum (K : GKer M N δ Mc) (j : ℕ) (J : Bf M N) : SS K j J = ∑ e', (∑ b', (K.H (j + 1) b' e' : ℂ) * J b') • Cc K (j + 1) e' := by
  funext e
  simp only [SS, Cc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun e _ => mul_comm _ _

theorem SS_pair (K : GKer M N δ Mc) (j : ℕ) (J : Bf M N) (e : Bo (side M (j + 1))) : SS K j J e = ∑ b, J b * K.HH (j + 1) (Cc K (j + 1) e) b := by
  simp only [SS, GKer.HH, Cc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun e' _ => ?_
  rw [K.C_symm (j + 1) e e']; ring

theorem SS_sp (K : GKer M N δ Mc) {j : ℕ} (hj : j < N) (J : Bf M N) : Sp (n := side M j) (SS K j J) := by
  constructor
  · show qbarL (side M j) (SS K j J) = 0
    rw [SS_sum, map_sum]
    refine sum_eq_zero fun e _ => ?_
    have h1 : qbarL (side M j) (Cc K (j + 1) e) = 0 := (Cc_sp K hj e).1
    rw [map_smul, h1, smul_zero]
  · intro b hb
    rw [SS_sum, Finset.sum_apply]
    refine sum_eq_zero fun e _ => ?_
    rw [Pi.smul_apply, (Cc_sp K hj e).2 b hb, smul_zero]

theorem DD_eq (K : GKer M N δ Mc) (h : ℕ) (J : Bf M N) : K.DD h J = ∑ j ∈ Ico h N, (1 / 5 : ℂ) ^ (N - (j + 1)) • K.HH (j + 1) (SS K j J) := by
  funext b
  have h1 : Ioc h N = Ico (h + 1) (N + 1) := by ext i; simp only [mem_Ioc, mem_Ico]; omega
  unfold GKer.DD
  rw [h1, ← Finset.sum_Ico_add' _ h N 1, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast; ring

theorem DD_congr (K : GKer M N δ Mc) (h : ℕ) (J J' : Bf M N) (H : ∀ β, Qb N h β = 0 → ∑ b, J b * β b = ∑ b, J' b * β b) : K.DD h J = K.DD h J' := by
  rw [DD_eq, DD_eq]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_Ico.mp hj
  congr 2
  funext e
  rw [SS_pair, SS_pair]
  exact H _ (HH_ker K hj.2 (Cc_sp K hj.2 e).1 h hj.1)

theorem DD_split (K : GKer M N δ Mc) {h : ℕ} (hh : h < N) (J : Bf M N) : K.DD h J = (1 / 5 : ℂ) ^ (N - (h + 1)) • K.HH (h + 1) (SS K h J) + K.DD (h + 1) J := by
  rw [DD_eq, DD_eq, sum_eq_sum_Ico_succ_bot hh]

theorem Qb_DD (K : GKer M N δ Mc) {h : ℕ} (hh : h ≤ N) (J : Bf M N) : Qb N h (K.DD h J) = 0 := by
  rw [DD_eq, ← QbL_apply hh, map_sum]
  refine sum_eq_zero fun j hj => ?_
  have hj := mem_Ico.mp hj
  rw [map_smul, QbL_apply, HH_ker K hj.2 (SS_sp K hj.2 J).1 h hj.1, smul_zero]

/-- the pairing of `𝒟 J` with the fields `H B` of one height. -/
theorem DD_pair (K : GKer M N δ Mc) {h j : ℕ} (hhj : h ≤ j) (hj : j < N) (J : Bf M N) {B : Bf M (j + 1)} (hB : Sp (n := side M j) B) :
    prL (K.HH (j + 1) B) (K.DD h J) = ∑ b, J b * K.HH (j + 1) B b := by
  rw [DD_eq, map_sum, sum_eq_single j]
  · have h1 : K.HH (j + 1) (SS K j J) = ∑ e', (∑ b', (K.H (j + 1) b' e' : ℂ) * J b') • K.HH (j + 1) (Cc K (j + 1) e') := by
      rw [← HHL_apply, SS_sum, map_sum]
      exact sum_congr rfl fun e _ => by rw [map_smul, HHL_apply]
    rw [map_smul, h1, map_sum, smul_eq_mul, mul_sum]
    have h2 : ∀ e', (1 / 5 : ℂ) ^ (N - (j + 1)) * prL (K.HH (j + 1) B) ((∑ b', (K.H (j + 1) b' e' : ℂ) * J b') • K.HH (j + 1) (Cc K (j + 1) e')) =
        (∑ b', (K.H (j + 1) b' e' : ℂ) * J b') * B e' := by
      intro e'
      rw [map_smul, smul_eq_mul, mul_left_comm, prL_comm, C_inv' K hj hB]
    simp only [h2, sum_mul, GKer.HH, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun e _ => by ring
  · intro i hi hij
    have hi := mem_Ico.mp hi
    rw [map_smul]
    have h0 : prL (K.HH (j + 1) B) (K.HH (i + 1) (SS K i J)) = 0 := by
      rcases lt_or_gt_of_ne hij with h1 | h1
      · rw [prL_apply]
        exact (lan_HH K (h := i + 1) hi.2 _).mini _ (HH_ker K hj hB.1 _ h1)
      · rw [prL_comm, prL_apply]
        exact (lan_HH K (h := j + 1) hj _).mini _ (HH_ker K hi.2 (SS_sp K hi.2 J).1 _ h1)
    rw [h0, smul_zero]
  · intro h1; exact absurd (mem_Ico.mpr ⟨hhj, hj⟩) h1

/-! ## the minimiser of one height is a minimiser of the next -/

theorem Mn_of_fib {h : ℕ} (hh : h ≤ N) (l : Sc M N) (h0 : ∀ y, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), l x = 0) : Mn N h l = 0 := by
  funext y; rw [Mn_eq l h hh y, h0, mul_zero]; rfl

theorem lan_up {h k : ℕ} (hhk : h ≤ k) (hk : k ≤ N) {A : Bf M N} {a : Bf M h} (hA : IsLan N h A a) : IsLan N k A (Qb N k A) where
  avg := rfl
  mini β hβ := hA.mini β (Qb_ker β h hhk hk hβ)
  gauge l hl := hA.gauge l fun y => Mn_fib (hhk.trans hk) l (Mn_ker l h hhk hk (Mn_of_fib hk l hl)) y

theorem lan_sub {h : ℕ} (hh : h ≤ N) {A A' : Bf M N} {a a' : Bf M h} (hA : IsLan N h A a) (hA' : IsLan N h A' a') : IsLan N h (A - A') (a - a') where
  avg := by rw [← QbL_apply hh, map_sub, QbL_apply, QbL_apply, hA.avg, hA'.avg]
  mini β hβ := by
    rw [← prL_apply, map_sub, prL_apply, prL_apply, hA.mini β hβ, hA'.mini β hβ, sub_zero]
  gauge l hl := by
    have h1 : ∀ x, dvg (A - A') x = dvg A x - dvg A' x := fun x => (dvL x).map_sub A A'
    simp only [h1, sub_mul, sum_sub_distrib, hA.gauge l hl, hA'.gauge l hl, sub_zero]

theorem HH_next (K : GKer M N δ Mc) {h : ℕ} (hh : h < N) (a : Bf M h) : K.HH (h + 1) (Qb N (h + 1) (K.HH h a)) = K.HH h a := by
  have h1 := lan_up (Nat.le_succ h) hh (lan_HH K hh.le a)
  have h2 := lan_HH K (h := h + 1) hh (Qb N (h + 1) (K.HH h a))
  have h3 := lan_sub (h := h + 1) hh h1 h2
  rw [sub_self] at h3
  exact (sub_eq_zero.mp (lan_uniq K hh _ h3)).symm

/-- the Landau form passes to the next height, with the same current. -/
theorem lnd_next (K : GKer M N δ Mc) {h : ℕ} (hh : h < N) (a : Bf M h) (J : Bf M N) (α : Bf M N) (hα : α = K.HH h a - K.DD h J) :
    α = K.HH (h + 1) (Qb N (h + 1) α) - K.DD (h + 1) J := by
  have hh' : h + 1 ≤ N := hh
  have h1 : Qb N (h + 1) α = Qb N (h + 1) (K.HH h a) - (1 / 5 : ℂ) ^ (N - (h + 1)) • SS K h J := by
    rw [hα, DD_split K hh, ← QbL_apply hh', map_sub, map_add, map_smul, QbL_apply, QbL_apply, QbL_apply, Qb_DD K hh', (lan_HH K hh' _).avg, add_zero]
  rw [h1, ← HHL_apply, map_sub, map_smul, HHL_apply, HHL_apply, HH_next K hh, hα, DD_split K hh]
  abel

/-! ## the scalar equations -/

theorem cof {h : ℕ} (hh : h + 1 < N) : (pin (N - (h + 1)) * (1 / 25 : ℝ) ^ (N - (h + 1))) * (1 / 25 * sig (N - (h + 1)) / sig (N - h)) = pin (N - h) * (1 / 25 : ℝ) ^ (N - h) := by
  obtain ⟨k, hk⟩ : ∃ k, N - (h + 1) = k + 1 := ⟨N - h - 2, by omega⟩
  have hk' : N - h = k + 1 + 1 := by omega
  rw [hk, hk']
  have h1 := pin_sig k
  have h2 := pin_sig (k + 1)
  have h3 := (sig_pos (k + 1)).ne'
  rw [mul_div_assoc', div_eq_iff h3]
  calc pin (k + 1) * (1 / 25 : ℝ) ^ (k + 1) * (1 / 25 * sig (k + 1)) = (pin (k + 1) * sig (k + 1)) * (1 / 25 : ℝ) ^ (k + 1 + 1) := by ring
    _ = (pin (k + 1 + 1) * sig (k + 1 + 1)) * (1 / 25 : ℝ) ^ (k + 1 + 1) := by rw [h1, h2]
    _ = _ := by ring

theorem cofC {h : ℕ} (hh : h + 1 < N) : ((pin (N - (h + 1)) * (1 / 25 : ℝ) ^ (N - (h + 1)) : ℝ) : ℂ) * ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) = ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, cof hh]

/-- the residual at the next height. -/
theorem zdn_sub {h : ℕ} (hh : h < N) (α : Bf M N) (ψ : Sc M N) (ζ : Sc M h) (x : Si (side M N)) :
    zdn N h α ψ ζ (prj N (h + 1) x) - mea N (h + 1) α ψ (prj N (h + 1) x) =
      ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) * (Complex.exp (-Complex.I * phs N h α (prj N (h + 1) x)) * (ζ (prj N h x) - mea N h α ψ (prj N h x))) := by
  unfold zdn
  rw [prj_lt hh, add_sub_cancel_left]

theorem res_next {h : ℕ} (hh : h + 1 < N) (α : Bf M N) (ψ : Sc M N) (ζ : Sc M h) (x : Si (side M N)) :
    ((pin (N - (h + 1)) * (1 / 25 : ℝ) ^ (N - (h + 1)) : ℝ) : ℂ) * (Complex.exp (-Complex.I * th N (h + 1) α x) * (zdn N h α ψ ζ (prj N (h + 1) x) - mea N (h + 1) α ψ (prj N (h + 1) x))) =
      ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) * (Complex.exp (-Complex.I * th N h α x) * (ζ (prj N h x) - mea N h α ψ (prj N h x))) := by
  rw [zdn_sub (by omega), ← cofC hh, th_lt (h := h) (by omega), mul_add, Complex.exp_add]; ring

theorem eqS_next [LamR] {h : ℕ} (hh : h + 1 < N) (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) (ζ : Sc M h) (x : Si (side M N)) :
    eqS (h + 1) x₀ α ψ ψ' (zdn N h α ψ ζ) x = eqS h x₀ α ψ ψ' ζ x := by
  have h1 := res_next hh α ψ ζ x
  unfold eqS
  linear_combination (-1 : ℂ) * h1

/-! ## the current -/

/-- the kinetic part, the source of the averages. -/
def kk (F : FF M N) (e : Bo (side M N)) : ℂ :=
  F.ψ' e.1 * Complex.exp (Complex.I * F.α e) * F.ψ (e.1 + ev _ e.2) - F.ψ e.1 * Complex.exp (-Complex.I * F.α e) * F.ψ' (e.1 + ev _ e.2)
def GG (h : ℕ) (F : FF M N) (ζ ζ' : Sc M h) (x : Si (side M N)) : ℂ :=
  (ζ' (prj N h x) - mea N h (-F.α) F.ψ' (prj N h x)) * Complex.exp (Complex.I * th N h F.α x) * F.ψ x - (ζ (prj N h x) - mea N h F.α F.ψ (prj N h x)) * Complex.exp (-Complex.I * th N h F.α x) * F.ψ' x

theorem curJ_pair {h : ℕ} (hh : h ≤ N) (F : FF M N) (ζ ζ' : Sc M h) (β : Bf M N) : ∑ e, curJ h F ζ ζ' e * β e =
    1 / (2 * Complex.I) * ∑ e, kk F e * β e + (pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) / (2 * Complex.I) * ∑ x, th N h β x * GG h F ζ ζ' x := by
  have h1 : ∀ e, curJ h F ζ ζ' e * β e = 1 / (2 * Complex.I) * (kk F e * β e) + (pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) / (2 * Complex.I) * ∑ x, (th N h (Pi.single e 1) x * β e) * GG h F ζ ζ' x := by
    intro e
    have h2 : curJ h F ζ ζ' e = 1 / (2 * Complex.I) * kk F e + (pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) / (2 * Complex.I) * ∑ x, th N h (Pi.single e 1) x * GG h F ζ ζ' x := rfl
    rw [h2, add_mul, mul_assoc, mul_assoc, sum_mul]
    congr 2
    exact sum_congr rfl fun x _ => by ring
  simp only [h1, sum_add_distrib, ← mul_sum]
  rw [sum_comm]
  simp only [← sum_mul, th_sum hh]

theorem GG_next {h : ℕ} (hh : h + 1 < N) (F : FF M N) (ζ ζ' : Sc M h) (x : Si (side M N)) :
    ((pin (N - (h + 1)) * (1 / 25 : ℝ) ^ (N - (h + 1)) : ℝ) : ℂ) * GG (h + 1) F (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') x = ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) * GG h F ζ ζ' x := by
  have h1 := res_next hh F.α F.ψ ζ x
  have h2 := res_next hh (-F.α) F.ψ' ζ' x
  rw [th_neg (h := h + 1) (by omega), th_neg (h := h) (by omega), neg_mul_neg, neg_mul_neg] at h2
  unfold GG
  linear_combination F.ψ x * h2 - F.ψ' x * h1

theorem curJ_next {h : ℕ} (hh : h < N) (F : FF M N) (ζ ζ' : Sc M h) (β : Bf M N) (hβ : Qb N (h + 1) β = 0) :
    ∑ e, curJ h F ζ ζ' e * β e = ∑ e, curJ (h + 1) F (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') e * β e := by
  rcases (show h + 1 ≤ N from hh).eq_or_lt with h1 | h1
  · subst h1
    rw [Qb_self] at hβ
    subst hβ
    simp
  · have h2 : ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) * ∑ x, th N h β x * GG h F ζ ζ' x =
        ((pin (N - (h + 1)) * (1 / 25 : ℝ) ^ (N - (h + 1)) : ℝ) : ℂ) * ∑ x, th N (h + 1) β x * GG (h + 1) F (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') x := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [th_ker hh β hβ, mul_left_comm, ← GG_next h1]; ring
    rw [curJ_pair hh.le, curJ_pair (h := h + 1) hh]
    linear_combination (1 / (2 * Complex.I)) * h2

end

end AlP

open AlP in
/-- **F2.** -/
theorem minF2 [LamR] : MinF2 := by
  intro δ Mc M N h _ hh K x₀ F ζ ζ' a hC
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro hN x
    subst hN
    simp only [zdn, Nat.sub_self, sig, range_zero, sum_empty, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero, mea_self, prj_self, and_self]
  · intro h1 x
    rw [eqS_next h1, eqS_next h1]
    exact hC.sca hh x
  · have h1 := lnd_next K hh a (curJ h F ζ ζ') F.α (funext hC.lnd)
    rw [DD_congr K (h + 1) _ _ (fun β hβ => curJ_next hh F ζ ζ' β hβ)] at h1
    exact congrFun h1

/-! # Part 5 -/

namespace AlP

noncomputable section

attribute [local implicit_reducible] side

variable {M N : ℕ} [NeZero M] {δ Mc : ℝ}

/-! ## the conservation of the current and the variational equation -/

/-- the difference of the two scalar equations is the divergence of the kinetic part plus the source. -/
theorem eqS_diff [LamR] {h : ℕ} (hh : h ≤ N) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (x : Si (side M N)) :
    eqS h x₀ F.α F.ψ F.ψ' ζ x * F.ψ' x - eqS h x₀ (-F.α) F.ψ' F.ψ ζ' x * F.ψ x =
      dvg (kk F) x + ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) * GG h F ζ ζ' x := by
  have h1 : lapA F.α F.ψ x * F.ψ' x - lapA (-F.α) F.ψ' x * F.ψ x = dvg (kk F) x := by
    simp only [lapA, dvg, kk, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun μ _ => ?_
    simp only [sub_add_cancel, Pi.neg_apply, neg_mul_neg]
    rw [show Complex.I * -F.α (x, μ) = -Complex.I * F.α (x, μ) by ring]; ring
  rw [← h1]
  unfold eqS GG
  rw [th_neg hh, neg_mul_neg]
  ring

theorem conserve [LamR] {h : ℕ} (hh : h ≤ N) (K : GKer M N δ Mc) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (a : Bf M h) (hC : Crit K h x₀ F ζ ζ' a) (l : Sc M N) (hl : Mn N h l = 0) :
    ∑ b, curJ h F ζ ζ' b * gr l b = 0 := by
  rcases hh.eq_or_lt with h1 | h1
  · subst h1
    rw [Mn_self] at hl
    subst hl
    simp [gr]
  · rw [curJ_pair hh, parts]
    have h2 : ∀ x, th N h (gr l) x = l x := fun x => by rw [th_gr l x h hh, hl]; simp
    have h3 : ∑ x, l x * dvg (kk F) x + ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) * ∑ x, l x * GG h F ζ ζ' x = 0 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_eq_zero fun x _ => ?_
      have h4 := eqS_diff hh x₀ F ζ ζ' x
      rw [(hC.sca h1 x).1, (hC.sca h1 x).2] at h4
      linear_combination (-l x) * h4
    simp only [h2]
    linear_combination (1 / (2 * Complex.I)) * h3

end

end AlP

open AlP in
/-- **the variational equation.** -/
theorem minWeak [LamR] : MinWeak := by
  intro δ Mc M N h _ hh K x₀ F ζ ζ' a hC
  have hα : F.α = K.HH h a - K.DD h (curJ h F ζ ζ') := funext hC.lnd
  have key : ∀ β, Qb N h β = 0 → prL F.α β + Jp (curJ h F ζ ζ') β = 0 := by
    refine Nat.decreasingInduction' (P := fun i => ∀ β : Bf M N, Qb N i β = 0 → prL F.α β + Jp (curJ h F ζ ζ') β = 0) (fun k hk hhk ih β hβ => ?_) hh (fun β hβ => ?_)
    · obtain ⟨B, l, hB, hl, hq⟩ := dec K hk β hβ
      have h1 := ih _ hq
      have h2 : prL F.α (K.HH (k + 1) B) + Jp (curJ h F ζ ζ') (K.HH (k + 1) B) = 0 := by
        have h3 : prL (K.HH (k + 1) B) (K.HH h a) = 0 := by
          rw [prL_apply]; exact (lan_HH K hh a).mini _ (HH_ker K hk hB.1 h hhk)
        rw [prL_comm, hα, map_sub, h3, DD_pair K hhk hk _ hB, Jp_apply, zero_sub, neg_add_cancel]
      have h4 : prL F.α (gr l) + Jp (curJ h F ζ ζ') (gr l) = 0 := by
        rw [prL_apply, Jp_apply, conserve hh K x₀ F ζ ζ' a hC l (Mn_ker l h hhk hk.le hl), add_zero]
        exact sum_eq_zero fun p _ => by rw [cur_gr, zero_mul]
      rw [map_sub, map_sub, map_sub, map_sub] at h1
      linear_combination h1 + h2 + h4
    · rw [Qb_self] at hβ
      rw [hβ, map_zero, map_zero, add_zero]
  intro β hβ
  rw [← key β hβ, prL_comm, prL_apply, Jp_apply]

open AlP in
/-- the residual of the one-step kernel. -/
theorem rsdEq : RsdEq := by
  intro M N h _ hh α ψ ζ y
  obtain ⟨k, hk⟩ : ∃ k, N - h = k + 1 := ⟨N - h - 1, by omega⟩
  have hk' : N - (h + 1) = k := by omega
  set q : ℂ := ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) with hq
  have h1 : ∀ t : Offs, Complex.exp (Complex.I * phs N h α (pt (n := side M h) y t)) * zdn N h α ψ ζ (pt (n := side M h) y t) =
      Complex.exp (Complex.I * phs N h α (pt (n := side M h) y t)) * mea N (h + 1) α ψ (pt (n := side M h) y t) + q * (ζ y - mea N h α ψ y) := by
    intro t
    unfold zdn
    rw [AvP.bl_pt (n := side M h) y t, ← hq]
    have h2 : Complex.exp (Complex.I * phs N h α (pt (n := side M h) y t)) * Complex.exp (-Complex.I * phs N h α (pt (n := side M h) y t)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (q * (ζ y - mea N h α ψ y)) * h2
  have h3 : 1 - q = ((1 / sig (N - h) : ℝ) : ℂ) := by
    rw [hq, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    rw [hk, hk']
    have h4 := (sig_pos k).ne'
    have h5 := sig_succ k
    field_simp
    linarith
  unfold rsd
  simp only [h1, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_offs]
  rw [mul_add, ← mea_lt hh, ← h3]
  ring

/-! # Part 6 -/

namespace AlP

noncomputable section

attribute [local implicit_reducible] side

/-! ## the averages of links `exp(i A)` -/

theorem run_exp {m : ℕ} (A : Bo m → ℂ) (x : Si m) (μ : Fin 3) (s : ℕ) :
    run (fun b => Complex.exp (Complex.I * A b)) x μ s = Complex.exp (Complex.I * ∑ j ∈ range s, A (x + j • ev m μ, μ)) := by
  rw [mul_sum, Complex.exp_sum]; rfl

theorem trans_exp {n : ℕ} (A : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) :
    trans (fun b => Complex.exp (Complex.I * A b)) y t = Complex.exp (Complex.I * treeS A y t) := by
  unfold trans treeS
  rw [run_exp, run_exp, run_exp, mul_add, mul_add, Complex.exp_add, Complex.exp_add]

theorem lnb_exp {w : ℂ} (h3 : ‖w‖ < 3) : lnb (Complex.exp (Complex.I * w)) = Complex.I * w := by
  have h1 : (Complex.I * w).im = w.re := by simp
  have h2 : |w.re| < 3 := (Complex.abs_re_le_norm w).trans_lt h3
  have h4 := abs_lt.mp h2
  have h5 := Real.pi_gt_three
  have h6 : Complex.log (Complex.exp (Complex.I * w)) = Complex.I * w := Complex.log_exp (by rw [h1]; linarith) (by rw [h1]; linarith)
  have h7 : (Complex.exp (Complex.I * w)).arg = w.re := by rw [← Complex.log_im, h6, h1]
  unfold lnb
  rw [ite_eq_right (by rw [h7]; linarith), h6]

/-- real fields. -/
theorem sum_im {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i, (f i).im = 0) : (∑ i ∈ s, f i).im = 0 := by
  rw [Complex.im_sum]; exact sum_eq_zero fun i _ => h i

theorem treeS_im {n : ℕ} (A : Bo (5 * n) → ℂ) (hA : ∀ b, (A b).im = 0) (y : Si n) (t : Offs) : (treeS A y t).im = 0 := by
  unfold treeS
  rw [Complex.add_im, Complex.add_im, sum_im _ _ fun _ => hA _, sum_im _ _ fun _ => hA _, sum_im _ _ fun _ => hA _]; simp

/-- the mean of the path sums over a block. -/
def tm {n : ℕ} (A : Bo (5 * n) → ℂ) (y : Si n) : ℂ := (1 / 125 : ℂ) * ∑ t : Offs, treeS A y t

theorem tm_re {n : ℕ} (A : Bo (5 * n) → ℂ) (hA : ∀ b, (A b).im = 0) (y : Si n) : ((tm A y).re : ℂ) = tm A y := by
  refine Complex.ext (by simp) ?_
  have h1 : ((1 / 125 : ℂ)).im = 0 := by norm_num
  rw [Complex.ofReal_im, tm, Complex.mul_im, sum_im _ _ fun t => treeS_im A hA y t, h1]; simp

theorem avu_exp {n : ℕ} (A : Bo (5 * n) → ℂ) (b : Bo n)
    (H : ∀ t : Offs, ‖treeS A b.1 t + ∑ s ∈ range 5, A (pt b.1 t + s • ev _ b.2, b.2) - treeS A (b.1 + ev _ b.2) t - ∑ s ∈ range 5, A (corner b.1 + s • ev _ b.2, b.2)‖ < 3) :
    avu (fun b => Complex.exp (Complex.I * A b)) b = Complex.exp (Complex.I * (5 * qbar A b + tm A b.1 - tm A (b.1 + ev _ b.2))) := by
  have h1 : ∀ t : Offs, lnb (loop (fun b => Complex.exp (Complex.I * A b)) b t) =
      Complex.I * (treeS A b.1 t + ∑ s ∈ range 5, A (pt b.1 t + s • ev _ b.2, b.2) - treeS A (b.1 + ev _ b.2) t - ∑ s ∈ range 5, A (corner b.1 + s • ev _ b.2, b.2)) := by
    intro t
    rw [← lnb_exp (H t)]
    congr 1
    unfold loop
    rw [trans_exp, trans_exp, run_exp, run_exp, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  unfold avu
  simp only [h1]
  rw [run_exp, ← Complex.exp_add]
  congr 1
  rw [← mul_sum]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_offs, tm, qbar]
  ring

/-- the links `exp(i A)` after a gauge transformation. -/
theorem gu_exp {m : ℕ} (A : Bo m → ℂ) (l : Si m → ℝ) :
    (fun b : Bo m => Complex.exp (Complex.I * (A b + l b.1 - l (b.1 + ev _ b.2)))) = gu (fun x => Complex.exp (Complex.I * l x)) (fun b => Complex.exp (Complex.I * A b)) := by
  funext b
  simp only [gu]
  rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- the gauge function of the next lattice. -/
def lnx {n : ℕ} (A : Bo (5 * n) → ℂ) (l : Si (5 * n) → ℝ) (y : Si n) : ℝ := l (corner y) + (tm A y).re

theorem avu_step {n : ℕ} [NeZero n] (A : Bo (5 * n) → ℂ) (hA : ∀ b, (A b).im = 0) (l : Si (5 * n) → ℝ) (b : Bo n)
    (H : ∀ t : Offs, ‖treeS A b.1 t + ∑ s ∈ range 5, A (pt b.1 t + s • ev _ b.2, b.2) - treeS A (b.1 + ev _ b.2) t - ∑ s ∈ range 5, A (corner b.1 + s • ev _ b.2, b.2)‖ < 3) :
    avu (fun b => Complex.exp (Complex.I * (A b + l b.1 - l (b.1 + ev _ b.2)))) b = Complex.exp (Complex.I * (5 * qbar A b + lnx A l b.1 - lnx A l (b.1 + ev _ b.2))) := by
  rw [gu_exp, AvP.avu_gu (fun x => Complex.exp_ne_zero _) (fun x => Complex.exp_ne_zero _), avu_exp A b H, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  simp only [lnx, Complex.ofReal_add, tm_re A hA]
  congr 1; ring

theorem trans_step' {n : ℕ} [NeZero n] (A : Bo (5 * n) → ℂ) (hA : ∀ b, (A b).im = 0) (l : Si (5 * n) → ℝ) (x : Si (5 * n)) :
    trans (fun b => Complex.exp (Complex.I * (A b + l b.1 - l (b.1 + ev _ b.2)))) (bl x) (off x) = Complex.exp (Complex.I * (tw A x + lnx A l (bl x) - l x)) := by
  rw [gu_exp, AvP.trans_gu (fun x => Complex.exp_ne_zero _), trans_exp, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, AvP.pt_bl_off]
  simp only [lnx, Complex.ofReal_add, tm_re A hA]
  simp only [tw, tm]
  congr 1; ring

/-! ## all heights -/

variable {M N : ℕ} [NeZero M]

theorem Qb_im (α : Bf M N) (hα : ∀ b, (α b).im = 0) : ∀ h, h ≤ N → ∀ b, (Qb N h α b).im = 0 := by
  refine down (by rw [Qb_self]; exact hα) fun h hh ih b => ?_
  have h1 : ((1 / 625 : ℂ)).im = 0 := by norm_num
  rw [Qb_lt hh, qbar, Complex.mul_im, sum_im _ _ fun t => sum_im _ _ fun s => ih _, h1]; simp

/-- the angles of the averages, the gauge functions of all heights. -/
def An (N : ℕ) (α : Bf M N) (i : ℕ) : Bf M i := fun b => (5 : ℂ) ^ (N - i) * Qb N i α b
def lm (N : ℕ) (α : Bf M N) (i : ℕ) : Si (side M i) → ℝ :=
  desc (F := fun i => Si (side M i) → ℝ) (fun i l => lnx (n := side M i) (An N α (i + 1)) l) N (fun _ _ => 0) i

theorem lm_lt (α : Bf M N) {i : ℕ} (hi : i < N) : lm N α i = lnx (n := side M i) (An N α (i + 1)) (lm N α (i + 1)) := desc_lt _ N _ hi
theorem lm_self (α : Bf M N) : lm N α N = fun _ => 0 := by unfold lm; rw [desc_ge _ _ _ (lt_irrefl N)]

theorem An_im (α : Bf M N) (hα : ∀ b, (α b).im = 0) (i : ℕ) (hi : i ≤ N) (b : Bo (side M i)) : (An N α i b).im = 0 := by
  have h1 : ((5 : ℂ) ^ (N - i)).im = 0 := by
    rw [show (5 : ℂ) ^ (N - i) = (((5 : ℝ) ^ (N - i) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  rw [An, Complex.mul_im, Qb_im α hα i hi b, h1]; simp

theorem An_smul (α : Bf M N) (i : ℕ) : An N α i = (5 : ℂ) ^ (N - i) • Qb N i α := by
  funext b; rw [Pi.smul_apply, smul_eq_mul, An]

theorem treeS_An (α : Bf M N) (i : ℕ) (y : Si (side M i)) (t : Offs) : treeS (n := side M i) (An N α (i + 1)) y t = (5 : ℂ) ^ (N - (i + 1)) * treeS (n := side M i) (Qb N (i + 1) α) y t := by
  rw [An_smul]
  have h1 := (treeL (n := side M i) y t).map_smul ((5 : ℂ) ^ (N - (i + 1))) (Qb N (i + 1) α)
  rw [smul_eq_mul] at h1
  exact h1

theorem tw_An (α : Bf M N) (i : ℕ) (x : Si (side M (i + 1))) : tw (n := side M i) (An N α (i + 1)) x = phs N i α x := by
  rw [An_smul, phs, ← twL_apply, ← twL_apply, map_smul, smul_eq_mul]

theorem qbar_An (α : Bf M N) {i : ℕ} (hi : i < N) (b : Bo (side M i)) : 5 * qbar (n := side M i) (An N α (i + 1)) b = An N α i b := by
  have h1 := congrFun ((qbarL (side M i)).map_smul ((5 : ℂ) ^ (N - (i + 1))) (Qb N (i + 1) α)) b
  rw [Pi.smul_apply, smul_eq_mul] at h1
  have h2 : qbar (n := side M i) (An N α (i + 1)) b = (5 : ℂ) ^ (N - (i + 1)) * qbar (n := side M i) (Qb N (i + 1) α) b := by rw [An_smul]; exact h1
  have e : N - i = N - (i + 1) + 1 := by omega
  rw [h2, An, Qb_lt hi, e, pow_succ]; ring

theorem avU_lt (u : Bf M N) {i : ℕ} (hi : i < N) : avU N u i = avu (n := side M i) (avU N u (i + 1)) := desc_lt _ N _ hi
theorem avU_self (u : Bf M N) : avU N u N = u := by
  unfold avU; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Bf M i) N u

theorem avU_eq (α : Bf M N) (hα : ∀ b, (α b).im = 0)
    (H : ∀ i, i < N → ∀ (b : Bo (side M i)) (t : Offs), ‖(5 : ℂ) ^ (N - (i + 1)) * (treeS (n := side M i) (Qb N (i + 1) α) b.1 t + ∑ s ∈ range 5, Qb N (i + 1) α (pt (n := side M i) b.1 t + s • ev _ b.2, b.2) -
      treeS (n := side M i) (Qb N (i + 1) α) (b.1 + ev _ b.2) t - ∑ s ∈ range 5, Qb N (i + 1) α (corner (n := side M i) b.1 + s • ev _ b.2, b.2))‖ < 3) :
    ∀ i, i ≤ N → avU N (fun b => Complex.exp (Complex.I * α b)) i = fun b => Complex.exp (Complex.I * (An N α i b + lm N α i b.1 - lm N α i (b.1 + ev _ b.2))) := by
  refine down ?_ ?_
  · rw [avU_self]
    funext b
    simp [An, Qb_self, lm_self]
  · intro i hi ih
    rw [avU_lt _ hi, ih, lm_lt α hi]
    funext b
    have h1 := avu_step (n := side M i) (An N α (i + 1)) (An_im α hα (i + 1) hi) (lm N α (i + 1)) b (fun t => by
      have h2 := H i hi b t
      rw [treeS_An, treeS_An]
      simp only [An, ← mul_sum]
      rw [← mul_add, ← mul_sub, ← mul_sub]
      exact h2)
    rw [← qbar_An α hi b]
    exact h1

theorem trC_eq (α : Bf M N) (hα : ∀ b, (α b).im = 0)
    (H : ∀ i, i ≤ N → avU N (fun b => Complex.exp (Complex.I * α b)) i = fun b => Complex.exp (Complex.I * (An N α i b + lm N α i b.1 - lm N α i (b.1 + ev _ b.2)))) (x : Si (side M N)) :
    ∀ h, h ≤ N → trC N h (fun b => Complex.exp (Complex.I * α b)) x = Complex.exp (Complex.I * (th N h α x + lm N α h (prj N h x))) := by
  refine down ?_ ?_
  · simp [trC, th_self, lm_self]
  · intro h hh ih
    have h1 : trC N h (fun b => Complex.exp (Complex.I * α b)) x =
        trans (n := side M h) (avU N (fun b => Complex.exp (Complex.I * α b)) (h + 1)) (bl (n := side M h) (prj N (h + 1) x)) (off (n := side M h) (prj N (h + 1) x)) * trC N (h + 1) (fun b => Complex.exp (Complex.I * α b)) x := by
      unfold trC; rw [prod_eq_prod_Ico_succ_bot hh]
    have h2 := trans_step' (n := side M h) (An N α (h + 1)) (An_im α hα (h + 1) hh) (lm N α (h + 1)) (prj N (h + 1) x)
    rw [h1, ih, H (h + 1) hh]
    refine Eq.trans (congrArg₂ (· * ·) h2 rfl) ?_
    rw [← Complex.exp_add, tw_An, th_lt hh, prj_lt hh, lm_lt α hh]
    congr 1; ring

end

end AlP

open AlP in
/-- **the averages in the angle variables.** -/
theorem hatLinks : HatLinks := by
  intro M N _ α hα H
  have h1 := avU_eq α hα H
  exact ⟨lm N α, fun x => by rw [lm_self], fun i hi b => by rw [h1 i hi]; rfl, fun h hh x => trC_eq α hα h1 x h hh⟩

end PaperLean

#print axioms PaperLean.minF2
#print axioms PaperLean.minWeak
#print axioms PaperLean.rsdEq
#print axioms PaperLean.hatLinks
