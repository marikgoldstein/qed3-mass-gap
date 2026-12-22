import PaperUnG
import PaperUnL2

/-!
# `CoerOf : Bub0 → PoiT → QbF → Coer`, the coercivity (C1), PROVED

Proof on paper: Lemma C.6 (iii) of the paper; here without faces of cubes. `s = 5^(N-h)`, `L' f = lapS h f + mnS h f ∘ prj` (`Lop`), `z = mnS h f` with `L' f = d*A`.
1. `idI`   : `∑_ν ‖D_ν A‖² = ‖dA‖² + ‖d*A‖²` (summation by parts on the torus).
2. `lop_surj` : `L'` is symmetric (`lop_form`) and injective (`PoiT`, `QbF`), hence onto. `step2` : `‖d*A‖² ≤ ‖Δ lam0‖² + (K+1)² |z|²`, `K` the constant of `Bub0`:
   `r = d*A - lapS lam0` has `L' r = w ∘ prj` (`lapS r` minus its block mean is orthogonal to itself), `‖r‖² = ⟨w, z⟩`, `|w| ≤ (K+1) ‖r‖`.
3. `step3` : `|z|² ≤ |QA|² + ‖dA‖²`. `A' = A - ∇f` has `dA' = dA`, `d*A' = z ∘ prj`, `QA' = QA - ∇z`. `flux` replaces the divergence theorem: a line of `s` bonds
   crosses from its cube to the next one exactly once (`prj_step`), so `⟨z ∘ prj, d*A'⟩` is the mean over the lines of `∇z` times the value of `A'` at the crossing;
   that value differs from the mean of `A'` over the line by at most the variation along the line (`line`), so `⟨z ∘ prj, d*A'⟩ ≤ ⟨∇z, QA'⟩ + ½|∇z|² + ½‖∇A'‖²`
   (the constant `C₀²` of the paper is 1 here, below the 2 that is needed).
4. `coerOf` : the sum, and `PoiT` for each component. The constant is `(c+1)((K+1)² + 2)`, `c` that of `PoiT`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

namespace CoerP

/-! ## sums over a torus -/

section Torus
variable {n : ℕ} [NeZero n]

theorem sumT (e : Si n) (f : Si n → ℝ) : ∑ x, f (x + e) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight e) f
theorem sumM (e : Si n) (f : Si n → ℝ) : ∑ x, f (x - e) = ∑ x, f x := Equiv.sum_comp (Equiv.subRight e) f

theorem dd (a b : Si n → ℝ) (e f : Si n) :
    ∑ x, (a (x - e) - a x) * (b (x - f) - b x) = ∑ x, (a (x + f) - a x) * (b (x + e) - b x) := by
  have h1 : ∑ x, a (x + f) * b (x + e) = ∑ x, a (x - e) * b (x - f) := by
    rw [← sumM (e + f)]
    refine sum_congr rfl fun x _ => ?_
    rw [show x - (e + f) + f = x - e by abel, show x - (e + f) + e = x - f by abel]
  have h2 : ∑ x, a x * b (x + e) = ∑ x, a (x - e) * b x := by
    rw [← sumM e]; simp
  have h3 : ∑ x, a (x + f) * b x = ∑ x, a x * b (x - f) := by
    rw [← sumM f]; simp
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  linarith

theorem lap1 (f g : Si n → ℝ) (e : Si n) :
    ∑ x, f x * (2 * g x - g (x + e) - g (x - e)) = ∑ x, (f (x + e) - f x) * (g (x + e) - g x) := by
  have h1 : ∑ x, f (x + e) * g (x + e) = ∑ x, f x * g x := sumT e fun x => f x * g x
  have h2 : ∑ x, f (x + e) * g x = ∑ x, f x * g (x - e) := by
    rw [← sumM e]; simp
  have h3 : ∑ x, f x * (2 * g x - g (x + e) - g (x - e)) = 2 * ∑ x, f x * g x - ∑ x, f x * g (x + e) - ∑ x, f x * g (x - e) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h3]
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  linarith

theorem div1 (f a : Si n → ℝ) (e : Si n) : ∑ x, f x * (a (x - e) - a x) = ∑ x, (f (x + e) - f x) * a x := by
  have h2 : ∑ x, f (x + e) * a x = ∑ x, f x * a (x - e) := by
    rw [← sumM e]; simp
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  linarith

end Torus

theorem sum_dir2 (g : Fin 3 → Fin 3 → ℝ) : ∑ d : HiggsIF.Dir2, g d.1.1 d.1.2 = g 0 1 + g 0 2 + g 1 2 := by
  have h : (univ : Finset HiggsIF.Dir2) = {HiggsIF.d01, HiggsIF.d02, HiggsIF.d12} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [HiggsIF.d01, HiggsIF.d02, HiggsIF.d12, add_assoc]

section Id
variable {M N : ℕ} [NeZero M] (h : ℕ)

theorem lap_ibp (f g : Si (side M N) → ℝ) : ∑ x, f x * lapS h g x = ∑ ν, ∑ x, Dn h ν f x * Dn h ν g x := by
  have h25 : (25 : ℝ) ^ (N - h) = 5 ^ (N - h) * 5 ^ (N - h) := by rw [← mul_pow]; norm_num
  calc ∑ x, f x * lapS h g x = (25 : ℝ) ^ (N - h) * ∑ ν : Fin 3, ∑ x, f x * (2 * g x - g (x + ev _ ν) - g (x - ev _ ν)) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        unfold lapS
        rw [← mul_sum]; ring
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun ν _ => ?_
        rw [lap1, mul_sum, h25]
        exact sum_congr rfl fun x _ => by unfold Dn; ring

theorem div_ibp (f : Si (side M N) → ℝ) (A : Bo (side M N) → ℝ) : ∑ x, f x * divr h A x = ∑ μ, ∑ x, Dn h μ f x * A (x, μ) := by
  calc ∑ x, f x * divr h A x = (5 : ℝ) ^ (N - h) * ∑ μ : Fin 3, ∑ x, f x * (A (x - ev _ μ, μ) - A (x, μ)) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        unfold divr
        rw [← mul_sum]; ring
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun μ _ => ?_
        rw [div1 f (fun x => A (x, μ)), mul_sum]
        exact sum_congr rfl fun x _ => by unfold Dn; ring

/-- **(I)** `∑_ν ‖D_ν A‖² = ‖dA‖² + ‖d*A‖²`; `P μ ν = ∑ (D_ν A_μ) (D_μ A_ν)`, `Q μ ν = ∑ (D_ν A_μ)²`, without the factor. -/
theorem idI (A : Bo (side M N) → ℝ) : ∑ ν, ∑ b, DnB h ν A b ^ 2 = ∑ p, curr h A p ^ 2 + ∑ x, divr h A x ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → Fin 3 → ℝ, ∀ μ ν, P μ ν = ∑ x, (A (x + ev _ ν, μ) - A (x, μ)) * (A (x + ev _ μ, ν) - A (x, ν)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → Fin 3 → ℝ, ∀ μ ν, Q μ ν = ∑ x, (A (x + ev _ ν, μ) - A (x, μ)) ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hPQ : ∀ μ, P μ μ = Q μ μ := fun μ => by rw [hP, hQ]; exact sum_congr rfl fun x _ => by ring
  have hPs : ∀ μ ν, P μ ν = P ν μ := fun μ ν => by rw [hP, hP]; exact sum_congr rfl fun x _ => by ring
  have h1 : ∑ ν, ∑ b, DnB h ν A b ^ 2 = ((5 : ℝ) ^ (N - h)) ^ 2 * ∑ ν, ∑ μ, Q μ ν := by
    rw [mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_prod_type_right, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [hQ, mul_sum]
    exact sum_congr rfl fun x _ => by unfold DnB; ring
  have h2 : ∑ x, divr h A x ^ 2 = ((5 : ℝ) ^ (N - h)) ^ 2 * ∑ μ, ∑ ν, P μ ν := by
    have e1 : ∀ x, divr h A x ^ 2 = ((5 : ℝ) ^ (N - h)) ^ 2 * ∑ μ : Fin 3, ∑ ν : Fin 3, (A (x - ev _ μ, μ) - A (x, μ)) * (A (x - ev _ ν, ν) - A (x, ν)) := by
      intro x
      unfold divr
      rw [mul_pow, sq (∑ μ : Fin 3, _), Finset.sum_mul_sum]
    rw [sum_congr rfl fun x _ => e1 x, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [hP]
    exact dd (fun x => A (x, μ)) (fun x => A (x, ν)) (ev _ μ) (ev _ ν)
  have h3 : ∑ p, curr h A p ^ 2 = ((5 : ℝ) ^ (N - h)) ^ 2 * ((Q 1 0 + Q 0 1 - 2 * P 0 1) + (Q 2 0 + Q 0 2 - 2 * P 0 2) + (Q 2 1 + Q 1 2 - 2 * P 1 2)) := by
    rw [Fintype.sum_prod_type_right, ← sum_dir2 fun μ ν => Q ν μ + Q μ ν - 2 * P μ ν, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [hP, hQ, hQ, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun x _ => by unfold curr; ring
  rw [h1, h2, h3, ← mul_add]
  congr 1
  simp only [Fin.sum_univ_three, hPQ]
  rw [hPs 1 0, hPs 2 0, hPs 2 1]
  ring

end Id

/-! ## the block mean -/

section Mean
variable {M N : ℕ} [NeZero M] {h : ℕ}

theorem wt_pos (N h : ℕ) : 0 < wt N h := by unfold wt; positivity

/-- the block mean and the pull back from the unit lattice are adjoint. -/
theorem mn_pair (f : Si (side M N) → ℝ) (u : Si (side M h) → ℝ) : ∑ y, mnS h f y * u y = wt N h * ∑ x, f x * u (prj N h x) := by
  rw [← Finset.sum_fiberwise univ (fun x : Si (side M N) => prj N h x) (fun x => f x * u (prj N h x)), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold mnS wt
  rw [mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

theorem mn_prj (hh : h ≤ N) (u : Si (side M h) → ℝ) : mnS h (fun x : Si (side M N) => u (prj N h x)) = u := by
  funext y
  unfold mnS
  have h0 : ∀ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), u (prj N h x) = u y := fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [sum_congr rfl h0, sum_const, nsmul_eq_mul]
  have h1 : ((univ.filter fun x : Si (side M N) => prj N h x = y).card : ℝ) = ((5 ^ (N - h) : ℕ) : ℝ) ^ 3 := by
    have h2 := Balaban.card_blockFibre (d := 3) (N := 5 ^ (N - h)) (m := side M h) ((Unc.L2P.side_sub hh).trans (mul_comm _ _)) y
    rw [← Unc.L2P.fib_eq hh] at h2
    rw [← Nat.cast_pow, ← h2]
  rw [h1, Unc.L2P.pow_cast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem prj_sq (hh : h ≤ N) (u : Si (side M h) → ℝ) : wt N h * ∑ x : Si (side M N), u (prj N h x) ^ 2 = ∑ y, u y ^ 2 := by
  have h1 := mn_pair (N := N) (fun x => u (prj N h x)) u
  rw [mn_prj hh] at h1
  simp only [sq]
  exact h1.symm

theorem mn_sq (hh : h ≤ N) (f : Si (side M N) → ℝ) : ∑ y, mnS h f y ^ 2 ≤ nS N h f := by
  have h1 := mn_pair f (mnS h f)
  have h2 := prj_sq (N := N) hh (mnS h f)
  have h3 : 0 ≤ wt N h * ∑ x, (f x - mnS h f (prj N h x)) ^ 2 := mul_nonneg (wt_pos N h).le (sum_nonneg fun x _ => sq_nonneg _)
  have h4 : ∑ x, (f x - mnS h f (prj N h x)) ^ 2 = ∑ x, f x ^ 2 - 2 * ∑ x, f x * mnS h f (prj N h x) + ∑ x, mnS h f (prj N h x) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h5 : ∑ y, mnS h f y ^ 2 = ∑ y, mnS h f y * mnS h f y := sum_congr rfl fun y _ => sq _
  rw [h4, mul_add, mul_sub, h2] at h3
  unfold nS
  linarith

end Mean


section Op
variable {M N : ℕ} [NeZero M] (h : ℕ)

/-- `L' = -Δ + Q'*Q'`. -/
def Lop (f : Si (side M N) → ℝ) (x : Si (side M N)) : ℝ := lapS h f x + mnS h f (prj N h x)

theorem mnS_add (f g : Si (side M N) → ℝ) (y : Si (side M h)) : mnS h (f + g) y = mnS h f y + mnS h g y := by
  unfold mnS
  rw [← mul_add, ← sum_add_distrib]
  rfl

theorem mnS_smul (c : ℝ) (f : Si (side M N) → ℝ) (y : Si (side M h)) : mnS h (c • f) y = c * mnS h f y := by
  unfold mnS
  rw [mul_left_comm, mul_sum _ _ c]
  rfl

theorem mnS_sub (f g : Si (side M N) → ℝ) (y : Si (side M h)) : mnS h (fun x => f x - g x) y = mnS h f y - mnS h g y := by
  unfold mnS
  rw [← mul_sub, ← sum_sub_distrib]

def LopL : (Si (side M N) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ) where
  toFun := Lop h
  map_add' f g := by
    funext x
    show Lop h (f + g) x = Lop h f x + Lop h g x
    unfold Lop
    rw [mnS_add]
    unfold lapS
    have : ∑ ν : Fin 3, (2 * (f + g) x - (f + g) (x + ev _ ν) - (f + g) (x - ev _ ν)) =
        ∑ ν : Fin 3, (2 * f x - f (x + ev _ ν) - f (x - ev _ ν)) + ∑ ν : Fin 3, (2 * g x - g (x + ev _ ν) - g (x - ev _ ν)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun ν _ => by simp only [Pi.add_apply]; ring
    rw [this]; ring
  map_smul' c f := by
    funext x
    show Lop h (c • f) x = c * Lop h f x
    unfold Lop
    rw [mnS_smul]
    unfold lapS
    have : ∑ ν : Fin 3, (2 * (c • f) x - (c • f) (x + ev _ ν) - (c • f) (x - ev _ ν)) = c * ∑ ν : Fin 3, (2 * f x - f (x + ev _ ν) - f (x - ev _ ν)) := by
      rw [mul_sum]
      exact sum_congr rfl fun ν _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; ring

theorem lop_form (f g : Si (side M N) → ℝ) :
    wt N h * ∑ x, f x * Lop h g x = wt N h * ∑ ν, ∑ x, Dn h ν f x * Dn h ν g x + ∑ y, mnS h f y * mnS h g y := by
  rw [mn_pair, ← lap_ibp, ← mul_add, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by unfold Lop; ring

theorem lop_symm (f g : Si (side M N) → ℝ) : ∑ x, f x * Lop h g x = ∑ x, Lop h f x * g x := by
  have h1 := lop_form h f g
  have h2 := lop_form h g f
  have h3 : ∑ ν, ∑ x, Dn h ν f x * Dn h ν g x = ∑ ν, ∑ x, Dn h ν g x * Dn h ν f x :=
    sum_congr rfl fun ν _ => sum_congr rfl fun x _ => mul_comm _ _
  have h4 : ∑ y, mnS h f y * mnS h g y = ∑ y, mnS h g y * mnS h f y := sum_congr rfl fun y _ => mul_comm _ _
  rw [h3, h4, ← h2] at h1
  rw [mul_left_cancel₀ (wt_pos N h).ne' h1]
  exact sum_congr rfl fun x _ => mul_comm _ _

theorem lapS_symm (f g : Si (side M N) → ℝ) : ∑ x, f x * lapS h g x = ∑ x, lapS h f x * g x := by
  rw [lap_ibp, sum_congr rfl fun x _ => mul_comm (lapS h f x) (g x), lap_ibp]
  exact sum_congr rfl fun ν _ => sum_congr rfl fun x _ => mul_comm _ _

variable {h}

theorem nS_nonneg (N h : ℕ) {ι : Type} [Fintype ι] (f : ι → ℝ) : 0 ≤ nS N h f := mul_nonneg (wt_pos N h).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem nS_zero {N h : ℕ} {ι : Type} [Fintype ι] {f : ι → ℝ} (h0 : nS N h f ≤ 0) (x : ι) : f x = 0 := by
  have h1 : ∑ x, f x ^ 2 ≤ 0 := by
    by_contra hc
    exact absurd h0 (not_le.2 (mul_pos (wt_pos N h) (not_le.1 hc)))
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 (le_antisymm h1 (sum_nonneg fun _ _ => sq_nonneg _)) x (mem_univ x)
  exact pow_eq_zero_iff two_ne_zero |>.1 h2

theorem dn_zero {ν : Fin 3} {f : Si (side M N) → ℝ} (h0 : ∀ x, Dn h ν f x = 0) (x : Si (side M N)) (j : ℕ) : f (x + j • ev _ ν) = f x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h0 (x + j • ev _ ν)
    unfold Dn at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    rw [succ_nsmul, ← add_assoc]
    linarith

theorem lop_inj (hQ : QbF) (hP : PoiT) (hh : h ≤ N) {f : Si (side M N) → ℝ} (h0 : ∀ x, Lop h f x = 0) : f = 0 := by
  obtain ⟨c, _, hc⟩ := hP
  have h1 := lop_form h f f
  rw [sum_eq_zero fun x _ => by rw [h0 x, mul_zero], mul_zero] at h1
  have h2 : ∀ ν, 0 ≤ nS N h (Dn h ν f) := fun ν => nS_nonneg _ _ _
  have h3 : ∑ ν, nS N h (Dn h ν f) = wt N h * ∑ ν, ∑ x, Dn h ν f x * Dn h ν f x := by
    rw [mul_sum]
    exact sum_congr rfl fun ν _ => by unfold nS; simp only [sq]
  have h4 : 0 ≤ ∑ y, mnS h f y * mnS h f y := sum_nonneg fun y _ => mul_self_nonneg _
  have h5 : 0 ≤ ∑ ν, nS N h (Dn h ν f) := sum_nonneg fun ν _ => h2 ν
  have h6 : ∑ ν, nS N h (Dn h ν f) = 0 := by linarith
  have h7 : ∑ y, mnS h f y * mnS h f y = 0 := by linarith
  have h8 : ∀ ν x, Dn h ν f x = 0 := fun ν x => nS_zero (((sum_eq_zero_iff_of_nonneg fun ν _ => h2 ν).1 h6 ν (mem_univ ν)).le) x
  have h9 : ∀ y, mnS h f y = 0 := fun y => mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg _).1 h7 y (mem_univ y))
  have h10 : ∀ y : Si (side M h), wt N h * ∑ x, tent h 0 y x * f x = 0 := by
    intro y
    have e1 := (hQ M N h hh).1 (fun b => f b.1) y 0
    have e2 := (hQ M N h hh).2.1 (fun b => f b.1) y 0
    rw [← e1, e2, ← h9 y]
    unfold mnS wt
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have e3 : ∑ j ∈ range (5 ^ (N - h)), f (x + j • ev _ 0) = 5 ^ (N - h) * f x := by
      rw [sum_congr rfl fun j _ => dn_zero (h8 0) x j, sum_const, card_range, nsmul_eq_mul]
      push_cast; rfl
    show (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), f (x + j • ev _ 0) = f x
    rw [e3, ← mul_assoc, ← mul_pow]
    norm_num
  have h11 := hc M N h hh 0 f
  rw [h6, sum_eq_zero fun y _ => by rw [h10 y, zero_pow two_ne_zero], add_zero, mul_zero] at h11
  funext x
  exact nS_zero h11 x

theorem lop_surj (hQ : QbF) (hP : PoiT) (hh : h ≤ N) (g : Si (side M N) → ℝ) : ∃ f : Si (side M N) → ℝ, ∀ x, Lop h f x = g x := by
  have h1 : Function.Injective (LopL (M := M) (N := N) h) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun f hf => lop_inj hQ hP hh fun x => congrFun hf x
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.1 h1) g
  exact ⟨f, fun x => congrFun hf x⟩

/-! ## step 2 : the part of `d*A` orthogonal to the range of the constrained Laplacian -/

/-- `‖d*A‖² ≤ ‖Δ lam0‖² + (K+1)² |z|²`. -/
theorem step2 {K : ℝ} (hK : 0 < K) (hh : h ≤ N)
    (hB : ∀ l : Si (side M h) → ℝ, ∃ ψ : Si (side M N) → ℝ, mnS h ψ = l ∧ ∑ ν, nS N h (Dn h ν ψ) + nS N h ψ ≤ K * ∑ y, l y ^ 2)
    (g lam0 lam' : Si (side M N) → ℝ) (h0 : mnS h lam0 = 0)
    (ho : ∀ lam : Si (side M N) → ℝ, mnS h lam = 0 → ∑ x, (g x - lapS h lam0 x) * lapS h lam x = 0) (hl : ∀ x, Lop h lam' x = g x) :
    nS N h g ≤ nS N h (lapS h lam0) + (K + 1) ^ 2 * ∑ y, mnS h lam' y ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : Si (side M N) → ℝ, ∀ x, r x = g x - lapS h lam0 x := ⟨_, fun _ => rfl⟩
  have hw := wt_pos N h
  have ho' : ∀ lam : Si (side M N) → ℝ, mnS h lam = 0 → ∑ x, r x * lapS h lam x = 0 := fun lam hlam => by
    rw [← ho lam hlam]; exact sum_congr rfl fun x _ => by rw [hr]
  -- `lapS r` is constant on the cubes
  obtain ⟨m, hm⟩ : ∃ m : Si (side M h) → ℝ, m = mnS h (lapS h r) := ⟨_, rfl⟩
  have h1 : ∀ x, lapS h r x = m (prj N h x) := by
    have e0 : mnS h (fun x => lapS h r x - m (prj N h x)) = 0 := by
      funext y
      rw [mnS_sub, mn_prj hh, hm]; simp
    have e1 := ho' _ e0
    rw [lapS_symm] at e1
    have e2 : wt N h * ∑ x, (lapS h r x - m (prj N h x)) * m (prj N h x) = 0 := by
      rw [← mn_pair, e0]; simp
    have e3 := (mul_eq_zero.1 e2).resolve_left hw.ne'
    have e4 : nS N h (fun x => lapS h r x - m (prj N h x)) ≤ 0 := by
      unfold nS
      have : ∑ x, (lapS h r x - m (prj N h x)) ^ 2 = ∑ x, lapS h r x * (lapS h r x - m (prj N h x)) - ∑ x, (lapS h r x - m (prj N h x)) * m (prj N h x) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
      rw [this, e1, e3]; simp
    intro x
    have := nS_zero e4 x
    linarith
  obtain ⟨w, hwd⟩ : ∃ w : Si (side M h) → ℝ, ∀ y, w y = m y + mnS h r y := ⟨_, fun _ => rfl⟩
  have h2 : ∀ x, Lop h r x = w (prj N h x) := fun x => by unfold Lop; rw [h1, hwd]
  have hpair : ∀ f : Si (side M N) → ℝ, wt N h * ∑ x, f x * Lop h r x = ∑ y, mnS h f y * w y := fun f => by
    rw [mn_pair]; congr 1; exact sum_congr rfl fun x _ => by rw [h2]
  -- `‖g‖² = ‖lapS lam0‖² + ‖r‖²`
  have h3 : nS N h g = nS N h (lapS h lam0) + nS N h r := by
    have e1 := ho' lam0 h0
    unfold nS
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    have : ∑ x, g x ^ 2 = ∑ x, (lapS h lam0 x ^ 2 + r x ^ 2) + 2 * ∑ x, r x * lapS h lam0 x := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [hr]; ring
    rw [this, e1]; ring
  -- `‖r‖² = ⟨w, z⟩`
  have h4 : nS N h r = ∑ y, mnS h lam' y * w y := by
    rw [← hpair, lop_symm]
    unfold nS
    congr 1
    have e1 := ho' lam0 h0
    have : ∑ x, Lop h lam' x * r x = ∑ x, r x ^ 2 + ∑ x, r x * lapS h lam0 x := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [hl, hr]; ring
    rw [this, e1, add_zero]
  -- `|w|² ≤ (K+1) ⟨w, mean r⟩`
  have h5 : ∑ y, w y ^ 2 ≤ (K + 1) * ∑ y, mnS h r y * w y := by
    obtain ⟨ψ, p1, p2⟩ := hB w
    have q1 := hpair ψ
    have q2 := hpair r
    have q3 := lop_form h (fun x => r x - (K + 1)⁻¹ * ψ x) (fun x => r x - (K + 1)⁻¹ * ψ x)
    have a1 := lop_form h r r
    have a2 := lop_form h ψ r
    have a3 : ∑ ν, nS N h (Dn h ν ψ) = wt N h * ∑ ν, ∑ x, Dn h ν ψ x * Dn h ν ψ x := by
      rw [mul_sum]
      exact sum_congr rfl fun ν _ => by unfold nS; simp only [sq]
    have a4 : ∑ y, mnS h ψ y * w y = ∑ y, w y ^ 2 := sum_congr rfl fun y _ => by rw [p1]; ring
    have a5 : ∑ y, (mnS h r y - (K + 1)⁻¹ * w y) ^ 2 = ∑ y, mnS h r y * mnS h r y - 2 * (K + 1)⁻¹ * ∑ y, mnS h ψ y * mnS h r y + ((K + 1)⁻¹) ^ 2 * ∑ y, w y ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by rw [p1]; ring
    have a6 : ∑ ν, ∑ x, (Dn h ν r x - (K + 1)⁻¹ * Dn h ν ψ x) ^ 2 =
        ∑ ν, ∑ x, Dn h ν r x * Dn h ν r x - 2 * (K + 1)⁻¹ * ∑ ν, ∑ x, Dn h ν ψ x * Dn h ν r x + ((K + 1)⁻¹) ^ 2 * ∑ ν, ∑ x, Dn h ν ψ x * Dn h ν ψ x := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    have a7 : 0 ≤ ∑ y, (mnS h r y - (K + 1)⁻¹ * w y) ^ 2 := sum_nonneg fun y _ => sq_nonneg _
    have a8 : 0 ≤ wt N h * ∑ ν, ∑ x, (Dn h ν r x - (K + 1)⁻¹ * Dn h ν ψ x) ^ 2 := mul_nonneg hw.le (sum_nonneg fun ν _ => sum_nonneg fun x _ => sq_nonneg _)
    rw [a5] at a7
    rw [a6, mul_add, mul_sub] at a8
    have a9 := nS_nonneg N h ψ
    have hk : 0 < (K + 1)⁻¹ := by positivity
    have hk2 : (K + 1)⁻¹ * (K + 1) = 1 := inv_mul_cancel₀ (by positivity)
    generalize (K + 1)⁻¹ = t at *
    generalize ∑ y, w y ^ 2 = O at *
    generalize ∑ y, mnS h r y * w y = E at *
    generalize ∑ y, mnS h r y * mnS h r y = E2 at *
    generalize ∑ y, mnS h ψ y * mnS h r y = E3 at *
    generalize ∑ ν, ∑ x, Dn h ν r x * Dn h ν r x = B1 at *
    generalize ∑ ν, ∑ x, Dn h ν ψ x * Dn h ν r x = B2 at *
    generalize ∑ ν, ∑ x, Dn h ν ψ x * Dn h ν ψ x = B3 at *
    have b1 : wt N h * B1 + E2 = E := by linarith
    have b2 : wt N h * B2 + E3 = O := by linarith
    have b3 : wt N h * B3 ≤ K * O := by linarith
    have b4 : 0 ≤ E - 2 * t * O + t ^ 2 * (wt N h * B3 + O) := by nlinarith
    have b5 : t ^ 2 * (wt N h * B3 + O) ≤ t * O := by
      have : t ^ 2 * (wt N h * B3 + O) ≤ t ^ 2 * ((K + 1) * O) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine this.trans (le_of_eq ?_)
      rw [sq, mul_assoc, ← mul_assoc t (K + 1) O, hk2, one_mul]
    have b6 : t * O ≤ E := by linarith
    have b7 := mul_le_mul_of_nonneg_left b6 (by positivity : 0 ≤ K + 1)
    rw [← mul_assoc, mul_comm (K + 1) t, hk2, one_mul] at b7
    exact b7
  have h6 := mn_sq hh r
  obtain ⟨J, hJ⟩ : ∃ J, J = K + 1 := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; positivity
  rw [← hJ] at h5 ⊢
  -- `|w|² ≤ J² ‖r‖²`
  have h7 : ∑ y, w y ^ 2 ≤ J ^ 2 * nS N h r := by
    have e1 : 0 ≤ ∑ y, (w y - J * mnS h r y) ^ 2 := sum_nonneg fun y _ => sq_nonneg _
    have e2 : ∑ y, (w y - J * mnS h r y) ^ 2 = ∑ y, w y ^ 2 - 2 * J * ∑ y, mnS h r y * w y + J ^ 2 * ∑ y, mnS h r y ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
    have e3 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ J ^ 2)
    rw [e2] at e1
    linarith
  -- `‖r‖² ≤ J² |z|²`
  have h8 : nS N h r ≤ J ^ 2 * ∑ y, mnS h lam' y ^ 2 := by
    have e1 : 0 ≤ ∑ y, (J⁻¹ * w y - J * mnS h lam' y) ^ 2 := sum_nonneg fun y _ => sq_nonneg _
    have e2 : ∑ y, (J⁻¹ * w y - J * mnS h lam' y) ^ 2 = (J⁻¹) ^ 2 * ∑ y, w y ^ 2 - 2 * (J⁻¹ * J) * ∑ y, mnS h lam' y * w y + J ^ 2 * ∑ y, mnS h lam' y ^ 2 := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
    have e3 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ (J⁻¹) ^ 2)
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hJ0.ne', one_pow, one_mul] at e3
    rw [e2, inv_mul_cancel₀ hJ0.ne', ← h4] at e1
    linarith
  linarith

end Op


/-! ## step 3 : lines of `5^(N-h)` bonds -/

theorem cast_div {n m s : ℕ} (hn : n = m * s) (v : ℕ) : ((((v : ZMod n)).val / s : ℕ) : ZMod m) = ((v / s : ℕ) : ZMod m) := by
  rw [ZMod.val_natCast, hn, Nat.mod_mul_left_div_self, ZMod.natCast_mod]

/-- a line of `s = 5^(N-h)` bonds crosses from its cube to the next one exactly once. -/
theorem prj_step {M N h : ℕ} [NeZero M] (hh : h ≤ N) (x : Si (side M N)) (μ : Fin 3) :
    ∃ i₀ < 5 ^ (N - h), ∀ i ≤ 5 ^ (N - h), prj N h (x + i • ev _ μ) = if i ≤ i₀ then prj N h x else prj N h x + ev _ μ := by
  have hs : 0 < 5 ^ (N - h) := by positivity
  have hn := Unc.L2P.side_sub (M := M) hh
  obtain ⟨s, hsd⟩ : ∃ s, s = 5 ^ (N - h) := ⟨_, rfl⟩
  rw [← hsd] at hs hn ⊢
  have hprj : ∀ (z : Si (side M N)) (j : Fin 3), prj N h z j = (((z j).val / s : ℕ) : ZMod (side M h)) := by
    intro z j
    rw [Unc.L2P.prj_eq hh, ← hsd]; rfl
  have hr : (x μ).val % s < s := Nat.mod_lt _ hs
  refine ⟨s - 1 - (x μ).val % s, by omega, fun i hi => ?_⟩
  funext j
  have hv := Nat.div_add_mod (x μ).val s
  by_cases hj : j = μ
  · subst hj
    have e1 : (x + i • ev (side M N) j) j = (((x j).val + i : ℕ) : ZMod (side M N)) := by
      simp [HiggsIF.unitVec]
    rw [hprj, e1, cast_div hn]
    have e2 : (x j).val + i = ((x j).val % s + i) + s * ((x j).val / s) := by omega
    rw [e2, Nat.add_mul_div_left _ _ hs]
    split_ifs with hc
    · rw [hprj, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
      show _ = prj N h x j + ev (side M h) j j
      rw [hprj]
      simp [HiggsIF.unitVec, add_comm]
  · have e1 : (x + i • ev (side M N) μ) j = x j := by
      simp [HiggsIF.unitVec, hj]
    have e2 : (prj N h x + ev (side M h) μ) j = prj N h x j := by
      simp [HiggsIF.unitVec, hj]
    have e3 : prj N h (x + i • ev (side M N) μ) j = prj N h x j := by rw [hprj, hprj, e1]
    rw [e3]
    split_ifs
    · rfl
    · exact e2.symm

/-- the values of a function along a line against their mean. -/
theorem line (b : ℕ → ℝ) (s : ℕ) (hs : 0 < s) (i₀ : ℕ) (hi : i₀ < s) :
    (b i₀ - (s : ℝ)⁻¹ * ∑ j ∈ range s, b j) ^ 2 ≤ s * ∑ l ∈ range s, (b (l + 1) - b l) ^ 2 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ l ∈ range s, |b (l + 1) - b l| := ⟨_, rfl⟩
  have h0 : ∀ i j, i ≤ j → j ≤ s → |b j - b i| ≤ V := by
    intro i j hij hj
    rw [hV, ← sum_Ico_sub b hij]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => abs_nonneg _
    rw [mem_Ico] at hl
    exact mem_range.2 (by omega)
  have h1 : ∀ j ∈ range s, |b i₀ - b j| ≤ V := by
    intro j hj
    rw [mem_range] at hj
    rcases le_total i₀ j with hij | hij
    · rw [abs_sub_comm]; exact h0 _ _ hij hj.le
    · exact h0 _ _ hij hi.le
  have h2 : b i₀ - (s : ℝ)⁻¹ * ∑ j ∈ range s, b j = (s : ℝ)⁻¹ * ∑ j ∈ range s, (b i₀ - b j) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hs'.ne', one_mul]
  have h3 : |b i₀ - (s : ℝ)⁻¹ * ∑ j ∈ range s, b j| ≤ V := by
    rw [h2, abs_mul, abs_of_pos (inv_pos.2 hs')]
    calc (s : ℝ)⁻¹ * |∑ j ∈ range s, (b i₀ - b j)| ≤ (s : ℝ)⁻¹ * ∑ j ∈ range s, V :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h1)) (inv_pos.2 hs').le
      _ = V := by rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs'.ne', one_mul]
  calc (b i₀ - (s : ℝ)⁻¹ * ∑ j ∈ range s, b j) ^ 2 ≤ V ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ ≤ s * ∑ l ∈ range s, (b (l + 1) - b l) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := range s) (f := fun l => |b (l + 1) - b l|)
        rw [card_range] at this
        rw [hV]
        simpa only [sq_abs] using this

section Flux
variable {M N : ℕ} [NeZero M] {h : ℕ}

theorem s_cast (N h : ℕ) : ((5 ^ (N - h) : ℕ) : ℝ) = (5 : ℝ) ^ (N - h) := by push_cast; rfl
theorem s_inv (N h : ℕ) : (1 / 5 : ℝ) ^ (N - h) = (((5 ^ (N - h) : ℕ) : ℝ))⁻¹ := by rw [s_cast, one_div, inv_pow]

/-- sums over a torus of means over lines. -/
theorem sum_line (f : Si (side M N) → ℝ) (e : Si (side M N)) (s : ℕ) : ∑ x, ∑ j ∈ range s, f (x + j • e) = s * ∑ x, f x := by
  rw [sum_comm, sum_congr rfl fun j _ => sumT (j • e) f, sum_const, card_range, nsmul_eq_mul]

theorem flux1 (hh : h ≤ N) (u : Si (side M h) → ℝ) (a : Si (side M N) → ℝ) (μ : Fin 3) :
    wt N h * ∑ x, Dn h μ (fun x => u (prj N h x)) x * a x ≤
      wt N h * ∑ x, (u (prj N h x + ev _ μ) - u (prj N h x)) * ((1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), a (x + j • ev _ μ)) +
        (1 / 2) * ∑ y, (u (y + ev _ μ) - u y) ^ 2 + (1 / 2) * nS N h (Dn h μ a) := by
  have hs : 0 < 5 ^ (N - h) := by positivity
  have hs' : (0 : ℝ) < ((5 ^ (N - h) : ℕ) : ℝ) := by exact_mod_cast hs
  have hw := wt_pos N h
  choose i₀ hi₀ hp using fun x => prj_step (M := M) hh x μ
  -- one term per line
  have h1 : ∀ x, ∑ i ∈ range (5 ^ (N - h)), Dn h μ (fun x => u (prj N h x)) (x + i • ev _ μ) * a (x + i • ev _ μ) =
      ((5 ^ (N - h) : ℕ) : ℝ) * ((u (prj N h x + ev _ μ) - u (prj N h x)) * a (x + i₀ x • ev _ μ)) := by
    intro x
    rw [sum_eq_single (i₀ x)]
    · unfold Dn
      beta_reduce
      rw [add_assoc, ← succ_nsmul, hp x (i₀ x + 1) (hi₀ x), hp x _ (hi₀ x).le, ite_eq_right (by omega), ite_eq_left le_rfl, s_cast]
      ring
    · intro i hi hne
      rw [mem_range] at hi
      unfold Dn
      beta_reduce
      rw [add_assoc, ← succ_nsmul, hp x (i + 1) hi, hp x _ hi.le]
      by_cases hc : i ≤ i₀ x
      · rw [ite_eq_left hc, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right hc, ite_eq_right (by omega)]; ring
    · intro hc
      exact absurd (mem_range.2 (hi₀ x)) hc
  have h2 : ∑ x, Dn h μ (fun x => u (prj N h x)) x * a x = ∑ x, (u (prj N h x + ev _ μ) - u (prj N h x)) * a (x + i₀ x • ev _ μ) := by
    have e1 := sum_line (fun x => Dn h μ (fun x => u (prj N h x)) x * a x) (ev _ μ) (5 ^ (N - h))
    rw [sum_congr rfl fun x _ => h1 x, ← mul_sum] at e1
    exact (mul_left_cancel₀ hs'.ne' e1).symm
  -- the difference with the mean over the line
  obtain ⟨c, hc⟩ : ∃ c : Si (side M N) → ℝ, ∀ x, c x = a (x + i₀ x • ev _ μ) - (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), a (x + j • ev _ μ) := ⟨_, fun _ => rfl⟩
  have h3 : ∀ x, c x ^ 2 ≤ (((5 ^ (N - h) : ℕ) : ℝ))⁻¹ * ∑ l ∈ range (5 ^ (N - h)), Dn h μ a (x + l • ev _ μ) ^ 2 := by
    intro x
    rw [hc, s_inv]
    refine (line (fun j => a (x + j • ev _ μ)) _ hs (i₀ x) (hi₀ x)).trans (le_of_eq ?_)
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    unfold Dn
    rw [← s_cast, succ_nsmul, ← add_assoc]
    field_simp
  have h4 : ∑ x, c x ^ 2 ≤ ∑ x, Dn h μ a x ^ 2 := by
    refine (sum_le_sum fun x _ => h3 x).trans (le_of_eq ?_)
    rw [← mul_sum, sum_line (fun x => Dn h μ a x ^ 2) (ev _ μ), ← mul_assoc, inv_mul_cancel₀ hs'.ne', one_mul]
  have h5 := prj_sq (N := N) hh fun y => u (y + ev _ μ) - u y
  have h6 : ∑ x, (u (prj N h x + ev _ μ) - u (prj N h x)) * a (x + i₀ x • ev _ μ) =
      ∑ x, (u (prj N h x + ev _ μ) - u (prj N h x)) * ((1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), a (x + j • ev _ μ)) +
        ∑ x, (u (prj N h x + ev _ μ) - u (prj N h x)) * c x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [hc]; ring
  have h7 : ∑ x, (u (prj N h x + ev _ μ) - u (prj N h x)) * c x ≤ (1 / 2) * ∑ x : Si (side M N), (u (prj N h x + ev _ μ) - u (prj N h x)) ^ 2 + (1 / 2) * ∑ x, Dn h μ a x ^ 2 := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) _)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (u (prj N h x + ev _ μ) - u (prj N h x) - c x)]
  rw [h2, h6, mul_add, add_assoc]
  refine add_le_add_right ?_ _
  have h8 := mul_le_mul_of_nonneg_left h7 hw.le
  refine h8.trans (le_of_eq ?_)
  rw [← h5]
  unfold nS
  ring

/-- the average along the lines is the block mean of the line mean. -/
theorem qr_mn (hQ : QbF) (hh : h ≤ N) (A : Bo (side M N) → ℝ) (y : Si (side M h)) (μ : Fin 3) :
    Qr h A (y, μ) = mnS h (fun x => (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), A (x + j • ev _ μ, μ)) y := (hQ M N h hh).2.1 A y μ

/-- the form of the divergence theorem that is used. -/
theorem flux (hQ : QbF) (hh : h ≤ N) (u : Si (side M h) → ℝ) (A : Bo (side M N) → ℝ) :
    wt N h * ∑ x, u (prj N h x) * divr h A x ≤
      ∑ μ, ∑ y, (u (y + ev _ μ) - u y) * Qr h A (y, μ) + (1 / 2) * ∑ μ, ∑ y, (u (y + ev _ μ) - u y) ^ 2 + (1 / 2) * ∑ ν, nS N h (DnB h ν A) := by
  have h1 : ∀ μ, nS N h (Dn h μ fun x => A (x, μ)) ≤ nS N h (DnB h μ A) := by
    intro μ
    unfold nS
    refine mul_le_mul_of_nonneg_left ?_ (wt_pos N h).le
    rw [Fintype.sum_prod_type_right]
    exact single_le_sum (f := fun κ => ∑ x, DnB h μ A (x, κ) ^ 2) (fun κ _ => sum_nonneg fun x _ => sq_nonneg _) (mem_univ μ)
  rw [div_ibp h (fun x => u (prj N h x)) A, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  refine (flux1 hh u (fun x => A (x, μ)) μ).trans ?_
  have h2 : ∑ y, (u (y + ev _ μ) - u y) * Qr h A (y, μ) =
      wt N h * ∑ x, (u (prj N h x + ev _ μ) - u (prj N h x)) * ((1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), A (x + j • ev _ μ, μ)) := by
    have := mn_pair (fun x => (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), A (x + j • ev _ μ, μ)) (fun y => u (y + ev _ μ) - u y)
    rw [sum_congr rfl fun x _ => mul_comm (u (prj N h x + ev _ μ) - u (prj N h x)) _, ← this]
    exact sum_congr rfl fun y _ => by rw [qr_mn hQ hh]; ring
  rw [h2]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h1 μ) (by norm_num)) _

/-- the gradient of a function as a bond field; its average is the difference of the block means. -/
def grd (h : ℕ) (f : Si (side M N) → ℝ) (b : Bo (side M N)) : ℝ := Dn h b.2 f b.1

theorem qr_grd (hQ : QbF) (hh : h ≤ N) (f : Si (side M N) → ℝ) (y : Si (side M h)) (μ : Fin 3) :
    Qr h (grd h f) (y, μ) = mnS h f (y + ev _ μ) - mnS h f y := by
  have hs : (0 : ℝ) < ((5 ^ (N - h) : ℕ) : ℝ) := by positivity
  have hp : ∀ x : Si (side M N), prj N h (x + 5 ^ (N - h) • ev _ μ) = prj N h x + ev _ μ := by
    intro x
    obtain ⟨i₀, h1, h2⟩ := prj_step (M := M) hh x μ
    rw [h2 _ le_rfl, ite_eq_right (by omega)]
  have h1 : (fun x : Si (side M N) => (1 / 5 : ℝ) ^ (N - h) * ∑ j ∈ range (5 ^ (N - h)), grd h f (x + j • ev _ μ, μ)) = fun x => f (x + 5 ^ (N - h) • ev _ μ) - f x := by
    funext x
    have e1 : ∀ j ∈ range (5 ^ (N - h)), grd h f (x + j • ev _ μ, μ) = ((5 ^ (N - h) : ℕ) : ℝ) * (f (x + (j + 1) • ev _ μ) - f (x + j • ev _ μ)) := by
      intro j _
      unfold grd Dn
      rw [s_cast, succ_nsmul, ← add_assoc]
    rw [sum_congr rfl e1, ← mul_sum, sum_range_sub (fun j => f (x + j • ev _ μ)), s_inv, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, zero_nsmul, add_zero]
  rw [qr_mn hQ hh, h1, mnS_sub]
  congr 1
  unfold mnS
  congr 1
  rw [sum_filter, sum_filter]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) (sumT (5 ^ (N - h) • ev _ μ) _)
  rw [hp]
  simp only [add_left_inj]

theorem qr_sub (hQ : QbF) (hh : h ≤ N) (A B : Bo (side M N) → ℝ) (b : Bo (side M h)) : Qr h (fun e => A e - B e) b = Qr h A b - Qr h B b := by
  obtain ⟨y, μ⟩ := b
  rw [(hQ M N h hh).1, (hQ M N h hh).1, (hQ M N h hh).1, ← mul_sub, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by ring

theorem divr_sub (A B : Bo (side M N) → ℝ) (x : Si (side M N)) : divr h (fun e => A e - B e) x = divr h A x - divr h B x := by
  unfold divr
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun μ _ => by ring

theorem divr_grd (f : Si (side M N) → ℝ) (x : Si (side M N)) : divr h (grd h f) x = lapS h f x := by
  have h25 : (25 : ℝ) ^ (N - h) = 5 ^ (N - h) * 5 ^ (N - h) := by rw [← mul_pow]; norm_num
  unfold divr lapS grd Dn
  rw [h25, mul_sum, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  simp only [sub_add_cancel]
  ring

theorem curr_grd (A : Bo (side M N) → ℝ) (f : Si (side M N) → ℝ) (p : Pl (side M N)) : curr h (fun e => A e - grd h f e) p = curr h A p := by
  unfold curr grd Dn
  simp only [add_right_comm p.1 (ev _ p.2.1.2) (ev _ p.2.1.1)]
  ring

/-- `|z|² ≤ |QA|² + ‖dA‖²`. -/
theorem step3 (hQ : QbF) (hh : h ≤ N) (A : Bo (side M N) → ℝ) (f : Si (side M N) → ℝ) (hl : ∀ x, Lop h f x = divr h A x) :
    ∑ y, mnS h f y ^ 2 ≤ ∑ e, Qr h A e ^ 2 + nS N h (curr h A) := by
  obtain ⟨A', hA'⟩ : ∃ A' : Bo (side M N) → ℝ, A' = fun e => A e - grd h f e := ⟨_, rfl⟩
  have h1 : ∀ x, divr h A' x = mnS h f (prj N h x) := by
    intro x
    rw [hA', divr_sub, divr_grd, ← hl]; unfold Lop; ring
  have h2 : curr h A' = curr h A := by
    funext p; rw [hA', curr_grd]
  have h3 : ∀ y μ, Qr h A' (y, μ) = Qr h A (y, μ) - (mnS h f (y + ev _ μ) - mnS h f y) := by
    intro y μ
    rw [hA', qr_sub hQ hh, qr_grd hQ hh]
  have h4 := prj_sq (N := N) hh (mnS h f)
  have h5 : ∑ ν, nS N h (DnB h ν A') = nS N h (curr h A) + ∑ y, mnS h f y ^ 2 := by
    rw [← h4, ← h2]
    unfold nS
    rw [← mul_sum, idI, mul_add]
    congr 2
    exact sum_congr rfl fun x _ => by rw [h1]
  have h6 := flux hQ hh (mnS h f) A'
  have h7 : ∑ x, mnS h f (prj N h x) * divr h A' x = ∑ x : Si (side M N), mnS h f (prj N h x) ^ 2 := sum_congr rfl fun x _ => by rw [h1]; ring
  rw [h7, h4, h5] at h6
  have h8 : ∑ μ, ∑ y, (mnS h f (y + ev _ μ) - mnS h f y) * Qr h A' (y, μ) + (1 / 2) * ∑ μ, ∑ y, (mnS h f (y + ev _ μ) - mnS h f y) ^ 2 ≤ (1 / 2) * ∑ e, Qr h A e ^ 2 := by
    rw [Fintype.sum_prod_type_right, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun μ _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [h3]
    nlinarith [sq_nonneg (Qr h A (y, μ) - (mnS h f (y + ev _ μ) - mnS h f y))]
  linarith

end Flux

end CoerP

/-! ## step 4 -/

/-- **the coercivity (C1)**, PROVED from `Bub0`, `PoiT`, `QbF`. -/
theorem coerOf : CoerOf := by
  intro hB hP hQ
  obtain ⟨K, hK, hB⟩ := hB
  obtain ⟨c, hc, hP'⟩ := id hP
  refine ⟨(c + 1) * ((K + 1) ^ 2 + 2), by positivity, ?_⟩
  intro M N h _ hhN A lam0 h0 ho
  have hh := hhN.le
  obtain ⟨f, hf⟩ := CoerP.lop_surj hQ hP hh (divr h A)
  have h1 := CoerP.step2 hK hh (hB M N h hhN) (divr h A) lam0 f h0 ho hf
  have h2 := CoerP.step3 hQ hh A f hf
  have h3 : ∑ ν, nS N h (DnB h ν A) = nS N h (curr h A) + nS N h (divr h A) := by
    unfold nS
    rw [← mul_sum, CoerP.idI, mul_add]
  have h4 : nS N h A ≤ c * (∑ ν, nS N h (DnB h ν A) + ∑ e, Qr h A e ^ 2) := by
    have e1 : nS N h A = ∑ μ, nS N h fun x => A (x, μ) := by
      unfold nS
      rw [Fintype.sum_prod_type_right, mul_sum]
    have e2 : ∑ ν, nS N h (DnB h ν A) = ∑ μ, ∑ ν, nS N h (Dn h ν fun x => A (x, μ)) := by
      rw [sum_comm]
      refine sum_congr rfl fun ν _ => ?_
      unfold nS
      rw [Fintype.sum_prod_type_right, mul_sum]
      rfl
    rw [e1, e2, Fintype.sum_prod_type_right, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun μ _ => ?_
    refine (hP' M N h hh μ fun x => A (x, μ)).trans (le_of_eq ?_)
    congr 2
    exact sum_congr rfl fun y _ => by rw [(hQ M N h hh).1]
  have p1 := CoerP.nS_nonneg N h (curr h A)
  have p2 := CoerP.nS_nonneg N h (lapS h lam0)
  have p3 : 0 ≤ ∑ e, Qr h A e ^ 2 := sum_nonneg fun e _ => sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (K + 1) ^ 2)
  have hJ : 0 ≤ (K + 1) ^ 2 := by positivity
  generalize (K + 1) ^ 2 = J at *
  generalize nS N h (curr h A) = X at *
  generalize nS N h (lapS h lam0) = Y at *
  generalize ∑ e, Qr h A e ^ 2 = Z at *
  generalize ∑ ν, nS N h (DnB h ν A) = G at *
  have h6 : G ≤ (J + 1) * (X + Y + Z) := by nlinarith
  have h7 : c * (G + Z) ≤ c * ((J + 2) * (X + Y + Z)) := mul_le_mul_of_nonneg_left (by nlinarith) hc.le
  nlinarith

end LitG
end
end PaperLean

#print axioms PaperLean.LitG.coerOf
