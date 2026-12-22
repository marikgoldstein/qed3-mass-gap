import PaperMini
import PaperPolyProof
import PaperAvProof
import PaperAlgProof
import PaperEngProof
import PaperMinProof

/-!
# F4, the levels between (6.3 (b)): proof of `MinF4All`

The data and the averages of the angles of a critical configuration at all heights `h ≤ i ≤ N`, uniformly in the number of levels; the constant `LeP.cF` is an absolute number (it does not depend on `δ, Mc, g` or on the constants of
Lemma 6.3), and of the smallness of the ball `c₀` only `lamHi c₀ ≤ 1` is used.
Part 1: the sum of a bond field over a strip between two parallel lines is a sum of plaquettes. Part 2: one step: the change of the phases over a bond minus the line is a mean of sums around closed curves (at most 60 plaquettes each).
Part 3: the curvature of the averages. Part 4: `Phi`, the angle of a bond of the height `i` with the phases at its ends minus the fine line; recursion in the height; bound `6 * 25^(N-i)` times the fine curvature.
Parts 5, 6: the covariant difference of the composed mean: pairs of fine sites at the distance `5^(N-i)`. Part 7: the residuals: `res_eq` (a fixed multiple `q ≤ 25^(-(i-h))` of the residual of the height `h`), `res_NB` (the residual of
the height `h`: the mean of the equation over a block of the height `min (h+5) N`, on which the phases of the finer steps are small for every `c ≤ 1`; the phases of the first five steps are constant there). Part 8: the assembly.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace LeP

section

noncomputable section

open MiP
open NewLeanP5 (dT)

/-! ## Part 1: the curvature for every pair of directions, strips of plaquettes -/

/-- the curvature for any pair of directions. -/
def qq {m : ℕ} (A : Bo m → ℂ) (p : Si m) (μ ν : Fin 3) : ℂ := A (p, μ) + A (p + ev m μ, ν) - A (p + ev m ν, μ) - A (p, ν)

theorem qq_NB {Q : Type} {s : Sys Q} {q : Q} {m : ℕ} {A : s.Om → Bo m → ℂ} {p : Si m} {K : ℝ} (hK : 0 ≤ K) (h : ∀ d, s.NB q (fun ω => cur (A ω) (p, d)) K) (μ ν : Fin 3) :
    s.NB q (fun ω => qq (A ω) p μ ν) K := by
  rcases lt_trichotomy μ ν with h1 | h1 | h1
  · exact h ⟨(μ, ν), h1⟩
  · subst h1
    refine ((Sys.NB.const q (0 : ℂ)).congr fun ω => ?_).mono (by simpa using hK)
    simp [qq]
  · refine (h ⟨(ν, μ), h1⟩).neg.congr fun ω => ?_
    simp only [qq, cur]; ring

/-- the sum over the strip between two parallel lines. -/
theorem leg {m : ℕ} (B : Bo m → ℂ) (p : Si m) (μ ν : Fin 3) (r k : ℕ) :
    (∑ s ∈ range r, B (p + k • ev m ν + s • ev m μ, μ) - ∑ s ∈ range r, B (p + s • ev m μ, μ)) + ∑ j ∈ range k, B (p + j • ev m ν, ν) -
      ∑ j ∈ range k, B (p + r • ev m μ + j • ev m ν, ν) = -∑ j ∈ range k, ∑ s ∈ range r, qq B (p + j • ev m ν + s • ev m μ) μ ν := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, neg_add, ← ih]
    have h1 : ∑ s ∈ range r, qq B (p + k • ev m ν + s • ev m μ) μ ν = ∑ s ∈ range r, B (p + k • ev m ν + s • ev m μ, μ) - ∑ s ∈ range r, B (p + (k + 1) • ev m ν + s • ev m μ, μ) +
        ∑ s ∈ range r, (B (p + k • ev m ν + (s + 1) • ev m μ, ν) - B (p + k • ev m ν + s • ev m μ, ν)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have e1 : p + k • ev m ν + s • ev m μ + ev m ν = p + (k + 1) • ev m ν + s • ev m μ := by rw [add_smul, one_smul]; abel
      have e2 : p + k • ev m ν + s • ev m μ + ev m μ = p + k • ev m ν + (s + 1) • ev m μ := by rw [add_smul, one_smul]; abel
      simp only [qq, e1, e2]; ring
    rw [h1, Finset.sum_range_sub fun s => B (p + k • ev m ν + s • ev m μ, ν), zero_smul, add_zero]
    have e3 : p + r • ev m μ + k • ev m ν = p + k • ev m ν + r • ev m μ := by abel
    rw [e3]; ring

/-! ## Part 2: one step: the sum around the closed curve through a point of the block -/

variable {M N : ℕ} [NeZero M]

/-- the corner of the block of `y`. -/
def cor (i : ℕ) (y : Si (side M i)) : Si (side M (i + 1)) := corner (n := side M i) y

theorem trS_def (i : ℕ) (c : Bf M (i + 1)) (y : Si (side M i)) (t : Offs) : trS i c y t =
    ∑ j ∈ range (t 2 : ℕ), c (cor i y + j • ev _ 2, 2) + ∑ j ∈ range (t 1 : ℕ), c (cor i y + (t 2 : ℕ) • ev _ 2 + j • ev _ 1, 1) +
      ∑ j ∈ range (t 0 : ℕ), c (cor i y + (t 2 : ℕ) • ev _ 2 + (t 1 : ℕ) • ev _ 1 + j • ev _ 0, 0) := rfl

theorem cor_add (i : ℕ) (y : Si (side M i)) (μ : Fin 3) : cor i (y + ev _ μ) = cor i y + 5 • ev _ μ := AvP.corner_shift (n := side M i) y μ
theorem cor_pts (i : ℕ) (y : Si (side M i)) (t : Offs) : cor i y + (t 2 : ℕ) • ev _ 2 + (t 1 : ℕ) • ev _ 1 + (t 0 : ℕ) • ev _ 0 = pts i y t := AvP.corner_legs (n := side M i) y t

/-- the sum of a bond field along: corner, point `t`, five bonds in the direction `μ`, corner of the next block, back. -/
def loo (i : ℕ) (B : Bf M (i + 1)) (y : Si (side M i)) (μ : Fin 3) (t : Offs) : ℂ :=
  trS i B y t + ∑ s ∈ range 5, B (pts i y t + s • ev _ μ, μ) - trS i B (y + ev _ μ) t - ∑ s ∈ range 5, B (cor i y + s • ev _ μ, μ)

theorem loo_eq (i : ℕ) (B : Bf M (i + 1)) (y : Si (side M i)) (μ : Fin 3) (t : Offs) : loo i B y μ t =
    -(∑ j ∈ range (t 2 : ℕ), ∑ s ∈ range 5, qq B (cor i y + j • ev _ 2 + s • ev _ μ) μ 2 +
      ∑ j ∈ range (t 1 : ℕ), ∑ s ∈ range 5, qq B (cor i y + (t 2 : ℕ) • ev _ 2 + j • ev _ 1 + s • ev _ μ) μ 1 +
      ∑ j ∈ range (t 0 : ℕ), ∑ s ∈ range 5, qq B (cor i y + (t 2 : ℕ) • ev _ 2 + (t 1 : ℕ) • ev _ 1 + j • ev _ 0 + s • ev _ μ) μ 0) := by
  have h2 := leg B (cor i y) μ 2 5 (t 2)
  have h1 := leg B (cor i y + (t 2 : ℕ) • ev _ 2) μ 1 5 (t 1)
  have h0 := leg B (cor i y + (t 2 : ℕ) • ev _ 2 + (t 1 : ℕ) • ev _ 1) μ 0 5 (t 0)
  rw [neg_add, neg_add, ← h2, ← h1, ← h0, loo, trS_def, trS_def, cor_add, cor_pts]
  have e1 : cor i y + 5 • ev (side M (i + 1)) μ + (t 2 : ℕ) • ev (side M (i + 1)) 2 = cor i y + (t 2 : ℕ) • ev (side M (i + 1)) 2 + 5 • ev (side M (i + 1)) μ := by abel
  have e2 : cor i y + (t 2 : ℕ) • ev (side M (i + 1)) 2 + 5 • ev (side M (i + 1)) μ + (t 1 : ℕ) • ev (side M (i + 1)) 1 =
    cor i y + (t 2 : ℕ) • ev (side M (i + 1)) 2 + (t 1 : ℕ) • ev (side M (i + 1)) 1 + 5 • ev (side M (i + 1)) μ := by abel
  rw [e1, e2]; ring

theorem loo_NB {s : Sys (Si (side M N))} {x₀ : Si (side M N)} {i : ℕ} {B : s.Om → Bf M (i + 1)} {y : Si (side M i)} {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ z d, dT (cor i y) z ≤ 16 → s.NB x₀ (fun ω => cur (B ω) (z, d)) K) (μ : Fin 3) (t : Offs) : s.NB x₀ (fun ω => loo i (B ω) y μ t) (60 * K) := by
  simp only [loo_eq]
  have ht : ∀ ν : Fin 3, (t ν : ℕ) ≤ 4 := fun ν => by have := (t ν).isLt; omega
  have key : ∀ (ν : Fin 3) (p : Si (side M (i + 1))), dT (cor i y) p ≤ 8 → s.NB x₀ (fun ω => ∑ j ∈ range (t ν : ℕ), ∑ s ∈ range 5, qq (B ω) (p + j • ev _ ν + s • ev _ μ) μ ν) (20 * K) := by
    intro ν p hp
    refine (Sys.NB.sum (range (t ν : ℕ)) (B := fun _ => 5 * K) fun j hj => (Sys.NB.sum (range 5) (B := fun _ => K) fun s hs => ?_).mono (by simp)).mono ?_
    · refine qq_NB hK (fun d => hB _ d ?_) μ ν
      have a1 := dT_tri (cor i y) p (p + j • ev _ ν)
      have a2 := dT_tri (cor i y) (p + j • ev _ ν) (p + j • ev _ ν + s • ev _ μ)
      have a3 := dT_ev p j ν
      have a4 := dT_ev (p + j • ev _ ν) s μ
      have a5 := Finset.mem_range.1 hj
      have a6 := Finset.mem_range.1 hs
      have a7 := ht ν
      omega
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : ((t ν : ℕ) : ℝ) ≤ 4 := by exact_mod_cast ht ν
      nlinarith
  have p1 : dT (cor i y) (cor i y + (t 2 : ℕ) • ev _ 2) ≤ 4 := (dT_ev _ _ _).trans (ht 2)
  have p2 : dT (cor i y) (cor i y + (t 2 : ℕ) • ev _ 2 + (t 1 : ℕ) • ev _ 1) ≤ 8 := by
    have a1 := dT_tri (cor i y) (cor i y + (t 2 : ℕ) • ev _ 2) (cor i y + (t 2 : ℕ) • ev _ 2 + (t 1 : ℕ) • ev _ 1)
    have a2 := dT_ev (cor i y + (t 2 : ℕ) • ev _ 2) (t 1 : ℕ) 1
    have a3 := ht 1
    omega
  exact (((key 2 (cor i y) (by rw [dT_self]; omega)).add (key 1 _ (p1.trans (by omega)))).add (key 0 _ p2)).neg.mono (le_of_eq (by ring))

/-- the change of the phases of one step over one bond, minus the line, in terms of closed curves. -/
theorem step_eq (i : ℕ) (B : Bf M (i + 1)) (z : Si (side M (i + 1))) (μ : Fin 3) :
    5 * qbar (n := side M i) B (bls i z, μ) - ∑ s ∈ range 5, B (z + s • ev _ μ, μ) + twS i B (z + 5 • ev _ μ) - twS i B z =
      (1 / 125 : ℂ) * ∑ t : Offs, loo i B (bls i z) μ t - loo i B (bls i z) μ (ofs i z) := by
  have h0 : ofs i (z + 5 • ev _ μ) = ofs i z := by
    have h2 : pts i (bls i z + ev _ μ) (ofs i z) = pts i (bls i z) (ofs i z) + 5 • ev _ μ := pts_shift i _ _ μ
    rw [pts_bls] at h2
    rw [← h2, ofs_pts]
  have h1 : qbar (n := side M i) B (bls i z, μ) = (1 / 625 : ℂ) * ∑ t : Offs, ∑ s ∈ range 5, B (pts i (bls i z) t + s • ev _ μ, μ) := rfl
  have h3 : ∑ s ∈ range 5, B (z + s • ev _ μ, μ) = ∑ s ∈ range 5, B (pts i (bls i z) (ofs i z) + s • ev _ μ, μ) := by rw [pts_bls]
  rw [h1, h3, twS_eq, twS_eq, bls_add, h0]
  simp only [loo, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hc : (∑ _t : Offs, ∑ s ∈ range 5, B (cor i (bls i z) + s • ev _ μ, μ)) = 125 * ∑ s ∈ range 5, B (cor i (bls i z) + s • ev _ μ, μ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp
  rw [hc]; ring

end

end

section

noncomputable section

open MiP
open NewLeanP5 (dT)

variable {M N : ℕ} [NeZero M] {s : Sys (Si (side M N))}

/-! ## Part 3: the curvature of the averages -/

theorem curQ_eq {i : ℕ} (hi : i ≤ N) (α : Bf M N) (y : Si (side M i)) (d : HiggsIF.Dir2) :
    cur (Qb N i α) (y, d) = (1 / 625 : ℂ) ^ (N - i) * ∑ x ∈ MiP.fib N i y, ∑ r ∈ range (5 ^ (N - i)), ∑ r' ∈ range (5 ^ (N - i)), cur α (x + r • ev _ d.1.1 + r' • ev _ d.1.2, d) := by
  have h1 : ∀ μ ν : Fin 3, Qb N i α (y + ev _ μ, ν) = (1 / 625 : ℂ) ^ (N - i) * ∑ x ∈ MiP.fib N i y, ∑ j ∈ range (5 ^ (N - i)), α (x + 5 ^ (N - i) • ev _ μ + j • ev _ ν, ν) := by
    intro μ ν
    rw [Qb_eq hi]
    have := fib_add hi y 1 μ (fun x => ∑ j ∈ range (5 ^ (N - i)), α (x + j • ev _ ν, ν))
    rw [one_smul, one_mul] at this
    rw [this]
  unfold cur
  simp only
  rw [h1, h1, Qb_eq hi, Qb_eq hi, ← mul_add, ← mul_sub, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have := EnG.stokes α x d (5 ^ (N - i))
  unfold cur at this
  simp only at this
  exact this.symm

/-- the bound of the curvature of the averages at one point: `5^(N-i)` times the bound of the fine curvature. -/
theorem curQ_NB {i : ℕ} (hi : i ≤ N) {α : s.Om → Bf M N} {x₀ : Si (side M N)} {D : ℕ} {K : ℝ} (hα : ∀ z d, dT x₀ z ≤ D → s.NB x₀ (fun ω => cur (α ω) (z, d)) K)
    (y : Si (side M i)) (hy : ∀ x ∈ MiP.fib N i y, dT x₀ x + 2 * 5 ^ (N - i) ≤ D) (d : HiggsIF.Dir2) : s.NB x₀ (fun ω => cur (Qb N i (α ω)) (y, d)) (5 ^ (N - i) * K) := by
  simp only [curQ_eq hi]
  have h1 : ∀ x ∈ MiP.fib N i y, s.NB x₀ (fun ω => ∑ r ∈ range (5 ^ (N - i)), ∑ r' ∈ range (5 ^ (N - i)), cur (α ω) (x + r • ev _ d.1.1 + r' • ev _ d.1.2, d)) (25 ^ (N - i) * K) := by
    intro x hx
    refine (Sys.NB.sum _ (B := fun _ => 5 ^ (N - i) * K) fun r hr => (Sys.NB.sum _ (B := fun _ => K) fun r' hr' => hα _ d ?_).mono (by simp)).mono (le_of_eq ?_)
    · have a1 := dT_tri x₀ x (x + r • ev _ d.1.1)
      have a2 := dT_tri x₀ (x + r • ev _ d.1.1) (x + r • ev _ d.1.1 + r' • ev _ d.1.2)
      have a3 := dT_ev x r d.1.1
      have a4 := dT_ev (x + r • ev _ d.1.1) r' d.1.2
      have a5 := Finset.mem_range.1 hr
      have a6 := Finset.mem_range.1 hr'
      have a7 := hy x hx
      omega
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      push_cast; rw [← mul_pow]; norm_num
  refine ((mean_NB hi y h1).const_mul ((1 / 5 : ℂ) ^ (N - i))).congr (fun ω => ?_) |>.mono (le_of_eq ?_)
  · rw [← mul_assoc, ← mul_pow]; norm_num
  · rw [norm_pow]
    have : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by norm_num
    rw [this, ← mul_assoc, ← mul_pow]; norm_num

/-! ## Part 4: the phases along a line -/

/-- the angle of a bond of the height `i` and the phases at its ends, minus the sum of the angles over the fine line. -/
def Phi (N i : ℕ) (α : Bf M N) (x : Si (side M N)) (μ : Fin 3) : ℂ :=
  (5 : ℂ) ^ (N - i) * Qb N i α (prj N i x, μ) + th N i α (x + 5 ^ (N - i) • ev _ μ) - th N i α x - ∑ j ∈ range (5 ^ (N - i)), α (x + j • ev _ μ, μ)

theorem Phi_top (α : Bf M N) (x : Si (side M N)) (μ : Fin 3) : Phi N N α x μ = 0 := by
  unfold Phi
  rw [AlP.th_self, AlP.th_self, prj_self, Qb_self]; simp

theorem Phi_rec {i : ℕ} (hi : i < N) (α : Bf M N) (x : Si (side M N)) (μ : Fin 3) : Phi N i α x μ =
    ∑ r ∈ range 5, Phi N (i + 1) α (x + (r * 5 ^ (N - (i + 1))) • ev _ μ) μ +
      (5 : ℂ) ^ (N - (i + 1)) * ((1 / 125 : ℂ) * ∑ t : Offs, loo i (Qb N (i + 1) α) (prj N i x) μ t - loo i (Qb N (i + 1) α) (prj N i x) μ (ofs i (prj N (i + 1) x))) := by
  have hk : N - i = (N - (i + 1)) + 1 := by omega
  have hi1 : i + 1 ≤ N := by omega
  have h0 := step_eq i (Qb N (i + 1) α) (prj N (i + 1) x) μ
  rw [← prj_lt hi] at h0
  rw [← h0]
  have h1 : ∀ r : ℕ, Phi N (i + 1) α (x + (r * 5 ^ (N - (i + 1))) • ev _ μ) μ = (5 : ℂ) ^ (N - (i + 1)) * Qb N (i + 1) α (prj N (i + 1) x + r • ev _ μ, μ) +
      (th N (i + 1) α (x + ((r + 1) * 5 ^ (N - (i + 1))) • ev _ μ) - th N (i + 1) α (x + (r * 5 ^ (N - (i + 1))) • ev _ μ)) -
        ∑ j ∈ range (5 ^ (N - (i + 1))), α (x + (r * 5 ^ (N - (i + 1)) + j) • ev _ μ, μ) := by
    intro r
    unfold Phi
    rw [prj_adds hi1, add_assoc x, ← add_smul, ← Nat.succ_mul]
    have : ∀ j : ℕ, x + (r * 5 ^ (N - (i + 1))) • ev _ μ + j • ev _ μ = x + (r * 5 ^ (N - (i + 1)) + j) • ev _ μ := fun j => by rw [add_smul, add_assoc]
    simp only [this]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub fun r : ℕ => th N (i + 1) α (x + (r * 5 ^ (N - (i + 1))) • ev _ μ), sum_range_mul' 5 (5 ^ (N - (i + 1))) fun j => α (x + j • ev _ μ, μ), zero_mul, zero_smul, add_zero, ← Finset.mul_sum]
  have e1 : 5 * 5 ^ (N - (i + 1)) = 5 ^ (N - i) := by rw [hk, pow_succ, mul_comm]
  have e2 : (5 : ℂ) ^ (N - i) = 5 ^ (N - (i + 1)) * 5 := by rw [hk, pow_succ]
  have e3 : prj N (i + 1) (x + 5 ^ (N - i) • ev _ μ) = prj N (i + 1) x + 5 • ev _ μ := by rw [← e1, prj_adds hi1]
  have e4 : Qb N i α (prj N i x, μ) = qbar (n := side M i) (Qb N (i + 1) α) (prj N i x, μ) := congrFun (Qb_lt hi α) _
  have e5 : ∀ z, phs N i α z = (5 : ℂ) ^ (N - (i + 1)) * twS i (Qb N (i + 1) α) z := fun z => rfl
  unfold Phi
  rw [e1, AlP.th_lt hi, AlP.th_lt hi, e3, e4, e5, e5, e2]; ring

theorem Phi_NB {i : ℕ} (hi : i ≤ N) {α : s.Om → Bf M N} {x₀ : Si (side M N)} {D : ℕ} {K : ℝ} (hK : 0 ≤ K) (hα : ∀ z d, dT x₀ z ≤ D → s.NB x₀ (fun ω => cur (α ω) (z, d)) K)
    (x : Si (side M N)) (hx : dT x₀ x + 23 * 5 ^ (N - i) ≤ D) (μ : Fin 3) : s.NB x₀ (fun ω => Phi N i (α ω) x μ) (6 * 25 ^ (N - i) * K) := by
  induction hk : N - i generalizing i x with
  | zero =>
    have : i = N := by omega
    subst this
    simp only [Phi_top]
    exact (Sys.NB.const x₀ (0 : ℂ)).mono (by rw [norm_zero]; positivity)
  | succ k ih =>
    have hiN : i < N := by omega
    have hk1 : N - (i + 1) = k := by omega
    have e5 : 5 ^ (N - i) = 5 * 5 ^ k := by rw [hk, pow_succ, mul_comm]
    simp only [Phi_rec hiN, hk1]
    have h1 : s.NB x₀ (fun ω => ∑ r ∈ range 5, Phi N (i + 1) (α ω) (x + (r * 5 ^ k) • ev _ μ) μ) (5 * (6 * 25 ^ k * K)) := by
      refine (Sys.NB.sum (range 5) (B := fun _ => 6 * 25 ^ k * K) fun r hr => ih (i := i + 1) (by omega) _ ?_ hk1).mono (by simp)
      have a1 := dT_tri x₀ x (x + (r * 5 ^ k) • ev _ μ)
      have a2 := dT_ev x (r * 5 ^ k) μ
      have a3 : r * 5 ^ k ≤ 4 * 5 ^ k := Nat.mul_le_mul_right _ (by have := Finset.mem_range.1 hr; omega)
      rw [hk1]; omega
    have h2 : ∀ t, s.NB x₀ (fun ω => loo i (Qb N (i + 1) (α ω)) (prj N i x) μ t) (60 * (5 ^ k * K)) := by
      intro t
      refine loo_NB (by positivity) (fun z d hz => ?_) μ t
      have := curQ_NB (i := i + 1) (by omega) hα z (fun x' hx' => ?_) d
      · rwa [hk1] at this
      · have b1 : dT (prj N (i + 1) x) (cor i (prj N i x)) ≤ 4 := by
          have c1 := dT_bls i (prj N (i + 1) x) (cor i (prj N i x))
          have c2 : bls i (cor i (prj N i x)) = prj N i x := AvP.bl_corner (n := side M i) _
          rw [c2, ← prj_lt hiN, dT_self] at c1; omega
        have b2 := dT_tri (prj N (i + 1) x) (cor i (prj N i x)) z
        have b3 := dT_prj (i := i + 1) (by omega) x x'
        rw [mem_fib.1 hx', hk1] at b3
        have b4 : 5 ^ k * (dT (prj N (i + 1) x) z + 1) ≤ 5 ^ k * 21 := Nat.mul_le_mul_left _ (by omega)
        have b5 := dT_tri x₀ x x'
        rw [hk1]; omega
    have h3 := (((Sys.NB.sum univ (B := fun _ => 60 * (5 ^ k * K)) fun t _ => h2 t).const_mul (1 / 125 : ℂ)).sub (h2 (ofs i (prj N (i + 1) x)))).const_mul ((5 : ℂ) ^ k)
    refine (h1.add h3).mono ?_
    have e1 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
    have e2 : ‖(5 : ℂ) ^ k‖ = 5 ^ k := by rw [norm_pow]; norm_num
    have e3 : (25 : ℝ) ^ k = 5 ^ k * 5 ^ k := by rw [← mul_pow]; norm_num
    rw [e1, e2, pow_succ, e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e4 : ((Fintype.card Offs : ℕ) : ℝ) = 125 := by simp
    rw [e4]
    apply le_of_eq; ring

end

end

section

noncomputable section

open MiP
open NewLeanP5 (dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g c : ℝ} {α : s.Om → Bf M N} {ψ : s.Om → Sc M N}

/-! ## Part 5: one half of the bounds of a family, elementary bounds -/

/-- the bound of the exponential of a phase. -/
def ca : ℝ := Real.exp 216
theorem ca_one : 1 ≤ ca := Real.one_le_exp (by norm_num)
theorem ca_pos : 0 < ca := Real.exp_pos _
/-- the bound of the phases along a line. -/
def cP : ℝ := 12 * 3 ^ 23
theorem cP_pos : 0 < cP := by unfold cP; positivity

theorem SysH_up (hs : SysH N h g s) (hg : 0 ≤ g) {i : ℕ} (hhi : h ≤ i) : SysH N i g s := by
  intro q q' T
  refine (hs q q' T).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_one) (zero_le_one.trans (s.one_le _ _)))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hg) (Nat.cast_nonneg _)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem kl {i : ℕ} (hhi : h ≤ i) : (5 : ℝ) ^ (N - i) * lu N h ≤ 1 := by
  have h1 : (5 : ℝ) ^ (N - i) ≤ 5 ^ (N - h) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := lu_mul (N := N) (h := h)
  have h3 := lu_pos (N := N) (h := h)
  nlinarith

/-- the bounds of one half of a family: the angles, their differences, one scalar field, its covariant differences. -/
structure Half (N h : ℕ) (s : Sys (Si (side M N))) (α : s.Om → Bf M N) (ψ : s.Om → Sc M N) (c : ℝ) : Prop where
  c0 : 0 ≤ c
  c1 : c ≤ 1
  a : ∀ b, s.NB b.1 (fun ω => α ω b) (c * lu N h)
  da : ∀ (b : Bo (side M N)) ν, s.NB b.1 (fun ω => α ω (b.1 + ev _ ν, b.2) - α ω b) (c * lu N h ^ 2)
  f : ∀ x, s.NB x (fun ω => ψ ω x) (c * lu N h)
  d : ∀ b : Bo (side M N), s.NB b.1 (fun ω => dif (α ω) (ψ ω) b) (c * lu N h ^ 2)

theorem ebI {q : Si (side M N)} {F : s.Om → ℂ} {B : ℝ} (hF : s.NB q F B) (hB : B ≤ 216) : s.NB q (fun ω => Complex.exp (Complex.I * F ω)) ca :=
  (imul hF).exp.mono (Real.exp_le_exp.2 hB)
theorem ebn {q : Si (side M N)} {F : s.Om → ℂ} {B : ℝ} (hF : s.NB q F B) (hB : B ≤ 216) : s.NB q (fun ω => Complex.exp (-Complex.I * F ω)) ca :=
  (nimul hF).exp.mono (Real.exp_le_exp.2 hB)

section
variable (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (H : Half N h s α ψ c)
include hs hg hg1 H

theorem th_up {i : ℕ} (hhi : h ≤ i) (x : Si (side M N)) : s.NB x (fun ω => th N i (α ω) x) (216 * (5 ^ (N - i) * (c * lu N h))) :=
  (th_NB (SysH_up hs hg hhi) hg hg1 (mul_nonneg H.c0 lu_pos.le) H.a x).mono (le_of_eq (by ring))

theorem th_le {i : ℕ} (hhi : h ≤ i) (x : Si (side M N)) : s.NB x (fun ω => th N i (α ω) x) 216 := by
  refine (th_up hs hg hg1 H hhi x).mono ?_
  have h1 := kl (N := N) hhi
  have h2 : 0 ≤ (5 : ℝ) ^ (N - i) * lu N h := mul_nonneg (by positivity) lu_pos.le
  have h3 := H.c0
  have h4 := H.c1
  calc _ = 216 * (c * (5 ^ (N - i) * lu N h)) := by ring
    _ ≤ 216 * (1 * 1) := by gcongr
    _ = 216 := by norm_num

/-- the composed mean at the height `i`. -/
theorem mea_up {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) : s.NB x (fun ω => mea N i (α ω) (ψ ω) (prj N i x)) (3 * ca * (c * lu N h)) := by
  refine mean_NB hi (prj N i x) (f := fun x' ω => Complex.exp (Complex.I * th N i (α ω) x') * ψ ω x') fun x' hx' => ?_
  refine (mv hs hg hg1 1 ?_ ((ebI (th_le hs hg hg1 H hhi x') le_rfl).mul (H.f x'))).mono (le_of_eq (by ring))
  rw [one_mul]; exact (dT_fib hi (mem_fib.1 hx')).trans (pow_le_L hhi)

theorem Q_up {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) (μ : Fin 3) : s.NB x (fun ω => Qb N i (α ω) (prj N i x, μ)) (9 * (c * lu N h)) :=
  Qb_NB' hs hg hg1 hhi hi H.a x μ

/-- the angle of a bond of the height `i`. -/
theorem A_up {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) (μ : Fin 3) : s.NB x (fun ω => (5 : ℂ) ^ (N - i) * Qb N i (α ω) (prj N i x, μ)) 216 := by
  refine ((Q_up hs hg hg1 H hhi hi x μ).const_mul _).mono ?_
  have e2 : ‖(5 : ℂ) ^ (N - i)‖ = 5 ^ (N - i) := by rw [norm_pow]; norm_num
  have h1 := kl (N := N) hhi
  have h2 : 0 ≤ (5 : ℝ) ^ (N - i) * lu N h := mul_nonneg (by positivity) lu_pos.le
  have h3 := H.c0
  have h4 := H.c1
  rw [e2]
  calc _ = 9 * (c * (5 ^ (N - i) * lu N h)) := by ring
    _ ≤ 9 * (1 * 1) := by gcongr
    _ ≤ 216 := by norm_num

/-- the fine curvature near a point. -/
theorem cur_near (x₀ z : Si (side M N)) (d : HiggsIF.Dir2) (hz : dT x₀ z ≤ 23 * 5 ^ (N - h)) : s.NB x₀ (fun ω => cur (α ω) (z, d)) (3 ^ 23 * (2 * (c * lu N h ^ 2))) := by
  refine mv hs hg hg1 23 hz ?_
  refine (((H.da (z, d.1.2) d.1.1).sub (H.da (z, d.1.1) d.1.2)).congr fun ω => ?_).mono (le_of_eq (by ring))
  simp only [cur]; ring

/-- the curvature of the averages at the height `i`. -/
theorem cur_up {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) (d : HiggsIF.Dir2) : s.NB x (fun ω => cur (Qb N i (α ω)) (prj N i x, d)) (5 ^ (N - i) * (3 ^ 23 * (2 * (c * lu N h ^ 2)))) := by
  refine curQ_NB hi (cur_near hs hg hg1 H x) (prj N i x) (fun x' hx' => ?_) d
  have h1 := dT_fib hi (mem_fib.1 hx')
  have h2 : 5 ^ (N - i) ≤ 5 ^ (N - h) := pow_le_L hhi
  omega

/-! ## Part 6: the covariant difference of the composed mean -/

/-- the angle of a fine line. -/
def ell (α : Bf M N) (x : Si (side M N)) (μ : Fin 3) (j : ℕ) : ℂ := ∑ r ∈ range j, α (x + r • ev _ μ, μ)

theorem ell_NB (x : Si (side M N)) (μ : Fin 3) {j : ℕ} (hj : j ≤ 5 ^ (N - h)) : s.NB x (fun ω => ell (α ω) x μ j) 216 := by
  refine (Sys.NB.sum (range j) (B := fun _ => 3 * (c * lu N h)) fun r hr => ?_).mono ?_
  · refine (mv hs hg hg1 1 ?_ (H.a (x + r • ev _ μ, μ))).mono (le_of_eq (by ring))
    have h1 := dT_ev x r μ
    have h2 := Finset.mem_range.1 hr
    show dT x (x + r • ev _ μ) ≤ _
    rw [one_mul]; omega
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : (j : ℝ) ≤ 5 ^ (N - h) := by exact_mod_cast hj
    have h2 := lu_mul (N := N) (h := h)
    have h3 := lu_pos (N := N) (h := h)
    have h4 := H.c0
    have h5 := H.c1
    calc (j : ℝ) * (3 * (c * lu N h)) ≤ 5 ^ (N - h) * (3 * (1 * lu N h)) := by gcongr
      _ = 3 * (lu N h * 5 ^ (N - h)) := by ring
      _ ≤ 216 := by rw [h2]; norm_num

omit hs hg hg1 H in
theorem ell_tele (α : Bf M N) (ψ : Sc M N) (x : Si (side M N)) (μ : Fin 3) (k : ℕ) : Complex.exp (Complex.I * ell α x μ k) * ψ (x + k • ev _ μ) - ψ x =
    ∑ j ∈ range k, Complex.exp (Complex.I * ell α x μ j) * dif α ψ (x + j • ev _ μ, μ) := by
  have h1 : ∀ j : ℕ, Complex.exp (Complex.I * ell α x μ j) * dif α ψ (x + j • ev _ μ, μ) =
      Complex.exp (Complex.I * ell α x μ (j + 1)) * ψ (x + (j + 1) • ev _ μ) - Complex.exp (Complex.I * ell α x μ j) * ψ (x + j • ev _ μ) := by
    intro j
    have e1 : ell α x μ (j + 1) = ell α x μ j + α (x + j • ev _ μ, μ) := Finset.sum_range_succ _ _
    have e2 : x + (j + 1) • ev (side M N) μ = x + j • ev _ μ + ev _ μ := by rw [add_smul, one_smul, add_assoc]
    rw [e1, e2, mul_add, Complex.exp_add]
    simp only [dif]; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_range_sub fun j => Complex.exp (Complex.I * ell α x μ j) * ψ (x + j • ev _ μ)]
  simp [ell]

/-- the bound of the difference of two transported fine values. -/
def cT : ℝ := 3 * ca ^ 2 * (1 + cP * Real.exp cP)
omit hs hg hg1 H in
theorem cT_pos : 0 < cT := by have := ca_pos; have := cP_pos; have := Real.exp_pos cP; unfold cT; positivity

theorem tr_NB {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) (μ : Fin 3) :
    s.NB x (fun ω => Complex.exp (Complex.I * ((5 : ℂ) ^ (N - i) * Qb N i (α ω) (prj N i x, μ))) * (Complex.exp (Complex.I * th N i (α ω) (x + 5 ^ (N - i) • ev _ μ)) * ψ ω (x + 5 ^ (N - i) • ev _ μ)) -
      Complex.exp (Complex.I * th N i (α ω) x) * ψ ω x) (cT * (c * lu N h ^ 2 * 5 ^ (N - i))) := by
  have hkL : 5 ^ (N - i) ≤ 5 ^ (N - h) := pow_le_L hhi
  have h0 := lu_pos (N := N) (h := h)
  have hc0 := H.c0
  have hc1 := H.c1
  have hk0 : (0 : ℝ) < 5 ^ (N - i) := by positivity
  have hkl := kl (N := N) hhi
  have hkl0 : 0 < (5 : ℝ) ^ (N - i) * lu N h := mul_pos hk0 h0
  have ha := ca_pos
  have hP := cP_pos
  have hE := Real.exp_pos cP
  -- the line
  have h1 : s.NB x (fun ω => Complex.exp (Complex.I * ell (α ω) x μ (5 ^ (N - i))) * ψ ω (x + 5 ^ (N - i) • ev _ μ) - ψ ω x) (5 ^ (N - i) * (ca * (3 * (c * lu N h ^ 2)))) := by
    refine ((Sys.NB.sum (range (5 ^ (N - i))) (B := fun _ => ca * (3 * (c * lu N h ^ 2))) fun j hj => ?_).congr fun ω => ell_tele (α ω) (ψ ω) x μ _).mono (by simp)
    have hj' := Finset.mem_range.1 hj
    refine (ebI (ell_NB hs hg hg1 H x μ (by omega)) le_rfl).mul ((mv hs hg hg1 1 ?_ (H.d (x + j • ev _ μ, μ))).mono (le_of_eq (by ring)))
    have h1 := dT_ev x j μ
    show dT x (x + j • ev _ μ) ≤ _
    rw [one_mul]; omega
  -- the phase
  have h2 : s.NB x (fun ω => Complex.exp (Complex.I * Phi N i (α ω) x μ) - 1) (cP * Real.exp cP * (c * (5 ^ (N - i) * lu N h) ^ 2)) := by
    have p1 := Phi_NB hi (K := 3 ^ 23 * (2 * (c * lu N h ^ 2))) (by positivity) (cur_near hs hg hg1 H x) x (by rw [dT_self]; omega) μ
    have e1 : 6 * 25 ^ (N - i) * (3 ^ 23 * (2 * (c * lu N h ^ 2))) = cP * (c * (5 ^ (N - i) * lu N h) ^ 2) := by
      have : (25 : ℝ) ^ (N - i) = (5 ^ (N - i)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; unfold cP; ring
    rw [e1] at p1
    refine (imul p1).exp_sub_one.mono ?_
    set u := c * ((5 : ℝ) ^ (N - i) * lu N h) ^ 2 with hu
    have u0 : 0 ≤ u := by positivity
    have u1 : u ≤ 1 := by
      calc u ≤ 1 * 1 ^ 2 := by rw [hu]; gcongr
        _ = 1 := by norm_num
    have k1 : Real.exp (cP * u) - 1 ≤ cP * u * Real.exp (cP * u) := by
      have := Real.add_one_le_exp (-(cP * u))
      have e2 : Real.exp (-(cP * u)) * Real.exp (cP * u) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (cP * u)]
    have k2 : Real.exp (cP * u) ≤ Real.exp cP := Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ cP * u * Real.exp (cP * u) := k1
      _ ≤ cP * u * Real.exp cP := by gcongr
      _ = _ := by ring
  have h3 : s.NB x (fun ω => ψ ω (x + 5 ^ (N - i) • ev _ μ)) (3 * (c * lu N h)) :=
    (mv hs hg hg1 1 (by rw [one_mul]; exact (dT_ev x _ μ).trans hkL) (H.f _)).mono (le_of_eq (by ring))
  have h4 := (ebI (th_le hs hg hg1 H hhi x) le_rfl).mul (h1.add ((ebI (ell_NB hs hg hg1 H x μ hkL) le_rfl).mul (h2.mul h3)))
  refine (h4.congr fun ω => ?_).mono ?_
  · have e1 : (5 : ℂ) ^ (N - i) * Qb N i (α ω) (prj N i x, μ) + th N i (α ω) (x + 5 ^ (N - i) • ev _ μ) = th N i (α ω) x + ell (α ω) x μ (5 ^ (N - i)) + Phi N i (α ω) x μ := by
      unfold Phi ell; ring
    rw [← mul_assoc, ← Complex.exp_add, ← mul_add, e1, mul_add, mul_add, Complex.exp_add, Complex.exp_add]; ring
  · have k1 : c * (5 ^ (N - i) * lu N h) ^ 2 * (3 * (c * lu N h)) ≤ 3 * (c * lu N h ^ 2 * 5 ^ (N - i)) := by
      calc _ = 3 * (c * lu N h ^ 2 * 5 ^ (N - i)) * (c * (5 ^ (N - i) * lu N h)) := by ring
        _ ≤ 3 * (c * lu N h ^ 2 * 5 ^ (N - i)) * (1 * 1) := by gcongr
        _ = _ := by ring
    calc _ = ca * (3 * ca * (c * lu N h ^ 2 * 5 ^ (N - i)) + ca * (cP * Real.exp cP * (c * (5 ^ (N - i) * lu N h) ^ 2 * (3 * (c * lu N h))))) := by ring
      _ ≤ ca * (3 * ca * (c * lu N h ^ 2 * 5 ^ (N - i)) + ca * (cP * Real.exp cP * (3 * (c * lu N h ^ 2 * 5 ^ (N - i))))) := by gcongr
      _ = _ := by unfold cT; ring

/-- the covariant difference of the composed mean at the height `i`. -/
theorem dmea_NB {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) (μ : Fin 3) :
    s.NB x (fun ω => dif (fun b => (5 : ℂ) ^ (N - i) * Qb N i (α ω) b) (mea N i (α ω) (ψ ω)) (prj N i x, μ)) (3 * cT * (c * lu N h ^ 2 * 5 ^ (N - i))) := by
  refine (mean_NB hi (prj N i x) (f := fun x' ω => Complex.exp (Complex.I * ((5 : ℂ) ^ (N - i) * Qb N i (α ω) (prj N i x', μ))) * (Complex.exp (Complex.I * th N i (α ω) (x' + 5 ^ (N - i) • ev _ μ)) * ψ ω (x' + 5 ^ (N - i) • ev _ μ)) -
      Complex.exp (Complex.I * th N i (α ω) x') * ψ ω x') fun x' hx' => (mv hs hg hg1 1 ?_ (tr_NB hs hg hg1 H hhi hi x' μ)).mono (le_of_eq (by ring))).congr fun ω => ?_
  · rw [one_mul]; exact (dT_fib hi (mem_fib.1 hx')).trans (pow_le_L hhi)
  · have h1 := fib_add hi (prj N i x) 1 μ (fun x' => Complex.exp (Complex.I * th N i (α ω) x') * ψ ω x')
    rw [one_smul, one_mul] at h1
    have h2 : mea N i (α ω) (ψ ω) (prj N i x + ev _ μ) = (1 / 125 : ℂ) ^ (N - i) * ∑ x' ∈ MiP.fib N i (prj N i x + ev _ μ), Complex.exp (Complex.I * th N i (α ω) x') * ψ ω x' := rfl
    have h3 : mea N i (α ω) (ψ ω) (prj N i x) = (1 / 125 : ℂ) ^ (N - i) * ∑ x' ∈ MiP.fib N i (prj N i x), Complex.exp (Complex.I * th N i (α ω) x') * ψ ω x' := rfl
    show Complex.exp (Complex.I * ((5 : ℂ) ^ (N - i) * Qb N i (α ω) (prj N i x, μ))) * mea N i (α ω) (ψ ω) (prj N i x + ev _ μ) - mea N i (α ω) (ψ ω) (prj N i x) = _
    rw [h2, h3, h1, Finset.sum_sub_distrib, mul_sub, mul_left_comm, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun x' hx' => ?_
    rw [mem_fib.1 hx']

end

end

end

section

noncomputable section

open MiP
open NewLeanP5 (dT)

variable {M N h : ℕ} [NeZero M]

/-! ## Part 7: the residuals of the averages at all heights -/

theorem prj_congr {m : ℕ} (hm : m ≤ N) {x x' : Si (side M N)} (e : prj N m x' = prj N m x) : ∀ i, i ≤ m → prj N i x' = prj N i x := by
  intro i hi
  induction hk : m - i generalizing i with
  | zero => have : i = m := by omega
            subst this; exact e
  | succ k ih => rw [prj_lt (by omega : i < N) x, prj_lt (by omega : i < N) x', ih (i + 1) (by omega) (by omega)]

/-- the phases of the coarse steps are constant on a block. -/
theorem th_const (α : Bf M N) {x x' : Si (side M N)} : ∀ m, h ≤ m → m ≤ N → prj N m x' = prj N m x → th N h α x' - th N m α x' = th N h α x - th N m α x := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _ _; rw [sub_self, sub_self]
  | succ m hm ih =>
    intro hN e
    have h1 := ih (by omega) (prj_congr hN e m (by omega))
    rw [AlP.th_lt (by omega : m < N), AlP.th_lt (by omega : m < N), e] at h1
    linear_combination h1

theorem sig_ratio (κ : ℕ) : 0 ≤ 1 / 25 * sig κ / sig (κ + 1) ∧ 1 / 25 * sig κ / sig (κ + 1) ≤ 1 / 25 := by
  have h1 := EnG.sig_nonneg κ
  have h2 := EnG.sig_pos κ
  have h3 : sig κ ≤ sig (κ + 1) := by
    unfold sig; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (by positivity)
  exact ⟨by positivity, by rw [div_le_iff₀ h2]; linarith⟩

/-- the residual of the height `i` is a fixed multiple `q ≤ 25^(-(i-h))` of the residual of the height `h`, up to phases. -/
theorem res_eq {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) : ∃ q : ℝ, 0 ≤ q ∧ q ≤ (1 / 25 : ℝ) ^ (i - h) ∧ ∀ (α : Bf M N) (ψ : Sc M N) (Z : ∀ i, Sc M i), (∀ j, h ≤ j → j < N → Z (j + 1) = zdn N j α ψ (Z j)) →
    ∀ x, Z i (prj N i x) - mea N i α ψ (prj N i x) = (q : ℂ) * (Complex.exp (Complex.I * th N i α x) * (Complex.exp (-Complex.I * th N h α x) * (Z h (prj N h x) - mea N h α ψ (prj N h x)))) := by
  induction i, hhi using Nat.le_induction with
  | base =>
    refine ⟨1, zero_le_one, by simp, fun α ψ Z _ x => ?_⟩
    rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; simp
  | succ i hhi ih =>
    obtain ⟨q, q0, q1, hq⟩ := ih (by omega)
    have hk : N - i = (N - (i + 1)) + 1 := by omega
    obtain ⟨r0, r1⟩ := sig_ratio (N - (i + 1))
    rw [← hk] at r0 r1
    refine ⟨1 / 25 * sig (N - (i + 1)) / sig (N - i) * q, mul_nonneg r0 q0, ?_, fun α ψ Z hZ x => ?_⟩
    · have : i + 1 - h = (i - h) + 1 := by omega
      rw [this, pow_succ, mul_comm]
      exact mul_le_mul q1 r1 r0 (by positivity)
    · rw [hZ i hhi (by omega), AlP.zdn_sub (by omega : i < N), hq α ψ Z hZ x, AlP.th_lt (by omega : i < N) α x, mul_add, Complex.exp_add]
      have e1 : Complex.exp (-Complex.I * phs N i α (prj N (i + 1) x)) * Complex.exp (Complex.I * phs N i α (prj N (i + 1) x)) = 1 := by rw [← Complex.exp_add]; simp
      rw [Complex.ofReal_mul]
      linear_combination ((1 / 25 * sig (N - (i + 1)) / sig (N - i) : ℝ) : ℂ) * (q : ℂ) * Complex.exp (Complex.I * th N (i + 1) α x) * (Complex.exp (-Complex.I * th N h α x) * (Z h (prj N h x) - mea N h α ψ (prj N h x))) * e1

variable {s : Sys (Si (side M N))} {g c : ℝ} {α : s.Om → Bf M N} {ψ : s.Om → Sc M N}

section
variable (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (H : Half N h s α ψ c)
include hs hg hg1 H

theorem cL_le : c * lu N h ≤ 1 := by
  have h1 := lu_le (N := N) (h := h)
  have h2 := lu_pos (N := N) (h := h)
  have h3 := H.c0
  have h4 := H.c1
  nlinarith

/-- a mean over a block of the height `m`. -/
theorem mvm {m : ℕ} (hhm : h ≤ m) (hm : m ≤ N) {x₀ x : Si (side M N)} (hx : x ∈ MiP.fib N m (prj N m x₀)) {F : s.Om → ℂ} {B : ℝ} (hF : s.NB x F B) : s.NB x₀ F (3 * B) :=
  (mv hs hg hg1 1 (by rw [one_mul]; exact (dT_fib hm (mem_fib.1 hx)).trans (pow_le_L hhm)) hF).mono (le_of_eq (by ring))

/-- the mean of the covariant Laplacian over a block of the height `m ≤ h + 5`. -/
theorem lapA_mean {m : ℕ} (hhm : h ≤ m) (hm : m ≤ N) (hm5 : m ≤ h + 5) (x₀ : Si (side M N)) :
    s.NB x₀ (fun ω => (1 / 125 : ℂ) ^ (N - m) * ∑ x ∈ MiP.fib N m (prj N m x₀), lapA (α ω) (ψ ω) x) (337554 * (c * lu N h ^ 3)) := by
  have h0 := lu_pos (N := N) (h := h)
  have hc0 := H.c0
  have hc1 := H.c1
  have hcL := cL_le hs hg hg1 H
  set y := prj N m x₀ with hy
  let u : Fin 3 → s.Om → Sc M N := fun ν ω x => dif (α ω) (ψ ω) (x - ev _ ν, ν)
  have hu : ∀ ν x, s.NB x (fun ω => u ν ω x) (3 * (c * lu N h ^ 2)) := fun ν x => mv1 hs hg hg1 (dT_ev1' x ν) (H.d (x - ev _ ν, ν))
  have k1 : ∀ ν, s.NB x₀ (fun ω => fsum N ν (u ν ω) m y) (25 ^ (N - m) * (9 * (c * lu N h ^ 2))) := fun ν => fsum_NB ν hm y fun x hx =>
    (mvm hs hg hg1 H hhm hm hx (hu ν x)).mono (le_of_eq (by ring))
  have k2 : ∀ ν, s.NB x₀ (fun ω => fsum N ν (u ν ω) m (y + ev _ ν)) (25 ^ (N - m) * (27 * (c * lu N h ^ 2))) := fun ν => fsum_NB ν hm _ fun x hx => by
    refine (mv hs hg hg1 2 ?_ (hu ν x)).mono (le_of_eq (by ring))
    have h1 := dT_prj hm x₀ x
    rw [mem_fib.1 hx, ← hy] at h1
    have h2 := dT_ev1 y ν
    have h3 : 5 ^ (N - m) * (dT y (y + ev _ ν) + 1) ≤ 5 ^ (N - m) * 2 := Nat.mul_le_mul_left _ (by omega)
    have h4 : 5 ^ (N - m) ≤ 5 ^ (N - h) := pow_le_L hhm
    omega
  have k3 := ((Sys.NB.sum univ (B := fun _ => 25 ^ (N - m) * (27 * (c * lu N h ^ 2)) + 25 ^ (N - m) * (9 * (c * lu N h ^ 2))) fun ν _ => (k2 ν).sub (k1 ν)).neg).const_mul ((1 / 125 : ℂ) ^ (N - m))
  have w1 : ∀ ν x, s.NB x (fun ω => (Complex.exp (-Complex.I * α ω (x - ev _ ν, ν)) - 1) * u ν ω x) (6 * (c * lu N h ^ 3)) := by
    intro ν x
    refine (mv1 hs hg hg1 (dT_ev1' x ν) ((expm (nimul (H.a (x - ev _ ν, ν))) hcL).mul (H.d (x - ev _ ν, ν)))).mono ?_
    calc 3 * (2 * (c * lu N h) * (c * lu N h ^ 2)) = 6 * (c * lu N h ^ 3) * c := by ring
      _ ≤ 6 * (c * lu N h ^ 3) * 1 := by gcongr
      _ = _ := mul_one _
  have k4 := mean_NB hm y (x := x₀) (f := fun x ω => ∑ ν : Fin 3, (Complex.exp (-Complex.I * α ω (x - ev _ ν, ν)) - 1) * u ν ω x) (B := 54 * (c * lu N h ^ 3)) fun x hx =>
    (mvm hs hg hg1 H hhm hm hx (Sys.NB.sum univ (B := fun _ => 6 * (c * lu N h ^ 3)) fun ν _ => w1 ν x)).mono (le_of_eq (by simp; ring))
  refine ((k3.add k4).congr fun ω => ?_).mono ?_
  · rw [← mul_add]
    congr 1
    have e1 : ∀ x, lapA (α ω) (ψ ω) x = -(∑ ν : Fin 3, (u ν ω (x + ev _ ν) - u ν ω x)) + ∑ ν : Fin 3, (Complex.exp (-Complex.I * α ω (x - ev _ ν, ν)) - 1) * u ν ω x := by
      intro x
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      unfold lapA
      refine Finset.sum_congr rfl fun ν _ => ?_
      have e2 : Complex.exp (-Complex.I * α ω (x - ev _ ν, ν)) * Complex.exp (Complex.I * α ω (x - ev _ ν, ν)) = 1 := by rw [← Complex.exp_add]; simp
      simp only [u, dif, add_sub_cancel_right, sub_add_cancel]
      linear_combination (-ψ ω x) * e2
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 2
    exact Finset.sum_congr rfl fun ν _ => tele ν (u ν ω) hm y
  · rw [norm_pow]
    have e1 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
    have e2 : (1 / 125 : ℝ) ^ (N - m) * 25 ^ (N - m) = (1 / 5) ^ (N - m) := by rw [← mul_pow]; norm_num
    have e3 : (1 / 5 : ℝ) ^ (N - m) ≤ 3125 * lu N h := by
      have : N - h = (N - m) + (m - h) := by omega
      unfold lu; rw [this, pow_add]
      have h5 : (1 / 5 : ℝ) ^ 5 ≤ (1 / 5) ^ (m - h) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h6 : (0 : ℝ) < (1 / 5) ^ (N - m) := by positivity
      nlinarith
    rw [e1]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ = 108 * c * lu N h ^ 2 * ((1 / 125 : ℝ) ^ (N - m) * 25 ^ (N - m)) + 54 * (c * lu N h ^ 3) := by push_cast; ring
      _ ≤ 108 * c * lu N h ^ 2 * (3125 * lu N h) + 54 * (c * lu N h ^ 3) := by rw [e2]; gcongr
      _ = _ := by ring

theorem pot_NB [LamR] {ψ' : s.Om → Sc M N} (hψ' : ∀ x, s.NB x (fun ω => ψ' ω x) (c * lu N h)) {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx : lamHi * c ≤ 1 ∧ lamHi * x₀ ≤ lu N h) (x : Si (side M N)) :
    s.NB x (fun ω => 4 * lamR * (ψ' ω x * ψ ω x - (x₀ : ℂ) ^ 2) * ψ ω x) (c * lu N h ^ 3) := by
  have h0 := lu_pos (N := N) (h := h)
  have hc0 := H.c0
  have hc1 := H.c1
  refine ((((hψ' x).mul (H.f x)).sub (Sys.NB.const x ((x₀ : ℂ) ^ 2))).const_mul (4 * (lamR : ℂ)) |>.mul (H.f x)).mono ?_
  have e4 : ‖(4 * (lamR : ℂ) : ℂ)‖ = 4 * lamR := by
    rw [show (4 * (lamR : ℂ) : ℂ) = ((4 * lamR : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) lamR_pos.le)]
  have e2 : ‖(x₀ : ℂ) ^ 2‖ = x₀ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
  rw [e4, e2]
  have k1 : 8 * lamR ≤ lamHi ^ 2 := le_lamHi.trans (by nlinarith [one_le_lamHi])
  have k2 : lamHi ^ 2 * x₀ ^ 2 ≤ lu N h ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg lamHi_pos.le hx0) hx.2 2
  have k3 : lamHi ^ 2 * (c * lu N h) ^ 2 ≤ lu N h ^ 2 := by
    have : lamHi * (c * lu N h) ≤ lu N h := by rw [← mul_assoc]; exact mul_le_of_le_one_left h0.le hx.1
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg lamHi_pos.le (mul_nonneg hc0 h0.le)) this 2
  have k4 := mul_le_mul_of_nonneg_right k1 (sq_nonneg x₀)
  have k5 := mul_le_mul_of_nonneg_right k1 (sq_nonneg (c * lu N h))
  calc _ ≤ lu N h ^ 2 * (c * lu N h) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hc0 h0.le)
    _ = _ := by ring

/-- the mean of the phases over a block of the height `m`, five steps above `h` or the finest height. -/
theorem phase_mean {m : ℕ} (hhm : h ≤ m) (hm : m ≤ N) (hm5 : m = N ∨ m = h + 5) (x₀ : Si (side M N)) :
    s.NB x₀ (fun ω => 1 - (1 / 125 : ℂ) ^ (N - m) * ∑ x ∈ MiP.fib N m (prj N m x₀), Complex.exp (-Complex.I * th N m (α ω) x)) (1 / 2) := by
  have h0 := lu_pos (N := N) (h := h)
  have hc0 := H.c0
  have hc1 := H.c1
  have e0 : (1 / 125 : ℂ) ^ (N - m) * ∑ _x ∈ MiP.fib N m (prj N m x₀), (1 : ℂ) = 1 := by
    rw [Finset.sum_const, card_fib hm, nsmul_eq_mul, mul_one]; push_cast; rw [← mul_pow]; norm_num
  have h1 : s.NB x₀ (fun ω => (1 / 125 : ℂ) ^ (N - m) * ∑ x ∈ MiP.fib N m (prj N m x₀), (Complex.exp (-Complex.I * th N m (α ω) x) - 1)) (1 / 2) := by
    refine mean_NB hm _ (f := fun x ω => Complex.exp (-Complex.I * th N m (α ω) x) - 1) fun x hx => ?_
    rcases hm5 with rfl | rfl
    · refine ((Sys.NB.const x₀ (0 : ℂ)).congr fun ω => ?_).mono (by norm_num)
      rw [AlP.th_self]; simp
    · have k1 := mvm hs hg hg1 H hhm hm hx (th_up hs hg hg1 H hhm x)
      have k2 : (5 : ℝ) ^ (N - (h + 5)) * lu N h = (1 / 5) ^ 5 := by
        have : N - h = (N - (h + 5)) + 5 := by omega
        unfold lu; rw [this, pow_add, ← mul_assoc, ← mul_pow]; norm_num
      have k3 : 3 * (216 * (5 ^ (N - (h + 5)) * (c * lu N h))) ≤ 1 / 4 := by
        calc _ = 648 * c * (5 ^ (N - (h + 5)) * lu N h) := by ring
          _ ≤ 648 * 1 * (1 / 5) ^ 5 := by rw [k2]; gcongr
          _ ≤ _ := by norm_num
      exact (expm (nimul (k1.mono k3)) (by norm_num)).mono (by norm_num)
  refine h1.neg.congr fun ω => ?_
  rw [Finset.sum_sub_distrib, mul_sub, e0]; ring

/-- the bound of the residual. -/
def cR : ℝ := ca ^ 2 * 675114

omit hs hg hg1 H in
theorem cR_pos : 0 < cR := by have := ca_pos; unfold cR; positivity

theorem res_NB [LamR] (hhN : h < N) {ψ' : s.Om → Sc M N} (hψ' : ∀ x, s.NB x (fun ω => ψ' ω x) (c * lu N h)) {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx : lamHi * c ≤ 1 ∧ lamHi * x₀ ≤ lu N h) {ζ : s.Om → Sc M h}
    (hE : ∀ ω x, eqS h x₀ (α ω) (ψ ω) (ψ' ω) (ζ ω) x = 0) (x : Si (side M N)) : s.NB x (fun ω => ζ ω (prj N h x) - mea N h (α ω) (ψ ω) (prj N h x)) (cR * (c * lu N h)) := by
  have h0 := lu_pos (N := N) (h := h)
  have hc0 := H.c0
  have hc1 := H.c1
  have ha := ca_pos
  obtain ⟨m, hhm, hm, hm5, hm5'⟩ : ∃ m, h ≤ m ∧ m ≤ N ∧ m ≤ h + 5 ∧ (m = N ∨ m = h + 5) := by
    rcases le_total N (h + 5) with h1 | h1
    · exact ⟨N, hhN.le, le_rfl, h1, Or.inl rfl⟩
    · exact ⟨h + 5, by omega, h1, le_rfl, Or.inr rfl⟩
  have hp := (pc_bd hhN).1
  have hp0 : 0 < pc N h := lt_of_lt_of_le (by positivity) hp
  have hF := phase_mean hs hg hg1 H hhm hm hm5' x
  have hP := mean_NB hm (prj N m x) (x := x) (f := fun x' ω => 4 * lamR * (ψ' ω x' * ψ ω x' - (x₀ : ℂ) ^ 2) * ψ ω x') fun x' hx' =>
    mvm hs hg hg1 H hhm hm hx' (pot_NB hs hg hg1 H hψ' hx0 hx x')
  have hS := (lapA_mean hs hg hg1 H hhm hm hm5 x).add hP
  have h1 := (((ebI (th_le hs hg hg1 H le_rfl x) le_rfl).mul (ebn (th_le hs hg hg1 H hhm x) le_rfl)).mul ((hF.inv (by norm_num)).mul hS)).const_mul ((pc N h : ℂ)⁻¹)
  refine (h1.congr fun ω => ?_).mono ?_
  · set r := ζ ω (prj N h x) - mea N h (α ω) (ψ ω) (prj N h x) with hr
    have hG := hF.one_sub_ne_zero (by norm_num) ω
    rw [sub_sub_cancel] at hG ⊢
    set G := (1 / 125 : ℂ) ^ (N - m) * ∑ x' ∈ MiP.fib N m (prj N m x), Complex.exp (-Complex.I * th N m (α ω) x') with hGd
    have e1 : ∀ x' ∈ MiP.fib N m (prj N m x), lapA (α ω) (ψ ω) x' + 4 * lamR * (ψ' ω x' * ψ ω x' - (x₀ : ℂ) ^ 2) * ψ ω x' =
        (pc N h : ℂ) * (Complex.exp (-Complex.I * th N h (α ω) x) * Complex.exp (Complex.I * th N m (α ω) x) * r) * Complex.exp (-Complex.I * th N m (α ω) x') := by
      intro x' hx'
      have e2 := mem_fib.1 hx'
      have e3 := th_const (h := h) (α ω) m hhm hm e2
      have e4 := prj_congr hm e2 h hhm
      have e5 := hE ω x'
      unfold eqS at e5
      rw [e4] at e5
      have e6 : Complex.exp (-Complex.I * th N h (α ω) x) * Complex.exp (Complex.I * th N m (α ω) x) * Complex.exp (-Complex.I * th N m (α ω) x') = Complex.exp (-Complex.I * th N h (α ω) x') := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; linear_combination Complex.I * e3
      have e7 : (pc N h : ℂ) * (Complex.exp (-Complex.I * th N h (α ω) x) * Complex.exp (Complex.I * th N m (α ω) x) * r) * Complex.exp (-Complex.I * th N m (α ω) x') =
          (pc N h : ℂ) * (Complex.exp (-Complex.I * th N h (α ω) x') * r) := by rw [← e6]; ring
      rw [e7, hr]
      have e8 : (pc N h : ℂ) = ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) := rfl
      rw [e8]; linear_combination e5
    have e9 : (1 / 125 : ℂ) ^ (N - m) * ∑ x' ∈ MiP.fib N m (prj N m x), lapA (α ω) (ψ ω) x' + (1 / 125 : ℂ) ^ (N - m) * ∑ x' ∈ MiP.fib N m (prj N m x), 4 * lamR * (ψ' ω x' * ψ ω x' - (x₀ : ℂ) ^ 2) * ψ ω x' =
        (pc N h : ℂ) * (Complex.exp (-Complex.I * th N h (α ω) x) * Complex.exp (Complex.I * th N m (α ω) x) * r) * G := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl e1, ← Finset.mul_sum, hGd]; ring
    rw [e9]
    have hpc : (pc N h : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have f1 : Complex.exp (Complex.I * th N h (α ω) x) * Complex.exp (-Complex.I * th N h (α ω) x) = 1 := by rw [← Complex.exp_add]; simp
    have f2 : Complex.exp (-Complex.I * th N m (α ω) x) * Complex.exp (Complex.I * th N m (α ω) x) = 1 := by rw [← Complex.exp_add]; simp
    have f3 : (pc N h : ℂ)⁻¹ * (pc N h : ℂ) = 1 := inv_mul_cancel₀ hpc
    have f4 : G⁻¹ * G = 1 := inv_mul_cancel₀ hG
    calc r = ((pc N h : ℂ)⁻¹ * (pc N h : ℂ)) * (G⁻¹ * G) * (Complex.exp (Complex.I * th N h (α ω) x) * Complex.exp (-Complex.I * th N h (α ω) x)) *
          (Complex.exp (-Complex.I * th N m (α ω) x) * Complex.exp (Complex.I * th N m (α ω) x)) * r := by rw [f1, f2, f3, f4]; ring
      _ = _ := by ring
  · have e1 : ‖((pc N h : ℂ))⁻¹‖ ≤ (lu N h ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hp0.le]
      exact inv_anti₀ (by positivity) hp
    have e2 : (1 - 1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [e2]
    calc _ ≤ (lu N h ^ 2)⁻¹ * (ca * ca * (2 * (337554 * (c * lu N h ^ 3) + 3 * (c * lu N h ^ 3)))) := by gcongr
      _ = cR * (c * lu N h) * ((lu N h ^ 2)⁻¹ * lu N h ^ 2) := by unfold cR; ring
      _ = _ := by rw [inv_mul_cancel₀ (by positivity), mul_one]

end

end

end

section

noncomputable section

open MiP
open NewLeanP5 (dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g c : ℝ} {α : s.Om → Bf M N} {ψ : s.Om → Sc M N}

/-! ## Part 8: the levels between, for one half of a family -/

/-- the constant of the data and the constant of their differences. -/
def cZ : ℝ := 3 * ca + ca ^ 2 * cR
def cDf : ℝ := 3 * cT + ca ^ 2 * cR * (3 * ca + 1)

/-- the data of the heights `h ≤ i ≤ N` that belong to one half of a critical family. -/
structure HLev [LamR] (N h : ℕ) (x₀ : ℝ) (α : s.Om → Bf M N) (ψ ψ' : s.Om → Sc M N) (Z : s.Om → ∀ i, Sc M i) : Prop where
  top : h = N → ∀ ω x, Z ω h (prj N h x) = ψ ω x
  sca : h < N → ∀ ω x, eqS h x₀ (α ω) (ψ ω) (ψ' ω) (Z ω h) x = 0
  lev : ∀ ω j, h ≤ j → j < N → Z ω (j + 1) = zdn N j (α ω) (ψ ω) (Z ω j)

section
variable [LamR]
variable (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (H : Half N h s α ψ c) {ψ' : s.Om → Sc M N} (hψ' : ∀ x, s.NB x (fun ω => ψ' ω x) (c * lu N h)) {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx : lamHi * c ≤ 1 ∧ lamHi * x₀ ≤ lu N h)
  {Z : s.Om → ∀ i, Sc M i} (hZ : HLev N h x₀ α ψ ψ' Z)
include hs hg hg1 H hψ' hx0 hx hZ

theorem res_h (hhN : h ≤ N) (x : Si (side M N)) : s.NB x (fun ω => Z ω h (prj N h x) - mea N h (α ω) (ψ ω) (prj N h x)) (cR * (c * lu N h)) := by
  rcases hhN.lt_or_eq with h1 | h1
  · exact res_NB hs hg hg1 H h1 hψ' hx0 hx (hZ.sca h1) x
  · refine ((Sys.NB.const x (0 : ℂ)).congr fun ω => ?_).mono ?_
    · rw [hZ.top h1 ω x]
      subst h1
      rw [AlP.mea_self, prj_self, sub_self]
    · rw [norm_zero]; exact mul_nonneg cR_pos.le (mul_nonneg H.c0 lu_pos.le)

theorem res_up {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) :
    s.NB x (fun ω => Z ω i (prj N i x) - mea N i (α ω) (ψ ω) (prj N i x)) (ca ^ 2 * cR * ((1 / 25) ^ (i - h) * (c * lu N h))) := by
  obtain ⟨q, q0, q1, hq⟩ := res_eq (M := M) hhi hi
  have h1 := ((ebI (th_le hs hg hg1 H hhi x) le_rfl).mul ((ebn (th_le hs hg hg1 H le_rfl x) le_rfl).mul (res_h hs hg hg1 H hψ' hx0 hx hZ (hhi.trans hi) x))).const_mul (q : ℂ)
  refine (h1.congr fun ω => hq (α ω) (ψ ω) (Z ω) (hZ.lev ω) x).mono ?_
  have ha := ca_pos
  have hR := cR_pos
  have h0 := lu_pos (N := N) (h := h)
  have hc0 := H.c0
  rw [Complex.norm_real, Real.norm_of_nonneg q0]
  calc _ ≤ (1 / 25 : ℝ) ^ (i - h) * (ca * (ca * (cR * (c * lu N h)))) := by gcongr
    _ = _ := by ring

theorem Z_up {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) : s.NB x (fun ω => Z ω i (prj N i x)) (cZ * (c * lu N h)) := by
  refine (((mea_up hs hg hg1 H hhi hi x).add (res_up hs hg hg1 H hψ' hx0 hx hZ hhi hi x)).congr fun ω => by ring).mono ?_
  have ha := ca_pos
  have hR := cR_pos
  have h0 := lu_pos (N := N) (h := h)
  have hc0 := H.c0
  have h1 : (1 / 25 : ℝ) ^ (i - h) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc _ ≤ 3 * ca * (c * lu N h) + ca ^ 2 * cR * (1 * (c * lu N h)) := by gcongr
    _ = _ := by unfold cZ; ring

theorem dZ_up {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) (μ : Fin 3) :
    s.NB x (fun ω => dif (fun b => (5 : ℂ) ^ (N - i) * Qb N i (α ω) b) (Z ω i) (prj N i x, μ)) (cDf * (c * lu N h ^ 2 * 5 ^ (N - i))) := by
  have r0 := res_up hs hg hg1 H hψ' hx0 hx hZ hhi hi x
  have r1 := mv hs hg hg1 1 (x := x) (x' := x + 5 ^ (N - i) • ev _ μ) (by rw [one_mul]; exact (dT_ev x _ μ).trans (pow_le_L hhi)) (res_up hs hg hg1 H hψ' hx0 hx hZ hhi hi (x + 5 ^ (N - i) • ev _ μ))
  rw [prj_add hi] at r1
  refine (((dmea_NB hs hg hg1 H hhi hi x μ).add (((ebI (A_up hs hg hg1 H hhi hi x μ) le_rfl).mul r1).sub r0)).congr fun ω => ?_).mono ?_
  · simp only [dif]; ring
  · have ha := ca_pos
    have hR := cR_pos
    have h0 := lu_pos (N := N) (h := h)
    have hc0 := H.c0
    have h1 : (1 / 25 : ℝ) ^ (i - h) * (c * lu N h) ≤ c * lu N h ^ 2 * 5 ^ (N - i) := by
      have e1 : N - h = (N - i) + (i - h) := by omega
      have e2 : lu N h * 5 ^ (N - i) = (1 / 5 : ℝ) ^ (i - h) := by
        unfold lu; rw [e1, pow_add, mul_right_comm, ← mul_pow]; norm_num
      have e3 : (1 / 25 : ℝ) ^ (i - h) ≤ (1 / 5) ^ (i - h) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc _ ≤ (1 / 5 : ℝ) ^ (i - h) * (c * lu N h) := by gcongr
        _ = _ := by rw [← e2]; ring
    calc _ = 3 * cT * (c * lu N h ^ 2 * 5 ^ (N - i)) + ca ^ 2 * cR * (3 * ca + 1) * ((1 / 25 : ℝ) ^ (i - h) * (c * lu N h)) := by ring
      _ ≤ 3 * cT * (c * lu N h ^ 2 * 5 ^ (N - i)) + ca ^ 2 * cR * (3 * ca + 1) * (c * lu N h ^ 2 * 5 ^ (N - i)) := by gcongr
      _ = _ := by unfold cDf; ring

end

/-- the constant of `MinF4`: an absolute number, the same for all `δ, Mc, g` and all constants of Lemma 6.3. -/
def cF : ℝ := 9 + 2 * 3 ^ 23 + cZ + cDf

theorem cZ_pos : 0 < cZ := by have := ca_pos; have := cR_pos; unfold cZ; positivity
theorem cDf_pos : 0 < cDf := by have := ca_pos; have := cR_pos; have := cT_pos; unfold cDf; positivity

end

end

end LeP

open MiP LeP in
/-- **F4: the levels between** (6.3 (b)), for every rate `g ≤ 1` and all constants `MinC`; of the smallness of the ball `c₀` only `lamHi c₀ ≤ 1` is used. -/
theorem minF4All [LamR] : MinF4All := by
  intro δ Mc g k _ _ hg hg1
  have hZ0 := cZ_pos
  have hD0 := cDf_pos
  refine ⟨cF, by unfold cF; linarith [pow_pos (by norm_num : (0 : ℝ) < 3) 23], ?_⟩
  intro M N h _ hhN K x₀ hx0 hx s hs F Z Z' c hc0 hc hcrit hlev hF i hhi hi x μ
  have hc1 : c ≤ 1 := hc.trans k.c₀_le
  have h0 := lu_pos (N := N) (h := h)
  have h3 : (0 : ℝ) < 3 ^ 23 := by positivity
  have h5 : (0 : ℝ) < 5 ^ (N - i) := by positivity
  have hxl : lamHi * c ≤ 1 ∧ lamHi * x₀ ≤ lu N h := by
    refine ⟨by have := k.lam_le hc; linarith, ?_⟩
    have h1 : lamHi * (x₀ * 5 ^ (N - h)) ≤ 1 := by have := k.lam_le₂ hx; linarith
    have h2 := lu_mul (N := N) (h := h)
    calc lamHi * x₀ = lamHi * (x₀ * 5 ^ (N - h)) * lu N h := by linear_combination (-(lamHi * x₀)) * h2
      _ ≤ 1 * lu N h := mul_le_mul_of_nonneg_right h1 h0.le
      _ = lu N h := one_mul _
  have H1 : Half N h s (fun ω => (F ω).α) (fun ω => (F ω).ψ) c :=
    ⟨hc0, hc1, hF.α_le, fun b ν => lu_sq (N := N) (h := h) ▸ hF.dα_le b ν, hF.ψ_le, fun b => lu_sq (N := N) (h := h) ▸ hF.dψ_le b⟩
  have H2 : Half N h s (fun ω => -(F ω).α) (fun ω => (F ω).ψ') c :=
    ⟨hc0, hc1, fun b => (hF.α_le b).neg, fun b ν => ((H1.da b ν).neg).congr fun ω => by simp only [Pi.neg_apply]; ring, hF.ψ'_le, fun b => lu_sq (N := N) (h := h) ▸ hF.dψ'_le b⟩
  have L1 : HLev N h x₀ (fun ω => (F ω).α) (fun ω => (F ω).ψ) (fun ω => (F ω).ψ') Z :=
    ⟨fun e ω x => ((hcrit ω).top e x).1, fun e ω x => ((hcrit ω).sca e x).1, fun ω => (hlev ω).z⟩
  have L2 : HLev N h x₀ (fun ω => -(F ω).α) (fun ω => (F ω).ψ') (fun ω => (F ω).ψ) Z' :=
    ⟨fun e ω x => ((hcrit ω).top e x).2, fun e ω x => ((hcrit ω).sca e x).2, fun ω => (hlev ω).z'⟩
  have m1 : cZ * (c * lu N h) ≤ cF * c * (1 / 5 : ℝ) ^ (N - h) := by
    show _ ≤ cF * c * lu N h
    have : cZ ≤ cF := by unfold cF; linarith
    calc _ = cZ * c * lu N h := by ring
      _ ≤ _ := by gcongr
  have m2 : cDf * (c * lu N h ^ 2 * 5 ^ (N - i)) ≤ cF * c * (1 / 25 : ℝ) ^ (N - h) * 5 ^ (N - i) := by
    rw [lu_sq]
    have : cDf ≤ cF := by unfold cF; linarith
    calc _ = cDf * c * lu N h ^ 2 * 5 ^ (N - i) := by ring
      _ ≤ _ := by gcongr
  refine ⟨(Z_up hs hg.le hg1 H1 hF.ψ'_le hx0 hxl L1 hhi hi x).mono m1, (Z_up hs hg.le hg1 H2 hF.ψ_le hx0 hxl L2 hhi hi x).mono m1,
    (dZ_up hs hg.le hg1 H1 hF.ψ'_le hx0 hxl L1 hhi hi x μ).mono m2, ?_, ?_, ?_⟩
  · refine ((dZ_up hs hg.le hg1 H2 hF.ψ_le hx0 hxl L2 hhi hi x μ).congr fun ω => ?_).mono m2
    congr 1
    funext b
    rw [AlP.Qb_neg hi]; simp
  · refine (Q_up hs hg.le hg1 H1 hhi hi x μ).mono ?_
    show _ ≤ cF * c * lu N h
    have : 9 ≤ cF := by unfold cF; linarith
    calc _ = 9 * c * lu N h := by ring
      _ ≤ _ := by gcongr
  · rintro ⟨y, d⟩ rfl
    refine (cur_up hs hg.le hg1 H1 hhi hi x d).mono ?_
    rw [lu_sq]
    have : 2 * 3 ^ 23 ≤ cF := by unfold cF; linarith
    calc _ = 2 * 3 ^ 23 * c * lu N h ^ 2 * 5 ^ (N - i) := by ring
      _ ≤ _ := by gcongr

end PaperLean

#print axioms PaperLean.minF4All
