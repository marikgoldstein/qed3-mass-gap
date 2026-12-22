import PaperIndG
import PaperComProof
import PaperGeoProof
import PaperCenProof
import PaperElpProof
import PaperVacProof
import PaperCooProof

/-!
# One step of the flow keeps admissible families of configurations; the tower of centres (proofs of `AdmStepN`, `AdmStep`, `TowBd`; modules `PaperIndF`, `PaperIndG`)

1 real angles in the radial gauge (`radR_small`, `foldA_gd`). 2 axial labels do not see fine gauge functions (`zf_gt`, `tf_gt`). 3, 4 the labels of the centre are those of the solution `foF` with the folded data of a reference (`cenHat`, `cenRef`).
5, 6 the folded solutions as a family over the folded system, their distance from the reference one height finer (`foF_fam`, `cmpF`, `cmpAx`). 7 the links of a step around a reference (`lnk_cen`, `lnk_ref`). 8 the displacement of the data and its size (`dZ`, `dA`, `dsp_DBd`).
9, 10 the new configuration is represented by the displaced data (`newRef`), the reference of the next height (`coreStep`). 11, 12 the reference in a ball of held sites (`ballRef`). 13, 14 the labels relative to the centre (`liv_DBd`, `cn_L`, `labLe_held`). 15 what a step reads (`cn_agr`, `OKw_loc`).
16 two references of one configuration (`two_ref`). 17, 18 the reference of the next height for one state (`refLive`, `refHeld`). 19 the gauge function (`gamP`): chosen from the configurations on the ball alone, so that it does not see far regions. 20, 21 the step (`stepP`). 22, 23 the numbers (`bn`, `nums`). 24 `admStepN`. 25, 26 the tower (`towBd`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! # Part 1: real angles in the radial gauge -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

section
variable {n : ℕ} [NeZero n]

/-- the links with the angles `A`. -/
def cx (A : Bo n → ℝ) : Bo n → Circle := fun b => Circle.exp (A b)

theorem exp_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) : ∏ j ∈ S, Circle.exp (f j) = Circle.exp (∑ j ∈ S, f j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Circle.exp_add]

/-- the sum of the angles along a run, along the radial path. -/
def runR (A : Bo n → ℝ) (x : Si n) (μ : Fin 3) (t : ℤ) : ℝ :=
  if 0 ≤ t then ∑ j ∈ range t.toNat, A (x + j • ev n μ, μ) else ∑ j ∈ range (-t).toNat, -A (x - (j + 1) • ev n μ, μ)
def radR (A : Bo n → ℝ) (y₀ x : Si n) : ℝ :=
  runR A y₀ 2 (x 2 - y₀ 2).valMinAbs + runR A (y₀ + (x 2 - y₀ 2).valMinAbs • ev n 2) 1 (x 1 - y₀ 1).valMinAbs +
    runR A (y₀ + (x 2 - y₀ 2).valMinAbs • ev n 2 + (x 1 - y₀ 1).valMinAbs • ev n 1) 0 (x 0 - y₀ 0).valMinAbs

theorem runZ_cx (A : Bo n → ℝ) (x : Si n) (μ : Fin 3) (t : ℤ) : runZ (cx A) x μ t = Circle.exp (runR A x μ t) := by
  unfold runZ runR cx
  split_ifs
  · exact exp_sum _ _
  · rw [← exp_sum]; exact Finset.prod_congr rfl fun j _ => (Circle.exp_neg _).symm

theorem radG_cx (A : Bo n → ℝ) (y₀ x : Si n) : radG (cx A) y₀ x = Circle.exp (radR A y₀ x) := by
  rw [CeP.radG_eq, runZ_cx, runZ_cx, runZ_cx, ← Circle.exp_add, ← Circle.exp_add]; rfl

theorem runR_smul (t : ℝ) (A : Bo n → ℝ) (x : Si n) (μ : Fin 3) (j : ℤ) : runR (fun b => t * A b) x μ j = t * runR A x μ j := by
  unfold runR
  split_ifs
  · rw [Finset.mul_sum]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem radR_smul (t : ℝ) (A : Bo n → ℝ) (y₀ x : Si n) : radR (fun b => t * A b) y₀ x = t * radR A y₀ x := by
  unfold radR; rw [runR_smul, runR_smul, runR_smul]; ring

theorem radR_self (A : Bo n → ℝ) (y₀ : Si n) : radR A y₀ y₀ = 0 := by
  have e : ∀ i : Fin 3, (y₀ i - y₀ i).valMinAbs = 0 := fun i => by rw [sub_self, ZMod.valMinAbs_zero]
  unfold radR; rw [e, e, e]; simp [runR]

/-- the angles after the gauge transformation with the real function `R`. -/
def gd (A : Bo n → ℝ) (R : Si n → ℝ) (b : Bo n) : ℝ := A b + R b.1 - R (b.1 + ev n b.2)

theorem guC_cx (A : Bo n → ℝ) (R : Si n → ℝ) : guC (fun x => Circle.exp (R x)) (cx A) = cx (gd A R) := by
  funext b
  show Circle.exp (R b.1) * Circle.exp (A b) * (Circle.exp (R (b.1 + ev n b.2)))⁻¹ = Circle.exp (A b + R b.1 - R (b.1 + ev n b.2))
  rw [← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_add]; congr 1; ring

/-- the real curvature of real angles. -/
def cuR (A : Bo n → ℝ) (p : Pl n) : ℝ := A (p.1, p.2.1.1) + A (p.1 + ev n p.2.1.1, p.2.1.2) - A (p.1 + ev n p.2.1.2, p.2.1.1) - A (p.1, p.2.1.2)

theorem plC_cx (A : Bo n → ℝ) (p : Pl n) : CeP.plC (cx A) p = Circle.exp (cuR A p) := by
  unfold CeP.plC cx cuR
  rw [← Circle.exp_neg, ← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_add, ← Circle.exp_add]; congr 1

theorem arg_exp' {r : ℝ} (h : |r| ≤ 3) : Complex.arg ((Circle.exp r : Circle) : ℂ) = r := by
  have h1 := abs_le.1 h
  exact Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

/-- the four sites of a plaquette lie in the ball. -/
def pB (s : ℕ) (y₀ : Si n) (p : Pl n) : Prop := ∀ i j : Fin 2, dT (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) y₀ ≤ s

/-- **real angles in the radial gauge are small** if the curvature is small. -/
theorem radR_small {s : ℕ} (hn : 4 * s + 4 ≤ n) {Ω : ℝ} (hΩ : 0 ≤ Ω) (A : Bo n → ℝ) (y₀ : Si n) (hp : ∀ p : Pl n, pB s y₀ p → |cuR A p| ≤ Ω)
    (b : Bo n) (h1 : dT b.1 y₀ ≤ s) (h2 : dT (b.1 + ev n b.2) y₀ ≤ s) : |gd A (radR A y₀) b| ≤ 2 * s * Ω := by
  set D := gd A (radR A y₀) b with hD
  obtain ⟨t, ht, t1, t2, t3⟩ : ∃ t : ℝ, 0 < t ∧ t * |D| ≤ 1 ∧ t * (2 * s * Ω) ≤ 1 ∧ t * Ω ≤ 1 := by
    have h0 : 0 ≤ 2 * (s : ℝ) * Ω := by positivity
    refine ⟨(1 + |D| + 2 * s * Ω + Ω)⁻¹, inv_pos.2 (by have := abs_nonneg D; linarith), ?_, ?_, ?_⟩ <;>
    · rw [inv_mul_le_iff₀ (by have := abs_nonneg D; linarith)]; have := abs_nonneg D; linarith
  have h3 := (radLaw n (cx fun b => t * A b) y₀).2.2 s (t * Ω) hn (by positivity) (by linarith) (fun p hq => by
    rw [CeP.plC_coe, plC_cx]
    have e : cuR (fun b => t * A b) p = t * cuR A p := by unfold cuR; ring
    have h4 : |t * cuR A p| ≤ t * Ω := by rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (hp p hq) ht.le
    rw [e, arg_exp' (by linarith)]; exact h4) b h1 h2
  have e1 : guC (radG (cx fun b => t * A b) y₀) (cx fun b => t * A b) b = Circle.exp (t * D) := by
    have e2 : radG (cx fun b => t * A b) y₀ = fun x => Circle.exp (radR (fun b => t * A b) y₀ x) := funext fun x => radG_cx _ _ _
    rw [e2, guC_cx]
    show Circle.exp _ = _
    congr 1
    rw [hD]; unfold gd; rw [radR_smul, radR_smul]; ring
  rw [e1, arg_exp' (by rw [abs_mul, abs_of_pos ht]; linarith), abs_mul, abs_of_pos ht] at h3
  have h5 : t * |D| ≤ t * (2 * s * Ω) := by linarith
  exact le_of_mul_le_mul_left h5 ht

/-- folded angles after a gauge transformation. -/
theorem foldA_gd {s : ℕ} (hn : 4 * s + 4 ≤ n) (y₀ : Si n) (A : Bo n → ℝ) (R : Si n → ℝ) (h1 : ∀ b : Bo n, dT b.1 y₀ ≤ s → dT (b.1 + ev n b.2) y₀ ≤ s → |A b| ≤ 3 ∧ |gd A R b| ≤ 3) (b : Bo n) :
    foldA s y₀ (cx (gd A R)) b = foldA s y₀ (cx A) b + R (fold s y₀ b.1) - R (fold s y₀ (b.1 + ev n b.2)) := by
  have hs : b.1 b.2 + 1 - y₀ b.2 = b.1 b.2 - y₀ b.2 + 1 := by ring
  unfold foldA
  simp only
  split_ifs with h2 h3
  · have e := CeP.fold_fwd y₀ b.1 b.2 h2
    have h := h1 (fold s y₀ b.1, b.2) (CeP.fold_ball hn y₀ _) (by show dT (fold s y₀ b.1 + ev n b.2) y₀ ≤ s; rw [e]; exact CeP.fold_ball hn y₀ _)
    show Complex.arg ((Circle.exp (gd A R (fold s y₀ b.1, b.2)) : Circle) : ℂ) = Complex.arg ((Circle.exp (A (fold s y₀ b.1, b.2)) : Circle) : ℂ) + _ - _
    rw [arg_exp' h.1, arg_exp' h.2, ← e]; rfl
  · have e := CeP.fold_bwd y₀ b.1 b.2 h3
    have h := h1 (fold s y₀ (b.1 + ev n b.2), b.2) (CeP.fold_ball hn y₀ _) (by show dT (fold s y₀ (b.1 + ev n b.2) + ev n b.2) y₀ ≤ s; rw [e]; exact CeP.fold_ball hn y₀ _)
    show -Complex.arg ((Circle.exp (gd A R (fold s y₀ (b.1 + ev n b.2), b.2)) : Circle) : ℂ) = -Complex.arg ((Circle.exp (A (fold s y₀ (b.1 + ev n b.2), b.2)) : Circle) : ℂ) + _ - _
    rw [arg_exp' h.1, arg_exp' h.2]
    show -(A _ + R (fold s y₀ (b.1 + ev n b.2)) - R (fold s y₀ (b.1 + ev n b.2) + ev n b.2)) = _
    rw [e]; ring
  · have e : foldZ n s (b.1 b.2 + 1 - y₀ b.2) = foldZ n s (b.1 b.2 - y₀ b.2) := by
      rcases CeP.foldZ_succ hn (b.1 b.2 - y₀ b.2) with h | h | h
      · rw [hs, h]
      · exact absurd (by rw [hs, h]) h2
      · exact absurd (by rw [hs, h]) h3
    have e2 : fold s y₀ (b.1 + ev n b.2) = fold s y₀ b.1 := by
      funext i
      unfold fold
      by_cases hi : i = b.2
      · subst hi; rw [CeP.ev_at, e]
      · rw [CeP.ev_ne _ hi]
    rw [e2]; ring

/-- the value of a folded angle at a bond of the ball. -/
theorem foldA_val {s : ℕ} (hn : 4 * s + 4 ≤ n) (hs : 1 ≤ s) (y₀ : Si n) (A : Bo n → ℝ) (h1 : ∀ b : Bo n, dT b.1 y₀ ≤ s → dT (b.1 + ev n b.2) y₀ ≤ s → |A b| ≤ 3) (b : Bo n) :
    foldA s y₀ (cx A) b = 0 ∨ (dT (fold s y₀ b.1) y₀ ≤ s ∧ dT (fold s y₀ b.1 + ev n b.2) y₀ ≤ s ∧ foldA s y₀ (cx A) b = A (fold s y₀ b.1, b.2)) ∨
      (dT (fold s y₀ (b.1 + ev n b.2)) y₀ ≤ s ∧ dT (fold s y₀ (b.1 + ev n b.2) + ev n b.2) y₀ ≤ s ∧ foldA s y₀ (cx A) b = -A (fold s y₀ (b.1 + ev n b.2), b.2)) := by
  unfold foldA
  simp only
  split_ifs with h2 h3
  · have e := CeP.fold_fwd y₀ b.1 b.2 h2
    have h4 : dT (fold s y₀ b.1 + ev n b.2) y₀ ≤ s := by rw [e]; exact CeP.fold_ball hn y₀ _
    exact Or.inr (Or.inl ⟨CeP.fold_ball hn y₀ _, h4, arg_exp' (h1 (fold s y₀ b.1, b.2) (CeP.fold_ball hn y₀ _) h4)⟩)
  · have e := CeP.fold_bwd y₀ b.1 b.2 h3
    have h4 : dT (fold s y₀ (b.1 + ev n b.2) + ev n b.2) y₀ ≤ s := by rw [e]; exact CeP.fold_ball hn y₀ _
    exact Or.inr (Or.inr ⟨CeP.fold_ball hn y₀ _, h4, by rw [show cx A (fold s y₀ (b.1 + ev n b.2), b.2) = Circle.exp (A (fold s y₀ (b.1 + ev n b.2), b.2)) from rfl, arg_exp' (h1 (fold s y₀ (b.1 + ev n b.2), b.2) (CeP.fold_ball hn y₀ _) h4)]⟩)
  · exact Or.inl rfl

/-- the folded angles read the angles in the ball only. -/
theorem foldA_cg {s : ℕ} (hn : 4 * s + 4 ≤ n) (hs : 1 ≤ s) (y₀ : Si n) {A A' : Bo n → ℝ} (h : ∀ b : Bo n, dT b.1 y₀ ≤ s → dT (b.1 + ev n b.2) y₀ ≤ s → A b = A' b) : foldA s y₀ (cx A) = foldA s y₀ (cx A') :=
  (foldLaw n s hn hs y₀).2.2.2.2 _ _ fun b h1 h2 => by unfold cx; rw [h b h1 h2]

end

end
end AdS
end PaperLean

/-! # Part 2: axial labels do not see fine gauge functions; the centre in the gauge of a reference -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {x₀ : ℝ}

/-! ## real configurations -/

theorem cj_of_im {X : Type} {f : X → ℂ} (h : ∀ x, (f x).im = 0) : MiP.cj f = f := funext fun x => Complex.conj_eq_iff_im.2 (h x)

theorem dat_real [LamR] {F : FF M N} (hF : F.Real) (y : Si (side M h)) : F.dat' h x₀ y = (starRingEnd ℂ) (F.dat h x₀ y) := by
  show _ = (starRingEnd ℂ) (PaperLean.dat N h x₀ F.α F.ψ F.ψ' y)
  have e1 : MiP.cj F.ψ = F.ψ' := funext fun x => (hF.1 x).symm
  have e2 : MiP.cj F.ψ' = F.ψ := by rw [← e1, MiP.cj_cj]
  rw [ElP.dat_cj, cj_of_im hF.2, e1, e2]; rfl

theorem Qb_real (hh : h ≤ N) {F : FF M N} (hF : F.Real) (b : Bo (side M h)) : ((Qb N h F.α b).re : ℂ) = Qb N h F.α b :=
  Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (AlP.Qb_im F.α hF.2 h hh b))

theorem phs_real (hh : h < N) {F : FF M N} (hF : F.Real) (x : Si (side M (h + 1))) : ((phs N h F.α x).re : ℂ) = phs N h F.α x := by
  refine Complex.conj_eq_iff_re.1 ?_
  have h1 : (starRingEnd ℂ) (MiP.twS h (Qb N (h + 1) F.α) x) = MiP.twS h (Qb N (h + 1) F.α) x := by
    rw [← MiP.twS_cj, cj_of_im (AlP.Qb_im F.α hF.2 (h + 1) (by omega))]
  unfold phs
  rw [map_mul, map_pow, show (starRingEnd ℂ) (5 : ℂ) = 5 from Complex.conj_ofNat 5]
  exact congrArg _ h1

/-- the angles of the averaged links of the height `h`. -/
def ang (h : ℕ) (F : FF M N) (b : Bo (side M h)) : ℝ := 5 ^ (N - h) * (Qb N h F.α b).re

theorem ang_eq (hh : h ≤ N) {F : FF M N} (hF : F.Real) (b : Bo (side M h)) : ((ang h F b : ℝ) : ℂ) = 5 ^ (N - h) * Qb N h F.α b := by
  unfold ang; push_cast; rw [Qb_real hh hF]

theorem p5 (n : ℕ) : (1 / 5 : ℝ) ^ n * 5 ^ n = 1 := by rw [← mul_pow]; norm_num
theorem p5c (n : ℕ) : (1 / 5 : ℂ) ^ n * 5 ^ n = 1 := by rw [← mul_pow]; norm_num

theorem Qb_ang (hh : h ≤ N) {F : FF M N} (hF : F.Real) (b : Bo (side M h)) : Qb N h F.α b = (((1 / 5 : ℝ) ^ (N - h) * ang h F b : ℝ) : ℂ) := by
  push_cast; rw [ang_eq hh hF, ← mul_assoc, p5c, one_mul]

/-! ## fine gauge functions -/

theorem Qb_gt (hh : h ≤ N) (α : Bf M N) (l : Sc M N) (b : Bo (side M h)) : Qb N h (α + AlP.gr l) b = Qb N h α b + (1 / 5 : ℂ) ^ (N - h) * AlP.gr (AlP.Mn N h l) b := by
  rw [← AlP.QbL_apply hh, map_add, AlP.QbL_apply, AlP.QbL_apply, AlP.Qb_gr l h hh]; rfl

theorem phs_gt (hh : h < N) (α : Bf M N) (l : Sc M N) (x : Si (side M (h + 1))) :
    phs N h (α + AlP.gr l) x = phs N h α x + (AlP.Mn N (h + 1) l x - AlP.Mn N h l (bl (n := side M h) x)) := by
  have e := MiP.prj_lft (N := N) (i := h + 1) (by omega) x
  have h1 := AlP.th_lt hh (α + AlP.gr l) (MiP.lft (N := N) (i := h + 1) (by omega) x)
  have h2 := AlP.th_lt hh α (MiP.lft (N := N) (i := h + 1) (by omega) x)
  rw [ElP.th_gt hh.le, ElP.th_gt (h := h + 1) (by omega), e, EnG.prj_step hh, e] at h1
  rw [e] at h2
  linear_combination (-1 : ℂ) * h1 + h2

theorem axA_gt (hh : h < N) (α : Bf M N) (l : Sc M N) (b : Bo (side M (h + 1))) :
    axA N h (α + AlP.gr l) b = axA N h α b + (AlP.Mn N h l (bl (n := side M h) (b.1 + ev _ b.2)) - AlP.Mn N h l (bl (n := side M h) b.1)).re := by
  unfold axA
  rw [Qb_gt (by omega), phs_gt hh, phs_gt hh, ← Complex.add_re]
  congr 1
  have e : (5 : ℂ) ^ (N - (h + 1)) * (1 / 5 : ℂ) ^ (N - (h + 1)) = 1 := by rw [mul_comm]; exact p5c _
  show (5 : ℂ) ^ (N - (h + 1)) * (Qb N (h + 1) α b + (1 / 5 : ℂ) ^ (N - (h + 1)) * (AlP.Mn N (h + 1) l (b.1 + ev _ b.2) - AlP.Mn N (h + 1) l b.1)) + _ - _ = _
  linear_combination (AlP.Mn N (h + 1) l (b.1 + ev _ b.2) - AlP.Mn N (h + 1) l b.1) * e

theorem dat_gt [LamR] (hh : h ≤ N) (F : FF M N) (l : Sc M N) (y : Si (side M h)) : (ElP.gtr F l).dat h x₀ y = Complex.exp (-Complex.I * AlP.Mn N h l y) * F.dat h x₀ y := by
  show PaperLean.dat N h x₀ (F.α + AlP.gr l) (ElP.gsc l F.ψ) (ElP.gsc (-l) F.ψ') y = _ * PaperLean.dat N h x₀ F.α F.ψ F.ψ' y
  unfold PaperLean.dat
  rw [← ElP.mea_gt hh]
  congr 1
  funext x
  rw [ElP.lapA_gt, ElP.gsc_neg]
  simp only [ElP.gsc]
  have e := ElP.e3 (l x)
  linear_combination ((25 : ℝ) ^ (N - h) / pin (N - h) : ℝ) * (4 * (lamR : ℂ)) * F.ψ' x * F.ψ x * (Complex.exp (-Complex.I * l x) * F.ψ x) * e

theorem bl_ev_in {n : ℕ} [NeZero n] (b : Bo (5 * n)) (h : (off b.1 b.2 : ℕ) ≠ 4) : bl (b.1 + ev _ b.2) = bl b.1 := by
  have h1 : ((off b.1 b.2 : Fin 5) : ℕ) + 1 < 5 := by have := (off b.1 b.2).2; omega
  have h2 := AvP.pt_step (bl b.1) (off b.1) b.2 1 h1
  rw [AvP.pt_bl_off, one_smul] at h2
  rw [h2, AvP.bl_pt]

theorem zf_gt [LamR] (p : Par M N) (hh : h < N) (F : FF M N) (l : Sc M N) (x : Si (side M (h + 1))) :
    CeP.zf p h x (ElP.gtr F l) = Complex.exp (-Complex.I * AlP.Mn N h l (bl (n := side M h) x)) * CeP.zf p h x F := by
  unfold CeP.zf
  rw [dat_gt (by omega)]
  show _ * Complex.exp (Complex.I * phs N h (F.α + AlP.gr l) x) * _ = _
  rw [phs_gt hh]
  have e : Complex.exp (Complex.I * (phs N h F.α x + (AlP.Mn N (h + 1) l x - AlP.Mn N h l (bl (n := side M h) x)))) * Complex.exp (-Complex.I * AlP.Mn N (h + 1) l x) =
      Complex.exp (-Complex.I * AlP.Mn N h l (bl (n := side M h) x)) * Complex.exp (Complex.I * phs N h F.α x) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination ((p.ep h)⁻¹ : ℝ) * F.dat (h + 1) p.x₀ x * e

/-- the reference bond, the relative angle. -/
def rfb (h : ℕ) (b : Bo (side M (h + 1))) : Bo (side M (h + 1)) := refB (n := side M h) b
def offc (h : ℕ) (b : Bo (side M (h + 1))) : ℕ := (off (n := side M h) b.1 b.2 : ℕ)

theorem bls_face (b : Bo (side M (h + 1))) (hb : offc h b = 4) : bl (n := side M h) (b.1 + ev _ b.2) = bl (n := side M h) b.1 + ev _ b.2 := AvP.bl_face (n := side M h) b.1 b.2 hb
theorem bls_in (b : Bo (side M (h + 1))) (hb : offc h b ≠ 4) : bl (n := side M h) (b.1 + ev _ b.2) = bl (n := side M h) b.1 := AvP.bl_in (n := side M h) b.1 b.2 hb
theorem rfb_off (b : Bo (side M (h + 1))) : offc h (rfb h b) = 4 := EnG.refB_off (n := side M h) b
theorem rfb_bl (b : Bo (side M (h + 1))) : bl (n := side M h) (rfb h b).1 = bl (n := side M h) b.1 := EnG.refB_bl (n := side M h) b
theorem rfb_bl' (b : Bo (side M (h + 1))) (hb : offc h b = 4) : bl (n := side M h) ((rfb h b).1 + ev _ (rfb h b).2) = bl (n := side M h) (b.1 + ev _ b.2) := by
  rw [bls_face _ (rfb_off b), bls_face _ hb, rfb_bl]; rfl

def axR (N h : ℕ) (α : Bf M N) (b : Bo (side M (h + 1))) : ℝ := axA N h α b - if offc h b = 4 then axA N h α (rfb h b) else 0

theorem axR_gt (hh : h < N) (α : Bf M N) (l : Sc M N) (b : Bo (side M (h + 1))) : axR N h (α + AlP.gr l) b = axR N h α b := by
  unfold axR
  by_cases hb : offc h b = 4
  · rw [if_pos hb, if_pos hb, axA_gt hh, axA_gt hh, rfb_bl, rfb_bl' b hb]; ring
  · rw [if_neg hb, if_neg hb, axA_gt hh, bls_in b hb, sub_self, Complex.zero_re, add_zero]

theorem tf_axR (b : frB (side M h)) (F : FF M N) : CeP.tf h b F = axR N h F.α b.1 := rfl

theorem tf_gt (hh : h < N) (F : FF M N) (l : Sc M N) (b : frB (side M h)) : CeP.tf h b (ElP.gtr F l) = CeP.tf h b F := axR_gt hh F.α l b.1

end
end AdS
end PaperLean

/-! # Part 3: the centre in the gauge of a reference -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M]

/-- what `gaugeSol` gives for one kernel. -/
def GSol [LamR] {δ Mc : ℝ} (K : GKer M N δ Mc) (k : MinC) (h : ℕ) (cs : ℝ) : Prop := ∃ Lam : (Si (side M h) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ),
    (∀ lam b, K.HH h (fun b => ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) b = ((Lam lam (b.1 + ev _ b.2) - Lam lam b.1 : ℝ) : ℂ)) ∧
    (∀ lam y, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), Lam lam x = 125 ^ (N - h) * lam y) ∧
    (2 * k.M₁ ∣ M → ∀ (x₀ c : ℝ), 0 ≤ x₀ → 0 ≤ c → c ≤ cs → x₀ * 5 ^ (N - h) ≤ c → ∀ (lam : Si (side M h) → ℝ) (F F' : FF M N),
      Crit K h x₀ F (F.dat h x₀) (F.dat' h x₀) (Qb N h F.α) → Crit K h x₀ F' (F'.dat h x₀) (F'.dat' h x₀) (Qb N h F'.α) → FBd N h (SysPt _) (fun _ => F) c → FBd N h (SysPt _) (fun _ => F') c →
      (∀ y, F'.dat h x₀ y = Complex.exp (-Complex.I * lam y) * F.dat h x₀ y ∧ F'.dat' h x₀ y = Complex.exp (Complex.I * lam y) * F.dat' h x₀ y) →
      (∀ b, Qb N h F'.α b = Qb N h F.α b + ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) →
        (∀ x, F'.ψ x = Complex.exp (-Complex.I * Lam lam x) * F.ψ x) ∧ (∀ x, F'.ψ' x = Complex.exp (Complex.I * Lam lam x) * F.ψ' x) ∧
        ∀ b, F'.α b = F.α b + (Lam lam (b.1 + ev _ b.2) - Lam lam b.1 : ℝ))

/-- the base facts at one height. -/
structure Bs [LamR] (p : Par M N) (k : MinC) (gM cs : ℝ) (h : ℕ) : Prop where
  hδ : 0 < p.δ
  hMc : 1 ≤ p.Mc
  hg : 0 < gM
  hg1 : gM ≤ 1
  F1 : MinF1 p.δ p.Mc gM k
  hol : MinHol p.δ p.Mc k
  hc₀ : p.c₀ = k.c₀
  div : 2 * k.M₁ ∣ M
  hh : h < N
  e_pos : 0 < p.e₀
  hx : 0 ≤ p.x₀
  hx' : p.x₀ * 5 ^ (N - h) ≤ k.c₂
  cs_pos : 0 < cs
  cs_le : cs ≤ k.c₂
  GS : GSol p.K k h cs

theorem crit_dat [LamR] {δ Mc x₀ : ℝ} {K : GKer M N δ Mc} (hh : h ≤ N) {F : FF M N} {ζ ζ' : Sc M h} {a : Bf M h} (H : Crit K h x₀ F ζ ζ' a) : F.dat h x₀ = ζ ∧ F.dat' h x₀ = ζ' ∧ Qb N h F.α = a :=
  ⟨(datEq _ _ M N h hh K x₀ F ζ ζ' a H).1, (datEq _ _ M N h hh K x₀ F ζ ζ' a H).2.1, H.avg⟩

theorem pt_all {F : (SysPt (Si (side M N))).Om → FF M N} {c : ℝ} (H : FBd N h (SysPt _) F c) (ω₀ : (SysPt (Si (side M N))).Om) : FBd N h (SysPt _) (fun _ => F ω₀) c :=
  ⟨fun x => CeP.nb_pt _ ((H.ψ_le x).norm_le ω₀), fun x => CeP.nb_pt _ ((H.ψ'_le x).norm_le ω₀), fun x => CeP.nb_pt _ ((H.dψ_le x).norm_le ω₀), fun x => CeP.nb_pt _ ((H.dψ'_le x).norm_le ω₀),
    fun x => CeP.nb_pt _ ((H.α_le x).norm_le ω₀), fun x ν => CeP.nb_pt _ ((H.dα_le x ν).norm_le ω₀)⟩

/-- the solution for small real data. -/
theorem sol [LamR] {p : Par M N} {k : MinC} {gM cs : ℝ} (B : Bs p k gM cs h) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (ζ : Sc M h) (a : Bf M h) (h1 : ∀ x, ‖ζ x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - h)) (h2 : ∀ b, ‖a b‖ ≤ τ * (1 / 5 : ℝ) ^ (N - h)) (h3 : ∀ b, (a b).im = 0) :
    Crit p.K h p.x₀ (solv p.K h p.x₀ p.c₀ ζ (CeP.cj ζ) a) ζ (CeP.cj ζ) a ∧ FBd N h (SysPt _) (fun _ => solv p.K h p.x₀ p.c₀ ζ (CeP.cj ζ) a) (k.Cm * τ) ∧ k.Cm * τ ≤ k.c₀ ∧ (solv p.K h p.x₀ p.c₀ ζ (CeP.cj ζ) a).Real := by
  obtain ⟨e1, e2, e3⟩ := CeP.solv_small B.hg B.F1 B.div B.hh.le p.K B.hx B.hx' h0 hτ (ζ, a) ⟨h1, h2⟩
  rw [B.hc₀]
  refine ⟨e1, e2, e3, ?_⟩
  obtain ⟨F, f1, f2, f3⟩ := (B.F1 M N h B.div B.hh.le p.K p.x₀ B.hx B.hx').1 (SysPt _) (MiP.sysPt_H B.hg.le) (fun _ => ζ) (fun _ => CeP.cj ζ) (fun _ => a) τ h0 hτ
    ⟨fun x => CeP.nb_pt _ (h1 _), fun x => CeP.nb_pt _ (by unfold CeP.cj; rw [RCLike.norm_conj]; exact h1 _), fun x μ => CeP.nb_pt _ (h2 _)⟩
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have h7 := (B.F1 M N h B.div B.hh.le p.K p.x₀ B.hx B.hx').2 _ _ _ _ _ e1 (f1 ω₀) (MiP.FBd.mono' e2 e3) (MiP.FBd.mono' (pt_all f2 ω₀) e3)
  show (solv p.K h p.x₀ k.c₀ ζ (CeP.cj ζ) a).Real
  rw [h7]; exact f3 ω₀ ⟨fun _ => rfl, h3⟩

/-- **the solution for the data of `F` folded around `y₀`.** -/
def foF [LamR] (p : Par M N) (h s : ℕ) (F : FF M N) (y₀ : Si (side M h)) : FF M N :=
  solv p.K h p.x₀ p.c₀ (fun x => F.dat h p.x₀ (fold s y₀ x)) (CeP.cj fun x => F.dat h p.x₀ (fold s y₀ x)) (fun b => (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (cx (ang h F)) b : ℝ) : ℂ))

/-- the data of `F` in the ball are at most `τ`. -/
structure DB [LamR] (p : Par M N) (h s : ℕ) (F : FF M N) (y₀ : Si (side M h)) (τ : ℝ) : Prop where
  z : ∀ x, dT x y₀ ≤ s → ‖F.dat h p.x₀ x‖ ≤ τ * (1 / 5 : ℝ) ^ (N - h)
  a : ∀ b : Bo (side M h), dT b.1 y₀ ≤ s → dT (b.1 + ev _ b.2) y₀ ≤ s → |ang h F b| ≤ τ

theorem foldA_le {n s : ℕ} [NeZero n] (hn : 4 * s + 4 ≤ n) (hs : 1 ≤ s) (y₀ : Si n) (A : Bo n → ℝ) {τ : ℝ} (h0 : 0 ≤ τ) (h3 : τ ≤ 3) (h1 : ∀ b : Bo n, dT b.1 y₀ ≤ s → dT (b.1 + ev n b.2) y₀ ≤ s → |A b| ≤ τ) (b : Bo n) :
    |foldA s y₀ (cx A) b| ≤ τ := by
  rcases foldA_val hn hs y₀ A (fun b h h' => (h1 b h h').trans h3) b with h | ⟨e1, e2, h⟩ | ⟨e1, e2, h⟩
  · rw [h, abs_zero]; exact h0
  · rw [h]; exact h1 _ e1 e2
  · rw [h, abs_neg]; exact h1 _ e1 e2

theorem c₂_le1 [LamR] (k : MinC) : k.c₂ ≤ 1 := k.c₂_le.trans k.c₀_le

theorem nr (r : ℝ) : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]

theorem foF_spec [LamR] {p : Par M N} {k : MinC} {gM cs : ℝ} (B : Bs p k gM cs h) {s : ℕ} (hs : 1 ≤ s) (hn : 4 * s + 4 ≤ side M h) {F : FF M N} {y₀ : Si (side M h)} {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hD : DB p h s F y₀ τ) :
    (Crit p.K h p.x₀ (foF p h s F y₀) (fun x => F.dat h p.x₀ (fold s y₀ x)) (CeP.cj fun x => F.dat h p.x₀ (fold s y₀ x)) (fun b => (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (cx (ang h F)) b : ℝ) : ℂ))) ∧
    FBd N h (SysPt _) (fun _ => foF p h s F y₀) (k.Cm * τ) ∧ k.Cm * τ ≤ k.c₀ ∧ (foF p h s F y₀).Real := by
  refine sol B h0 hτ _ _ (fun x => hD.z _ (CeP.fold_ball hn y₀ x)) (fun b => ?_) fun b => Complex.ofReal_im _
  rw [nr, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (foldA_le hn hs y₀ _ h0 (by linarith [c₂_le1 k]) hD.a b) (by positivity)

/-- the configuration of the height `h` that is represented by `F`. -/
def hatY [LamR] (p : Par M N) (h : ℕ) (F : FF M N) : Yy (side M h) := (fun x => ((p.eps h : ℝ) : ℂ)⁻¹ * F.dat h p.x₀ x, cx (ang h F))

theorem eps_pos {p : Par M N} (he : 0 < p.e₀) : 0 < p.eps h := by unfold Par.eps; positivity

theorem Mn_of_sum {l : Si (side M N) → ℝ} {lam : Si (side M h) → ℝ} (hh : h ≤ N) (H : ∀ y, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), l x = 125 ^ (N - h) * lam y) (y : Si (side M h)) :
    AlP.Mn N h (fun x => (l x : ℂ)) y = lam y := by
  rw [AlP.Mn_eq _ h hh, ← Complex.ofReal_sum, H, Complex.ofReal_mul, ← mul_assoc]
  push_cast
  rw [← mul_pow]; norm_num

theorem gtr_of {F F' : FF M N} {L : Si (side M N) → ℝ} (h1 : ∀ x, F'.ψ x = Complex.exp (-Complex.I * L x) * F.ψ x) (h2 : ∀ x, F'.ψ' x = Complex.exp (Complex.I * L x) * F.ψ' x)
    (h3 : ∀ b, F'.α b = F.α b + (L (b.1 + ev _ b.2) - L b.1 : ℝ)) : F' = ElP.gtr F fun x => (L x : ℂ) := by
  refine FF.ext (funext h1) (funext fun x => ?_) (funext fun b => ?_)
  · rw [h2]; show _ = ElP.gsc (-(fun x => (L x : ℂ))) F.ψ' x; rw [ElP.gsc_neg]
  · rw [h3, Complex.ofReal_sub]; rfl

/-- two solutions with gauge related data: the labels over the block. -/
theorem lab_gauge [LamR] {p : Par M N} {k : MinC} {gM cs : ℝ} (B : Bs p k gM cs h) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ cs) (hxc : p.x₀ * 5 ^ (N - h) ≤ c) (lam : Si (side M h) → ℝ) :
    ∃ L : Si (side M N) → ℝ, (∀ y, AlP.Mn N h (fun x => (L x : ℂ)) y = lam y) ∧ ∀ F F' : FF M N, ∀ {ζ ζ' ξ ξ' : Sc M h} {a a' : Bf M h}, Crit p.K h p.x₀ F ζ ζ' a → Crit p.K h p.x₀ F' ξ ξ' a' → FBd N h (SysPt _) (fun _ => F) c → FBd N h (SysPt _) (fun _ => F') c →
      (∀ y, ξ y = Complex.exp (-Complex.I * lam y) * ζ y ∧ ξ' y = Complex.exp (Complex.I * lam y) * ζ' y) → (∀ b, a' b = a b + ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) →
        F' = ElP.gtr F fun x => (L x : ℂ) := by
  obtain ⟨Lam, h1, h2, h3⟩ := B.GS
  refine ⟨Lam lam, Mn_of_sum B.hh.le (h2 lam), fun F F' ζ ζ' ξ ξ' a a' c1 c2 b1 b2 d1 d2 => ?_⟩
  obtain ⟨e1, e2, e3⟩ := crit_dat B.hh.le c1
  obtain ⟨f1, f2, f3⟩ := crit_dat B.hh.le c2
  obtain ⟨g1, g2, g3⟩ := h3 B.div p.x₀ c B.hx hc hc' hxc lam F F' (by rw [e1, e2, e3]; exact c1) (by rw [f1, f2, f3]; exact c2) b1 b2 (by rw [e1, e2, f1, f2]; exact d1) (by rw [e3, f3]; exact d2)
  exact gtr_of g1 g2 g3

end
end AdS
end PaperLean

/-! # Part 4: the labels of the centre by the solution with the folded data of a reference -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M]

theorem ee1 (r : ℝ) : ((Circle.exp r : Circle) : ℂ) = Complex.exp (Complex.I * r) := by rw [Circle.coe_exp, mul_comm]

/-- **the centre of the configuration that is represented by `F`.** -/
theorem cenHat [LamR] {p : Par M N} {k : MinC} {gM cs : ℝ} (B : Bs p k gM cs h) {s : ℕ} (hs : 1 ≤ s) (hn : 4 * s + 4 ≤ side M h) {F : FF M N} (hF : F.Real) {y₀ : Si (side M h)} {τ c₇ Ω : ℝ} (h0 : 0 ≤ τ) (hD : DB p h s F y₀ τ)
    (hΩ : 0 ≤ Ω) (hcu : ∀ q : Pl (side M h), pB s y₀ q → |cuR (ang h F) q| ≤ Ω) (hsΩ : 2 * (s : ℝ) * Ω ≤ c₇) (hτc : τ ≤ c₇) (hc : c₇ ≤ k.c₂) (hcs : k.Cm * c₇ ≤ cs) (hxc : p.x₀ * 5 ^ (N - h) ≤ k.Cm * c₇) :
    p.Rgl h s c₇ (hatY p h F) y₀ ∧ (∀ x : Si (side M (h + 1)), bl (n := side M h) x = y₀ → p.zc h s c₇ (hatY p h F) x = CeP.zf p h x (foF p h s F y₀)) ∧ ∀ b : frB (side M h), bl b.1.1 = y₀ → p.tc h s c₇ (hatY p h F) b = CeP.tf h b (foF p h s F y₀) := by
  set R := radR (ang h F) y₀ with hR
  have hc0 : 0 ≤ c₇ := h0.trans hτc
  have c1 := c₂_le1 k
  have hgd : ∀ b : Bo (side M h), dT b.1 y₀ ≤ s → dT (b.1 + ev _ b.2) y₀ ≤ s → |gd (ang h F) R b| ≤ c₇ := fun b hb hb' => (radR_small hn hΩ _ y₀ hcu b hb hb').trans hsΩ
  have hrad : radG (hatY p h F).2 y₀ = fun x => Circle.exp (R x) := funext fun x => radG_cx _ _ _
  have he : ((p.eps h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (eps_pos B.e_pos).ne'
  have hfz : p.fz h s (hatY p h F) y₀ = fun x => Complex.exp (Complex.I * R (fold s y₀ x)) * F.dat h p.x₀ (fold s y₀ x) := by
    funext x
    show (p.eps h : ℂ) * ((radG (hatY p h F).2 y₀ (fold s y₀ x) : Circle) : ℂ) * (((p.eps h : ℝ) : ℂ)⁻¹ * F.dat h p.x₀ (fold s y₀ x)) = _
    rw [hrad, ee1]; field_simp
  have hfa : p.fa h s (hatY p h F) y₀ = fun b => (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (cx (gd (ang h F) R)) b : ℝ) : ℂ) := by
    funext b
    show (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (guC (radG (hatY p h F).2 y₀) (hatY p h F).2) b : ℝ) : ℂ) = _
    rw [hrad]
    show (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (guC (fun x => Circle.exp (R x)) (cx (ang h F))) b : ℝ) : ℂ) = _
    rw [guC_cx]
  have hRg : p.Rgl h s c₇ (hatY p h F) y₀ := by
    refine ⟨fun x => ?_, fun b => ?_⟩
    · rw [hfz]
      show ‖Complex.exp (Complex.I * R (fold s y₀ x)) * F.dat h p.x₀ (fold s y₀ x)‖ ≤ _
      rw [norm_mul, CoP.nexp', one_mul]
      exact (hD.z _ (CeP.fold_ball hn y₀ x)).trans (mul_le_mul_of_nonneg_right hτc (by positivity))
    · rw [hfa]
      show ‖(((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (cx (gd (ang h F) R)) b : ℝ) : ℂ)‖ ≤ _
      rw [nr, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (foldA_le hn hs y₀ _ hc0 (by linarith) hgd b) (by positivity)
  obtain ⟨g1, g2, g3, -⟩ := foF_spec B hs hn h0 (hτc.trans hc) hD
  have k1 : p.cF h s (hatY p h F) y₀ = solv p.K h p.x₀ p.c₀ (p.fz h s (hatY p h F) y₀) (CeP.cj (p.fz h s (hatY p h F) y₀)) (p.fa h s (hatY p h F) y₀) := rfl
  obtain ⟨f1, f2, f3, -⟩ := sol B hc0 hc (p.fz h s (hatY p h F) y₀) (p.fa h s (hatY p h F) y₀) hRg.1 hRg.2 fun b => by rw [hfa]; exact Complex.ofReal_im _
  rw [← k1] at f1 f2
  have hCm : 0 ≤ k.Cm := zero_le_one.trans k.Cm_le
  obtain ⟨L, l1, l2⟩ := lab_gauge B (c := k.Cm * c₇) (mul_nonneg hCm hc0) hcs hxc fun x => -R (fold s y₀ x)
  have key := l2 _ _ g1 f1 (MiP.FBd.mono' g2 (mul_le_mul_of_nonneg_left hτc hCm)) f2 (fun y => by
      have e : Complex.exp (-Complex.I * ((-R (fold s y₀ y) : ℝ) : ℂ)) = Complex.exp (Complex.I * R (fold s y₀ y)) := by push_cast; congr 1; ring
      refine ⟨by rw [hfz, e], ?_⟩
      rw [hfz]
      show (starRingEnd ℂ) (_ * _) = _ * (starRingEnd ℂ) _
      rw [map_mul, MiP.cj_exp, Complex.conj_ofReal]
      congr 2; push_cast; ring) (fun b => by
      rw [hfa]
      show (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (cx (gd (ang h F) R)) b : ℝ) : ℂ) = _
      rw [foldA_gd hn y₀ (ang h F) R (fun b h1 h2 => ⟨(hD.a b h1 h2).trans (by linarith), (hgd b h1 h2).trans (by linarith)⟩) b, ← Complex.ofReal_add]
      congr 1; ring)
  have hy0 : fold s y₀ y₀ = y₀ := CeP.fold_id hn y₀ y₀ (by rw [MiP.dT_self]; exact Nat.zero_le _)
  have hM0 : AlP.Mn N h (fun x => (L x : ℂ)) y₀ = 0 := by rw [l1, hy0, hR, radR_self]; simp
  refine ⟨hRg, fun x hx => ?_, fun b hb => ?_⟩
  · rw [CeP.zc_eq, hx, if_pos hRg, key, zf_gt p B.hh, hx, hM0, mul_zero, Complex.exp_zero, one_mul]
  · rw [CeP.tc_eq, hb, if_pos hRg, key, tf_gt B.hh]

/-- the hypotheses of the centre. -/
theorem cenOK [LamR] {p : Par M N} {k : MinC} {gM cs : ℝ} (B : Bs p k gM cs h) {s : ℕ} (hs : 1 ≤ s) (hn : 4 * s + 4 ≤ side M h) {c₇ : ℝ} (h0 : 0 < c₇) (hc : c₇ ≤ k.c₂) : p.CenOK p.δ p.Mc k h s c₇ :=
  ⟨rfl, rfl, B.hc₀, B.e_pos, B.hx, B.hx', B.div, hs, hn, h0, hc⟩

/-- **the centre in the gauge of a reference**: `F` represents `y` in the gauge `lam` on the ball of radius `s` around `y₀`. -/
theorem cenRef [LamR] {κ : ℕ} {g : Geom M κ} (P : RPar g) {h : ℕ} {k : MinC} {gM cs : ℝ} (B : Bs P.p k gM cs h) {s : ℕ} (hs : 1 ≤ s) (hn : 4 * s + 4 ≤ side M h) {F : FF M g.N} (hF : F.Real) {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {y₀ : Si (side M h)}
    (hz : ∀ x, dT x y₀ ≤ s → F.dat h P.p.x₀ x = (P.p.eps h : ℂ) * Complex.exp (-Complex.I * lam x) * y.1 x)
    (hu : ∀ b : Bo (side M h), dT b.1 y₀ ≤ s → dT (b.1 + ev _ b.2) y₀ ≤ s → y.2 b = Circle.exp (lam b.1) * cx (ang h F) b * (Circle.exp (lam (b.1 + ev _ b.2)))⁻¹)
    {τ c₇ Ω : ℝ} (h0 : 0 < τ) (hD : DB P.p h s F y₀ τ)
    (hΩ : 0 ≤ Ω) (hcu : ∀ q : Pl (side M h), pB s y₀ q → |cuR (ang h F) q| ≤ Ω) (hsΩ : 2 * (s : ℝ) * Ω ≤ c₇) (hτc : τ ≤ c₇) (hc : c₇ ≤ k.c₂) (hcs : k.Cm * c₇ ≤ cs) (hxc : P.p.x₀ * 5 ^ (g.N - h) ≤ k.Cm * c₇) :
    P.p.Rgl h s c₇ y y₀ ∧ (∀ x : Si (side M (h + 1)), bl (n := side M h) x = y₀ → P.p.zc h s c₇ y x = Complex.exp (Complex.I * lam y₀) * CeP.zf P.p h x (foF P.p h s F y₀)) ∧
      ∀ b : frB (side M h), bl b.1.1 = y₀ → P.p.tc h s c₇ y b = CeP.tf h b (foF P.p h s F y₀) := by
  obtain ⟨h1, h2, h3⟩ := cenHat B hs hn hF h0.le hD hΩ hcu hsΩ hτc hc hcs hxc
  obtain ⟨C, -, H⟩ := cenLaw P.p.δ P.p.Mc gM k B.hδ B.hMc B.hg B.hg1 B.F1 B.hol
  obtain ⟨a1, a2, -⟩ := H M g.N h s B.hh P.p c₇ (cenOK B hs hn (h0.trans_le hτc) hc)
  obtain ⟨b1, b2, b3⟩ := a1 (fun x => Circle.exp (lam x)) (hatY P.p h F)
  have he : ((P.p.eps h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (eps_pos B.e_pos).ne'
  obtain ⟨d1, d2, d3⟩ := a2 y (gY (fun x => Circle.exp (lam x)) (hatY P.p h F)) y₀ (fun x hx => by
    show y.1 x = ((Circle.exp (lam x) : Circle) : ℂ) * (((P.p.eps h : ℝ) : ℂ)⁻¹ * F.dat h P.p.x₀ x)
    rw [hz x hx, ee1]
    have e := ElP.e3 (lam x : ℂ)
    have e' : ((P.p.eps h : ℝ) : ℂ)⁻¹ * (P.p.eps h : ℂ) = 1 := inv_mul_cancel₀ he
    linear_combination (-y.1 x) * e - y.1 x * Complex.exp (-Complex.I * lam x) * Complex.exp (Complex.I * lam x) * e') (fun b hb hb' => hu b hb hb')
  refine ⟨d1.2 ((b1 y₀).2 h1), fun x hx => ?_, fun b hb => ?_⟩
  · rw [d2 x hx, b2, h2 x hx, hx, ee1]
  · rw [d3 b hb, b3, h3 b hb]

end
end AdS
end PaperLean

/-! # Part 5: the folded solutions as a family, and their distance from the reference -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

/-! ## the constants -/

/-- the bounds of the data and averages (`CoP.dat_bd`). -/
def DatP [LamR] (δ Mc gM : ℝ) (k : MinC) (C : ℝ) : Prop := ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ), 0 ≤ x₀ → x₀ * 5 ^ (N - i) ≤ k.c₂ →
    ∀ s : Sys (Si (side M N)), SysH N i gM s → ∀ (F : s.Om → FF M N) (c : ℝ), 0 ≤ c → c ≤ k.c₀ → (∀ ω, CoP.CrF K i x₀ (F ω)) → FBd N i s F c → ∀ j, i ≤ j → j ≤ N → ∀ (x : Si (side M N)) (μ : Fin 3),
      s.NB x (fun ω => (F ω).dat j x₀ (prj N j x)) (C * c * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => (F ω).dat' j x₀ (prj N j x)) (C * c * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => Qb N j (F ω).α (prj N j x, μ)) (C * c * (1 / 5 : ℝ) ^ (N - i))

/-- what is used of `Compar`: equal data near `q`, no gauge function. -/
def CmpP [LamR] (δ Mc gM : ℝ) (k : MinC) (C c₁ : ℝ) : Prop := ∀ (M N i : ℕ) [NeZero M], i < N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ → ∀ cR : ℝ, 0 < cR → C * cR ≤ c₁ → p.x₀ * 5 ^ (N - i) ≤ cR →
  ∀ s : Sys (Si (side M N)), SysH N i (gM / 2) s → ∀ (fld : Si (side M N) → Si (side M N)) (q : Si (side M i)) (R : ℕ), (∀ x x', dT (fld x) (fld x') ≤ dT x x') → (∀ x, dT (prj N i x) q ≤ 2 * R → fld x = x) →
    ∀ F₁ F₂ : s.Om → FF M N, (∀ ω, p.CritF i (F₁ ω)) → (∀ ω, p.CritF i (F₂ ω)) → FBd N i s F₁ cR → FBd N i (s.comap fld) F₂ cR →
      (∀ x, dT (prj N i x) q ≤ 2 * R → ∀ ω, (F₂ ω).dat i p.x₀ (prj N i x) = (F₁ ω).dat i p.x₀ (prj N i x) ∧ (F₂ ω).dat' i p.x₀ (prj N i x) = (F₁ ω).dat' i p.x₀ (prj N i x) ∧
        ∀ μ, dT (prj N i x + ev _ μ) q ≤ 2 * R → Qb N i (F₂ ω).α (prj N i x, μ) = Qb N i (F₁ ω).α (prj N i x, μ)) →
      ∀ x, prj N i x = q → s.NB x (fun ω => (F₁ ω).dat (i + 1) p.x₀ (prj N (i + 1) x) - (F₂ ω).dat (i + 1) p.x₀ (prj N (i + 1) x)) (C * cR * Real.exp (-(gM / 2) * R) * (1 / 5 : ℝ) ^ (N - i)) ∧
            s.NB x (fun ω => (F₁ ω).dat' (i + 1) p.x₀ (prj N (i + 1) x) - (F₂ ω).dat' (i + 1) p.x₀ (prj N (i + 1) x)) (C * cR * Real.exp (-(gM / 2) * R) * (1 / 5 : ℝ) ^ (N - i)) ∧
            (∀ μ, s.NB x (fun ω => Qb N (i + 1) (F₁ ω).α (prj N (i + 1) x, μ) - Qb N (i + 1) (F₂ ω).α (prj N (i + 1) x, μ)) (C * cR * Real.exp (-(gM / 2) * R) * (1 / 5 : ℝ) ^ (N - i))) ∧
            s.NB x (fun ω => phs N i (F₁ ω).α (prj N (i + 1) x) - phs N i (F₂ ω).α (prj N (i + 1) x)) (C * cR * Real.exp (-(gM / 2) * R))

theorem cmpP [LamR] {δ Mc gM : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (hF1 : MinF1 δ Mc gM k) : ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ c₁ ≤ k.c₂ ∧ CmpP δ Mc gM k C c₁ := by
  obtain ⟨C, c₁, h1, h2, h3, H⟩ := compar δ Mc gM k hδ hMc hg hg1 hF1
  refine ⟨C, c₁, h1, h2, h3, ?_⟩
  intro M N i _ hi p e1 e2 e3 hM hx cR hcR hcR1 hxc s hs fld q R hf1 hf2 F₁ F₂ c1 c2 b1 b2 hd x hx'
  have h0 : ∀ (x : Si (side M N)) (a b : s.Om → ℂ), (∀ ω, a ω = b ω) → s.NB x (fun ω => a ω - b ω) (0 * (1 / 5 : ℝ) ^ (N - i)) := fun x a b hab => by
    have : (fun ω => a ω - b ω) = fun _ => 0 := funext fun ω => by rw [hab ω, sub_self]
    rw [this, zero_mul]; exact CoP.nb0 x le_rfl
  have h4 := (H M N i hi.le p e1 e2 e3 hM hx gM (gM / 2) cR 0 (by linarith) (by linarith) le_rfl hcR hcR1 hxc le_rfl hcR.le s (by rw [show gM - gM / 2 = gM / 2 by ring]; exact hs) fld q R hf1 hf2 F₁ F₂ c1 c2 b1 b2 0
    (fun x hx => ⟨h0 x _ _ fun ω => by simp [(hd x hx ω).1], h0 x _ _ fun ω => by simp [(hd x hx ω).2.1], fun μ hμ => by
      have : (fun ω => Qb N i (F₂ ω).α (prj N i x, μ) - Qb N i (F₁ ω).α (prj N i x, μ) - (((1 / 5 : ℝ) ^ (N - i) * ((0 : Si (side M i) → ℝ) (prj N i x + ev _ μ) - (0 : Si (side M i) → ℝ) (prj N i x)) : ℝ) : ℂ)) = fun _ => 0 :=
        funext fun ω => by simp [(hd x hx ω).2.2 μ hμ]
      rw [this, zero_mul]; exact CoP.nb0 x le_rfl⟩)).2 rfl hi x hx'
  simpa only [add_zero, mul_assoc] using h4

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))}

/-- the norms at two fine sites whose images at the height `j` are near. -/
theorem nb_mv {j : ℕ} (hj : j ≤ N) {g' : ℝ} (hg : 0 ≤ g') (hs : SysH N j g' s) {x x' : Si (side M N)} {m : ℕ} (hd : dT (prj N j x) (prj N j x') ≤ m) {F : s.Om → ℂ} {B : ℝ} (H : s.NB x' F B) : s.NB x F (Real.exp (g' * (m + 1)) * B) := by
  have hB := H.nonneg
  refine (Sys.NB.move hs x x' zero_le_one H).mono ?_
  rw [one_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB
  have h1 := MiP.dT_prj hj x x'
  have h2 : dT x x' ≤ 5 ^ (N - j) * (m + 1) := by
    have : 5 ^ (N - j) * (dT (prj N j x) (prj N j x') + 1) ≤ 5 ^ (N - j) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h3 : (dT x x' : ℝ) ≤ 5 ^ (N - j) * (m + 1) := by exact_mod_cast h2
  calc g' * (1 / 5 : ℝ) ^ (N - j) * (dT x x' : ℝ) ≤ g' * (1 / 5 : ℝ) ^ (N - j) * (5 ^ (N - j) * (m + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = g' * (m + 1) * ((1 / 5 : ℝ) ^ (N - j) * 5 ^ (N - j)) := by ring
    _ = _ := by rw [p5, mul_one]

/-- the folded angle at a bond is `0` or plus or minus the angle at one bond of the ball, the same for all angles. -/
theorem foldA_all {n s : ℕ} [NeZero n] (hn : 4 * s + 4 ≤ n) (y₀ : Si n) (b : Bo n) :
    (∀ A : Bo n → ℝ, foldA s y₀ (cx A) b = 0) ∨ (dT (fold s y₀ b.1 + ev n b.2) y₀ ≤ s ∧ ∀ A : Bo n → ℝ, |A (fold s y₀ b.1, b.2)| ≤ 3 → foldA s y₀ (cx A) b = A (fold s y₀ b.1, b.2)) ∨
      (fold s y₀ (b.1 + ev n b.2) + ev n b.2 = fold s y₀ b.1 ∧ ∀ A : Bo n → ℝ, |A (fold s y₀ (b.1 + ev n b.2), b.2)| ≤ 3 → foldA s y₀ (cx A) b = -A (fold s y₀ (b.1 + ev n b.2), b.2)) := by
  unfold foldA
  simp only
  split_ifs with h2 h3
  · refine Or.inr (Or.inl ⟨by rw [CeP.fold_fwd y₀ b.1 b.2 h2]; exact CeP.fold_ball hn y₀ _, fun A hA => arg_exp' hA⟩)
  · exact Or.inr (Or.inr ⟨CeP.fold_bwd y₀ b.1 b.2 h3, fun A hA => congrArg Neg.neg (arg_exp' hA)⟩)
  · exact Or.inl fun _ => rfl

/-- a family of real references over `s`. -/
structure Rf [LamR] (p : Par M N) (h : ℕ) (s : Sys (Si (side M N))) (F : s.Om → FF M N) (c : ℝ) : Prop where
  cr : ∀ ω, p.CritF h (F ω)
  re : ∀ ω, (F ω).Real
  bd : FBd N h s F c

theorem Rf_DB [LamR] {p : Par M N} {k : MinC} {gM cs Cd : ℝ} (B : Bs p k gM cs h) (hd : DatP p.δ p.Mc gM k Cd) (hs : SysH N h gM s) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ k.c₀) (hF : Rf p h s F c) (ω : s.Om) (t : ℕ) (y₀ : Si (side M h)) :
    (∀ x, ‖(F ω).dat h p.x₀ x‖ ≤ Cd * c * (1 / 5 : ℝ) ^ (N - h)) ∧ (∀ b, |ang h (F ω) b| ≤ Cd * c) ∧ DB p h t (F ω) y₀ (Cd * c) := by
  have H := hd M N h B.hh.le p.K p.x₀ B.hx B.hx' s hs F c hc hc' hF.cr hF.bd h le_rfl B.hh.le
  have h1 : ∀ x, ‖(F ω).dat h p.x₀ x‖ ≤ Cd * c * (1 / 5 : ℝ) ^ (N - h) := fun x => by
    have := (H (MiP.lft B.hh.le x) 0).1.norm_le ω
    rwa [MiP.prj_lft] at this
  have h2 : ∀ b, |ang h (F ω) b| ≤ Cd * c := fun b => by
    have := (H (MiP.lft B.hh.le b.1) b.2).2.2.norm_le ω
    rw [MiP.prj_lft] at this
    have e : ‖((ang h (F ω) b : ℝ) : ℂ)‖ ≤ 5 ^ (N - h) * (Cd * c * (1 / 5 : ℝ) ^ (N - h)) := by
      rw [ang_eq B.hh.le (hF.re ω), norm_mul]
      have h5 : ‖(5 : ℂ) ^ (N - h)‖ = 5 ^ (N - h) := by rw [norm_pow]; norm_num
      rw [h5]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [nr] at e
    refine e.trans (le_of_eq ?_)
    linear_combination (Cd * c) * p5 (N - h)
  exact ⟨h1, h2, fun x _ => h1 x, fun b _ _ => h2 b⟩

/-- **the folded solutions are a family of the folded system.** -/
theorem foF_fam [LamR] {p : Par M N} {k : MinC} {gM cs Cd : ℝ} (B : Bs p k gM cs h) (hd : DatP p.δ p.Mc gM k Cd) (hCd : 1 ≤ Cd) (hs : SysH N h gM s) {t : ℕ} (ht : 1 ≤ t) (hn : 4 * t + 4 ≤ side M h) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c)
    (hc' : 9 * Cd * c ≤ k.c₂) (hF : Rf p h s F c) (y₀ : Si (side M h)) {fld : Si (side M N) → Si (side M N)} (f1 : ∀ x x', dT (fld x) (fld x') ≤ dT x x') (f2 : ∀ x, prj N h (fld x) = fold t y₀ (prj N h x)) :
    Rf p h (s.comap fld) (fun ω => foF p h t (F ω) y₀) (k.Cm * (9 * Cd * c)) := by
  have hcc : 0 ≤ Cd * c := mul_nonneg (by linarith) hc
  have hc1 : c ≤ k.c₀ := by have := k.c₂_le; nlinarith
  have hsc := CoP.sys_comap hs B.hg.le f1
  have hdb := fun ω => Rf_DB B hd hs hc hc1 hF ω t y₀
  have H := hd M N h B.hh.le p.K p.x₀ B.hx B.hx' s hs F c hc hc1 hF.cr hF.bd h le_rfl B.hh.le
  have hle : Cd * c * (1 / 5 : ℝ) ^ (N - h) ≤ 9 * Cd * c * (1 / 5 : ℝ) ^ (N - h) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hD : DBd N h (s.comap fld) (fun ω x => (F ω).dat h p.x₀ (fold t y₀ x)) (fun ω => CeP.cj fun x => (F ω).dat h p.x₀ (fold t y₀ x)) (fun ω b => (((1 / 5 : ℝ) ^ (N - h) * foldA t y₀ (cx (ang h (F ω))) b : ℝ) : ℂ)) (9 * Cd * c) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
    · show s.NB (fld x) (fun ω => (F ω).dat h p.x₀ (fold t y₀ (prj N h x))) _
      rw [← f2]; exact (H (fld x) 0).1.mono hle
    · show s.NB (fld x) (fun ω => (starRingEnd ℂ) ((F ω).dat h p.x₀ (fold t y₀ (prj N h x)))) _
      rw [← f2]
      exact ((H (fld x) 0).2.1.congr fun ω => (dat_real (hF.re ω) _).symm).mono hle
    · show s.NB (fld x) (fun ω => (((1 / 5 : ℝ) ^ (N - h) * foldA t y₀ (cx (ang h (F ω))) (prj N h x, μ) : ℝ) : ℂ)) _
      have hsm : ∀ ω b, |ang h (F ω) b| ≤ 3 := fun ω b => ((hdb ω).2.1 b).trans (by have := c₂_le1 k; nlinarith)
      rcases foldA_all hn y₀ (prj N h x, μ) with e | ⟨-, e⟩ | ⟨e0, e⟩
      · refine (CoP.nb0 (fld x) (by positivity)).congr fun ω => ?_
        rw [e]; simp
      · refine ((H (fld x) μ).2.2.congr fun ω => ?_).mono hle
        rw [e _ (hsm ω _), ← Qb_ang B.hh.le (hF.re ω), f2]
      · have h3 := (H (MiP.lft B.hh.le (fold t y₀ (prj N h x + ev _ μ))) μ).2.2
        rw [MiP.prj_lft] at h3
        have h4 := nb_mv B.hh.le B.hg.le hs (x := fld x) (m := 1) (by
          rw [MiP.prj_lft, f2]
          have h5 : fold t y₀ (prj N h x + ev _ μ) + ev _ μ = fold t y₀ (prj N h x) := e0
          rw [← h5, MiP.dT_comm]; exact MiP.dT_ev1 _ _) h3
        refine (h4.neg.congr fun ω => ?_).mono ?_
        · rw [e _ (hsm ω _), mul_neg, Complex.ofReal_neg, ← Qb_ang B.hh.le (hF.re ω)]
        · have h6 : Real.exp (gM * ((1 : ℕ) + 1)) ≤ 9 := by
            have h7 : gM * ((1 : ℕ) + 1) ≤ 2 := by push_cast; linarith [B.hg1]
            refine (Real.exp_le_exp.2 h7).trans ?_
            have h8 := Real.exp_one_lt_d9
            have h9 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [h9]; nlinarith [Real.exp_pos 1]
          calc _ ≤ 9 * (Cd * c * (1 / 5 : ℝ) ^ (N - h)) := mul_le_mul_of_nonneg_right h6 (by positivity)
            _ = _ := by ring
  have h9 : 0 ≤ 9 * Cd * c := by linarith
  obtain ⟨G, g1, g2, g3⟩ := CoP.ex_fam B.F1 B.div B.hh.le p.K B.hx B.hx' hsc h9 hc' hD
  have hG : ∀ ω, G ω = foF p h t (F ω) y₀ := fun ω => by
    obtain ⟨e1, e2, e3, -⟩ := foF_spec B ht hn (τ := 9 * Cd * c) h9 hc' ⟨fun x hx => ((hdb ω).2.2.z x hx).trans hle, fun b h1 h2 => ((hdb ω).2.2.a b h1 h2).trans (by linarith)⟩
    have e4 := g1 ω
    unfold CoP.CrF at e4
    obtain ⟨e5, e6, e7⟩ := g3 ω
    rw [e5, e6, e7] at e4
    refine (B.F1 M N h B.div B.hh.le p.K p.x₀ B.hx B.hx').2 _ _ _ _ _ e4 e1 (MiP.FBd.mono' (h := h) (s := SysPt _) (F := fun _ => G ω) (c := k.Cm * (9 * Cd * c)) ?_ e3) (MiP.FBd.mono' e2 e3)
    exact ⟨fun x => CeP.nb_pt _ ((g2.ψ_le x).norm_le ω), fun x => CeP.nb_pt _ ((g2.ψ'_le x).norm_le ω), fun x => CeP.nb_pt _ ((g2.dψ_le x).norm_le ω), fun x => CeP.nb_pt _ ((g2.dψ'_le x).norm_le ω),
      fun x => CeP.nb_pt _ ((g2.α_le x).norm_le ω), fun x ν => CeP.nb_pt _ ((g2.dα_le x ν).norm_le ω)⟩
  have hG' : G = fun ω => foF p h t (F ω) y₀ := funext hG
  refine ⟨fun ω => ?_, fun ω => ?_, ?_⟩
  · rw [← hG ω]; exact g1 ω
  · exact (foF_spec B ht hn (τ := 9 * Cd * c) h9 hc' ⟨fun x hx => ((hdb ω).2.2.z x hx).trans hle, fun b h1 h2 => ((hdb ω).2.2.a b h1 h2).trans (by linarith)⟩).2.2.2
  · exact Eq.subst (motive := fun G' : s.Om → FF M N => FBd N h (s.comap fld) G' (k.Cm * (9 * Cd * c))) hG' g2

end
end AdS
end PaperLean

/-! # Part 6: the folded solution against the reference, one height finer -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))}

theorem crF [LamR] {p : Par M N} (F : FF M N) : p.CritF h F ↔ Crit p.K h p.x₀ F (F.dat h p.x₀) (F.dat' h p.x₀) (Qb N h F.α) := Iff.rfl

theorem foF_data [LamR] {p : Par M N} {k : MinC} {gM cs : ℝ} (B : Bs p k gM cs h) {t : ℕ} (ht : 1 ≤ t) (hn : 4 * t + 4 ≤ side M h) {F : FF M N} (hF : F.Real) {y₀ : Si (side M h)} {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (hD : DB p h t F y₀ τ) :
    (∀ x, dT x y₀ ≤ t → (foF p h t F y₀).dat h p.x₀ x = F.dat h p.x₀ x ∧ (foF p h t F y₀).dat' h p.x₀ x = F.dat' h p.x₀ x) ∧
      ∀ b : Bo (side M h), dT b.1 y₀ ≤ t → dT (b.1 + ev _ b.2) y₀ ≤ t → Qb N h (foF p h t F y₀).α b = Qb N h F.α b := by
  obtain ⟨e1, -⟩ := foF_spec B ht hn h0 hτ hD
  obtain ⟨d1, d2, d3⟩ := crit_dat B.hh.le e1
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun b hb hb' => ?_⟩
  · rw [d1]; show F.dat h p.x₀ (fold t y₀ x) = _; rw [CeP.fold_id hn y₀ x hx]
  · rw [d2, dat_real hF]; show (starRingEnd ℂ) (F.dat h p.x₀ (fold t y₀ x)) = _; rw [CeP.fold_id hn y₀ x hx]
  · rw [d3, Qb_ang B.hh.le hF]
    show (((1 / 5 : ℝ) ^ (N - h) * foldA t y₀ (cx (ang h F)) b : ℝ) : ℂ) = _
    rw [CeP.foldA_in hn y₀ _ b hb hb']
    show (((1 / 5 : ℝ) ^ (N - h) * Complex.arg ((Circle.exp (ang h F b) : Circle) : ℂ) : ℝ) : ℂ) = _
    rw [arg_exp' ((hD.a b hb hb').trans (by linarith [c₂_le1 k]))]

theorem sysH_up {g' : ℝ} (hh : h < N) (hg : 0 ≤ g') (hs : SysH N (h + 1) g' s) : SysH N h (5 * g') s := by
  have e : g' * (1 / 5 : ℝ) ^ (N - (h + 1)) = 5 * g' * (1 / 5 : ℝ) ^ (N - h) := by
    rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ]; ring
  unfold SysH at hs ⊢; rw [← e]; exact hs

/-- the numbers of the comparison: `ρ` : the size of the differences. -/
def rhoC [LamR] (k : MinC) (gM Cd Cc c : ℝ) (R : ℕ) : ℝ := Cc * (k.Cm * (9 * Cd * c)) * Real.exp (-(gM / 2) * R)

/-- **the folded solution around `y₀` against `F`**, at all fine sites near `y₀`. -/
theorem cmpF [LamR] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ : ℝ} (B : Bs p k gM cs h) (hd : DatP p.δ p.Mc gM k Cd) (hCd : 1 ≤ Cd) (hcm : CmpP p.δ p.Mc gM k Cc c₁) (hs : SysH N h (gM / 2) s) {t : ℕ} (ht : 1 ≤ t) (hn : 4 * t + 4 ≤ side M h)
    {F : s.Om → FF M N} {c : ℝ} (hc : 0 < c) (hc' : 9 * Cd * c ≤ k.c₂) (hc1 : Cc * (k.Cm * (9 * Cd * c)) ≤ c₁) (hxc : p.x₀ * 5 ^ (N - h) ≤ c) (hF : Rf p h s F c) (y₀ : Si (side M h)) {R : ℕ} (hR : 2 * R + 1 ≤ t) (x : Si (side M N)) (hx : dT (prj N h x) y₀ ≤ 1) :
    s.NB x (fun ω => (foF p h t (F ω) y₀).dat (h + 1) p.x₀ (prj N (h + 1) x) - (F ω).dat (h + 1) p.x₀ (prj N (h + 1) x)) (rhoC k gM Cd Cc c R * (1 / 5 : ℝ) ^ (N - h)) ∧
    s.NB x (fun ω => (foF p h t (F ω) y₀).dat' (h + 1) p.x₀ (prj N (h + 1) x) - (F ω).dat' (h + 1) p.x₀ (prj N (h + 1) x)) (rhoC k gM Cd Cc c R * (1 / 5 : ℝ) ^ (N - h)) ∧
    (∀ μ, s.NB x (fun ω => Qb N (h + 1) (foF p h t (F ω) y₀).α (prj N (h + 1) x, μ) - Qb N (h + 1) (F ω).α (prj N (h + 1) x, μ)) (rhoC k gM Cd Cc c R * (1 / 5 : ℝ) ^ (N - h))) ∧
    s.NB x (fun ω => phs N h (foF p h t (F ω) y₀).α (prj N (h + 1) x) - phs N h (F ω).α (prj N (h + 1) x)) (rhoC k gM Cd Cc c R) := by
  have hCm := k.Cm_le
  have hsM : SysH N h gM s := CoP.sys_mono hs (by linarith [B.hg])
  obtain ⟨fld, f1, f2, f3⟩ := fineFold M N h t B.hh.le hn ht y₀
  have hG := foF_fam B hd hCd hsM ht hn hc.le hc' hF y₀ f1 f2
  have h9 : c ≤ k.Cm * (9 * Cd * c) := by
    have h8 : c ≤ 9 * Cd * c := by nlinarith
    exact h8.trans (le_mul_of_one_le_left (by positivity) hCm)
  have hpos : 0 < k.Cm * (9 * Cd * c) := by positivity
  have hball : ∀ z : Si (side M h), dT z (prj N h x) ≤ 2 * R → dT z y₀ ≤ t := fun z hz => by have := MiP.dT_tri z (prj N h x) y₀; omega
  have hc0 : c ≤ k.c₀ := by have := k.c₂_le; nlinarith
  have hdb := fun ω => (Rf_DB B hd hsM hc.le hc0 hF ω t y₀).2.2
  have hdat := fun ω => foF_data B ht hn (hF.re ω) (τ := Cd * c) (by positivity) (by nlinarith [k.c₂_pos]) (hdb ω)
  obtain ⟨k1, k2, k3, k4⟩ := hcm M N h B.hh p rfl rfl B.hc₀ B.div B.hx _ hpos hc1 (hxc.trans h9) s hs fld (prj N h x) R f1 (fun z hz => f3 z (hball _ hz)) F (fun ω => foF p h t (F ω) y₀) hF.cr hG.cr
    (MiP.FBd.mono' hF.bd h9) hG.bd (fun z hz ω => ⟨((hdat ω).1 _ (hball _ hz)).1, ((hdat ω).1 _ (hball _ hz)).2, fun μ hμ => (hdat ω).2 (prj N h z, μ) (hball _ hz) (hball _ hμ)⟩) x rfl
  exact ⟨k1.neg.congr fun ω => by ring, k2.neg.congr fun ω => by ring, fun μ => (k3 μ).neg.congr fun ω => by ring, k4.neg.congr fun ω => by ring⟩

/-- the axial angles, as functions of the parameters. -/
theorem axA_real (hh : h < N) {F : FF M N} (hF : F.Real) (b : Bo (side M (h + 1))) : ((axA N h F.α b : ℝ) : ℂ) = (5 : ℂ) ^ (N - (h + 1)) * Qb N (h + 1) F.α b + phs N h F.α b.1 - phs N h F.α (b.1 + ev _ b.2) := by
  unfold axA
  rw [Complex.sub_re, Complex.add_re, Complex.ofReal_sub, Complex.ofReal_add, phs_real hh hF, phs_real hh hF, ← Qb_real (h := h + 1) (by omega) hF]
  congr 2
  rw [show ((5 : ℂ) ^ (N - (h + 1))) = ((5 ^ (N - (h + 1)) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_mul]

theorem pw_step (hh : h < N) : (1 / 5 : ℝ) ^ (N - h) = 1 / 5 * (1 / 5 : ℝ) ^ (N - (h + 1)) := by rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ]; ring

theorem exp_le2 {g' : ℝ} (hg3 : 30 * g' ≤ 1) : Real.exp (g' * ((14 : ℕ) + 1)) ≤ 2 := by
  refine (Real.exp_le_exp.2 (show g' * ((14 : ℕ) + 1) ≤ 1 / 2 by push_cast; linarith)).trans ?_
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

theorem dT_blk {z z' : Si (side M (h + 1))} (e : bl (n := side M h) z = bl (n := side M h) z') : dT z z' ≤ 4 := by
  have h1 := MiP.dT_bl (n := side M h) z z'
  rw [e, MiP.dT_self] at h1
  have h2 : dT (M := 5 * side M h) z z' ≤ 4 := by omega
  exact h2

theorem dT_blk1 {z z' : Si (side M (h + 1))} {m : ℕ} (e : dT z z' ≤ 5 * m) : dT (bl (n := side M h) z) (bl (n := side M h) z') ≤ m := by
  have h1 := TaP.dT_bl_low (n := side M h) z z'
  have h2 : dT (M := 5 * side M h) z z' ≤ 5 * m := e
  omega

theorem cmpAx [LamR] {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} (B : Bs p k gM cs h) (hd : DatP p.δ p.Mc gM k Cd) (hCd : 1 ≤ Cd) (hcm : CmpP p.δ p.Mc gM k Cc c₁) (hCc : 1 ≤ Cc) (hg' : 0 ≤ g') (hs : SysH N (h + 1) g' s) (hg2 : 5 * g' ≤ gM / 2) (hg3 : 30 * g' ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) (hn : 4 * t + 4 ≤ side M h)
    {F : s.Om → FF M N} {c : ℝ} (hc : 0 < c) (hc' : 9 * Cd * c ≤ k.c₂) (hc1 : Cc * (k.Cm * (9 * Cd * c)) ≤ c₁) (hxc : p.x₀ * 5 ^ (N - h) ≤ c) (hF : Rf p h s F c) (y₀ : Si (side M h)) {R : ℕ} (hR : 2 * R + 1 ≤ t) (b : Bo (side M (h + 1)))
    (hb : bl (n := side M h) b.1 = y₀) (x : Si (side M N)) (hx : dT (prj N (h + 1) x) b.1 ≤ 9) :
    s.NB x (fun ω => ((axR N h (foF p h t (F ω) y₀).α b - axR N h (F ω).α b : ℝ) : ℂ)) (12 * rhoC k gM Cd Cc c R) := by
  set ρ := rhoC k gM Cd Cc c R with hρ
  have hCm := k.Cm_le
  have hρ0 : 0 ≤ ρ := by unfold rhoC at hρ; rw [hρ]; positivity
  have hs1 : SysH N h (gM / 2) s := CoP.sys_mono (sysH_up B.hh hg' hs) hg2
  have hsM : SysH N h gM s := CoP.sys_mono hs1 (by linarith [B.hg])
  have hc0 : c ≤ k.c₀ := by have := k.c₂_le; nlinarith
  have hre := fun ω => (foF_spec B ht hn (τ := Cd * c) (by positivity) (by nlinarith [k.c₂_pos]) (Rf_DB B hd hsM hc.le hc0 hF ω t y₀).2.2).2.2.2
  have hj : h + 1 ≤ N := B.hh
  have he := exp_le2 hg3
  have hy1 : ∀ z : Si (side M (h + 1)), dT (prj N (h + 1) x) z ≤ 14 → dT (bl (n := side M h) z) y₀ ≤ 1 →
      s.NB x (fun ω => phs N h (foF p h t (F ω) y₀).α z - phs N h (F ω).α z) (2 * ρ) ∧ ∀ μ, s.NB x (fun ω => Qb N (h + 1) (foF p h t (F ω) y₀).α (z, μ) - Qb N (h + 1) (F ω).α (z, μ)) (2 * (ρ * (1 / 5 : ℝ) ^ (N - h))) := by
    intro z hz1 hz2
    have e := MiP.prj_lft hj z
    obtain ⟨-, -, k3, k4⟩ := cmpF B hd hCd hcm hs1 ht hn hc hc' hc1 hxc hF y₀ hR (MiP.lft hj z) (by rw [EnG.prj_step B.hh, e]; exact hz2)
    rw [e] at k4
    refine ⟨(nb_mv hj hg' hs (m := 14) (by rw [e]; exact hz1) k4).mono (mul_le_mul_of_nonneg_right he hρ0), fun μ => ?_⟩
    have k5 := k3 μ
    rw [e] at k5
    exact (nb_mv hj hg' hs (m := 14) (by rw [e]; exact hz1) k5).mono (mul_le_mul_of_nonneg_right he (by positivity))
  -- the axial angle at one bond of the block, seen from a near site
  have key : ∀ b' : Bo (side M (h + 1)), bl (n := side M h) b'.1 = y₀ → dT (prj N (h + 1) x) b'.1 ≤ 13 → s.NB x (fun ω => ((axA N h (foF p h t (F ω) y₀).α b' - axA N h (F ω).α b' : ℝ) : ℂ)) (6 * ρ) := by
    intro b' hb' hnear
    obtain ⟨a1, a2⟩ := hy1 b'.1 (by omega) (by rw [hb', MiP.dT_self]; exact Nat.zero_le _)
    have h3 := MiP.dT_ev1 b'.1 b'.2
    obtain ⟨a3, -⟩ := hy1 (b'.1 + ev _ b'.2) (by have := MiP.dT_tri (prj N (h + 1) x) b'.1 (b'.1 + ev _ b'.2); omega) (by
      rw [← hb']; exact dT_blk1 (m := 1) (by rw [MiP.dT_comm]; omega))
    refine ((((a2 b'.2).const_mul ((5 : ℂ) ^ (N - (h + 1)))).add a1).sub a3).congr (fun ω => ?_) |>.mono ?_
    · rw [Complex.ofReal_sub, axA_real B.hh (hre ω), axA_real B.hh (hF.re ω)]; ring
    · have h5 : ‖(5 : ℂ) ^ (N - (h + 1))‖ = 5 ^ (N - (h + 1)) := by rw [norm_pow]; norm_num
      rw [h5, pw_step B.hh]
      have h6 := p5 (N - (h + 1))
      calc _ = 2 / 5 * ρ * ((1 / 5 : ℝ) ^ (N - (h + 1)) * 5 ^ (N - (h + 1))) + 2 * ρ + 2 * ρ := by ring
        _ ≤ _ := by rw [h6]; linarith
  have k1 := key b hb (by omega)
  unfold axR
  split_ifs with h4
  · have h7 : dT b.1 (rfb h b).1 ≤ 4 := dT_blk (rfb_bl b).symm
    have k2 := key (rfb h b) ((rfb_bl b).trans hb) (by have := MiP.dT_tri (prj N (h + 1) x) b.1 (rfb h b).1; omega)
    exact ((k1.sub k2).congr fun ω => by push_cast; ring).mono (by linarith)
  · exact (k1.congr fun ω => by push_cast; ring).mono (by linarith)

end
end AdS
end PaperLean

/-! # Part 7: the links of a step around a reference -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

section
variable {n : ℕ} [NeZero n]

/-- angles in the axial gauge: the path sums vanish. -/
theorem ax_tree (A : Bo (5 * n) → ℂ) (y : Si n) (t : Offs) : treeS (fun b => A b - AlP.gr (tw A) b) y t = 0 := by
  have e1 : treeS (fun b => A b - AlP.gr (tw A) b) y t = treeS A y t - treeS (AlP.gr (tw A)) y t := (AlP.treeL y t).map_sub A (AlP.gr (tw A))
  have e2 : tw A (pt y t) = treeS A y t - (1 / 125 : ℂ) * ∑ t : Offs, treeS A y t := by unfold tw; rw [AvP.bl_pt, AvP.off_pt]
  have e3 : tw A (corner y) = treeS A y (fun _ => 0) - (1 / 125 : ℂ) * ∑ t : Offs, treeS A y t := by unfold tw corner; rw [AvP.bl_pt, AvP.off_pt]
  have e4 : treeS A y (fun _ => 0) = 0 := by simp [treeS]
  rw [e1, AlP.treeS_gr, e2, e3, e4]; ring

theorem ax_qbar (A : Bo (5 * n) → ℂ) (b : Bo n) : qbar (fun b => A b - AlP.gr (tw A) b) b = qbar A b := by
  rw [EnG.qbar_sub, AlP.qbar_gr, AlP.mn_tw]; simp [AlP.gr]

theorem sum5_le {A : Bo (5 * n) → ℂ} {c : ℝ} (hA : ∀ b, ‖A b‖ ≤ c) (x : Si (5 * n)) (μ : Fin 3) : ‖∑ s ∈ range 5, A (x + s • ev _ μ, μ)‖ ≤ 5 * c := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hA _).trans ?_)
  simp

/-- the average of links in the axial gauge. -/
theorem avu_ax (A : Bo (5 * n) → ℂ) (hA : ∀ b, ‖A b - AlP.gr (tw A) b‖ ≤ 1 / 4) (b : Bo n) :
    avu (fun b => Complex.exp (Complex.I * (A b - AlP.gr (tw A) b))) b = Complex.exp (Complex.I * (5 * qbar A b)) := by
  have h0 : ∀ y, AlP.tm (fun b => A b - AlP.gr (tw A) b) y = 0 := fun y => by unfold AlP.tm; simp only [ax_tree]; simp
  rw [AlP.avu_exp (fun b => A b - AlP.gr (tw A) b) b fun t => ?_, h0, h0, ax_qbar, add_zero, sub_zero]
  rw [ax_tree, ax_tree, zero_add, sub_zero]
  refine (norm_sub_le _ _).trans_lt ?_
  have h1 := sum5_le hA (pt b.1 t) b.2
  have h2 := sum5_le hA (corner b.1) b.2
  linarith

/-- real axial links are links of a step over their averages, with their own relative angles. -/
theorem lnk_n (hC : EffCen) (A : Bo (5 * n) → ℂ) (V : Bo (5 * n) → ℝ) (W : Bo n → ℝ) (e1 : ∀ b, (V b : ℂ) = A b - AlP.gr (tw A) b) (hs : ∀ b, |V b| ≤ 1 / 200) (hW : ∀ b, (W b : ℂ) = 5 * qbar A b) :
    fib (cx W) (lnk fun b : frB n => V b.1 - if (off b.1.1 b.1.2 : ℕ) = 4 then V (refB b.1) else 0) = cx V := by
  have hn : ∀ b, ‖A b - AlP.gr (tw A) b‖ ≤ 1 / 4 := fun b => by rw [← e1, nr]; exact (hs b).trans (by norm_num)
  have e2 : cl (cx V) = fun b : Bo (5 * n) => Complex.exp (Complex.I * (A b - AlP.gr (tw A) b)) := by
    funext b
    show ((Circle.exp (V b) : Circle) : ℂ) = _
    rw [ee1, e1]
  have e3 : avuC (cx V) = cx W := by
    funext b
    apply Circle.coe_injective
    rw [AvP.avuC_coe, e2, avu_ax A hn b, ← hW]
    exact (ee1 _).symm
  have e5 : rel (cx V) = fun b : frB n => V b.1 - if (off b.1.1 b.1.2 : ℕ) = 4 then V (refB b.1) else 0 := by
    funext b
    have h1 := abs_le.1 (hs b.1)
    have h2 := abs_le.1 (hs (refB b.1))
    show Complex.arg ((if (off b.1.1 b.1.2 : ℕ) = 4 then Circle.exp (V b.1) * (Circle.exp (V (refB b.1)))⁻¹ else Circle.exp (V b.1) : Circle) : ℂ) = _
    split_ifs
    · rw [← Circle.exp_neg, ← Circle.exp_add, arg_exp' (by rw [abs_le]; constructor <;> linarith)]; ring
    · rw [arg_exp' (by rw [abs_le]; constructor <;> linarith), sub_zero]
  have e6 := hC n (cx V) (by
    intro y t
    rw [e2, AlP.trans_exp (fun b => A b - AlP.gr (tw A) b) y t, ax_tree]; simp)
  rw [e3, e5] at e6
  exact e6

/-- a gauge function of the coarse lattice goes through a step. -/
theorem fib_gauge {v v' : Bo n → Circle} (lam : Si n → Circle) (u : Bo (5 * n) → Circle) (b : Bo (5 * n))
    (h : (off b.1 b.2 : ℕ) = 4 → v (bl b.1, b.2) = lam (bl b.1) * v' (bl b.1, b.2) * (lam (bl b.1 + ev n b.2))⁻¹) :
    fib v u b = lam (bl b.1) * fib v' u b * (lam (bl (b.1 + ev _ b.2)))⁻¹ := by
  by_cases hb : (off b.1 b.2 : ℕ) = 4
  · rw [AvP.fib_face _ _ hb, AvP.fib_face _ _ hb, h hb, AvP.bl_face b.1 b.2 hb]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  · rw [AvP.fib_in _ _ hb, AvP.fib_in _ _ hb, AvP.bl_in b.1 b.2 hb]
    rw [mul_comm (lam (bl b.1)), mul_inv_cancel_right]

end

variable {M N h : ℕ} [NeZero M]

/-- the axial angles of a configuration as real angles. -/
def axV (N h : ℕ) (F : FF M N) (b : Bo (side M (h + 1))) : ℝ := axA N h F.α b

theorem axA_gr (hh : h < N) {F : FF M N} (hF : F.Real) (b : Bo (side M (h + 1))) : ((axV N h F b : ℝ) : ℂ) = (5 : ℂ) ^ (N - (h + 1)) * Qb N (h + 1) F.α b - (phs N h F.α (b.1 + ev _ b.2) - phs N h F.α b.1) := by
  unfold axV; rw [axA_real hh hF]; ring

/-- the axial links of `F` are links of a step over the averaged links, with their own relative angles. -/
theorem lnk_cen (hC : EffCen) (hh : h < N) {F : FF M N} (hF : F.Real) (hs : ∀ b, |axV N h F b| ≤ 1 / 200) :
    fib (n := side M h) (cx (ang h F)) (lnk fun b : frB (side M h) => CeP.tf h b F) = cx (n := side M (h + 1)) (axV N h F) := by
  have a1 := fun x : Si (side M (h + 1)) => AlP.tw_cmul (n := side M h) ((5 : ℂ) ^ (N - (h + 1))) (Qb N (h + 1) F.α) x
  have a2 := fun b : Bo (side M h) => EnG.qbar_smul (n := side M h) ((5 : ℂ) ^ (N - (h + 1))) (Qb N (h + 1) F.α) b
  refine lnk_n (n := side M h) hC (fun b => (5 : ℂ) ^ (N - (h + 1)) * Qb N (h + 1) F.α b) (axV N h F) (ang h F) (fun b => ?_) hs fun b => ?_
  · exact (axA_gr hh hF b).trans (congrArg₂ (fun p q => (5 : ℂ) ^ (N - (h + 1)) * Qb N (h + 1) F.α b - (p - q)) (a1 (b.1 + ev (5 * side M h) b.2)).symm (a1 b.1).symm)
  · rw [ang_eq hh.le hF, AlP.Qb_lt hh]
    have a3 := a2 b
    have a5 : (5 : ℂ) ^ (N - h) = 5 * 5 ^ (N - (h + 1)) := by rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ]; ring
    linear_combination qbar (n := side M h) (Qb N (h + 1) F.α) b * a5 - 5 * a3

/-- **the links of a step around a reference**: `θ` : the angles at the free bonds; the links over the bond are those of `F` in the axial gauge, times the field of the differences, in the gauge `lam` of the coarse lattice. -/
theorem lnk_ref (hL : EffLin) (hC : EffCen) (hh : h < N) {F : FF M N} (hF : F.Real) (hs : ∀ b, |axV N h F b| ≤ 1 / 200) (v : Bo (side M h) → Circle) (lam : Si (side M h) → ℝ) (θ : frB (side M h) → ℝ) (b : Bo (side M (h + 1)))
    (hv : offc h b = 4 → v (bl (n := side M h) b.1, b.2) = Circle.exp (lam (bl (n := side M h) b.1)) * cx (ang h F) (bl (n := side M h) b.1, b.2) * (Circle.exp (lam (bl (n := side M h) b.1 + ev _ b.2)))⁻¹)
    (hθ : offc h b = 4 → ∀ b' : frB (side M h), (bl (n := side M h) b'.1.1 = bl (n := side M h) b.1 ∨ bl (n := side M h) b'.1.1 = bl (n := side M h) b.1 + ev _ b.2) → |θ b' - CeP.tf h b' F| ≤ 1 / 100) :
    fib (n := side M h) v (lnk θ) b = Circle.exp (lam (bl (n := side M h) b.1)) * Circle.exp (axV N h F b + (extB (n := side M h) (fun b' => ((θ b' - CeP.tf h b' F : ℝ) : ℂ)) b).re) * (Circle.exp (lam (bl (n := side M h) (b.1 + ev _ b.2))))⁻¹ := by
  rw [show fib (n := side M h) v (lnk θ) b = _ from fib_gauge (n := side M h) (v' := cx (ang h F)) (fun y => Circle.exp (lam y)) (lnk θ) b hv]
  congr 2
  have e1 : (θ : frB (side M h) → ℝ) = fun b' => CeP.tf h b' F + (θ b' - CeP.tf h b' F) := funext fun b' => by ring
  obtain ⟨h1, h2⟩ := hL (side M h) (cx (ang h F)) (fun b' => CeP.tf h b' F) (fun b' => θ b' - CeP.tf h b' F)
  have e2 : fib (n := side M h) (cx (ang h F)) (lnk fun b : frB (side M h) => CeP.tf h b F) b = Circle.exp (axV N h F b) := by rw [lnk_cen hC hh hF hs]; rfl
  have htf : ∀ b' : frB (side M h), |CeP.tf h b' F| ≤ 1 / 100 := fun b' => by
    have h3 := abs_le.1 (hs b'.1)
    have h4 := abs_le.1 (hs (rfb h b'.1))
    show |axV N h F b'.1 - if offc h b'.1 = 4 then axV N h F (rfb h b'.1) else 0| ≤ _
    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  rw [Circle.exp_add, ← e2]
  by_cases hb : offc h b = 4
  · have h3 := h2 (bl (n := side M h) b.1, b.2) (fun b' hb' => ⟨htf b', hθ hb b' hb'⟩) b rfl hb
    rw [← e1] at h3; exact h3
  · have h3 := h1 b hb
    rw [← e1] at h3; exact h3

end
end AdS
end PaperLean

/-! # Part 8: the displacement of the data of a step against a reference, its size -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))}

/-- the displacement of the scalar data, of its partner and of the angles, in the ball of radius `r` around `q`: the folded solutions against the reference `F`, and the labels `L`; `lam` : the gauge of the reference. -/
def dZ [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (r : ℕ) (L : Lb (side M h) → ℝ) (x : Si (side M (h + 1))) : ℂ :=
  if dT x q ≤ r then (foF p h t F (bl (n := side M h) x)).dat (h + 1) p.x₀ x - F.dat (h + 1) p.x₀ x +
    Complex.exp (-Complex.I * lam (bl (n := side M h) x)) * Complex.exp (-Complex.I * phs N h (foF p h t F (bl (n := side M h) x)).α x) * dsZ (n := side M h) (p.ep h) (fun u => (L u : ℂ)) x else 0
def dZ' [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (r : ℕ) (L : Lb (side M h) → ℝ) (x : Si (side M (h + 1))) : ℂ :=
  if dT x q ≤ r then (foF p h t F (bl (n := side M h) x)).dat' (h + 1) p.x₀ x - F.dat' (h + 1) p.x₀ x +
    Complex.exp (Complex.I * lam (bl (n := side M h) x)) * Complex.exp (Complex.I * phs N h (foF p h t F (bl (n := side M h) x)).α x) * dsZ' (n := side M h) (p.ep h) (fun u => (L u : ℂ)) x else 0
/-- the difference of the relative angles of the folded solution of the block and of the reference. -/
def dT0 [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (b : frB (side M h)) : ℝ := CeP.tf h b (foF p h t F (bl (n := side M h) b.1.1)) - CeP.tf h b F
def dph [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (x : Si (side M (h + 1))) : ℂ := phs N h (foF p h t F (bl (n := side M h) x)).α x - phs N h F.α x
def dA [LamR] (p : Par M N) (h t : ℕ) (F : FF M N) (q : Si (side M (h + 1))) (r : ℕ) (L : Lb (side M h) → ℝ) (b : Bo (side M (h + 1))) : ℂ :=
  if dT b.1 q ≤ r ∧ dT (b.1 + ev _ b.2) q ≤ r then
    ((1 / 5 : ℝ) ^ (N - (h + 1)) : ℝ) * (dph p h t F (b.1 + ev _ b.2) - dph p h t F b.1 + extB (n := side M h) (fun b' => ((dT0 p h t F b' : ℝ) : ℂ)) b) + dsB (n := side M h) (p.ep h) (fun u => (L u : ℂ)) b else 0

theorem ep_ek (p : Par M N) (h : ℕ) : (1 / 5 : ℝ) ^ (N - (h + 1)) * p.ek h = p.ep h := by
  unfold Par.ek Par.ep
  have h1 : (1 / 5 : ℝ) = (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : (Real.sqrt 5)⁻¹ ^ (N - (h + 1)) * Real.sqrt 5 ^ (N - (h + 1)) = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  rw [h1, mul_pow]
  linear_combination p.e₀ * (Real.sqrt 5)⁻¹ ^ (N - (h + 1)) * h2

/-- the numbers and hypotheses of the comparison at one height. -/
structure Cm8 [LamR] (p : Par M N) (k : MinC) (gM cs Cd Cc c₁ g' : ℝ) (h t Rc : ℕ) (c : ℝ) : Prop where
  B : Bs p k gM cs h
  hd : DatP p.δ p.Mc gM k Cd
  hCd : 1 ≤ Cd
  hcm : CmpP p.δ p.Mc gM k Cc c₁
  hCc : 1 ≤ Cc
  hg' : 0 ≤ g'
  hg2 : 5 * g' ≤ gM / 2
  hg3 : 30 * g' ≤ 1
  ht : 1 ≤ t
  hn : 4 * t + 4 ≤ side M h
  hc : 0 < c
  hc' : 9 * Cd * c ≤ k.c₂
  hc1 : Cc * (k.Cm * (9 * Cd * c)) ≤ c₁
  hxc : p.x₀ * 5 ^ (N - h) ≤ c
  hR : 2 * Rc + 1 ≤ t
  hE : Real.exp (44 * (k.Cm * (9 * Cd * c))) ≤ 11 / 10
  hc2 : 2000 * c ≤ 1
  hρ : 6000 * rhoC k gM Cd Cc c Rc ≤ 1

variable [LamR]
variable {p : Par M N} {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c : ℝ}

theorem rho_nn (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) : 0 ≤ rhoC k gM Cd Cc c Rc := by
  have h1 := C.hCd; have h2 := C.hCc; have h3 := k.Cm_le; have h4 := C.hc
  unfold rhoC; positivity

theorem phs_foF_NB (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (x : Si (side M N)) :
    s.NB x (fun ω => phs N h (foF p h t (F ω) (prj N h x)).α (prj N (h + 1) x)) (44 * (k.Cm * (9 * Cd * c))) := by
  have hs1 : SysH N h (gM / 2) s := CoP.sys_mono (sysH_up C.B.hh C.hg' hs) C.hg2
  have hsM : SysH N h gM s := CoP.sys_mono hs1 (by linarith [C.B.hg])
  obtain ⟨fld, f1, f2, f3⟩ := fineFold M N h t C.B.hh.le C.hn C.ht (prj N h x)
  have hG := foF_fam C.B C.hd C.hCd hsM C.ht C.hn C.hc.le C.hc' hF (prj N h x) f1 f2
  have h1 := C.hCd; have h3 := k.Cm_le; have h4 := C.hc
  have h5 := CoP.phs_bd (CoP.sys_comap hsM C.B.hg.le f1) C.B.hg.le C.B.hg1 C.B.hh (by positivity) hG.bd x
  have h6 : fld x = x := f3 x (by rw [MiP.dT_self]; exact Nat.zero_le _)
  have h7 : s.NB (fld x) (fun ω => phs N h (foF p h t (F ω) (prj N h x)).α (prj N (h + 1) x)) (44 * (k.Cm * (9 * Cd * c))) := h5
  rwa [h6] at h7

/-- **the size of the displacement**: the labels `L` have the size `σ` in the ball. -/
theorem dsp_DBd (C : Cm8 p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH N (h + 1) g' s) {F : s.Om → FF M N} (hF : Rf p h s F c) (lam : Si (side M h) → ℝ) (q : Si (side M (h + 1))) (r : ℕ) (L : s.Om → Lb (side M h) → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (l1 : ∀ x, dT (prj N (h + 1) x) q ≤ r → s.NB x (fun ω => dsZ (n := side M h) (p.ep h) (fun u => (L ω u : ℂ)) (prj N (h + 1) x)) (σ * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
      s.NB x (fun ω => dsZ' (n := side M h) (p.ep h) (fun u => (L ω u : ℂ)) (prj N (h + 1) x)) (σ * (1 / 5 : ℝ) ^ (N - (h + 1))) ∧
      ∀ μ, dT (prj N (h + 1) x + ev _ μ) q ≤ r → s.NB x (fun ω => dsB (n := side M h) (p.ep h) (fun u => (L ω u : ℂ)) (prj N (h + 1) x, μ)) (σ * (1 / 5 : ℝ) ^ (N - (h + 1)))) :
    DBd N (h + 1) s (fun ω => dZ p h t (F ω) lam q r (L ω)) (fun ω => dZ' p h t (F ω) lam q r (L ω)) (fun ω => dA p h t (F ω) q r (L ω)) (100 * rhoC k gM Cd Cc c Rc + 11 / 10 * σ) := by
  set ρ := rhoC k gM Cd Cc c Rc with hρ
  have hρ0 : 0 ≤ ρ := rho_nn C
  have hs1 : SysH N h (gM / 2) s := CoP.sys_mono (sysH_up C.B.hh C.hg' hs) C.hg2
  have hj : h + 1 ≤ N := C.B.hh
  have hup : ∀ x, prj N h x = bl (n := side M h) (prj N (h + 1) x) := fun x => EnG.prj_step C.B.hh x
  have hu : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have hcmp := fun x => cmpF C.B C.hd C.hCd C.hcm hs1 C.ht C.hn C.hc C.hc' C.hc1 C.hxc hF (prj N h x) C.hR x (by rw [MiP.dT_self]; exact Nat.zero_le _)
  have hE0 : ∀ x, s.NB x (fun ω => Complex.exp (-Complex.I * lam (bl (n := side M h) (prj N (h + 1) x))) * Complex.exp (-Complex.I * phs N h (foF p h t (F ω) (prj N h x)).α (prj N (h + 1) x))) (11 / 10) ∧
      s.NB x (fun ω => Complex.exp (Complex.I * lam (bl (n := side M h) (prj N (h + 1) x))) * Complex.exp (Complex.I * phs N h (foF p h t (F ω) (prj N h x)).α (prj N (h + 1) x))) (11 / 10) := fun x => by
    have a1 := phs_foF_NB C hs hF x
    have a2 := (a1.const_mul (-Complex.I)).exp
    have a3 := (a1.const_mul Complex.I).exp
    rw [norm_neg, Complex.norm_I, one_mul] at a2
    rw [Complex.norm_I, one_mul] at a3
    refine ⟨((a2.const_mul (Complex.exp (-Complex.I * lam (bl (n := side M h) (prj N (h + 1) x))))).mono ?_), (a3.const_mul (Complex.exp (Complex.I * lam (bl (n := side M h) (prj N (h + 1) x))))).mono ?_⟩
    · rw [CoP.nexp, one_mul]; exact C.hE
    · rw [CoP.nexp', one_mul]; exact C.hE
  have hnum : ρ * (1 / 5 : ℝ) ^ (N - h) + 11 / 10 * (σ * (1 / 5 : ℝ) ^ (N - (h + 1))) ≤ (100 * ρ + 11 / 10 * σ) * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
    rw [pw_step C.B.hh]; nlinarith [mul_nonneg hρ0 hu.le]
  have hz : 0 ≤ (100 * ρ + 11 / 10 * σ) * (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
  · unfold dZ
    by_cases hx : dT (prj N (h + 1) x) q ≤ r
    · simp only [if_pos hx, ← hup]
      refine (((hcmp x).1.add ((hE0 x).1.mul (l1 x hx).1)).mono hnum).congr fun ω => ?_
      rw [hup]
    · simp only [if_neg hx]; exact CoP.nb0 x hz
  · unfold dZ'
    by_cases hx : dT (prj N (h + 1) x) q ≤ r
    · simp only [if_pos hx, ← hup]
      refine (((hcmp x).2.1.add ((hE0 x).2.mul (l1 x hx).2.1)).mono hnum).congr fun ω => ?_
      rw [hup]
    · simp only [if_neg hx]; exact CoP.nb0 x hz
  · unfold dA
    by_cases hx : dT (prj N (h + 1) x) q ≤ r ∧ dT (prj N (h + 1) x + ev _ μ) q ≤ r
    · simp only [if_pos hx]
      have a1 : s.NB x (fun ω => dph p h t (F ω) (prj N (h + 1) x)) ρ := by unfold dph; simp only [← hup]; exact (hcmp x).2.2.2
      have a2 : s.NB x (fun ω => dph p h t (F ω) (prj N (h + 1) x + ev _ μ)) (2 * ρ) := by
        have e := MiP.prj_lft hj (prj N (h + 1) x + ev _ μ)
        have a3 := (hcmp (MiP.lft hj (prj N (h + 1) x + ev _ μ))).2.2.2
        rw [e, hup, e] at a3
        have a4 := nb_mv hj C.hg' hs (x := x) (m := 14) (by rw [e]; have := MiP.dT_ev1 (prj N (h + 1) x) μ; omega) a3
        exact a4.mono (mul_le_mul_of_nonneg_right (exp_le2 C.hg3) hρ0)
      have a5 : s.NB x (fun ω => extB (n := side M h) (fun b' => ((dT0 p h t (F ω) b' : ℝ) : ℂ)) (prj N (h + 1) x, μ)) (6 * (12 * ρ)) := by
        refine TaP.extB_NB (n := side M h) (by positivity) (fun ω b' => ((dT0 p h t (F ω) b' : ℝ) : ℂ)) (prj N (h + 1) x, μ) fun b' hb' => ?_
        have hb2 : dT (prj N (h + 1) x) b'.1.1 ≤ 9 := le_trans hb' (by norm_num)
        exact cmpAx C.B C.hd C.hCd C.hcm C.hCc C.hg' hs C.hg2 C.hg3 C.ht C.hn C.hc C.hc' C.hc1 C.hxc hF (bl (n := side M h) b'.1.1) C.hR b'.1 rfl x hb2
      refine ((((a2.sub a1).add a5).const_mul ((((1 / 5 : ℝ) ^ (N - (h + 1)) : ℝ)) : ℂ)).add ((l1 x hx.1).2.2 μ hx.2)).mono ?_
      rw [nr, abs_of_pos hu]
      nlinarith [mul_nonneg hρ0 hu.le, mul_nonneg hσ hu.le]
    · simp only [if_neg hx]; exact CoP.nb0 x hz

end
end AdS
end PaperLean

/-! # Part 9: the new configuration is represented by the displaced data (exact algebra, one value of the parameters) -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

/-- the constants of regularity. -/
structure C7 [LamR] (p : Par M g.N) (k : MinC) (cs Cd : ℝ) (t : ℕ) (c c₇ Ω : ℝ) : Prop where
  hΩ : 0 ≤ Ω
  hsΩ : 2 * (t : ℝ) * Ω ≤ c₇
  hτc : Cd * c ≤ c₇
  hc : c₇ ≤ k.c₂
  hcs : k.Cm * c₇ ≤ cs

/-- `F` represents `y` in the gauge `lam` near the site `y₀` (radius `t`), and the curvature is small there. -/
structure Nr [LamR] (P : RPar g) (h t : ℕ) (Ω : ℝ) (F : FF M g.N) (y : Yy (side M h)) (lam : Si (side M h) → ℝ) (y₀ : Si (side M h)) : Prop where
  z : ∀ x, dT x y₀ ≤ t → F.dat h P.p.x₀ x = (P.p.eps h : ℂ) * Complex.exp (-Complex.I * lam x) * y.1 x
  u : ∀ b : Bo (side M h), dT b.1 y₀ ≤ t → dT (b.1 + ev _ b.2) y₀ ≤ t → y.2 b = Circle.exp (lam b.1) * cx (ang h F) b * (Circle.exp (lam (b.1 + ev _ b.2)))⁻¹
  cu : ∀ q : Pl (side M h), pB t y₀ q → |cuR (ang h F) q| ≤ Ω

/-- the new configuration in the ball of radius `r` around `q`: labels `L` relative to the centre, a gauge function `gam` that removes the phases of the folded solutions up to `ν`. -/
structure Nw [LamR] (P : RPar g) (h t : ℕ) (c₇ : ℝ) (F : FF M g.N) (y : Yy (side M h)) (q : Si (side M (h + 1))) (r : ℕ) (L : Lb (side M h) → ℝ) (ν : Si (side M (h + 1)) → ℝ) (Yn : Yy (side M (h + 1))) (gam : Si (side M (h + 1)) → Circle) : Prop where
  z : ∀ x, dT x q ≤ r → Yn.1 x = (gam x : ℂ) * (P.p.zc h t c₇ y x + ((L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ)))
  u : ∀ b : Bo (side M (h + 1)), dT b.1 q ≤ r → dT (b.1 + ev _ b.2) q ≤ r → Yn.2 b = gam b.1 * fib (n := side M h) y.2 (lnk fun b' => P.p.tc h t c₇ y b' + P.p.ek h * L (Sum.inr b')) b * (gam (b.1 + ev _ b.2))⁻¹
  gm : ∀ x, dT x q ≤ r → gam x = Circle.exp (-((phs g.N h (foF P.p h t F (bl (n := side M h) x)).α x).re + ν x))
  L2 : ∀ (x : Si (side M (h + 1))) (b' : frB (side M h)), dT x q ≤ r → x = b'.1.1 ∨ dT x b'.1.1 ≤ 8 → |P.p.ek h * L (Sum.inr b')| ≤ 1 / 200

variable [LamR]
variable {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ}

theorem extB_cg {n : ℕ} [NeZero n] {y y' : frB n → ℂ} (b : Bo (5 * n)) (H : ∀ b' : frB n, dT b.1 b'.1.1 ≤ 8 → y b' = y' b') : extB y b = extB y' b := by
  have h1 := TaP.extB_NB (s := SysPt Unit) (q := ()) (P := 0) le_rfl (fun _ b' => y b' + -1 * y' b') b fun b' hb' => by
    refine CeP.nb_pt _ ?_
    rw [H b' hb']; simp
  have h2 := CeP.pt_norm h1
  rw [mul_zero, norm_le_zero_iff, TaP.extB_add, TaP.extB_smul] at h2
  linear_combination h2

theorem Rf.pt {p : Par M g.N} {F : FF M g.N} (h1 : p.CritF h F) (h2 : F.Real) (h3 : FBd g.N h (SysPt _) (fun _ => F) c) : Rf p h (SysPt _) (fun _ => F) c := ⟨fun _ => h1, fun _ => h2, h3⟩

theorem sysPt_h (i : ℕ) {g' : ℝ} (hg : 0 ≤ g') : SysH g.N i g' (SysPt (Si (side M g.N))) := MiP.sysPt_H hg

/-- the centre at a site near which `F` represents `y`. -/
theorem cen_nr (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (C' : C7 P.p k cs Cd t c c₇ Ω) {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {y₀ : Si (side M h)} (H : Nr P h t Ω F y lam y₀) :
    P.p.Rgl h t c₇ y y₀ ∧ (∀ x : Si (side M (h + 1)), bl (n := side M h) x = y₀ → P.p.zc h t c₇ y x = Complex.exp (Complex.I * lam y₀) * CeP.zf P.p h x (foF P.p h t F y₀)) ∧
      ∀ b : frB (side M h), bl (n := side M h) b.1.1 = y₀ → P.p.tc h t c₇ y b = CeP.tf h b (foF P.p h t F y₀) := by
  have h1 := C.hc; have h2 := C.hCd; have h3 := k.Cm_le; have h4 := C.hc'; have h5 := k.c₂_le; have h6 := C'.hτc
  have h7 : c ≤ Cd * c := le_mul_of_one_le_left h1.le h2
  have h8 : 0 ≤ c₇ := by nlinarith
  have h9 : c₇ ≤ k.Cm * c₇ := le_mul_of_one_le_left h8 h3
  exact cenRef P C.B C.ht C.hn (hF.re fun i => i.elim) H.z H.u (τ := Cd * c) (by positivity) (Rf_DB C.B C.hd (sysPt_h h C.B.hg.le) h1.le (by nlinarith) hF (fun i => i.elim) t y₀).2.2 C'.hΩ H.cu C'.hsΩ C'.hτc C'.hc C'.hcs (C.hxc.trans (h7.trans (h6.trans h9)))

theorem dT0_le (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) (b : frB (side M h)) : |dT0 P.p h t F b| ≤ 1 / 500 := by
  have hj : h + 1 ≤ g.N := C.B.hh
  have h1 := cmpAx C.B C.hd C.hCd C.hcm C.hCc C.hg' (sysPt_h (h + 1) C.hg') C.hg2 C.hg3 C.ht C.hn C.hc C.hc' C.hc1 C.hxc hF (bl (n := side M h) b.1.1) C.hR b.1 rfl (MiP.lft hj b.1.1) (by
    have e := MiP.prj_lft hj b.1.1
    exact (congrArg (fun z => dT z b.1.1) e).trans_le (by rw [MiP.dT_self]; exact Nat.zero_le _))
  have h2 := CeP.pt_norm h1
  rw [nr] at h2
  exact h2.trans (by linarith [C.hρ])

theorem axV_le (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) (b : Bo (side M (h + 1))) : |axV g.N h F b| ≤ 1 / 200 := by
  have h1 := CeP.axA_bd C.B.hh C.hc.le (α := F.α) (fun b => CeP.pt_norm (hF.bd.α_le b)) b
  exact h1.trans (by linarith [C.hc2])

theorem tri8 {x z q : Si (side M (h + 1))} {r : ℕ} (h1 : dT x z ≤ 8) (h2 : dT x q ≤ r) : dT z q ≤ r + 8 := by
  have := MiP.dT_tri z x q; rw [MiP.dT_comm z x] at this; omega

/-- **the new configuration in the new gauge**: `lam (bl x) - ν x` : the gauge function. -/
theorem newRef (hL : EffLin) (hC : EffCen) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (C' : C7 P.p k cs Cd t c c₇ Ω) {F : FF M g.N} (hF : Rf P.p h (SysPt _) (fun _ => F) c) {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {q : Si (side M (h + 1))} {r : ℕ}
    (H : ∀ x : Si (side M (h + 1)), dT x q ≤ r + 8 → Nr P h t Ω F y lam (bl (n := side M h) x)) {L : Lb (side M h) → ℝ} {ν : Si (side M (h + 1)) → ℝ} {Yn : Yy (side M (h + 1))} {gam : Si (side M (h + 1)) → Circle} (W : Nw P h t c₇ F y q r L ν Yn gam) :
    (∀ x, dT x q ≤ r → F.dat (h + 1) P.p.x₀ x + dZ P.p h t F lam q r L x = (P.p.ep h : ℂ) * Complex.exp (-Complex.I * ((lam (bl (n := side M h) x) - ν x : ℝ) : ℂ)) * Yn.1 x) ∧
    (∀ b : Bo (side M (h + 1)), dT b.1 q ≤ r → dT (b.1 + ev _ b.2) q ≤ r → Complex.exp (Complex.I * (5 ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b + dA P.p h t F q r L b))) =
      Complex.exp (-Complex.I * ((lam (bl (n := side M h) b.1) - ν b.1 : ℝ) : ℂ)) * (Yn.2 b : ℂ) * Complex.exp (Complex.I * ((lam (bl (n := side M h) (b.1 + ev _ b.2)) - ν (b.1 + ev _ b.2) : ℝ) : ℂ))) ∧
    DReal (dZ P.p h t F lam q r L) (dZ' P.p h t F lam q r L) (dA P.p h t F q r L) := by
  have hFr : F.Real := hF.re fun i => i.elim
  have hdb := fun y₀ => (Rf_DB C.B C.hd (sysPt_h h C.B.hg.le) C.hc.le (by have := k.c₂_le; have := C.hc'; have := C.hCd; have := C.hc; nlinarith) hF (fun i => i.elim) t y₀).2.2
  have hGr : ∀ y₀, (foF P.p h t F y₀).Real := fun y₀ => (foF_spec C.B C.ht C.hn (τ := Cd * c) (by have := C.hCd; have := C.hc; positivity) (by have := C.hc'; have := C.hCd; have := C.hc; nlinarith) (hdb y₀)).2.2.2
  have hph : ∀ y₀ (x : Si (side M (h + 1))), ((phs g.N h (foF P.p h t F y₀).α x).re : ℂ) = phs g.N h (foF P.p h t F y₀).α x := fun y₀ x => phs_real C.B.hh (hGr y₀) x
  have hpF : ∀ (x : Si (side M (h + 1))), ((phs g.N h F.α x).re : ℂ) = phs g.N h F.α x := fun x => phs_real C.B.hh hFr x
  have hep : (P.p.ep h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by have := C.B.e_pos; unfold Par.ep; positivity)
  refine ⟨fun x hx => ?_, fun b hb hb' => ?_, ⟨fun x => ?_, fun b => ?_⟩⟩
  · obtain ⟨-, a1, -⟩ := cen_nr C C' hF (H x (by omega))
    rw [W.z x hx, W.gm x hx, a1 x rfl]
    unfold dZ CeP.zf dsZ
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, phs g.N h (foF P.p h t F (bl (n := side M h) x)).α x = φ := ⟨_, (hph _ _).symm⟩
    rw [if_pos hx, ee1, hφ, Complex.ofReal_re]
    generalize (foF P.p h t F (bl (n := side M h) x)).dat (h + 1) P.p.x₀ x = D
    generalize lam (bl (n := side M h) x) = l
    have e1 : Complex.exp (-Complex.I * ((l - ν x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-(φ + ν x) : ℝ) : ℂ)) = Complex.exp (-Complex.I * l) * Complex.exp (-Complex.I * φ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 := ElP.e3 (l : ℂ)
    have e3 := ElP.e3 (φ : ℂ)
    have e4 : (P.p.ep h : ℂ) * (((P.p.ep h)⁻¹ : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_inv, mul_inv_cancel₀ hep]
    generalize (((P.p.ep h)⁻¹ : ℝ) : ℂ) = epi at *
    generalize (L (Sum.inl (x, 0)) : ℂ) + Complex.I * (L (Sum.inl (x, 1)) : ℂ) = ell
    generalize Complex.exp (-Complex.I * ((l - ν x : ℝ) : ℂ)) = A1 at *
    generalize Complex.exp (Complex.I * ((-(φ + ν x) : ℝ) : ℂ)) = A2 at *
    generalize Complex.exp (-Complex.I * l) = E1 at *
    generalize Complex.exp (Complex.I * l) = E1' at *
    generalize Complex.exp (-Complex.I * φ) = E2 at *
    generalize Complex.exp (Complex.I * φ) = E2' at *
    linear_combination (-(P.p.ep h : ℂ) * (E1' * (epi * E2' * D) + ell)) * e1 - D * (E1 * E1') * (E2 * E2') * e4 - D * (E2 * E2') * e2 - D * e3
  · have hdd := MiP.dT_ev1 b.1 b.2
    have hnear : ∀ b' : frB (side M h), dT b.1 b'.1.1 ≤ 8 → P.p.tc h t c₇ y b' = CeP.tf h b' (foF P.p h t F (bl (n := side M h) b'.1.1)) := fun b' hb'' =>
      (cen_nr C C' hF (H b'.1.1 (tri8 hb'' hb))).2.2 b' rfl
    have hblk : ∀ b' : frB (side M h), (bl (n := side M h) b'.1.1 = bl (n := side M h) b.1 ∨ bl (n := side M h) b'.1.1 = bl (n := side M h) (b.1 + ev _ b.2)) → dT b.1 b'.1.1 ≤ 8 := by
      rintro b' (e | e)
      · have := dT_blk (z := b.1) (z' := b'.1.1) e.symm; omega
      · have h1 := dT_blk (z := b.1 + ev _ b.2) (z' := b'.1.1) e.symm
        have h2 := MiP.dT_tri b.1 (b.1 + ev _ b.2) b'.1.1; omega
    have hsm : ∀ b' : frB (side M h), dT b.1 b'.1.1 ≤ 8 → P.p.tc h t c₇ y b' + P.p.ek h * L (Sum.inr b') - CeP.tf h b' F = dT0 P.p h t F b' + P.p.ek h * L (Sum.inr b') := fun b' hb'' => by
      rw [hnear b' hb'']; unfold dT0; ring
    have k1 := lnk_ref hL hC C.B.hh hFr (axV_le C hF) y.2 lam (fun b' => P.p.tc h t c₇ y b' + P.p.ek h * L (Sum.inr b')) b (fun _ => (H b.1 (by omega)).u (bl (n := side M h) b.1, b.2) (by rw [MiP.dT_self]; exact Nat.zero_le _) (by
        show dT (bl (n := side M h) b.1 + ev _ b.2) (bl (n := side M h) b.1) ≤ t
        rw [MiP.dT_comm]; exact (MiP.dT_ev1 _ _).trans C.ht)) (fun hb4 b' hb'' => by
        have h8 := hblk b' (hb''.imp id fun e => e.trans (bls_face b hb4).symm)
        rw [hsm b' h8]
        refine (abs_add_le _ _).trans ?_
        have h1 := dT0_le C hF b'
        have h2 := W.L2 b.1 b' hb (Or.inr h8)
        linarith)
    have k2 : extB (n := side M h) (fun b' => ((P.p.tc h t c₇ y b' + P.p.ek h * L (Sum.inr b') - CeP.tf h b' F : ℝ) : ℂ)) b =
        extB (n := side M h) (fun b' => ((dT0 P.p h t F b' : ℝ) : ℂ)) b + P.p.ek h * extB (n := side M h) (fun b' => ((L (Sum.inr b') : ℝ) : ℂ)) b := by
      have a1 := TaP.extB_smul (n := side M h) (P.p.ek h : ℂ) (fun b' => ((L (Sum.inr b') : ℝ) : ℂ)) b
      have a2 := TaP.extB_add (n := side M h) (fun b' => ((dT0 P.p h t F b' : ℝ) : ℂ)) (fun b' => (P.p.ek h : ℂ) * ((L (Sum.inr b') : ℝ) : ℂ)) b
      refine Eq.trans ?_ (a2.trans (congrArg _ a1))
      exact extB_cg (n := side M h) b fun b' hb'' => by rw [hsm b' hb'']; push_cast; rfl
    obtain ⟨X1, hX1⟩ : ∃ X1 : ℝ, extB (n := side M h) (fun b' => ((dT0 P.p h t F b' : ℝ) : ℂ)) b = X1 :=
      ⟨_, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (VaP.extB_im (n := side M h) _ (fun _ => Complex.ofReal_im _) b))).symm⟩
    obtain ⟨X2, hX2⟩ : ∃ X2 : ℝ, extB (n := side M h) (fun b' => ((L (Sum.inr b') : ℝ) : ℂ)) b = X2 :=
      ⟨_, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (VaP.extB_im (n := side M h) _ (fun _ => Complex.ofReal_im _) b))).symm⟩
    rw [k2, hX1, hX2, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re] at k1
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, phs g.N h (foF P.p h t F (bl (n := side M h) b.1)).α b.1 = φ := ⟨_, (hph _ _).symm⟩
    obtain ⟨x', hx'⟩ : ∃ x' : Si (side M (h + 1)), x' = b.1 + ev (side M (h + 1)) b.2 := ⟨_, rfl⟩
    obtain ⟨φ', hφ'⟩ : ∃ φ : ℝ, phs g.N h (foF P.p h t F (bl (n := side M h) x')).α x' = φ := ⟨_, (hph _ _).symm⟩
    obtain ⟨ψ, hψ⟩ : ∃ φ : ℝ, phs g.N h F.α b.1 = φ := ⟨_, (hpF _).symm⟩
    obtain ⟨ψ', hψ'⟩ : ∃ φ : ℝ, phs g.N h F.α x' = φ := ⟨_, (hpF _).symm⟩
    have k3 := axA_gr C.B.hh hFr b
    rw [← hx', hψ, hψ'] at k3
    have k4 : (5 : ℂ) ^ (g.N - (h + 1)) * (((1 / 5 : ℝ) ^ (g.N - (h + 1)) : ℝ) : ℂ) = 1 := by push_cast; rw [mul_comm]; exact p5c _
    have k5 : (((1 / 5 : ℝ) ^ (g.N - (h + 1)) : ℝ) : ℂ) * (P.p.ek h : ℂ) = P.p.ep h := by rw [← Complex.ofReal_mul, ep_ek]
    have hL1 : (5 : ℂ) ^ (g.N - (h + 1)) * (Qb g.N (h + 1) F.α b + dA P.p h t F q r L b) = ((axV g.N h F b + (X1 + P.p.ek h * X2) - φ + φ' : ℝ) : ℂ) := by
      unfold dA dph dsB
      rw [if_pos ⟨hb, hb'⟩, ← hx', hφ, hφ', hψ, hψ', hX1, hX2, ← k5]
      push_cast at k4 k5 ⊢
      linear_combination k3 * (-1 : ℂ) + ((φ' - ψ' - (φ - ψ) + X1 : ℂ) + P.p.ek h * X2) * k4
    rw [hL1, W.u b hb hb', k1, W.gm b.1 hb, W.gm _ hb', ← hx', hφ, hφ', Complex.ofReal_re, Complex.ofReal_re]
    generalize lam (bl (n := side M h) b.1) = l
    generalize lam (bl (n := side M h) x') = l'
    simp only [Circle.coe_mul, Circle.coe_inv, ee1, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  · unfold dZ dZ'
    split_ifs with hx
    · have e1 : ∀ r : ℝ, (starRingEnd ℂ) (Complex.exp (-Complex.I * r)) = Complex.exp (Complex.I * r) := fun r => by
        rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      rw [map_add, map_sub, map_mul, map_mul, ← dat_real (hGr _), ← dat_real hFr, e1, ← hph, e1]
      congr 2
      unfold dsZ dsZ'
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
    · simp
  · unfold dA
    split_ifs with hx
    · have e1 : ∀ x, (dph P.p h t F x).im = 0 := fun x => by unfold dph; rw [← hph, ← hpF, ← Complex.ofReal_sub]; exact Complex.ofReal_im _
      have e2 := VaP.extB_im (n := side M h) (fun b' => ((dT0 P.p h t F b' : ℝ) : ℂ)) (fun _ => Complex.ofReal_im _) b
      have e3 := VaP.extB_im (n := side M h) (fun b' => ((L (Sum.inr b') : ℝ) : ℂ)) (fun _ => Complex.ofReal_im _) b
      unfold dsB
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.add_im, Complex.sub_im, e1, e1, e2, e3]; simp
    · rfl

end
end AdS
end PaperLean

/-! # Part 10: the reference of the next height, in a ball that meets a live site -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}
variable [LamR]
variable {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ}

/-- a reference at the height `h+1`. -/
theorem fbd_next {N : ℕ} {s : Sys (Si (side M N))} (hh : h < N) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (H : FBd N h s F c) : FBd N (h + 1) s F (c / 5) := by
  have e1 := pw_step hh
  have e2 : (1 / 25 : ℝ) ^ (N - h) = 1 / 25 * (1 / 25 : ℝ) ^ (N - (h + 1)) := by rw [show N - h = (N - (h + 1)) + 1 by omega, pow_succ]; ring
  have p2 : (0 : ℝ) ≤ (1 / 25 : ℝ) ^ (N - (h + 1)) := by positivity
  have a1 : c * (1 / 5 : ℝ) ^ (N - h) ≤ c / 5 * (1 / 5 : ℝ) ^ (N - (h + 1)) := by rw [e1]; exact le_of_eq (by ring)
  have a2 : c * (1 / 25 : ℝ) ^ (N - h) ≤ c / 5 * (1 / 25 : ℝ) ^ (N - (h + 1)) := by rw [e2]; nlinarith [mul_nonneg hc p2]
  exact ⟨fun x => (H.ψ_le x).mono a1, fun x => (H.ψ'_le x).mono a1, fun b => (H.dψ_le b).mono a2, fun b => (H.dψ'_le b).mono a2, fun b => (H.α_le b).mono a1, fun b ν => (H.dα_le b ν).mono a2⟩

/-- the labels have the size `σ` in the ball. -/
def LBd (p : Par M g.N) (h : ℕ) (s : Sys (Si (side M g.N))) (L : s.Om → Lb (side M h) → ℝ) (q : Si (side M (h + 1))) (r : ℕ) (σ : ℝ) : Prop :=
  ∀ x, dT (prj g.N (h + 1) x) q ≤ r → s.NB x (fun ω => dsZ (n := side M h) (p.ep h) (fun u => (L ω u : ℂ)) (prj g.N (h + 1) x)) (σ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) ∧
      s.NB x (fun ω => dsZ' (n := side M h) (p.ep h) (fun u => (L ω u : ℂ)) (prj g.N (h + 1) x)) (σ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) ∧
      ∀ μ, dT (prj g.N (h + 1) x + ev _ μ) q ≤ r → s.NB x (fun ω => dsB (n := side M h) (p.ep h) (fun u => (L ω u : ℂ)) (prj g.N (h + 1) x, μ)) (σ * (1 / 5 : ℝ) ^ (g.N - (h + 1)))

/-- the size of the displacement. -/
def tauD (k : MinC) (gM Cd Cc c : ℝ) (Rc : ℕ) (σ : ℝ) : ℝ := 100 * rhoC k gM Cd Cc c Rc + 11 / 10 * σ

theorem coreStep (hL : EffLin) (hC : EffCen) (F3 : MinF3 P.p.δ P.p.Mc gM k) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (C' : C7 P.p k cs Cd t c c₇ Ω) {s : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' s) {F : s.Om → FF M g.N} (hF : Rf P.p h s F c)
    {y : s.Om → Yy (side M h)} {lam : Si (side M h) → ℝ} {q : Si (side M (h + 1))} {r : ℕ} (H : ∀ ω, ∀ x : Si (side M (h + 1)), dT x q ≤ r + 8 → Nr P h t Ω (F ω) (y ω) lam (bl (n := side M h) x))
    {L : s.Om → Lb (side M h) → ℝ} {ν : Si (side M (h + 1)) → ℝ} {Yn : s.Om → Yy (side M (h + 1))} {gam : s.Om → Si (side M (h + 1)) → Circle} (W : ∀ ω, Nw P h t c₇ (F ω) (y ω) q r (L ω) ν (Yn ω) (gam ω))
    {σ : ℝ} (hσ : 0 ≤ σ) (l1 : LBd P.p h s L q r σ) (hτ : tauD k gM Cd Cc c Rc σ ≤ k.c₁) :
    ∃ F₁ : s.Om → FF M g.N, FBd g.N (h + 1) s F₁ (c / 5 + k.Cm * tauD k gM Cd Cc c Rc σ) ∧ (∀ ω, P.IsRef (h + 1) (F₁ ω) (Yn ω) (fun x => lam (bl (n := side M h) x) - ν x) q r) ∧
      ∀ ω, ∀ σn : ℝ, 0 ≤ σn → tauD k gM Cd Cc c Rc σn ≤ k.c₁ → LBd P.p h (SysPt _) (fun _ => L ω) q r σn → FCl g.N (h + 1) (SysPt _) (fun _ => F₁ ω) (fun _ => F ω) (k.Cm * tauD k gM Cd Cc c Rc σn) := by
  have hj : h + 1 ≤ g.N := C.B.hh
  have hx1 : P.p.x₀ * 5 ^ (g.N - (h + 1)) ≤ k.c₂ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ C.B.hx) C.B.hx'
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hcc : c ≤ k.c₀ := by have := k.c₂_le; have := C.hc'; have := C.hCd; have := C.hc; nlinarith
  have hc0 := C.hc.le
  have hρ0 := rho_nn C
  have hg1 : g' ≤ gM := by have := C.hg2; have := C.hg'; have := C.B.hg; linarith
  have hcr : ∀ ω, Crit P.p.K (h + 1) P.p.x₀ (F ω) ((F ω).dat (h + 1) P.p.x₀) ((F ω).dat' (h + 1) P.p.x₀) (Qb g.N (h + 1) (F ω).α) := fun ω =>
    (datEq _ _ M g.N h C.B.hh.le P.p.K P.p.x₀ (F ω) _ _ _ (hF.cr ω)).2.2 (h + 1) (by omega) hj
  have hpt : ∀ ω, Rf P.p h (SysPt _) (fun _ => F ω) c := fun ω => Rf.pt (hF.cr ω) (hF.re ω) (TaP.fbd_pt hF.bd ω)
  have hnew := fun ω => newRef hL hC C C' (hpt ω) (H ω) (W ω)
  have hτ0 : ∀ σ, 0 ≤ σ → 0 ≤ tauD k gM Cd Cc c Rc σ := fun σ hσ => by unfold tauD; linarith
  have hb0 : ∀ {s' : Sys (Si (side M g.N))} {F' : s'.Om → FF M g.N}, FBd g.N h s' F' c → FBd g.N (h + 1) s' F' (k.c₀ / 5) := fun H => MiP.FBd.mono' (fbd_next C.B.hh hc0 H) (by linarith)
  obtain ⟨-, a1⟩ := F3 M g.N (h + 1) C.B.div hj P.p.K P.p.x₀ C.B.hx hx1 s (CoP.sys_mono hs hg1) F _ _ _ hcr (hb0 hF.bd)
  obtain ⟨F₁, f1, f2, f3, f4⟩ := a1 _ _ _ _ (hτ0 σ hσ) hτ (dsp_DBd C hs hF lam q r L hσ l1)
  have hd := fun ω => crit_dat hj (f1 ω)
  refine ⟨F₁, MiP.FBd.addCl (fbd_next C.B.hh hc0 hF.bd) f2, fun ω => ⟨?_, f4 ω (hF.re ω) (hnew ω).2.2, fun x hx => ?_, fun b hb hb' => ?_⟩, fun ω σn hσn hτn ln => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hd ω
    rw [crF, e1, e2, e3]; exact f1 ω
  · rw [(hd ω).1]; exact (hnew ω).1 x hx
  · rw [(hd ω).2.2]; exact (hnew ω).2.1 b hb hb'
  · obtain ⟨-, b1⟩ := F3 M g.N (h + 1) C.B.div hj P.p.K P.p.x₀ C.B.hx hx1 (SysPt _) (sysPt_h _ C.B.hg.le) (fun _ => F ω) _ _ _ (fun _ => hcr ω) (hb0 (TaP.fbd_pt hF.bd ω))
    obtain ⟨F₂, g1, g2, g3, -⟩ := b1 _ _ _ _ (hτ0 σn hσn) hτn (dsp_DBd C (sysPt_h _ C.hg') (hpt ω) lam q r (fun _ => L ω) hσn ln)
    let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
    have hc1 := k.small.2
    have hc3 := k.c₀_pos
    have hball : ∀ σ, tauD k gM Cd Cc c Rc σ ≤ k.c₁ → k.c₀ / 5 + k.Cm * tauD k gM Cd Cc c Rc σ ≤ k.c₀ := fun σ hσ => by
      have := mul_le_mul_of_nonneg_left hσ (zero_le_one.trans k.Cm_le); linarith
    have e : F₁ ω = F₂ ω₀ := (C.B.F1 M g.N (h + 1) C.B.div hj P.p.K P.p.x₀ C.B.hx hx1).2 _ _ _ _ _ (f1 ω) (g1 ω₀) (MiP.FBd.mono' (TaP.fbd_pt f3 ω) (hball σ hτ)) (MiP.FBd.mono' (TaP.fbd_pt g3 ω₀) (hball σn hτn))
    rw [e]
    exact ⟨fun x => CeP.nb_pt _ ((g2.ψ_le x).norm_le ω₀), fun x => CeP.nb_pt _ ((g2.ψ'_le x).norm_le ω₀), fun x => CeP.nb_pt _ ((g2.dψ_le x).norm_le ω₀), fun x => CeP.nb_pt _ ((g2.dψ'_le x).norm_le ω₀),
      fun x => CeP.nb_pt _ ((g2.α_le x).norm_le ω₀), fun x ν => CeP.nb_pt _ ((g2.dα_le x ν).norm_le ω₀)⟩

end
end AdS
end PaperLean

/-! # Part 11: the reference in a ball of the held set (numbers) -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

section
variable {n : ℕ} [NeZero n]

/-- transport along a run. -/
theorem run_tr (v : Bo n → Circle) (Z : Si n → ℂ) (x : Si n) (μ : Fin 3) {τ : ℝ} {R : ℕ}
    (h : ∀ u : ℤ, u.natAbs ≤ R → (u + 1).natAbs ≤ R → ‖(v (x + u • ev n μ, μ) : ℂ) * Z (x + u • ev n μ + ev n μ) - Z (x + u • ev n μ)‖ ≤ τ) (t : ℤ) (ht : t.natAbs ≤ R) :
    ‖(runZ v x μ t : ℂ) * Z (x + t • ev n μ) - Z x‖ ≤ t.natAbs * τ := by
  have key : ∀ m : ℕ, m ≤ R → ‖(runZ v x μ (m : ℤ) : ℂ) * Z (x + (m : ℤ) • ev n μ) - Z x‖ ≤ m * τ ∧ ‖(runZ v x μ (-(m : ℤ)) : ℂ) * Z (x + (-(m : ℤ)) • ev n μ) - Z x‖ ≤ m * τ := by
    intro m
    induction m with
    | zero => intro _; simp [CeP.runZ_zero]
    | succ m ih =>
      intro hm
      obtain ⟨i1, i2⟩ := ih (by omega)
      constructor
      · have h1 := h (m : ℤ) (by omega) (by omega)
        have e1 : x + ((m + 1 : ℕ) : ℤ) • ev n μ = x + (m : ℤ) • ev n μ + ev n μ := by push_cast; rw [add_smul, one_smul, add_assoc]
        have e2 : (runZ v x μ ((m + 1 : ℕ) : ℤ) : ℂ) = runZ v x μ (m : ℤ) * v (x + (m : ℤ) • ev n μ, μ) := by push_cast; rw [CeP.runZ_succ, Circle.coe_mul]
        rw [e1, e2]
        have e3 : (runZ v x μ (m : ℤ) : ℂ) * v (x + (m : ℤ) • ev n μ, μ) * Z (x + (m : ℤ) • ev n μ + ev n μ) - Z x =
          (runZ v x μ (m : ℤ) : ℂ) * ((v (x + (m : ℤ) • ev n μ, μ) : ℂ) * Z (x + (m : ℤ) • ev n μ + ev n μ) - Z (x + (m : ℤ) • ev n μ)) + ((runZ v x μ (m : ℤ) : ℂ) * Z (x + (m : ℤ) • ev n μ) - Z x) := by ring
        rw [e3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Circle.norm_coe, one_mul]; push_cast; linarith
      · have h1 := h (-((m : ℤ) + 1)) (by omega) (by omega)
        have e1 : x + (-(m : ℤ)) • ev n μ = x + (-((m : ℤ) + 1)) • ev n μ + ev n μ := by rw [add_assoc]; congr 1; rw [show -(m : ℤ) = -((m : ℤ) + 1) + 1 by ring, add_smul, one_smul]
        have e2 : (runZ v x μ (-(m : ℤ)) : ℂ) = runZ v x μ (-((m : ℤ) + 1)) * v (x + (-((m : ℤ) + 1)) • ev n μ, μ) := by
          rw [show -(m : ℤ) = -((m : ℤ) + 1) + 1 by ring, CeP.runZ_succ, Circle.coe_mul]
        rw [e1, e2] at i2
        rw [show (-((m + 1 : ℕ) : ℤ)) = -((m : ℤ) + 1) by push_cast; ring]
        have e3 : (runZ v x μ (-((m : ℤ) + 1)) : ℂ) * Z (x + (-((m : ℤ) + 1)) • ev n μ) - Z x =
          -((runZ v x μ (-((m : ℤ) + 1)) : ℂ) * ((v (x + (-((m : ℤ) + 1)) • ev n μ, μ) : ℂ) * Z (x + (-((m : ℤ) + 1)) • ev n μ + ev n μ) - Z (x + (-((m : ℤ) + 1)) • ev n μ))) +
            ((runZ v x μ (-((m : ℤ) + 1)) : ℂ) * v (x + (-((m : ℤ) + 1)) • ev n μ, μ) * Z (x + (-((m : ℤ) + 1)) • ev n μ + ev n μ) - Z x) := by ring
        rw [e3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_mul, Circle.norm_coe, one_mul]; push_cast; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg t
  · rw [Int.natAbs_natCast] at ht ⊢; exact (key m ht).1
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at ht ⊢; exact (key m ht).2

/-- transport along the radial path. -/
theorem rad_tr {R : ℕ} (hn : 4 * R + 4 ≤ n) (v : Bo n → Circle) (Z : Si n → ℂ) (q : Si n) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ b : Bo n, dT b.1 q ≤ R → dT (b.1 + ev n b.2) q ≤ R → ‖(v b : ℂ) * Z (b.1 + ev n b.2) - Z b.1‖ ≤ τ) (x : Si n) (hx : dT x q ≤ R) : ‖(radG v q x : ℂ) * Z x - Z q‖ ≤ 3 * R * τ := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := CeP.ex_pZ q x hx
  rw [CeP.radG_pZ hn v q ha hb hc, Circle.coe_mul, Circle.coe_mul]
  have z0 : (0 : ℤ).natAbs ≤ R := by simp
  have p1 : ∀ u : ℤ, q + u • ev n 2 = CeP.pZ q 0 0 u := fun u => by simp [CeP.pZ]
  have p2 : ∀ u : ℤ, q + c • ev n 2 + u • ev n 1 = CeP.pZ q 0 u c := fun u => by simp [CeP.pZ]
  have p3 : ∀ u : ℤ, q + c • ev n 2 + b • ev n 1 + u • ev n 0 = CeP.pZ q u b c := fun u => by simp [CeP.pZ]
  have h1 := run_tr v Z q 2 (τ := τ) (R := R) (fun u h1 h2 => by
    rw [p1]; exact h (CeP.pZ q 0 0 u, 2) (CeP.dT_pZ q z0 z0 h1) (by show dT (CeP.pZ q 0 0 u + ev n 2) q ≤ R; rw [CeP.pZ_e2]; exact CeP.dT_pZ q z0 z0 h2)) c hc
  have h2 := run_tr v Z (q + c • ev n 2) 1 (τ := τ) (R := R) (fun u h1 h2 => by
    rw [p2]; exact h (CeP.pZ q 0 u c, 1) (CeP.dT_pZ q z0 h1 hc) (by show dT (CeP.pZ q 0 u c + ev n 1) q ≤ R; rw [CeP.pZ_e1]; exact CeP.dT_pZ q z0 h2 hc)) b hb
  have h3 := run_tr v Z (q + c • ev n 2 + b • ev n 1) 0 (τ := τ) (R := R) (fun u h1 h2 => by
    rw [p3]; exact h (CeP.pZ q u b c, 0) (CeP.dT_pZ q h1 hb hc) (by show dT (CeP.pZ q u b c + ev n 0) q ≤ R; rw [CeP.pZ_e0]; exact CeP.dT_pZ q h2 hb hc)) a ha
  rw [p3] at h3
  set r₂ : ℂ := (runZ v q 2 c : ℂ)
  set r₁ : ℂ := (runZ v (q + c • ev n 2) 1 b : ℂ)
  set r₀ : ℂ := (runZ v (q + c • ev n 2 + b • ev n 1) 0 a : ℂ)
  have n2 : ‖r₂‖ = 1 := Circle.norm_coe _
  have n1 : ‖r₁‖ = 1 := Circle.norm_coe _
  have le : ∀ u : ℤ, u.natAbs ≤ R → (u.natAbs : ℝ) * τ ≤ R * τ := fun u hu => mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hτ
  have e : r₂ * r₁ * r₀ * Z (CeP.pZ q a b c) - Z q = r₂ * (r₁ * (r₀ * Z (CeP.pZ q a b c) - Z (q + c • ev n 2 + b • ev n 1))) + r₂ * (r₁ * Z (q + c • ev n 2 + b • ev n 1) - Z (q + c • ev n 2)) + (r₂ * Z (q + c • ev n 2) - Z q) := by ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, n1, n2, one_mul, one_mul, one_mul]
  have := le a ha; have := le b hb; have := le c hc
  linarith

end

variable {M N i : ℕ} [NeZero M]

theorem mea_flat (hi : i ≤ N) (c : ℂ) (y : Si (side M i)) : mea N i (0 : Bf M N) (fun _ => c) y = c := by
  unfold mea
  have e : ∀ x : Si (side M N), Complex.exp (Complex.I * th N i (0 : Bf M N) x) * c = c := fun x => by rw [VaP.th_zero hi, mul_zero, Complex.exp_zero, one_mul]
  simp only [e, Finset.sum_const, nsmul_eq_mul]
  rw [show (univ.filter fun x : Si (side M N) => prj N i x = y).card = 125 ^ (N - i) from MiP.card_fib hi y, ← mul_assoc]
  push_cast
  rw [← mul_pow]; norm_num

/-- **constant data have a constant solution without angles.** -/
theorem const_sol [LamR] {δ Mc : ℝ} (K : GKer M N δ Mc) (hi : i ≤ N) {x₀ : ℝ} (hx : 0 ≤ x₀) (hx1 : lamHi * (x₀ * 5 ^ (N - i)) ≤ 1) (z : ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2 ∧ Crit K i x₀ ⟨fun _ => r * z, fun _ => r * (starRingEnd ℂ) z, 0⟩ (fun _ => z) (fun _ => (starRingEnd ℂ) z) 0 := by
  have cJ : ∀ r : ℝ, curJ i (⟨fun _ => r * z, fun _ => r * (starRingEnd ℂ) z, 0⟩ : FF M N) (fun _ => z) (fun _ => (starRingEnd ℂ) z) = 0 := by
    intro r; funext e
    unfold curJ
    simp only [neg_zero, mea_flat hi, VaP.th_zero hi, mul_zero, Complex.exp_zero, mul_one, Pi.zero_apply]
    rw [Finset.sum_eq_zero fun x _ => by ring]; ring
  have hl : ∀ r : ℝ, ∀ b, (0 : Bf M N) b = K.HH i (0 : Bf M i) b - K.DD i (curJ i (⟨fun _ => r * z, fun _ => r * (starRingEnd ℂ) z, 0⟩ : FF M N) (fun _ => z) (fun _ => (starRingEnd ℂ) z)) b := by
    intro r b; rw [cJ]; simp [GKer.HH, GKer.DD]
  have hQ : Qb N i (0 : Bf M N) = 0 := by rw [← AlP.QbL_apply hi, map_zero]
  rcases Nat.lt_or_ge i N with h | h
  · set c : ℝ := pin (N - i) * (1 / 25 : ℝ) ^ (N - i) with hc
    have hc1 : 8 * lamR * x₀ ^ 2 ≤ c := by
      have h1 := (MiP.pin_bd (κ := N - i) (by omega)).1
      have h2 : (1 / 25 : ℝ) ^ (N - i) * (5 ^ (N - i)) ^ 2 = 1 := by rw [← pow_mul, mul_comm (N - i) 2, pow_mul, ← mul_pow]; norm_num
      have h3 : 8 * lamR * (x₀ * 5 ^ (N - i)) ^ 2 ≤ 1 := by
        have a1 : 8 * lamR ≤ lamHi ^ 2 := le_lamHi.trans (by nlinarith [one_le_lamHi])
        have a2 : (lamHi * (x₀ * 5 ^ (N - i))) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hx1
        rw [mul_pow] at a2
        exact (mul_le_mul_of_nonneg_right a1 (sq_nonneg _)).trans a2
      have h4 : (0 : ℝ) < (1 / 25 : ℝ) ^ (N - i) := by positivity
      calc 8 * lamR * x₀ ^ 2 = (1 / 25 : ℝ) ^ (N - i) * (8 * lamR * (x₀ * 5 ^ (N - i)) ^ 2) := by linear_combination (-(8 * lamR * x₀ ^ 2)) * h2
        _ ≤ (1 / 25 : ℝ) ^ (N - i) * 1 := mul_le_mul_of_nonneg_left h3 h4.le
        _ ≤ c := by rw [hc, mul_one]; exact le_mul_of_one_le_left h4.le h1
    have hc0 : 0 ≤ c := le_trans (by positivity) hc1
    obtain ⟨r, ⟨hr0, hr2⟩, hr⟩ : ∃ r ∈ Set.Icc (0 : ℝ) 2, c * (r - 1) + 4 * lamR * (r ^ 2 * ‖z‖ ^ 2 - x₀ ^ 2) * r = 0 := by
      have := intermediate_value_Icc (f := fun r : ℝ => c * (r - 1) + 4 * lamR * (r ^ 2 * ‖z‖ ^ 2 - x₀ ^ 2) * r) (by norm_num : (0 : ℝ) ≤ 2) (by fun_prop)
      exact this ⟨by norm_num; linarith, by have := mul_nonneg lamR_pos.le (sq_nonneg ‖z‖); norm_num; linarith⟩
    have hzz : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrC : (c : ℂ) * (r - 1) + 4 * lamR * (r ^ 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) - (x₀ : ℂ) ^ 2) * r = 0 := by
      have h5 := congrArg (fun t : ℝ => (t : ℂ)) hr
      push_cast at h5 ⊢; linear_combination h5
    refine ⟨r, hr0, hr2, ⟨hQ, fun e => absurd e h.ne, fun _ x => ⟨?_, ?_⟩, hl r⟩⟩
    · unfold eqS lapA
      simp only [mea_flat hi, VaP.th_zero hi, mul_zero, Complex.exp_zero, one_mul, Pi.zero_apply, ← hc]
      rw [Finset.sum_eq_zero fun μ _ => by ring]
      linear_combination z * hrC + 4 * (lamR : ℂ) * r ^ 3 * z * hzz
    · unfold eqS lapA
      simp only [neg_zero, mea_flat hi, VaP.th_zero hi, mul_zero, Complex.exp_zero, one_mul, Pi.zero_apply, ← hc]
      rw [Finset.sum_eq_zero fun μ _ => by ring]
      linear_combination (starRingEnd ℂ) z * hrC + 4 * (lamR : ℂ) * r ^ 3 * (starRingEnd ℂ) z * hzz
  · have e : i = N := le_antisymm hi h
    refine ⟨1, zero_le_one, one_le_two, ⟨hQ, fun _ x => ⟨?_, ?_⟩, fun h' => absurd h' (by omega), hl 1⟩⟩ <;> simp

end
end AdS
end PaperLean

/-! # Part 12: the reference in a ball of the held set -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {i : ℕ}

theorem eps_eh (p : Par M g.N) (i : ℕ) : (1 / 5 : ℝ) ^ (g.N - i) * p.eh i = p.eps i := by
  unfold Par.eh Par.eps
  have h1 : (1 / 5 : ℝ) = (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : (Real.sqrt 5)⁻¹ ^ (g.N - i) * Real.sqrt 5 ^ (g.N - i) = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  rw [h1, mul_pow]
  linear_combination p.e₀ * (Real.sqrt 5)⁻¹ ^ (g.N - i) * h2

/-- **the reference in a ball where all conditions hold**, with the bound of the scalar field `a`, of the covariant differences and of the curvatures `t`. -/
theorem ballRef [LamR] {k : MinC} {gM : ℝ} (hδ : 0 < P.p.δ) (hMc : 1 ≤ P.p.Mc) (hg : 0 < gM) (F3 : MinF3 P.p.δ P.p.Mc gM k) (hi : i ≤ g.N) (hdiv : 2 * k.M₁ ∣ M) (he : 0 < P.p.e₀) (hx : 0 ≤ P.p.x₀) (hx1 : P.p.x₀ * 5 ^ (g.N - i) ≤ k.c₂)
    (Y : Yy (side M i)) (q : Si (side M i)) {R : ℕ} (hR : 1 ≤ R) (hn : 4 * R + 4 ≤ side M i) {a t : ℝ} (ha0 : 0 ≤ a) (ht0 : 0 ≤ t)
    (hz : P.p.eh i * ‖Y.1 q‖ ≤ a)
    (hb : ∀ b : Bo (side M i), dT b.1 q ≤ R → dT (b.1 + ev _ b.2) q ≤ R → ‖covD (cl Y.2) Y.1 b‖ ≤ t)
    (hp : ∀ p : Pl (side M i), pB R q p → |Complex.arg (plaqU (cl Y.2) p)| ≤ P.p.eh i * t)
    (s1 : 2 * (R : ℝ) * (P.p.eh i * t) ≤ 1) (s2 : 2 * a ≤ k.c₀ / 5) (s3 : 3 * (R : ℝ) * (P.p.eh i * t) ≤ k.c₁) :
    ∃ (lam : Si (side M i) → ℝ) (F : FF M g.N), P.IsRef i F Y lam q R ∧ FBd g.N i (SysPt _) (fun _ => F) (2 * a + k.Cm * (3 * (R : ℝ) * (P.p.eh i * t))) ∧
      ∀ p : Pl (side M g.N), ‖cur F.α p‖ ≤ 2 * (k.Cm * (3 * (R : ℝ) * (P.p.eh i * t))) * (1 / 25 : ℝ) ^ (g.N - i) := by
  set e := P.p.eh i with hedef
  have hepos : 0 < e := by rw [hedef]; unfold Par.eh; positivity
  set u : ℝ := (1 / 5 : ℝ) ^ (g.N - i) with hu
  have hu0 : 0 < u := by positivity
  have hue : u * e = P.p.eps i := eps_eh P.p i
  have hCm := k.Cm_le
  set rad := radG Y.2 q with hrad
  have hbd : ∀ b : Bo (side M i), dT b.1 q ≤ R → dT (b.1 + ev _ b.2) q ≤ R → |Complex.arg (guC rad Y.2 b)| ≤ 2 * R * (e * t) := (radLaw _ Y.2 q).2.2 R (e * t) hn (by positivity) s1 hp
  have hfo := foldLaw (side M i) R hn hR q
  set A : Bo (side M i) → ℝ := foldA R q (guC rad Y.2) with hA
  have hAb : ∀ b, |A b| ≤ 2 * R * (e * t) := fun b => by
    obtain ⟨b', h1, h2, h3⟩ := (hfo.2.2.2.1 (guC rad Y.2)).2 b
    rcases h1 with h1 | h1
    · rw [hA, h1, abs_zero]; positivity
    · rw [hA, h1]; exact hbd b' h2 h3
  obtain ⟨z, hzd⟩ : ∃ z : ℂ, z = (P.p.eps i : ℂ) * Y.1 q := ⟨_, rfl⟩
  have hzn : ‖z‖ ≤ a * u := by
    rw [hzd, norm_mul, nr, abs_of_nonneg (eps_pos he).le, ← hue]
    calc u * e * ‖Y.1 q‖ = u * (e * ‖Y.1 q‖) := by ring
      _ ≤ u * a := mul_le_mul_of_nonneg_left hz hu0.le
      _ = _ := mul_comm _ _
  set ζ : Sc M i := fun x => (P.p.eps i : ℂ) * ((rad (fold R q x) : ℂ) * Y.1 (fold R q x)) with hζ
  have hζz : ∀ x, ‖ζ x - z‖ ≤ 3 * (R : ℝ) * (e * t) * u := fun x => by
    have h1 := rad_tr hn Y.2 Y.1 q ht0 hb (fold R q x) (hfo.1 x)
    have e1 : ζ x - z = (P.p.eps i : ℂ) * ((rad (fold R q x) : ℂ) * Y.1 (fold R q x) - Y.1 q) := by rw [hζ, hzd]; ring
    rw [e1, norm_mul, nr, abs_of_nonneg (eps_pos he).le, ← hue]
    calc u * e * _ ≤ u * e * (3 * R * t) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  obtain ⟨r, r0, r2, hcr⟩ := const_sol P.p.K hi hx (by have := k.lam_le₂ hx1; linarith) z
  set Fc : FF M g.N := ⟨fun _ => r * z, fun _ => r * (starRingEnd ℂ) z, 0⟩ with hFc
  have hrz : ‖(r : ℂ) * z‖ ≤ 2 * a * u := by
    rw [norm_mul, nr, abs_of_nonneg r0]
    calc r * ‖z‖ ≤ 2 * (a * u) := mul_le_mul r2 hzn (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hz0 : ∀ m : ℕ, 0 ≤ 2 * a * (1 / 25 : ℝ) ^ m := fun m => by positivity
  have hFcb : FBd g.N i (SysPt _) (fun _ => Fc) (2 * a) := by
    refine ⟨fun x => CeP.nb_pt _ hrz, fun x => CeP.nb_pt _ ?_, fun b => CeP.nb_pt _ ?_, fun b => CeP.nb_pt _ ?_, fun b => CeP.nb_pt _ ?_, fun b ν => CeP.nb_pt _ ?_⟩
    · show ‖(r : ℂ) * (starRingEnd ℂ) z‖ ≤ _
      rw [norm_mul, RCLike.norm_conj, ← norm_mul]; exact hrz
    · rw [show dif Fc.α Fc.ψ b = 0 by simp [dif, hFc], norm_zero]; exact hz0 _
    · rw [show dif (-Fc.α) Fc.ψ' b = 0 by simp [dif, hFc], norm_zero]; exact hz0 _
    · rw [show Fc.α b = 0 from rfl, norm_zero]; positivity
    · rw [show Fc.α (b.1 + ev _ ν, b.2) - Fc.α b = 0 by simp [hFc], norm_zero]; exact hz0 _
  have hRt : (0 : ℝ) ≤ R * (e * t) := by positivity
  obtain ⟨-, H⟩ := F3 M g.N i hdiv hi P.p.K P.p.x₀ hx hx1 (SysPt _) (sysPt_h _ hg.le) (fun _ => Fc) _ _ _ (fun _ => hcr) (MiP.FBd.mono' hFcb s2)
  obtain ⟨F, f1, f2, -, f4⟩ := H (fun _ x => ζ x - z) (fun _ x => (starRingEnd ℂ) (ζ x - z)) (fun _ b => ((u * A b : ℝ) : ℂ)) (3 * (R : ℝ) * (e * t)) (by linarith) s3 ⟨fun x => CeP.nb_pt _ (hζz _), fun x => CeP.nb_pt _ (by rw [RCLike.norm_conj]; exact hζz _), fun x μ => CeP.nb_pt _ (by
    rw [nr, abs_mul, abs_of_pos hu0, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hAb _).trans (by linarith)) hu0.le)⟩
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  have hreal : (F ω₀).Real := f4 ω₀ ⟨fun x => by show (r : ℂ) * (starRingEnd ℂ) z = (starRingEnd ℂ) (r * z); rw [map_mul, Complex.conj_ofReal], fun b => rfl⟩ ⟨fun _ => rfl, fun b => Complex.ofReal_im _⟩
  obtain ⟨d1, d2, d3⟩ := crit_dat hi (f1 ω₀)
  have hb2 := MiP.FBd.addCl hFcb f2
  refine ⟨fun x => -Complex.arg (rad x : ℂ), F ω₀, ⟨?_, hreal, fun x hx' => ?_, fun b h1 h2 => ?_⟩, pt_all hb2 ω₀, fun p => ?_⟩
  · rw [crF, d1, d2, d3]; exact f1 ω₀
  · have e1 : Complex.exp (-Complex.I * ((-Complex.arg (rad x : ℂ) : ℝ) : ℂ)) = rad x := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (rad x : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
      rw [← h1]; congr 1; push_cast; rw [h1]; ring
    rw [d1, e1]
    show z + (ζ x - z) = _
    rw [add_sub_cancel, hζ]
    simp only
    rw [CeP.fold_id hn q x hx']; ring
  · have e1 : ∀ x, Complex.exp (Complex.I * ((Complex.arg (rad x : ℂ) : ℝ) : ℂ)) = rad x := fun x => by
      have h1 := Complex.norm_mul_exp_arg_mul_I (rad x : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
      rw [mul_comm]; exact h1
    have e2 : (5 : ℂ) ^ (g.N - i) * (((u * A b : ℝ)) : ℂ) = ((A b : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, hu, ← mul_assoc]; push_cast; rw [mul_comm ((5 : ℂ) ^ (g.N - i)), p5c, one_mul]
    have e3 : A b = Complex.arg (guC rad Y.2 b : ℂ) := (hfo.2.2.2.1 (guC rad Y.2)).1 b h1 h2
    have e4 : Complex.exp (Complex.I * ((A b : ℝ) : ℂ)) = (guC rad Y.2 b : ℂ) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (guC rad Y.2 b : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
      rw [e3, mul_comm]; exact h1
    rw [d3]
    show Complex.exp (Complex.I * (5 ^ (g.N - i) * (0 + ((u * A b : ℝ) : ℂ)))) = _
    rw [zero_add, e2, e4]
    show ((rad b.1 * Y.2 b * (rad (b.1 + ev _ b.2))⁻¹ : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv]
    congr 1
    · rw [show -Complex.I * ((-Complex.arg (rad b.1 : ℂ) : ℝ) : ℂ) = Complex.I * ((Complex.arg (rad b.1 : ℂ) : ℝ) : ℂ) by push_cast; ring, e1]
    · rw [show Complex.I * ((-Complex.arg (rad (b.1 + ev _ b.2) : ℂ) : ℝ) : ℂ) = -(Complex.I * ((Complex.arg (rad (b.1 + ev _ b.2) : ℂ) : ℝ) : ℂ)) by push_cast; ring, Complex.exp_neg, e1]
  · have h1 := (f2.dα_le (p.1, p.2.1.2) p.2.1.1).norm_le ω₀
    have h2 := (f2.dα_le (p.1, p.2.1.1) p.2.1.2).norm_le ω₀
    have e1 : cur (F ω₀).α p = (((F ω₀).α (p.1 + ev _ p.2.1.1, p.2.1.2) - (F ω₀).α (p.1, p.2.1.2)) - (Fc.α (p.1 + ev _ p.2.1.1, p.2.1.2) - Fc.α (p.1, p.2.1.2))) -
        (((F ω₀).α (p.1 + ev _ p.2.1.2, p.2.1.1) - (F ω₀).α (p.1, p.2.1.1)) - (Fc.α (p.1 + ev _ p.2.1.2, p.2.1.1) - Fc.α (p.1, p.2.1.1))) := by
      simp only [cur, hFc, Pi.zero_apply]; ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    linarith

end
end AdS
end PaperLean

/-! # Part 13: the size of the labels of the live sites -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

section
variable {n : ℕ} [NeZero n]

theorem off_line (y : Si n) (t : Offs) (μ : Fin 3) (j : ℕ) (hj : j < 5) : (off (pt y t + j • ev (5 * n) μ) μ : ℕ) = ((t μ : ℕ) + j) % 5 := by
  have h1 := (t μ).2
  rcases Nat.lt_or_ge ((t μ : ℕ) + j) 5 with h | h
  · rw [AvP.pt_step y t μ j h, AvP.off_pt, Function.update_self, Nat.mod_eq_of_lt h]
  · rw [AvP.pt_step' y t μ j h (by omega), AvP.off_pt, Function.update_self]
    show (t μ : ℕ) + j - 5 = _
    omega

/-- the field of labels whose values at the face bonds are twice as large as those inside. -/
theorem extB_wt {Q : Type} {s : Sys Q} {q : Q} {A : ℝ} (hA : 0 ≤ A) (Y : s.Om → frB n → ℂ) (b : Bo (5 * n)) (h0 : ∀ b' : Bo (5 * n), dT b.1 b'.1 ≤ 8 → s.NB q (fun ω => EnG.ext0 (Y ω) b') (if (off b'.1 b'.2 : ℕ) = 4 then 2 * A else A)) :
    s.NB q (fun ω => extB (Y ω) b) (8 * A) := by
  have h2 := h0 b (by rw [MiP.dT_self]; omega)
  by_cases hb : (off b.1 b.2 : ℕ) = 4
  · rw [if_pos hb] at h2
    have h3 := ((Sys.NB.sum (s := s) (q := q) (univ : Finset Offs) (F := fun t ω => ∑ s ∈ range 5, EnG.ext0 (Y ω) (pt (bl b.1) t + s • ev (5 * n) b.2, b.2)) (B := fun _ => 6 * A) fun t _ => by
        refine (Sys.NB.sum (range 5) fun j hj => h0 _ (TaP.dT_line b.1 t j (Finset.mem_range.1 hj) b.2)).mono (le_of_eq ?_)
        have e : ∀ j ∈ range 5, (if (off (pt (bl b.1) t + j • ev (5 * n) b.2) b.2 : ℕ) = 4 then 2 * A else A) = if ((t b.2 : ℕ) + j) % 5 = 4 then 2 * A else A := fun j hj => by rw [off_line _ _ _ _ (Finset.mem_range.1 hj)]
        show ∑ j ∈ range 5, (if (off (pt (bl b.1) t + j • ev (5 * n) b.2) b.2 : ℕ) = 4 then 2 * A else A) = _
        rw [Finset.sum_congr rfl e]
        have h5 := (t b.2).2
        generalize ((t b.2 : Fin 5) : ℕ) = a at h5 ⊢
        interval_cases a <;> norm_num [Finset.sum_range_succ] <;> ring)).const_mul (1 / 625 : ℂ)
    refine ((h2.sub (h3.const_mul 5)).congr fun ω => ?_).mono ?_
    · rw [EnG.extB_eq]; unfold EnG.faceF; rw [if_pos hb]; rfl
    · have e1 : ‖(1 / 625 : ℂ)‖ = 1 / 625 := by norm_num
      have e2 : ‖(5 : ℂ)‖ = 5 := by norm_num
      rw [e1, e2]
      simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith
  · rw [if_neg hb] at h2
    refine (h2.congr fun ω => ?_).mono (by linarith)
    rw [EnG.extB_eq]; unfold EnG.faceF; rw [if_neg hb]; ring

end

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))}

/-- the labels of the live sites. -/
def liv (H : Finset (Si (side M (h + 1)))) (l : Lb (side M h) → ℝ) (u : Lb (side M h)) : ℝ := if cbL u ∈ H then 0 else l u

theorem liv_in {H : Finset (Si (side M (h + 1)))} {l : Lb (side M h) → ℝ} {u : Lb (side M h)} (hu : cbL u ∈ H) : liv H l u = 0 := if_pos hu
theorem liv_out {H : Finset (Si (side M (h + 1)))} {l : Lb (side M h) → ℝ} {u : Lb (side M h)} (hu : cbL u ∉ H) : liv H l u = l u := if_neg hu

theorem exp_le54 {g' : ℝ} (hg4 : 70 * g' ≤ 1) : Real.exp (g' * ((12 : ℕ) + 1)) ≤ 5 / 4 := by
  refine (Real.exp_le_exp.2 (show g' * ((12 : ℕ) + 1) ≤ 13 / 70 by push_cast; linarith)).trans ?_
  have h1 := Real.exp_bound_div_one_sub_of_interval (x := (13 / 140 : ℝ)) (by norm_num) (by norm_num)
  have h2 : Real.exp (13 / 70) = Real.exp (13 / 140) * Real.exp (13 / 140) := by rw [← Real.exp_add]; norm_num
  rw [h2]
  refine (mul_le_mul h1 h1 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem dsB_eq (ε : ℝ) (y : Lb (side M h) → ℂ) (b : Bo (side M (h + 1))) : dsB (n := side M h) ε y b = ε * extB (n := side M h) (fun b' => y (Sum.inr b')) b := rfl

/-- the labels of the live sites: the norms of the bond field grow at most by the factor 10. -/
theorem liv_DBd [LamR] {g' ε τ₀ : ℝ} (hh : h < N) (hg : 0 ≤ g') (hg4 : 70 * g' ≤ 1) (hs : SysH N (h + 1) g' s) {lab : s.Om → Lb (side M h) → ℝ} (h0 : 0 ≤ τ₀)
    (hD : DBd N (h + 1) s (fun ω => dsZ (n := side M h) ε fun u => (lab ω u : ℂ)) (fun ω => dsZ' (n := side M h) ε fun u => (lab ω u : ℂ)) (fun ω => dsB (n := side M h) ε fun u => (lab ω u : ℂ)) τ₀) (H : Finset (Si (side M (h + 1)))) :
    DBd N (h + 1) s (fun ω => dsZ (n := side M h) ε fun u => (liv H (lab ω) u : ℂ)) (fun ω => dsZ' (n := side M h) ε fun u => (liv H (lab ω) u : ℂ)) (fun ω => dsB (n := side M h) ε fun u => (liv H (lab ω) u : ℂ)) (10 * τ₀) := by
  have hu : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have hj : h + 1 ≤ N := hh
  have hz : 0 ≤ 10 * τ₀ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have hle : τ₀ * (1 / 5 : ℝ) ^ (N - (h + 1)) ≤ 10 * τ₀ * (1 / 5 : ℝ) ^ (N - (h + 1)) := mul_le_mul_of_nonneg_right (by linarith) hu
  refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
  · by_cases hx : prj N (h + 1) x ∈ H
    · refine (CoP.nb0 x hz).congr fun ω => ?_
      have e : ∀ i, liv H (lab ω) (Sum.inl (prj N (h + 1) x, i)) = 0 := fun i => if_pos hx
      unfold dsZ; simp only [e]; simp
    · refine ((hD.ζ_le x).mono hle).congr fun ω => ?_
      have e : ∀ i, liv H (lab ω) (Sum.inl (prj N (h + 1) x, i)) = lab ω (Sum.inl (prj N (h + 1) x, i)) := fun i => if_neg hx
      unfold dsZ; simp only [e]
  · by_cases hx : prj N (h + 1) x ∈ H
    · refine (CoP.nb0 x hz).congr fun ω => ?_
      have e : ∀ i, liv H (lab ω) (Sum.inl (prj N (h + 1) x, i)) = 0 := fun i => if_pos hx
      unfold dsZ'; simp only [e]; simp
    · refine ((hD.ζ'_le x).mono hle).congr fun ω => ?_
      have e : ∀ i, liv H (lab ω) (Sum.inl (prj N (h + 1) x, i)) = lab ω (Sum.inl (prj N (h + 1) x, i)) := fun i => if_neg hx
      unfold dsZ'; simp only [e]
  · set A : ℝ := 5 / 4 * (τ₀ * (1 / 5 : ℝ) ^ (N - (h + 1))) with hA
    have hA0 : 0 ≤ A := by positivity
    -- the bond field of all labels at a near bond
    have k1 : ∀ b' : Bo (side M (h + 1)), dT (prj N (h + 1) x) b'.1 ≤ 12 → s.NB x (fun ω => (ε : ℂ) * extB (n := side M h) (fun b'' => (lab ω (Sum.inr b'') : ℂ)) b') A := fun b' hb' => by
      have a1 := hD.a_le (MiP.lft hj b'.1) b'.2
      rw [MiP.prj_lft] at a1
      exact (nb_mv hj hg hs (m := 12) (by rw [MiP.prj_lft]; exact hb') a1).mono (mul_le_mul_of_nonneg_right (exp_le54 hg4) (by positivity))
    have k2 : ∀ b' : Bo (side M (h + 1)), dT (prj N (h + 1) x) b'.1 ≤ 8 → s.NB x (fun ω => (ε : ℂ) * EnG.ext0 (n := side M h) (fun b'' => (lab ω (Sum.inr b'') : ℂ)) b') (if offc h b' = 4 then 2 * A else A) := fun b' hb' => by
      have a1 := k1 b' (by omega)
      by_cases hb4 : offc h b' = 4
      · have h7 : dT b'.1 (rfb h b').1 ≤ 4 := dT_blk (rfb_bl b').symm
        have a2 := k1 (rfb h b') (by have := MiP.dT_tri (prj N (h + 1) x) b'.1 (rfb h b').1; omega)
        rw [if_pos hb4]
        refine ((a1.sub a2).congr fun ω => ?_).mono (by linarith)
        have e := EnG.ext0_eq (n := side M h) (fun b'' => (lab ω (Sum.inr b'') : ℂ)) b'
        rw [if_pos (show (off (n := side M h) b'.1 b'.2 : ℕ) = 4 from hb4)] at e
        rw [e, mul_sub]; rfl
      · rw [if_neg hb4]
        refine a1.congr fun ω => ?_
        have e := EnG.ext0_eq (n := side M h) (fun b'' => (lab ω (Sum.inr b'') : ℂ)) b'
        rw [if_neg (show ¬ (off (n := side M h) b'.1 b'.2 : ℕ) = 4 from hb4), sub_zero] at e
        rw [e]
    have k3 := extB_wt (n := side M h) hA0 (fun (ω : s.Om) b'' => (ε : ℂ) * (liv H (lab ω) (Sum.inr b'') : ℂ)) (prj N (h + 1) x, μ) (q := x) fun b' hb' => by
      have a3 := k2 b' hb'
      have e : ∀ ω, EnG.ext0 (n := side M h) (fun b'' => (ε : ℂ) * (liv H (lab ω) (Sum.inr b'') : ℂ)) b' = if b'.1 ∈ H then 0 else (ε : ℂ) * EnG.ext0 (n := side M h) (fun b'' => (lab ω (Sum.inr b'') : ℂ)) b' := fun ω => by
        unfold EnG.ext0
        by_cases hf : b' ∉ treeB (side M h) ∧ b' ∉ fcB (side M h)
        · rw [dif_pos hf, dif_pos hf]
          by_cases hH : b'.1 ∈ H
          · rw [if_pos hH]; simp [liv, cbL, hH]
          · rw [if_neg hH]; simp [liv, cbL, hH]
        · rw [dif_neg hf, dif_neg hf]; simp
      by_cases hH : b'.1 ∈ H
      · refine (CoP.nb0 x (by split_ifs <;> positivity)).congr fun ω => ?_
        rw [e, if_pos hH]
      · refine a3.congr fun ω => ?_
        rw [e, if_neg hH]
    refine (k3.congr fun ω => ?_).mono (le_of_eq (by rw [hA]; ring))
    exact (TaP.extB_smul (n := side M h) (ε : ℂ) (fun b'' => (liv H (lab ω) (Sum.inr b'') : ℂ)) (prj N (h + 1) x, μ)).symm

end
end AdS
end PaperLean

/-! # Part 14: the configurations of a step by labels relative to the centre -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

section
variable {n : ℕ} [NeZero n]

theorem lnk_exp {θ θ' : frB n → ℝ} (h : ∀ b, Circle.exp (θ b) = Circle.exp (θ' b)) : lnk θ = lnk θ' := by
  funext b; unfold lnk; split_ifs with hb
  · exact h _
  · rfl

/-- the relative angles of the links of a step. -/
theorem rel_fib (v : Bo n → Circle) (θ : frB n → ℝ) (b : frB n) : rel (fib v (lnk θ)) b = Complex.arg ((Circle.exp (θ b) : Circle) : ℂ) := by
  have h1 : lnk θ b.1 = Circle.exp (θ b) := dif_pos b.2
  have h2 : lnk θ (refB b.1) = 1 := dif_neg fun h => h.2 (EnG.refB_mem b.1)
  unfold rel
  by_cases hb : (off b.1.1 b.1.2 : ℕ) = 4
  · rw [if_pos hb, AvP.fib_face _ _ hb, AvP.fib_face _ _ (EnG.refB_off b.1), AvP.setT_off _ b.2.1, AvP.setT_off _ (EnG.tree_off · (EnG.refB_off b.1)), h1, h2, EnG.refB_bl]
    congr 2
    show _ * (v (bl b.1.1, b.1.2) * (avuC (setT (lnk θ)) (bl b.1.1, b.1.2))⁻¹ * 1)⁻¹ = _
    rw [mul_one]
    generalize v (bl b.1.1, b.1.2) * (avuC (setT (lnk θ)) (bl b.1.1, b.1.2))⁻¹ = c
    rw [mul_comm c, mul_assoc, mul_inv_cancel, mul_one]
  · rw [if_neg hb, AvP.fib_in _ _ hb, AvP.setT_off _ b.2.1, h1]

theorem axY_fib (z : Si (5 * n) → ℂ) (v : Bo n → Circle) (u : Bo (5 * n) → Circle) : axY (z, fib v u) = (z, fib v u) := by
  have h1 : axgC (fib v u) = fun _ => 1 := by
    funext x
    unfold axgC axg
    rw [AvP.axial_fib v u]
    exact Circle.coe_injective (AvP.toC_coe (by simp))
  unfold axY gY
  rw [show (z, fib v u).2 = fib v u from rfl, h1]
  refine Prod.ext (funext fun x => by simp) (funext fun b => ?_)
  show guC (fun _ => 1) (fib v u) b = _
  simp [guC]

end

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

/-- the held labels relative to the centre, as labels. -/
def heldL [LamR] (P : RPar g) (h : ℕ) (w : Wd M) (y : Yy (side M h)) : Lb (side M h) → ℝ
  | Sum.inl p => if p.2 = 0 then ((w h).1 p.1 - P.p.zc h (P.s h) P.c₇ y p.1).re else ((w h).1 p.1 - P.p.zc h (P.s h) P.c₇ y p.1).im
  | Sum.inr b => (Complex.arg ((Circle.exp ((w h).2 b) : Circle) : ℂ) - P.p.tc h (P.s h) P.c₇ y b) / P.p.ek h

/-- the labels without the fluctuation; all labels. -/
def Lcs [LamR] (P : RPar g) (h : ℕ) (H : Finset (Si (side M (h + 1)))) (w : Wd M) (S : Lb (side M h) → ℝ) (y : Yy (side M h)) (u : Lb (side M h)) : ℝ := if cbL u ∈ H then heldL P h w y u else S u
def Ltt [LamR] (P : RPar g) (h : ℕ) (H : Finset (Si (side M (h + 1)))) (w : Wd M) (S lab : Lb (side M h) → ℝ) (y : Yy (side M h)) (u : Lb (side M h)) : ℝ := Lcs P h H w S y u + liv H lab u

theorem ek_pos (he : 0 < P.p.e₀) : 0 < P.p.ek h := by unfold Par.ek; positivity

theorem exp_arg (z : Circle) : Circle.exp (Complex.arg (z : ℂ)) = z := Circle.exp_arg z

/-- the configuration of a step by the labels relative to the centre. -/
theorem cn_L [LamR] (he : 0 < P.p.e₀) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (S lab : Lb (side M h) → ℝ) :
    (∀ x, (P.cn h σ y w fun u => S u + lab u).1 x = P.p.zc h (P.s h) P.c₇ y x + ((Ltt P h (HO σ h) w S lab y (Sum.inl (x, 0)) : ℂ) + Complex.I * (Ltt P h (HO σ h) w S lab y (Sum.inl (x, 1)) : ℂ))) ∧
    (P.cn h σ y w fun u => S u + lab u).2 = fib (n := side M h) y.2 (lnk fun b' => P.p.tc h (P.s h) P.c₇ y b' + P.p.ek h * Ltt P h (HO σ h) w S lab y (Sum.inr b')) := by
  constructor
  · intro x
    show (if x ∈ HO σ h then (w h).1 x else P.p.zc h (P.s h) P.c₇ y x + (((S (Sum.inl (x, 0)) + lab (Sum.inl (x, 0)) : ℝ) : ℂ) + Complex.I * ((S (Sum.inl (x, 1)) + lab (Sum.inl (x, 1)) : ℝ) : ℂ))) = _
    by_cases hx : x ∈ HO σ h
    · have e0 : Ltt P h (HO σ h) w S lab y (Sum.inl (x, 0)) = ((w h).1 x - P.p.zc h (P.s h) P.c₇ y x).re := by
        unfold Ltt Lcs liv; rw [if_pos (show cbL (Sum.inl (x, 0)) ∈ HO σ h from hx), if_pos (show cbL (Sum.inl (x, 0)) ∈ HO σ h from hx), add_zero]; rfl
      have e1 : Ltt P h (HO σ h) w S lab y (Sum.inl (x, 1)) = ((w h).1 x - P.p.zc h (P.s h) P.c₇ y x).im := by
        unfold Ltt Lcs liv; rw [if_pos (show cbL (Sum.inl (x, 1)) ∈ HO σ h from hx), if_pos (show cbL (Sum.inl (x, 1)) ∈ HO σ h from hx), add_zero]; rfl
      rw [if_pos hx, e0, e1, mul_comm Complex.I, Complex.re_add_im]; ring
    · have e0 : ∀ i, Ltt P h (HO σ h) w S lab y (Sum.inl (x, i)) = S (Sum.inl (x, i)) + lab (Sum.inl (x, i)) := fun i => by
        unfold Ltt Lcs liv; rw [if_neg (show ¬ cbL (Sum.inl (x, i)) ∈ HO σ h from hx), if_neg (show ¬ cbL (Sum.inl (x, i)) ∈ HO σ h from hx)]
      rw [if_neg hx, e0, e0]
  · show fib (n := side M h) y.2 (lnk fun b => if b.1.1 ∈ HO σ h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * (S (Sum.inr b) + lab (Sum.inr b))) = _
    congr 1
    refine lnk_exp fun b => ?_
    have hek := (ek_pos (P := P) (h := h) he).ne'
    by_cases hx : b.1.1 ∈ HO σ h
    · have e0 : Ltt P h (HO σ h) w S lab y (Sum.inr b) = (Complex.arg ((Circle.exp ((w h).2 b) : Circle) : ℂ) - P.p.tc h (P.s h) P.c₇ y b) / P.p.ek h := by
        unfold Ltt Lcs liv; rw [if_pos (show cbL (Sum.inr b) ∈ HO σ h from hx), if_pos (show cbL (Sum.inr b) ∈ HO σ h from hx), add_zero]; rfl
      rw [if_pos hx, e0, mul_div_cancel₀ _ hek, add_sub_cancel, exp_arg]
    · have e0 : Ltt P h (HO σ h) w S lab y (Sum.inr b) = S (Sum.inr b) + lab (Sum.inr b) := by
        unfold Ltt Lcs liv; rw [if_neg (show ¬ cbL (Sum.inr b) ∈ HO σ h from hx), if_neg (show ¬ cbL (Sum.inr b) ∈ HO σ h from hx)]
      rw [if_neg hx, e0]

/-- the condition of the held labels in terms of the labels. -/
theorem labLe_held [LamR] (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) {x : Si (side M (h + 1))} (hx : x ∈ HO σ h) (c₇ T : ℝ) (y' : Yy (side M h)) :
    P.p.labLe h (P.s h) c₇ T (P.cn h σ y w l) y' x ↔ ‖(w h).1 x - P.p.zc h (P.s h) c₇ y' x‖ ≤ T ∧ ∀ b : frB (side M h), b.1.1 = x → |Complex.arg ((Circle.exp ((w h).2 b) : Circle) : ℂ) - P.p.tc h (P.s h) c₇ y' b| ≤ P.p.eh (h + 1) * T := by
  unfold Par.labLe
  have e1 : axY (n := side M h) (P.cn h σ y w l) = P.cn h σ y w l := axY_fib (n := side M h) _ _ _
  rw [e1]
  have e2 : (P.cn h σ y w l).1 x = (w h).1 x := if_pos hx
  have e3 : ∀ b : frB (side M h), b.1.1 = x → rel (n := side M h) (P.cn h σ y w l).2 b = Complex.arg ((Circle.exp ((w h).2 b) : Circle) : ℂ) := fun b hb => by
    refine (rel_fib (n := side M h) _ _ b).trans ?_
    rw [if_pos (show b.1.1 ∈ HO σ h by rw [hb]; exact hx)]
  rw [e2]
  exact and_congr Iff.rfl (forall_congr' fun b => forall_congr' fun hb => by rw [e3 b hb])

theorem heldL_le [LamR] (he : 0 < P.p.e₀) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (l : Lb (side M h) → ℝ) {T : ℝ} {u : Lb (side M h)} (hx : cbL u ∈ HO σ h) (H : P.p.labLe h (P.s h) P.c₇ T (P.cn h σ y w l) y (cbL u)) : |heldL P h w y u| ≤ T := by
  obtain ⟨h1, h2⟩ := (labLe_held σ y w l hx _ _ _).1 H
  rcases u with ⟨x, j⟩ | b
  · show |if j = 0 then ((w h).1 x - P.p.zc h (P.s h) P.c₇ y x).re else ((w h).1 x - P.p.zc h (P.s h) P.c₇ y x).im| ≤ T
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans h1
    · exact (Complex.abs_im_le_norm _).trans h1
  · have h3 := h2 b rfl
    unfold heldL
    rw [abs_div, abs_of_pos (ek_pos he), div_le_iff₀ (ek_pos he), mul_comm]
    exact h3

/-! ## norms of the labels -/

theorem LBd_add {s : Sys (Si (side M g.N))} {L L' : s.Om → Lb (side M h) → ℝ} {q : Si (side M (h + 1))} {r : ℕ} {σ σ' : ℝ} (h1 : LBd P.p h s L q r σ) (h2 : LBd P.p h s L' q r σ') : LBd P.p h s (fun ω u => L ω u + L' ω u) q r (σ + σ') := by
  intro x hx
  obtain ⟨a1, a2, a3⟩ := h1 x hx
  obtain ⟨b1, b2, b3⟩ := h2 x hx
  refine ⟨((a1.add b1).congr fun ω => ?_).mono (le_of_eq (by ring)), ((a2.add b2).congr fun ω => ?_).mono (le_of_eq (by ring)), fun μ hμ => (((a3 μ hμ).add (b3 μ hμ)).congr fun ω => ?_).mono (le_of_eq (by ring))⟩
  · unfold dsZ; push_cast; ring
  · unfold dsZ'; push_cast; ring
  · have a := TaP.extB_add (n := side M h) (fun b' => (L ω (Sum.inr b') : ℂ)) (fun b' => (L' ω (Sum.inr b') : ℂ)) (prj g.N (h + 1) x, μ)
    show (P.p.ep h : ℂ) * extB (n := side M h) (fun b' => ((L ω (Sum.inr b') + L' ω (Sum.inr b') : ℝ) : ℂ)) (prj g.N (h + 1) x, μ) = (P.p.ep h : ℂ) * extB (n := side M h) (fun b' => (L ω (Sum.inr b') : ℂ)) (prj g.N (h + 1) x, μ) + (P.p.ep h : ℂ) * extB (n := side M h) (fun b' => (L' ω (Sum.inr b') : ℂ)) (prj g.N (h + 1) x, μ)
    rw [← mul_add, ← a]
    congr 2; funext b'; push_cast; rfl

/-- labels that do not depend on the parameters near the ball. -/
theorem LBd_const [LamR] (he : 0 < P.p.e₀) {s : Sys (Si (side M g.N))} {L : s.Om → Lb (side M h) → ℝ} {q : Si (side M (h + 1))} {r : ℕ} {T : ℝ} (hT : 0 ≤ T) (H : ∀ u : Lb (side M h), dT (cbL u) q ≤ r + 8 → ∃ c : ℝ, |c| ≤ T ∧ ∀ ω, L ω u = c) :
    LBd P.p h s L q r (6 * (P.p.ek h * T)) := by
  intro x hx
  have hu : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  have hep : 0 ≤ P.p.ep h := by unfold Par.ep; positivity
  have hek := (ek_pos (P := P) (h := h) he).le
  obtain ⟨c0, h0, e0⟩ := H (Sum.inl (prj g.N (h + 1) x, 0)) (Nat.le_add_right_of_le hx)
  obtain ⟨c1, h1, e1⟩ := H (Sum.inl (prj g.N (h + 1) x, 1)) (Nat.le_add_right_of_le hx)
  have hle : P.p.ep h * (T + T) ≤ 6 * (P.p.ek h * T) * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by
    rw [← ep_ek]; nlinarith [mul_nonneg (mul_nonneg hu hek) hT]
  refine ⟨(Sys.NB.const x ((P.p.ep h : ℂ) * ((c0 : ℂ) + Complex.I * c1))).congr (fun ω => ?_) |>.mono ?_, (Sys.NB.const x ((P.p.ep h : ℂ) * ((c0 : ℂ) - Complex.I * c1))).congr (fun ω => ?_) |>.mono ?_, fun μ hμ => ?_⟩
  · unfold dsZ; rw [← e0 ω, ← e1 ω]
  · refine le_trans ?_ hle
    rw [norm_mul, nr, abs_of_nonneg hep]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hep
    rw [norm_mul, Complex.norm_I, one_mul, nr, nr]; exact add_le_add h0 h1
  · unfold dsZ'; rw [← e0 ω, ← e1 ω]
  · refine le_trans ?_ hle
    rw [norm_mul, nr, abs_of_nonneg hep]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hep
    rw [norm_mul, Complex.norm_I, one_mul, nr, nr]; exact add_le_add h0 h1
  · have h2 := TaP.extB_NB (n := side M h) (s := s) (q := x) hT (fun ω b' => (L ω (Sum.inr b') : ℂ)) (prj g.N (h + 1) x, μ) fun b' hb' => by
      obtain ⟨c, hc, e⟩ := H (Sum.inr b') (tri8 (x := prj g.N (h + 1) x) hb' hx)
      refine ((Sys.NB.const x (c : ℂ)).congr fun ω => ?_).mono (by rw [nr]; exact hc)
      rw [e ω]
    refine (h2.const_mul (P.p.ep h : ℂ)).mono ?_
    rw [nr, abs_of_nonneg hep, ← ep_ek]; exact le_of_eq (by ring)

end
end AdS
end PaperLean

/-! # Part 15: what a step reads; the held data near the removed set -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

section
variable {n : ℕ} [NeZero n]

theorem run_cg {u u' : Bo (5 * n) → ℂ} (x : Si (5 * n)) (μ : Fin 3) (s : ℕ) (h : ∀ j, j < s → u (x + j • ev _ μ, μ) = u' (x + j • ev _ μ, μ)) : run u x μ s = run u' x μ s :=
  Finset.prod_congr rfl fun j hj => h j (Finset.mem_range.1 hj)

/-- a link of a step reads the raw links of two blocks. -/
theorem fib_cg {v v' : Bo n → Circle} {u u' : Bo (5 * n) → Circle} (b : Bo (5 * n)) (hv : (off b.1 b.2 : ℕ) = 4 → v (bl b.1, b.2) = v' (bl b.1, b.2)) (hu : ∀ b' : Bo (5 * n), dT b.1 b'.1 ≤ 8 → u b' = u' b') : fib v u b = fib v' u' b := by
  have hs : ∀ b' : Bo (5 * n), dT b.1 b'.1 ≤ 8 → setT u b' = setT u' b' := fun b' hb' => by unfold setT; rw [hu b' hb']
  have h0 := hs b (by rw [MiP.dT_self]; omega)
  by_cases hb : (off b.1 b.2 : ℕ) = 4
  · rw [AvP.fib_face _ _ hb, AvP.fib_face _ _ hb, hv hb, h0]
    congr 3
    apply Circle.coe_injective
    rw [AvP.avuC_coe, AvP.avuC_coe]
    have hr : ∀ t : Offs, run (cl (setT u)) (pt (bl b.1) t) b.2 5 = run (cl (setT u')) (pt (bl b.1) t) b.2 5 := fun t => run_cg _ _ _ fun j hj => by
      exact congrArg (fun z : Circle => (z : ℂ)) (hs (pt (bl b.1) t + j • ev (5 * n) b.2, b.2) (TaP.dT_line b.1 t j hj b.2))
    have h1 : ∀ y t, trans (cl (setT u)) y t = 1 := AvP.axial_setT u
    have h2 : ∀ y t, trans (cl (setT u')) y t = 1 := AvP.axial_setT u'
    have hc : run (cl (setT u)) (corner (bl b.1)) b.2 5 = run (cl (setT u')) (corner (bl b.1)) b.2 5 := hr fun _ => 0
    have hl : ∀ t : Offs, loop (cl (setT u)) (bl b.1, b.2) t = loop (cl (setT u')) (bl b.1, b.2) t := fun t => by
      unfold loop
      show trans (cl (setT u)) (bl b.1) t * run (cl (setT u)) (pt (bl b.1) t) b.2 5 * (trans (cl (setT u)) (bl b.1 + ev n b.2) t)⁻¹ * (run (cl (setT u)) (corner (bl b.1)) b.2 5)⁻¹ =
        trans (cl (setT u')) (bl b.1) t * run (cl (setT u')) (pt (bl b.1) t) b.2 5 * (trans (cl (setT u')) (bl b.1 + ev n b.2) t)⁻¹ * (run (cl (setT u')) (corner (bl b.1)) b.2 5)⁻¹
      rw [h1, h1, h2, h2, hr t, hc]
    show run (cl (setT u)) (corner (bl b.1)) b.2 5 * Complex.exp ((1 / 125 : ℂ) * ∑ t : Offs, lnb (loop (cl (setT u)) (bl b.1, b.2) t)) =
      run (cl (setT u')) (corner (bl b.1)) b.2 5 * Complex.exp ((1 / 125 : ℂ) * ∑ t : Offs, lnb (loop (cl (setT u')) (bl b.1, b.2) t))
    rw [hc, Finset.sum_congr rfl fun t _ => congrArg lnb (hl t)]
  · rw [AvP.fib_in _ _ hb, AvP.fib_in _ _ hb, h0]

end

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

/-- the facts on the radii and the constants that are used at all heights. -/
structure Gd [LamR] (P : RPar g) (k : MinC) (gM cs : ℝ) : Prop where
  B : ∀ h, h < g.N → Bs P.p k gM cs h
  pav : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))
  s1 : ∀ h, h < g.N → 1 ≤ P.s h
  s2 : ∀ h, h < g.N → 10 * P.s h + 60 ≤ P.rh (h + 1)
  s3 : ∀ h, h < g.N → P.rh (h + 1) ≤ 10 * P.s h + 70
  sn : ∀ h, h < g.N → 4 * P.s h + 4 ≤ side M h
  r3 : ∀ h, h < g.N → P.rh (h + 1) ≤ 3 * P.rh h
  big : ∀ h, h < g.N → 1000 ≤ P.rh (h + 1)
  mono : ∀ h, P.rh h ≤ P.rh (h + 1)
  c7 : 0 < P.c₇
  c7' : P.c₇ ≤ k.c₂

variable [LamR]
variable {k : MinC} {gM cs : ℝ}

theorem ca_loc (G : Gd P k gM cs) (hh : h < g.N) (y y' : Yy (side M h)) (y₀ : Si (side M h)) (H : ∀ z, dT z y₀ ≤ P.s h → agr y y' z) :
    (P.p.Rgl h (P.s h) P.c₇ y y₀ ↔ P.p.Rgl h (P.s h) P.c₇ y' y₀) ∧ (∀ x : Si (side M (h + 1)), bl (n := side M h) x = y₀ → P.p.zc h (P.s h) P.c₇ y x = P.p.zc h (P.s h) P.c₇ y' x) ∧
      ∀ b : frB (side M h), bl (n := side M h) b.1.1 = y₀ → P.p.tc h (P.s h) P.c₇ y b = P.p.tc h (P.s h) P.c₇ y' b := by
  have B := G.B h hh
  obtain ⟨C, -, HC⟩ := cenLaw P.p.δ P.p.Mc gM k B.hδ B.hMc B.hg B.hg1 B.F1 B.hol
  exact (HC M g.N h (P.s h) hh P.p P.c₇ (cenOK B (G.s1 h hh) (G.sn h hh) G.c7 G.c7')).2.1 y y' y₀ (fun x hx => (H x hx).1) fun b hb _ => (H b.1 hb).2 b.2

/-- **what the configuration of a step reads.** -/
theorem cn_agr (G : Gd P k gM cs) (hh : h < g.N) {σ σ' : Fam g} {w : Wd M} {y y' : Yy (side M h)} {l l' : Lb (side M h) → ℝ} {x : Si (side M (h + 1))}
    (h1 : ∀ z, dT z (bl (n := side M h) x) ≤ P.s h + 2 → agr y y' z) (h2 : ∀ x', dT x x' ≤ 8 → (x' ∈ HO σ h ↔ x' ∈ HO σ' h)) (h3 : ∀ u, dT x (cbL u) ≤ 8 → cbL u ∉ HO σ h → l u = l' u) :
    agr (P.cn h σ y w l) (P.cn h σ' y' w l') x := by
  have h0 : dT x x ≤ 8 := by rw [MiP.dT_self]; omega
  have hc := fun (x' : Si (side M (h + 1))) (hx' : dT x x' ≤ 8) => ca_loc G hh y y' (bl (n := side M h) x') fun z hz => h1 z (by
    have a1 := dT_blk1 (h := h) (m := 2) (z := x') (z' := x) (by rw [MiP.dT_comm]; omega)
    have a2 := MiP.dT_tri z (bl (n := side M h) x') (bl (n := side M h) x)
    omega)
  constructor
  · show (if x ∈ HO σ h then (w h).1 x else P.p.zc h (P.s h) P.c₇ y x + ((l (Sum.inl (x, 0)) : ℂ) + Complex.I * (l (Sum.inl (x, 1)) : ℂ))) = if x ∈ HO σ' h then (w h).1 x else P.p.zc h (P.s h) P.c₇ y' x + ((l' (Sum.inl (x, 0)) : ℂ) + Complex.I * (l' (Sum.inl (x, 1)) : ℂ))
    by_cases hx : x ∈ HO σ h
    · rw [if_pos hx, if_pos ((h2 x h0).1 hx)]
    · rw [if_neg hx, if_neg fun h' => hx ((h2 x h0).2 h'), (hc x h0).2.1 x rfl, h3 (Sum.inl (x, 0)) h0 hx, h3 (Sum.inl (x, 1)) h0 hx]
  · intro μ
    show fib (n := side M h) y.2 (lnk fun b => if b.1.1 ∈ HO σ h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * l (Sum.inr b)) (x, μ) = fib (n := side M h) y'.2 (lnk fun b => if b.1.1 ∈ HO σ' h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y' b + P.p.ek h * l' (Sum.inr b)) (x, μ)
    have key : ∀ b'' : frB (side M h), dT x b''.1.1 ≤ 8 → (if b''.1.1 ∈ HO σ h then (w h).2 b'' else P.p.tc h (P.s h) P.c₇ y b'' + P.p.ek h * l (Sum.inr b'')) = if b''.1.1 ∈ HO σ' h then (w h).2 b'' else P.p.tc h (P.s h) P.c₇ y' b'' + P.p.ek h * l' (Sum.inr b'') := fun b'' hb2 => by
      by_cases hx : b''.1.1 ∈ HO σ h
      · exact (if_pos hx).trans (if_pos ((h2 b''.1.1 hb2).1 hx)).symm
      · refine (if_neg hx).trans (Eq.trans ?_ (if_neg fun h' => hx ((h2 b''.1.1 hb2).2 h')).symm)
        rw [(hc b''.1.1 hb2).2.2 b'' rfl, h3 (Sum.inr b'') hb2 hx]
    refine fib_cg (n := side M h) (x, μ) (fun _ => (h1 (bl (n := side M h) x) (by rw [MiP.dT_self]; exact Nat.zero_le _)).2 μ) fun b' hb' => ?_
    unfold lnk
    by_cases hf : b' ∉ treeB (side M h) ∧ b' ∉ fcB (side M h)
    · rw [dif_pos hf, dif_pos hf]
      exact congrArg Circle.exp (key ⟨b', hf⟩ hb')
    · rw [dif_neg hf, dif_neg hf]

/-- at the bonds between held sites the labels are not read. -/
theorem cn_held (σ : Fam g) (w : Wd M) (y : Yy (side M h)) (l l' : Lb (side M h) → ℝ) {x : Si (side M (h + 1))} (h2 : ∀ x', dT x x' ≤ 8 → x' ∈ HO σ h) : agr (P.cn h σ y w l) (P.cn h σ y w l') x := by
  have h0 : dT x x ≤ 8 := by rw [MiP.dT_self]; omega
  refine ⟨(if_pos (h2 x h0)).trans (if_pos (h2 x h0)).symm, fun μ => ?_⟩
  show fib (n := side M h) y.2 (lnk fun b => if b.1.1 ∈ HO σ h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * l (Sum.inr b)) (x, μ) = fib (n := side M h) y.2 (lnk fun b => if b.1.1 ∈ HO σ h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * l' (Sum.inr b)) (x, μ)
  refine fib_cg (n := side M h) (x, μ) (fun _ => rfl) fun b' hb' => ?_
  unfold lnk
  by_cases hf : b' ∉ treeB (side M h) ∧ b' ∉ fcB (side M h)
  · rw [dif_pos hf, dif_pos hf]
    congr 1
    exact (if_pos (h2 b'.1 hb')).trans (if_pos (h2 b'.1 hb')).symm
  · rw [dif_neg hf, dif_neg hf]

theorem outS_sub (σ : Fam g) (h : ℕ) {x : Si (side M (h + 1))} (hx : x ∈ outS σ h) : x ∈ HO σ h := by
  have h1 := (GeP.mem_outS σ h x).1 hx
  rw [GeP.mem_HO]
  exact (Finset.mem_filter.1 h1).1

/-- the conditions of an element read the configuration at its sites. -/
theorem cnd_agr {T : ℝ} {Y Y' : Yy (side M (h + 1))} {ψ ψ' : Si (side M h) → ℂ} {e : El (side M h)} (he : ∀ y₁, e ≠ Sum.inr (Sum.inl y₁)) (H : ∀ x ∈ ste e, agr Y Y' x) (h1 : P.p.cnd h T Y ψ e) : P.p.cnd h T Y' ψ' e := by
  rcases e with x | y | b | q
  · have a := (H x (by simp [ste])).1
    have h2 : P.p.cndX (h + 1) T Y x := h1
    show P.p.cndX (h + 1) T Y' x
    unfold Par.cndX at h2 ⊢; rwa [← a]
  · exact absurd rfl (he y)
  · have a1 := H b.1 (by simp [ste])
    have a2 := H (b.1 + ev (5 * side M h) b.2) (by simp [ste])
    have h2 : ‖(Y.2 b : ℂ) * Y.1 (b.1 + ev (5 * side M h) b.2) - Y.1 b.1‖ ≤ T := h1
    show ‖(Y'.2 b : ℂ) * Y'.1 (b.1 + ev (5 * side M h) b.2) - Y'.1 b.1‖ ≤ T
    rw [← a1.1, ← a2.1, show Y'.2 b = Y.2 b from (a1.2 b.2).symm]; exact h2
  · have a1 := H q.1 (by simp [ste])
    have a2 := H (q.1 + ev (5 * side M h) q.2.1.1) (by simp [ste])
    have a3 := H (q.1 + ev (5 * side M h) q.2.1.2) (by simp [ste])
    have h2 : |Complex.arg (plaqU (m := 5 * side M h) (cl (m := 5 * side M h) Y.2) q)| / P.p.eh (h + 1) ≤ T := h1
    have e : plaqU (m := 5 * side M h) (cl (m := 5 * side M h) Y.2) q = plaqU (m := 5 * side M h) (cl (m := 5 * side M h) Y'.2) q := by
      have cc : ∀ {z z' : Circle}, z = z' → (z : ℂ) = z' := fun h => congrArg _ h
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (cc (a1.2 q.2.1.1)) (cc (a2.2 q.2.1.2))) (congrArg (·⁻¹) (cc (a3.2 q.2.1.1)))) (congrArg (·⁻¹) (cc (a1.2 q.2.1.2)))
    show |Complex.arg (plaqU (m := 5 * side M h) (cl (m := 5 * side M h) Y'.2) q)| / P.p.eh (h + 1) ≤ T
    rw [← e]; exact h2

/-- **the conditions of the held data read the configuration near the removed set only.** -/
theorem OKw_loc (G : Gd P k gM cs) (K : ℝ) (σ : Fam g) (w : Wd M) : ∀ (n h : ℕ), h + n = g.N → ∀ Y Y' : Yy (side M h), (∀ x, (∃ z ∈ RR σ h, dT x z ≤ 4 * P.rh h) → agr Y Y' x) → P.OKw K σ w n h Y → P.OKw K σ w n h Y'
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, h, hn, Y, Y', H, hO => by
    have hh : h < g.N := by omega
    have g2 := G.s2 h hh
    have g3 := G.r3 h hh
    have g4 := G.big h hh
    -- near a held site
    have hN : ∀ x x₁, x₁ ∈ HO σ h → dT x x₁ ≤ 8 → ∀ z, dT z (bl (n := side M h) x) ≤ P.s h + 2 → agr Y Y' z := fun x x₁ hx₁ hd z hz => by
      refine H z ⟨bl (n := side M h) x₁, by rw [GeP.RR_image σ hh]; exact Finset.mem_image_of_mem _ hx₁, ?_⟩
      have a1 := dT_blk1 (h := h) (m := 2) (z := x) (z' := x₁) (by omega)
      have a2 := MiP.dT_tri z (bl (n := side M h) x) (bl (n := side M h) x₁)
      omega
    have hA : ∀ x₁ ∈ HO σ h, agr (P.cn h σ Y w 0) (P.cn h σ Y' w 0) x₁ := fun x₁ hx₁ => cn_agr G hh (hN x₁ x₁ hx₁ (by rw [MiP.dT_self]; omega)) (fun _ _ => Iff.rfl) fun _ _ _ => rfl
    have hC : ∀ x₁ ∈ HO σ h, _ := fun x₁ hx₁ => ca_loc G hh Y Y' (bl (n := side M h) x₁) fun z hz => hN x₁ x₁ hx₁ (by rw [MiP.dT_self]; omega) z (by omega)
    have hL : ∀ x₁ ∈ HO σ h, ∀ T, P.p.labLe h (P.s h) P.c₇ T (P.cn h σ Y w 0) Y x₁ → P.p.labLe h (P.s h) P.c₇ T (P.cn h σ Y' w 0) Y' x₁ := fun x₁ hx₁ T hl => by
      rw [labLe_held σ _ w _ hx₁] at hl ⊢
      obtain ⟨-, c2, c3⟩ := hC x₁ hx₁
      rw [← c2 x₁ rfl]
      exact ⟨hl.1, fun b hb => by rw [← c3 b (by rw [hb])]; exact hl.2 b hb⟩
    obtain ⟨o1, o2, o3, o4⟩ := hO
    refine ⟨fun x hx hx2 => ⟨(hC x hx).1.1 (o1 x hx hx2).1, hL x hx _ (o1 x hx hx2).2⟩, fun x hx => hL x (outS_sub σ h hx) _ (o2 x hx), fun e he hex hc => cnd_agr hc (fun x hx => hA x (he hx)) (o3 e he hex hc), ?_⟩
    refine OKw_loc G K σ w n (h + 1) (by omega) _ _ (fun x hx => hA x ?_) o4
    obtain ⟨z, hz, hd⟩ := hx
    by_contra hx'
    have a1 := GeP.far_RR (G.pav h hh) hx' hz
    omega

end
end AdS
end PaperLean

/-! # Part 16: curvature of a reference and of the configuration; two references of one configuration -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

theorem p25 (n : ℕ) : (5 : ℝ) ^ n * (5 ^ n * (1 / 25 : ℝ) ^ n) = 1 := by rw [← mul_pow, ← mul_pow]; norm_num

/-- the curvature of the averaged angles is at most the curvature of the fine angles nearby. -/
theorem cu_avg (hh : h ≤ g.N) {F : FF M g.N} {w : ℝ} (p : Pl (side M h)) (H : ∀ p' : Pl (side M g.N), dT (prj g.N h p'.1) p.1 ≤ 3 → ‖cur F.α p'‖ ≤ w * (1 / 25 : ℝ) ^ (g.N - h)) : |cuR (ang h F) p| ≤ w := by
  obtain ⟨y, d⟩ := p
  have e1 := MiP.prj_lft hh y
  have h1 := LeP.curQ_NB (s := SysPt _) hh (α := fun _ => F.α) (x₀ := MiP.lft hh y) (D := 3 * 5 ^ (g.N - h)) (K := w * (1 / 25 : ℝ) ^ (g.N - h)) (fun z d' hz => CeP.nb_pt _ (H (z, d') (by
      have h2 := TaP.dT_prj_low hh z (MiP.lft hh y)
      rw [e1, MiP.dT_comm z] at h2
      show dT (prj g.N h z) y ≤ 3
      by_contra h3
      have h4 : 5 ^ (g.N - h) * 4 ≤ 5 ^ (g.N - h) * dT (prj g.N h z) y := Nat.mul_le_mul_left _ (by omega)
      omega))) y (fun x hx => by
      have h2 : dT (MiP.lft hh y) x ≤ 5 ^ (g.N - h) := MiP.dT_fib hh (by rw [e1]; exact (Finset.mem_filter.1 hx).2)
      omega) d
  have h2 := CeP.pt_norm h1
  have e2 : cuR (ang h F) (y, d) = 5 ^ (g.N - h) * (cur (Qb g.N h F.α) (y, d)).re := by
    unfold cuR ang cur; simp only [Complex.sub_re, Complex.add_re]; ring
  rw [e2, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (5 : ℝ) ^ (g.N - h) * (5 ^ (g.N - h) * (w * (1 / 25 : ℝ) ^ (g.N - h))) := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h2) (by positivity)
    _ = w * (5 ^ (g.N - h) * (5 ^ (g.N - h) * (1 / 25 : ℝ) ^ (g.N - h))) := by ring
    _ = w := by rw [p25, mul_one]

/-- the links of a configuration by the angles of its reference. -/
theorem ref_u [LamR] (hh : h ≤ g.N) {F : FF M g.N} {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {q : Si (side M h)} {R : ℕ} (H : P.IsRef h F y lam q R) {b : Bo (side M h)} (h1 : dT b.1 q ≤ R) (h2 : dT (b.1 + ev _ b.2) q ≤ R) :
    y.2 b = Circle.exp (lam b.1) * cx (ang h F) b * (Circle.exp (lam (b.1 + ev _ b.2)))⁻¹ := by
  have e := H.u b h1 h2
  rw [← ang_eq hh H.real, ← ee1] at e
  have e1 : (cx (ang h F) b : Circle) = (Circle.exp (lam b.1))⁻¹ * y.2 b * Circle.exp (lam (b.1 + ev _ b.2)) := by
    apply Circle.coe_injective
    show ((Circle.exp (ang h F b) : Circle) : ℂ) = _
    rw [e, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, ee1, ee1, ← Complex.exp_neg, neg_mul]
  rw [e1]; group

/-- the plaquettes of a configuration by the curvature of its reference. -/
theorem ref_pl {F : FF M g.N} {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {q : Si (side M h)} {R : ℕ}
    (hu : ∀ b : Bo (side M h), dT b.1 q ≤ R → dT (b.1 + ev _ b.2) q ≤ R → y.2 b = Circle.exp (lam b.1) * cx (ang h F) b * (Circle.exp (lam (b.1 + ev _ b.2)))⁻¹) {p : Pl (side M h)} (hp : pB R q p) (h3 : |cuR (ang h F) p| ≤ 3) :
    Complex.arg (plaqU (cl y.2) p) = cuR (ang h F) p := by
  have c00 : dT p.1 q ≤ R := by simpa using hp 0 0
  have c10 : dT (p.1 + ev _ p.2.1.1) q ≤ R := by simpa using hp 1 0
  have c01 : dT (p.1 + ev _ p.2.1.2) q ≤ R := by simpa using hp 0 1
  have c11 : dT (p.1 + ev _ p.2.1.1 + ev _ p.2.1.2) q ≤ R := by simpa using hp 1 1
  have e : CeP.plC y.2 p = CeP.plC (guC (fun x => Circle.exp (lam x)) (cx (ang h F))) p := by
    unfold CeP.plC
    rw [hu (p.1, p.2.1.1) c00 c10, hu (p.1 + ev _ p.2.1.1, p.2.1.2) c10 c11, hu (p.1 + ev _ p.2.1.2, p.2.1.1) c01 (by rw [show p.1 + ev _ p.2.1.2 + ev _ p.2.1.1 = p.1 + ev _ p.2.1.1 + ev _ p.2.1.2 by abel]; exact c11), hu (p.1, p.2.1.2) c00 c01]
    rfl
  rw [CeP.plC_coe, e, CeP.plC_gauge, plC_cx, arg_exp' h3]

theorem cuR_le {A : Bo (side M h) → ℝ} {c : ℝ} (H : ∀ b, |A b| ≤ c) (p : Pl (side M h)) : |cuR A p| ≤ 4 * c := by
  have h1 := abs_le.1 (H (p.1, p.2.1.1)); have h2 := abs_le.1 (H (p.1 + ev _ p.2.1.1, p.2.1.2))
  have h3 := abs_le.1 (H (p.1 + ev _ p.2.1.2, p.2.1.1)); have h4 := abs_le.1 (H (p.1, p.2.1.2))
  unfold cuR; rw [abs_le]; constructor <;> linarith

variable [LamR]
variable {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {s : Sys (Si (side M g.N))}

/-- the numbers of the data of a family of references. -/
theorem fam_db (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (hs : SysH g.N h gM s) {F : s.Om → FF M g.N} (hF : Rf P.p h s F c) (ω : s.Om) (y₀ : Si (side M h)) : (∀ b, |ang h (F ω) b| ≤ Cd * c) ∧ DB P.p h t (F ω) y₀ (Cd * c) := by
  have h1 := C.hc'; have h2 := C.hCd; have h3 := C.hc; have h4 := k.c₂_le
  exact (Rf_DB C.B C.hd hs h3.le (by nlinarith) hF ω t y₀).2

theorem Cdc_le (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) : 9 * (Cd * c) ≤ 1 := by have := C.hc'; have := c₂_le1 k; linarith

/-- a reference on a ball represents the configuration near every site of the ball, if the plaquettes of the configuration are small there. -/
theorem nr_of (hh : h ≤ g.N) {F : FF M g.N} {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {q y₀ : Si (side M h)} {R : ℕ} (H : P.IsRef h F y lam q R) (hb : ∀ x, dT x y₀ ≤ t → dT x q ≤ R) (hA : ∀ b, |ang h F b| ≤ 3 / 4)
    (hp : ∀ p : Pl (side M h), pB t y₀ p → |Complex.arg (plaqU (cl y.2) p)| ≤ Ω) : Nr P h t Ω F y lam y₀ :=
  ⟨fun x hx => H.z x (hb x hx), fun b h1 h2 => ref_u hh H (hb _ h1) (hb _ h2), fun p hq => by
    rw [← ref_pl (fun b h1 h2 => ref_u hh H (hb _ h1) (hb _ h2)) hq ((cuR_le hA p).trans (by norm_num))]; exact hp p hq⟩

/-- two references of one configuration on a ball: the phases of their folded solutions differ by a number that does not depend on the parameters. -/
theorem two_ref (C : Cm8 P.p k gM cs Cd Cc c₁ g' h t Rc c) (C' : C7 P.p k cs Cd t c c₇ Ω) (hs : SysH g.N h gM s) {F₁ F₂ : s.Om → FF M g.N} (hF₁ : Rf P.p h s F₁ c) (hF₂ : Rf P.p h s F₂ c) {y : s.Om → Yy (side M h)} {lam₁ lam₂ : Si (side M h) → ℝ} {y₀ : Si (side M h)}
    (z1 : ∀ ω x, dT x y₀ ≤ t → (F₁ ω).dat h P.p.x₀ x = (P.p.eps h : ℂ) * Complex.exp (-Complex.I * lam₁ x) * (y ω).1 x) (u1 : ∀ ω, ∀ b : Bo (side M h), dT b.1 y₀ ≤ t → dT (b.1 + ev _ b.2) y₀ ≤ t → (y ω).2 b = Circle.exp (lam₁ b.1) * cx (ang h (F₁ ω)) b * (Circle.exp (lam₁ (b.1 + ev _ b.2)))⁻¹)
    (z2 : ∀ ω x, dT x y₀ ≤ t → (F₂ ω).dat h P.p.x₀ x = (P.p.eps h : ℂ) * Complex.exp (-Complex.I * lam₂ x) * (y ω).1 x) (u2 : ∀ ω, ∀ b : Bo (side M h), dT b.1 y₀ ≤ t → dT (b.1 + ev _ b.2) y₀ ≤ t → (y ω).2 b = Circle.exp (lam₂ b.1) * cx (ang h (F₂ ω)) b * (Circle.exp (lam₂ (b.1 + ev _ b.2)))⁻¹) :
    ∃ ν₀ : Si (side M (h + 1)) → ℝ, ∀ ω (x : Si (side M (h + 1))), bl (n := side M h) x = y₀ → (phs g.N h (foF P.p h t (F₁ ω) y₀).α x).re = (phs g.N h (foF P.p h t (F₂ ω) y₀).α x).re + ν₀ x := by
  by_cases hne : Nonempty s.Om
  swap
  · exact ⟨fun _ => 0, fun ω => absurd ⟨ω⟩ hne⟩
  obtain ⟨ω₀⟩ := hne
  have hCd9 := Cdc_le C
  have hCd0 : 0 ≤ Cd * c := mul_nonneg (by linarith [C.hCd]) C.hc.le
  have d1 := fun ω => fam_db C hs hF₁ ω y₀
  have d2 := fun ω => fam_db C hs hF₂ ω y₀
  set μ : Si (side M h) → ℝ := fun x => lam₁ x - lam₂ x with hμ
  set D : Bo (side M h) → ℝ := fun b => Complex.arg ((Circle.exp (μ (b.1 + ev _ b.2) - μ b.1) : Circle) : ℂ) with hD
  have hDb : ∀ ω (b : Bo (side M h)), dT b.1 y₀ ≤ t → dT (b.1 + ev _ b.2) y₀ ≤ t → ang h (F₁ ω) b = ang h (F₂ ω) b + D b := fun ω b h1 h2 => by
    have e1 := u1 ω b h1 h2
    rw [u2 ω b h1 h2] at e1
    have e2 : Circle.exp (ang h (F₁ ω) b - ang h (F₂ ω) b) = Circle.exp (μ (b.1 + ev _ b.2) - μ b.1) := by
      have e3 : Circle.exp (lam₂ b.1 + ang h (F₂ ω) b - lam₂ (b.1 + ev _ b.2)) = Circle.exp (lam₁ b.1 + ang h (F₁ ω) b - lam₁ (b.1 + ev _ b.2)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, Circle.exp_add, Circle.exp_add, Circle.exp_add, Circle.exp_add, Circle.exp_neg, Circle.exp_neg]; exact e1
      have e4 := congrArg (fun z => z * Circle.exp (lam₁ (b.1 + ev _ b.2) - lam₁ b.1 - ang h (F₂ ω) b)) e3
      simp only [← Circle.exp_add] at e4
      rw [show ang h (F₁ ω) b - ang h (F₂ ω) b = lam₁ b.1 + ang h (F₁ ω) b - lam₁ (b.1 + ev _ b.2) + (lam₁ (b.1 + ev _ b.2) - lam₁ b.1 - ang h (F₂ ω) b) by ring, ← e4]
      congr 1; rw [hμ]; ring
    have a1 := abs_le.1 ((d1 ω).1 b); have a2 := abs_le.1 ((d2 ω).1 b)
    have e5 := arg_exp' (r := ang h (F₁ ω) b - ang h (F₂ ω) b) (by rw [abs_le]; constructor <;> linarith)
    rw [e2] at e5
    rw [hD]; simp only; rw [e5]; ring
  have hcx : cx D = guC (fun x => Circle.exp (-μ x)) (cx fun _ => 0) := by
    funext b
    show Circle.exp (Complex.arg _) = Circle.exp (-μ b.1) * Circle.exp 0 * (Circle.exp (-μ (b.1 + ev _ b.2)))⁻¹
    rw [exp_arg, ← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_add]; congr 1; ring
  have hcu : ∀ p : Pl (side M h), pB t y₀ p → |cuR D p| ≤ 0 := fun p hp => by
    have e1 : Circle.exp (cuR D p) = 1 := by
      rw [← plC_cx, hcx, CeP.plC_gauge, plC_cx]
      rw [show cuR (fun _ : Bo (side M h) => (0 : ℝ)) p = 0 by unfold cuR; ring, Circle.exp_zero]
    have c00 : dT p.1 y₀ ≤ t := by simpa using hp 0 0
    have c10 : dT (p.1 + ev _ p.2.1.1) y₀ ≤ t := by simpa using hp 1 0
    have c01 : dT (p.1 + ev _ p.2.1.2) y₀ ≤ t := by simpa using hp 0 1
    have c11 : dT (p.1 + ev _ p.2.1.1 + ev _ p.2.1.2) y₀ ≤ t := by simpa using hp 1 1
    have k1 := hDb ω₀ (p.1, p.2.1.1) c00 c10
    have k2 := hDb ω₀ (p.1 + ev _ p.2.1.1, p.2.1.2) c10 c11
    have k3 := hDb ω₀ (p.1 + ev _ p.2.1.2, p.2.1.1) c01 (by show dT (p.1 + ev _ p.2.1.2 + ev _ p.2.1.1) y₀ ≤ t; rw [show p.1 + ev _ p.2.1.2 + ev _ p.2.1.1 = p.1 + ev _ p.2.1.1 + ev _ p.2.1.2 by abel]; exact c11)
    have k4 := hDb ω₀ (p.1, p.2.1.2) c00 c01
    have e2 : cuR D p = cuR (ang h (F₁ ω₀)) p - cuR (ang h (F₂ ω₀)) p := by unfold cuR; linarith
    have a1 := abs_le.1 (cuR_le (d1 ω₀).1 p); have a2 := abs_le.1 (cuR_le (d2 ω₀).1 p)
    have e3 := arg_exp' (r := cuR D p) (by rw [e2, abs_le]; constructor <;> linarith)
    rw [e1, Circle.coe_one, Complex.arg_one] at e3
    rw [← e3, abs_zero]
  set R := radR D y₀ with hR
  have hDR : ∀ b : Bo (side M h), dT b.1 y₀ ≤ t → dT (b.1 + ev _ b.2) y₀ ≤ t → D b = R (b.1 + ev _ b.2) - R b.1 := fun b h1 h2 => by
    have e1 := radR_small C.hn le_rfl D y₀ hcu b h1 h2
    rw [mul_zero] at e1
    have e2 := abs_nonpos_iff.1 e1
    unfold gd at e2; rw [← hR] at e2; linarith
  have hexp : ∀ x, Circle.exp (R x) = Circle.exp (μ x - μ y₀) := fun x => by
    rw [hR, ← radG_cx, hcx, CeP.radG_gauge, radG_cx, ← Circle.exp_neg]
    have e0 : radR (fun _ : Bo (side M h) => (0 : ℝ)) y₀ x = 0 := by
      have := radR_smul 0 (fun _ : Bo (side M h) => (0 : ℝ)) y₀ x
      simpa using this
    rw [e0, ← Circle.exp_add, ← Circle.exp_add]; congr 1; ring
  set l : Si (side M h) → ℝ := fun x => R x + μ y₀ with hl
  have hdat : ∀ ω x, dT x y₀ ≤ t → (F₁ ω).dat h P.p.x₀ x = Complex.exp (-Complex.I * l x) * (F₂ ω).dat h P.p.x₀ x := fun ω x hx => by
    rw [z1 ω x hx, z2 ω x hx]
    have e1 : Complex.exp (-Complex.I * (lam₁ x : ℂ)) = Complex.exp (-Complex.I * l x) * Complex.exp (-Complex.I * lam₂ x) := by
      have e2 : Circle.exp (-lam₁ x) = Circle.exp (-l x) * Circle.exp (-lam₂ x) := by
        have e3 : Circle.exp (l x) = Circle.exp (μ x) := by rw [hl]; simp only; rw [Circle.exp_add, hexp, ← Circle.exp_add]; congr 1; ring
        rw [Circle.exp_neg (l x), e3, ← Circle.exp_neg, ← Circle.exp_add]; congr 1; rw [hμ]; ring
      have e4 := congrArg (fun z : Circle => (z : ℂ)) e2
      simp only [Circle.coe_mul, ee1] at e4
      push_cast at e4
      convert e4 using 2 <;> ring_nf
    rw [e1]; ring
  have h7 : 0 ≤ c₇ := hCd0.trans C'.hτc
  have hCm := k.Cm_le
  have hx7 : P.p.x₀ * 5 ^ (g.N - h) ≤ k.Cm * c₇ := C.hxc.trans ((le_mul_of_one_le_left C.hc.le C.hCd).trans (C'.hτc.trans (le_mul_of_one_le_left h7 hCm)))
  obtain ⟨L, l1, l2⟩ := lab_gauge C.B (c := k.Cm * c₇) (by positivity) C'.hcs hx7 fun x => l (fold t y₀ x)
  refine ⟨fun x => (AlP.Mn g.N (h + 1) (fun x => (L x : ℂ)) x).re - l (fold t y₀ y₀), fun ω x hx => ?_⟩
  have hc2 : Cd * c ≤ k.c₂ := C'.hτc.trans C'.hc
  obtain ⟨f1, f2, -⟩ := foF_spec C.B C.ht C.hn hCd0 hc2 (d1 ω).2
  obtain ⟨g1, g2, -⟩ := foF_spec C.B C.ht C.hn hCd0 hc2 (d2 ω).2
  have hle := mul_le_mul_of_nonneg_left C'.hτc (zero_le_one.trans hCm)
  have key := l2 _ _ g1 f1 (MiP.FBd.mono' g2 hle) (MiP.FBd.mono' f2 hle) (fun y' => by
      have hf := CeP.fold_ball C.hn y₀ y'
      refine ⟨hdat ω _ hf, ?_⟩
      show (starRingEnd ℂ) ((F₁ ω).dat h P.p.x₀ (fold t y₀ y')) = _ * (starRingEnd ℂ) ((F₂ ω).dat h P.p.x₀ (fold t y₀ y'))
      rw [hdat ω _ hf, map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]) (fun b => by
      have e1 : foldA t y₀ (cx (ang h (F₁ ω))) = foldA t y₀ (cx (gd (ang h (F₂ ω)) fun x => -l x)) := foldA_cg C.hn C.ht y₀ fun b h1 h2 => by
        rw [hDb ω b h1 h2, hDR b h1 h2]; unfold gd; rw [hl]; ring
      rw [e1, foldA_gd C.hn y₀ (ang h (F₂ ω)) (fun x => -l x) (fun b h1 h2 => ⟨((d2 ω).1 b).trans (by linarith), by
        have e2 : gd (ang h (F₂ ω)) (fun x => -l x) b = ang h (F₁ ω) b := by rw [hDb ω b h1 h2, hDR b h1 h2]; unfold gd; rw [hl]; ring
        rw [e2]; exact ((d1 ω).1 b).trans (by linarith)⟩) b, ← Complex.ofReal_add]
      congr 1; ring)
  rw [key]
  show (phs g.N h ((foF P.p h t (F₂ ω) y₀).α + AlP.gr fun x => (L x : ℂ)) x).re = _
  rw [phs_gt C.B.hh, hx, l1, Complex.add_re, Complex.sub_re, Complex.ofReal_re]

end
end AdS
end PaperLean

/-! # Part 17: the reference of the next height in a ball that meets a live site -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}
variable [LamR]
variable {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {s : Sys (Si (side M g.N))}

/-- `F` represents `y` in the gauge `lam` on the ball. -/
def Rp (P : RPar g) (h t : ℕ) (F : FF M g.N) (y : Yy (side M h)) (lam : Si (side M h) → ℝ) (y₀ : Si (side M h)) : Prop :=
  (∀ x, dT x y₀ ≤ t → F.dat h P.p.x₀ x = (P.p.eps h : ℂ) * Complex.exp (-Complex.I * lam x) * y.1 x) ∧
    ∀ b : Bo (side M h), dT b.1 y₀ ≤ t → dT (b.1 + ev _ b.2) y₀ ≤ t → y.2 b = Circle.exp (lam b.1) * cx (ang h F) b * (Circle.exp (lam (b.1 + ev _ b.2)))⁻¹

theorem Rp_of (hh : h ≤ g.N) {F : FF M g.N} {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {q y₀ : Si (side M h)} {R : ℕ} (H : P.IsRef h F y lam q R) (hb : ∀ x, dT x y₀ ≤ t → dT x q ≤ R) : Rp P h t F y lam y₀ :=
  ⟨fun x hx => H.z x (hb x hx), fun b h1 h2 => ref_u hh H (hb _ h1) (hb _ h2)⟩

theorem Rp_agr {F : FF M g.N} {y y' : Yy (side M h)} {lam : Si (side M h) → ℝ} {y₀ : Si (side M h)} (H : Rp P h t F y lam y₀) (hy : ∀ x, dT x y₀ ≤ t → y.1 x = y'.1 x) (hy2 : ∀ b : Bo (side M h), dT b.1 y₀ ≤ t → dT (b.1 + ev _ b.2) y₀ ≤ t → y.2 b = y'.2 b) : Rp P h t F y' lam y₀ :=
  ⟨fun x hx => by rw [← hy x hx]; exact H.1 x hx, fun b h1 h2 => by rw [← hy2 b h1 h2]; exact H.2 b h1 h2⟩

/-- where the configuration does not depend on the parameters the folded solution does not. -/
theorem foF_const (hn : 4 * t + 4 ≤ side M h) (ht : 1 ≤ t) {F F' : FF M g.N} {y y' : Yy (side M h)} {lam : Si (side M h) → ℝ} {y₀ : Si (side M h)} (H : Rp P h t F y lam y₀) (H' : Rp P h t F' y' lam y₀)
    (hA : ∀ b, |ang h F b| ≤ 3) (hA' : ∀ b, |ang h F' b| ≤ 3) (hy : ∀ x, dT x y₀ ≤ t → agr y y' x) : foF P.p h t F y₀ = foF P.p h t F' y₀ := by
  have e1 : (fun x => F.dat h P.p.x₀ (fold t y₀ x)) = fun x => F'.dat h P.p.x₀ (fold t y₀ x) := funext fun x => by
    have hf := CeP.fold_ball hn y₀ x
    rw [H.1 _ hf, H'.1 _ hf, (hy _ hf).1]
  have e2 : foldA t y₀ (cx (ang h F)) = foldA t y₀ (cx (ang h F')) := foldA_cg hn ht y₀ fun b h1 h2 => by
    have a1 := H.2 b h1 h2
    rw [(hy _ h1).2 b.2, H'.2 b h1 h2, mul_left_inj, mul_right_inj] at a1
    have a2 := arg_exp' (hA b); have a3 := arg_exp' (hA' b)
    rw [← a2, ← a3]; exact congrArg (fun z : Circle => Complex.arg (z : ℂ)) a1.symm
  unfold foF; rw [e1, e2]

/-- the references of a configuration at the height `h` (condition (A3) for one state). -/
def A3h (P : RPar g) (K : ℝ) (h : ℕ) (s : Sys (Si (side M g.N))) (σ : Fam g) (y : s.Om → Yy (side M h)) (c : ℝ) : Prop :=
  ∀ q, (∀ x, dT x q ≤ P.rh h → x ∉ dpS σ h) → ∃ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), FBd g.N h s F c ∧
    (∀ ω (p : Pl (side M g.N)), dT (prj g.N h p.1) q ≤ P.rh h / 2 → ‖cur (F ω).α p‖ ≤ P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h)) ∧ ∀ ω, P.IsRef h (F ω) (y ω) lam q (P.rh h)

/-- the numbers of one step. -/
structure Nm (P : RPar g) (k : MinC) (gM cs Cd Cc c₁ g' K : ℝ) (h Rc : ℕ) (c τ₀ : ℝ) : Prop where
  C : Cm8 P.p k gM cs Cd Cc c₁ g' h (P.s h) Rc c
  C' : C7 P.p k cs Cd (P.s h) c P.c₇ (P.Omg K h)
  hg4 : 70 * g' ≤ 1
  T0 : 0 ≤ K ^ 2 * P.pk (h + 1)
  τ0 : 0 ≤ τ₀
  hσ : tauD k gM Cd Cc c Rc (6 * (P.p.ek h * (K ^ 2 * P.pk (h + 1))) + 10 * τ₀) ≤ k.c₁
  hσn : tauD k gM Cd Cc c Rc (6 * (P.p.ek h * (3 * (K ^ 2 * P.pk (h + 1))))) ≤ k.c₁
  hL2 : 200 * (P.p.ek h * (3 * (K ^ 2 * P.pk (h + 1)))) ≤ 1

/-- the gauge function of a step for one state: 1 at the held sites; at the live sites it removes the phases of every reference up to a number. -/
def GmOK (P : RPar g) (h : ℕ) (c : ℝ) (s : Sys (Si (side M g.N))) (H : Finset (Si (side M (h + 1)))) (y : s.Om → Yy (side M h)) (gam : s.Om → Si (side M (h + 1)) → Circle) : Prop :=
  (∀ ω, ∀ x ∈ H, gam ω x = 1) ∧ ∀ x, x ∉ H → ∀ (F : s.Om → FF M g.N) (lam : Si (side M h) → ℝ), Rf P.p h s F c → (∀ ω, Rp P h (P.s h) (F ω) (y ω) lam (bl (n := side M h) x)) →
    ∃ ν₀ : ℝ, ∀ ω, gam ω x = Circle.exp (-((phs g.N h (foF P.p h (P.s h) (F ω) (bl (n := side M h) x)).α x).re + ν₀))

/-- sites near a live site: the ball of the coarse site misses the deep sites; the held sites are away from the violated elements. -/
theorem near_live (G : Gd P k gM cs) (hh : h < g.N) {σ : Fam g} {x z : Si (side M (h + 1))} (hz : z ∉ HO σ h) (hd : dT z x ≤ 3 * P.rh (h + 1)) : (∀ v, dT v (bl (n := side M h) x) ≤ P.rh h → v ∉ dpS σ h) ∧ x ∉ layA σ h 2 := by
  have hb := G.big h hh
  have hm := G.mono h
  constructor
  · intro v hv hv'
    have e : dpS σ h = deepS σ h := by
      cases h with
      | zero => exact if_pos hh
      | succ h => exact if_pos hh
    rw [e] at hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
    have a1 := GeP.far_lay (G.pav h hh) hz (j := 1) (by norm_num) hu
    have a2 : dT (M := side M (h + 1)) u x ≤ 5 * dT (bl (n := side M h) u) (bl (n := side M h) x) + 4 := GeP.dT_up (n := side M h) u x
    have a3 := MiP.dT_tri z x u
    rw [MiP.dT_comm x u] at a3
    omega
  · intro hx
    have a1 := GeP.far_lay (G.pav h hh) hz (j := 2) (by norm_num) hx
    omega

theorem OKw_one {K : ℝ} {σ : Fam g} {w : Wd M} {y : Yy (side M h)} (hh : h < g.N) (H : P.OKw K σ w (g.N - h) h y) : ∀ x ∈ HO σ h, x ∉ layA σ h 2 → P.p.labLe h (P.s h) P.c₇ (K ^ 2 * P.pk (h + 1)) (P.cn h σ y w 0) y x := by
  obtain ⟨n, hn⟩ : ∃ n, g.N - h = n + 1 := ⟨g.N - h - 1, by omega⟩
  rw [hn] at H
  exact fun x hx hx2 => (H.1 x hx hx2).2

/-- **the reference of the next height in a ball that meets a live site**, from a reference at the coarse site. -/
theorem refLive (hL : EffLin) (hC : EffCen) (F3 : MinF3 P.p.δ P.p.Mc gM k) (G : Gd P k gM cs) (hh : h < g.N) {K τ₀ : ℝ} (Nn : Nm P k gM cs Cd Cc c₁ g' K h Rc c τ₀) (hs : SysH g.N (h + 1) g' s) {σ : Fam g} {w : Wd M} {y : s.Om → Yy (side M h)}
    (A3 : ∃ c' : ℝ, 0 ≤ c' ∧ c' ≤ c ∧ A3h P K h s σ y c') (A2 : ∀ ω ω' x, (∃ z ∈ RR σ h, dT x z ≤ 4 * P.rh h) → agr (y ω) (y ω') x) (A4 : ∀ ω, P.OKw K σ w (g.N - h) h (y ω))
    {S : Lb (side M h) → ℝ} (hS : ∀ u, |S u| ≤ K ^ 2 * P.pk (h + 1) / 8) {lab : s.Om → Lb (side M h) → ℝ} (hlab : ∀ ω u, |lab ω u| ≤ 2 * (K ^ 2 * P.pk (h + 1)))
    (hD : DBd g.N (h + 1) s (fun ω => dsZ (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsZ' (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsB (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) τ₀)
    {gam : s.Om → Si (side M (h + 1)) → Circle} (hgam : GmOK P h c s (HO σ h) y gam) {q z : Si (side M (h + 1))} (hz : z ∉ HO σ h) (hzq : dT z q ≤ P.rh (h + 1))
    {lam : Si (side M h) → ℝ} {F : s.Om → FF M g.N} (hF : Rf P.p h s F c) (hR : ∀ ω, P.IsRef h (F ω) (y ω) lam (bl (n := side M h) q) (P.rh h)) :
    ∃ (lam₁ : Si (side M (h + 1)) → ℝ) (F₁ : s.Om → FF M g.N), FBd g.N (h + 1) s F₁ (c / 5 + k.Cm * tauD k gM Cd Cc c Rc (6 * (P.p.ek h * (K ^ 2 * P.pk (h + 1))) + 10 * τ₀)) ∧
      (∀ ω, P.IsRef (h + 1) (F₁ ω) (gY (gam ω) (P.cn h σ (y ω) w fun u => S u + lab ω u)) lam₁ q (P.rh (h + 1))) ∧
      ∀ ω, FCl g.N (h + 1) (SysPt _) (fun _ => F₁ ω) (fun _ => F ω) (k.Cm * tauD k gM Cd Cc c Rc (6 * (P.p.ek h * (3 * (K ^ 2 * P.pk (h + 1)))))) := by
  have C := Nn.C
  have B := C.B
  have hsM : SysH g.N h gM s := CoP.sys_mono (sysH_up hh C.hg' hs) (by linarith [C.hg2, B.hg])
  have h1 := G.s2 h hh; have h1' := G.s3 h hh; have h2 := G.r3 h hh; have h3 := G.big h hh; have h4 := G.mono h
  have hCd9 := Cdc_le C
  have hang : ∀ ω b, |ang h (F ω) b| ≤ Cd * c := fun ω => (fam_db C hsM hF ω (bl (n := side M h) q)).1
  set T : ℝ := K ^ 2 * P.pk (h + 1) with hT
  have hT0 : 0 ≤ T := Nn.T0
  have hek := (ek_pos (P := P) (h := h) B.e_pos).le
  -- sites near the ball
  have hnear : ∀ x : Si (side M (h + 1)), dT x q ≤ P.rh (h + 1) + 8 → dT z x ≤ 3 * P.rh (h + 1) := fun x hx => by
    have := MiP.dT_tri z q x; rw [MiP.dT_comm q x] at this; omega
  have hblq : ∀ x : Si (side M (h + 1)), dT x q ≤ P.rh (h + 1) + 8 → ∀ v, dT v (bl (n := side M h) x) ≤ P.s h → dT v (bl (n := side M h) q) ≤ P.rh h := fun x hx v hv => by
    have a1 := dT_blk1 (h := h) (m := P.rh (h + 1) / 5 + 3) (z := x) (z' := q) (by omega)
    have a2 := MiP.dT_tri v (bl (n := side M h) x) (bl (n := side M h) q)
    omega
  have hpl : ∀ ω, ∀ x : Si (side M (h + 1)), dT x q ≤ P.rh (h + 1) + 8 → ∀ p : Pl (side M h), pB (P.s h) (bl (n := side M h) x) p → |Complex.arg (plaqU (cl (y ω).2) p)| ≤ P.Omg K h := fun ω x hx p hp => by
    obtain ⟨c', c0, c1', A3⟩ := A3
    obtain ⟨lx, Fx, b1, b2, b3⟩ := A3 (bl (n := side M h) x) (near_live G hh hz (hnear x hx)).1
    have hFx : Rf P.p h s Fx c := ⟨fun ω => (b3 ω).crit, fun ω => (b3 ω).real, MiP.FBd.mono' b1 c1'⟩
    have ha := (fam_db C hsM hFx ω (bl (n := side M h) q)).1
    have hin : ∀ v, dT v (bl (n := side M h) x) ≤ P.s h → dT v (bl (n := side M h) x) ≤ P.rh h := fun v hv => by omega
    rw [ref_pl (fun b h1 h2 => ref_u hh.le (b3 ω) (hin _ h1) (hin _ h2)) hp ((cuR_le ha p).trans (by linarith))]
    refine cu_avg hh.le p fun p' hp' => b2 ω p' ?_
    have a1 : dT p.1 (bl (n := side M h) x) ≤ P.s h := by simpa using hp 0 0
    have a2 := MiP.dT_tri (prj g.N h p'.1) p.1 (bl (n := side M h) x)
    omega
  have hNr : ∀ ω, ∀ x : Si (side M (h + 1)), dT x q ≤ P.rh (h + 1) + 8 → Nr P h (P.s h) (P.Omg K h) (F ω) (y ω) lam (bl (n := side M h) x) := fun ω x hx =>
    nr_of hh.le (hR ω) (hblq x hx) (fun b => (hang ω b).trans (by linarith)) (hpl ω x hx)
  have hRp : ∀ ω, ∀ x : Si (side M (h + 1)), dT x q ≤ P.rh (h + 1) + 8 → Rp P h (P.s h) (F ω) (y ω) lam (bl (n := side M h) x) := fun ω x hx => ⟨(hNr ω x hx).z, (hNr ω x hx).u⟩
  -- the configuration near a held site does not depend on the parameters
  have hcst : ∀ x ∈ HO σ h, ∀ ω ω' v, dT v (bl (n := side M h) x) ≤ P.s h → agr (y ω) (y ω') v := fun x hx ω ω' v hv =>
    A2 ω ω' v ⟨_, by rw [GeP.RR_image σ hh]; exact Finset.mem_image_of_mem _ hx, by omega⟩
  -- the gauge function
  have hν : ∀ x : Si (side M (h + 1)), dT x q ≤ P.rh (h + 1) → ∃ ν₀ : ℝ, ∀ ω, gam ω x = Circle.exp (-((phs g.N h (foF P.p h (P.s h) (F ω) (bl (n := side M h) x)).α x).re + ν₀)) := fun x hx => by
    by_cases hxH : x ∈ HO σ h
    · by_cases hne : Nonempty s.Om
      · obtain ⟨ω₀⟩ := hne
        refine ⟨-(phs g.N h (foF P.p h (P.s h) (F ω₀) (bl (n := side M h) x)).α x).re, fun ω => ?_⟩
        rw [hgam.1 ω x hxH, foF_const C.hn C.ht (hRp ω x (by omega)) (hRp ω₀ x (by omega)) (fun b => (hang ω b).trans (by linarith)) (fun b => (hang ω₀ b).trans (by linarith)) (hcst x hxH ω ω₀)]
        rw [add_neg_cancel, neg_zero, Circle.exp_zero]
      · exact ⟨0, fun ω => absurd ⟨ω⟩ hne⟩
    · exact hgam.2 x hxH F lam hF fun ω => hRp ω x (by omega)
  set ν : Si (side M (h + 1)) → ℝ := fun x => if hx : dT x q ≤ P.rh (h + 1) then (hν x hx).choose else 0 with hνd
  -- the labels
  have hheld : ∀ u : Lb (side M h), dT (cbL u) q ≤ P.rh (h + 1) + 8 → cbL u ∈ HO σ h → ∀ ω, |heldL P h w (y ω) u| ≤ T := fun u hu huH ω =>
    heldL_le B.e_pos σ (y ω) w 0 huH (OKw_one hh (A4 ω) _ huH (near_live G hh hz (hnear _ hu)).2)
  have hLc : ∀ u : Lb (side M h), dT (cbL u) q ≤ P.rh (h + 1) + 8 → ∃ c₀ : ℝ, |c₀| ≤ T ∧ ∀ ω, Lcs P h (HO σ h) w S (y ω) u = c₀ := fun u hu => by
    by_cases huH : cbL u ∈ HO σ h
    · by_cases hne : Nonempty s.Om
      · obtain ⟨ω₀⟩ := hne
        refine ⟨heldL P h w (y ω₀) u, hheld u hu huH ω₀, fun ω => ?_⟩
        unfold Lcs; rw [if_pos huH]
        obtain ⟨-, a2, a3⟩ := ca_loc G hh (y ω) (y ω₀) (bl (n := side M h) (cbL u)) (hcst _ huH ω ω₀)
        rcases u with ⟨x, j⟩ | b
        · show (if j = 0 then ((w h).1 x - P.p.zc h (P.s h) P.c₇ (y ω) x).re else ((w h).1 x - P.p.zc h (P.s h) P.c₇ (y ω) x).im) = if j = 0 then ((w h).1 x - P.p.zc h (P.s h) P.c₇ (y ω₀) x).re else ((w h).1 x - P.p.zc h (P.s h) P.c₇ (y ω₀) x).im
          rw [a2 x rfl]
        · show (Complex.arg ((Circle.exp ((w h).2 b) : Circle) : ℂ) - P.p.tc h (P.s h) P.c₇ (y ω) b) / P.p.ek h = (Complex.arg ((Circle.exp ((w h).2 b) : Circle) : ℂ) - P.p.tc h (P.s h) P.c₇ (y ω₀) b) / P.p.ek h
          rw [a3 b rfl]
      · exact ⟨0, by rw [abs_zero]; exact hT0, fun ω => absurd ⟨ω⟩ hne⟩
    · exact ⟨S u, (hS u).trans (by linarith), fun ω => if_neg huH⟩
  have hLv : ∀ ω u, |liv (HO σ h) (lab ω) u| ≤ 2 * T := fun ω u => by
    unfold liv; split_ifs
    · rw [abs_zero]; linarith
    · exact hlab ω u
  have hLt : ∀ ω, ∀ u : Lb (side M h), dT (cbL u) q ≤ P.rh (h + 1) + 8 → |Ltt P h (HO σ h) w S (lab ω) (y ω) u| ≤ 3 * T := fun ω u hu => by
    obtain ⟨c₀, a1, a2⟩ := hLc u hu
    unfold Ltt; rw [a2 ω]
    exact (abs_add_le _ _).trans (by linarith [hLv ω u])
  have hW : ∀ ω, Nw P h (P.s h) P.c₇ (F ω) (y ω) q (P.rh (h + 1)) (Ltt P h (HO σ h) w S (lab ω) (y ω)) ν (gY (gam ω) (P.cn h σ (y ω) w fun u => S u + lab ω u)) (gam ω) := fun ω => by
    obtain ⟨a1, a2⟩ := cn_L (P := P) (h := h) B.e_pos σ (y ω) w S (lab ω)
    refine ⟨fun x _ => congrArg (fun v => (gam ω x : ℂ) * v) (a1 x), fun b _ _ => ?_, fun x hx => ?_, fun x b' hx hd => ?_⟩
    · show gam ω b.1 * (P.cn h σ (y ω) w fun u => S u + lab ω u).2 b * (gam ω (b.1 + ev _ b.2))⁻¹ = _
      rw [a2]
    · rw [hνd]; simp only; rw [dif_pos hx]; exact (hν x hx).choose_spec ω
    · have a3 := hLt ω (Sum.inr b') (by
        rcases hd with e | e
        · have hx' : dT b'.1.1 q ≤ P.rh (h + 1) := e ▸ hx
          exact hx'.trans (Nat.le_add_right _ _)
        · exact tri8 e hx)
      rw [abs_mul, abs_of_nonneg hek]
      have a4 := mul_le_mul_of_nonneg_left a3 hek
      linarith [Nn.hL2]
  have hl1 : LBd P.p h s (fun ω => Ltt P h (HO σ h) w S (lab ω) (y ω)) q (P.rh (h + 1)) (6 * (P.p.ek h * T) + 10 * τ₀) := by
    refine LBd_add (LBd_const (P := P) B.e_pos hT0 hLc) fun x _ => ?_
    have a1 := liv_DBd hh C.hg' Nn.hg4 hs Nn.τ0 hD (HO σ h)
    exact ⟨a1.ζ_le x, a1.ζ'_le x, fun μ _ => a1.a_le x μ⟩
  obtain ⟨F₁, f1, f2, f3⟩ := coreStep hL hC F3 C Nn.C' hs hF hNr hW (by have := Nn.τ0; positivity) hl1 Nn.hσ
  refine ⟨_, F₁, f1, f2, fun ω => f3 ω _ (by positivity) Nn.hσn (LBd_const (P := P) (L := fun _ => Ltt P h (HO σ h) w S (lab ω) (y ω)) B.e_pos (by positivity) fun u hu => ⟨_, hLt ω u hu, fun _ => rfl⟩)⟩

end
end AdS
end PaperLean

/-! # Part 18: the reference of the next height in a ball of held sites -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

section
variable {n : ℕ} [NeZero n]

theorem line_blk (y : Si n) (t : Offs) (μ : Fin 3) (j : ℕ) (hj : j < 5) : bl (pt y t + j • ev (5 * n) μ) = y ∨ bl (pt y t + j • ev (5 * n) μ) = y + ev n μ := by
  have h1 := (t μ).2
  rcases Nat.lt_or_ge ((t μ : ℕ) + j) 5 with h | h
  · left; rw [AvP.pt_step y t μ j h, AvP.bl_pt]
  · right; rw [AvP.pt_step' y t μ j h (by omega), AvP.bl_pt]

/-- a link of a step reads the raw links of its two blocks. -/
theorem fib_cg2 {v v' : Bo n → Circle} {u u' : Bo (5 * n) → Circle} (b : Bo (5 * n)) (hv : (off b.1 b.2 : ℕ) = 4 → v (bl b.1, b.2) = v' (bl b.1, b.2))
    (hu : ∀ b' : Bo (5 * n), bl b'.1 = bl b.1 ∨ bl b'.1 = bl (b.1 + ev _ b.2) → u b' = u' b') : fib v u b = fib v' u' b := by
  have hs : ∀ b' : Bo (5 * n), (bl b'.1 = bl b.1 ∨ bl b'.1 = bl (b.1 + ev _ b.2)) → setT u b' = setT u' b' := fun b' hb' => by unfold setT; rw [hu b' hb']
  have h0 := hs b (Or.inl rfl)
  by_cases hb : (off b.1 b.2 : ℕ) = 4
  · rw [AvP.fib_face _ _ hb, AvP.fib_face _ _ hb, hv hb, h0]
    congr 3
    apply Circle.coe_injective
    rw [AvP.avuC_coe, AvP.avuC_coe]
    have hr : ∀ t : Offs, run (cl (setT u)) (pt (bl b.1) t) b.2 5 = run (cl (setT u')) (pt (bl b.1) t) b.2 5 := fun t => run_cg _ _ _ fun j hj => by
      exact congrArg (fun z : Circle => (z : ℂ)) (hs (pt (bl b.1) t + j • ev (5 * n) b.2, b.2) ((line_blk (bl b.1) t b.2 j hj).imp id fun e => e.trans (AvP.bl_face b.1 b.2 hb).symm))
    have h1 : ∀ y t, trans (cl (setT u)) y t = 1 := AvP.axial_setT u
    have h2 : ∀ y t, trans (cl (setT u')) y t = 1 := AvP.axial_setT u'
    have hc : run (cl (setT u)) (corner (bl b.1)) b.2 5 = run (cl (setT u')) (corner (bl b.1)) b.2 5 := hr fun _ => 0
    have hl : ∀ t : Offs, loop (cl (setT u)) (bl b.1, b.2) t = loop (cl (setT u')) (bl b.1, b.2) t := fun t => by
      unfold loop
      show trans (cl (setT u)) (bl b.1) t * run (cl (setT u)) (pt (bl b.1) t) b.2 5 * (trans (cl (setT u)) (bl b.1 + ev n b.2) t)⁻¹ * (run (cl (setT u)) (corner (bl b.1)) b.2 5)⁻¹ =
        trans (cl (setT u')) (bl b.1) t * run (cl (setT u')) (pt (bl b.1) t) b.2 5 * (trans (cl (setT u')) (bl b.1 + ev n b.2) t)⁻¹ * (run (cl (setT u')) (corner (bl b.1)) b.2 5)⁻¹
      rw [h1, h1, h2, h2, hr t, hc]
    show run (cl (setT u)) (corner (bl b.1)) b.2 5 * Complex.exp ((1 / 125 : ℂ) * ∑ t : Offs, lnb (loop (cl (setT u)) (bl b.1, b.2) t)) =
      run (cl (setT u')) (corner (bl b.1)) b.2 5 * Complex.exp ((1 / 125 : ℂ) * ∑ t : Offs, lnb (loop (cl (setT u')) (bl b.1, b.2) t))
    rw [hc, Finset.sum_congr rfl fun t _ => congrArg lnb (hl t)]
  · rw [AvP.fib_in _ _ hb, AvP.fib_in _ _ hb, h0]

end

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}
variable [LamR]
variable {k : MinC} {gM cs : ℝ} {s : Sys (Si (side M g.N))}

/-- the bond between two held blocks: neither the parameters nor the labels are read. -/
theorem cn_bond {σ : Fam g} {w : Wd M} {y y' : Yy (side M h)} {l l' : Lb (side M h) → ℝ} {b : Bo (side M (h + 1))} (h1 : b.1 ∈ HO σ h) (h2 : b.1 + ev _ b.2 ∈ HO σ h) (hy : agr y y' (bl (n := side M h) b.1)) :
    (P.cn h σ y w l).2 b = (P.cn h σ y' w l').2 b := by
  show fib (n := side M h) y.2 (lnk fun b => if b.1.1 ∈ HO σ h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * l (Sum.inr b)) b = fib (n := side M h) y'.2 (lnk fun b => if b.1.1 ∈ HO σ h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y' b + P.p.ek h * l' (Sum.inr b)) b
  refine fib_cg2 (n := side M h) b (fun _ => hy.2 b.2) fun b' hb' => ?_
  have hH : b'.1 ∈ HO σ h := by
    rcases hb' with e | e
    · exact (GeP.HO_blk σ h b'.1 b.1 e).2 h1
    · exact (GeP.HO_blk σ h _ _ e).2 h2
  unfold lnk
  by_cases hf : b' ∉ treeB (side M h) ∧ b' ∉ fcB (side M h)
  · rw [dif_pos hf, dif_pos hf]
    exact congrArg Circle.exp ((if_pos hH).trans (if_pos hH).symm)
  · rw [dif_neg hf, dif_neg hf]

/-- outside the deep sites the violated elements and the older removed set are not met. -/
theorem not_ex {K : ℝ} {σ : Fam g} (hh : h < g.N) {e : El (side M h)} (H : ∀ x ∈ ste e, x ∉ dpS σ (h + 1)) :
    ¬ (if h + 1 < g.N then ¬ Disjoint (ste e) (dpS σ (h + 1)) else e ∈ ((Str.joinF σ).t h).1 ∨ ¬ Disjoint (ste e) (RR σ (h + 1))) := by
  split_ifs with h1
  · rw [not_not]; exact Finset.disjoint_left.2 H
  · have e1 : dpS σ (h + 1) = layA σ h 1 := if_neg h1
    rw [e1] at H
    rintro (h2 | h2)
    · obtain ⟨x, hx⟩ := ste_ne e
      refine H x hx ((GeP.mem_layA σ h 1 x).2 ?_)
      exact ThP.sub_dil _ 1 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, h2, Finset.mem_image_of_mem _ hx⟩))
    · obtain ⟨x, hx, hx2⟩ := Finset.not_disjoint_iff.1 h2
      exact H x hx ((GeP.mem_layA σ h 1 x).2 (ThP.dil_le _ zero_le_one _ ((GeP.mem_layA σ h 0 x).1 (GeP.RR_lay σ h hx2))))

theorem cndX_le {i : ℕ} (he : 0 < P.p.e₀) {T : ℝ} (hT : 0 ≤ T) {Y : Yy (side M i)} {x : Si (side M i)} (H : P.p.cndX i T Y x) (hx : 0 ≤ P.p.xh i) : P.p.eh i * ‖Y.1 x‖ ≤ P.p.xh i + Real.sqrt (P.p.eh i) * T := by
  have he' : 0 < P.p.eh i := by unfold Par.eh; positivity
  have h0 := Real.sqrt_pos.2 he'
  have h1 := Real.mul_self_sqrt he'.le
  unfold Par.cndX at H
  split_ifs at H with h2
  · have h3 : 0 < P.p.xh i := h0.trans_le h2
    have h4 : |‖Y.1 x‖ - P.p.xh i / P.p.eh i| ≤ T / Real.sqrt (P.p.eh i) := by
      rw [le_div_iff₀ h0, mul_comm]; exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans H
    have h5 := (abs_le.1 h4).2
    have h6 := mul_le_mul_of_nonneg_left h5 he'.le
    have h7 : P.p.eh i * (P.p.xh i / P.p.eh i) = P.p.xh i := mul_div_cancel₀ _ he'.ne'
    have h8 : P.p.eh i * (T / Real.sqrt (P.p.eh i)) = Real.sqrt (P.p.eh i) * T := by
      rw [mul_div_assoc', div_eq_iff h0.ne']; linear_combination (-T) * h1
    rw [mul_sub, h7, h8] at h6; linarith
  · have h3 := mul_le_mul_of_nonneg_left H h0.le
    rw [← mul_assoc, h1] at h3; linarith

/-- the numbers of a ball of held sites. -/
structure Nh (P : RPar g) (k : MinC) (K : ℝ) (h : ℕ) : Prop where
  T0 : 0 ≤ K ^ 4 * P.pk (h + 1)
  x0 : 0 ≤ P.p.xh (h + 1)
  s1 : 2 * (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * (K ^ 4 * P.pk (h + 1))) ≤ 1
  s2 : 2 * (P.p.xh (h + 1) + Real.sqrt (P.p.eh (h + 1)) * (K ^ 4 * P.pk (h + 1))) ≤ k.c₀ / 5
  s3 : 3 * (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * (K ^ 4 * P.pk (h + 1))) ≤ k.c₁
  sd : 4 * P.rh (h + 1) + 4 ≤ side M (h + 1)

/-- **the reference of the next height in a ball of held sites.** -/
theorem refHeld (F3 : MinF3 P.p.δ P.p.Mc gM k) (G : Gd P k gM cs) (hh : h < g.N) {K : ℝ} (Nn : Nh P k K h) {σ : Fam g} {w : Wd M} {y : s.Om → Yy (side M h)}
    (A2 : ∀ ω ω' x, (∃ z ∈ RR σ h, dT x z ≤ 4 * P.rh h) → agr (y ω) (y ω') x) (A4 : ∀ ω, P.OKw K σ w (g.N - h) h (y ω)) {l : s.Om → Lb (side M h) → ℝ}
    {gam : s.Om → Si (side M (h + 1)) → Circle} (hgam : ∀ ω, ∀ x ∈ HO σ h, gam ω x = 1) {q : Si (side M (h + 1))} (hq : ∀ x, dT x q ≤ P.rh (h + 1) → x ∈ HO σ h) (hdp : ∀ x, dT x q ≤ P.rh (h + 1) → x ∉ dpS σ (h + 1)) (ω₀ : s.Om) :
    ∃ (lam₁ : Si (side M (h + 1)) → ℝ) (F : FF M g.N), (∀ ω, P.IsRef (h + 1) F (gY (gam ω) (P.cn h σ (y ω) w (l ω))) lam₁ q (P.rh (h + 1))) ∧
      FBd g.N (h + 1) (SysPt _) (fun _ => F) (2 * (P.p.xh (h + 1) + Real.sqrt (P.p.eh (h + 1)) * (K ^ 4 * P.pk (h + 1))) + k.Cm * (3 * (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * (K ^ 4 * P.pk (h + 1))))) ∧
      ∀ p : Pl (side M g.N), ‖cur F.α p‖ ≤ 2 * (k.Cm * (3 * (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * (K ^ 4 * P.pk (h + 1))))) * (1 / 25 : ℝ) ^ (g.N - (h + 1)) := by
  have B := G.B h hh
  have heh : 0 < P.p.eh (h + 1) := by have := B.e_pos; unfold Par.eh; positivity
  have hx1 : P.p.x₀ * 5 ^ (g.N - (h + 1)) ≤ k.c₂ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ B.hx) B.hx'
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set Y := P.cn h σ (y ω₀) w 0 with hY
  have hcnd : ∀ e : El (side M h), (∀ x ∈ ste e, dT x q ≤ P.rh (h + 1)) → (∀ y₁, e ≠ Sum.inr (Sum.inl y₁)) → P.p.cnd h (K ^ 4 * P.pk (h + 1)) Y (y ω₀).1 e := fun e he h1 => by
    obtain ⟨n, hn⟩ : ∃ n, g.N - h = n + 1 := ⟨g.N - h - 1, by omega⟩
    have h2 := A4 ω₀
    rw [hn] at h2
    exact h2.2.2.1 e (fun x hx => hq x (he x hx)) (not_ex (K := K) hh fun x hx => hdp x (he x hx)) h1
  have hq0 : dT q q ≤ P.rh (h + 1) := by rw [MiP.dT_self]; exact Nat.zero_le _
  have hbig := G.big h hh
  obtain ⟨lam, F, f1, f2, f3⟩ := ballRef (P := P) (k := k) B.hδ B.hMc B.hg F3 hh B.div B.e_pos B.hx hx1 Y q (R := P.rh (h + 1)) (by omega) Nn.sd (a := P.p.xh (h + 1) + Real.sqrt (P.p.eh (h + 1)) * (K ^ 4 * P.pk (h + 1))) (t := K ^ 4 * P.pk (h + 1))
    (by have := Nn.T0; have := Nn.x0; positivity) Nn.T0
    (cndX_le B.e_pos Nn.T0 (hcnd (Sum.inl q) (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hq0) fun _ => by simp) Nn.x0)
    (fun b h1 h2 => hcnd (Sum.inr (Sum.inr (Sum.inl b))) (fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h1
      · rw [Finset.mem_singleton.1 hx]; exact h2) fun _ => by simp)
    (fun p hp => by
      have h1 : |Complex.arg (plaqU (cl Y.2) p)| / P.p.eh (h + 1) ≤ K ^ 4 * P.pk (h + 1) := hcnd (Sum.inr (Sum.inr (Sum.inr p))) (fun x hx => by
        have c00 : dT p.1 q ≤ P.rh (h + 1) := by simpa using hp 0 0
        have c10 : dT (p.1 + ev _ p.2.1.1) q ≤ P.rh (h + 1) := by simpa using hp 1 0
        have c01 : dT (p.1 + ev _ p.2.1.2) q ≤ P.rh (h + 1) := by simpa using hp 0 1
        have c11 : dT (p.1 + ev _ p.2.1.1 + ev _ p.2.1.2) q ≤ P.rh (h + 1) := by simpa using hp 1 1
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact c00
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact c10
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact c01
        · rw [Finset.mem_singleton.1 hx]; exact c11) fun _ => by simp
      rw [div_le_iff₀ heh, mul_comm] at h1; exact h1)
    Nn.s1 Nn.s2 Nn.s3
  refine ⟨lam, F, fun ω => ⟨f1.crit, f1.real, fun x hx => ?_, fun b h1 h2 => ?_⟩, f2, f3⟩
  · have e1 : (gY (gam ω) (P.cn h σ (y ω) w (l ω))).1 x = Y.1 x := by
      show (gam ω x : ℂ) * (P.cn h σ (y ω) w (l ω)).1 x = _
      rw [hgam ω x (hq x hx), Circle.coe_one, one_mul]
      exact (if_pos (hq x hx)).trans (if_pos (hq x hx)).symm
    rw [e1]; exact f1.z x hx
  · have e1 : (gY (gam ω) (P.cn h σ (y ω) w (l ω))).2 b = Y.2 b := by
      show gam ω b.1 * (P.cn h σ (y ω) w (l ω)).2 b * (gam ω (b.1 + ev _ b.2))⁻¹ = _
      rw [hgam ω _ (hq _ h1), hgam ω _ (hq _ h2), one_mul, inv_one, mul_one]
      exact cn_bond (hq _ h1) (hq _ h2) (A2 ω ω₀ _ ⟨_, by rw [GeP.RR_image σ hh]; exact Finset.mem_image_of_mem _ (hq _ h1), by rw [MiP.dT_self]; exact Nat.zero_le _⟩)
    rw [e1]; exact f1.u b h1 h2

end
end AdS
end PaperLean

/-! # Part 19: the gauge function of a step -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}
variable [LamR]
variable {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {s : Sys (Si (side M g.N))}

/-- the configuration in a ball, trivial outside. -/
def trY (t : ℕ) (y₀ : Si (side M h)) (y : Yy (side M h)) : Yy (side M h) := (fun x => if dT x y₀ ≤ t then y.1 x else 0, fun b => if dT b.1 y₀ ≤ t ∧ dT (b.1 + ev _ b.2) y₀ ≤ t then y.2 b else 1)

theorem trY_cg {y y' : Yy (side M h)} {y₀ : Si (side M h)} (H : ∀ z, dT z y₀ ≤ t → agr y y' z) : trY t y₀ y = trY t y₀ y' := by
  refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs with hx
    · exact (H x hx).1
    · rfl
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs with hb
    · exact (H b.1 hb.1).2 b.2
    · rfl

/-- one reference on the ball for a family of configurations, chosen from the family alone. -/
def RfE (P : RPar g) (h t : ℕ) (c : ℝ) (s : Sys (Si (side M g.N))) (E : s.Om → Yy (side M h)) (y₀ : Si (side M h)) (F : s.Om → FF M g.N) : Prop := Rf P.p h s F c ∧ ∃ lam : Si (side M h) → ℝ, ∀ ω, Rp P h t (F ω) (E ω) lam y₀
def pk (P : RPar g) (h t : ℕ) (c : ℝ) (s : Sys (Si (side M g.N))) (E : s.Om → Yy (side M h)) (y₀ : Si (side M h)) : s.Om → FF M g.N := if H : ∃ F, RfE P h t c s E y₀ F then H.choose else fun _ => ⟨0, 0, 0⟩
theorem pk_spec {E : s.Om → Yy (side M h)} {y₀ : Si (side M h)} (H : ∃ F, RfE P h t c s E y₀ F) : RfE P h t c s E y₀ (pk P h t c s E y₀) := by unfold pk; rw [dif_pos H]; exact H.choose_spec

/-- **the gauge function of a step.** -/
def gamP (P : RPar g) (h : ℕ) (c : ℝ) (s : Sys (Si (side M g.N))) (H : Finset (Si (side M (h + 1)))) (y : s.Om → Yy (side M h)) (ω : s.Om) (x : Si (side M (h + 1))) : Circle :=
  if x ∈ H then 1 else Circle.exp (-(phs g.N h (foF P.p h (P.s h) (pk P h (P.s h) c s (fun ω => trY (P.s h) (bl (n := side M h) x) (y ω)) (bl (n := side M h) x) ω) (bl (n := side M h) x)).α x).re)

theorem gamP_cg {H H' : Finset (Si (side M (h + 1)))} {y y' : s.Om → Yy (side M h)} (ω : s.Om) {x : Si (side M (h + 1))} (h1 : x ∈ H ↔ x ∈ H') (h2 : ∀ ω z, dT z (bl (n := side M h) x) ≤ P.s h → agr (y ω) (y' ω) z) : gamP P h c s H y ω x = gamP P h c s H' y' ω x := by
  have e : (fun ω => trY (P.s h) (bl (n := side M h) x) (y ω)) = fun ω => trY (P.s h) (bl (n := side M h) x) (y' ω) := funext fun ω => trY_cg (h2 ω)
  unfold gamP; rw [e]
  by_cases hx : x ∈ H
  · rw [if_pos hx, if_pos (h1.1 hx)]
  · rw [if_neg hx, if_neg fun h' => hx (h1.2 h')]

theorem Rf_fst {sL : Sys (Si (side M g.N))} {F : s.Om → FF M g.N} (H : Rf P.p h s F c) : Rf P.p h (s.prod sL) (fun ω => F (fstO ω)) c := ⟨fun ω => H.cr _, fun ω => H.re _, TaP.fbd_fst H.bd⟩

theorem trY_Rp {F : FF M g.N} {y : Yy (side M h)} {lam : Si (side M h) → ℝ} {y₀ : Si (side M h)} : Rp P h t F (trY t y₀ y) lam y₀ ↔ Rp P h t F y lam y₀ :=
  ⟨fun H => Rp_agr H (fun x hx => if_pos hx) fun b h1 h2 => if_pos ⟨h1, h2⟩, fun H => Rp_agr H (fun x hx => (if_pos hx).symm) fun b h1 h2 => (if_pos ⟨h1, h2⟩).symm⟩

/-- the reference that is chosen at a live site. -/
theorem pk_live (G : Gd P k gM cs) (hh : h < g.N) {K c : ℝ} {σ : Fam g} {y : s.Om → Yy (side M h)} (A3 : A3h P K h s σ y c) {x : Si (side M (h + 1))} (hx : x ∉ HO σ h) :
    RfE P h (P.s h) c s (fun ω => trY (P.s h) (bl (n := side M h) x) (y ω)) (bl (n := side M h) x) (pk P h (P.s h) c s (fun ω => trY (P.s h) (bl (n := side M h) x) (y ω)) (bl (n := side M h) x)) := by
  refine pk_spec ?_
  obtain ⟨lam, F, b1, b2, b3⟩ := A3 (bl (n := side M h) x) (near_live G hh hx (by rw [MiP.dT_self]; exact Nat.zero_le _)).1
  have h1 := G.s2 h hh; have h2 := G.r3 h hh
  exact ⟨F, ⟨fun ω => (b3 ω).crit, fun ω => (b3 ω).real, b1⟩, lam, fun ω => trY_Rp.2 (Rp_of hh.le (b3 ω) fun v hv => by omega)⟩

/-- the gauge function removes the phases of every reference up to a number. -/
theorem gamP_ok (G : Gd P k gM cs) (hh : h < g.N) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h (P.s h) Rc c) (C' : C7 P.p k cs Cd (P.s h) c c₇ Ω) {sL : Sys (Si (side M g.N))} (hs : SysH g.N h gM (s.prod sL)) {K : ℝ} {σ : Fam g} {y : s.Om → Yy (side M h)} (A3 : A3h P K h s σ y c) :
    GmOK P h c (s.prod sL) (HO σ h) (fun ω => y (fstO ω)) (fun ω x => gamP P h c s (HO σ h) y (fstO ω) x) := by
  refine ⟨fun ω x hx => if_pos hx, fun x hx F lam hF hR => ?_⟩
  obtain ⟨a1, lam₁, a2⟩ := pk_live G hh A3 hx
  obtain ⟨ν₀, hν⟩ := two_ref C C' hs (Rf_fst (sL := sL) a1) hF (y := fun ω => y (fstO ω)) (lam₁ := lam₁) (lam₂ := lam) (y₀ := bl (n := side M h) x)
    (fun ω => (trY_Rp.1 (a2 (fstO ω))).1) (fun ω => (trY_Rp.1 (a2 (fstO ω))).2) (fun ω => (hR ω).1) (fun ω => (hR ω).2)
  refine ⟨ν₀ x, fun ω => (if_neg hx).trans ?_⟩
  rw [← hν ω x rfl]

/-- the norm of the gauge function. -/
theorem gamP_NB (G : Gd P k gM cs) (hh : h < g.N) (C : Cm8 P.p k gM cs Cd Cc c₁ g' h (P.s h) Rc c) {sL : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' (s.prod sL)) {K : ℝ} {σ : Fam g} {y : s.Om → Yy (side M h)} (A3 : A3h P K h s σ y c) (x : Si (side M g.N)) :
    (s.prod sL).NB x (fun ω => ((gamP P h c s (HO σ h) y (fstO ω) (prj g.N (h + 1) x) : Circle) : ℂ)) 2 := by
  by_cases hx : prj g.N (h + 1) x ∈ HO σ h
  · refine ((Sys.NB.one x).congr fun ω => ?_).mono one_le_two
    rw [show gamP P h c s (HO σ h) y (fstO ω) (prj g.N (h + 1) x) = 1 from if_pos hx, Circle.coe_one]
  · obtain ⟨a1, lam₁, a2⟩ := pk_live G hh A3 hx
    have hb := EnG.prj_step hh x
    rw [← hb] at a1
    have a3 := (((phs_foF_NB C hs (Rf_fst (sL := sL) a1) x).const_mul (-Complex.I)).exp).mono (show _ ≤ (2 : ℝ) by
      rw [norm_neg, Complex.norm_I, one_mul]; exact C.hE.trans (by norm_num))
    refine a3.congr fun ω => ?_
    have h1 := C.hc'; have h2 := C.hCd; have h3 := C.hc; have h4 := k.c₂_le
    have hsM : SysH g.N h gM (s.prod sL) := CoP.sys_mono (sysH_up hh C.hg' hs) (by linarith [C.hg2, C.B.hg])
    have hre := (foF_spec C.B C.ht C.hn (τ := Cd * c) (by positivity) (by nlinarith [k.c₂_pos]) (fam_db C hsM (Rf_fst (sL := sL) a1) ω (prj g.N h x)).2).2.2.2
    rw [show gamP P h c s (HO σ h) y (fstO ω) (prj g.N (h + 1) x) = _ from if_neg hx, ee1, ← hb, ← phs_real hh hre]
    rw [Complex.ofReal_re]; congr 1; push_cast; ring

end
end AdS
end PaperLean

/-! # Part 20: one step keeps admissible families -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}
variable [LamR]
variable {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {s : Sys (Si (side M g.N))}

theorem sys_fst {i : ℕ} {γ : ℝ} {s' : Sys (Si (side M g.N))} (H : SysH g.N i γ (s.prod s')) : SysH g.N i γ s := fun q q' T => by
  have h1 := H q q' (T.map ⟨Sum.inl, Sum.inl_injective⟩)
  have e1 : lft (I' := s'.I) (T.map ⟨Sum.inl, Sum.inl_injective⟩) = T := by ext i; simp [lft]
  have e2 : rgt (I := s.I) (I' := s'.I) (T.map ⟨Sum.inl, Sum.inl_injective⟩) = ∅ := by ext i; simp [rgt]
  have e3 : ∀ q, (s.prod s').wt q (T.map ⟨Sum.inl, Sum.inl_injective⟩) = s.wt q T := fun q =>
    (congrArg₂ (· * ·) (congrArg (s.wt q) e1) ((congrArg (s'.wt q) e2).trans (s'.wt_empty q))).trans (mul_one _)
  rw [e3, e3] at h1; exact h1

theorem mem_ovR {i : ℕ} {c : Str g.p} {x : Si (side M i)} : x ∈ ovR i c ↔ up M i x ∈ c.RN g.N g.bx g.ρf := by unfold ovR; simp

/-- the held sites of a component lie over its region. -/
theorem HO_ovR (G : Gd P k gM cs) (hbig : ∀ h, 25 ≤ P.rh h) (hh : h < g.N) {c : Str g.p} (hc : IsComp g c) {x : Si (side M (h + 1))} (hx : x ∈ HO {c} h) : x ∈ ovR (h + 1) c := by
  have hσ : IsFam g ({c} : Fam g) := ⟨fun s hs => by rw [Finset.mem_singleton.1 hs]; exact hc, fun s hs s' hs' hn => absurd ((Finset.mem_singleton.1 hs).trans (Finset.mem_singleton.1 hs').symm) hn⟩
  have h1 := (geoDist M κ g P.rh G.pav G.mono hbig {c} hσ h hh).2.2.2.2.2.2.2.1 x hx
  refine mem_ovR.2 (Finset.mem_union_left _ ?_)
  have e : RR ({c} : Fam g) 0 = c.R g.N g.bx 0 := by unfold RR; rw [GeP.joinF_single]
  rw [← e]; exact h1

/-- the range of a region at the next height. -/
theorem ro_next (G : Gd P k gM cs) (hh : h < g.N) {c : Str g.p} {x : Si (side M (h + 1))} (H : ∀ z ∈ ovR (h + 1) c, P.ro (h + 1) < dT x z) :
    (∀ v, dT v (bl (n := side M h) x) ≤ P.s h + 1 → ∀ z ∈ ovR h c, P.ro h < dT v z) ∧ (∀ z ∈ ovR (h + 1) c, P.rh (h + 1) / 3 + 8 < dT x z) := by
  have e : P.ro (h + 1) = max (5 * (P.ro h + P.s h + 2)) (P.rh (h + 1) / 3) := rfl
  have h1 := le_max_left (5 * (P.ro h + P.s h + 2)) (P.rh (h + 1) / 3)
  rw [← e] at h1
  have h2 := G.s3 h hh; have h3 := G.big h hh
  constructor
  · intro v hv z hz
    have hz2 : pt (n := side M h) z (fun _ => 0) ∈ ovR (h + 1) c := by
      refine mem_ovR.2 ?_
      have e1 : bl (n := side M h) (pt (n := side M h) z fun _ => 0) = z := AvP.bl_pt z _
      show up M h (bl (n := side M h) (pt (n := side M h) z fun _ => 0)) ∈ _
      exact (congrArg (fun v => up M h v ∈ c.RN g.N g.bx g.ρf) e1).mpr (mem_ovR.1 hz)
    have a1 := H _ hz2
    have a2 : dT x (pt (n := side M h) z fun _ => 0) ≤ 5 * dT (bl (n := side M h) x) (bl (n := side M h) (pt (n := side M h) z fun _ => 0)) + 4 := GeP.dT_up (n := side M h) x _
    rw [AvP.bl_pt] at a2
    have a3 := MiP.dT_tri (bl (n := side M h) x) v z
    rw [MiP.dT_comm (bl (n := side M h) x) v] at a3
    have a4 : P.ro (h + 1) < 5 * dT (bl (n := side M h) x) z + 4 := lt_of_lt_of_le a1 a2
    omega
  · intro z hz
    have a1 := H z hz
    omega

/-- what the configuration of a step reads, with the blocks of a bond. -/
theorem cn_agr2 (G : Gd P k gM cs) (hh : h < g.N) {σ σ' : Fam g} {w : Wd M} {y y' : Yy (side M h)} {l l' : Lb (side M h) → ℝ} {x : Si (side M (h + 1))}
    (h1 : ∀ z, dT z (bl (n := side M h) x) ≤ P.s h + 1 → agr y y' z) (h2 : ∀ x', dT x x' ≤ 8 → (x' ∈ HO σ h ↔ x' ∈ HO σ' h)) (h3 : ∀ u, dT x (cbL u) ≤ 8 → cbL u ∉ HO σ h → l u = l' u) :
    agr (P.cn h σ y w l) (P.cn h σ' y' w l') x := by
  have h0 : dT x x ≤ 8 := by rw [MiP.dT_self]; omega
  have hc := fun (x' : Si (side M (h + 1))) (hx' : dT (bl (n := side M h) x') (bl (n := side M h) x) ≤ 1) => ca_loc G hh y y' (bl (n := side M h) x') fun z hz => h1 z (by
    have a2 := MiP.dT_tri z (bl (n := side M h) x') (bl (n := side M h) x)
    omega)
  constructor
  · show (if x ∈ HO σ h then (w h).1 x else P.p.zc h (P.s h) P.c₇ y x + ((l (Sum.inl (x, 0)) : ℂ) + Complex.I * (l (Sum.inl (x, 1)) : ℂ))) = if x ∈ HO σ' h then (w h).1 x else P.p.zc h (P.s h) P.c₇ y' x + ((l' (Sum.inl (x, 0)) : ℂ) + Complex.I * (l' (Sum.inl (x, 1)) : ℂ))
    by_cases hx : x ∈ HO σ h
    · rw [if_pos hx, if_pos ((h2 x h0).1 hx)]
    · rw [if_neg hx, if_neg fun h' => hx ((h2 x h0).2 h'), (hc x (by rw [MiP.dT_self]; omega)).2.1 x rfl, h3 (Sum.inl (x, 0)) h0 hx, h3 (Sum.inl (x, 1)) h0 hx]
  · intro μ
    show fib (n := side M h) y.2 (lnk fun b => if b.1.1 ∈ HO σ h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y b + P.p.ek h * l (Sum.inr b)) (x, μ) = fib (n := side M h) y'.2 (lnk fun b => if b.1.1 ∈ HO σ' h then (w h).2 b else P.p.tc h (P.s h) P.c₇ y' b + P.p.ek h * l' (Sum.inr b)) (x, μ)
    have key : ∀ b'' : frB (side M h), dT x b''.1.1 ≤ 8 → dT (bl (n := side M h) b''.1.1) (bl (n := side M h) x) ≤ 1 → (if b''.1.1 ∈ HO σ h then (w h).2 b'' else P.p.tc h (P.s h) P.c₇ y b'' + P.p.ek h * l (Sum.inr b'')) = if b''.1.1 ∈ HO σ' h then (w h).2 b'' else P.p.tc h (P.s h) P.c₇ y' b'' + P.p.ek h * l' (Sum.inr b'') := fun b'' hb2 hb3 => by
      by_cases hx : b''.1.1 ∈ HO σ h
      · exact (if_pos hx).trans (if_pos ((h2 b''.1.1 hb2).1 hx)).symm
      · refine (if_neg hx).trans (Eq.trans ?_ (if_neg fun h' => hx ((h2 b''.1.1 hb2).2 h')).symm)
        rw [(hc b''.1.1 hb3).2.2 b'' rfl, h3 (Sum.inr b'') hb2 hx]
    refine fib_cg2 (n := side M h) (x, μ) (fun _ => (h1 (bl (n := side M h) x) (by rw [MiP.dT_self]; exact Nat.zero_le _)).2 μ) fun b' hb' => ?_
    have hd := MiP.dT_ev1 x μ
    have hb2 : dT x b'.1 ≤ 8 := by
      rcases hb' with e | e
      · have := dT_blk (M := M) (h := h) (z := x) (z' := b'.1) e.symm; exact this.trans (by norm_num)
      · obtain ⟨x₂, hx₂⟩ : ∃ x₂ : Si (side M (h + 1)), x₂ = x + ev (side M (h + 1)) μ := ⟨_, rfl⟩
        rw [← hx₂] at hd
        have a1 : dT x₂ b'.1 ≤ 4 := dT_blk (M := M) (h := h) (z := x₂) (z' := b'.1) (by rw [hx₂]; exact e.symm)
        have a2 := MiP.dT_tri (n := side M (h + 1)) x x₂ b'.1
        exact a2.trans (by omega)
    have hb3 : dT (bl (n := side M h) b'.1) (bl (n := side M h) x) ≤ 1 := by
      rcases hb' with e | e
      · rw [show bl (n := side M h) b'.1 = bl (n := side M h) x from e, MiP.dT_self]; omega
      · rw [show bl (n := side M h) b'.1 = bl (n := side M h) (x + ev _ μ) from e]
        exact dT_blk1 (h := h) (m := 1) ((MiP.dT_comm _ _).trans_le (hd.trans (by norm_num)))
    unfold lnk
    by_cases hf : b' ∉ treeB (side M h) ∧ b' ∉ fcB (side M h)
    · rw [dif_pos hf, dif_pos hf]
      exact congrArg Circle.exp (key ⟨b', hf⟩ hb2 hb3)
    · rw [dif_neg hf, dif_neg hf]

end
end AdS
end PaperLean

/-! # Part 21: one step keeps admissible families -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}
variable [LamR]
variable {k : MinC} {gM cs Cd Cc c₁ g' : ℝ} {t Rc : ℕ} {c c₇ Ω : ℝ} {s : Sys (Si (side M g.N))}

theorem mem_stK {K₁ J : Fam g} {κ₁ : ↥J → Bool} {c : Str g.p} : c ∈ stK K₁ J κ₁ ↔ c ∈ K₁ ∨ ∃ c' : ↥J, κ₁ c' = true ∧ c'.1 = c := by unfold stK; simp

theorem stK_fam {K₁ J : Fam g} (H : IsFam g (K₁ ∪ J)) (κ₁ : ↥J → Bool) : IsFam g (stK K₁ J κ₁) := by
  have hs : ∀ c ∈ stK K₁ J κ₁, c ∈ K₁ ∪ J := fun c hc => by
    rcases mem_stK.1 hc with h | ⟨c', -, rfl⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ c'.2
  exact ⟨fun c hc => H.1 c (hs c hc), fun c hc c' hc' => H.2 c (hs c hc) c' (hs c' hc')⟩

theorem HO_state (G : Gd P k gM cs) (hbig : ∀ h, 25 ≤ P.rh h) (hh : h < g.N) {K₁ J : Fam g} (H : IsFam g (K₁ ∪ J)) {κ₁ κ₂ : ↥J → Bool} {c : ↥J} (hk : ∀ c', c' ≠ c → κ₁ c' = κ₂ c') {x : Si (side M (h + 1))} (hx : x ∉ ovR (h + 1) c.1) (h1 : x ∈ HO (stK K₁ J κ₁) h) :
    x ∈ HO (stK K₁ J κ₂) h := by
  rw [GeP.HO_union (stK_fam H κ₁) hh, Finset.mem_biUnion] at h1
  obtain ⟨c', hc', hx'⟩ := h1
  rw [GeP.HO_union (stK_fam H κ₂) hh, Finset.mem_biUnion]
  refine ⟨c', ?_, hx'⟩
  rcases mem_stK.1 hc' with h2 | ⟨c'', h2, rfl⟩
  · exact mem_stK.2 (Or.inl h2)
  · refine mem_stK.2 (Or.inr ⟨c'', ?_, rfl⟩)
    rw [← hk c'' fun e => hx (e ▸ HO_ovR G hbig hh (H.1 _ (Finset.mem_union_right _ c''.2)) hx')]; exact h2

theorem cur_fcl {i : ℕ} {F₁ F : FF M g.N} {d : ℝ} (H : FCl g.N i (SysPt _) (fun _ => F₁) (fun _ => F) d) (p : Pl (side M g.N)) : ‖cur F₁.α p‖ ≤ ‖cur F.α p‖ + 2 * d * (1 / 25 : ℝ) ^ (g.N - i) := by
  have h1 := CeP.pt_norm (H.dα_le (p.1, p.2.1.2) p.2.1.1)
  have h2 := CeP.pt_norm (H.dα_le (p.1, p.2.1.1) p.2.1.2)
  have e1 : cur F₁.α p = cur F.α p + ((F₁.α (p.1 + ev _ p.2.1.1, p.2.1.2) - F₁.α (p.1, p.2.1.2)) - (F.α (p.1 + ev _ p.2.1.1, p.2.1.2) - F.α (p.1, p.2.1.2))) -
      ((F₁.α (p.1 + ev _ p.2.1.2, p.2.1.1) - F₁.α (p.1, p.2.1.1)) - (F.α (p.1 + ev _ p.2.1.2, p.2.1.1) - F.α (p.1, p.2.1.1))) := by simp only [cur]; ring
  rw [e1]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  linarith

theorem fbd_empty {i : ℕ} (hE : IsEmpty s.Om) {F : s.Om → FF M g.N} {c : ℝ} (hc : 0 ≤ c) : FBd g.N i s F c := by
  have h0 : ∀ x (f : s.Om → ℂ) (B : ℝ), 0 ≤ B → s.NB x f B := fun x f B hB => (CoP.nb0 x hB).congr fun ω => hE.elim ω
  exact ⟨fun x => h0 _ _ _ (by positivity), fun x => h0 _ _ _ (by positivity), fun x => h0 _ _ _ (by positivity), fun x => h0 _ _ _ (by positivity), fun x => h0 _ _ _ (by positivity), fun x ν => h0 _ _ _ (by positivity)⟩

theorem fbd_cst {i : ℕ} {F : FF M g.N} {c : ℝ} (H : FBd g.N i (SysPt _) (fun _ => F) c) : FBd g.N i s (fun _ => F) c := by
  have h0 : ∀ x (z : ℂ) (B : ℝ), ‖z‖ ≤ B → s.NB x (fun _ => z) B := fun x z B hB => (Sys.NB.const x z).mono hB
  exact ⟨fun x => h0 _ _ _ (CeP.pt_norm (H.ψ_le x)), fun x => h0 _ _ _ (CeP.pt_norm (H.ψ'_le x)), fun x => h0 _ _ _ (CeP.pt_norm (H.dψ_le x)), fun x => h0 _ _ _ (CeP.pt_norm (H.dψ'_le x)),
    fun x => h0 _ _ _ (CeP.pt_norm (H.α_le x)), fun x ν => h0 _ _ _ (CeP.pt_norm (H.dα_le x ν))⟩

/-- the last inequalities. -/
structure Nf (P : RPar g) (k : MinC) (gM Cd Cc K : ℝ) (h Rc : ℕ) (cR τ₀ : ℝ) : Prop where
  f1 : cR / 5 + k.Cm * tauD k gM Cd Cc cR Rc (6 * (P.p.ek h * (K ^ 2 * P.pk (h + 1))) + 10 * τ₀) ≤ 1 / 2 * cR
  f2 : 2 * (k.Cm * tauD k gM Cd Cc cR Rc (6 * (P.p.ek h * (3 * (K ^ 2 * P.pk (h + 1)))))) + P.Omg K h / 25 ≤ 1 / 2 * P.Omg K (h + 1)
  f3 : 2 * (P.p.xh (h + 1) + Real.sqrt (P.p.eh (h + 1)) * (K ^ 4 * P.pk (h + 1))) + k.Cm * (3 * (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * (K ^ 4 * P.pk (h + 1)))) ≤ 1 / 2 * cR
  f4 : 2 * (k.Cm * (3 * (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * (K ^ 4 * P.pk (h + 1))))) ≤ 1 / 2 * P.Omg K (h + 1)

/-- the ball of half the radius goes into the ball of half the radius of the coarser lattice. -/
theorem half_ball (G : Gd P k gM cs) (hh : h < g.N) {q : Si (side M (h + 1))} {x : Si (side M g.N)} (hx : dT (prj g.N (h + 1) x) q ≤ P.rh (h + 1) / 2) : dT (prj g.N h x) (bl (n := side M h) q) ≤ P.rh h / 2 := by
  have h2 := G.r3 h hh; have h3 := G.big h hh
  rw [EnG.prj_step hh]
  have a1 := dT_blk1 (h := h) (m := P.rh (h + 1) / 10 + 1) (z := prj g.N (h + 1) x) (z' := q) (by omega)
  omega

/-- **one step keeps admissible families**, with the explicit gauge function. -/
theorem stepP (hL : EffLin) (hC : EffCen) (F3 : MinF3 P.p.δ P.p.Mc gM k) (G : Gd P k gM cs) (hbig : ∀ h, 25 ≤ P.rh h) (hh : h < g.N) {K cR τ₀ : ℝ} (Nn : Nm P k gM cs Cd Cc c₁ g' K h Rc cR τ₀) (Nq : Nh P k K h) (Nl : Nf P k gM Cd Cc K h Rc cR τ₀)
    {K₁ J : Fam g} {w : Wd M} {sL : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) g' (s.prod sL)) {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hσ : IsFam g (K₁ ∪ J)) (A : P.Adm K cR 1 h s K₁ J w Y)
    {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) {lab : (s.prod sL).Om → Lb (side M h) → ℝ} (hlab : ∀ ω u, |lab ω u| ≤ 2 * K ^ 2 * P.pk (h + 1))
    (hD : DBd g.N (h + 1) (s.prod sL) (fun ω => dsZ (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsZ' (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsB (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) τ₀) :
    (∀ (ω : (s.prod sL).Om) κ₁, ∀ x ∈ HO (stK K₁ J κ₁) h, gamP P h cR s (HO (stK K₁ J κ₁) h) (fun ω => Y ω κ₁) (fstO ω) x = 1) ∧
    (∀ κ₁ x, (s.prod sL).NB x (fun ω => ((gamP P h cR s (HO (stK K₁ J κ₁) h) (fun ω => Y ω κ₁) (fstO ω) (prj g.N (h + 1) x) : Circle) : ℂ)) 2) ∧
    P.Adm K cR (1 / 2) (h + 1) (s.prod sL) K₁ J w fun ω κ₁ => gY (gamP P h cR s (HO (stK K₁ J κ₁) h) (fun ω => Y ω κ₁) (fstO ω)) (P.stepY h K₁ J w Y S (fstO ω) κ₁ (lab ω)) := by
  have C := Nn.C
  have B := C.B
  have hgM := B.hg
  have hsM : SysH g.N h gM (s.prod sL) := CoP.sys_mono (sysH_up hh C.hg' hs) (by linarith [C.hg2])
  have hsM' : SysH g.N h gM s := sys_fst hsM
  have hA3 : ∀ κ₁, A3h P K h s (stK K₁ J κ₁) (fun ω => Y ω κ₁) cR := fun κ₁ q hq => by
    obtain ⟨lam, F, b1, b2, b3⟩ := A.A3 κ₁ q hq
    rw [one_mul] at b1
    exact ⟨lam, F, b1, fun ω p hp => by have := b2 ω p hp; rwa [one_mul] at this, b3⟩
  have hgm := fun κ₁ => gamP_ok (sL := sL) G hh C Nn.C' hsM (hA3 κ₁)
  have hone : ∀ κ₁ (ω : (s.prod sL).Om) (x : Si (side M (h + 1))), x ∈ HO (stK K₁ J κ₁) h → gamP P h cR s (HO (stK K₁ J κ₁) h) (fun ω => Y ω κ₁) (fstO ω) x = 1 := fun κ₁ ω x hx => if_pos hx
  have hbg := G.big h hh
  have hheld : ∀ κ₁ (x x' : Si (side M (h + 1))), (∃ z ∈ RR (stK K₁ J κ₁) (h + 1), dT x z ≤ 4 * P.rh (h + 1)) → dT x x' ≤ 8 → x' ∈ HO (stK K₁ J κ₁) h := fun κ₁ x x' ⟨z, hz, hd⟩ hx' => by
    by_contra hn
    have a1 := GeP.far_RR (G.pav h hh) hn hz
    have a2 := MiP.dT_tri x' x z
    rw [MiP.dT_comm x' x] at a2
    omega
  -- a held neighbourhood: the configuration is the one without labels
  have hfix : ∀ κ₁ (ω ω' : (s.prod sL).Om) (x : Si (side M (h + 1))), (∃ z ∈ RR (stK K₁ J κ₁) (h + 1), dT x z ≤ 4 * P.rh (h + 1)) → ∀ l l' : Lb (side M h) → ℝ,
      agr (gY (gamP P h cR s (HO (stK K₁ J κ₁) h) (fun ω => Y ω κ₁) (fstO ω)) (P.cn h (stK K₁ J κ₁) (Y (fstO ω) κ₁) w l)) (P.cn h (stK K₁ J κ₁) (Y (fstO ω') κ₁) w l') x := fun κ₁ ω ω' x hx l l' => by
    have a0 := hheld κ₁ x x hx (by rw [MiP.dT_self]; omega)
    constructor
    · show ((gamP P h cR s _ _ (fstO ω) x : Circle) : ℂ) * (P.cn h (stK K₁ J κ₁) (Y (fstO ω) κ₁) w l).1 x = _
      rw [hone κ₁ ω x a0, Circle.coe_one, one_mul]
      exact (if_pos a0).trans (if_pos a0).symm
    · intro μ
      have a1 := hheld κ₁ x (x + ev _ μ) hx ((MiP.dT_ev1 x μ).trans (by norm_num))
      show gamP P h cR s _ _ (fstO ω) x * (P.cn h (stK K₁ J κ₁) (Y (fstO ω) κ₁) w l).2 (x, μ) * (gamP P h cR s _ _ (fstO ω) (x + ev _ μ))⁻¹ = _
      rw [hone κ₁ ω x a0, hone κ₁ ω _ a1, one_mul, inv_one, mul_one]
      exact cn_bond (b := (x, μ)) a0 a1 (A.A2 _ _ κ₁ _ ⟨_, by rw [GeP.RR_image _ hh]; exact Finset.mem_image_of_mem _ a0, by rw [MiP.dT_self]; exact Nat.zero_le _⟩)
  refine ⟨fun ω κ₁ => (hgm κ₁).1 ω, fun κ₁ x => gamP_NB G hh C hs (hA3 κ₁) x, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (A1)
    intro ω κ₁ κ₂ c hk x hx
    obtain ⟨r1, r2⟩ := ro_next G hh hx
    have hcomp : IsComp g c.1 := hσ.1 _ (Finset.mem_union_right _ c.2)
    have hy : ∀ ω z, dT z (bl (n := side M h) x) ≤ P.s h + 1 → agr (Y ω κ₁) (Y ω κ₂) z := fun ω z hz => A.A1 ω κ₁ κ₂ c hk z (r1 z hz)
    have hfar : ∀ x', dT x x' ≤ 8 → x' ∉ ovR (h + 1) c.1 := fun x' hx' h' => by have := r2 x' h'; omega
    have hH : ∀ x', dT x x' ≤ 8 → (x' ∈ HO (stK K₁ J κ₁) h ↔ x' ∈ HO (stK K₁ J κ₂) h) := fun x' hx' =>
      ⟨HO_state G hbig hh hσ hk (hfar x' hx'), HO_state G hbig hh hσ (fun c' hc' => (hk c' hc').symm) (hfar x' hx')⟩
    have hg : ∀ x', dT x x' ≤ 1 → gamP P h cR s (HO (stK K₁ J κ₁) h) (fun ω => Y ω κ₁) (fstO ω) x' = gamP P h cR s (HO (stK K₁ J κ₂) h) (fun ω => Y ω κ₂) (fstO ω) x' := fun x' hx' =>
      gamP_cg _ (hH x' (hx'.trans (by norm_num))) fun ω z hz => hy ω z (by
        have a1 := dT_blk1 (h := h) (m := 1) (z := x') (z' := x) ((MiP.dT_comm _ _).trans_le (hx'.trans (by norm_num)))
        have a2 := MiP.dT_tri z (bl (n := side M h) x') (bl (n := side M h) x)
        omega)
    have hcn := cn_agr2 (w := w) (l := fun u => S κ₁ u + lab ω u) (l' := fun u => S κ₂ u + lab ω u) G hh (hy (fstO ω)) hH fun u hu _ => by
      rw [hS.loc κ₁ κ₂ c hk u fun z hz => by
        have a1 := r2 z (HO_ovR G hbig hh hcomp hz)
        have a2 := MiP.dT_tri (n := side M (h + 1)) x (cbL u) z
        have a3 : dT (M := side M (h + 1)) x (cbL u) ≤ 8 := hu
        have a4 : P.rh (h + 1) / 3 < dT (M := side M (h + 1)) (cbL u) z := by omega
        exact a4]
    constructor
    · show ((gamP P h cR s _ _ (fstO ω) x : Circle) : ℂ) * (P.cn h _ (Y (fstO ω) κ₁) w fun u => S κ₁ u + lab ω u).1 x = ((gamP P h cR s _ _ (fstO ω) x : Circle) : ℂ) * (P.cn h _ (Y (fstO ω) κ₂) w fun u => S κ₂ u + lab ω u).1 x
      rw [hg x (by rw [MiP.dT_self]; exact Nat.zero_le _), hcn.1]
    · intro μ
      show gamP P h cR s _ _ (fstO ω) x * (P.cn h _ (Y (fstO ω) κ₁) w fun u => S κ₁ u + lab ω u).2 (x, μ) * (gamP P h cR s _ _ (fstO ω) (x + ev _ μ))⁻¹ =
        gamP P h cR s _ _ (fstO ω) x * (P.cn h _ (Y (fstO ω) κ₂) w fun u => S κ₂ u + lab ω u).2 (x, μ) * (gamP P h cR s _ _ (fstO ω) (x + ev _ μ))⁻¹
      rw [hg x (by rw [MiP.dT_self]; exact Nat.zero_le _), hg _ (MiP.dT_ev1 x μ), hcn.2 μ]
  · -- (A2)
    intro ω ω' κ₁ x hx
    have a1 := hfix κ₁ ω ω' x hx (fun u => S κ₁ u + lab ω u) (fun u => S κ₁ u + lab ω' u)
    have a2 := hfix κ₁ ω' ω' x hx (fun u => S κ₁ u + lab ω' u) (fun u => S κ₁ u + lab ω' u)
    exact ⟨a1.1.trans a2.1.symm, fun μ => (a1.2 μ).trans (a2.2 μ).symm⟩
  · -- (A3), (A0)
    intro κ₁ q hq
    have hA2 : ∀ (ω ω' : (s.prod sL).Om) x, (∃ z ∈ RR (stK K₁ J κ₁) h, dT x z ≤ 4 * P.rh h) → agr (Y (fstO ω) κ₁) (Y (fstO ω') κ₁) x := fun ω ω' x hx => A.A2 _ _ κ₁ x hx
    have hu : (0 : ℝ) < (1 / 25 : ℝ) ^ (g.N - (h + 1)) := by positivity
    by_cases hlive : ∃ z, z ∉ HO (stK K₁ J κ₁) h ∧ dT z q ≤ P.rh (h + 1)
    · obtain ⟨z, hz, hzq⟩ := hlive
      obtain ⟨lam, F, b1, b2, b3⟩ := hA3 κ₁ (bl (n := side M h) q) (near_live G hh hz (hzq.trans (by omega))).1
      have hF : Rf P.p h (s.prod sL) (fun ω => F (fstO ω)) cR := Rf_fst ⟨fun ω => (b3 ω).crit, fun ω => (b3 ω).real, b1⟩
      have hA3' : A3h P K h (s.prod sL) (stK K₁ J κ₁) (fun ω => Y (fstO ω) κ₁) cR := fun q' hq' => by
        obtain ⟨lam', F', d1, d2, d3⟩ := hA3 κ₁ q' hq'
        exact ⟨lam', fun ω => F' (fstO ω), TaP.fbd_fst d1, fun ω => d2 (fstO ω), fun ω => d3 (fstO ω)⟩
      obtain ⟨lam₁, F₁, e1, e2, e3⟩ := refLive hL hC F3 G hh Nn hs ⟨cR, C.hc.le, le_rfl, hA3'⟩ hA2 (fun ω => A.A4 (fstO ω) κ₁) (S := S κ₁) (fun u => by have := hS.le κ₁ u; exact this) (lab := lab) (fun ω u => by have := hlab ω u; linarith) hD (hgm κ₁) hz hzq (lam := lam) hF fun ω => b3 (fstO ω)
      refine ⟨lam₁, F₁, MiP.FBd.mono' e1 Nl.f1, fun ω p hp => ?_, e2⟩
      have a1 := cur_fcl (e3 ω) p
      have a2 := b2 (fstO ω) p (half_ball G hh hp)
      have a3 : P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h) = P.Omg K h / 25 * (1 / 25 : ℝ) ^ (g.N - (h + 1)) := by rw [show g.N - h = (g.N - (h + 1)) + 1 by omega, pow_succ]; ring
      rw [a3] at a2
      have a4 := mul_le_mul_of_nonneg_right Nl.f2 hu.le
      linarith
    · have hall : ∀ x, dT x q ≤ P.rh (h + 1) → x ∈ HO (stK K₁ J κ₁) h := fun x hx => by by_contra hn; exact hlive ⟨x, hn, hx⟩
      by_cases hne : Nonempty (s.prod sL).Om
      · obtain ⟨ω₀⟩ := hne
        obtain ⟨lam₁, F, e1, e2, e3⟩ := refHeld F3 G hh Nq hA2 (fun ω => A.A4 (fstO ω) κ₁) (l := fun ω u => S κ₁ u + lab ω u) (gam := fun ω => gamP P h cR s (HO (stK K₁ J κ₁) h) (fun ω => Y ω κ₁) (fstO ω)) (hgm κ₁).1 hall hq ω₀
        exact ⟨lam₁, fun _ => F, MiP.FBd.mono' (fbd_cst e2) Nl.f3, fun ω p _ => (e3 p).trans (mul_le_mul_of_nonneg_right Nl.f4 hu.le), e1⟩
      · exact ⟨fun _ => 0, fun _ => ⟨0, 0, 0⟩, fbd_empty (not_nonempty_iff.1 hne) (by have := C.hc; positivity), fun ω => absurd ⟨ω⟩ hne, fun ω => absurd ⟨ω⟩ hne⟩
  · -- (A4)
    intro ω κ₁
    have hO := A.A4 (fstO ω) κ₁
    rw [show g.N - h = (g.N - (h + 1)) + 1 by omega] at hO
    refine OKw_loc G K (stK K₁ J κ₁) w (g.N - (h + 1)) (h + 1) (by omega) _ _ (fun x hx => ?_) hO.2.2.2
    have a1 := hfix κ₁ ω ω x hx (fun u => S κ₁ u + lab ω u) 0
    exact ⟨a1.1.symm, fun μ => (a1.2 μ).symm⟩

end
end AdS
end PaperLean

/-! # Part 22: the numbers -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η : ℝ}

theorem good_mono {η' : ℝ} (h0 : 0 < η) (h : η ≤ η') (H : P.Good A K cR η) : P.Good A K cR η' :=
  { H with
    x_le := H.x_le.trans h
    L_large := fun i hi => (one_div_le_one_div_of_le h0 h).trans (H.L_large i hi)
    small := fun i hi => (H.small i hi).trans h }

theorem eh_exp (he : 0 < P.p.e₀) (i : ℕ) : P.p.eh i = Real.exp (-P.LL i) := by
  have : 0 < P.p.eh i := by unfold Par.eh; positivity
  unfold RPar.LL; rw [neg_neg, Real.exp_log this]

/-- the basic numbers of one step. -/
structure Bn (P : RPar g) (K η : ℝ) (h : ℕ) : Prop where
  L1 : 1000 ≤ P.LL (h + 1)
  E0 : 0 < P.p.eh (h + 1)
  E1 : P.p.eh (h + 1) ≤ 1
  p1 : 1 ≤ P.pk (h + 1)
  Ep : P.p.eh (h + 1) * P.pk (h + 1) ≤ η
  Eη : P.p.eh (h + 1) ≤ η
  rEp : (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * P.pk (h + 1)) ≤ 2 * K * η
  sEp : Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1) ≤ η
  rlo : K * P.LL (h + 1) ≤ P.rh (h + 1)
  rr : P.rh (h + 1) ≤ 3 * P.rh h
  om : (P.rh h : ℝ) * P.p.eh h * P.pk h ≤ 9 / 4 * ((P.rh (h + 1) : ℝ) * P.p.eh (h + 1) * P.pk (h + 1))
  rom : (P.rh (h + 1) : ℝ) * ((P.rh (h + 1) : ℝ) * P.p.eh (h + 1) * P.pk (h + 1)) ≤ 4 * K ^ 2 * η
  xh0 : 0 ≤ P.p.xh (h + 1)
  xh1 : P.p.xh (h + 1) ≤ η
  om0 : 0 ≤ (P.rh h : ℝ) * P.p.eh h * P.pk h

theorem bn (hK : 1 ≤ K) (h0 : 0 < η) (h1 : 1000 * η ≤ 1) (H : P.Good A K cR η) {h : ℕ} (hh : h < g.N) : Bn P K η h := by
  have H1 := good_mono h0 (by linarith : η ≤ 1) H
  have he := H.e_pos
  have hLη : ∀ i, i ≤ g.N → 1000 ≤ P.LL i := fun i hi => by
    refine le_trans ?_ (H.L_large i hi)
    rw [le_div_iff₀ h0]; exact h1
  set L := P.LL (h + 1) with hL
  have hL1 : 1000 ≤ L := hLη _ hh
  have hE : P.p.eh (h + 1) = Real.exp (-L) := eh_exp he _
  have hpk : P.pk (h + 1) = L ^ 8 := rfl
  have hL0 : 0 ≤ L := by linarith
  have hL1' : 1 ≤ L := by linarith
  have hsm := H.small (h + 1) hh
  rw [← hL] at hsm
  -- powers of L against the exponential
  have key : ∀ m : ℕ, m ≤ 100 → ∀ t : ℝ, 1 / 4 ≤ t → L ^ m * Real.exp (-(t * L)) ≤ η := fun m hm t ht => by
    refine le_trans (mul_le_mul (pow_le_pow_right₀ hL1' hm) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)) hsm
    nlinarith
  have hE' : P.p.eh (h + 1) = Real.exp (-(1 * L)) := by rw [hE, one_mul]
  have hrup := H.rh_up (h + 1) (by omega) hh
  have hrlo := H.rh_low (h + 1) (by omega) hh
  rw [← hL] at hrup hrlo
  have hsq : Real.sqrt (P.p.eh (h + 1)) = Real.exp (-(1 / 2 * L)) := by
    rw [hE, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; congr 1; ring
  have hLL : P.LL (h + 1) ≤ P.LL h + 1 ∧ P.LL h ≤ P.LL (h + 1) := by
    rw [GeP.LL_eq H1 (h + 1), GeP.LL_eq H1 h, show ((g.N - h : ℕ) : ℝ) = ((g.N - (h + 1) : ℕ) : ℝ) + 1 by rw [show g.N - h = (g.N - (h + 1)) + 1 by omega]; push_cast; ring]
    have a1 := GeP.log_sqrt5
    have a2 : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
    constructor <;> linarith
  have hLh := hLη h hh.le
  have hrh : P.rh (h + 1) ≤ 3 * P.rh h := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · have a0 := H.rh_zero.1
      simp only [zero_add]; omega
    · have a1 := H.rh_low h hpos hh.le
      have a2 : (P.rh (h + 1) : ℝ) ≤ 3 * P.rh h := by
        calc (P.rh (h + 1) : ℝ) ≤ 2 * K * L := hrup
          _ ≤ 3 * (K * P.LL h) := by rw [hL]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith [hLL.1] : (0 : ℝ) ≤ 3 * P.LL h - 2 * P.LL (h + 1))]
          _ ≤ _ := by linarith
      exact_mod_cast a2
  have hehh : P.p.eh h ≤ 9 / 4 * P.p.eh (h + 1) := by
    unfold Par.eh
    rw [show g.N - h = (g.N - (h + 1)) + 1 by omega, pow_succ]
    have a1 : Real.sqrt 5 ≤ 9 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have a2 : 0 ≤ P.p.e₀ * Real.sqrt 5 ^ (g.N - (h + 1)) := by positivity
    nlinarith
  have hehp : 0 < P.p.eh h := by unfold Par.eh; positivity
  have hpkh : P.pk h ≤ P.pk (h + 1) := pow_le_pow_left₀ (by linarith) hLL.2 8
  have hpk0 : 0 ≤ P.pk h := pow_nonneg (by linarith) 8
  have hEp0 : 0 < P.p.eh (h + 1) := by rw [hE]; exact Real.exp_pos _
  have hrm : (P.rh h : ℝ) ≤ P.rh (h + 1) := by exact_mod_cast H.rh_mono h
  have hpk1 : 1 ≤ P.pk (h + 1) := by rw [hpk]; exact one_le_pow₀ hL1'
  refine ⟨hL1, hEp0, by rw [hE]; exact Real.exp_le_one_iff.2 (by linarith), hpk1, ?_, ?_, ?_, ?_, hrlo, hrh, ?_, ?_, mul_nonneg H.x_pos.le (by positivity), ?_, by positivity⟩
  · rw [hE', hpk, mul_comm]; exact key 8 (by norm_num) 1 (by norm_num)
  · have := key 0 (by norm_num) 1 (by norm_num); rw [pow_zero, one_mul] at this; rw [hE']; exact this
  · have a1 := key 9 (by norm_num) 1 (by norm_num)
    rw [← hE'] at a1
    calc (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * P.pk (h + 1)) ≤ 2 * K * L * (P.p.eh (h + 1) * P.pk (h + 1)) := mul_le_mul_of_nonneg_right hrup (by positivity)
      _ = 2 * K * (L ^ 9 * P.p.eh (h + 1)) := by rw [hpk]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by linarith)
  · rw [hsq, hpk, mul_comm]; exact key 8 (by norm_num) (1 / 2) (by norm_num)
  · calc (P.rh h : ℝ) * P.p.eh h * P.pk h ≤ P.rh (h + 1) * (9 / 4 * P.p.eh (h + 1)) * P.pk (h + 1) := mul_le_mul (mul_le_mul hrm hehh hehp.le (by positivity)) hpkh hpk0 (by positivity)
      _ = _ := by ring
  · have a1 := key 10 (by norm_num) 1 (by norm_num)
    rw [← hE'] at a1
    have a2 : (P.rh (h + 1) : ℝ) * P.rh (h + 1) ≤ 2 * K * L * (2 * K * L) := mul_le_mul hrup hrup (by positivity) (by positivity)
    calc (P.rh (h + 1) : ℝ) * ((P.rh (h + 1) : ℝ) * P.p.eh (h + 1) * P.pk (h + 1)) = (P.rh (h + 1) : ℝ) * P.rh (h + 1) * (P.p.eh (h + 1) * P.pk (h + 1)) := by ring
      _ ≤ 2 * K * L * (2 * K * L) * (P.p.eh (h + 1) * P.pk (h + 1)) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = 4 * K ^ 2 * (L ^ 10 * P.p.eh (h + 1)) := by rw [hpk]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)
  · refine le_trans ?_ H.x_le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) H.x_pos.le

end
end AdS
end PaperLean

/-! # Part 23: all conditions of one step from good parameters -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η : ℝ}

/-- the constants from the base. -/
structure Kst (A : RBase) (Cd Cc c₁ cs m : ℝ) : Prop where
  ok : A.OK
  hd : DatP A.δ A.Mc A.gM A.k Cd
  hcm : CmpP A.δ A.Mc A.gM A.k Cc c₁
  GS : ∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ K : GKer M N A.δ A.Mc, GSol K A.k h cs
  Cd1 : 1 ≤ Cd
  Cc1 : 1 ≤ Cc
  cs0 : 0 < cs
  cs1 : cs ≤ A.k.c₂
  m0 : 0 < m
  m1 : m ≤ 1
  m2 : m ≤ A.k.c₂
  m3 : m ≤ c₁
  m4 : m ≤ A.k.c₁
  m5 : m ≤ cs

/-- the choice of `K`, `cR`, `η`. -/
structure Kch (A : RBase) (Cd Cc m K cR η : ℝ) : Prop where
  K1 : 1000 ≤ K
  K2 : 80 ≤ A.gM * K
  K3 : A.k.Cm ≤ K
  K4 : Cd ≤ K
  c0 : 0 < cR
  c1 : 10 ^ 5 * (K * (A.k.Cm * Cd * Cc)) * cR ≤ m
  e0 : 0 < η
  e1 : 10 ^ 7 * (K ^ 10 * (A.k.Cm * Cd * Cc)) * η ≤ cR

variable {Cd Cc c₁ cs m : ℝ}

theorem gd_of (H : Kst A Cd Cc c₁ cs m) (Q : Kch A Cd Cc m K cR η) (hP : P.Good A K cR η) (hN : 0 < g.N) : Gd P A.k A.gM cs ∧ (∀ h, 25 ≤ P.rh h) ∧ (∀ h, h < g.N → Bn P K η h) ∧ P.c₇ = K * cR := by
  have hCm := A.k.Cm_le
  have hX : 1 ≤ A.k.Cm * Cd * Cc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCm H.Cd1) H.Cc1
  have hK := Q.K1
  have hK0 : 0 ≤ K := by linarith
  have hη1 : 1000 * η ≤ 1 := by
    have h1 : 1000 * η ≤ 10 ^ 7 * (K ^ 10 * (A.k.Cm * Cd * Cc)) * η := mul_le_mul_of_nonneg_right (by have : 1 ≤ K ^ 10 * (A.k.Cm * Cd * Cc) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hX; nlinarith) Q.e0.le
    have h2 : cR ≤ 10 ^ 5 * (K * (A.k.Cm * Cd * Cc)) * cR := le_mul_of_one_le_left Q.c0.le (by have : 1 ≤ K * (A.k.Cm * Cd * Cc) := one_le_mul_of_one_le_of_one_le (by linarith) hX; nlinarith)
    linarith [Q.e1, Q.c1, H.m1]
  have hB : ∀ h, h < g.N → Bn P K η h := fun h hh => bn (by linarith) Q.e0 hη1 hP hh
  have hbig : ∀ h, h < g.N → 1000 ≤ P.rh (h + 1) := fun h hh => by
    have h1 := (hB h hh).rlo
    have h2 := (hB h hh).L1
    have h3 : (1000 : ℝ) ≤ P.rh (h + 1) := by nlinarith
    exact_mod_cast h3
  have hηc : η ≤ cR := by
    refine le_trans ?_ Q.e1
    exact le_mul_of_one_le_left Q.e0.le (by have : 1 ≤ K ^ 10 * (A.k.Cm * Cd * Cc) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hX; nlinarith)
  have hKc : K * cR ≤ m := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ Q.c0.le) Q.c1
    nlinarith [mul_le_mul_of_nonneg_left hX hK0]
  have hcR1 : cR ≤ m := by nlinarith [Q.c0]
  have hx : ∀ h, h ≤ g.N → P.p.x₀ * 5 ^ (g.N - h) ≤ η := fun h hh => by
    refine le_trans ?_ hP.x_le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hP.x_pos.le
  have hc7 := hP.c₇_eq
  refine ⟨⟨fun h hh => ⟨by rw [hP.hδ]; exact H.ok.δ_pos, by rw [hP.hMc]; exact H.ok.Mc_le, H.ok.gM_pos, H.ok.gM_le, by rw [hP.hδ, hP.hMc]; exact H.ok.F1, by rw [hP.hδ, hP.hMc]; exact H.ok.hol, hP.hc₀, hP.div, hh, hP.e_pos, hP.x_pos.le, ?_, H.cs0, H.cs1, ?_⟩,
    hP.pav, ?_, ?_, ?_, ?_, fun h hh => (hB h hh).rr, hbig, hP.rh_mono, by rw [hc7]; exact mul_pos (by linarith) Q.c0, by rw [hc7]; exact hKc.trans H.m2⟩, ?_, hB, hc7⟩
  · exact (hx h hh.le).trans (hηc.trans (hcR1.trans H.m2))
  · have e : ∀ (δ Mc : ℝ) (K' : GKer M g.N δ Mc), δ = A.δ → Mc = A.Mc → GSol K' A.k h cs := by rintro δ Mc K' rfl rfl; exact H.GS M g.N h hh.le K'
    exact e _ _ P.p.K hP.hδ hP.hMc
  · intro h hh; have := hbig h hh; rw [hP.s_eq h]; omega
  · intro h hh; have := hbig h hh; rw [hP.s_eq h]; omega
  · intro h hh; have := hbig h hh; rw [hP.s_eq h]; omega
  · intro h hh
    have h1 := hbig h hh; have h2 := (hB h hh).rr; have h3 := (hP.side_le h hh.le).2
    rw [hP.s_eq h]; omega
  · intro h
    have h1 : P.rh 0 ≤ P.rh h := monotone_nat_of_le_succ hP.rh_mono (Nat.zero_le h)
    have h2 := hbig 0 hN
    have h3 := hP.rh_zero.1
    simp only [zero_add] at h2
    omega

set_option maxHeartbeats 4000000 in
theorem nums (H : Kst A Cd Cc c₁ cs m) (Q : Kch A Cd Cc m K cR η) (hP : P.Good A K cR η) {h : ℕ} (hh : h < g.N) :
    Nm P A.k A.gM cs Cd Cc c₁ (9 / 10 * A.γ) K h ((P.s h - 1) / 2) cR (cR / (40 * A.k.Cm)) ∧ Nh P A.k K h ∧ Nf P A.k A.gM Cd Cc K h ((P.s h - 1) / 2) cR (cR / (40 * A.k.Cm)) := by
  obtain ⟨G, hrh, hB, hc7⟩ := gd_of H Q hP (by omega)
  have b := hB h hh
  have hCm := A.k.Cm_le
  have hCd := H.Cd1; have hCc := H.Cc1
  set X := A.k.Cm * Cd * Cc with hXd
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCm hCd) hCc
  have hK := Q.K1
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hc0 := Q.c0
  have he0 := Q.e0
  have hγ := H.ok.γ_pos; have hγ2 := H.ok.γ_le; have hg := H.ok.gM_pos; have hg1 := H.ok.gM_le
  -- multiples of cR and of η
  have hcy : ∀ y : ℝ, y ≤ 10 ^ 5 * (K * X) → y * cR ≤ m := fun y hy => (mul_le_mul_of_nonneg_right hy hc0.le).trans Q.c1
  have hηy : ∀ y : ℝ, y ≤ 10 ^ 7 * (K ^ 10 * X) → y * η ≤ cR := fun y hy => (mul_le_mul_of_nonneg_right hy he0.le).trans Q.e1
  have hCdX : Cd ≤ X := by
    have h1 : Cd ≤ A.k.Cm * Cd := le_mul_of_one_le_left (by linarith) hCm
    exact h1.trans (le_mul_of_one_le_right (by positivity) hCc)
  have hCmX : A.k.Cm ≤ X := by
    have h1 : A.k.Cm ≤ A.k.Cm * Cd := le_mul_of_one_le_right (by linarith) hCd
    exact h1.trans (le_mul_of_one_le_right (by positivity) hCc)
  have hCmCd : A.k.Cm * Cd ≤ X := le_mul_of_one_le_right (by positivity) hCc
  have hKX : X ≤ K * X := le_mul_of_one_le_left (by linarith) hK1
  have hKX' : K ≤ K * X := le_mul_of_one_le_right hK0 hX
  have hKX1 : 1 ≤ K * X := hK1.trans hKX'
  have hKp : ∀ n : ℕ, n ≤ 10 → K ^ n ≤ K ^ 10 * X := fun n hn => (pow_le_pow_right₀ hK1 hn).trans (le_mul_of_one_le_right (by positivity) hX)
  have hKX0 : 0 ≤ K ^ 10 * X := by positivity
  have hCmK : A.k.Cm * K ≤ K * X := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hCmX hK0
  have hcm : cR ≤ m := by have := hcy 1 (by linarith); linarith
  have hc1 : cR ≤ 1 := hcm.trans H.m1
  -- the exponential
  set E := P.p.eh (h + 1) with hEd
  set p := P.pk (h + 1) with hpd
  have hE0 := b.E0
  have hp0 : 0 ≤ p := by linarith [b.p1]
  have hEp0 : 0 ≤ E * p := by positivity
  have hEE : E ≤ E * p := le_mul_of_one_le_right hE0.le b.p1
  set Rc := (P.s h - 1) / 2 with hRc
  have hexp : Real.exp (-(A.gM / 2) * Rc) ≤ E := by
    rw [hEd, eh_exp hP.e_pos]
    refine Real.exp_le_exp.2 ?_
    have h1 := G.s3 h hh; have h2 := G.s1 h hh
    have h3 : P.rh (h + 1) ≤ 20 * Rc + 90 := by omega
    have h4 : (P.rh (h + 1) : ℝ) ≤ 20 * Rc + 90 := by exact_mod_cast h3
    have h5 := b.rlo; have h6 := b.L1
    have h7 : 80 * P.LL (h + 1) ≤ A.gM * (K * P.LL (h + 1)) := by have := mul_le_mul_of_nonneg_right Q.K2 (by linarith : 0 ≤ P.LL (h + 1)); linarith
    have h8 := mul_le_mul_of_nonneg_left (h5.trans h4) hg.le
    nlinarith
  set ρ := rhoC A.k A.gM Cd Cc cR Rc with hρd
  have hρ0 : 0 ≤ ρ := by rw [hρd]; unfold rhoC; have h00 : 0 ≤ Cc := (by linarith); positivity
  have hρE : ρ ≤ 9 * X * cR * E := by
    rw [hρd]; unfold rhoC
    have h1 : Cc * (A.k.Cm * (9 * Cd * cR)) = 9 * X * cR := by rw [hXd]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hXc : 900 * X * cR ≤ 1 := (hcy (900 * X) (by linarith)).trans H.m1
  have hρ1 : 100 * ρ ≤ E := by nlinarith [mul_le_mul_of_nonneg_right hXc hE0.le]
  have hEη := b.Eη
  have hs10 : (P.s h : ℝ) * 10 ≤ P.rh (h + 1) := by have := G.s2 h hh; have h2 : P.s h * 10 ≤ P.rh (h + 1) := by omega
                                                    exact_mod_cast h2
  have hek : P.p.ek h = E := rfl
  set r : ℝ := (P.rh (h + 1) : ℝ) with hrd
  have hr1 : 1000 ≤ r := by rw [hrd]; exact_mod_cast G.big h hh
  have hrEp0 : 0 ≤ r * (E * p) := by positivity
  have hx1 : P.p.x₀ * 5 ^ (g.N - h) ≤ cR := by
    refine le_trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hP.x_pos.le).trans hP.x_le) ?_
    have := hηy 1 (by linarith [hKp 0 (by norm_num), pow_zero K]); linarith
  have hK2 : (1000 : ℝ) * 1000 ≤ K ^ 2 := by nlinarith
  -- f1
  have f1 : cR / 5 + A.k.Cm * tauD A.k A.gM Cd Cc cR Rc (6 * (E * (K ^ 2 * p)) + 10 * (cR / (40 * A.k.Cm))) ≤ 1 / 2 * cR := by
    have h1 : A.k.Cm * tauD A.k A.gM Cd Cc cR Rc (6 * (E * (K ^ 2 * p)) + 10 * (cR / (40 * A.k.Cm))) = A.k.Cm * (100 * ρ) + 33 / 5 * (A.k.Cm * K ^ 2) * (E * p) + 11 / 40 * cR := by
      unfold tauD; rw [← hρd]; field_simp; ring
    have h2 : A.k.Cm * (100 * ρ) ≤ K * η := mul_le_mul Q.K3 (hρ1.trans hEη) (by positivity) hK0
    have h3 : 33 / 5 * (A.k.Cm * K ^ 2) * (E * p) ≤ 33 / 5 * (K * K ^ 2) * η := mul_le_mul (by nlinarith [Q.K3, sq_nonneg K]) b.Ep hEp0 (by positivity)
    have h4 := hηy (40 * (K + 33 / 5 * (K * K ^ 2))) (by have := hKp 1 (by norm_num); have := hKp 3 (by norm_num); linarith)
    rw [h1]; linarith
  have hσp : 0 ≤ 6 * (E * (K ^ 2 * p)) + 10 * (cR / (40 * A.k.Cm)) := by positivity
  have hσ : tauD A.k A.gM Cd Cc cR Rc (6 * (E * (K ^ 2 * p)) + 10 * (cR / (40 * A.k.Cm))) ≤ A.k.c₁ := by
    have h1 : 0 ≤ tauD A.k A.gM Cd Cc cR Rc (6 * (E * (K ^ 2 * p)) + 10 * (cR / (40 * A.k.Cm))) := by unfold tauD; rw [← hρd]; linarith
    have h2 := le_mul_of_one_le_left h1 hCm
    linarith [H.m4]
  have hσn : tauD A.k A.gM Cd Cc cR Rc (6 * (E * (3 * (K ^ 2 * p)))) ≤ A.k.c₁ := by
    unfold tauD; rw [← hρd]
    have h1 := hηy (1 + 20 * K ^ 2) (by have := hKp 0 (by norm_num); have := hKp 2 (by norm_num); rw [pow_zero] at *; linarith)
    have h2 : 11 / 10 * (6 * (E * (3 * (K ^ 2 * p)))) ≤ 20 * K ^ 2 * η := by
      have h3 := mul_le_mul_of_nonneg_left b.Ep (by positivity : 0 ≤ K ^ 2)
      nlinarith [mul_nonneg (sq_nonneg K) hEp0]
    linarith [H.m4]
  have hC : Cm8 P.p A.k A.gM cs Cd Cc c₁ (9 / 10 * A.γ) h (P.s h) Rc cR := by
    refine ⟨G.B h hh, by rw [hP.hδ, hP.hMc]; exact H.hd, hCd, by rw [hP.hδ, hP.hMc]; exact H.hcm, hCc, by positivity, by linarith, by linarith, G.s1 h hh, G.sn h hh, hc0, ?_, ?_, hx1, by have := G.s1 h hh; omega, ?_, ?_, ?_⟩
    · exact (hcy (9 * Cd) (by linarith)).trans H.m2
    · have h1 : Cc * (A.k.Cm * (9 * Cd * cR)) = 9 * X * cR := by rw [hXd]; ring
      rw [h1]; exact (hcy (9 * X) (by linarith)).trans H.m3
    · have h1 : 44 * (A.k.Cm * (9 * Cd * cR)) ≤ 1 / 11 := by
        have h2 := (hcy (11 * 396 * (A.k.Cm * Cd)) (by linarith)).trans H.m1
        linarith
      have h3 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 11) (by norm_num) (by norm_num)
      exact (Real.exp_le_exp.2 h1).trans (h3.trans (by norm_num))
    · exact (hcy 2000 (by linarith)).trans H.m1
    · have h1 : 6000 * ρ ≤ 60 * E := by linarith
      have h2 := (hηy 60 (by have := hKp 0 (by norm_num); rw [pow_zero] at this; linarith))
      linarith
  have hC7 : C7 P.p A.k cs Cd (P.s h) cR P.c₇ (P.Omg K h) := by
    rw [hc7]
    have hom : P.Omg K h = K ^ 6 * (P.rh h * P.p.eh h * P.pk h) := by unfold RPar.Omg; ring
    refine ⟨by rw [hom]; exact mul_nonneg (by positivity) b.om0, ?_, mul_le_mul_of_nonneg_right Q.K4 hc0.le, (hcy K (by linarith)).trans H.m2, ?_⟩
    · have h1 := b.om
      have h2 := b.rom
      have h3 : 2 * (P.s h : ℝ) * P.Omg K h ≤ 2 * K ^ 8 * η := by
        rw [hom]
        calc 2 * (P.s h : ℝ) * (K ^ 6 * (P.rh h * P.p.eh h * P.pk h)) ≤ 2 * (r / 10) * (K ^ 6 * (9 / 4 * (r * E * p))) := by
              refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_nonneg (by positivity) b.om0) (by positivity)
          _ = 9 / 20 * K ^ 6 * (r * (r * E * p)) := by ring
          _ ≤ 9 / 20 * K ^ 6 * (4 * K ^ 2 * η) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hK0 8) he0.le]
      have h4 := hηy (2 * K ^ 8) (by have := hKp 8 (by norm_num); linarith)
      nlinarith
    · calc A.k.Cm * (K * cR) = (A.k.Cm * K) * cR := by ring
        _ ≤ m := hcy _ (by linarith)
        _ ≤ cs := H.m5
  refine ⟨⟨hC, hC7, by linarith, by positivity, by positivity, hσ, hσn, ?_⟩, ⟨by positivity, b.xh0, ?_, ?_, ?_, ?_⟩, ⟨f1, ?_, ?_, ?_⟩⟩
  · rw [hek]
    have h1 := hηy (600 * K ^ 2) (by have := hKp 2 (by norm_num); linarith)
    have h2 := mul_le_mul_of_nonneg_left b.Ep (by positivity : 0 ≤ 600 * K ^ 2)
    nlinarith
  · have h1 := hηy (4 * K ^ 5) (by have := hKp 5 (by norm_num); linarith)
    have h2 := mul_le_mul_of_nonneg_left b.rEp (by positivity : 0 ≤ 2 * K ^ 4)
    calc 2 * r * (E * (K ^ 4 * p)) = 2 * K ^ 4 * (r * (E * p)) := by ring
      _ ≤ 2 * K ^ 4 * (2 * K * η) := h2
      _ = 4 * K ^ 5 * η := by ring
      _ ≤ 1 := h1.trans hc1
  · have h1 := hηy (5 * (2 + 2 * K ^ 4)) (by have := hKp 0 (by norm_num); have := hKp 4 (by norm_num); rw [pow_zero] at *; linarith)
    have h2 := mul_le_mul_of_nonneg_left b.sEp (by positivity : 0 ≤ 2 * K ^ 4)
    have h3 : Real.sqrt E * (K ^ 4 * p) = K ^ 4 * (Real.sqrt E * p) := by ring
    rw [h3]
    linarith [b.xh1, H.m2, A.k.c₂_le]
  · have h1 := hηy (6 * K ^ 5) (by have := hKp 5 (by norm_num); linarith)
    have h2 := mul_le_mul_of_nonneg_left b.rEp (by positivity : 0 ≤ 3 * K ^ 4)
    calc 3 * r * (E * (K ^ 4 * p)) = 3 * K ^ 4 * (r * (E * p)) := by ring
      _ ≤ 3 * K ^ 4 * (2 * K * η) := h2
      _ = 6 * K ^ 5 * η := by ring
      _ ≤ A.k.c₁ := h1.trans (hcm.trans H.m4)
  · have h1 := (hP.side_le (h + 1) hh).2
    have h2 := G.big h hh
    omega
  · rw [hek]
    have hom : P.Omg K h = K ^ 6 * (P.rh h * P.p.eh h * P.pk h) := by unfold RPar.Omg; ring
    have hom1 : P.Omg K (h + 1) = K ^ 6 * (r * (E * p)) := by unfold RPar.Omg; ring
    have h1 : P.Omg K h / 25 ≤ 9 / 100 * (K ^ 6 * (r * (E * p))) := by
      rw [hom]; have h2 := mul_le_mul_of_nonneg_left b.om (by positivity : 0 ≤ K ^ 6); linarith
    have h3 : 2 * (A.k.Cm * tauD A.k A.gM Cd Cc cR Rc (6 * (E * (3 * (K ^ 2 * p))))) ≤ 42 * K ^ 3 * (E * p) := by
      unfold tauD; rw [← hρd]
      have h4 : 100 * ρ + 11 / 10 * (6 * (E * (3 * (K ^ 2 * p)))) ≤ 21 * K ^ 2 * (E * p) := by nlinarith [mul_nonneg (sub_nonneg.2 hK2) hEp0]
      have h5 := mul_le_mul Q.K3 h4 (by positivity) hK0
      linarith
    have h6 : 42 * K ^ 3 * (E * p) ≤ 1 / 10 * (K ^ 6 * (r * (E * p))) := by
      have h7 : 420 * K ^ 3 ≤ K ^ 6 * r := by
        have h8 : (1 : ℝ) ≤ K ^ 3 := one_le_pow₀ hK1
        have h9 : K ^ 3 * 1 ≤ K ^ 3 * K ^ 3 := mul_le_mul_of_nonneg_left h8 (by positivity)
        calc 420 * K ^ 3 ≤ (K ^ 3 * K ^ 3) * 1000 := by linarith
          _ ≤ (K ^ 3 * K ^ 3) * r := mul_le_mul_of_nonneg_left hr1 (by positivity)
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_right h7 hEp0
      linarith
    have h10 : 0 ≤ K ^ 6 * (r * (E * p)) := by positivity
    rw [hom1]; linarith
  · have h1 := hηy (2 * (2 + 2 * K ^ 4 + 6 * K ^ 6)) (by have := hKp 0 (by norm_num); have := hKp 4 (by norm_num); have := hKp 6 (by norm_num); rw [pow_zero] at *; linarith)
    have h2 := mul_le_mul_of_nonneg_left b.sEp (by positivity : 0 ≤ 2 * K ^ 4)
    have h3 : Real.sqrt E * (K ^ 4 * p) = K ^ 4 * (Real.sqrt E * p) := by ring
    have h4 := mul_le_mul_of_nonneg_left b.rEp (by positivity : 0 ≤ 3 * K ^ 4)
    have h5 : A.k.Cm * (3 * r * (E * (K ^ 4 * p))) ≤ 6 * K ^ 6 * η := by
      calc A.k.Cm * (3 * r * (E * (K ^ 4 * p))) ≤ K * (3 * K ^ 4 * (2 * K * η)) := mul_le_mul Q.K3 (by calc 3 * r * (E * (K ^ 4 * p)) = 3 * K ^ 4 * (r * (E * p)) := by ring
                                                                                                    _ ≤ _ := h4) (by positivity) hK0
        _ = _ := by ring
    rw [h3]
    linarith [b.xh1]
  · have hom1 : P.Omg K (h + 1) = K ^ 6 * (r * (E * p)) := by unfold RPar.Omg; ring
    rw [hom1]
    have h1 : 12 * A.k.Cm ≤ K ^ 2 := by nlinarith [Q.K3]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ K ^ 4 * (r * (E * p)))
    calc 2 * (A.k.Cm * (3 * r * (E * (K ^ 4 * p)))) = 1 / 2 * (12 * A.k.Cm * (K ^ 4 * (r * (E * p)))) := by ring
      _ ≤ 1 / 2 * (K ^ 2 * (K ^ 4 * (r * (E * p)))) := by linarith
      _ = _ := by ring

end
end AdS
end PaperLean

/-! # Part 24: the lemma `AdmStepN` -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

/-- **the common form with the constants of this module**, from another lemma of the same form. -/
theorem rlem_k [LamR] (C' C : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop) (h' : RLem C')
    (H : ∀ (A : RBase) (Cd Cc c₁ cs m K cR η : ℝ), Kst A Cd Cc c₁ cs m → Kch A Cd Cc m K cR η → ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η → C' A K cR P → C A K cR P) : RLem C := by
  intro δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, H'⟩ := h' δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨Cd, hCd, hd⟩ := CoP.dat_bd hδ hMc hg hg1 k
  obtain ⟨Cc, c₁, hCc, hc₁, -, hcm⟩ := cmpP hδ hMc hg hg1 F1
  obtain ⟨cs, hcs, hcs', hGS⟩ := gaugeSol δ Mc gM k hδ hMc hg hg1 F1
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, fun A hA e1 e2 e3 e4 e5 κ₁ ε e6 e7 => ?_⟩
  obtain ⟨Cd', K₀, b1, b2, HK⟩ := H' A hA e1 e2 e3 e4 e5 κ₁ ε e6 e7
  clear H'
  subst e1 e2 e3 e4
  have hCm := A.k.Cm_le
  set m := min 1 (min A.k.c₂ (min c₁ (min A.k.c₁ cs))) with hm
  have hm0 : 0 < m := lt_min one_pos (lt_min A.k.c₂_pos (lt_min hc₁ (lt_min A.k.c₁_pos hcs)))
  have r2 : m ≤ min A.k.c₂ (min c₁ (min A.k.c₁ cs)) := min_le_right _ _
  have r3 : m ≤ min c₁ (min A.k.c₁ cs) := r2.trans (min_le_right _ _)
  have r4 : m ≤ min A.k.c₁ cs := r3.trans (min_le_right _ _)
  have hKst : Kst A Cd Cc c₁ cs m := ⟨hA, hd, hcm, fun M N h _ hh K => hGS M N h hh K, hCd, hCc, hcs, hcs', hm0, min_le_left _ _, r2.trans (min_le_left _ _), r3.trans (min_le_left _ _), r4.trans (min_le_left _ _), r4.trans (min_le_right _ _)⟩
  refine ⟨Cd', max K₀ (1000 + 80 / A.gM + A.k.Cm + Cd), b1, b2.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨cR₀, d1, Hc⟩ := HK K ((le_max_left _ _).trans hK)
  have hK' := (le_max_right _ _).trans hK
  have hgi : 0 < 80 / A.gM := by positivity
  have hK1 : 1000 ≤ K := by linarith
  have hX : 0 < A.k.Cm * Cd * Cc := by positivity
  have hK00 : 0 < K := by linarith
  have hY : 0 < 10 ^ 5 * (K * (A.k.Cm * Cd * Cc)) := by positivity
  have hZ : 0 < 10 ^ 7 * (K ^ 10 * (A.k.Cm * Cd * Cc)) := by positivity
  refine ⟨min cR₀ (m / (10 ^ 5 * (K * (A.k.Cm * Cd * Cc)))), lt_min d1 (div_pos hm0 hY), fun cR h0 h1 => ?_⟩
  obtain ⟨η₀, f1, He⟩ := Hc cR h0 (h1.trans (min_le_left _ _))
  refine ⟨min η₀ (cR / (10 ^ 7 * (K ^ 10 * (A.k.Cm * Cd * Cc)))), lt_min f1 (div_pos h0 hZ), fun M κ _ g P hP => ?_⟩
  have hη0 : 0 < min η₀ (cR / (10 ^ 7 * (K ^ 10 * (A.k.Cm * Cd * Cc)))) := lt_min f1 (div_pos h0 hZ)
  refine H A Cd Cc c₁ cs m K cR _ hKst ⟨hK1, ?_, by linarith, by linarith, h0, ?_, hη0, ?_⟩ M κ g P hP (He M κ g P (good_mono hη0 (min_le_left _ _) hP))
  · have h2 : 80 / A.gM ≤ K := by linarith
    rwa [div_le_iff₀ hA.gM_pos, mul_comm] at h2
  · have h2 := h1.trans (min_le_right _ _)
    rwa [le_div_iff₀ hY, mul_comm] at h2
  · have h2 : min η₀ (cR / (10 ^ 7 * (K ^ 10 * (A.k.Cm * Cd * Cc)))) ≤ cR / (10 ^ 7 * (K ^ 10 * (A.k.Cm * Cd * Cc))) := min_le_right _ _
    rwa [le_div_iff₀ hZ, mul_comm] at h2

theorem rlem_true [LamR] : RLem fun _ _ _ => fun {_ _} _ {_} _ => True := by
  intro δ Mc gM k _ _ _ _ _ _ _
  exact ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A _ _ _ _ _ _ κ₁ ε _ _ => ⟨1, 1, le_rfl, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun M κ _ g P _ => trivial⟩⟩⟩⟩

end
end AdS

noncomputable section

/-- **L1. One step keeps admissible families**, with the norms of the gauge functions. -/
theorem admStepN_of [LamR] (hL : EffLin) (hC : EffCen) : AdmStepN := by
  refine AdS.rlem_k _ _ AdS.rlem_true fun A Cd Cc c₁ cs m K cR η hKst hKch M κ _ g P hP _ => ?_
  intro h hh K₁ J w s sL r r' hr hr' Y hσ _ _ hs' hA S hS lab hlab hD
  obtain ⟨nm, nh, nf⟩ := AdS.nums hKst hKch hP hh
  obtain ⟨G, hbig, -, -⟩ := AdS.gd_of hKst hKch hP (by omega)
  have hs1 : SysH g.N (h + 1) (9 / 10 * A.γ) (s.prod sL) := AdS.sys_fst hs'.2
  exact ⟨fun ω κ₁ x => AdS.gamP P h cR s (HO (stK K₁ J κ₁) h) (fun ω => Y ω κ₁) (fstO ω) x,
    AdS.stepP hL hC (by rw [hP.hδ, hP.hMc]; exact hKst.ok.F3) G hbig hh nm nh nf hs1 hσ hA hS hlab hD⟩

end

end PaperLean

/-! # Part 25: the tower of centres -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η : ℝ}
variable {Cd Cc c₁ cs m : ℝ}

/-- the sizes of the fields along the tower. -/
theorem numsU (H : Kst A Cd Cc c₁ cs m) (Q : Kch A Cd Cc m K cR η) (hP : P.Good A K cR η) {h : ℕ} (hh : h < g.N) :
    P.Usz K h ≤ cR ∧ P.Usz K h / 5 + A.k.Cm * tauD A.k A.gM Cd Cc cR ((P.s h - 1) / 2) (6 * (P.p.ek h * (3 * (K ^ 2 * P.pk (h + 1))))) ≤ P.Usz K (h + 1) ∧
      2 * (P.p.xh (h + 1) + Real.sqrt (P.p.eh (h + 1)) * (K ^ 4 * P.pk (h + 1))) + A.k.Cm * (3 * (P.rh (h + 1) : ℝ) * (P.p.eh (h + 1) * (K ^ 4 * P.pk (h + 1)))) ≤ P.Usz K (h + 1) := by
  obtain ⟨-, -, nf⟩ := nums H Q hP hh
  obtain ⟨G, hrh, hB, hc7⟩ := gd_of H Q hP (by omega)
  have b := hB h hh
  have hK := Q.K1
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have he0 := Q.e0
  have hη1 : η ≤ 1 := by
    have h1 := (P.p.x₀ * 5 ^ g.N); have := b.L1
    have h2 := hP.L_large (h + 1) hh
    by_contra hn
    push Not at hn
    have hX : 1 ≤ A.k.Cm * Cd * Cc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le A.k.Cm_le H.Cd1) H.Cc1
    have h3 : 1 ≤ K ^ 10 * (A.k.Cm * Cd * Cc) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) hX
    have h4 : 1 ≤ K * (A.k.Cm * Cd * Cc) := one_le_mul_of_one_le_of_one_le hK1 hX
    have h5 := Q.e1; have h6 := Q.c1; have h7 := H.m1; have h8 := Q.c0
    have h9 : 1 * η ≤ 10 ^ 7 * (K ^ 10 * (A.k.Cm * Cd * Cc)) * η := mul_le_mul_of_nonneg_right (by linarith) he0.le
    have h10 : 1 * cR ≤ 10 ^ 5 * (K * (A.k.Cm * Cd * Cc)) * cR := mul_le_mul_of_nonneg_right (by linarith) h8.le
    linarith
  have H1 := good_mono he0 hη1 hP
  have hLL : P.LL h ≤ P.LL (h + 1) := by
    rw [GeP.LL_eq H1 (h + 1), GeP.LL_eq H1 h, show ((g.N - h : ℕ) : ℝ) = ((g.N - (h + 1) : ℕ) : ℝ) + 1 by rw [show g.N - h = (g.N - (h + 1)) + 1 by omega]; push_cast; ring]
    have a2 : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
    linarith
  have hLh : 0 ≤ P.LL h := by have := GeP.LL_ge H1 hh.le; linarith
  have hpk : P.pk h ≤ P.pk (h + 1) := pow_le_pow_left₀ hLh hLL 8
  have hpk0 : 0 ≤ P.pk h := pow_nonneg hLh 8
  have hehp : 0 < P.p.eh h := by have := hP.e_pos; unfold Par.eh; positivity
  set E := P.p.eh (h + 1) with hE
  set p := P.pk (h + 1) with hp
  set r : ℝ := (P.rh (h + 1) : ℝ) with hr
  have hE0 := b.E0
  have hp0 : 0 ≤ p := by linarith [b.p1]
  have hr1 : 1000 ≤ r := by rw [hr]; exact_mod_cast G.big h hh
  have hsq : Real.sqrt (P.p.eh h) ≤ 3 / 2 * Real.sqrt E := by
    have a1 : P.p.eh h ≤ 9 / 4 * E := by
      rw [hE]; unfold Par.eh
      rw [show g.N - h = (g.N - (h + 1)) + 1 by omega, pow_succ]
      have a1 : Real.sqrt 5 ≤ 9 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have a2 : 0 ≤ P.p.e₀ * Real.sqrt 5 ^ (g.N - (h + 1)) := by have := hP.e_pos; positivity
      nlinarith
    refine (Real.sqrt_le_sqrt a1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrm : (P.rh h : ℝ) ≤ r := by rw [hr]; exact_mod_cast hP.rh_mono h
  have hs0 := Real.sqrt_nonneg E
  have hEs : E ≤ Real.sqrt E := by
    have h1 := Real.mul_self_sqrt hE0.le
    have h2 : Real.sqrt E ≤ 1 := Real.sqrt_le_one.2 b.E1
    nlinarith
  set V := r * (Real.sqrt E * p) with hV
  have hV0 : 0 ≤ V := by positivity
  have hrsp : (P.rh h : ℝ) * Real.sqrt (P.p.eh h) * P.pk h ≤ 3 / 2 * V := by
    calc (P.rh h : ℝ) * Real.sqrt (P.p.eh h) * P.pk h ≤ r * (3 / 2 * Real.sqrt E) * p := mul_le_mul (mul_le_mul hrm hsq (Real.sqrt_nonneg _) (by positivity)) hpk hpk0 (by positivity)
      _ = _ := by rw [hV]; ring
  have hxh : P.p.xh h = 5 * P.p.xh (h + 1) := by unfold Par.xh; rw [show g.N - h = (g.N - (h + 1)) + 1 by omega, pow_succ]; ring
  have hUn : P.Usz K (h + 1) = K ^ 6 * (P.p.xh (h + 1) + V) := by unfold RPar.Usz; rw [hV]; ring
  have hU : P.Usz K h ≤ K ^ 6 * (5 * P.p.xh (h + 1) + 3 / 2 * V) := by
    unfold RPar.Usz; rw [hxh]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hOm : P.Omg K (h + 1) ≤ K ^ 6 * V := by
    unfold RPar.Omg; rw [hV]
    calc K ^ 6 * P.rh (h + 1) * P.p.eh (h + 1) * P.pk (h + 1) = K ^ 6 * (r * (E * p)) := by rw [hr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEs hp0) (by positivity)) (by positivity)
  have hOm0 : 0 ≤ P.Omg K h / 25 := by have := b.om0; unfold RPar.Omg; have h2 : 0 ≤ K ^ 6 * (P.rh h * P.p.eh h * P.pk h) := by positivity
                                       linarith
  have hKV : 0 ≤ K ^ 6 * V := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- the size of the fields is small
    have hV2 : V ≤ 2 * K * η := by
      have h1 := hP.rh_up (h + 1) (by omega) hh
      have h2 := hP.small (h + 1) hh
      set L := P.LL (h + 1)
      have hL1 : 1 ≤ L := by linarith [b.L1]
      have h3 : Real.sqrt E = Real.exp (-(1 / 2 * L)) := by
        rw [hE, eh_exp hP.e_pos, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; congr 1; ring
      have h4 : L ^ 9 * Real.sqrt E ≤ η := by
        rw [h3]
        refine le_trans (mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num : 9 ≤ 100)) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)) h2
      calc V ≤ 2 * K * L * (Real.sqrt E * p) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * K * (L ^ 9 * Real.sqrt E) := by rw [hp]; unfold RPar.pk; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
    have hX : 1 ≤ A.k.Cm * Cd * Cc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le A.k.Cm_le H.Cd1) H.Cc1
    refine hU.trans (le_trans ?_ Q.e1)
    have h1 : 5 * P.p.xh (h + 1) + 3 / 2 * V ≤ 8 * K * η := by have := b.xh1; nlinarith
    calc K ^ 6 * (5 * P.p.xh (h + 1) + 3 / 2 * V) ≤ K ^ 6 * (8 * K * η) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * K ^ 7 * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have h2 : K ^ 7 ≤ K ^ 10 := pow_le_pow_right₀ hK1 (by norm_num)
        have h3 : K ^ 10 ≤ K ^ 10 * (A.k.Cm * Cd * Cc) := le_mul_of_one_le_right (by positivity) hX
        have h4 : 0 ≤ K ^ 7 := by positivity
        linarith) he0.le
  · have h1 := nf.f2
    rw [hUn]
    have h2 : P.Usz K h / 5 ≤ K ^ 6 * (P.p.xh (h + 1) + 3 / 10 * V) := by linarith
    linarith
  · have h1 := nf.f4
    rw [hUn]
    have h2 : 2 * (Real.sqrt E * (K ^ 4 * p)) ≤ 1 / 2 * (K ^ 6 * V) := by
      have h3 : 4 * K ^ 4 ≤ K ^ 6 * r := by
        have h4 : K ^ 4 ≤ K ^ 6 := pow_le_pow_right₀ hK1 (by norm_num)
        have h5 : 0 ≤ K ^ 6 := by positivity
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ Real.sqrt E * p)
      rw [hV]; linarith
    have h3 : 2 * P.p.xh (h + 1) ≤ K ^ 6 * P.p.xh (h + 1) := mul_le_mul_of_nonneg_right (by have : K ^ 1 ≤ K ^ 6 := pow_le_pow_right₀ hK1 (by norm_num); linarith) b.xh0
    linarith

end
end AdS
end PaperLean

/-! # Part 26: the tower of centres: the induction -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace AdS

noncomputable section

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η : ℝ}
variable {Cd Cc c₁ cs m : ℝ}

theorem stK_nil (σ : Fam g) (κ₁ : ↥(∅ : Fam g) → Bool) : stK σ ∅ κ₁ = σ := by unfold stK; simp

theorem admSys_nil {γ : ℝ} (hγ : 0 < γ) (i : ℕ) (s : Sys (Si (side M g.N))) (hs : SysH g.N i (9 / 10 * γ) s) : AdmSys γ i s (∅ : Fam g) 0 le_rfl := by
  refine ⟨by positivity, fun q q' T => ?_⟩
  have h2 : ∀ q, (sysJ i s (∅ : Fam g) 0 le_rfl).wt q T = s.wt q (lft T) := fun q => by
    have e : rgt (I := s.I) (I' := ((regW i (∅ : Fam g) 0 le_rfl).swi).I) T = ∅ := by
      ext c; exact absurd c.2 (Finset.notMem_empty _)
    exact (congrArg (fun t => s.wt q (lft T) * (regW i (∅ : Fam g) 0 le_rfl).swi.wt q t) e).trans ((congrArg (s.wt q (lft T) * ·) (Sys.wt_empty _ q)).trans (mul_one _))
  rw [h2, h2]; exact hs q q' _

/-- the data and the angles of one reference, at any height. -/
theorem dat_pt (H : Kst A Cd Cc c₁ cs m) (hP : P.Good A K cR η) {i : ℕ} (hi : i ≤ g.N) (hx : P.p.x₀ * 5 ^ (g.N - i) ≤ A.k.c₂) {F : FF M g.N} (h1 : P.p.CritF i F) (h2 : F.Real) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ A.k.c₀) (h3 : FBd g.N i (SysPt _) (fun _ => F) c) :
    (∀ x, ‖F.dat i P.p.x₀ x‖ ≤ Cd * c * (1 / 5 : ℝ) ^ (g.N - i)) ∧ ∀ b, |ang i F b| ≤ Cd * c := by
  have hd : DatP P.p.δ P.p.Mc A.gM A.k Cd := by rw [hP.hδ, hP.hMc]; exact H.hd
  have H' := hd M g.N i hi P.p.K P.p.x₀ hP.x_pos.le hx (SysPt _) (sysPt_h i H.ok.gM_pos.le) (fun _ => F) c hc hc' (fun _ => h1) h3 i le_rfl hi
  refine ⟨fun x => ?_, fun b => ?_⟩
  · have := CeP.pt_norm (H' (MiP.lft hi x) 0).1
    rwa [MiP.prj_lft] at this
  · have := CeP.pt_norm (H' (MiP.lft hi b.1) b.2).2.2
    rw [MiP.prj_lft] at this
    have e : ‖((ang i F b : ℝ) : ℂ)‖ ≤ 5 ^ (g.N - i) * (Cd * c * (1 / 5 : ℝ) ^ (g.N - i)) := by
      rw [ang_eq hi h2, norm_mul]
      have h5 : ‖(5 : ℂ) ^ (g.N - i)‖ = 5 ^ (g.N - i) := by rw [norm_pow]; norm_num
      rw [h5]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [nr] at e
    refine e.trans (le_of_eq ?_)
    linear_combination (Cd * c) * p5 (g.N - i)

/-- **the sizes of the fields at one height** of the tower. -/
theorem tow_fin (H : Kst A Cd Cc c₁ cs m) (Q : Kch A Cd Cc m K cR η) (hP : P.Good A K cR η) (hrh : ∀ h, 25 ≤ P.rh h) {i : ℕ} (hi : i ≤ g.N) {σ : Fam g} {w : Wd M} {y : Yy (side M i)} (hA : P.Adm K cR 1 i (SysPt _) σ ∅ w (fun _ _ => y)) (hU : P.RefU K i σ y)
    (q : Si (side M i)) (hq : ∀ x, dT x q ≤ P.rh i → x ∉ dpS σ i) : P.p.eh i * ‖y.1 q‖ ≤ K * P.Usz K i ∧ ∀ p : Pl (side M i), p.1 = q → |Complex.arg (plaqU (cl y.2) p)| ≤ P.Omg K i := by
  have hCm := A.k.Cm_le; have hCd := H.Cd1; have hCc := H.Cc1
  have hX : 1 ≤ A.k.Cm * Cd * Cc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCm hCd) hCc
  have hK := Q.K1
  have hK0 : 0 ≤ K := by linarith
  have hc0 := Q.c0
  have hCdX : Cd ≤ A.k.Cm * Cd * Cc := by
    have h1 : Cd ≤ A.k.Cm * Cd := le_mul_of_one_le_left (by linarith) hCm
    exact h1.trans (le_mul_of_one_le_right (by positivity) hCc)
  have hKX : A.k.Cm * Cd * Cc ≤ K * (A.k.Cm * Cd * Cc) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hcy : 100 * Cd * cR ≤ m := (mul_le_mul_of_nonneg_right (by linarith) hc0.le).trans Q.c1
  have hηc : η ≤ cR := by
    refine le_trans ?_ Q.e1
    exact le_mul_of_one_le_left Q.e0.le (by have : 1 ≤ K ^ 10 * (A.k.Cm * Cd * Cc) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hX; linarith)
  have hcR1 : cR ≤ Cd * cR := le_mul_of_one_le_left hc0.le hCd
  have hm1 := H.m1; have hm2 := H.m2; have hc02 := A.k.c₂_le
  have hx : P.p.x₀ * 5 ^ (g.N - i) ≤ A.k.c₂ := by
    refine le_trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hP.x_pos.le).trans hP.x_le) ?_
    linarith
  have heh : 0 < P.p.eh i := by have := hP.e_pos; unfold Par.eh; positivity
  have hu : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - i) := by positivity
  have hq0 : dT q q ≤ P.rh i := by rw [MiP.dT_self]; exact Nat.zero_le _
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  obtain ⟨lam, F, b1, b2, b3⟩ := hA.A3 (fun _ => false) q (by rw [stK_nil]; exact hq)
  rw [one_mul] at b1
  have b3 := b3 ω₀
  have b2 := b2 ω₀
  have b1 := pt_all b1 ω₀
  -- the scalar field by the bound of the data
  have hz : ∀ (lam : Si (side M i) → ℝ) (F : FF M g.N) (c : ℝ), P.IsRef i F y lam q (P.rh i) → FBd g.N i (SysPt _) (fun _ => F) c → 0 ≤ c → c ≤ A.k.c₀ → P.p.eh i * ‖y.1 q‖ ≤ Cd * c := fun lam F c r1 r2 r3 r4 => by
    have h1 := (dat_pt H hP hi hx r1.crit r1.real r3 r4 r2).1 q
    rw [r1.z q hq0, norm_mul, norm_mul, CoP.nexp, mul_one, nr, abs_of_nonneg (eps_pos hP.e_pos).le, ← eps_eh] at h1
    have h2 : (1 / 5 : ℝ) ^ (g.N - i) * (P.p.eh i * ‖y.1 q‖) ≤ (1 / 5 : ℝ) ^ (g.N - i) * (Cd * c) := by linarith
    exact le_of_mul_le_mul_left h2 hu
  constructor
  · by_cases hsm : P.Usz K i ≤ A.k.c₀
    · obtain ⟨lam', F', d1, d2, -⟩ := hU q hq
      have hU0 : 0 ≤ P.Usz K i := by
        have h1 := (d2.α_le ((MiP.lft hi q), 0)).nonneg
        exact nonneg_of_mul_nonneg_left h1 hu
      exact (hz lam' F' _ d1 d2 hU0 hsm).trans (mul_le_mul_of_nonneg_right Q.K4 hU0)
    · push Not at hsm
      have h1 := hz lam (F ω₀) cR b3 b1 hc0.le (by linarith)
      have h2 := A.k.c₀_pos
      nlinarith
  · intro p hp
    have hrg := hrh i
    have hang := (dat_pt H hP hi hx b3.crit b3.real hc0.le (by linarith) b1).2
    have hball : ∀ x, dT x q ≤ 2 → dT x q ≤ P.rh i := fun x hx => by omega
    have hpB : pB (P.rh i) q p := fun a b => by
      refine hball _ ?_
      rw [← hp]
      have a1 := MiP.dT_ev p.1 (a : ℕ) p.2.1.1
      have a2 := MiP.dT_ev (p.1 + (a : ℕ) • ev _ p.2.1.1) (b : ℕ) p.2.1.2
      have a3 := MiP.dT_tri p.1 (p.1 + (a : ℕ) • ev _ p.2.1.1) (p.1 + (a : ℕ) • ev _ p.2.1.1 + (b : ℕ) • ev _ p.2.1.2)
      rw [MiP.dT_comm]; have := a.2; have := b.2; omega
    rw [ref_pl (fun b h1 h2 => ref_u hi b3 h1 h2) hpB ((cuR_le hang p).trans (by linarith))]
    refine cu_avg hi p fun p' hp' => ?_
    have h1 := b2 p' (by rw [← hp]; omega)
    rwa [one_mul] at h1

/-- the configurations of the tower as configurations of a step. -/
theorem tow_succ (σ : Fam g) (w : Wd M) (y₀ : Yy (side M 0)) (i : ℕ) : P.tow σ w y₀ (i + 1) = P.cn i σ (P.tow σ w y₀ i) w fun u => P.shf i σ (P.tow σ w y₀ i) w u + 0 := rfl

theorem gY_one {n : ℕ} (Y : Yy n) : gY (fun _ => 1) Y = Y := by
  refine Prod.ext (funext fun x => by simp [gY]) (funext fun b => ?_)
  show (1 : Circle) * Y.2 b * (1 : Circle)⁻¹ = Y.2 b
  rw [one_mul, inv_one, mul_one]

/-- **one step of the tower.** -/
theorem tow_step (hL : EffLin) (hC : EffCen) (H : Kst A Cd Cc c₁ cs m) (Q : Kch A Cd Cc m K cR η) (hP : P.Good A K cR η) {i : ℕ} (hi : i < g.N) {σ : Fam g} (hσ : IsFam g σ) {w : Wd M} {y : Yy (side M i)} (hA : P.Adm K cR 1 i (SysPt _) σ ∅ w (fun _ _ => y)) (hU : P.RefU K i σ y)
    (hS : P.ShOK K i σ ∅ fun κ₁ => P.shf i (stK σ ∅ κ₁) y w) : let y' := P.cn i σ y w fun u => P.shf i σ y w u + 0
    P.Adm K cR 1 (i + 1) (SysPt _) σ ∅ w (fun _ _ => y') ∧ P.RefU K (i + 1) σ y' := by
  intro y'
  obtain ⟨nm, nh, nf⟩ := nums H Q hP hi
  obtain ⟨u1, u2, u3⟩ := numsU H Q hP hi
  obtain ⟨G, hbig, hB, -⟩ := gd_of H Q hP (by omega)
  have b := hB i hi
  have hγ := H.ok.γ_pos
  have hc0 := Q.c0
  have F3 : MinF3 P.p.δ P.p.Mc A.gM A.k := by rw [hP.hδ, hP.hMc]; exact H.ok.F3
  let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
  have hO0 : 0 ≤ P.Omg K (i + 1) := by have := b.E0; have := b.p1; have := Q.K1; unfold RPar.Omg; positivity
  have hsub : ∀ s : Sys (Si (side M g.N)), SysH g.N (i + 1) (9 / 10 * A.γ) (SysPt (Si (side M g.N))) := fun _ => sysPt_h _ (by positivity)
  have hSσ : P.ShOK K i σ ∅ fun _ => P.shf i σ y w := by
    have e : (fun κ₁ : ↥(∅ : Fam g) → Bool => P.shf i (stK σ ∅ κ₁) y w) = fun _ => P.shf i σ y w := funext fun κ₁ => by rw [stK_nil]
    rw [e] at hS; exact hS
  have hA2 : ∀ (ω ω' : (SysPt (Si (side M g.N))).Om) x, (∃ z ∈ RR σ i, dT x z ≤ 4 * P.rh i) → agr y y x := fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  have hA4 : P.OKw K σ w (g.N - i) i y := by have := hA.A4 ω₀ (fun _ => false); rwa [stK_nil] at this
  have hA3 : A3h P K i (SysPt _) σ (fun _ => y) cR := fun q hq => by
    obtain ⟨lam, F, b1, b2, b3⟩ := hA.A3 (fun _ => false) q (by rw [stK_nil]; exact hq)
    rw [one_mul] at b1
    exact ⟨lam, F, b1, fun ω p hp => by have := b2 ω p hp; rwa [one_mul] at this, b3⟩
  have hD0 : DBd g.N (i + 1) (SysPt (Si (side M g.N))) (fun _ => dsZ (n := side M i) (P.p.ep i) fun u => (((0 : Lb (side M i) → ℝ) u : ℝ) : ℂ)) (fun _ => dsZ' (n := side M i) (P.p.ep i) fun u => (((0 : Lb (side M i) → ℝ) u : ℝ) : ℂ)) (fun _ => dsB (n := side M i) (P.p.ep i) fun u => (((0 : Lb (side M i) → ℝ) u : ℝ) : ℂ)) (cR / (40 * A.k.Cm)) := by
    have hz : ∀ n : ℕ, 0 ≤ cR / (40 * A.k.Cm) * (1 / 5 : ℝ) ^ n := fun n => by have := A.k.Cm_le; positivity
    refine ⟨fun x => CeP.nb_pt _ ?_, fun x => CeP.nb_pt _ ?_, fun x μ => CeP.nb_pt _ ?_⟩
    · rw [show dsZ (n := side M i) (P.p.ep i) (fun u => (((0 : Lb (side M i) → ℝ) u : ℝ) : ℂ)) (prj g.N (i + 1) x) = 0 by simp [dsZ], norm_zero]; exact hz _
    · rw [show dsZ' (n := side M i) (P.p.ep i) (fun u => (((0 : Lb (side M i) → ℝ) u : ℝ) : ℂ)) (prj g.N (i + 1) x) = 0 by simp [dsZ'], norm_zero]; exact hz _
    · have e := TaP.extB_smul (n := side M i) 0 (fun _ => (0 : ℂ)) (prj g.N (i + 1) x, μ)
      simp only [zero_mul] at e
      have e2 : dsB (n := side M i) (P.p.ep i) (fun u => (((0 : Lb (side M i) → ℝ) u : ℝ) : ℂ)) (prj g.N (i + 1) x, μ) = 0 := by
        show (P.p.ep i : ℂ) * extB (n := side M i) (fun _ => (((0 : ℝ)) : ℂ)) (prj g.N (i + 1) x, μ) = 0
        rw [Complex.ofReal_zero, e, mul_zero]
      exact le_trans (le_of_eq (norm_eq_zero.2 e2)) (hz _)
  have hgam : GmOK P i cR (SysPt _) (HO σ i) (fun _ => y) fun _ _ => 1 := ⟨fun _ _ _ => rfl, fun x _ F lam _ _ => ⟨-(phs g.N i (foF P.p i (P.s i) (F ω₀) (bl (n := side M i) x)).α x).re, fun ω => by
    rw [show ω = ω₀ from funext fun i => i.elim, add_neg_cancel, neg_zero, Circle.exp_zero]⟩⟩
  -- one reference for a ball that misses the deep sites
  have key : ∀ q, (∀ x, dT x q ≤ P.rh (i + 1) → x ∉ dpS σ (i + 1)) → ∃ (lam : Si (side M (i + 1)) → ℝ) (F : FF M g.N), P.IsRef (i + 1) F y' lam q (P.rh (i + 1)) ∧ FBd g.N (i + 1) (SysPt _) (fun _ => F) (P.Usz K (i + 1)) ∧ FBd g.N (i + 1) (SysPt _) (fun _ => F) (1 / 2 * cR) ∧
      ∀ p : Pl (side M g.N), dT (prj g.N (i + 1) p.1) q ≤ P.rh (i + 1) / 2 → ‖cur F.α p‖ ≤ P.Omg K (i + 1) * (1 / 25 : ℝ) ^ (g.N - (i + 1)) := by
    intro q hq
    have hu : (0 : ℝ) < (1 / 25 : ℝ) ^ (g.N - (i + 1)) := by positivity
    by_cases hlive : ∃ z, z ∉ HO σ i ∧ dT z q ≤ P.rh (i + 1)
    · obtain ⟨z, hz, hzq⟩ := hlive
      obtain ⟨lam, F, d1, d2, d3⟩ := hU (bl (n := side M i) q) (near_live G hi hz (hzq.trans (by omega))).1
      have hF : Rf P.p i (SysPt _) (fun _ => F) cR := ⟨fun _ => d1.crit, fun _ => d1.real, MiP.FBd.mono' d2 u1⟩
      obtain ⟨lam₁, F₁, e1, e2, e3⟩ := refLive hL hC F3 G hi nm (hsub (SysPt _)) (s := SysPt _) (σ := σ) (w := w) (y := fun _ => y) ⟨cR, hc0.le, le_rfl, hA3⟩ hA2 (fun _ => hA4) (S := P.shf i σ y w) (fun u => hSσ.le (fun _ => false) u) (lab := fun _ => 0)
        (fun _ u => by rw [Pi.zero_apply, abs_zero]; have := nm.T0; linarith) hD0 hgam hz hzq (lam := lam) hF fun _ => d1
      have hU0 : 0 ≤ P.Usz K i := nonneg_of_mul_nonneg_left (d2.α_le (0, 0)).nonneg (by positivity)
      refine ⟨lam₁, F₁ ω₀, ?_, MiP.FBd.mono' (MiP.FBd.addCl (fbd_next hi hU0 d2) (e3 ω₀)) u2, MiP.FBd.mono' (pt_all e1 ω₀) nf.f1, fun p hp => ?_⟩
      · have := e2 ω₀; rw [gY_one] at this; exact this
      · have a1 := cur_fcl (e3 ω₀) p
        have a2 := d3 p (half_ball G hi hp)
        have a3 : P.Omg K i * (1 / 25 : ℝ) ^ (g.N - i) = P.Omg K i / 25 * (1 / 25 : ℝ) ^ (g.N - (i + 1)) := by rw [show g.N - i = (g.N - (i + 1)) + 1 by omega, pow_succ]; ring
        rw [a3] at a2
        have a4 := mul_le_mul_of_nonneg_right nf.f2 hu.le
        have a5 := mul_nonneg hO0 hu.le
        linarith
    · have hall : ∀ x, dT x q ≤ P.rh (i + 1) → x ∈ HO σ i := fun x hx => by by_contra hn; exact hlive ⟨x, hn, hx⟩
      obtain ⟨lam₁, F, e1, e2, e3⟩ := refHeld (s := SysPt _) F3 G hi nh (y := fun _ => y) hA2 (fun _ => hA4) (l := fun _ u => P.shf i σ y w u + 0) (gam := fun _ _ => 1) (fun _ _ _ => rfl) hall hq ω₀
      refine ⟨lam₁, F, ?_, MiP.FBd.mono' e2 u3, MiP.FBd.mono' e2 nf.f3, fun p _ => (e3 p).trans (mul_le_mul_of_nonneg_right (by linarith [nf.f4]) hu.le)⟩
      have := e1 ω₀; rw [gY_one] at this; exact this
  refine ⟨⟨fun ω κ₁ κ₂ c => absurd c.2 (Finset.notMem_empty _), fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun κ₁ q hq => ?_, fun ω κ₁ => ?_⟩, fun q hq => ?_⟩
  · rw [stK_nil] at hq
    obtain ⟨lam, F, f1, f2, f3, f4⟩ := key q hq
    exact ⟨lam, fun _ => F, MiP.FBd.mono' f3 (by linarith), fun _ p hp => by rw [one_mul]; exact f4 p hp, fun _ => f1⟩
  · rw [stK_nil]
    have hO := hA4
    rw [show g.N - i = (g.N - (i + 1)) + 1 by omega] at hO
    refine OKw_loc G K σ w (g.N - (i + 1)) (i + 1) (by omega) _ _ (fun x hx => ?_) hO.2.2.2
    refine cn_held σ w y 0 _ fun x' hx' => ?_
    by_contra hn
    obtain ⟨z, hz, hd⟩ := hx
    have a1 := GeP.far_RR (G.pav i hi) hn hz
    have a2 := MiP.dT_tri x' x z
    rw [MiP.dT_comm x' x] at a2
    have a3 := G.big i hi
    omega
  · obtain ⟨lam, F, f1, f2, f3, f4⟩ := key q hq
    exact ⟨lam, F, f1, f2, f4⟩

end
end AdS

noncomputable section

/-- **the tower of centres.** The bound of the shift is the lemma `ShiftBd`. -/
theorem towBd_of [LamR] (hL : EffLin) (hC : EffCen) (hSh : ShiftBd) : TowBd := by
  refine AdS.rlem_k _ _ hSh fun A Cd Cc c₁ cs m K cR η hKst hKch M κ _ g P hP hS => ?_
  intro σ w y₀ hσ hA hU
  have hrh : ∀ h, 25 ≤ P.rh h := fun h => by
    have h1 : P.rh 0 ≤ P.rh h := monotone_nat_of_le_succ hP.rh_mono (Nat.zero_le h)
    have h2 := Nat.le_of_dvd (by rw [hP.rh_zero.1, ← hP.rh_zero.2]; exact g.r_pos) (hP.rh_dvd 0)
    omega
  have key : ∀ i, i ≤ g.N → P.Adm K cR 1 i (SysPt _) σ ∅ w (fun _ _ => P.tow σ w y₀ i) ∧ P.RefU K i σ (P.tow σ w y₀ i) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hA, hU⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2⟩ := ih (by omega)
      have hγ := hKst.ok.γ_pos
      have a3 := (hS i (by omega) σ ∅ w (SysPt _) 0 le_rfl (fun _ _ => P.tow σ w y₀ i) (by rw [Finset.union_empty]; exact hσ) (Finset.disjoint_empty_right _) (AdS.admSys_nil hγ i _ (AdS.sysPt_h i (by positivity))) a1 fun j => j.elim).2.1
      exact AdS.tow_step hL hC hKst hKch hP (by omega) hσ a1 a2 a3
  intro i hi
  obtain ⟨a1, a2⟩ := key i hi
  exact ⟨a1, a2, AdS.tow_fin hKst hKch hP hrh hi a1 a2⟩

end

end PaperLean

namespace PaperLean

/-- **L1 with norms**: one step keeps admissible families. -/
theorem admStepN [LamR] : AdmStepN := admStepN_of effLin effCen

/-- **L1.** -/
theorem admStep [LamR] : AdmStep := admStep_of_N admStepN

/-- **the tower of centres**, from the bound of the shift (`ShiftBd`, L5). -/
theorem towBd [LamR] (h : ShiftBd) : TowBd := towBd_of effLin effCen h

end PaperLean

#print axioms PaperLean.admStepN
#print axioms PaperLean.admStep
#print axioms PaperLean.towBd
