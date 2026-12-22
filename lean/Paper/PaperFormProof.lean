import PaperLocProof
import PaperEnlProof
import PaperNearProof
import PaperGoodOfBounds
import PaperPinF

/-!
# T15: the form of the unit lattice: `formH : FormH` (statement in Paper/PaperThCG.lean), no hypotheses

`HsF u v = sum over the cubes q of the second derivatives at 0 of en0 . q`, `en0` = energy of the critical configuration of the labels divided by e₀². Notation: `Fv` (PaperLocProof) the critical configuration of the labels, `enR` its energy at a cube in units e₀², `qdR` the second order part.

 * Part A (`uL`, `zL`, `yL`, `FL`): the averages of a real critical configuration of all heights are a tower in the sense of PaperEner, in the gauge of the exact averages (`AlP.avU_eq`, the content of HatLinks): `yL_av` (exact averages), `ker_eq` (the kernels are the exponents `kerE/e₀²`).
 * Part B: `base_eq`, `EE_eq` (the energy of the tower at a cube is `mE/e₀²`), `twH_of` (the hypotheses of the floor: the angles are at most c 5^(-i) at the height i, the scaled fields at most c' 5^(-i)).
 * Part C: `floorF`: lamLo δ₀²/300 (sum of v u ^ 2) ≤ sum over q of enR q v for all small real labels v (from `EwP.flr`, that is EnergyFloor with `EwP.En_le`).
 * Part D: `Hy` (all hypotheses for one set of parameters), `dv2_symm`, `pol` (polarisation), `quad_low`: lamLo δ₀²/300 |x|² ≤ sum over q of qdR q x (floorF at t x, `tay_main` for the remainder of order t³, t to 0).
 * Part E: `qd_move` (one label changes qdR at a far cube by at most exp(-gM d)), `ent`: |HsF u v| ≤ Ceb exp(-(gM/4) d(u,v)); `HsF_symm`, `HsF_low` (floor lamLo δ₀²/150).
 * Part F: `ceil_of` (ceiling by Schur), `ctG` (Combes-Thomas), `form_one`, and `formH`: constants: w small (depends on the base only), δ₀ ≤ w/2, t₀ = δ₀/3, labels up to R = t₀/eh 0, so that `Cq = 128 Ce/t₀²` does not depend on l; l₀ = -log(t₀/16).
-/

section PartA

/-!
# FormH, part A: a real critical configuration as a tower of averages; the floor of its energy in the labels

* `uL`, `zL`, `yL`, `FL` : links, scalar fields, configurations of all heights in the gauge of the exact averages (`AlP.avU_eq`), the curvature of the finest level.
* `yL_av` : the links of the height `j` are the averages of those of the height `j+1`.
* `ker_eq` : the kernel of the tower is the exponent `kerE` divided by `e₀²`; `base_eq` : the finest density is `enD/e₀²`; `EE_eq` : the energy of the tower at a cube is `mE/e₀²`.
* `floorF` : `lamLo δ₀²/300 ∑ v² ≤ ∑ mE/e₀²` for small labels `v`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FoP

variable {M N : ℕ} [NeZero M]

/-- the angle of a link of the height `j` in the gauge of the exact averages. -/
def anL (α : Bf M N) (j : ℕ) (b : Bo (side M j)) : ℝ := (AlP.An N α j b).re + AlP.lm N α j b.1 - AlP.lm N α j (b.1 + ev _ b.2)
def uL (α : Bf M N) (j : ℕ) : Bo (side M j) → Circle := fun b => Circle.exp (anL α j b)
def zL [LamR] (p : Par M N) (F : FF M N) (j : ℕ) : Si (side M j) → ℂ := fun x => Complex.exp (Complex.I * (AlP.lm N F.α j x : ℝ)) * (F.dat j p.x₀ x * ((p.eps j)⁻¹ : ℝ))
def yL [LamR] (p : Par M N) (F : FF M N) (j : ℕ) : Yy (side M j) := (zL p F j, uL F.α j)
def FL [LamR] (p : Par M N) (F : FF M N) (j : ℕ) : Pl (side M j) → ℝ := fun q => Complex.arg (plaqU (cl (yL p F j).2) q) / p.e₀

/-- the smallness of the angles that is needed for the averages. -/
def SmA (α : Bf M N) : Prop := ∀ i, i < N → ∀ (b : Bo (side M i)) (t : Offs), ‖(5 : ℂ) ^ (N - (i + 1)) * (treeS (n := side M i) (Qb N (i + 1) α) b.1 t + ∑ s ∈ range 5, Qb N (i + 1) α (pt (n := side M i) b.1 t + s • ev _ b.2, b.2) -
      treeS (n := side M i) (Qb N (i + 1) α) (b.1 + ev _ b.2) t - ∑ s ∈ range 5, Qb N (i + 1) α (corner (n := side M i) b.1 + s • ev _ b.2, b.2))‖ < 3

theorem anL_c (α : Bf M N) (hα : ∀ b, (α b).im = 0) {j : ℕ} (hj : j ≤ N) (b : Bo (side M j)) : ((anL α j b : ℝ) : ℂ) = AlP.An N α j b + AlP.lm N α j b.1 - AlP.lm N α j (b.1 + ev _ b.2) := by
  unfold anL
  rw [Complex.ofReal_sub, Complex.ofReal_add]
  rw [show (((AlP.An N α j b).re : ℝ) : ℂ) = AlP.An N α j b from Complex.ext rfl (by rw [Complex.ofReal_im, AlP.An_im α hα j hj b])]

theorem uL_c (α : Bf M N) (hα : ∀ b, (α b).im = 0) {j : ℕ} (hj : j ≤ N) : cl (uL α j) = fun b => Complex.exp (Complex.I * (AlP.An N α j b + AlP.lm N α j b.1 - AlP.lm N α j (b.1 + ev _ b.2))) := funext fun b => by
  show ((Circle.exp (anL α j b) : Circle) : ℂ) = _
  rw [Circle.coe_exp, anL_c α hα hj, mul_comm]

theorem yL_av (α : Bf M N) (hα : ∀ b, (α b).im = 0) (H : SmA α) {j : ℕ} (hj : j < N) : avuC (n := side M j) (uL α (j + 1)) = uL α j := funext fun b => by
  refine Circle.ext ?_
  refine (AvP.avuC_coe (n := side M j) (uL α (j + 1)) b).trans ?_
  have h1 := AlP.avU_eq α hα H
  have h2 := AlP.avU_lt (fun b => Complex.exp (Complex.I * α b)) hj
  rw [h1 j hj.le, h1 (j + 1) hj] at h2
  have h3 := congrFun h2 b
  have e1 : cl (uL α (j + 1)) = fun b => Complex.exp (Complex.I * (AlP.An N α (j + 1) b + AlP.lm N α (j + 1) b.1 - AlP.lm N α (j + 1) (b.1 + ev _ b.2))) := uL_c α hα (j := j + 1) hj
  have e2 : ((uL α j b : Circle) : ℂ) = Complex.exp (Complex.I * (AlP.An N α j b + AlP.lm N α j b.1 - AlP.lm N α j (b.1 + ev _ b.2))) := congrFun (uL_c α hα hj.le) b
  rw [e2, h3]
  exact congrArg (fun A : Bo (side M (j + 1)) → ℂ => avu (n := side M j) A b) e1

/-- the transports of the tower. -/
theorem uL_tr (α : Bf M N) (hα : ∀ b, (α b).im = 0) {j : ℕ} (hj : j < N) (q : Si (side M j)) (t : Offs) :
    trans (n := side M j) (cl (uL α (j + 1))) q t = Complex.exp (Complex.I * (phs N j α (pt (n := side M j) q t) + AlP.lm N α j q - AlP.lm N α (j + 1) (pt (n := side M j) q t))) := by
  have e1 : cl (uL α (j + 1)) = fun b => Complex.exp (Complex.I * (AlP.An N α (j + 1) b + AlP.lm N α (j + 1) b.1 - AlP.lm N α (j + 1) (b.1 + ev _ b.2))) := uL_c α hα (j := j + 1) hj
  have h2 := AlP.trans_step' (n := side M j) (AlP.An N α (j + 1)) (AlP.An_im α hα (j + 1) hj) (AlP.lm N α (j + 1)) (pt (n := side M j) q t)
  have h3 := ((blockEquiv (side M j)).1 q t)
  rw [h3.1, h3.2] at h2
  refine (congrArg (fun A : Bo (side M (j + 1)) → ℂ => trans (n := side M j) A q t) e1).trans (h2.trans ?_)
  have h4 : tw (n := side M j) (AlP.An N α (j + 1)) (pt (n := side M j) q t) = phs N j α (pt (n := side M j) q t) := AlP.tw_An α j _
  rw [AlP.lm_lt α hj]
  exact congrArg (fun z : ℂ => Complex.exp (Complex.I * (z + (AlP.lnx (n := side M j) (AlP.An N α (j + 1)) (AlP.lm N α (j + 1)) q : ℝ) - (AlP.lm N α (j + 1) (pt (n := side M j) q t) : ℝ)))) h4

theorem eps_pos {p : Par M N} (he : 0 < p.e₀) (j : ℕ) : 0 < p.eps j := by unfold Par.eps; positivity
theorem eps_suc {p : Par M N} {j : ℕ} (hj : j < N) : p.eps (j + 1) = Real.sqrt 5 * p.eps j := by
  unfold Par.eps
  rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ]
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
theorem eps_sq {p : Par M N} (he : 0 < p.e₀) (j : ℕ) : ((p.eps j)⁻¹) ^ 2 = 5 ^ (N - j) / p.e₀ ^ 2 := by
  unfold Par.eps
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [mul_inv, inv_pow, inv_inv, mul_pow, ← pow_mul, mul_comm (N - j) 2, pow_mul, h5]
  field_simp

/-- the average of the fields of the tower. -/
theorem zL_av [LamR] {p : Par M N} (he : 0 < p.e₀) {F : FF M N} (hα : ∀ b, (F.α b).im = 0) {j : ℕ} (hj : j < N) (q : Si (side M j)) :
    avz (n := side M j) (cl (uL F.α (j + 1))) (zL p F (j + 1)) q = Complex.exp (Complex.I * (AlP.lm N F.α j q : ℝ)) * (((1 / 125 : ℂ) * ∑ t : Offs, Complex.exp (Complex.I * phs N j F.α (pt (n := side M j) q t)) * F.dat (j + 1) p.x₀ (pt (n := side M j) q t)) * ((p.eps j)⁻¹ : ℝ)) := by
  unfold avz
  have h1 : ∀ t : Offs, trans (n := side M j) (cl (uL F.α (j + 1))) q t * zL p F (j + 1) (pt (n := side M j) q t) =
      (Complex.exp (Complex.I * (AlP.lm N F.α j q : ℝ)) * ((p.eps (j + 1))⁻¹ : ℝ)) * (Complex.exp (Complex.I * phs N j F.α (pt (n := side M j) q t)) * F.dat (j + 1) p.x₀ (pt (n := side M j) q t)) := fun t => by
    rw [uL_tr F.α hα hj]
    show _ * (Complex.exp (Complex.I * (AlP.lm N F.α (j + 1) (pt (n := side M j) q t) : ℝ)) * (F.dat (j + 1) p.x₀ (pt (n := side M j) q t) * ((p.eps (j + 1))⁻¹ : ℝ))) = _
    rw [show Complex.I * (phs N j F.α (pt (n := side M j) q t) + AlP.lm N F.α j q - AlP.lm N F.α (j + 1) (pt (n := side M j) q t)) =
      Complex.I * phs N j F.α (pt (n := side M j) q t) + Complex.I * (AlP.lm N F.α j q : ℝ) - Complex.I * (AlP.lm N F.α (j + 1) (pt (n := side M j) q t) : ℝ) by ring, Complex.exp_sub, Complex.exp_add]
    have := Complex.exp_ne_zero (Complex.I * (AlP.lm N F.α (j + 1) (pt (n := side M j) q t) : ℝ))
    field_simp
  rw [sum_congr rfl fun t _ => h1 t, ← mul_sum]
  have h2 : ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ((p.eps (j + 1))⁻¹ : ℝ) = (1 / 125 : ℂ) * ((p.eps j)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul, show (1 / 125 : ℂ) = ((1 / 125 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul]
    congr 1
    rw [eps_suc hj]
    have h5 : Real.sqrt 5 ≠ 0 := by positivity
    have := (eps_pos he j).ne'
    field_simp
  linear_combination (Complex.exp (Complex.I * (AlP.lm N F.α j q : ℝ)) * ∑ t : Offs, Complex.exp (Complex.I * phs N j F.α (pt (n := side M j) q t)) * F.dat (j + 1) p.x₀ (pt (n := side M j) q t)) * h2

theorem nrm_I (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- the kernels of the tower. -/
theorem ker_eq [LamR] {p : Par M N} (he : 0 < p.e₀) {F : FF M N} (hR : F.Real) {j : ℕ} (hj : j < N) (q : Si (side M j)) :
    kerX (n := side M j) (yL p F j) (yL p F (j + 1)) q = (kerE N j F.α (F.dat (j + 1) p.x₀) (F.dat' (j + 1) p.x₀) (F.dat j p.x₀) (F.dat' j p.x₀) q).re / p.e₀ ^ 2 := by
  have h1 : (yL p F j).1 q - avz (n := side M j) (cl (yL p F (j + 1)).2) (yL p F (j + 1)).1 q = Complex.exp (Complex.I * (AlP.lm N F.α j q : ℝ)) * (rsd N j F.α (F.dat (j + 1) p.x₀) (F.dat j p.x₀) q * ((p.eps j)⁻¹ : ℝ)) := by
    refine (congrArg (fun w => (yL p F j).1 q - w) (zL_av he hR.2 hj q)).trans ?_
    show Complex.exp (Complex.I * (AlP.lm N F.α j q : ℝ)) * (F.dat j p.x₀ q * ((p.eps j)⁻¹ : ℝ)) - _ = _
    unfold rsd
    ring
  have h2 : rsd N j (-F.α) (F.dat' (j + 1) p.x₀) (F.dat' j p.x₀) q = (starRingEnd ℂ) (rsd N j F.α (F.dat (j + 1) p.x₀) (F.dat j p.x₀) q) := by
    unfold rsd
    rw [map_sub, map_mul, map_sum, AdS.dat_real hR]
    congr 2
    · rw [show (1 / 125 : ℂ) = ((1 / 125 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    · refine sum_congr rfl fun t _ => ?_
      have h7 : F.dat' (j + 1) p.x₀ (pt (n := side M j) q t) = (starRingEnd ℂ) (F.dat (j + 1) p.x₀ (pt (n := side M j) q t)) := AdS.dat_real hR _
      have h8 : phs N j (-F.α) (pt (n := side M j) q t) = -phs N j F.α (pt (n := side M j) q t) := AlP.phs_neg hj _ _
      rw [map_mul, h7, h8, ← Complex.exp_conj, map_mul, Complex.conj_I]
      have h3 : (starRingEnd ℂ) (phs N j F.α (pt (n := side M j) q t)) = phs N j F.α (pt (n := side M j) q t) := by
        have h4 := AlP.tw_An F.α j (pt (n := side M j) q t)
        rw [← h4]
        have h5 : (tw (n := side M j) (AlP.An N F.α (j + 1)) (pt (n := side M j) q t)).im = 0 := by
          have h6 := AlP.treeS_im (AlP.An N F.α (j + 1)) (AlP.An_im F.α hR.2 (j + 1) hj)
          unfold tw
          rw [Complex.sub_im, h6, show (1 / 125 : ℂ) = ((1 / 125 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul, Complex.im_sum, sum_eq_zero fun t _ => h6 _ t]
          simp
        exact Complex.conj_eq_iff_im.2 h5
      rw [h3]
      congr 2; ring
  show ‖(yL p F j).1 q - avz (n := side M j) (cl (yL p F (j + 1)).2) (yL p F (j + 1)).1 q‖ ^ 2 = _
  rw [h1, norm_mul, nrm_I, one_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (eps_pos he j).le), eps_sq he]
  unfold kerE
  rw [h2, Complex.mul_conj, show (5 : ℂ) ^ (N - j) = (((5 : ℝ) ^ (N - j) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

end FoP

end

end PaperLean

end PartA

section PartB

/-! # FormH, part A2: the energy of the tower; the hypotheses of the floor -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FoP

variable {M N : ℕ} [NeZero M]

theorem plaq_uL (α : Bf M N) (j : ℕ) (r : Pl (side M j)) : plaqU (cl (uL α j)) r = ((Circle.exp (cur (AlP.An N α j) r).re : Circle) : ℂ) := by
  have h1 : (cur (AlP.An N α j) r).re = anL α j (r.1, r.2.1.1) + anL α j (r.1 + ev _ r.2.1.1, r.2.1.2) - anL α j (r.1 + ev _ r.2.1.2, r.2.1.1) - anL α j (r.1, r.2.1.2) := by
    unfold cur anL
    rw [Complex.sub_re, Complex.sub_re, Complex.add_re, add_right_comm r.1 (ev _ r.2.1.2) (ev _ r.2.1.1)]
    ring
  rw [h1, Circle.exp_sub, Circle.exp_sub, Circle.exp_add]
  unfold plaqU cl uL
  rw [Circle.coe_div, Circle.coe_div, Circle.coe_mul, div_eq_mul_inv, div_eq_mul_inv]

theorem An_top (α : Bf M N) (b : Bo (side M N)) : AlP.An N α N b = α b := by
  unfold AlP.An
  rw [Nat.sub_self, pow_zero, one_mul, AlP.Qb_self]

theorem zL_top [LamR] (p : Par M N) (F : FF M N) (x : Si (side M N)) : zL p F N x = F.ψ x * ((p.e₀)⁻¹ : ℝ) := by
  unfold zL
  rw [AlP.lm_self, show F.dat N p.x₀ x = F.ψ x from congrFun (EnG.dat_top p.x₀ F.α F.ψ F.ψ') x, show p.eps N = p.e₀ by unfold Par.eps; rw [Nat.sub_self, pow_zero, mul_one]]
  simp

theorem uL_top (α : Bf M N) (hα : ∀ b, (α b).im = 0) (b : Bo (side M N)) : cl (uL α N) b = Complex.exp (Complex.I * α b) := by
  rw [uL_c α hα le_rfl]
  show Complex.exp (Complex.I * (AlP.An N α N b + AlP.lm N α N b.1 - AlP.lm N α N (b.1 + ev _ b.2))) = _
  rw [An_top, AlP.lm_self]
  simp

/-- the density of the finest level. -/
theorem base_eq [LamR] {p : Par M N} (he : 0 < p.e₀) {F : FF M N} (hR : F.Real) (hc : ∀ r, ‖cur F.α r‖ ≤ 1) (q : Si (side M N)) :
    EwP.dN p.e₀ p.x₀ (yL p F N) (FL p F N) q = (enD p.x₀ F q).re / p.e₀ ^ 2 := by
  have hα := hR.2
  have c1 : ∀ b, covD (cl (yL p F N).2) (yL p F N).1 b = dif F.α F.ψ b * ((p.e₀)⁻¹ : ℝ) := fun b => by
    show cl (uL F.α N) b * zL p F N (b.1 + ev _ b.2) - zL p F N b.1 = _
    rw [uL_top F.α hα, zL_top, zL_top]
    unfold dif; ring
  have c2 : ∀ r, FL p F N r = (cur F.α r).re / p.e₀ := fun r => by
    show Complex.arg (plaqU (cl (uL F.α N)) r) / p.e₀ = _
    have h1 : AlP.An N F.α N = F.α := funext (An_top F.α)
    have h2 : |(cur F.α r).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hc r)
    have h3 := Real.pi_gt_three
    rw [plaq_uL, h1, Circle.arg_exp (by linarith [(abs_le.1 h2).1]) (by linarith [(abs_le.1 h2).2])]
  have c3 : ‖(yL p F N).1 q‖ ^ 2 = ‖F.ψ q‖ ^ 2 / p.e₀ ^ 2 := by
    show ‖zL p F N q‖ ^ 2 = _
    rw [zL_top, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 he.le), mul_pow, inv_pow, div_eq_mul_inv]
  have f1 : ∀ b, dif (-F.α) F.ψ' b = (starRingEnd ℂ) (dif F.α F.ψ b) := fun b => by
    rw [ElP.dif_cj, show MiP.cj F.α = F.α from funext fun b => Complex.conj_eq_iff_im.2 (hα b), show MiP.cj F.ψ = F.ψ' from funext fun x => (hR.1 x).symm]
  have c4 : ∀ r : Pl (side M N), cur F.α r = (((cur F.α r).re : ℝ) : ℂ) := fun r => Complex.ext rfl (by rw [Complex.ofReal_im]; unfold cur; simp [hα])
  have e1 : enD p.x₀ F q = ((1 / 2 * ∑ μ : Fin 3, ‖dif F.α F.ψ (q, μ)‖ ^ 2 + lamR * (‖F.ψ q‖ ^ 2 - p.x₀ ^ 2) ^ 2 + 1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (side M N) => r.1 = q), (cur F.α r).re ^ 2 : ℝ) : ℂ) := by
    unfold enD
    have g1 : ∀ μ : Fin 3, dif F.α F.ψ (q, μ) * dif (-F.α) F.ψ' (q, μ) = ((‖dif F.α F.ψ (q, μ)‖ ^ 2 : ℝ) : ℂ) := fun μ => by
      rw [f1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have g2 : F.ψ' q * F.ψ q = ((‖F.ψ q‖ ^ 2 : ℝ) : ℂ) := by rw [hR.1 q, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have g3 : ∀ r : Pl (side M N), cur F.α r ^ 2 = (((cur F.α r).re ^ 2 : ℝ) : ℂ) := fun r => by rw [Complex.ofReal_pow, ← c4 r]
    rw [sum_congr rfl fun μ _ => g1 μ, g2, sum_congr rfl fun r _ => g3 r]
    push_cast; ring
  rw [e1, Complex.ofReal_re]
  unfold EwP.dN
  rw [sum_congr rfl fun μ _ => show ‖covD (cl (yL p F N).2) (yL p F N).1 (q, μ)‖ ^ 2 = ‖dif F.α F.ψ (q, μ)‖ ^ 2 * (p.e₀ ^ 2)⁻¹ by
      rw [c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 he.le), mul_pow, inv_pow], c3,
    sum_congr rfl fun r _ => show FL p F N r ^ 2 = (cur F.α r).re ^ 2 * (p.e₀ ^ 2)⁻¹ by rw [c2, div_pow, div_eq_mul_inv], ← sum_mul, ← sum_mul]
  have := he.ne'
  field_simp

/-- the energy of the tower at a site is the local energy of the configuration. -/
theorem EE_eq [LamR] {p : Par M N} (he : 0 < p.e₀) {F : FF M N} (hR : F.Real) (hc : ∀ r, ‖cur F.α r‖ ≤ 1) : ∀ (m j : ℕ), j + m = N → ∀ q : Si (side M j),
    EwP.EE p.e₀ p.x₀ (yL p F) (FL p F) m j q = (mE j p.x₀ F q).re / p.e₀ ^ 2
  | 0, j, hj, q => by
    obtain rfl : j = N := by omega
    refine (base_eq he hR hc q).trans ?_
    unfold mE
    rw [Ico_self, sum_empty, add_zero]
    have h1 : univ.filter (fun x : Si (side M j) => prj j j x = q) = {q} := by
      ext x; rw [mem_filter, mem_singleton, EnG.prj_top]; simp
    rw [h1, sum_singleton]
  | m + 1, j, hj, q => by
    have hjN : j < N := by omega
    show ∑ t : Offs, EwP.EE p.e₀ p.x₀ (yL p F) (FL p F) m (j + 1) (pt (n := side M j) q t) + kerX (n := side M j) (yL p F j) (yL p F (j + 1)) q = _
    rw [engRec M N j hjN p.x₀ F q, Complex.add_re, Complex.re_sum, add_div, sum_div, ker_eq he hR hjN]
    congr 1
    exact sum_congr rfl fun t _ => EE_eq he hR hc m (j + 1) (by omega) _

theorem geo5 (a m : ℕ) : ∑ i ∈ Icc 1 m, (1 / 5 : ℝ) ^ (a + i) ≤ 1 / 4 := by
  have h1 : ∀ m : ℕ, ∑ i ∈ Icc 1 m, (1 / 5 : ℝ) ^ (a + i) = 1 / 4 * ((1 / 5 : ℝ) ^ a - (1 / 5 : ℝ) ^ (a + m)) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), ih, ← add_assoc, pow_succ]; ring
  rw [h1]
  have h2 : (1 / 5 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) < (1 / 5 : ℝ) ^ (a + m) := by positivity
  linarith

theorem p5 {j : ℕ} (hj : j ≤ N) : (5 : ℝ) ^ (N - j) * (1 / 5 : ℝ) ^ N = (1 / 5 : ℝ) ^ j := by
  conv_lhs => rw [show N = (N - j) + j by omega, pow_add, ← mul_assoc, show N - j + j - j = N - j by omega, ← mul_pow]
  norm_num

theorem An_bd {c : ℝ} {α : Bf M N} (h : ∀ b, ‖α b‖ ≤ c * (1 / 5 : ℝ) ^ N) {j : ℕ} (hj : j ≤ N) (b : Bo (side M j)) : ‖AlP.An N α j b‖ ≤ c * (1 / 5 : ℝ) ^ j := by
  unfold AlP.An
  rw [norm_mul, norm_pow, show ‖(5 : ℂ)‖ = 5 by norm_num]
  calc (5 : ℝ) ^ (N - j) * ‖Qb N j α b‖ ≤ 5 ^ (N - j) * (c * (1 / 5 : ℝ) ^ N) := mul_le_mul_of_nonneg_left (CeP.Qb_bd h hj b) (by positivity)
    _ = _ := by rw [← p5 hj]; ring

theorem cur_bd {n : ℕ} {α : Bo n → ℂ} {A : ℝ} (h : ∀ b, ‖α b‖ ≤ A) (r : Pl n) : ‖cur α r‖ ≤ 4 * A := by
  unfold cur
  have h1 := h (r.1, r.2.1.1)
  have h2 := h (r.1 + ev n r.2.1.1, r.2.1.2)
  have h3 := h (r.1 + ev n r.2.1.2, r.2.1.1)
  have h4 := h (r.1, r.2.1.2)
  have k1 := norm_sub_le (α (r.1, r.2.1.1) + α (r.1 + ev n r.2.1.1, r.2.1.2) - α (r.1 + ev n r.2.1.2, r.2.1.1)) (α (r.1, r.2.1.2))
  have k2 := norm_sub_le (α (r.1, r.2.1.1) + α (r.1 + ev n r.2.1.1, r.2.1.2)) (α (r.1 + ev n r.2.1.2, r.2.1.1))
  have k3 := norm_add_le (α (r.1, r.2.1.1)) (α (r.1 + ev n r.2.1.1, r.2.1.2))
  linarith

theorem sma_of {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 100) {α : Bf M N} (h : ∀ b, ‖α b‖ ≤ c * (1 / 5 : ℝ) ^ N) : SmA α := fun i hi b t => by
  have hq := fun b => CeP.Qb_bd h (i := i + 1) hi b
  have h0 : 0 ≤ c * (1 / 5 : ℝ) ^ N := by positivity
  have h1 := CeP.treeS_bd (n := side M i) h0 hq b.1 t
  have h2 := CeP.treeS_bd (n := side M i) h0 hq (b.1 + ev _ b.2) t
  have h3 : ∀ f : ℕ → Bo (side M (i + 1)), ‖∑ s ∈ range 5, Qb N (i + 1) α (f s)‖ ≤ 5 * (c * (1 / 5 : ℝ) ^ N) := fun f => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => hq (f s)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  have h4 := h3 fun s => (pt (n := side M i) b.1 t + s • ev _ b.2, b.2)
  have h5 := h3 fun s => (corner (n := side M i) b.1 + s • ev _ b.2, b.2)
  rw [norm_mul, norm_pow, show ‖(5 : ℂ)‖ = 5 by norm_num]
  have h6 : ∀ A B C D : ℂ, ‖A + B - C - D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := fun A B C D => by
    have k1 := norm_sub_le (A + B - C) D
    have k2 := norm_sub_le (A + B) C
    have k3 := norm_add_le A B
    linarith
  have h7 := (h6 _ _ _ _).trans (add_le_add (add_le_add (add_le_add h1 h4) h2) h5)
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_lt ?_
  have h8 := p5 (N := N) (j := i + 1) hi
  have h9 : (1 / 5 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (5 : ℝ) ^ (N - (i + 1)) * (12 * (c * (1 / 5) ^ N) + 5 * (c * (1 / 5) ^ N) + 12 * (c * (1 / 5) ^ N) + 5 * (c * (1 / 5) ^ N)) = 34 * c * (5 ^ (N - (i + 1)) * (1 / 5 : ℝ) ^ N) := by ring
    _ = 34 * c * (1 / 5 : ℝ) ^ (i + 1) := by rw [h8]
    _ ≤ 34 * c * 1 := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ < 3 := by linarith

theorem eh_eps (p : Par M N) {j : ℕ} : p.eh j * (p.eps j)⁻¹ = 5 ^ (N - j) ∨ p.e₀ = 0 := by
  by_cases h : p.e₀ = 0
  · exact Or.inr h
  · left
    unfold Par.eh Par.eps
    have h5 : Real.sqrt 5 ≠ 0 := by positivity
    have h6 : Real.sqrt 5 ^ (N - j) * Real.sqrt 5 ^ (N - j) = 5 ^ (N - j) := by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    rw [← h6, inv_pow, mul_inv, inv_inv]
    field_simp

/-- the hypotheses of the floor for the tower of a real configuration. -/
theorem twH_of [LamR] {p : Par M N} (he : 0 < p.e₀) (hx : 0 < p.x₀) {F : FF M N} (hR : F.Real) {c c' : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 100) (hc' : 0 ≤ c') (hc1' : c' ≤ 1 / 20) (h1 : ∀ b, ‖F.α b‖ ≤ c * (1 / 5 : ℝ) ^ N)
    (h2 : ∀ j, j ≤ N → ∀ x, ‖F.dat j p.x₀ x‖ ≤ c' * (1 / 5 : ℝ) ^ N) :
    EwP.TwH p (yL p F) (FL p F) (fun _ => ∅) (fun _ => ∅) (fun i => 4 * (c * (1 / 5 : ℝ) ^ i)) (fun i => c' * (1 / 5 : ℝ) ^ i) where
  e0 := he
  x0 := hx
  av := fun j hj => yL_av F.α hR.2 (sma_of hc hc1 h1) hj
  bk := fun j hj x _ => notMem_empty _
  hr := fun j hj => empty_subset _
  Om0 := fun j => by positivity
  ph0 := fun j => by positivity
  pl := fun j hj q _ => by
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => |Complex.arg z|) (plaq_uL F.α (j + 1) q))) ?_
    exact ((FsP.arg_exp_le _).trans (Complex.abs_re_le_norm _)).trans (cur_bd (fun b => An_bd h1 hj b) q)
  fl := fun j hj x _ => by
    show p.eh (j + 1) * ‖zL p F (j + 1) x‖ ≤ _
    unfold zL
    rw [norm_mul, nrm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (eps_pos he _).le)]
    have h3 := (eh_eps p (j := j + 1)).resolve_right he.ne'
    calc p.eh (j + 1) * (‖F.dat (j + 1) p.x₀ x‖ * (p.eps (j + 1))⁻¹) = 5 ^ (N - (j + 1)) * ‖F.dat (j + 1) p.x₀ x‖ := by rw [← h3]; ring
      _ ≤ 5 ^ (N - (j + 1)) * (c' * (1 / 5 : ℝ) ^ N) := mul_le_mul_of_nonneg_left (h2 _ hj x) (by positivity)
      _ = _ := by rw [← p5 (N := N) (j := j + 1) hj]; ring
  cv := fun j hj q _ => rfl
  Om_sum := fun a m _ => by
    rw [← mul_sum, ← mul_sum]
    have := geo5 a m
    have h3 : c * ∑ i ∈ Icc 1 m, (1 / 5 : ℝ) ^ (a + i) ≤ c * (1 / 4) := mul_le_mul_of_nonneg_left this hc
    linarith
  ph_sum := fun a m _ => by
    rw [← mul_sum]
    have := geo5 a m
    have h3 : c' * ∑ i ∈ Icc 1 m, (1 / 5 : ℝ) ^ (a + i) ≤ c' * (1 / 4) := mul_le_mul_of_nonneg_left this hc'
    linarith

end FoP

end

end PaperLean

end PartB

section PartC

/-! # FormH, part A3: the floor of the energy in the labels -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FoP

open LhP NewLeanP5

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM : ℝ}

/-- bounds of the data of all heights, for one configuration (from `CoP.dat_bd`). -/
def DatB (p : Par M N) (C c₀ : ℝ) : Prop := ∀ (F : FF M N) (c : ℝ), 0 ≤ c → c ≤ c₀ → p.CritF 0 F → FBd N 0 (SysPt _) (fun _ => F) c → ∀ j, j ≤ N → ∀ x, ‖F.dat j p.x₀ x‖ ≤ C * c * (1 / 5 : ℝ) ^ N

theorem datB_ex {δ Mc gM : ℝ} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (k : MinC) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M N : ℕ) [NeZero M] (p : Par M N), p.δ = δ → p.Mc = Mc → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - 0) ≤ k.c₂ → DatB p C k.c₀ := by
  obtain ⟨C, hC, H⟩ := CoP.dat_bd hδ hMc hg hg1 k
  refine ⟨C, hC, fun M N _ p e1 e2 hx0 hx F c hc hc0 hF hb j hj x => ?_⟩
  subst e1 e2
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have h := (H M N 0 (Nat.zero_le _) p.K p.x₀ hx0 hx (SysPt _) (MiP.sysPt_H hg.le) (fun _ => F) c hc hc0 (fun _ => hF) hb j (Nat.zero_le _) hj (MiP.lft hj x) 0).1.norm_le ω₀
  rw [MiP.prj_lft] at h
  exact h

/-- the angle of a covariant bond in the gauge of the averages. -/
theorem lab_arg (l₀ l₁ : ℝ) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : |t| ≤ 1) :
    Complex.arg (Complex.exp (Complex.I * ((t : ℂ) + (l₀ : ℂ) - (l₁ : ℂ))) * (Complex.exp (Complex.I * (l₁ : ℂ)) * (a : ℂ)) * (starRingEnd ℂ) (Complex.exp (Complex.I * (l₀ : ℂ)) * (b : ℂ))) = t := by
  have h1 : Complex.exp (Complex.I * ((t : ℂ) + (l₀ : ℂ) - (l₁ : ℂ))) * (Complex.exp (Complex.I * (l₁ : ℂ)) * (a : ℂ)) * (starRingEnd ℂ) (Complex.exp (Complex.I * (l₀ : ℂ)) * (b : ℂ)) = ((a * b : ℝ) : ℂ) * ((Circle.exp t : Circle) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Circle.coe_exp]
    have g3 : Complex.exp (Complex.I * ((t : ℂ) + (l₀ : ℂ) - (l₁ : ℂ))) * Complex.exp (Complex.I * (l₁ : ℂ)) * Complex.exp (-Complex.I * (l₀ : ℂ)) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [← g3]
    push_cast
    ring
  have g4 := abs_le.1 ht
  have g5 := Real.pi_gt_three
  rw [h1, Complex.arg_real_mul _ (mul_pos ha hb), Circle.arg_exp (by linarith [g4.1]) (by linarith [g4.2])]

/-- **the floor**: the energy of the critical configuration of small labels. -/
theorem floorF (B : ShQ.Ba p k gM 0) (he : 0 < p.e₀) (hx0 : 0 < p.x₀) {C V : ℝ} (hC : 1 ≤ C) (hD : DatB p C k.c₀) (hV : 0 ≤ V) (hτ : p.x₀ * 5 ^ (N - 0) + p.eh 0 * V ≤ k.c₂)
    (hs : C * (k.Cm * (p.x₀ * 5 ^ (N - 0) + p.eh 0 * V)) ≤ 1 / 100) (h3 : p.xh 0 ≤ 1 / 20) (hV2 : V ≤ p.xh 0 / (3 * p.eh 0)) (v : A0Var M → ℝ) (hv : ∀ u, |v u| ≤ V) :
    lamLo * p.xh 0 ^ 2 / 300 * ∑ u, v u ^ 2 ≤ ∑ q, enR p (p.eh 0) q v := by
  have hee : 0 < p.eh 0 := by unfold Par.eh; positivity
  have hxh : 0 < p.xh 0 := by unfold Par.xh; positivity
  have hCm := k.Cm_le
  have hvc : ∀ u, ‖((v u : ℝ) : ℂ)‖ ≤ V := fun u => by rw [Complex.norm_real]; exact hv u
  obtain ⟨a1, ⟨a2, -, a4⟩, a3⟩ := Fv_pt B hee.le hV hτ hvc
  have hR := Fv_real B hee.le hV hτ hv
  set F : FF M N := Fv p (p.eh 0) fun u => (v u : ℂ) with hF
  set c : ℝ := k.Cm * (p.x₀ * 5 ^ (N - 0) + p.eh 0 * V) with hcd
  have hc : 0 ≤ c := by positivity
  have hCc : c ≤ C * c := le_mul_of_one_le_left hc hC
  have hc0 : c ≤ k.c₀ := (ShQ.cm_c0 k hτ).trans (by have := k.c₀_pos; linarith)
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have b1 : ∀ b, ‖F.α b‖ ≤ c * (1 / 5 : ℝ) ^ N := fun b => (a3.α_le b).norm_le ω₀
  have b2 : ∀ j, j ≤ N → ∀ x, ‖F.dat j p.x₀ x‖ ≤ C * c * (1 / 5 : ℝ) ^ N := fun j hj x => hD F c hc hc0 a1 a3 j hj x
  have T := twH_of he hx0 hR hc (hCc.trans hs) (by positivity) (hs.trans (by norm_num)) b1 b2
  have hcur : ∀ r, ‖cur F.α r‖ ≤ 1 := fun r => by
    refine (cur_bd b1 r).trans ?_
    have h5 : (1 / 5 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : c * (1 / 5 : ℝ) ^ N ≤ c * 1 := mul_le_mul_of_nonneg_left h5 hc
    linarith
  have hPw : 0 < p.xh 0 / (3 * p.eh 0) := by positivity
  have h6 := EwP.flr T (X := univ) (fun x _ => notMem_empty _) h3 hPw le_rfl
  rw [sum_congr rfl fun q _ => EE_eq he hR hcur N 0 (Nat.zero_add N) q] at h6
  refine le_trans (le_of_eq ?_) h6
  congr 1
  -- the labels of the top level
  have hr : V ≤ p.xh 0 / p.eh 0 := hV2.trans (div_le_div_of_nonneg_left hxh.le hee (by linarith))
  have e0 : p.eps 0 = p.eh 0 * (1 / 5 : ℝ) ^ N := WiP.eps_eq p 0
  have hN5 : (0 : ℝ) < (1 / 5 : ℝ) ^ N := by positivity
  have z1 : ∀ s : Si (side M 0), F.dat 0 p.x₀ s * ((p.eps 0)⁻¹ : ℝ) = ((p.xh 0 / p.eh 0 + v (Sum.inl s) : ℝ) : ℂ) := fun s => by
    rw [a2]
    show ((p.x₀ : ℂ) + ((p.eh 0 * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * ((v (Sum.inl s) : ℝ) : ℂ)) * _ = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    rw [e0]
    unfold Par.xh
    have h7 : (5 : ℝ) ^ N * (1 / 5 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have h8 : (p.eh 0 * (1 / 5 : ℝ) ^ N)⁻¹ = 5 ^ N / p.eh 0 := inv_eq_of_mul_eq_one_left (by
      calc (5 : ℝ) ^ N / p.eh 0 * (p.eh 0 * (1 / 5 : ℝ) ^ N) = 5 ^ N * (1 / 5 : ℝ) ^ N * (p.eh 0 / p.eh 0) := by ring
        _ = 1 := by rw [h7, one_mul, div_self hee.ne'])
    rw [Nat.sub_zero, h8]
    have h9 : p.eh 0 / p.eh 0 = 1 := div_self hee.ne'
    linear_combination v (Sum.inl s) * (p.eh 0 / p.eh 0) * h7 + v (Sum.inl s) * h9
  have z0 : ∀ s : Si (side M 0), 0 ≤ p.xh 0 / p.eh 0 + v (Sum.inl s) := fun s => by have := (abs_le.1 (hv (Sum.inl s))).1; linarith
  have z2 : ∀ s : Si (side M 0), (yL p F 0).1 s = Complex.exp (Complex.I * (AlP.lm N F.α 0 s : ℝ)) * ((p.xh 0 / p.eh 0 + v (Sum.inl s) : ℝ) : ℂ) := fun s => congrArg (fun z : ℂ => Complex.exp (Complex.I * (AlP.lm N F.α 0 s : ℝ)) * z) (z1 s)
  have z3 : ∀ s : Si (side M 0), ‖(yL p F 0).1 s‖ - p.xh 0 / p.eh 0 = v (Sum.inl s) := fun s => by
    rw [z2, norm_mul, nrm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (z0 s)]; ring
  have hlt : ∀ s : Si (side M 0), 0 < p.xh 0 / p.eh 0 + v (Sum.inl s) := fun s => by
    have h7 := (abs_le.1 (hv (Sum.inl s))).1
    have h8 : p.xh 0 / (3 * p.eh 0) = p.xh 0 / p.eh 0 / 3 := by field_simp
    have h9 : 0 < p.xh 0 / p.eh 0 := by positivity
    linarith
  have z4 : ∀ s : Si (side M 0), (yL p F 0).1 s ≠ 0 := fun s => by
    rw [z2]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 (hlt s).ne')
  have u1 : ∀ b : Bo (side M 0), AlP.An N F.α 0 b = ((p.eh 0 * v (Sum.inr b) : ℝ) : ℂ) := fun b => by
    unfold AlP.An
    rw [a4]
    show (5 : ℂ) ^ (N - 0) * ((0 : ℂ) + ((p.eh 0 * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * ((v (Sum.inr b) : ℝ) : ℂ)) = _
    have : (5 : ℂ) ^ (N - 0) * (1 / 5 : ℂ) ^ (N - 0) = 1 := by rw [← mul_pow]; norm_num
    push_cast
    linear_combination (p.eh 0 : ℂ) * (v (Sum.inr b) : ℂ) * this
  have hvb : ∀ b : Bo (side M 0), |p.eh 0 * v (Sum.inr b)| ≤ 1 / 60 := fun b => by
    rw [abs_mul, abs_of_pos hee]
    calc p.eh 0 * |v (Sum.inr b)| ≤ p.eh 0 * (p.xh 0 / (3 * p.eh 0)) := mul_le_mul_of_nonneg_left ((hv _).trans hV2) hee.le
      _ = p.xh 0 / 3 := by field_simp
      _ ≤ 1 / 60 := by linarith
  have l1 : ∀ b : Bo (side M 0), bondLab (p.eh 0) (cl (yL p F 0).2) (yL p F 0).1 b = v (Sum.inr b) := fun b => by
    have g1 : cl (yL p F 0).2 b = Complex.exp (Complex.I * (((p.eh 0 * v (Sum.inr b) : ℝ) : ℂ) + (AlP.lm N F.α 0 b.1 : ℝ) - (AlP.lm N F.α 0 (b.1 + ev _ b.2) : ℝ))) := by
      rw [← u1 b]; exact congrFun (uL_c F.α hR.2 (Nat.zero_le N)) b
    have g4 : |p.eh 0 * v (Sum.inr b)| ≤ 1 := (hvb b).trans (by norm_num)
    have g6 := lab_arg (AlP.lm N F.α 0 b.1) (AlP.lm N F.α 0 (b.1 + ev _ b.2)) (hlt (b.1 + ev _ b.2)) (hlt b.1) g4
    rw [← g1, ← z2 (b.1 + ev _ b.2), ← z2 b.1] at g6
    unfold bondLab
    rw [g6]
    field_simp
  have s1 : (bondsIn (univ : Finset (Si (side M 0)))).filter (fun b : Bo (side M 0) => (yL p F 0).1 b.1 ≠ 0 ∧ (yL p F 0).1 (b.1 + ev _ b.2) ≠ 0) = univ := by
    ext b
    unfold bondsIn
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact ⟨z4 _, z4 _⟩
  have t1 : ∑ x : Si (side M 0), (‖(yL p F 0).1 x‖ - p.xh 0 / p.eh 0) ^ 2 = ∑ x : Si M, v (Sum.inl x) ^ 2 := sum_congr rfl fun s _ => congrArg (fun r : ℝ => r ^ 2) (z3 s)
  have t2 : ∑ b : Bo (side M 0), min (bondLab (p.eh 0) (cl (yL p F 0).2) (yL p F 0).1 b ^ 2) ((p.xh 0 / (3 * p.eh 0)) ^ 2) = ∑ b : Bo M, v (Sum.inr b) ^ 2 := sum_congr rfl fun b _ => by
    rw [l1]
    refine min_eq_left ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hv _).trans hV2) 2
  rw [s1]
  exact (Fintype.sum_sum_type fun u : A0Var M => v u ^ 2).trans (congrArg₂ (· + ·) t1.symm t2.symm)

end FoP

end

end PaperLean

end PartC

section PartD

/-! # FormH, part B: the second order part: symmetry, polarisation, the floor of the form, the entries -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FoP

open LhP NewLeanP5

section one

/-- the unit vectors. -/
def sgl {L : Type} (u : L) : L → ℝ := Pi.single u 1
theorem dv2_sgl {L : Type} [Fintype L] (f : (L → ℝ) → ℝ) (u v : L) : dv2 f u v = fderiv ℝ (fderiv ℝ f) 0 (sgl u) (sgl v) := rfl
theorem sgl_app {L : Type} (u v : L) : sgl u v = if v = u then 1 else 0 := by unfold sgl; rw [Pi.single_apply]

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- all hypotheses for one set of parameters: labels up to `R` are allowed. -/
structure Hy (p : Par M N) (k : MinC) (gM cD Ce C₄ R : ℝ) : Prop where
  B : ShQ.Ba p k gM 0
  hE : Loc p gM cD 0 (fun q F => mE 0 p.x₀ F q) (Ce * (1 / 5 : ℝ) ^ (N - 0))
  he : 0 < p.e₀
  hx : 0 < p.x₀
  Ce0 : 0 ≤ Ce
  R0 : 0 < R
  t1 : p.x₀ * 5 ^ (N - 0) + p.eh 0 * R ≤ k.c₂
  t2 : k.Cm * (p.x₀ * 5 ^ (N - 0) + p.eh 0 * R) ≤ cD
  C1 : 1 ≤ C₄
  D : DatB p C₄ k.c₀
  t3 : C₄ * (k.Cm * (p.x₀ * 5 ^ (N - 0) + p.eh 0 * R)) ≤ 1 / 100
  x1 : p.xh 0 ≤ 1 / 20
  R1 : R ≤ p.xh 0 / (3 * p.eh 0)

variable (H : Hy p k gM cD Ce C₄ R)
include H

theorem Hy.ee : 0 < p.eh 0 := by have := H.he; unfold Par.eh; positivity

theorem dv2_symm (q : Cube M) (u v : A0Var M) : dv2 (enR p (p.eh 0) q) u v = dv2 (enR p (p.eh 0) q) v u := by
  have h1 := en_hol H.B H.hE H.ee.le H.R0.le H.t1 H.t2 q
  have h2 : DifferentiableOn ℂ (fun v => mE 0 p.x₀ (Fv p (p.eh 0) v) q * (((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)) (Metric.ball 0 R) := h1.mul_const _
  have h3 := (NcP.der_re H.R0 h2 one_pos (φ := enR p (p.eh 0) q) fun η _ => by
    show (mE 0 p.x₀ (Fv p (p.eh 0) fun u => (η u : ℂ)) q).re / p.e₀ ^ 2 = _
    rw [mul_comm, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]).2.2
  rw [h3, h3]
  unfold ShQ.d2
  rw [IrP.sd_symm Metric.isOpen_ball h2 (Metric.mem_ball_self H.R0)]

omit H in
theorem qdR_fd (e : ℝ) (q : Cube M) (x : A0Var M → ℝ) : qdR p e q x = 1 / 2 * fderiv ℝ (fderiv ℝ (enR p e q)) 0 x x := by unfold qdR; rw [quad_sum]

omit H in
theorem qdR_smul (e : ℝ) (q : Cube M) (t : ℝ) (x : A0Var M → ℝ) : qdR p e q (t • x) = t ^ 2 * qdR p e q x := by
  rw [qdR_fd, qdR_fd, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- the entries of the form by polarisation. -/
theorem pol (q : Cube M) (u v : A0Var M) : dv2 (enR p (p.eh 0) q) u v =
    qdR p (p.eh 0) q (sgl v + sgl u) - qdR p (p.eh 0) q (sgl v) - qdR p (p.eh 0) q (sgl u) := by
  rw [qdR_fd, qdR_fd, qdR_fd, map_add, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply]
  have h := dv2_symm H q u v
  rw [dv2_sgl, dv2_sgl] at h
  rw [dv2_sgl]
  linear_combination (1 / 2 : ℝ) * h

/-- the energy minus its second order part, at a point. -/
theorem enq (q : Cube M) {x : A0Var M → ℝ} {V T : ℝ} (hV : 0 < V) (hT : 2 ≤ T) (hTV : 2 * T * V = R) (hx : ∀ u, |x u| ≤ V) :
    |enR p (p.eh 0) q x - qdR p (p.eh 0) q x| ≤ 4 * (1 / T) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (N - 0)) / p.e₀ ^ 2 := by
  have hS : SysH N 0 gM (SysPt (Si (side M N))) := MiP.sysPt_H H.B.hg.le
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have h := (tay_main H.B H.hE H.he hS H.ee.le hV hT (by rw [hTV]; exact H.t1) (by rw [hTV]; exact H.t2) (v := fun _ => x) (fun u z _ => (Sys.NB.const z _).mono (by rw [Complex.norm_real]; exact hx u))
    (q := q) (x := MiP.lft H.B.hi (q : Si (side M 0))) (MiP.prj_lft _ _)).1.norm_le ω₀
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

/-- **the floor of the second order part.** -/
theorem quad_low (x : A0Var M → ℝ) : lamLo * p.xh 0 ^ 2 / 300 * ∑ u, x u ^ 2 ≤ ∑ q, qdR p (p.eh 0) q x := by
  set X : ℝ := 1 + ∑ u, |x u| with hX
  have hs0 : 0 ≤ ∑ u, |x u| := sum_nonneg fun u _ => abs_nonneg _
  have hX0 : 0 < X := by positivity
  have hxX : ∀ u, |x u| ≤ X := fun u => by
    have h1 : |x u| ≤ ∑ u, |x u| := single_le_sum (f := fun u => |x u|) (fun u _ => abs_nonneg _) (mem_univ u)
    linarith
  have hR := H.R0
  have hCe := H.Ce0
  have he := H.he
  set K : ℝ := (Fintype.card (Cube M) : ℝ) * (4 * (2 * X / R) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (N - 0)) / p.e₀ ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  by_contra hn
  rw [not_le] at hn
  set d := lamLo * p.xh 0 ^ 2 / 300 * ∑ u, x u ^ 2 - ∑ q, qdR p (p.eh 0) q x with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set t : ℝ := min (R / (4 * X)) (d / (K + 1)) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t ≤ R / (4 * X) := min_le_left _ _
  have ht2 : t ≤ d / (K + 1) := min_le_right _ _
  have hT : 2 ≤ R / (2 * (t * X)) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ht1; linarith
  have hTV : 2 * (R / (2 * (t * X))) * (t * X) = R := by field_simp
  have hv : ∀ u, |(t • x) u| ≤ t * X := fun u => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]; exact mul_le_mul_of_nonneg_left (hxX u) ht0.le
  have hTR : t * X ≤ R := by
    rw [le_div_iff₀ (by positivity)] at ht1; nlinarith
  have hee := H.ee
  have f1 := floorF H.B H.he H.hx H.C1 H.D (V := t * X) (by positivity) ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hTR hee.le)).trans H.t1)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTR hee.le)) (zero_le_one.trans k.Cm_le)) (zero_le_one.trans H.C1)).trans H.t3) H.x1 (hTR.trans H.R1) (t • x) hv
  have f2 : ∑ q, enR p (p.eh 0) q (t • x) ≤ t ^ 2 * ∑ q, qdR p (p.eh 0) q x + t ^ 3 * K := by
    have g1 : ∀ q : Cube M, enR p (p.eh 0) q (t • x) ≤ t ^ 2 * qdR p (p.eh 0) q x + t ^ 3 * (4 * (2 * X / R) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (N - 0)) / p.e₀ ^ 2) := fun q => by
      have g2 := (abs_le.1 (enq H q (x := t • x) (by positivity) hT hTV hv)).2
      rw [qdR_smul] at g2
      have g3 : 4 * (1 / (R / (2 * (t * X)))) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (N - 0)) / p.e₀ ^ 2 = t ^ 3 * (4 * (2 * X / R) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (N - 0)) / p.e₀ ^ 2) := by
        rw [show 1 / (R / (2 * (t * X))) = t * (2 * X / R) by field_simp, mul_pow]; ring
      linarith
    refine (sum_le_sum fun q _ => g1 q).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hK]; ring
  have f3 : ∑ u, (t • x) u ^ 2 = t ^ 2 * ∑ u, x u ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [f3] at f1
  have f4 : t ^ 2 * d ≤ t ^ 2 * (t * K) := by rw [hd]; nlinarith [f1.trans f2]
  have f5 : d ≤ t * K := le_of_mul_le_mul_left f4 (by positivity)
  have f6 : t * K ≤ d / (K + 1) * K := mul_le_mul_of_nonneg_right ht2 hK0
  have f7 : d / (K + 1) * K < d := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

end one

end FoP

end

end PaperLean

end PartD

section PartE

/-! # FormH, part B2: the entries of the form decay; the form for one set of parameters -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FoP

open LhP NewLeanP5

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- the bound of the second order part at one cube, for labels at most 4. -/
def Cq (P : RPar g) (Ce R : ℝ) : ℝ := 2 * (1 / (R / 8)) ^ 2 * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) / P.p.e₀ ^ 2

/-- a system with one parameter: the difference of two values. -/
theorem one_sw {Q : Type} (s : Sys Q) (i₀ : s.I) (hun : (univ : Finset s.I) = {i₀}) {x : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB x F B) (ω ω' : s.Om) : ‖F ω' - F ω‖ * s.wt x univ ≤ 2 * B := by
  have h2 := (nbMove s).2 x F B h univ ω ω'
  have hc : (univ : Finset s.I).card = 1 := by rw [hun, card_singleton]
  have hp : (univ : Finset s.I).powerset = {∅, {i₀}} := by
    rw [hun]; ext T; rw [mem_powerset, subset_singleton_iff, mem_insert, mem_singleton]
  rw [hp, hc, sum_pair (singleton_ne_empty i₀).symm, card_empty, card_singleton] at h2
  have g1 : (fun i => if i ∈ (∅ : Finset s.I) then ω' i else ω i) = ω := funext fun i => if_neg (notMem_empty _)
  have g2 : (fun i => if i ∈ ({i₀} : Finset s.I) then ω' i else ω i) = ω' := funext fun i => if_pos (hun ▸ mem_univ i)
  rw [g1, g2, show (2 : ℝ) ^ 1 * B = 2 * B by ring] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 2
  norm_num
  ring

/-- **one label changes the second order part at a far cube very little.** -/
theorem qd_move (H : Hy P.p k gM cD Ce C₄ R) (hR : 16 ≤ R) (q : Cube M) (a : A0Var M) {y : A0Var M → ℝ} (hy : ∀ u, |y u| ≤ 2) :
    |qdR P.p (P.p.eh 0) q (y + sgl a) - qdR P.p (P.p.eh 0) q y| ≤ 2 * Cq P Ce R * Real.exp (-gM * ((dT q (own a) : ℝ) - 1)) := by
  have hg := H.B.hg
  let A : Finset (Cube M) := {own a}
  let i₀ : ↥A := ⟨own a, mem_singleton_self _⟩
  have hun : (univ : Finset ↥A) = {i₀} := by
    ext i; simp only [mem_univ, mem_singleton, true_iff]; exact Subtype.ext (mem_singleton.1 i.2)
  let S : Sys (Si (side M g.N)) := (sA g A 1 gM le_rfl hg.le).swi
  have hS : SysH g.N 0 gM S := sA_H
  let v : S.Om → A0Var M → ℝ := fun ω u => y u + if (ω i₀ : Bool) = true then sgl a u else 0
  have hv : ∀ (u : A0Var M) (x : Si (side M g.N)), prj g.N 0 x = own u → S.NB x (fun ω => (v ω u : ℂ)) 4 := fun u x hx => by
    have hup : up M g.N x = own u := (ShQ.up_prj (Nat.zero_le _) x).symm.trans hx
    by_cases hu : u = a
    · refine (Sys.NB.of_reads (s := S) x {i₀} (M := 3) (by norm_num) (fun ω ω' h => ?_) fun ω => ?_).mono ?_
      · show ((y u + if (ω i₀ : Bool) = true then sgl a u else 0 : ℝ) : ℂ) = ((y u + if (ω' i₀ : Bool) = true then sgl a u else 0 : ℝ) : ℂ)
        rw [h i₀ (mem_singleton_self _)]
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have h1 := hy u
        have h2 : |if (ω i₀ : Bool) = true then sgl a u else 0| ≤ 1 := by
          split_ifs
          · rw [sgl_app, if_pos hu]; norm_num
          · norm_num
        exact (abs_add_le _ _).trans (by linarith)
      · have h3 : S.wt x {i₀} = 1 := sA_one (g := g) (A := A) (a := 1) (ρ := gM) (ha := le_rfl) (hρ := hg.le) (q := i₀) (by rw [hup, hu])
        rw [h3]; norm_num
    · refine ((Sys.NB.const (s := S) x ((y u : ℝ) : ℂ)).congr fun ω => ?_).mono ?_
      · show ((y u + if (ω i₀ : Bool) = true then sgl a u else 0 : ℝ) : ℂ) = _
        rw [sgl_app, if_neg hu, ite_self, add_zero]
      · rw [Complex.norm_real]; exact (hy u).trans (by norm_num)
  obtain ⟨x, hx1, hx2⟩ : ∃ x : Si (side M g.N), up M g.N x = q ∧ prj g.N 0 x = (q : Si (side M 0)) := by
    obtain ⟨x, hx⟩ := up_ex (N := g.N) q
    exact ⟨x, hx, (ShQ.up_prj (Nat.zero_le _) x).trans hx⟩
  have h1 := (tay_main H.B H.hE H.he hS H.ee.le (V := 4) (T := R / 8) (by norm_num) (by linarith) (by rw [show 2 * (R / 8) * 4 = R by ring]; exact H.t1) (by rw [show 2 * (R / 8) * 4 = R by ring]; exact H.t2) hv (q := q) hx2).2
  have h2 := one_sw S i₀ hun h1 (fun _ => false) (fun _ => true)
  have g1 : v (fun _ => false) = y := funext fun u => by
    exact (congrArg (fun r : ℝ => y u + r) (if_neg Bool.false_ne_true)).trans (add_zero _)
  have g2 : v (fun _ => true) = y + sgl a := funext fun u => by
    exact congrArg (fun r : ℝ => y u + r) (if_pos rfl)
  have h5 : S.wt x univ = Real.exp (gM * XA g A x) := by
    refine (sA_wt (g := g) (A := A) (a := 1) (ρ := gM) (ha := le_rfl) (hρ := hg.le) x).trans ?_
    rw [one_pow, one_mul]
  have h6 : (dT q (own a) : ℝ) - 1 ≤ XA g A x := by
    rcases Nat.eq_zero_or_pos (dT q (own a)) with h | h
    · rw [h]; have := XA_nn (g := g) (A := A) x; push_cast; linarith
    · have h7 := XA_far (g := g) (A := A) (singleton_nonempty _) hx1 (d := dT q (own a) - 1) fun q' hq' => by
        rw [mem_singleton.1 hq']; omega
      rwa [Nat.cast_sub h, Nat.cast_one] at h7
  have h8 : ‖((qdR P.p (P.p.eh 0) q (y + sgl a) - qdR P.p (P.p.eh 0) q y : ℝ) : ℂ)‖ * S.wt x univ ≤ 2 * Cq P Ce R := by
    rw [Complex.ofReal_sub, ← g2, ← g1]
    refine le_trans (le_of_eq ?_) h2
    rw [g1]
  rw [h5, Complex.norm_real, Real.norm_eq_abs] at h8
  have h9 : Real.exp (gM * ((dT q (own a) : ℝ) - 1)) ≤ Real.exp (gM * XA g A x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h6 hg.le)
  have h10 := (mul_le_mul_of_nonneg_left h9 (abs_nonneg _)).trans h8
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h10

theorem sgl_le (u v : A0Var M) : |sgl u v| ≤ 2 := by
  rw [sgl_app]; split_ifs <;> norm_num

/-- the entries at one cube. -/
theorem ent_one (H : Hy P.p k gM cD Ce C₄ R) (hR : 16 ≤ R) (q : Cube M) (u v : A0Var M) :
    |dv2 (enR P.p (P.p.eh 0) q) u v| ≤ 4 * Cq P Ce R * Real.exp gM * Real.exp (-gM * (dT q (own u) : ℝ)) := by
  have h0 : qdR P.p (P.p.eh 0) q (0 : A0Var M → ℝ) = 0 := by
    have := qdR_smul (p := P.p) (P.p.eh 0) q 0 (0 : A0Var M → ℝ)
    rw [smul_zero] at this; rw [this]; ring
  have h1 := qd_move H hR q u (y := sgl v) (sgl_le v)
  have h2 := qd_move H hR q u (y := 0) (fun u => by rw [Pi.zero_apply, abs_zero]; norm_num)
  rw [zero_add, h0, sub_zero] at h2
  rw [pol H, show ∀ a b c : ℝ, a - b - c = (a - b) + -c from fun a b c => by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have h3 : Real.exp (-gM * ((dT q (own u) : ℝ) - 1)) = Real.exp gM * Real.exp (-gM * (dT q (own u) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [h3] at h1 h2
  linarith

theorem two_dec {A g z d₁ d₂ D : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g) (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (hD : D ≤ d₁ + d₂) (z1 : z ≤ A * Real.exp (-g * d₁)) (z2 : z ≤ A * Real.exp (-g * d₂)) :
    z ≤ A * Real.exp (-(g / 4) * D) * Real.exp (-(g / 4) * d₁) := by
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total d₁ d₂ with h | h
  · refine z2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
    nlinarith
  · refine z1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
    nlinarith

theorem HsF_eq (hee : 0 < P.p.eh 0) (u v : A0Var M) : P.HsF u v = ∑ q, dv2 (enR P.p (P.p.eh 0) q) u v := by
  show ∑ q, dv2 (fun z => P.en0 z q) u v = _
  exact sum_congr rfl fun q _ => by rw [en0_eq hee]

/-- the bound of the entries. -/
def Ceb (P : RPar g) (gM Ce R : ℝ) : ℝ := 4 * Cq P Ce R * Real.exp gM * ToP.Ssh (gM / 4)

theorem Cq_nn (H : Hy P.p k gM cD Ce C₄ R) : 0 ≤ Cq P Ce R := by have := H.Ce0; unfold Cq; positivity

theorem ent (H : Hy P.p k gM cD Ce C₄ R) (hR : 16 ≤ R) (u v : A0Var M) : |P.HsF u v| ≤ Ceb P gM Ce R * Real.exp (-(gM / 4) * (dT (own u) (own v) : ℝ)) := by
  have hg := H.B.hg
  have hC : 0 ≤ 4 * Cq P Ce R * Real.exp gM := by have := Cq_nn H; positivity
  rw [HsF_eq H.ee]
  have h1 : ∀ q : Cube M, |dv2 (enR P.p (P.p.eh 0) q) u v| ≤ 4 * Cq P Ce R * Real.exp gM * Real.exp (-(gM / 4) * (dT (own u) (own v) : ℝ)) * Real.exp (-(gM / 4) * (dT (own u) q : ℝ)) := fun q => by
    have e1 := ent_one H hR q u v
    have e2 := ent_one H hR q v u
    rw [dv2_symm H] at e2
    rw [MiP.dT_comm q (own u)] at e1
    rw [MiP.dT_comm q (own v)] at e2
    refine two_dec hC hg.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ e1 e2
    have := MiP.dT_tri (own u) q (own v)
    rw [MiP.dT_comm q (own v)] at this
    exact_mod_cast this
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => h1 q).trans ?_)
  rw [← mul_sum]
  have h2 := ToP.shell (MiP.cubesT (n := M)) (t := gM / 4) (by positivity) (own u)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  unfold Ceb; ring

theorem HsF_symm (H : Hy P.p k gM cD Ce C₄ R) : P.HsF.IsSymm := by
  refine Matrix.IsSymm.ext fun u v => ?_
  rw [HsF_eq H.ee, HsF_eq H.ee]
  exact sum_congr rfl fun q _ => dv2_symm H q v u

/-- **the floor of the form.** -/
theorem HsF_low (H : Hy P.p k gM cD Ce C₄ R) (y : A0Var M → ℝ) : lamLo * P.p.xh 0 ^ 2 / 150 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.HsF *ᵥ y) := by
  have h1 := quad_low H y
  have h2 : y ⬝ᵥ (P.HsF *ᵥ y) = 2 * ∑ q, qdR P.p (P.p.eh 0) q y := by
    have e1 : y ⬝ᵥ (P.HsF *ᵥ y) = ∑ u, ∑ v, ∑ q, dv2 (enR P.p (P.p.eh 0) q) u v * (y u * y v) := by
      unfold dotProduct mulVec dotProduct
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      show y u * (P.HsF u v * y v) = _
      rw [HsF_eq H.ee, sum_mul, mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [e1, mul_sum]
    have e2 : ∀ q : Cube M, 2 * qdR P.p (P.p.eh 0) q y = ∑ u, ∑ v, dv2 (enR P.p (P.p.eh 0) q) u v * (y u * y v) := fun q => by unfold qdR; ring
    rw [sum_congr rfl fun q _ => e2 q]
    refine Eq.trans (sum_congr rfl fun u _ => sum_comm) ?_
    exact sum_comm
  have h3 : y ⬝ᵥ y = ∑ u, y u ^ 2 := by unfold dotProduct; exact sum_congr rfl fun u _ => by ring
  rw [h2, h3]
  linarith

end FoP

end

end PaperLean

end PartE

section PartF

/-! # FormH, parts C, D: the inverse and the constants -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FoP

open LhP NewLeanP5 ShipGas
open RecB.GenPK80.GTiIface (dVar)

theorem own_card {M : ℕ} [NeZero M] (q : Cube M) : (univ.filter fun u : A0Var M => own u = q).card ≤ 4 := by
  have h := TcP.card_lab4 ({q} : Finset (Cube M))
  rw [card_singleton, mul_one] at h
  refine le_trans (card_le_card fun u hu => ?_) h.le
  unfold lab
  rw [mem_filter] at hu ⊢
  exact ⟨mem_univ _, mem_singleton.2 hu.2⟩

theorem own_card' {M : ℕ} [NeZero M] (q : Cube M) {D : DecidablePred fun u : A0Var M => own u = q} : (@Finset.filter _ (fun u : A0Var M => own u = q) D univ).card ≤ 4 := by
  convert own_card q

/-- Combes-Thomas without parameters, for any instance of decidable equality. -/
theorem ctG {c C ν₀ : ℝ} (n₀ : ℕ) (hc : 0 < c) (hcC : c ≤ C) (hν : 0 < ν₀) : ∃ ν₁ K₁ : ℝ, 0 < ν₁ ∧ 0 < K₁ ∧ ∀ (Q L : Type) [Fintype Q] [Fintype L] [D : DecidableEq L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) →
    ∀ B : Matrix L L ℝ, B.IsSymm → (∀ y : L → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) → (∀ y : L → ℝ, y ⬝ᵥ (B *ᵥ y) ≤ C * (y ⬝ᵥ y)) →
      (∀ u u', |B u u'| ≤ C * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) → ∀ u u', |B⁻¹ u u'| ≤ K₁ / c * Real.exp (-ν₁ * (d (cb u) (cb u') : ℝ)) := by
  obtain ⟨ν₁, K₁, hν₁, -, hK₁, hCT⟩ := combesThomas c C ν₀ n₀ hc hcC hν
  obtain ⟨κ₁, -, -, hCT⟩ := hCT 1 le_rfl
  refine ⟨ν₁, K₁, hν₁, hK₁, fun Q L _ _ D d cb hQ hcb B b1 b2 b3 b4 u u' => ?_⟩
  obtain rfl : D = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := ((hCT Q L d cb hQ hcb B b1 b2 b3 b4).2.1) 0 le_rfl u u'
  rw [zero_smul, add_zero, add_zero] at h
  exact h

/-- the ceiling from the decay. -/
theorem ceil_of {M : ℕ} [NeZero M] {B : Matrix (A0Var M) (A0Var M) ℝ} {C₁ ν : ℝ} (hC : 0 ≤ C₁) (hν : 0 < ν) (h : ∀ u v, |B u v| ≤ C₁ * Real.exp (-ν * (dT (own u) (own v) : ℝ))) (y : A0Var M → ℝ) :
    y ⬝ᵥ (B *ᵥ y) ≤ C₁ * (4 * ToP.Ssh ν) * (y ⬝ᵥ y) := by
  have h1 : ∀ u : A0Var M, ∑ u', C₁ * Real.exp (-ν * (dT (own u) (own u') : ℝ)) ≤ C₁ * (4 * ToP.Ssh ν) := fun u => by
    rw [← mul_sum]
    have := ToP.labels (MiP.cubesT (n := M)) (cb := (own : A0Var M → Cube M)) (n₀ := 4) (fun q => own_card' q) hν (own u)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hC
  have h2 := ToP.schur (-B) (fun u v => C₁ * Real.exp (-ν * (dT (own u) (own v) : ℝ))) _ (fun u v => by rw [Matrix.neg_apply, abs_neg]; exact h u v) h1 (fun u' => by
    refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) (h1 u')
    rw [MiP.dT_comm]) y
  rw [Matrix.neg_mulVec, dotProduct_neg] at h2
  linarith

/-- **the form at one set of parameters**, all clauses. -/
theorem form_one [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM cD Ce C₄ R C₁ C ν₁ K₁ Ct : ℝ} (H : Hy P.p k gM cD Ce C₄ R) (hR : 16 ≤ R) (hC₁ : Ceb P gM Ce R ≤ C₁)
    (h1 : C₁ ≤ C) (h2 : C₁ * (4 * ToP.Ssh (gM / 4)) ≤ C) (hν : 0 < ν₁) (hK : 0 < K₁)
    (hCT : ∀ B : Matrix (A0Var M) (A0Var M) ℝ, B.IsSymm → (∀ y : A0Var M → ℝ, lamLo * P.p.xh 0 ^ 2 / 150 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) → (∀ y : A0Var M → ℝ, y ⬝ᵥ (B *ᵥ y) ≤ C * (y ⬝ᵥ y)) →
      (∀ u u', |B u u'| ≤ C * Real.exp (-(gM / 4) * (dT (own u) (own u') : ℝ))) → ∀ u u', |B⁻¹ u u'| ≤ K₁ / (lamLo * P.p.xh 0 ^ 2 / 150) * Real.exp (-ν₁ * (dT (own u) (own u') : ℝ)))
    (c1 : C ≤ Ct) (c2 : K₁ / (lamLo * P.p.xh 0 ^ 2 / 150) ≤ Ct) (c3 : 3 / ν₁ ≤ Ct) :
    P.HsF.IsSymm ∧ (∀ y : A0Var M → ℝ, lamLo * P.p.xh 0 ^ 2 / 150 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.HsF *ᵥ y)) ∧ (∀ y : A0Var M → ℝ, y ⬝ᵥ (P.HsF *ᵥ y) ≤ Ct * (y ⬝ᵥ y)) ∧
      ∀ u v, |P.HsF⁻¹ u v| ≤ Ct * Real.exp (-(1 / Ct) * (dVar u v : ℝ)) := by
  have hg := H.B.hg
  have hCe : 0 ≤ Ceb P gM Ce R := by
    have := Cq_nn H; have := ToP.Ssh_nonneg (gM / 4); unfold Ceb; positivity
  have hC10 : 0 ≤ C₁ := hCe.trans hC₁
  have e1 : ∀ u v, |P.HsF u v| ≤ C₁ * Real.exp (-(gM / 4) * (dT (own u) (own v) : ℝ)) := fun u v => (ent H hR u v).trans (mul_le_mul_of_nonneg_right hC₁ (Real.exp_nonneg _))
  have hyy : ∀ y : A0Var M → ℝ, 0 ≤ y ⬝ᵥ y := fun y => sum_nonneg fun u _ => mul_self_nonneg _
  have e2 : ∀ y : A0Var M → ℝ, y ⬝ᵥ (P.HsF *ᵥ y) ≤ C * (y ⬝ᵥ y) := fun y => (ceil_of hC10 (by positivity) e1 y).trans (mul_le_mul_of_nonneg_right h2 (hyy y))
  have hCt : 0 < Ct := lt_of_lt_of_le (by positivity) c3
  refine ⟨HsF_symm H, HsF_low H, fun y => (e2 y).trans (mul_le_mul_of_nonneg_right c1 (hyy y)), fun u v => ?_⟩
  refine (hCT P.HsF (HsF_symm H) (HsF_low H) e2 (fun u v => (e1 u v).trans (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _))) u v).trans ?_
  refine mul_le_mul c2 (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) hCt.le
  have d1 : (dVar u v : ℝ) ≤ 3 * (dT (own u) (own v) : ℝ) := by exact_mod_cast Sec8.cubeDist1_le_dT (own u) (own v)
  have d2 : 1 / Ct * (dVar u v : ℝ) ≤ 1 / Ct * (3 * (dT (own u) (own v) : ℝ)) := mul_le_mul_of_nonneg_left d1 (by positivity)
  have d3 : 3 / Ct ≤ ν₁ := by rw [div_le_iff₀ hCt]; rw [div_le_iff₀ hν] at c3; linarith
  have d4 : 1 / Ct * (3 * (dT (own u) (own v) : ℝ)) = 3 / Ct * (dT (own u) (own v) : ℝ) := by ring
  have d5 : 3 / Ct * (dT (own u) (own v) : ℝ) ≤ ν₁ * (dT (own u) (own v) : ℝ) := mul_le_mul_of_nonneg_right d3 (Nat.cast_nonneg _)
  linarith

/-- the number `Cq` does not depend on `l`. -/
theorem Cq_num [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} (he : 0 < P.p.e₀) {Ce t₀ : ℝ} (ht : 0 < t₀) : Cq P Ce (t₀ / P.p.eh 0) = 128 * Ce / t₀ ^ 2 := by
  have hee : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  have h1 := e_sq (P := P) he
  unfold Cq
  rw [mul_div_assoc, mul_div_assoc, h1]
  field_simp
  ring

end FoP

open FoP LhP NewLeanP5 in
/-- **T15.** The form of the unit lattice is symmetric, has the floor `lamLo δ₀²/150`, a ceiling, and a decaying inverse. -/
theorem formH [LamR] : FormH := by
  intro δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨C₄, hC₄, hdat⟩ := datB_ex hδ hMc hg hg1 k
  obtain ⟨Ce, cs, hCe, hcs, hcs2, hloc⟩ := engLoc δ Mc gM k hδ hMc hg hg1 F1
  have hCm := k.Cm_le
  have hc2 := k.c₂_pos
  have hCm0 : 0 < k.Cm := by linarith
  have hC40 : 0 < C₄ := by linarith
  refine ⟨1, one_pos, fun A hA e1 e2 e3 e4 _ => ⟨1, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ?_⟩⟩⟩
  have hw : 0 < min k.c₂ (min (cs / k.Cm) (min (1 / (100 * (C₄ * k.Cm))) (1 / 20))) := lt_min hc2 (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  generalize hwd : min k.c₂ (min (cs / k.Cm) (min (1 / (100 * (C₄ * k.Cm))) (1 / 20))) = w at hw
  have w1 : w ≤ k.c₂ := by rw [← hwd]; exact min_le_left _ _
  have w2 : k.Cm * w ≤ cs := by
    have h : w ≤ cs / k.Cm := by rw [← hwd]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hCm0] at h; linarith
  have w3 : C₄ * (k.Cm * w) ≤ 1 / 100 := by
    have h : w ≤ 1 / (100 * (C₄ * k.Cm)) := by rw [← hwd]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have w4 : w ≤ 1 / 20 := by rw [← hwd]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨w / 2, by positivity, fun δ₀ hd0 hd1 => ?_⟩
  set t₀ : ℝ := δ₀ / 3 with ht
  have ht0 : 0 < t₀ := by positivity
  have hS := ToP.Ssh_nonneg (gM / 4)
  set C₁ : ℝ := 4 * (128 * Ce / t₀ ^ 2) * Real.exp gM * ToP.Ssh (gM / 4) with hC₁
  have hC10 : 0 ≤ C₁ := by positivity
  set c : ℝ := lamLo * δ₀ ^ 2 / 150 with hc
  have hc0 : 0 < c := by positivity
  set C : ℝ := max C₁ (max (C₁ * (4 * ToP.Ssh (gM / 4))) c) with hC
  obtain ⟨ν₁, K₁, hν₁, hK₁, hCT⟩ := ctG (c := c) (C := C) (ν₀ := gM / 4) 4 hc0 ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  refine ⟨max 1 (max C (max (K₁ / c) (3 / ν₁))), le_max_left _ _, fun Ct hCt a b _ _ => ⟨-Real.log (t₀ / 16), fun M κ _ g P hP hx hl => ?_⟩⟩
  have q0 := (le_max_right _ _).trans hCt
  have q1 : C ≤ Ct := (le_max_left _ _).trans q0
  have q2 : K₁ / c ≤ Ct := ((le_max_left _ _).trans (le_max_right _ _)).trans q0
  have q3 : 3 / ν₁ ≤ Ct := ((le_max_right _ _).trans (le_max_right _ _)).trans q0
  have he := hP.e_pos
  have hxp := hP.x_pos
  have hee : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  have hx' : P.p.x₀ * 5 ^ (g.N - 0) = δ₀ := hx
  have hsm : P.p.eh 0 ≤ t₀ / 16 := by
    rw [ScP.eh_exp hP 0, ← Real.exp_log (show 0 < t₀ / 16 by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  have hRe : P.p.eh 0 * (t₀ / P.p.eh 0) = t₀ := mul_div_cancel₀ _ hee.ne'
  have hsum : δ₀ + t₀ ≤ w := by rw [ht]; linarith
  have E1 : P.p.δ = δ := hP.hδ.trans e1
  have E2 : P.p.Mc = Mc := hP.hMc.trans e2
  have E3 : P.p.c₀ = k.c₀ := by rw [← e4]; exact hP.hc₀
  have E4 : 2 * k.M₁ ∣ M := by rw [← e4]; exact hP.div
  have hδw : δ₀ ≤ w := by linarith
  have hB : ShQ.Ba P.p k gM 0 :=
    { hδ := by rw [E1]; exact hδ
      hMc := by rw [E2]; exact hMc
      hg := hg
      hg1 := hg1
      F1 := by rw [E1, E2]; exact F1
      hol := by rw [E1, E2]; exact hol
      hc₀ := E3
      div := E4
      hi := Nat.zero_le _
      hx := hxp.le
      hx' := by rw [hx']; exact hδw.trans w1 }
  have hwcs : w ≤ cs := le_trans (le_mul_of_one_le_left hw.le hCm) w2
  have H : Hy P.p k gM cs Ce C₄ (t₀ / P.p.eh 0) :=
    { B := hB
      hE := hloc cs hcs le_rfl M g.N 0 E4 (Nat.zero_le _) P.p E1 E2 E3 hxp.le (by rw [hx']; exact hδw.trans hwcs)
      he := he
      hx := hxp
      Ce0 := by linarith
      R0 := by positivity
      t1 := by rw [hx', hRe]; exact hsum.trans w1
      t2 := by rw [hx', hRe]; exact (mul_le_mul_of_nonneg_left hsum hCm0.le).trans w2
      C1 := hC₄
      D := hdat M g.N P.p E1 E2 hxp.le (by rw [hx']; exact hδw.trans w1)
      t3 := by rw [hx', hRe]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hCm0.le) hC40.le).trans w3
      x1 := by rw [hx]; exact hδw.trans w4
      R1 := by rw [hx, ht]; exact le_of_eq (by field_simp) }
  have hR : 16 ≤ t₀ / P.p.eh 0 := by rw [le_div_iff₀ hee]; linarith
  refine form_one H hR (C₁ := C₁) (C := C) (ν₁ := ν₁) (K₁ := K₁) (le_of_eq ?_) (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hν₁ hK₁ (fun B b1 b2 b3 b4 u u' => ?_) q1 (by rw [hx]; exact q2) q3
  · unfold Ceb
    rw [Cq_num he ht0]
  · rw [hx] at b2 ⊢
    exact hCT (Cube M) (A0Var M) dT own MiP.cubesT (fun q => own_card' q) B b1 b2 b3 b4 u u'

end

end PaperLean


end PartF

#print axioms PaperLean.formH
