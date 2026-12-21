import PaperNGlow

/-!
# Several complex variables with one summed slot, for L5T

`cauchyF` : Cauchy's bounds for the iterated Frechet derivative on a ball. `master` : a sum over cubes of holomorphic functions, each of which depends little on
the labels of far cubes; every derivative is bounded with the `ℓ¹` norm in ONE slot of your choice and the sup norm in the others, uniformly in the volume.
-/

set_option autoImplicit false

open Finset Metric
open scoped BigOperators Classical

namespace PaperLean.NGana

noncomputable section

/-- the constants of Cauchy's bounds. -/
def Cc : ℕ → ℝ
  | 0 => 1
  | k + 1 => 4 * 2 ^ k * Cc k

theorem Cc_pos : ∀ k, 0 < Cc k
  | 0 => one_pos
  | k + 1 => by have := Cc_pos k; unfold Cc; positivity

/-- **Cauchy's bounds on a ball**, for functions with values in any normed space. -/
theorem cauchyF {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {c : E} {r B : ℝ},
    0 < r → ContDiffOn ℂ k f (ball c r) → (∀ z ∈ ball c r, ‖f z‖ ≤ B) → ‖iteratedFDeriv ℂ k f c‖ ≤ Cc k * B / r ^ k := by
  induction k with
  | zero =>
    intro F _ _ f c r B hr _ hB
    rw [norm_iteratedFDeriv_zero]
    simpa [Cc] using hB c (mem_ball_self hr)
  | succ k ih =>
    intro F _ _ f c r B hr hf hB
    have hr2 : 0 < r / 2 := by positivity
    have hsub : ∀ z ∈ ball c (r / 2), ball z (r / 2) ⊆ ball c r := fun z hz y hy => by
      rw [mem_ball] at hz hy ⊢
      linarith [dist_triangle y z c]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c (mem_ball_self hr))
    have hd : DifferentiableOn ℂ f (ball c r) := hf.differentiableOn (by simp)
    have h1 : ∀ z ∈ ball c (r / 2), ‖fderiv ℂ f z‖ ≤ 4 * B / r := fun z hz => by
      have h2 := Complex.norm_fderiv_le_div_of_mapsTo_ball (R₂ := 2 * B) (hd.mono (hsub z hz)) (fun y hy => by
        rw [mem_closedBall, dist_eq_norm]
        have a1 := hB y (hsub z hz hy)
        have a2 := hB z (hsub z hz (mem_ball_self hr2))
        linarith [norm_sub_le (f y) (f z)]) hr2
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
    have h3 : ContDiffOn ℂ k (fderiv ℂ f) (ball c (r / 2)) := (hf.fderiv_of_isOpen isOpen_ball (by push_cast; exact le_rfl)).mono (ball_subset_ball (by linarith))
    have h4 := ih hr2 h3 h1
    rw [norm_iteratedFDeriv_fderiv] at h4
    refine h4.trans (le_of_eq ?_)
    rw [Cc, div_pow, pow_succ]
    field_simp

section Fam

variable {L Q : Type} [Fintype L] [Fintype Q] (ow : L → Q)

/-- the labels of one cube put to `0`. -/
def killL (q : Q) : (L → ℂ) →L[ℂ] (L → ℂ) := ContinuousLinearMap.pi fun u => if ow u = q then 0 else ContinuousLinearMap.proj u

omit [Fintype L] [Fintype Q] in
theorem killL_app (q : Q) (v : L → ℂ) (u : L) : killL ow q v u = if ow u = q then 0 else v u := by
  unfold killL
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

omit [Fintype Q] in
theorem killL_le (q : Q) (v : L → ℂ) : ‖killL ow q v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => ?_
  rw [killL_app]
  split_ifs
  · simp
  · exact norm_le_pi_norm v u

/-- real labels as complex ones. -/
def iR (L : Type) [Fintype L] : (L → ℝ) →L[ℝ] (L → ℂ) := ContinuousLinearMap.pi fun u => Complex.ofRealCLM.comp (ContinuousLinearMap.proj u)

theorem iR_app (x : L → ℝ) (u : L) : iR L x u = (x u : ℂ) := rfl

theorem iR_norm (x : L → ℝ) : ‖iR L x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => ?_)
  · rw [iR_app, Complex.norm_real]; exact norm_le_pi_norm x u
  · have := norm_le_pi_norm (iR L x) u
    rwa [iR_app, Complex.norm_real] at this

/-- **a family of holomorphic functions, one for every cube, that depend little on the labels of far cubes.** -/
structure FamB (d : Q → Q → ℝ) (G : Q → (L → ℂ) → ℂ) (r B ρ : ℝ) : Prop where
  hol : ∀ q, DifferentiableOn ℂ (G q) (ball 0 r)
  dec : ∀ q q', ∀ v ∈ ball (0 : L → ℂ) r, ‖G q v - G q (killL ow q' v)‖ ≤ B * Real.exp (-(ρ * d q q'))

/-- the derivatives of the real part on real labels. -/
theorem reD {G : (L → ℂ) → ℂ} {r : ℝ} (hG : DifferentiableOn ℂ G (ball 0 r)) (k : ℕ) {x : L → ℝ} (hx : iR L x ∈ ball (0 : L → ℂ) r) (a : Fin k → L → ℝ) :
    iteratedFDeriv ℝ k (fun z => (G (iR L z)).re) x a = (iteratedFDeriv ℂ k G (iR L x) fun i => iR L (a i)).re := by
  have hU : IsOpen (ball (0 : L → ℂ) r) := isOpen_ball
  have hV : IsOpen (iR L ⁻¹' ball (0 : L → ℂ) r) := hU.preimage (iR L).continuous
  have h1 : ContDiffOn ℂ k G (ball 0 r) := LaP.hol_smooth hU hG k
  have h1R : ContDiffOn ℝ k G (ball 0 r) := h1.restrict_scalars ℝ
  have h2 := (h1.contDiffAt (hU.mem_nhds hx)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  have h3 : iteratedFDeriv ℝ k (fun z => (G (iR L z)).re) x = Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k (G ∘ iR L) x) := by
    have h4 : ContDiffAt ℝ k (G ∘ iR L) x := (h1R.contDiffAt (hU.mem_nhds hx)).comp x (iR L).contDiff.contDiffAt
    exact Complex.reCLM.iteratedFDeriv_comp_left h4 le_rfl
  have h5 : iteratedFDeriv ℝ k (G ∘ iR L) x = (iteratedFDeriv ℝ k G (iR L x)).compContinuousLinearMap fun _ => iR L := by
    have h6 := (iR L).iteratedFDerivWithin_comp_right h1R hU.uniqueDiffOn hV.uniqueDiffOn hx le_rfl
    rwa [iteratedFDerivWithin_of_isOpen k hV hx, iteratedFDerivWithin_of_isOpen k hU hx] at h6
  rw [h3, h5]
  show (iteratedFDeriv ℝ k G (iR L x) fun i => iR L (a i)).re = _
  rw [← h2]
  rfl

/-- one slot, one label: the derivative is that of the difference. -/
theorem one_lab {d : Q → Q → ℝ} {G : Q → (L → ℂ) → ℂ} {r B ρ : ℝ} (hr : 0 < r) (H : FamB ow d G r B ρ) (q : Q) {k : ℕ} (j : Fin k) {y : L → ℂ} (hy : ‖y‖ ≤ r / 2) (m : Fin k → L → ℂ) (u : L) :
    ‖iteratedFDeriv ℂ k (G q) y (Function.update m j (Pi.single u 1))‖ ≤ Cc k * (B * Real.exp (-(ρ * d q (ow u)))) / (r / 2) ^ k * ∏ i ∈ univ.erase j, ‖m i‖ := by
  have hr2 : 0 < r / 2 := by positivity
  have hsub : ball y (r / 2) ⊆ ball (0 : L → ℂ) r := fun z hz => by
    rw [mem_ball] at hz; rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z y
    rw [← dist_eq_norm] at this; linarith
  have hyr : y ∈ ball (0 : L → ℂ) r := hsub (mem_ball_self hr2)
  have hU : IsOpen (ball (0 : L → ℂ) r) := isOpen_ball
  set κ := killL ow (ow u) with hκ
  have hκb : ∀ z ∈ ball (0 : L → ℂ) r, κ z ∈ ball (0 : L → ℂ) r := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; exact (killL_le ow _ _).trans_lt hz
  have hG := LaP.hol_smooth hU (H.hol q) k
  have hV : IsOpen (κ ⁻¹' ball (0 : L → ℂ) r) := hU.preimage κ.continuous
  have hGk : ContDiffOn ℂ k (G q ∘ κ) (κ ⁻¹' ball (0 : L → ℂ) r) := hG.comp κ.contDiff.contDiffOn fun z hz => hz
  have hh : ContDiffOn ℂ k (fun z => G q z - G q (κ z)) (ball 0 r) := hG.sub (hGk.mono hκb)
  -- the second function does not see the slot `j`
  have h0 : iteratedFDeriv ℂ k (G q ∘ κ) y (Function.update m j (Pi.single u 1)) = 0 := by
    have h6 := κ.iteratedFDerivWithin_comp_right hG hU.uniqueDiffOn hV.uniqueDiffOn (hκb y hyr) (le_refl (k : WithTop ℕ∞))
    rw [iteratedFDerivWithin_of_isOpen k hV (hκb y hyr), iteratedFDerivWithin_of_isOpen k hU (hκb y hyr)] at h6
    rw [h6, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine ContinuousMultilinearMap.map_coord_zero _ j ?_
    rw [Function.update_self]
    funext u'
    rw [hκ, killL_app]
    split_ifs with h
    · rfl
    · exact Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _
  have h1 : iteratedFDeriv ℂ k (G q) y (Function.update m j (Pi.single u 1)) = iteratedFDeriv ℂ k (fun z => G q z - G q (κ z)) y (Function.update m j (Pi.single u 1)) := by
    have e : (fun z => G q z - G q (κ z)) = G q - G q ∘ κ := rfl
    rw [e, iteratedFDeriv_sub_apply (hG.contDiffAt (hU.mem_nhds hyr)) (hGk.contDiffAt (hV.mem_nhds (hκb y hyr))), _root_.sub_apply, h0, sub_zero]
  rw [h1]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h2 := cauchyF k hr2 (hh.mono hsub) fun z hz => H.dec q (ow u) z (hsub hz)
  have h3 : ∏ i, ‖Function.update m j (Pi.single u (1 : ℂ)) i‖ = ∏ i ∈ univ.erase j, ‖m i‖ := by
    rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
    have : ‖(Pi.single u (1 : ℂ) : L → ℂ)‖ = 1 := by rw [Pi.norm_single, norm_one]
    rw [this, one_mul]
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (prod_nonneg fun _ _ => norm_nonneg _)

/-- **the summed bound.** The slot `j` in the `ℓ¹` norm, the others in the sup norm. -/
theorem master {d : Q → Q → ℝ} {G : Q → (L → ℂ) → ℂ} {r B ρ S : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (H : FamB ow d G r B ρ) (hS : ∀ q', ∑ q, Real.exp (-(ρ * d q q')) ≤ S) {k : ℕ} (j : Fin k)
    {x : L → ℝ} (hx : ‖x‖ ≤ r / 2) (a : Fin k → L → ℝ) :
    |iteratedFDeriv ℝ k (fun z => ∑ q, (G q (iR L z)).re) x a| ≤ Cc k * B * S / (r / 2) ^ k * (∑ u, |a j u|) * ∏ i ∈ univ.erase j, ‖a i‖ := by
  have hr2 : 0 < r / 2 := by positivity
  have hy : ‖iR L x‖ ≤ r / 2 := by rw [iR_norm]; exact hx
  have hyr : iR L x ∈ ball (0 : L → ℂ) r := by rw [mem_ball_zero_iff]; linarith
  have hU : IsOpen (ball (0 : L → ℂ) r) := isOpen_ball
  have hc : ∀ q ∈ (univ : Finset Q), ContDiffAt ℝ k (fun z => (G q (iR L z)).re) x := fun q _ => by
    have h1 : ContDiffAt ℝ k (G q) (iR L x) := ((LaP.hol_smooth hU (H.hol q) k).restrict_scalars ℝ).contDiffAt (hU.mem_nhds hyr)
    exact Complex.reCLM.contDiff.contDiffAt.comp x (h1.comp x (iR L).contDiff.contDiffAt)
  rw [iteratedFDeriv_fun_sum_apply hc, _root_.sum_apply]
  set pr := ∏ i ∈ univ.erase j, ‖a i‖ with hpr
  have hpr0 : 0 ≤ pr := prod_nonneg fun _ _ => norm_nonneg _
  have hC := (Cc_pos k).le
  have key : ∀ q, |iteratedFDeriv ℝ k (fun z => (G q (iR L z)).re) x a| ≤ ∑ u, |a j u| * (Cc k * (B * Real.exp (-(ρ * d q (ow u)))) / (r / 2) ^ k * pr) := fun q => by
    rw [reD (H.hol q) k hyr]
    refine (Complex.abs_re_le_norm _).trans ?_
    set m : Fin k → L → ℂ := fun i => iR L (a i) with hm
    have e1 : m = Function.update m j (∑ u, (a j u : ℂ) • (Pi.single u (1 : ℂ) : L → ℂ)) := by
      have : ∑ u, (a j u : ℂ) • (Pi.single u (1 : ℂ) : L → ℂ) = m j := by
        funext u'
        rw [Finset.sum_apply, hm]
        simp [Pi.single_apply, iR_app]
      rw [this, Function.update_eq_self]
    have e2 : iteratedFDeriv ℂ k (G q) (iR L x) m = ∑ u, (a j u : ℂ) • iteratedFDeriv ℂ k (G q) (iR L x) (Function.update m j (Pi.single u 1)) := by
      conv_lhs => rw [e1]
      refine ((iteratedFDeriv ℂ k (G q) (iR L x)).toMultilinearMap.map_update_sum univ j (fun u => (a j u : ℂ) • (Pi.single u (1 : ℂ) : L → ℂ)) m).trans ?_
      exact sum_congr rfl fun u _ => (iteratedFDeriv ℂ k (G q) (iR L x)).toMultilinearMap.map_update_smul _ _ _ _
    rw [e2]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((one_lab ow hr H q j hy m u).trans (le_of_eq ?_)) (abs_nonneg _)
    rw [hpr]
    congr 1
    exact prod_congr rfl fun i _ => iR_norm _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => key q).trans ?_)
  rw [sum_comm]
  have e3 : ∀ u, ∑ q, |a j u| * (Cc k * (B * Real.exp (-(ρ * d q (ow u)))) / (r / 2) ^ k * pr) = |a j u| * (Cc k * B / (r / 2) ^ k * pr) * ∑ q, Real.exp (-(ρ * d q (ow u))) := fun u => by
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  simp only [e3]
  calc ∑ u, |a j u| * (Cc k * B / (r / 2) ^ k * pr) * ∑ q, Real.exp (-(ρ * d q (ow u))) ≤ ∑ u, |a j u| * (Cc k * B / (r / 2) ^ k * pr) * S :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hS _) (by positivity)
    _ = _ := by rw [← sum_mul, ← sum_mul]; ring

/-- a direction that the function does not see. -/
theorem slot_zero {f : (L → ℝ) → ℝ} {V : Set (L → ℝ)} (hV : IsOpen V) {k : ℕ} (hf : ContDiffOn ℝ k f V) (π : (L → ℝ) →L[ℝ] (L → ℝ)) (hπV : ∀ x ∈ V, π x ∈ V) (hπ : ∀ x ∈ V, f (π x) = f x)
    {x : L → ℝ} (hx : x ∈ V) (a : Fin k → L → ℝ) (j : Fin k) (hj : π (a j) = 0) : iteratedFDeriv ℝ k f x a = 0 := by
  have hW : IsOpen (π ⁻¹' V) := hV.preimage π.continuous
  have h6 := π.iteratedFDerivWithin_comp_right hf hV.uniqueDiffOn hW.uniqueDiffOn (hπV x hx) (le_refl (k : WithTop ℕ∞))
  rw [iteratedFDerivWithin_of_isOpen k hW (hπV x hx), iteratedFDerivWithin_of_isOpen k hV (hπV x hx)] at h6
  have h7 : f =ᶠ[nhds x] f ∘ π := by
    filter_upwards [hV.mem_nhds hx] with z hz
    exact (hπ z hz).symm
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h7 k).eq_of_nhds, h6, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ContinuousMultilinearMap.map_coord_zero _ j hj

/-- **the difference of a derivative along a segment from `0`**: one more derivative, with `x` in the new (first) slot. -/
theorem seg_diff {f : (L → ℝ) → ℝ} {V : Set (L → ℝ)} (hV : IsOpen V) (hc : ∀ x ∈ V, ∀ s ∈ Set.Icc (0 : ℝ) 1, s • x ∈ V) {k : ℕ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f V) {x : L → ℝ} (hx : x ∈ V) (a : Fin k → L → ℝ) {C : ℝ}
    (hC : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedFDeriv ℝ (k + 1) f (s • x) (Fin.cons x a : Fin (k + 1) → L → ℝ)| ≤ C) : |iteratedFDeriv ℝ k f x a - iteratedFDeriv ℝ k f 0 a| ≤ C := by
  have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => iteratedFDeriv ℝ k f (s • x) a) (iteratedFDeriv ℝ (k + 1) f (s • x) (Fin.cons x a : Fin (k + 1) → L → ℝ)) (Set.Icc 0 1) s := fun s hs => by
    have h2 : ContDiffAt ℝ (k + 1 : ℕ) f (s • x) := hf.contDiffAt (hV.mem_nhds (hc x hx s hs))
    have h3 : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (s • x) := h2.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have h4 : HasDerivAt (fun s : ℝ => s • x) x s := by simpa using (hasDerivAt_id s).smul_const x
    have h5 := h3.hasFDerivAt.comp_hasDerivAt s h4
    have h6 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => L → ℝ) ℝ a).hasFDerivAt.comp_hasDerivAt s h5)
    refine HasDerivAt.hasDerivWithinAt ?_
    rw [iteratedFDeriv_succ_apply_left]
    simp only [Fin.cons_zero, Fin.tail_cons]
    exact h6
  have h7 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le h1 hC (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simpa using h7

end Fam

end

end PaperLean.NGana

#print axioms PaperLean.NGana.master
#print axioms PaperLean.NGana.slot_zero
#print axioms PaperLean.NGana.seg_diff
