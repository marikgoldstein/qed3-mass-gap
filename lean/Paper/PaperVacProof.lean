import PaperVaci
import PaperToolProof
import PaperPolyProof
import PaperAvProof
import PaperAlgProof
import PaperEngProof

/-!
# The quadratic form of one averaging step at the zero configuration, and the vanishing of the first order

Proofs of `VacForm` and `FirstOrd` (module `PaperVaci`), without hypotheses. Used: `engTot`, `datEq`, `flucCoord`, `curvFloor`, `enStep` (`PaperEngProof`), `minF2`, `minWeak`, `rsdEq` (`PaperAlgProof`), the sums over cubes and the
Schur test (`PaperToolProof`).

* Part 1: the floor of the scalar part, for every fine field: the Poincaré inequality on the blocks of side `5^κ`, uniform in `κ`, by induction over the levels.
* Part 2: the displaced configurations `dsp` for small labels: existence, bounds `c₀/2`, uniqueness, holomorphic dependence, the exponent in closed form.
* Part 3: distances on the tori of all heights, the support of the displacement by one label, the system with one parameter.
* Part 4: the first variation of the exponent of one height for fixed data. Part 5: completing the square in the data of the height `h+1`. Part 6: `firstOrd`.
* Part 7: the response to one label decays (`MinF1` for the system with one parameter). Part 8: the derivatives at zero, their decay and reality. Part 9: the limit of second order.
* Part 10: real symmetric matrices from products of linear forms, sums of products of decaying functions. Part 11: entries and floor of the form. Part 12: `vacForm`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped BigOperators Classical

/-! # Part 1 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP

/-! ## the floor of the scalar part -/

section onestep

variable {n : ℕ} [NeZero n]

theorem cs_norm {ι : Type} (S : Finset ι) (f : ι → ℂ) : ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans sq_sum_le_card_mul_sum_sq

/-- the mean and the variance. -/
theorem variance {ι : Type} [Fintype ι] (f : ι → ℂ) (m : ℂ) (c : ℝ) (hc : (Fintype.card ι : ℝ) = c) (hm : ∑ i, f i = c * m) :
    ∑ i, ‖f i‖ ^ 2 = c * ‖m‖ ^ 2 + ∑ i, ‖f i - m‖ ^ 2 := by
  have h1 : ∑ i, (f i).re = c * m.re := by
    have := congrArg Complex.re hm
    rw [Complex.re_sum, Complex.re_ofReal_mul] at this; exact this
  have h2 : ∑ i, (f i).im = c * m.im := by
    have := congrArg Complex.im hm
    rw [Complex.im_sum, Complex.im_ofReal_mul] at this; exact this
  have h3 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]
  have h4 : ∀ i, ‖f i - m‖ ^ 2 = ‖f i‖ ^ 2 - 2 * m.re * (f i).re - 2 * m.im * (f i).im + ‖m‖ ^ 2 := by
    intro i
    simp only [h3, Complex.sub_re, Complex.sub_im]; ring
  simp only [h4, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, sum_const, card_univ, nsmul_eq_mul, hc]
  rw [h3 m]; ring

theorem path_le (f : Si (5 * n) → ℂ) (y : Si n) (R : ℝ) (hR : ∀ t μ, ‖gr f (pt y t, μ)‖ ≤ R) (t : Offs) : ‖f (pt y t) - f (corner y)‖ ≤ 12 * R := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 0)
  have h5 : ∀ i, (t i : ℕ) ≤ 4 := fun i => by omega
  have key : ∀ (g : ℕ → ℂ) (m : ℕ), m ≤ 4 → (∀ j < m, ‖g j‖ ≤ R) → ‖∑ j ∈ range m, g j‖ ≤ 4 * R := by
    intro g m hm hg
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj => hg j (mem_range.1 hj)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hR0
  rw [← treeS_gr]
  unfold treeS
  have a1 := key (fun j => gr f (corner y + j • ev (5 * n) 2, 2)) (t 2) (h5 2) fun j hj => by
    have := EnG.pn_off y (a := 0) (b := 0) (c := j) (by norm_num) (by norm_num) (by omega)
    simp only [EnG.pn, zero_smul, add_zero] at this
    simp only [this]; exact hR _ _
  have a2 := key (fun j => gr f (corner y + (t 2 : ℕ) • ev (5 * n) 2 + j • ev (5 * n) 1, 1)) (t 1) (h5 1) fun j hj => by
    have := EnG.pn_off y (a := 0) (b := j) (c := (t 2 : ℕ)) (by norm_num) (by omega) (by omega)
    simp only [EnG.pn, zero_smul, add_zero] at this
    simp only [this]; exact hR _ _
  have a3 := key (fun j => gr f (corner y + (t 2 : ℕ) • ev (5 * n) 2 + (t 1 : ℕ) • ev (5 * n) 1 + j • ev (5 * n) 0, 0)) (t 0) (h5 0) fun j hj => by
    have := EnG.pn_off y (a := j) (b := (t 1 : ℕ)) (c := (t 2 : ℕ)) (by omega) (by omega) (by omega)
    simp only [EnG.pn] at this
    simp only [this]; exact hR _ _
  refine (norm_add₃_le).trans ?_
  linarith

/-- the Poincaré inequality on the blocks of side 5. -/
theorem poinc (f : Si (5 * n) → ℂ) : ∑ x, ‖f x‖ ^ 2 ≤ 125 * ∑ y, ‖mn f y‖ ^ 2 + 72000 * ∑ b, ‖gr f b‖ ^ 2 := by
  have h0 : ∑ b, ‖gr f b‖ ^ 2 = ∑ y : Si n, ∑ t : Offs, ∑ μ : Fin 3, ‖gr f (pt y t, μ)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, EnG.sum_blocks]
  rw [EnG.sum_blocks, h0, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  set G : ℝ := ∑ t : Offs, ∑ μ : Fin 3, ‖gr f (pt y t, μ)‖ ^ 2 with hG
  have hG0 : 0 ≤ G := sum_nonneg fun t _ => sum_nonneg fun μ _ => by positivity
  have hR : ∀ t μ, ‖gr f (pt y t, μ)‖ ≤ Real.sqrt G := by
    intro t μ
    refine Real.le_sqrt_of_sq_le ?_
    refine (single_le_sum (f := fun μ : Fin 3 => ‖gr f (pt y t, μ)‖ ^ 2) (fun μ _ => by positivity) (mem_univ μ)).trans ?_
    exact single_le_sum (f := fun t : Offs => ∑ μ : Fin 3, ‖gr f (pt y t, μ)‖ ^ 2) (fun t _ => sum_nonneg fun μ _ => by positivity) (mem_univ t)
  have h1 := path_le f y _ hR
  have h2 : ∑ t : Offs, f (pt y t) = ((125 : ℝ) : ℂ) * mn f y := by simp only [mn]; push_cast; ring
  rw [variance (fun t : Offs => f (pt y t)) (mn f y) 125 (by exact_mod_cast card_offs) h2]
  have h3 : ∀ t : Offs, ‖f (pt y t) - mn f y‖ ≤ 24 * Real.sqrt G := by
    intro t
    have e1 : f (pt y t) - mn f y = (1 / 125 : ℂ) * ∑ s : Offs, (f (pt y t) - f (pt y s)) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_offs, mn]; ring
    rw [e1, norm_mul]
    have e2 : ‖∑ s : Offs, (f (pt y t) - f (pt y s))‖ ≤ 125 * (24 * Real.sqrt G) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 24 * Real.sqrt G) fun s _ => ?_).trans ?_)
      · have := norm_sub_le (f (pt y t) - f (corner y)) (f (pt y s) - f (corner y))
        rw [sub_sub_sub_cancel_right] at this
        linarith [h1 t, h1 s]
      · rw [sum_const, card_univ, nsmul_eq_mul]
        have : (Fintype.card Offs : ℝ) = 125 := by exact_mod_cast card_offs
        rw [this]
    have e3 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
    rw [e3]; linarith
  have h4 : ∑ t : Offs, ‖f (pt y t) - mn f y‖ ^ 2 ≤ 125 * (576 * G) := by
    refine (sum_le_sum (g := fun _ => 576 * G) fun t _ => ?_).trans ?_
    · have := pow_le_pow_left₀ (norm_nonneg _) (h3 t) 2
      rw [mul_pow, Real.sq_sqrt hG0] at this; linarith
    · rw [sum_const, card_univ, nsmul_eq_mul]
      have : (Fintype.card Offs : ℝ) = 125 := by exact_mod_cast card_offs
      rw [this]
  linarith

/-- the differences of the block means. -/
theorem gr_mn (f : Si (5 * n) → ℂ) : ∑ c, ‖gr (mn f) c‖ ^ 2 ≤ 1 / 5 * ∑ b, ‖gr f b‖ ^ 2 := by
  have h1 : ∀ c, ‖gr (mn f) c‖ ^ 2 ≤ 1 / 25 * ∑ t : Offs, ∑ s ∈ range 5, ‖gr f (pt c.1 t + s • ev (5 * n) c.2, c.2)‖ ^ 2 := by
    intro c
    have e1 : gr (mn f) c = (1 / 125 : ℂ) * ∑ p ∈ (univ : Finset Offs) ×ˢ range 5, gr f (pt c.1 p.1 + p.2 • ev (5 * n) c.2, c.2) := by
      have := congrFun (qbar_gr f) c
      simp only [qbar] at this
      rw [sum_product]
      linear_combination (-5) * this
    have e2 := cs_norm ((univ : Finset Offs) ×ˢ range 5) fun p => gr f (pt c.1 p.1 + p.2 • ev (5 * n) c.2, c.2)
    have e3 : (((univ : Finset Offs) ×ˢ range 5).card : ℝ) = 625 := by
      simp only [Finset.card_product, card_univ, Fintype.card_fun, Fintype.card_fin, card_range]; norm_num
    rw [e3] at e2
    have e4 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
    rw [e1, norm_mul, e4, mul_pow]
    rw [sum_product] at e2 ⊢
    rw [sum_product] at e2
    linarith
  refine (sum_le_sum fun c _ => h1 c).trans ?_
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun μ _ => ?_
  simp only
  rw [← mul_sum, ← EnG.sum_blocks fun x : Si (5 * n) => ∑ s ∈ range 5, ‖gr f (x + s • ev (5 * n) μ, μ)‖ ^ 2, sum_comm]
  have h2 : ∀ s : ℕ, ∑ x : Si (5 * n), ‖gr f (x + s • ev (5 * n) μ, μ)‖ ^ 2 = ∑ x : Si (5 * n), ‖gr f (x, μ)‖ ^ 2 := by
    intro s
    exact Equiv.sum_comp (Equiv.addRight (s • ev (5 * n) μ)) fun x => ‖gr f (x, μ)‖ ^ 2
  rw [sum_congr rfl fun s _ => h2 s, sum_const, card_range, nsmul_eq_mul]
  apply le_of_eq; push_cast; ring

theorem gr_le (f : Si n → ℂ) : ∑ b, ‖gr f b‖ ^ 2 ≤ 12 * ∑ x, ‖f x‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right]
  have h : ∀ μ : Fin 3, ∑ x, ‖gr f (x, μ)‖ ^ 2 ≤ 4 * ∑ x, ‖f x‖ ^ 2 := by
    intro μ
    have h1 : ∑ x, ‖f (x + ev n μ)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := Equiv.sum_comp (Equiv.addRight (ev n μ)) fun x => ‖f x‖ ^ 2
    have h2 : ∑ x, ‖gr f (x, μ)‖ ^ 2 ≤ ∑ x, (2 * ‖f (x + ev n μ)‖ ^ 2 + 2 * ‖f x‖ ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f (x + ev n μ)) (f x)) 2
      simp only [gr]
      nlinarith [sq_nonneg (‖f (x + ev n μ)‖ - ‖f x‖)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1] at h2
    linarith
  refine (sum_le_sum fun μ _ => h μ).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; push_cast; ring

end onestep

section levels

variable {M N : ℕ} [NeZero M]

theorem gr_Mn (w : Sc M N) : ∀ h, h ≤ N → ∑ b, ‖gr (Mn N h w) b‖ ^ 2 ≤ (1 / 5 : ℝ) ^ (N - h) * ∑ b, ‖gr w b‖ ^ 2 := by
  refine down ?_ fun h hh ih => ?_
  · rw [Mn_self]; simp
  · rw [Mn_lt hh, show N - h = N - (h + 1) + 1 by omega, pow_succ']
    refine (gr_mn (n := side M h) (Mn N (h + 1) w)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

/-- **the Poincaré inequality on the blocks of side `5^κ`**, uniform in `κ`. -/
theorem poincM (w : Sc M N) : ∀ h, h ≤ N → ∑ x, ‖w x‖ ^ 2 ≤ 125 ^ (N - h) * ∑ y, ‖Mn N h w y‖ ^ 2 + 72000 * 25 ^ (N - h) * ∑ b, ‖gr w b‖ ^ 2 := by
  refine down ?_ fun h hh ih => ?_
  · rw [Mn_self]
    have : 0 ≤ ∑ b, ‖gr w b‖ ^ 2 := sum_nonneg fun b _ => by positivity
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one]; linarith
  · have h1 := poinc (n := side M h) (Mn N (h + 1) w)
    have h2 := gr_Mn w (h + 1) hh
    set D := ∑ b, ‖gr w b‖ ^ 2
    have hD : 0 ≤ D := sum_nonneg fun b _ => by positivity
    have e1 : N - h = N - (h + 1) + 1 := by omega
    rw [Mn_lt hh, e1]
    set k := N - (h + 1)
    have h3 : (125 : ℝ) ^ k * (1 / 5) ^ k = 25 ^ k := by rw [← mul_pow]; norm_num
    have h4 : (0 : ℝ) < 125 ^ k := by positivity
    have h5 : (0 : ℝ) < 25 ^ k := by positivity
    have h6 : ∑ x, ‖Mn N (h + 1) w x‖ ^ 2 ≤ 125 * ∑ y, ‖mn (n := side M h) (Mn N (h + 1) w) y‖ ^ 2 + 72000 * ((1 / 5) ^ k * D) :=
      h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    refine ih.trans ((add_le_add (mul_le_mul_of_nonneg_left h6 h4.le) le_rfl).trans ?_)
    have h7 : (125 : ℝ) ^ k * (125 * ∑ y, ‖mn (n := side M h) (Mn N (h + 1) w) y‖ ^ 2 + 72000 * ((1 / 5) ^ k * D)) =
        125 ^ (k + 1) * ∑ y, ‖mn (n := side M h) (Mn N (h + 1) w) y‖ ^ 2 + 72000 * 25 ^ k * D := by
      rw [← h3]; ring
    rw [h7, pow_succ (25 : ℝ)]
    nlinarith [mul_nonneg h5.le hD]

theorem pin_ge (κ : ℕ) : 1.92 ≤ pin (κ + 1) ∧ pin (κ + 1) ≤ 2 := by
  have h1 : (0 : ℝ) < (1 / 25) ^ (κ + 1) := by positivity
  have h2 : (1 / 25 : ℝ) ^ (κ + 1) ≤ 1 / 25 := by
    rw [pow_succ]
    have : (1 / 25 : ℝ) ^ κ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  unfold pin
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **the floor of the scalar part**, for every fine field `w` and all data `ζ` of the height `h+1`. -/
theorem floorS {h : ℕ} (hh : h < N) (x₀ : ℝ) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - (h + 1)) ≤ 1 / 20000) (w : Sc M N) (ζ : Sc M (h + 1)) (htop : h + 1 = N → ζ = Mn N (h + 1) w) :
    1 / 10 ^ 9 * 5 ^ (N - (h + 1)) * ∑ x, ‖ζ x‖ ^ 2 ≤ 1 / 2 * ∑ b, ‖gr w b‖ ^ 2 - x₀ ^ 2 / 4 * ∑ x, ‖w x‖ ^ 2 +
      pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) * ∑ y, ‖ζ y - Mn N (h + 1) w y‖ ^ 2 + 5 ^ (N - h) * ∑ q, ‖mn (n := side M h) ζ q‖ ^ 2 := by
  have h1 := poincM w (h + 1) hh
  have h2 := gr_Mn w (h + 1) hh
  have h3 := poinc (n := side M h) ζ
  set D := ∑ b, ‖gr w b‖ ^ 2
  set W := ∑ x, ‖w x‖ ^ 2
  set E2 := ∑ y, ‖ζ y - Mn N (h + 1) w y‖ ^ 2
  set E3 := ∑ q, ‖mn (n := side M h) ζ q‖ ^ 2
  set Z := ∑ x, ‖ζ x‖ ^ 2
  set V := ∑ y, ‖Mn N (h + 1) w y‖ ^ 2
  set DV := ∑ b, ‖gr (Mn N (h + 1) w) b‖ ^ 2
  have hE2 : 0 ≤ E2 := sum_nonneg fun b _ => by positivity
  have hE3 : 0 ≤ E3 := sum_nonneg fun b _ => by positivity
  have hD : 0 ≤ D := sum_nonneg fun b _ => by positivity
  have hZ : 0 ≤ Z := sum_nonneg fun b _ => by positivity
  have hV : 0 ≤ V := sum_nonneg fun b _ => by positivity
  have h4 : ∑ b, ‖gr ζ b‖ ^ 2 ≤ 2 * DV + 24 * E2 := by
    have a1 := gr_le (fun y => ζ y - Mn N (h + 1) w y)
    have a2 : ∑ b, ‖gr ζ b‖ ^ 2 ≤ ∑ b, (2 * ‖gr (Mn N (h + 1) w) b‖ ^ 2 + 2 * ‖gr (fun y => ζ y - Mn N (h + 1) w y) b‖ ^ 2) := by
      refine sum_le_sum fun b _ => ?_
      have a3 : gr ζ b = gr (Mn N (h + 1) w) b + gr (fun y => ζ y - Mn N (h + 1) w y) b := by simp only [gr]; ring
      have a4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (gr (Mn N (h + 1) w) b) (gr (fun y => ζ y - Mn N (h + 1) w y) b)) 2
      rw [← a3] at a4
      nlinarith [sq_nonneg (‖gr (Mn N (h + 1) w) b‖ - ‖gr (fun y => ζ y - Mn N (h + 1) w y) b‖)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at a2
    linarith
  have h5 : V ≤ 2 * Z + 2 * E2 := by
    have a2 : V ≤ ∑ y, (2 * ‖ζ y‖ ^ 2 + 2 * ‖ζ y - Mn N (h + 1) w y‖ ^ 2) := by
      refine sum_le_sum fun y _ => ?_
      have a4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (ζ y) (ζ y - Mn N (h + 1) w y)) 2
      rw [sub_sub_cancel] at a4
      nlinarith [sq_nonneg (‖ζ y‖ - ‖ζ y - Mn N (h + 1) w y‖)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at a2
    exact a2
  have h6 : 1.92 / 2 * E2 ≤ pin (N - (h + 1)) / 2 * E2 := by
    by_cases e : h + 1 = N
    · have : E2 = 0 := by
        refine sum_eq_zero fun y _ => ?_
        rw [htop e]; simp
      rw [this]; simp
    · obtain ⟨κ, hκ⟩ : ∃ κ, N - (h + 1) = κ + 1 := ⟨N - (h + 1) - 1, by omega⟩
      rw [hκ]
      exact mul_le_mul_of_nonneg_right (by linarith [(pin_ge κ).1]) hE2
  have e1 : N - h = N - (h + 1) + 1 := by omega
  rw [e1]
  set k := N - (h + 1)
  have p5 : (0 : ℝ) < 5 ^ k := by positivity
  set E1 := (1 / 5 : ℝ) ^ k * D with hE1
  have hE1' : 0 ≤ E1 := by positivity
  have hD' : D = 5 ^ k * E1 := by
    rw [hE1, ← mul_assoc, ← mul_pow]; norm_num
  have hc : x₀ ^ 2 * W ≤ 5 ^ k * (1 / 4 / 10 ^ 8 * (V + 72000 * E1)) := by
    have a1 : (x₀ * 5 ^ k) ^ 2 ≤ (1 / 20000) ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    have a2 : x₀ ^ 2 * W ≤ x₀ ^ 2 * (125 ^ k * V + 72000 * 25 ^ k * D) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have a3 : x₀ ^ 2 * (125 ^ k * V + 72000 * 25 ^ k * D) = 5 ^ k * ((x₀ * 5 ^ k) ^ 2 * (V + 72000 * E1)) := by
      rw [hD', show (125 : ℝ) = 5 * 5 * 5 by norm_num, show (25 : ℝ) = 5 * 5 by norm_num]
      simp only [mul_pow]; ring
    rw [a3] at a2
    refine a2.trans (mul_le_mul_of_nonneg_left ?_ p5.le)
    refine (mul_le_mul_of_nonneg_right a1 (by positivity)).trans ?_
    apply le_of_eq; norm_num
  have h7 : 1 / 10 ^ 9 * Z ≤ 1 / 2 * E1 - 1 / 4 * (1 / 4 / 10 ^ 8 * (V + 72000 * E1)) + pin k / 2 * E2 + 5 * E3 := by
    have h3' : Z ≤ 125 * E3 + 72000 * ∑ b, ‖gr ζ b‖ ^ 2 := h3
    have : Z ≤ 125 * E3 + 72000 * (2 * E1 + 24 * E2) := h3'.trans (by linarith)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 p5.le
  have h9 : (5 : ℝ) ^ (k + 1) = 5 ^ k * 5 := pow_succ _ _
  rw [h9, hD']
  nlinarith [h8, hc]

end levels

end

end VaP

end PaperLean

/-! # Part 2 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP

/-! ## the trivial system -/

theorem nb_pt {Q : Type} (q : Q) (F : (SysPt Q).Om → ℂ) (B : ℝ) (h : ∀ ω, ‖F ω‖ ≤ B) : (SysPt Q).NB q F B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h fun i => i.elim)
  have h1 := Sys.NB.of_reads (s := SysPt Q) q ∅ hB (fun ω ω' _ => congrArg F (funext fun i => i.elim)) h
  have h2 : (SysPt Q).wt q ∅ = 1 := rfl
  rwa [h2, one_mul] at h1

variable {M N : ℕ} [NeZero M]

theorem sysH_pt (h : ℕ) {g : ℝ} (hg : 0 ≤ g) : SysH N h g (SysPt (Si (side M N))) := by
  intro q q' T
  show (1 : ℝ) ≤ 1 * Real.exp _ * 1
  rw [one_mul, mul_one]
  exact Real.one_le_exp (by positivity)

theorem fbd_mono {h h' : ℕ} (hh : h ≤ h') {s : Sys (Si (side M N))} {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (H : FBd N h s F c) : FBd N h' s F c := by
  have e : N - h' ≤ N - h := by omega
  have h1 : c * (1 / 5 : ℝ) ^ (N - h) ≤ c * (1 / 5 : ℝ) ^ (N - h') := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) e) hc
  have h2 : c * (1 / 25 : ℝ) ^ (N - h) ≤ c * (1 / 25 : ℝ) ^ (N - h') := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) e) hc
  exact ⟨fun x => (H.ψ_le x).mono h1, fun x => (H.ψ'_le x).mono h1, fun b => (H.dψ_le b).mono h2, fun b => (H.dψ'_le b).mono h2, fun b => (H.α_le b).mono h1, fun b ν => (H.dα_le b ν).mono h2⟩

theorem fbd_mono_c {h : ℕ} {s : Sys (Si (side M N))} {F : s.Om → FF M N} {c c' : ℝ} (hc : c ≤ c') (H : FBd N h s F c) : FBd N h s F c' := by
  have h1 : c * (1 / 5 : ℝ) ^ (N - h) ≤ c' * (1 / 5 : ℝ) ^ (N - h) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : c * (1 / 25 : ℝ) ^ (N - h) ≤ c' * (1 / 25 : ℝ) ^ (N - h) := mul_le_mul_of_nonneg_right hc (by positivity)
  exact ⟨fun x => (H.ψ_le x).mono h1, fun x => (H.ψ'_le x).mono h1, fun b => (H.dψ_le b).mono h2, fun b => (H.dψ'_le b).mono h2, fun b => (H.α_le b).mono h1, fun b ν => (H.dα_le b ν).mono h2⟩

theorem fbd_at {h : ℕ} {s : Sys (Si (side M N))} {F : s.Om → FF M N} {c : ℝ} (H : FBd N h s F c) (ω : s.Om) : FBd N h (SysPt _) (fun _ => F ω) c :=
  ⟨fun x => nb_pt _ _ _ fun _ => (H.ψ_le x).norm_le ω, fun x => nb_pt _ _ _ fun _ => (H.ψ'_le x).norm_le ω, fun b => nb_pt _ _ _ fun _ => (H.dψ_le b).norm_le ω,
    fun b => nb_pt _ _ _ fun _ => (H.dψ'_le b).norm_le ω, fun b => nb_pt _ _ _ fun _ => (H.α_le b).norm_le ω, fun b ν => nb_pt _ _ _ fun _ => (H.dα_le b ν).norm_le ω⟩

/-! ## the zero configuration -/

theorem mea_zero (h : ℕ) (α : Bf M N) (y : Si (side M h)) : mea N h α 0 y = 0 := by simp [mea]

theorem crit_zero [LamR] {δ Mc : ℝ} (K : GKer M N δ Mc) {h : ℕ} (hh : h ≤ N) (x₀ : ℝ) : Crit K h x₀ (⟨0, 0, 0⟩ : FF M N) 0 0 0 where
  avg := by simp only [← QbL_apply hh, map_zero]
  top _ x := ⟨rfl, rfl⟩
  sca _ x := by
    constructor
    · simp [eqS, lapA, mea_zero]
    · simp [eqS, lapA, mea_zero]
  lnd b := by
    have h1 : curJ h (⟨0, 0, 0⟩ : FF M N) 0 0 = 0 := by funext e; simp [curJ]
    rw [h1]
    simp [GKer.HH, GKer.DD]

theorem fbd_zero (h : ℕ) {c : ℝ} (hc : 0 ≤ c) : FBd N h (SysPt _) (fun _ => (⟨0, 0, 0⟩ : FF M N)) c := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x ν => ?_⟩ <;> refine nb_pt _ _ _ fun _ => ?_ <;> simp [dif] <;> positivity

/-! ## the solution is unique -/

theorem solv_eq [LamR] {δ Mc g : ℝ} {k : MinC} (h1 : MinF1 δ Mc g k) {h : ℕ} (hd : 2 * k.M₁ ∣ M) (hh : h ≤ N) (K : GKer M N δ Mc) {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - h) ≤ k.c₂)
    {F : FF M N} {ζ ζ' : Sc M h} {a : Bf M h} (hc : Crit K h x₀ F ζ ζ' a) (hb : FBd N h (SysPt _) (fun _ => F) k.c₀) : solv K h x₀ k.c₀ ζ ζ' a = F := by
  have hex : ∃ F : FF M N, Crit K h x₀ F ζ ζ' a ∧ FBd N h (SysPt _) (fun _ => F) k.c₀ := ⟨F, hc, hb⟩
  unfold solv
  rw [dite_eq_left hex]
  have h2 := Classical.choose_spec hex
  exact (h1 M N h hd hh K x₀ hx0 hx).2 _ _ ζ ζ' a h2.1 hc h2.2 hb

/-! ## the displacements of the data -/

section labels

variable {n : ℕ} [NeZero n]

theorem extB_add (y y' : frB n → ℂ) (b : Bo (5 * n)) : extB (y + y') b = extB y b + extB y' b := by
  have h1 : EnG.ext0 (y + y') = fun b => EnG.ext0 y b + EnG.ext0 y' b := by
    funext b; unfold EnG.ext0; split
    · rfl
    · exact (add_zero 0).symm
  have h2 : ∀ c, qbar (EnG.ext0 (y + y')) c = qbar (EnG.ext0 y) c + qbar (EnG.ext0 y') c := by
    intro c; rw [h1]; exact congrFun ((qbarL n).map_add (EnG.ext0 y) (EnG.ext0 y')) c
  rw [EnG.extB_eq, EnG.extB_eq, EnG.extB_eq]
  unfold EnG.faceF
  rw [h2, h1]
  split <;> ring

theorem extB_smul (r : ℂ) (y : frB n → ℂ) (b : Bo (5 * n)) : extB (fun c => r * y c) b = r * extB y b := by
  have h1 : EnG.ext0 (fun c => r * y c) = fun b => r * EnG.ext0 y b := by
    funext b; unfold EnG.ext0; split
    · rfl
    · exact (mul_zero r).symm
  have h2 : ∀ c, qbar (EnG.ext0 (fun c => r * y c)) c = r * qbar (EnG.ext0 y) c := by
    intro c; rw [h1]; exact congrFun ((qbarL n).map_smul r (EnG.ext0 y)) c
  rw [EnG.extB_eq, EnG.extB_eq]
  unfold EnG.faceF
  rw [h2, h1]
  split <;> ring

def dZ (ε : ℝ) (x : Si (5 * n)) : (Lb n → ℂ) →ₗ[ℂ] ℂ where
  toFun y := dsZ ε y x
  map_add' y y' := by simp only [dsZ, Pi.add_apply]; ring
  map_smul' r y := by simp only [dsZ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def dZ' (ε : ℝ) (x : Si (5 * n)) : (Lb n → ℂ) →ₗ[ℂ] ℂ where
  toFun y := dsZ' ε y x
  map_add' y y' := by simp only [dsZ', Pi.add_apply]; ring
  map_smul' r y := by simp only [dsZ', Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def dB (ε : ℝ) (b : Bo (5 * n)) : (Lb n → ℂ) →ₗ[ℂ] ℂ where
  toFun y := dsB ε y b
  map_add' y y' := by
    simp only [dsB]
    rw [show (fun b : frB n => (y + y') (Sum.inr b)) = (fun b => y (Sum.inr b)) + fun b => y' (Sum.inr b) from rfl, extB_add]; ring
  map_smul' r y := by
    simp only [dsB, RingHom.id_apply, smul_eq_mul]
    rw [show (fun b : frB n => (r • y) (Sum.inr b)) = (fun b => r * y (Sum.inr b)) from rfl, extB_smul]; ring

theorem dZ_apply (ε : ℝ) (x : Si (5 * n)) (y : Lb n → ℂ) : dZ ε x y = dsZ ε y x := rfl
theorem dZ'_apply (ε : ℝ) (x : Si (5 * n)) (y : Lb n → ℂ) : dZ' ε x y = dsZ' ε y x := rfl
theorem dB_apply (ε : ℝ) (b : Bo (5 * n)) (y : Lb n → ℂ) : dB ε b y = dsB ε y b := rfl

theorem dsZ_le {ε : ℝ} (hε : 0 ≤ ε) (y : Lb n → ℂ) (x : Si (5 * n)) : ‖dsZ ε y x‖ ≤ 6 * ε * ‖y‖ := by
  unfold dsZ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  have h1 := norm_add_le (y (Sum.inl (x, 0))) (Complex.I * y (Sum.inl (x, 1)))
  rw [norm_mul, Complex.norm_I, one_mul] at h1
  have h2 := norm_le_pi_norm y (Sum.inl (x, 0))
  have h3 := norm_le_pi_norm y (Sum.inl (x, 1))
  have h4 := norm_nonneg y
  calc _ ≤ ε * (2 * ‖y‖) := mul_le_mul_of_nonneg_left (by linarith) hε
    _ ≤ _ := by nlinarith [mul_nonneg hε h4]
theorem dsZ'_le {ε : ℝ} (hε : 0 ≤ ε) (y : Lb n → ℂ) (x : Si (5 * n)) : ‖dsZ' ε y x‖ ≤ 6 * ε * ‖y‖ := by
  unfold dsZ'
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  have h1 := norm_sub_le (y (Sum.inl (x, 0))) (Complex.I * y (Sum.inl (x, 1)))
  rw [norm_mul, Complex.norm_I, one_mul] at h1
  have h2 := norm_le_pi_norm y (Sum.inl (x, 0))
  have h3 := norm_le_pi_norm y (Sum.inl (x, 1))
  have h4 := norm_nonneg y
  calc _ ≤ ε * (2 * ‖y‖) := mul_le_mul_of_nonneg_left (by linarith) hε
    _ ≤ _ := by nlinarith [mul_nonneg hε h4]
theorem dsB_le {ε : ℝ} (hε : 0 ≤ ε) (y : Lb n → ℂ) (b : Bo (5 * n)) : ‖dsB ε y b‖ ≤ 6 * ε * ‖y‖ := by
  unfold dsB
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  have h1 := (flucCoord n).2.2.1 (fun b => y (Sum.inr b)) ‖y‖ (fun b => norm_le_pi_norm y (Sum.inr b)) b
  calc _ ≤ ε * (6 * ‖y‖) := mul_le_mul_of_nonneg_left h1 hε
    _ = _ := by ring

theorem lin_diff {ι : Type} [Fintype ι] (L : (ι → ℂ) →ₗ[ℂ] ℂ) : Differentiable ℂ fun y => L y :=
  (LinearMap.toContinuousLinearMap L).differentiable

end labels

/-! ## the family of the displaced configurations -/

theorem ep_pos (p : Par M N) (h : ℕ) (he : 0 < p.e₀) : 0 < p.ep h := by unfold Par.ep; positivity

theorem dsp_zero [LamR] {g : ℝ} {k : MinC} (p : Par M N) (hc₀ : p.c₀ = k.c₀) (f1 : MinF1 p.δ p.Mc g k) {h : ℕ} (hd : 2 * k.M₁ ∣ M) (hh : h < N) (hx0 : 0 ≤ p.x₀) (hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂)
    {F : FF M N} (hF : p.CritF (h + 1) F) (hb : FBd N (h + 1) (SysPt _) (fun _ => F) k.c₀) : p.dsp h F 0 = F := by
  unfold Par.dsp
  rw [hc₀]
  refine solv_eq f1 hd hh p.K hx0 hx ?_ hb
  have e1 : (fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) 0 x) = F.dat (h + 1) p.x₀ := by funext x; simp [dsZ]
  have e2 : (fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) 0 x) = F.dat' (h + 1) p.x₀ := by funext x; simp [dsZ']
  have e3 : (fun b => Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) 0 b) = Qb N (h + 1) F.α := by
    funext b
    have : dsB (n := side M h) (p.ep h) 0 b = 0 := (dB (n := side M h) (p.ep h) b).map_zero
    rw [this, add_zero]
  rw [e1, e2, e3]; exact hF

/-- the displaced configurations exist for small labels, with bounds `c₀/2`, and depend holomorphically on the labels. -/
theorem fam [LamR] {g : ℝ} {k : MinC} (hg : 0 ≤ g) (p : Par M N) (hc₀ : p.c₀ = k.c₀) (f1 : MinF1 p.δ p.Mc g k) (f3 : MinF3 p.δ p.Mc g k) (ho : MinHol p.δ p.Mc k) {h : ℕ} (hd : 2 * k.M₁ ∣ M) (hh : h < N)
    (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀) (hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂) {F : FF M N} (hF : p.CritF (h + 1) F) (hb : FBd N (h + 1) (SysPt _) (fun _ => F) (k.c₀ / 5)) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ y : Lb (side M h) → ℂ, ‖y‖ < ρ →
      Crit p.K (h + 1) p.x₀ (p.dsp h F y) (fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) y x) (fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) y x)
        (fun b => Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) y b) ∧ FBd N (h + 1) (SysPt _) (fun _ => p.dsp h F y) (k.c₀ / 2)) ∧
      ∃ (Lψ Lψ' : Si (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (Lα : Bo (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)), ∀ y : Lb (side M h) → ℂ,
        (∀ x, HasDerivAt (fun r : ℂ => (p.dsp h F fun u => r * y u).ψ x) (Lψ x y) 0) ∧ (∀ x, HasDerivAt (fun r : ℂ => (p.dsp h F fun u => r * y u).ψ' x) (Lψ' x y) 0) ∧
        ∀ b, HasDerivAt (fun r : ℂ => (p.dsp h F fun u => r * y u).α b) (Lα b y) 0 := by
  have hε := ep_pos p h he
  set ε := p.ep h with hεd
  have p5 : (0 : ℝ) < 5 ^ (N - (h + 1)) := by positivity
  set A : ℝ := 6 * ε * 5 ^ (N - (h + 1)) with hA
  have hA0 : 0 < A := by positivity
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have key : ∀ y : Lb (side M h) → ℂ, ‖y‖ < k.c₁ / A →
      Crit p.K (h + 1) p.x₀ (p.dsp h F y) (fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) y x) (fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) y x)
        (fun b => Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) y b) ∧ FBd N (h + 1) (SysPt _) (fun _ => p.dsp h F y) (k.c₀ / 2) := by
    intro y hy
    have hσ : A * ‖y‖ ≤ k.c₁ := by rw [lt_div_iff₀ hA0] at hy; linarith
    have hσ0 : 0 ≤ A * ‖y‖ := by positivity
    have e5 : A * ‖y‖ * (1 / 5 : ℝ) ^ (N - (h + 1)) = 6 * ε * ‖y‖ := by
      have : (5 : ℝ) ^ (N - (h + 1)) * (1 / 5) ^ (N - (h + 1)) = 1 := by rw [← mul_pow]; norm_num
      rw [hA]; linear_combination (6 * ε * ‖y‖) * this
    obtain ⟨_, h4⟩ := f3 M N (h + 1) hd hh p.K p.x₀ hx0 hx (SysPt _) (sysH_pt _ hg) (fun _ => F) (fun _ => F.dat (h + 1) p.x₀) (fun _ => F.dat' (h + 1) p.x₀) (fun _ => Qb N (h + 1) F.α)
      (fun _ => hF) hb
    obtain ⟨F', c1, _, c3, _⟩ := h4 (fun _ => fun x => dsZ (n := side M h) ε y x) (fun _ => fun x => dsZ' (n := side M h) ε y x) (fun _ => fun b => dsB (n := side M h) ε y b) (A * ‖y‖) hσ0 hσ
      ⟨fun x => nb_pt _ _ _ fun _ => by rw [e5]; exact dsZ_le hε.le y _, fun x => nb_pt _ _ _ fun _ => by rw [e5]; exact dsZ'_le hε.le y _,
        fun x μ => nb_pt _ _ _ fun _ => by rw [e5]; exact dsB_le hε.le y _⟩
    have c5 : k.c₀ / 5 + k.Cm * (A * ‖y‖) ≤ k.c₀ / 2 := by
      have := mul_le_mul_of_nonneg_left hσ (by linarith [k.Cm_le] : 0 ≤ k.Cm)
      linarith [k.small.2, k.c₀_pos]
    have c6 := fbd_mono_c c5 (fbd_at c3 ω₀)
    have c7 : p.dsp h F y = F' ω₀ := by
      unfold Par.dsp
      rw [hc₀]
      exact solv_eq f1 hd hh p.K hx0 hx (c1 ω₀) (fbd_mono_c (by linarith [k.c₀_pos]) c6)
    rw [c7]
    exact ⟨c1 ω₀, c6⟩
  have hρ : 0 < k.c₁ / A := div_pos k.c₁_pos hA0
  refine ⟨k.c₁ / A, hρ, key, ?_⟩
  -- holomorphy
  let m := Fintype.card (Lb (side M h))
  let e : Lb (side M h) ≃ Fin m := Fintype.equivFin _
  let cL : (Fin m → ℂ) → (Lb (side M h) → ℂ) := fun z u => z (e u)
  have hn : ∀ z, ‖cL z‖ ≤ ‖z‖ := fun z => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => norm_le_pi_norm z (e u)
  have hdc : Differentiable ℂ cL := differentiable_pi.2 fun u => differentiable_apply (e u)
  have h3 := ho M N (h + 1) hd hh p.K p.x₀ hx0 hx m (Metric.ball 0 (k.c₁ / A)) (fun z => p.dsp h F (cL z)) (fun z x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) (cL z) x)
    (fun z x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) (cL z) x) (fun z b => Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) (cL z) b) Metric.isOpen_ball
    (fun z hz => key _ ((hn z).trans_lt (mem_ball_zero_iff.1 hz)))
    (fun x => ⟨((lin_diff (dZ (n := side M h) (p.ep h) x)).comp hdc).const_add (F.dat (h + 1) p.x₀ x) |>.differentiableOn,
      ((lin_diff (dZ' (n := side M h) (p.ep h) x)).comp hdc).const_add (F.dat' (h + 1) p.x₀ x) |>.differentiableOn⟩)
    (fun b => ((lin_diff (dB (n := side M h) (p.ep h) b)).comp hdc).const_add (Qb N (h + 1) F.α b) |>.differentiableOn)
  have mk : ∀ f : FF M N → ℂ, DifferentiableOn ℂ (fun z => f (p.dsp h F (cL z))) (Metric.ball 0 (k.c₁ / A)) →
      ∃ L : (Lb (side M h) → ℂ) →ₗ[ℂ] ℂ, ∀ y : Lb (side M h) → ℂ, HasDerivAt (fun r : ℂ => f (p.dsp h F fun u => r * y u)) (L y) 0 := by
    intro f hf
    have h4 := (hf.differentiableAt (Metric.ball_mem_nhds 0 hρ)).hasFDerivAt
    set D := fderiv ℂ (fun z => f (p.dsp h F (cL z))) 0
    let eL : (Lb (side M h) → ℂ) →ₗ[ℂ] (Fin m → ℂ) := { toFun := fun y i => y (e.symm i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine ⟨D.toLinearMap ∘ₗ eL, fun y => ?_⟩
    have h5 : HasDerivAt (fun r : ℂ => fun i => r * y (e.symm i)) (fun i => y (e.symm i)) 0 := by
      refine hasDerivAt_pi.2 fun i => ?_
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (y (e.symm i))
    have h6 : (fun i => (0 : ℂ) * y (e.symm i)) = (0 : Fin m → ℂ) := by funext i; simp
    have h7 := HasFDerivAt.comp_hasDerivAt (0 : ℂ) (by rw [h6]; exact h4) h5
    refine h7.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    show f _ = f _
    congr 2
    funext u
    simp [cL]
  choose Lψ h5 using fun x => mk (fun F => F.ψ x) (h3.1 x).1
  choose Lψ' h6 using fun x => mk (fun F => F.ψ' x) (h3.1 x).2
  choose Lα h7 using fun b => mk (fun F => F.α b) (h3.2 b)
  exact ⟨Lψ, Lψ', Lα, fun y => ⟨fun x => h5 x y, fun x => h6 x y, fun b => h7 b y⟩⟩

/-- the exponent of the step in closed form, for small labels. -/
theorem actS_eq [LamR] (p : Par M N) {h : ℕ} (hh : h < N) (F : FF M N) (y : Lb (side M h) → ℂ)
    (hc : Crit p.K (h + 1) p.x₀ (p.dsp h F y) (fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) y x) (fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) y x)
        (fun b => Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) y b)) :
    p.actS h (fun _ _ => 0) F y = ((p.e₀ ^ 2)⁻¹ : ℝ) * (∑ x, enD p.x₀ (p.dsp h F y) x + (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) *
      ∑ x, (F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) y x - mea N (h + 1) (p.dsp h F y).α (p.dsp h F y).ψ x) *
        (F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) y x - mea N (h + 1) (-(p.dsp h F y).α) (p.dsp h F y).ψ' x) +
      ∑ q, kerE N h F.α (fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) y x) (fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) y x) (F.dat h p.x₀) (F.dat' h p.x₀) q) := by
  unfold Par.actS
  obtain ⟨d1, d2, _⟩ := datEq p.δ p.Mc M N (h + 1) hh p.K p.x₀ _ _ _ _ hc
  rw [d1, d2, engTot p.δ p.Mc M N (h + 1) hh p.K p.x₀ _ _ _ _ hc, sum_const_zero, add_zero]

end

end VaP

end PaperLean

/-! # Part 3 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP

/-! ## distances on the tori -/

open NewLeanP5 (cd dT)

theorem cd_le {m : ℕ} [NeZero m] {a b : ZMod m} {j : ℕ} (h : b = a + j) : cd a b ≤ j := by
  have h1 : b - a = (j : ZMod m) := by rw [h]; ring
  unfold cd
  rw [h1]
  exact (min_le_right _ _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)

theorem cd_symm {m : ℕ} (a b : ZMod m) : cd a b = cd b a := NewLeanP5.cd_comm_P6 a b

theorem cd_ex {m : ℕ} [NeZero m] (a b : ZMod m) : b = a + (cd a b : ZMod m) ∨ a = b + (cd a b : ZMod m) := by
  unfold cd
  rcases min_choice (a - b).val (b - a).val with h | h
  · right; rw [h, ZMod.natCast_zmod_val]; ring
  · left; rw [h, ZMod.natCast_zmod_val]; ring

variable {n : ℕ} [NeZero n]

theorem dv_cast (X : ℕ) : ((((X : ZMod (5 * n))).val / 5 : ℕ) : ZMod n) = ((X / 5 : ℕ) : ZMod n) := by
  rw [ZMod.val_natCast, Nat.mod_mul_right_div_self, ZMod.natCast_mod]

theorem cd_down (a b : ZMod (5 * n)) : 5 * cd ((a.val / 5 : ℕ) : ZMod n) ((b.val / 5 : ℕ) : ZMod n) ≤ cd a b + 4 := by
  have key : ∀ (a b : ZMod (5 * n)) (j : ℕ), b = a + j → 5 * cd ((a.val / 5 : ℕ) : ZMod n) ((b.val / 5 : ℕ) : ZMod n) ≤ j + 4 := by
    intro a b j h
    have h1 : b = ((a.val + j : ℕ) : ZMod (5 * n)) := by rw [h]; push_cast; rw [ZMod.natCast_zmod_val]
    have h2 : ((b.val / 5 : ℕ) : ZMod n) = ((a.val / 5 : ℕ) : ZMod n) + (((a.val + j) / 5 - a.val / 5 : ℕ) : ZMod n) := by
      rw [h1, dv_cast, ← Nat.cast_add]; congr 1; omega
    have h3 := cd_le h2
    omega
  rcases cd_ex a b with h | h
  · exact key a b _ h
  · rw [cd_symm ((a.val / 5 : ℕ) : ZMod n)]
    exact key b a _ h

theorem cd_up (a b : ZMod (5 * n)) : cd a b ≤ 5 * cd ((a.val / 5 : ℕ) : ZMod n) ((b.val / 5 : ℕ) : ZMod n) + 4 := by
  have key : ∀ (a b : ZMod (5 * n)) (d : ℕ), ((b.val / 5 : ℕ) : ZMod n) = ((a.val / 5 : ℕ) : ZMod n) + d → cd a b ≤ 5 * d + 4 := by
    intro a b d h
    have h1 : ((5 * (b.val / 5) : ℕ) : ZMod (5 * n)) = ((5 * (a.val / 5 + d) : ℕ) : ZMod (5 * n)) := by
      rw [← Nat.cast_add] at h
      rw [ZMod.natCast_eq_natCast_iff] at h ⊢
      exact Nat.ModEq.mul_left' 5 h
    have ha : a = ((5 * (a.val / 5) + a.val % 5 : ℕ) : ZMod (5 * n)) := by rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
    have hb : b = ((5 * (b.val / 5) + b.val % 5 : ℕ) : ZMod (5 * n)) := by rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
    have hb' : b = ((5 * (a.val / 5 + d) + b.val % 5 : ℕ) : ZMod (5 * n)) := by rw [Nat.cast_add, ← h1, ← Nat.cast_add]; exact hb
    by_cases hc : a.val % 5 ≤ 5 * d + b.val % 5
    · have h2 : b = a + ((5 * d + b.val % 5 - a.val % 5 : ℕ) : ZMod (5 * n)) := by
        calc b = ((5 * (a.val / 5) + a.val % 5 : ℕ) : ZMod (5 * n)) + ((5 * d + b.val % 5 - a.val % 5 : ℕ) : ZMod (5 * n)) := by
              rw [← Nat.cast_add]; exact hb'.trans (congrArg _ (by omega))
          _ = _ := by rw [← ha]
      exact (cd_le h2).trans (by omega)
    · have h2 : a = b + ((a.val % 5 - (5 * d + b.val % 5) : ℕ) : ZMod (5 * n)) := by
        calc a = ((5 * (a.val / 5 + d) + b.val % 5 : ℕ) : ZMod (5 * n)) + ((a.val % 5 - (5 * d + b.val % 5) : ℕ) : ZMod (5 * n)) := by
              rw [← Nat.cast_add]; exact ha.trans (congrArg _ (by omega))
          _ = _ := by rw [← hb']
      rw [cd_symm]
      exact (cd_le h2).trans (by omega)
  rcases cd_ex ((a.val / 5 : ℕ) : ZMod n) ((b.val / 5 : ℕ) : ZMod n) with h | h
  · exact key a b _ h
  · rw [cd_symm, cd_symm ((a.val / 5 : ℕ) : ZMod n)]
    rw [cd_symm ((a.val / 5 : ℕ) : ZMod n)] at h
    exact key b a _ h

theorem cd_le_dT' {m : ℕ} (z y : Si m) (i : Fin 3) : cd (z i) (y i) ≤ dT z y := Finset.le_sup (f := fun i => cd (z i) (y i)) (mem_univ i)

theorem dT_down (x x' : Si (5 * n)) : 5 * dT (bl x) (bl x') ≤ dT x x' + 4 := by
  have : dT (bl x) (bl x') ≤ (dT x x' + 4) / 5 := Finset.sup_le fun i _ => by
    have h1 := cd_down (x i) (x' i)
    have h2 := cd_le_dT' x x' i
    show cd (bl x i) (bl x' i) ≤ _
    simp only [bl]; omega
  omega

theorem dT_up (x x' : Si (5 * n)) : dT x x' ≤ 5 * dT (bl x) (bl x') + 4 := Finset.sup_le fun i _ => by
  have h1 := cd_up (x i) (x' i)
  have h2 := cd_le_dT' (bl x) (bl x') i
  simp only [bl] at h2; omega

theorem dT_tri {m : ℕ} [NeZero m] (x y z : Si m) : dT x z ≤ dT x y + dT y z := Finset.sup_le fun i _ =>
  (RecB.GenPK12.SpLettersV3b.cd_triangle _ (y i) _).trans (Nat.add_le_add (cd_le_dT' _ _ i) (cd_le_dT' _ _ i))

theorem dT_self {m : ℕ} (z : Si m) : dT z z = 0 := Nat.le_zero.1 (Finset.sup_le fun i _ => by rw [cd_self'])

/-- the balls grow like in three dimensions. -/
theorem cubesT (m : ℕ) [NeZero m] : Cubes (Si m) dT where
  self := dT_self
  symm := NewLeanP5.dT_comm_P6
  tri := dT_tri
  ball q r := by
    let S : Fin 3 → Finset (ZMod m) := fun i => (Finset.Icc (-(r : ℤ)) r).image fun j : ℤ => q i + (j : ZMod m)
    have h1 : (univ.filter fun q' => dT q q' ≤ r) ⊆ Fintype.piFinset S := by
      intro q' hq'
      rw [Fintype.mem_piFinset]
      intro i
      have h2 : cd (q i) (q' i) ≤ r := (cd_le_dT' q q' i).trans (mem_filter.1 hq').2
      refine mem_image.2 ?_
      rcases cd_ex (q i) (q' i) with h | h
      · exact ⟨(cd (q i) (q' i) : ℤ), by rw [Finset.mem_Icc]; omega, by rw [Int.cast_natCast]; exact h.symm⟩
      · refine ⟨-(cd (q i) (q' i) : ℤ), by rw [Finset.mem_Icc]; omega, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast]
        linear_combination h
    refine (card_le_card h1).trans ?_
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_prod (g := fun _ => 2 * r + 1) fun i _ => ?_).trans ?_
    · refine card_image_le.trans ?_
      rw [Int.card_Icc]; omega
    · rw [prod_const, card_univ, Fintype.card_fin]

section levels

variable {M N : ℕ} [NeZero M]

theorem distA (x x' : Si (side M N)) : ∀ h, h ≤ N → 5 ^ (N - h) * dT (prj N h x) (prj N h x') + 1 ≤ dT x x' + 5 ^ (N - h) := by
  refine down ?_ fun h hh ih => ?_
  · rw [prj_self, prj_self]; simp
  · have h1 := dT_down (n := side M h) (prj N (h + 1) x) (prj N (h + 1) x')
    rw [prj_lt hh, prj_lt hh, show N - h = N - (h + 1) + 1 by omega, pow_succ]
    have h2 := Nat.mul_le_mul_left (5 ^ (N - (h + 1))) h1
    have h3 : 5 ^ (N - (h + 1)) * (dT (prj N (h + 1) x) (prj N (h + 1) x') + 4) = 5 ^ (N - (h + 1)) * dT (prj N (h + 1) x) (prj N (h + 1) x') + 4 * 5 ^ (N - (h + 1)) := by ring
    have h4 : 5 ^ (N - (h + 1)) * 5 * dT (bl (n := side M h) (prj N (h + 1) x)) (bl (n := side M h) (prj N (h + 1) x')) =
      5 ^ (N - (h + 1)) * (5 * dT (bl (n := side M h) (prj N (h + 1) x)) (bl (n := side M h) (prj N (h + 1) x'))) := by ring
    rw [h4]
    have h5 : 5 ^ (N - (h + 1)) * (5 * dT (bl (n := side M h) (prj N (h + 1) x)) (bl (n := side M h) (prj N (h + 1) x'))) ≤ 5 ^ (N - (h + 1)) * dT (prj N (h + 1) x) (prj N (h + 1) x') + 4 * 5 ^ (N - (h + 1)) :=
      h2.trans h3.le
    omega

theorem distB (x x' : Si (side M N)) : ∀ h, h ≤ N → dT x x' + 1 ≤ 5 ^ (N - h) * (dT (prj N h x) (prj N h x') + 1) := by
  refine down ?_ fun h hh ih => ?_
  · rw [prj_self, prj_self]; simp
  · have h1 := dT_up (n := side M h) (prj N (h + 1) x) (prj N (h + 1) x')
    rw [prj_lt hh, prj_lt hh, show N - h = N - (h + 1) + 1 by omega, pow_succ, mul_assoc]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    have h2 : dT (prj N (h + 1) x) (prj N (h + 1) x') ≤ 5 * dT (bl (n := side M h) (prj N (h + 1) x)) (bl (n := side M h) (prj N (h + 1) x')) + 4 := h1
    omega

theorem prj_surj : ∀ h, h ≤ N → ∀ y : Si (side M h), ∃ x : Si (side M N), prj N h x = y := by
  refine down ?_ fun h hh ih => ?_
  · intro y; exact ⟨y, prj_self y⟩
  · intro y
    obtain ⟨x, hx⟩ := ih (pt (n := side M h) y 0)
    exact ⟨x, by rw [prj_lt hh, hx]; exact AvP.bl_pt (n := side M h) y 0⟩

/-- the number of fine sites over a site. -/
theorem fib_card (h : ℕ) (hh : h ≤ N) (y : Si (side M h)) : ((univ.filter fun x : Si (side M N) => prj N h x = y).card : ℝ) = 125 ^ (N - h) := by
  have h1 := EnG.card_under (M := M) N (N - h) h rfl hh y
  rw [sum_const, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

end levels

/-! ## the support of the displacement of one label -/

theorem bl_run (y : Si n) (t : Offs) (μ : Fin 3) (s : ℕ) (hs : s < 5) : dT y (bl (pt y t + s • ev (5 * n) μ)) ≤ 1 := by
  refine dT_le_one _ _ fun i => ?_
  by_cases hi : i = μ
  · subst hi
    have h1 : (pt y t + s • ev (5 * n) i) i = ((5 * (y i).val + (t i : ℕ) + s : ℕ) : ZMod (5 * n)) := by
      rw [AvP.add_smul_ev, ite_eq_left rfl]; simp only [pt]; push_cast; ring
    have h2 : bl (pt y t + s • ev (5 * n) i) i = (((5 * (y i).val + (t i : ℕ) + s) / 5 : ℕ) : ZMod n) := by
      simp only [bl]; rw [h1, dv_cast]
    rw [h2]
    have h3 : ((y i).val : ZMod n) = y i := ZMod.natCast_zmod_val _
    have h4 := (t i).2
    rcases (show (5 * (y i).val + (t i : ℕ) + s) / 5 = (y i).val ∨ (5 * (y i).val + (t i : ℕ) + s) / 5 = (y i).val + 1 by omega) with e | e
    · left; rw [e, h3]
    · right; left; rw [e, Nat.cast_add, h3, Nat.cast_one]
  · left
    have h1 : (pt y t + s • ev (5 * n) μ) i = pt y t i := by rw [AvP.add_smul_ev, ite_eq_right hi, add_zero]
    simp only [bl]; rw [h1]
    exact (congrFun (AvP.bl_pt y t) i).symm

/-- the displacement of the angles by one label vanishes outside of the neighbouring blocks. -/
theorem dsB_supp (ε : ℝ) (y : Lb n → ℂ) (u : Lb n) (hy : ∀ v, v ≠ u → y v = 0) (b : Bo (5 * n)) (hb : dsB ε y b ≠ 0) : dT (bl b.1) (bl (cbL u)) ≤ 1 := by
  by_contra hc
  refine hb ?_
  have h0 : ∀ b' : Bo (5 * n), dT (bl b.1) (bl b'.1) ≤ 1 → EnG.ext0 (fun c => y (Sum.inr c)) b' = 0 := by
    intro b' hb'
    unfold EnG.ext0
    split
    · refine hy _ fun h => hc ?_
      rw [← h]; exact hb'
    · rfl
  unfold dsB
  rw [EnG.extB_eq, h0 b (by rw [dT_self]; exact Nat.zero_le _)]
  have h1 : qbar (EnG.ext0 fun c => y (Sum.inr c)) (bl b.1, b.2) = 0 := by
    unfold qbar
    rw [sum_eq_zero fun t _ => sum_eq_zero fun s hs => h0 (pt (bl b.1) t + s • ev (5 * n) b.2, b.2) (bl_run (bl b.1) t b.2 s (mem_range.1 hs)), mul_zero]
  unfold EnG.faceF
  rw [h1]; simp

theorem dsZ_supp (ε : ℝ) (y : Lb n → ℂ) (u : Lb n) (hy : ∀ v, v ≠ u → y v = 0) (x : Si (5 * n)) (hb : dsZ ε y x ≠ 0) : x = cbL u := by
  by_contra hc
  refine hb ?_
  unfold dsZ
  rw [hy _ fun h => hc (by rw [← h]; rfl), hy _ fun h => hc (by rw [← h]; rfl)]; simp
theorem dsZ'_supp (ε : ℝ) (y : Lb n → ℂ) (u : Lb n) (hy : ∀ v, v ≠ u → y v = 0) (x : Si (5 * n)) (hb : dsZ' ε y x ≠ 0) : x = cbL u := by
  by_contra hc
  refine hb ?_
  unfold dsZ'
  rw [hy _ fun h => hc (by rw [← h]; rfl), hy _ fun h => hc (by rw [← h]; rfl)]; simp

/-! ## the system with one parameter -/

/-- one complex number in the closed disc, seen at the point `p₀` with the rate `γ`. -/
def Sys1 {Q : Type} (d : Q → ℕ) (γ : ℝ) (hγ : 0 ≤ γ) : Sys Q where
  I := Unit
  fI := inferInstance
  D _ := {w : ℂ // ‖w‖ ≤ 1}
  wt q T := if T = ∅ then 1 else Real.exp (γ * (d q : ℝ))
  wt_empty q := by simp
  one_le q T := by
    split
    · exact le_rfl
    · exact Real.one_le_exp (by positivity)
  wt_mono q S T h := by
    by_cases hT : T = ∅
    · have : S = ∅ := subset_empty.1 (hT ▸ h)
      simp [hT, this]
    · rw [ite_eq_right hT]
      split
      · exact Real.one_le_exp (by positivity)
      · exact le_rfl
  wt_union q S T := by
    have h1 : (1 : ℝ) ≤ Real.exp (γ * (d q : ℝ)) := Real.one_le_exp (by positivity)
    by_cases hS : S = ∅ <;> by_cases hT : T = ∅ <;> simp [hS, hT]
    nlinarith

theorem sys1_diff {Q : Type} {d : Q → ℕ} {γ : ℝ} {hγ : 0 ≤ γ} {q : Q} {F : (Sys1 d γ hγ).Om → ℂ} {B : ℝ} (h : (Sys1 d γ hγ).NB q F B) (ω ω' : (Sys1 d γ hγ).Om) :
    ‖F ω' - F ω‖ ≤ 2 * B * Real.exp (-(γ * (d q : ℝ))) := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have hu : (univ : Finset (Finset (Sys1 d γ hγ).I)) = {∅, {()}} := by
    ext T
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases T.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact Or.inl h
    · right
      ext c; exact ⟨fun _ => mem_singleton_self c, fun _ => ha⟩
  have hne : (∅ : Finset (Sys1 d γ hγ).I) ≠ {()} := (Finset.singleton_ne_empty _).symm
  have h5 : F ω' - F ω = f {()} ω' - f {()} ω := by
    rw [h3, h3, hu, sum_pair hne, sum_pair hne, (h1 ∅).2 ω' ω fun i hi => absurd hi (notMem_empty i)]; ring
  rw [hu, sum_pair hne, (Sys1 d γ hγ).wt_empty q, one_mul] at h4
  have h6 : (Sys1 d γ hγ).wt q {()} = Real.exp (γ * (d q : ℝ)) := by
    exact ite_eq_right (t := (1 : ℝ)) hne.symm
  rw [h6] at h4
  have h7 : Real.exp (γ * (d q : ℝ)) * b {()} ≤ B := by linarith [(h1 ∅).1]
  have h8 : ‖F ω' - F ω‖ ≤ 2 * b {()} := by
    rw [h5]; exact (norm_sub_le _ _).trans (by linarith [h2 {()} ω', h2 {()} ω])
  refine h8.trans ?_
  have h9 : b {()} = Real.exp (γ * (d q : ℝ)) * b {()} * Real.exp (-(γ * (d q : ℝ))) := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h9, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le) (by norm_num)

end

end VaP

end PaperLean

/-! # Part 4 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP

/-! ## the first variation of the energy of one height -/

/-- summation by parts for the covariant differences. -/
theorem parts_cov {n : ℕ} [NeZero n] (α : Bo n → ℂ) (φ ψ : Si n → ℂ) : ∑ b, dif α φ b * dif (-α) ψ b = ∑ x, φ x * lapA (-α) ψ x := by
  rw [sum_bo]
  simp only [lapA, mul_sum]
  rw [sum_comm (s := (univ : Finset (Si n)))]
  refine sum_congr rfl fun μ _ => ?_
  have h1 := sum_shift (fun x => φ (x + ev n μ) * ψ (x + ev n μ) - φ (x + ev n μ) * (Complex.exp (Complex.I * α (x, μ)) * ψ x)) μ
  simp only [sub_add_cancel] at h1
  have h2 : ∀ x, dif α φ (x, μ) * dif (-α) ψ (x, μ) = (φ (x + ev n μ) * ψ (x + ev n μ) - φ (x + ev n μ) * (Complex.exp (Complex.I * α (x, μ)) * ψ x)) +
      (φ x * ψ x - φ x * (Complex.exp (Complex.I * (-α) (x, μ)) * ψ (x + ev n μ))) := by
    intro x
    have h3 : Complex.exp (Complex.I * α (x, μ)) * Complex.exp (Complex.I * (-α) (x, μ)) = 1 := by
      rw [← Complex.exp_add, Pi.neg_apply, mul_neg, add_neg_cancel, Complex.exp_zero]
    simp only [dif]
    linear_combination (φ (x + ev n μ) * ψ (x + ev n μ)) * h3
  rw [sum_congr rfl fun x _ => h2 x, sum_add_distrib, ← h1, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h4 : Complex.exp (-Complex.I * (-α) (x - ev n μ, μ)) = Complex.exp (Complex.I * α (x - ev n μ, μ)) := by
    rw [Pi.neg_apply]; congr 1; ring
  rw [h4]; ring

variable {M N : ℕ} [NeZero M]

/-- a differentiable curve of fine configurations at `0`. -/
structure Cv (G : ℂ → FF M N) (φ φ' : Sc M N) (β : Bf M N) : Prop where
  ψ : ∀ x, HasDerivAt (fun r => (G r).ψ x) (φ x) 0
  ψ' : ∀ x, HasDerivAt (fun r => (G r).ψ' x) (φ' x) 0
  α : ∀ b, HasDerivAt (fun r => (G r).α b) (β b) 0

variable {G : ℂ → FF M N} {φ φ' : Sc M N} {β : Bf M N}

theorem Cv.flip (H : Cv G φ φ' β) : Cv (fun r => (G r).conj) φ' φ (-β) := ⟨H.ψ', H.ψ, fun b => (H.α b).neg⟩

theorem cv_exp {f : ℂ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) : HasDerivAt (fun r => Complex.exp (Complex.I * f r)) (Complex.exp (Complex.I * f 0) * (Complex.I * d)) 0 :=
  (h.const_mul Complex.I).cexp

theorem Cv.dif (H : Cv G φ φ' β) (b : Bo (side M N)) :
    HasDerivAt (fun r => PaperLean.dif (G r).α (G r).ψ b) (PaperLean.dif (G 0).α φ b + Complex.I * β b * (Complex.exp (Complex.I * (G 0).α b) * (G 0).ψ (b.1 + ev _ b.2))) 0 := by
  have h := ((cv_exp (H.α b)).mul (H.ψ (b.1 + ev _ b.2))).sub (H.ψ b.1)
  refine h.congr_deriv ?_
  simp only [PaperLean.dif]; ring

theorem hd_lin (L : Bf M N →ₗ[ℂ] ℂ) (H : ∀ b, HasDerivAt (fun r => (G r).α b) (β b) 0) : HasDerivAt (fun r => L (G r).α) (L β) 0 := by
  have h1 : HasDerivAt (fun r => (G r).α) β 0 := hasDerivAt_pi.2 H
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1

theorem Cv.th (H : Cv G φ φ' β) {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) : HasDerivAt (fun r => PaperLean.th N h (G r).α x) (PaperLean.th N h β x) 0 := by
  have h1 := hd_lin (thL hh x) H.α
  simpa only [thL_apply] using h1

theorem Cv.Qb (H : Cv G φ φ' β) {h : ℕ} (hh : h ≤ N) (b : Bo (side M h)) : HasDerivAt (fun r => PaperLean.Qb N h (G r).α b) (PaperLean.Qb N h β b) 0 := by
  have h1 := hd_lin (LinearMap.proj b ∘ₗ QbL hh) H.α
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, QbL_apply] using h1

theorem Cv.mea (H : Cv G φ φ' β) {h : ℕ} (hh : h ≤ N) (y : Si (side M h)) :
    HasDerivAt (fun r => PaperLean.mea N h (G r).α (G r).ψ y) (PaperLean.mea N h (G 0).α (fun x => φ x + Complex.I * PaperLean.th N h β x * (G 0).ψ x) y) 0 := by
  unfold PaperLean.mea
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun x _ => ?_)
  refine ((cv_exp (H.th hh x)).mul (H.ψ x)).congr_deriv ?_
  ring

theorem Cv.cur (H : Cv G φ φ' β) (p : Pl (side M N)) : HasDerivAt (fun r => PaperLean.cur (G r).α p) (PaperLean.cur β p) 0 :=
  (((H.α _).add (H.α _)).sub (H.α _)).sub (H.α _)

theorem Cv.enD [LamR] (H : Cv G φ φ' β) (x₀ : ℝ) (x : Si (side M N)) : HasDerivAt (fun r => PaperLean.enD x₀ (G r) x)
    (1 / 2 * ∑ μ : Fin 3, ((PaperLean.dif (G 0).α φ (x, μ) + Complex.I * β (x, μ) * (Complex.exp (Complex.I * (G 0).α (x, μ)) * (G 0).ψ (x + ev _ μ))) * PaperLean.dif (-(G 0).α) (G 0).ψ' (x, μ) +
        PaperLean.dif (G 0).α (G 0).ψ (x, μ) * (PaperLean.dif (-(G 0).α) φ' (x, μ) + Complex.I * (-β) (x, μ) * (Complex.exp (Complex.I * (-(G 0).α) (x, μ)) * (G 0).ψ' (x + ev _ μ)))) +
      2 * lamR * ((G 0).ψ' x * (G 0).ψ x - (x₀ : ℂ) ^ 2) * (φ' x * (G 0).ψ x + (G 0).ψ' x * φ x) +
      ∑ p ∈ univ.filter (fun p : Pl (side M N) => p.1 = x), PaperLean.cur (G 0).α p * PaperLean.cur β p) 0 := by
  unfold PaperLean.enD
  refine HasDerivAt.add (HasDerivAt.add ?_ ?_) ?_
  · exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun μ _ => (H.dif (x, μ)).mul (H.flip.dif (x, μ)))
  · refine ((((H.ψ' x).mul (H.ψ x)).sub_const ((x₀ : ℂ) ^ 2)).pow 2 |>.const_mul (lamR : ℂ)).congr_deriv ?_
    simp only [Pi.mul_apply]; ring
  · refine (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun p _ => (H.cur p).pow 2)).congr_deriv ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    ring

/-- the exponent of the height `h` in closed form, for fixed data. -/
def Eh [LamR] (h : ℕ) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) : ℂ :=
  ∑ x, enD x₀ F x + (pin (N - h) / 2 * 5 ^ (N - h) : ℝ) * ∑ q, (ζ q - mea N h F.α F.ψ q) * (ζ' q - mea N h (-F.α) F.ψ' q)

/-- the mean against a function of the block. -/
theorem mea_pair (h : ℕ) (α : Bf M N) (f : Sc M N) (R : Sc M h) :
    ∑ q, mea N h α f q * R q = (1 / 125 : ℂ) ^ (N - h) * ∑ x, Complex.exp (Complex.I * th N h α x) * f x * R (prj N h x) := by
  unfold mea
  rw [← sum_fiberwise univ (fun x : Si (side M N) => prj N h x), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.1 hx).2]

/-- **the first variation** of the exponent of the height `h`, for fixed data. -/
theorem Cv.Eh [LamR] (H : Cv G φ φ' β) {h : ℕ} (hh : h ≤ N) (x₀ : ℝ) (ζ ζ' : Sc M h) : HasDerivAt (fun r => VaP.Eh h x₀ (G r) ζ ζ')
    (1 / 2 * ∑ x, φ x * eqS h x₀ (-(G 0).α) (G 0).ψ' (G 0).ψ ζ' x + 1 / 2 * ∑ x, φ' x * eqS h x₀ (G 0).α (G 0).ψ (G 0).ψ' ζ x +
      (∑ p, PaperLean.cur (G 0).α p * PaperLean.cur β p + ∑ b, curJ h (G 0) ζ ζ' b * β b)) 0 := by
  have h1 : HasDerivAt (fun r => VaP.Eh h x₀ (G r) ζ ζ') _ 0 := (HasDerivAt.fun_sum fun x _ => H.enD x₀ x).add (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun q _ =>
    ((H.mea hh q).const_sub (ζ q)).mul ((H.flip.mea hh q).const_sub (ζ' q))))
  refine h1.congr_deriv ?_
  set F := G 0
  simp only [FF.conj]
  rw [curJ_pair hh]
  set c : ℝ := pin (N - h) * (1 / 25 : ℝ) ^ (N - h) with hc
  -- the kinetic part
  have k1 : ∑ x : Si (side M N), ∑ μ : Fin 3, PaperLean.dif F.α φ (x, μ) * PaperLean.dif (-F.α) F.ψ' (x, μ) = ∑ x, φ x * lapA (-F.α) F.ψ' x := by
    rw [← parts_cov, Fintype.sum_prod_type]
  have k2 : ∑ x : Si (side M N), ∑ μ : Fin 3, PaperLean.dif F.α F.ψ (x, μ) * PaperLean.dif (-F.α) φ' (x, μ) = ∑ x, φ' x * lapA F.α F.ψ x := by
    have := parts_cov (-F.α) φ' F.ψ
    rw [neg_neg, Fintype.sum_prod_type] at this
    rw [← this]
    exact sum_congr rfl fun x _ => sum_congr rfl fun μ _ => mul_comm _ _
  have k3 : ∑ x : Si (side M N), ∑ μ : Fin 3, (Complex.I * β (x, μ) * (Complex.exp (Complex.I * F.α (x, μ)) * F.ψ (x + ev _ μ)) * PaperLean.dif (-F.α) F.ψ' (x, μ) +
      PaperLean.dif F.α F.ψ (x, μ) * (Complex.I * (-β) (x, μ) * (Complex.exp (Complex.I * (-F.α) (x, μ)) * F.ψ' (x + ev _ μ)))) = 1 / Complex.I * ∑ e, kk F e * β e := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    have e1 : Complex.exp (Complex.I * -F.α (x, μ)) = Complex.exp (-Complex.I * F.α (x, μ)) := by congr 1; ring
    have e2 : 1 / Complex.I = -Complex.I := by simp
    simp only [PaperLean.dif, kk, e2, Pi.neg_apply, e1]
    ring
  -- the data part
  have m1 : ∀ (α : Bf M N) (f : Sc M N) (R : Sc M h), ((pin (N - h) / 2 * 5 ^ (N - h) : ℝ) : ℂ) * ∑ q, PaperLean.mea N h α f q * R q =
      (c : ℂ) / 2 * ∑ x, Complex.exp (Complex.I * PaperLean.th N h α x) * f x * R (prj N h x) := by
    intro α f R
    rw [mea_pair, ← mul_assoc]
    congr 1
    have : (5 : ℂ) ^ (N - h) * (1 / 125) ^ (N - h) = (1 / 25) ^ (N - h) := by rw [← mul_pow]; norm_num
    rw [hc]; push_cast
    linear_combination ((pin (N - h) : ℂ) / 2) * this
  have m2 := m1 F.α (fun x => φ x + Complex.I * PaperLean.th N h β x * F.ψ x) (fun q => ζ' q - PaperLean.mea N h (-F.α) F.ψ' q)
  have m3 := m1 (-F.α) (fun x => φ' x + Complex.I * PaperLean.th N h (-β) x * F.ψ' x) (fun q => ζ q - PaperLean.mea N h F.α F.ψ q)
  have m4 : ((pin (N - h) / 2 * 5 ^ (N - h) : ℝ) : ℂ) * ∑ q, (-PaperLean.mea N h F.α (fun x => φ x + Complex.I * PaperLean.th N h β x * F.ψ x) q * (ζ' q - PaperLean.mea N h (-F.α) F.ψ' q) +
      (ζ q - PaperLean.mea N h F.α F.ψ q) * -PaperLean.mea N h (-F.α) (fun x => φ' x + Complex.I * PaperLean.th N h (-β) x * F.ψ' x) q) =
      -((c : ℂ) / 2 * ∑ x, Complex.exp (Complex.I * PaperLean.th N h F.α x) * (φ x + Complex.I * PaperLean.th N h β x * F.ψ x) * (ζ' (prj N h x) - PaperLean.mea N h (-F.α) F.ψ' (prj N h x))) -
      ((c : ℂ) / 2 * ∑ x, Complex.exp (Complex.I * PaperLean.th N h (-F.α) x) * (φ' x + Complex.I * PaperLean.th N h (-β) x * F.ψ' x) * (ζ (prj N h x) - PaperLean.mea N h F.α F.ψ (prj N h x))) := by
    rw [← m2, ← m3, ← mul_neg, ← mul_sub, ← sum_neg_distrib, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun q _ => by ring
  have k4 : ∑ x : Si (side M N), (1 / 2 : ℂ) * ∑ μ : Fin 3, ((PaperLean.dif F.α φ (x, μ) + Complex.I * β (x, μ) * (Complex.exp (Complex.I * F.α (x, μ)) * F.ψ (x + ev _ μ))) * PaperLean.dif (-F.α) F.ψ' (x, μ) +
        PaperLean.dif F.α F.ψ (x, μ) * (PaperLean.dif (-F.α) φ' (x, μ) + Complex.I * (-β) (x, μ) * (Complex.exp (Complex.I * (-F.α) (x, μ)) * F.ψ' (x + ev _ μ)))) =
      1 / 2 * (∑ x, φ x * lapA (-F.α) F.ψ' x + ∑ x, φ' x * lapA F.α F.ψ x + 1 / Complex.I * ∑ e, kk F e * β e) := by
    rw [← k1, ← k2, ← k3, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun μ _ => by ring
  have k5 : ∑ x : Si (side M N), ∑ p ∈ univ.filter (fun p : Pl (side M N) => p.1 = x), PaperLean.cur F.α p * PaperLean.cur β p = ∑ p, PaperLean.cur F.α p * PaperLean.cur β p :=
    sum_fiberwise univ (fun p : Pl (side M N) => p.1) _
  rw [sum_add_distrib, sum_add_distrib, k4, k5, m4]
  have e3 : (1 : ℂ) / (2 * Complex.I) = 1 / 2 * (1 / Complex.I) := by ring
  have e4 : ((c : ℂ)) / (2 * Complex.I) = -(c / 2 * Complex.I) := by
    have : (Complex.I)⁻¹ = -Complex.I := Complex.inv_I
    rw [div_eq_mul_inv, mul_inv, this]; ring
  have k6 : 1 / 2 * (∑ x, φ x * lapA (-F.α) F.ψ' x) + 1 / 2 * (∑ x, φ' x * lapA F.α F.ψ x) + ∑ x, 2 * lamR * (F.ψ' x * F.ψ x - (x₀ : ℂ) ^ 2) * (φ' x * F.ψ x + F.ψ' x * φ x) +
      (-((c : ℂ) / 2 * ∑ x, Complex.exp (Complex.I * PaperLean.th N h F.α x) * (φ x + Complex.I * PaperLean.th N h β x * F.ψ x) * (ζ' (prj N h x) - PaperLean.mea N h (-F.α) F.ψ' (prj N h x))) -
      ((c : ℂ) / 2 * ∑ x, Complex.exp (Complex.I * PaperLean.th N h (-F.α) x) * (φ' x + Complex.I * PaperLean.th N h (-β) x * F.ψ' x) * (ζ (prj N h x) - PaperLean.mea N h F.α F.ψ (prj N h x)))) =
      1 / 2 * ∑ x, φ x * eqS h x₀ (-F.α) F.ψ' F.ψ ζ' x + 1 / 2 * ∑ x, φ' x * eqS h x₀ F.α F.ψ F.ψ' ζ x + -(c / 2 * Complex.I) * ∑ x, PaperLean.th N h β x * GG h F ζ ζ' x := by
    simp only [mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have e5 : Complex.exp (Complex.I * PaperLean.th N h (-F.α) x) = Complex.exp (-Complex.I * PaperLean.th N h F.α x) := by rw [th_neg hh]; congr 1; ring
    have e6 : Complex.exp (-Complex.I * PaperLean.th N h (-F.α) x) = Complex.exp (Complex.I * PaperLean.th N h F.α x) := by rw [th_neg hh]; congr 1; ring
    unfold eqS GG
    rw [← hc, e5, e6, th_neg hh β]
    ring
  rw [e3, e4]
  linear_combination k6

end

end VaP

end PaperLean

/-! # Part 5 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP

/-! ## the phases of the step do not move -/

section phases

variable {n : ℕ} [NeZero n]

theorem treeS_zero (c : Bo (5 * n) → ℂ) (hc : ∀ b ∈ treeB n, c b = 0) (y : Si n) (t : Offs) : treeS c y t = 0 := by
  unfold treeS
  have a1 : ∀ j ∈ range (t 2 : ℕ), c (corner y + j • ev (5 * n) 2, 2) = 0 := fun j hj => by
    have := EnG.tree_2 y (c := j) (by have := mem_range.1 hj; omega)
    simp only [EnG.pn, zero_smul, add_zero] at this
    exact hc _ this
  have a2 : ∀ j ∈ range (t 1 : ℕ), c (corner y + (t 2 : ℕ) • ev (5 * n) 2 + j • ev (5 * n) 1, 1) = 0 := fun j hj => by
    have := EnG.tree_1 y (b := j) (c := (t 2 : ℕ)) (by have := mem_range.1 hj; omega) (by omega)
    simp only [EnG.pn, zero_smul, add_zero] at this
    exact hc _ this
  have a3 : ∀ j ∈ range (t 0 : ℕ), c (corner y + (t 2 : ℕ) • ev (5 * n) 2 + (t 1 : ℕ) • ev (5 * n) 1 + j • ev (5 * n) 0, 0) = 0 := fun j hj => by
    have := EnG.tree_0 y (a := j) (b := (t 1 : ℕ)) (c := (t 2 : ℕ)) (by have := mem_range.1 hj; omega) (by omega) (by omega)
    simp only [EnG.pn] at this
    exact hc _ this
  rw [sum_eq_zero a1, sum_eq_zero a2, sum_eq_zero a3]; simp

theorem tw_add_zero (a c : Bo (5 * n) → ℂ) (hc : ∀ b ∈ treeB n, c b = 0) (x : Si (5 * n)) : tw (fun b => a b + c b) x = tw a x := by
  have h1 : tw c x = 0 := by unfold tw; rw [treeS_zero c hc, sum_eq_zero fun t _ => treeS_zero c hc (bl x) t, mul_zero, sub_zero]
  have h2 : tw (fun b => a b + c b) x = tw a x + tw c x := by
    have h3 := (twL x).map_add a c
    rw [twL_apply, twL_apply, twL_apply] at h3; exact h3
  rw [h2, h1, add_zero]

theorem dsB_tree (ε : ℝ) (y : Lb n → ℂ) (b : Bo (5 * n)) (hb : b ∈ treeB n) : dsB ε y b = 0 := by
  unfold dsB; rw [EnG.extB_tree _ hb, mul_zero]

theorem dsZ_mul (ε : ℝ) (r : ℂ) (y : Lb n → ℂ) (x : Si (5 * n)) : dsZ ε (fun u => r * y u) x = r * dsZ ε y x := (dZ ε x).map_smul r y
theorem dsZ'_mul (ε : ℝ) (r : ℂ) (y : Lb n → ℂ) (x : Si (5 * n)) : dsZ' ε (fun u => r * y u) x = r * dsZ' ε y x := (dZ' ε x).map_smul r y
theorem dsB_mul (ε : ℝ) (r : ℂ) (y : Lb n → ℂ) (b : Bo (5 * n)) : dsB ε (fun u => r * y u) b = r * dsB ε y b := (dB ε b).map_smul r y

end phases

variable {M N : ℕ} [NeZero M]

/-! ## the exponent of the step and the exponent of the height below -/

/-- the average of one step with phases. -/
def avP {h : ℕ} (θ : Sc M (h + 1)) (δ : Sc M (h + 1)) (q : Si (side M h)) : ℂ := (1 / 125 : ℂ) * ∑ t : Offs, Complex.exp (Complex.I * θ (pt (n := side M h) q t)) * δ (pt (n := side M h) q t)

theorem Eh_enC [LamR] {h : ℕ} (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) : ∑ q, enC h x₀ F ζ ζ' q = Eh h x₀ F ζ ζ' := by
  unfold enC Eh
  rw [sum_add_distrib, sum_fiberwise, mul_sum]

theorem cf {h : ℕ} (hh : h + 1 < N) : 125 * (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1))) * (1 / 25 * sig (N - (h + 1)) / sig (N - h)) = 5 ^ (N - h) * (1 / sig (N - h)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, N - (h + 1) = κ + 1 := ⟨N - (h + 1) - 1, by omega⟩
  have e : N - h = κ + 1 + 1 := by omega
  rw [e, hκ]
  have h1 := EnG.pin_sig κ
  have h2 := (EnG.sig_pos (κ + 1)).ne'
  field_simp
  rw [pow_succ (5 : ℝ) (κ + 1)]
  linear_combination (5 ^ (κ + 1) * 125) * h1

/-- **completing the square**: for all data `ζ₁, ζ₁'` of the height `h+1`. -/
theorem square [LamR] {h : ℕ} (hh : h < N) (x₀ : ℝ) (F : FF M N) (α : Bf M N) (hα : phs N h F.α = phs N h α) (ζ ζ' : Sc M h) (ζ₁ ζ₁' : Sc M (h + 1))
    (htop : h + 1 = N → (∀ x, ζ₁ x = mea N (h + 1) F.α F.ψ x) ∧ ∀ x, ζ₁' x = mea N (h + 1) (-F.α) F.ψ' x) :
    ∑ x, enD x₀ F x + (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) * ∑ x, (ζ₁ x - mea N (h + 1) F.α F.ψ x) * (ζ₁' x - mea N (h + 1) (-F.α) F.ψ' x) + ∑ q, kerE N h α ζ₁ ζ₁' ζ ζ' q =
      Eh h x₀ F ζ ζ' + (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) * ∑ x, (ζ₁ x - zdn N h F.α F.ψ ζ x) * (ζ₁' x - zdn N h (-F.α) F.ψ' ζ' x) +
        5 ^ (N - h) * ∑ q, avP (phs N h α) (fun x => ζ₁ x - zdn N h F.α F.ψ ζ x) q * avP (-phs N h α) (fun x => ζ₁' x - zdn N h (-F.α) F.ψ' ζ' x) q := by
  have hα' : phs N h (-F.α) = -phs N h α := by funext x; rw [phs_neg hh, hα]; rfl
  have hα2 : phs N h (-α) = -phs N h α := by funext x; rw [phs_neg hh]; rfl
  have h1 := sum_congr rfl fun q (_ : q ∈ univ) => enStep M N h hh x₀ F ζ ζ' q
  rw [Eh_enC, sum_add_distrib, ← EnG.sum_blocks (n := side M h) fun x => enC (h + 1) x₀ F (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') x] at h1
  have h2 : ∑ x : Si (5 * side M h), enC (h + 1) x₀ F (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') x = Eh (h + 1) x₀ F (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') :=
    Eh_enC (h := h + 1) x₀ F _ _
  rw [h2] at h1
  rw [h1]
  unfold Eh
  have key : ((pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) : ℂ) * ∑ x, (ζ₁ x - mea N (h + 1) F.α F.ψ x) * (ζ₁' x - mea N (h + 1) (-F.α) F.ψ' x) + ∑ q, kerE N h α ζ₁ ζ₁' ζ ζ' q =
      ∑ q, kerE N h F.α (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') ζ ζ' q +
      ((pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) : ℂ) * ∑ x, (zdn N h F.α F.ψ ζ x - mea N (h + 1) F.α F.ψ x) * (zdn N h (-F.α) F.ψ' ζ' x - mea N (h + 1) (-F.α) F.ψ' x) +
      (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) * ∑ x, (ζ₁ x - zdn N h F.α F.ψ ζ x) * (ζ₁' x - zdn N h (-F.α) F.ψ' ζ' x) +
        5 ^ (N - h) * ∑ q, avP (phs N h α) (fun x => ζ₁ x - zdn N h F.α F.ψ ζ x) q * avP (-phs N h α) (fun x => ζ₁' x - zdn N h (-F.α) F.ψ' ζ' x) q := by
    have sb : ∀ f : Sc M (h + 1), ∑ x, f x = ∑ q : Si (side M h), ∑ t : Offs, f (pt (n := side M h) q t) := fun f => EnG.sum_blocks (n := side M h) f
    rw [sb, sb, sb]
    simp only [mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [← mul_sum]
    set A : ℂ := ((pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) : ℂ) with hA
    set z := zdn N h F.α F.ψ ζ with hz
    set z' := zdn N h (-F.α) F.ψ' ζ' with hz'
    set m := mea N (h + 1) F.α F.ψ with hm
    set m' := mea N (h + 1) (-F.α) F.ψ' with hm'
    set θ := phs N h α with hθ
    have r1 : rsd N h F.α z ζ q = rsd N h α z ζ q := by unfold rsd; rw [hα]
    have r1' : rsd N h (-F.α) z' ζ' q = rsd N h (-α) z' ζ' q := by unfold rsd; rw [hα', hα2]
    have r2 : rsd N h α ζ₁ ζ q = rsd N h α z ζ q - avP θ (fun x => ζ₁ x - z x) q := by
      unfold rsd avP; simp only [mul_sub, sum_sub_distrib]; ring
    have r2' : rsd N h (-α) ζ₁' ζ' q = rsd N h (-α) z' ζ' q - avP (-θ) (fun x => ζ₁' x - z' x) q := by
      unfold rsd avP; rw [hα2]; simp only [mul_sub, sum_sub_distrib]; ring
    unfold kerE
    rw [r1, r1', r2, r2']
    have e1 : ∑ t : Offs, (ζ₁ (pt (n := side M h) q t) - m (pt (n := side M h) q t)) * (ζ₁' (pt (n := side M h) q t) - m' (pt (n := side M h) q t)) =
        ∑ t : Offs, (z (pt (n := side M h) q t) - m (pt (n := side M h) q t)) * (z' (pt (n := side M h) q t) - m' (pt (n := side M h) q t)) +
        ∑ t : Offs, (ζ₁ (pt (n := side M h) q t) - z (pt (n := side M h) q t)) * (ζ₁' (pt (n := side M h) q t) - z' (pt (n := side M h) q t)) +
        ∑ t : Offs, ((z (pt (n := side M h) q t) - m (pt (n := side M h) q t)) * (ζ₁' (pt (n := side M h) q t) - z' (pt (n := side M h) q t)) +
          (ζ₁ (pt (n := side M h) q t) - z (pt (n := side M h) q t)) * (z' (pt (n := side M h) q t) - m' (pt (n := side M h) q t))) := by
      rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
    have e2 : A * ∑ t : Offs, ((z (pt (n := side M h) q t) - m (pt (n := side M h) q t)) * (ζ₁' (pt (n := side M h) q t) - z' (pt (n := side M h) q t)) +
          (ζ₁ (pt (n := side M h) q t) - z (pt (n := side M h) q t)) * (z' (pt (n := side M h) q t) - m' (pt (n := side M h) q t))) =
        5 ^ (N - h) * (rsd N h α z ζ q * avP (-θ) (fun x => ζ₁' x - z' x) q + avP θ (fun x => ζ₁ x - z x) q * rsd N h (-α) z' ζ' q) := by
      by_cases hN : h + 1 = N
      · obtain ⟨t1, t2⟩ := htop hN
        have z1 : ∀ x, z x = m x := fun x => by
          rw [hz]; unfold zdn; rw [show N - (h + 1) = 0 by omega, EnG.sig_zero]; simp [hm]
        have z2 : ∀ x, z' x = m' x := fun x => by
          rw [hz']; unfold zdn; rw [show N - (h + 1) = 0 by omega, EnG.sig_zero]; simp [hm']
        have z3 : ∀ x, ζ₁ x - z x = 0 := fun x => by rw [t1, z1, hm, sub_self]
        have z4 : ∀ x, ζ₁' x - z' x = 0 := fun x => by rw [t2, z2, hm', sub_self]
        unfold avP
        simp only [z3, z4]; simp
      · have c1 := cf (N := N) (h := h) (by omega)
        have q1 : rsd N h α z ζ q = ((1 / sig (N - h) : ℝ) : ℂ) * (ζ q - mea N h F.α F.ψ q) := by rw [← r1]; exact rsdEq M N h hh F.α F.ψ ζ q
        have q2 : rsd N h (-α) z' ζ' q = ((1 / sig (N - h) : ℝ) : ℂ) * (ζ' q - mea N h (-F.α) F.ψ' q) := by rw [← r1']; exact rsdEq M N h hh (-F.α) F.ψ' ζ' q
        have p1 : ∀ t, z (pt (n := side M h) q t) - m (pt (n := side M h) q t) = ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) * (Complex.exp (Complex.I * (-θ) (pt (n := side M h) q t)) * (ζ q - mea N h F.α F.ψ q)) := by
          intro t
          rw [hz, hm, EnG.zdn_sub, hα]; congr 3; rw [Pi.neg_apply]; ring
        have p2 : ∀ t, z' (pt (n := side M h) q t) - m' (pt (n := side M h) q t) = ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) * (Complex.exp (Complex.I * θ (pt (n := side M h) q t)) * (ζ' q - mea N h (-F.α) F.ψ' q)) := by
          intro t
          rw [hz', hm', EnG.zdn_sub, hα']; congr 3; rw [Pi.neg_apply]; ring
        have c2 : 125 * A * ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) = 5 ^ (N - h) * ((1 / sig (N - h) : ℝ) : ℂ) := by
          rw [hA]; exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) c1
        rw [q1, q2]
        unfold avP
        simp only [p1, p2, sum_add_distrib]
        have s1 : ∑ t : Offs, ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) * (Complex.exp (Complex.I * (-θ) (pt (n := side M h) q t)) * (ζ q - mea N h F.α F.ψ q)) * (ζ₁' (pt (n := side M h) q t) - z' (pt (n := side M h) q t)) =
            ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) * (ζ q - mea N h F.α F.ψ q) * ∑ t : Offs, Complex.exp (Complex.I * (-θ) (pt (n := side M h) q t)) * (ζ₁' (pt (n := side M h) q t) - z' (pt (n := side M h) q t)) := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
        have s2 : ∑ t : Offs, (ζ₁ (pt (n := side M h) q t) - z (pt (n := side M h) q t)) * (((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) * (Complex.exp (Complex.I * θ (pt (n := side M h) q t)) * (ζ' q - mea N h (-F.α) F.ψ' q))) =
            ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) * (ζ' q - mea N h (-F.α) F.ψ' q) * ∑ t : Offs, Complex.exp (Complex.I * θ (pt (n := side M h) q t)) * (ζ₁ (pt (n := side M h) q t) - z (pt (n := side M h) q t)) := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
        rw [s1, s2]
        linear_combination ((1 / 125 : ℂ) * ((ζ q - mea N h F.α F.ψ q) * ∑ t : Offs, Complex.exp (Complex.I * (-θ) (pt (n := side M h) q t)) * (ζ₁' (pt (n := side M h) q t) - z' (pt (n := side M h) q t)) +
          (ζ' q - mea N h (-F.α) F.ψ' q) * ∑ t : Offs, Complex.exp (Complex.I * θ (pt (n := side M h) q t)) * (ζ₁ (pt (n := side M h) q t) - z (pt (n := side M h) q t)))) * c2
    rw [e1]
    linear_combination e2
  rw [add_assoc, key]; ring

end

end VaP

end PaperLean

/-! # Part 6 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP

variable {M N : ℕ} [NeZero M]

/-- the averages of the derivative of the angles. -/
theorem Qb_deriv [LamR] (p : Par M N) {h : ℕ} (hh : h < N) (F : FF M N) (y : Lb (side M h) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ r : ℂ, ‖r‖ < ρ → Qb N (h + 1) (p.dsp h F fun u => r * y u).α = fun b => Qb N (h + 1) F.α b + dsB (n := side M h) (p.ep h) (fun u => r * y u) b)
    {β : Bf M N} (hβ : ∀ b, HasDerivAt (fun r : ℂ => (p.dsp h F fun u => r * y u).α b) (β b) 0) : Qb N (h + 1) β = fun b => dsB (n := side M h) (p.ep h) y b := by
  funext b
  have h1 : HasDerivAt (fun r : ℂ => Qb N (h + 1) (p.dsp h F fun u => r * y u).α b) (Qb N (h + 1) β b) 0 := by
    have h1 := hd_lin (G := fun r : ℂ => p.dsp h F fun u => r * y u) (LinearMap.proj b ∘ₗ QbL hh) hβ
    simpa only [LinearMap.comp_apply, LinearMap.proj_apply, QbL_apply] using h1
  have h2 : HasDerivAt (fun r : ℂ => Qb N (h + 1) F.α b + r * dsB (n := side M h) (p.ep h) y b) (dsB (n := side M h) (p.ep h) y b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (dsB (n := side M h) (p.ep h) y b)).const_add (Qb N (h + 1) F.α b)
  refine (h1.congr_of_eventuallyEq ?_).unique h2 |>.symm ▸ rfl
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with r hr
  rw [hc r (mem_ball_zero_iff.1 hr)]
  exact congrArg _ (dsB_mul (n := side M h) (p.ep h) r y b).symm

theorem small_ray {ι : Type} [Fintype ι] (y : ι → ℂ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ ρ' : ℝ, 0 < ρ' ∧ ∀ r : ℂ, ‖r‖ < ρ' → ‖fun u => r * y u‖ < ρ := by
  refine ⟨ρ / (‖y‖ + 1), by positivity, fun r hr => ?_⟩
  have h1 : (fun u => r * y u) = r • y := rfl
  have h2 := norm_nonneg y
  rw [h1, norm_smul]
  rw [lt_div_iff₀ (by positivity)] at hr
  nlinarith [norm_nonneg r]

/-- a product of two functions that vanish at `0` has no first order. -/
theorem hd_zero {f f' : ℂ → ℂ} {d d' : ℂ} (h : HasDerivAt f d 0) (h' : HasDerivAt f' d' 0) (h0 : f 0 = 0) (h0' : f' 0 = 0) : HasDerivAt (fun r => f r * f' r) 0 0 := by
  exact (h.mul h').congr_deriv (by rw [h0, h0']; ring)

end

end VaP

open VaP AlP in
/-- **the first order vanishes.** -/
theorem firstOrd [LamR] : FirstOrd := by
  intro δ Mc g k _ _ hg _ f1 f3 ho M N h _ hh p P₀ hp F hF hFb y
  obtain rfl := hp.hδ
  obtain rfl := hp.hMc
  have hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂ := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hp.x_nonneg) hp.x_le
  have hF1 : p.CritF (h + 1) F := (datEq p.δ p.Mc M N h hh.le p.K p.x₀ F _ _ _ hF).2.2 (h + 1) (by omega) hh
  have hFb1 : FBd N (h + 1) (SysPt _) (fun _ => F) (k.c₀ / 5) := fbd_mono (by omega) (by linarith [k.c₀_pos]) hFb
  obtain ⟨ρ, hρ, hfam, Lψ, Lψ', Lα, hL⟩ := fam hg.le p hp.hc₀ f1 f3 ho hp.div hh hp.e_pos hp.x_nonneg hx hF1 hFb1
  obtain ⟨ρ', hρ', hray⟩ := small_ray y hρ
  obtain ⟨l1, l2, l3⟩ := hL y
  set G : ℂ → FF M N := fun r => p.dsp h F fun u => r * y u with hG
  have hCv : Cv G (fun x => Lψ x y) (fun x => Lψ' x y) (fun b => Lα b y) := ⟨l1, l2, l3⟩
  have hG0 : G 0 = F := by
    have : (fun u => (0 : ℂ) * y u) = 0 := by funext u; simp
    rw [hG]; simp only [this]
    exact dsp_zero p hp.hc₀ f1 hp.div hh hp.x_nonneg hx hF1 (fbd_mono_c (by linarith [k.c₀_pos]) hFb1)
  have hQ : Qb N (h + 1) (fun b => Lα b y) = fun b => dsB (n := side M h) (p.ep h) y b :=
    Qb_deriv p hh F y hρ' (fun r hr => (hfam _ (hray r hr)).1.avg) l3
  have hQ0 : Qb N h (fun b => Lα b y) = 0 := by
    rw [Qb_lt hh, hQ]
    show qbar (n := side M h) (fun b => dsB (n := side M h) (p.ep h) y b) = 0
    have := (qbarL (side M h)).map_smul (p.ep h : ℂ) (extB fun b => y (Sum.inr b))
    refine (this.trans ?_ : _)
    rw [show qbarL (side M h) (extB fun b => y (Sum.inr b)) = 0 from ((flucCoord (side M h)).1 _).1, smul_zero]
  -- the exponent in the form of the height `h`
  have hz1 : F.dat (h + 1) p.x₀ = zdn N h F.α F.ψ (F.dat h p.x₀) ∧ F.dat' (h + 1) p.x₀ = zdn N h (-F.α) F.ψ' (F.dat' h p.x₀) := by
    have := datEq p.δ p.Mc M N (h + 1) hh p.K p.x₀ F _ _ _ (minF2 p.δ p.Mc M N h hh p.K p.x₀ F _ _ _ hF)
    exact ⟨this.1, this.2.1⟩
  have hph : ∀ r : ℂ, ‖r‖ < ρ' → phs N h (G r).α = phs N h F.α := by
    intro r hr
    funext x
    unfold phs
    rw [(hfam _ (hray r hr)).1.avg]
    congr 1
    exact tw_add_zero (n := side M h) _ _ (fun b hb => dsB_tree (n := side M h) _ _ b hb) x
  set θ := phs N h F.α with hθ
  set ζ := F.dat h p.x₀ with hζ
  set ζ' := F.dat' h p.x₀ with hζ'
  set c : ℂ := ((1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) : ℂ) with hc
  let D : ℂ → Sc M (h + 1) := fun r x => F.dat (h + 1) p.x₀ x + r * dsZ (n := side M h) (p.ep h) y x -
    (mea N (h + 1) (G r).α (G r).ψ x + c * (Complex.exp (-Complex.I * θ x) * (ζ (bl (n := side M h) x) - mea N h (G r).α (G r).ψ (bl (n := side M h) x))))
  let D' : ℂ → Sc M (h + 1) := fun r x => F.dat' (h + 1) p.x₀ x + r * dsZ' (n := side M h) (p.ep h) y x -
    (mea N (h + 1) (-(G r).α) (G r).ψ' x + c * (Complex.exp (-Complex.I * (-θ) x) * (ζ' (bl (n := side M h) x) - mea N h (-(G r).α) (G r).ψ' (bl (n := side M h) x))))
  have hD0 : ∀ x, D 0 x = 0 := by
    intro x
    simp only [D]; rw [hG0, hz1.1]; simp only [zdn, zero_mul, add_zero]; rw [sub_self]
  have hD0' : ∀ x, D' 0 x = 0 := by
    intro x
    have : phs N h (-F.α) x = (-θ) x := phs_neg hh F.α x
    simp only [D']; rw [hG0, hz1.2]; simp only [zdn, zero_mul, add_zero, this]; rw [sub_self]
  have hDd : ∀ x, ∃ d, HasDerivAt (fun r => D r x) d 0 := by
    intro x
    exact ⟨_, (((hasDerivAt_id (0 : ℂ)).mul_const (dsZ (n := side M h) (p.ep h) y x)).const_add (F.dat (h + 1) p.x₀ x)).sub
      ((hCv.mea hh x).add ((((hCv.mea hh.le (bl (n := side M h) x)).const_sub (ζ (bl (n := side M h) x))).const_mul (Complex.exp (-Complex.I * θ x))).const_mul c))⟩
  have hDd' : ∀ x, ∃ d, HasDerivAt (fun r => D' r x) d 0 := by
    intro x
    exact ⟨_, (((hasDerivAt_id (0 : ℂ)).mul_const (dsZ' (n := side M h) (p.ep h) y x)).const_add (F.dat' (h + 1) p.x₀ x)).sub
      ((hCv.flip.mea hh x).add ((((hCv.flip.mea hh.le (bl (n := side M h) x)).const_sub (ζ' (bl (n := side M h) x))).const_mul (Complex.exp (-Complex.I * (-θ) x))).const_mul c))⟩
  choose d hd using hDd
  choose d' hd' using hDd'
  have hE := hCv.Eh hh.le p.x₀ ζ ζ'
  have hE0 : 1 / 2 * ∑ x, Lψ x y * eqS h p.x₀ (-(G 0).α) (G 0).ψ' (G 0).ψ ζ' x + 1 / 2 * ∑ x, Lψ' x y * eqS h p.x₀ (G 0).α (G 0).ψ (G 0).ψ' ζ x +
      (∑ q, cur (G 0).α q * cur (fun b => Lα b y) q + ∑ b, curJ h (G 0) ζ ζ' b * Lα b y) = 0 := by
    rw [hG0, minWeak p.δ p.Mc M N h hh.le p.K p.x₀ F ζ ζ' _ hF _ hQ0]
    rw [sum_eq_zero fun x _ => by rw [(hF.sca hh x).2, mul_zero], sum_eq_zero fun x _ => by rw [(hF.sca hh x).1, mul_zero]]; simp
  rw [hE0] at hE
  have hav : ∀ (θ' : Sc M (h + 1)) (D : ℂ → Sc M (h + 1)) (d : Sc M (h + 1)), (∀ x, HasDerivAt (fun r => D r x) (d x) 0) → ∀ q, HasDerivAt (fun r => avP θ' (D r) q) (avP θ' d q) 0 := by
    intro θ' D d hD q
    unfold avP
    exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun t _ => (hD _).const_mul _)
  have hav0 : ∀ (θ' : Sc M (h + 1)) (D : Sc M (h + 1)), (∀ x, D x = 0) → ∀ q, avP θ' D q = 0 := by
    intro θ' D hD q
    exact (congrArg _ (sum_eq_zero fun t _ => (congrArg (Complex.exp (Complex.I * θ' (pt (n := side M h) q t)) * ·) (hD (pt (n := side M h) q t))).trans (mul_zero _))).trans (mul_zero _)
  have hS : HasDerivAt (fun r : ℂ => ((p.e₀ ^ 2)⁻¹ : ℝ) * (VaP.Eh h p.x₀ (G r) ζ ζ' + (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) * ∑ x, D r x * D' r x +
      5 ^ (N - h) * ∑ q, avP θ (D r) q * avP (-θ) (D' r) q)) (((p.e₀ ^ 2)⁻¹ : ℝ) * (0 + (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) * ∑ _x : Si (side M (h + 1)), 0 +
      5 ^ (N - h) * ∑ _q : Si (side M h), 0)) 0 :=
    HasDerivAt.const_mul _ ((hE.add (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun x _ => hd_zero (hd x) (hd' x) (hD0 x) (hD0' x)))).add
      (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun q _ => hd_zero (hav θ D d hd q) (hav (-θ) D' d' hd' q) (hav0 θ _ hD0 q) (hav0 (-θ) _ hD0' q))))
  simp only [sum_const_zero, mul_zero, add_zero] at hS
  refine hS.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ'] with r hr
  have hr' := mem_ball_zero_iff.1 hr
  have hcr := (hfam _ (hray r hr')).1
  rw [actS_eq p hh F _ hcr]
  congr 1
  have hsq := square hh p.x₀ (G r) F.α (hph r hr') ζ ζ' (fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) (fun u => r * y u) x)
    (fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) (fun u => r * y u) x) (fun hN => by
      subst hN
      have t := hcr.top rfl
      refine ⟨fun x => ?_, fun x => ?_⟩
      · rw [mea_self]; have := (t x).1; rw [prj_self] at this; exact this
      · rw [mea_self]; have := (t x).2; rw [prj_self] at this; exact this)
  have g1 : (fun x => F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) (fun u => r * y u) x - zdn N h (G r).α (G r).ψ ζ x) = D r := by
    funext x
    have := congrFun (hph r hr') x
    simp only [D, zdn]; rw [this]
    exact congrArg₂ (· - ·) (congrArg (F.dat (h + 1) p.x₀ x + ·) (dsZ_mul (n := side M h) (p.ep h) r y x)) rfl
  have g2 : (fun x => F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) (fun u => r * y u) x - zdn N h (-(G r).α) (G r).ψ' ζ' x) = D' r := by
    funext x
    have := congrFun (hph r hr') x
    simp only [D', zdn]; rw [phs_neg hh, this]
    exact congrArg₂ (· - ·) (congrArg (F.dat' (h + 1) p.x₀ x + ·) (dsZ'_mul (n := side M h) (p.ep h) r y x)) rfl
  refine hsq.trans ?_
  rw [g1, g2]
  have g3 : ∀ x, F.dat (h + 1) p.x₀ x + dsZ (n := side M h) (p.ep h) (fun u => r * y u) x - zdn N h (G r).α (G r).ψ ζ x = D r x := fun x => congrFun g1 x
  have g4 : ∀ x, F.dat' (h + 1) p.x₀ x + dsZ' (n := side M h) (p.ep h) (fun u => r * y u) x - zdn N h (-(G r).α) (G r).ψ' ζ' x = D' r x := fun x => congrFun g2 x
  simp only [g3, g4]
  rfl

end PaperLean

/-! # Part 7 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP
open NewLeanP5 (cd dT)

variable {M N : ℕ} [NeZero M]

/-! ## the response to one label decays -/

theorem sys1_wt {Q : Type} {d : Q → ℕ} {γ : ℝ} {hγ : 0 ≤ γ} (q : Q) (T : Finset (Sys1 d γ hγ).I) (hT : T ≠ ∅) : (Sys1 d γ hγ).wt q T = Real.exp (γ * (d q : ℝ)) :=
  ite_eq_right (t := (1 : ℝ)) hT

theorem lip1 (x₁ : Si (side M N)) (h : ℕ) {g : ℝ} (hγ : 0 ≤ g * (1 / 5 : ℝ) ^ (N - h)) : SysH N h g (Sys1 (fun x : Si (side M N) => dT x x₁) (g * (1 / 5 : ℝ) ^ (N - h)) hγ) := by
  intro q q' T
  by_cases hT : T = ∅
  · subst hT
    rw [Sys.wt_empty, Sys.wt_empty, one_mul, mul_one]
    exact Real.one_le_exp (by positivity)
  · have h1 : ∀ q, (Sys1 (fun x : Si (side M N) => dT x x₁) (g * (1 / 5 : ℝ) ^ (N - h)) hγ).wt q T = Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT q x₁ : ℝ)) := fun q => ite_eq_right (t := (1 : ℝ)) hT
    rw [h1, h1, one_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : (dT q x₁ : ℝ) ≤ dT q q' + dT q' x₁ := by exact_mod_cast dT_tri q q' x₁
    calc _ ≤ g * (1 / 5 : ℝ) ^ (N - h) * ((dT q q' : ℝ) + dT q' x₁) := mul_le_mul_of_nonneg_left h2 hγ
      _ = _ := by ring

theorem dat_zero [LamR] (p : Par M N) {h : ℕ} (hh : h ≤ N) : (⟨0, 0, 0⟩ : FF M N).dat h p.x₀ = 0 ∧ (⟨0, 0, 0⟩ : FF M N).dat' h p.x₀ = 0 := by
  have := datEq p.δ p.Mc M N h hh p.K p.x₀ ⟨0, 0, 0⟩ 0 0 0 (crit_zero p.K hh p.x₀)
  exact ⟨this.1, this.2.1⟩

theorem Qb_zero {h : ℕ} (hh : h ≤ N) : Qb N h (0 : Bf M N) = 0 := by rw [← QbL_apply hh, map_zero]

theorem crit0 [LamR] (p : Par M N) {h : ℕ} (hh : h ≤ N) : p.CritF h (⟨0, 0, 0⟩ : FF M N) := by
  have := crit_zero p.K hh p.x₀
  unfold Par.CritF
  rw [(dat_zero p hh).1, (dat_zero p hh).2]
  show Crit p.K h p.x₀ _ 0 0 (Qb N h (0 : Bf M N))
  rw [Qb_zero hh]; exact this

theorem decay1 [LamR] {g : ℝ} {k : MinC} (hg : 0 < g) (p : Par M N) (hc₀ : p.c₀ = k.c₀) (f1 : MinF1 p.δ p.Mc g k) {h : ℕ} (hd : 2 * k.M₁ ∣ M) (hh : h < N)
    (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀) (hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂) (u : Lb (side M h)) (x₁ : Si (side M N)) (hx₁ : prj N (h + 1) x₁ = cbL u)
    (V : Si (side M N) → ℝ) (hV : V = fun x => 12 * k.Cm * Real.exp (10 * g) * p.ep h * Real.exp (-(g * (1 / 5 : ℝ) ^ (N - (h + 1)) * (dT x x₁ : ℝ)))) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ r : ℂ, 0 < ‖r‖ → ‖r‖ < ρ₁ → ∀ F : FF M N, F = p.dsp h ⟨0, 0, 0⟩ (fun v => r * (Pi.single u 1 : Lb (side M h) → ℂ) v) →
      (∀ x, ‖F.ψ x‖ ≤ V x * ‖r‖) ∧ (∀ x, ‖F.ψ' x‖ ≤ V x * ‖r‖) ∧ (∀ b : Bo (side M N), ‖dif F.α F.ψ b‖ ≤ (1 / 5 : ℝ) ^ (N - (h + 1)) * V b.1 * ‖r‖) ∧
      (∀ b : Bo (side M N), ‖dif (-F.α) F.ψ' b‖ ≤ (1 / 5 : ℝ) ^ (N - (h + 1)) * V b.1 * ‖r‖) ∧ ∀ (b : Bo (side M N)) ν, ‖F.α (b.1 + ev _ ν, b.2) - F.α b‖ ≤ (1 / 5 : ℝ) ^ (N - (h + 1)) * V b.1 * ‖r‖ := by
  have hε := ep_pos p h he
  set ε := p.ep h with hεd
  set κ := N - (h + 1) with hκ
  have p5 : (0 : ℝ) < 5 ^ κ := by positivity
  have q5 : (5 : ℝ) ^ κ * (1 / 5) ^ κ = 1 := by rw [← mul_pow]; norm_num
  have q25 : (1 / 25 : ℝ) ^ κ = (1 / 5) ^ κ * (1 / 5) ^ κ := by rw [← mul_pow]; norm_num
  have hγ : 0 ≤ g * (1 / 5 : ℝ) ^ κ := by positivity
  have hE : 0 < Real.exp (10 * g) := Real.exp_pos _
  refine ⟨k.c₂ / (6 * ε * Real.exp (10 * g) * 5 ^ κ), div_pos k.c₂_pos (by positivity), fun r hr0 hr F hF => ?_⟩
  set s : Sys (Si (side M N)) := Sys1 (fun x : Si (side M N) => dT x x₁) (g * (1 / 5 : ℝ) ^ κ) hγ with hs
  set e : Lb (side M h) → ℂ := Pi.single u 1 with hedef
  have he0 : ∀ v, v ≠ u → e v = 0 := fun v hv => Pi.single_eq_of_ne hv _
  have he1 : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => by
    by_cases hv : v = u
    · subst hv; rw [hedef, Pi.single_eq_same]; simp
    · rw [he0 v hv]; simp
  let Y : s.Om → Lb (side M h) → ℂ := fun ω v => ((ω ()).val * (‖r‖ : ℂ)) * e v
  set τ : ℝ := 6 * ε * ‖r‖ * Real.exp (10 * g) * 5 ^ κ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ k.c₂ := by
    rw [lt_div_iff₀ (by positivity)] at hr; rw [hτ]; linarith
  have hτ5 : τ * (1 / 5 : ℝ) ^ κ = 6 * ε * ‖r‖ * Real.exp (10 * g) := by rw [hτ]; linear_combination (6 * ε * ‖r‖ * Real.exp (10 * g)) * q5
  -- the size of the data in the norms of the points
  have dnb : ∀ (x : Si (side M N)) (a : ℂ), ‖a‖ ≤ 6 * ε → (a ≠ 0 → dT (bl (n := side M h) (prj N (h + 1) x)) (bl (n := side M h) (cbL u)) ≤ 1) →
      s.NB x (fun ω => ((ω ()).val * (‖r‖ : ℂ)) * a) (τ * (1 / 5 : ℝ) ^ κ) := by
    intro x a ha hs1
    have h1 := Sys.NB.of_reads (s := s) x {()} (F := fun ω => ((ω ()).val * (‖r‖ : ℂ)) * a) (M := ‖r‖ * ‖a‖) (by positivity)
      (fun ω ω' hω => by have := hω () (mem_singleton_self _); simp only [this]) (fun ω => by
        rw [norm_mul, norm_mul, Complex.norm_real, norm_norm]
        have h2 := (ω ()).2
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖r‖ * ‖a‖)
        calc _ = ‖(ω ()).val‖ * (‖r‖ * ‖a‖) := by ring
          _ ≤ _ := by rw [one_mul] at h3; exact h3)
    refine h1.mono ?_
    rw [hτ5]
    by_cases ha0 : a = 0
    · rw [ha0, norm_zero, mul_zero, mul_zero]; positivity
    · have h2 : s.wt x {()} = Real.exp (g * (1 / 5 : ℝ) ^ κ * (dT x x₁ : ℝ)) := sys1_wt x {()} (singleton_ne_empty _)
      have h3 := distB x x₁ h hh.le
      have h4 : dT (prj N h x) (prj N h x₁) ≤ 1 := by rw [prj_lt hh, prj_lt hh, hx₁]; exact hs1 ha0
      have h5 : dT x x₁ ≤ 5 ^ (N - h) * 2 := by
        have := Nat.mul_le_mul_left (5 ^ (N - h)) (Nat.add_le_add_right h4 1); omega
      have h6 : (dT x x₁ : ℝ) ≤ 5 ^ κ * 10 := by
        have : (dT x x₁ : ℝ) ≤ 5 ^ (N - h) * 2 := by exact_mod_cast h5
        rw [show N - h = κ + 1 by omega, pow_succ] at this; linarith
      have h7 : g * (1 / 5 : ℝ) ^ κ * (dT x x₁ : ℝ) ≤ 10 * g := by
        refine (mul_le_mul_of_nonneg_left h6 hγ).trans (le_of_eq ?_)
        linear_combination (10 * g) * q5
      rw [h2]
      calc _ ≤ Real.exp (10 * g) * (‖r‖ * (6 * ε)) := mul_le_mul (Real.exp_le_exp.2 h7) (mul_le_mul_of_nonneg_left ha hr0.le) (by positivity) hE.le
        _ = _ := by ring
  have m1 : ∀ ω x, dsZ (n := side M h) ε (Y ω) x = ((ω ()).val * (‖r‖ : ℂ)) * dsZ (n := side M h) ε e x := fun ω x => (dZ (n := side M h) ε x).map_smul _ e
  have m2 : ∀ ω x, dsZ' (n := side M h) ε (Y ω) x = ((ω ()).val * (‖r‖ : ℂ)) * dsZ' (n := side M h) ε e x := fun ω x => (dZ' (n := side M h) ε x).map_smul _ e
  have m3 : ∀ ω b, dsB (n := side M h) ε (Y ω) b = ((ω ()).val * (‖r‖ : ℂ)) * dsB (n := side M h) ε e b := fun ω b => (dB (n := side M h) ε b).map_smul _ e
  have hD : DBd N (h + 1) s (fun ω x => dsZ (n := side M h) ε (Y ω) x) (fun ω x => dsZ' (n := side M h) ε (Y ω) x) (fun ω b => dsB (n := side M h) ε (Y ω) b) τ := by
    refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
    · refine (dnb x _ ((dsZ_le (n := side M h) hε.le e (prj N (h + 1) x)).trans (by nlinarith)) fun hz => ?_).congr fun ω => m1 ω _
      have := dsZ_supp (n := side M h) ε e u he0 (prj N (h + 1) x) hz
      rw [this, dT_self]; exact Nat.zero_le _
    · refine (dnb x _ ((dsZ'_le (n := side M h) hε.le e (prj N (h + 1) x)).trans (by nlinarith)) fun hz => ?_).congr fun ω => m2 ω _
      have := dsZ'_supp (n := side M h) ε e u he0 (prj N (h + 1) x) hz
      rw [this, dT_self]; exact Nat.zero_le _
    · have h1 := dnb x (dsB (n := side M h) ε e (prj N (h + 1) x, μ)) ((dsB_le (n := side M h) hε.le e (prj N (h + 1) x, μ)).trans (by nlinarith))
        (dsB_supp (n := side M h) ε e u he0 (prj N (h + 1) x, μ))
      exact h1.congr fun ω => m3 ω (prj N (h + 1) x, μ)
  obtain ⟨FF, c1, c2, _⟩ := (f1 M N (h + 1) hd hh p.K p.x₀ hx0 hx).1 s (lip1 x₁ (h + 1) hγ) _ _ _ τ hτ0 hτ1 hD
  have hCm : k.Cm * τ ≤ k.c₀ := by
    have := mul_le_mul_of_nonneg_left hτ1 (by linarith [k.Cm_le] : 0 ≤ k.Cm)
    linarith [k.small.1, k.c₀_pos]
  let ω₀ : s.Om := fun _ => ⟨0, by simp⟩
  let ω₁ : s.Om := fun _ => ⟨r / ‖r‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self hr0.ne']⟩
  have z0 : FF ω₀ = ⟨0, 0, 0⟩ := by
    refine (f1 M N (h + 1) hd hh p.K p.x₀ hx0 hx).2 _ _ _ _ _ (c1 ω₀) ?_ (fbd_mono_c hCm (fbd_at c2 ω₀)) (fbd_zero (h + 1) k.c₀_pos.le)
    have w0 : ((ω₀ ()).val * (‖r‖ : ℂ)) = 0 := by show (0 : ℂ) * _ = 0; rw [zero_mul]
    have a1 : (fun x : Si (side M (h + 1)) => dsZ (n := side M h) ε (Y ω₀) x) = 0 := funext fun x => by rw [m1, w0, zero_mul]; rfl
    have a2 : (fun x : Si (side M (h + 1)) => dsZ' (n := side M h) ε (Y ω₀) x) = 0 := funext fun x => by rw [m2, w0, zero_mul]; rfl
    have a3 : (fun x : Bo (side M (h + 1)) => dsB (n := side M h) ε (Y ω₀) x) = 0 := funext fun x => by rw [m3, w0, zero_mul]; rfl
    show Crit p.K (h + 1) p.x₀ _ (fun x : Si (side M (h + 1)) => dsZ (n := side M h) ε (Y ω₀) x) (fun x : Si (side M (h + 1)) => dsZ' (n := side M h) ε (Y ω₀) x) (fun x : Bo (side M (h + 1)) => dsB (n := side M h) ε (Y ω₀) x)
    rw [a1, a2, a3]
    exact crit_zero p.K hh p.x₀
  have z1 : F = FF ω₁ := by
    rw [hF]
    unfold Par.dsp
    rw [hc₀]
    refine solv_eq f1 hd hh p.K hx0 hx ?_ (fbd_mono_c hCm (fbd_at c2 ω₁))
    have w1 : (fun v => r * e v) = Y ω₁ := by
      funext v
      show _ = (r / ‖r‖ * (‖r‖ : ℂ)) * e v
      rw [div_mul_cancel₀]
      exact_mod_cast hr0.ne'
    have a1 : (fun x : Si (side M (h + 1)) => (⟨0, 0, 0⟩ : PaperLean.FF M N).dat (h + 1) p.x₀ x + dsZ (n := side M h) ε (fun v => r * e v) x) = fun x : Si (side M (h + 1)) => dsZ (n := side M h) ε (Y ω₁) x := by
      funext x; rw [(dat_zero p hh).1, w1]; exact zero_add _
    have a2 : (fun x : Si (side M (h + 1)) => (⟨0, 0, 0⟩ : PaperLean.FF M N).dat' (h + 1) p.x₀ x + dsZ' (n := side M h) ε (fun v => r * e v) x) = fun x : Si (side M (h + 1)) => dsZ' (n := side M h) ε (Y ω₁) x := by
      funext x; rw [(dat_zero p hh).2, w1]; exact zero_add _
    have a3 : (fun b : Bo (side M (h + 1)) => Qb N (h + 1) (⟨0, 0, 0⟩ : PaperLean.FF M N).α b + dsB (n := side M h) ε (fun v => r * e v) b) = fun x : Bo (side M (h + 1)) => dsB (n := side M h) ε (Y ω₁) x := by
      funext x
      have : Qb N (h + 1) (⟨0, 0, 0⟩ : PaperLean.FF M N).α = 0 := Qb_zero hh
      rw [this, w1]; exact zero_add _
    rw [a1, a2, a3]
    exact c1 ω₁
  have b1 : ∀ x, 2 * (k.Cm * τ * (1 / 5 : ℝ) ^ κ) * Real.exp (-(g * (1 / 5 : ℝ) ^ κ * (dT x x₁ : ℝ))) = V x * ‖r‖ := by
    intro x; rw [hV, mul_assoc k.Cm, hτ5]; ring
  have b2 : ∀ x, 2 * (k.Cm * τ * (1 / 25 : ℝ) ^ κ) * Real.exp (-(g * (1 / 5 : ℝ) ^ κ * (dT x x₁ : ℝ))) = (1 / 5 : ℝ) ^ κ * V x * ‖r‖ := by
    intro x; rw [mul_assoc _ (V x), ← b1, q25]; ring
  rw [z1]
  refine ⟨fun x => ?_, fun x => ?_, fun b => ?_, fun b => ?_, fun b ν => ?_⟩
  · have := sys1_diff (c2.ψ_le x) ω₀ ω₁
    rw [z0] at this; rw [← b1]; simpa using this
  · have := sys1_diff (c2.ψ'_le x) ω₀ ω₁
    rw [z0] at this; rw [← b1]; simpa using this
  · have := sys1_diff (c2.dψ_le b) ω₀ ω₁
    rw [z0] at this; rw [← b2]; simpa [dif] using this
  · have := sys1_diff (c2.dψ'_le b) ω₀ ω₁
    rw [z0] at this; rw [← b2]; simpa [dif] using this
  · have := sys1_diff (c2.dα_le b ν) ω₀ ω₁
    rw [z0] at this; rw [← b2]; simpa using this

end

end VaP

end PaperLean

/-! # Part 8 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP
open NewLeanP5 (cd dT)

variable {M N : ℕ} [NeZero M]

/-! ## the derivatives at the zero configuration: decay, reality -/

theorem lim_bd {f : ℂ → ℂ} {L : ℂ} (h : HasDerivAt f L 0) (h0 : f 0 = 0) {ρ V : ℝ} (hρ : 0 < ρ) (hb : ∀ r : ℂ, 0 < ‖r‖ → ‖r‖ < ρ → ‖f r‖ ≤ V * ‖r‖) : ‖L‖ ≤ V := by
  have h1 := h.tendsto_slope_zero.norm
  refine le_of_tendsto h1 ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with r hr hr0
  have hr1 : 0 < ‖r‖ := norm_pos_iff.2 hr0
  have := hb r hr1 (mem_ball_zero_iff.1 hr)
  rw [zero_add, h0, sub_zero, norm_smul, norm_inv, inv_mul_le_iff₀ hr1]
  linarith

/-- the decay of the first order response to the label `u`. -/
structure Dec (h : ℕ) (C g ε : ℝ) (φ φ' : Sc M N) (β : Bf M N) (u : Lb (side M h)) : Prop where
  ψ : ∀ x, ‖φ x‖ ≤ C * ε * Real.exp (-g * (dT (prj N (h + 1) x) (cbL u) : ℝ))
  ψ' : ∀ x, ‖φ' x‖ ≤ C * ε * Real.exp (-g * (dT (prj N (h + 1) x) (cbL u) : ℝ))
  gψ : ∀ b : Bo (side M N), ‖gr φ b‖ ≤ C * ε * (1 / 5 : ℝ) ^ (N - (h + 1)) * Real.exp (-g * (dT (prj N (h + 1) b.1) (cbL u) : ℝ))
  gψ' : ∀ b : Bo (side M N), ‖gr φ' b‖ ≤ C * ε * (1 / 5 : ℝ) ^ (N - (h + 1)) * Real.exp (-g * (dT (prj N (h + 1) b.1) (cbL u) : ℝ))
  gα : ∀ (b : Bo (side M N)) ν, ‖β (b.1 + ev _ ν, b.2) - β b‖ ≤ C * ε * (1 / 5 : ℝ) ^ (N - (h + 1)) * Real.exp (-g * (dT (prj N (h + 1) b.1) (cbL u) : ℝ))

theorem dif_zero_eq (φ : Sc M N) (b : Bo (side M N)) : dif (0 : Bf M N) φ b = gr φ b := by
  simp [dif, gr]

theorem decay2 [LamR] {g : ℝ} {k : MinC} (hg : 0 < g) (p : Par M N) (hc₀ : p.c₀ = k.c₀) (f1 : MinF1 p.δ p.Mc g k) {h : ℕ} (hd : 2 * k.M₁ ∣ M) (hh : h < N)
    (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀) (hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂) (u : Lb (side M h)) {φ φ' : Sc M N} {β : Bf M N}
    (hCv : Cv (fun r => p.dsp h ⟨0, 0, 0⟩ (fun v => r * (Pi.single u 1 : Lb (side M h) → ℂ) v)) φ φ' β) : Dec h (12 * k.Cm * Real.exp (11 * g)) g (p.ep h) φ φ' β u := by
  obtain ⟨x₁, hx₁⟩ := prj_surj (M := M) (N := N) (h + 1) hh (cbL u)
  set V : Si (side M N) → ℝ := fun x => 12 * k.Cm * Real.exp (10 * g) * p.ep h * Real.exp (-(g * (1 / 5 : ℝ) ^ (N - (h + 1)) * (dT x x₁ : ℝ))) with hV
  obtain ⟨ρ, hρ, hb⟩ := decay1 hg p hc₀ f1 hd hh he hx0 hx u x₁ hx₁ V hV
  have hε := ep_pos p h he
  have hG0 : p.dsp h ⟨0, 0, 0⟩ (fun v => (0 : ℂ) * (Pi.single u 1 : Lb (side M h) → ℂ) v) = ⟨0, 0, 0⟩ := by
    have : (fun v => (0 : ℂ) * (Pi.single u 1 : Lb (side M h) → ℂ) v) = 0 := by funext v; simp
    rw [this]
    exact dsp_zero p hc₀ f1 hd hh hx0 hx (crit0 p hh) (fbd_zero (h + 1) k.c₀_pos.le)
  have hW : ∀ x, V x ≤ 12 * k.Cm * Real.exp (11 * g) * p.ep h * Real.exp (-g * (dT (prj N (h + 1) x) (cbL u) : ℝ)) := by
    intro x
    have h1 := distA x x₁ (h + 1) hh
    rw [hx₁] at h1
    have h2 : (5 : ℝ) ^ (N - (h + 1)) * dT (prj N (h + 1) x) (cbL u) + 1 ≤ dT x x₁ + 5 ^ (N - (h + 1)) := by exact_mod_cast h1
    have q5 : (5 : ℝ) ^ (N - (h + 1)) * (1 / 5) ^ (N - (h + 1)) = 1 := by rw [← mul_pow]; norm_num
    have h3 : (dT (prj N (h + 1) x) (cbL u) : ℝ) ≤ (1 / 5 : ℝ) ^ (N - (h + 1)) * dT x x₁ + 1 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 / 5) ^ (N - (h + 1)))
      have h4 : (0 : ℝ) ≤ (1 / 5) ^ (N - (h + 1)) := by positivity
      calc (dT (prj N (h + 1) x) (cbL u) : ℝ) = (5 : ℝ) ^ (N - (h + 1)) * (1 / 5) ^ (N - (h + 1)) * dT (prj N (h + 1) x) (cbL u) := by rw [q5, one_mul]
        _ ≤ _ := by linarith
    have h5 : -(g * (1 / 5 : ℝ) ^ (N - (h + 1)) * (dT x x₁ : ℝ)) ≤ g + -g * (dT (prj N (h + 1) x) (cbL u) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h3 hg.le; linarith
    have h6 : Real.exp (11 * g) = Real.exp (10 * g) * Real.exp g := by rw [← Real.exp_add]; congr 1; ring
    rw [hV, h6]
    have h7 := Real.exp_le_exp.2 h5
    rw [Real.exp_add] at h7
    have h8 : 0 ≤ 12 * k.Cm * Real.exp (10 * g) * p.ep h := by have := k.Cm_le; positivity
    refine (mul_le_mul_of_nonneg_left h7 h8).trans (le_of_eq (by ring))
  have q0 : (0 : ℝ) ≤ (1 / 5) ^ (N - (h + 1)) := by positivity
  have hW' : ∀ x, (1 / 5 : ℝ) ^ (N - (h + 1)) * V x ≤ 12 * k.Cm * Real.exp (11 * g) * p.ep h * (1 / 5 : ℝ) ^ (N - (h + 1)) * Real.exp (-g * (dT (prj N (h + 1) x) (cbL u) : ℝ)) :=
    fun x => (mul_le_mul_of_nonneg_left (hW x) q0).trans (le_of_eq (by ring))
  refine ⟨fun x => ?_, fun x => ?_, fun b => ?_, fun b => ?_, fun b ν => ?_⟩
  · exact (lim_bd (hCv.ψ x) (by simp only [hG0]; rfl) hρ fun r h1 h2 => (hb r h1 h2 _ rfl).1 x).trans (hW x)
  · exact (lim_bd (hCv.ψ' x) (by simp only [hG0]; rfl) hρ fun r h1 h2 => (hb r h1 h2 _ rfl).2.1 x).trans (hW x)
  · have h1 := lim_bd (hCv.dif b) (by simp only [hG0]; simp [dif]) hρ fun r h1 h2 => (hb r h1 h2 _ rfl).2.2.1 b
    simp only [hG0, Pi.zero_apply, mul_zero, add_zero] at h1
    rw [dif_zero_eq] at h1
    exact h1.trans (hW' _)
  · have h1 := lim_bd (hCv.flip.dif b) (by simp only [hG0, FF.conj]; simp [dif]) hρ fun r h1 h2 => (hb r h1 h2 _ rfl).2.2.2.1 b
    simp only [hG0, FF.conj, Pi.zero_apply, mul_zero, add_zero, neg_zero] at h1
    rw [dif_zero_eq] at h1
    exact h1.trans (hW' _)
  · exact (lim_bd (f := fun r => (p.dsp h ⟨0, 0, 0⟩ (fun v => r * (Pi.single u 1 : Lb (side M h) → ℂ) v)).α (b.1 + ev _ ν, b.2) - (p.dsp h ⟨0, 0, 0⟩ (fun v => r * (Pi.single u 1 : Lb (side M h) → ℂ) v)).α b)
      ((hCv.α (b.1 + ev _ ν, b.2)).sub (hCv.α b)) (by simp only [hG0]; simp) hρ fun r h1 h2 => (hb r h1 h2 _ rfl).2.2.2.2 b ν).trans (hW' _)

/-! ## reality -/

theorem extB_im {n : ℕ} [NeZero n] (y : frB n → ℂ) (hy : ∀ c, (y c).im = 0) (b : Bo (5 * n)) : (extB y b).im = 0 := by
  have h1 : ∀ b, (EnG.ext0 y b).im = 0 := by
    intro b; unfold EnG.ext0; split
    · exact hy _
    · rfl
  have h2 : ∀ c, (qbar (EnG.ext0 y) c).im = 0 := by
    intro c
    unfold qbar
    have h3 := sum_im univ (fun t : Offs => ∑ s ∈ range 5, EnG.ext0 y (pt c.1 t + s • ev (5 * n) c.2, c.2)) fun t => sum_im _ _ fun s => h1 _
    have h4 : ((1 / 625 : ℂ)) = ((1 / 625 : ℝ) : ℂ) := by push_cast; rfl
    rw [h4, Complex.im_ofReal_mul, h3, mul_zero]
  rw [EnG.extB_eq, Complex.sub_im, h1]
  have h5 : (EnG.faceF (qbar (EnG.ext0 y)) b).im = 0 := by
    unfold EnG.faceF; split
    · exact h2 _
    · rfl
  have h6 : ((5 : ℂ)) = ((5 : ℝ) : ℂ) := by push_cast; rfl
  rw [h6, Complex.im_ofReal_mul, h5]; simp

/-- for small real labels the displaced configurations around zero are real. -/
theorem dsp_real [LamR] {g : ℝ} {k : MinC} (hg : 0 < g) (p : Par M N) (hc₀ : p.c₀ = k.c₀) (f1 : MinF1 p.δ p.Mc g k) {h : ℕ} (hd : 2 * k.M₁ ∣ M) (hh : h < N)
    (he : 0 < p.e₀) (hx0 : 0 ≤ p.x₀) (hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : Lb (side M h) → ℂ, (∀ v, (y v).im = 0) → ‖y‖ < ρ → (p.dsp h ⟨0, 0, 0⟩ y).Real := by
  have hε := ep_pos p h he
  set ε := p.ep h with hεd
  have p5 : (0 : ℝ) < 5 ^ (N - (h + 1)) := by positivity
  set A : ℝ := 6 * ε * 5 ^ (N - (h + 1)) with hA
  have hA0 : 0 < A := by positivity
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  refine ⟨k.c₂ / A, div_pos k.c₂_pos hA0, fun y hy hy1 => ?_⟩
  have hσ : A * ‖y‖ ≤ k.c₂ := by rw [lt_div_iff₀ hA0] at hy1; linarith
  have hσ0 : 0 ≤ A * ‖y‖ := by positivity
  have e5 : A * ‖y‖ * (1 / 5 : ℝ) ^ (N - (h + 1)) = 6 * ε * ‖y‖ := by
    have : (5 : ℝ) ^ (N - (h + 1)) * (1 / 5) ^ (N - (h + 1)) = 1 := by rw [← mul_pow]; norm_num
    rw [hA]; linear_combination (6 * ε * ‖y‖) * this
  obtain ⟨F', c1, c3, c4⟩ := (f1 M N (h + 1) hd hh p.K p.x₀ hx0 hx).1 (SysPt _) (sysH_pt _ hg.le) (fun _ => fun x => dsZ (n := side M h) ε y x) (fun _ => fun x => dsZ' (n := side M h) ε y x)
    (fun _ => fun b => dsB (n := side M h) ε y b) (A * ‖y‖) hσ0 hσ
      ⟨fun x => nb_pt _ _ _ fun _ => by rw [e5]; exact dsZ_le hε.le y _, fun x => nb_pt _ _ _ fun _ => by rw [e5]; exact dsZ'_le hε.le y _,
        fun x μ => nb_pt _ _ _ fun _ => by rw [e5]; exact dsB_le hε.le y _⟩
  have hCm : k.Cm * (A * ‖y‖) ≤ k.c₀ := by
    have := mul_le_mul_of_nonneg_left hσ (by linarith [k.Cm_le] : 0 ≤ k.Cm)
    linarith [k.small.1, k.c₀_pos]
  have c7 : p.dsp h ⟨0, 0, 0⟩ y = F' ω₀ := by
    unfold Par.dsp
    rw [hc₀]
    refine solv_eq f1 hd hh p.K hx0 hx ?_ (fbd_mono_c hCm (fbd_at c3 ω₀))
    have a1 : (fun x : Si (side M (h + 1)) => (⟨0, 0, 0⟩ : FF M N).dat (h + 1) p.x₀ x + dsZ (n := side M h) ε y x) = fun x : Si (side M (h + 1)) => dsZ (n := side M h) ε y x := by
      funext x; rw [(dat_zero p hh).1]; exact zero_add _
    have a2 : (fun x : Si (side M (h + 1)) => (⟨0, 0, 0⟩ : FF M N).dat' (h + 1) p.x₀ x + dsZ' (n := side M h) ε y x) = fun x : Si (side M (h + 1)) => dsZ' (n := side M h) ε y x := by
      funext x; rw [(dat_zero p hh).2]; exact zero_add _
    have a3 : (fun b : Bo (side M (h + 1)) => Qb N (h + 1) (⟨0, 0, 0⟩ : FF M N).α b + dsB (n := side M h) ε y b) = fun b : Bo (side M (h + 1)) => dsB (n := side M h) ε y b := by
      funext x
      have : Qb N (h + 1) (⟨0, 0, 0⟩ : FF M N).α = 0 := Qb_zero hh
      rw [this]; exact zero_add _
    rw [a1, a2, a3]
    exact c1 ω₀
  rw [c7]
  refine c4 ω₀ ⟨fun x => ?_, fun b => ?_⟩
  · have h1 : ∀ v, (starRingEnd ℂ) (y v) = y v := fun v => Complex.conj_eq_iff_im.2 (hy v)
    show dsZ' (n := side M h) ε y x = (starRingEnd ℂ) (dsZ (n := side M h) ε y x)
    simp only [dsZ, dsZ', map_mul, map_add, h1, Complex.conj_I, Complex.conj_ofReal]; ring
  · show (dsB (n := side M h) ε y b).im = 0
    unfold dsB
    rw [Complex.im_ofReal_mul, extB_im (n := side M h) _ (fun c => hy _), mul_zero]

/-- the derivatives in real directions are real. -/
theorem deriv_real {f f' : ℂ → ℂ} {L L' : ℂ} (h : HasDerivAt f L 0) (h' : HasDerivAt f' L' 0) {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ r : ℝ, |r| < ρ → f' r = (starRingEnd ℂ) (f r)) :
    L' = (starRingEnd ℂ) L := by
  have h1 : HasDerivAt (fun r : ℝ => f r) L 0 := HasDerivAt.comp_ofReal (z := 0) (by simpa using h)
  have h2 : HasDerivAt (fun r : ℝ => f' r) L' 0 := HasDerivAt.comp_ofReal (z := 0) (by simpa using h')
  have h3 : HasDerivAt (fun r : ℝ => (starRingEnd ℂ) (f r)) ((starRingEnd ℂ) L) 0 := h1.star
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with r hr1
  exact hr r (by simpa using hr1)

end

end VaP

end PaperLean

/-! # Part 9 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP

/-! ## the second order at the zero configuration -/

/-- the function is `L r² + o(r²)`. -/
def T2 (f : ℂ → ℂ) (L : ℂ) : Prop := Filter.Tendsto (fun r : ℂ => f r / r ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds L)

theorem T2.add {f f' : ℂ → ℂ} {L L' : ℂ} (h : T2 f L) (h' : T2 f' L') : T2 (fun r => f r + f' r) (L + L') :=
  (Filter.Tendsto.add h h').congr fun _ => (add_div _ _ _).symm
theorem T2.const_mul {f : ℂ → ℂ} {L : ℂ} (c : ℂ) (h : T2 f L) : T2 (fun r => c * f r) (c * L) :=
  (Filter.Tendsto.const_mul c h).congr fun _ => (mul_div_assoc _ _ _).symm
theorem T2.sum {ι : Type} {s : Finset ι} {f : ι → ℂ → ℂ} {L : ι → ℂ} (h : ∀ i ∈ s, T2 (f i) (L i)) : T2 (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, L i) :=
  (tendsto_finsetSum s h).congr fun _ => (sum_div _ _ _).symm
theorem T2.mul {f f' : ℂ → ℂ} {d d' : ℂ} (h : HasDerivAt f d 0) (h' : HasDerivAt f' d' 0) (h0 : f 0 = 0) (h0' : f' 0 = 0) : T2 (fun r => f r * f' r) (d * d') := by
  have h1 := h.tendsto_slope_zero.mul h'.tendsto_slope_zero
  refine h1.congr fun r => ?_
  rw [zero_add, h0, h0', sub_zero, sub_zero, smul_eq_mul, smul_eq_mul, sq, div_eq_mul_inv, mul_inv]; ring

variable {M N : ℕ} [NeZero M]

theorem th_zero {h : ℕ} (hh : h ≤ N) (x : Si (side M N)) : th N h (0 : Bf M N) x = 0 := by rw [← thL_apply hh, map_zero]
theorem mea_Mn {h : ℕ} (hh : h ≤ N) (f : Sc M N) (y : Si (side M h)) : mea N h (0 : Bf M N) f y = Mn N h f y := by
  rw [Mn_eq f h hh]
  unfold mea
  simp only [th_zero hh, mul_zero, Complex.exp_zero, one_mul]

theorem phs_zero {h : ℕ} (hh : h < N) (x : Si (side M (h + 1))) : phs N h (0 : Bf M N) x = 0 := by
  have h1 := phs_neg hh (0 : Bf M N) x
  rw [neg_zero] at h1
  have h2 : (2 : ℂ) * phs N h (0 : Bf M N) x = 0 := by linear_combination h1
  simpa using h2

/-- the quadratic form at the zero configuration. -/
def Qf [LamR] (h : ℕ) (x₀ : ℝ) (φ φ' : Sc M N) (β : Bf M N) (z z' : Sc M (h + 1)) : ℂ :=
  1 / 2 * ∑ b, gr φ b * gr φ' b + -(2 * lamR * (x₀ : ℂ) ^ 2) * ∑ x, φ x * φ' x + 1 / 2 * ∑ p, cur β p * cur β p +
    (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) * ∑ y, (z y - Mn N (h + 1) φ y) * (z' y - Mn N (h + 1) φ' y) + 5 ^ (N - h) * ∑ q, mn (n := side M h) z q * mn (n := side M h) z' q

/-- the exponent of the step along a curve that starts at the zero configuration. -/
def Er [LamR] (h : ℕ) (x₀ : ℝ) (G : ℂ → FF M N) (z z' : Sc M (h + 1)) (r : ℂ) : ℂ :=
  ∑ x, enD x₀ (G r) x + (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) * ∑ x, (r * z x - mea N (h + 1) (G r).α (G r).ψ x) * (r * z' x - mea N (h + 1) (-(G r).α) (G r).ψ' x) +
    ∑ q, kerE N h 0 (fun x => r * z x) (fun x => r * z' x) 0 0 q

theorem quad_lim [LamR] {h : ℕ} (hh : h < N) (x₀ : ℝ) {G : ℂ → FF M N} {φ φ' : Sc M N} {β : Bf M N} (H : Cv G φ φ' β) (hG0 : G 0 = ⟨0, 0, 0⟩) (z z' : Sc M (h + 1)) :
    T2 (fun r => Er h x₀ G z z' r - Er h x₀ G z z' 0) (Qf h x₀ φ φ' β z z') := by
  have p0 : (G 0).ψ = 0 := by rw [hG0]
  have p0' : (G 0).ψ' = 0 := by rw [hG0]
  have a0 : (G 0).α = 0 := by rw [hG0]
  -- the pieces
  have t1 : T2 (fun r => 1 / 2 * ∑ b, dif (G r).α (G r).ψ b * dif (-(G r).α) (G r).ψ' b) (1 / 2 * ∑ b, gr φ b * gr φ' b) := by
    refine T2.const_mul _ (T2.sum fun b _ => ?_)
    have h1 := T2.mul (H.dif b) (H.flip.dif b) (by simp [dif, p0]) (by simp [dif, FF.conj, p0'])
    refine cast ?_ h1
    simp only [FF.conj, p0, p0', a0, Pi.zero_apply, mul_zero, add_zero, neg_zero]
    simp [dif, gr]
  have w0 : ∀ x, HasDerivAt (fun r => (G r).ψ x * (G r).ψ' x) 0 0 := fun x => by
    exact ((H.ψ x).mul (H.ψ' x)).congr_deriv (by rw [p0, p0']; simp)
  have t2 : T2 (fun r => lamR * ∑ x, ((G r).ψ x * (G r).ψ' x) * ((G r).ψ x * (G r).ψ' x)) (lamR * ∑ _x : Si (side M N), 0 * 0) :=
    T2.const_mul _ (T2.sum fun x _ => T2.mul (w0 x) (w0 x) (by rw [p0]; simp) (by rw [p0]; simp))
  have t3 : T2 (fun r => -(2 * lamR * (x₀ : ℂ) ^ 2) * ∑ x, (G r).ψ x * (G r).ψ' x) (-(2 * lamR * (x₀ : ℂ) ^ 2) * ∑ x, φ x * φ' x) :=
    T2.const_mul _ (T2.sum fun x _ => T2.mul (H.ψ x) (H.ψ' x) (by rw [p0]; simp) (by rw [p0']; simp))
  have t4 : T2 (fun r => 1 / 2 * ∑ q, cur (G r).α q * cur (G r).α q) (1 / 2 * ∑ q, cur β q * cur β q) :=
    T2.const_mul _ (T2.sum fun q _ => T2.mul (H.cur q) (H.cur q) (by rw [a0]; simp [cur]) (by rw [a0]; simp [cur]))
  have hz : ∀ c : ℂ, HasDerivAt (fun r : ℂ => r * c) c 0 := fun c => by simpa using (hasDerivAt_id (0 : ℂ)).mul_const c
  have t5 : T2 (fun r => ((pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) : ℂ) * ∑ x, (r * z x - mea N (h + 1) (G r).α (G r).ψ x) * (r * z' x - mea N (h + 1) (-(G r).α) (G r).ψ' x))
      (((pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) : ℂ) * ∑ y, (z y - Mn N (h + 1) φ y) * (z' y - Mn N (h + 1) φ' y)) := by
    refine T2.const_mul _ (T2.sum fun x _ => ?_)
    have h1 := T2.mul ((hz (z x)).sub (H.mea hh x)) ((hz (z' x)).sub (H.flip.mea hh x)) (by simp [p0, mea]) (by simp [p0', mea, FF.conj])
    refine cast ?_ h1
    simp only [FF.conj, p0, p0', a0, Pi.zero_apply, mul_zero, add_zero, neg_zero, mea_Mn hh]
    rfl
  have t6 : T2 (fun r => (5 : ℂ) ^ (N - h) * ∑ q, (r * mn (n := side M h) z q) * (r * mn (n := side M h) z' q)) (5 ^ (N - h) * ∑ q, mn (n := side M h) z q * mn (n := side M h) z' q) :=
    T2.const_mul _ (T2.sum fun q _ => T2.mul (hz _) (hz _) (by simp) (by simp))
  have t := ((((t1.add t3).add t4).add t5).add t6).add t2
  have hk : ∀ r q, kerE N h (0 : Bf M N) (fun x => r * z x) (fun x => r * z' x) 0 0 q = 5 ^ (N - h) * ((r * mn (n := side M h) z q) * (r * mn (n := side M h) z' q)) := by
    intro r q
    have h1 : ∀ w : Sc M (h + 1), rsd N h (0 : Bf M N) (fun x => r * w x) 0 q = -(r * mn (n := side M h) w q) := by
      intro w
      unfold rsd mn
      have : ∀ t : Offs, Complex.exp (Complex.I * phs N h (0 : Bf M N) (pt (n := side M h) q t)) * (r * w (pt (n := side M h) q t)) = r * w (pt (n := side M h) q t) := by
        intro t
        have h2 : phs N h (0 : Bf M N) (pt (n := side M h) q t) = 0 := phs_zero hh _
        rw [h2, mul_zero, Complex.exp_zero, one_mul]
      rw [sum_congr rfl fun t _ => this t, ← mul_sum, Pi.zero_apply]; ring
    unfold kerE
    rw [neg_zero, h1, h1]; ring
  have he : ∀ r, ∑ x, enD x₀ (G r) x = 1 / 2 * ∑ b, dif (G r).α (G r).ψ b * dif (-(G r).α) (G r).ψ' b + -(2 * lamR * (x₀ : ℂ) ^ 2) * ∑ x, (G r).ψ x * (G r).ψ' x +
      1 / 2 * ∑ q, cur (G r).α q * cur (G r).α q + lamR * ∑ x, ((G r).ψ x * (G r).ψ' x) * ((G r).ψ x * (G r).ψ' x) + ∑ _x : Si (side M N), lamR * (x₀ : ℂ) ^ 4 := by
    intro r
    have k1 : ∑ q, cur (G r).α q * cur (G r).α q = ∑ x : Si (side M N), ∑ q ∈ univ.filter (fun q : Pl (side M N) => q.1 = x), cur (G r).α q ^ 2 := by
      rw [sum_fiberwise univ (fun q : Pl (side M N) => q.1) fun q => cur (G r).α q ^ 2]
      exact sum_congr rfl fun q _ => (sq _).symm
    rw [k1, Fintype.sum_prod_type]
    simp only [mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold enD
    simp only [mul_sum]
    ring
  have hf : ∀ r, Er h x₀ G z z' r - Er h x₀ G z z' 0 =
      1 / 2 * ∑ b, dif (G r).α (G r).ψ b * dif (-(G r).α) (G r).ψ' b + -(2 * lamR * (x₀ : ℂ) ^ 2) * ∑ x, (G r).ψ x * (G r).ψ' x + 1 / 2 * ∑ q, cur (G r).α q * cur (G r).α q +
      ((pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) : ℂ) * ∑ x, (r * z x - mea N (h + 1) (G r).α (G r).ψ x) * (r * z' x - mea N (h + 1) (-(G r).α) (G r).ψ' x) +
      (5 : ℂ) ^ (N - h) * ∑ q, (r * mn (n := side M h) z q) * (r * mn (n := side M h) z' q) + lamR * ∑ x, ((G r).ψ x * (G r).ψ' x) * ((G r).ψ x * (G r).ψ' x) := by
    intro r
    have z0 : Er h x₀ G z z' 0 = ∑ _x : Si (side M N), lamR * (x₀ : ℂ) ^ 4 := by
      unfold Er
      rw [he, sum_congr rfl fun q _ => hk 0 q]
      simp only [p0, p0', a0]
      simp [dif, cur, mea]
    rw [z0]
    unfold Er
    have hs : ∑ q, kerE N h (0 : Bf M N) (fun x => r * z x) (fun x => r * z' x) 0 0 q = 5 ^ (N - h) * ∑ q, (r * mn (n := side M h) z q) * (r * mn (n := side M h) z' q) := by
      rw [mul_sum]; exact sum_congr rfl fun q _ => hk r q
    rw [he, hs]
    ring
  unfold T2 at t ⊢
  simp only [hf]
  refine cast ?_ t
  unfold Qf
  simp

end

end VaP

end PaperLean

/-! # Part 10 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP
open NewLeanP5 (cd dT)

/-! ## real symmetric matrices from sums of products of linear forms -/

theorem lin_basis {L : Type} [Fintype L] [DecidableEq L] (X : (L → ℂ) →ₗ[ℂ] ℂ) (y : L → ℂ) : X y = ∑ u, y u * X (Pi.single u 1) := by
  conv_lhs => rw [← sum_single y]
  rw [map_sum]
  exact sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]

theorem gram {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] (X X' : J → (L → ℂ) →ₗ[ℂ] ℂ) (c : J → ℝ)
    (hr : ∀ j (y : L → ℂ), (∀ u, (y u).im = 0) → X' j y = (starRingEnd ℂ) (X j y)) :
    ∃ H : Matrix L L ℝ, H.IsSymm ∧ (∀ y : L → ℂ, 1 / 2 * ∑ u, y u * ∑ u', (H u u' : ℂ) * y u' = ∑ j, (c j : ℂ) * (X j y * X' j y)) ∧
      (∀ y : L → ℝ, ∑ u, y u * ∑ u', H u u' * y u' = 2 * ∑ j, c j * ‖X j (fun u => (y u : ℂ))‖ ^ 2) ∧
      ∀ u u', |H u u'| ≤ 2 * ∑ j, |c j| * (‖X j (Pi.single u 1)‖ * ‖X j (Pi.single u' 1)‖) := by
  set a : J → L → ℂ := fun j u => X j (Pi.single u 1) with ha
  have ha' : ∀ j u, X' j (Pi.single u 1) = (starRingEnd ℂ) (a j u) := fun j u => hr j _ fun v => by
    by_cases hv : v = u
    · subst hv; rw [Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne hv]; rfl
  let H : Matrix L L ℝ := fun u u' => ∑ j, c j * (2 * (a j u * (starRingEnd ℂ) (a j u')).re)
  have hH : ∀ u u', (H u u' : ℂ) = ∑ j, (c j : ℂ) * (a j u * (starRingEnd ℂ) (a j u') + a j u' * (starRingEnd ℂ) (a j u)) := by
    intro u u'
    show ((∑ j, c j * (2 * (a j u * (starRingEnd ℂ) (a j u')).re) : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    have h1 := Complex.add_conj (a j u * (starRingEnd ℂ) (a j u'))
    rw [map_mul, Complex.conj_conj] at h1
    rw [Complex.ofReal_mul, ← h1]; ring
  have hq : ∀ y : L → ℂ, 1 / 2 * ∑ u, y u * ∑ u', (H u u' : ℂ) * y u' = ∑ j, (c j : ℂ) * (X j y * X' j y) := by
    intro y
    have h1 : ∀ j, X j y * X' j y = 1 / 2 * ∑ u, ∑ u', y u * (a j u * (starRingEnd ℂ) (a j u') + a j u' * (starRingEnd ℂ) (a j u)) * y u' := by
      intro j
      have e1 : X j y * X' j y = ∑ u, ∑ u', y u * (a j u * (starRingEnd ℂ) (a j u')) * y u' := by
        rw [lin_basis (X j) y, lin_basis (X' j) y, sum_mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun u' _ => by rw [ha']; ring
      have e2 : X j y * X' j y = ∑ u, ∑ u', y u * (a j u' * (starRingEnd ℂ) (a j u)) * y u' := by
        rw [e1, sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun u' _ => by ring
      have e3 : ∑ u, ∑ u', y u * (a j u * (starRingEnd ℂ) (a j u') + a j u' * (starRingEnd ℂ) (a j u)) * y u' = X j y * X' j y + X j y * X' j y := by
        conv_rhs => rw [e2]
        nth_rewrite 1 [← e2]
        rw [e1, ← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun u' _ => by ring
      rw [e3]; ring
    have h2 : ∑ j, (c j : ℂ) * (X j y * X' j y) = ∑ j, (c j : ℂ) * (1 / 2 * ∑ u, ∑ u', y u * (a j u * (starRingEnd ℂ) (a j u') + a j u' * (starRingEnd ℂ) (a j u)) * y u') :=
      sum_congr rfl fun j _ => by rw [h1 j]
    rw [h2]
    simp only [mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    rw [hH, sum_mul, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  refine ⟨H, ?_, hq, ?_, ?_⟩
  · ext u u'
    show ∑ j, c j * (2 * (a j u' * (starRingEnd ℂ) (a j u)).re) = ∑ j, c j * (2 * (a j u * (starRingEnd ℂ) (a j u')).re)
    refine sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  · intro y
    have h1 := hq fun u => (y u : ℂ)
    have h2 : ∀ j, X j (fun u => (y u : ℂ)) * X' j (fun u => (y u : ℂ)) = ((‖X j (fun u => (y u : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [hr j _ fun u => Complex.ofReal_im _, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h2] at h1
    have h3 : ((1 / 2 * ∑ u, y u * ∑ u', H u u' * y u' : ℝ) : ℂ) = ((∑ j, c j * ‖X j (fun u => (y u : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; push_cast at h1; exact h1
    have h4 := Complex.ofReal_injective h3
    linarith
  · intro u u'
    show |∑ j, c j * (2 * (a j u * (starRingEnd ℂ) (a j u')).re)| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 := Complex.abs_re_le_norm (a j u * (starRingEnd ℂ) (a j u'))
    rw [norm_mul, RCLike.norm_conj] at h1
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (c j))
    linarith

/-! ## products of decaying functions -/

theorem conv {Q X : Type} [Fintype Q] [DecidableEq Q] [Fintype X] {d : Q → Q → ℕ} (hQ : Cubes Q d) (π : X → Q) (n : ℕ) (hn : ∀ q, (univ.filter fun x => π x = q).card ≤ n) {g : ℝ} (hg : 0 < g) (q q' : Q)
    {a : ℝ} (ha : 0 ≤ a) (f f' : X → ℝ) (h0 : ∀ x, 0 ≤ f' x) (hf : ∀ x, f x ≤ a * Real.exp (-g * (d (π x) q : ℝ))) (hf' : ∀ x, f' x ≤ a * Real.exp (-g * (d (π x) q' : ℝ))) :
    ∑ x, f x * f' x ≤ a ^ 2 * n * ToP.Ssh (g / 2) * Real.exp (-(g / 2) * (d q q' : ℝ)) := by
  have h1 : ∀ x, f x * f' x ≤ a ^ 2 * Real.exp (-(g / 2) * (d q q' : ℝ)) * Real.exp (-(g / 2) * (d q (π x) : ℝ)) := by
    intro x
    refine (mul_le_mul (hf x) (hf' x) (h0 x) (by positivity)).trans ?_
    have h2 : (d q q' : ℝ) ≤ d (π x) q + d (π x) q' := by
      have := hQ.tri q (π x) q'
      rw [hQ.symm q (π x)] at this; exact_mod_cast this
    have h3 : (d q (π x) : ℝ) = d (π x) q := by rw [hQ.symm]
    have h4 : (0 : ℝ) ≤ d (π x) q' := Nat.cast_nonneg _
    have h5 : -g * (d (π x) q : ℝ) + -g * (d (π x) q' : ℝ) ≤ -(g / 2) * (d q q' : ℝ) + -(g / 2) * (d q (π x) : ℝ) := by
      rw [h3]; nlinarith
    calc _ = a ^ 2 * Real.exp (-g * (d (π x) q : ℝ) + -g * (d (π x) q' : ℝ)) := by rw [Real.exp_add]; ring
      _ ≤ a ^ 2 * Real.exp (-(g / 2) * (d q q' : ℝ) + -(g / 2) * (d q (π x) : ℝ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [← mul_sum]
  have h2 := ToP.labels hQ (cb := π) (n₀ := n) (fun q => by convert hn q) (half_pos hg) q
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))

variable {M N : ℕ} [NeZero M]

theorem fib_card' (h : ℕ) (hh : h ≤ N) (y : Si (side M h)) : (univ.filter fun x : Si (side M N) => prj N h x = y).card = 125 ^ (N - h) := by
  exact_mod_cast fib_card h hh y

theorem fib_prod {ι : Type} [Fintype ι] (h : ℕ) (hh : h ≤ N) (y : Si (side M h)) : (univ.filter fun x : Si (side M N) × ι => prj N h x.1 = y).card = 125 ^ (N - h) * Fintype.card ι := by
  have h1 : (univ.filter fun x : Si (side M N) × ι => prj N h x.1 = y) = (univ.filter fun x : Si (side M N) => prj N h x = y) ×ˢ univ := by
    ext x; simp
  rw [h1, card_product, fib_card' h hh, card_univ]

theorem card_dir : Fintype.card HiggsIF.Dir2 = 3 := by decide

theorem ep_sq (p : Par M N) (h : ℕ) : p.ep h ^ 2 = p.e₀ ^ 2 * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
  unfold Par.ep
  have h1 : (Real.sqrt 5)⁻¹ ^ 2 = (1 / 5 : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, ← pow_mul, mul_comm (N - (h + 1)) 2, pow_mul, h1]

/-! ## the size of the parts of the form -/

theorem Mn_le {h : ℕ} (hh : h ≤ N) (φ : Sc M N) (y : Si (side M h)) (B : ℝ) (hB : ∀ x, prj N h x = y → ‖φ x‖ ≤ B) : ‖Mn N h φ y‖ ≤ B := by
  rw [Mn_eq φ h hh, norm_mul, norm_pow]
  have h1 : ‖∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), φ x‖ ≤ 125 ^ (N - h) * B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx => hB x (mem_filter.1 hx).2).trans ?_)
    rw [sum_const, nsmul_eq_mul, fib_card h hh]
  have h2 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_pow]; norm_num

theorem single_norm {L : Type} [Fintype L] [DecidableEq L] (u : L) : ‖(Pi.single u 1 : L → ℂ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => by
  by_cases hv : v = u
  · subst hv; rw [Pi.single_eq_same]; simp
  · rw [Pi.single_eq_of_ne hv]; simp

section onestep

variable {n : ℕ} [NeZero n]

theorem dsZ_dec {ε g : ℝ} (hε : 0 ≤ ε) (u : Lb n) (x : Si (5 * n)) : ‖dsZ ε (Pi.single u 1 : Lb n → ℂ) x‖ ≤ 6 * ε * Real.exp (-g * (dT x (cbL u) : ℝ)) := by
  by_cases hz : dsZ ε (Pi.single u 1 : Lb n → ℂ) x = 0
  · rw [hz, norm_zero]; positivity
  · rw [dsZ_supp ε _ u (fun v hv => Pi.single_eq_of_ne hv _) x hz, dT_self]
    have := dsZ_le hε (Pi.single u 1 : Lb n → ℂ) (cbL u)
    have h1 := mul_le_mul_of_nonneg_left (single_norm u) (by positivity : 0 ≤ 6 * ε)
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero]; linarith

theorem mn_dec {ε g : ℝ} (hε : 0 ≤ ε) (hg : 0 < g) (u : Lb n) (q : Si n) : ‖mn (fun x => dsZ ε (Pi.single u 1 : Lb n → ℂ) x) q‖ ≤ 6 * ε * Real.exp (4 * g) * Real.exp (-g * (dT (pt q 0) (cbL u) : ℝ)) := by
  by_cases hq : q = bl (cbL u)
  · have h1 : ‖mn (fun x => dsZ ε (Pi.single u 1 : Lb n → ℂ) x) q‖ ≤ 6 * ε := by
      unfold mn
      have h2 : ‖∑ t : Offs, dsZ ε (Pi.single u 1 : Lb n → ℂ) (pt q t)‖ ≤ 125 * (6 * ε) := by
        refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 6 * ε) fun t _ => ?_).trans ?_)
        · have := dsZ_le hε (Pi.single u 1 : Lb n → ℂ) (pt q t)
          have h1 := mul_le_mul_of_nonneg_left (single_norm u) (by positivity : 0 ≤ 6 * ε)
          linarith
        · rw [sum_const, card_univ, nsmul_eq_mul]
          have : (Fintype.card Offs : ℝ) = 125 := by exact_mod_cast card_offs
          rw [this]
      rw [norm_mul]
      have h3 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
      rw [h3]; linarith
    refine h1.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
    have h4 := dT_up (pt q 0) (cbL u)
    rw [AvP.bl_pt, hq, dT_self, ← hq] at h4
    have h5 : (dT (pt q 0) (cbL u) : ℝ) ≤ 4 := by exact_mod_cast h4
    nlinarith
  · have h1 : mn (fun x => dsZ ε (Pi.single u 1 : Lb n → ℂ) x) q = 0 := by
      unfold mn
      rw [sum_eq_zero fun t _ => ?_, mul_zero]
      by_contra hz
      have := dsZ_supp ε _ u (fun v hv => Pi.single_eq_of_ne hv _) _ hz
      exact hq (by rw [← this, AvP.bl_pt])
    rw [h1, norm_zero]; positivity

end onestep

theorem cur_dec {h : ℕ} {C g ε : ℝ} {φ φ' : Sc M N} {β : Bf M N} {u : Lb (side M h)} (H : Dec h C g ε φ φ' β u) (q : Pl (side M N)) :
    ‖cur β q‖ ≤ 2 * C * ε * (1 / 5 : ℝ) ^ (N - (h + 1)) * Real.exp (-g * (dT (prj N (h + 1) q.1) (cbL u) : ℝ)) := by
  have h1 := H.gα (q.1, q.2.1.2) q.2.1.1
  have h2 := H.gα (q.1, q.2.1.1) q.2.1.2
  have h3 : cur β q = (β (q.1 + ev _ q.2.1.1, q.2.1.2) - β (q.1, q.2.1.2)) - (β (q.1 + ev _ q.2.1.2, q.2.1.1) - β (q.1, q.2.1.1)) := by unfold cur; ring
  rw [h3]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

end

end VaP

end PaperLean

/-! # Part 11 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP
open NewLeanP5 (cd dT)

variable {M N : ℕ} [NeZero M]

/-! ## the linear forms of the quadratic form at the zero configuration -/

abbrev Jx (M N h : ℕ) := Bo (side M N) ⊕ Si (side M N) ⊕ Pl (side M N) ⊕ Si (side M (h + 1)) ⊕ Si (side M h)

def XX (h : ℕ) (L : Si (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (Lα : Bo (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (D : Si (side M (h + 1)) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) :
    Jx M N h → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ) :=
  Sum.elim (fun b => L (b.1 + ev _ b.2) - L b.1) (Sum.elim L (Sum.elim (fun q => Lα (q.1, q.2.1.1) + Lα (q.1 + ev _ q.2.1.1, q.2.1.2) - Lα (q.1 + ev _ q.2.1.2, q.2.1.1) - Lα (q.1, q.2.1.2))
    (Sum.elim (fun y => D y - (1 / 125 : ℂ) ^ (N - (h + 1)) • ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N (h + 1) x = y), L x) (fun q => (1 / 125 : ℂ) • ∑ t : Offs, D (pt (n := side M h) q t)))))

variable {h : ℕ} (L : Si (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (Lα : Bo (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (D : Si (side M (h + 1)) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ))

theorem XX1 (b : Bo (side M N)) (y : Lb (side M h) → ℂ) : XX h L Lα D (Sum.inl b) y = gr (fun x => L x y) b := rfl
theorem XX2 (x : Si (side M N)) (y : Lb (side M h) → ℂ) : XX h L Lα D (Sum.inr (Sum.inl x)) y = L x y := rfl
theorem XX3 (q : Pl (side M N)) (y : Lb (side M h) → ℂ) : XX h L Lα D (Sum.inr (Sum.inr (Sum.inl q))) y = cur (fun b => Lα b y) q := rfl
theorem XX4 (hh : h < N) (x : Si (side M (h + 1))) (y : Lb (side M h) → ℂ) : XX h L Lα D (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) y = D x y - Mn N (h + 1) (fun x => L x y) x := by
  rw [Mn_eq _ (h + 1) hh]
  show (D x - (1 / 125 : ℂ) ^ (N - (h + 1)) • ∑ x' ∈ univ.filter (fun x' : Si (side M N) => prj N (h + 1) x' = x), L x') y = _
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
theorem XX5 (q : Si (side M h)) (y : Lb (side M h) → ℂ) : XX h L Lα D (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))) y = mn (n := side M h) (fun x : Si (side M (h + 1)) => D x y) q := by
  show ((1 / 125 : ℂ) • ∑ t : Offs, D (pt (n := side M h) q t)) y = _
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]; rfl

/-- the coefficients. -/
def cc [LamR] (M N h : ℕ) (e₀ x₀ : ℝ) : Jx M N h → ℝ :=
  Sum.elim (fun _ => (e₀ ^ 2)⁻¹ * (1 / 2)) (Sum.elim (fun _ => -((e₀ ^ 2)⁻¹ * (2 * lamR * x₀ ^ 2))) (Sum.elim (fun _ => (e₀ ^ 2)⁻¹ * (1 / 2)) (Sum.elim (fun _ => (e₀ ^ 2)⁻¹ * (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1))))
    (fun _ => (e₀ ^ 2)⁻¹ * 5 ^ (N - h)))))

theorem sumJ {E : Type} [AddCommMonoid E] (f : Jx M N h → E) : ∑ j, f j = ∑ b, f (Sum.inl b) + (∑ x, f (Sum.inr (Sum.inl x)) + (∑ q, f (Sum.inr (Sum.inr (Sum.inl q))) +
    (∑ y, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) + ∑ q, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))) := by
  simp only [Fintype.sum_sum_type]

theorem Qf_eq [LamR] (hh : h < N) (e₀ x₀ : ℝ) (L' : Si (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (D' : Si (side M (h + 1)) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (y : Lb (side M h) → ℂ) :
    ∑ j, (cc M N h e₀ x₀ j : ℂ) * (XX h L Lα D j y * XX h L' Lα D' j y) =
      ((e₀ ^ 2)⁻¹ : ℝ) * Qf h x₀ (fun x => L x y) (fun x => L' x y) (fun b => Lα b y) (fun x => D x y) (fun x => D' x y) := by
  rw [sumJ]
  simp only [XX1, XX2, XX3, XX4 _ _ _ hh, XX5, cc, Sum.elim_inl, Sum.elim_inr, ← mul_sum]
  unfold Qf
  push_cast; ring

/-! ## the entries -/

section entries

variable {C g ε e₀ x₀ : ℝ}

/-- the constant of the entries. -/
def Wc (C g : ℝ) : ℝ := 2 * ((3 / 2 * C ^ 2 + C ^ 2 / 4 + 6 * C ^ 2 + (6 + C) ^ 2 + 180 * Real.exp (8 * g)) * ToP.Ssh (g / 2))

theorem entry [LamR] (hh : h < N) (hg : 0 < g) (hC : 0 ≤ C) (he : 0 < e₀) (hε : 0 < ε) (hε2 : ε ^ 2 = e₀ ^ 2 * (1 / 5 : ℝ) ^ (N - (h + 1))) (hx0 : 0 ≤ x₀) (hx : lamHi * (x₀ * 5 ^ (N - (h + 1))) ≤ 1)
    (L' : Si (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (hD : ∀ x, D x = dZ (n := side M h) ε x)
    (hdec : ∀ u : Lb (side M h), Dec h C g ε (fun x => L x (Pi.single u 1)) (fun x => L' x (Pi.single u 1)) (fun b => Lα b (Pi.single u 1)) u) (u u' : Lb (side M h)) :
    2 * ∑ j, |cc M N h e₀ x₀ j| * (‖XX h L Lα D j (Pi.single u 1)‖ * ‖XX h L Lα D j (Pi.single u' 1)‖) ≤ Wc C g * Real.exp (-(g / 2) * (dT (cbL u) (cbL u') : ℝ)) := by
  set κ := N - (h + 1) with hκ
  have hNh : N - h = κ + 1 := by omega
  set t : ℝ := (1 / 5 : ℝ) ^ κ with ht
  set f : ℝ := (5 : ℝ) ^ κ with hf
  have ht0 : 0 < t := by positivity
  have hf0 : 0 < f := by positivity
  have htf : t * f = 1 := by rw [ht, hf, ← mul_pow]; norm_num
  have hS := ToP.Ssh_nonneg (g / 2)
  set S := ToP.Ssh (g / 2) with hSd
  have hQ := cubesT (side M (h + 1))
  have hE : (e₀ ^ 2)⁻¹ * ε ^ 2 = t := by rw [hε2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hEi : 0 < (e₀ ^ 2)⁻¹ := by positivity
  set X := Real.exp (-(g / 2) * (dT (cbL u) (cbL u') : ℝ)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have f3 : ((125 ^ κ : ℕ) : ℝ) = f ^ 3 := by
    rw [hf]; push_cast; rw [← pow_mul, mul_comm κ 3, pow_mul]; norm_num
  have htf3 : t ^ 3 * f ^ 3 = 1 := by rw [← mul_pow, htf, one_pow]
  -- the five parts
  have s1 := conv hQ (fun b : Bo (side M N) => prj N (h + 1) b.1) (125 ^ κ * 3) (fun q => by rw [fib_prod (h + 1) hh q, Fintype.card_fin]) hg (cbL u) (cbL u')
    (a := C * ε * t) (by positivity) (fun b => ‖gr (fun x => L x (Pi.single u 1)) b‖) (fun b => ‖gr (fun x => L x (Pi.single u' 1)) b‖) (fun _ => norm_nonneg _) (hdec u).gψ (hdec u').gψ
  have s2 := conv hQ (fun x : Si (side M N) => prj N (h + 1) x) (125 ^ κ) (fun q => (fib_card' (h + 1) hh q).le) hg (cbL u) (cbL u')
    (a := C * ε) (by positivity) (fun x => ‖L x (Pi.single u 1)‖) (fun x => ‖L x (Pi.single u' 1)‖) (fun _ => norm_nonneg _) (hdec u).ψ (hdec u').ψ
  have s3 := conv hQ (fun q : Pl (side M N) => prj N (h + 1) q.1) (125 ^ κ * 3) (fun q => by rw [fib_prod (h + 1) hh q, card_dir]) hg (cbL u) (cbL u')
    (a := 2 * C * ε * t) (by positivity) (fun q => ‖cur (fun b => Lα b (Pi.single u 1)) q‖) (fun q => ‖cur (fun b => Lα b (Pi.single u' 1)) q‖) (fun _ => norm_nonneg _) (cur_dec (hdec u)) (cur_dec (hdec u'))
  have d4 : ∀ (v : Lb (side M h)) (x : Si (side M (h + 1))), ‖D x (Pi.single v 1) - Mn N (h + 1) (fun x => L x (Pi.single v 1)) x‖ ≤ (6 + C) * ε * Real.exp (-g * (dT x (cbL v) : ℝ)) := by
    intro v x
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖D x (Pi.single v 1)‖ ≤ 6 * ε * Real.exp (-g * (dT x (cbL v) : ℝ)) := by
      rw [hD]; exact dsZ_dec (n := side M h) hε.le v x
    have h2 := Mn_le (M := M) hh (fun x => L x (Pi.single v 1)) x (C * ε * Real.exp (-g * (dT x (cbL v) : ℝ))) fun x' hx' => by
      have := (hdec v).ψ x'; rw [hx'] at this; exact this
    linarith
  have s4 := conv hQ (fun x : Si (side M (h + 1)) => x) 1 (fun q => card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) hg (cbL u) (cbL u')
    (a := (6 + C) * ε) (by positivity) (fun x => ‖D x (Pi.single u 1) - Mn N (h + 1) (fun x => L x (Pi.single u 1)) x‖) (fun x => ‖D x (Pi.single u' 1) - Mn N (h + 1) (fun x => L x (Pi.single u' 1)) x‖)
      (fun _ => norm_nonneg _) (d4 u) (d4 u')
  have d5 : ∀ (v : Lb (side M h)) (q : Si (side M h)), ‖mn (n := side M h) (fun x => D x (Pi.single v 1)) q‖ ≤ 6 * ε * Real.exp (4 * g) * Real.exp (-g * (dT (pt (n := side M h) q 0) (cbL v) : ℝ)) := by
    intro v q
    simp only [hD]; exact mn_dec (n := side M h) hε.le hg v q
  have s5 := conv hQ (fun q : Si (side M h) => pt (n := side M h) q 0) 1 (fun q => by
      refine card_le_one.2 fun a ha b hb => ?_
      have h1 : pt (n := side M h) a 0 = pt (n := side M h) b 0 := (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
      rw [← AvP.bl_pt a 0, h1, AvP.bl_pt]) hg (cbL u) (cbL u')
    (a := 6 * ε * Real.exp (4 * g)) (by positivity) (fun q => ‖mn (n := side M h) (fun x => D x (Pi.single u 1)) q‖) (fun q => ‖mn (n := side M h) (fun x => D x (Pi.single u' 1)) q‖)
      (fun _ => norm_nonneg _) (d5 u) (d5 u')
  rw [sumJ]
  have hp0 : 0 ≤ pin κ ∧ pin κ ≤ 2 := by
    rcases Nat.eq_zero_or_pos κ with h0 | h0
    · rw [h0, EnG.pin_zero]; norm_num
    · obtain ⟨κ', hκ'⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
      rw [hκ']; have := pin_ge κ'; exact ⟨by linarith [this.1], this.2⟩
  simp only [XX1, XX2, XX3, XX4 _ _ _ hh, XX5, cc, Sum.elim_inl, Sum.elim_inr, ← mul_sum]
  rw [hNh, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (e₀ ^ 2)⁻¹ * (1 / 2)), abs_of_nonneg (by positivity : 0 ≤ (e₀ ^ 2)⁻¹ * (2 * lamR * x₀ ^ 2)),
    abs_of_nonneg (by have := hp0.1; positivity : 0 ≤ (e₀ ^ 2)⁻¹ * (pin κ / 2 * f)), abs_of_nonneg (by positivity : 0 ≤ (e₀ ^ 2)⁻¹ * 5 ^ (κ + 1))]
  have r1 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ (e₀ ^ 2)⁻¹ * (1 / 2))
  have r2 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ (e₀ ^ 2)⁻¹ * (2 * lamR * x₀ ^ 2))
  have r3 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ (e₀ ^ 2)⁻¹ * (1 / 2))
  have r4 := mul_le_mul_of_nonneg_left s4 (by have := hp0.1; positivity : 0 ≤ (e₀ ^ 2)⁻¹ * (pin κ / 2 * f))
  have r5 := mul_le_mul_of_nonneg_left s5 (by positivity : 0 ≤ (e₀ ^ 2)⁻¹ * (5 : ℝ) ^ (κ + 1))
  have q1 : (e₀ ^ 2)⁻¹ * (1 / 2) * ((C * ε * t) ^ 2 * ((125 ^ κ * 3 : ℕ) : ℝ) * S * X) = 3 / 2 * C ^ 2 * S * X := by
    rw [Nat.cast_mul, f3]; push_cast
    linear_combination (3 / 2 * C ^ 2 * S * X * t ^ 2 * f ^ 3) * hE + (3 / 2 * C ^ 2 * S * X) * htf3
  have q2 : (e₀ ^ 2)⁻¹ * (2 * lamR * x₀ ^ 2) * ((C * ε) ^ 2 * ((125 ^ κ : ℕ) : ℝ) * S * X) ≤ C ^ 2 / 4 * S * X := by
    rw [f3]
    have e1 : (e₀ ^ 2)⁻¹ * (2 * lamR * x₀ ^ 2) * ((C * ε) ^ 2 * f ^ 3 * S * X) = (C ^ 2 / 4 * S * X) * (8 * lamR * (x₀ * f) ^ 2) := by
      linear_combination (2 * lamR * x₀ ^ 2 * C ^ 2 * f ^ 3 * S * X) * hE + (2 * lamR * x₀ ^ 2 * C ^ 2 * f ^ 2 * S * X) * htf
    rw [e1]
    have a1 : 8 * lamR ≤ lamHi ^ 2 := le_lamHi.trans (by nlinarith [one_le_lamHi])
    have a2 : (lamHi * (x₀ * f)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hx
    have a3 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (x₀ * f))
    exact mul_le_of_le_one_right (by positivity) (a3.trans (by rw [← mul_pow]; exact a2))
  have q3 : (e₀ ^ 2)⁻¹ * (1 / 2) * ((2 * C * ε * t) ^ 2 * ((125 ^ κ * 3 : ℕ) : ℝ) * S * X) = 6 * C ^ 2 * S * X := by
    rw [Nat.cast_mul, f3]; push_cast
    linear_combination (6 * C ^ 2 * S * X * t ^ 2 * f ^ 3) * hE + (6 * C ^ 2 * S * X) * htf3
  have q4 : (e₀ ^ 2)⁻¹ * (pin κ / 2 * f) * (((6 + C) * ε) ^ 2 * ((1 : ℕ) : ℝ) * S * X) ≤ (6 + C) ^ 2 * S * X := by
    have e1 : (e₀ ^ 2)⁻¹ * (pin κ / 2 * f) * (((6 + C) * ε) ^ 2 * ((1 : ℕ) : ℝ) * S * X) = ((6 + C) ^ 2 * S * X) * (pin κ / 2) := by
      push_cast
      linear_combination (pin κ / 2 * f * (6 + C) ^ 2 * S * X) * hE + (pin κ / 2 * (6 + C) ^ 2 * S * X) * htf
    rw [e1]
    exact mul_le_of_le_one_right (by positivity) (by linarith [hp0.2])
  have q5 : (e₀ ^ 2)⁻¹ * (5 : ℝ) ^ (κ + 1) * ((6 * ε * Real.exp (4 * g)) ^ 2 * ((1 : ℕ) : ℝ) * S * X) = 180 * Real.exp (8 * g) * S * X := by
    have e1 : Real.exp (8 * g) = Real.exp (4 * g) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, pow_succ (5 : ℝ) κ]; push_cast
    linear_combination (180 * f * Real.exp (4 * g) ^ 2 * S * X) * hE + (180 * Real.exp (4 * g) ^ 2 * S * X) * htf
  have hW : Wc C g * X = 2 * (3 / 2 * C ^ 2 * S * X + (C ^ 2 / 4 * S * X + (6 * C ^ 2 * S * X + ((6 + C) ^ 2 * S * X + 180 * Real.exp (8 * g) * S * X)))) := by
    unfold Wc; ring
  rw [hW]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact add_le_add (r1.trans q1.le) (add_le_add (r2.trans q2) (add_le_add (r3.trans q3.le) (add_le_add (r4.trans q4) (r5.trans q5.le))))

end entries

/-! ## the floor -/

theorem floorQ [LamR] (hh : h < N) {e₀ x₀ ε cf : ℝ} (he : 0 < e₀) (hε : 0 < ε) (hε2 : ε ^ 2 = e₀ ^ 2 * (1 / 5 : ℝ) ^ (N - (h + 1))) (hx0 : 0 ≤ x₀) (hx : lamHi * (x₀ * 5 ^ (N - (h + 1))) ≤ 1 / 20000) (hcf : 0 < cf)
    (hcf2 : ∀ (n : ℕ) [NeZero n] (A : Bo (5 * n) → ℂ), qbar A = 0 → (∀ b ∈ treeB n, A b = 0) → cf * ∑ b, ‖A b‖ ^ 2 ≤ ∑ q, ‖cur A q‖ ^ 2) (hD : ∀ x, D x = dZ (n := side M h) ε x) (y : Lb (side M h) → ℝ)
    (hQ : Qb N (h + 1) (fun b => Lα b fun u => (y u : ℂ)) = fun b => dsB (n := side M h) ε (fun u => (y u : ℂ)) b)
    (htop : h + 1 = N → ∀ x : Si (side M N), L x (fun u => (y u : ℂ)) = dsZ (n := side M h) ε (fun u => (y u : ℂ)) (prj N (h + 1) x)) :
    min (2 / 10 ^ 9) (cf / 50) * (∑ u, y u * y u) ≤ 2 * ∑ j, cc M N h e₀ x₀ j * ‖XX h L Lα D j (fun u => (y u : ℂ))‖ ^ 2 := by
  set Y : Lb (side M h) → ℂ := fun u => (y u : ℂ) with hY
  set κ := N - (h + 1) with hκ
  set t : ℝ := (1 / 5 : ℝ) ^ κ with ht
  set f : ℝ := (5 : ℝ) ^ κ with hf
  have ht0 : 0 < t := by positivity
  have hf0 : 0 < f := by positivity
  have htf : t * f = 1 := by rw [ht, hf, ← mul_pow]; norm_num
  have hEi : 0 < (e₀ ^ 2)⁻¹ := by positivity
  have hE : (e₀ ^ 2)⁻¹ * ε ^ 2 = t := by rw [hε2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- the scalar part
  have hr0 : 0 ≤ Real.sqrt (8 * lamR) := Real.sqrt_nonneg _
  have hr1 : Real.sqrt (8 * lamR) ≤ lamHi := Real.sqrt_le_iff.2 ⟨lamHi_pos.le, le_lamHi.trans (by nlinarith [one_le_lamHi])⟩
  have hr2 : (Real.sqrt (8 * lamR) * x₀) ^ 2 / 4 = 2 * lamR * x₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have a1 := floorS hh (Real.sqrt (8 * lamR) * x₀) (mul_nonneg hr0 hx0) (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hr1 (by positivity)).trans hx) (fun x => L x Y) (fun x => D x Y) (fun hN => by
    subst hN
    rw [Mn_self]
    funext x
    rw [htop rfl x, prj_self, hD]; rfl)
  rw [hr2] at a1
  -- the gauge part
  have a2 := EnG.cur_Qb_sum (fun b => Lα b Y) κ (h + 1) rfl hh
  rw [hQ] at a2
  have a3 : cf * ∑ b : Bo (5 * side M h), ‖dsB (n := side M h) ε Y b‖ ^ 2 ≤ ∑ q : Pl (5 * side M h), ‖cur (fun b => dsB (n := side M h) ε Y b) q‖ ^ 2 := by
    refine hcf2 (side M h) (fun b => dsB (n := side M h) ε Y b) ?_ fun b hb => dsB_tree (n := side M h) _ _ b hb
    refine ((qbarL (side M h)).map_smul (ε : ℂ) (extB fun b => Y (Sum.inr b))).trans ?_
    rw [show qbarL (side M h) (extB fun b => Y (Sum.inr b)) = 0 from ((flucCoord (side M h)).1 _).1, smul_zero]
  have a4 := (flucCoord (side M h)).2.2.2.1 fun b => Y (Sum.inr b)
  have a5 : ∑ b : Bo (5 * side M h), ‖dsB (n := side M h) ε Y b‖ ^ 2 = ε ^ 2 * ∑ b, ‖extB (fun b => Y (Sum.inr b)) b‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold dsB
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have a6 : ∑ b : frB (side M h), ‖Y (Sum.inr b)‖ ^ 2 = ∑ b, y (Sum.inr b) * y (Sum.inr b) := by
    refine sum_congr rfl fun b _ => ?_
    simp only [hY]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have a7 : ∑ x, ‖D x Y‖ ^ 2 = ε ^ 2 * ∑ p : Si (5 * side M h) × Fin 2, y (Sum.inl p) * y (Sum.inl p) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hD, Fin.sum_univ_two]
    show ‖dsZ (n := side M h) ε Y x‖ ^ 2 = _
    unfold dsZ
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hε.le, mul_comm Complex.I]
    simp only [hY]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; ring
  rw [a6] at a4
  rw [a7] at a1
  rw [a5] at a3
  have hsum : ∑ u, y u * y u = ∑ p : Si (5 * side M h) × Fin 2, y (Sum.inl p) * y (Sum.inl p) + ∑ b, y (Sum.inr b) * y (Sum.inr b) := Fintype.sum_sum_type _
  set Ys := ∑ p : Si (5 * side M h) × Fin 2, y (Sum.inl p) * y (Sum.inl p) with hYs
  set Yb := ∑ b, y (Sum.inr b) * y (Sum.inr b) with hYb
  have hYs0 : 0 ≤ Ys := sum_nonneg fun _ _ => mul_self_nonneg _
  have hYb0 : 0 ≤ Yb := sum_nonneg fun _ _ => mul_self_nonneg _
  set EB := ∑ b, ‖extB (fun b => Y (Sum.inr b)) b‖ ^ 2 with hEB
  set Gb := ∑ q, ‖cur (fun b => Lα b Y) q‖ ^ 2 with hGb
  have a8 : cf * (ε ^ 2 * EB) ≤ t * Gb := a3.trans a2
  rw [sumJ]
  simp only [XX1, XX2, XX3, XX4 _ _ _ hh, XX5, cc, Sum.elim_inl, Sum.elim_inr, ← mul_sum]
  rw [hsum]
  have b1 := mul_le_mul_of_nonneg_left a1 hEi.le
  have b2 : (e₀ ^ 2)⁻¹ * (1 / 10 ^ 9 * f * (ε ^ 2 * Ys)) = 1 / 10 ^ 9 * Ys := by
    linear_combination (1 / 10 ^ 9 * f * Ys) * hE + (1 / 10 ^ 9 * Ys) * htf
  rw [b2] at b1
  have b3 : cf / 50 * Yb ≤ (e₀ ^ 2)⁻¹ * Gb := by
    have c1 : cf / 50 * Yb ≤ cf * EB := by
      have := mul_le_mul_of_nonneg_left a4 hcf.le; linarith
    have c2 := mul_le_mul_of_nonneg_left a8 (by positivity : 0 ≤ (e₀ ^ 2)⁻¹ * f)
    have c3 : (e₀ ^ 2)⁻¹ * f * (cf * (ε ^ 2 * EB)) = cf * EB := by linear_combination (f * cf * EB) * hE + (cf * EB) * htf
    have c4 : (e₀ ^ 2)⁻¹ * f * (t * Gb) = (e₀ ^ 2)⁻¹ * Gb := by linear_combination ((e₀ ^ 2)⁻¹ * Gb) * htf
    rw [c3, c4] at c2
    exact c1.trans c2
  have b4 : min (2 / 10 ^ 9) (cf / 50) * (Ys + Yb) ≤ 2 / 10 ^ 9 * Ys + cf / 50 * Yb := by
    have c1 := mul_le_mul_of_nonneg_right (min_le_left (2 / 10 ^ 9 : ℝ) (cf / 50)) hYs0
    have c2 := mul_le_mul_of_nonneg_right (min_le_right (2 / 10 ^ 9 : ℝ) (cf / 50)) hYb0
    rw [mul_add]; exact add_le_add c1 c2
  refine b4.trans ?_
  linarith

end

end VaP

end PaperLean

/-! # Part 12 -/

namespace PaperLean

namespace VaP

noncomputable section

attribute [local implicit_reducible] side

open AlP
open NewLeanP5 (cd dT)

variable {M N : ℕ} [NeZero M]

theorem conj_im {z : ℂ} (h : z.im = 0) : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.2 h

theorem conj_125 : (starRingEnd ℂ) (1 / 125 : ℂ) = 1 / 125 := by
  rw [show (1 / 125 : ℂ) = ((1 / 125 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]

/-- the real structure of the linear forms. -/
theorem XX_real {h : ℕ} (hh : h < N) (L L' : Si (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (Lα : Bo (side M N) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ)) (D D' : Si (side M (h + 1)) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ))
    (y : Lb (side M h) → ℂ) (h1 : ∀ x, L' x y = (starRingEnd ℂ) (L x y)) (h2 : ∀ b, (starRingEnd ℂ) (Lα b y) = Lα b y) (h3 : ∀ x, D' x y = (starRingEnd ℂ) (D x y)) (j : Jx M N h) :
    XX h L' Lα D' j y = (starRingEnd ℂ) (XX h L Lα D j y) := by
  rcases j with b | x | q | x | q
  · rw [XX1, XX1]; simp only [gr, h1, map_sub]
  · rw [XX2, XX2, h1]
  · rw [XX3, XX3]; simp only [cur, map_sub, map_add, h2]
  · rw [XX4 _ _ _ hh, XX4 _ _ _ hh, Mn_eq _ (h + 1) hh, Mn_eq _ (h + 1) hh, map_sub, map_mul, map_pow, map_sum, h3, conj_125]
    simp only [h1]
  · rw [XX5, XX5]
    simp only [mn, h3, map_mul, map_sum, conj_125]

/-- the ceiling. -/
theorem ceil {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] {d : Q → Q → ℕ} (hQ : Cubes Q d) (cb : L → Q) (hn : ∀ q, (univ.filter fun u => cb u = q).card ≤ 5) {ν W : ℝ} (hν : 0 < ν) (hW : 0 ≤ W)
    (H : Matrix L L ℝ) (hH : ∀ u u', |H u u'| ≤ W * Real.exp (-ν * (d (cb u) (cb u') : ℝ))) (y : L → ℝ) :
    ∑ u, y u * ∑ u', H u u' * y u' ≤ W * (5 * ToP.Ssh ν) * ∑ u, y u * y u := by
  have h1 : ∀ u, ∑ u', W * Real.exp (-ν * (d (cb u) (cb u') : ℝ)) ≤ W * (5 * ToP.Ssh ν) := by
    intro u
    rw [← mul_sum]
    have := ToP.labels hQ (cb := cb) (n₀ := 5) (fun q => by convert hn q) hν (cb u)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hW
  have h2 := ToP.schur (-H) (fun u u' => W * Real.exp (-ν * (d (cb u) (cb u') : ℝ))) (W * (5 * ToP.Ssh ν)) (fun u u' => by rw [Matrix.neg_apply, abs_neg]; exact hH u u') h1
    (fun u' => by
      refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) (h1 u')
      rw [hQ.symm (cb u) (cb u')]) y
  have h3 : dotProduct y (Matrix.mulVec (-H) y) = -∑ u, y u * ∑ u', H u u' * y u' := by
    rw [Matrix.neg_mulVec, dotProduct_neg]; rfl
  rw [h3] at h2
  have h4 : dotProduct y y = ∑ u, y u * y u := rfl
  rw [h4] at h2
  linarith

end

end VaP

open VaP AlP in
/-- **the vacuum form.** -/
theorem vacForm [LamR] : VacForm := by
  intro δ Mc g k _ _ hg _ f1 f3 ho
  obtain ⟨cf, hcf, hcf2⟩ := curvFloor.2
  have hCm := k.Cm_le
  set C : ℝ := 12 * k.Cm * Real.exp (11 * g) with hC
  have hC0 : 0 ≤ C := by positivity
  have hS0 := ToP.Ssh_nonneg (g / 2)
  have hW0 : 0 ≤ Wc C g := by unfold Wc; positivity
  have hcs1 : (0 : ℝ) < min k.c₂ (1 / 20000) := lt_min k.c₂_pos (by norm_num)
  have hCH1 : Wc C g ≤ Wc C g * (5 * ToP.Ssh (g / 2)) + Wc C g + 1 := by nlinarith [mul_nonneg hW0 hS0]
  have hCH2 : Wc C g * (5 * ToP.Ssh (g / 2)) ≤ Wc C g * (5 * ToP.Ssh (g / 2)) + Wc C g + 1 := by linarith
  refine ⟨min (2 / 10 ^ 9) (cf / 50), Wc C g * (5 * ToP.Ssh (g / 2)) + Wc C g + 1, g / 2, min k.c₂ (1 / 20000), lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num),
    by nlinarith [mul_nonneg hW0 hS0], half_pos hg, hcs1, min_le_left _ _, ?_⟩
  intro M N h _ hh p P₀ hp
  obtain rfl := hp.hδ
  obtain rfl := hp.hMc
  have hx00 : p.x₀ * 5 ^ (N - (h + 1)) ≤ min k.c₂ (1 / 20000) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hp.x_nonneg) hp.x_le
  have hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂ := hx00.trans (min_le_left _ _)
  have hx' : lamHi * (p.x₀ * 5 ^ (N - (h + 1))) ≤ 1 / 20000 := by have := k.lam_le₂ hx; linarith
  have he := hp.e_pos
  have hε := ep_pos p h he
  have hε2 := ep_sq p h
  obtain ⟨ρ, hρ, hfam, Lψ, Lψ', Lα, hL⟩ := fam hg.le p hp.hc₀ f1 f3 ho hp.div hh he hp.x_nonneg hx (crit0 p hh) (fbd_zero (h + 1) (by linarith [k.c₀_pos]))
  obtain ⟨ρr, hρr, hreal⟩ := dsp_real hg p hp.hc₀ f1 hp.div hh he hp.x_nonneg hx
  have hCv : ∀ y : Lb (side M h) → ℂ, Cv (fun r => p.dsp h ⟨0, 0, 0⟩ (fun u => r * y u)) (fun x => Lψ x y) (fun x => Lψ' x y) (fun b => Lα b y) := fun y => ⟨(hL y).1, (hL y).2.1, (hL y).2.2⟩
  have hdz : p.dsp h (⟨0, 0, 0⟩ : FF M N) 0 = ⟨0, 0, 0⟩ := dsp_zero p hp.hc₀ f1 hp.div hh hp.x_nonneg hx (crit0 p hh) (fbd_zero (h + 1) k.c₀_pos.le)
  have hG0 : ∀ y : Lb (side M h) → ℂ, p.dsp h (⟨0, 0, 0⟩ : FF M N) (fun u => (0 : ℂ) * y u) = ⟨0, 0, 0⟩ := fun y => by
    have : (fun u => (0 : ℂ) * y u) = 0 := by funext u; simp
    rw [this]; exact hdz
  set ε := p.ep h with hεd
  let D : Si (side M (h + 1)) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ) := fun x => dZ (n := side M h) ε x
  let D' : Si (side M (h + 1)) → ((Lb (side M h) → ℂ) →ₗ[ℂ] ℂ) := fun x => dZ' (n := side M h) ε x
  -- the data along a ray
  have hcr : ∀ y : Lb (side M h) → ℂ, ‖y‖ < ρ → Crit p.K (h + 1) p.x₀ (p.dsp h ⟨0, 0, 0⟩ y) (fun x => D x y) (fun x => D' x y) (fun b => dsB (n := side M h) ε y b) := by
    intro y hy
    have h1 := (hfam y hy).1
    have a1 : (fun x : Si (side M (h + 1)) => (⟨0, 0, 0⟩ : FF M N).dat (h + 1) p.x₀ x + dsZ (n := side M h) ε y x) = fun x : Si (side M (h + 1)) => D x y := by
      funext x; rw [(dat_zero p hh).1]; exact zero_add _
    have a2 : (fun x : Si (side M (h + 1)) => (⟨0, 0, 0⟩ : FF M N).dat' (h + 1) p.x₀ x + dsZ' (n := side M h) ε y x) = fun x : Si (side M (h + 1)) => D' x y := by
      funext x; rw [(dat_zero p hh).2]; exact zero_add _
    have a3 : (fun b : Bo (side M (h + 1)) => Qb N (h + 1) (⟨0, 0, 0⟩ : FF M N).α b + dsB (n := side M h) ε y b) = fun b : Bo (side M (h + 1)) => dsB (n := side M h) ε y b := by
      funext x
      have : Qb N (h + 1) (⟨0, 0, 0⟩ : FF M N).α = 0 := Qb_zero hh
      rw [this]; exact zero_add _
    rw [a1, a2, a3] at h1
    exact h1
  -- reality
  have hrl : ∀ y : Lb (side M h) → ℂ, (∀ u, (y u).im = 0) → (∀ x, Lψ' x y = (starRingEnd ℂ) (Lψ x y)) ∧ (∀ b, (starRingEnd ℂ) (Lα b y) = Lα b y) := by
    intro y hy
    obtain ⟨ρ', hρ', hray⟩ := small_ray y hρr
    have h1 : ∀ r : ℝ, |r| < ρ' → (p.dsp h (⟨0, 0, 0⟩ : FF M N) fun u => (r : ℂ) * y u).Real := fun r hr =>
      hreal _ (fun v => by rw [Complex.im_ofReal_mul, hy, mul_zero]) (hray _ (by rw [Complex.norm_real]; exact hr))
    exact ⟨fun x => deriv_real ((hCv y).ψ x) ((hCv y).ψ' x) hρ' fun r hr => (h1 r hr).1 x,
      fun b => (deriv_real ((hCv y).α b) ((hCv y).α b) hρ' fun r hr => (conj_im ((h1 r hr).2 b)).symm).symm⟩
  have hDr : ∀ y : Lb (side M h) → ℂ, (∀ u, (y u).im = 0) → ∀ x, D' x y = (starRingEnd ℂ) (D x y) := by
    intro y hy x
    have h1 : ∀ v, (starRingEnd ℂ) (y v) = y v := fun v => conj_im (hy v)
    show dsZ' (n := side M h) ε y x = (starRingEnd ℂ) (dsZ (n := side M h) ε y x)
    simp only [dsZ, dsZ', map_mul, map_add, h1, Complex.conj_I, Complex.conj_ofReal]; ring
  obtain ⟨H, hH1, hH2, hH3, hH4⟩ := gram (XX h Lψ Lα D) (XX h Lψ' Lα D') (cc M N h p.e₀ p.x₀)
    fun j y hy => XX_real hh Lψ Lψ' Lα D D' y (hrl y hy).1 (hrl y hy).2 (hDr y hy) j
  have hdec : ∀ u : Lb (side M h), Dec h C g ε (fun x => Lψ x (Pi.single u 1)) (fun x => Lψ' x (Pi.single u 1)) (fun b => Lα b (Pi.single u 1)) u := fun u =>
    decay2 hg p hp.hc₀ f1 hp.div hh he hp.x_nonneg hx u (hCv (Pi.single u 1))
  have hent : ∀ u u', |H u u'| ≤ Wc C g * Real.exp (-(g / 2) * (NewLeanP5.dT (cbL u) (cbL u') : ℝ)) := fun u u' =>
    (hH4 u u').trans (entry Lψ Lα D hh hg hC0 he hε hε2 hp.x_nonneg (hx'.trans (by norm_num)) Lψ' (fun _ => rfl) hdec u u')
  refine ⟨H, hH1, fun y => ?_, fun y => ?_, fun u u' => ?_, fun y => ?_⟩
  · -- the floor
    rw [hH3]
    obtain ⟨ρ', hρ', hray⟩ := small_ray (fun u => (y u : ℂ)) hρ
    refine floorQ Lψ Lα D hh he hε hε2 hp.x_nonneg hx' hcf hcf2 (fun _ => rfl) y ?_ fun hN x => ?_
    · exact Qb_deriv p hh ⟨0, 0, 0⟩ (fun u => (y u : ℂ)) hρ' (fun r hr => (hfam _ (hray r hr)).1.avg) (hL fun u => (y u : ℂ)).2.2
    · have h1 : HasDerivAt (fun r : ℂ => r * dsZ (n := side M h) ε (fun u => (y u : ℂ)) (prj N (h + 1) x)) (dsZ (n := side M h) ε (fun u => (y u : ℂ)) (prj N (h + 1) x)) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const (dsZ (n := side M h) ε (fun u => (y u : ℂ)) (prj N (h + 1) x))
      refine ((hL fun u => (y u : ℂ)).1 x).unique (h1.congr_of_eventuallyEq ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ'] with r hr
      have h2 := ((hcr _ (hray r (mem_ball_zero_iff.1 hr))).top hN x).1
      rw [← h2]
      exact dsZ_mul (n := side M h) ε r (fun u => (y u : ℂ)) (prj N (h + 1) x)
  · -- the ceiling
    refine (ceil (cubesT (5 * side M h)) (cbL (n := side M h)) (fun q => ((flucCoord (side M h)).2.2.2.2 q).2) (half_pos hg) hW0 H hent y).trans ?_
    exact mul_le_mul_of_nonneg_right hCH2 (sum_nonneg fun _ _ => mul_self_nonneg _)
  · exact (hent u u').trans (mul_le_mul_of_nonneg_right hCH1 (Real.exp_pos _).le)
  · -- the limit
    obtain ⟨ρ', hρ', hray⟩ := small_ray y hρ
    have h1 := quad_lim hh p.x₀ (hCv y) (hG0 y) (fun x => D x y) (fun x => D' x y)
    have h2 := h1.const_mul (((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ)
    have h3 : (((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ) * Qf h p.x₀ (fun x => Lψ x y) (fun x => Lψ' x y) (fun b => Lα b y) (fun x => D x y) (fun x => D' x y) = 1 / 2 * ∑ u, y u * ∑ u', (H u u' : ℂ) * y u' := by
      rw [hH2, Qf_eq Lψ Lα D hh]
    rw [h3] at h2
    have hS : ∀ r : ℂ, ‖r‖ < ρ' → p.actS h (fun _ _ => 0) ⟨0, 0, 0⟩ (fun u => r * y u) =
        (((p.e₀ ^ 2)⁻¹ : ℝ) : ℂ) * Er h p.x₀ (fun r => p.dsp h ⟨0, 0, 0⟩ (fun u => r * y u)) (fun x => D x y) (fun x => D' x y) r := by
      intro r hr
      rw [actS_eq p hh _ _ (hfam _ (hray r hr)).1, (dat_zero p hh).1, (dat_zero p hh).2, (dat_zero p hh.le).1, (dat_zero p hh.le).2]
      have b1 : ∀ x : Si (side M (h + 1)), (0 : Sc M (h + 1)) x + dsZ (n := side M h) (p.ep h) (fun u => r * y u) x = r * D x y := fun x =>
        (zero_add _).trans (dsZ_mul (n := side M h) ε r y x)
      have b2 : ∀ x : Si (side M (h + 1)), (0 : Sc M (h + 1)) x + dsZ' (n := side M h) (p.ep h) (fun u => r * y u) x = r * D' x y := fun x =>
        (zero_add _).trans (dsZ'_mul (n := side M h) ε r y x)
      simp only [b1, b2]
      rfl
    refine Filter.Tendsto.congr' ?_ h2
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ'] with r hr _
    have e0 := hS 0 (by rw [norm_zero]; exact hρ')
    have e1 : (fun u => (0 : ℂ) * y u) = 0 := by funext u; simp
    rw [e1] at e0
    rw [hS r (mem_ball_zero_iff.1 hr), e0, mul_sub]

end PaperLean

#print axioms PaperLean.vacForm
#print axioms PaperLean.firstOrd
