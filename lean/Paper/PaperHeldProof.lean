import PaperCutWinProof
import PaperTopSumProof
import PaperOneStrProof

/-!
# The held data satisfy the conditions, the region factor reads the unit lattice near its region and is measurable (item T5')

`heldRd : HeldRd` (no hypotheses). `HeldRd` is `HeldOK` of the module `PaperModG` with one more premise in the clause on the reads: the observables read the plaquettes of their boxes only (as in `OneStr`). Without it the clause is false: for `X i F = F q₀` with a plaquette `q₀` far from the region the factor `X i (ftr)` is the principal curvature at `q₀`.

Parts: A the conditions of the finer lattice from those of the coarser one (`HoP.down`); B, C the steps of the tower of held data (`HoP.okA`, `okO`, `okB`, `okL`, `okBall`, `okF`, `okw`, `okz`); D nonvanishing factors, reads (`HoP.ne_of`, `ag_Rgc`); E measurability (`HoP.ms_Rgc`); F the constants. The estimate of the centre is `WiP.cen` (module `Win`).
-/

/-!
# The conditions of a finer lattice from those of the coarser one, where the labels relative to the centre are small
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace HoP

noncomputable section

open NewLeanP5 (dT)
open WiP (sz ro)

section
variable {n : ℕ} [NeZero n]

/-- a block where the field is close to the coarse one and the relative angles are small. -/
structure Bk (u : Bo (5 * n) → Circle) (z : Si (5 * n) → ℂ) (ψ : Si n → ℂ) (a A : ℝ) (y : Si n) : Prop where
  z_le : ∀ r, ‖z (pt y r) - ((Real.sqrt 5)⁻¹ : ℝ) * ψ y‖ ≤ a
  u_le : ∀ b : frB n, bl b.1.1 = y → |rel u b| ≤ A

variable {u : Bo (5 * n) → Circle} {z : Si (5 * n) → ℂ} {ψ : Si n → ℂ} {a A : ℝ}

theorem Bk.inner (hu : ∀ b ∈ treeB n, u b = 1) (hA : 0 ≤ A) {y : Si n} (H : Bk u z ψ a A y) (r : Offs) (ν : Fin 3) (hr : (r ν : ℕ) < 4) : sz (u (pt y r, ν)) ≤ A := by
  by_cases h1 : (pt y r, ν) ∈ treeB n
  · rw [hu _ h1, WiP.sz_one]; exact hA
  · have e : (off (pt y r) ν : ℕ) = r ν := by rw [AvP.off_pt]
    have h2 : (pt y r, ν) ∉ fcB n := fun h => by have := h.1; simp only at this; omega
    have h3 := H.u_le ⟨(pt y r, ν), h1, h2⟩ (AvP.bl_pt y r)
    unfold rel at h3
    simp only at h3
    rw [if_neg (by omega)] at h3
    exact (WiP.sz_arg _).trans h3

theorem Bk.face (hA : 0 ≤ A) {y : Si n} (H : Bk u z ψ a A y) (r : Offs) (μ : Fin 3) (hr : (r μ : ℕ) = 4) : sz (u (pt y r, μ) * (u (pt y (ro μ), μ))⁻¹) ≤ A := by
  have e : (off (pt y r) μ : ℕ) = r μ := by rw [AvP.off_pt]
  by_cases h2 : (pt y r, μ) ∈ fcB n
  · have h3 : r = ro μ := by
      funext i
      unfold WiP.ro
      by_cases hi : i = μ
      · subst hi; rw [if_pos rfl]; exact Fin.ext hr
      · rw [if_neg hi]
        have := h2.2 i hi
        simp only [AvP.off_pt] at this
        exact Fin.ext this
    rw [h3, mul_inv_cancel, WiP.sz_one]; exact hA
  · have h1 : (pt y r, μ) ∉ treeB n := fun h => by have := h.1; simp only at this; omega
    have h3 := H.u_le ⟨(pt y r, μ), h1, h2⟩ (AvP.bl_pt y r)
    unfold rel at h3
    simp only at h3
    rw [if_pos (by omega), WiP.refB_pt] at h3
    exact (WiP.sz_arg _).trans h3

/-- every link is close to the coarse link that it crosses. -/
theorem Bk.link (hu : ∀ b ∈ treeB n, u b = 1) (hA : 0 ≤ A) (x : Si (5 * n)) (μ : Fin 3) (H : Bk u z ψ a A (bl x)) (H' : Bk u z ψ a A (bl (x + ev _ μ))) : sz (u (x, μ) * (TsP.cVv (avuC u) (x, μ))⁻¹) ≤ 31 * A := by
  have hx := AvP.pt_bl_off x
  unfold TsP.cVv
  simp only
  split_ifs with h4
  · rw [AvP.bl_face x μ h4] at H'
    have h1 := WiP.avu_ref (WiP.axl hu) (bl x) μ hA (H.inner hu hA) (H'.inner hu hA) (fun r hr => H.face hA r μ hr) (off x) h4
    rw [hx] at h1
    linarith
  · have h1 := H.inner hu hA (off x) μ (by have := (off x μ).isLt; omega)
    rw [hx] at h1
    rw [inv_one, mul_one]; linarith

/-- a bond. -/
theorem Bk.bond (hu : ∀ b ∈ treeB n, u b = 1) (hA : 0 ≤ A) {t Z : ℝ} (ht : 0 ≤ t) (x : Si (5 * n)) (μ : Fin 3) (H : Bk u z ψ a A (bl x)) (H' : Bk u z ψ a A (bl (x + ev _ μ))) (hZ : ‖z (x + ev _ μ)‖ ≤ Z)
    (hv : ‖(avuC u (bl x, μ) : ℂ) * ψ (bl x + ev n μ) - ψ (bl x)‖ ≤ t) : ‖(u (x, μ) : ℂ) * z (x + ev _ μ) - z x‖ ≤ 31 * (A * Z) + 2 * a + t := by
  have hl := H.link hu hA x μ H'
  have h5 := WiP.s5_pos
  have hz := H.z_le (off x); rw [AvP.pt_bl_off] at hz
  have hz' := H'.z_le (off (x + ev _ μ)); rw [AvP.pt_bl_off] at hz'
  set v := TsP.cVv (avuC u) (x, μ) with hvd
  set s : ℝ := (Real.sqrt 5)⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith [WiP.s5_ge])
  have h1 : ‖(v : ℂ) * (((u (x, μ) * v⁻¹ : Circle) : ℂ) * z (x + ev _ μ) - z (x + ev _ μ))‖ ≤ 31 * (A * Z) := by
    rw [norm_mul, Circle.norm_coe, one_mul, WiP.sz_mul_norm]
    calc _ ≤ 31 * A * Z := mul_le_mul hl hZ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : ‖(v : ℂ) * ψ (bl (x + ev _ μ)) - ψ (bl x)‖ ≤ t := by
    rw [hvd]; unfold TsP.cVv; simp only
    split_ifs with h4
    · rw [AvP.bl_face x μ h4]; exact hv
    · rw [AvP.bl_in x μ h4, Circle.coe_one, one_mul, sub_self, norm_zero]; exact ht
  have e : (u (x, μ) : ℂ) * z (x + ev _ μ) - z x = (v : ℂ) * (((u (x, μ) * v⁻¹ : Circle) : ℂ) * z (x + ev _ μ) - z (x + ev _ μ)) + (v : ℂ) * (z (x + ev _ μ) - (s : ℂ) * ψ (bl (x + ev _ μ))) - (z x - (s : ℂ) * ψ (bl x)) +
      (s : ℂ) * ((v : ℂ) * ψ (bl (x + ev _ μ)) - ψ (bl x)) := by
    have : (v : ℂ) * (((u (x, μ) * v⁻¹ : Circle) : ℂ) * z (x + ev _ μ) - z (x + ev _ μ)) = (u (x, μ) : ℂ) * z (x + ev _ μ) - v * z (x + ev _ μ) := by
      rw [Circle.coe_mul, Circle.coe_inv]
      have := Circle.coe_ne_zero v
      field_simp
    rw [this]; ring
  rw [e]
  have h3 : ‖(v : ℂ) * (z (x + ev _ μ) - (s : ℂ) * ψ (bl (x + ev _ μ)))‖ ≤ a := by rw [norm_mul, Circle.norm_coe, one_mul]; exact hz'
  have h4 : ‖(s : ℂ) * ((v : ℂ) * ψ (bl (x + ev _ μ)) - ψ (bl x))‖ ≤ t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans h2
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h3)) hz)) h4).trans ?_)
  linarith

/-- a plaquette. -/
theorem Bk.plaq (hu : ∀ b ∈ treeB n, u b = 1) (hA : 0 ≤ A) (x : Si (5 * n)) (d : HiggsIF.Dir2) (H0 : Bk u z ψ a A (bl x)) (H1 : Bk u z ψ a A (bl (x + ev _ d.1.1))) (H2 : Bk u z ψ a A (bl (x + ev _ d.1.2)))
    (H3 : Bk u z ψ a A (bl (x + ev _ d.1.1 + ev _ d.1.2))) {ω : ℝ} (hv : sz (CeP.plC (avuC u) (bl x, d)) ≤ ω) : sz (CeP.plC u (x, d)) ≤ ω + 124 * A := by
  have h1 := WiP.pl_near ![u (x, d.1.1), u (x + ev _ d.1.1, d.1.2), u (x + ev _ d.1.2, d.1.1), u (x, d.1.2)]
    ![TsP.cVv (avuC u) (x, d.1.1), TsP.cVv (avuC u) (x + ev _ d.1.1, d.1.2), TsP.cVv (avuC u) (x + ev _ d.1.2, d.1.1), TsP.cVv (avuC u) (x, d.1.2)] (a := 31 * A) (by
      intro i
      fin_cases i
      · exact H0.link hu hA _ _ H1
      · exact H1.link hu hA _ _ H3
      · exact H2.link hu hA _ _ (by rw [add_right_comm]; exact H3)
      · exact H0.link hu hA _ _ H2)
  have h2 : sz (CeP.plC u (x, d)) ≤ sz (CeP.plC (TsP.cVv (avuC u)) (x, d)) + 4 * (31 * A) := h1
  have h3 : sz (CeP.plC (TsP.cVv (avuC u)) (x, d)) ≤ ω := by
    rcases TsP.plC_cVv (avuC u) (x, d) with h | h
    · rw [h, WiP.sz_one]; exact (WiP.sz_nn _).trans hv
    · rw [h]; exact hv
  linarith

end

/-! ## the site condition of the finer lattice -/

theorem site_down {e X t a α β : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hX : 0 ≤ X) (hX1 : 5 * X ≤ 1) (ht : t ≤ a) (ha : 1 ≤ a) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : |α - (Real.sqrt 5)⁻¹ * β| ≤ a)
    (H : if Real.sqrt (Real.sqrt 5 * e) ≤ 5 * X then 5 * X * |β - 5 * X / (Real.sqrt 5 * e)| ≤ t else Real.sqrt (Real.sqrt 5 * e) * β ≤ t) :
    if Real.sqrt e ≤ X then X * |α - X / e| ≤ 8 * a else Real.sqrt e * α ≤ 8 * a := by
  have h1 : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  have h2 : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
  have h3 : Real.sqrt e ≤ 1 := Real.sqrt_le_one.mpr he1
  have h5 := WiP.s5_pos
  have h6 := WiP.s5_ge
  have h7 := WiP.s5_sq
  have hs1 : (Real.sqrt 5)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ h5 (by norm_num)]; linarith
  have hs0 : 0 < (Real.sqrt 5)⁻¹ := by positivity
  have q1 : Real.sqrt e ≤ Real.sqrt (Real.sqrt 5 * e) := Real.sqrt_le_sqrt (by nlinarith)
  have e1 : 5 * X / (Real.sqrt 5 * e) = Real.sqrt 5 * (X / e) := by field_simp; nlinarith
  rw [e1] at H
  have e2 : (Real.sqrt 5)⁻¹ * β - X / e = (Real.sqrt 5)⁻¹ * (β - Real.sqrt 5 * (X / e)) := by field_simp
  have hα' : α ≤ a + (Real.sqrt 5)⁻¹ * β := by linarith [(abs_le.1 h).2]
  -- the coarse condition in the first case
  have k1 : Real.sqrt (Real.sqrt 5 * e) ≤ 5 * X → X * |(Real.sqrt 5)⁻¹ * β - X / e| ≤ a / 2 := fun hc => by
    rw [if_pos hc] at H
    rw [e2, abs_mul, abs_of_pos hs0]
    have : X * |β - Real.sqrt 5 * (X / e)| ≤ a := by nlinarith [mul_nonneg hX (abs_nonneg (β - Real.sqrt 5 * (X / e)))]
    calc X * ((Real.sqrt 5)⁻¹ * |β - Real.sqrt 5 * (X / e)|) = (Real.sqrt 5)⁻¹ * (X * |β - Real.sqrt 5 * (X / e)|) := by ring
      _ ≤ 1 / 2 * a := mul_le_mul hs1 this (by positivity) (by norm_num)
      _ = _ := by ring
  split_ifs with hc
  · have hc' : Real.sqrt (Real.sqrt 5 * e) ≤ 5 * X := by have := WiP.sq5 he.le; linarith
    have k2 := k1 hc'
    have : |α - X / e| ≤ a + |(Real.sqrt 5)⁻¹ * β - X / e| := by
      have e3 : α - X / e = (α - (Real.sqrt 5)⁻¹ * β) + ((Real.sqrt 5)⁻¹ * β - X / e) := by ring
      rw [e3]; exact (abs_add_le _ _).trans (by linarith)
    calc X * |α - X / e| ≤ X * (a + |(Real.sqrt 5)⁻¹ * β - X / e|) := mul_le_mul_of_nonneg_left this hX
      _ = X * a + X * |(Real.sqrt 5)⁻¹ * β - X / e| := by ring
      _ ≤ 1 * a + a / 2 := add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) k2
      _ ≤ _ := by linarith
  · have hc0 : X ≤ Real.sqrt e := (not_le.1 hc).le
    by_cases hc' : Real.sqrt (Real.sqrt 5 * e) ≤ 5 * X
    · have k2 := k1 hc'
      have hXe : Real.sqrt e ≤ 5 * X := q1.trans hc'
      have hX0 : 0 < X := by linarith
      have h8 : Real.sqrt e * (X / e) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one he]; exact (mul_le_mul_of_nonneg_left hc0 h1.le).trans h2.le
      have h9 : Real.sqrt e * ((Real.sqrt 5)⁻¹ * β) ≤ 1 + 5 * (a / 2) := by
        have h10 : (Real.sqrt 5)⁻¹ * β ≤ X / e + |(Real.sqrt 5)⁻¹ * β - X / e| := by linarith [le_abs_self ((Real.sqrt 5)⁻¹ * β - X / e)]
        calc Real.sqrt e * ((Real.sqrt 5)⁻¹ * β) ≤ Real.sqrt e * (X / e + |(Real.sqrt 5)⁻¹ * β - X / e|) := mul_le_mul_of_nonneg_left h10 h1.le
          _ = Real.sqrt e * (X / e) + Real.sqrt e * |(Real.sqrt 5)⁻¹ * β - X / e| := by ring
          _ ≤ 1 + 5 * X * |(Real.sqrt 5)⁻¹ * β - X / e| := add_le_add h8 (mul_le_mul_of_nonneg_right hXe (abs_nonneg _))
          _ ≤ _ := by linarith
      calc Real.sqrt e * α ≤ Real.sqrt e * (a + (Real.sqrt 5)⁻¹ * β) := mul_le_mul_of_nonneg_left hα' h1.le
        _ = Real.sqrt e * a + Real.sqrt e * ((Real.sqrt 5)⁻¹ * β) := by ring
        _ ≤ 1 * a + (1 + 5 * (a / 2)) := add_le_add (mul_le_mul_of_nonneg_right h3 (by linarith)) h9
        _ ≤ _ := by linarith
    · rw [if_neg hc'] at H
      have h9 : Real.sqrt e * β ≤ a := (mul_le_mul_of_nonneg_right q1 hβ).trans (H.trans ht)
      calc Real.sqrt e * α ≤ Real.sqrt e * (a + (Real.sqrt 5)⁻¹ * β) := mul_le_mul_of_nonneg_left hα' h1.le
        _ = Real.sqrt e * a + (Real.sqrt 5)⁻¹ * (Real.sqrt e * β) := by ring
        _ ≤ 1 * a + 1 / 2 * a := add_le_add (mul_le_mul_of_nonneg_right h3 (by linarith)) (mul_le_mul hs1 h9 (by positivity) (by norm_num))
        _ ≤ _ := by linarith

/-! ## the conditions of the finer lattice -/

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) {h : ℕ}

/-- **the conditions of the finer lattice** at an element whose blocks are close to the coarse configuration. -/
theorem down (hh : h < g.N) (he : 0 < P.p.e₀) (hx : 0 ≤ P.p.x₀) {t a : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ a) (ha : 1 ≤ a) (hs : Real.sqrt (P.p.eh (h + 1)) * a ≤ 1 / 8) (hX : P.p.xh h ≤ 1) (Y : Yy (side M (h + 1))) (y : Yy (side M h)) (hY : avuC (n := side M h) Y.2 = y.2)
    (e : EC (side M (h + 1))) (H : ∀ x ∈ crn e, Bk (axY (n := side M h) Y).2 (axY (n := side M h) Y).1 y.1 a (P.p.eh (h + 1) * a) (bl (n := side M h) x) ∧ P.p.cndX h t y (bl (n := side M h) x) ∧ (∀ μ, cndB t y (bl (n := side M h) x, μ)) ∧ ∀ d, cndP (P.p.eh h) t y (bl (n := side M h) x, d)) :
    P.cdc (h + 1) (300 * a) Y e := by
  have he' := WiP.eh_pos P.p he (h + 1)
  have hX0 := WiP.xh_nn P.p hx (h + 1)
  have hX1 := WiP.xh_up P.p hh
  have hE := WiP.eh_up P.p hh
  have h1 : 0 < Real.sqrt (P.p.eh (h + 1)) := Real.sqrt_pos.2 he'
  have h2 : Real.sqrt (P.p.eh (h + 1)) * Real.sqrt (P.p.eh (h + 1)) = P.p.eh (h + 1) := Real.mul_self_sqrt he'.le
  have h3 : Real.sqrt (P.p.eh (h + 1)) ≤ 1 := by nlinarith
  have he1 : P.p.eh (h + 1) ≤ 1 := by rw [← h2]; exact mul_le_one₀ h3 h1.le h3
  have ha0 : 0 ≤ a := by linarith
  have hA : 0 ≤ P.p.eh (h + 1) * a := by positivity
  have hu := WiP.axY_tree (n := side M h) Y
  have hav : avuC (axY (n := side M h) Y).2 = y.2 := (WiP.axY_avu (n := side M h) Y).trans hY
  -- the site condition
  have hsite : ∀ x ∈ crn e, if Real.sqrt (P.p.eh (h + 1)) ≤ P.p.xh (h + 1) then P.p.xh (h + 1) * |‖(axY (n := side M h) Y).1 x‖ - P.p.xh (h + 1) / P.p.eh (h + 1)| ≤ 8 * a else Real.sqrt (P.p.eh (h + 1)) * ‖(axY (n := side M h) Y).1 x‖ ≤ 8 * a := fun x hxe => by
    obtain ⟨b1, b2, -, -⟩ := H x hxe
    have b3 := b1.z_le (off (n := side M h) x)
    have e1 : pt (bl (n := side M h) x) (off (n := side M h) x) = x := AvP.pt_bl_off (n := side M h) x
    rw [e1] at b3
    refine site_down (β := ‖y.1 (bl (n := side M h) x)‖) he' he1 hX0 (by rw [← hX1]; exact hX) ht ha (norm_nonneg _) (norm_nonneg _) ?_ ?_
    · refine le_trans ?_ b3
      have := abs_norm_sub_norm_le ((axY (n := side M h) Y).1 x) ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * y.1 (bl (n := side M h) x))
      rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 WiP.s5_pos)] at this
    · unfold Par.cndX at b2
      rw [hE, hX1] at b2; exact b2
  refine (ScP.cdc_gY P (h + 1) (300 * a) (axgC (n := side M h) Y.2) Y e).1 ?_
  show P.cdc (h + 1) (300 * a) (axY (n := side M h) Y) e
  rcases e with x | b | q
  · have h4 := hsite x (mem_singleton_self x)
    show P.p.cndX (h + 1) (300 * a) (axY (n := side M h) Y) x
    unfold Par.cndX
    split_ifs at h4 ⊢ <;> linarith
  · obtain ⟨x, μ⟩ := b
    have c1 : x ∈ crn (Sum.inr (Sum.inl (x, μ)) : EC (side M (h + 1))) := mem_insert_self _ _
    have c2 : x + ev _ μ ∈ crn (Sum.inr (Sum.inl (x, μ)) : EC (side M (h + 1))) := mem_insert_of_mem (mem_singleton_self _)
    have hZ : ‖(axY (n := side M h) Y).1 (x + ev _ μ)‖ ≤ 2 / P.p.eh (h + 1) := by
      rw [le_div_iff₀ he', mul_comm]
      have := WiP.site_e he' hX0 (by linarith : (0 : ℝ) ≤ 8 * a) (hsite _ c2)
      exact this.trans (by linarith)
    have h4 := (H x c1).1.bond hu hA ht0 x μ (H _ c2).1 hZ (by rw [hav]; exact (H x c1).2.2.1 μ)
    have h5 : P.p.eh (h + 1) * a * (2 / P.p.eh (h + 1)) = 2 * a := by field_simp
    rw [h5] at h4
    show ‖covD (cl (axY (n := side M h) Y).2) (axY (n := side M h) Y).1 (x, μ)‖ ≤ 300 * a
    refine le_trans h4 ?_
    linarith
  · obtain ⟨x, d⟩ := q
    have c0 : x ∈ crn (Sum.inr (Sum.inr (x, d)) : EC (side M (h + 1))) := mem_insert_self _ _
    have c1 : x + ev _ d.1.1 ∈ crn (Sum.inr (Sum.inr (x, d)) : EC (side M (h + 1))) := mem_insert_of_mem (mem_insert_self _ _)
    have c2 : x + ev _ d.1.2 ∈ crn (Sum.inr (Sum.inr (x, d)) : EC (side M (h + 1))) := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    have c3 : x + ev _ d.1.1 + ev _ d.1.2 ∈ crn (Sum.inr (Sum.inr (x, d)) : EC (side M (h + 1))) := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have h4 : sz (CeP.plC (avuC (axY (n := side M h) Y).2) (bl (n := side M h) x, d)) ≤ 9 / 4 * (P.p.eh (h + 1) * a) := by
      rw [hav]
      refine (WiP.sz_arg _).trans ?_
      have h5 := (H x c0).2.2.2 d
      unfold cndP at h5
      rw [div_le_iff₀ (WiP.eh_pos P.p he h), CeP.plC_coe, hE] at h5
      refine h5.trans ?_
      calc t * (Real.sqrt 5 * P.p.eh (h + 1)) ≤ a * (9 / 4 * P.p.eh (h + 1)) := mul_le_mul ht (mul_le_mul_of_nonneg_right WiP.s5_le he'.le) (mul_nonneg WiP.s5_pos.le he'.le) ha0
        _ = _ := by ring
    have h5 := (H x c0).1.plaq hu hA x d (H _ c1).1 (H _ c2).1 (H _ c3).1 h4
    show |Complex.arg (plaqU (cl (axY (n := side M h) Y).2) (x, d))| / P.p.eh (h + 1) ≤ 300 * a
    rw [div_le_iff₀ he']
    have h6 : plaqU (cl (axY (n := side M h) Y).2) (x, d) = ((CeP.plC (axY (n := side M h) Y).2 (x, d) : Circle) : ℂ) := CeP.plC_coe (n := 5 * side M h) _ _
    rw [h6]
    refine (WiP.arg_sz _).trans ?_
    nlinarith

end

end

end HoP
end PaperLean

/-!
# The held data satisfy the conditions (`HeldOK`, first part): the steps of the tower
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace HoP

noncomputable section

open NewLeanP5 (dT)

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the numbers and laws that are used at every step; `D p` is the distance of a held label to the coarse configuration far from the violated elements. -/
structure Nm [LamR] (P : RPar g) (K D : ℝ) : Prop where
  K1 : 1 ≤ K
  DK : 2 * K ≤ D
  D4 : 300 * D ≤ K ^ 4
  K5 : 512 * K ≤ K ^ 4
  pav : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))
  srh : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)
  s5 : ∀ h, h < g.N → 5 * (P.s h + 2) + 4 ≤ P.rh (h + 1)
  s1 : ∀ h, h < g.N → 1 ≤ P.s h
  rd : ∀ h, h < g.N → FsP.Rd P h
  e0 : 0 < P.p.e₀
  x0 : 0 ≤ P.p.x₀
  pk1 : ∀ h, h < g.N → 1 ≤ P.pk (h + 1)
  pkM : ∀ h, h + 1 < g.N → P.pk (h + 1) ≤ P.pk (h + 2)
  pkS : ∀ h, h + 1 < g.N → P.pk (h + 2) ≤ 256 * P.pk (h + 1)
  sq : ∀ h, h < g.N → Real.sqrt (P.p.eh (h + 1)) * (D * P.pk (h + 1)) ≤ 1 / 8
  xh : ∀ h, h < g.N → P.p.xh h ≤ 1
  cen : ∀ h, h < g.N → ∀ (y : Yy (side M h)) (y₀ : Si (side M h)), (∀ e : EC (side M h), (∀ z ∈ crn e, dT z y₀ ≤ P.s h) → P.cdc h (2 * K * P.pk (h + 1)) y e) →
    (∀ x : Si (side M (h + 1)), bl (n := side M h) x = y₀ → ‖P.p.zc h (P.s h) P.c₇ y x - ((Real.sqrt 5)⁻¹ : ℝ) * y.1 y₀‖ ≤ (D - K ^ 2) * P.pk (h + 1)) ∧
      ∀ b : frB (side M h), bl b.1.1 = y₀ → |P.p.tc h (P.s h) P.c₇ y b| ≤ P.p.eh (h + 1) * ((D - K ^ 2) * P.pk (h + 1))

variable {P : RPar g} {K D : ℝ} {n : ℕ} {σ : Fam g} {y : Yy (side M 0)} {w : ∀ c : ↥σ, HV n c.1}

/-- the tower with the held labels and all live labels 0. -/
abbrev TT [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1) (h : ℕ) : Yy (side M h) := P.fldV σ (glu n σ w) y (fun _ => 0) h

/-- what nonvanishing region factors say about the factors of the steps. -/
structure Ne [LamR] (P : RPar g) (K : ℝ) (n : ℕ) (σ : Fam g) (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1) : Prop where
  th : ∀ h, h < g.N → ∀ c : ↥σ, ∃ (chi : El (side M h) → ℝ) (W' : Finset (El (side M h)) → ℝ), ((g.p h).geo (RR (g := g) {c.1} (h + 1))).Theta (P.numC n c.1 y (w c) K h chi W') (c.1.t h) ≠ 0 ∧
    ∀ e : EC (side M (h + 1)), toE (n := side M h) e ∈ ((g.p h).geo (RR (g := g) {c.1} (h + 1))).EE → toE (n := side M h) e ∉ (c.1.t h).1 → chi (toE (n := side M h) e) ≠ 0 → P.cdc (h + 1) (P.pk (h + 1)) (P.fldC n c.1 y (w c) (h + 1)) e
  lf : ∀ h, h + 1 < g.N → ∀ (c : ↥σ) (e : EC (side M (h + 1))), Disjoint (crn e) (Dps c.1 (h + 1)) → (¬ Disjoint (crn e) (RR (g := g) {c.1} (h + 1)) ∨ toE (n := side M h) e ∈ (c.1.t h).1) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) (P.fldC n c.1 y (w c) (h + 1)) e

theorem pt_dil {h ρ : ℕ} (hp : PavM (g.p h) ρ) (G : Geo (El (side M h)) (g.p h).Q) (hG : G.nb = (g.p h).nb) (S : Finset (g.p h).Q) {j : ℕ} {x z : Si (side M (h + 1))} (hz : (g.p h).pav z ∈ G.dil j S) (hd : dT x z ≤ ρ) : (g.p h).pav x ∈ G.dil (j + 1) S := by
  rcases hp.far x z hd with e | e
  · rw [e]; exact ThP.dil_succ_sub _ j _ hz
  · exact ThP.nb_mem_dil _ hz (by rw [hG]; exact (g.p h).nb_symm _ _ e)

/-- the windows of the numbers of a component. -/
theorem numC_ws [LamR] (hN : Nm P K D) {h : ℕ} (hh : h < g.N) (c : ↥σ) (chi : El (side M h) → ℝ) (W' : Finset (El (side M h)) → ℝ) (V : Finset (El (side M h))) (q : (g.p h).Q) :
    0 ≤ (P.numC n c.1 y (w c) K h chi W').s V q ∧ (P.numC n c.1 y (w c) K h chi W').s V q ≤ (P.numC n c.1 y (w c) K h chi W').w V q := by
  have h1 := ScP.num_ws (P := P) hN.K1 (zero_le_one.trans (hN.pk1 h hh)) (WiP.eh_pos P.p hN.e0 _).le chi (P.fldC n c.1 y (w c) (h + 1)) (P.fldC n c.1 y (w c) h) W' V q
  refine ⟨h1.1, ?_⟩
  show _ ≤ if _ then _ else _
  split_ifs
  · exact h1.2.1
  · exact h1.2.1.trans h1.2.2

/-- a window that is not 0. -/
theorem win_of [LamR] {h : ℕ} {t : ℝ} {Y : Yy (side M (h + 1))} {Y' : Yy (side M h)} {x : Si (side M (h + 1))} (H : P.winL h t Y Y' x ≠ 0) : P.p.Rgl h (P.s h) P.c₇ Y' (bl (n := side M h) x) ∧ P.p.labLe h (P.s h) P.c₇ t Y Y' x := by
  unfold RPar.winL at H
  by_contra hn
  exact H (if_neg hn)

/-- the window of a held site in the tower is the window for its component. -/
theorem win_tw [LamR] (hN : Nm P K D) (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) (c : ↥σ) (t : ℝ) {x : Si (side M (h + 1))} (hx : x ∈ HO {c.1} h) :
    P.winL h t (TT P n σ y w (h + 1)) (TT P n σ y w h) x = P.winL h t (P.fldC n c.1 y (w c) (h + 1)) (P.fldC n c.1 y (w c) h) x := by
  obtain ⟨S, h1, h2⟩ := FsP.fld_ball (w := w) (y := y) (v := fun _ => 0) hσ hh hN.pav hN.srh c hx
  exact FsP.winL_agd (hN.rd h hh) t (FsP.HO1_sub hσ hh c hx) hx (FsP.glu_fst hσ hh c hx) (fun b hb => FsP.glu_snd hσ hh c (by rw [hb]; exact hx)) h1 h2

theorem lay1 (c : Str g.p) (h j : ℕ) (x : Si (side M (h + 1))) : x ∈ layA {c} h j ↔ (g.p h).pav x ∈ ((g.p h).geo (RR {c} (h + 1))).dil j (((g.p h).geo (RR {c} (h + 1))).AA (c.t h).1) := by
  rw [GeP.mem_layA, GeP.joinF_single]

theorem outS1 (c : Str g.p) (h : ℕ) (x : Si (side M (h + 1))) : x ∈ outS {c} h ↔ (g.p h).pav x ∈ ((g.p h).geo (RR {c} (h + 1))).outer (((g.p h).geo (RR {c} (h + 1))).rem' (c.t h).1 (c.t h).2.1 (c.t h).2.2) := by
  unfold outS
  rw [GeP.joinF_single]
  exact ScP.mem_flt.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- the labels of a held site away from the violated elements. -/
theorem okA [LamR] (hN : Nm P K D) (hσ : IsFam g σ) (H : Ne P K n σ y w) {h : ℕ} (hh : h < g.N) {x : Si (side M (h + 1))} (hx : x ∈ HO σ h) (hx2 : x ∉ layA σ h 2) :
    P.p.Rgl h (P.s h) P.c₇ (TT P n σ y w h) (bl (n := side M h) x) ∧ P.p.labLe h (P.s h) P.c₇ (K ^ 2 * P.pk (h + 1)) (TT P n σ y w (h + 1)) (TT P n σ y w h) x := by
  rw [GeP.HO_union hσ hh] at hx
  obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
  obtain ⟨chi, W', h1, -⟩ := H.th h hh ⟨c, hc⟩
  have h2 := (TsP.Theta_ne _ _ _ h1 (numC_ws hN hh ⟨c, hc⟩ chi W')).2 ((g.p h).pav x) (fun h' => hx2 (by
    rw [GeP.layA_union hσ hh]; exact mem_biUnion.2 ⟨c, hc, (lay1 c h 2 x).2 h'⟩))
  have h3 : (P.numC n c y (w ⟨c, hc⟩) K h chi W').w (c.t h).1 ((g.p h).pav x) = (P.numS K h chi (P.fldC n c y (w ⟨c, hc⟩) (h + 1)) (P.fldC n c y (w ⟨c, hc⟩) h) W').w (c.t h).1 ((g.p h).pav x) := if_pos ((FsP.mem_HO1 c h x).1 hxc)
  rw [h3] at h2
  have h4 := prod_ne_zero_iff.1 h2 x (ScP.mem_flt.2 ⟨mem_univ _, rfl⟩)
  rw [← win_tw hN hσ hh ⟨c, hc⟩ _ hxc] at h4
  exact win_of h4

/-- the labels in the outermost layer. -/
theorem okO [LamR] (hN : Nm P K D) (hσ : IsFam g σ) (H : Ne P K n σ y w) {h : ℕ} (hh : h < g.N) {x : Si (side M (h + 1))} (hx : x ∈ outS σ h) :
    P.p.labLe h (P.s h) P.c₇ (K * P.pk (h + 1)) (TT P n σ y w (h + 1)) (TT P n σ y w h) x := by
  rw [GeP.outS_union hσ hh] at hx
  obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
  have hxo := (outS1 c h x).1 hxc
  have hxH : x ∈ HO {c} h := (FsP.mem_HO1 c h x).2 (ThP.outer_sub _ _ hxo)
  obtain ⟨chi, W', h1, -⟩ := H.th h hh ⟨c, hc⟩
  have h2 := ((ThP.edge_at _ _ _ ((FsP.fam1 hσ hh).strc ⟨c, hc⟩ (mem_univ _))).1 h1).1 _ hxo
  have h4 := prod_ne_zero_iff.1 h2 x (ScP.mem_flt.2 ⟨mem_univ _, rfl⟩)
  rw [← win_tw hN hσ hh ⟨c, hc⟩ _ hxH] at h4
  exact (win_of h4).2

/-- the cutoffs: elements that are neither violated nor far. -/
theorem okB [LamR] (hσ : IsFam g σ) (H : Ne P K n σ y w) (hw : ∀ (h : ℕ) (_ : h < g.N) (c : ↥σ) (chi : El (side M h) → ℝ) (W' : Finset (El (side M h)) → ℝ) (V : Finset (El (side M h))) (q : (g.p h).Q),
      0 ≤ (P.numC n c.1 y (w c) K h chi W').s V q ∧ (P.numC n c.1 y (w c) K h chi W').s V q ≤ (P.numC n c.1 y (w c) K h chi W').w V q)
    {h : ℕ} (hh : h < g.N) (e : EC (side M (h + 1))) (h1 : Disjoint (crn e) (RR σ (h + 1))) (h2 : toE (n := side M h) e ∉ ((Str.joinF σ).t h).1) (h3 : toE (n := side M h) e ∉ ((g.p h).geo (RR σ (h + 1))).Far ((Str.joinF σ).t h).1) :
    P.cdc (h + 1) (P.pk (h + 1)) (TT P n σ y w (h + 1)) e := by
  have h4 : toE (n := side M h) e ∈ ((g.p h).geo (RR σ (h + 1))).EE \ (((Str.joinF σ).t h).1 ∪ ((g.p h).geo (RR σ (h + 1))).Far ((Str.joinF σ).t h).1) :=
    mem_sdiff.2 ⟨(ScP.mem_EE _ _).2 (by rw [FsP.ste_toE]; exact h1), fun h' => (mem_union.1 h').elim h2 h3⟩
  obtain ⟨c, -, h5⟩ := ((FsP.fam1 hσ hh).near _).1 h4
  obtain ⟨chi, W', h6, h7⟩ := H.th h hh c
  have h8 := (TsP.Theta_ne _ _ _ h6 (hw h hh c chi W')).1 _ h5
  have h9 := h7 e (mem_sdiff.1 h5).1 (fun h' => (mem_sdiff.1 h5).2 (mem_union_left _ h')) h8
  have h10 : crn e ⊆ HO {c.1} h := fun x hx => (FsP.mem_HO1 c.1 h x).2 (ThP.tchNear_sub _ _ _ _ h5 (mem_image_of_mem _ (by rw [FsP.ste_toE]; exact hx)))
  exact (FsP.cdc_agd (FsP.fld_HO hσ hh c) _ h10).2 h9

/-- the conditions left by a step on the elements that touch the older removed set or are violated. -/
theorem okL [LamR] (hσ : IsFam g σ) (H : Ne P K n σ y w) {h : ℕ} (hh : h + 1 < g.N) (e : EC (side M (h + 1))) (h1 : Disjoint (crn e) (deepS σ (h + 1)))
    (h2 : ¬ Disjoint (crn e) (RR σ (h + 1)) ∨ toE (n := side M h) e ∈ ((Str.joinF σ).t h).1) : P.cdc (h + 1) (2 * K * P.pk (h + 2)) (TT P n σ y w (h + 1)) e :=
  (FsP.left_iff (w := w) (y := y) (v := fun _ => 0) hσ hh (2 * K * P.pk (h + 2))).2 (fun c e h1 h2 => H.lf h hh c e h1 h2) e h1 h2

/-- **the conditions in the balls of the centres** around removed sites that are far from the deep sites. -/
theorem okBall [LamR] (hN : Nm P K D) (hσ : IsFam g σ) (H : Ne P K n σ y w)
    (hy : ∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e)
    {h : ℕ} (hh : h < g.N) {y₀ : Si (side M h)} (h0 : y₀ ∈ RR σ h) (hd : ∀ z ∈ deepS σ h, P.s h < dT z y₀) (e : EC (side M h)) (he : ∀ z ∈ crn e, dT z y₀ ≤ P.s h) : P.cdc h (2 * K * P.pk (h + 1)) (TT P n σ y w h) e := by
  have hde : Disjoint (crn e) (deepS σ h) := disjoint_left.2 fun z h1 h2 => absurd (he z h1) (not_le.2 (hd z h2))
  obtain ⟨z₀, hz₀⟩ : (crn e).Nonempty := by
    rcases e with x | b | q
    · exact ⟨x, mem_singleton_self _⟩
    · exact ⟨b.1, mem_insert_self _ _⟩
    · exact ⟨q.1, mem_insert_self _ _⟩
  cases h with
  | zero =>
    refine hy e ?_ ?_
    · rw [GeP.RR_union hσ (Nat.zero_le _)] at h0
      obtain ⟨c, hc, h1⟩ := mem_biUnion.1 h0
      refine ⟨z₀, hz₀, c, hc, y₀, (FsP.mem_ovR0 c y₀).2 ?_, (he z₀ hz₀).trans (Nat.le_add_right _ _)⟩
      rw [GeP.RR_single] at h1
      exact mem_union_left _ h1
    · have e1 : dpS σ 0 = deepS σ 0 := if_pos hh
      rw [e1]; exact hde
  | succ i =>
    by_cases hc : ¬ Disjoint (crn e) (RR σ (i + 1)) ∨ toE (n := side M i) e ∈ ((Str.joinF σ).t i).1
    · exact okL hσ H hh e hde hc
    · rw [not_or, not_not] at hc
      have hi : i < g.N := by omega
      have h1 := okB hσ H (fun h hh => numC_ws hN hh) hi e hc.1 hc.2 (fun hf => by
        have h2 := ((ThP.mem_far _ _ _).1 hf).2
        have h3 : (g.p i).pav z₀ ∈ ((g.p i).geo (RR σ (i + 1))).tch (toE (n := side M i) e) := mem_image_of_mem _ (by rw [FsP.ste_toE]; exact hz₀)
        refine disjoint_left.1 h2 h3 (ThP.dil_le _ (show 1 ≤ 8 by norm_num) _ (pt_dil (hN.pav i hi) _ rfl _ (z := y₀) ?_ ((he z₀ hz₀).trans (hN.srh i hh))))
        exact mem_union_left _ (mem_image_of_mem _ h0))
      refine ScP.cdc_mono P (i + 1) ?_ h1
      have h2 := hN.pkM i hh
      have h3 := hN.pk1 i hi
      have h4 := hN.K1
      nlinarith

end

end

end HoP
end PaperLean

/-!
# The held data satisfy the conditions (`HeldOK`, first part): the far elements, the assembly
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace HoP

noncomputable section

open NewLeanP5 (dT)

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K D : ℝ} {n : ℕ} {σ : Fam g} {y : Yy (side M 0)} {w : ∀ c : ↥σ, HV n c.1}

theorem lay_blk (σ : Fam g) (h j : ℕ) {x x' : Si (side M (h + 1))} (hx : bl (n := side M h) x = bl (n := side M h) x') : x ∈ layA σ h j ↔ x' ∈ layA σ h j := by
  rw [GeP.mem_layA, GeP.mem_layA, (g.p h).blk x x' hx]

/-- the deep sites are outside the ball of the centre over a block away from the violated elements. -/
theorem deep_far [LamR] (hN : Nm P K D) {h : ℕ} (hh : h < g.N) {x : Si (side M (h + 1))} (hx : x ∉ layA σ h 2) : ∀ z ∈ deepS σ h, P.s h < dT z (bl (n := side M h) x) := by
  intro z hz
  by_contra hn
  obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
  refine hx ((GeP.mem_layA σ h 2 x).2 (pt_dil (hN.pav h hh) _ rfl _ ((GeP.mem_layA σ h 1 z').1 hz') ?_))
  have h1 := GeP.dT_up (n := side M h) x z'
  have h2 := hN.s5 h hh
  have h3 : dT (bl (n := side M h) x) (bl (n := side M h) z') ≤ P.s h := by rw [MiP.dT_comm]; exact not_lt.1 hn
  have h4 : dT x z' ≤ 5 * dT (bl (n := side M h) x) (bl (n := side M h) z') + 4 := h1
  omega

/-- the conditions of the tower near a held block away from the violated elements. -/
theorem okNear [LamR] (hN : Nm P K D) (hσ : IsFam g σ) (H : Ne P K n σ y w)
    (hy : ∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e)
    {h : ℕ} (hh : h < g.N) {x : Si (side M (h + 1))} (hx : x ∈ HO σ h) (hx2 : x ∉ layA σ h 2) (e : EC (side M h)) (he : ∀ z ∈ crn e, dT z (bl (n := side M h) x) ≤ P.s h) :
    P.cdc h (2 * K * P.pk (h + 1)) (TT P n σ y w h) e :=
  okBall hN hσ H hy hh ((UnR.mem_HO_iff σ hh x).1 hx) (deep_far hN hh hx2) e he

/-- the block of a held site away from the violated elements is close to the coarse configuration. -/
theorem okBk [LamR] (hN : Nm P K D) (hσ : IsFam g σ) (H : Ne P K n σ y w)
    (hy : ∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e)
    {h : ℕ} (hh : h < g.N) {x : Si (side M (h + 1))} (hx : x ∈ HO σ h) (hx2 : x ∉ layA σ h 2) :
    Bk (axY (n := side M h) (TT P n σ y w (h + 1))).2 (axY (n := side M h) (TT P n σ y w (h + 1))).1 (TT P n σ y w h).1 (D * P.pk (h + 1)) (P.p.eh (h + 1) * (D * P.pk (h + 1))) (bl (n := side M h) x) := by
  obtain ⟨c1, c2⟩ := hN.cen h hh (TT P n σ y w h) (bl (n := side M h) x) (okNear hN hσ H hy hh hx hx2)
  have hlab : ∀ x' : Si (side M (h + 1)), bl (n := side M h) x' = bl (n := side M h) x → P.p.labLe h (P.s h) P.c₇ (K ^ 2 * P.pk (h + 1)) (TT P n σ y w (h + 1)) (TT P n σ y w h) x' := fun x' e =>
    (okA hN hσ H hh ((GeP.HO_blk σ h x' x e).2 hx) (fun h' => hx2 ((lay_blk σ h 2 e).1 h'))).2
  refine ⟨fun r => ?_, fun b hb => ?_⟩
  · have e1 : bl (n := side M h) (pt (bl (n := side M h) x) r) = bl (n := side M h) x := AvP.bl_pt _ _
    have h1 := (hlab (pt (bl (n := side M h) x) r) e1).1
    have h2 := c1 (pt (bl (n := side M h) x) r) e1
    have h3 := norm_add_le _ _ |>.trans (add_le_add h1 h2)
    rw [sub_add_sub_cancel] at h3
    exact h3.trans (le_of_eq (by ring))
  · have h1 := (hlab b.1.1 hb).2 b rfl
    have h2 := c2 b hb
    have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [sub_add_cancel] at h3
    exact h3.trans (le_of_eq (by ring))

/-- **the condition of a far element.** -/
theorem okF [LamR] (hN : Nm P K D) (hσ : IsFam g σ) (H : Ne P K n σ y w)
    (hy : ∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e)
    {h : ℕ} (hh : h < g.N) (e : EC (side M (h + 1))) (he : crn e ⊆ HO σ h) (hf : toE (n := side M h) e ∈ ((g.p h).geo (RR σ (h + 1))).Far ((Str.joinF σ).t h).1) :
    P.cdc (h + 1) (K ^ 4 * P.pk (h + 1)) (TT P n σ y w (h + 1)) e := by
  have hp1 := hN.pk1 h hh
  have hK := hN.K1
  have hDK := hN.DK
  have hD1 : 1 ≤ D * P.pk (h + 1) := by nlinarith
  have hl2 : ∀ x ∈ crn e, x ∉ layA σ h 2 := fun x hx h2 => by
    have h3 := ((ThP.mem_far _ _ _).1 hf).2
    refine disjoint_left.1 h3 (mem_image_of_mem _ (by rw [FsP.ste_toE]; exact hx)) (ThP.dil_le _ (show 2 ≤ 8 by norm_num) _ ((GeP.mem_layA σ h 2 x).1 h2))
  have hs1 := hN.s1 h hh
  have hY : avuC (n := side M h) (TT P n σ y w (h + 1)).2 = (TT P n σ y w h).2 := AvP.avuC_fib (n := side M h) _ _
  have h4 := down P hh hN.e0 hN.x0 (t := 2 * K * P.pk (h + 1)) (a := D * P.pk (h + 1)) (by nlinarith) (mul_le_mul_of_nonneg_right hDK (by linarith)) hD1 (hN.sq h hh) (hN.xh h hh) (TT P n σ y w (h + 1)) (TT P n σ y w h) hY e fun x hx => by
    have hnr := okNear hN hσ H hy hh (he hx) (hl2 x hx)
    refine ⟨okBk hN hσ H hy hh (he hx) (hl2 x hx), ?_, fun μ => ?_, fun d => ?_⟩
    · exact hnr (Sum.inl (bl (n := side M h) x)) fun z hz => by rw [mem_singleton.1 hz, MiP.dT_self]; exact Nat.zero_le _
    · refine hnr (Sum.inr (Sum.inl (bl (n := side M h) x, μ))) fun z hz => ?_
      rcases mem_insert.1 hz with rfl | h5
      · rw [MiP.dT_self]; exact Nat.zero_le _
      · rw [mem_singleton.1 h5, MiP.dT_comm]; exact (MiP.dT_ev1 _ _).trans hs1
    · refine hnr (Sum.inr (Sum.inr (bl (n := side M h) x, d))) fun z hz => ?_
      have h5 := TsP.cb_pl (TsP.cb_self (bl (n := side M h) x)) d rfl rfl z hz
      exact (TsP.cb_dT h5 (TsP.cb_self _)).trans hs1
  refine ScP.cdc_mono P (h + 1) ?_ h4
  have := hN.D4
  calc 300 * (D * P.pk (h + 1)) = 300 * D * P.pk (h + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)

/-- **one step of `OKw`.** -/
theorem okStep [LamR] (hN : Nm P K D) (hσ : IsFam g σ) (H : Ne P K n σ y w)
    (hy : ∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e)
    {h : ℕ} (hh : h < g.N) (e : El (side M h)) (he : ste e ⊆ HO σ h) (hx : ¬ if h + 1 < g.N then ¬ Disjoint (ste e) (dpS σ (h + 1)) else e ∈ ((Str.joinF σ).t h).1 ∨ ¬ Disjoint (ste e) (RR σ (h + 1)))
    (hc : ∀ y₁, e ≠ Sum.inr (Sum.inl y₁)) : P.p.cnd h (K ^ 4 * P.pk (h + 1)) (TT P n σ y w (h + 1)) (TT P n σ y w h).1 e := by
  obtain ⟨e', rfl⟩ : ∃ e' : EC (side M (h + 1)), e = toE (n := side M h) e' := by
    rcases e with x | y₁ | b | q
    · exact ⟨Sum.inl x, rfl⟩
    · exact absurd rfl (hc y₁)
    · exact ⟨Sum.inr (Sum.inl b), rfl⟩
    · exact ⟨Sum.inr (Sum.inr q), rfl⟩
  rw [ScP.cnd_toE]
  rw [FsP.ste_toE] at he hx
  have hp1 := hN.pk1 h hh
  have hK := hN.K1
  by_cases h1 : ¬ Disjoint (crn e') (RR σ (h + 1)) ∨ toE (n := side M h) e' ∈ ((Str.joinF σ).t h).1
  · by_cases h2 : h + 1 < g.N
    · rw [if_pos h2, not_not] at hx
      have e1 : dpS σ (h + 1) = deepS σ (h + 1) := if_pos h2
      rw [e1] at hx
      refine ScP.cdc_mono P (h + 1) ?_ (okL hσ H h2 e' hx h1)
      have h3 := hN.pkS h h2
      have h4 := hN.K5
      calc 2 * K * P.pk (h + 2) ≤ 2 * K * (256 * P.pk (h + 1)) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = 512 * K * P.pk (h + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by linarith)
    · rw [if_neg h2] at hx
      exact absurd h1.symm hx
  · rw [not_or, not_not] at h1
    by_cases h2 : toE (n := side M h) e' ∈ ((g.p h).geo (RR σ (h + 1))).Far ((Str.joinF σ).t h).1
    · exact okF hN hσ H hy hh e' he h2
    · refine ScP.cdc_mono P (h + 1) ?_ (okB hσ H (fun h hh => numC_ws hN hh) hh e' h1.1 h1.2 h2)
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hK)

/-- **the held data satisfy the conditions.** -/
theorem okw [LamR] (hN : Nm P K D) (hσ : IsFam g σ) (H : Ne P K n σ y w)
    (hy : ∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e) :
    ∀ m h, m + h = g.N → P.OKw K σ (glu n σ w) m h (TT P n σ y w h)
  | 0, _, _ => trivial
  | m + 1, h, e => by
    have hh : h < g.N := by omega
    exact ⟨fun x hx hx2 => okA hN hσ H hh hx hx2, fun x hx => okO hN hσ H hh hx, fun e he hx hc => okStep hN hσ H hy hh e he hx hc, okw hN hσ H hy m (h + 1) (by omega)⟩

/-- the conditions of the unit lattice near the regions. -/
theorem okz (hy : ∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e) : P.OKz K σ y := by
  have key : ∀ e : EC (side M 0), (∃ z ∈ crn e, z ∈ σ.biUnion fun c => ovR 0 c) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e := fun e ⟨z, h1, h2⟩ h3 => by
    obtain ⟨c, hc, h4⟩ := mem_biUnion.1 h2
    exact hy e ⟨z, h1, c, hc, z, h4, by rw [MiP.dT_self]; exact Nat.zero_le _⟩ h3
  refine ⟨fun x hx hd => ?_, fun b hb h1 h2 => ?_, fun q ⟨i, j, hq⟩ hd => ?_⟩
  · exact key (Sum.inl x) ⟨x, mem_singleton_self _, hx⟩ (disjoint_singleton_left.2 hd)
  · refine key (Sum.inr (Sum.inl b)) ?_ (disjoint_left.2 fun z hz => ?_)
    · rcases hb with hb | hb
      · exact ⟨_, mem_insert_self _ _, hb⟩
      · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), hb⟩
    · rcases mem_insert.1 hz with rfl | h5
      · exact h1
      · rw [mem_singleton.1 h5]; exact h2
  · obtain ⟨d0, d1, d2, d3⟩ := WiP.crn4 (S := fun x => x ∉ dpS σ 0) hd
    have hcr : ∀ i j : Fin 2, q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2 ∈ crn (Sum.inr (Sum.inr q) : EC (side M 0)) := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [crn]
    refine key (Sum.inr (Sum.inr q)) ⟨_, hcr i j, hq⟩ (disjoint_left.2 fun z hz => ?_)
    rcases mem_insert.1 hz with rfl | hz
    · exact d0
    rcases mem_insert.1 hz with rfl | hz
    · exact d1
    rcases mem_insert.1 hz with rfl | hz
    · exact d2
    · rw [mem_singleton.1 hz]; exact d3

end

end

end HoP
end PaperLean

/-!
# What nonvanishing region factors imply; the region factor reads the unit lattice near its region
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace HoP

noncomputable section

open NewLeanP5 (dT)
open FsP (Agd)
open TsP (plE)

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ}

theorem ite_ne {A : Prop} {_ : Decidable A} (h : (if A then (1 : ℝ) else 0) ≠ 0) : A := by
  by_contra hn; exact h (if_neg hn)

/-! ## nonvanishing factors -/

theorem eh_top (hN : g.N = n + 1) : P.p.eh (n + 1) = P.p.e₀ := by
  have h1 : g.N - (n + 1) = 0 := by omega
  unfold Par.eh; rw [h1, pow_zero, mul_one]

/-- the true curvature of a plaquette without a free integer is the principal one. -/
theorem ftr_off [LamR] (c : Str g.p) (y : Yy (side M 0)) (w : HV n c) {q : Pl (5 * side M n)} (hq : q ∉ Pfc n c) : P.ftr n c y w q = P.fpr n c y w q := by
  unfold RPar.ftr; rw [dif_neg hq, mul_zero, add_zero]

/-- the cutoffs of the first step. -/
theorem chC_cdc [LamR] (hN : g.N = n + 1) (he : 0 < P.p.e₀) (c : Str g.p) (y : Yy (side M 0)) (w : HV n c) (e : EC (side M (n + 1))) (h1 : toE (n := side M n) e ∈ ((g.p n).geo (RR (g := g) {c} (n + 1))).EE) (h2 : toE (n := side M n) e ∉ (c.t n).1)
    (h3 : TsP.chC P n c y w (toE (n := side M n) e) ≠ 0) : P.cdc (n + 1) (P.pk (n + 1)) (P.fldC n c y w (n + 1)) e := by
  rcases e with x | b | q
  · exact (ScP.cnd_toE _ _ (P.fldC n c y w n).1 (Sum.inl x)).1 (ite_ne h3)
  · exact (ScP.cnd_toE _ _ (P.fldC n c y w n).1 (Sum.inr (Sum.inl b))).1 (ite_ne h3)
  · have hq : q ∉ Pfc n c := fun h => by
      rcases (TsP.pfc_iff c q).1 h with h4 | h4
      · exact h4 (by have := (ScP.mem_EE _ _).1 h1; rwa [FsP.ste_toE] at this)
      · exact h2 h4
    have h4 : |P.ftr n c y w q| ≤ P.pk (n + 1) := ite_ne h3
    rw [ftr_off c y w hq] at h4
    show |Complex.arg (plaqU (cl (m := 5 * side M n) (P.fldC n c y w (n + 1)).2) q)| / P.p.eh (n + 1) ≤ P.pk (n + 1)
    rw [eh_top hN]
    refine le_trans (le_of_eq ?_) h4
    unfold RPar.fpr
    rw [abs_div, abs_of_pos he]

/-- nonvanishing region factors give the facts `Ne`. -/
theorem ne_of [LamR] (hN : g.N = n + 1) (he : 0 < P.p.e₀) {σ : Fam g} {y : Yy (side M 0)} {w : ∀ c : ↥σ, HV n c.1} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} (H : ∀ c : ↥σ, P.Rgc n c.1 y (w c) K X ≠ 0) : Ne P K n σ y w := by
  have h1 : ∀ c : ↥σ, TsP.thC P n c.1 y (w c) K ≠ 0 ∧ ∀ h ∈ range n, P.tC n c.1 y (w c) K h ≠ 0 := fun c => by
    have h2 := H c
    rw [Rgc_eq, TsP.zC_eq] at h2
    have h3 := left_ne_zero_of_mul h2
    have h4 := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h2)
    have h5 := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h3)
    exact ⟨right_ne_zero_of_mul h5, prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h4))⟩
  refine ⟨fun h hh c => ?_, fun h hh c e a1 a2 => ?_⟩
  · rcases Nat.lt_or_ge h n with hn | hn
    · have h2 := (h1 c).2 h (mem_range.2 hn)
      refine ⟨_, _, left_ne_zero_of_mul h2, fun e _ _ h3 => ?_⟩
      exact (ScP.cnd_toE _ _ (P.fldC n c.1 y (w c) h).1 e).1 (ite_ne h3)
    · obtain rfl : h = n := by omega
      exact ⟨_, _, (h1 c).1, fun e a1 a2 a3 => chC_cdc hN he c.1 y (w c) e a1 a2 a3⟩
  · have h2 := (h1 c).2 h (mem_range.2 (by omega))
    exact ite_ne (right_ne_zero_of_mul h2) e a1 a2

/-! ## the region factor reads the unit lattice near its region -/

/-- the factor of a structure depends on the numbers at the removed cubes only. -/
theorem Theta_cg {E Q : Type} [Fintype E] [LinearOrder E] [Fintype Q] (G : Geo E Q) (x x' : Geo.Num E Q) (s : Finset E × Finset E × Finset Q) (hs : G.IsStr s) (h1 : ∀ e, G.tch e ⊆ G.rem' s.1 s.2.1 s.2.2 → x.chi e = x'.chi e)
    (h2 : ∀ q, x.w s.1 q = x'.w s.1 q) (h3 : ∀ q ∈ G.rem' s.1 s.2.1 s.2.2, x.s s.1 q = x'.s s.1 q) (h4 : x.W' s.1 = x'.W' s.1) : G.Theta x s = G.Theta x' s := by
  have ht := (ThP.edge_at G x s hs).2.1
  have a1 : ∀ e ∈ s.1, x.chi e = x'.chi e := fun e he => h1 e (ht e (mem_union_left _ (mem_union_left _ (mem_union_left _ he))))
  have a2 : ∀ e ∈ G.EE \ (s.1 ∪ G.Far s.1), x.chi e = x'.chi e := fun e he => h1 e (ht e (mem_union_left _ (mem_union_left _ (mem_union_right _ he))))
  have a3 : ∀ e ∈ s.2.1, x.chi e = x'.chi e := fun e he => h1 e (ht e (mem_union_left _ (mem_union_right _ he)))
  have a4 : ∀ e ∈ G.Low s.1 s.2.1, x.chi e = x'.chi e := fun e he => h1 e (ht e (mem_union_right _ he))
  have b1 : ∀ q ∈ G.tst s.1 s.2.1 s.2.2, x.s s.1 q = x'.s s.1 q := fun q hq => h3 q (ThP.tst_sub_rem G _ _ _ hq)
  unfold Geo.Theta
  rw [prod_congr rfl fun e he => by rw [a1 e he], prod_congr (s₁ := G.EE \ (s.1 ∪ G.Far s.1)) rfl fun e he => a2 e he, prod_congr (s₁ := s.2.1) rfl fun e he => by rw [a3 e he],
    prod_congr (s₁ := G.Low s.1 s.2.1) rfl fun e he => a4 e he, prod_congr (s₁ := (univ \ G.dil 2 (G.AA s.1)) \ G.tst s.1 s.2.1 s.2.2) rfl fun q _ => h2 q, prod_congr (s₁ := G.tst s.1 s.2.1 s.2.2 \ s.2.2) rfl fun q hq => b1 q (mem_sdiff.1 hq).1,
    prod_congr (s₁ := s.2.2) rfl fun q hq => by rw [h2 q, b1 q (hs.2.2.2 hq)], h4]

variable (c : Str g.p) (y y' : Yy (side M 0)) (w : HV n c)

/-- the sites of the unit lattice that the region factor reads. -/
def S0 (P : RPar g) (c : Str g.p) : Finset (Si (side M 0)) := univ.filter fun x => ∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1

variable {c y y'}

theorem ag_step [LamR] {h : ℕ} (hh : h < g.N) (H : Agd (RR {c} h) (P.fldC n c y w h) (P.fldC n c y' w h)) : Agd (HO {c} h) (P.fldC n c y w (h + 1)) (P.fldC n c y' w (h + 1)) := by
  refine FsP.cn_agd (GeP.HO_blk {c} h) (Subset.refl _) (Subset.refl _) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  rw [← UnR.RR_lt _ hh]; exact H

theorem ovR_sub (P : RPar g) (c : Str g.p) : ovR 0 c ⊆ S0 P c := fun x hx => ScP.mem_flt.2 ⟨mem_univ _, x, hx, by rw [MiP.dT_self]; exact Nat.zero_le _⟩
theorem RR0_sub (c : Str g.p) : RR {c} 0 ⊆ ovR 0 c := fun x hx => (FsP.mem_ovR0 c x).2 (mem_union_left _ (by rw [GeP.RR_single] at hx; exact hx))

theorem ag_RR [LamR] (H : Agd (S0 P c) y y') : ∀ h, h ≤ g.N → Agd (RR {c} h) (P.fldC n c y w h) (P.fldC n c y' w h)
  | 0, _ => H.mono ((RR0_sub c).trans (ovR_sub P c))
  | h + 1, hh => (ag_step w (show h < g.N by omega) (ag_RR H h (by omega))).mono (UnR.RR_sub_HO _ h)

theorem ag_HO [LamR] (H : Agd (S0 P c) y y') {h : ℕ} (hh : h < g.N) : Agd (HO {c} h) (P.fldC n c y w (h + 1)) (P.fldC n c y' w (h + 1)) := ag_step w hh (ag_RR w H h hh.le)

/-- the windows of the numbers of the component. -/
theorem ag_win [LamR] (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (H : Agd (S0 P c) y y') {h : ℕ} (hh : h < g.N) (hR : FsP.Rd P h) (t : ℝ) {x : Si (side M (h + 1))} (hx : x ∈ HO {c} h) :
    P.winL h t (P.fldC n c y w (h + 1)) (P.fldC n c y w h) x = P.winL h t (P.fldC n c y' w (h + 1)) (P.fldC n c y' w h) x := by
  have key : ∃ S : Finset (Si (side M h)), (∀ z, dT z (bl (n := side M h) x) ≤ P.s h → z ∈ S) ∧ Agd S (P.fldC n c y w h) (P.fldC n c y' w h) := by
    cases h with
    | zero =>
      refine ⟨S0 P c, fun z hz => ScP.mem_flt.2 ⟨mem_univ _, bl (n := side M 0) x, RR0_sub c ((UnR.mem_HO_iff _ hh x).1 hx), Nat.le_succ_of_le hz⟩, H⟩
    | succ i =>
      refine ⟨HO {c} i, fun z hz => ?_, ag_HO w H (by omega)⟩
      by_contra hn
      have h1 := GeP.far_RR (hp i (by omega)) hn ((UnR.mem_HO_iff _ hh x).1 hx)
      have h2 := hs i hh
      have h3 : dT z (bl (n := side M (i + 1)) x) ≤ P.s (i + 1) := hz
      omega
  obtain ⟨S, h1, h2⟩ := key
  exact FsP.winL_agd hR t hx hx rfl (fun _ _ => rfl) h1 h2

/-- the factor of the structure of a step. -/
theorem ag_Theta [LamR] (hc : IsComp g c) (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (H : Agd (S0 P c) y y') {h : ℕ} (hh : h < g.N) (hR : FsP.Rd P h) {chi chi' : El (side M h) → ℝ} {W W' : Finset (El (side M h)) → ℝ}
    (h1 : ∀ e, ste e ⊆ HO {c} h → chi e = chi' e) (h2 : ∀ V, W V = W' V) :
    ((g.p h).geo (RR (g := g) {c} (h + 1))).Theta (P.numC n c y w K h chi W) (c.t h) = ((g.p h).geo (RR (g := g) {c} (h + 1))).Theta (P.numC n c y' w K h chi' W') (c.t h) := by
  have hst : ((g.p h).geo (RR (g := g) {c} (h + 1))).IsStr (c.t h) := by rw [GeP.RR_single]; exact hc.1.1 h hh
  have hq : ∀ q ∈ ((g.p h).geo (RR (g := g) {c} (h + 1))).rem' (c.t h).1 (c.t h).2.1 (c.t h).2.2, ∀ t, ∏ x ∈ univ.filter (fun x => (g.p h).pav x = q), P.winL h t (P.fldC n c y w (h + 1)) (P.fldC n c y w h) x =
      ∏ x ∈ univ.filter (fun x => (g.p h).pav x = q), P.winL h t (P.fldC n c y' w (h + 1)) (P.fldC n c y' w h) x := fun q hq t =>
    prod_congr rfl fun x hx => ag_win w hp hs H hh hR t ((FsP.mem_HO1 c h x).2 (by rw [(ScP.mem_flt.1 hx).2]; exact hq))
  refine Theta_cg _ _ _ _ hst (fun e he => h1 e fun x hx => (FsP.mem_HO1 c h x).2 (he (mem_image_of_mem _ hx))) (fun q => ?_) (fun q hq' => hq q hq' _) (h2 _)
  show (if _ then _ else _) = if _ then _ else _
  split_ifs with h3
  · exact hq q h3 _
  · rfl

theorem ag_kC [LamR] (H : Agd (S0 P c) y y') {h : ℕ} (hh : h < g.N) : P.kC n c y w h = P.kC n c y' w h := by
  refine prod_congr rfl fun y₁ hy₁ => ?_
  have h1 : kerX (n := side M h) (P.fldC n c y w h) (P.fldC n c y w (h + 1)) y₁ = kerX (n := side M h) (P.fldC n c y' w h) (P.fldC n c y' w (h + 1)) y₁ :=
    FsP.kerX_agd ((ag_RR w H h hh.le).1 y₁ hy₁) fun t => (ag_HO w H hh).1 _ ((UnR.mem_HO_iff _ hh _).2 (by rw [show bl (n := side M h) (pt (n := side M h) y₁ t) = y₁ from AvP.bl_pt _ _]; exact hy₁))
  rw [h1]

theorem crn_held {h : ℕ} (hh : h < g.N) (c : Str g.p) (e : EC (side M (h + 1))) (he : ¬ Disjoint (crn e) (RR (g := g) {c} (h + 1)) ∨ toE (n := side M h) e ∈ (c.t h).1) : crn e ⊆ HO {c} h :=
  fun _ hx => TsP.elt_held hh c e he hx (by rw [MiP.dT_self]; exact Nat.zero_le _)

theorem ag_tC [LamR] (hc : IsComp g c) (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (H : Agd (S0 P c) y y') {h : ℕ} (hh : h < g.N) (hR : FsP.Rd P h) : P.tC n c y w K h = P.tC n c y' w K h := by
  unfold RPar.tC
  rw [ag_Theta (chi := P.chiS h (P.fldC n c y w (h + 1)) (P.fldC n c y w h).1) (chi' := P.chiS h (P.fldC n c y' w (h + 1)) (P.fldC n c y' w h).1) (W := fun _ => 1) (W' := fun _ => 1) w hc hp hs H hh hR
    (fun e he => FsP.chiS_agd (ag_HO w H hh) (by rw [← UnR.RR_lt _ hh]; exact ag_RR w H h hh.le) he) fun _ => rfl]
  have h1 : (∀ e : EC (side M (h + 1)), Disjoint (crn e) (Dps c (h + 1)) → (¬ Disjoint (crn e) (RR (g := g) {c} (h + 1)) ∨ toE (n := side M h) e ∈ (c.t h).1) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) (P.fldC n c y w (h + 1)) e) ↔
      ∀ e : EC (side M (h + 1)), Disjoint (crn e) (Dps c (h + 1)) → (¬ Disjoint (crn e) (RR (g := g) {c} (h + 1)) ∨ toE (n := side M h) e ∈ (c.t h).1) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) (P.fldC n c y' w (h + 1)) e :=
    forall_congr' fun e => forall_congr' fun _ => forall_congr' fun h2 => FsP.cdc_agd (ag_HO w H hh) _ (crn_held hh c e h2)
  simp only [h1]

theorem crn_dT {m : ℕ} [NeZero m] (e : EC m) {z z' : Si m} (h : z ∈ crn e) (h' : z' ∈ crn e) : dT z z' ≤ 1 := by
  rcases e with x | b | q
  · rw [mem_singleton.1 h, mem_singleton.1 h', MiP.dT_self]; exact Nat.zero_le _
  · have key : ∀ z ∈ crn (Sum.inr (Sum.inl b) : EC m), TsP.cb b.1 z := fun z hz => by
      rcases mem_insert.1 hz with rfl | h2
      · exact TsP.cb_self _
      · rw [mem_singleton.1 h2]; exact TsP.cb_ev (TsP.cb_self _) rfl
    exact TsP.cb_dT (key z h) (key z' h')
  · exact TsP.cb_dT (TsP.cb_pl (TsP.cb_self q.1) q.2 rfl rfl z h) (TsP.cb_pl (TsP.cb_self q.1) q.2 rfl rfl z' h')

theorem ag_uC (H : Agd (S0 P c) y y') : P.uC c y K = P.uC c y' K := by
  have h1 : (∀ e : EC (side M 0), Disjoint (crn e) (Dps c 0) → ¬ Disjoint (crn e) (ovR 0 c) → P.cdc 0 (2 * K * P.pk 1) y e) ↔ ∀ e : EC (side M 0), Disjoint (crn e) (Dps c 0) → ¬ Disjoint (crn e) (ovR 0 c) → P.cdc 0 (2 * K * P.pk 1) y' e :=
    forall_congr' fun e => forall_congr' fun _ => forall_congr' fun h2 => FsP.cdc_agd H _ fun x hx => by
      obtain ⟨z, h3, h4⟩ := not_disjoint_iff.1 h2
      exact ScP.mem_flt.2 ⟨mem_univ _, z, h4, (crn_dT e hx h3).trans (Nat.le_add_left _ _)⟩
  unfold RPar.uC
  simp only [h1]

/-! ### the first step -/

theorem ag_fpr [LamR] (hh : n < g.N) (H : Agd (S0 P c) y y') {q : Pl (5 * side M n)} (hq : crn (plE q) ⊆ HO {c} n) : P.fpr n c y w q = P.fpr n c y' w q := by
  have h5 : plaqU (cl (m := side M (n + 1)) (P.fldC n c y w (n + 1)).2) q = plaqU (cl (m := side M (n + 1)) (P.fldC n c y' w (n + 1)).2) q :=
    FsP.plaqU_agd (ag_HO w H hh) (q := q) (hq (mem_insert_self _ _)) (hq (mem_insert_of_mem (mem_insert_self _ _))) (hq (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) (hq (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
  exact congrArg (fun z : ℂ => Complex.arg z / P.p.e₀) h5

theorem ag_ftr [LamR] (hh : n < g.N) (H : Agd (S0 P c) y y') {q : Pl (5 * side M n)} (hq : crn (plE q) ⊆ HO {c} n) : P.ftr n c y w q = P.ftr n c y' w q := by
  unfold RPar.ftr; rw [ag_fpr w hh H hq]

theorem ag_mfd [LamR] (hh : n < g.N) (H : Agd (S0 P c) y y') {q : Pl (5 * side M n)} (hq : crn (plE q) ⊆ HO {c} n) : P.mfd n c y w q = P.mfd n c y' w q := by
  have h6 : curvC (n := 5 * side M n) P.p.e₀ (P.fldC n c y w (n + 1)).2 (fun _ => 0) q = curvC (n := 5 * side M n) P.p.e₀ (P.fldC n c y' w (n + 1)).2 (fun _ => 0) q :=
    TsP.curvC_agd (m := side M (n + 1)) (ag_HO w H hh) (q := q) (hq (mem_insert_self _ _)) (hq (mem_insert_of_mem (mem_insert_self _ _))) (hq (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) (hq (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))) _ _
  unfold RPar.mfd
  rw [ag_ftr w hh H hq, h6]

theorem ag_k3 [LamR] (hh : n < g.N) (H : Agd (S0 P c) y y') : TsP.k3 P n c y w = TsP.k3 P n c y' w := by
  have h1 : (∀ x : Si (5 * side M n), hasF (Pfc n c) x → HiggsIF.dPlaq (P.mfd n c y w) x = 0) ↔ ∀ x : Si (5 * side M n), hasF (Pfc n c) x → HiggsIF.dPlaq (P.mfd n c y' w) x = 0 := by
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    obtain ⟨q, hq, h1⟩ := hx
    have h2 : TsP.cb x q.1 := by
      rcases h1 with h1 | ⟨ν, _, _, h1⟩
      · rw [h1]; exact TsP.cb_self x
      · rw [h1]; exact TsP.cb_ev (TsP.cb_self x) rfl
    rw [TsP.dPl_congr (k := P.mfd n c y w) (k' := P.mfd n c y' w) fun q' hq' => ag_mfd w hh H fun z hz => TsP.elt_held hh c (plE q) ((TsP.pfc_iff c q).1 hq) (mem_insert_self _ _) (TsP.cb_dT (hq'.crn z hz) h2)]
  unfold TsP.k3
  simp only [h1]

theorem ag_e2 [LamR] (hh : n < g.N) (H : Agd (S0 P c) y y') : TsP.e2 P n c y w = TsP.e2 P n c y' w := by
  have hA := ag_HO (n := n) w H hh
  unfold TsP.e2
  dsimp only
  refine congrArg Real.exp (congrArg₂ (fun a b : ℝ => -a - 1 / 2 * b) (sum_congr rfl fun q hq => ?_) (sum_congr rfl fun q hq => ?_))
  · have h0 : q ∈ crn (Sum.inl q : EC (side M (n + 1))) := mem_singleton_self _
    have ht : ¬ Disjoint (crn (Sum.inl q : EC (side M (n + 1)))) (RR (g := g) {c} (n + 1)) := not_disjoint_iff.2 ⟨q, h0, hq⟩
    have h1 : ∀ z, dT z q ≤ 1 → z ∈ HO {c} n := fun z hz => TsP.elt_held hh c (Sum.inl q) (Or.inl ht) h0 hz
    have hq0 := h1 q (by rw [MiP.dT_self]; exact Nat.zero_le _)
    have h2 : (P.fldC n c y w (n + 1)).1 q = (P.fldC n c y' w (n + 1)).1 q := hA.1 q hq0
    have h3 : ∀ μ, covD (cl (m := side M (n + 1)) (P.fldC n c y w (n + 1)).2) (P.fldC n c y w (n + 1)).1 (q, μ) = covD (cl (m := side M (n + 1)) (P.fldC n c y' w (n + 1)).2) (P.fldC n c y' w (n + 1)).1 (q, μ) := fun μ => by
      have h4 : q + ev _ μ ∈ HO {c} n := h1 _ (by rw [MiP.dT_comm]; exact MiP.dT_ev1 _ _)
      unfold covD cl
      rw [hA.1 _ hq0, hA.1 _ h4, hA.2 (q, μ) hq0 h4]
    have h5 : ∀ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = q), P.ftr n c y w r = P.ftr n c y' w r := fun r hr => by
      refine ag_ftr w hh H (crn_held hh c (plE r) (Or.inl (not_disjoint_iff.2 ⟨q, ?_, hq⟩)))
      have h6 := (ScP.mem_flt.1 hr).2
      exact h6 ▸ (mem_insert_self _ _ : r.1 ∈ crn (plE r))
    have h6 : (∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = q), P.ftr n c y w r ^ 2) = ∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = q), P.ftr n c y' w r ^ 2 := sum_congr rfl fun r hr => by rw [h5 r hr]
    have h7 : (∑ μ : Fin 3, ‖covD (cl (m := side M (n + 1)) (P.fldC n c y w (n + 1)).2) (P.fldC n c y w (n + 1)).1 (q, μ)‖ ^ 2) = ∑ μ : Fin 3, ‖covD (cl (m := side M (n + 1)) (P.fldC n c y' w (n + 1)).2) (P.fldC n c y' w (n + 1)).1 (q, μ)‖ ^ 2 := sum_congr rfl fun μ _ => by rw [h3 μ]
    exact congrArg₂ (fun a b : ℝ => a + b) (congrArg₂ (fun a b : ℝ => a + b) (congrArg₂ (fun a b : ℝ => a + b) (congrArg (fun a : ℝ => 1 / 2 * a) h7) (congrArg (fun z : ℂ => lamR * P.p.e₀ ^ 2 * (‖z‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2) h2)) (congrArg (fun a : ℝ => 1 / 2 * a) h6))
      (congrArg (fun z : ℂ => P.μ₀ * (P.p.e₀ ^ 2 * ‖z‖ ^ 2 - P.p.x₀ ^ 2)) h2)
  · have h1 := TsP.pfc_held hh c (ScP.mem_flt.1 hq).1
    rw [ag_ftr w hh H h1, ag_fpr w hh H h1]

theorem ag_thC [LamR] (hc : IsComp g c) (hh : n < g.N) (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (H : Agd (S0 P c) y y') (hR : FsP.Rd P n) : TsP.thC P n c y w K = TsP.thC P n c y' w K := by
  refine ag_Theta w hc hp hs H hh hR (fun e he => ?_) fun V => ?_
  · have key := FsP.chiS_agd (ag_HO w H hh) (by rw [← UnR.RR_lt _ hh]; exact ag_RR w H n hh.le) he
    rcases e with x | y₁ | b | q
    · exact key
    · exact key
    · exact key
    · show (if |P.ftr n c y w q| ≤ P.pk (n + 1) then (1 : ℝ) else 0) = if |P.ftr n c y' w q| ≤ P.pk (n + 1) then 1 else 0
      rw [ag_ftr w hh H (show crn (plE q) ⊆ HO {c} n from he)]
  · have h1 : ∀ q ∈ Pfc n c, (P.ftr n c y w q = P.fpr n c y w q ↔ P.ftr n c y' w q = P.fpr n c y' w q) := fun q hq => by rw [ag_ftr w hh H (TsP.pfc_held hh c hq), ag_fpr w hh H (TsP.pfc_held hh c hq)]
    unfold TsP.wC
    have h2 : (∀ q ∈ Pfc n c, (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∈ ((g.p n).geo (RR (g := g) {c} (n + 1))).EE → (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∉ V → P.ftr n c y w q = P.fpr n c y w q) ↔
        ∀ q ∈ Pfc n c, (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∈ ((g.p n).geo (RR (g := g) {c} (n + 1))).EE → (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∉ V → P.ftr n c y' w q = P.fpr n c y' w q :=
      forall_congr' fun q => forall_congr' fun hq => forall_congr' fun _ => forall_congr' fun _ => h1 q hq
    simp only [h2]

/-- **the region factor reads the unit lattice near its region**, if the observables read the plaquettes of their boxes. -/
theorem ag_Rgc [LamR] (hN : g.N = n + 1) (hc : IsComp g c) (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (hR : ∀ h, h < g.N → FsP.Rd P h) (H : Agd (S0 P c) y y') {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}
    (hX : ∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F') : P.Rgc n c y w K X = P.Rgc n c y' w K X := by
  have hh : n < g.N := by omega
  have a1 : (∏ h ∈ range (n + 1), P.kC n c y w h) = ∏ h ∈ range (n + 1), P.kC n c y' w h := prod_congr rfl fun h hr => ag_kC w H (show h < g.N by have := mem_range.1 hr; omega)
  have a2 : (∏ h ∈ range n, P.tC n c y w K h) = ∏ h ∈ range n, P.tC n c y' w K h := prod_congr rfl fun h hr => ag_tC w hc hp hs H (show h < g.N by have := mem_range.1 hr; omega) (hR h (by have := mem_range.1 hr; omega))
  have a3 : (∏ i ∈ c.mks, X i (P.ftr n c y w)) = ∏ i ∈ c.mks, X i (P.ftr n c y' w) := by
    refine prod_congr rfl fun i hi => hX i _ _ fun q hq => ag_ftr w hh H (crn_held hh c (plE q) (Or.inl (not_disjoint_iff.2 ⟨q.1, mem_insert_self _ _, ?_⟩)))
    rw [GeP.RR_single]
    have h1 : SbP.Rr g c (n + 1) = c.mks.biUnion fun i => g.bx i (n + 1) := by
      show Str.R c g.N g.bx (n + 1) = _
      rw [Str.R, if_neg (by omega)]
    rw [h1]
    exact mem_biUnion.2 ⟨i, hi, hq _ (mem_insert_self _ _)⟩
  have a4 : P.zC n c y w K X = P.zC n c y' w K X := by
    rw [TsP.zC_eq, TsP.zC_eq, a3, ag_e2 w hh H, ag_k3 w hh H, ag_thC w hc hh hp hs H (hR n hh)]
  rw [Rgc_eq, Rgc_eq, a1, a2, a4, ag_uC H]

end

end

end HoP
end PaperLean

/-!
# The region factor is measurable, first part: the configurations of a component
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace HoP

noncomputable section

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ} {c : Str g.p}

/-- the held labels of a component at one step. -/
theorem glu_ex (w : HV n c) {i : ℕ} (hi : i < n + 1) : gluc n c w i = exH (H := HO (g := g) {c} i) (w.1 ⟨i, hi⟩) := by
  refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
  · show (if e : i < n + 1 ∧ x ∈ HO (g := g) {c} i then (w.1 ⟨i, e.1⟩).1 ⟨x, e.2⟩ else 0) = if e : x ∈ HO (g := g) {c} i then (w.1 ⟨i, hi⟩).1 ⟨x, e⟩ else 0
    by_cases hx : x ∈ HO (g := g) {c} i
    · rw [dif_pos ⟨hi, hx⟩, dif_pos hx]
    · rw [dif_neg fun h => hx h.2, dif_neg hx]
  · show (if e : i < n + 1 ∧ b.1.1 ∈ HO (g := g) {c} i then (w.1 ⟨i, e.1⟩).2 ⟨b, e.2⟩ else 0) = if e : b.1.1 ∈ HO (g := g) {c} i then (w.1 ⟨i, hi⟩).2 ⟨b, e⟩ else 0
    by_cases hx : b.1.1 ∈ HO (g := g) {c} i
    · rw [dif_pos ⟨hi, hx⟩, dif_pos hx]
    · rw [dif_neg fun h => hx h.2, dif_neg hx]

theorem fldC_succ [LamR] (y : Yy (side M 0)) (w : HV n c) {i : ℕ} (hi : i < n + 1) : P.fldC n c y w (i + 1) = P.cnX i (HO (g := g) {c} i) (P.fldC n c y w i) (w.1 ⟨i, hi⟩, 0) := by
  have h1 := OsP.cnf_held (h := i) (H := HO (g := g) {c} i) P.p (P.s i) P.c₇ (gluc n c w) _ (glu_ex w hi) (P.fldC n c y w i) 0
  have h2 := OsP.cnX_eq (P := P) (h := i) (H := HO (g := g) {c} i) (P.fldC n c y w i) (w.1 ⟨i, hi⟩, 0)
  have h3 : ∀ u, exL (h := i) (H := HO (g := g) {c} i) 0 u = 0 := fun u => by unfold exL; split_ifs <;> rfl
  simp only [h3] at h2
  exact h1.trans h2.symm

/-- the variables of one step. -/
abbrev Hh (g : Geom M κ) (c : Str g.p) (i : ℕ) : Type := HX (M := M) i (HO (g := g) {c} i)
abbrev Ll (g : Geom M κ) (c : Str g.p) (i : ℕ) : Type := LX (M := M) i (HO (g := g) {c} i)

theorem ms_st (i : ℕ) (hi : i < n + 1) : Measurable fun z : Yy (side M 0) × HV n c => (z.2.1 ⟨i, hi⟩ : Hh g c i) := by
  have h1 : Measurable fun z : Yy (side M 0) × HV n c => z.2.1 := measurable_fst.comp measurable_snd
  exact (measurable_pi_apply (⟨i, hi⟩ : Fin (n + 1))).comp h1

theorem ms_cnS [LamR] {Ω : Type} [MeasurableSpace Ω] {i : ℕ} (L : ScP.Law P i) {f : Ω → Yy (side M i)} {q : Ω → Hh g c i} (hf : Measurable f) (hq : Measurable q) : Measurable fun z => P.cnX i (HO (g := g) {c} i) (f z) (q z, 0) := by
  have h1 : Measurable fun z => ((q z, 0) : Hh g c i × Ll g c i) := hq.prodMk measurable_const
  have h2 : Measurable fun z => (f z, ((q z, 0) : Hh g c i × Ll g c i)) := hf.prodMk h1
  have h3 := (OsP.ms_cnX (H := HO (g := g) {c} i) L).comp h2
  exact h3

/-- the configurations of a component. -/
theorem ms_fldC [LamR] (hN : g.N = n + 1) (L : ∀ h, h < g.N → ScP.Law P h) (i : ℕ) (hi : i ≤ g.N) : Measurable fun z : Yy (side M 0) × HV n c => P.fldC n c z.1 z.2 i := by
  induction i with
  | zero => exact measurable_fst
  | succ i ih =>
    have hy := ih (by omega)
    have hi' : i < n + 1 := by omega
    have e : (fun z : Yy (side M 0) × HV n c => P.fldC n c z.1 z.2 (i + 1)) = fun z => P.cnX i (HO (g := g) {c} i) (P.fldC n c z.1 z.2 i) (z.2.1 ⟨i, hi'⟩, 0) := funext fun z => fldC_succ z.1 z.2 hi'
    rw [e]
    exact ms_cnS (L i (by omega)) hy (ms_st i hi')

end

end

end HoP
end PaperLean

/-!
# The region factor is measurable, second part: the factors for abstract measurable families of configurations
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace HoP

noncomputable section

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {Ω : Type} [MeasurableSpace Ω]

theorem ma_ker {h : ℕ} {f : Ω → Yy (side M h)} {F : Ω → Yy (5 * side M h)} (hf : Measurable f) (hF : Measurable F) (y₁ : Si (side M h)) : Measurable fun z => kerX (n := side M h) (f z) (F z) y₁ := by
  have h1 : Measurable fun z => ((f z, F z) : Yy (side M h) × Yy (5 * side M h)) := hf.prodMk hF
  have h2 := OsP.ms_kerX (n := side M h) y₁
  have h3 := h2.comp h1
  exact h3

theorem ma_two {h : ℕ} {f : Ω → Yy (side M h)} {F : Ω → Yy (5 * side M h)} (hf : Measurable f) (hF : Measurable F) : Measurable fun z => ((F z, f z) : Yy (5 * side M h) × Yy (side M h)) := hF.prodMk hf

theorem ma_win [LamR] {h : ℕ} (L : ScP.Law P h) {f : Ω → Yy (side M h)} {F : Ω → Yy (5 * side M h)} (hf : Measurable f) (hF : Measurable F) (t : ℝ) (x : Si (side M (h + 1))) : Measurable fun z => P.winL h t (F z) (f z) x := by
  have h2 := ScP.ms_winL L t x
  have h1 := ma_two hf hF
  have h3 := h2.comp h1
  exact h3

theorem ma_chi {h : ℕ} {f : Ω → Yy (side M h)} {F : Ω → Yy (5 * side M h)} (hf : Measurable f) (hF : Measurable F) (e : El (side M h)) : Measurable fun z => P.chiS h (F z) (f z).1 e := by
  have h2 := ScP.ms_chiS (P := P) (h := h) e
  have h1 := ma_two hf hF
  have h3 := h2.comp h1
  exact h3

theorem ma_cdc {i : ℕ} {F : Ω → Yy (side M i)} (hF : Measurable F) (t : ℝ) (e : EC (side M i)) : Measurable fun z => P.cdc i t (F z) e := by
  have h2 := ScP.ms_cdc P i t e
  have h3 := h2.comp hF
  exact h3

theorem ma_arg {m : ℕ} [NeZero m] {F : Ω → Yy m} (hF : Measurable F) (q : Pl m) : Measurable fun z => Complex.arg (plaqU (cl (F z).2) q) := by
  have h2 := ScP.ms_plaq (n := m) q
  have h3 := h2.comp hF
  have h4 := Complex.measurable_arg.comp h3
  exact h4

theorem ma_curv {m : ℕ} [NeZero m] {F : Ω → Yy m} (hF : Measurable F) (e : ℝ) (q : Pl m) : Measurable fun z => curvC e (F z).2 (fun _ => 0) q := by
  have h2 : Measurable fun Y : Yy m => curvC e Y.2 (fun _ => 0) q := measurable_pi_iff.1 (StP.meas_curvC e fun _ => 0) q
  have h3 := h2.comp hF
  exact h3

theorem ma_site {m : ℕ} [NeZero m] {F : Ω → Yy m} (hF : Measurable F) (x : Si m) : Measurable fun z => (F z).1 x := by
  have h2 := ScP.ms_site (n := m) x
  have h3 := h2.comp hF
  exact h3

theorem ma_covD {m : ℕ} [NeZero m] {F : Ω → Yy m} (hF : Measurable F) (b : Bo m) : Measurable fun z => covD (cl (F z).2) (F z).1 b := by
  have h2 : Measurable fun Y : Yy m => covD (cl Y.2) Y.1 b := by
    unfold covD cl
    exact ((ScP.ms_linkC _).mul (ScP.ms_site _)).sub (ScP.ms_site _)
  have h3 := h2.comp hF
  exact h3

/-- a conjunction over finitely many elements as a factor. -/
theorem ma_all {ι : Type} [Finite ι] {p : Ω → ι → Prop} (h : ∀ e, Measurable fun z => p z e) : Measurable fun z => if ∀ e, p z e then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_setOf.2 (Measurable.forall h)) measurable_const measurable_const

/-- the energy of a site. -/
theorem ma_en {m : ℕ} [NeZero m] {F : Ω → Yy m} (hF : Measurable F) {f : Pl m → Ω → ℝ} (hf : ∀ r, Measurable (f r)) (S : Finset (Pl m)) (q : Si m) (a b b' d μ₀ : ℝ) :
    Measurable fun z => 1 / 2 * ∑ μ : Fin 3, ‖covD (cl (F z).2) (F z).1 (q, μ)‖ ^ 2 + a * (‖(F z).1 q‖ ^ 2 - b) ^ 2 + 1 / 2 * ∑ r ∈ S, f r z ^ 2 + μ₀ * (d * ‖(F z).1 q‖ ^ 2 - b') := by
  have h1 : ∀ μ : Fin 3, Measurable fun z => ‖covD (cl (F z).2) (F z).1 (q, μ)‖ ^ 2 := fun μ => (ma_covD hF (q, μ)).norm.pow_const 2
  have h2 : Measurable fun z => ‖(F z).1 q‖ ^ 2 := (ma_site hF q).norm.pow_const 2
  have h3 : Measurable fun z => ∑ μ : Fin 3, ‖covD (cl (F z).2) (F z).1 (q, μ)‖ ^ 2 := Finset.measurable_sum _ fun μ _ => h1 μ
  have h4 : Measurable fun z => ∑ r ∈ S, f r z ^ 2 := Finset.measurable_sum _ fun r _ => (hf r).pow_const 2
  have h5 : Measurable fun z => (‖(F z).1 q‖ ^ 2 - b) ^ 2 := (h2.sub_const b).pow_const 2
  have h6 : Measurable fun z => d * ‖(F z).1 q‖ ^ 2 - b' := (h2.const_mul d).sub_const b'
  exact (((h3.const_mul _).add (h5.const_mul _)).add (h4.const_mul _)).add (h6.const_mul _)

end

end

end HoP
end PaperLean

/-!
# The region factor is measurable in the unit lattice and the held variables
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace HoP

noncomputable section

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ} {c : Str g.p}

/-- the configuration of the height `h+1` as a configuration of the lattice with `5 n` sites per side. -/
def fE [LamR] (P : RPar g) (n : ℕ) (c : Str g.p) (h : ℕ) (z : Yy (side M 0) × HV n c) : Yy (5 * side M h) := P.fldC n c z.1 z.2 (h + 1)
def fD [LamR] (P : RPar g) (n : ℕ) (c : Str g.p) (h : ℕ) (z : Yy (side M 0) × HV n c) : Yy (side M h) := P.fldC n c z.1 z.2 h

variable [LamR]
variable (hN : g.N = n + 1) (L : ∀ h, h < g.N → ScP.Law P h)
include hN L

theorem ms_fE {h : ℕ} (hh : h < g.N) : Measurable (fE P n c h) := ms_fldC hN L (h + 1) hh
theorem ms_fD {h : ℕ} (hh : h ≤ g.N) : Measurable (fD P n c h) := ms_fldC hN L h hh

theorem ms_kC {h : ℕ} (hh : h < g.N) : Measurable fun z : Yy (side M 0) × HV n c => P.kC n c z.1 z.2 h := by
  have h1 : ∀ y₁, Measurable fun z : Yy (side M 0) × HV n c => Real.pi⁻¹ * Real.exp (-kerX (n := side M h) (fD P n c h z) (fE P n c h z) y₁) := fun y₁ => by
    have h2 := ma_ker (ms_fD (c := c) hN L hh.le) (ms_fE (c := c) hN L hh) y₁
    have h3 := Real.measurable_exp.comp h2.neg
    exact h3.const_mul _
  exact Finset.measurable_prod _ fun y₁ _ => h1 y₁

theorem ms_wn {h : ℕ} (hh : h < g.N) (t : ℝ) (q : (g.p h).Q) : Measurable fun z : Yy (side M 0) × HV n c => ∏ x ∈ univ.filter (fun x => (g.p h).pav x = q), P.winL h t (fE P n c h z) (fD P n c h z) x :=
  Finset.measurable_prod _ fun x _ => ma_win (L h hh) (ms_fD (c := c) hN L hh.le) (ms_fE (c := c) hN L hh) t x

omit hN L in
/-- a conjunction over finitely many elements as a factor, for any decidability. -/
theorem mb_all {Ω ι : Type} [MeasurableSpace Ω] [Finite ι] {p : Ω → ι → Prop} {inst : ∀ z, Decidable (∀ e, p z e)} (h : ∀ e, Measurable fun z => p z e) : Measurable fun z => @ite ℝ (∀ e, p z e) (inst z) 1 0 := by
  have h1 := ma_all h
  obtain rfl : inst = fun z => Classical.propDecidable (∀ e, p z e) := Subsingleton.elim _ _
  exact h1

omit hN L in
theorem mb_one {Ω : Type} [MeasurableSpace Ω] {p : Ω → Prop} {inst : ∀ z, Decidable (p z)} (h : Measurable p) : Measurable fun z => @ite ℝ (p z) (inst z) 1 0 := by
  have h1 : Measurable fun z => @ite ℝ (p z) (Classical.propDecidable _) 1 0 := Measurable.ite (measurableSet_setOf.2 h) measurable_const measurable_const
  obtain rfl : inst = fun z => Classical.propDecidable (p z) := Subsingleton.elim _ _
  exact h1

omit hN L in
/-- the factor of a structure for abstract measurable numbers. -/
theorem ma_Th {Ω E Q : Type} [MeasurableSpace Ω] [Fintype E] [LinearOrder E] [Fintype Q] (G : Geo E Q) (t : Finset E × Finset E × Finset Q) (R : Finset Q) {chi : Ω → E → ℝ} {A B : Ω → Q → ℝ} {W : Ω → Finset E → ℝ} (h1 : ∀ e, Measurable fun z => chi z e) (h2 : ∀ q, Measurable fun z => A z q)
    (h3 : ∀ q, Measurable fun z => B z q) (h4 : ∀ V, Measurable fun z => W z V) : Measurable fun z => G.Theta ⟨chi z, fun _ q => if q ∈ R then A z q else 1, fun _ q => B z q, W z⟩ t := by
  refine ScP.ms_Theta G (fun z => ⟨chi z, fun _ q => if q ∈ R then A z q else 1, fun _ q => B z q, W z⟩) t h1 (fun V q => ?_) (fun V q => h3 q) h4
  show Measurable fun z => if q ∈ R then A z q else 1
  by_cases hq : q ∈ R
  · simp only [if_pos hq]; exact h2 q
  · simp only [if_neg hq]; exact measurable_const

theorem ms_ThC {h : ℕ} (hh : h < g.N) (chi : Yy (side M 0) × HV n c → El (side M h) → ℝ) (W : Yy (side M 0) × HV n c → Finset (El (side M h)) → ℝ) (h1 : ∀ e, Measurable fun z => chi z e) (h2 : ∀ V, Measurable fun z => W z V) :
    Measurable fun z : Yy (side M 0) × HV n c => ((g.p h).geo (RR (g := g) {c} (h + 1))).Theta (P.numC n c z.1 z.2 K h (chi z) (W z)) (c.t h) := by
  have h3 := ms_wn (c := c) hN L hh (K ^ 2 * P.pk (h + 1))
  have h4 := ms_wn (c := c) hN L hh (K * P.pk (h + 1))
  have h5 := ma_Th ((g.p h).geo (RR (g := g) {c} (h + 1))) (c.t h) (((g.p h).geo (RR (g := g) {c} (h + 1))).rem' (c.t h).1 (c.t h).2.1 (c.t h).2.2) h1 h3 h4 h2
  exact h5

theorem ms_chi {h : ℕ} (hh : h < g.N) (e : El (side M h)) : Measurable fun z : Yy (side M 0) × HV n c => P.chiS h (fE P n c h z) (fD P n c h z).1 e := by
  have h1 := ms_fD (c := c) hN L hh.le
  have h2 := ms_fE (c := c) hN L hh
  have h3 := ma_chi (P := P) h1 h2 e
  exact h3

theorem ms_tC {h : ℕ} (hh : h < g.N) : Measurable fun z : Yy (side M 0) × HV n c => P.tC n c z.1 z.2 K h := by
  have h0 := ms_chi (c := c) hN L hh
  have h1 := ms_ThC (K := K) (c := c) hN L hh (fun z => P.chiS h (fE P n c h z) (fD P n c h z).1) (fun _ _ => 1) h0 fun _ => measurable_const
  have h2 : ∀ e : EC (side M (h + 1)), Measurable fun z : Yy (side M 0) × HV n c => (Disjoint (crn e) (Dps c (h + 1)) → (¬ Disjoint (crn e) (RR (g := g) {c} (h + 1)) ∨ toE (n := side M h) e ∈ (c.t h).1) → P.cdc (h + 1) (2 * K * P.pk (h + 2)) (P.fldC n c z.1 z.2 (h + 1)) e) := fun e =>
    Measurable.imp measurable_const (Measurable.imp measurable_const (ma_cdc (P := P) (ms_fldC (c := c) hN L (h + 1) hh) _ e))
  unfold RPar.tC
  refine Measurable.mul h1 ?_
  exact mb_all h2

omit hN L in
theorem ms_uC : Measurable fun z : Yy (side M 0) × HV n c => P.uC c z.1 K := by
  have h2 : ∀ e : EC (side M 0), Measurable fun z : Yy (side M 0) × HV n c => (Disjoint (crn e) (Dps c 0) → ¬ Disjoint (crn e) (ovR 0 c) → P.cdc 0 (2 * K * P.pk 1) z.1 e) := fun e =>
    Measurable.imp measurable_const (Measurable.imp measurable_const (ma_cdc (P := P) measurable_fst _ e))
  unfold RPar.uC
  exact mb_all h2

theorem ms_fpr (hh : n < g.N) (q : Pl (5 * side M n)) : Measurable fun z : Yy (side M 0) × HV n c => P.fpr n c z.1 z.2 q := by
  have h1 := (ma_arg (ms_fE (c := c) hN L hh) q).div_const P.p.e₀
  exact h1

omit hN L in
theorem ms_int (q : Pl (5 * side M n)) : Measurable fun z : Yy (side M 0) × HV n c => (if h : q ∈ Pfc n c then (z.2.2 ⟨q, h⟩ : ℝ) else 0) := by
  by_cases h : q ∈ Pfc n c
  · simp only [dif_pos h]
    have h0 : Measurable fun z : Yy (side M 0) × HV n c => z.2.2 := measurable_snd.comp measurable_snd
    have h1 : Measurable fun z : Yy (side M 0) × HV n c => z.2.2 ⟨q, h⟩ := (measurable_pi_apply (⟨q, h⟩ : {q : Pl (5 * side M n) // q ∈ Pfc n c})).comp h0
    have h2 := (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp h1
    exact h2
  · simp only [dif_neg h]; exact measurable_const

theorem ms_ftr (hh : n < g.N) (q : Pl (5 * side M n)) : Measurable fun z : Yy (side M 0) × HV n c => P.ftr n c z.1 z.2 q := by
  have h1 := (ms_fpr (c := c) hN L hh q).add ((ms_int (c := c) q).const_mul (2 * Real.pi / P.p.e₀))
  exact h1

theorem ms_mfd (hh : n < g.N) (q : Pl (5 * side M n)) : Measurable fun z : Yy (side M 0) × HV n c => P.mfd n c z.1 z.2 q := by
  have h1 := ma_curv (ms_fE (c := c) hN L hh) P.p.e₀ q
  have h2 := (((ms_ftr (c := c) hN L hh q).sub h1).mul_const P.p.e₀).div_const (2 * Real.pi)
  have h3 := Int.measurable_floor.comp (h2.add_const (1 / 2))
  unfold RPar.mfd
  simp only [round_eq]
  exact h3

theorem ms_k3 (hh : n < g.N) : Measurable fun z : Yy (side M 0) × HV n c => TsP.k3 P n c z.1 z.2 := by
  have h2 : Measurable fun z : Yy (side M 0) × HV n c => P.mfd n c z.1 z.2 := measurable_pi_iff.2 fun q => ms_mfd hN L hh q
  have h1 : ∀ x : Si (5 * side M n), Measurable fun z : Yy (side M 0) × HV n c => HiggsIF.dPlaq (P.mfd n c z.1 z.2) x := fun x => by
    have h3 := (measurable_of_countable (fun k : Pl (5 * side M n) → ℤ => HiggsIF.dPlaq k x)).comp h2
    exact h3
  have h4 : ∀ x : Si (5 * side M n), Measurable fun z : Yy (side M 0) × HV n c => hasF (Pfc n c) x → HiggsIF.dPlaq (P.mfd n c z.1 z.2) x = 0 := fun x => Measurable.imp measurable_const (measurableSet_setOf.1 (measurableSet_eq_fun (h1 x) measurable_const))
  unfold TsP.k3
  exact mb_all h4

theorem ms_e2 (hh : n < g.N) : Measurable fun z : Yy (side M 0) × HV n c => TsP.e2 P n c z.1 z.2 := by
  have h3 := ms_ftr (n := n) (c := c) hN L hh
  have h4 := ms_fpr (n := n) (c := c) hN L hh
  have h5 : ∀ (S : Finset (Pl (5 * side M n))) (q : Si (5 * side M n)), Measurable fun z : Yy (side M 0) × HV n c => 1 / 2 * ∑ μ : Fin 3, ‖covD (cl (fE P n c n z).2) (fE P n c n z).1 (q, μ)‖ ^ 2 + lamR * P.p.e₀ ^ 2 * (‖(fE P n c n z).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 +
      1 / 2 * ∑ r ∈ S, P.ftr n c z.1 z.2 r ^ 2 + P.μ₀ * (P.p.e₀ ^ 2 * ‖(fE P n c n z).1 q‖ ^ 2 - P.p.x₀ ^ 2) := fun S q =>
    ma_en (ms_fE (c := c) hN L hh) h3 S q _ _ _ _ _
  have h6 : Measurable fun z : Yy (side M 0) × HV n c => ∑ q ∈ (Pfc n c).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR (g := g) {c} (n + 1)), (P.ftr n c z.1 z.2 q ^ 2 - P.fpr n c z.1 z.2 q ^ 2) :=
    Finset.measurable_sum _ fun q _ => ((h3 q).pow_const 2).sub ((h4 q).pow_const 2)
  have h7 : Measurable fun z : Yy (side M 0) × HV n c => ∑ q ∈ (RR (g := g) {c} (n + 1) : Finset (Si (5 * side M n))), (1 / 2 * ∑ μ : Fin 3, ‖covD (cl (fE P n c n z).2) (fE P n c n z).1 (q, μ)‖ ^ 2 + lamR * P.p.e₀ ^ 2 * (‖(fE P n c n z).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 +
      1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = q), P.ftr n c z.1 z.2 r ^ 2 + P.μ₀ * (P.p.e₀ ^ 2 * ‖(fE P n c n z).1 q‖ ^ 2 - P.p.x₀ ^ 2)) := Finset.measurable_sum _ fun q _ => h5 _ q
  have h8 := Real.measurable_exp.comp (h7.neg.sub (h6.const_mul (1 / 2)))
  exact h8

theorem ms_chC (hh : n < g.N) (e : El (side M n)) : Measurable fun z : Yy (side M 0) × HV n c => TsP.chC P n c z.1 z.2 e := by
  rcases e with x | y₁ | b | q
  · have h4 := ms_chi (c := c) hN L hh (Sum.inl x : El (side M n)); exact h4
  · have h4 := ms_chi (c := c) hN L hh (Sum.inr (Sum.inl y₁) : El (side M n)); exact h4
  · have h4 := ms_chi (c := c) hN L hh (Sum.inr (Sum.inr (Sum.inl b)) : El (side M n)); exact h4
  · have h4 : Measurable fun z : Yy (side M 0) × HV n c => |P.ftr n c z.1 z.2 q| ≤ P.pk (n + 1) := measurableSet_setOf.1 (measurableSet_le (ms_ftr hN L hh q).abs measurable_const)
    exact mb_one h4

theorem ms_wC1 (hh : n < g.N) (q : Pl (5 * side M n)) : Measurable fun z : Yy (side M 0) × HV n c => P.ftr n c z.1 z.2 q = P.fpr n c z.1 z.2 q := by
  have h1 := ms_ftr (c := c) hN L hh q
  have h2 := ms_fpr (c := c) hN L hh q
  exact measurableSet_setOf.1 (measurableSet_eq_fun h1 h2)

omit hN L in
/-- the condition of `wC` with the elements read off from a set. -/
theorem mb_imp {Ω ι : Type} [MeasurableSpace Ω] [Finite ι] {A B D : ι → Prop} {p : Ω → ι → Prop} {inst : ∀ z, Decidable (∀ q, A q → B q → D q → p z q)} (h : ∀ e, Measurable fun z => p z e) : Measurable fun z => @ite ℝ (∀ q, A q → B q → D q → p z q) (inst z) 1 0 :=
  mb_all fun e => Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const (h e)))

theorem ms_wC (hh : n < g.N) (V : Finset (El (side M n))) : Measurable fun z : Yy (side M 0) × HV n c => TsP.wC P n c z.1 z.2 V := by
  have h3 := ms_wC1 (c := c) hN L hh
  have h4 := mb_imp (A := fun q => q ∈ Pfc n c) (B := fun q => TsP.plL q ∈ ((g.p n).geo (RR (g := g) {c} (n + 1))).EE) (D := fun q => TsP.plL q ∉ V) (inst := fun z => Classical.propDecidable _) h3
  have e : (fun z : Yy (side M 0) × HV n c => TsP.wC P n c z.1 z.2 V) = fun z => @ite ℝ (∀ q, q ∈ Pfc n c → TsP.plL q ∈ ((g.p n).geo (RR (g := g) {c} (n + 1))).EE → TsP.plL q ∉ V → P.ftr n c z.1 z.2 q = P.fpr n c z.1 z.2 q) (Classical.propDecidable _) 1 0 := by
    funext z
    unfold TsP.wC
    congr
  rw [e]; exact h4

theorem ms_thC (hh : n < g.N) : Measurable fun z : Yy (side M 0) × HV n c => TsP.thC P n c z.1 z.2 K := by
  have h1 := ms_chC (c := c) hN L hh
  have h2 := ms_wC (c := c) hN L hh
  have h3 := ms_ThC (K := K) (c := c) hN L hh (fun z => TsP.chC P n c z.1 z.2) (fun z => TsP.wC P n c z.1 z.2) h1 h2
  exact h3

/-- **the region factor is measurable.** -/
theorem ms_Rgc {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} (hX : ∀ i, Measurable (X i)) : Measurable fun z : Yy (side M 0) × HV n c => P.Rgc n c z.1 z.2 K X := by
  have hh : n < g.N := by omega
  have a0 : Measurable fun z : Yy (side M 0) × HV n c => P.ftr n c z.1 z.2 := measurable_pi_iff.2 fun q => ms_ftr hN L hh q
  have a1 : Measurable fun z : Yy (side M 0) × HV n c => ∏ i ∈ c.mks, X i (P.ftr n c z.1 z.2) := Finset.measurable_prod _ fun i _ => by
    have h1 := (hX i).comp a0
    exact h1
  have a2 : Measurable fun z : Yy (side M 0) × HV n c => TsP.e2 P n c z.1 z.2 * TsP.k3 P n c z.1 z.2 * TsP.thC P n c z.1 z.2 K := ((ms_e2 hN L hh).mul (ms_k3 hN L hh)).mul (ms_thC hN L hh)
  have b1 : Measurable fun z : Yy (side M 0) × HV n c => ∏ h ∈ range (n + 1), P.kC n c z.1 z.2 h := Finset.measurable_prod _ fun h hr => ms_kC hN L (show h < g.N by have := mem_range.1 hr; omega)
  have b2 : Measurable fun z : Yy (side M 0) × HV n c => ∏ h ∈ range n, P.tC n c z.1 z.2 K h := Finset.measurable_prod _ fun h hr => ms_tC hN L (show h < g.N by have := mem_range.1 hr; omega)
  have a3 : Measurable fun z : Yy (side M 0) × HV n c => ((∏ h ∈ range (n + 1), P.kC n c z.1 z.2 h) * ∏ h ∈ range n, P.tC n c z.1 z.2 K h) * P.uC c z.1 K := (b1.mul b2).mul ms_uC
  have a4 := (a1.mul (Complex.measurable_ofReal.comp a2)).mul (Complex.measurable_ofReal.comp a3)
  have e : (fun z : Yy (side M 0) × HV n c => P.Rgc n c z.1 z.2 K X) = fun z => (∏ i ∈ c.mks, X i (P.ftr n c z.1 z.2)) * ((TsP.e2 P n c z.1 z.2 * TsP.k3 P n c z.1 z.2 * TsP.thC P n c z.1 z.2 K : ℝ) : ℂ) *
      ((((∏ h ∈ range (n + 1), P.kC n c z.1 z.2 h) * ∏ h ∈ range n, P.tC n c z.1 z.2 K h) * P.uC c z.1 K : ℝ) : ℂ) := funext fun z => by rw [Rgc_eq, TsP.zC_eq]
  rw [e]
  exact a4

end

end

end HoP
end PaperLean

/-!
# `HeldRd` : the corrected form of `HeldOK`
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- **T5', corrected.** `HeldOK` (module `PaperModG`) with one more premise in the second part: the region factor reads the configuration of the unit lattice near its region only IF the observables read the plaquettes of their boxes only (the premise of `OneStr`). For an observable that reads another plaquette `q₀` (`X i F = F q₀`, measurable) the clause of `HeldOK` is false: `Rgc` contains the factor
    `X i (ftr) = ftr q₀`, the principal curvature at `q₀`, a function of the configuration of the unit lattice near `q₀`. -/
def HeldRd [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ, (∀ i, Measurable (X i)) →
  (∀ σ : Fam g, IsFam g σ → ∀ (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1),
    (∀ e : EC (side M 0), (∃ z ∈ crn e, ∃ c ∈ σ, ∃ z' ∈ ovR 0 c, NewLeanP5.dT z z' ≤ P.s 0 + 2) → Disjoint (crn e) (dpS σ 0) → P.cdc 0 (2 * K * P.pk 1) y e) →
    (∀ c : ↥σ, P.Rgc n c.1 y (w c) K X ≠ 0) → P.OKw K σ (glu n σ w) g.N 0 y ∧ P.OKz K σ y) ∧
  ∀ c : Str g.p, IsComp g c → ((∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F') →
      ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, NewLeanP5.dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X) ∧
    Measurable fun z : Yy (side M 0) × HV n c => P.Rgc n c z.1 z.2 K X

namespace HoP

theorem isFam_one {M κ : ℕ} [NeZero M] {g : Geom M κ} {c : Str g.p} (hc : IsComp g c) : IsFam g ({c} : Fam g) :=
  ⟨fun s hs => by rw [mem_singleton.1 hs]; exact hc, fun s hs s' hs' hn => absurd ((mem_singleton.1 hs).trans (mem_singleton.1 hs').symm) hn⟩

/-- the numbers `Nm` for good parameters. -/
theorem nm_ok [LamR] {A : RBase} (hA : A.OK) {C : ℝ} (hC : 1 ≤ C)
    (HC : ∀ (M N h s : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (c₇ t : ℝ), p.CenOK A.δ A.Mc A.k h s c₇ → 1 ≤ t → ((s : ℝ) + 1) * Real.sqrt (p.eh (h + 1)) * t ≤ A.gM / 40 * c₇ → p.xh h ≤ A.gM / 40 * c₇ → ∀ (y : Yy (side M h)) (y₀ : Si (side M h)),
      (∀ x, NewLeanP5.dT x y₀ ≤ s → p.cndX h t y x) → (∀ b : Bo (side M h), NewLeanP5.dT b.1 y₀ ≤ s → NewLeanP5.dT (b.1 + ev _ b.2) y₀ ≤ s → cndB t y b) →
      (∀ q : Pl (side M h), (∀ i j : Fin 2, NewLeanP5.dT (q.1 + (i : ℕ) • ev _ q.2.1.1 + (j : ℕ) • ev _ q.2.1.2) y₀ ≤ s) → cndP (p.eh h) t y q) →
        p.Rgl h s c₇ y y₀ ∧ (∀ x : Si (side M (h + 1)), bl (n := side M h) x = y₀ → ‖p.zc h s c₇ y x - ((Real.sqrt 5)⁻¹ : ℝ) * y.1 y₀‖ ≤ C * t * (1 + Real.sqrt (p.eh (h + 1)) * t ^ 2)) ∧ ∀ b : frB (side M h), bl b.1.1 = y₀ → |p.tc h s c₇ y b| ≤ C * (p.eh (h + 1) * t))
    {Cc : ℝ} (HL : ∀ (M N h s : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (c₇ : ℝ), p.CenOK A.δ A.Mc A.k h s c₇ →
      (∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)), (∀ y₀, p.Rgl h s c₇ (gY lam y) y₀ ↔ p.Rgl h s c₇ y y₀) ∧ (∀ x, p.zc h s c₇ (gY lam y) x = (lam (bl (n := side M h) x) : ℂ) * p.zc h s c₇ y x) ∧ ∀ b, p.tc h s c₇ (gY lam y) b = p.tc h s c₇ y b) ∧
      (∀ (y y' : Yy (side M h)) (y₀ : Si (side M h)), (∀ x, NewLeanP5.dT x y₀ ≤ s → y.1 x = y'.1 x) → (∀ b : Bo (side M h), NewLeanP5.dT b.1 y₀ ≤ s → NewLeanP5.dT (b.1 + ev _ b.2) y₀ ≤ s → y.2 b = y'.2 b) →
        (p.Rgl h s c₇ y y₀ ↔ p.Rgl h s c₇ y' y₀) ∧ (∀ x, bl (n := side M h) x = y₀ → p.zc h s c₇ y x = p.zc h s c₇ y' x) ∧ ∀ b : frB (side M h), bl b.1.1 = y₀ → p.tc h s c₇ y b = p.tc h s c₇ y' b) ∧
      (∀ x, Measurable fun y => p.zc h s c₇ y x) ∧ (∀ b, Measurable fun y => p.tc h s c₇ y b) ∧ (∀ y₀, MeasurableSet {y | p.Rgl h s c₇ y y₀}) ∧ ∀ y b, |p.tc h s c₇ y b| ≤ Cc * c₇)
    {K cR η : ℝ} (hK : 1000 ≤ K) (hKC : C ≤ K) (hcR : 0 < cR) (hKc : K * cR ≤ A.k.c₂) (h0 : 0 < η) (h1 : η ≤ 1) (h2 : η ≤ A.k.c₂) (h3 : η ≤ A.gM / (80 * K) * cR) (h4 : η ≤ 1 / (40 * K ^ 2))
    {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} (hG : P.Good A K cR η) : Nm P K (K ^ 2 + 4 * C * K) ∧ ∀ h, h < g.N → ScP.Law P h := by
  have hK0 : 0 < K := by linarith
  have hgM := hA.gM_pos
  have hst := fun h (hh : h < g.N) => ScP.step_ok hG h0 h1 (by linarith) hcR hKc h2 (show 0 < A.gM / (80 * K) by positivity) h3 hh
  have heh : ∀ i, 0 < P.p.eh i := ScP.eh_pos hG
  have hKK : 1000 * K ≤ K ^ 2 := by nlinarith
  have hCK : C * K ≤ K ^ 2 := by nlinarith
  have hCK0 : 0 ≤ C * K := by positivity
  have hG1 : P.Good A K cR 1 := TyR.Good_mono h0 h1 hG
  have hηK : 40 * K ^ 2 * η ≤ 1 := by rw [le_div_iff₀ (by positivity)] at h4; linarith
  have hsq : ∀ h, h < g.N → ∀ m, m ≤ 100 → P.LL (h + 1) ^ m * Real.sqrt (P.p.eh (h + 1)) ≤ η := fun h hh m hm => ScP.sq_small hG h0 h1 (show h + 1 ≤ g.N by omega) hm
  have hc7 : ∀ h, h < g.N → P.c₇ ≤ 1 := fun h hh => (hst h hh).1.c_le.trans (A.k.c₂_le.trans A.k.c₀_le)
  have hK4 : K ^ 4 = K ^ 2 * K ^ 2 := by ring
  have hK2 : (1000000 : ℝ) ≤ K ^ 2 := by nlinarith
  refine ⟨⟨by linarith, by nlinarith, by rw [hK4]; nlinarith, by rw [hK4]; nlinarith, hG.pav, fun i hi => FsP.s_le_rh (by linarith) hG1 i hi, fun h hh => (hst h hh).2.2.2.2.2, fun h hh => (hst h hh).1.s_pos, fun h hh => ?_, hG.e_pos, hG.x_pos.le,
    fun h hh => (hst h hh).2.1, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_, fun h hh y y₀ hy => ?_⟩, fun h hh => ?_⟩
  · exact (HL M g.N h (P.s h) hh P.p P.c₇ (hst h hh).1).2.1
  · unfold RPar.pk
    exact pow_le_pow_left₀ (zero_le_one.trans (ScP.LL_one hG h0 h1 (by omega))) (ScP.LL_mono hG (h + 1)) 8
  · unfold RPar.pk
    have b1 := FsP.LL_succ hG1 (h + 1)
    have b2 := ScP.LL_one hG h0 h1 (show h + 1 ≤ g.N by omega)
    have b3 := ScP.LL_one hG h0 h1 (show h + 1 + 1 ≤ g.N by omega)
    calc P.LL (h + 2) ^ 8 ≤ (2 * P.LL (h + 1)) ^ 8 := pow_le_pow_left₀ (zero_le_one.trans b3) (by have : P.LL (h + 2) ≤ P.LL (h + 1) + 1 := b1; linarith) 8
      _ = _ := by ring
  · have b1 := hsq h hh 8 (by norm_num)
    have b2 : K ^ 2 + 4 * C * K ≤ 5 * K ^ 2 := by nlinarith
    have b3 : 0 ≤ P.LL (h + 1) ^ 8 * Real.sqrt (P.p.eh (h + 1)) := mul_nonneg (pow_nonneg (zero_le_one.trans (ScP.LL_one hG h0 h1 (by omega))) 8) (Real.sqrt_nonneg _)
    unfold RPar.pk
    calc Real.sqrt (P.p.eh (h + 1)) * ((K ^ 2 + 4 * C * K) * P.LL (h + 1) ^ 8) = (K ^ 2 + 4 * C * K) * (P.LL (h + 1) ^ 8 * Real.sqrt (P.p.eh (h + 1))) := by ring
      _ ≤ 5 * K ^ 2 * η := mul_le_mul b2 b1 b3 (by positivity)
      _ ≤ _ := by linarith
  · have b1 := (hst h hh).2.2.2.2.1
    have b2 : A.gM / (80 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [hA.gM_le]
    have b3 := (hst h hh).1.c_pos
    exact b1.trans ((mul_le_of_le_one_left b3.le b2).trans (hc7 h hh))
  · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hst h hh
    have ht : 1 ≤ 2 * K * P.pk (h + 1) := by nlinarith
    have d1 : ((P.s h : ℝ) + 1) * Real.sqrt (P.p.eh (h + 1)) * (2 * K * P.pk (h + 1)) ≤ A.gM / 40 * P.c₇ := by
      calc _ = 2 * K * (((P.s h : ℝ) + 1) * Real.sqrt (P.p.eh (h + 1)) * P.pk (h + 1)) := by ring
        _ ≤ 2 * K * (A.gM / (80 * K) * P.c₇) := mul_le_mul_of_nonneg_left c3 (by linarith)
        _ = _ := by field_simp; ring
    have d2 : P.p.xh h ≤ A.gM / 40 * P.c₇ := by
      refine c5.trans (mul_le_mul_of_nonneg_right ?_ c1.c_pos.le)
      exact div_le_div_of_nonneg_left hgM.le (by norm_num) (by linarith)
    obtain ⟨-, e2, e3⟩ := HC M g.N h (P.s h) hh P.p P.c₇ (2 * K * P.pk (h + 1)) c1 ht d1 d2 y y₀ (fun x hx => hy (Sum.inl x) fun z hz => by rw [mem_singleton.1 hz]; exact hx)
      (fun b b1 b2 => hy (Sum.inr (Sum.inl b)) fun z hz => by
        rcases mem_insert.1 hz with rfl | hz
        · exact b1
        · rw [mem_singleton.1 hz]; exact b2)
      (fun q hq => hy (Sum.inr (Sum.inr q)) fun z hz => by
        obtain ⟨q0, q1, q2, q3⟩ := WiP.crn4 (S := fun x => NewLeanP5.dT x y₀ ≤ P.s h) hq
        rcases mem_insert.1 hz with rfl | hz
        · exact q0
        rcases mem_insert.1 hz with rfl | hz
        · exact q1
        rcases mem_insert.1 hz with rfl | hz
        · exact q2
        · rw [mem_singleton.1 hz]; exact q3)
    have hp0 : 0 < P.pk (h + 1) := by linarith
    have d3 : Real.sqrt (P.p.eh (h + 1)) * (2 * K * P.pk (h + 1)) ^ 2 ≤ 1 := by
      have b1 := hsq h hh 16 (by norm_num)
      have b2 : Real.sqrt (P.p.eh (h + 1)) * (2 * K * P.pk (h + 1)) ^ 2 = 4 * K ^ 2 * (P.LL (h + 1) ^ 16 * Real.sqrt (P.p.eh (h + 1))) := by unfold RPar.pk; ring
      rw [b2]
      calc _ ≤ 4 * K ^ 2 * η := mul_le_mul_of_nonneg_left b1 (by positivity)
        _ ≤ 1 := by nlinarith
    refine ⟨fun x hx => (e2 x hx).trans ?_, fun b hb => (e3 b hb).trans ?_⟩
    · calc C * (2 * K * P.pk (h + 1)) * (1 + Real.sqrt (P.p.eh (h + 1)) * (2 * K * P.pk (h + 1)) ^ 2) ≤ C * (2 * K * P.pk (h + 1)) * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    · have := heh (h + 1)
      calc C * (P.p.eh (h + 1) * (2 * K * P.pk (h + 1))) = P.p.eh (h + 1) * (2 * C * K * P.pk (h + 1)) := by ring
        _ ≤ P.p.eh (h + 1) * ((K ^ 2 + 4 * C * K - K ^ 2) * P.pk (h + 1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hp0.le) this.le
  · obtain ⟨a1, _, a3, a4, a5, _⟩ := HL M g.N h (P.s h) hh P.p P.c₇ (hst h hh).1
    exact ⟨fun lam y => (a1 lam y).1, fun lam y => (a1 lam y).2.1, fun lam y => (a1 lam y).2.2, a3, a4, a5⟩

end HoP

/-- **T5', corrected.** -/
theorem heldRd [LamR] : HeldRd := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨C, hC, HC⟩ := WiP.cen hδ hMc h0 h1 F1
  obtain ⟨Cc, _, HL⟩ := cenLaw δ Mc gM k hδ hMc h0 h1 F1 hol
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A hA e1 e2 e3 e4 _ κ₁ ε _ _ => ⟨1, max 1000 C, le_rfl, le_trans (by norm_num) (le_max_left _ _), fun K hK => ?_⟩⟩
  have hK1 : 1000 ≤ K := (le_max_left _ _).trans hK
  have hKC : C ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := by linarith
  have hk2 : 0 < A.k.c₂ := A.k.c₂_pos
  have hgM := hA.gM_pos
  refine ⟨A.k.c₂ / K, by positivity, fun cR hcR hcR' => ⟨min (min 1 A.k.c₂) (min (A.gM / (80 * K) * cR) (1 / (40 * K ^ 2))), by positivity, fun M κ _ g P hG => ?_⟩⟩
  subst e1; subst e2; subst e3; subst e4
  have hη0 : 0 < min (min 1 A.k.c₂) (min (A.gM / (80 * K) * cR) (1 / (40 * K ^ 2))) := by positivity
  obtain ⟨hNm, L⟩ := HoP.nm_ok hA hC HC HL hK1 hKC hcR (by rw [le_div_iff₀ hK0] at hcR'; linarith) hη0 ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) hG
  intro n hN X hX
  refine ⟨fun σ hσ y w hy hR => ⟨HoP.okw hNm hσ (HoP.ne_of hN hG.e_pos hR) hy g.N 0 (Nat.add_zero _), HoP.okz hy⟩, fun c hc => ⟨fun hXr y y' w hag => ?_, HoP.ms_Rgc hN L hX⟩⟩
  refine HoP.ag_Rgc w hN hc hNm.pav hNm.srh hNm.rd ⟨fun x hx => ?_, fun b hb _ => ?_⟩ hXr
  · exact (hag x (ScP.mem_flt.1 hx).2).1
  · exact (hag b.1 (ScP.mem_flt.1 hb).2).2 b.2

end

end PaperLean

#print axioms PaperLean.heldRd

