import PaperKepC

/-!
# The integral of what is kept (`KepInt`), part D: the held scalars of one component
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

open NewLeanP5 ShipGas

attribute [local implicit_reducible] side

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the held scalars and angles of a component. -/
abbrev HAh (c : Str g.p) (h : ℕ) : Type := ({x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h} → ℂ) × ({b : frB (side M h) // b.1.1 ∈ HO (g := g) {c} h} → ℝ)
abbrev HA (n : ℕ) (c : Str g.p) : Type := ∀ h : Fin (n + 1), HAh c h
/-- the uniform probability measure of an angle. -/
def angM : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))

instance ang_prob : IsProbabilityMeasure angM := ⟨by
  unfold angM
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  have h : (2 * Real.pi)⁻¹ * (Real.pi - -Real.pi) = 1 := by have := Real.pi_pos; field_simp; ring
  rw [h, ENNReal.ofReal_one]⟩

def mAh (c : Str g.p) (h : ℕ) : Measure (HAh c h) := (volume : Measure _).prod (Measure.pi fun _ => angM)
def mHA (n : ℕ) (c : Str g.p) : Measure (HA n c) := Measure.pi fun h : Fin (n + 1) => mAh c h

instance (c : Str g.p) (h : ℕ) : SigmaFinite (mAh c h) := by
  unfold mAh
  infer_instance
instance (n : ℕ) (c : Str g.p) : SigmaFinite (mHA n c) := by unfold mHA; infer_instance

/-- the held scalar at a site; the mean over a block. -/
def zc {n : ℕ} {c : Str g.p} (a : HA n c) (h : ℕ) (x : Si (side M (h + 1))) : ℂ := if e : h < n + 1 ∧ x ∈ HO (g := g) {c} h then (a ⟨h, e.1⟩).1 ⟨x, e.2⟩ else 0
def mn {n : ℕ} {c : Str g.p} (a : HA n c) (h : ℕ) (y : Si (side M h)) : ℂ := ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ∑ t : Offs, zc a h (pt (n := side M h) y t)

theorem zc_ms {n : ℕ} {c : Str g.p} (h : ℕ) (x : Si (side M (h + 1))) : Measurable fun a : HA n c => zc a h x := by
  unfold zc
  split_ifs with e
  · exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_pi_apply _))
  · exact measurable_const

theorem mn_ms {n : ℕ} {c : Str g.p} (h : ℕ) (y : Si (side M h)) : Measurable fun a : HA n c => mn a h y := by
  unfold mn
  exact measurable_const.mul (Finset.measurable_sum _ fun t _ => zc_ms h _)

theorem zc_upd {n : ℕ} {c : Str g.p} (a : HA n c) (j : Fin (n + 1)) (t : HAh c j) {h : ℕ} (hj : h ≠ j) (x : Si (side M (h + 1))) : zc (Function.update a j t) h x = zc a h x := by
  unfold zc
  by_cases e : h < n + 1 ∧ x ∈ HO (g := g) {c} h
  · rw [dif_pos e, dif_pos e, Function.update_of_ne]
    intro h'
    exact hj (congrArg Fin.val h')
  · rw [dif_neg e, dif_neg e]

theorem mn_upd {n : ℕ} {c : Str g.p} (a : HA n c) (j : Fin (n + 1)) (t : HAh c j) {h : ℕ} (hj : h ≠ j) (y : Si (side M h)) : mn (Function.update a j t) h y = mn a h y := by
  unfold mn
  simp only [zc_upd a j t hj]

theorem zc_self {n : ℕ} {c : Str g.p} (a : HA n c) (j : Fin (n + 1)) (t : HAh c j) (x : {x : Si (side M (j + 1)) // x ∈ HO (g := g) {c} j}) : zc (Function.update a j t) j x.1 = t.1 x := by
  unfold zc
  rw [dif_pos ⟨j.2, x.2⟩]
  show (Function.update a j t j).1 x = t.1 x
  rw [Function.update_self]

theorem prod_out {S T : Type} [MeasurableSpace S] [MeasurableSpace T] (μ : Measure S) [SFinite μ] (ν : Measure T) [IsProbabilityMeasure ν] (f : S → ℝ≥0∞) (hf : Measurable f) : ∫⁻ t, f t.1 ∂(μ.prod ν) = ∫⁻ a, f a ∂μ := by
  have h := lintegral_prod (μ := μ) (ν := ν) (fun t : S × T => f t.1) (hf.comp measurable_fst).aemeasurable
  refine h.trans (lintegral_congr fun a => ?_)
  show ∫⁻ _ : T, f a ∂ν = f a
  rw [lintegral_const, measure_univ, mul_one]

/-- `tri` for any decidability instance. -/
theorem tri' {ι : Type} [Fintype ι] [inst : DecidableEq ι] (E : ι → Type) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)] (r : ι → ℕ) (hr : Function.Injective r) (f : ι → (∀ i, E i) → ℝ≥0∞) (C : ι → ℝ≥0∞)
    (hm : ∀ i, Measurable (f i)) (hd : ∀ i j, r j < r i → ∀ a t, f i (Function.update a j t) = f i a) (hi : ∀ i a, ∫⁻ t, f i (Function.update a i t) ∂μ i ≤ C i) (hne : Nonempty (∀ i, E i)) :
    ∫⁻ a, ∏ i, f i a ∂Measure.pi μ ≤ ∏ i, C i := by
  have e : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst e
  exact tri E μ r hr f C hm hd hi hne

section Fac

variable (n : ℕ) (c : Str g.p) (D : ∀ h, Finset (Si (side M h))) (B : ℕ → ℝ) (K e R : ℝ)

/-- the factor of a held site below the finest level: the kernel if it is deep, else its bound. -/
def ph (a : HA n c) (h : ℕ) (x : Si (side M (h + 1))) : ℝ := if x ∈ D (h + 1) then gk (mn a (h + 1) x) (zc a h x) else if ‖zc a h x‖ ≤ B (h + 1) then 1 else 0

/-- the factor of the sites of one height. -/
def fh [LamR] (h : Fin (n + 1)) (a : HA n c) : ℝ≥0∞ := ∏ x : {x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h}, ENNReal.ofReal (if (h : ℕ) < n then ph n c D B a h x.1 else qk K e R (zc a h x.1))

theorem ph_ms (h : ℕ) (x : Si (side M (h + 1))) : Measurable fun a : HA n c => ph n c D B a h x := by
  unfold ph
  split_ifs
  · exact LaP.ms_comp gk_ms ((mn_ms (h + 1) x).prodMk (zc_ms h x)) fun a => rfl
  · exact Measurable.ite (measurableSet_le (zc_ms h x).norm measurable_const) measurable_const measurable_const

theorem fh_ms [LamR] (h : Fin (n + 1)) : Measurable (fh n c D B K e R h) := by
  unfold fh
  refine Finset.measurable_prod _ fun x _ => Measurable.ennreal_ofReal ?_
  split_ifs
  · exact ph_ms n c D B h x.1
  · exact (qk_ms K e R).comp (zc_ms h x.1)

/-- the constant of a site of one height. -/
def cs [LamR] (h : ℕ) : ℝ≥0∞ := if h < n then ENNReal.ofReal (2 + Real.pi * B (h + 1) ^ 2) else ENNReal.ofReal (Cq K / e ^ 2)

variable {n c D B K e R}

/-- the integral over the scalars of one height. -/
theorem fh_int [LamR] (hK : 0 ≤ K) (he : 0 < e) (he1 : e ≤ 1) (hR : 0 ≤ R) (hR1 : e * R ≤ 1) (hB : ∀ h, 0 ≤ B h) (i : Fin (n + 1)) (a : HA n c) :
    ∫⁻ t : HAh c i, fh n c D B K e R i (Function.update a i t) ∂mAh c i ≤ ∏ _x : {x : Si (side M (i + 1)) // x ∈ HO (g := g) {c} i}, cs n B K e i := by
  let F : {x : Si (side M (i + 1)) // x ∈ HO (g := g) {c} i} → ℂ → ℝ≥0∞ := fun x z => ENNReal.ofReal (if (i : ℕ) < n then (if x.1 ∈ D (i + 1) then gk (mn a (i + 1) x.1) z else if ‖z‖ ≤ B (i + 1) then 1 else 0) else qk K e R z)
  have hF : ∀ x, Measurable (F x) := fun x => by
    refine Measurable.ennreal_ofReal ?_
    split_ifs
    · exact LaP.ms_comp gk_ms (measurable_const.prodMk measurable_id) fun a => rfl
    · exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const
    · exact qk_ms K e R
  have h1 : ∀ t : HAh c i, fh n c D B K e R i (Function.update a i t) = ∏ x, F x (t.1 x) := fun t => by
    unfold fh
    refine prod_congr rfl fun x _ => ?_
    show _ = ENNReal.ofReal _
    unfold ph
    rw [zc_self a i t x, mn_upd a i t (by omega) x.1]
  have hG : Measurable fun u : ({x : Si (side M (i + 1)) // x ∈ HO (g := g) {c} i} → ℂ) => ∏ x, F x (u x) := Finset.measurable_prod _ fun x _ => (hF x).comp (measurable_pi_apply x)
  rw [lintegral_congr h1]
  unfold mAh
  refine (prod_out _ _ (fun u : ({x : Si (side M (i + 1)) // x ∈ HO (g := g) {c} i} → ℂ) => ∏ x, F x (u x)) hG).trans_le ?_
  refine prd (fun _ => ℂ) (fun _ => volume) F _ hF (fun x => ?_) ⟨fun _ => 0⟩
  show ∫⁻ z : ℂ, ENNReal.ofReal _ ≤ _
  unfold cs
  by_cases hi : (i : ℕ) < n
  · simp only [if_pos hi]
    by_cases hx : x.1 ∈ D (i + 1)
    · simp only [if_pos hx]
      rw [gk_mass]
      have h3 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (by have := Real.pi_pos; nlinarith [sq_nonneg (B (i + 1))])
    · simp only [if_neg hx]
      rw [ball_mass (hB _)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp only [if_neg hi]
    exact qk_mass hK he he1 hR hR1

/-- the integral over all held scalars of a component. -/
theorem F2_int [LamR] (hK : 0 ≤ K) (he : 0 < e) (he1 : e ≤ 1) (hR : 0 ≤ R) (hR1 : e * R ≤ 1) (hB : ∀ h, 0 ≤ B h) :
    ∫⁻ a : HA n c, ∏ h, fh n c D B K e R h a ∂mHA n c ≤ ∏ h : Fin (n + 1), ∏ _x : {x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h}, cs n B K e h := by
  have hd : ∀ i j : Fin (n + 1), (j : ℕ) < i → ∀ (a : HA n c) (t : HAh c j), fh n c D B K e R i (Function.update a j t) = fh n c D B K e R i a := fun i j hij a t => by
    unfold fh ph
    refine prod_congr rfl fun x _ => ?_
    rw [zc_upd a j t (by omega) x.1, mn_upd a j t (by omega) x.1]
  have hne : Nonempty (HA n c) := ⟨fun _ => (fun _ => 0, fun _ => 0)⟩
  have hr : Function.Injective fun h : Fin (n + 1) => (h : ℕ) := fun i j h => Fin.ext h
  have hi := fun (i : Fin (n + 1)) (a : HA n c) => fh_int (D := D) hK he he1 hR hR1 hB i a
  unfold mHA
  exact tri' (fun h : Fin (n + 1) => HAh c h) (fun h => mAh c h) _ hr (fh n c D B K e R) _ (fh_ms n c D B K e R) hd hi hne

/-! ### the rotation of the scalars over the sites of the unit lattice -/

/-- all held scalars over the site `y` of the unit lattice are multiplied by the inverse of `θ y`. -/
def rot (θ : Si M → Circle) (a : HA n c) : HA n c := fun h => (fun x => (((θ (up M ((h : ℕ) + 1) x.1))⁻¹ : Circle) : ℂ) * (a h).1 x, (a h).2)

theorem zc_rot (θ : Si M → Circle) (a : HA n c) (h : ℕ) (x : Si (side M (h + 1))) : zc (rot θ a) h x = (((θ (up M (h + 1) x))⁻¹ : Circle) : ℂ) * zc a h x := by
  unfold zc
  by_cases e : h < n + 1 ∧ x ∈ HO (g := g) {c} h
  · rw [dif_pos e, dif_pos e]; rfl
  · rw [dif_neg e, dif_neg e, mul_zero]

theorem up_pt (h : ℕ) (y : Si (side M h)) (t : Offs) : up M (h + 1) (pt (n := side M h) y t) = up M h y := congrArg (up M h) (AvP.bl_pt (n := side M h) y t)

theorem mn_rot (θ : Si M → Circle) (a : HA n c) (h : ℕ) (y : Si (side M h)) : mn (rot θ a) h y = (((θ (up M h y))⁻¹ : Circle) : ℂ) * mn a h y := by
  unfold mn
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [zc_rot, up_pt]

theorem fh_rot [LamR] (θ : Si M → Circle) (h : Fin (n + 1)) (a : HA n c) : fh n c D B K e R h (rot θ a) = fh n c D B K e R h a := by
  unfold fh ph
  refine prod_congr rfl fun x _ => ?_
  rw [zc_rot, mn_rot]
  have h1 : ∀ z : ℂ, ‖(((θ (up M (h + 1) x.1))⁻¹ : Circle) : ℂ) * z‖ = ‖z‖ := fun z => by rw [norm_mul, Circle.norm_coe, one_mul]
  have h2 : ∀ m z : ℂ, gk ((((θ (up M (h + 1) x.1))⁻¹ : Circle) : ℂ) * m) ((((θ (up M (h + 1) x.1))⁻¹ : Circle) : ℂ) * z) = gk m z := fun m z => by unfold gk; rw [← mul_sub, h1]
  have h3 : qk K e R ((((θ (up M (h + 1) x.1))⁻¹ : Circle) : ℂ) * zc a h x.1) = qk K e R (zc a h x.1) := by unfold qk; rw [h1]
  rw [h1, h2, h3]

theorem rot_mp (θ : Si M → Circle) : MeasurePreserving (rot (n := n) (c := c) θ) (mHA n c) (mHA n c) := by
  unfold mHA
  refine measurePreserving_pi _ _ (f := fun h : Fin (n + 1) => fun q : HAh c h => ((fun x => (((θ (up M ((h : ℕ) + 1) x.1))⁻¹ : Circle) : ℂ) * q.1 x, q.2) : HAh c h)) fun h => ?_
  unfold mAh
  have h1 : MeasurePreserving (fun q : ({x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h} → ℂ) => fun x => (((θ (up M ((h : ℕ) + 1) x.1))⁻¹ : Circle) : ℂ) * q x) volume volume :=
    volume_preserving_pi (f := fun x : {x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h} => fun z : ℂ => (((θ (up M ((h : ℕ) + 1) x.1))⁻¹ : Circle) : ℂ) * z) fun x => (rotation (θ (up M ((h : ℕ) + 1) x.1))⁻¹).measurePreserving
  exact h1.prod (MeasurePreserving.id _)

/-- **the integral over the held scalars of a component with the removed site labels of the deep sites.** -/
theorem F3_int [LamR] (hK : 0 ≤ K) (he : 0 < e) (he1 : e ≤ 1) (hR : 0 ≤ R) (hR1 : e * R ≤ 1) (hB : ∀ h, 0 ≤ B h) {ρ : ℝ} (hρ : 0 < ρ) (Y : Finset (Si M)) :
    ∫⁻ a : HA n c, (∏ h, fh n c D B K e R h a) * ∏ y ∈ Y, G0 ρ (mn a 0 y) ∂mHA n c ≤ (∏ h : Fin (n + 1), ∏ _x : {x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h}, cs n B K e h) * ∏ _y ∈ Y, ENNReal.ofReal (1 / (Real.pi * ρ)) := by
  let π₀ : Measure (Si M → Circle) := Measure.pi fun _ => haarC
  have hf : Measurable fun a : HA n c => ∏ h, fh n c D B K e R h a := Finset.measurable_prod _ fun h _ => fh_ms n c D B K e R h
  have hg : Measurable fun a : HA n c => ∏ y ∈ Y, G0 ρ (mn a 0 y) := Finset.measurable_prod _ fun y _ => (G0_ms ρ).comp (mn_ms 0 y)
  have h1 : ∀ θ : Si M → Circle, ∫⁻ a : HA n c, (∏ h, fh n c D B K e R h a) * ∏ y ∈ Y, G0 ρ (mn a 0 y) ∂mHA n c = ∫⁻ a : HA n c, (∏ h, fh n c D B K e R h a) * ∏ y ∈ Y, G0 ρ ((((θ y)⁻¹ : Circle) : ℂ) * mn a 0 y) ∂mHA n c := fun θ => by
    have q1 := (rot_mp (n := n) (c := c) θ).lintegral_comp (hf.mul hg)
    refine q1.symm.trans (lintegral_congr fun a => ?_)
    refine congrArg₂ (· * ·) (prod_congr rfl fun h _ => fh_rot θ h a) (prod_congr rfl fun y _ => ?_)
    rw [mn_rot]
    rfl
  have h2 : ∫⁻ a : HA n c, (∏ h, fh n c D B K e R h a) * ∏ y ∈ Y, G0 ρ (mn a 0 y) ∂mHA n c = ∫⁻ θ : Si M → Circle, ∫⁻ a : HA n c, (∏ h, fh n c D B K e R h a) * ∏ y ∈ Y, G0 ρ ((((θ y)⁻¹ : Circle) : ℂ) * mn a 0 y) ∂mHA n c ∂π₀ := by
    rw [lintegral_congr fun θ => (h1 θ).symm, lintegral_const, measure_univ, mul_one]
  have m1 : ∀ y : Si M, Measurable fun p : (Si M → Circle) × HA n c => G0 ρ ((((p.1 y)⁻¹ : Circle) : ℂ) * mn p.2 0 y) := fun y => by
    have a1 : Measurable fun p : (Si M → Circle) × HA n c => (((p.1 y)⁻¹ : Circle) : ℂ) := coeC.comp (measurable_inv.comp ((measurable_pi_apply y).comp measurable_fst))
    exact LaP.ms_comp (G0_ms ρ) (a1.mul ((mn_ms 0 y).comp measurable_snd)) fun p => rfl
  have m2 : Measurable fun p : (Si M → Circle) × HA n c => (∏ h, fh n c D B K e R h p.2) * ∏ y ∈ Y, G0 ρ ((((p.1 y)⁻¹ : Circle) : ℂ) * mn p.2 0 y) := (hf.comp measurable_snd).mul (Finset.measurable_prod _ fun y _ => m1 y)
  rw [h2, lintegral_lintegral_swap m2.aemeasurable]
  have h3 : ∀ a : HA n c, ∫⁻ θ : Si M → Circle, (∏ h, fh n c D B K e R h a) * ∏ y ∈ Y, G0 ρ ((((θ y)⁻¹ : Circle) : ℂ) * mn a 0 y) ∂π₀ ≤ (∏ h, fh n c D B K e R h a) * ∏ _y ∈ Y, ENNReal.ofReal (1 / (Real.pi * ρ)) := fun a => by
    have m3 : ∀ y, Measurable fun v : Circle => G0 ρ (((v⁻¹ : Circle) : ℂ) * mn a 0 y) := fun y => (G0_ms ρ).comp ((coeC.comp measurable_inv).mul measurable_const)
    have m4 : Measurable fun θ : Si M → Circle => ∏ y ∈ Y, G0 ρ ((((θ y)⁻¹ : Circle) : ℂ) * mn a 0 y) := Finset.measurable_prod _ fun y _ => (m3 y).comp (measurable_pi_apply y)
    rw [lintegral_const_mul _ m4]
    refine mul_le_mul_right ?_ _
    have h4 : ∀ θ : Si M → Circle, ∏ y ∈ Y, G0 ρ ((((θ y)⁻¹ : Circle) : ℂ) * mn a 0 y) = ∏ y, if y ∈ Y then G0 ρ ((((θ y)⁻¹ : Circle) : ℂ) * mn a 0 y) else 1 := fun θ => by
      rw [prod_ite_mem, univ_inter]
    have h5 : ∏ _y ∈ Y, ENNReal.ofReal (1 / (Real.pi * ρ)) = ∏ y : Si M, if y ∈ Y then ENNReal.ofReal (1 / (Real.pi * ρ)) else 1 := by rw [prod_ite_mem, univ_inter]
    rw [lintegral_congr h4, h5]
    refine prd (fun _ : Si M => Circle) (fun _ => haarC) (fun y v => if y ∈ Y then G0 ρ (((v⁻¹ : Circle) : ℂ) * mn a 0 y) else 1) _ (fun y => ?_) (fun y => ?_) ⟨fun _ => 1⟩
    · by_cases hy : y ∈ Y
      · simp only [if_pos hy]; exact m3 y
      · simp only [if_neg hy]; exact measurable_const
    · by_cases hy : y ∈ Y
      · simp only [if_pos hy]; exact avg hρ _
      · simp only [if_neg hy]; rw [lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_mul_const _ hf]
  exact mul_le_mul_left (F2_int hK he he1 hR hR1 hB) _

end Fac

end KeP

end

end PaperLean
