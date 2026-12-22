import PaperNGFiv
import PaperNGNears
import PaperLastA

/-!
# L3T from one comparison near the plaquette

`Sec6.formula` : the exponent is `q0 + x·Hs x/2 + L.tot σ x w - L.tot ∅ 0 w`. So ties and residues are not needed. The terms of cubes farther than `2R` from `z`
(`R = rI`) change little by the mixed bounds of `LocHyp` (one cube of labels at a time); for the nearer ones `NearT` compares with the global function `Vq`, whose far part is
small by `FamT`. **`l3T_of : LocHyp → FamT → NearT → L3T`.**
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Metric Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGana
open NGloc

/-! ## one cube of labels at a time -/

section Tele
variable {L Q : Type} (ow : L → Q)

/-- the labels over the cubes of `D` put to `0`. -/
def offQ (D : Finset Q) (x : L → ℝ) : L → ℝ := fun u => if ow u ∈ D then 0 else x u

theorem offQ_insert (q : Q) (D : Finset Q) (x : L → ℝ) : offQ ow (insert q D) x = offQ ow {q} (offQ ow D x) := funext fun u => by
  unfold offQ
  by_cases h1 : ow u = q
  · simp [h1]
  · by_cases h2 : ow u ∈ D <;> simp [h1, h2]

theorem tele {f : (L → ℝ) → ℝ} {G : (L → ℝ) → Prop} {b : Q → ℝ} {D : Finset Q} (hG : ∀ y, G y → ∀ q ∈ D, G (offQ ow {q} y)) (h : ∀ y, G y → ∀ q ∈ D, |f y - f (offQ ow {q} y)| ≤ b q) :
    ∀ D' ⊆ D, ∀ y, G y → G (offQ ow D' y) ∧ |f y - f (offQ ow D' y)| ≤ ∑ q ∈ D', b q := by
  intro D'
  induction D' using Finset.induction_on with
  | empty =>
    intro _ y hy
    have e : offQ ow ∅ y = y := funext fun u => by simp [offQ]
    rw [e]; exact ⟨hy, by simp⟩
  | insert q D' hq ih =>
    intro hs y hy
    obtain ⟨h1, h2⟩ := ih ((subset_insert _ _).trans hs) y hy
    have hqD := hs (mem_insert_self _ _)
    rw [offQ_insert, sum_insert hq]
    refine ⟨hG _ h1 q hqD, ?_⟩
    have h3 := h _ h1 q hqD
    have := abs_sub_le (f y) (f (offQ ow D' y)) (f (offQ ow {q} (offQ ow D' y)))
    linarith

/-- two points that agree outside the cubes of `D`. -/
theorem tele2 {f : (L → ℝ) → ℝ} {G : (L → ℝ) → Prop} {b : Q → ℝ} {D : Finset Q} (hG : ∀ y, G y → ∀ q ∈ D, G (offQ ow {q} y)) (h : ∀ y, G y → ∀ q ∈ D, |f y - f (offQ ow {q} y)| ≤ b q)
    {x x' : L → ℝ} (hx : G x) (hx' : G x') (he : ∀ u, ow u ∉ D → x u = x' u) : |f x - f x'| ≤ 2 * ∑ q ∈ D, b q := by
  have h1 := (tele ow hG h D (Subset.refl _) x hx).2
  have h2 := (tele ow hG h D (Subset.refl _) x' hx').2
  have e : offQ ow D x = offQ ow D x' := funext fun u => by
    unfold offQ
    split_ifs with h3
    · rfl
    · exact he u h3
  rw [e] at h1
  have := abs_sub_le (f x) (f (offQ ow D x')) (f x')
  rw [abs_sub_comm (f (offQ ow D x')) (f x')] at this
  linarith

end Tele

/-! ## the global function at one cube -/

section Vq
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g)

variable {P}

theorem iR_off (q' : Cube M) (x : A0Var M → ℝ) : iR (A0Var M) (offQ own {q'} x) = killL own q' (iR (A0Var M) x) := funext fun u => by
  rw [killL_app, iR_app, iR_app]
  unfold offQ
  by_cases h : own u = q' <;> simp [h]

theorem Qq_D [LamR] (he : 0 < P.p.eh 0) {r : ℝ} (hr : 0 < r) (hh : ∀ q, DifferentiableOn ℂ (GE P q) (ball 0 r)) (q : Cube M) (x : A0Var M → ℝ) :
    P.Qq q x = 1 / 2 * (iteratedFDeriv ℂ 2 (GE P q) 0 fun _ => iR (A0Var M) x).re := by
  have h0 : iR (A0Var M) 0 ∈ ball (0 : A0Var M → ℂ) r := by rw [map_zero]; exact mem_ball_self hr
  have h1 := reD (hh q) 2 h0 (fun _ => x)
  rw [map_zero] at h1
  rw [← h1]
  unfold RPar.Qq
  rw [LhP.quad_sum, iteratedFDeriv_two_apply]
  have e : (fun z => P.en0 z q) = fun z => (GE P q (iR (A0Var M) z)).re := funext fun z => en0_GE he z q
  rw [e]

/-- **one cube of labels changes the function at a far cube little.** -/
theorem Vq_dec [LamR] (he : 0 < P.p.eh 0) (he1 : P.p.eh 0 ≤ 1) {Ct : ℝ} (hCt : 1 ≤ Ct) (fE : FamB own dC (GE P) (1 / (Ct * P.p.eh 0)) (Ct / P.p.eh 0 ^ 2) (1 / Ct)) (fW : FamB own dC (GW P) (1 / (Ct * P.p.eh 0)) Ct (1 / Ct))
    (fL : FamB own dC (Glg P) (1 / (Ct * P.p.eh 0)) Ct (1 / Ct)) {x : A0Var M → ℝ} (hx : ‖x‖ < 1 / (Ct * P.p.eh 0)) (q q' : Cube M) :
    |Vq P q x - Vq P q (offQ own {q'} x)| ≤ 19 * Ct / P.p.eh 0 ^ 2 * Real.exp (-(1 / Ct * dC q q')) := by
  set r := 1 / (Ct * P.p.eh 0) with hr
  have hC0 : 0 < Ct := by linarith
  have hr0 : 0 < r := by positivity
  set X := iR (A0Var M) x with hX
  have hXr : X ∈ ball (0 : A0Var M → ℂ) r := by rw [mem_ball_zero_iff, hX, iR_norm]; exact hx
  set t := Real.exp (-(1 / Ct * dC q q')) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have e1 := fE.dec q q' X hXr
  have e2 := fW.dec q q' X hXr
  have e3 := fL.dec q q' X hXr
  rw [← ht] at e1 e2 e3
  have hU : IsOpen (ball (0 : A0Var M → ℂ) r) := isOpen_ball
  -- the second order part
  have e4 : |P.Qq q x - P.Qq q (offQ own {q'} x)| ≤ 16 * (Ct / P.p.eh 0 ^ 2 * t) := by
    rw [Qq_D he hr0 fE.hol, Qq_D he hr0 fE.hol, iR_off, ← hX, ← mul_sub, ← Complex.sub_re]
    set κ := killL (Q := Cube M) own q' with hκ
    have hκb : ∀ z ∈ ball (0 : A0Var M → ℂ) r, κ z ∈ ball (0 : A0Var M → ℂ) r := fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢; exact (killL_le own _ _).trans_lt hz
    have hG := LaP.hol_smooth hU (fE.hol q) 2
    have hV : IsOpen (κ ⁻¹' ball (0 : A0Var M → ℂ) r) := hU.preimage κ.continuous
    have hGk : ContDiffOn ℂ (2 : ℕ) (GE P q ∘ κ) (κ ⁻¹' ball (0 : A0Var M → ℂ) r) := hG.comp κ.contDiff.contDiffOn fun z hz => hz
    have h0r : (0 : A0Var M → ℂ) ∈ ball (0 : A0Var M → ℂ) r := mem_ball_self hr0
    have h6 := κ.iteratedFDerivWithin_comp_right hG hU.uniqueDiffOn hV.uniqueDiffOn (hκb 0 h0r) (le_refl ((2 : ℕ) : WithTop ℕ∞))
    rw [iteratedFDerivWithin_of_isOpen 2 hV (hκb 0 h0r), iteratedFDerivWithin_of_isOpen 2 hU (hκb 0 h0r), map_zero] at h6
    have h7 : (iteratedFDeriv ℂ 2 (GE P q) 0 fun _ => κ X) = iteratedFDeriv ℂ 2 (GE P q ∘ κ) 0 fun _ => X := by rw [h6]; rfl
    have h8 : iteratedFDeriv ℂ 2 (fun z => GE P q z - GE P q (κ z)) 0 = iteratedFDeriv ℂ 2 (GE P q) 0 - iteratedFDeriv ℂ 2 (GE P q ∘ κ) 0 := by
      have e : (fun z => GE P q z - GE P q (κ z)) = GE P q - GE P q ∘ κ := rfl
      rw [e]
      exact iteratedFDeriv_sub_apply (hG.contDiffAt (hU.mem_nhds h0r)) (hGk.contDiffAt (hV.mem_nhds (hκb 0 h0r)))
    rw [h7, ← _root_.sub_apply, ← h8]
    have h9 := cauchyF 2 hr0 (hG.sub (hGk.mono hκb)) fun z hz => by
      have := fE.dec q q' z hz
      rw [← ht] at this
      exact this
    have h10 := (iteratedFDeriv ℂ 2 (fun z => GE P q z - GE P q (κ z)) 0).le_opNorm fun _ => X
    rw [Fin.prod_univ_two] at h10
    have hXn : ‖X‖ ≤ r := (mem_ball_zero_iff.1 hXr).le
    have h11 : ‖(iteratedFDeriv ℂ 2 (fun z => GE P q z - GE P q (κ z)) 0) fun _ => X‖ ≤ 32 * (Ct / P.p.eh 0 ^ 2 * t) := by
      refine h10.trans ?_
      have h12 : Cc 2 = 32 := by norm_num [Cc]
      rw [h12] at h9
      calc _ ≤ 32 * (Ct / P.p.eh 0 ^ 2 * t) / r ^ 2 * (r * r) := mul_le_mul h9 (mul_le_mul hXn hXn (norm_nonneg _) hr0.le) (by positivity) (by positivity)
        _ = _ := by field_simp
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := (Complex.abs_re_le_norm _).trans h11
    linarith
  have f1 : |P.en0 x q - P.en0 (offQ own {q'} x) q| ≤ Ct / P.p.eh 0 ^ 2 * t := by
    rw [en0_GE he, en0_GE he, iR_off, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans e1
  have f2 : |(P.p.WW P.μ₀ 0 q (P.crt0 x)).re - (P.p.WW P.μ₀ 0 q (P.crt0 (offQ own {q'} x))).re| ≤ Ct * t := by
    have k : ∀ y : A0Var M → ℝ, P.p.WW P.μ₀ 0 q (P.crt0 y) = GW P q (iR (A0Var M) y) := fun y => by rw [LhP.crt_eq he y]; rfl
    rw [k, k, iR_off, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans e2
  have f3 : |Real.log (1 + x (Sum.inl q) / P.rho) - Real.log (1 + (offQ own {q'} x) (Sum.inl q) / P.rho)| ≤ Ct * t := by
    have k : ∀ y : A0Var M → ℝ, Real.log (1 + y (Sum.inl q) / P.rho) = (Glg P q (iR (A0Var M) y)).re := fun y => by
      unfold Glg
      rw [iR_app, show (1 : ℂ) + (y (Sum.inl q) : ℂ) / (P.rho : ℂ) = ((1 + y (Sum.inl q) / P.rho : ℝ) : ℂ) by push_cast; rfl, Complex.log_ofReal_re]
    rw [k, k, iR_off, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans e3
  have hB : Ct * t ≤ Ct / P.p.eh 0 ^ 2 * t := by
    refine mul_le_mul_of_nonneg_right ?_ ht0.le
    rw [le_div_iff₀ (by positivity)]
    have : P.p.eh 0 ^ 2 ≤ 1 := pow_le_one₀ he.le he1
    nlinarith
  unfold Vq
  rw [abs_le] at *
  have e5 : 19 * Ct / P.p.eh 0 ^ 2 * t = 19 * (Ct / P.p.eh 0 ^ 2 * t) := by ring
  rw [e5]
  constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, e4.1, e4.2]

end Vq

/-! ## sums over cubes -/

section Geo
variable {M : ℕ} [NeZero M]

theorem ball_card (z : Cube M) (r : ℕ) : ((Ball z r).card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 3 := by
  have := (MiP.cubesT (n := M)).ball z r
  unfold Ball
  exact_mod_cast this

theorem mem_Ball (z q : Cube M) (r : ℕ) : q ∈ Ball z r ↔ dT z q ≤ r := by unfold Ball; simp

/-- a far cube and a near cube. -/
theorem far_exp {c : ℝ} (hc : 0 ≤ c) {R : ℕ} {z q q' : Cube M} (hq : 2 * R < dT z q) (hq' : dT z q' ≤ R) :
    Real.exp (-(c * (dT q q' : ℝ))) ≤ Real.exp (-(c / 2 * R)) * Real.exp (-(c / 4 * (dT z q : ℝ))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : (dT z q : ℝ) ≤ dT z q' + dT q' q := by exact_mod_cast MiP.dT_tri z q' q
  have h2 : (dT q' q : ℝ) = dT q q' := by rw [MiP.dT_comm]
  have h3 : 2 * (R : ℝ) ≤ dT z q := by exact_mod_cast hq.le
  have h4 : (dT z q' : ℝ) ≤ R := by exact_mod_cast hq'
  have h5 : (R : ℝ) / 2 + (dT z q : ℝ) / 4 ≤ dT q q' := by linarith
  have := mul_le_mul_of_nonneg_left h5 hc
  linarith

theorem shellN {t : ℝ} (ht : 0 < t) (z : Cube M) : ∑ q, Real.exp (-(t * (dT z q : ℝ))) ≤ ToP.Ssh t := by
  have := ToP.shell (MiP.cubesT (n := M)) ht z
  refine le_trans (le_of_eq (sum_congr rfl fun q _ => ?_)) this
  rw [neg_mul]

end Geo

/-! ## the terms of `LocHyp` -/

section Terms
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {K' : Comps M}

/-- one cube of labels in one term. -/
theorem mixed_one {L : Local K'} {adm : Finset K'.C → (A0Var M → ℝ) → (∀ c, K'.Om c) → Prop} {P₀ C₀ θ c₀ κ₀ : ℝ} (H : L.Hyp adm P₀ C₀ θ c₀ κ₀) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hc : 0 ≤ c₀) {σ : Finset K'.C} (hσ : K'.Sep σ)
    {t : L.T} {q : Cube M} (ht : L.X t = {q}) {q' : Cube M} (hq' : q' ∉ K'.WW σ) {y : A0Var M → ℝ} {w : ∀ c, K'.Om c} (hy : ∀ u, |y u| ≤ P₀) (ha : adm σ y w) :
    |L.V t σ y w - L.V t σ (offQ own {q'} y) w| ≤ Real.exp (-(c₀ / 2 * (dT q q' : ℝ))) * L.k σ t := by
  have h := H.mixed t σ σ ∅ {q'} hσ (by rw [union_empty]) (disjoint_empty_right _) (fun c hc => absurd hc (notMem_empty c)) (by rw [union_empty, disjoint_singleton_left]; exact hq') (Or.inr (singleton_nonempty _)) y w hy (by rw [union_empty]; exact ha)
  have hp : ({q'} : Finset (Cube M)).powerset = {∅, {q'}} := by
    ext T; rw [mem_powerset, subset_singleton_iff, mem_insert, mem_singleton]
  have e1 : onC (univ \ (L.RR (∅ \ ∅) ∪ ({q'} \ {q'}))) y = y := funext fun u => by
    unfold onC Local.RR; simp
  have e2 : onC (univ \ (L.RR (∅ \ ∅) ∪ ({q'} \ ∅))) y = offQ own {q'} y := funext fun u => by
    unfold onC Local.RR offQ
    by_cases hu : own u = q' <;> simp [hu]
  have e3 : L.mixed t σ ∅ {q'} y w = L.V t σ y w - L.V t σ (offQ own {q'} y) w := by
    unfold Local.mixed
    rw [powerset_empty, sum_singleton, hp, sum_pair (singleton_ne_empty q').symm, union_empty, e1, e2]
    simp; ring
  rw [e3, Sec6.transv_empty, sum_singleton, union_empty, card_empty, pow_zero, one_mul, card_singleton, pow_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (L.k_nonneg σ t))
  obtain ⟨y', hy', h1⟩ := Sec6.netLen_dist (X := L.X t) (Q := {q'}) (z := q') (L.X_ne t) (mem_singleton_self _)
  rw [ht, mem_singleton] at hy'
  rw [hy', Sec8.dT_symm] at h1
  have h2 : (dT q q' : ℝ) ≤ 2 * (netLen (L.X t) {q'} : ℝ) := by exact_mod_cast h1
  calc θ * Real.exp (-c₀ * (netLen (L.X t) {q'} : ℝ)) ≤ 1 * Real.exp (-c₀ * (netLen (L.X t) {q'} : ℝ)) := mul_le_mul_of_nonneg_right hθ (Real.exp_pos _).le
    _ ≤ _ := by
      rw [one_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h2 hc
      linarith

/-- the sizes, summed with a weight of the cube. -/
theorem sum_k {L : Local K'} {adm : Finset K'.C → (A0Var M → ℝ) → (∀ c, K'.Om c) → Prop} {P₀ C₀ θ c₀ κ₀ : ℝ} (H : L.Hyp adm P₀ C₀ θ c₀ κ₀) (hκ : 0 ≤ κ₀) {σ : Finset K'.C} (hσ : K'.Sep σ) (Qt : L.T → Cube M) (hQ : ∀ t, L.X t = {Qt t})
    (f : Cube M → ℝ) (hf : ∀ q, 0 ≤ f q) : ∑ t, f (Qt t) * L.k σ t ≤ C₀ * ∑ q, f q := by
  rw [← sum_fiberwise (s := (univ : Finset L.T)) (g := Qt) (f := fun t => f (Qt t) * L.k σ t), mul_sum]
  refine sum_le_sum fun q _ => ?_
  have h1 : ∑ t ∈ univ.filter (fun t => Qt t = q), f (Qt t) * L.k σ t = f q * ∑ t ∈ univ.filter (fun t => Qt t = q), L.k σ t := by
    rw [mul_sum]; exact sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]
  have h2 : ∑ t ∈ univ.filter (fun t => Qt t = q), L.k σ t ≤ C₀ := by
    refine le_trans ?_ (H.sumk σ hσ q)
    have e : (univ.filter fun t => q ∈ L.X t) = univ.filter fun t => Qt t = q := by
      ext t; simp only [mem_filter, mem_univ, true_and]; rw [hQ, mem_singleton]; exact eq_comm
    rw [e]
    refine sum_le_sum fun t _ => le_mul_of_one_le_right (L.k_nonneg σ t) (Real.one_le_exp (by positivity))
  refine (le_of_eq h1).trans ?_
  rw [mul_comm C₀]
  exact mul_le_mul_of_nonneg_left h2 (hf q)

end Terms

/-! ## the three parts of the difference -/

section Parts
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

/-- the global function at the far cubes. -/
theorem far_V [LamR] {Ct D : ℝ} (hCt : 1 ≤ Ct) (hD : 0 ≤ D) (hdec : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ P.Pw) → ∀ q q', |Vq P q x - Vq P q (offQ own {q'} x)| ≤ D * Real.exp (-(1 / Ct * dC q q')))
    {R : ℕ} {z : Cube M} {x x' : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ P.Pw) (hx' : ∀ u, |x' u| ≤ P.Pw) (he : ∀ u, own u ∉ Ball z R → x u = x' u) :
    |∑ q ∈ (Ball z (2 * R))ᶜ, (Vq P q x - Vq P q x')| ≤ (2 * (R : ℝ) + 1) ^ 3 * (2 * D * ToP.Ssh (1 / Ct / 4)) * Real.exp (-(1 / Ct / 2 * R)) := by
  have hC0 : 0 < Ct := by linarith
  have hG : ∀ y : A0Var M → ℝ, (∀ u, |y u| ≤ P.Pw) → ∀ q ∈ Ball z R, ∀ u, |offQ own {q} y u| ≤ P.Pw := fun y hy q _ u => by
    unfold offQ; split_ifs
    · rw [abs_zero]; exact (abs_nonneg _).trans (hy u)
    · exact hy u
  have h1 : ∀ q ∈ (Ball z (2 * R))ᶜ, |Vq P q x - Vq P q x'| ≤ ((2 * (R : ℝ) + 1) ^ 3 * (2 * D) * Real.exp (-(1 / Ct / 2 * R))) * Real.exp (-(1 / Ct / 4 * (dT z q : ℝ))) := fun q hq => by
    have hq2 : 2 * R < dT z q := by rw [mem_compl, mem_Ball] at hq; omega
    have h2 := tele2 own (f := Vq P q) (G := fun y => ∀ u, |y u| ≤ P.Pw) (b := fun q' => D * Real.exp (-(1 / Ct * dC q q'))) (D := Ball z R) hG (fun y hy q' _ => hdec y hy q q') hx hx' he
    refine h2.trans ?_
    have h3 : ∑ q' ∈ Ball z R, D * Real.exp (-(1 / Ct * dC q q')) ≤ ∑ _q' ∈ Ball z R, D * (Real.exp (-(1 / Ct / 2 * R)) * Real.exp (-(1 / Ct / 4 * (dT z q : ℝ)))) :=
      sum_le_sum fun q' hq' => mul_le_mul_of_nonneg_left (far_exp (by positivity) hq2 ((mem_Ball _ _ _).1 hq')) hD
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 := ball_card z R
    have h5 : 0 ≤ D * (Real.exp (-(1 / Ct / 2 * R)) * Real.exp (-(1 / Ct / 4 * (dT z q : ℝ)))) := by positivity
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    calc _ ≤ 2 * ((2 * (R : ℝ) + 1) ^ 3 * (D * (Real.exp (-(1 / Ct / 2 * R)) * Real.exp (-(1 / Ct / 4 * (dT z q : ℝ)))))) := by linarith
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
  rw [← mul_sum]
  have h7 : ∑ q ∈ (Ball z (2 * R))ᶜ, Real.exp (-(1 / Ct / 4 * (dT z q : ℝ))) ≤ ToP.Ssh (1 / Ct / 4) :=
    (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans (shellN (by positivity) z)
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq (by ring))

/-- the holes do not matter at the cubes near `z`. -/
theorem hole_V [LamR] {Ct D : ℝ} (hCt : 1 ≤ Ct) (hD : 0 ≤ D) (hdec : ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ P.Pw) → ∀ q q', |Vq P q x - Vq P q (offQ own {q'} x)| ≤ D * Real.exp (-(1 / Ct * dC q q')))
    {R : ℕ} {q : Cube M} (S : Finset (Cube M)) (hS : ∀ q' ∈ S, 2 * R < dT q q') {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ P.Pw) :
    |Vq P q x - Vq P q (offQ own S x)| ≤ D * ToP.Ssh (1 / Ct / 4) * Real.exp (-(1 / Ct / 2 * R)) := by
  have hC0 : 0 < Ct := by linarith
  have hG : ∀ y : A0Var M → ℝ, (∀ u, |y u| ≤ P.Pw) → ∀ q ∈ S, ∀ u, |offQ own {q} y u| ≤ P.Pw := fun y hy q _ u => by
    unfold offQ; split_ifs
    · rw [abs_zero]; exact (abs_nonneg _).trans (hy u)
    · exact hy u
  have h2 := (tele own (f := Vq P q) (G := fun y => ∀ u, |y u| ≤ P.Pw) (b := fun q' => D * Real.exp (-(1 / Ct * dC q q'))) (D := S) hG (fun y hy q' _ => hdec y hy q q') S (Subset.refl _) x hx).2
  refine h2.trans ?_
  have h3 : ∑ q' ∈ S, D * Real.exp (-(1 / Ct * dC q q')) ≤ ∑ q' ∈ S, D * Real.exp (-(1 / Ct / 2 * R)) * Real.exp (-(1 / Ct / 4 * (dT q q' : ℝ))) := sum_le_sum fun q' hq' => by
    have h4 := far_exp (c := 1 / Ct) (by positivity) (z := q) (q' := q) (hS q' hq') (by rw [MiP.dT_self]; exact Nat.zero_le _)
    rw [MiP.dT_comm q' q] at h4
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 hD
  refine h3.trans ?_
  rw [← mul_sum]
  have h7 : ∑ q' ∈ S, Real.exp (-(1 / Ct / 4 * (dT q q' : ℝ))) ≤ ToP.Ssh (1 / Ct / 4) :=
    (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans (shellN (by positivity) q)
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq (by ring))

/-- the terms of the far cubes. -/
theorem far_T {K' : Comps M} {L : Local K'} {adm : Finset K'.C → (A0Var M → ℝ) → (∀ c, K'.Om c) → Prop} {P₀ C₀ θ c₀ κ₀ : ℝ} (H : L.Hyp adm P₀ C₀ θ c₀ κ₀) (hA : IsAdm K' P₀ adm) (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ₀) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hc : 0 < c₀)
    {σ : Finset K'.C} (hσ : K'.Sep σ) (Qt : L.T → Cube M) (hQ : ∀ t, L.X t = {Qt t}) {R : ℕ} {z : Cube M} (hz : Disjoint (K'.WW σ) (Ball z R)) {x x' : A0Var M → ℝ} {w : ∀ c, K'.Om c}
    (hx : ∀ u, |x u| ≤ P₀) (hx' : ∀ u, |x' u| ≤ P₀) (hxa : adm σ x w) (hxa' : adm σ x' w) (he : ∀ u, own u ∉ Ball z R → x u = x' u) :
    |∑ t ∈ univ.filter (fun t => Qt t ∉ Ball z (2 * R)), (L.V t σ x w - L.V t σ x' w)| ≤ (2 * (R : ℝ) + 1) ^ 3 * (2 * C₀ * ToP.Ssh (c₀ / 8)) * Real.exp (-(c₀ / 4 * R)) := by
  have hG : ∀ y : A0Var M → ℝ, ((∀ u, |y u| ≤ P₀) ∧ adm σ y w) → ∀ q ∈ Ball z R, (∀ u, |offQ own {q} y u| ≤ P₀) ∧ adm σ (offQ own {q} y) w := fun y hy q hq => by
    refine ⟨fun u => ?_, hA.congr σ y _ w w (fun u hu => ?_) (fun _ _ => rfl) hy.2⟩
    · unfold offQ; split_ifs
      · rw [abs_zero]; exact (abs_nonneg _).trans (hy.1 u)
      · exact hy.1 u
    · unfold offQ
      have h1 : own u ∈ K'.WW σ := by have := (mem_sdiff.1 hu).1; simpa [lab] using this
      rw [if_neg fun h => disjoint_left.1 hz h1 (by rw [mem_singleton.1 h]; exact hq)]
  have h1 : ∀ t ∈ univ.filter (fun t => Qt t ∉ Ball z (2 * R)), |L.V t σ x w - L.V t σ x' w| ≤ ((2 * (R : ℝ) + 1) ^ 3 * 2 * Real.exp (-(c₀ / 4 * R))) * (Real.exp (-(c₀ / 8 * (dT z (Qt t) : ℝ))) * L.k σ t) := fun t ht => by
    have hq2 : 2 * R < dT z (Qt t) := by have := (mem_filter.1 ht).2; rw [mem_Ball] at this; omega
    have hk := L.k_nonneg σ t
    have h2 := tele2 own (f := fun y => L.V t σ y w) (G := fun y => (∀ u, |y u| ≤ P₀) ∧ adm σ y w) (b := fun q' => Real.exp (-(c₀ / 2 * (dT (Qt t) q' : ℝ))) * L.k σ t) (D := Ball z R) hG
      (fun y hy q' hq' => mixed_one H hθ0 hθ hc.le hσ (hQ t) (fun h => disjoint_left.1 hz h hq') hy.1 hy.2) ⟨hx, hxa⟩ ⟨hx', hxa'⟩ he
    refine h2.trans ?_
    have e : c₀ / 2 / 2 = c₀ / 4 ∧ c₀ / 2 / 4 = c₀ / 8 := ⟨by ring, by ring⟩
    have h3 : ∑ q' ∈ Ball z R, Real.exp (-(c₀ / 2 * (dT (Qt t) q' : ℝ))) * L.k σ t ≤ ∑ _q' ∈ Ball z R, Real.exp (-(c₀ / 4 * R)) * Real.exp (-(c₀ / 8 * (dT z (Qt t) : ℝ))) * L.k σ t := sum_le_sum fun q' hq' => by
      have h4 := far_exp (c := c₀ / 2) (by positivity) hq2 ((mem_Ball _ _ _).1 hq')
      rw [e.1, e.2] at h4
      exact mul_le_mul_of_nonneg_right h4 hk
    rw [sum_const, nsmul_eq_mul] at h3
    have h5 : 0 ≤ Real.exp (-(c₀ / 4 * R)) * Real.exp (-(c₀ / 8 * (dT z (Qt t) : ℝ))) * L.k σ t := by positivity
    have h6 := mul_le_mul_of_nonneg_right (ball_card z R) h5
    calc _ ≤ 2 * ((2 * (R : ℝ) + 1) ^ 3 * (Real.exp (-(c₀ / 4 * R)) * Real.exp (-(c₀ / 8 * (dT z (Qt t) : ℝ))) * L.k σ t)) := by linarith
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
  rw [← mul_sum]
  have h7 : ∑ t ∈ univ.filter (fun t => Qt t ∉ Ball z (2 * R)), Real.exp (-(c₀ / 8 * (dT z (Qt t) : ℝ))) * L.k σ t ≤ C₀ * ToP.Ssh (c₀ / 8) := by
    refine (sum_le_univ_sum_of_nonneg fun t => mul_nonneg (Real.exp_pos _).le (L.k_nonneg σ t)).trans ?_
    refine (sum_k H hκ hσ Qt hQ (fun q => Real.exp (-(c₀ / 8 * (dT z q : ℝ)))) fun _ => (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (shellN (by positivity) z) hC₀
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq (by ring))

end Parts

/-! ## the statement -/

/-- as `NGloc.TPre.raise`, with a threshold that may depend on the rate `γ` too. -/
theorem TPre.raiseA [LamR] {C C' : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h : TPre C) (L : ℝ → ℝ → ℝ)
    (hC : ∀ (A : RBase) (K cR Ct a b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g), 0 < A.γ → 1 ≤ Ct → L A.γ Ct ≤ P.LL 0 → C A K cR Ct a b P → C' A K cR Ct a b P) : TPre C' := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₁, a1, H₁⟩ := h δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨γ₁, a1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₁, a2, H₁⟩ := H₁ A hA e1 e2 e3 e4 hγ
  refine ⟨K₁, a2, fun K hK => ?_⟩
  obtain ⟨c₁, a3, H₁⟩ := H₁ K hK
  refine ⟨c₁, a3, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, a4, H₁⟩ := H₁ cR hc hc'
  refine ⟨η₁, a4, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₁, a5, H₁⟩ := H₁ δ₀ hd hd'
  refine ⟨C₁, a5, fun Ct hCt a b ha hb => ?_⟩
  obtain ⟨l₁, H₁⟩ := H₁ Ct hCt a b ha hb
  exact ⟨max l₁ (L A.γ Ct), fun M κ _ g P hP hx hl => hC A K cR Ct a b P hA.γ_pos (a5.trans hCt) ((le_max_right _ _).trans hl) (H₁ M κ g P hP hx ((le_max_left _ _).trans hl))⟩

def Cst3 (γ Ct : ℝ) : ℝ := 76 * Ct * ToP.Ssh (1 / Ct / 4) + 8 * Ct * ToP.Ssh (γ / 4000 / 8)
def aa3 (γ Ct : ℝ) : ℝ := min (1 / Ct / 2) (γ / 4000 / 4)
def W3 (γ Ct : ℝ) : ℝ := 16 * (1 + Cst3 γ Ct) + Ct ^ 2 + 2 * Ct

theorem Cst3_nn {γ Ct : ℝ} (hC : 1 ≤ Ct) : 0 ≤ Cst3 γ Ct := by
  unfold Cst3
  have := ToP.Ssh_nonneg (1 / Ct / 4); have := ToP.Ssh_nonneg (γ / 4000 / 8); positivity

theorem thr3 (γ Ct : ℝ) : ∃ l₁ : ℝ, 1 ≤ l₁ ∧ (0 < γ → 1 ≤ Ct → ∀ l : ℝ, l₁ ≤ l → l ^ 6 * Real.exp (-(l / 3)) * W3 γ Ct ≤ 1 ∧ 96 ≤ aa3 γ Ct * l) := by
  by_cases h : 0 < γ ∧ 1 ≤ Ct
  · obtain ⟨hγ, hC⟩ := h
    have hC0 : 0 < Ct := by linarith
    have hW : 0 < W3 γ Ct := by have := Cst3_nn (γ := γ) hC; unfold W3; positivity
    have ha : 0 < aa3 γ Ct := lt_min (by positivity) (by positivity)
    obtain ⟨l₁, h1⟩ := GoP.small_of 1 (W3 γ Ct)⁻¹ (1 / 3) 6 (inv_pos.2 hW) (by norm_num)
    refine ⟨max 1 (max l₁ (96 / aa3 γ Ct)), le_max_left _ _, fun _ _ l hl => ⟨?_, ?_⟩⟩
    · have h2 := h1 l (((le_max_left _ _).trans (le_max_right _ _)).trans hl)
      rw [one_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 hW.le
      rwa [inv_mul_cancel₀ hW.ne', show l * (1 / 3) = l / 3 by ring] at h3
    · have h2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
      rw [div_le_iff₀ ha] at h2; linarith
  · exact ⟨1, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

/-- the numbers at the end. -/
theorem num3 {γ Ct l : ℝ} {R : ℕ} (hC : 1 ≤ Ct) (hl : 1 ≤ l) (h1 : l ^ 6 * Real.exp (-(l / 3)) * W3 γ Ct ≤ 1) (h2 : 96 ≤ aa3 γ Ct * l) (hR : (R : ℝ) ≤ l ^ 2 / 4) (hR' : l ^ 2 / 4 < R + 1) :
    (4 * (R : ℝ) + 1) ^ 3 * (2 * Real.exp (-(21 * l)) + Cst3 γ Ct * Real.exp (2 * l) * Real.exp (-(aa3 γ Ct * R))) ≤ Real.exp (-(20 * l)) := by
  have hCs := Cst3_nn (γ := γ) hC
  have hC0 : 0 < Ct := by linarith
  have ha2 : aa3 γ Ct ≤ 1 / 2 := (min_le_left _ _).trans (by
    have : 1 / Ct ≤ 1 := by rw [div_le_one hC0]; exact hC
    linarith)
  have ha0 : 0 < aa3 γ Ct := by by_contra h; nlinarith
  have k1 : Real.exp (2 * l) * Real.exp (-(aa3 γ Ct * R)) ≤ 2 * Real.exp (-(21 * l)) := by
    rw [← Real.exp_add]
    have k2 : 2 * l + -(aa3 γ Ct * R) ≤ 1 / 2 + -(21 * l) := by nlinarith
    refine (Real.exp_le_exp.2 k2).trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have k3 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have := Real.exp_one_lt_d9
      norm_num; linarith
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) two_ne_zero).1 k3
  have k4 : (4 * (R : ℝ) + 1) ^ 3 ≤ 8 * l ^ 6 := by
    have : 4 * (R : ℝ) + 1 ≤ 2 * l ^ 2 := by nlinarith
    calc (4 * (R : ℝ) + 1) ^ 3 ≤ (2 * l ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * l ^ 6 := by ring
  have hE := Real.exp_pos (-(21 * l))
  have k5 : 2 * Real.exp (-(21 * l)) + Cst3 γ Ct * Real.exp (2 * l) * Real.exp (-(aa3 γ Ct * R)) ≤ 2 * (1 + Cst3 γ Ct) * Real.exp (-(21 * l)) := by
    have := mul_le_mul_of_nonneg_left k1 hCs
    linarith
  have k6 : 0 ≤ 2 * Real.exp (-(21 * l)) + Cst3 γ Ct * Real.exp (2 * l) * Real.exp (-(aa3 γ Ct * R)) := by positivity
  refine (mul_le_mul k4 k5 k6 (by positivity)).trans ?_
  have e : Real.exp (-(21 * l)) = Real.exp (-l) * Real.exp (-(20 * l)) := by rw [← Real.exp_add]; congr 1; ring
  have k7 : Real.exp (-l) ≤ Real.exp (-(l / 3)) := Real.exp_le_exp.2 (by linarith)
  have k8 : l ^ 6 * Real.exp (-l) * (16 * (1 + Cst3 γ Ct)) ≤ 1 := by
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left k7 (by positivity)) ?_ (by positivity) (by positivity)) h1
    unfold W3; nlinarith
  rw [e]
  calc 8 * l ^ 6 * (2 * (1 + Cst3 γ Ct) * (Real.exp (-l) * Real.exp (-(20 * l)))) = (l ^ 6 * Real.exp (-l) * (16 * (1 + Cst3 γ Ct))) * Real.exp (-(20 * l)) := by ring
    _ ≤ 1 * Real.exp (-(20 * l)) := mul_le_mul_of_nonneg_right k8 (Real.exp_pos _).le
    _ = _ := one_mul _

set_option maxHeartbeats 3200000 in
theorem l3T_of [LamR] (hL : LocHyp) (hF : FamT) (hN : NearT) : L3T := by
  choose lF h1l hlF using thr3
  refine TPre.raiseA (hL.and (hF.and hN)) lF ?_
  intro A K cR Ct a b M κ _ g P hγ hCt hl hP n hn hB hM L E hE z σ hσ hz x x' w hx hx' he hΦ
  obtain ⟨hLP, ⟨hee, fE, fW, fL⟩, hNP⟩ := hP
  obtain ⟨n1, n2⟩ := hlF A.γ Ct hγ hCt (P.LL 0) hl
  have hl1 : 1 ≤ P.LL 0 := (h1l _ _).trans hl
  have hC0 : 0 < Ct := by linarith
  have hE' : IsExp P n A.γ K P.Pw (k6 A.γ Ct) Ct (fun _ _ => 1) L E := hE
  obtain ⟨hAd, hHyp, hAdm⟩ := hLP n hn (40 * g.r) hB _ _ L E hE'
  set l := P.LL 0 with hld
  have hel : P.p.eh 0 = Real.exp (-l) := by rw [hld]; unfold RPar.LL; rw [neg_neg, Real.exp_log hee]
  have he1 : P.p.eh 0 ≤ 1 := by rw [hel]; exact Real.exp_le_one_iff.2 (by linarith)
  have hCs := Cst3_nn (γ := A.γ) hCt
  have hl4 : l ^ 4 ≤ l ^ 6 := pow_le_pow_right₀ hl1 (by norm_num)
  have hE3 := Real.exp_pos (-(l / 3))
  -- the windows
  have hPw : P.Pw = l ^ 4 := rfl
  have hPw0 : 0 ≤ P.Pw := by rw [hPw]; positivity
  have hPL : P.Pw ≤ P.PL Ct := by unfold RPar.PL; exact le_mul_of_one_le_left hPw0 hCt
  have hwin : P.Pw < 1 / (Ct * P.p.eh 0) := by
    rw [lt_div_iff₀ (by positivity), hPw, hel]
    have k1 : Real.exp (-l) ≤ Real.exp (-(l / 3)) := Real.exp_le_exp.2 (by linarith)
    have k2 : l ^ 6 * Real.exp (-(l / 3)) * (2 * Ct) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) n1
      unfold W3; nlinarith [sq_nonneg Ct]
    have k3 : l ^ 4 * (Ct * Real.exp (-l)) ≤ l ^ 6 * (Ct * Real.exp (-(l / 3))) := mul_le_mul hl4 (mul_le_mul_of_nonneg_left k1 hC0.le) (by positivity) (by positivity)
    linarith
  have hθ0 : 0 ≤ P.tht Ct := by unfold RPar.tht RPar.PL; have := Real.rpow_nonneg hee.le (1 / 3 : ℝ); positivity
  have hθ1 : P.tht Ct ≤ 1 := by
    unfold RPar.tht RPar.PL
    rw [hPw, hel, ← Real.exp_mul, show -l * (1 / 3) = -(l / 3) by ring]
    refine le_trans ?_ n1
    have k4 : Ct * Real.exp (-(l / 3)) * (Ct * l ^ 4) ≤ l ^ 6 * Real.exp (-(l / 3)) * Ct ^ 2 := by
      have := mul_le_mul_of_nonneg_left hl4 (by positivity : 0 ≤ Ct ^ 2 * Real.exp (-(l / 3)))
      linarith
    refine k4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold W3; nlinarith
  -- the decay of the global function
  set D := 19 * Ct / P.p.eh 0 ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hDe : D = 19 * Ct * Real.exp (2 * l) := by
    rw [hD, hel, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]; congr 2; push_cast; ring
  have hdec : ∀ y : A0Var M → ℝ, (∀ u, |y u| ≤ P.Pw) → ∀ q q', |Vq P q y - Vq P q (offQ own {q'} y)| ≤ D * Real.exp (-(1 / Ct * dC q q')) := fun y hy q q' =>
    Vq_dec hee he1 hCt fE fW fL (lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hPw0).2 fun u => hy u) hwin) q q'
  -- the radii
  set R := rI P with hRd
  have hR1 : (R : ℝ) ≤ l ^ 2 / 4 := Nat.floor_le (by positivity)
  have hR2 : l ^ 2 / 4 < R + 1 := Nat.lt_floor_add_one _
  have hrA : 4 * R ≤ rA P := by
    unfold rA
    refine Nat.le_floor ?_
    push_cast; linarith
  have hfarW : ∀ y ∈ (P.cmp n (40 * g.r) hB).WW σ, 4 * R < dT z y := fun y hy => by
    by_contra h
    exact disjoint_left.1 hz hy ((mem_Ball _ _ _).2 ((not_lt.1 h).trans hrA))
  have hzR : Disjoint ((P.cmp n (40 * g.r) hB).WW σ) (Ball z R) := disjoint_left.2 fun y hy h => by
    have := hfarW y hy; rw [mem_Ball] at h; omega
  -- admissible
  have hxP : ∀ u, |x u| ≤ P.PL Ct := fun u => (hx u).trans hPL
  have hxP' : ∀ u, |x' u| ≤ P.PL Ct := fun u => (hx' u).trans hPL
  have ha := hAdm σ hσ x w hΦ
  have ha' : admF P n K (P.PL Ct) σ x' w := hAd.congr σ x x' w w (fun u hu => he u fun h => disjoint_left.1 hzR (by have := (mem_sdiff.1 hu).1; simpa [lab] using this) h) (fun _ _ => rfl) ha
  -- the exponent through the local terms
  have hact : ∀ y, E.act σ y w = E.q0 + 1 / 2 * (y ⬝ᵥ (P.HsF *ᵥ y)) + (L.tot σ y w - L.tot ∅ (fun _ => 0) w) := fun y => by
    rw [Sec6.formula L (k6 A.γ Ct) hσ y w]
    unfold Expo.act
    rw [hE'.gS, hE'.gR, hE'.gT, hE'.Hs]; ring
  obtain ⟨e, h1, h2⟩ := hE'.tm
  let Qt : L.T → Cube M := fun t => match e t with
    | Sum.inl q => q
    | Sum.inr cq => cq.2
  have hQi : ∀ t q, e t = Sum.inl q → Qt t = q := fun t q h => by show (match e t with | Sum.inl q => q | Sum.inr cq => cq.2) = q; rw [h]
  have hQr : ∀ t c q, e t = Sum.inr (c, q) → Qt t = q := fun t c q h => by show (match e t with | Sum.inl q => q | Sum.inr cq => cq.2) = q; rw [h]
  have hQ : ∀ t, L.X t = {Qt t} := fun t => by
    rcases h : e t with q | ⟨c, q⟩
    · rw [hQi t q h]; exact (h1 t q h).1
    · rw [hQr t c q h]; exact (h2 t c q h).1
  -- far terms
  have hT := far_T hHyp hAd (by positivity) zero_le_one hθ0 hθ1 (by positivity) hσ Qt hQ hzR hxP hxP' ha ha' he
  have hV := far_V hCt hD0 hdec hx hx' he
  -- near terms
  have hnear : ∑ t ∈ univ.filter (fun t => ¬ Qt t ∉ Ball z (2 * R)), (L.V t σ x w - L.V t σ x' w) = ∑ q ∈ Ball z (2 * R), (VaF P n q σ x w - VaF P n q σ x' w) := by
    let F : Cube M ⊕ (P.cmp n (40 * g.r) hB).C × Cube M → ℝ := fun s => match s with
      | Sum.inl q => if q ∈ Ball z (2 * R) then VaF P n q σ x w - VaF P n q σ x' w else 0
      | Sum.inr _ => 0
    have h3 : ∀ t, (if ¬ Qt t ∉ Ball z (2 * R) then L.V t σ x w - L.V t σ x' w else 0) = F (e t) := fun t => by
      rcases h : e t with q | ⟨c, q⟩
      · rw [hQi t q h, (h1 t q h).2.1]
        show _ = if q ∈ Ball z (2 * R) then VaF P n q σ x w - VaF P n q σ x' w else 0
        by_cases h4 : q ∈ Ball z (2 * R) <;> simp [h4]
      · rw [hQr t c q h, (h2 t c q h).2.1]
        show _ = (0 : ℝ)
        by_cases h4 : q ∈ Ball z (2 * R)
        · rw [if_pos (not_not.2 h4)]
          have h5 : ¬ (c ∈ σ ∧ q ∈ c.1.RN g.N g.bx g.ρf) := fun h6 => by
            have h7 := hfarW q (mem_biUnion.2 ⟨c, h6.1, L.Rm_sub c (by rw [hE'.Rm]; exact h6.2)⟩)
            rw [mem_Ball] at h4; omega
          unfold VbF
          rw [if_neg h5, if_neg h5, sub_zero]
        · rw [if_neg (not_not.2 h4)]
    rw [sum_filter, sum_congr rfl fun t _ => h3 t, Equiv.sum_comp e F, Fintype.sum_sum_type]
    show ∑ q, (if q ∈ Ball z (2 * R) then VaF P n q σ x w - VaF P n q σ x' w else 0) + ∑ _s : (P.cmp n (40 * g.r) hB).C × Cube M, (0 : ℝ) = _
    rw [sum_const_zero, add_zero, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext q; simp
  have htot : L.tot σ x w - L.tot σ x' w = ∑ t ∈ univ.filter (fun t => Qt t ∉ Ball z (2 * R)), (L.V t σ x w - L.V t σ x' w) + ∑ q ∈ Ball z (2 * R), (VaF P n q σ x w - VaF P n q σ x' w) := by
    rw [← hnear, sum_filter_add_sum_filter_not]
    unfold Local.tot
    rw [← sum_sub_distrib]
  have hVs : VsM P x - VsM P x' = ∑ q ∈ Ball z (2 * R), (Vq P q x - Vq P q x') + ∑ q ∈ (Ball z (2 * R))ᶜ, (Vq P q x - Vq P q x') := by
    rw [sum_add_sum_compl, VsM_sum, VsM_sum, ← sum_sub_distrib]
  -- one near cube
  have hxo : ∀ y : A0Var M → ℝ, xo P σ y = offQ own (L.RR σ) y := fun y => funext fun u => by
    unfold xo offQ
    have h8 : u ∈ (P.cmp n (40 * g.r) hB).HH σ ↔ own u ∈ L.RR σ := by
      unfold Comps.HH Local.RR
      rw [mem_biUnion, mem_biUnion]
      refine exists_congr fun c => and_congr_right fun _ => ?_
      rw [L.H_eq]; simp [lab]
    by_cases h9 : u ∈ (P.cmp n (40 * g.r) hB).HH σ
    · rw [if_pos h9, if_pos (h8.1 h9)]
    · rw [if_neg h9, if_neg fun h => h9 (h8.2 h)]
  set H4 := D * ToP.Ssh (1 / Ct / 4) * Real.exp (-(1 / Ct / 2 * R)) with hH4
  have hone : ∀ q ∈ Ball z (2 * R), |(VaF P n q σ x w - VaF P n q σ x' w) - (Vq P q x - Vq P q x')| ≤ 2 * Real.exp (-(21 * l)) + 2 * H4 := fun q hq => by
    rw [mem_Ball] at hq
    have h10 : ∀ y ∈ (P.cmp n (40 * g.r) hB).WW σ, 2 * R < dT q y := fun y hy => by
      have h11 := hfarW y hy
      have h12 := MiP.dT_tri z q y
      omega
    have h13 : ∀ y ∈ (P.cmp n (40 * g.r) hB).WW σ, rI P < dT q y := fun y hy => by have := h10 y hy; omega
    have h14 : ∀ q' ∈ L.RR σ, 2 * R < dT q q' := fun q' hq' => by
      obtain ⟨c, hc, h15⟩ := mem_biUnion.1 hq'
      exact h10 q' (mem_biUnion.2 ⟨c, hc, L.Rm_sub c h15⟩)
    have a1 := hNP n hn hB σ hσ x w hx ha q h13
    have a2 := hNP n hn hB σ hσ x' w hx' ha' q h13
    have a3 := hole_V hCt hD0 hdec (L.RR σ) h14 hx
    have a4 := hole_V hCt hD0 hdec (L.RR σ) h14 hx'
    rw [hxo] at a1 a2
    rw [← hH4] at a3 a4
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have hnr : |∑ q ∈ Ball z (2 * R), ((VaF P n q σ x w - VaF P n q σ x' w) - (Vq P q x - Vq P q x'))| ≤ (4 * (R : ℝ) + 1) ^ 3 * (2 * Real.exp (-(21 * l)) + 2 * H4) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have hS4 := ToP.Ssh_nonneg (1 / Ct / 4)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (ball_card z (2 * R)).trans (le_of_eq ?_)
    push_cast; ring
  -- the sum
  rw [hact x, hact x']
  have e5 : (E.q0 + 1 / 2 * (x ⬝ᵥ (P.HsF *ᵥ x)) + (L.tot σ x w - L.tot ∅ (fun _ => 0) w) - (E.q0 + 1 / 2 * (x' ⬝ᵥ (P.HsF *ᵥ x')) + (L.tot σ x' w - L.tot ∅ (fun _ => 0) w))) -
      ((1 / 2 * (x ⬝ᵥ (P.HsF *ᵥ x)) + VsM P x) - (1 / 2 * (x' ⬝ᵥ (P.HsF *ᵥ x')) + VsM P x')) =
      ∑ t ∈ univ.filter (fun t => Qt t ∉ Ball z (2 * R)), (L.V t σ x w - L.V t σ x' w) + ∑ q ∈ Ball z (2 * R), ((VaF P n q σ x w - VaF P n q σ x' w) - (Vq P q x - Vq P q x')) -
        ∑ q ∈ (Ball z (2 * R))ᶜ, (Vq P q x - Vq P q x') := by
    rw [sum_sub_distrib (s := Ball z (2 * R)) (f := fun q => VaF P n q σ x w - VaF P n q σ x' w)]
    linarith
  rw [e5]
  refine le_trans ?_ (num3 hCt hl1 n1 n2 hR1 hR2)
  -- compare with the constants
  have hS4 := ToP.Ssh_nonneg (1 / Ct / 4)
  have hS8 := ToP.Ssh_nonneg (A.γ / 4000 / 8)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have x1 : Real.exp (-(1 / Ct / 2 * R)) ≤ Real.exp (-(aa3 A.γ Ct * R)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hR0))
  have x2 : Real.exp (-(A.γ / 4000 / 4 * R)) ≤ Real.exp (-(aa3 A.γ Ct * R)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0))
  set X := Real.exp (-(aa3 A.γ Ct * R)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hcub : (2 * (R : ℝ) + 1) ^ 3 ≤ (4 * (R : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hcub0 : (0 : ℝ) ≤ (4 * (R : ℝ) + 1) ^ 3 := by positivity
  have h2l : 1 ≤ Real.exp (2 * l) := Real.one_le_exp (by linarith)
  have y1 : H4 ≤ D * ToP.Ssh (1 / Ct / 4) * X := mul_le_mul_of_nonneg_left x1 (by positivity)
  have y2 : (2 * (R : ℝ) + 1) ^ 3 * (2 * D * ToP.Ssh (1 / Ct / 4)) * Real.exp (-(1 / Ct / 2 * R)) ≤ (4 * (R : ℝ) + 1) ^ 3 * (2 * (D * ToP.Ssh (1 / Ct / 4) * X)) := by
    calc _ ≤ (4 * (R : ℝ) + 1) ^ 3 * (2 * D * ToP.Ssh (1 / Ct / 4)) * X := mul_le_mul (mul_le_mul_of_nonneg_right hcub (by positivity)) x1 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have y3 : (2 * (R : ℝ) + 1) ^ 3 * (2 * (4 * Ct) * ToP.Ssh (A.γ / 4000 / 8)) * Real.exp (-(A.γ / 4000 / 4 * R)) ≤ (4 * (R : ℝ) + 1) ^ 3 * (8 * Ct * ToP.Ssh (A.γ / 4000 / 8) * Real.exp (2 * l) * X) := by
    calc _ ≤ (4 * (R : ℝ) + 1) ^ 3 * (2 * (4 * Ct) * ToP.Ssh (A.γ / 4000 / 8)) * X := mul_le_mul (mul_le_mul_of_nonneg_right hcub (by positivity)) x2 (Real.exp_pos _).le (by positivity)
      _ = (4 * (R : ℝ) + 1) ^ 3 * (8 * Ct * ToP.Ssh (A.γ / 4000 / 8) * 1 * X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2l (by positivity)) hX0.le) hcub0
  have y4 : (4 * (R : ℝ) + 1) ^ 3 * (2 * Real.exp (-(21 * l)) + 2 * H4) ≤ (4 * (R : ℝ) + 1) ^ 3 * (2 * Real.exp (-(21 * l)) + 2 * (D * ToP.Ssh (1 / Ct / 4) * X)) := mul_le_mul_of_nonneg_left (by linarith) hcub0
  have z1 := abs_le.1 (hT.trans y3)
  have z2 := abs_le.1 (hnr.trans y4)
  have z3 := abs_le.1 (hV.trans y2)
  have e6 : (4 * (R : ℝ) + 1) ^ 3 * (2 * Real.exp (-(21 * l)) + Cst3 A.γ Ct * Real.exp (2 * l) * X) = (4 * (R : ℝ) + 1) ^ 3 * (8 * Ct * ToP.Ssh (A.γ / 4000 / 8) * Real.exp (2 * l) * X) +
      (4 * (R : ℝ) + 1) ^ 3 * (2 * Real.exp (-(21 * l)) + 2 * (D * ToP.Ssh (1 / Ct / 4) * X)) + (4 * (R : ℝ) + 1) ^ 3 * (2 * (D * ToP.Ssh (1 / Ct / 4) * X)) := by
    rw [hDe]; unfold Cst3; ring
  rw [e6, abs_le]
  constructor <;> linarith [z1.1, z1.2, z2.1, z2.2, z3.1, z3.2]

end NGana

end

end PaperLean

#print axioms PaperLean.NGana.Vq_dec
#print axioms PaperLean.NGana.mixed_one
#print axioms PaperLean.NGana.sum_k
#print axioms PaperLean.NGana.far_V
#print axioms PaperLean.NGana.hole_V
#print axioms PaperLean.NGana.far_T
#print axioms PaperLean.NGana.l3T_of
