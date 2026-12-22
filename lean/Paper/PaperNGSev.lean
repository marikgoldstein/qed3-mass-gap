import PaperNGlow

/-!
# L7': the coefficient of order 4 of the unit energy is at most `-E₀²/Ct` : `NGloc.l7T : L7T`

`Eu x` is the energy of the critical fine configuration of the unit labels `x`; `v = vz P z` the response to the flux of the plaquette `z`; `Q4 P z y` the coefficient of `t⁴` in `Eu (t v + t² y)`.
Nothing here is random. No derivative of the critical configuration is computed; the trial configuration is made from the critical configuration itself.

* Part V : the hypotheses `Hy` at the points of the construction (`hyEx`, constants as in `formH`); charge conjugation: `Eu` is even in the bond labels, `v` has no radial components.
* Part A : Taylor with a bound (`tayN`); **MIN** (`minL`): near a local minimum a point that is stationary in the direction of `b` has at most the value of `b`, up to `C τ |b - a|²`.
* Part E : `endL`: if for all small `t` there are `w`, `r` with `⟨c, w⟩ = 0`, `|w| ≤ C (t² + r)`, `r ≤ C t` and `f (2 t v + w) ≤ 4 f (t v + t² y) - g t⁴ - b r² + C t (t² + r)²`, `y` the minimiser of the coefficient
  of `t⁴`, then this coefficient is at most `-g/12`.
* Part B : the functional `SR (F, ζ) = Σ enD + (pin/2) 5^N Σ |ζ - mean|²` of a real configuration (`engTot`); smooth, `≥ 0`, `0` at the vacuum, stationary at a critical configuration (`Cv.Eh`, `minWeak`, the scalar equations); `minR`.
* Part S : the critical configuration is a smooth function of its real data (`MinHol`, `hol_smooth`). Part G : `Eu` is `SR` at the critical configuration; gauge invariance (`Loc.gauge`): data with small phases.
* Part T : the trial configuration `tri`: all gauge invariant angles doubled, the modulus lowered by `τ η`; `Er (tri) ≤ 4 Er + τ² (Σ (dη)² + 32 lamR x₀² Σ η²) - τ x₀ Σ_b (η₊ + η₋)(1 - cos u_b)`, an exact inequality; the bump `eta`.
* Part L : `Lam_low`: `Σ_b (η₊ + η₋)(1 - cos u_b) ≥ 125^N flux²/160` (Jensen for the averages `Qb`, which are gauge covariant).
* Parts M, N : the trial configuration of the critical configuration of `t v + t² y` against the critical configuration of its own data: `mainI`, the hypothesis of `endL`, `r` = the residual of the means.
* Part Y : the derivatives of `Eu` at 0; the minimiser `ySt = -½ H⁻¹ D³Eu(v, v, ·)`; `coefP`. Part D : the third derivative decays (`tay_main` with one switch, limit `s → 0`, polarisation).
* Part F : the decay of `ySt`, the lower bound `⟨c, v⟩ ≥ 1/Cf`, the best `κ`. Part Z : the constants, `l7T`.
-/

section PartV

/-! # Part V: the hypotheses; charge conjugation -/

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace L7V

open NGloc

open FoP LhP

/-! ## the hypotheses at the points of the construction -/

/-- **the hypotheses `Hy`** for all labels up to `t₀/E₀`, `t₀ = δ₀/3`; the constants do not depend on `δ₀`. -/
theorem hyEx [LamR] {δ Mc gM : ℝ} {k : MinC} (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (F1 : MinF1 δ Mc gM k) (hol : MinHol δ Mc k) :
    ∃ w cs Ce C₄ : ℝ, 0 < w ∧ 1 ≤ Ce ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ w → ∃ l₀ : ℝ, ∀ (A : RBase) (K cR η : ℝ), A.δ = δ → A.Mc = Mc → A.gM = gM → A.k = k →
      ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η → P.p.xh 0 = δ₀ → l₀ ≤ P.LL 0 →
        Hy P.p k gM cs Ce C₄ (δ₀ / 3 / P.p.eh 0) ∧ 16 ≤ δ₀ / 3 / P.p.eh 0 := by
  obtain ⟨C₄, hC₄, hdat⟩ := datB_ex hδ hMc hg hg1 k
  obtain ⟨Ce, cs, hCe, hcs, hcs2, hloc⟩ := engLoc δ Mc gM k hδ hMc hg hg1 F1
  have hCm := k.Cm_le
  have hc2 := k.c₂_pos
  have hCm0 : 0 < k.Cm := by linarith
  have hC40 : 0 < C₄ := by linarith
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
  refine ⟨w / 2, cs, Ce, C₄, by positivity, hCe, fun δ₀ hd0 hd1 => ?_⟩
  set t₀ : ℝ := δ₀ / 3 with ht
  have ht0 : 0 < t₀ := by positivity
  refine ⟨-Real.log (t₀ / 16), fun A K cR η e1 e2 e3 e4 M κ _ g P hP hx hl => ?_⟩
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
  refine ⟨?_, by rw [le_div_iff₀ hee]; linarith⟩
  exact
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

/-! ## the sign of the bond labels -/

section flip

variable {M : ℕ} [NeZero M]

/-- the sign of a label. -/
def sgn : A0Var M → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

theorem sgn_sq (u : A0Var M) : sgn u * sgn u = 1 := by rcases u with q | b <;> simp [sgn]

/-- the change of the sign of the bond labels, as a linear equivalence. -/
def flpE (M : ℕ) [NeZero M] : (A0Var M → ℝ) ≃L[ℝ] (A0Var M → ℝ) := (OnS.sgE (sgn (M := M)) sgn_sq).toContinuousLinearEquiv
def flp (x : A0Var M → ℝ) : A0Var M → ℝ := fun u => sgn u * x u

theorem flpE_apply (x : A0Var M → ℝ) : flpE M x = flp x := rfl
theorem flp_inl (x : A0Var M → ℝ) (q : Si M) : flp x (Sum.inl q) = x (Sum.inl q) := one_mul _
theorem flp_inr (x : A0Var M → ℝ) (b : Bo M) : flp x (Sum.inr b) = -x (Sum.inr b) := by show -1 * _ = _; ring
theorem flp_abs (x : A0Var M → ℝ) (u : A0Var M) : |flp x u| = |x u| := by
  rcases u with q | b
  · rw [flp_inl]
  · rw [flp_inr, abs_neg]

/-- derivatives at `0` of an even function. -/
theorem deriv_flp {f : (A0Var M → ℝ) → ℝ} (hf : ∀ᶠ x in nhds 0, f (flp x) = f x) (i : ℕ) (a : Fin i → A0Var M → ℝ) :
    iteratedFDeriv ℝ i f 0 (fun j => flp (a j)) = iteratedFDeriv ℝ i f 0 a := by
  have h1 : (f ∘ flpE M) =ᶠ[nhds 0] f := hf
  have h2 : iteratedFDeriv ℝ i (f ∘ flpE M) 0 = iteratedFDeriv ℝ i f 0 := (h1.iteratedFDeriv ℝ i).eq_of_nhds
  have h3 := (flpE M).iteratedFDerivWithin_comp_right f (s := Set.univ) uniqueDiffOn_univ (x := 0) (Set.mem_univ _) i
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero, h2] at h3
  conv_rhs => rw [h3]
  rfl

theorem flp_sgl (u : A0Var M) : flp (sgl u) = sgn u • sgl u := by
  funext v
  show sgn v * sgl u v = sgn u * sgl u v
  rw [sgl_app]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

end flip

section field

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- **the critical configuration of the labels with the other sign is the conjugate one.** -/
theorem Fv_flp (B : ShQ.Ba p k gM 0) {e V : ℝ} (he : 0 ≤ e) (hV : 0 ≤ V) (hτ : p.x₀ * 5 ^ (N - 0) + e * V ≤ k.c₂) {v : A0Var M → ℂ} (hv : ∀ u, ‖v u‖ ≤ V) :
    Fv p e (fun u => (sgn u : ℂ) * v u) = (Fv p e v).conj := by
  obtain ⟨a1, ⟨a2, a2', a4⟩, a3⟩ := Fv_pt B he hV hτ hv
  unfold Par.CritF at a1
  rw [a2, a2', a4] at a1
  have hc := ShQ.cm_c0 k hτ
  have hc0 := k.c₀_pos
  have h1 := OnS.crit_conj B.hi a1
  have h2 := OnS.fbd_conj (MiP.FBd.mono' a3 (show _ ≤ k.c₀ by linarith))
  have e1 : lz M N e (fun u => (sgn u : ℂ) * v u) = lz M N e v := funext fun s => by
    show ((e * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * v (Sum.inl s)) = _ * v (Sum.inl s)
    rw [Complex.ofReal_one, one_mul]
  have e2 : (0 : Bf M 0) + la M N e (fun u => (sgn u : ℂ) * v u) = -((0 : Bf M 0) + la M N e v) := funext fun b => by
    show (0 : ℂ) + ((e * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * v (Sum.inr b)) = -((0 : ℂ) + _ * v (Sum.inr b))
    push_cast; ring
  unfold Fv ShQ.sv at *
  rw [e1, e2, B.hc₀] at *
  exact TaP.solv_eq B.F1 B.div B.hi p.K B.hx B.hx' h1 h2

theorem Fv_flpR (B : ShQ.Ba p k gM 0) {e V : ℝ} (he : 0 ≤ e) (hV : 0 ≤ V) (hτ : p.x₀ * 5 ^ (N - 0) + e * V ≤ k.c₂) {v : A0Var M → ℝ} (hv : ∀ u, |v u| ≤ V) :
    Fv p e (fun u => ((flp v u : ℝ) : ℂ)) = (Fv p e fun u => (v u : ℂ)).conj := by
  rw [← Fv_flp B he hV hτ (v := fun u => (v u : ℂ)) fun u => by rw [Complex.norm_real]; exact hv u]
  congr 1
  funext u
  show ((sgn u * v u : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul]

/-- the energy is even in the bond labels. -/
theorem enR_flp (B : ShQ.Ba p k gM 0) {e V : ℝ} (he : 0 ≤ e) (hV : 0 ≤ V) (hτ : p.x₀ * 5 ^ (N - 0) + e * V ≤ k.c₂) {v : A0Var M → ℝ} (hv : ∀ u, |v u| ≤ V) (q : Cube M) :
    enR p e q (flp v) = enR p e q v := by
  unfold enR
  rw [Fv_flpR B he hV hτ hv]
  exact congrArg (fun z : ℂ => z.re / p.e₀ ^ 2) (ElP.mE_conj (h := 0) p.x₀ (Fv p e fun u => (v u : ℂ)) q)

theorem ball_nhds (hR : 0 < R) : ∀ᶠ x : A0Var M → ℝ in nhds 0, ∀ u, |x u| ≤ R := by
  filter_upwards [Metric.ball_mem_nhds (0 : A0Var M → ℝ) hR] with x hx u
  exact (norm_le_pi_norm x u).trans (mem_ball_zero_iff.1 hx).le

/-- the entries of the second order part are even. -/
theorem dv2_flp (H : Hy p k gM cD Ce C₄ R) (q : Cube M) (u v : A0Var M) : sgn u * sgn v * dv2 (enR p (p.eh 0) q) u v = dv2 (enR p (p.eh 0) q) u v := by
  have h1 := deriv_flp (f := enR p (p.eh 0) q) ((ball_nhds H.R0).mono fun x hx => enR_flp H.B H.ee.le H.R0.le H.t1 hx q) 2 ![sgl u, sgl v]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, flp_sgl, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
  rw [dv2_sgl, mul_comm (sgn u), mul_assoc]
  exact h1

end field

section unit

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- the energies `en0` and `Eu` are even in the bond labels. -/
theorem en0_flp (H : Hy P.p k gM cD Ce C₄ R) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ R) (q : Cube M) : P.en0 (flp x) q = P.en0 x q := by
  have h := en0_eq (P := P) H.ee q
  rw [show P.en0 (flp x) q = enR P.p (P.p.eh 0) q (flp x) from congrFun h _, show P.en0 x q = enR P.p (P.p.eh 0) q x from congrFun h _]
  exact enR_flp H.B H.ee.le H.R0.le H.t1 hx q
theorem Eu_flp (H : Hy P.p k gM cD Ce C₄ R) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ R) : Eu P (flp x) = Eu P x := sum_congr rfl fun q _ => en0_flp H hx q

theorem HsF_flp (H : Hy P.p k gM cD Ce C₄ R) (u v : A0Var M) : sgn u * sgn v * P.HsF u v = P.HsF u v := by
  rw [HsF_eq H.ee, mul_sum]
  exact sum_congr rfl fun q _ => dv2_flp H q u v

theorem HsF_mul_flp (H : Hy P.p k gM cD Ce C₄ R) (x : A0Var M → ℝ) : P.HsF *ᵥ flp x = flp (P.HsF *ᵥ x) := by
  funext u
  show ∑ v, P.HsF u v * (sgn v * x v) = sgn u * ∑ v, P.HsF u v * x v
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h := HsF_flp H u v
  have h2 := sgn_sq u
  linear_combination (-(sgn v * x v)) * h - (P.HsF u v * sgn v * x v) * (sgn v * sgn u) * 0 + (P.HsF u v * sgn u * x v) * sgn_sq v

/-- the form is injective, so its inverse is one. -/
theorem HsF_inj (H : Hy P.p k gM cD Ce C₄ R) {x : A0Var M → ℝ} (hx : P.HsF *ᵥ x = 0) : x = 0 := by
  have h1 := HsF_low H x
  rw [hx, dotProduct_zero] at h1
  have h2 : 0 < lamLo * P.p.xh 0 ^ 2 / 150 := by have := H.hx; unfold Par.xh; positivity
  have h3 : x ⬝ᵥ x ≤ 0 := by nlinarith
  have h4 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun u _ => mul_self_nonneg _
  exact dotProduct_self_eq_zero.1 (le_antisymm h3 h4)

theorem HsF_unit (H : Hy P.p k gM cD Ce C₄ R) : IsUnit P.HsF := by
  refine Matrix.mulVec_injective_iff_isUnit.1 fun x y hxy => ?_
  have h : P.HsF *ᵥ (x - y) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 hxy
  exact sub_eq_zero.1 (HsF_inj H h)

theorem HsF_vz (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) : P.HsF *ᵥ vz P z = cz z := by
  unfold vz
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (HsF_unit H)), one_mulVec]

theorem cz_inl (z q : Si M) : cz z (Sum.inl q) = 0 := by
  have h : ∀ b : Bo M, (Pi.single (Sum.inl q) 1 : A0Var M → ℝ) (Sum.inr b) = 0 := fun b => Pi.single_eq_of_ne (by simp) _
  unfold cz FlP.sum4
  rw [h, h, h, h]; ring

theorem cz_flp (z : Si M) : flp (cz z) = -cz z := by
  funext u
  rcases u with q | b
  · rw [flp_inl, Pi.neg_apply, cz_inl, neg_zero]
  · rw [flp_inr, Pi.neg_apply]

/-- **`v_z` is odd.** -/
theorem vz_flp (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) : flp (vz P z) = -vz P z := by
  have h : P.HsF *ᵥ (flp (vz P z) + vz P z) = 0 := by rw [mulVec_add, HsF_mul_flp H, HsF_vz H, cz_flp, neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left (HsF_inj H h)

theorem vz_inl (H : Hy P.p k gM cD Ce C₄ R) (z q : Si M) : vz P z (Sum.inl q) = 0 := by
  have h := congrFun (vz_flp H z) (Sum.inl q)
  rw [flp_inl, Pi.neg_apply] at h
  linarith

end unit

end L7V

end

end PaperLean

end PartV

section PartA

/-! # Part A: pure analysis: Taylor with a bound, the lemma MIN, first order comparison -/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical Nat

namespace PaperLean

noncomputable section

namespace L7P

section tay

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Taylor's formula with a bound of the remainder. -/
theorem tayN {f : E → F} {p : E} {n : ℕ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f p) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ y : E, ‖y‖ < δ →
    ‖f (p + y) - ∑ k ∈ range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f p (fun _ => y)‖ ≤ C * ‖y‖ ^ (n + 1) := by
  have h1 : ∀ᶠ z in nhds p, ContDiffAt ℝ (n + 1 : ℕ) f z := hf.eventually (by simp)
  have h2 : ContinuousAt (iteratedFDeriv ℝ (n + 1) f) p := (hf.iteratedFDeriv_right (i := n + 1) (m := 0) (by simp)).continuousAt
  have h3 : ∀ᶠ z in nhds p, ‖iteratedFDeriv ℝ (n + 1) f z‖ < ‖iteratedFDeriv ℝ (n + 1) f p‖ + 1 := h2.norm.eventually_lt continuousAt_const (by linarith)
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h3)
  refine ⟨((n ! : ℕ) : ℝ)⁻¹ * (‖iteratedFDeriv ℝ (n + 1) f p‖ + 1), δ, by positivity, hδ, fun y hy => ?_⟩
  have h5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • y ∈ Metric.ball p δ := fun t ht => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy
  have h6 := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := p) (y := y) (n := n) fun t ht => by
    have := (h4 _ (h5 t ht)).1
    exact_mod_cast this
  rw [h6, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h7 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := (‖iteratedFDeriv ℝ (n + 1) f p‖ + 1) * ‖y‖ ^ (n + 1))
    (f := fun t : ℝ => (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (p + t • y) fun _ => y) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have a1 : ‖(1 - t) ^ n‖ ≤ 1 := by
        rw [norm_pow, Real.norm_of_nonneg (by linarith [ht.2])]
        exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
      have a2 := (iteratedFDeriv ℝ (n + 1) f (p + t • y)).le_opNorm fun _ => y
      rw [prod_const, card_univ, Fintype.card_fin] at a2
      rw [norm_smul]
      calc _ ≤ 1 * (‖iteratedFDeriv ℝ (n + 1) f (p + t • y)‖ * ‖y‖ ^ (n + 1)) := mul_le_mul a1 a2 (norm_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (h4 _ (h5 t ht')).2.le (by positivity)
  simpa using h7

/-- a function is its first order part up to a quadratic error. -/
theorem lin1 {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ y : E, ‖y‖ < δ → ‖f (p + y) - f p - fderiv ℝ f p y‖ ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨C, δ, h1, h2, h3⟩ := tayN (n := 1) (f := f) (p := p) (by exact_mod_cast hf)
  refine ⟨C, δ, h1, h2, fun y hy => ?_⟩
  have := h3 y hy
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.factorial, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.reduceAdd, Nat.succ_eq_add_one, mul_one] at this
  rwa [← sub_sub] at this

/-- **first order comparison**: if `b` is `c` times `a` up to `ε`, so are the values. -/
theorem dbl {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) (c : ℝ) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ y z : E, ‖y‖ < δ → ‖z‖ < δ →
    ‖(f (p + z) - f p) - c • (f (p + y) - f p)‖ ≤ C * (‖z - c • y‖ + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  obtain ⟨C, δ, h1, h2, h3⟩ := lin1 hf
  refine ⟨‖fderiv ℝ f p‖ + (1 + |c|) * C, δ, by positivity, h2, fun y z hy hz => ?_⟩
  have e : (f (p + z) - f p) - c • (f (p + y) - f p) = fderiv ℝ f p (z - c • y) + ((f (p + z) - f p - fderiv ℝ f p z) - c • (f (p + y) - f p - fderiv ℝ f p y)) := by
    rw [map_sub, map_smul]; simp only [smul_sub]; abel
  rw [e]
  have b1 := (fderiv ℝ f p).le_opNorm (z - c • y)
  have b2 := h3 z hz
  have b3 := h3 y hy
  have b4 : ‖c • (f (p + y) - f p - fderiv ℝ f p y)‖ ≤ |c| * (C * ‖y‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left b3 (abs_nonneg _)
  have b5 := norm_add_le (fderiv ℝ f p (z - c • y)) ((f (p + z) - f p - fderiv ℝ f p z) - c • (f (p + y) - f p - fderiv ℝ f p y))
  have b6 := norm_sub_le (f (p + z) - f p - fderiv ℝ f p z) (c • (f (p + y) - f p - fderiv ℝ f p y))
  have n1 := norm_nonneg (z - c • y)
  have n2 : 0 ≤ ‖y‖ ^ 2 := by positivity
  have n3 : 0 ≤ ‖z‖ ^ 2 := by positivity
  have n4 := norm_nonneg (fderiv ℝ f p)
  have n5 := abs_nonneg c
  have n6 : 0 ≤ |c| * C := by positivity
  nlinarith [mul_nonneg n4 n2, mul_nonneg n4 n3, mul_nonneg h1 n1, mul_nonneg n6 n1, mul_nonneg n6 n3, mul_nonneg h1 n2]

/-- Lipschitz near a point. -/
theorem lip {f : E → F} {p : E} (hf : ContDiffAt ℝ 1 f p) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ y z : E, ‖y‖ < δ → ‖z‖ < δ → ‖f (p + z) - f (p + y)‖ ≤ C * ‖z - y‖ := by
  obtain ⟨K, t, ht, hK⟩ := hf.exists_lipschitzOnWith
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨K, δ, K.2, hδ, fun y z hy hz => ?_⟩
  have := hK.dist_le_mul (p + z) (h (by simpa [mem_ball_iff_norm] using hz)) (p + y) (h (by simpa [mem_ball_iff_norm] using hy))
  rw [dist_eq_norm, dist_eq_norm] at this
  simpa using this

/-- the second derivative at a local minimum. -/
theorem min_two {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 3 f p) (hm : IsLocalMin f p) (h : E) : 0 ≤ iteratedFDeriv ℝ 2 f p fun _ => h := by
  obtain ⟨C, δ, h1, h2, h3⟩ := tayN (n := 2) (f := f) (p := p) (by exact_mod_cast hf)
  by_contra hn
  rw [not_le] at hn
  set d := -(iteratedFDeriv ℝ 2 f p fun _ => h) with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have g1 : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), f p ≤ f (p + s • h) := by
    have hc : ContinuousAt (fun s : ℝ => p + s • h) 0 := by fun_prop
    have : Filter.Tendsto (fun s : ℝ => p + s • h) (nhds 0) (nhds p) := by simpa using hc.tendsto
    exact (this.eventually hm).filter_mono nhdsWithin_le_nhds
  have g2 : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖s • h‖ < δ := by
    have hc : ContinuousAt (fun s : ℝ => ‖s • h‖) 0 := by fun_prop
    have : Filter.Tendsto (fun s : ℝ => ‖s • h‖) (nhds 0) (nhds 0) := by simpa using hc.tendsto
    exact (this.eventually (gt_mem_nhds h2)).filter_mono nhdsWithin_le_nhds
  have g3 : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s * (C * ‖h‖ ^ 3) < d / 2 := by
    have hc : ContinuousAt (fun s : ℝ => s * (C * ‖h‖ ^ 3)) 0 := by fun_prop
    have : Filter.Tendsto (fun s : ℝ => s * (C * ‖h‖ ^ 3)) (nhds 0) (nhds 0) := by simpa using hc.tendsto
    exact (this.eventually (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := (((g1.and g2).and g3).and self_mem_nhdsWithin).exists
  have hs : 0 < s := a4
  have h4 := h3 (s • h) a2
  have h5 : fderiv ℝ f p = 0 := hm.fderiv_eq_zero
  have h6 : (iteratedFDeriv ℝ 2 f p fun _ => s • h) = s ^ 2 * -d := by
    have := (iteratedFDeriv ℝ 2 f p).map_smul_univ (fun _ => s) (fun _ => h)
    rw [this, prod_const, card_univ, Fintype.card_fin, smul_eq_mul, hd, neg_neg]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.factorial, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.reduceAdd, Nat.succ_eq_add_one, mul_one, h5, h6,
    ContinuousLinearMap.zero_apply, add_zero, Nat.reduceMul, Nat.cast_ofNat, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, abs_of_pos hs] at h4
  have h7 := (abs_le.1 h4).2
  have h8 : s ^ 2 * (d / 2) ≤ s ^ 2 * (s * (C * ‖h‖ ^ 3)) := by nlinarith
  have h9 := le_of_mul_le_mul_left h8 (by positivity)
  linarith

/-- **MIN**: near a local minimum a point `a` that is stationary in the direction of `b - a` has at most the value of `b`, up to `C τ ‖b - a‖²`. -/
theorem minL {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 3 f p) (hm : IsLocalMin f p) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (a b : E) (τ : ℝ), ‖a - p‖ ≤ τ → ‖b - p‖ ≤ τ → τ < δ →
    fderiv ℝ f a (b - a) = 0 → f a - C * τ * ‖b - a‖ ^ 2 ≤ f b := by
  have h1 : ∀ᶠ z in nhds p, ContDiffAt ℝ 3 f z := hf.eventually (by simp)
  have h2 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 f) p := hf.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)
  obtain ⟨L, δ₁, hL, hδ₁, h3⟩ := lip h2
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨L, min δ₁ δ₂, hL, lt_min hδ₁ hδ₂, fun a b τ ha hb hτ hs => ?_⟩
  set h := b - a with hh
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans ha
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(a + t • h) - p‖ ≤ τ := fun t ht => by
    have e : (a + t • h) - p = (1 - t) • (a - p) + t • (b - p) := by rw [hh]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (by linarith [ht.2])]
    have := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by linarith [ht.2])
    have := mul_le_mul_of_nonneg_left hb ht.1
    linarith
  have h5 := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := a) (y := h) (n := 1) fun t ht => by
    have h6 : a + t • h ∈ Metric.ball p δ₂ := by
      rw [mem_ball_iff_norm]; exact (hz t ht).trans_lt (hτ.trans_le (min_le_right _ _))
    exact (h4 _ h6).of_le (by norm_num)
  have e1 : a + h = b := by rw [hh]; abel
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.factorial, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.reduceAdd, Nat.succ_eq_add_one, mul_one, hs, add_zero, pow_one, e1] at h5
  have h7 : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(L * τ * ‖h‖ ^ 2) ≤ (1 - t) • iteratedFDeriv ℝ 2 f (a + t • h) (fun _ => h) := fun t ht => by
    have g1 := hz t ht
    have g2 := h3 0 ((a + t • h) - p) (by simpa using hδ₁) (g1.trans_lt (hτ.trans_le (min_le_left _ _)))
    rw [add_zero, sub_zero, add_sub_cancel] at g2
    have g3 := (iteratedFDeriv ℝ 2 f (a + t • h) - iteratedFDeriv ℝ 2 f p).le_opNorm fun _ => h
    rw [prod_const, card_univ, Fintype.card_fin, ContinuousMultilinearMap.sub_apply, Real.norm_eq_abs] at g3
    have g4 : ‖iteratedFDeriv ℝ 2 f (a + t • h) - iteratedFDeriv ℝ 2 f p‖ * ‖h‖ ^ 2 ≤ L * τ * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (g2.trans (mul_le_mul_of_nonneg_left g1 hL)) (by positivity)
    have g5 := (abs_le.1 (g3.trans g4)).1
    have g6 := min_two hf hm h
    have g7 : -(L * τ * ‖h‖ ^ 2) ≤ iteratedFDeriv ℝ 2 f (a + t • h) fun _ => h := by linarith
    have g8 : 0 ≤ L * τ * ‖h‖ ^ 2 := by positivity
    rw [smul_eq_mul]
    nlinarith [ht.1, ht.2]
  have h8 : -(L * τ * ‖h‖ ^ 2) ≤ ∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 f (a + t • h) (fun _ => h) := by
    have hci : IntervalIntegrable (fun t : ℝ => (1 - t) • iteratedFDeriv ℝ 2 f (a + t • h) (fun _ => h)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h6 : a + t • h ∈ Metric.ball p δ₂ := by
        rw [mem_ball_iff_norm]; exact (hz t ht).trans_lt (hτ.trans_le (min_le_right _ _))
      have h9 : ContinuousAt (iteratedFDeriv ℝ 2 f) (a + t • h) := ((h4 _ h6).iteratedFDeriv_right (i := 2) (m := 0) (by norm_num)).continuousAt
      have h10 : ContinuousAt (fun t : ℝ => iteratedFDeriv ℝ 2 f (a + t • h)) t := h9.comp (f := fun t : ℝ => a + t • h) (by fun_prop)
      exact ((by fun_prop : ContinuousAt (fun t : ℝ => 1 - t) t).smul (h10.eval_const (fun _ => h))).continuousWithinAt
    have := intervalIntegral.integral_mono_on zero_le_one (f := fun _ : ℝ => -(L * τ * ‖h‖ ^ 2)) (by simp) hci h7
    simpa using this
  rw [h5]
  linarith

end tay

end L7P

end

end PaperLean

end PartA

section PartE

/-! # Part E: the comparison of the coefficients of order 4 -/

set_option autoImplicit false

open Finset Filter Topology
open scoped BigOperators Classical Nat

namespace PaperLean

noncomputable section

namespace L7P

section symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem two_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) (a b : E) : iteratedFDeriv ℝ 2 f p ![a, b] = iteratedFDeriv ℝ 2 f p ![b, a] := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq a b

theorem three_symm_left {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 3 f p) (a b c : E) : iteratedFDeriv ℝ 3 f p ![a, b, c] = iteratedFDeriv ℝ 3 f p ![b, a, c] := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) p := hf.fderiv_right (m := 2) (by norm_num)
  have h2 := two_symm h1 a b
  have k : ∀ a b : E, iteratedFDeriv ℝ 3 f p ![a, b, c] = iteratedFDeriv ℝ 2 (fderiv ℝ f) p ![a, b] c := fun a b => by
    rw [iteratedFDeriv_succ_apply_right]
    congr 2
    funext i; fin_cases i <;> rfl
  rw [k, k, h2]

theorem three_symm_right {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 3 f p) (a b c : E) : iteratedFDeriv ℝ 3 f p ![a, b, c] = iteratedFDeriv ℝ 3 f p ![a, c, b] := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) p := hf.differentiableAt_iteratedFDeriv (by norm_num)
  have h1 : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 2 f z := (hf.of_le (by norm_num)).eventually (by simp)
  have k : ∀ b c : E, iteratedFDeriv ℝ 3 f p ![a, b, c] = fderiv ℝ (fun z => iteratedFDeriv ℝ 2 f z ![b, c]) p a := fun b c =>
    hd.iteratedFDeriv_succ_apply_left' (m := ![a, b, c])
  rw [k, k]
  have h2 : (fun z => iteratedFDeriv ℝ 2 f z ![b, c]) =ᶠ[𝓝 p] fun z => iteratedFDeriv ℝ 2 f z ![c, b] := h1.mono fun z hz => two_symm hz b c
  rw [h2.fderiv_eq]

theorem ml2 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (a b c : E) (s : ℝ) : T ![a + b, c] = T ![a, c] + T ![b, c] ∧ T ![s • a, c] = s * T ![a, c] :=
  ⟨T.cons_add ![c] a b, T.cons_smul ![c] s a⟩
theorem ml3 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) (a b c d : E) (s : ℝ) : T ![a + b, c, d] = T ![a, c, d] + T ![b, c, d] ∧ T ![s • a, c, d] = s * T ![a, c, d] :=
  ⟨T.cons_add ![c, d] a b, T.cons_smul ![c, d] s a⟩

theorem c2 (a : E) : (fun _ : Fin 2 => a) = ![a, a] := by funext i; fin_cases i <;> rfl
theorem c3 (a : E) : (fun _ : Fin 3 => a) = ![a, a, a] := by funext i; fin_cases i <;> rfl
theorem c4 (a : E) : (fun _ : Fin 4 => a) = ![a, a, a, a] := by funext i; fin_cases i <;> rfl

theorem n2 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (a b : E) : |T ![a, b]| ≤ ‖T‖ * (‖a‖ * ‖b‖) := by
  have h := T.le_opNorm ![a, b]
  rwa [Fin.prod_univ_two, Real.norm_eq_abs] at h
theorem n3 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) (a b c : E) : |T ![a, b, c]| ≤ ‖T‖ * (‖a‖ * ‖b‖ * ‖c‖) := by
  have h := T.le_opNorm ![a, b, c]
  rwa [Fin.prod_univ_three, Real.norm_eq_abs] at h

/-- the values of the second derivative at a sum. -/
theorem exp2 {f : E → ℝ} (hf : ContDiffAt ℝ 3 f 0) (a h : E) (s : ℝ) : iteratedFDeriv ℝ 2 f 0 ![s • a + h, s • a + h] =
    s ^ 2 * iteratedFDeriv ℝ 2 f 0 ![a, a] + 2 * s * iteratedFDeriv ℝ 2 f 0 ![a, h] + iteratedFDeriv ℝ 2 f 0 ![h, h] := by
  set T := iteratedFDeriv ℝ 2 f 0 with hT
  have sy : ∀ a b, T ![a, b] = T ![b, a] := fun a b => two_symm (hf.of_le (by norm_num)) a b
  rw [(ml2 T (s • a) h _ 0).1, sy (s • a), sy h, (ml2 T (s • a) h _ 0).1, (ml2 T (s • a) h _ 0).1, sy (s • a) (s • a), (ml2 T a 0 _ s).2, sy a (s • a), (ml2 T a 0 _ s).2, sy h (s • a), (ml2 T a 0 _ s).2]
  ring

theorem exp3 {f : E → ℝ} (hf : ContDiffAt ℝ 3 f 0) (a h : E) (s : ℝ) : iteratedFDeriv ℝ 3 f 0 ![s • a + h, s • a + h, s • a + h] =
    s ^ 3 * iteratedFDeriv ℝ 3 f 0 ![a, a, a] + 3 * s ^ 2 * iteratedFDeriv ℝ 3 f 0 ![a, a, h] + 3 * s * iteratedFDeriv ℝ 3 f 0 ![a, h, h] + iteratedFDeriv ℝ 3 f 0 ![h, h, h] := by
  set T := iteratedFDeriv ℝ 3 f 0 with hT
  have l : ∀ a b c, T ![a, b, c] = T ![b, a, c] := three_symm_left hf
  have r : ∀ a b c, T ![a, b, c] = T ![a, c, b] := three_symm_right hf
  have A1 : ∀ b c, T ![s • a + h, b, c] = s * T ![a, b, c] + T ![h, b, c] := fun b c => by rw [(ml3 T (s • a) h _ _ 0).1, (ml3 T a 0 _ _ s).2]
  have A2 : ∀ b c, T ![b, s • a + h, c] = s * T ![b, a, c] + T ![b, h, c] := fun b c => by rw [l, A1, l a, l h]
  have A3 : ∀ b c, T ![b, c, s • a + h] = s * T ![b, c, a] + T ![b, c, h] := fun b c => by rw [r, A2, r b a, r b h]
  rw [A1, A2, A2, A3, A3, A3, A3]
  rw [r a h a, l h a a, r a h a, l h a h, r h h a, l h a h]
  ring

end symm

section four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem four_near (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (a h : E) (s B : ℝ) (h1 : ‖s • a + h‖ ≤ B) (h2 : ‖s • a‖ ≤ B) :
    |T ![s • a + h, s • a + h, s • a + h, s • a + h] - s ^ 4 * T ![a, a, a, a]| ≤ ‖T‖ * 4 * B ^ 3 * ‖h‖ := by
  have e1 : T (fun _ => s • a) = s ^ 4 * T ![a, a, a, a] := by
    have := T.map_smul_univ (fun _ => s) (fun _ => a)
    rw [this, prod_const, card_univ, Fintype.card_fin, smul_eq_mul, ← c4 a]
  rw [← e1, ← c4]
  have k := T.norm_image_sub_le (fun _ => s • a + h) (fun _ => s • a)
  rw [Fintype.card_fin, Real.norm_eq_abs] at k
  have n1 : ‖fun _ : Fin 4 => s • a + h‖ ≤ B := (pi_norm_const_le _).trans h1
  have n2 : ‖fun _ : Fin 4 => s • a‖ ≤ B := (pi_norm_const_le _).trans h2
  have n3 : ‖(fun _ : Fin 4 => s • a + h) - fun _ => s • a‖ ≤ ‖h‖ := by
    have : ((fun _ : Fin 4 => s • a + h) - fun _ => s • a) = fun _ => h := by funext i; simp
    rw [this]; exact pi_norm_const_le _
  refine k.trans ?_
  have hB : 0 ≤ B := (norm_nonneg _).trans h1
  have n4 : max ‖fun _ : Fin 4 => s • a + h‖ ‖fun _ : Fin 4 => s • a‖ ^ (4 - 1) ≤ B ^ 3 := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le n1 n2) 3
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_left n4 (by positivity)) n3 (norm_nonneg _) (by positivity)

/-- the expansion of order 4 with its symmetric coefficients. -/
structure Exp4 (f : E → ℝ) (T2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (T3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) (T4 : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (K δ : ℝ) : Prop where
  K0 : 0 ≤ K
  tay : ∀ x : E, ‖x‖ < δ → |f x - (1 / 2 * T2 ![x, x] + 1 / 6 * T3 ![x, x, x] + 1 / 24 * T4 ![x, x, x, x])| ≤ K * ‖x‖ ^ 5
  sy : ∀ a b, T2 ![a, b] = T2 ![b, a]
  l3 : ∀ a b c, T3 ![a, b, c] = T3 ![b, a, c]
  r3 : ∀ a b c, T3 ![a, b, c] = T3 ![a, c, b]
  e2 : ∀ (a h : E) (s : ℝ), T2 ![s • a + h, s • a + h] = s ^ 2 * T2 ![a, a] + 2 * s * T2 ![a, h] + T2 ![h, h]
  e3 : ∀ (a h : E) (s : ℝ), T3 ![s • a + h, s • a + h, s • a + h] = s ^ 3 * T3 ![a, a, a] + 3 * s ^ 2 * T3 ![a, a, h] + 3 * s * T3 ![a, h, h] + T3 ![h, h, h]

theorem exp4_of {f : E → ℝ} (hf : ContDiffAt ℝ 5 f 0) (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0) : ∃ K δ : ℝ, 0 < δ ∧ Exp4 f (iteratedFDeriv ℝ 2 f 0) (iteratedFDeriv ℝ 3 f 0) (iteratedFDeriv ℝ 4 f 0) K δ := by
  have hf3 : ContDiffAt ℝ 3 f 0 := hf.of_le (by norm_num)
  obtain ⟨K, δ, hK, hδ, hT⟩ := tayN (n := 4) (f := f) (p := 0) (by exact_mod_cast hf)
  refine ⟨K, δ, hδ, hK, fun x hx => ?_, fun a b => two_symm (hf3.of_le (by norm_num)) a b, three_symm_left hf3, three_symm_right hf3, fun a h s => exp2 hf3 a h s, fun a h s => exp3 hf3 a h s⟩
  have h2 := hT x hx
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, h0, h1, ContinuousLinearMap.zero_apply, smul_zero, Real.norm_eq_abs, smul_eq_mul] at h2
  rw [c2 x, c3 x, c4 x] at h2
  refine le_trans (le_of_eq (congrArg abs ?_)) h2
  simp only [Nat.factorial]
  push_cast
  ring

variable {f : E → ℝ} {T2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ} {T3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ} {T4 : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ} {K δ : ℝ}

theorem up4 (X : Exp4 f T2 T3 T4 K δ) (v y : E) (hv3 : T3 ![v, v, v] = 0) (hvy : T2 ![v, y] = 0) {Q : ℝ} (hQy : 1 / 2 * T2 ![y, y] + 1 / 2 * T3 ![v, v, y] + 1 / 24 * T4 ![v, v, v, v] = Q) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → t * (‖v‖ + ‖y‖) < δ → f (t • v + t ^ 2 • y) ≤ t ^ 2 / 2 * T2 ![v, v] + t ^ 4 * Q + U * t ^ 5 := by
  have a0 := norm_nonneg v
  have c0 := norm_nonneg y
  have K0 := X.K0
  refine ⟨‖T3‖ * (‖v‖ * ‖y‖ * ‖y‖) + ‖T3‖ * (‖y‖ * ‖y‖ * ‖y‖) + ‖T4‖ * 4 * (‖v‖ + ‖y‖) ^ 3 * ‖y‖ + K * (‖v‖ + ‖y‖) ^ 5, by positivity, fun t ht ht1 hs => ?_⟩
  have n0 : ‖t ^ 2 • y‖ = t ^ 2 * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have n1 : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  have n5 : t ^ 2 * ‖y‖ ≤ t * ‖y‖ := mul_le_mul_of_nonneg_right (by nlinarith) c0
  have n6 : ‖t • v + t ^ 2 • y‖ ≤ t * (‖v‖ + ‖y‖) := (norm_add_le _ _).trans (by rw [n0, n1]; linarith)
  have n7 : ‖t • v‖ ≤ t * (‖v‖ + ‖y‖) := by rw [n1]; exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  have k1 := (abs_le.1 (X.tay _ (n6.trans_lt hs))).2
  have k2 : K * ‖t • v + t ^ 2 • y‖ ^ 5 ≤ K * (‖v‖ + ‖y‖) ^ 5 * t ^ 5 := by
    calc _ ≤ K * (t * (‖v‖ + ‖y‖)) ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n6 5) K0
      _ = _ := by ring
  have k3 := (abs_le.1 (four_near T4 v (t ^ 2 • y) t (t * (‖v‖ + ‖y‖)) n6 n7)).2
  rw [n0] at k3
  have e2 := X.e2 v (t ^ 2 • y) t
  have e3 := X.e3 v (t ^ 2 • y) t
  have B1 : ∀ x z, T3 ![x, z, t ^ 2 • y] = t ^ 2 * T3 ![x, z, y] := fun x z => by rw [X.r3, X.l3, (ml3 T3 y 0 _ _ (t ^ 2)).2, X.l3, X.r3]
  have B2 : ∀ x z, T3 ![x, t ^ 2 • y, z] = t ^ 2 * T3 ![x, y, z] := fun x z => by rw [X.l3, (ml3 T3 y 0 _ _ (t ^ 2)).2, X.l3]
  have B3 : ∀ x z, T3 ![t ^ 2 • y, x, z] = t ^ 2 * T3 ![y, x, z] := fun x z => (ml3 T3 y 0 _ _ (t ^ 2)).2
  have B4 : ∀ x, T2 ![x, t ^ 2 • y] = t ^ 2 * T2 ![x, y] := fun x => by rw [X.sy, (ml2 T2 y 0 _ (t ^ 2)).2, X.sy]
  have B5 : ∀ x, T2 ![t ^ 2 • y, x] = t ^ 2 * T2 ![y, x] := fun x => (ml2 T2 y 0 _ (t ^ 2)).2
  rw [B4, B4, B5, hvy] at e2
  rw [hv3, B1, B1, B2, B1, B2, B3] at e3
  have q1 := (abs_le.1 (n3 T3 v y y)).2
  have q2 := (abs_le.1 (n3 T3 y y y)).2
  rw [e2, e3] at k1
  have t5 : 0 < t ^ 5 := by positivity
  have t6 : t ^ 6 ≤ t ^ 5 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have w1 : t ^ 5 * T3 ![v, y, y] ≤ t ^ 5 * (‖T3‖ * (‖v‖ * ‖y‖ * ‖y‖)) := mul_le_mul_of_nonneg_left q1 t5.le
  have w2 : t ^ 6 * T3 ![y, y, y] ≤ t ^ 5 * (‖T3‖ * (‖y‖ * ‖y‖ * ‖y‖)) := (mul_le_mul_of_nonneg_left q2 (by positivity)).trans (mul_le_mul_of_nonneg_right t6 (by positivity))
  have w3 : ‖T4‖ * 4 * (t * (‖v‖ + ‖y‖)) ^ 3 * (t ^ 2 * ‖y‖) = t ^ 5 * (‖T4‖ * 4 * (‖v‖ + ‖y‖) ^ 3 * ‖y‖) := by ring
  rw [w3] at k3
  have p1 : 0 ≤ t ^ 5 * (‖T3‖ * (‖v‖ * ‖y‖ * ‖y‖)) := by positivity
  have p2 : 0 ≤ t ^ 5 * (‖T3‖ * (‖y‖ * ‖y‖ * ‖y‖)) := by positivity
  have p3 : 0 ≤ t ^ 5 * (‖T4‖ * 4 * (‖v‖ + ‖y‖) ^ 3 * ‖y‖) := by positivity
  rw [← hQy]
  linarith

theorem lo4 (X : Exp4 f T2 T3 T4 K δ) (v : E) (hv3 : T3 ![v, v, v] = 0) {Q : ℝ} (hmin : ∀ w, Q ≤ 1 / 2 * T2 ![w, w] + 1 / 2 * T3 ![v, v, w] + 1 / 24 * T4 ![v, v, v, v]) {D : ℝ} (hD0 : 0 ≤ D) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (t : ℝ) (w : E), 0 < t → t ≤ 1 → t * (2 * ‖v‖ + D) < δ → ‖w‖ ≤ D * t → T2 ![v, w] = 0 →
      2 * t ^ 2 * T2 ![v, v] + 16 * t ^ 4 * Q - W * (t * ‖w‖ ^ 2 + t ^ 3 * ‖w‖ + t ^ 5) ≤ f ((2 * t) • v + w) := by
  have a0 := norm_nonneg v
  have K0 := X.K0
  refine ⟨‖T3‖ * ‖v‖ + ‖T3‖ * D + ‖T4‖ * 4 * (2 * ‖v‖ + D) ^ 3 + K * (2 * ‖v‖ + D) ^ 5, by positivity, fun t w ht ht1 hs hw hvw => ?_⟩
  have w0 := norm_nonneg w
  have n1 : ‖(2 * t) • v‖ = 2 * t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have n6 : ‖(2 * t) • v + w‖ ≤ t * (2 * ‖v‖ + D) := (norm_add_le _ _).trans (by rw [n1]; linarith)
  have n7 : ‖(2 * t) • v‖ ≤ t * (2 * ‖v‖ + D) := by rw [n1]; nlinarith [mul_nonneg ht.le hD0]
  have k1 := (abs_le.1 (X.tay _ (n6.trans_lt hs))).1
  have k2 : K * ‖(2 * t) • v + w‖ ^ 5 ≤ K * (2 * ‖v‖ + D) ^ 5 * t ^ 5 := by
    calc _ ≤ K * (t * (2 * ‖v‖ + D)) ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n6 5) K0
      _ = _ := by ring
  have k3 := (abs_le.1 (four_near T4 v w (2 * t) (t * (2 * ‖v‖ + D)) n6 n7)).1
  have e2 := X.e2 v w (2 * t)
  have e3 := X.e3 v w (2 * t)
  rw [hvw] at e2
  rw [hv3] at e3
  have q1 := (abs_le.1 (n3 T3 v w w)).1
  have q2 := (abs_le.1 (n3 T3 w w w)).1
  rw [e2, e3] at k1
  -- the minimum
  have m := hmin ((4 * t ^ 2)⁻¹ • w)
  have B1 : ∀ s : ℝ, T2 ![s • w, s • w] = s ^ 2 * T2 ![w, w] := fun s => by rw [(ml2 T2 w 0 _ _).2, X.sy w, (ml2 T2 w 0 _ _).2]; ring
  have B2 : ∀ s : ℝ, T3 ![v, v, s • w] = s * T3 ![v, v, w] := fun s => by rw [X.r3, X.l3, (ml3 T3 w 0 _ _ _).2, X.l3, X.r3]
  rw [B1, B2] at m
  have m2 : 16 * t ^ 4 * Q ≤ 1 / 2 * T2 ![w, w] + 2 * t ^ 2 * T3 ![v, v, w] + 2 / 3 * t ^ 4 * T4 ![v, v, v, v] := by
    have := mul_le_mul_of_nonneg_left m (show 0 ≤ 16 * t ^ 4 by positivity)
    refine this.trans (le_of_eq ?_)
    have ht0 := ht.ne'
    field_simp
    ring
  have t5 : 0 < t ^ 5 := by positivity
  have w1 : ‖T3‖ * (‖v‖ * ‖w‖ * ‖w‖) = ‖T3‖ * ‖v‖ * ‖w‖ ^ 2 := by ring
  have w2 : ‖T3‖ * (‖w‖ * ‖w‖ * ‖w‖) ≤ ‖T3‖ * D * (t * ‖w‖ ^ 2) := by
    calc _ = ‖T3‖ * ‖w‖ ^ 2 * ‖w‖ := by ring
      _ ≤ ‖T3‖ * ‖w‖ ^ 2 * (D * t) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have w3 : ‖T4‖ * 4 * (t * (2 * ‖v‖ + D)) ^ 3 * ‖w‖ = ‖T4‖ * 4 * (2 * ‖v‖ + D) ^ 3 * (t ^ 3 * ‖w‖) := by ring
  rw [w3] at k3
  rw [w1] at q1
  have X1 : t * (-(‖T3‖ * ‖v‖ * ‖w‖ ^ 2)) ≤ t * T3 ![v, w, w] := mul_le_mul_of_nonneg_left q1 ht.le
  have y1 : 0 ≤ t * ‖w‖ ^ 2 := by positivity
  have y2 : 0 ≤ t ^ 3 * ‖w‖ := by positivity
  have z1 : 0 ≤ ‖T3‖ * ‖v‖ := by positivity
  have z2 : 0 ≤ ‖T3‖ * D := by positivity
  have z3 : 0 ≤ ‖T4‖ * 4 * (2 * ‖v‖ + D) ^ 3 := by positivity
  have z4 : 0 ≤ K * (2 * ‖v‖ + D) ^ 5 := by positivity
  generalize ‖T3‖ * ‖v‖ = Z1 at *
  generalize ‖T3‖ * D = Z2 at *
  generalize ‖T4‖ * 4 * (2 * ‖v‖ + D) ^ 3 = Z3 at *
  generalize K * (2 * ‖v‖ + D) ^ 5 = Z4 at *
  have r1 := mul_nonneg z1 y1
  have r2 := mul_nonneg z1 y2
  have r3 := mul_nonneg z1 t5.le
  have r4 := mul_nonneg z2 y1
  have r5 := mul_nonneg z2 y2
  have r6 := mul_nonneg z2 t5.le
  have r7 := mul_nonneg z3 y1
  have r8 := mul_nonneg z3 y2
  have r9 := mul_nonneg z3 t5.le
  have r10 := mul_nonneg z4 y1
  have r11 := mul_nonneg z4 y2
  have r12 := mul_nonneg z4 t5.le
  linarith

/-- the arithmetic of the end. -/
theorem fin4 {t Q g b C A U W r nw F1 F2 : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hW0 : 0 ≤ W) (w0 : 0 ≤ nw) (r0 : 0 ≤ r)
    (hw : nw ≤ C * (t ^ 2 + r)) (k1 : F1 ≤ t ^ 2 / 2 * A + t ^ 4 * Q + U * t ^ 5) (k2 : 2 * t ^ 2 * A + 16 * t ^ 4 * Q - W * (t * nw ^ 2 + t ^ 3 * nw + t ^ 5) ≤ F2)
    (hh : F2 ≤ 4 * F1 - g * t ^ 4 - b * r ^ 2 + C * t * (t ^ 2 + r) ^ 2) (s3 : t * (W * ((2 * C ^ 2 + 2 * C + 1) * 2) + 2 * C) < b) :
    12 * Q + g ≤ (4 * U + 2 * (W * ((2 * C ^ 2 + 2 * C + 1) * 2) + 2 * C)) * t := by
  have m1 : nw ^ 2 ≤ 2 * C ^ 2 * (t ^ 4 + r ^ 2) := by
    calc nw ^ 2 ≤ (C * (t ^ 2 + r)) ^ 2 := pow_le_pow_left₀ w0 hw 2
      _ = C ^ 2 * (t ^ 2 + r) ^ 2 := by ring
      _ ≤ C ^ 2 * (2 * (t ^ 4 + r ^ 2)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t ^ 2 - r)]) (sq_nonneg C)
      _ = _ := by ring
  have m2 : t ^ 3 * nw ≤ C * (2 * t ^ 5 + t * r ^ 2) := by
    calc t ^ 3 * nw ≤ t ^ 3 * (C * (t ^ 2 + r)) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = C * (t ^ 5 + t * (t ^ 2 * r)) := by ring
      _ ≤ C * (2 * t ^ 5 + t * r ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        have : t ^ 2 * r ≤ t ^ 4 + r ^ 2 := by nlinarith [sq_nonneg (t ^ 2 - r), sq_nonneg (t ^ 2 + r)]
        have := mul_le_mul_of_nonneg_left this ht.le
        linarith
  have m3 : t * nw ^ 2 ≤ 2 * C ^ 2 * (t ^ 5 + t * r ^ 2) := by
    calc t * nw ^ 2 ≤ t * (2 * C ^ 2 * (t ^ 4 + r ^ 2)) := mul_le_mul_of_nonneg_left m1 ht.le
      _ = _ := by ring
  have m4 : C * t * (t ^ 2 + r) ^ 2 ≤ 2 * C * (t ^ 5 + t * r ^ 2) := by
    have : (t ^ 2 + r) ^ 2 ≤ 2 * (t ^ 4 + r ^ 2) := by nlinarith [sq_nonneg (t ^ 2 - r)]
    calc _ ≤ C * t * (2 * (t ^ 4 + r ^ 2)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have p5 : 0 ≤ t ^ 5 := by positivity
  have pr : 0 ≤ t * r ^ 2 := by positivity
  have a1 : t * nw ^ 2 + t ^ 3 * nw + t ^ 5 ≤ (2 * C ^ 2 + 2 * C + 1) * 2 * (t ^ 5 + t * r ^ 2) := by
    have h1 := mul_nonneg hC p5
    have h2 := mul_nonneg hC pr
    have h3 := mul_nonneg (sq_nonneg C) p5
    have h4 := mul_nonneg (sq_nonneg C) pr
    linarith
  have a2 := mul_le_mul_of_nonneg_left a1 hW0
  set Z := W * ((2 * C ^ 2 + 2 * C + 1) * 2) + 2 * C with hZ
  have m5 : W * (t * nw ^ 2 + t ^ 3 * nw + t ^ 5) + C * t * (t ^ 2 + r) ^ 2 ≤ Z * (t ^ 5 + t * r ^ 2) := by rw [hZ]; linarith
  have m6 : Z * (t * r ^ 2) ≤ b * r ^ 2 := by
    have := mul_le_mul_of_nonneg_right s3.le (sq_nonneg r)
    linarith
  have hZ0 : 0 ≤ Z * t ^ 5 := by positivity
  have t4 : 0 < t ^ 4 := by positivity
  have fin : t ^ 4 * (12 * Q + g) ≤ t ^ 4 * ((4 * U + 2 * Z) * t) := by linarith
  exact le_of_mul_le_mul_left fin t4

theorem small_ev (A : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t : ℝ in 𝓝[>] 0, t * A < δ := by
  have : Tendsto (fun t : ℝ => t * A) (𝓝[>] 0) (𝓝 (0 * A)) := ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul] at this
  exact this.eventually (gt_mem_nhds hδ)

/-- **the comparison.** `v`: the direction; `y`: the minimiser of the coefficient of order 4; if the value at `2 t v + w` is at most 4 times the value at `t v + t² y`, minus `g t⁴`, the coefficient is at most `-g/12`. -/
theorem endL (hδ : 0 < δ) (X : Exp4 f T2 T3 T4 K δ) (v y : E) (hv3 : T3 ![v, v, v] = 0) (hvy : T2 ![v, y] = 0) {Q : ℝ}
    (hQy : 1 / 2 * T2 ![y, y] + 1 / 2 * T3 ![v, v, y] + 1 / 24 * T4 ![v, v, v, v] = Q)
    (hmin : ∀ w, Q ≤ 1 / 2 * T2 ![w, w] + 1 / 2 * T3 ![v, v, w] + 1 / 24 * T4 ![v, v, v, v])
    {g b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (H : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (w : E) (r : ℝ), 0 ≤ r ∧ r ≤ C * t ∧ ‖w‖ ≤ C * (t ^ 2 + r) ∧ T2 ![v, w] = 0 ∧
      f ((2 * t) • v + w) ≤ 4 * f (t • v + t ^ 2 • y) - g * t ^ 4 - b * r ^ 2 + C * t * (t ^ 2 + r) ^ 2) : 12 * Q ≤ -g := by
  obtain ⟨U, _, up⟩ := up4 X v y hv3 hvy hQy
  have hD0 : 0 ≤ C * (1 + C) := by positivity
  obtain ⟨W, hW0, lo⟩ := lo4 X v hv3 hmin hD0
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, 12 * Q + g ≤ (4 * U + 2 * (W * ((2 * C ^ 2 + 2 * C + 1) * 2) + 2 * C)) * t := by
    have s4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [H, small_ev (‖v‖ + ‖y‖) hδ, small_ev (2 * ‖v‖ + C * (1 + C)) hδ, small_ev (W * ((2 * C ^ 2 + 2 * C + 1) * 2) + 2 * C) hb, s4, self_mem_nhdsWithin] with t ⟨w, r, r0, r1, hw, hvw, hh⟩ s1 s2 s3 s4 ht
    have ht : 0 < t := ht
    have hwD : ‖w‖ ≤ C * (1 + C) * t := by
      refine hw.trans ?_
      have h1 : t ^ 2 ≤ t := by nlinarith
      have h2 : C * (t ^ 2 + r) ≤ C * (t + C * t) := mul_le_mul_of_nonneg_left (by linarith) hC
      linarith
    exact fin4 ht hC hW0 (norm_nonneg w) r0 hw (up t ht s4.le s1) (lo t w ht s4.le s2 hwD hvw) hh s3
  have lim : Tendsto (fun t : ℝ => (4 * U + 2 * (W * ((2 * C ^ 2 + 2 * C + 1) * 2) + 2 * C)) * t) (𝓝[>] 0) (𝓝 ((4 * U + 2 * (W * ((2 * C ^ 2 + 2 * C + 1) * 2) + 2 * C)) * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at lim
  have := ge_of_tendsto lim key
  linarith

end four

end L7P

end

end PaperLean

end PartE

section PartB

/-! # Part B: the functional of a real configuration; it is smooth, stationary at a critical configuration; the critical configuration as a smooth function of its data -/

set_option autoImplicit false

open Finset Filter Topology
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open MiP (cj)

variable {M N : ℕ} [NeZero M]

/-! ## real configurations -/

/-- real configurations: the scalar field and the angles; real data of the unit lattice. -/
abbrev Vr (M N : ℕ) := Sc M N × (Bo (side M N) → ℝ)
abbrev Dr (M : ℕ) := Sc M 0 × (Bo (side M 0) → ℝ)

/-- the angles as a complex field. -/
def cb {n : ℕ} (a : Bo n → ℝ) : Bo n → ℂ := fun b => (a b : ℂ)
def toR (v : Vr M N) : FF M N := ⟨v.1, cj v.1, cb v.2⟩
def toV (F : FF M N) : Vr M N := (F.ψ, fun b => (F.α b).re)

theorem toR_real (v : Vr M N) : (toR v).Real := ⟨fun _ => rfl, fun _ => Complex.ofReal_im _⟩
theorem toR_toV {F : FF M N} (hF : F.Real) : toR (toV F) = F := by
  refine FF.ext rfl (funext fun x => (hF.1 x).symm) (funext fun b => ?_)
  show (((F.α b).re : ℝ) : ℂ) = F.α b
  exact Complex.ext rfl (by rw [Complex.ofReal_im, hF.2 b])
theorem cb_cj {n : ℕ} (a : Bo n → ℝ) : cj (cb a) = cb a := funext fun _ => Complex.conj_ofReal _

/-- the energy of a real configuration without the kernel. -/
def Er [LamR] (x₀ : ℝ) (v : Vr M N) : ℝ :=
  1 / 2 * ∑ b, ‖dif (cb v.2) v.1 b‖ ^ 2 + lamR * ∑ x, (‖v.1 x‖ ^ 2 - x₀ ^ 2) ^ 2 + 1 / 2 * ∑ q, (cur (cb v.2) q).re ^ 2

theorem cur_re {n : ℕ} (a : Bo n → ℝ) (r : Pl n) : cur (cb a) r = (((cur (cb a) r).re : ℝ) : ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]; unfold cur cb; simp

theorem sum_enD [LamR] (x₀ : ℝ) (v : Vr M N) : ∑ x, enD x₀ (toR v) x = ((Er x₀ v : ℝ) : ℂ) := by
  have e1 : ∀ x, enD x₀ (toR v) x = ((1 / 2 * ∑ μ : Fin 3, ‖dif (cb v.2) v.1 (x, μ)‖ ^ 2 + lamR * (‖v.1 x‖ ^ 2 - x₀ ^ 2) ^ 2 + 1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (side M N) => r.1 = x), (cur (cb v.2) r).re ^ 2 : ℝ) : ℂ) := fun x => by
    unfold enD
    have g1 : ∀ μ : Fin 3, dif (toR v).α (toR v).ψ (x, μ) * dif (-(toR v).α) (toR v).ψ' (x, μ) = ((‖dif (cb v.2) v.1 (x, μ)‖ ^ 2 : ℝ) : ℂ) := fun μ => by
      have : dif (-(toR v).α) (toR v).ψ' (x, μ) = (starRingEnd ℂ) (dif (toR v).α (toR v).ψ (x, μ)) := by
        rw [ElP.dif_cj]
        show dif (-(cb v.2)) (cj v.1) (x, μ) = dif (-cj (cb v.2)) (cj v.1) (x, μ)
        rw [cb_cj]
      rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
    have g2 : (toR v).ψ' x * (toR v).ψ x = ((‖v.1 x‖ ^ 2 : ℝ) : ℂ) := by
      show (starRingEnd ℂ) (v.1 x) * v.1 x = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have g3 : ∀ r : Pl (side M N), cur (toR v).α r ^ 2 = (((cur (cb v.2) r).re ^ 2 : ℝ) : ℂ) := fun r => by
      show cur (cb v.2) r ^ 2 = _
      rw [Complex.ofReal_pow, ← cur_re]
    rw [sum_congr rfl fun μ _ => g1 μ, g2, sum_congr rfl fun r _ => g3 r]
    push_cast; ring
  rw [sum_congr rfl fun x _ => e1 x, ← Complex.ofReal_sum]
  congr 1
  unfold Er
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, Fintype.sum_prod_type]
  congr 2
  exact sum_fiberwise univ (fun r : Pl (side M N) => r.1) fun r => (cur (cb v.2) r).re ^ 2

/-- the weight of the kernel. -/
def Kw (N : ℕ) : ℝ := pin (N - 0) / 2 * 5 ^ (N - 0)

/-- the mean of the unit cubes. -/
def mr (v : Vr M N) : Sc M 0 := mea N 0 (cb v.2) v.1

/-- **the functional.** -/
def SR [LamR] (x₀ : ℝ) (w : Vr M N × Sc M 0) : ℝ := (VaP.Eh 0 x₀ (toR w.1) w.2 (cj w.2)).re

theorem SR_eq [LamR] (x₀ : ℝ) (v : Vr M N) (ζ : Sc M 0) : SR x₀ (v, ζ) = Er x₀ v + Kw N * ∑ y, ‖ζ y - mr v y‖ ^ 2 := by
  unfold SR VaP.Eh
  have h1 : ∀ q, (ζ q - mea N 0 (toR v).α (toR v).ψ q) * (cj ζ q - mea N 0 (-(toR v).α) (toR v).ψ' q) = ((‖ζ q - mr v q‖ ^ 2 : ℝ) : ℂ) := fun q => by
    have : mea N 0 (-(toR v).α) (toR v).ψ' q = (starRingEnd ℂ) (mr v q) := by
      unfold mr
      rw [MiP.mea_cj, cb_cj]; rfl
    rw [this, MiP.cj_apply, ← map_sub]
    show (ζ q - mr v q) * _ = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  show (∑ x, enD x₀ (toR v) x + _ * ∑ q, (ζ q - mea N 0 (toR v).α (toR v).ψ q) * (cj ζ q - mea N 0 (-(toR v).α) (toR v).ψ' q)).re = _
  rw [sum_enD, sum_congr rfl fun q _ => h1 q, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  rfl

theorem Er_nn [LamR] (x₀ : ℝ) (v : Vr M N) : 0 ≤ Er x₀ v := by unfold Er; positivity
theorem Kw_nn (N : ℕ) : 0 ≤ Kw N := mul_nonneg (ElP.pin_half _).1 (by positivity)
theorem Kw_pos {N : ℕ} (hN : 0 < N) : 0 < Kw N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := (VaP.pin_ge n).1
  unfold Kw
  rw [Nat.sub_zero]
  positivity
theorem SR_nn [LamR] (x₀ : ℝ) (w : Vr M N × Sc M 0) : 0 ≤ SR x₀ w := by
  rw [← Prod.mk.eta (p := w), SR_eq]
  exact add_nonneg (Er_nn _ _) (mul_nonneg (Kw_nn N) (sum_nonneg fun _ _ => by positivity))

/-! ## the vacuum -/

def v0 (M N : ℕ) (x₀ : ℝ) : Vr M N := (fun _ => (x₀ : ℂ), 0)
def z0 (M : ℕ) (x₀ : ℝ) : Sc M 0 := fun _ => (x₀ : ℂ)

theorem cb_zero {n : ℕ} : cb (0 : Bo n → ℝ) = 0 := funext fun _ => Complex.ofReal_zero

theorem mr_v0 (x₀ : ℝ) : mr (v0 M N x₀) = z0 M x₀ := funext fun y => by
  have h := EnG.mea_phase (M := M) (N := N) (Nat.zero_le N) 0 (z0 M x₀) y
  unfold mr v0
  rw [cb_zero]
  refine Eq.trans ?_ h
  congr 1
  funext x
  have : th N 0 (0 : Bf M N) x = 0 := by rw [← AlP.thL_apply (Nat.zero_le N), map_zero]
  rw [this, mul_zero, Complex.exp_zero, one_mul]
  rfl

theorem Er_v0 [LamR] (x₀ : ℝ) : Er x₀ (v0 M N x₀) = 0 := by
  unfold Er v0
  rw [cb_zero]
  simp [dif, cur]

theorem SR_v0 [LamR] (x₀ : ℝ) : SR (M := M) (N := N) x₀ (v0 M N x₀, z0 M x₀) = 0 := by
  rw [SR_eq, Er_v0, mr_v0]; simp

/-! ## smoothness -/

theorem cj_smooth {X : Type} [Fintype X] {n : WithTop ℕ∞} : ContDiff ℝ n fun f : X → ℂ => cj f :=
  contDiff_pi.2 fun x => Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ x)
theorem cb_smooth {k : ℕ} [NeZero k] {n : WithTop ℕ∞} : ContDiff ℝ n fun f : Bo k → ℝ => cb f :=
  contDiff_pi.2 fun x => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ x)

theorem SR_smooth [LamR] (x₀ : ℝ) (m : ℕ) : ContDiff ℝ m (SR (M := M) (N := N) x₀) := by
  let E := MiP.Vc M N × Sc M 0 × Sc M 0
  let f : E → ℂ := fun e => VaP.Eh 0 x₀ ⟨e.1.1, e.1.2.1, e.1.2.2⟩ e.2.1 e.2.2
  have hα : Differentiable ℂ fun e : E => e.1.2.2 := by fun_prop
  have hα' : Differentiable ℂ fun e : E => -e.1.2.2 := by fun_prop
  have hψ : Differentiable ℂ fun e : E => e.1.1 := by fun_prop
  have hψ' : Differentiable ℂ fun e : E => e.1.2.1 := by fun_prop
  have h1 : Differentiable ℂ f := by
    refine Differentiable.add (Differentiable.fun_sum fun x _ => ElP.enD_diff x₀ hα hψ hψ' x) (Differentiable.const_mul (Differentiable.fun_sum fun q _ => ?_) _)
    have d1 : Differentiable ℂ fun e : E => e.2.1 q := by fun_prop
    have d2 : Differentiable ℂ fun e : E => e.2.2 q := by fun_prop
    exact (d1.sub (MiP.mea_diff (h := 0) hα hψ q)).mul (d2.sub (MiP.mea_diff (h := 0) hα' hψ' q))
  have h2 : ContDiff ℂ m f := contDiffOn_univ.1 (LaP.hol_smooth isOpen_univ h1.differentiableOn m)
  have h3 : ContDiff ℝ m fun w : Vr M N × Sc M 0 => (((w.1.1, cj w.1.1, cb w.1.2), w.2, cj w.2) : E) :=
    ((contDiff_fst.fst).prodMk ((cj_smooth.comp contDiff_fst.fst).prodMk (cb_smooth.comp contDiff_fst.snd))).prodMk (contDiff_snd.prodMk (cj_smooth.comp contDiff_snd))
  exact Complex.reCLM.contDiff.comp ((h2.restrict_scalars ℝ).comp h3)

/-- the mean as a function of the pair. -/
def meP (M N : ℕ) [NeZero M] (y : Si (side M 0)) (e : Bf M N × Sc M N) : ℂ := mea N 0 e.1 e.2 y

theorem meP_smooth (y : Si (side M 0)) (m : ℕ) : ContDiff ℂ m (meP M N y) := by
  have h1 : Differentiable ℂ (meP M N y) := MiP.mea_diff (h := 0) (E := Bf M N × Sc M N) (α := Prod.fst) differentiable_fst (ψ := Prod.snd) differentiable_snd y
  exact contDiffOn_univ.1 (LaP.hol_smooth isOpen_univ h1.differentiableOn m)

def swR (v : Vr M N) : Bf M N × Sc M N := (cb v.2, v.1)
theorem swR_smooth (m : ℕ) : ContDiff ℝ m (swR (M := M) (N := N)) := (cb_smooth.comp contDiff_snd).prodMk contDiff_fst

theorem mr_apply (v : Vr M N) (y : Si (side M 0)) : mr v y = meP M N y (swR v) := rfl

theorem mr_smooth (m : ℕ) : ContDiff ℝ m (mr (M := M) (N := N)) := by
  refine contDiff_pi.2 fun y => ?_
  simp only [mr_apply]
  exact ((meP_smooth (M := M) (N := N) y m).restrict_scalars ℝ).comp (swR_smooth m)

/-! ## the variational equation -/

/-- the complex line through two configurations. -/
def lnC (v u : Vr M N) (r : ℂ) : FF M N :=
  ⟨fun x => v.1 x + r * (u.1 x - v.1 x), fun x => cj v.1 x + r * (cj u.1 x - cj v.1 x), fun b => cb v.2 b + r * (cb u.2 b - cb v.2 b)⟩

theorem lnC_zero (v u : Vr M N) : lnC v u 0 = toR v := by
  refine FF.ext (funext fun x => ?_) (funext fun x => ?_) (funext fun b => ?_)
  · show v.1 x + 0 * _ = v.1 x; ring
  · show cj v.1 x + 0 * _ = cj v.1 x; ring
  · show cb v.2 b + 0 * _ = cb v.2 b; ring

theorem hd_line (c d : ℂ) : HasDerivAt (fun r : ℂ => c + r * d) d 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const d).const_add c

theorem lnC_cv (v u : Vr M N) : VaP.Cv (lnC v u) (fun x => u.1 x - v.1 x) (fun x => cj u.1 x - cj v.1 x) (fun b => cb u.2 b - cb v.2 b) :=
  ⟨fun _ => hd_line _ _, fun _ => hd_line _ _, fun _ => hd_line _ _⟩

theorem lnC_real (v u : Vr M N) (s : ℝ) : toR (v + s • (u - v)) = lnC v u (s : ℂ) := by
  refine FF.ext (funext fun x => ?_) (funext fun x => ?_) (funext fun b => ?_)
  · show v.1 x + s • (u.1 x - v.1 x) = _
    rw [Complex.real_smul]; rfl
  · show (starRingEnd ℂ) (v.1 x + s • (u.1 x - v.1 x)) = cj v.1 x + (s : ℂ) * (cj u.1 x - cj v.1 x)
    rw [Complex.real_smul, map_add, map_mul, map_sub, Complex.conj_ofReal]; rfl
  · show ((v.2 b + s • (u.2 b - v.2 b) : ℝ) : ℂ) = (v.2 b : ℂ) + (s : ℂ) * ((u.2 b : ℂ) - (v.2 b : ℂ))
    rw [smul_eq_mul]; push_cast; ring

theorem Qb_diff {a b : Bf M N} (h : Qb N 0 a = Qb N 0 b) : Qb N 0 (fun e => a e - b e) = 0 := by
  have h1 := map_sub (AlP.QbL (M := M) (Nat.zero_le N)) a b
  rw [AlP.QbL_apply, AlP.QbL_apply, AlP.QbL_apply, h, sub_self] at h1
  exact h1

/-- the derivative of the energy along the line vanishes. -/
theorem lnC_stat [LamR] {δ Mc : ℝ} {K : GKer M N δ Mc} (hN : 0 < N) {x₀ : ℝ} {v : Vr M N} {ζ : Sc M 0} {a : Bf M 0} (hC : Crit K 0 x₀ (toR v) ζ (cj ζ) a) {u : Vr M N} (hu : Qb N 0 (cb u.2) = Qb N 0 (cb v.2)) :
    HasDerivAt (fun r : ℂ => VaP.Eh 0 x₀ (lnC v u r) ζ (cj ζ)) 0 0 := by
  have hE := (lnC_cv v u).Eh (Nat.zero_le N) x₀ ζ (cj ζ)
  rw [lnC_zero] at hE
  refine hE.congr_deriv ?_
  have h1 := minWeak δ Mc M N 0 (Nat.zero_le N) K x₀ (toR v) ζ (cj ζ) a hC _ (Qb_diff hu)
  have h2 : ∑ x, (u.1 x - v.1 x) * eqS 0 x₀ (-(toR v).α) (toR v).ψ' (toR v).ψ (cj ζ) x = 0 := sum_eq_zero fun x _ => by rw [(hC.sca hN x).2, mul_zero]
  have h3 : ∑ x, (cj u.1 x - cj v.1 x) * eqS 0 x₀ (toR v).α (toR v).ψ (toR v).ψ' ζ x = 0 := sum_eq_zero fun x _ => by rw [(hC.sca hN x).1, mul_zero]
  rw [h1, h2, h3]
  simp

theorem SR_line [LamR] (x₀ : ℝ) (v u : Vr M N) (ζ : Sc M 0) (s : ℝ) : SR x₀ ((v, ζ) + s • ((u, ζ) - (v, ζ))) = (VaP.Eh 0 x₀ (lnC v u (s : ℂ)) ζ (cj ζ)).re := by
  have g1 : ((v, ζ) + s • ((u, ζ) - (v, ζ)) : Vr M N × Sc M 0) = (v + s • (u - v), ζ) := by
    refine Prod.ext rfl ?_
    show ζ + s • (ζ - ζ) = ζ
    rw [sub_self, smul_zero, add_zero]
  rw [g1]
  unfold SR
  rw [← lnC_real]

theorem SR_stat [LamR] {δ Mc : ℝ} {K : GKer M N δ Mc} (hN : 0 < N) {x₀ : ℝ} {v : Vr M N} {ζ : Sc M 0} {a : Bf M 0} (hC : Crit K 0 x₀ (toR v) ζ (cj ζ) a) {u : Vr M N} (hu : Qb N 0 (cb u.2) = Qb N 0 (cb v.2)) :
    fderiv ℝ (SR (M := M) (N := N) x₀) (v, ζ) ((u, ζ) - (v, ζ)) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (VaP.Eh 0 x₀ (lnC v u (s : ℂ)) ζ (cj ζ)).re) ((0 : ℂ)).re 0 := HasDerivAt.real_of_complex (z := 0) (by simpa using lnC_stat hN hC hu)
  rw [show (fun s : ℝ => (VaP.Eh 0 x₀ (lnC v u (s : ℂ)) ζ (cj ζ)).re) = fun s : ℝ => SR x₀ ((v, ζ) + s • ((u, ζ) - (v, ζ))) from funext fun s => (SR_line x₀ v u ζ s).symm] at h1
  have h2 : HasFDerivAt (SR (M := M) (N := N) x₀) (fderiv ℝ (SR (M := M) (N := N) x₀) (v, ζ)) ((fun s : ℝ => (v, ζ) + s • ((u, ζ) - (v, ζ))) 0) := by
    show HasFDerivAt _ _ ((v, ζ) + (0 : ℝ) • ((u, ζ) - (v, ζ)))
    rw [zero_smul, add_zero]
    exact ((SR_smooth x₀ 1).differentiable (by norm_num) _).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => (v, ζ) + s • ((u, ζ) - (v, ζ))) ((u, ζ) - (v, ζ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((u, ζ) - (v, ζ))).const_add (v, ζ)
  have h4 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h3
  exact HasDerivAt.unique h4 h1

/-- **MIN for the functional.** -/
theorem minR [LamR] {δ Mc : ℝ} (K : GKer M N δ Mc) (hN : 0 < N) (x₀ : ℝ) : ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (v u : Vr M N) (ζ : Sc M 0) (a : Bf M 0) (τ : ℝ), ‖v - v0 M N x₀‖ ≤ τ → ‖u - v0 M N x₀‖ ≤ τ → ‖ζ - z0 M x₀‖ ≤ τ → τ < ρ →
    Crit K 0 x₀ (toR v) ζ (cj ζ) a → Qb N 0 (cb u.2) = Qb N 0 (cb v.2) → SR x₀ (v, ζ) - C * τ * ‖u - v‖ ^ 2 ≤ SR x₀ (u, ζ) := by
  have hm : IsLocalMin (SR (M := M) (N := N) x₀) (v0 M N x₀, z0 M x₀) := Filter.Eventually.of_forall fun w => by rw [SR_v0]; exact SR_nn _ _
  obtain ⟨C, ρ, h1, h2, h3⟩ := minL (SR_smooth (M := M) (N := N) x₀ 3).contDiffAt hm
  refine ⟨C, ρ, h1, h2, fun v u ζ a τ a1 a2 a3 a4 hC hu => ?_⟩
  have h4 := h3 (v, ζ) (u, ζ) τ (by rw [Prod.mk_sub_mk, Prod.norm_mk]; exact max_le a1 a3) (by rw [Prod.mk_sub_mk, Prod.norm_mk]; exact max_le a2 a3) a4 (SR_stat hN hC hu)
  rwa [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h4

end L7P

end

end PaperLean

end PartB

section PartS

/-! # Part S: the critical configuration as a smooth function of real data; the energy of labels as the functional; gauge -/

set_option autoImplicit false

open Finset Filter Topology
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open MiP (cj)
open FoP LhP NewLeanP5

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM : ℝ}

/-- the critical configuration of real data `(ζ, conj ζ, a)`. -/
def sol (p : Par M N) (d : Dr M) : FF M N := ShQ.sv p 0 d.1 (cj d.1) (cb d.2)
def d0 (M : ℕ) (x₀ : ℝ) : Dr M := (z0 M x₀, 0)

/-- small data: `r` is the distance from the vacuum data. -/
def Sma (p : Par M N) (k : MinC) (r : ℝ) : Prop := 0 < r ∧ p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r ≤ k.c₂

theorem p5N : (5 : ℝ) ^ (N - 0) * (1 / 5 : ℝ) ^ (N - 0) = 1 := by rw [← mul_pow]; norm_num

theorem tau_eq (p : Par M N) (r : ℝ) : (p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r) * (1 / 5 : ℝ) ^ (N - 0) = p.x₀ + r := by
  linear_combination (p.x₀ + r) * p5N (N := N)

theorem d_le (B : ShQ.Ba p k gM 0) {r : ℝ} {d : Dr M} (hd : ‖d - d0 M p.x₀‖ ≤ r) : (∀ x, ‖d.1 x‖ ≤ p.x₀ + r) ∧ ∀ b, |d.2 b| ≤ p.x₀ + r := by
  have h1 : ‖d.1 - z0 M p.x₀‖ ≤ r := (norm_fst_le (d - d0 M p.x₀)).trans hd
  have h2 : ‖d.2 - 0‖ ≤ r := (norm_snd_le (d - d0 M p.x₀)).trans hd
  rw [sub_zero] at h2
  have hx := B.hx
  refine ⟨fun x => ?_, fun b => ((norm_le_pi_norm d.2 b).trans h2).trans (by linarith)⟩
  have h3 := (norm_le_pi_norm (d.1 - z0 M p.x₀) x).trans h1
  have h4 : ‖z0 M p.x₀ x‖ = p.x₀ := by show ‖(p.x₀ : ℂ)‖ = _; rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have h5 := norm_add_le (d.1 x - z0 M p.x₀ x) (z0 M p.x₀ x)
  rw [sub_add_cancel, h4] at h5
  have h6 : ‖d.1 x - z0 M p.x₀ x‖ ≤ r := h3
  linarith

/-- the facts at one point. -/
theorem sol_pt (B : ShQ.Ba p k gM 0) {r : ℝ} (hr : Sma p k r) {d : Dr M} (hd : ‖d - d0 M p.x₀‖ ≤ r) :
    p.CritF 0 (sol p d) ∧ ((sol p d).dat 0 p.x₀ = d.1 ∧ (sol p d).dat' 0 p.x₀ = cj d.1 ∧ Qb N 0 (sol p d).α = cb d.2) ∧
      FBd N 0 (SysPt _) (fun _ => sol p d) (k.Cm * (p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r)) ∧ (sol p d).Real := by
  obtain ⟨h1, h2⟩ := d_le B hd
  have hx := B.hx
  have h0 : 0 ≤ p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r := by have := hr.1; positivity
  have b1 : ∀ x, ‖d.1 x‖ ≤ (p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r) * (1 / 5 : ℝ) ^ (N - 0) := fun x => by rw [tau_eq]; exact h1 x
  have b2 : ∀ x, ‖cj d.1 x‖ ≤ (p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r) * (1 / 5 : ℝ) ^ (N - 0) := fun x => by
    show ‖(starRingEnd ℂ) (d.1 x)‖ ≤ _
    rw [RCLike.norm_conj]; exact b1 x
  have b3 : ∀ b, ‖cb d.2 b‖ ≤ (p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r) * (1 / 5 : ℝ) ^ (N - 0) := fun b => by
    show ‖((d.2 b : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, tau_eq]; exact h2 b
  obtain ⟨a1, a2, a3⟩ := ShQ.famP B h0 hr.2 b1 b2 b3
  refine ⟨a1, a2, a3, ?_⟩
  -- reality
  have hS : SysH N 0 gM (SysPt (Si (side M N))) := MiP.sysPt_H (by have := B.hg; positivity)
  have hD : DBd N 0 (SysPt (Si (side M N))) (fun _ => d.1) (fun _ => cj d.1) (fun _ => cb d.2) (p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r) :=
    ⟨fun x => TaP.nb_pt _ (b1 _), fun x => TaP.nb_pt _ (b2 _), fun x μ => TaP.nb_pt _ (b3 _)⟩
  obtain ⟨F, f1, f2, f3⟩ := (B.F1 M N 0 B.div B.hi p.K p.x₀ B.hx B.hx').1 _ hS _ _ _ _ h0 hr.2 hD
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have hc := ShQ.cm_c0 k hr.2
  have hc0 := k.c₀_pos
  have e1 : sol p d = F ω₀ := by
    unfold sol ShQ.sv; rw [B.hc₀]
    exact TaP.solv_eq B.F1 B.div B.hi p.K B.hx B.hx' (f1 ω₀) (MiP.FBd.mono' (TaP.fbd_pt f2 ω₀) (by linarith))
  rw [e1]
  exact f3 ω₀ ⟨fun s => rfl, fun b => Complex.ofReal_im _⟩

/-- the solutions of complex data around the vacuum. -/
def slC (p : Par M N) (e : MiP.Dc M 0) : FF M N := ShQ.sv p 0 (z0 M p.x₀ + e.1) (z0 M p.x₀ + e.2.1) e.2.2

theorem slC_hol (B : ShQ.Ba p k gM 0) {r : ℝ} (hr : Sma p k r) :
    (∀ x, DifferentiableOn ℂ (fun e => (slC p e).ψ x) (Metric.ball 0 r) ∧ DifferentiableOn ℂ (fun e => (slC p e).ψ' x) (Metric.ball 0 r)) ∧ ∀ b, DifferentiableOn ℂ (fun e => (slC p e).α b) (Metric.ball 0 r) := by
  have hc := ShQ.cm_c0 k hr.2
  have hc0 := k.c₀_pos
  have hx := B.hx
  have h0 : 0 ≤ p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r := by have := hr.1; positivity
  set φ : MiP.Dc M 0 ≃L[ℂ] (Fin (Module.finrank ℂ (MiP.Dc M 0)) → ℂ) := (Module.finBasis ℂ (MiP.Dc M 0)).equivFunL with hφ
  let U : Set (Fin (Module.finrank ℂ (MiP.Dc M 0)) → ℂ) := φ.symm ⁻¹' Metric.ball 0 r
  have hU : IsOpen U := Metric.isOpen_ball.preimage φ.symm.continuous
  have hz : ‖(p.x₀ : ℂ)‖ = p.x₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have key : ∀ z ∈ U, p.CritF 0 (slC p (φ.symm z)) ∧ ((slC p (φ.symm z)).dat 0 p.x₀ = z0 M p.x₀ + (φ.symm z).1 ∧ (slC p (φ.symm z)).dat' 0 p.x₀ = z0 M p.x₀ + (φ.symm z).2.1 ∧ Qb N 0 (slC p (φ.symm z)).α = (φ.symm z).2.2) ∧
      FBd N 0 (SysPt _) (fun _ => slC p (φ.symm z)) (k.Cm * (p.x₀ * 5 ^ (N - 0) + 5 ^ (N - 0) * r)) := fun z hz' => by
    have h1 : ‖φ.symm z‖ ≤ r := (mem_ball_zero_iff.1 hz').le
    have h2 : ‖(φ.symm z).1‖ ≤ r := (norm_fst_le _).trans h1
    have h3 : ‖(φ.symm z).2‖ ≤ r := (norm_snd_le _).trans h1
    have h4 : ‖(φ.symm z).2.1‖ ≤ r := (norm_fst_le _).trans h3
    have h5 : ‖(φ.symm z).2.2‖ ≤ r := (norm_snd_le _).trans h3
    refine ShQ.famP B h0 hr.2 (fun x => ?_) (fun x => ?_) fun b => ?_
    · rw [tau_eq]; exact (norm_add_le _ _).trans (add_le_add (le_of_eq hz) ((norm_le_pi_norm _ x).trans h2))
    · rw [tau_eq]; exact (norm_add_le _ _).trans (add_le_add (le_of_eq hz) ((norm_le_pi_norm _ x).trans h4))
    · rw [tau_eq]; exact ((norm_le_pi_norm _ b).trans h5).trans (by linarith)
  have hd := B.hol M N 0 B.div B.hi p.K p.x₀ B.hx B.hx' _ U (fun z => slC p (φ.symm z)) (fun z => z0 M p.x₀ + (φ.symm z).1) (fun z => z0 M p.x₀ + (φ.symm z).2.1) (fun z => (φ.symm z).2.2) hU (fun z hz' => by
      obtain ⟨c1, ⟨c2, c3, c4⟩, c5⟩ := key z hz'
      refine ⟨?_, MiP.FBd.mono' c5 (by linarith)⟩
      have h := c1
      unfold Par.CritF at h
      rwa [c2, c3, c4] at h)
    (fun y => ⟨by have := φ.symm.differentiable; fun_prop, by have := φ.symm.differentiable; fun_prop⟩)
    (fun b => by have := φ.symm.differentiable; fun_prop)
  have back : ∀ f : FF M N → ℂ, DifferentiableOn ℂ (fun z => f (slC p (φ.symm z))) U → DifferentiableOn ℂ (fun e => f (slC p e)) (Metric.ball 0 r) := fun f hf => by
    refine (hf.comp (s := Metric.ball 0 r) φ.differentiable.differentiableOn fun e he => ?_).congr fun e _ => ?_
    · show φ.symm (φ e) ∈ Metric.ball 0 r
      rwa [φ.symm_apply_apply]
    · show f (slC p e) = f (slC p (φ.symm (φ e)))
      rw [φ.symm_apply_apply]
  exact ⟨fun x => ⟨back (fun F => F.ψ x) (hd.1 x).1, back (fun F => F.ψ' x) (hd.1 x).2⟩, fun b => back (fun F => F.α b) (hd.2 b)⟩

/-- real data as complex data. -/
def inD (x₀ : ℝ) (d : Dr M) : MiP.Dc M 0 := (d.1 - z0 M x₀, cj (d.1 - z0 M x₀), cb d.2)
theorem inD_smooth (x₀ : ℝ) (m : ℕ) : ContDiff ℝ m (inD (M := M) x₀) := by
  have h : ContDiff ℝ m fun d : Dr M => d.1 - z0 M x₀ := contDiff_fst.sub contDiff_const
  exact h.prodMk ((cj_smooth.comp h).prodMk (cb_smooth.comp contDiff_snd))
theorem inD_d0 (x₀ : ℝ) : inD x₀ (d0 M x₀) = 0 := by
  unfold inD d0
  rw [sub_self, cb_zero]
  refine Prod.ext rfl (Prod.ext (funext fun x => ?_) rfl)
  exact map_zero _
theorem sol_slC (p : Par M N) (d : Dr M) : sol p d = slC p (inD p.x₀ d) := by
  unfold sol slC inD
  have e1 : z0 M p.x₀ + (d.1 - z0 M p.x₀) = d.1 := by abel
  have e2 : z0 M p.x₀ + cj (d.1 - z0 M p.x₀) = cj d.1 := funext fun x => by
    show (p.x₀ : ℂ) + (starRingEnd ℂ) (d.1 x - (p.x₀ : ℂ)) = (starRingEnd ℂ) (d.1 x)
    rw [map_sub, Complex.conj_ofReal]; ring
  simp only [e1, e2]

/-- **the critical configuration is a smooth function of its real data.** -/
theorem sol_smooth (B : ShQ.Ba p k gM 0) {r : ℝ} (hr : Sma p k r) (m : ℕ) : ContDiffAt ℝ m (fun d : Dr M => toV (sol p d)) (d0 M p.x₀) := by
  obtain ⟨h1, h2⟩ := slC_hol B hr
  have hz : ∀ f : MiP.Dc M 0 → ℂ, DifferentiableOn ℂ f (Metric.ball 0 r) → ContDiffAt ℝ m (fun d : Dr M => f (inD p.x₀ d)) (d0 M p.x₀) := fun f hf => by
    have g1 := (LaP.hol_smooth Metric.isOpen_ball hf m).restrict_scalars ℝ
    have g2 : ContDiffAt ℝ m f (inD p.x₀ (d0 M p.x₀)) := by
      rw [inD_d0]; exact g1.contDiffAt (Metric.ball_mem_nhds _ hr.1)
    exact g2.comp (d0 M p.x₀) (inD_smooth p.x₀ m).contDiffAt
  have e : (fun d : Dr M => toV (sol p d)) = fun d => ((fun x => (slC p (inD p.x₀ d)).ψ x, fun b => ((slC p (inD p.x₀ d)).α b).re) : Vr M N) := funext fun d => by rw [sol_slC]; rfl
  rw [e]
  refine (contDiffAt_pi.2 fun x => hz _ (h1 x).1).prodMk (contDiffAt_pi.2 fun b => ?_)
  exact Complex.reCLM.contDiff.contDiffAt.comp (d0 M p.x₀) (hz _ (h2 b))

theorem sol_d0 (B : ShQ.Ba p k gM 0) : toV (sol p (d0 M p.x₀)) = v0 M N p.x₀ := by
  have h := Fv_zero B 0
  have e : sol p (d0 M p.x₀) = Fv p 0 0 := by
    unfold sol Fv d0 x0c z0
    rw [map_zero, map_zero, add_zero, add_zero, cb_zero]
    congr 1
    exact funext fun x => Complex.conj_ofReal _
  rw [e, h]
  exact Prod.ext rfl (funext fun b => Complex.zero_re)

/-- the energy of the critical configuration of real data is the functional. -/
theorem sol_en (B : ShQ.Ba p k gM 0) {r : ℝ} (hr : Sma p k r) {d : Dr M} (hd : ‖d - d0 M p.x₀‖ ≤ r) :
    (∑ q, mE 0 p.x₀ (sol p d) q).re = SR p.x₀ (toV (sol p d), d.1) ∧ Crit p.K 0 p.x₀ (toR (toV (sol p d))) d.1 (cj d.1) (cb d.2) := by
  obtain ⟨a1, ⟨a2, a3, a4⟩, -, a5⟩ := sol_pt B hr hd
  unfold Par.CritF at a1
  rw [a2, a3, a4] at a1
  rw [toR_toV a5]
  refine ⟨?_, a1⟩
  unfold SR
  rw [toR_toV a5, engTot p.δ p.Mc M N 0 (Nat.zero_le N) p.K p.x₀ _ _ _ _ a1]
  rfl

end L7P

end

end PaperLean

end PartS

section PartG

/-! # Part G: the labels of the unit lattice, the energy in the labels, the gauge -/

set_option autoImplicit false

open Finset Filter Topology
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open MiP (cj)
open FoP LhP NewLeanP5

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- the unit of the labels in the data. -/
def epl (p : Par M N) : ℝ := p.eh 0 * (1 / 5 : ℝ) ^ (N - 0)

/-- the data of the labels. -/
def lbD (ε x₀ : ℝ) (x : A0Var M → ℝ) : Dr M := (fun s => (x₀ : ℂ) + ((ε * x (Sum.inl s) : ℝ) : ℂ), fun b => ε * x (Sum.inr b))

theorem lbD_sub (ε x₀ : ℝ) (x : A0Var M → ℝ) : lbD ε x₀ x - d0 M x₀ = ((fun s => ((ε * x (Sum.inl s) : ℝ) : ℂ), fun b => ε * x (Sum.inr b)) : Dr M) := by
  refine Prod.ext (funext fun s => ?_) (funext fun b => ?_)
  · show (x₀ : ℂ) + ((ε * x (Sum.inl s) : ℝ) : ℂ) - (x₀ : ℂ) = _; ring
  · show ε * x (Sum.inr b) - 0 = _; ring

theorem lbD_le {ε : ℝ} (hε : 0 ≤ ε) (x₀ : ℝ) {x : A0Var M → ℝ} {V : ℝ} (hV : 0 ≤ V) (hx : ∀ u, |x u| ≤ V) : ‖lbD ε x₀ x - d0 M x₀‖ ≤ ε * V := by
  rw [lbD_sub, Prod.norm_mk]
  have h0 : 0 ≤ ε * V := mul_nonneg hε hV
  refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun s => ?_) ((pi_norm_le_iff_of_nonneg h0).2 fun b => ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (hx _) hε
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (hx _) hε

theorem Fv_sol (p : Par M N) (x : A0Var M → ℝ) : (Fv p (p.eh 0) fun u => (x u : ℂ)) = sol p (lbD (epl p) p.x₀ x) := by
  unfold Fv sol
  have e1 : x0c p + lz M N (p.eh 0) (fun u => (x u : ℂ)) = (lbD (epl p) p.x₀ x).1 := funext fun s => by
    show (p.x₀ : ℂ) + ((p.eh 0 * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * ((x (Sum.inl s) : ℝ) : ℂ) = (p.x₀ : ℂ) + ((p.eh 0 * (1 / 5 : ℝ) ^ (N - 0) * x (Sum.inl s) : ℝ) : ℂ)
    rw [← Complex.ofReal_mul]
  have e2 : cj (lbD (epl p) p.x₀ x).1 = (lbD (epl p) p.x₀ x).1 := funext fun s => by
    show (starRingEnd ℂ) ((p.x₀ : ℂ) + ((epl p * x (Sum.inl s) : ℝ) : ℂ)) = _
    rw [map_add, Complex.conj_ofReal, Complex.conj_ofReal]; rfl
  have e3 : (0 : Bf M 0) + la M N (p.eh 0) (fun u => (x u : ℂ)) = cb (lbD (epl p) p.x₀ x).2 := funext fun b => by
    show (0 : ℂ) + ((p.eh 0 * (1 / 5 : ℝ) ^ (N - 0) : ℝ) : ℂ) * ((x (Sum.inr b) : ℝ) : ℂ) = ((p.eh 0 * (1 / 5 : ℝ) ^ (N - 0) * x (Sum.inr b) : ℝ) : ℂ)
    rw [zero_add, ← Complex.ofReal_mul]
  rw [e1, e3, e2]

/-- the energy of all cubes in the labels. -/
def EuF (p : Par M N) (x : A0Var M → ℝ) : ℝ := ∑ q, enR p (p.eh 0) q x

theorem EuF_re (p : Par M N) (he : 0 < p.e₀) (x : A0Var M → ℝ) : p.e₀ ^ 2 * EuF p x = (∑ q : Si (side M 0), mE 0 p.x₀ (Fv p (p.eh 0) fun u => (x u : ℂ)) q).re := by
  unfold EuF enR
  rw [Complex.re_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have := he.ne'
  field_simp

section hy

variable (H : Hy p k gM cD Ce C₄ R)
include H

theorem epl_pos : 0 < epl p := by have := H.ee; unfold epl; positivity

theorem epl5 : 5 ^ (N - 0) * (epl p * R) = p.eh 0 * R := by
  unfold epl
  linear_combination (p.eh 0 * R) * p5N (N := N)

theorem sma : Sma p k (epl p * R) := ⟨mul_pos (epl_pos H) H.R0, by rw [epl5 H]; exact H.t1⟩

theorem fbdD {d : Dr M} (hd : ‖d - d0 M p.x₀‖ ≤ epl p * R) : FBd N 0 (SysPt _) (fun _ => sol p d) cD := by
  have h := (sol_pt H.B (sma H) hd).2.2.1
  rw [epl5 H] at h
  exact MiP.FBd.mono' h H.t2

/-- the energy of the labels is the functional at the critical configuration. -/
theorem EuF_SR {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ R) : p.e₀ ^ 2 * EuF p x = SR p.x₀ (toV (sol p (lbD (epl p) p.x₀ x)), (lbD (epl p) p.x₀ x).1) := by
  rw [EuF_re p H.he, Fv_sol]
  exact (sol_en H.B (sma H) (lbD_le (epl_pos H).le p.x₀ H.R0.le hx)).1

end hy

/-! ## the gauge -/

/-- the angle of a number near `x₀`. -/
theorem arg_le {x₀ : ℝ} (hx : 0 < x₀) {z : ℂ} (hz : ‖z - x₀‖ ≤ x₀ / 2) : |Complex.arg z| ≤ 4 / x₀ * ‖z - x₀‖ := by
  have h1 : x₀ / 2 ≤ z.re := by
    have h2 := (Complex.abs_re_le_norm (z - x₀)).trans hz
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    linarith [(abs_le.1 h2).1]
  have h3 : |z.im| ≤ ‖z - x₀‖ := by
    have h2 := Complex.abs_im_le_norm (z - x₀)
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  have h4 : x₀ / 2 ≤ ‖z‖ := h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have h5 : |Complex.arg z| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (by linarith)
  have h6 := Real.mul_abs_le_abs_sin h5
  rw [Complex.sin_arg, abs_div, abs_norm] at h6
  have h7 : |z.im| / ‖z‖ ≤ ‖z - x₀‖ / (x₀ / 2) := div_le_div₀ (norm_nonneg _) h3 (by positivity) h4
  have hpi := Real.pi_pos
  have h8 : |Complex.arg z| = Real.pi / 2 * (2 / Real.pi * |Complex.arg z|) := by field_simp
  rw [h8]
  calc Real.pi / 2 * (2 / Real.pi * |Complex.arg z|) ≤ Real.pi / 2 * (‖z - x₀‖ / (x₀ / 2)) := mul_le_mul_of_nonneg_left (h6.trans h7) (by positivity)
    _ = Real.pi / x₀ * ‖z - x₀‖ := by field_simp
    _ ≤ 4 / x₀ * ‖z - x₀‖ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right Real.pi_lt_four.le hx.le) (norm_nonneg _)

/-- the gauge function that makes the scalar data positive; the labels of real data. -/
def lamG (d : Dr M) (y : Si (side M 0)) : ℝ := -Complex.arg (d.1 y)
def labG (N : ℕ) (ε x₀ : ℝ) (d : Dr M) : A0Var M → ℝ
  | Sum.inl y => (‖d.1 y‖ - x₀) / ε
  | Sum.inr b => (d.2 b - (1 / 5 : ℝ) ^ (N - 0) * (lamG d (b.1 + ev M b.2) - lamG d b.1)) / ε

theorem labG_le {ε x₀ : ℝ} (hε : 0 < ε) (hx : 0 < x₀) {d : Dr M} (hd : ‖d - d0 M x₀‖ ≤ x₀ / 2) :
    (∀ y, |labG N ε x₀ d (Sum.inl y)| ≤ ‖d.1 - z0 M x₀‖ / ε) ∧ (∀ y, |lamG d y| ≤ 4 / x₀ * ‖d.1 - z0 M x₀‖) ∧ ∀ u, |labG N ε x₀ d u| ≤ (1 + 8 / x₀) / ε * ‖d - d0 M x₀‖ := by
  have h1 : ‖d.1 - z0 M x₀‖ ≤ ‖d - d0 M x₀‖ := norm_fst_le (d - d0 M x₀)
  have h2 : ‖d.2‖ ≤ ‖d - d0 M x₀‖ := by
    have := norm_snd_le (d - d0 M x₀)
    rwa [show (d - d0 M x₀).2 = d.2 from sub_zero _] at this
  have a1 : ∀ y, ‖d.1 y - x₀‖ ≤ ‖d.1 - z0 M x₀‖ := fun y => norm_le_pi_norm (d.1 - z0 M x₀) y
  have a2 : ∀ y, |labG N ε x₀ d (Sum.inl y)| ≤ ‖d.1 - z0 M x₀‖ / ε := fun y => by
    show |(‖d.1 y‖ - x₀) / ε| ≤ _
    rw [abs_div, abs_of_pos hε]
    refine div_le_div_of_nonneg_right ?_ hε.le
    have h3 := abs_norm_sub_norm_le (d.1 y) (x₀ : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le] at h3
    exact h3.trans (a1 y)
  have a3 : ∀ y, |lamG d y| ≤ 4 / x₀ * ‖d.1 - z0 M x₀‖ := fun y => by
    unfold lamG
    rw [abs_neg]
    exact (arg_le hx ((a1 y).trans (h1.trans hd))).trans (mul_le_mul_of_nonneg_left (a1 y) (by positivity))
  refine ⟨a2, a3, fun u => ?_⟩
  have h0 := norm_nonneg (d - d0 M x₀)
  rcases u with y | b
  · refine (a2 y).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hε.le
    have : 0 ≤ 8 / x₀ * ‖d - d0 M x₀‖ := by positivity
    linarith
  · show |(d.2 b - (1 / 5 : ℝ) ^ (N - 0) * (lamG d (b.1 + ev M b.2) - lamG d b.1)) / ε| ≤ _
    rw [abs_div, abs_of_pos hε, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hε.le
    have b1 : |d.2 b| ≤ ‖d - d0 M x₀‖ := (norm_le_pi_norm d.2 b).trans h2
    have b2 := (a3 (b.1 + ev M b.2)).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have b3 := (a3 b.1).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have b4 : (1 / 5 : ℝ) ^ (N - 0) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have b5 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (N - 0) := by positivity
    have b6 := abs_sub (lamG d (b.1 + ev M b.2)) (lamG d b.1)
    have b7 : |(1 / 5 : ℝ) ^ (N - 0) * (lamG d (b.1 + ev M b.2) - lamG d b.1)| ≤ 8 / x₀ * ‖d - d0 M x₀‖ := by
      rw [abs_mul, abs_of_nonneg b5]
      calc _ ≤ 1 * |lamG d (b.1 + ev M b.2) - lamG d b.1| := mul_le_mul_of_nonneg_right b4 (abs_nonneg _)
        _ ≤ 4 / x₀ * ‖d - d0 M x₀‖ + 4 / x₀ * ‖d - d0 M x₀‖ := by rw [one_mul]; exact b6.trans (add_le_add b2 b3)
        _ = _ := by ring
    have b8 := abs_sub (d.2 b) ((1 / 5 : ℝ) ^ (N - 0) * (lamG d (b.1 + ev M b.2) - lamG d b.1))
    linarith

theorem pol_eq (z : ℂ) : z = Complex.exp (-Complex.I * ((-Complex.arg z : ℝ) : ℂ)) * ((‖z‖ : ℝ) : ℂ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_comm]
  congr 2
  push_cast; ring

/-- **the energy is gauge invariant**: the labels `labG` of small real data have the energy of the functional. -/
theorem gauge_en (H : Hy p k gM cD Ce C₄ R) {d : Dr M} (hd : ‖d - d0 M p.x₀‖ ≤ epl p * R) (hx : ∀ u, |labG N (epl p) p.x₀ d u| ≤ R) :
    p.e₀ ^ 2 * EuF p (labG N (epl p) p.x₀ d) = SR p.x₀ (toV (sol p d), d.1) := by
  have hε := (epl_pos H).ne'
  have hd' := lbD_le (epl_pos H).le p.x₀ H.R0.le hx
  rw [EuF_re p H.he, Fv_sol]
  obtain ⟨a1, ⟨a2, a3, a4⟩, -, a5⟩ := sol_pt H.B (sma H) hd
  obtain ⟨b1, ⟨b2, b3, b4⟩, -, b5⟩ := sol_pt H.B (sma H) hd'
  have e1 : ∀ y, (lbD (epl p) p.x₀ (labG N (epl p) p.x₀ d)).1 y = ((‖d.1 y‖ : ℝ) : ℂ) := fun y => by
    show (p.x₀ : ℂ) + ((epl p * ((‖d.1 y‖ - p.x₀) / epl p) : ℝ) : ℂ) = _
    rw [mul_div_cancel₀ _ hε]; push_cast; ring
  have h := H.hE.gauge (sol p (lbD (epl p) p.x₀ (labG N (epl p) p.x₀ d))) (sol p d) (lamG d) b1 a1 (fbdD H hd') (fbdD H hd) (fun y => by
      rw [a2, a3, b2, b3]
      have h1 := pol_eq (d.1 y)
      refine ⟨by rw [e1]; exact h1, ?_⟩
      show (starRingEnd ℂ) (d.1 y) = _ * (starRingEnd ℂ) ((lbD (epl p) p.x₀ (labG N (epl p) p.x₀ d)).1 y)
      rw [e1, Complex.conj_ofReal]
      conv_lhs => rw [h1]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      rfl) (fun b => by
      rw [a4, b4]
      show ((d.2 b : ℝ) : ℂ) = ((epl p * ((d.2 b - (1 / 5 : ℝ) ^ (N - 0) * (lamG d (b.1 + ev (side M 0) b.2) - lamG d b.1)) / epl p) : ℝ) : ℂ) + _
      rw [mul_div_cancel₀ _ hε, ← Complex.ofReal_add]
      congr 1
      show _ = d.2 b - (1 / 5 : ℝ) ^ (N - 0) * (lamG d (b.1 + ev (side M 0) b.2) - lamG d b.1) + (1 / 5 : ℝ) ^ (N - 0) * (lamG d (b.1 + ev (side M 0) b.2) - lamG d b.1)
      ring)
  rw [← (sol_en H.B (sma H) hd).1]
  exact congrArg Complex.re (sum_congr rfl fun q _ => (h q).symm)

/-- the flux of the labels. -/
theorem sum4_labG (ε x₀ : ℝ) (d : Dr M) (q : Pl M) : FlP.sum4 (labG N ε x₀ d) q =
    (d.2 (q.1, q.2.1.1) + d.2 (q.1 + ev M q.2.1.1, q.2.1.2) - d.2 (q.1 + ev M q.2.1.2, q.2.1.1) - d.2 (q.1, q.2.1.2)) / ε := by
  have e : q.1 + ev M q.2.1.2 + ev M q.2.1.1 = q.1 + ev M q.2.1.1 + ev M q.2.1.2 := add_right_comm _ _ _
  let l : Si M → ℝ := lamG d
  let f : Bo M → ℝ := d.2
  let c : ℝ := (1 / 5 : ℝ) ^ (N - 0)
  show (f (q.1, q.2.1.1) - c * (l (q.1 + ev M q.2.1.1) - l q.1)) / ε + (f (q.1 + ev M q.2.1.1, q.2.1.2) - c * (l (q.1 + ev M q.2.1.1 + ev M q.2.1.2) - l (q.1 + ev M q.2.1.1))) / ε -
      (f (q.1 + ev M q.2.1.2, q.2.1.1) - c * (l (q.1 + ev M q.2.1.2 + ev M q.2.1.1) - l (q.1 + ev M q.2.1.2))) / ε - (f (q.1, q.2.1.2) - c * (l (q.1 + ev M q.2.1.2) - l q.1)) / ε =
    (f (q.1, q.2.1.1) + f (q.1 + ev M q.2.1.1, q.2.1.2) - f (q.1 + ev M q.2.1.2, q.2.1.1) - f (q.1, q.2.1.2)) / ε
  rw [e]
  ring

end L7P

end

end PaperLean

end PartG

section PartT

/-! # Part T: the trial configuration, its energy; the lower bound of the angles from the flux -/

set_option autoImplicit false

open Finset Filter Topology
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open MiP (cj)
open FoP LhP NewLeanP5

/-! ## one bond, one site -/

theorem unit_sq {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq u
  rw [hu, Complex.normSq_apply] at h
  nlinarith

theorem bond_nm (a b : ℝ) {u s : ℂ} (hu : ‖u‖ = 1) (hs : ‖s‖ = 1) : ‖(a : ℂ) * u - (b : ℂ) * s‖ ^ 2 = (a - b) ^ 2 + 2 * a * b * (1 - (u * (starRingEnd ℂ) s).re) := by
  have h1 := unit_sq hu
  have h2 := unit_sq hs
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination a ^ 2 * h1 + b ^ 2 * h2

/-- doubling an angle multiplies `1 - cos` by at most 4. -/
theorem dbl_cos {w : ℂ} (hw : ‖w‖ = 1) : 0 ≤ 1 - (w ^ 2).re ∧ 1 - (w ^ 2).re ≤ 4 * (1 - w.re) ∧ 0 ≤ 1 - w.re := by
  have h1 := unit_sq hw
  have e : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [pow_two, Complex.mul_re]; ring
  have h2 : |w.re| ≤ 1 := by rw [← hw]; exact Complex.abs_re_le_norm w
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  rw [e]
  refine ⟨by nlinarith, by nlinarith, by linarith⟩

theorem bond_real {x₀ a b ha hb τ c c2 : ℝ} (hx : 0 < x₀) (a1 : x₀ / 2 ≤ a) (b1 : x₀ / 2 ≤ b) (h1 : 0 ≤ ha) (h2 : ha ≤ 1) (h3 : 0 ≤ hb) (h4 : hb ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ x₀ / 4)
    (c0 : 0 ≤ c) (d0 : 0 ≤ c2) (d1 : c2 ≤ 4 * c) :
    (a - τ * ha - (b - τ * hb)) ^ 2 + 2 * (a - τ * ha) * (b - τ * hb) * c2 ≤ 4 * ((a - b) ^ 2 + 2 * a * b * c) + 2 * τ ^ 2 * (ha - hb) ^ 2 - 2 * τ * x₀ * (ha + hb) * c := by
  have s1 : 0 ≤ a - τ * ha := by nlinarith
  have s2 : 0 ≤ b - τ * hb := by nlinarith
  have k1 : (a - τ * ha) * (b - τ * hb) ≤ a * b - τ * (x₀ / 4) * (ha + hb) := by
    have e : (a - τ * ha) * (b - τ * hb) = a * b - τ * (ha * b + hb * a) + τ * (τ * (ha * hb)) := by ring
    have g1 : x₀ / 2 * (ha + hb) ≤ ha * b + hb * a := by nlinarith
    have g2 : τ * (ha * hb) ≤ x₀ / 4 * (ha + hb) := by
      have g3 : ha * hb ≤ ha + hb := by nlinarith
      calc τ * (ha * hb) ≤ x₀ / 4 * (ha * hb) := mul_le_mul_of_nonneg_right t1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left g3 (by positivity)
    have g4 := mul_le_mul_of_nonneg_left g1 t0
    have g5 := mul_le_mul_of_nonneg_left g2 t0
    rw [e]; linarith
  have k2 : (a - τ * ha) * (b - τ * hb) * c2 ≤ (a - τ * ha) * (b - τ * hb) * (4 * c) := mul_le_mul_of_nonneg_left d1 (mul_nonneg s1 s2)
  have k3 := mul_le_mul_of_nonneg_right k1 (show 0 ≤ 8 * c by linarith)
  have k4 : (a - τ * ha - (b - τ * hb)) ^ 2 ≤ 4 * (a - b) ^ 2 + 2 * τ ^ 2 * (ha - hb) ^ 2 := by nlinarith [sq_nonneg (a - b + τ * (ha - hb)), sq_nonneg (a - b)]
  linarith

theorem site_real {x₀ a h τ : ℝ} (hx : 0 < x₀) (a1 : x₀ / 2 ≤ a) (a2 : a ≤ 2 * x₀) (h1 : 0 ≤ h) (h2 : h ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ x₀ / 4) :
    ((a - τ * h) ^ 2 - x₀ ^ 2) ^ 2 ≤ 4 * (a ^ 2 - x₀ ^ 2) ^ 2 + 32 * x₀ ^ 2 * τ ^ 2 * h ^ 2 := by
  have e : (a - τ * h) ^ 2 - x₀ ^ 2 = (a ^ 2 - x₀ ^ 2) - τ * h * (2 * a - τ * h) := by ring
  have g1 : 0 ≤ τ * h := mul_nonneg t0 h1
  have g2 : τ * h ≤ x₀ / 4 := by nlinarith
  have g3 : (τ * h * (2 * a - τ * h)) ^ 2 ≤ (τ * h * (4 * x₀)) ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg g1 (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) g1) 2
  rw [e]
  nlinarith [sq_nonneg ((a ^ 2 - x₀ ^ 2) + τ * h * (2 * a - τ * h)), sq_nonneg (a ^ 2 - x₀ ^ 2)]

variable {M N : ℕ} [NeZero M]

/-! ## the trial configuration -/

/-- the direction of a number. -/
def dr (z : ℂ) : ℂ := z / (‖z‖ : ℝ)
theorem dr_nm {z : ℂ} (hz : z ≠ 0) : ‖dr z‖ = 1 := by
  unfold dr
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
theorem dr_mul (z : ℂ) : (‖z‖ : ℂ) * dr z = z := by
  unfold dr
  by_cases h : z = 0
  · rw [h]; simp
  · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    field_simp

/-- **the trial configuration**: the angles doubled, the modulus lowered by `τ η`. -/
def tri (τ : ℝ) (η : Si (side M N) → ℝ) (v : Vr M N) : Vr M N := (fun x => ((‖v.1 x‖ - τ * η x : ℝ) : ℂ) * dr (v.1 x) ^ 2, fun b => 2 * v.2 b)

/-- the gauge invariant angle of a bond, as a number of modulus 1. -/
def wb (v : Vr M N) (b : Bo (side M N)) : ℂ := Complex.exp (Complex.I * (v.2 b : ℂ)) * dr (v.1 (b.1 + ev _ b.2)) * (starRingEnd ℂ) (dr (v.1 b.1))

theorem nexpI (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a

section en

variable {x₀ τ : ℝ} {η : Si (side M N) → ℝ} {v : Vr M N}

theorem ne_of_ge (hx : 0 < x₀) {z : ℂ} (h : x₀ / 2 ≤ ‖z‖) : z ≠ 0 := norm_pos_iff.1 (by linarith)

theorem wb_nm (hx : 0 < x₀) (h1 : ∀ x, x₀ / 2 ≤ ‖v.1 x‖) (b : Bo (side M N)) : ‖wb v b‖ = 1 := by
  unfold wb
  rw [norm_mul, norm_mul, nexpI, dr_nm (ne_of_ge hx (h1 _)), RCLike.norm_conj, dr_nm (ne_of_ge hx (h1 _))]; norm_num

theorem dif_v (hx : 0 < x₀) (h1 : ∀ x, x₀ / 2 ≤ ‖v.1 x‖) (b : Bo (side M N)) :
    ‖dif (cb v.2) v.1 b‖ ^ 2 = (‖v.1 (b.1 + ev _ b.2)‖ - ‖v.1 b.1‖) ^ 2 + 2 * ‖v.1 (b.1 + ev _ b.2)‖ * ‖v.1 b.1‖ * (1 - (wb v b).re) := by
  have n1 := dr_nm (ne_of_ge hx (h1 (b.1 + ev _ b.2)))
  have n2 := dr_nm (ne_of_ge hx (h1 b.1))
  have h := bond_nm ‖v.1 (b.1 + ev _ b.2)‖ ‖v.1 b.1‖ (u := Complex.exp (Complex.I * (v.2 b : ℂ)) * dr (v.1 (b.1 + ev _ b.2))) (s := dr (v.1 b.1)) (by rw [norm_mul, nexpI, n1, one_mul]) n2
  refine Eq.trans ?_ h
  congr 2
  show Complex.exp (Complex.I * (v.2 b : ℂ)) * v.1 (b.1 + ev _ b.2) - v.1 b.1 = _
  rw [dr_mul, mul_left_comm, dr_mul]

theorem dif_tri (hx : 0 < x₀) (h1 : ∀ x, x₀ / 2 ≤ ‖v.1 x‖) (b : Bo (side M N)) :
    ‖dif (cb (tri τ η v).2) (tri τ η v).1 b‖ ^ 2 = ((‖v.1 (b.1 + ev _ b.2)‖ - τ * η (b.1 + ev _ b.2)) - (‖v.1 b.1‖ - τ * η b.1)) ^ 2 +
      2 * (‖v.1 (b.1 + ev _ b.2)‖ - τ * η (b.1 + ev _ b.2)) * (‖v.1 b.1‖ - τ * η b.1) * (1 - (wb v b ^ 2).re) := by
  have n1 := dr_nm (ne_of_ge hx (h1 (b.1 + ev _ b.2)))
  have n2 := dr_nm (ne_of_ge hx (h1 b.1))
  have h := bond_nm (‖v.1 (b.1 + ev _ b.2)‖ - τ * η (b.1 + ev _ b.2)) (‖v.1 b.1‖ - τ * η b.1) (u := (Complex.exp (Complex.I * (v.2 b : ℂ)) * dr (v.1 (b.1 + ev _ b.2))) ^ 2) (s := dr (v.1 b.1) ^ 2)
    (by rw [norm_pow, norm_mul, nexpI, n1]; norm_num) (by rw [norm_pow, n2]; norm_num)
  have e : (Complex.exp (Complex.I * (v.2 b : ℂ)) * dr (v.1 (b.1 + ev _ b.2))) ^ 2 * (starRingEnd ℂ) (dr (v.1 b.1) ^ 2) = wb v b ^ 2 := by
    unfold wb; rw [map_pow]; ring
  rw [e] at h
  rw [← h]
  congr 2
  show Complex.exp (Complex.I * ((2 * v.2 b : ℝ) : ℂ)) * (((‖v.1 (b.1 + ev _ b.2)‖ - τ * η (b.1 + ev _ b.2) : ℝ) : ℂ) * dr (v.1 (b.1 + ev _ b.2)) ^ 2) - ((‖v.1 b.1‖ - τ * η b.1 : ℝ) : ℂ) * dr (v.1 b.1) ^ 2 = _
  have e2 : Complex.exp (Complex.I * ((2 * v.2 b : ℝ) : ℂ)) = Complex.exp (Complex.I * (v.2 b : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e2]; ring

/-- the sum of the angles with the weight of the bump. -/
def Lam (η : Si (side M N) → ℝ) (v : Vr M N) : ℝ := ∑ b, (η (b.1 + ev _ b.2) + η b.1) * (1 - (wb v b).re)

/-- **the energy of the trial configuration.** -/
theorem Er_tri [LamR] (hx : 0 < x₀) (h1 : ∀ x, x₀ / 2 ≤ ‖v.1 x‖) (h2 : ∀ x, ‖v.1 x‖ ≤ 2 * x₀) (e0 : ∀ x, 0 ≤ η x) (e1 : ∀ x, η x ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ x₀ / 4) :
    Er x₀ (tri τ η v) ≤ 4 * Er x₀ v + τ ^ 2 * (∑ b : Bo (side M N), (η (b.1 + ev _ b.2) - η b.1) ^ 2 + 32 * lamR * x₀ ^ 2 * ∑ x, η x ^ 2) - τ * x₀ * Lam η v := by
  have k1 : ∑ b, ‖dif (cb (tri τ η v).2) (tri τ η v).1 b‖ ^ 2 ≤ 4 * ∑ b, ‖dif (cb v.2) v.1 b‖ ^ 2 + 2 * τ ^ 2 * ∑ b : Bo (side M N), (η (b.1 + ev _ b.2) - η b.1) ^ 2 - 2 * τ * x₀ * Lam η v := by
    unfold Lam
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    rw [dif_tri hx h1, dif_v hx h1]
    obtain ⟨c1, c2, c3⟩ := dbl_cos (wb_nm hx h1 b)
    have := bond_real hx (h1 (b.1 + ev _ b.2)) (h1 b.1) (e0 (b.1 + ev _ b.2)) (e1 _) (e0 b.1) (e1 _) t0 t1 c3 c1 c2
    linarith
  have k2 : ∑ x, (‖(tri τ η v).1 x‖ ^ 2 - x₀ ^ 2) ^ 2 ≤ 4 * ∑ x, (‖v.1 x‖ ^ 2 - x₀ ^ 2) ^ 2 + 32 * x₀ ^ 2 * τ ^ 2 * ∑ x, η x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have e : ‖(tri τ η v).1 x‖ ^ 2 = (‖v.1 x‖ - τ * η x) ^ 2 := by
      show ‖((‖v.1 x‖ - τ * η x : ℝ) : ℂ) * dr (v.1 x) ^ 2‖ ^ 2 = _
      rw [norm_mul, norm_pow, dr_nm (ne_of_ge hx (h1 x)), one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e]
    exact site_real hx (h1 x) (h2 x) (e0 x) (e1 x) t0 t1
  have k2' := mul_le_mul_of_nonneg_left k2 (LamR.pos.le : (0 : ℝ) ≤ lamR)
  have k3 : ∑ q, (cur (cb (tri τ η v).2) q).re ^ 2 = 4 * ∑ q, (cur (cb v.2) q).re ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    have e : cur (cb (tri τ η v).2) q = 2 * cur (cb v.2) q := by
      unfold cur cb tri; push_cast; ring
    rw [e, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]; ring
  unfold Er
  rw [k3]
  linarith

end en

/-! ## the bump -/

/-- the bump around the fine site `c`, of radius 8 unit cubes. -/
def eta (N : ℕ) (c : Si (side M N)) (x : Si (side M N)) : ℝ := max 0 (1 - (dT x c : ℝ) / (8 * 5 ^ N))

theorem eta_nn (c x : Si (side M N)) : 0 ≤ eta N c x := le_max_left _ _
theorem eta_le (c x : Si (side M N)) : eta N c x ≤ 1 := by
  have h : (0 : ℝ) ≤ (dT x c : ℝ) / (8 * 5 ^ N) := by positivity
  exact max_le zero_le_one (by linarith)
theorem max_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have h := abs_max_sub_max_le_abs a b 0
  rwa [max_comm a, max_comm b] at h
theorem eta_lip (c x : Si (side M N)) (μ : Fin 3) : |eta N c (x + ev _ μ) - eta N c x| ≤ 1 / (8 * 5 ^ N) := by
  unfold eta
  refine (max_lip _ _).trans ?_
  have h1 : (dT (x + ev _ μ) c : ℝ) ≤ dT x c + 1 := by
    have := MiP.dT_tri (x + ev _ μ) x c
    have h2 := MiP.dT_ev1 x μ
    rw [MiP.dT_comm] at h2
    exact_mod_cast (by omega : dT (x + ev _ μ) c ≤ dT x c + 1)
  have h2 : (dT x c : ℝ) ≤ dT (x + ev _ μ) c + 1 := by
    have := MiP.dT_tri x (x + ev _ μ) c
    have h2 := MiP.dT_ev1 x μ
    exact_mod_cast (by omega : dT x c ≤ dT (x + ev _ μ) c + 1)
  have e : 1 - (dT (x + ev _ μ) c : ℝ) / (8 * 5 ^ N) - (1 - (dT x c : ℝ) / (8 * 5 ^ N)) = ((dT x c : ℝ) - dT (x + ev _ μ) c) / (8 * 5 ^ N) := by ring
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 8 * 5 ^ N by positivity)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

/-- the support of the bump. -/
def spt (N : ℕ) (c : Si (side M N)) : Finset (Si (side M N)) := univ.filter fun x => dT c x ≤ 8 * 5 ^ N - 1
theorem spt_card (c : Si (side M N)) : ((spt N c).card : ℝ) ≤ 4096 * 125 ^ N := by
  have h := (MiP.cubesT (n := side M N)).ball c (8 * 5 ^ N - 1)
  have h5 : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have h2 : (2 * (8 * 5 ^ N - 1) + 1) ^ 3 ≤ (16 * 5 ^ N) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (16 * 5 ^ N) ^ 3 = 4096 * 125 ^ N := by rw [mul_pow, ← pow_mul, mul_comm N 3, pow_mul]; norm_num
  have h4 : (spt N c).card ≤ 4096 * 125 ^ N := (h.trans h2).trans h3.le
  exact_mod_cast h4
theorem eta_zero {c x : Si (side M N)} (h : x ∉ spt N c) : eta N c x = 0 := by
  have h1 : 8 * 5 ^ N ≤ dT x c := by
    rw [MiP.dT_comm]
    have : ¬ dT c x ≤ 8 * 5 ^ N - 1 := fun h' => h (mem_filter.2 ⟨mem_univ _, h'⟩)
    omega
  have h2 : (8 * 5 ^ N : ℝ) ≤ dT x c := by exact_mod_cast h1
  refine max_eq_left ?_
  have : 1 ≤ (dT x c : ℝ) / (8 * 5 ^ N) := (one_le_div (by positivity)).2 h2
  linarith

theorem eta_sq (c : Si (side M N)) : ∑ x, eta N c x ^ 2 ≤ 4096 * 125 ^ N := by
  have h1 : ∑ x, eta N c x ^ 2 = ∑ x ∈ spt N c, eta N c x ^ 2 := (sum_subset (subset_univ _) fun x _ hx => by rw [eta_zero hx]; ring).symm
  rw [h1]
  refine (sum_le_card_nsmul _ _ 1 fun x _ => pow_le_one₀ (eta_nn c x) (eta_le c x)).trans ?_
  rw [nsmul_eq_mul, mul_one]; exact spt_card c

theorem eta_dsq (c : Si (side M N)) : ∑ b : Bo (side M N), (eta N c (b.1 + ev _ b.2) - eta N c b.1) ^ 2 ≤ 384 * 5 ^ N := by
  have h0 : ∀ x (μ : Fin 3), (eta N c (x + ev _ μ) - eta N c x) ^ 2 ≤ (1 / (8 * 5 ^ N)) ^ 2 * ((if x + ev _ μ ∈ spt N c then 1 else 0) + if x ∈ spt N c then 1 else 0) := fun x μ => by
    have h1 : (eta N c (x + ev _ μ) - eta N c x) ^ 2 ≤ (1 / (8 * 5 ^ N)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (eta_lip c x μ) 2
    have h2 : (0 : ℝ) ≤ (1 / (8 * 5 ^ N)) ^ 2 := by positivity
    by_cases a : x + ev _ μ ∈ spt N c <;> by_cases b : x ∈ spt N c
    · rw [if_pos a, if_pos b]; linarith
    · rw [if_pos a, if_neg b]; linarith
    · rw [if_neg a, if_pos b]; linarith
    · rw [if_neg a, if_neg b, eta_zero a, eta_zero b]; norm_num
  have h3 : ∑ x : Si (side M N), (if x ∈ spt N c then (1 : ℝ) else 0) = (spt N c).card := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have h4 : ∀ μ : Fin 3, ∑ x : Si (side M N), (if x + ev _ μ ∈ spt N c then (1 : ℝ) else 0) = (spt N c).card := fun μ => by
    rw [← h3]
    exact Equiv.sum_comp (Equiv.addRight (ev (side M N) μ)) fun x => if x ∈ spt N c then (1 : ℝ) else 0
  rw [Fintype.sum_prod_type_right]
  have h5 : ∀ μ : Fin 3, ∑ x : Si (side M N), (eta N c (x + ev _ μ) - eta N c x) ^ 2 ≤ 128 * 5 ^ N := fun μ => by
    refine (sum_le_sum fun x _ => h0 x μ).trans ?_
    rw [← mul_sum, sum_add_distrib, h3, h4]
    have h6 := spt_card c
    have h7 : (0 : ℝ) ≤ (1 / (8 * 5 ^ N)) ^ 2 := by positivity
    have h8 : (125 : ℝ) ^ N = 5 ^ N * (5 ^ N) ^ 2 := by rw [← pow_mul, ← pow_add, show N + N * 2 = 3 * N by ring, pow_mul]; norm_num
    calc (1 / (8 * 5 ^ N) : ℝ) ^ 2 * ((spt N c).card + (spt N c).card) ≤ (1 / (8 * 5 ^ N)) ^ 2 * (4096 * 125 ^ N + 4096 * 125 ^ N) := mul_le_mul_of_nonneg_left (add_le_add h6 h6) h7
      _ = 128 * 5 ^ N := by rw [h8]; field_simp; norm_num
  refine (sum_le_sum fun μ _ => h5 μ).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith

end L7P

end

end PaperLean

end PartT

section PartL

/-! # Part L: the lower bound of the angles of a configuration from the flux of its averages -/

set_option autoImplicit false

open Finset Filter Topology
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open MiP (cj)
open FoP LhP NewLeanP5

variable {M N : ℕ} [NeZero M]

/-- the angle of a bond in the gauge of the scalar field. -/
def ub (v : Vr M N) (b : Bo (side M N)) : ℝ := v.2 b + Complex.arg (v.1 (b.1 + ev _ b.2)) - Complex.arg (v.1 b.1)

theorem dr_arg {z : ℂ} (hz : z ≠ 0) : dr z = Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  unfold dr
  have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [div_eq_iff h1, mul_comm Complex.I]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  ring

theorem wb_cos {v : Vr M N} (h : ∀ x, v.1 x ≠ 0) (b : Bo (side M N)) : (wb v b).re = Real.cos (ub v b) := by
  have e : wb v b = Complex.exp ((ub v b : ℂ) * Complex.I) := by
    unfold wb ub
    rw [dr_arg (h _), dr_arg (h _), ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_re]

theorem cos_low {u : ℝ} (hu : |u| ≤ 3) : u ^ 2 ≤ 5 * (1 - Real.cos u) := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq (hu.trans Real.pi_gt_three.le)
  have h2 : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
  linarith

/-- the flux of the averages does not see the gauge of the scalar field. -/
theorem flux_ub (v : Vr M N) (q : Pl (side M 0)) : cur (Qb N 0 (cb (ub v))) q = cur (Qb N 0 (cb v.2)) q := by
  let l : Sc M N := fun x => (Complex.arg (v.1 x) : ℂ)
  have e : cb (ub v) = cb v.2 + AlP.gr l := funext fun b => by
    show ((v.2 b + Complex.arg (v.1 (b.1 + ev _ b.2)) - Complex.arg (v.1 b.1) : ℝ) : ℂ) = (v.2 b : ℂ) + ((Complex.arg (v.1 (b.1 + ev _ b.2)) : ℂ) - (Complex.arg (v.1 b.1) : ℂ))
    push_cast; ring
  have h1 : Qb N 0 (cb (ub v)) = Qb N 0 (cb v.2) + Qb N 0 (AlP.gr l) := by
    rw [e, ← AlP.QbL_apply (Nat.zero_le N), ← AlP.QbL_apply (Nat.zero_le N), ← AlP.QbL_apply (Nat.zero_le N), map_add]
  have h2 := AlP.cur_gr (AlP.Mn N 0 l) q
  rw [h1, AlP.Qb_gr l 0 (Nat.zero_le N)]
  unfold cur at h2 ⊢
  simp only [Pi.add_apply]
  linear_combination (1 / 5 : ℂ) ^ (N - 0) * h2

/-- the points of the lines of a unit bond near the centre are in the region where the bump is at least `1/2`. -/
theorem eta_near {c x : Si (side M N)} (h : dT (prj N 0 x) (prj N 0 c) ≤ 1) (μ : Fin 3) {j : ℕ} (hj : j < 5 ^ N) : 1 / 2 ≤ eta N c (x + j • ev _ μ) := by
  have h1 := VaP.distB x c 0 (Nat.zero_le N)
  rw [Nat.sub_zero] at h1
  have h2 : dT x c + 1 ≤ 5 ^ N * 2 := h1.trans (Nat.mul_le_mul_left _ (by omega))
  have h3 := MiP.dT_ev x j μ
  rw [MiP.dT_comm] at h3
  have h4 := MiP.dT_tri (x + j • ev _ μ) x c
  have h5 : dT (x + j • ev _ μ) c ≤ 3 * 5 ^ N := by omega
  have h6 : (dT (x + j • ev _ μ) c : ℝ) ≤ 3 * 5 ^ N := by exact_mod_cast h5
  refine le_trans ?_ (le_max_right _ _)
  have h7 : (dT (x + j • ev _ μ) c : ℝ) / (8 * 5 ^ N) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) < 5 ^ N := by positivity
    linarith
  linarith

/-- sums over lines, on one lattice. -/
theorem line_sum {n : ℕ} [NeZero n] (F : Finset (Si n)) (m : ℕ) (μ : Fin 3) (f : Bo n → ℝ) (f0 : ∀ b, 0 ≤ f b) :
    ∑ x ∈ F, ∑ j ∈ range m, f (x + j • ev n μ, μ) ≤ m * ∑ b, f b := by
  rw [sum_comm]
  have g6 : ∀ j ∈ range m, ∑ x ∈ F, f (x + j • ev n μ, μ) ≤ ∑ b, f b := fun j _ => by
    have e1 : ∑ x : Si n, f (x + j • ev n μ, μ) = ∑ x : Si n, f (x, μ) := Equiv.sum_comp (Equiv.addRight (j • ev n μ)) fun x => f (x, μ)
    have e2 : ∑ x : Si n, f (x, μ) ≤ ∑ b, f b := by
      rw [Fintype.sum_prod_type_right]
      exact single_le_sum (f := fun μ => ∑ x : Si n, f (x, μ)) (fun μ _ => sum_nonneg fun x _ => f0 _) (mem_univ μ)
    exact ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => f0 _).trans e1.le).trans e2
  refine (sum_le_sum g6).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

theorem line_cs {n : ℕ} [NeZero n] (F : Finset (Si n)) (m : ℕ) (μ : Fin 3) (g : Bo n → ℂ) :
    ‖∑ x ∈ F, ∑ j ∈ range m, g (x + j • ev n μ, μ)‖ ^ 2 ≤ (F.card * m : ℝ) * ∑ x ∈ F, ∑ j ∈ range m, ‖g (x + j • ev n μ, μ)‖ ^ 2 := by
  have h := VaP.cs_norm (F ×ˢ range m) fun a : Si n × ℕ => g (a.1 + a.2 • ev n μ, μ)
  rw [sum_product, sum_product, card_product, card_range] at h
  push_cast at h
  exact h

/-- the weight of the squares. -/
def fw (c : Si (side M N)) (u : Bo (side M N) → ℝ) (b : Bo (side M N)) : ℝ := 2 * ((eta N c (b.1 + ev _ b.2) + eta N c b.1) * u b ^ 2)
theorem fw_nn (c : Si (side M N)) (u : Bo (side M N) → ℝ) (b : Bo (side M N)) : 0 ≤ fw c u b :=
  mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (eta_nn _ _) (eta_nn _ _)) (sq_nonneg _))
theorem fw_ge {c : Si (side M N)} (u : Bo (side M N) → ℝ) {b : Bo (side M N)} (h : 1 / 2 ≤ eta N c b.1) : ‖cb u b‖ ^ 2 ≤ fw c u b := by
  have g3 : ‖cb u b‖ ^ 2 = u b ^ 2 := by
    show ‖((u b : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [g3]
  unfold fw
  have g4 := eta_nn c (b.1 + ev _ b.2)
  have g5 := sq_nonneg (u b)
  nlinarith

/-- the square of an average is at most the sum of the squares over the bonds near it. -/
theorem avg_sq (c : Si (side M N)) (u : Bo (side M N) → ℝ) (y : Si (side M 0)) (hy : dT y (prj N 0 c) ≤ 1) (μ : Fin 3) :
    ‖Qb N 0 (cb u) (y, μ)‖ ^ 2 ≤ (1 / 125 : ℝ) ^ N * ∑ b : Bo (side M N), fw c u b := by
  have h0 := MiP.Qb_eq (Nat.zero_le N) (cb u) y μ
  rw [Nat.sub_zero] at h0
  rw [h0, norm_mul, norm_pow, show ‖(1 / 625 : ℂ)‖ = 1 / 625 by norm_num, mul_pow]
  have h1 := line_cs (MiP.fib N 0 y) (5 ^ N) μ (cb u)
  have h2 : ((MiP.fib N 0 y).card : ℝ) = 125 ^ N := by
    rw [MiP.card_fib (Nat.zero_le N), Nat.sub_zero]; push_cast; rfl
  have h3 : ∑ x ∈ MiP.fib N 0 y, ∑ j ∈ range (5 ^ N), ‖cb u (x + j • ev _ μ, μ)‖ ^ 2 ≤ ∑ x ∈ MiP.fib N 0 y, ∑ j ∈ range (5 ^ N), fw c u (x + j • ev _ μ, μ) :=
    sum_le_sum fun x hx => sum_le_sum fun j hj => fw_ge u (eta_near (by rw [MiP.mem_fib.1 hx]; exact hy) μ (mem_range.1 hj))
  have h4 := h3.trans (line_sum (MiP.fib N 0 y) (5 ^ N) μ (fw c u) (fw_nn c u))
  rw [h2] at h1
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ ((1 / 625) ^ N) ^ 2 by positivity)
  refine h6.trans (le_of_eq ?_)
  have h7 : ((1 / 625 : ℝ) ^ N) ^ 2 * (125 ^ N * 5 ^ N * 5 ^ N) = (1 / 125) ^ N := by
    rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm N 2, pow_mul, ← mul_pow]; norm_num
  push_cast
  linear_combination (∑ b : Bo (side M N), fw c u b) * h7

/-- **the lower bound of the angles**: with the bump around the plaquette, the angles are at least the square of the flux. -/
theorem Lam_low {v : Vr M N} (h0 : ∀ x, v.1 x ≠ 0) (h1 : ∀ x, |Complex.arg (v.1 x)| ≤ 1) (h2 : ∀ b, |v.2 b| ≤ 1) (c : Si (side M N)) (d : HiggsIF.Dir2) :
    125 ^ N * ‖cur (Qb N 0 (cb v.2)) (prj N 0 c, d)‖ ^ 2 ≤ 160 * Lam (eta N c) v := by
  set S : ℝ := ∑ b : Bo (side M N), (eta N c (b.1 + ev _ b.2) + eta N c b.1) * ub v b ^ 2 with hS
  have k1 : S ≤ 5 * Lam (eta N c) v := by
    unfold Lam
    rw [hS, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [wb_cos h0]
    have a1 : |ub v b| ≤ 3 := by
      unfold ub
      have b1 := abs_sub (v.2 b + Complex.arg (v.1 (b.1 + ev _ b.2))) (Complex.arg (v.1 b.1))
      have b2 := abs_add_le (v.2 b) (Complex.arg (v.1 (b.1 + ev _ b.2)))
      linarith [h2 b, h1 (b.1 + ev _ b.2), h1 b.1]
    have a2 := mul_le_mul_of_nonneg_left (cos_low a1) (add_nonneg (eta_nn c (b.1 + ev _ b.2)) (eta_nn c b.1))
    linarith
  rw [← flux_ub]
  set A := Qb N 0 (cb (ub v)) with hA
  have k2 : ∀ (y : Si (side M 0)) (μ : Fin 3), dT y (prj N 0 c) ≤ 1 → ‖A (y, μ)‖ ^ 2 ≤ (1 / 125 : ℝ) ^ N * (2 * S) := fun y μ hy => by
    have h := avg_sq c (ub v) y hy μ
    unfold fw at h
    rwa [← mul_sum] at h
  have t0 : dT (prj N 0 c) (prj N 0 c) ≤ 1 := by rw [VaP.dT_self]; norm_num
  have t1 : ∀ μ, dT (prj N 0 c + ev (side M 0) μ) (prj N 0 c) ≤ 1 := fun μ => by rw [MiP.dT_comm]; exact MiP.dT_ev1 _ _
  have b1 := k2 _ d.1.1 t0
  have b2 := k2 _ d.1.2 (t1 d.1.1)
  have b3 := k2 _ d.1.1 (t1 d.1.2)
  have b4 := k2 _ d.1.2 t0
  have k3 : ‖cur A (prj N 0 c, d)‖ ≤ ‖A (prj N 0 c, d.1.1)‖ + ‖A (prj N 0 c + ev (side M 0) d.1.1, d.1.2)‖ + ‖A (prj N 0 c + ev (side M 0) d.1.2, d.1.1)‖ + ‖A (prj N 0 c, d.1.2)‖ := by
    unfold cur
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  generalize ‖A (prj N 0 c, d.1.1)‖ = x1 at *
  generalize ‖A (prj N 0 c + ev (side M 0) d.1.1, d.1.2)‖ = x2 at *
  generalize ‖A (prj N 0 c + ev (side M 0) d.1.2, d.1.1)‖ = x3 at *
  generalize ‖A (prj N 0 c, d.1.2)‖ = x4 at *
  have k4 : ‖cur A (prj N 0 c, d)‖ ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) k3 2).trans ?_
    nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
  have k5 : ‖cur A (prj N 0 c, d)‖ ^ 2 ≤ (1 / 125 : ℝ) ^ N * (160 * Lam (eta N c) v) := by
    have : (1 / 125 : ℝ) ^ N * (32 * S) ≤ (1 / 125 : ℝ) ^ N * (160 * Lam (eta N c) v) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have k6 := mul_le_mul_of_nonneg_left k5 (show (0 : ℝ) ≤ 125 ^ N by positivity)
  have k7 : (125 : ℝ) ^ N * (1 / 125) ^ N = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, k7, one_mul] at k6
  exact k6

end L7P

end

end PaperLean

end PartL

section PartM

/-! # Part M: the trial curve and the critical configuration of its data -/

set_option autoImplicit false

open Finset Filter Topology
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open MiP (cj)
open FoP LhP NewLeanP5

/-! ## estimates along curves -/

section ev

variable {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

theorem lt_ev (A : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t : ℝ in 𝓝[>] 0, A * t < δ := (small_ev A hδ).mono fun t h => by rwa [mul_comm]

theorem ev_lip {g : W → U} {p : W} (hg : ContDiffAt ℝ 1 g p) {a : ℝ → W} {K : ℝ} (hK : 0 ≤ K) (ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖a t - p‖ ≤ K * t) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖g (a t) - g p‖ ≤ C * t := by
  obtain ⟨C, δ, h1, h2, h3⟩ := lip hg
  refine ⟨C * K, by positivity, ?_⟩
  filter_upwards [ha, lt_ev K h2] with t h4 h5
  have h6 := h3 0 (a t - p) (by simpa using h2) (h4.trans_lt h5)
  rw [add_sub_cancel, add_zero, sub_zero] at h6
  rw [mul_assoc]
  exact h6.trans (mul_le_mul_of_nonneg_left h4 h1)

theorem ev_dbl {g : W → U} {p : W} (hg : ContDiffAt ℝ 2 g p) (c : ℝ) {a b : ℝ → W} {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') (ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖a t - p‖ ≤ K * t) (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖b t - p‖ ≤ K' * t) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(g (b t) - g p) - c • (g (a t) - g p)‖ ≤ C * (‖(b t - p) - c • (a t - p)‖ + t ^ 2) := by
  obtain ⟨C, δ, h1, h2, h3⟩ := dbl hg c
  refine ⟨C * (1 + K ^ 2 + K' ^ 2), by positivity, ?_⟩
  filter_upwards [ha, hb, lt_ev K h2, lt_ev K' h2] with t h4 h5 h6 h7
  have h8 := h3 (a t - p) (b t - p) (h4.trans_lt h6) (h5.trans_lt h7)
  rw [add_sub_cancel, add_sub_cancel] at h8
  refine h8.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h1
  have h9 : ‖a t - p‖ ^ 2 ≤ K ^ 2 * t ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  have h10 : ‖b t - p‖ ^ 2 ≤ K' ^ 2 * t ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h11 := norm_nonneg ((b t - p) - c • (a t - p))
  have h12 : 0 ≤ (K ^ 2 + K' ^ 2) * ‖(b t - p) - c • (a t - p)‖ := by positivity
  have h13 : 0 ≤ t ^ 2 := sq_nonneg t
  linarith

end ev

/-- the trial configuration at one site is `x₀ + 2 (z - x₀)` up to the second order and the real part. -/
theorem tri_near {x₀ τ h : ℝ} {z : ℂ} (hx : 0 < x₀) (hz : ‖z - x₀‖ ≤ x₀ / 2) (h0 : 0 ≤ h) (h1 : h ≤ 1) (t0 : 0 ≤ τ) :
    ‖(((‖z‖ - τ * h : ℝ) : ℂ) * dr z ^ 2 - x₀) - (2 : ℝ) • (z - x₀)‖ ≤ 4 * |z.re - x₀| + 6 / x₀ * ‖z - x₀‖ ^ 2 + τ := by
  set w : ℂ := z - x₀ with hw
  have a1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have ew : w.re = z.re - x₀ := by rw [hw, Complex.sub_re, Complex.ofReal_re]
  have a2 : x₀ / 2 ≤ z.re := by rw [ew] at a1; linarith [(abs_le.1 (a1.trans hz)).1]
  have a3 : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have a4 : ‖z‖ ^ 2 = z.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw, Complex.sub_im, Complex.ofReal_im]; ring
  have a5 : w.im ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm w) 2
  have a6 : |‖z‖ - x₀| * x₀ ≤ |w.re| * x₀ + ‖w‖ ^ 2 := by
    have b1 : (‖z‖ - z.re) * x₀ ≤ ‖w‖ ^ 2 := by nlinarith
    have b2 : ‖z‖ - x₀ = (‖z‖ - z.re) + w.re := by rw [ew]; ring
    have b3 : |‖z‖ - x₀| ≤ (‖z‖ - z.re) + |w.re| := by
      rw [b2]; exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith : 0 ≤ ‖z‖ - z.re)])
    nlinarith
  have hzn : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzn
  have e1 : (‖z‖ : ℂ) * ((‖z‖ : ℂ) * dr z ^ 2 - x₀ - 2 * w) = (x₀ + 2 * w) * ((x₀ - ‖z‖ : ℝ) : ℂ) + w ^ 2 := by
    have c1 := dr_mul z
    have c2 : z = x₀ + w := by rw [hw]; ring
    have c3 : (‖z‖ : ℂ) * ((‖z‖ : ℂ) * dr z ^ 2) = z ^ 2 := by rw [← c1]; simp only [dr_mul]; rw [← mul_assoc]; linear_combination (z + (‖z‖ : ℂ) * dr z) * c1 * 1 + ((‖z‖ : ℂ) * dr z) * 0
    push_cast
    linear_combination c3 + (z + x₀ + w) * c2
  have e2 : ‖(‖z‖ : ℂ) * dr z ^ 2 - x₀ - 2 * w‖ ≤ 4 * |w.re| + 6 / x₀ * ‖w‖ ^ 2 := by
    have c1 := congrArg norm e1
    rw [norm_mul, Complex.norm_real, norm_norm] at c1
    have c2 : ‖((x₀ : ℂ) + 2 * w) * ((x₀ - ‖z‖ : ℝ) : ℂ) + w ^ 2‖ ≤ 2 * x₀ * |‖z‖ - x₀| + ‖w‖ ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_pow_le _ _))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hx.le, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    rw [← c1] at c2
    set E := ‖(‖z‖ : ℂ) * dr z ^ 2 - x₀ - 2 * w‖ with hE
    have hE0 : 0 ≤ E := norm_nonneg _
    have c3 : x₀ / 2 * E ≤ 2 * |w.re| * x₀ + 3 * ‖w‖ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (a2.trans a3) hE0]
    have c4 : 4 * |w.re| + 6 / x₀ * ‖w‖ ^ 2 = (2 / x₀) * (2 * |w.re| * x₀ + 3 * ‖w‖ ^ 2) := by field_simp; ring
    have c5 : E = 2 / x₀ * (x₀ / 2 * E) := by field_simp
    rw [c4, c5]
    exact mul_le_mul_of_nonneg_left c3 (by positivity)
  have e3 : (((‖z‖ - τ * h : ℝ) : ℂ) * dr z ^ 2 - x₀) - (2 : ℝ) • w = ((‖z‖ : ℂ) * dr z ^ 2 - x₀ - 2 * w) - ((τ * h : ℝ) : ℂ) * dr z ^ 2 := by
    rw [Complex.real_smul]; push_cast; ring
  rw [e3, ← ew]
  refine (norm_sub_le _ _).trans (add_le_add e2 ?_)
  rw [norm_mul, norm_pow, dr_nm hz0, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg t0 h0)]
  exact mul_le_of_le_one_right t0 h1

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- the labels of the curve, its data, its critical configuration, the trial configuration, the data of the trial configuration, the residual of the means. -/
def sT (v y : A0Var M → ℝ) (t : ℝ) : A0Var M → ℝ := t • v + t ^ 2 • y
def DT (p : Par M N) (v y : A0Var M → ℝ) (t : ℝ) : Dr M := lbD (epl p) p.x₀ (sT v y t)
def PT (p : Par M N) (v y : A0Var M → ℝ) (t : ℝ) : Vr M N := toV (sol p (DT p v y t))
def GT (p : Par M N) (v y : A0Var M → ℝ) (κ : ℝ) (c : Si (side M N)) (t : ℝ) : Vr M N := tri (κ * t ^ 2) (eta N c) (PT p v y t)
def dG (p : Par M N) (v y : A0Var M → ℝ) (κ : ℝ) (c : Si (side M N)) (t : ℝ) : Dr M := (mr (GT p v y κ c t), fun b => 2 * (DT p v y t).2 b)
def rT (p : Par M N) (v y : A0Var M → ℝ) (t : ℝ) : ℝ := ‖(DT p v y t).1 - mr (PT p v y t)‖

theorem pos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
theorem one_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds

theorem sT_le (v y : A0Var M → ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (u : A0Var M) : |sT v y t u| ≤ (‖v‖ + ‖y‖) * t := by
  have a1 : |v u| ≤ ‖v‖ := norm_le_pi_norm v u
  have a2 : |y u| ≤ ‖y‖ := norm_le_pi_norm y u
  show |t * v u + t ^ 2 * y u| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by positivity : 0 < t ^ 2)]
  have a3 : t ^ 2 ≤ t := by nlinarith
  have a4 := mul_le_mul_of_nonneg_left a1 h0.le
  have a5 := mul_le_mul a3 a2 (abs_nonneg _) h0.le
  linarith

section steps

variable (H : Hy p k gM cD Ce C₄ R) (v y : A0Var M → ℝ)
include H

/-- (a) the size of the data. -/
theorem st_a : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖DT p v y t - d0 M p.x₀‖ ≤ C * t := by
  refine ⟨epl p * (‖v‖ + ‖y‖), mul_nonneg (epl_pos H).le (by positivity), ?_⟩
  filter_upwards [pos_ev, one_ev] with t h0 h1
  rw [mul_assoc]
  exact lbD_le (epl_pos H).le _ (by positivity) (sT_le v y h0 h1)

theorem sT_R : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u, |sT v y t u| ≤ R := by
  filter_upwards [pos_ev, one_ev, lt_ev (‖v‖ + ‖y‖) H.R0] with t h0 h1 h2 u
  exact (sT_le v y h0 h1 u).trans h2.le

/-- (b) the size of the configuration. -/
theorem st_b : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖PT p v y t - v0 M N p.x₀‖ ≤ C * t := by
  obtain ⟨K, hK, h⟩ := st_a H v y
  have h1 := ev_lip (sol_smooth H.B (sma H) 1) hK h
  rw [sol_d0 H.B] at h1
  exact h1

/-- (c) the real part of the scalar field is `x₀` up to the second order, when the direction has bond components only. -/
theorem st_c (hv : ∀ q, v (Sum.inl q) = 0) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x, |((PT p v y t).1 x).re - p.x₀| ≤ C * t ^ 2 := by
  obtain ⟨K, hK, h⟩ := st_a H v y
  -- the conjugate curve
  have e1 : ∀ t, L7V.flp (sT v y t) = sT (L7V.flp v) (L7V.flp y) t := fun t => funext fun u => by
    show L7V.sgn u * (t * v u + t ^ 2 * y u) = t * (L7V.sgn u * v u) + t ^ 2 * (L7V.sgn u * y u); ring
  obtain ⟨K', hK', h'⟩ := st_a H (L7V.flp v) (L7V.flp y)
  obtain ⟨C, hC, h2⟩ := ev_dbl (sol_smooth H.B (sma H) 2) (-1) hK hK' h h'
  refine ⟨C * (epl p * (2 * ‖y‖) + 1), mul_nonneg hC (by have := epl_pos H; positivity), ?_⟩
  filter_upwards [h2, sT_R H v y, pos_ev] with t h3 hR ht x
  rw [sol_d0 H.B] at h3
  -- the sum of the data
  have e2 : ‖(DT p (L7V.flp v) (L7V.flp y) t - d0 M p.x₀) - (-1 : ℝ) • (DT p v y t - d0 M p.x₀)‖ ≤ epl p * (2 * ‖y‖) * t ^ 2 := by
    have hε := epl_pos H
    unfold DT
    rw [lbD_sub, lbD_sub, neg_smul, one_smul, sub_neg_eq_add, Prod.mk_add_mk, Prod.norm_mk]
    have h0 : 0 ≤ epl p * (2 * ‖y‖) * t ^ 2 := by positivity
    have yl : ∀ u, |y u| ≤ ‖y‖ := norm_le_pi_norm y
    have key : ∀ u, |epl p * sT (L7V.flp v) (L7V.flp y) t u + epl p * sT v y t u| ≤ epl p * (2 * ‖y‖) * t ^ 2 := fun u => by
      have g1 : L7V.flp v u + v u = 0 := by
        rcases u with q | b
        · rw [L7V.flp_inl, hv]; ring
        · rw [L7V.flp_inr]; ring
      have g2 : epl p * sT (L7V.flp v) (L7V.flp y) t u + epl p * sT v y t u = epl p * t ^ 2 * (L7V.flp y u + y u) := by
        show epl p * (t * L7V.flp v u + t ^ 2 * L7V.flp y u) + epl p * (t * v u + t ^ 2 * y u) = _
        linear_combination epl p * t * g1
      rw [g2, abs_mul, abs_of_nonneg (by positivity)]
      have g3 := abs_add_le (L7V.flp y u) (y u)
      rw [L7V.flp_abs] at g3
      have g4 := mul_le_mul_of_nonneg_left (g3.trans (add_le_add (yl u) (yl u))) (show 0 ≤ epl p * t ^ 2 by positivity)
      linarith
    refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun s => ?_) ((pi_norm_le_iff_of_nonneg h0).2 fun b => ?_)
    · show ‖((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_add, Complex.norm_real]; exact key _
    · exact key _
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (add_le_add e2 le_rfl) hC)
  -- the real parts agree
  have e3 : ((toV (sol p (DT p (L7V.flp v) (L7V.flp y) t))).1 x).re = ((PT p v y t).1 x).re := by
    have g1 := L7V.Fv_flpR H.B H.ee.le H.R0.le H.t1 hR
    have g2 := (sol_pt H.B (sma H) (lbD_le (epl_pos H).le p.x₀ H.R0.le hR)).2.2.2
    rw [e1, Fv_sol, Fv_sol] at g1
    show ((sol p (lbD (epl p) p.x₀ (sT (L7V.flp v) (L7V.flp y) t))).ψ x).re = _
    rw [g1]
    show ((sol p (lbD (epl p) p.x₀ (sT v y t))).ψ' x).re = _
    rw [g2.1 x, Complex.conj_re]; rfl
  have h5 := (norm_le_pi_norm _ x).trans ((norm_fst_le _).trans h4)
  have h6 := (Complex.abs_re_le_norm _).trans h5
  have e4 : ((toV (sol p (DT p (L7V.flp v) (L7V.flp y) t)) - v0 M N p.x₀ - (-1 : ℝ) • (toV (sol p (DT p v y t)) - v0 M N p.x₀)).1 x).re = 2 * (((PT p v y t).1 x).re - p.x₀) := by
    show (((toV (sol p (DT p (L7V.flp v) (L7V.flp y) t))).1 x - (p.x₀ : ℂ)) - (-1 : ℝ) • ((PT p v y t).1 x - (p.x₀ : ℂ))).re = _
    rw [Complex.sub_re, Complex.sub_re, Complex.smul_re, Complex.sub_re, Complex.ofReal_re, e3, smul_eq_mul]; ring
  rw [e4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h6
  have h7 := abs_nonneg (((PT p v y t).1 x).re - p.x₀)
  linarith

/-- (d) the trial configuration is twice the critical one up to the second order. -/
theorem st_d (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(GT p v y κ c t - v0 M N p.x₀) - (2 : ℝ) • (PT p v y t - v0 M N p.x₀)‖ ≤ C * t ^ 2 := by
  obtain ⟨K, hK, h⟩ := st_b H v y
  obtain ⟨K', hK', h'⟩ := st_c H v y hv
  have hx := H.hx
  refine ⟨4 * K' + 6 / p.x₀ * K ^ 2 + κ, by positivity, ?_⟩
  filter_upwards [h, h', lt_ev K (show 0 < p.x₀ / 2 by positivity)] with t h1 h2 h3
  have h0 : 0 ≤ (4 * K' + 6 / p.x₀ * K ^ 2 + κ) * t ^ 2 := by positivity
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun x => ?_) ((pi_norm_le_iff_of_nonneg h0).2 fun b => ?_)
  · have g1 : ‖(PT p v y t).1 x - (p.x₀ : ℂ)‖ ≤ K * t := (norm_le_pi_norm (PT p v y t - v0 M N p.x₀).1 x).trans ((norm_fst_le _).trans h1)
    refine (tri_near hx (g1.trans h3.le) (eta_nn c x) (eta_le c x) (show 0 ≤ κ * t ^ 2 by positivity)).trans ?_
    have g2 : ‖(PT p v y t).1 x - (p.x₀ : ℂ)‖ ^ 2 ≤ K ^ 2 * t ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) g1 2
    have g3 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 6 / p.x₀ by positivity)
    have g4 := h2 x
    linarith
  · have e : ((GT p v y κ c t - v0 M N p.x₀) - (2 : ℝ) • (PT p v y t - v0 M N p.x₀)).2 b = 0 := by
      show (2 * (PT p v y t).2 b - 0) - 2 * ((PT p v y t).2 b - 0) = 0; ring
    rw [e, norm_zero]; exact h0

theorem st_d' (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖GT p v y κ c t - v0 M N p.x₀‖ ≤ C * t := by
  obtain ⟨K, hK, h⟩ := st_b H v y
  obtain ⟨K', hK', h'⟩ := st_d H v y hv hκ c
  refine ⟨K' + 2 * K, by positivity, ?_⟩
  filter_upwards [h, h', pos_ev, one_ev] with t h1 h2 h3 h4
  have e : GT p v y κ c t - v0 M N p.x₀ = ((GT p v y κ c t - v0 M N p.x₀) - (2 : ℝ) • (PT p v y t - v0 M N p.x₀)) + (2 : ℝ) • (PT p v y t - v0 M N p.x₀) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h5 : K' * t ^ 2 ≤ K' * t := mul_le_mul_of_nonneg_left (by nlinarith) hK'
  linarith

/-- (e) the residual; the data of the trial configuration. -/
theorem st_r : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, rT p v y t ≤ C * t := by
  obtain ⟨K, hK, h⟩ := st_a H v y
  obtain ⟨K', hK', h'⟩ := st_b H v y
  obtain ⟨C, hC, h2⟩ := ev_lip (mr_smooth (M := M) (N := N) 1).contDiffAt hK' h'
  refine ⟨K + C, by positivity, ?_⟩
  filter_upwards [h, h2] with t h3 h4
  rw [mr_v0] at h4
  have h5 : ‖(DT p v y t).1 - z0 M p.x₀‖ ≤ K * t := (norm_fst_le (DT p v y t - d0 M p.x₀)).trans h3
  have e : (DT p v y t).1 - mr (PT p v y t) = ((DT p v y t).1 - z0 M p.x₀) - (mr (PT p v y t) - z0 M p.x₀) := by abel
  unfold rT
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

theorem st_e (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ‖(dG p v y κ c t - d0 M p.x₀) - (2 : ℝ) • (DT p v y t - d0 M p.x₀)‖ ≤ C * (t ^ 2 + rT p v y t) := by
  obtain ⟨K, hK, h⟩ := st_b H v y
  obtain ⟨K', hK', h'⟩ := st_d H v y hv hκ c
  obtain ⟨K₂, hK₂, h₂⟩ := st_d' H v y hv hκ c
  obtain ⟨C, hC, h3⟩ := ev_dbl (mr_smooth (M := M) (N := N) 2).contDiffAt 2 hK hK₂ h h₂
  refine ⟨C * (K' + 1) + 2, by positivity, ?_⟩
  filter_upwards [h', h3] with t h4 h5
  rw [mr_v0] at h5
  have r0 : 0 ≤ rT p v y t := norm_nonneg _
  have h0 : 0 ≤ (C * (K' + 1) + 2) * (t ^ 2 + rT p v y t) := by positivity
  rw [Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg h0).2 fun b => ?_)
  · have e : ((dG p v y κ c t - d0 M p.x₀) - (2 : ℝ) • (DT p v y t - d0 M p.x₀)).1 = ((mr (GT p v y κ c t) - z0 M p.x₀) - (2 : ℝ) • (mr (PT p v y t) - z0 M p.x₀)) - (2 : ℝ) • ((DT p v y t).1 - mr (PT p v y t)) := by
      show (mr (GT p v y κ c t) - z0 M p.x₀) - (2 : ℝ) • ((DT p v y t).1 - z0 M p.x₀) = _
      rw [smul_sub, smul_sub, smul_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h6 := h5.trans (mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) hC)
    have h7 : 0 ≤ C * (K' + 1) * rT p v y t := by positivity
    have h8 := sq_nonneg t
    show _ + 2 * rT p v y t ≤ _
    linarith
  · have e : ((dG p v y κ c t - d0 M p.x₀) - (2 : ℝ) • (DT p v y t - d0 M p.x₀)).2 b = 0 := by
      show (2 * (DT p v y t).2 b - 0) - 2 * ((DT p v y t).2 b - 0) = 0; ring
    rw [e, norm_zero]; exact h0

theorem st_e' (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖dG p v y κ c t - d0 M p.x₀‖ ≤ C * t := by
  obtain ⟨K, hK, h⟩ := st_a H v y
  obtain ⟨K', hK', h'⟩ := st_e H v y hv hκ c
  obtain ⟨K₂, hK₂, h₂⟩ := st_r H v y
  refine ⟨K' * (1 + K₂) + 2 * K, by positivity, ?_⟩
  filter_upwards [h, h', h₂, pos_ev, one_ev] with t h1 h2 h5 h3 h4
  have e : dG p v y κ c t - d0 M p.x₀ = ((dG p v y κ c t - d0 M p.x₀) - (2 : ℝ) • (DT p v y t - d0 M p.x₀)) + (2 : ℝ) • (DT p v y t - d0 M p.x₀) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h6 : K' * (t ^ 2 + rT p v y t) ≤ K' * (t + K₂ * t) := mul_le_mul_of_nonneg_left (add_le_add (by nlinarith) h5) hK'
  linarith

/-- (f) the critical configuration of the data of the trial configuration is close to it. -/
theorem st_f (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ‖GT p v y κ c t - toV (sol p (dG p v y κ c t))‖ ≤ C * (t ^ 2 + rT p v y t) := by
  obtain ⟨K, hK, h⟩ := st_a H v y
  obtain ⟨K', hK', h'⟩ := st_d H v y hv hκ c
  obtain ⟨K₂, hK₂, h₂⟩ := st_e H v y hv hκ c
  obtain ⟨K₃, hK₃, h₃⟩ := st_e' H v y hv hκ c
  obtain ⟨C, hC, h4⟩ := ev_dbl (sol_smooth H.B (sma H) 2) 2 hK hK₃ h h₃
  refine ⟨K' + C * (K₂ + 1), by positivity, ?_⟩
  filter_upwards [h', h₂, h4] with t h5 h6 h7
  rw [sol_d0 H.B] at h7
  have e : GT p v y κ c t - toV (sol p (dG p v y κ c t)) = ((GT p v y κ c t - v0 M N p.x₀) - (2 : ℝ) • (PT p v y t - v0 M N p.x₀)) -
      ((toV (sol p (dG p v y κ c t)) - v0 M N p.x₀) - (2 : ℝ) • (toV (sol p (DT p v y t)) - v0 M N p.x₀)) := by
    show _ = _ - ((toV (sol p (dG p v y κ c t)) - v0 M N p.x₀) - (2 : ℝ) • (PT p v y t - v0 M N p.x₀)); abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h8 := h7.trans (mul_le_mul_of_nonneg_left (add_le_add h6 le_rfl) hC)
  have r0 : 0 ≤ rT p v y t := norm_nonneg _
  have h9 : 0 ≤ (K' + C) * rT p v y t := by positivity
  linarith

theorem st_f' (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖toV (sol p (dG p v y κ c t)) - v0 M N p.x₀‖ ≤ C * t := by
  obtain ⟨K, hK, h⟩ := st_e' H v y hv hκ c
  have h1 := ev_lip (sol_smooth H.B (sma H) 1) hK h
  rw [sol_d0 H.B] at h1
  exact h1

end steps

end L7P

end

end PaperLean

end PartM

section PartN

/-! # Part N: the inequality between the energies at `t v + t² y` and `2 t v + w` -/

set_option autoImplicit false

open Finset Filter Topology
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open MiP (cj)
open FoP LhP NewLeanP5

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cD Ce C₄ R : ℝ}

theorem dv_alg {E : ℝ} (hE : E ≠ 0) (X g T K r K1 s : ℝ) : (4 * (E * X) - g * T - 4 * K * r + K1 * s) / E = 4 * X - g / E * T - 4 * K / E * r + K1 / E * s := by
  field_simp

theorem sq_le_sum {X : Type} [Fintype X] (f : X → ℂ) : ‖f‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 := by
  have h0 : 0 ≤ ∑ x, ‖f x‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have h1 : ‖f‖ ≤ Real.sqrt (∑ x, ‖f x‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x =>
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun x => ‖f x‖ ^ 2) (fun _ _ => by positivity) (mem_univ x))
  calc ‖f‖ ^ 2 ≤ Real.sqrt (∑ x, ‖f x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt h0

/-- the angles of the critical configuration, and their averages. -/
theorem sol_avg (H : Hy p k gM cD Ce C₄ R) {d : Dr M} (hd : ‖d - d0 M p.x₀‖ ≤ epl p * R) : Qb N 0 (cb (toV (sol p d)).2) = cb d.2 := by
  obtain ⟨-, ⟨-, -, a4⟩, -, a5⟩ := sol_pt H.B (sma H) hd
  have h : cb (toV (sol p d)).2 = (sol p d).α := congrArg FF.α (toR_toV a5)
  rw [h, a4]

theorem cur_lab (ε : ℝ) (x : A0Var M → ℝ) (q : Pl M) : ‖cur (n := side M 0) (cb fun b : Bo (side M 0) => ε * x (Sum.inr b)) q‖ = |ε * FlP.sum4 x q| := by
  have e : cur (n := side M 0) (cb fun b : Bo (side M 0) => ε * x (Sum.inr b)) q = ((ε * FlP.sum4 x q : ℝ) : ℂ) := by
    show ((ε * x (Sum.inr (q.1, q.2.1.1)) : ℝ) : ℂ) + ((ε * x (Sum.inr (q.1 + ev M q.2.1.1, q.2.1.2)) : ℝ) : ℂ) - ((ε * x (Sum.inr (q.1 + ev M q.2.1.2, q.2.1.1)) : ℝ) : ℂ) - ((ε * x (Sum.inr (q.1, q.2.1.2)) : ℝ) : ℂ) = _
    unfold FlP.sum4
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]

theorem sum4_sT (v y : A0Var M → ℝ) (t : ℝ) (q : Pl M) : FlP.sum4 (sT v y t) q = t * FlP.sum4 v q + t ^ 2 * FlP.sum4 y q := by
  unfold FlP.sum4 sT
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- the denominator of the gain. -/
def Agn (N : ℕ) (x₀ : ℝ) : ℝ := 384 * 5 ^ N + 32 * lamR * x₀ ^ 2 * (4096 * 125 ^ N)
/-- the gain. -/
def g0 (p : Par M N) (κ J : ℝ) : ℝ := κ * p.x₀ * (125 ^ N * (epl p * J) ^ 2 / 160) - κ ^ 2 * Agn N p.x₀

section steps

variable (H : Hy p k gM cD Ce C₄ R) (v y : A0Var M → ℝ)
include H

/-- (i) the energy of the trial configuration. -/
theorem st_i {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) (z : Si M) (hc : prj N 0 c = z) (hy : FlP.sum4 y (z, HiggsIF.d01) = 0) : ∀ᶠ t : ℝ in 𝓝[>] 0,
    Er p.x₀ (GT p v y κ c t) ≤ 4 * (p.e₀ ^ 2 * EuF p (sT v y t)) - g0 p κ (FlP.sum4 v (z, HiggsIF.d01)) * t ^ 4 - 4 * Kw N * rT p v y t ^ 2 := by
  obtain ⟨K, hK, h⟩ := st_b H v y
  have hx := H.hx
  filter_upwards [h, sT_R H v y, pos_ev, one_ev, lt_ev K (show 0 < p.x₀ / 4 by positivity), lt_ev K one_pos, lt_ev κ (show 0 < p.x₀ / 4 by positivity)] with t h1 hR t0 t1 h2 h3 h4
  have n1 : ∀ x, ‖(PT p v y t).1 x - (p.x₀ : ℂ)‖ ≤ p.x₀ / 4 := fun x => ((norm_le_pi_norm (PT p v y t - v0 M N p.x₀).1 x).trans ((norm_fst_le _).trans h1)).trans h2.le
  have nx : ‖(p.x₀ : ℂ)‖ = p.x₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have n2 : ∀ x, p.x₀ / 2 ≤ ‖(PT p v y t).1 x‖ := fun x => by
    have a := norm_sub_norm_le (p.x₀ : ℂ) ((PT p v y t).1 x)
    rw [nx, norm_sub_rev] at a
    linarith [n1 x]
  have n3 : ∀ x, ‖(PT p v y t).1 x‖ ≤ 2 * p.x₀ := fun x => by
    have a := norm_sub_norm_le ((PT p v y t).1 x) (p.x₀ : ℂ)
    rw [nx] at a
    linarith [n1 x]
  have n4 : ∀ x, |Complex.arg ((PT p v y t).1 x)| ≤ 1 := fun x => by
    refine (arg_le hx ((n1 x).trans (by linarith))).trans ?_
    calc 4 / p.x₀ * ‖(PT p v y t).1 x - (p.x₀ : ℂ)‖ ≤ 4 / p.x₀ * (p.x₀ / 4) := mul_le_mul_of_nonneg_left (n1 x) (by positivity)
      _ = 1 := by field_simp
  have n5 : ∀ b, |(PT p v y t).2 b| ≤ 1 := fun b => by
    have a : |(PT p v y t).2 b - 0| ≤ K * t := (norm_le_pi_norm (PT p v y t - v0 M N p.x₀).2 b).trans ((norm_snd_le _).trans h1)
    rw [sub_zero] at a
    exact a.trans h3.le
  have hτ : κ * t ^ 2 ≤ p.x₀ / 4 := by
    have : κ * t ^ 2 ≤ κ * t := mul_le_mul_of_nonneg_left (by nlinarith) hκ
    linarith
  -- the energy
  have k1 := Er_tri (v := PT p v y t) hx n2 n3 (eta_nn c) (eta_le c) (show 0 ≤ κ * t ^ 2 by positivity) hτ
  -- the angles
  have k2 := Lam_low (v := PT p v y t) (fun x => ne_of_ge hx (n2 x)) n4 n5 c HiggsIF.d01
  have hd := lbD_le (epl_pos H).le p.x₀ H.R0.le hR
  have k3 : ‖cur (Qb N 0 (cb (PT p v y t).2)) (prj N 0 c, HiggsIF.d01)‖ = |epl p * (t * FlP.sum4 v (z, HiggsIF.d01))| := by
    have e1 : Qb N 0 (cb (PT p v y t).2) = cb (lbD (epl p) p.x₀ (sT v y t)).2 := sol_avg H hd
    rw [e1, hc]
    refine (cur_lab (epl p) (sT v y t) (z, HiggsIF.d01)).trans ?_
    rw [sum4_sT, hy, mul_zero, add_zero]
  rw [k3, sq_abs] at k2
  -- the kernel
  have k4 := EuF_SR H hR
  rw [SR_eq] at k4
  have k5 : rT p v y t ^ 2 ≤ ∑ s, ‖(lbD (epl p) p.x₀ (sT v y t)).1 s - mr (toV (sol p (lbD (epl p) p.x₀ (sT v y t)))) s‖ ^ 2 :=
    sq_le_sum ((DT p v y t).1 - mr (PT p v y t))
  have k6 := mul_le_mul_of_nonneg_left k5 (Kw_nn N)
  have k7 : Er p.x₀ (toV (sol p (lbD (epl p) p.x₀ (sT v y t)))) = Er p.x₀ (PT p v y t) := rfl
  rw [k7] at k4
  have b1 := eta_dsq c
  have b2 := eta_sq c
  have b3 : ∑ b : Bo (side M N), (eta N c (b.1 + ev _ b.2) - eta N c b.1) ^ 2 + 32 * lamR * p.x₀ ^ 2 * ∑ x, eta N c x ^ 2 ≤ Agn N p.x₀ := by
    unfold Agn
    have hl : (0 : ℝ) < lamR := LamR.pos
    exact add_le_add b1 (mul_le_mul_of_nonneg_left b2 (by positivity))
  have b4 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ (κ * t ^ 2) ^ 2 by positivity)
  have b5 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ κ * t ^ 2 * p.x₀ / 160 by positivity)
  show Er p.x₀ (tri (κ * t ^ 2) (eta N c) (PT p v y t)) ≤ _
  refine k1.trans ?_
  unfold g0
  linarith

/-- (g), (h) the energy of the labels of the trial configuration. -/
theorem st_g (hN : 0 < N) (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    p.e₀ ^ 2 * EuF p (labG N (epl p) p.x₀ (dG p v y κ c t)) ≤ Er p.x₀ (GT p v y κ c t) + C * t * (t ^ 2 + rT p v y t) ^ 2 := by
  obtain ⟨K1, hK1, h1⟩ := st_d' H v y hv hκ c
  obtain ⟨K2, hK2, h2⟩ := st_f' H v y hv hκ c
  obtain ⟨K3, hK3, h3⟩ := st_e' H v y hv hκ c
  obtain ⟨K4, hK4, h4⟩ := st_f H v y hv hκ c
  obtain ⟨C, ρ, hC, hρ, h5⟩ := minR p.K hN p.x₀
  have hx := H.hx
  have hε := epl_pos H
  refine ⟨C * (K1 + K2 + K3) * K4 ^ 2, by positivity, ?_⟩
  filter_upwards [h1, h2, h3, h4, sT_R H v y, pos_ev, lt_ev (K1 + K2 + K3) hρ, lt_ev K3 (show 0 < epl p * R by have := H.R0; positivity), lt_ev K3 (show 0 < p.x₀ / 2 by positivity),
    lt_ev ((1 + 8 / p.x₀) / epl p * K3) H.R0] with t a1 a2 a3 a4 hR t0 a5 a6 a7 a8
  have hd := a3.trans a6.le
  have b1 : ∀ u, |labG N (epl p) p.x₀ (dG p v y κ c t) u| ≤ R := fun u => by
    refine ((labG_le hε hx (a3.trans a7.le)).2.2 u).trans ?_
    refine le_trans ?_ a8.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a3 (by positivity)
  have b2 := gauge_en H hd b1
  have m0 : 0 ≤ K1 * t := by positivity
  have m1 : 0 ≤ K2 * t := by positivity
  have m2 : 0 ≤ K3 * t := by positivity
  have b3 := (sol_en H.B (sma H) hd).2
  have b4 : Qb N 0 (cb (GT p v y κ c t).2) = Qb N 0 (cb (toV (sol p (dG p v y κ c t))).2) := by
    rw [sol_avg H hd]
    have hd' := lbD_le (epl_pos H).le p.x₀ H.R0.le hR
    have e1 : Qb N 0 (cb (PT p v y t).2) = cb (DT p v y t).2 := sol_avg H hd'
    have e2 : cb (GT p v y κ c t).2 = (2 : ℂ) • cb (PT p v y t).2 := funext fun b => by
      show ((2 * (PT p v y t).2 b : ℝ) : ℂ) = 2 * (((PT p v y t).2 b : ℝ) : ℂ)
      push_cast; ring
    rw [e2, ← AlP.QbL_apply (Nat.zero_le N), map_smul, AlP.QbL_apply, e1]
    funext b
    show 2 * (((DT p v y t).2 b : ℝ) : ℂ) = ((2 * (DT p v y t).2 b : ℝ) : ℂ)
    push_cast; ring
  have b5 := h5 (toV (sol p (dG p v y κ c t))) (GT p v y κ c t) (dG p v y κ c t).1 _ ((K1 + K2 + K3) * t) (a2.trans (by linarith)) (a1.trans (by linarith))
    ((norm_fst_le (dG p v y κ c t - d0 M p.x₀)).trans (a3.trans (by linarith))) a5 b3 b4
  rw [b2]
  have b6 : SR p.x₀ (GT p v y κ c t, (dG p v y κ c t).1) = Er p.x₀ (GT p v y κ c t) := by
    rw [SR_eq]
    show _ + Kw N * ∑ s, ‖mr (GT p v y κ c t) s - mr (GT p v y κ c t) s‖ ^ 2 = _
    simp
  rw [b6] at b5
  have b7 : ‖GT p v y κ c t - toV (sol p (dG p v y κ c t))‖ ^ 2 ≤ K4 ^ 2 * (t ^ 2 + rT p v y t) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) a4 2
  have b8 := mul_le_mul_of_nonneg_left b7 (show 0 ≤ C * ((K1 + K2 + K3) * t) by positivity)
  linarith

/-- the labels of the trial configuration are `2 t v` up to `t²` and the residual, and have the flux `2 t` times that of `v`. -/
theorem st_w (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (c : Si (side M N)) (z : Si M) (hy : FlP.sum4 y (z, HiggsIF.d01) = 0) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ‖labG N (epl p) p.x₀ (dG p v y κ c t) - (2 * t) • v‖ ≤ C * (t ^ 2 + rT p v y t) ∧ FlP.sum4 (labG N (epl p) p.x₀ (dG p v y κ c t) - (2 * t) • v) (z, HiggsIF.d01) = 0 := by
  obtain ⟨K, hK, h⟩ := st_e H v y hv hκ c
  obtain ⟨K3, hK3, h3⟩ := st_e' H v y hv hκ c
  have hx := H.hx
  have hε := epl_pos H
  refine ⟨(1 + 8 / p.x₀) / epl p * (K + 2 * epl p * ‖y‖) + 2 * ‖y‖, by positivity, ?_⟩
  filter_upwards [h, h3, pos_ev, lt_ev K3 (show 0 < p.x₀ / 2 by positivity)] with t h1 a3 t0 a7
  have r0 : 0 ≤ rT p v y t := norm_nonneg _
  have t2 : 0 ≤ t ^ 2 := by positivity
  obtain ⟨c1, c2, -⟩ := labG_le (N := N) hε hx (a3.trans a7.le)
  have yl : ∀ u, |y u| ≤ ‖y‖ := norm_le_pi_norm y
  -- the scalar data
  have m1 : ‖(dG p v y κ c t).1 - z0 M p.x₀‖ ≤ (K + 2 * epl p * ‖y‖) * (t ^ 2 + rT p v y t) := by
    have g1 : ‖((dG p v y κ c t).1 - z0 M p.x₀) - (2 : ℝ) • ((DT p v y t).1 - z0 M p.x₀)‖ ≤ K * (t ^ 2 + rT p v y t) := (norm_fst_le ((dG p v y κ c t - d0 M p.x₀) - (2 : ℝ) • (DT p v y t - d0 M p.x₀))).trans h1
    have g2 : ‖(DT p v y t).1 - z0 M p.x₀‖ ≤ epl p * ‖y‖ * t ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
      show ‖(p.x₀ : ℂ) + ((epl p * (t * v (Sum.inl s) + t ^ 2 * y (Sum.inl s)) : ℝ) : ℂ) - (p.x₀ : ℂ)‖ ≤ _
      rw [add_sub_cancel_left, Complex.norm_real, hv, mul_zero, zero_add, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hε, abs_of_nonneg t2]
      have := mul_le_mul_of_nonneg_left (yl (Sum.inl s)) (show 0 ≤ epl p * t ^ 2 by positivity)
      linarith
    have e : (dG p v y κ c t).1 - z0 M p.x₀ = (((dG p v y κ c t).1 - z0 M p.x₀) - (2 : ℝ) • ((DT p v y t).1 - z0 M p.x₀)) + (2 : ℝ) • ((DT p v y t).1 - z0 M p.x₀) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have g3 : 0 ≤ 2 * epl p * ‖y‖ * rT p v y t := by positivity
    linarith
  set m := ‖(dG p v y κ c t).1 - z0 M p.x₀‖ with hm
  have m0 : 0 ≤ m := norm_nonneg _
  have hsum : 0 ≤ t ^ 2 + rT p v y t := by positivity
  have fin1 : (1 + 8 / p.x₀) / epl p * m + 2 * ‖y‖ * t ^ 2 ≤ ((1 + 8 / p.x₀) / epl p * (K + 2 * epl p * ‖y‖) + 2 * ‖y‖) * (t ^ 2 + rT p v y t) := by
    have g1 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ (1 + 8 / p.x₀) / epl p by positivity)
    have g2 : 0 ≤ 2 * ‖y‖ * rT p v y t := by positivity
    linarith
  refine ⟨le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun u => ?_) fin1, ?_⟩
  · rcases u with s | b
    · show |labG N (epl p) p.x₀ (dG p v y κ c t) (Sum.inl s) - 2 * t * v (Sum.inl s)| ≤ _
      rw [hv, mul_zero, sub_zero]
      refine (c1 s).trans ?_
      have g1 : m / epl p ≤ (1 + 8 / p.x₀) / epl p * m := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hε.le
        have : 0 ≤ 8 / p.x₀ * m := by positivity
        linarith
      have g2 : 0 ≤ 2 * ‖y‖ * t ^ 2 := by positivity
      linarith
    · show |(2 * (epl p * (t * v (Sum.inr b) + t ^ 2 * y (Sum.inr b))) - (1 / 5 : ℝ) ^ (N - 0) * (lamG (dG p v y κ c t) (b.1 + ev M b.2) - lamG (dG p v y κ c t) b.1)) / epl p - 2 * t * v (Sum.inr b)| ≤ _
      have e : (2 * (epl p * (t * v (Sum.inr b) + t ^ 2 * y (Sum.inr b))) - (1 / 5 : ℝ) ^ (N - 0) * (lamG (dG p v y κ c t) (b.1 + ev M b.2) - lamG (dG p v y κ c t) b.1)) / epl p - 2 * t * v (Sum.inr b) =
          2 * t ^ 2 * y (Sum.inr b) - (1 / 5 : ℝ) ^ (N - 0) * (lamG (dG p v y κ c t) (b.1 + ev M b.2) - lamG (dG p v y κ c t) b.1) / epl p := by
        field_simp; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have g1 : |2 * t ^ 2 * y (Sum.inr b)| ≤ 2 * ‖y‖ * t ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left (yl (Sum.inr b)) (show 0 ≤ 2 * t ^ 2 by positivity)
        linarith
      have b4 : (1 / 5 : ℝ) ^ (N - 0) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have b5 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (N - 0) := by positivity
      have g2 : |(1 / 5 : ℝ) ^ (N - 0) * (lamG (dG p v y κ c t) (b.1 + ev M b.2) - lamG (dG p v y κ c t) b.1) / epl p| ≤ (1 + 8 / p.x₀) / epl p * m := by
        rw [abs_div, abs_of_pos hε, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hε.le
        rw [abs_mul, abs_of_nonneg b5]
        have b6 := abs_sub (lamG (dG p v y κ c t) (b.1 + ev M b.2)) (lamG (dG p v y κ c t) b.1)
        have b7 := mul_le_mul b4 (b6.trans (add_le_add (c2 _) (c2 _))) (abs_nonneg _) zero_le_one
        refine b7.trans ?_
        have e2 : 1 * (4 / p.x₀ * m + 4 / p.x₀ * m) = 8 / p.x₀ * m := by ring
        rw [e2]
        linarith
      linarith
  · have e1 : FlP.sum4 (labG N (epl p) p.x₀ (dG p v y κ c t) - (2 * t) • v) (z, HiggsIF.d01) = FlP.sum4 (labG N (epl p) p.x₀ (dG p v y κ c t)) (z, HiggsIF.d01) - 2 * t * FlP.sum4 v (z, HiggsIF.d01) := by
      unfold FlP.sum4
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : FlP.sum4 (labG N (epl p) p.x₀ (dG p v y κ c t)) (z, HiggsIF.d01) = 2 * FlP.sum4 (sT v y t) (z, HiggsIF.d01) := by
      rw [sum4_labG, div_eq_iff hε.ne']
      show 2 * (epl p * sT v y t _) + 2 * (epl p * sT v y t _) - 2 * (epl p * sT v y t _) - 2 * (epl p * sT v y t _) = _
      unfold FlP.sum4; ring
    rw [e1, e2, sum4_sT, hy]; ring

/-- **the inequality of the comparison.** -/
theorem mainI (hN : 0 < N) (hv : ∀ q, v (Sum.inl q) = 0) {κ : ℝ} (hκ : 0 ≤ κ) (z : Si M) (hy : FlP.sum4 y (z, HiggsIF.d01) = 0) : ∃ C, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (w : A0Var M → ℝ) (r : ℝ), 0 ≤ r ∧ r ≤ C * t ∧ ‖w‖ ≤ C * (t ^ 2 + r) ∧
    FlP.sum4 w (z, HiggsIF.d01) = 0 ∧ EuF p ((2 * t) • v + w) ≤ 4 * EuF p (t • v + t ^ 2 • y) - g0 p κ (FlP.sum4 v (z, HiggsIF.d01)) / p.e₀ ^ 2 * t ^ 4 - 4 * Kw N / p.e₀ ^ 2 * r ^ 2 + C * t * (t ^ 2 + r) ^ 2 := by
  let c : Si (side M N) := MiP.lft (Nat.zero_le N) z
  have hc : prj N 0 c = z := MiP.prj_lft (Nat.zero_le N) z
  obtain ⟨K1, hK1, h1⟩ := st_g H v y hN hv hκ c
  obtain ⟨K2, hK2, h2⟩ := st_w H v y hv hκ c z hy
  obtain ⟨K3, hK3, h3⟩ := st_r H v y
  have he : 0 < p.e₀ ^ 2 := by have := H.he; positivity
  refine ⟨K1 / p.e₀ ^ 2 + K2 + K3, by positivity, ?_⟩
  filter_upwards [h1, h2, h3, st_i H v y hκ c z hc hy, pos_ev] with t a1 a2 a3 a4 t0
  have r0 : 0 ≤ rT p v y t := norm_nonneg _
  have q0 : 0 ≤ K1 / p.e₀ ^ 2 := by positivity
  refine ⟨labG N (epl p) p.x₀ (dG p v y κ c t) - (2 * t) • v, rT p v y t, r0, ?_, ?_, a2.2, ?_⟩
  · refine a3.trans (mul_le_mul_of_nonneg_right (by linarith) t0.le)
  · exact a2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rw [add_sub_cancel]
    have b1 : 0 ≤ (K2 + K3) * t * (t ^ 2 + rT p v y t) ^ 2 := by positivity
    have b2 := a1.trans (add_le_add a4 le_rfl)
    have b3 : EuF p (labG N (epl p) p.x₀ (dG p v y κ c t)) ≤ (4 * (p.e₀ ^ 2 * EuF p (sT v y t)) - g0 p κ (FlP.sum4 v (z, HiggsIF.d01)) * t ^ 4 - 4 * Kw N * rT p v y t ^ 2 + K1 * t * (t ^ 2 + rT p v y t) ^ 2) / p.e₀ ^ 2 := by
      rw [le_div_iff₀ he]; linarith
    refine b3.trans ?_
    have e : (4 * (p.e₀ ^ 2 * EuF p (sT v y t)) - g0 p κ (FlP.sum4 v (z, HiggsIF.d01)) * t ^ 4 - 4 * Kw N * rT p v y t ^ 2 + K1 * (t * (t ^ 2 + rT p v y t) ^ 2)) / p.e₀ ^ 2 =
        4 * EuF p (sT v y t) - g0 p κ (FlP.sum4 v (z, HiggsIF.d01)) / p.e₀ ^ 2 * t ^ 4 - 4 * Kw N / p.e₀ ^ 2 * rT p v y t ^ 2 + K1 / p.e₀ ^ 2 * (t * (t ^ 2 + rT p v y t) ^ 2) := by
      exact dv_alg he.ne' _ _ _ _ _ _ _
    rw [mul_assoc K1, e]
    show 4 * EuF p (sT v y t) - _ - _ + _ ≤ 4 * EuF p (sT v y t) - _ - _ + _
    linarith

end steps

end L7P

end

end PaperLean

end PartN

section PartY

/-! # Part Y: the derivatives of the unit energy at 0; the minimiser of the coefficient of order 4 -/

set_option autoImplicit false

open Finset Filter Topology Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open FoP LhP NewLeanP5 NGloc L7V

/-! ## sums over the unit vectors -/

section lin

variable {L : Type} [Fintype L]

theorem vec_sum (x : L → ℝ) : x = ∑ u, x u • sgl u := by
  funext i
  rw [Finset.sum_apply]
  simp [sgl_app]

theorem bil_sum (D : (L → ℝ) →L[ℝ] (L → ℝ) →L[ℝ] ℝ) (a b : L → ℝ) : D a b = ∑ u, ∑ v, D (sgl u) (sgl v) * (a u * b v) := by
  have h2 : ∀ y, D a y = ∑ u, a u * D (sgl u) y := fun y => by
    conv_lhs => rw [vec_sum a]
    rw [map_sum, ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [map_smul]; rfl
  have h3 : ∀ u, D (sgl u) b = ∑ v, b v * D (sgl u) (sgl v) := fun u => by
    conv_lhs => rw [vec_sum b]
    rw [map_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [map_smul]; rfl
  rw [h2]
  refine sum_congr rfl fun u _ => ?_
  rw [h3, mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem tri_sum (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => L → ℝ) ℝ) (r3 : ∀ a b c, T ![a, b, c] = T ![a, c, b]) (l3 : ∀ a b c, T ![a, b, c] = T ![b, a, c]) (a b w : L → ℝ) :
    T ![a, b, w] = ∑ u, w u * T ![a, b, sgl u] := by
  have add : ∀ x y, T ![a, b, x + y] = T ![a, b, x] + T ![a, b, y] := fun x y => by
    rw [r3, l3, (ml3 T x y _ _ 0).1, l3, r3 a x b, l3 y, r3 a y b]
  have sm : ∀ (s : ℝ) x, T ![a, b, s • x] = s * T ![a, b, x] := fun s x => by
    rw [r3, l3, (ml3 T x 0 _ _ s).2, l3, r3 a x b]
  let F : (L → ℝ) →ₗ[ℝ] ℝ := { toFun := fun x => T ![a, b, x], map_add' := add, map_smul' := sm }
  have h : F w = ∑ u, w u * F (sgl u) := by
    conv_lhs => rw [vec_sum w]
    rw [map_sum]
    exact sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
  exact h

end lin

section field

variable [LamR]
variable {M N : ℕ} [NeZero M] {p : Par M N} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- the energy at a cube is smooth in the labels. -/
theorem enR_smooth (H : Hy p k gM cD Ce C₄ R) (q : Cube M) (m : ℕ) : ContDiffAt ℝ m (enR p (p.eh 0) q) 0 := by
  have h1 := en_hol H.B H.hE H.ee.le H.R0.le H.t1 H.t2 q
  have h2 := (LaP.hol_smooth Metric.isOpen_ball h1 m).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ m (fun v => mE 0 p.x₀ (Fv p (p.eh 0) v) q) (fun u : A0Var M => (((0 : A0Var M → ℝ) u : ℝ) : ℂ)) := by
    have e : (fun u : A0Var M => (((0 : A0Var M → ℝ) u : ℝ) : ℂ)) = 0 := funext fun _ => Complex.ofReal_zero
    rw [e]
    exact h2.contDiffAt (Metric.ball_mem_nhds _ H.R0)
  have h4 : ContDiff ℝ m fun x : A0Var M → ℝ => fun u => ((x u : ℝ) : ℂ) := contDiff_pi.2 fun u => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ u)
  have h5 := Complex.reCLM.contDiff.contDiffAt.comp (0 : A0Var M → ℝ) (h3.comp (0 : A0Var M → ℝ) h4.contDiffAt)
  exact h5.div_const _

theorem enR_zero (H : Hy p k gM cD Ce C₄ R) (q : Cube M) : enR p (p.eh 0) q 0 = 0 := by
  unfold enR
  have e : (fun u : A0Var M => (((0 : A0Var M → ℝ) u : ℝ) : ℂ)) = 0 := funext fun _ => Complex.ofReal_zero
  have h : mE 0 p.x₀ (Fv p (p.eh 0) (0 : A0Var M → ℂ)) q = 0 := by rw [Fv_zero H.B]; exact mE_vac H.B.hi q
  rw [e, h]; simp

theorem enR_nn (H : Hy p k gM cD Ce C₄ R) (q : Cube M) {x : A0Var M → ℝ} (hx : ∀ u, |x u| ≤ R) : 0 ≤ enR p (p.eh 0) q x :=
  div_nonneg (mE_nn H.B.hi (Fv_pt H.B H.ee.le H.R0.le H.t1 fun u => by rw [Complex.norm_real]; exact hx u).1 (Fv_real H.B H.ee.le H.R0.le H.t1 hx) q) (by positivity)

end field

section unit

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM cD Ce C₄ R : ℝ}

theorem Eu_sum (H : Hy P.p k gM cD Ce C₄ R) : Eu P = ∑ q, enR P.p (P.p.eh 0) q := funext fun x => by
  rw [Finset.sum_apply]
  exact sum_congr rfl fun q _ => congrFun (en0_eq H.ee q) x
theorem Eu_EuF (H : Hy P.p k gM cD Ce C₄ R) : Eu P = EuF P.p := by
  rw [Eu_sum H]; funext x; rw [Finset.sum_apply]; rfl

theorem Eu_smooth (H : Hy P.p k gM cD Ce C₄ R) (m : ℕ) : ContDiffAt ℝ m (Eu P) 0 := by
  rw [Eu_EuF H]
  exact ContDiffAt.sum fun q _ => enR_smooth H q m

theorem Eu_it (H : Hy P.p k gM cD Ce C₄ R) (m : ℕ) : iteratedFDeriv ℝ m (Eu P) 0 = ∑ q, iteratedFDeriv ℝ m (enR P.p (P.p.eh 0) q) 0 := by
  rw [Eu_sum H]
  exact iteratedFDeriv_sum_apply fun q _ => enR_smooth H q m

theorem Eu_zero (H : Hy P.p k gM cD Ce C₄ R) : Eu P 0 = 0 := by
  rw [Eu_sum H, Finset.sum_apply]
  exact sum_eq_zero fun q _ => enR_zero H q

theorem Eu_fd (H : Hy P.p k gM cD Ce C₄ R) : fderiv ℝ (Eu P) 0 = 0 := by
  refine IsLocalMin.fderiv_eq_zero ?_
  filter_upwards [ball_nhds (M := M) H.R0] with x hx
  rw [Eu_zero H, Eu_sum H, Finset.sum_apply]
  exact sum_nonneg fun q _ => enR_nn H q hx

/-- the second derivative is the form. -/
theorem Eu_two (H : Hy P.p k gM cD Ce C₄ R) (a b : A0Var M → ℝ) : iteratedFDeriv ℝ 2 (Eu P) 0 ![a, b] = a ⬝ᵥ (P.HsF *ᵥ b) := by
  rw [Eu_it H, ContinuousMultilinearMap.sum_apply]
  have h1 : ∀ q, iteratedFDeriv ℝ 2 (enR P.p (P.p.eh 0) q) 0 ![a, b] = ∑ u, ∑ v, dv2 (enR P.p (P.p.eh 0) q) u v * (a u * b v) := fun q => by
    rw [iteratedFDeriv_two_apply]
    exact bil_sum (fderiv ℝ (fderiv ℝ (enR P.p (P.p.eh 0) q)) 0) a b
  rw [sum_congr rfl fun q _ => h1 q, sum_comm]
  unfold dotProduct mulVec dotProduct
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  show _ = a u * (P.HsF u v * b v)
  rw [HsF_eq H.ee, ← sum_mul]; ring

omit [NeZero M] in
theorem cz_apply (z : Si M) (u : A0Var M) : cz z u = FlP.sum4 (Pi.single u 1) (z, HiggsIF.d01) := rfl

/-- the flux as a scalar product. -/
theorem cz_dot (z : Si M) (w : A0Var M → ℝ) : cz z ⬝ᵥ w = FlP.sum4 w (z, HiggsIF.d01) := by
  have h : ∀ i : A0Var M, ∑ u, (Pi.single u 1 : A0Var M → ℝ) i * w u = w i := fun i => by
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro u _ hu
      rw [Pi.single_eq_of_ne (Ne.symm hu), zero_mul]
    · intro h; exact absurd (mem_univ i) h
  unfold dotProduct
  simp only [cz_apply]
  unfold FlP.sum4
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, h]

/-- the linear part of the coefficient of order 4, and its minimiser. -/
def gz (P : RPar g) (z : Si M) : A0Var M → ℝ := fun u => iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, sgl u]
def ySt (P : RPar g) (z : Si M) : A0Var M → ℝ := (-(1 / 2) : ℝ) • (P.HsF⁻¹ *ᵥ gz P z)

theorem gz_dot (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) (w : A0Var M → ℝ) : iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, w] = w ⬝ᵥ gz P z :=
  tri_sum _ (three_symm_right (Eu_smooth H 3)) (three_symm_left (Eu_smooth H 3)) _ _ w

theorem Eu_three (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) : iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, vz P z] = 0 := by
  have h1 := deriv_flp (f := Eu P) ((ball_nhds H.R0).mono fun x hx => Eu_flp H hx) 3 ![vz P z, vz P z, vz P z]
  have e : (fun j => flp ((![vz P z, vz P z, vz P z] : Fin 3 → A0Var M → ℝ) j)) = fun j => (-1 : ℝ) • (![vz P z, vz P z, vz P z] : Fin 3 → A0Var M → ℝ) j := funext fun j => by
    fin_cases j <;> exact (vz_flp H z).trans (neg_one_smul ℝ _).symm
  rw [e, (iteratedFDeriv ℝ 3 (Eu P) 0).map_smul_univ (fun _ => (-1 : ℝ)), prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  linarith

theorem HsF_ySt (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) : P.HsF *ᵥ ySt P z = (-(1 / 2) : ℝ) • gz P z := by
  unfold ySt
  rw [mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (HsF_unit H)), one_mulVec]

theorem two_ySt (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) (w : A0Var M → ℝ) : iteratedFDeriv ℝ 2 (Eu P) 0 ![w, ySt P z] = -(1 / 2) * iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, w] := by
  rw [Eu_two H, HsF_ySt H, dotProduct_smul, smul_eq_mul, gz_dot H]

theorem two_vz (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) (w : A0Var M → ℝ) : iteratedFDeriv ℝ 2 (Eu P) 0 ![vz P z, w] = FlP.sum4 w (z, HiggsIF.d01) := by
  rw [two_symm (Eu_smooth H 2), Eu_two H, HsF_vz H, dotProduct_comm, cz_dot]

theorem Eu_two_nn (H : Hy P.p k gM cD Ce C₄ R) (a : A0Var M → ℝ) : 0 ≤ iteratedFDeriv ℝ 2 (Eu P) 0 ![a, a] := by
  rw [Eu_two H]
  exact (mul_nonneg (by positivity) (sum_nonneg fun u _ => mul_self_nonneg _)).trans (HsF_low H a)

theorem ySt_flux (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) : FlP.sum4 (ySt P z) (z, HiggsIF.d01) = 0 := by
  rw [← two_vz H, two_ySt H, Eu_three H, mul_zero]

/-- `Q4` in the derivatives. -/
theorem Q4_eq (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) (y : A0Var M → ℝ) : Q4 P z y =
    1 / 2 * iteratedFDeriv ℝ 2 (Eu P) 0 ![y, y] + 1 / 2 * iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, y] + 1 / 24 * iteratedFDeriv ℝ 4 (Eu P) 0 ![vz P z, vz P z, vz P z, vz P z] := by
  unfold Q4
  rw [Eu_two H]

/-- `ySt` is the minimiser. -/
theorem ySt_min (H : Hy P.p k gM cD Ce C₄ R) (z : Si M) (w : A0Var M → ℝ) : Q4 P z (ySt P z) ≤ Q4 P z w := by
  rw [Q4_eq H, Q4_eq H]
  set y := ySt P z with hy
  have h1 := exp2 (Eu_smooth H 3) y (w - y) 1
  rw [one_smul, add_sub_cancel] at h1
  have h2 := Eu_two_nn H (w - y)
  have h3 : iteratedFDeriv ℝ 2 (Eu P) 0 ![y, w - y] = -(1 / 2) * iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, w - y] := by
    rw [two_symm (Eu_smooth H 2)]; exact two_ySt H z _
  have h4 : iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, w - y] = iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, w] - iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, y] := by
    rw [gz_dot H, gz_dot H, gz_dot H, sub_dotProduct]
  rw [h3, h4] at h1
  linarith

/-- **the coefficient of order 4 at the minimiser**, for every parameter `κ` of the trial configuration. -/
theorem coefP (H : Hy P.p k gM cD Ce C₄ R) (hN : 0 < g.N) {s : ℝ} (hs : 0 ≤ s) (z : Si M) :
    12 * Q4 P z (ySt P z) ≤ -(g0 P.p s (FlP.sum4 (vz P z) (z, HiggsIF.d01)) / P.p.e₀ ^ 2) := by
  obtain ⟨K, δ, hδ, X⟩ := exp4_of (f := Eu P) (Eu_smooth H 5) (Eu_zero H) (Eu_fd H)
  obtain ⟨C, hC, hI⟩ := mainI H (vz P z) (ySt P z) hN (fun q => vz_inl H z q) hs z (ySt_flux H z)
  have he := H.he
  have hK := Kw_pos hN
  refine endL hδ X (vz P z) (ySt P z) (Eu_three H z) (by rw [two_vz H]; exact ySt_flux H z) (Q4_eq H z _).symm (fun w => by rw [← Q4_eq H]; exact ySt_min H z w)
    (b := 4 * Kw g.N / P.p.e₀ ^ 2) (by positivity) hC (hI.mono fun t ht => ?_)
  obtain ⟨w, r, a1, a2, a3, a4, a5⟩ := ht
  exact ⟨w, r, a1, a2, a3, by rw [two_vz H]; exact a4, by rw [Eu_EuF H]; exact a5⟩

end unit

end L7P

end

end PaperLean

end PartY

section PartD

/-! # Part D: the third derivative of the unit energy decays; the decay of the minimiser -/

set_option autoImplicit false

open Finset Filter Topology Matrix
open scoped BigOperators Classical Nat

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open FoP LhP NewLeanP5 NGloc L7V

section cube

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- the third derivative at a cube on the diagonal. -/
def c3q (P : RPar g) (q : Cube M) (x : A0Var M → ℝ) : ℝ := iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![x, x, x]

/-- the energy without its second order part. -/
def dsq (P : RPar g) (q : Cube M) (s : ℝ) (x : A0Var M → ℝ) : ℝ := enR P.p (P.p.eh 0) q (s • x) - qdR P.p (P.p.eh 0) q (s • x)

theorem enR_fd (H : Hy P.p k gM cD Ce C₄ R) (q : Cube M) : fderiv ℝ (enR P.p (P.p.eh 0) q) 0 = 0 := by
  refine IsLocalMin.fderiv_eq_zero ?_
  filter_upwards [ball_nhds (M := M) H.R0] with x hx
  rw [enR_zero H]
  exact enR_nn H q hx

/-- the third derivative as a limit. -/
theorem c3_lim (H : Hy P.p k gM cD Ce C₄ R) (q : Cube M) (x : A0Var M → ℝ) : Tendsto (fun s : ℝ => dsq P q s x / s ^ 3) (𝓝[>] 0) (𝓝 (c3q P q x / 6)) := by
  obtain ⟨K, δ, hK, hδ, hT⟩ := tayN (n := 3) (f := enR P.p (P.p.eh 0) q) (p := 0) (enR_smooth H q 4)
  have key : ∀ᶠ s : ℝ in 𝓝[>] 0, |dsq P q s x / s ^ 3 - c3q P q x / 6| ≤ K * ‖x‖ ^ 4 * s := by
    filter_upwards [pos_ev, small_ev ‖x‖ hδ] with s s0 s1
    have n1 : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg s0.le]
    have h2 := hT (s • x) (by rw [n1]; exact s1)
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, enR_zero H, enR_fd H, ContinuousLinearMap.zero_apply, smul_zero, Real.norm_eq_abs, smul_eq_mul] at h2
    rw [c2 (s • x), c3 (s • x)] at h2
    have e2 : iteratedFDeriv ℝ 2 (enR P.p (P.p.eh 0) q) 0 ![s • x, s • x] = 2 * qdR P.p (P.p.eh 0) q (s • x) := by
      rw [iteratedFDeriv_two_apply, qdR_fd]
      show fderiv ℝ (fderiv ℝ (enR P.p (P.p.eh 0) q)) 0 (s • x) (s • x) = _
      ring
    have e3 : iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![s • x, s • x, s • x] = s ^ 3 * c3q P q x := by
      have h := (iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0).map_smul_univ (fun _ => s) (fun _ => x)
      rw [prod_const, card_univ, Fintype.card_fin, smul_eq_mul, c3 x, c3 (s • x)] at h
      exact h
    rw [e2, e3, n1] at h2
    simp only [Nat.factorial] at h2
    push_cast at h2
    have e4 : dsq P q s x / s ^ 3 - c3q P q x / 6 = (dsq P q s x - s ^ 3 * c3q P q x / 6) / s ^ 3 := by
      have := s0.ne'
      field_simp
    rw [e4, abs_div, abs_of_pos (by positivity : 0 < s ^ 3), div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (congrArg abs ?_)) (h2.trans (le_of_eq (by ring)))
    unfold dsq
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun s : ℝ => K * ‖x‖ ^ 4 * s) (𝓝[>] 0) (𝓝 (K * ‖x‖ ^ 4 * 0)) := ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at lim
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) key lim

/-- the size of the terms of third order at one cube. -/
def K3 (P : RPar g) (Ce R : ℝ) : ℝ := 4 * (8 / R) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) / P.p.e₀ ^ 2

/-- one label changes the remainder at a far cube very little. -/
theorem dsq_move (H : Hy P.p k gM cD Ce C₄ R) (q : Cube M) (a : A0Var M) {y : A0Var M → ℝ} (hy : ∀ u, |y u| ≤ 2) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ R / 16) :
    |dsq P q s (y + sgl a) - dsq P q s y| ≤ s ^ 3 * (2 * K3 P Ce R * Real.exp (-gM * ((dT q (own a) : ℝ) - 1))) := by
  have hg := H.B.hg
  have hR := H.R0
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
  let v' : S.Om → A0Var M → ℝ := fun ω => s • v ω
  have hv' : ∀ (u : A0Var M) (x : Si (side M g.N)), prj g.N 0 x = own u → S.NB x (fun ω => (v' ω u : ℂ)) (4 * s) := fun u x hx => by
    refine (((hv u x hx).const_mul (s : ℂ)).congr fun ω => ?_).mono (le_of_eq ?_)
    · show ((s * v ω u : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul]
    · rw [Complex.norm_real, Real.norm_of_nonneg s0.le]; ring
  obtain ⟨x, hx1, hx2⟩ : ∃ x : Si (side M g.N), up M g.N x = q ∧ prj g.N 0 x = (q : Si (side M 0)) := by
    obtain ⟨x, hx⟩ := up_ex (N := g.N) q
    exact ⟨x, hx, (ShQ.up_prj (Nat.zero_le _) x).trans hx⟩
  have hTV : 2 * (R / (8 * s)) * (4 * s) = R := by field_simp; ring
  have h1 := (tay_main H.B H.hE H.he hS H.ee.le (V := 4 * s) (T := R / (8 * s)) (by positivity) (by rw [le_div_iff₀ (by positivity)]; linarith) (by rw [hTV]; exact H.t1) (by rw [hTV]; exact H.t2) hv' (q := q) hx2).1
  have h2 := one_sw S i₀ hun h1 (fun _ => false) (fun _ => true)
  have g1 : v (fun _ => false) = y := funext fun u => by
    exact (congrArg (fun r : ℝ => y u + r) (if_neg Bool.false_ne_true)).trans (add_zero _)
  have g2 : v (fun _ => true) = y + sgl a := funext fun u => by
    exact congrArg (fun r : ℝ => y u + r) (if_pos rfl)
  have g1' : v' (fun _ => false) = s • y := congrArg (fun w => s • w) g1
  have g2' : v' (fun _ => true) = s • (y + sgl a) := congrArg (fun w => s • w) g2
  have h5 : S.wt x univ = Real.exp (gM * XA g A x) := by
    refine (sA_wt (g := g) (A := A) (a := 1) (ρ := gM) (ha := le_rfl) (hρ := hg.le) x).trans ?_
    rw [one_pow, one_mul]
  have h6 : (dT q (own a) : ℝ) - 1 ≤ XA g A x := by
    rcases Nat.eq_zero_or_pos (dT q (own a)) with h | h
    · rw [h]; have := XA_nn (g := g) (A := A) x; push_cast; linarith
    · have h7 := XA_far (g := g) (A := A) (singleton_nonempty _) hx1 (d := dT q (own a) - 1) fun q' hq' => by
        rw [mem_singleton.1 hq']; omega
      rwa [Nat.cast_sub h, Nat.cast_one] at h7
  have hB : 2 * (4 * (1 / (R / (8 * s))) ^ 3 * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) / P.p.e₀ ^ 2) = s ^ 3 * (2 * K3 P Ce R) := by
    unfold K3
    rw [show 1 / (R / (8 * s)) = s * (8 / R) by field_simp, mul_pow]; ring
  have h8 : ‖((dsq P q s (y + sgl a) - dsq P q s y : ℝ) : ℂ)‖ * S.wt x univ ≤ s ^ 3 * (2 * K3 P Ce R) := by
    rw [Complex.ofReal_sub, ← hB]
    refine le_trans (le_of_eq ?_) h2
    rw [g1', g2']
    rfl
  rw [h5, Complex.norm_real, Real.norm_eq_abs] at h8
  have h9 : Real.exp (gM * ((dT q (own a) : ℝ) - 1)) ≤ Real.exp (gM * XA g A x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h6 hg.le)
  have h10 := (mul_le_mul_of_nonneg_left h9 (abs_nonneg _)).trans h8
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h10

/-- one label changes the third derivative at a far cube very little. -/
theorem c3_move (H : Hy P.p k gM cD Ce C₄ R) (q : Cube M) (a : A0Var M) {y : A0Var M → ℝ} (hy : ∀ u, |y u| ≤ 2) :
    |c3q P q (y + sgl a) - c3q P q y| ≤ 12 * K3 P Ce R * Real.exp gM * Real.exp (-gM * (dT q (own a) : ℝ)) := by
  have l1 := ((c3_lim H q (y + sgl a)).sub (c3_lim H q y)).abs
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, |dsq P q s (y + sgl a) / s ^ 3 - dsq P q s y / s ^ 3| ≤ 2 * K3 P Ce R * Real.exp (-gM * ((dT q (own a) : ℝ) - 1)) := by
    have hR := H.R0
    filter_upwards [pos_ev, small_ev 1 (show 0 < R / 16 by positivity)] with s s0 s1
    have h2 := dsq_move H q a hy s0 (by linarith)
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < s ^ 3), div_le_iff₀ (by positivity)]
    linarith
  have h3 := le_of_tendsto l1 h1
  have e : Real.exp (-gM * ((dT q (own a) : ℝ) - 1)) = Real.exp gM * Real.exp (-gM * (dT q (own a) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num)] at h3
  linarith

theorem c3_zero (q : Cube M) : c3q P q 0 = 0 := by
  have h := (iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0).map_smul_univ (fun _ => (0 : ℝ)) (fun _ => (0 : A0Var M → ℝ))
  rw [prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  simp only [smul_zero] at h
  rw [c3 (0 : A0Var M → ℝ)] at h
  unfold c3q
  rw [h]; norm_num

theorem sgl_le1 (u v : A0Var M) : |sgl u v| ≤ 1 := by rw [sgl_app]; split_ifs <;> norm_num

/-- polarisation of a symmetric trilinear map. -/
theorem polar3 {f : (A0Var M → ℝ) → ℝ} (hf : ContDiffAt ℝ 3 f 0) (a b u : A0Var M → ℝ) (C3 : (A0Var M → ℝ) → ℝ) (hC : ∀ x, C3 x = iteratedFDeriv ℝ 3 f 0 ![x, x, x]) :
    6 * iteratedFDeriv ℝ 3 f 0 ![a, b, u] = (C3 (a + b + u) - C3 (a + b)) - (C3 (a + u) - C3 a) - (C3 (b + u) - C3 b) + C3 u := by
  have e := fun x h => exp3 hf x h 1
  simp only [one_smul, one_pow, one_mul, mul_one] at e
  have l3 : ∀ a b c, iteratedFDeriv ℝ 3 f 0 ![a, b, c] = iteratedFDeriv ℝ 3 f 0 ![b, a, c] := three_symm_left hf
  have r3 : ∀ a b c, iteratedFDeriv ℝ 3 f 0 ![a, b, c] = iteratedFDeriv ℝ 3 f 0 ![a, c, b] := three_symm_right hf
  have A1 : ∀ c d, iteratedFDeriv ℝ 3 f 0 ![a + b, c, d] = iteratedFDeriv ℝ 3 f 0 ![a, c, d] + iteratedFDeriv ℝ 3 f 0 ![b, c, d] := fun c d => (ml3 _ a b c d 0).1
  rw [hC, hC, hC, hC, hC, hC, hC, e (a + b) u, e a u, e b u, A1 (a + b) u, l3 a (a + b), l3 b (a + b), A1 a u, A1 b u, A1 u u, l3 b a u]
  ring

/-- the entries of the third derivative at a cube. -/
theorem ent3 (H : Hy P.p k gM cD Ce C₄ R) (q : Cube M) (a b u : A0Var M) :
    |iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![sgl a, sgl b, sgl u]| ≤ 8 * K3 P Ce R * Real.exp gM * Real.exp (-gM * (dT q (own u) : ℝ)) := by
  have h := polar3 (enR_smooth H q 3) (sgl a) (sgl b) (sgl u) (c3q P q) fun _ => rfl
  have b1 := c3_move H q u (y := sgl a + sgl b) fun v => (abs_add_le _ _).trans (by linarith [sgl_le1 a v, sgl_le1 b v])
  have b2 := c3_move H q u (y := sgl a) (sgl_le a)
  have b3 := c3_move H q u (y := sgl b) (sgl_le b)
  have b4 := c3_move H q u (y := 0) fun v => by rw [Pi.zero_apply, abs_zero]; norm_num
  rw [zero_add, c3_zero, sub_zero] at b4
  have h1 : |6 * iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![sgl a, sgl b, sgl u]| ≤ 4 * (12 * K3 P Ce R * Real.exp gM * Real.exp (-gM * (dT q (own u) : ℝ))) := by
    rw [h]
    refine (abs_add_le _ _).trans ?_
    have c1 := abs_sub (c3q P q (sgl a + sgl b + sgl u) - c3q P q (sgl a + sgl b) - (c3q P q (sgl a + sgl u) - c3q P q (sgl a))) (c3q P q (sgl b + sgl u) - c3q P q (sgl b))
    have c2 := abs_sub (c3q P q (sgl a + sgl b + sgl u) - c3q P q (sgl a + sgl b)) (c3q P q (sgl a + sgl u) - c3q P q (sgl a))
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h1
  linarith

theorem K3_nn (H : Hy P.p k gM cD Ce C₄ R) : 0 ≤ K3 P Ce R := by have := H.Ce0; have := H.R0; unfold K3; positivity

/-- the entries decay in all three labels. -/
theorem ent3' (H : Hy P.p k gM cD Ce C₄ R) (q : Cube M) (a b u : A0Var M) :
    |iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![sgl a, sgl b, sgl u]| ≤
      8 * K3 P Ce R * Real.exp gM * (Real.exp (-(gM / 3) * (dT q (own a) : ℝ)) * Real.exp (-(gM / 3) * (dT q (own b) : ℝ)) * Real.exp (-(gM / 3) * (dT q (own u) : ℝ))) := by
  have hg := H.B.hg
  have l3 : ∀ a b c, iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![a, b, c] = iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![b, a, c] := three_symm_left (enR_smooth H q 3)
  have r3 : ∀ a b c, iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![a, b, c] = iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![a, c, b] := three_symm_right (enR_smooth H q 3)
  have h1 := ent3 H q a b u
  have h2 := ent3 H q a u b
  have h3 := ent3 H q u b a
  rw [r3 (sgl a) (sgl u)] at h2
  rw [r3 (sgl u), l3 (sgl u), r3 (sgl a) (sgl u)] at h3
  have hA : 0 ≤ 8 * K3 P Ce R * Real.exp gM := by have := K3_nn H; positivity
  have d1 : (0 : ℝ) ≤ dT q (own a) := Nat.cast_nonneg _
  have d2 : (0 : ℝ) ≤ dT q (own b) := Nat.cast_nonneg _
  have d3 : (0 : ℝ) ≤ dT q (own u) := Nat.cast_nonneg _
  generalize (dT q (own a) : ℝ) = x1 at *
  generalize (dT q (own b) : ℝ) = x2 at *
  generalize (dT q (own u) : ℝ) = x3 at *
  generalize |iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![sgl a, sgl b, sgl u]| = X at *
  generalize 8 * K3 P Ce R * Real.exp gM = A at *
  rw [← Real.exp_add, ← Real.exp_add]
  rcases le_total x1 x2 with h | h <;> rcases le_total x2 x3 with h' | h' <;> rcases le_total x1 x3 with h'' | h''
  · exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)
  · exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)
  · exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)
  · exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)
  · exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)
  · exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)
  · exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)
  · exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)

end cube

end L7P

end

end PaperLean

end PartD

section PartF

/-! # Part F: the decay of the minimiser, the constants, `L7T` -/

set_option autoImplicit false

open Finset Filter Topology Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

attribute [local implicit_reducible] side

open FoP LhP NewLeanP5 NGloc L7V
open RecB.GenPK80.GTiIface (dVar)

section dec

variable {M : ℕ} [NeZero M]

/-- a sum of two exponentials over the labels. -/
theorem conv {L : Type} [Fintype L] {cb : L → Cube M} {n₀ : ℕ} (hn : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {ν : ℝ} (hν : 0 < ν) (x z : Cube M) :
    ∑ l, Real.exp (-(2 * ν) * (dT x (cb l) : ℝ)) * Real.exp (-(2 * ν) * (dT (cb l) z : ℝ)) ≤ Real.exp (-ν * (dT x z : ℝ)) * (n₀ * ToP.Ssh ν) := by
  have h1 := ToP.labels (MiP.cubesT (n := M)) (cb := cb) (n₀ := n₀) (fun q => by convert hn q) hν x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : (dT x z : ℝ) ≤ dT x (cb l) + dT (cb l) z := by exact_mod_cast MiP.dT_tri x (cb l) z
  have h3 : (0 : ℝ) ≤ dT (cb l) z := Nat.cast_nonneg _
  nlinarith

theorem cube_one (q : Cube M) : (univ.filter fun u : Cube M => u = q).card ≤ 1 := by
  rw [filter_eq', if_pos (mem_univ q), card_singleton]

theorem dT_dVar (u v : A0Var M) : dT (own u) (own v) ≤ dVar u v := by
  refine Finset.sup_le fun i _ => ?_
  exact single_le_sum (f := fun k : Fin 3 => cd (own u k) (own v k)) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- `(z, b)` : the bonds of the plaquette. -/
theorem flux_le {B ν : ℝ} (hν : 0 ≤ ν) (z : Si M) (x : Cube M) (f : A0Var M → ℝ) (hB : 0 ≤ B) (h : ∀ u', |f u'| ≤ B * Real.exp (-ν * (dT x (own u') : ℝ))) :
    |FlP.sum4 f (z, HiggsIF.d01)| ≤ 4 * B * Real.exp ν * Real.exp (-ν * (dT x z : ℝ)) := by
  have k : ∀ (y : Si M) (μ : Fin 3), dT y z ≤ 1 → |f (Sum.inr (y, μ))| ≤ B * Real.exp ν * Real.exp (-ν * (dT x z : ℝ)) := fun y μ hy => by
    refine (h _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
    have h2 : (dT x z : ℝ) ≤ dT x y + 1 := by exact_mod_cast (MiP.dT_tri x y z).trans (Nat.add_le_add_left hy _)
    show -ν * (dT x y : ℝ) ≤ _
    nlinarith
  have t0 : dT z z ≤ 1 := by rw [VaP.dT_self]; norm_num
  have t1 : ∀ μ, dT (z + ev M μ) z ≤ 1 := fun μ => by rw [MiP.dT_comm]; exact MiP.dT_ev1 _ _
  unfold FlP.sum4
  have a1 := k z HiggsIF.d01.1.1 t0
  have a2 := k (z + ev M HiggsIF.d01.1.1) HiggsIF.d01.1.2 (t1 _)
  have a3 := k (z + ev M HiggsIF.d01.1.2) HiggsIF.d01.1.1 (t1 _)
  have a4 := k z HiggsIF.d01.1.2 t0
  refine (abs_sub _ _).trans ?_
  have b1 := abs_sub (f (Sum.inr (z, HiggsIF.d01.1.1)) + f (Sum.inr (z + ev M HiggsIF.d01.1.1, HiggsIF.d01.1.2))) (f (Sum.inr (z + ev M HiggsIF.d01.1.2, HiggsIF.d01.1.1)))
  have b2 := abs_add_le (f (Sum.inr (z, HiggsIF.d01.1.1))) (f (Sum.inr (z + ev M HiggsIF.d01.1.1, HiggsIF.d01.1.2)))
  linarith

theorem exp_le_rate {A a b d : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d) (h : b ≤ a) : A * Real.exp (-a * d) ≤ A * Real.exp (-b * d) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA

end dec

section unit

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM cD Ce C₄ R : ℝ}

/-- the decay of the response. -/
theorem vz_le {Cf : ℝ} (hC : 1 ≤ Cf) (hinv : ∀ u v, |P.HsF⁻¹ u v| ≤ Cf * Real.exp (-(1 / Cf) * (dVar u v : ℝ))) (z : Si M) (a : A0Var M) :
    |vz P z a| ≤ 12 * Cf * Real.exp (-(1 / Cf) * (dT (own a) z : ℝ)) := by
  have hC0 : 0 < Cf := by linarith
  have e : vz P z a = FlP.sum4 (fun u' => P.HsF⁻¹ a u') (z, HiggsIF.d01) := by
    rw [← cz_dot, dotProduct_comm]; rfl
  rw [e]
  have h1 := flux_le (ν := 1 / Cf) (by positivity) z (own a) (fun u' => P.HsF⁻¹ a u') hC0.le fun u' => by
    refine (hinv a u').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le)
    have h2 : (dT (own a) (own u') : ℝ) ≤ dVar a u' := by exact_mod_cast dT_dVar a u'
    have h3 : 0 ≤ 1 / Cf := by positivity
    nlinarith
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have h4 : Real.exp (1 / Cf) ≤ 3 := by
    refine (Real.exp_le_exp.2 ((div_le_one hC0).2 hC)).trans ?_
    have := Real.exp_one_lt_d9
    linarith
  nlinarith

/-- the linear part of the coefficient of order 4 decays. -/
theorem gz_le (H : Hy P.p k gM cD Ce C₄ R) {Cf ν Vb : ℝ} (hν : 0 < ν) (hν1 : 2 * ν ≤ gM / 3) (hν2 : 2 * ν ≤ 1 / Cf) (hV : 0 ≤ Vb) (z : Si M) (hv : ∀ a, |vz P z a| ≤ Vb * Real.exp (-(1 / Cf) * (dT (own a) z : ℝ))) (u : A0Var M) :
    |gz P z u| ≤ 8 * K3 P Ce R * Real.exp gM * (Vb * (4 * ToP.Ssh ν)) ^ 2 * ToP.Ssh ν * Real.exp (-ν * (dT (own u) z : ℝ)) := by
  have hA : 0 ≤ 8 * K3 P Ce R * Real.exp gM := by have := K3_nn H; positivity
  have hS := ToP.Ssh_nonneg ν
  set A := 8 * K3 P Ce R * Real.exp gM with hAd
  -- the sum over the labels at one cube
  have s1 : ∀ q : Cube M, ∑ a, |vz P z a| * Real.exp (-(gM / 3) * (dT q (own a) : ℝ)) ≤ Vb * (4 * ToP.Ssh ν) * Real.exp (-ν * (dT q z : ℝ)) := fun q => by
    have h1 := conv (M := M) (cb := (own : A0Var M → Cube M)) (n₀ := 4) (fun q => own_card' q) hν q z
    have h2 : ∑ a, |vz P z a| * Real.exp (-(gM / 3) * (dT q (own a) : ℝ)) ≤ ∑ a : A0Var M, Vb * (Real.exp (-(2 * ν) * (dT q (own a) : ℝ)) * Real.exp (-(2 * ν) * (dT (own a) z : ℝ))) := sum_le_sum fun a _ => by
      have g1 := (hv a).trans (exp_le_rate hV (Nat.cast_nonneg (dT (own a) z)) hν2)
      have g2 := exp_le_rate zero_le_one (Nat.cast_nonneg (dT q (own a))) hν1
      rw [one_mul, one_mul] at g2
      have g3 := mul_le_mul g1 g2 (Real.exp_nonneg _) (mul_nonneg hV (Real.exp_nonneg _))
      linarith
    refine h2.trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h1 hV).trans (le_of_eq ?_)
    push_cast; ring
  -- one cube
  have s2 : ∀ q : Cube M, |iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![vz P z, vz P z, sgl u]| ≤
      A * (Vb * (4 * ToP.Ssh ν)) ^ 2 * (Real.exp (-(2 * ν) * (dT (own u) q : ℝ)) * Real.exp (-(2 * ν) * (dT q z : ℝ))) := fun q => by
    set T := iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 with hT
    have l3 : ∀ a b c, T ![a, b, c] = T ![b, a, c] := three_symm_left (enR_smooth H q 3)
    have r3 : ∀ a b c, T ![a, b, c] = T ![a, c, b] := three_symm_right (enR_smooth H q 3)
    have e1 : T ![vz P z, vz P z, sgl u] = ∑ b, vz P z b * ∑ a, vz P z a * T ![sgl a, sgl b, sgl u] := by
      rw [r3, tri_sum T r3 l3 (vz P z) (sgl u) (vz P z)]
      refine sum_congr rfl fun b _ => ?_
      rw [l3, r3, tri_sum T r3 l3 (sgl u) (sgl b) (vz P z)]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [r3 (sgl u), l3 (sgl u), r3 (sgl a)]
    set X : A0Var M → ℝ := fun a => Real.exp (-(gM / 3) * (dT q (own a) : ℝ)) with hX
    have X0 : ∀ a, 0 ≤ X a := fun a => Real.exp_nonneg _
    have b1 : |T ![vz P z, vz P z, sgl u]| ≤ ∑ b, |vz P z b| * ∑ a, |vz P z a| * (A * (X a * X b * X u)) := by
      rw [e1]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)) (abs_nonneg _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ent3' H q a b u) (abs_nonneg _)
    have e2 : ∑ b, |vz P z b| * ∑ a, |vz P z a| * (A * (X a * X b * X u)) = A * X u * (∑ a, |vz P z a| * X a) ^ 2 := by
      rw [pow_two, sum_mul, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun a _ => by ring
    rw [e2] at b1
    have b2 : (∑ a, |vz P z a| * X a) ^ 2 ≤ (Vb * (4 * ToP.Ssh ν) * Real.exp (-ν * (dT q z : ℝ))) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (X0 a)) (s1 q) 2
    have b3 : Real.exp (-ν * (dT q z : ℝ)) ^ 2 = Real.exp (-(2 * ν) * (dT q z : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, b3] at b2
    have b4 := exp_le_rate zero_le_one (Nat.cast_nonneg (dT q (own u))) hν1
    rw [one_mul, one_mul, MiP.dT_comm q (own u)] at b4
    have b5 : X u ≤ Real.exp (-(2 * ν) * (dT (own u) q : ℝ)) := by
      show Real.exp (-(gM / 3) * (dT q (own u) : ℝ)) ≤ _
      rw [MiP.dT_comm q (own u)]; exact b4
    refine b1.trans ((mul_le_mul_of_nonneg_left b2 (mul_nonneg hA (X0 u))).trans ?_)
    have b6 := mul_le_mul_of_nonneg_left b5 (show 0 ≤ A * ((Vb * (4 * ToP.Ssh ν)) ^ 2 * Real.exp (-(2 * ν) * (dT q z : ℝ))) by positivity)
    linarith
  -- the sum over the cubes
  have e0 : gz P z u = ∑ q, iteratedFDeriv ℝ 3 (enR P.p (P.p.eh 0) q) 0 ![vz P z, vz P z, sgl u] := by
    unfold gz
    rw [Eu_it H, ContinuousMultilinearMap.sum_apply]
  rw [e0]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => s2 q).trans ?_)
  rw [← mul_sum]
  have h3 := conv (M := M) (cb := fun q : Cube M => q) (n₀ := 1) (fun q => cube_one q) hν (own u) z
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  push_cast; ring

/-- **the minimiser decays.** -/
theorem ySt_le {Cf ν G : ℝ} (hν : 0 < ν) (hν2 : ν ≤ 1 / Cf) (hC : 0 ≤ Cf) (hG : 0 ≤ G) (hinv : ∀ u v, |P.HsF⁻¹ u v| ≤ Cf * Real.exp (-(1 / Cf) * (dVar u v : ℝ))) (z : Si M) (hg : ∀ u, |gz P z u| ≤ G * Real.exp (-ν * (dT (own u) z : ℝ))) (u : A0Var M) :
    |ySt P z u| ≤ Cf * G * (2 * ToP.Ssh (ν / 2)) * Real.exp (-(ν / 2) * (dT (own u) z : ℝ)) := by
  have e : ySt P z u = -(1 / 2) * ∑ u', P.HsF⁻¹ u u' * gz P z u' := rfl
  rw [e, abs_mul, show |(-(1 / 2) : ℝ)| = 1 / 2 by rw [abs_neg]; norm_num]
  have h1 : |∑ u', P.HsF⁻¹ u u' * gz P z u'| ≤ ∑ u' : A0Var M, Cf * G * (Real.exp (-(2 * (ν / 2)) * (dT (own u) (own u') : ℝ)) * Real.exp (-(2 * (ν / 2)) * (dT (own u') z : ℝ))) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u' _ => ?_)
    rw [abs_mul]
    have a1 : |P.HsF⁻¹ u u'| ≤ Cf * Real.exp (-ν * (dT (own u) (own u') : ℝ)) := by
      refine (hinv u u').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      have h2 : (dT (own u) (own u') : ℝ) ≤ dVar u u' := by exact_mod_cast dT_dVar u u'
      have h3 : (0 : ℝ) ≤ dT (own u) (own u') := Nat.cast_nonneg _
      nlinarith
    have a2 := mul_le_mul a1 (hg u') (abs_nonneg _) (mul_nonneg hC (Real.exp_nonneg _))
    rw [show 2 * (ν / 2) = ν by ring]
    linarith
  have h2 := conv (M := M) (cb := (own : A0Var M → Cube M)) (n₀ := 4) (fun q => own_card' q) (show 0 < ν / 2 by positivity) (own u) z
  rw [← mul_sum] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hG))
  push_cast at h3
  linarith

/-- the flux of the response is at least `1/Cf`. -/
theorem flux_low (H : Hy P.p k gM cD Ce C₄ R) {Cf : ℝ} (hC : 1 ≤ Cf) (hceil : ∀ y : A0Var M → ℝ, y ⬝ᵥ (P.HsF *ᵥ y) ≤ Cf * (y ⬝ᵥ y)) (hM : Even M) (z : Si M) : 1 / Cf ≤ FlP.sum4 (vz P z) (z, HiggsIF.d01) := by
  have hC0 : 0 < Cf := by linarith
  -- one entry of the flux vector
  have hM1 : 1 < M := by
    have h0 := NeZero.ne M
    obtain ⟨m, hm⟩ := hM
    omega
  haveI : Fact (1 < M) := ⟨hM1⟩
  have he : z + ev M (0 : Fin 3) ≠ z := fun h => by
    have h1 : HiggsIF.unitVec (ZMod M) (0 : Fin 3) = 0 := add_eq_left.1 h
    have h2 : (HiggsIF.unitVec (ZMod M) (0 : Fin 3)) 0 = 1 := by simp [HiggsIF.unitVec]
    rw [h1] at h2
    exact zero_ne_one h2
  have c1 : cz z (Sum.inr (z, 1)) = -1 := by
    rw [cz_apply]
    unfold FlP.sum4
    show (Pi.single (Sum.inr (z, 1)) 1 : A0Var M → ℝ) (Sum.inr (z, 0)) + (Pi.single (Sum.inr (z, 1)) 1 : A0Var M → ℝ) (Sum.inr (z + ev M 0, 1)) - (Pi.single (Sum.inr (z, 1)) 1 : A0Var M → ℝ) (Sum.inr (z + ev M 1, 0)) -
      (Pi.single (Sum.inr (z, 1)) 1 : A0Var M → ℝ) (Sum.inr (z, 1)) = -1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by simp), Pi.single_eq_of_ne (by simpa using he), Pi.single_eq_of_ne (by simp)]
    norm_num
  have c2 : 1 ≤ cz z ⬝ᵥ cz z := by
    have h := single_le_sum (f := fun u => cz z u * cz z u) (fun u _ => mul_self_nonneg _) (mem_univ (Sum.inr (z, 1)))
    simp only [c1] at h
    unfold dotProduct
    linarith
  -- the Schwarz inequality of the form
  have d1 := (mul_nonneg (by positivity : 0 ≤ lamLo * P.p.xh 0 ^ 2 / 150) (sum_nonneg fun u _ => mul_self_nonneg _)).trans (HsF_low H (vz P z - (1 / Cf) • cz z))
  have d2 : (vz P z - (1 / Cf) • cz z) ⬝ᵥ (P.HsF *ᵥ (vz P z - (1 / Cf) • cz z)) = FlP.sum4 (vz P z) (z, HiggsIF.d01) - 2 / Cf * (cz z ⬝ᵥ cz z) + (1 / Cf) ^ 2 * (cz z ⬝ᵥ (P.HsF *ᵥ cz z)) := by
    have e1 : vz P z ⬝ᵥ (P.HsF *ᵥ cz z) = cz z ⬝ᵥ cz z := by
      have h := two_symm (Eu_smooth H 2) (vz P z) (cz z)
      rw [Eu_two H, Eu_two H, HsF_vz H] at h
      exact h
    rw [mulVec_sub, mulVec_smul, HsF_vz H, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, e1, ← cz_dot, dotProduct_comm (vz P z)]
    simp only [smul_eq_mul]
    ring
  rw [d2] at d1
  have d3 := mul_le_mul_of_nonneg_left (hceil (cz z)) (show 0 ≤ (1 / Cf) ^ 2 by positivity)
  have d4 : (1 / Cf) ^ 2 * (Cf * (cz z ⬝ᵥ cz z)) = 1 / Cf * (cz z ⬝ᵥ cz z) := by field_simp
  rw [d4] at d3
  have d5 : 1 / Cf * 1 ≤ 1 / Cf * (cz z ⬝ᵥ cz z) := mul_le_mul_of_nonneg_left c2 (by positivity)
  have d6 : 2 / Cf * (cz z ⬝ᵥ cz z) = 2 * (1 / Cf * (cz z ⬝ᵥ cz z)) := by ring
  linarith

/-- the gain with the best `κ`, in the units of the labels. -/
theorem gain_eq (p : Par M κ) (he : 0 < p.e₀) (hx : 0 < p.x₀) (J : ℝ) : ∃ s : ℝ, 0 ≤ s ∧ g0 p s J / p.e₀ ^ 2 = p.xh 0 ^ 2 * p.eh 0 ^ 2 * J ^ 4 / (102400 * (384 + 131072 * lamR * p.xh 0 ^ 2)) := by
  set n : ℝ := 5 ^ κ with hn
  have hn0 : 0 < n := by positivity
  set δ₀ := p.xh 0 with hδ
  set E := p.eh 0 with hE
  have hx0 : p.x₀ = δ₀ / n := by rw [hδ]; unfold Par.xh; rw [Nat.sub_zero, hn]; field_simp
  have hE2 : E ^ 2 = p.e₀ ^ 2 * n := by
    rw [hE]; unfold Par.eh
    rw [mul_pow, ← pow_mul, mul_comm (κ - 0) 2, pow_mul, Real.sq_sqrt (by norm_num), Nat.sub_zero]
  have hE0 : 0 < E := by rw [hE]; unfold Par.eh; positivity
  have hδ0 : 0 < δ₀ := by rw [hδ]; unfold Par.xh; positivity
  have h125 : (125 : ℝ) ^ κ = n ^ 3 := by rw [hn, ← pow_mul, mul_comm κ 3, pow_mul]; norm_num
  have heps : epl p = E / n := by
    unfold epl
    rw [Nat.sub_zero, one_div, inv_pow, ← hn, ← div_eq_mul_inv]
  have hl : (0 : ℝ) < lamR := LamR.pos
  have hD : 0 < 384 + 131072 * lamR * δ₀ ^ 2 := by positivity
  refine ⟨δ₀ * E ^ 2 * J ^ 2 / (320 * (n * (384 + 131072 * lamR * δ₀ ^ 2))), by positivity, ?_⟩
  unfold g0 Agn
  rw [heps, hx0, h125, ← hn, show p.e₀ ^ 2 = E ^ 2 / n by rw [hE2]; field_simp]
  field_simp
  ring

end unit

end L7P

end

end PaperLean

end PartF

section PartZ

/-! # Part Z: the constants, `L7T` -/

set_option autoImplicit false

open Finset Filter Topology Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace L7P

open FoP LhP NewLeanP5 NGloc L7V
open RecB.GenPK80.GTiIface (dVar)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM cD Ce C₄ : ℝ}

/-- the terms of third order are of the size `E₀`. -/
theorem K3_num (he : 0 < P.p.e₀) {δ₀ : ℝ} (hd : 0 < δ₀) : K3 P Ce (δ₀ / 3 / P.p.eh 0) = P.p.eh 0 * (55296 * Ce / δ₀ ^ 3) := by
  have hee : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  have h1 := e_sq (P := P) he
  unfold K3
  rw [mul_div_assoc, mul_div_assoc, h1]
  field_simp
  ring

/-- the rate of the decay, the constant of the bound of the minimiser, the constant of the gain. -/
def nu (gM Cf : ℝ) : ℝ := min (gM / 3) (1 / Cf) / 2
def Yc (gM Ce Cf δ₀ : ℝ) : ℝ :=
  Cf * (8 * (55296 * Ce / δ₀ ^ 3) * Real.exp gM * (12 * Cf * (4 * ToP.Ssh (nu gM Cf))) ^ 2 * ToP.Ssh (nu gM Cf)) * (2 * ToP.Ssh (nu gM Cf / 2))
def Gc [LamR] (Cf δ₀ : ℝ) : ℝ := 12 * (102400 * (384 + 131072 * lamR * δ₀ ^ 2)) * Cf ^ 4 / δ₀ ^ 2

/-- **L7' at one set of parameters.** -/
theorem l7_one {δ₀ Cf Ct : ℝ} (hd : 0 < δ₀) (hx : P.p.xh 0 = δ₀) (H : Hy P.p k gM cD Ce C₄ (δ₀ / 3 / P.p.eh 0)) (hC : 1 ≤ Cf) (hceil : ∀ y : A0Var M → ℝ, y ⬝ᵥ (P.HsF *ᵥ y) ≤ Cf * (y ⬝ᵥ y))
    (hinv : ∀ u v, |P.HsF⁻¹ u v| ≤ Cf * Real.exp (-(1 / Cf) * (dVar u v : ℝ))) (c0 : 0 < Ct) (c1 : Yc gM Ce Cf δ₀ ≤ Ct) (c2 : 2 / nu gM Cf ≤ Ct) (c3 : Gc Cf δ₀ ≤ Ct) (hN : 0 < g.N) (hM : Even M) (z : Si M) :
    YSm P Ct z (ySt P z) ∧ Q4 P z (ySt P z) ≤ -(P.p.eh 0 ^ 2 / Ct) := by
  have hg := H.B.hg
  have hC0 : 0 < Cf := by linarith
  have hE := H.ee
  have hν : 0 < nu gM Cf := by unfold nu; exact half_pos (lt_min (by positivity) (by positivity))
  have hν1 : 2 * nu gM Cf ≤ gM / 3 := by unfold nu; linarith [min_le_left (gM / 3) (1 / Cf)]
  have hν2 : 2 * nu gM Cf ≤ 1 / Cf := by unfold nu; linarith [min_le_right (gM / 3) (1 / Cf)]
  have hS := ToP.Ssh_nonneg (nu gM Cf)
  constructor
  · intro u
    have h1 := gz_le H hν hν1 hν2 (by positivity : 0 ≤ 12 * Cf) z (vz_le hC hinv z)
    have hK := K3_nn H
    have h2 := ySt_le hν (by linarith) hC0.le (by positivity) hinv z h1 u
    rw [K3_num H.he hd] at h2
    have hY : 0 ≤ Yc gM Ce Cf δ₀ := by have := H.Ce0; have := ToP.Ssh_nonneg (nu gM Cf / 2); unfold Yc; positivity
    have d0 : (0 : ℝ) ≤ dT (own u) z := Nat.cast_nonneg _
    have h3 : |ySt P z u| ≤ Yc gM Ce Cf δ₀ * P.p.eh 0 * Real.exp (-(nu gM Cf / 2) * (dT (own u) z : ℝ)) := by
      refine h2.trans (le_of_eq ?_)
      unfold Yc; ring
    refine h3.trans (mul_le_mul (mul_le_mul_of_nonneg_right c1 hE.le) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity))
    have h4 : 1 / Ct ≤ nu gM Cf / 2 := by
      rw [div_le_iff₀ hν] at c2
      rw [div_le_iff₀ c0]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 d0
    have e : -(dT (own u) z : ℝ) / Ct = -(1 / Ct * (dT (own u) z : ℝ)) := by ring
    rw [e]; linarith
  · set J := FlP.sum4 (vz P z) (z, HiggsIF.d01) with hJ
    obtain ⟨s, hs, hgain⟩ := gain_eq P.p H.he H.hx J
    have h1 := coefP H hN hs z
    rw [← hJ, hgain, hx] at h1
    have h2 : (1 / Cf) ^ 4 ≤ J ^ 4 := pow_le_pow_left₀ (by positivity) (flux_low H hC hceil hM z) 4
    have hl : (0 : ℝ) < lamR := LamR.pos
    have hD : 0 < 102400 * (384 + 131072 * lamR * δ₀ ^ 2) := by positivity
    have h3 : 12 * (P.p.eh 0 ^ 2 / Gc Cf δ₀) ≤ δ₀ ^ 2 * P.p.eh 0 ^ 2 * J ^ 4 / (102400 * (384 + 131072 * lamR * δ₀ ^ 2)) := by
      have e : 12 * (P.p.eh 0 ^ 2 / Gc Cf δ₀) = δ₀ ^ 2 * P.p.eh 0 ^ 2 * (1 / Cf) ^ 4 / (102400 * (384 + 131072 * lamR * δ₀ ^ 2)) := by
        unfold Gc; field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hD.le
    have hG : 0 < Gc Cf δ₀ := by unfold Gc; positivity
    have h4 : P.p.eh 0 ^ 2 / Ct ≤ P.p.eh 0 ^ 2 / Gc Cf δ₀ := div_le_div_of_nonneg_left (by positivity) hG c3
    linarith

end L7P

namespace NGloc

open FoP LhP L7P L7V in
/-- **L7'.** For every plaquette the coefficient of order 4 of the unit energy is at most `-E₀²/Ct` at a small label vector near it. -/
theorem l7T [LamR] : L7T := by
  intro δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨w, cs, Ce, C₄, hw, hCe, HY⟩ := hyEx hδ hMc hg hg1 F1 hol
  obtain ⟨γ₁, a1, G⟩ := formH δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  refine ⟨γ₁, a1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₁, a2, G⟩ := G A hA e1 e2 e3 e4 hγ
  refine ⟨K₁, a2, fun K hK => ?_⟩
  obtain ⟨c₁, a3, G⟩ := G K hK
  refine ⟨c₁, a3, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, a4, G⟩ := G cR hc hc'
  refine ⟨min η₁ w, lt_min a4 hw, fun δ₀ hd hd' => ?_⟩
  obtain ⟨Cf, a5, G⟩ := G δ₀ hd (hd'.trans (min_le_left _ _))
  obtain ⟨l₁, HY⟩ := HY δ₀ hd (hd'.trans (min_le_right _ _))
  obtain ⟨l₂, G⟩ := G Cf le_rfl 1 1 one_pos one_pos
  refine ⟨max 1 (max (Yc gM Ce Cf δ₀) (max (2 / nu gM Cf) (Gc Cf δ₀))), le_max_left _ _, fun Ct hCt a b _ _ => ⟨max l₁ l₂, fun M κ _ g P hP hx hl => ?_⟩⟩
  have q0 := (le_max_right _ _).trans hCt
  have q1 := (le_max_right _ _).trans q0
  obtain ⟨H, -⟩ := HY A K cR _ e1 e2 e3 e4 M κ g P hP hx ((le_max_left _ _).trans hl)
  obtain ⟨-, -, hceil, hinv⟩ := G M κ g P (hP.mono (lt_min a4 hw) (min_le_left _ _)) hx ((le_max_right _ _).trans hl)
  intro n hn hM _ z
  exact ⟨ySt P z, l7_one hd hx H a5 hceil hinv (one_pos.trans_le ((le_max_left _ _).trans hCt)) ((le_max_left _ _).trans q0) ((le_max_left _ _).trans q1) ((le_max_right _ _).trans q1) (by omega) hM z⟩

end NGloc

end

end PaperLean

end PartZ

#print axioms PaperLean.NGloc.l7T
