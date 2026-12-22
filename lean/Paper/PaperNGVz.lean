import PaperNGlow

/-!
# The response `v_z` has no radial components; the energy of the unit labels is even in the bond labels

* `NGloc.hyEx` : the hypotheses `FoP.Hy` (labels up to `ρ/3`) hold at the points of the construction (the constants as in `formH`).
* `NGloc.flp` : the change of the sign of the bond labels. `NGloc.enR_flp`, `NGloc.en0_flp`, `NGloc.Eu_flp` : the energy does not see it (charge conjugation: uniqueness of
  the critical configuration, `mE_conj`).
* `NGloc.HsF_flp`, `NGloc.vz_flp`, `NGloc.vzRad : VzRad`.
-/

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGloc

open FoP LhP

/-- `v_z` has bond components only. -/
def VzRad [LamR] : Prop := TPre fun _ _ _ _ _ _ => fun {M _} _ {_} P => ∀ (z : Si M) (q : Si M), vz P z (Sum.inl q) = 0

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

/-- a property that holds wherever `Hy` holds with labels up to `ρ/3` is a statement `TPre`. -/
theorem TPre.of_hy [LamR] {C : ∀ {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop}
    (h : ∀ {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (k : MinC) (gM cs Ce C₄ : ℝ), Hy P.p k gM cs Ce C₄ (P.rho / 3) → 16 ≤ P.rho / 3 → C P) :
    TPre fun _ _ _ _ _ _ => fun {_ _} _ {_} P => C P := by
  intro δ Mc gM k hδ hMc hg hg1 F1 _ hol
  obtain ⟨w, cs, Ce, C₄, hw, _, H⟩ := hyEx hδ hMc hg hg1 F1 hol
  refine ⟨1, one_pos, fun A _ e1 e2 e3 e4 _ => ⟨1, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ⟨w, hw, fun δ₀ hd0 hd1 => ?_⟩⟩⟩⟩
  obtain ⟨l₀, H⟩ := H δ₀ hd0 hd1
  refine ⟨1, le_rfl, fun Ct _ a b _ _ => ⟨l₀, fun M κ _ g P hP hx hl => ?_⟩⟩
  obtain ⟨h1, h2⟩ := H A K cR w e1 e2 e3 e4 M κ g P hP hx hl
  have e : δ₀ / 3 / P.p.eh 0 = P.rho / 3 := by unfold RPar.rho; rw [hx]; ring
  rw [e] at h1 h2
  exact h P k gM cs Ce C₄ h1 h2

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

/-- **the response to the flux of a plaquette has no radial components.** -/
theorem vzRad [LamR] : VzRad := TPre.of_hy (C := fun {M _} _ {_} P => ∀ (z : Si M) (q : Si M), vz P z (Sum.inl q) = 0) fun _ _ _ _ _ _ H _ z q => vz_inl H z q

/-- the energies are even in the bond labels, for all labels up to `ρ/3`. -/
def EnEven [LamR] : Prop := TPre fun _ _ _ _ _ _ => fun {M _} _ {_} P => ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ P.rho / 3) →
  (∀ q, P.en0 (fun u => match u with | Sum.inl s => x (Sum.inl s) | Sum.inr b => -x (Sum.inr b)) q = P.en0 x q) ∧
    Eu P (fun u => match u with | Sum.inl s => x (Sum.inl s) | Sum.inr b => -x (Sum.inr b)) = Eu P x

theorem enEven [LamR] : EnEven := by
  refine TPre.of_hy (C := fun {M _} _ {_} P => ∀ x : A0Var M → ℝ, (∀ u, |x u| ≤ P.rho / 3) →
    (∀ q, P.en0 (fun u => match u with | Sum.inl s => x (Sum.inl s) | Sum.inr b => -x (Sum.inr b)) q = P.en0 x q) ∧
      Eu P (fun u => match u with | Sum.inl s => x (Sum.inl s) | Sum.inr b => -x (Sum.inr b)) = Eu P x) fun {M _} _ {_} P _ _ _ _ _ H _ x hx => ?_
  have e : (fun u : A0Var M => match u with | Sum.inl s => x (Sum.inl s) | Sum.inr b => -x (Sum.inr b)) = flp x := funext fun u => by
    rcases u with q | b
    · exact (flp_inl x q).symm
    · exact (flp_inr x b).symm
  rw [e]
  exact ⟨fun q => en0_flp H hx q, Eu_flp H hx⟩

end NGloc

end

end PaperLean

#print axioms PaperLean.NGloc.vzRad
#print axioms PaperLean.NGloc.enEven
