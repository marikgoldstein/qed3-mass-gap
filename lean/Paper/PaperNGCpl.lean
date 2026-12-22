import PaperNGlow

/-!
# The entries of the form, `C1` with the 8th moment kept, and the coupling

`hEntT : HEntT`, `c1y : C1y`, `coupleOf : CoupleOf`, and from them and the library `coupleT : CoupleT` (statements in PaperNGlow.lean).

1. `hEntT` : `FoP.ent` in the setting of `rowH` (PaperNtH.lean, the same constants): `|Hs u v| ≤ C₁ exp (-(gM/4) dist)`; then `Ct ≥ max (C₁, 4/gM)`.
2. `c1y` : the proof of `avgLow` (PaperNtAvg.lean): the union bound with the 8th moment gives `15 · 100⁸ K₈ exp (-8 l)`, and `15 · 100⁸ K₈ ≤ exp l`.
3. `coupleOf`. The averaged curvature of a plaquette is, in units of `E₀`, a linear functional of the curvature whose coefficients have square sum at most 1
(`CplP.fun_av`, from `NtA.lin_qav`), so `0 ≤ q = E X₀² ≤ 1`. With `W = 4 Pw = 4 l⁴` let `H x = x⁴ - 6 q x²` for `|x| ≤ W` and `0` otherwise; then `h_z = H (f_z)`
(`CplP.hq_eq`), `|H| ≤ 19 W⁴`, and `H x ≤ x⁴ - 6 q x²` for all `x`, because `6 q ≤ W²` (`CplP.Hc_le`): no bound of the tail of `X₀` is needed. Off the event of `C1y`
`f_z` is the averaged curvature, so the means of `H` differ by at most `2 · 19 W⁴ exp (-7 l) ≤ E₀³` (`CplP.close`, `CplP.num`); `MdlMean`, `AvgShift` and `AvgForm`
turn the second mean into `E H(X₀) ≤ E X₀⁴ - 6 q E X₀²`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace NGloc

open FoP LhP NewLeanP5 in
/-- **the entries of the form decay** (the setting and the constants are those of `rowH`; `Ct ≥ max (C₁, 4/gM)`). -/
theorem hEntT [LamR] : HEntT := by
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
  refine ⟨max 1 (max C₁ (4 / gM)), le_max_left _ _, fun Ct hCt a b _ _ => ⟨-Real.log (t₀ / 16), fun M κ _ g P hP hx hl => ?_⟩⟩
  have q0 := (le_max_right _ _).trans hCt
  have q1 : C₁ ≤ Ct := (le_max_left _ _).trans q0
  have q2 : 4 / gM ≤ Ct := (le_max_right _ _).trans q0
  have q3 : 0 < Ct := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hCt)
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
  intro u v
  have hCeb : Ceb P gM Ce (t₀ / P.p.eh 0) = C₁ := by unfold Ceb; rw [Cq_num he ht0]
  have h1 : |P.HsF u v| ≤ C₁ * Real.exp (-(gM / 4) * (dT (own u) (own v) : ℝ)) := by rw [← hCeb]; exact ent H hR u v
  have h2 : 1 / Ct ≤ gM / 4 := by
    rw [div_le_iff₀ q3]
    rw [div_le_iff₀ hg] at q2
    linarith
  have h3 : (0 : ℝ) ≤ (dT (own u) (own v) : ℝ) := Nat.cast_nonneg _
  refine h1.trans (mul_le_mul q1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le q3.le)
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  linarith

/-- **C1 with the 8th moment kept**: the proof of `avgLow` (the union bound with the 8th moment gives `15 K₈ 100⁸ exp (-8 l)`). -/
theorem c1y : C1y := by
  have hK := NtA.K8_pos
  refine ⟨15 * (100 ^ 8 * NtA.K8), fun l hl N M _ hM h2M lam ρ0 dm hlam hρ z => ?_⟩
  let c : HiggsIF.Coeffs := ⟨Higgs3dCurv.ef l N, lam, ρ0, 1, dm, NtA.ef_pos l N, hlam, hρ, zero_le_one⟩
  have he := NtA.ef_pos l N
  obtain ⟨hfin, -, hG⟩ := mdlMean (side M N) c rfl
  change IsFiniteMeasure (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm) at hfin
  set P : Pl (side M 0) := (z, HiggsIF.d01) with hP
  let B : Set (Pl (side M N) → ℝ) := {F | ¬ NtA.Sm (M := M) (NtA.cor4 P) (Higgs3dCurv.ef l N) N F}
  have hB : MeasurableSet B := (NtA.meas_Sm (M := M) (NtA.cor4 P) (Higgs3dCurv.ef l N) N).compl
  have h1 := hG (B.indicator fun _ => 1) (measurable_const.indicator hB) ⟨1, fun F => by
    by_cases h : F ∈ B <;> simp [h]⟩
  -- the left side
  have hBm : MeasurableSet {q : Yy (side M N) × Cl (side M N) | curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1 ∈ B} :=
    (measurable_from_prod_countable_left fun m => StP.meas_curvC (Higgs3dCurv.ef l N) m.1) hB
  have h2 : ∫ q, B.indicator (fun _ => (1 : ℝ)) (curvC c.γ q.1.2 q.2.1) ∂(mdl (side M N) c.γ c.lam c.ρ0 c.δm) =
      (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm).real {q | curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1 ∈ B} := by
    rw [← integral_indicator_one hBm]
    rfl
  -- the right side
  have hBm' : MeasurableSet {ω : HiggsIF.Cfg (ZMod (side M N)) | ω.1 ∈ B} := measurable_fst hB
  have hint : Integrable (fun ω : HiggsIF.Cfg (ZMod (side M N)) => B.indicator (fun _ => (1 : ℝ)) ω.1) (TorusLibF.muT (side M N) c) :=
    (integrable_const (1 : ℝ)).indicator hBm'
  have h3 : HiggsIF.torusExp (ZMod (side M N)) c (fun ω => B.indicator (fun _ => (1 : ℝ)) ω.1) =
      ((TorusLibF.muT (side M N) c).real Set.univ)⁻¹ * (TorusLibF.muT (side M N) c).real {ω | ω.1 ∈ B} := by
    rw [TorusLibF.torusExp_eq _ c _ hint, smul_eq_mul, ← integral_indicator_one hBm']
    rfl
  have h4 := NtA.union c (side M N) (NtA.side_even hM N) (NtA.cor4_card P) he N (A := 1) zero_le_one NtA.lin_id
  have hpos := TorusLibF.muT_real_pos (side M N) c
  have h5 : HiggsIF.torusExp (ZMod (side M N)) c (fun ω => B.indicator (fun _ => (1 : ℝ)) ω.1) ≤ Real.exp (-(7 * l)) := by
    rw [h3, inv_mul_le_iff₀ hpos, mul_comm]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    have h6 := NtA.ef8 l N
    have h8 : (0 : ℝ) ≤ 3 * 125 ^ N := by positivity
    have h9 : 0 ≤ (100 * Higgs3dCurv.ef l N) ^ 8 * NtA.K8 := by positivity
    calc (100 * Higgs3dCurv.ef l N) ^ 8 * NtA.K8 * 1 ^ 4 * (15 * 625 ^ N - 3 * 125 ^ N)
        ≤ (100 * Higgs3dCurv.ef l N) ^ 8 * NtA.K8 * (15 * 625 ^ N) := by rw [one_pow, mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) h9
      _ = 15 * (100 ^ 8 * NtA.K8) * (Higgs3dCurv.ef l N ^ 8 * 625 ^ N) := by rw [mul_pow]; ring
      _ = 15 * (100 ^ 8 * NtA.K8) * Real.exp (-(8 * l)) := by rw [h6]
      _ ≤ Real.exp l * Real.exp (-(8 * l)) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp l]) (Real.exp_pos _).le
      _ = Real.exp (-(7 * l)) := by rw [← Real.exp_add]; congr 1; ring
  have h10 : {q : Yy (side M N) × Cl (side M N) | Complex.arg (plaqU (cl (avN N q.1.2)) (z, HiggsIF.d01)) ≠
      Higgs3dCurv.ef l N * qavN N (curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1) (z, HiggsIF.d01)} ⊆ {q | curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1 ∈ B} := fun q hq => by
    intro h
    exact hq (NtA.good he P q.1.2 q.2.1 h)
  refine (measureReal_mono h10 (measure_ne_top _ _)).trans ?_
  rw [← h2, h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h5 measureReal_nonneg

namespace CplP

/-! ## the averaged curvature is a linear functional with coefficients of square sum at most 1 -/

theorem lin_qavN {L M : ℕ} [NeZero L] [NeZero M] : ∀ (i : ℕ) {A : ℝ} (_ : 0 ≤ A) {Φ : (Pl L → ℝ) → Pl (side M i) → ℝ}, NtA.Lin A Φ → NtA.Lin (5 ^ i * A) fun F => qavN i (Φ F)
  | 0, A, _, Φ, h => by rw [pow_zero, one_mul]; exact h
  | i + 1, A, hA, Φ, h => by
    have h1 := lin_qavN i (A := 5 * A) (by positivity) (NtA.lin_qav (n := side M i) hA h)
    rw [show (5 : ℝ) ^ (i + 1) * A = 5 ^ i * (5 * A) by ring]
    exact h1

/-- the averaged curvature of the plaquette `(z, d)` in units of `E₀`. -/
theorem fun_av (N M : ℕ) [NeZero M] (p : Pl (side M 0)) : ∃ b : Pl (side M N) → ℝ, (∀ F, (Real.sqrt 5 ^ N)⁻¹ * qavN N F p = ∑ q, b q * F q) ∧ ∑ q, b q ^ 2 ≤ 1 := by
  obtain ⟨a, h1, h2⟩ := NtA.lin_one (lin_qavN (L := side M N) (M := M) N zero_le_one NtA.lin_id) p
  refine ⟨fun q => (Real.sqrt 5 ^ N)⁻¹ * a q, fun F => ?_, ?_⟩
  · have := h1 F
    rw [this, mul_sum]
    exact sum_congr rfl fun q _ => by ring
  · have h5 : ((Real.sqrt 5 ^ N)⁻¹) ^ 2 = (5 ^ N)⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    simp only [mul_pow, h5]
    rw [← mul_sum, inv_mul_le_iff₀ (by positivity)]
    exact h2

/-! ## the cut-off function `H` -/

/-- `x⁴ - 6 q x²` cut off at `W`. -/
def Hc (W q x : ℝ) : ℝ := if |x| ≤ W then x ^ 4 - 6 * q * x ^ 2 else 0

theorem Hc_meas (W q : ℝ) : Measurable (Hc W q) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const) ((measurable_id.pow_const 4).sub (measurable_const.mul (measurable_id.pow_const 2))) measurable_const

theorem Hc_bd {W q : ℝ} (hW : 1 ≤ W) (h0 : 0 ≤ q) (h3 : q ≤ 3) (x : ℝ) : |Hc W q x| ≤ 19 * W ^ 4 := by
  unfold Hc
  split_ifs with h
  · have a2 : x ^ 2 ≤ W ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have a4 : x ^ 4 ≤ W ^ 4 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ ≤ (W ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) a2 2
        _ = W ^ 4 := by ring
    have b : W ^ 2 ≤ W ^ 4 := pow_le_pow_right₀ hW (by norm_num)
    have c0 : 0 ≤ x ^ 2 := sq_nonneg x
    have c1 : 0 ≤ x ^ 4 := by positivity
    have d0 : 0 ≤ q * x ^ 2 := mul_nonneg h0 c0
    have d1 : q * x ^ 2 ≤ 3 * W ^ 4 := (mul_le_mul h3 a2 c0 (by norm_num)).trans (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_zero]; positivity

theorem Hc_le {W q : ℝ} (hW : 0 ≤ W) (h : 6 * q ≤ W ^ 2) (x : ℝ) : Hc W q x ≤ x ^ 4 - 6 * q * x ^ 2 := by
  unfold Hc
  split_ifs with hx
  · exact le_rfl
  · push Not at hx
    have h1 : W ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hW hx.le 2
    have h2 := mul_le_mul_of_nonneg_right (h.trans h1) (sq_nonneg x)
    nlinarith

theorem hq_eq {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (q : ℝ) (z : Si M) (v : Bo (side M 0) → Circle) : hq P q z v = Hc (4 * P.Pw) q (fz P z v) := by
  unfold hq fh Hc
  split_ifs <;> simp

/-- the numbers: for large `l` a power of `l` times `exp (-7 l)` is below `exp (-l)³`. -/
theorem num {l : ℝ} (hl : 9728 * (Nat.factorial 17 : ℝ) ≤ l) : 2 * (19 * (4 * l ^ 4) ^ 4) * Real.exp (-(7 * l)) ≤ Real.exp (-l) ^ 3 := by
  have hf : (0 : ℝ) < (Nat.factorial 17 : ℝ) := by exact_mod_cast Nat.factorial_pos 17
  have hl0 : 0 < l := by nlinarith
  have h1 := Real.pow_div_factorial_le_exp l hl0.le 17
  have h2 : 9728 * l ^ 16 ≤ Real.exp l := by
    refine le_trans ?_ h1
    rw [le_div_iff₀ hf]
    calc 9728 * l ^ 16 * (Nat.factorial 17 : ℝ) = l ^ 16 * (9728 * (Nat.factorial 17 : ℝ)) := by ring
      _ ≤ l ^ 16 * l := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = l ^ 17 := by ring
  have h3 : Real.exp l ≤ Real.exp (4 * l) := Real.exp_le_exp.2 (by linarith)
  calc 2 * (19 * (4 * l ^ 4) ^ 4) * Real.exp (-(7 * l)) = 9728 * l ^ 16 * Real.exp (-(7 * l)) := by ring
    _ ≤ Real.exp (4 * l) * Real.exp (-(7 * l)) := mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le
    _ = Real.exp (-l) ^ 3 := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-! ## the comparison in a finite measure -/

/-- two bounded functions that agree off a set `A` of small measure. -/
theorem close {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h) {B : ℝ} (hB : 0 ≤ B)
    (bf : ∀ x, |f x| ≤ B) (bh : ∀ x, |h x| ≤ B) (A : Set Ω) (hA : ∀ x, x ∉ A → f x = h x) : ∫ x, f x ∂μ ≤ ∫ x, h x ∂μ + 2 * B * μ.real A := by
  have iF : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ bf)
  have iH : Integrable h μ := Integrable.of_bound hh.aestronglyMeasurable B (ae_of_all _ bh)
  have hD : MeasurableSet {x | f x ≠ h x} := (measurableSet_eq_fun hf hh).compl
  have hs : {x | f x ≠ h x} ⊆ A := fun x hx => by by_contra hxA; exact hx (hA x hxA)
  have iD : Integrable (Set.indicator {x | f x ≠ h x} fun _ => 2 * B) μ := (integrable_const _).indicator hD
  have h1 : ∫ x, f x ∂μ ≤ ∫ x, (h x + Set.indicator {x | f x ≠ h x} (fun _ => 2 * B) x) ∂μ := by
    refine integral_mono iF (iH.add iD) fun x => ?_
    by_cases hx : f x = h x
    · have : x ∉ {x | f x ≠ h x} := fun h => h hx
      simp only [Set.indicator_of_notMem this]
      linarith
    · have : x ∈ {x | f x ≠ h x} := hx
      simp only [Set.indicator_of_mem this]
      linarith [(abs_le.1 (bf x)).2, (abs_le.1 (bh x)).1]
  rw [integral_add iH iD, integral_indicator_const _ hD, smul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (measureReal_mono hs (measure_ne_top μ A)) (show 0 ≤ 2 * B by positivity)
  linarith

theorem ms_qavN {M : ℕ} (i : ℕ) : ∀ p : Pl (side M 0), Measurable fun G : Pl (side M i) → ℝ => qavN i G p := by
  induction i with
  | zero => intro p; exact measurable_pi_apply p
  | succ i ih => intro p; exact (ih p).comp (NtA.meas_qav (n := side M i))

/-! ## the moments of `X₀` -/

section At

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η : ℝ} {n : ℕ}

theorem mX_eq (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) (k : ℕ) :
    mX P n he hx k = ∫ ω, (∑ p, wXP (n + 1) p * ω.1 p) ^ k ∂(LowP.nuP (side M (n + 1)) (SuP.cfP P he hx)) :=
  LowP.tor_nu (NtA.int_pow (SuP.cfP P he hx) (side M (n + 1)) (wXP (n + 1)) k)

/-- `0 ≤ E X₀² ≤ 1`. -/
theorem mX_two (hAF : AvgForm) (hM : Even M) (hM3 : 3 ≤ M) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) : 0 ≤ mX P n he hx 2 ∧ mX P n he hx 2 ≤ 1 := by
  refine ⟨by rw [mX_eq]; exact integral_nonneg fun ω => sq_nonneg _, ?_⟩
  obtain ⟨b, h1, h2⟩ := fun_av (n + 1) M ((0 : Si (side M 0)), HiggsIF.d01)
  have h3 : mX P n he hx 2 = HiggsIF.torusExp (ZMod (side M (n + 1))) (SuP.cfP P he hx) fun ω => (∑ p, b p * ω.1 p) ^ 2 := by
    unfold mX
    congr 1
    funext ω
    rw [← hAF (n + 1) M hM3 ω.1, h1]
  rw [h3]
  exact ((interface_proved.gaussianMoments (SuP.cfP P he hx) (side M (n + 1)) (NtA.side_even hM (n + 1)) b).2.1).trans h2

/-- the mean of the cut-off function of `X₀`. -/
theorem tor_Hc (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) {W q : ℝ} (hW : 1 ≤ W) (h0 : 0 ≤ q) (h3 : q ≤ 3) (h6 : 6 * q ≤ W ^ 2) :
    HiggsIF.torusExp (ZMod (side M (n + 1))) (SuP.cfP P he hx) (fun ω => Hc W q (∑ p, wXP (n + 1) p * ω.1 p)) ≤ mX P n he hx 4 - 6 * q * mX P n he hx 2 := by
  have hm : Measurable fun ω : HiggsIF.Cfg (ZMod (side M (n + 1))) => ∑ p, wXP (n + 1) p * ω.1 p :=
    Finset.measurable_sum _ fun p _ => measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)
  have hi : Integrable (fun ω : HiggsIF.Cfg (ZMod (side M (n + 1))) => Hc W q (∑ p, wXP (n + 1) p * ω.1 p)) (TorusLibF.muT (side M (n + 1)) (SuP.cfP P he hx)) :=
    Integrable.of_bound ((Hc_meas W q).comp hm).aestronglyMeasurable (19 * W ^ 4) (ae_of_all _ fun ω => Hc_bd hW h0 h3 _)
  have i4 := LowP.int_nu (NtA.int_pow (SuP.cfP P he hx) (side M (n + 1)) (wXP (n + 1)) 4)
  have i2 := LowP.int_nu (NtA.int_pow (SuP.cfP P he hx) (side M (n + 1)) (wXP (n + 1)) 2)
  rw [LowP.tor_nu hi, mX_eq, mX_eq, ← integral_const_mul, ← integral_sub i4 (i2.const_mul _)]
  exact integral_mono (LowP.int_nu hi) (i4.sub (i2.const_mul _)) fun ω => Hc_le (by linarith) h6 _

/-- **the coupling at one set of parameters.** -/
theorem coupleAt {l₁ : ℝ} (hC : ∀ l : ℝ, l₁ ≤ l → ∀ (N M : ℕ) [NeZero M], Even M → 2 ≤ M → ∀ lam ρ0 dm : ℝ, 0 < lam → 0 < ρ0 → ∀ z : Si (side M 0),
      (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm).real {q | Complex.arg (plaqU (cl (avN N q.1.2)) (z, HiggsIF.d01)) ≠ Higgs3dCurv.ef l N * qavN N (curvC (Higgs3dCurv.ef l N) q.1.2 q.2.1) (z, HiggsIF.d01)} ≤
        Real.exp (-(7 * l)) * (mdl (side M N) (Higgs3dCurv.ef l N) lam ρ0 dm).real Set.univ)
    (hAF : AvgForm) (hMM : MdlMean) (hAS : AvgShift) (hP : P.Good A K cR η) (hn : g.N = n + 1) (hM : Even M) (hM3 : 3 ≤ M)
    (hl1 : l₁ ≤ P.LL 0) (hl2 : 9728 * (Nat.factorial 17 : ℝ) ≤ P.LL 0) (hl3 : 2 ≤ P.LL 0) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) :
    qOK (mX P n he hx 2) ∧ ∀ z : Si M, meanMd P n (fun x => hq P (mX P n he hx 2) z (avN (n + 1) x.1.2)) ≤ mX P n he hx 4 - 6 * mX P n he hx 2 ^ 2 + P.p.eh 0 ^ 3 := by
  obtain ⟨q0, q1⟩ := mX_two (P := P) (n := n) hAF hM hM3 he hx
  have q3 : mX P n he hx 2 ≤ 3 := by linarith
  refine ⟨⟨q0, q3⟩, fun z => ?_⟩
  set q := mX P n he hx 2 with hqd
  have hee : P.p.eh 0 = Real.exp (-P.LL 0) := ScP.eh_exp hP 0
  have he0 : 0 < P.p.eh 0 := ScP.eh_pos hP 0
  have hsq : P.p.eh 0 = P.p.e₀ * Real.sqrt 5 ^ (n + 1) := congrArg (fun m : ℕ => P.p.e₀ * Real.sqrt 5 ^ m) (show g.N - 0 = n + 1 by omega)
  have h5 : (0 : ℝ) < Real.sqrt 5 ^ (n + 1) := by positivity
  have hef : Higgs3dCurv.ef (P.LL 0) (n + 1) = P.p.e₀ := by
    have h1 : Real.sqrt ((5 : ℝ) ^ (n + 1)) = Real.sqrt 5 ^ (n + 1) := by
      rw [← Real.sqrt_sq h5.le, ← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    unfold Higgs3dCurv.ef
    rw [h1, ← hee, hsq]
    field_simp
  -- the window
  have hPw : P.Pw = P.LL 0 ^ 4 := rfl
  have hl4 : (16 : ℝ) ≤ P.LL 0 ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hl3 4
  have hW : 1 ≤ 4 * P.Pw := by rw [hPw]; linarith
  have hW6 : 6 * q ≤ (4 * P.Pw) ^ 2 := by rw [hPw]; nlinarith
  -- the measure
  set c := SuP.cfP P he hx with hc
  obtain ⟨hfin, hm, hG⟩ := hMM (side M (n + 1)) c rfl
  haveI : IsFiniteMeasure (mdR P n) := hfin
  have hm : 0 < (mdR P n).real Set.univ := hm
  -- the event of `C1y`
  have hA := hC (P.LL 0) hl1 (n + 1) M hM (by omega) (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (by positivity) (by positivity) z
  rw [hef] at hA
  -- the two functions
  let f : Yy (side M (n + 1)) × Cl (side M (n + 1)) → ℝ := fun x => Hc (4 * P.Pw) q (fz P z (avN (n + 1) x.1.2))
  let h : ℝ → ℝ := fun r => Hc (4 * P.Pw) q ((Real.sqrt 5 ^ (n + 1))⁻¹ * r)
  let f' : Yy (side M (n + 1)) × Cl (side M (n + 1)) → ℝ := fun x => h (qavN (n + 1) (curvC P.p.e₀ x.1.2 x.2.1) (z, HiggsIF.d01))
  have hhm : Measurable h := (Hc_meas _ _).comp (measurable_const.mul measurable_id)
  have hhb : ∀ r, |h r| ≤ 19 * (4 * P.Pw) ^ 4 := fun r => Hc_bd hW q0 q3 _
  have hfzm : Measurable fun v : Bo (side M 0) → Circle => fz P z v := (FlP.ms_arg (M := M) z).div_const _
  have hfm : Measurable f := (Hc_meas _ _).comp (hfzm.comp FlP.ms_av)
  have hFm : Measurable fun x : Yy (side M (n + 1)) × Cl (side M (n + 1)) => curvC P.p.e₀ x.1.2 x.2.1 := measurable_from_prod_countable_left fun m => StP.meas_curvC P.p.e₀ m.1
  have hf'm : Measurable f' := hhm.comp ((ms_qavN (n + 1) (z, HiggsIF.d01)).comp hFm)
  have key := close (mdR P n) hfm hf'm (B := 19 * (4 * P.Pw) ^ 4) (by positivity) (fun x => Hc_bd hW q0 q3 _) (fun x => hhb _)
    {x | Complex.arg (plaqU (cl (avN (n + 1) x.1.2)) (z, HiggsIF.d01)) ≠ P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ x.1.2 x.2.1) (z, HiggsIF.d01)} fun x hxA => by
      have hxA' : Complex.arg (plaqU (cl (avN (n + 1) x.1.2)) (z, HiggsIF.d01)) = P.p.e₀ * qavN (n + 1) (curvC P.p.e₀ x.1.2 x.2.1) (z, HiggsIF.d01) := by
        by_contra h; exact hxA h
      show Hc (4 * P.Pw) q (Complex.arg (plaqU (cl (avN (n + 1) x.1.2)) (z, HiggsIF.d01)) / P.p.eh 0) = Hc (4 * P.Pw) q _
      congr 1
      rw [hxA', hsq]
      field_simp
  -- the mean of the second function
  have e1 : ∫ x, f' x ∂(mdR P n) = (mdR P n).real Set.univ * HiggsIF.torusExp (ZMod (side M (n + 1))) c fun ω => h (qavN (n + 1) ω.1 (z, HiggsIF.d01)) :=
    hG (fun F => h (qavN (n + 1) F (z, HiggsIF.d01))) (hhm.comp (ms_qavN _ _)) ⟨_, fun F => hhb _⟩
  have e2 : (fun ω : HiggsIF.Cfg (ZMod (side M (n + 1))) => h (qavN (n + 1) ω.1 (0, HiggsIF.d01))) = fun ω => Hc (4 * P.Pw) q (∑ p, wXP (n + 1) p * ω.1 p) := by
    funext ω
    show Hc (4 * P.Pw) q ((Real.sqrt 5 ^ (n + 1))⁻¹ * qavN (n + 1) ω.1 (0, HiggsIF.d01)) = _
    rw [hAF (n + 1) M hM3 ω.1]
  have e3 := hAS (n + 1) M hM c z h hhm ⟨_, hhb⟩
  rw [e2] at e3
  have e4 := tor_Hc (P := P) (n := n) he hx hW q0 q3 hW6
  rw [← hc, ← e3] at e4
  -- the numbers
  have e5 := num hl2
  rw [← hee, ← hPw] at e5
  have e6 : ∫ x, f x ∂(mdR P n) ≤ (mdR P n).real Set.univ * (mX P n he hx 4 - 6 * q ^ 2 + P.p.eh 0 ^ 3) := by
    have a1 := mul_le_mul_of_nonneg_left e4 hm.le
    have a2 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * (19 * (4 * P.Pw) ^ 4) by positivity)
    have a3 := mul_le_mul_of_nonneg_right e5 hm.le
    rw [e1] at key
    have a4 : 6 * q * mX P n he hx 2 = 6 * q ^ 2 := by rw [← hqd]; ring
    rw [a4] at a1
    refine key.trans ?_
    have a5 : 2 * (19 * (4 * P.Pw) ^ 4) * (Real.exp (-(7 * P.LL 0)) * (mdR P n).real Set.univ) ≤ P.p.eh 0 ^ 3 * (mdR P n).real Set.univ := by
      rw [← mul_assoc]; exact a3
    have a6 := a2.trans a5
    have a7 := add_le_add a1 a6
    refine a7.trans (le_of_eq (by ring))
  unfold meanMd
  rw [div_le_iff₀ hm, mul_comm]
  refine le_trans (le_of_eq ?_) e6
  exact integral_congr_ae (ae_of_all _ fun x => hq_eq P q z _)

end At

end CplP

open CplP in
/-- **CoupleT for every plaquette.** -/
theorem coupleOf [LamR] : CoupleOf := by
  intro hC hAF hMM hAS δ Mc gM k _ _ _ _ _ _ _
  obtain ⟨l₁, hC⟩ := hC
  refine ⟨1, one_pos, fun A _ _ _ _ _ _ => ⟨1, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun δ₀ _ _ => ⟨1, le_rfl, fun Ct _ a b _ _ =>
    ⟨max l₁ (9728 * (Nat.factorial 17 : ℝ)), fun M κ _ g P hP _ hl => ?_⟩⟩⟩⟩⟩⟩
  intro n hn hM hMl he hx
  have hl1 : l₁ ≤ P.LL 0 := (le_max_left _ _).trans hl
  have hl2 : 9728 * (Nat.factorial 17 : ℝ) ≤ P.LL 0 := (le_max_right _ _).trans hl
  have hl3 : 2 ≤ P.LL 0 := by
    have : (1 : ℝ) ≤ (Nat.factorial 17 : ℝ) := by exact_mod_cast Nat.factorial_pos 17
    linarith
  have hM3 : 3 ≤ M := by
    have h1 := Real.add_one_le_exp (P.LL 0)
    have h2 : (3 : ℝ) ≤ M := by linarith
    exact_mod_cast h2
  exact coupleAt hC hAF hMM hAS hP hn hM hM3 hl1 hl2 hl3 he hx

/-- **CoupleT is proved.** -/
theorem coupleT [LamR] : CoupleT := coupleOf c1y avgForm mdlMean avgShift

end NGloc

end

end PaperLean

#print axioms PaperLean.NGloc.hEntT
#print axioms PaperLean.NGloc.c1y
#print axioms PaperLean.NGloc.coupleOf
#print axioms PaperLean.NGloc.coupleT
