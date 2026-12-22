import PaperKepG
import PaperOneG

/-!
# The integral of what is kept (`KepInt`), part H: the order of the integrations
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

open NewLeanP5 ShipGas

attribute [local implicit_reducible] side

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C}
variable (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (x : A0Var M → ℝ)

/-- the integrand. -/
def Ph [LamR] (P : RPar g) (n : ℕ) {sR : ℕ} {hB : GeomB g sR} (σ : Finset (P.cmp n sR hB).C) (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1) (x : A0Var M → ℝ) (K : ℝ) (v : ∀ c : ↥σ, HV n c.1.1) (q : ∀ c : ↥σ, Dl σ c.1 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if Rg P σ q then kepF P n σ x (wd z v q) K else 0)

theorem wd_ms : Measurable fun p : (∀ c : ↥σ, HV n c.1.1) × (∀ c : ↥σ, Dl σ c.1 → ℝ) => wd z p.1 p.2 := by
  refine measurable_pi_iff.2 fun c => ?_
  by_cases hc : c ∈ σ
  · have h1 : (fun p : (∀ c : ↥σ, HV n c.1.1) × (∀ c : ↥σ, Dl σ c.1 → ℝ) => wd z p.1 p.2 c) = fun p => (p.1 ⟨c, hc⟩, fun u => if hu : u ∈ Dl σ c then p.2 ⟨c, hc⟩ ⟨u, hu⟩ else z c u) := funext fun p => wd_in z p.1 p.2 hc
    refine (congrArg Measurable h1).mpr ?_
    refine Measurable.prodMk ((measurable_pi_apply (⟨c, hc⟩ : ↥σ)).comp measurable_fst) (measurable_pi_iff.2 fun u => ?_)
    by_cases hu : u ∈ Dl σ c
    · simp only [dif_pos hu]
      exact (measurable_pi_apply (⟨u, hu⟩ : Dl σ c)).comp ((measurable_pi_apply (⟨c, hc⟩ : ↥σ)).comp measurable_snd)
    · simp only [dif_neg hu]; exact measurable_const
  · have h1 : (fun p : (∀ c : ↥σ, HV n c.1.1) × (∀ c : ↥σ, Dl σ c.1 → ℝ) => wd z p.1 p.2 c) = fun _ => (Classical.arbitrary _, z c) := funext fun p => dif_neg hc
    exact (congrArg Measurable h1).mpr measurable_const

theorem Rg_ms : MeasurableSet {q : (∀ c : ↥σ, Dl σ c.1 → ℝ) | Rg P σ q} := by
  have h : {q : (∀ c : ↥σ, Dl σ c.1 → ℝ) | Rg P σ q} = ⋂ c : ↥σ, ⋂ u : Dl σ c.1, {q | TcP.okR P u.1.1 (q c u)} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun u => TcP.ms_okR u.1.1 ((measurable_pi_apply u).comp (measurable_pi_apply c))

theorem Ph_ms [LamR] {K : ℝ} (hK : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K) : Measurable fun p : (∀ c : ↥σ, HV n c.1.1) × (∀ c : ↥σ, Dl σ c.1 → ℝ) => Ph P n σ z x K p.1 p.2 := by
  unfold Ph
  refine (Measurable.ite (measurable_snd Rg_ms) ?_ measurable_const).ennreal_ofReal
  exact LaP.ms_comp hK (measurable_const.prodMk (wd_ms z)) fun p => rfl

/-- the held variables from their two parts. -/
def zp (a : ∀ c : ↥σ, HA n c.1.1) (l : ∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ) (c : ↥σ) : HV n c.1.1 := (a c, l c)

theorem zp_ms : Measurable fun p : (∀ c : ↥σ, HA n c.1.1) × (∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ) => zp p.1 p.2 :=
  measurable_pi_iff.2 fun c => ((measurable_pi_apply c).comp measurable_fst).prodMk ((measurable_pi_apply c).comp measurable_snd)

def mL (n : ℕ) (c : Str g.p) : Measure ({r : Pl (5 * side M n) // r ∈ Pfc n c} → ℤ) := Measure.pi fun _ => Measure.count
instance (n : ℕ) (c : Str g.p) : SigmaFinite (mL n c) := by unfold mL; infer_instance

theorem pi_inst {ι : Type} (i1 i2 : Fintype ι) {β : Type} [MeasurableSpace β] (μ : Measure β) : @Measure.pi ι (fun _ => β) i1 _ (fun _ => μ) = @Measure.pi ι (fun _ => β) i2 _ (fun _ => μ) := by rw [Subsingleton.elim i1 i2]

theorem mHV_eq (n : ℕ) (c : Str g.p) : mHV n c = (mHA n c).prod (mL n c) := by
  unfold mHV mHA mL
  refine congrArg₂ Measure.prod (congrArg Measure.pi (funext fun h => ?_)) (pi_inst _ _ _)
  unfold mAh
  exact congrArg₂ Measure.prod rfl (pi_inst _ _ _)

/-- first the scalars and angles, then the integers. -/
theorem split (F : (∀ c : ↥σ, HV n c.1.1) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v, F v ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) = ∫⁻ a, ∫⁻ l, F (zp a l) ∂(Measure.pi fun c : ↥σ => mL n c.1.1) ∂(Measure.pi fun c : ↥σ => mHA n c.1.1) := by
  have h1 := OsP.mp_piProd (fun c : ↥σ => HA n c.1.1) (fun c : ↥σ => ({r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ)) (fun c => mHA n c.1.1) (fun c => mL n c.1.1)
  have hG : Measurable fun p : (∀ c : ↥σ, HA n c.1.1) × (∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ) => F (zp p.1 p.2) := hF.comp zp_ms
  have h2 := h1.lintegral_comp hG
  have h3 := lintegral_prod (μ := Measure.pi fun c : ↥σ => mHA n c.1.1) (ν := Measure.pi fun c : ↥σ => mL n c.1.1) _ hG.aemeasurable
  have h4 : (Measure.pi fun c : ↥σ => mHV n c.1.1) = Measure.pi fun c : ↥σ => (mHA n c.1.1).prod (mL n c.1.1) := congrArg Measure.pi (funext fun c => mHV_eq n c.1.1)
  rw [h4]
  exact h2.trans h3

/-! ### the integers -/

/-- the configurations do not read the integers. -/
theorem cfg_zp (a : ∀ c : ↥σ, HA n c.1.1) (l l' : ∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ) (q : ∀ c : ↥σ, Dl σ c.1 → ℝ) : cfgF P n σ x (wd z (zp a l) q) = cfgF P n σ x (wd z (zp a l') q) := by
  have h : labF P n σ x (wd z (zp a l) q) = labF P n σ x (wd z (zp a l') q) := by
    funext u
    unfold labF
    refine congrArg _ (sum_congr rfl fun c hc => ?_)
    rw [wd_in z (zp a l) q hc, wd_in z (zp a l') q hc]
  exact congrArg (conf (n := M) (P.p.eh 0) P.rho) h

theorem ftr_zp [LamR] (a : ∀ c : ↥σ, HA n c.1.1) (l : ∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ) (q : ∀ c : ↥σ, Dl σ c.1 → ℝ) (c : ↥σ) (r : {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1}) :
    P.ftr n c.1.1 (cfgF P n σ x (wd z (zp a l) q)) (zp a l c) r.1 = P.fpr n c.1.1 (cfgF P n σ x (wd z (zp a 0) q)) (zp a 0 c) r.1 + 2 * Real.pi / P.p.e₀ * ((l c r : ℤ) : ℝ) := by
  unfold RPar.ftr
  rw [dif_pos r.2, cfg_zp z x a l 0 q]
  refine congrArg₂ (· + ·) ?_ rfl
  unfold RPar.fpr
  have h := OsP.fldC_seI (P := P) (y := cfgF P n σ x (wd z (zp a 0) q)) c.1.1 (zp a 0 c) (l c) (n + 1)
  have h2 : seI (zp a 0 c) (l c) = zp a l c := rfl
  rw [h2] at h
  rw [h]

/-- the sum over all integers. -/
theorem int_all (he : 0 < P.p.e₀) (he1 : P.p.e₀ ≤ 1) (f : ∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℝ) :
    ∫⁻ l : (∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ), ∏ c : ↥σ, ∏ r, ENNReal.ofReal (Real.exp (-((f c r + 2 * Real.pi / P.p.e₀ * ((l c r : ℤ) : ℝ)) ^ 2 / 4))) ∂(Measure.pi fun c : ↥σ => mL n c.1.1) ≤ ∏ c : ↥σ, ENNReal.ofReal Ci ^ (Pfc n c.1.1).card := by
  refine prd (fun c : ↥σ => ({r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ)) (fun c => mL n c.1.1) (fun c l => ∏ r, ENNReal.ofReal (Real.exp (-((f c r + 2 * Real.pi / P.p.e₀ * ((l r : ℤ) : ℝ)) ^ 2 / 4)))) _ (fun c => ?_) (fun c => ?_) ⟨fun _ => fun _ => 0⟩
  · exact Finset.measurable_prod _ fun r _ => (measurable_from_top (f := fun k : ℤ => ENNReal.ofReal (Real.exp (-((f c r + 2 * Real.pi / P.p.e₀ * (k : ℝ)) ^ 2 / 4))))).comp (measurable_pi_apply r)
  · have h1 := prd (fun _ : {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} => ℤ) (fun _ => Measure.count) (fun r k => ENNReal.ofReal (Real.exp (-((f c r + 2 * Real.pi / P.p.e₀ * ((k : ℤ) : ℝ)) ^ 2 / 4)))) (fun _ => ENNReal.ofReal Ci) (fun r => measurable_from_top) (fun r => int_sum he he1 (f c r)) ⟨fun _ => 0⟩
    refine h1.trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_coe]

/-! ### all integrations -/

/-- the constant of a component. -/
def Kc [LamR] (P : RPar g) (n : ℕ) (K : ℝ) (D0 : Finset (Si M)) (c : Str g.p) : ℝ≥0∞ :=
  ((∏ h : Fin (n + 1), ∏ _x : {x : Si (side M (h + 1)) // x ∈ HO (g := g) {c} h}, cs n (Bd P K) K P.p.e₀ h) * ∏ _y ∈ (c.RN g.N g.bx g.ρf).filter (fun y => y ∈ D0), ENNReal.ofReal (1 / (Real.pi * P.rho))) *
    (ENNReal.ofReal (2 ^ (c.RN g.N g.bx g.ρf).card) * ∏ _b ∈ univ.filter (fun b : Bo M => b.1 ∈ c.RN g.N g.bx g.ρf ∧ b.1 ∈ D0), ENNReal.ofReal (2 * Real.pi / P.p.eh 0)) * ENNReal.ofReal Ci ^ (Pfc n c).card

variable (hN : g.N = n + 1) (hσ : (P.cmp n sR hB).Sep σ)
include hN hσ

theorem tot [LamR] {K : ℝ} (hK0 : 0 ≤ K) (hms : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K) (hpav : ∀ h, h < g.N → ∃ ρ, PavM (g.p h) ρ) (he : ∀ i, 0 < P.p.eh i) (he1 : ∀ i, i ≤ g.N → P.p.eh i ≤ 1)
    (hx : ∀ i, 0 < P.p.xh i) (hx1 : ∀ i, P.p.xh i ≤ 1) (hρ : 0 < P.rho) (hz2 : ∀ y₀ : Yy (side M 0), ∀ y, P.p.cndX 0 (2 * K * P.pk 1) y₀ y → ‖y₀.1 y‖ ≤ 2 * P.rho) (e0 : 0 < P.p.e₀) (e1 : P.p.e₀ ≤ 1) (x0 : 0 ≤ P.p.x₀) (x1 : P.p.x₀ ≤ 1) :
    ∫⁻ v : (∀ c : ↥σ, HV n c.1.1), (∫⁻ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), Ph P n σ z x K v q) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ ∏ c : ↥σ, Kc P n K (dpS (famS P n σ) 0) c.1.1 := by
  have hPh := Ph_ms z x hms
  have hP1 : Measurable fun v : (∀ c : ↥σ, HV n c.1.1) => ∫⁻ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), Ph P n σ z x K v q := hPh.lintegral_prod_right'
  rw [split _ hP1]
  have hz : ∀ a : (∀ c : ↥σ, HA n c.1.1), Measurable fun p : (∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ) × (∀ c : ↥σ, Dl σ c.1 → ℝ) => Ph P n σ z x K (zp a p.1) p.2 := fun a =>
    LaP.ms_comp hPh ((zp_ms.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd) fun p => rfl
  have h1 : ∀ a : (∀ c : ↥σ, HA n c.1.1), ∫⁻ l, (∫⁻ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), Ph P n σ z x K (zp a l) q) ∂(Measure.pi fun c : ↥σ => mL n c.1.1) ≤
      (∏ c : ↥σ, (Fc P n K (dpS (famS P n σ)) c.1.1 (a c) * ∏ u : Dl σ c.1, Gl P (a c) u.1.1)) * ∏ c : ↥σ, ENNReal.ofReal Ci ^ (Pfc n c.1.1).card := fun a => by
    rw [lintegral_lintegral_swap (hz a).aemeasurable]
    have h2 : ∀ q : (∀ c : ↥σ, Dl σ c.1 → ℝ), ∫⁻ l, Ph P n σ z x K (zp a l) q ∂(Measure.pi fun c : ↥σ => mL n c.1.1) ≤ (∏ c : ↥σ, (Fc P n K (dpS (famS P n σ)) c.1.1 (a c) * ∏ u : Dl σ c.1, ENNReal.ofReal (gl P (a c) u.1.1 (q c u)))) * ∏ c : ↥σ, ENNReal.ofReal Ci ^ (Pfc n c.1.1).card := fun q => by
      have h3 : ∀ l, Ph P n σ z x K (zp a l) q ≤ (∏ c : ↥σ, (Fc P n K (dpS (famS P n σ)) c.1.1 (a c) * ∏ u : Dl σ c.1, ENNReal.ofReal (gl P (a c) u.1.1 (q c u)))) *
          ∏ c : ↥σ, ∏ r : {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1}, ENNReal.ofReal (Real.exp (-((P.fpr n c.1.1 (cfgF P n σ x (wd z (zp a 0) q)) (zp a 0 c) r.1 + 2 * Real.pi / P.p.e₀ * ((l c r : ℤ) : ℝ)) ^ 2 / 4))) := fun l => by
        have h4 := ptw z (zp a l) q hN hσ x hpav he he1 hx hx1 hρ hz2
        refine h4.trans (le_of_eq (congrArg₂ (· * ·) rfl (prod_congr rfl fun c _ => prod_congr rfl fun r _ => ?_)))
        rw [ftr_zp]
      refine (lintegral_mono h3).trans ?_
      have h5 : Measurable fun l : (∀ c : ↥σ, {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1} → ℤ) => ∏ c : ↥σ, ∏ r : {r : Pl (5 * side M n) // r ∈ Pfc n c.1.1}, ENNReal.ofReal (Real.exp (-((P.fpr n c.1.1 (cfgF P n σ x (wd z (zp a 0) q)) (zp a 0 c) r.1 + 2 * Real.pi / P.p.e₀ * ((l c r : ℤ) : ℝ)) ^ 2 / 4))) :=
        Finset.measurable_prod _ fun c _ => Finset.measurable_prod _ fun r _ => (measurable_from_top (f := fun k : ℤ => ENNReal.ofReal (Real.exp (-((P.fpr n c.1.1 (cfgF P n σ x (wd z (zp a 0) q)) (zp a 0 c) r.1 + 2 * Real.pi / P.p.e₀ * (k : ℝ)) ^ 2 / 4))))).comp ((measurable_pi_apply r).comp (measurable_pi_apply c))
      rw [lintegral_const_mul _ h5]
      exact mul_le_mul_right (int_all e0 e1 fun c r => P.fpr n c.1.1 (cfgF P n σ x (wd z (zp a 0) q)) (zp a 0 c) r.1) _
    refine (lintegral_mono h2).trans ?_
    have m1 : ∀ c : ↥σ, Measurable fun q : (Dl σ c.1 → ℝ) => Fc P n K (dpS (famS P n σ)) c.1.1 (a c) * ∏ u : Dl σ c.1, ENNReal.ofReal (gl P (a c) u.1.1 (q u)) := fun c =>
      measurable_const.mul (Finset.measurable_prod _ fun u _ => ((gl_ms (a c) u.1.1).comp (measurable_pi_apply u)).ennreal_ofReal)
    have m2 : Measurable fun q : (∀ c : ↥σ, Dl σ c.1 → ℝ) => ∏ c : ↥σ, (Fc P n K (dpS (famS P n σ)) c.1.1 (a c) * ∏ u : Dl σ c.1, ENNReal.ofReal (gl P (a c) u.1.1 (q c u))) := Finset.measurable_prod _ fun c _ => (m1 c).comp (measurable_pi_apply c)
    rw [lintegral_mul_const _ m2]
    refine mul_le_mul_left ?_ _
    refine prd (fun c : ↥σ => (Dl σ c.1 → ℝ)) (fun _ => volume) (fun c q => Fc P n K (dpS (famS P n σ)) c.1.1 (a c) * ∏ u : Dl σ c.1, ENNReal.ofReal (gl P (a c) u.1.1 (q u))) _ m1 (fun c => ?_) ⟨fun _ _ => 0⟩
    have m3 : Measurable fun q : (Dl σ c.1 → ℝ) => ∏ u : Dl σ c.1, ENNReal.ofReal (gl P (a c) u.1.1 (q u)) := Finset.measurable_prod _ fun u _ => ((gl_ms (a c) u.1.1).comp (measurable_pi_apply u)).ennreal_ofReal
    rw [lintegral_const_mul _ m3]
    refine mul_le_mul_right ?_ _
    exact prd (fun _ : Dl σ c.1 => ℝ) (fun _ => volume) (fun u s => ENNReal.ofReal (gl P (a c) u.1.1 s)) _ (fun u => (gl_ms (a c) u.1.1).ennreal_ofReal) (fun u => gl_int (he 0) (a c) u.1.1) ⟨fun _ => 0⟩
  refine (lintegral_mono h1).trans ?_
  -- the integral over the scalars and angles
  let D0 := dpS (famS P n σ) 0
  have h6 : ∀ (c : ↥σ) (a : HA n c.1.1), Fc P n K (dpS (famS P n σ)) c.1.1 a * ∏ u : Dl σ c.1, Gl P a u.1.1 = ((∏ h : Fin (n + 1), fh n c.1.1 (dpS (famS P n σ)) (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h a) * ∏ y ∈ (c.1.1.RN g.N g.bx g.ρf).filter (fun y => y ∈ dpS (famS P n σ) 0), G0 P.rho (mn a 0 y)) *
      (ENNReal.ofReal (2 ^ (c.1.1.RN g.N g.bx g.ρf).card) * ∏ _b ∈ univ.filter (fun b : Bo M => b.1 ∈ c.1.1.RN g.N g.bx g.ρf ∧ b.1 ∈ dpS (famS P n σ) 0), ENNReal.ofReal (2 * Real.pi / P.p.eh 0)) := fun c a => by
    rw [← prod_Dl c.1 fun u => Gl P a u, prod_Tl]
    unfold Fc
    show _ * _ * ((∏ y ∈ (c.1.1.RN g.N g.bx g.ρf).filter (fun y => y ∈ dpS (famS P n σ) 0), G0 P.rho (mn a 0 y)) * ∏ _b ∈ univ.filter (fun b : Bo M => b.1 ∈ c.1.1.RN g.N g.bx g.ρf ∧ b.1 ∈ dpS (famS P n σ) 0), ENNReal.ofReal (2 * Real.pi / P.p.eh 0)) = _
    ring
  have m4 : ∀ c : ↥σ, Measurable fun a : HA n c.1.1 => (∏ h : Fin (n + 1), fh n c.1.1 (dpS (famS P n σ)) (Bd P K) K P.p.e₀ (P.p.x₀ / P.p.e₀) h a) * ∏ y ∈ (c.1.1.RN g.N g.bx g.ρf).filter (fun y => y ∈ dpS (famS P n σ) 0), G0 P.rho (mn a 0 y) := fun c =>
    (Finset.measurable_prod _ fun h _ => fh_ms n c.1.1 _ _ _ _ _ h).mul (Finset.measurable_prod _ fun y _ => (G0_ms P.rho).comp (mn_ms 0 y))
  have m5 : ∀ c : ↥σ, Measurable fun a : HA n c.1.1 => Fc P n K (dpS (famS P n σ)) c.1.1 a * ∏ u : Dl σ c.1, Gl P a u.1.1 := fun c => by
    simp only [h6 c]
    exact (m4 c).mul_const _
  have m6 : Measurable fun a : (∀ c : ↥σ, HA n c.1.1) => ∏ c : ↥σ, (Fc P n K (dpS (famS P n σ)) c.1.1 (a c) * ∏ u : Dl σ c.1, Gl P (a c) u.1.1) := Finset.measurable_prod _ fun c _ => (m5 c).comp (measurable_pi_apply c)
  rw [lintegral_mul_const _ m6]
  unfold Kc
  rw [prod_mul_distrib (g := fun c : ↥σ => ENNReal.ofReal Ci ^ (Pfc n c.1.1).card)]
  refine mul_le_mul_left ?_ _
  refine prd (fun c : ↥σ => HA n c.1.1) (fun c => mHA n c.1.1) (fun c a => Fc P n K (dpS (famS P n σ)) c.1.1 a * ∏ u : Dl σ c.1, Gl P a u.1.1) _ m5 (fun c => ?_) ⟨fun _ => fun _ => (fun _ => 0, fun _ => 0)⟩
  rw [lintegral_congr (h6 c), lintegral_mul_const _ (m4 c)]
  refine mul_le_mul_left ?_ _
  have hR : 0 ≤ P.p.x₀ / P.p.e₀ := div_nonneg x0 e0.le
  have hR1 : P.p.e₀ * (P.p.x₀ / P.p.e₀) ≤ 1 := by rw [mul_div_cancel₀ _ e0.ne']; exact x1
  exact F3_int hK0 e0 e1 hR hR1 (fun h => Bd_nn K h (he h)) hρ _

end KeP

end

end PaperLean
