import PaperThmC0Proof
import PaperLawProof
import PaperHeldProof

/-!
# The integral of what is kept (`KepInt`), part A: measurability
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace KeP

open NewLeanP5 ShipGas

attribute [local implicit_reducible] side

section Msr

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR cD Cc Ce : ℝ} (H : LaP.Ctx P A K cR cD Cc Ce) {Ω : Type} [MeasurableSpace Ω]

include H

/-- the tower of centres is measurable. -/
theorem ms_tow (S : Fam g) {W : Ω → Wd M} {y : Ω → Yy (side M 0)} (hW : Measurable W) (hy : Measurable y) (i : ℕ) (hi : i ≤ g.N) : Measurable fun z => P.tow S (W z) (y z) i := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := LaP.ms_cS H (show i < g.N by omega) S
    have h3 : Measurable fun z : Ω => ((P.tow S (W z) (y z) i, W z), (0 : Lb (side M i) → ℝ)) := (h1.prodMk hW).prodMk measurable_const
    exact LaP.ms_comp h2 h3 fun z => rfl

theorem ms_labLe {h : ℕ} (hh : h < g.N) (t : ℝ) (x : Si (side M (h + 1))) {Y : Ω → Yy (side M (h + 1))} {y : Ω → Yy (side M h)} (hY : Measurable Y) (hy : Measurable y) : MeasurableSet {z | P.p.labLe h (P.s h) P.c₇ t (Y z) (y z) x} := by
  have h1 : Measurable fun z => ((Y z, y z) : Yy (5 * side M h) × Yy (side M h)) := Measurable.prodMk hY hy
  have h2 := ScP.ms_labLe P h (fun x => H.lawZ hh x) (fun b => H.lawT hh b) t x
  exact h1 (measurableSet_setOf.2 h2)

theorem ms_Rgl {h : ℕ} (s : ℕ) (τ : ℝ) (q : Si (side M h)) {y : Ω → Yy (side M h)} (hy : Measurable y) : MeasurableSet {z | P.p.Rgl h s τ (y z) q} := hy (LaP.Rgl_meas P.p h s τ q)

omit H in
theorem ms_cnd {h : ℕ} (t : ℝ) (e : El (side M h)) {Y : Ω → Yy (side M (h + 1))} {y : Ω → Yy (side M h)} (hY : Measurable Y) (hy : Measurable y) : MeasurableSet {z | P.p.cnd h t (Y z) (y z).1 e} := by
  have h1 : Measurable fun z => ((Y z, y z) : Yy (5 * side M h) × Yy (side M h)) := Measurable.prodMk hY hy
  exact h1 (ScP.ms_cnd P h t e)

/-- the conditions of the held data are measurable. -/
theorem ms_OKw (S : Fam g) {W : Ω → Wd M} (hW : Measurable W) : ∀ (m h : ℕ), m + h = g.N → ∀ {y : Ω → Yy (side M h)}, Measurable y → MeasurableSet {z | P.OKw K S (W z) m h (y z)}
  | 0, _, _, _, _ => by
    show MeasurableSet {z | True}
    exact MeasurableSet.univ
  | m + 1, h, hm, y, hy => by
    have hh : h < g.N := by omega
    have hY : Measurable fun z => P.cn h S (y z) (W z) 0 := LaP.ms_cn H hh S hy hW measurable_const
    have hr := ms_OKw S hW m (h + 1) (by omega) hY
    unfold RPar.OKw
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ hr))
    · refine measurableSet_setOf.2 (Measurable.forall fun x => Measurable.imp measurable_const (Measurable.imp measurable_const ?_))
      exact measurableSet_setOf.1 ((ms_Rgl H _ _ _ hy).inter (ms_labLe H hh _ x hY hy))
    · refine measurableSet_setOf.2 (Measurable.forall fun x => Measurable.imp measurable_const ?_)
      exact measurableSet_setOf.1 (ms_labLe H hh _ x hY hy)
    · refine measurableSet_setOf.2 (Measurable.forall fun e => Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const ?_)))
      exact measurableSet_setOf.1 (ms_cnd _ e hY hy)

omit H in
theorem ms_OKz (S : Fam g) {y : Ω → Yy (side M 0)} (hy : Measurable y) : MeasurableSet {z | P.OKz K S (y z)} := by
  unfold RPar.OKz
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine measurableSet_setOf.2 (Measurable.forall fun x => Measurable.imp measurable_const (Measurable.imp measurable_const ?_))
    exact (ScP.ms_cndX P 0 _ x).comp hy
  · refine measurableSet_setOf.2 (Measurable.forall fun b => Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const ?_)))
    exact (ScP.ms_cndB _ b).comp hy
  · refine measurableSet_setOf.2 (Measurable.forall fun q => Measurable.imp measurable_const (Measurable.imp measurable_const ?_))
    exact (ScP.ms_cndP _ _ q).comp hy

variable {n sR : ℕ} {hB : GeomB g sR} (σ : Finset (P.cmp n sR hB).C)

omit H in
theorem ms_gluc (c : Str g.p) (h : ℕ) : Measurable fun w : HV n c => gluc n c w h := by
  unfold gluc
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun b => ?_)
  · split_ifs with e
    · exact (measurable_pi_apply _).comp (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst))
    · exact measurable_const
  · split_ifs with e
    · exact (measurable_pi_apply _).comp (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst))
    · exact measurable_const

omit H in
theorem ms_wc (c : (P.cmp n sR hB).C) : Measurable fun w : (∀ c, (P.cmp n sR hB).Om c) => (w c : HV n c.1 × RLb (g := g) c.1) := measurable_pi_apply c

omit H in
theorem ms_heldF : Measurable fun w : (∀ c, (P.cmp n sR hB).Om c) => heldF P n σ w := by
  refine measurable_pi_iff.2 fun h => ?_
  have h1 : ∀ c : (P.cmp n sR hB).C, Measurable fun w : (∀ c, (P.cmp n sR hB).Om c) => gluc n c.1 (w c).1 h := fun c => (ms_gluc c.1 h).comp (measurable_fst.comp (ms_wc c))
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun b => ?_)
  · exact Finset.measurable_sum _ fun c _ => (measurable_pi_apply x).comp (measurable_fst.comp (h1 c))
  · exact Finset.measurable_sum _ fun c _ => (measurable_pi_apply b).comp (measurable_snd.comp (h1 c))

omit H in
theorem ms_labF (u : A0Var M) : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => labF P n σ p.1 p.2 u := by
  unfold labF
  refine Measurable.add ?_ (Finset.measurable_sum _ fun c _ => ?_)
  · split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply u).comp measurable_fst
  · split_ifs with h
    · exact (measurable_pi_apply (⟨u, h⟩ : {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)})).comp (measurable_snd.comp ((ms_wc c).comp measurable_snd))
    · exact measurable_const

omit H in
theorem ms_cfgF : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => cfgF P n σ p.1 p.2 := (UnP.meas_conf (P.p.eh 0) P.rho).comp (measurable_pi_iff.2 fun u => ms_labF σ u)

/-- the laws of the centres. -/
theorem law {h : ℕ} (hh : h < g.N) : ScP.Law P h where
  rgl := fun lam y y₀ => CeP.Rgl_gauge P.p _ _ lam y y₀
  zc := fun lam y x => ((H.cen M g.N h (P.s h) hh P.p P.c₇ (H.cenOK hh)).1 lam y).2.1 x
  tc := fun lam y b => ((H.cen M g.N h (P.s h) hh P.p P.c₇ (H.cenOK hh)).1 lam y).2.2 b
  mz := fun x => H.lawZ hh x
  mt := fun b => H.lawT hh b
  mr := fun y₀ => LaP.Rgl_meas P.p h (P.s h) P.c₇ y₀

/-- **what is kept is measurable.** -/
theorem ms_kepF (hN : g.N = n + 1) : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => kepF P n σ p.1 p.2 K := by
  have hW : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => heldF P n σ p.2 := (ms_heldF σ).comp measurable_snd
  have hy : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => cfgF P n σ p.1 p.2 := ms_cfgF σ
  have ht := fun i hi => ms_tow H (famS P n σ) hW hy i hi
  have hL := fun h (hh : h < g.N) => law H hh
  have h1 : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => ∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ p.1 p.2) (p.2 c).1 q ^ 2 / 4 := by
    refine Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun q _ => Measurable.div_const (Measurable.pow_const ?_ 2) 4
    have a1 : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => (p.2 c).1 := measurable_fst.comp ((ms_wc c).comp measurable_snd)
    have a2 : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => (cfgF P n σ p.1 p.2, (p.2 c).1) := hy.prodMk a1
    exact LaP.ms_comp (HoP.ms_ftr (P := P) (c := c.1) hN hL (by omega) q) a2 fun p => rfl
  have k1 : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => ∏ h ∈ range g.N, ∏ y₁ ∈ RR (famS P n σ) h, Real.pi⁻¹ * Real.exp (-(1 / 2) * kerX (P.tow (famS P n σ) (heldF P n σ p.2) (cfgF P n σ p.1 p.2) h) (P.tow (famS P n σ) (heldF P n σ p.2) (cfgF P n σ p.1 p.2) (h + 1)) y₁) := by
    refine Finset.measurable_prod _ fun h hh => Finset.measurable_prod _ fun y₁ _ => ?_
    have hh := mem_range.1 hh
    exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (LaP.ms_kerX H hh (ht h hh.le) (ht (h + 1) hh) y₁)))
  have k2 : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => Real.exp (-∑ q ∈ HO (famS P n σ) n, (lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.tow (famS P n σ) (heldF P n σ p.2) (cfgF P n σ p.1 p.2) (n + 1)).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 - K * P.p.e₀ ^ 2 * ‖(P.tow (famS P n σ) (heldF P n σ p.2) (cfgF P n σ p.1 p.2) (n + 1)).1 q‖ ^ 2)) := by
    refine Real.measurable_exp.comp (Finset.measurable_sum _ fun q _ => ?_).neg
    have h3 : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => ‖(P.tow (famS P n σ) (heldF P n σ p.2) (cfgF P n σ p.1 p.2) (n + 1)).1 q‖ := (HoP.ma_site (ht (n + 1) (by omega)) q).norm
    exact (measurable_const.mul (((h3.pow_const 2).sub measurable_const).pow_const 2)).sub (measurable_const.mul (h3.pow_const 2))
  have k3 : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => (if P.OKw K (famS P n σ) (heldF P n σ p.2) g.N 0 (cfgF P n σ p.1 p.2) ∧ P.OKz K (famS P n σ) (cfgF P n σ p.1 p.2) then (1 : ℝ) else 0) :=
    Measurable.ite ((ms_OKw H (famS P n σ) hW g.N 0 (by omega) hy).inter (ms_OKz (famS P n σ) hy)) measurable_const measurable_const
  have k4 : Measurable fun p : (A0Var M → ℝ) × (∀ c, (P.cmp n sR hB).Om c) => ∏ q ∈ RNf (famS P n σ), (1 + labF P n σ p.1 p.2 (Sum.inl q) / P.rho) :=
    Finset.measurable_prod _ fun q _ => measurable_const.add ((ms_labF σ (Sum.inl q)).div_const _)
  exact (((k1.mul k2).mul (Real.measurable_exp.comp h1.neg)).mul k3).mul k4

end Msr

end KeP

end

end PaperLean
