import PaperNTs

/-!
# `mdlMean : MdlMean` and `avgShift : AvgShift` (module PaperNTs)

`MdlMean`: the measure `mdl` has a finite total mass (`StP.lint_sE_ne_top`), the total mass is the denominator of `Start`, and by Fubini the integral of
a function of the curvature is the integral `int0`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

namespace NtM

variable {n : ℕ} [NeZero n]

theorem meas_cv (e : ℝ) : Measurable fun q : Yy n × Cl n => curvC e q.1.2 q.2.1 :=
  measurable_from_prod_countable_left fun m => StP.meas_curvC e m.1

theorem meas_wg (e l r d : ℝ) : Measurable fun q : Yy n × Cl n => wgt0 l r d q.1 (curvC e q.1.2 q.2.1) :=
  measurable_from_prod_countable_left fun m => StP.meas_wgt0 e l r d m.1

theorem mdl_univ (e l r d : ℝ) : mdl n e l r d Set.univ = ∫⁻ Y : Yy n, StP.sE e l r d Y ∂(volY n) := by
  rw [mdl, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_prod _ (meas_wg e l r d).ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun Y => ?_
  rw [lintegral_count]
  rfl

theorem mdl_fin (c : HiggsIF.Coeffs) (hκ : c.κ = 1) : IsFiniteMeasure (mdl n c.γ c.lam c.ρ0 c.δm) :=
  ⟨by rw [mdl_univ]; exact lt_top_iff_ne_top.mpr (StP.lint_sE_ne_top c hκ)⟩

theorem mdl_int (c : HiggsIF.Coeffs) (hκ : c.κ = 1) {G : (Pl n → ℝ) → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ F, |G F| ≤ C) :
    ((∫ q, G (curvC c.γ q.1.2 q.2.1) ∂(mdl n c.γ c.lam c.ρ0 c.δm) : ℝ) : ℂ) = int0 c.γ c.lam c.ρ0 c.δm fun F => (G F : ℂ) := by
  have hfin := mdl_fin (n := n) c hκ
  have hm : Measurable fun q : Yy n × Cl n => G (curvC c.γ q.1.2 q.2.1) := hG.comp (meas_cv c.γ)
  have hi : Integrable (fun q : Yy n × Cl n => G (curvC c.γ q.1.2 q.2.1)) (mdl n c.γ c.lam c.ρ0 c.δm) :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun q => hC _)
  have hw := (meas_wg (n := n) c.γ c.lam c.ρ0 c.δm).ennreal_ofReal
  rw [mdl, integrable_withDensity_iff_integrable_smul' hw (ae_of_all _ fun q => ENNReal.ofReal_lt_top)] at hi
  rw [mdl, integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun q => ENNReal.ofReal_lt_top), integral_prod _ hi, int0, ← integral_complex_ofReal]
  have h2 := hi.prod_right_ae
  refine integral_congr_ae (h2.mono fun Y hY => ?_)
  dsimp only at hY ⊢
  rw [integral_countable' hY, Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, ENNReal.toReal_ofReal (StP.wgt0_nonneg _ _ _ _ _), smul_eq_mul]
  push_cast
  rfl

end NtM

theorem mdlMean : MdlMean := by
  intro n _ c hκ
  have hfin := NtM.mdl_fin (n := n) c hκ
  have hone := NtM.mdl_int (n := n) c hκ (G := fun _ => 1) measurable_const (C := 1) fun F => by simp
  obtain ⟨-, ⟨z, hz, hz1⟩, -⟩ := start n c (fun _ => 1) hκ measurable_const ⟨1, fun _ => by simp⟩
  have hu : (mdl n c.γ c.lam c.ρ0 c.δm).real Set.univ = z := by
    rw [integral_const, smul_eq_mul, mul_one] at hone
    exact Complex.ofReal_injective (hone.trans (by simpa using hz1))
  refine ⟨hfin, by rw [hu]; exact hz, fun G hG ⟨C, hC⟩ => ?_⟩
  have h1 := NtM.mdl_int c hκ hG hC
  obtain ⟨h2, -, -⟩ := start n c (fun F => (G F : ℂ)) hκ (Complex.measurable_ofReal.comp hG) ⟨C, fun F => by simpa using hC F⟩
  have h3 : HiggsIF.torusExp (ZMod n) c (fun ω => ((G ω.1 : ℝ) : ℂ)) = ((HiggsIF.torusExp (ZMod n) c fun ω => G ω.1 : ℝ) : ℂ) := by
    have hi : Integrable (fun ω : HiggsIF.Cfg (ZMod n) => G ω.1) (TorusLibF.muT n c) :=
      Integrable.of_bound (hG.comp measurable_fst).aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
    rw [TorusLibF.torusExp_eq n c _ hi, TorusLibF.torusExp_eq n c _ hi.ofReal, integral_complex_ofReal, Complex.real_smul, smul_eq_mul]
    push_cast
    rfl
  rw [h3, hz1, ← h1] at h2
  have h4 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [eq_div_iff h4] at h2
  rw [hu]
  exact_mod_cast (h2.symm.trans (mul_comm _ _))

namespace NtM

/-! ## translations -/

theorem pt_add {n : ℕ} [NeZero n] (y w : Si n) (t : Offs) : pt (y + w) t = pt y t + corner w := by
  funext i
  have h1 := AvP.five_val (n := n) ((y i).val + (w i).val)
  have h2 : (((y i).val + (w i).val : ℕ) : ZMod n) = (y + w) i := by
    rw [Pi.add_apply, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h2] at h1
  simp only [pt, corner, Pi.add_apply, show ((0 : Fin 5) : ℕ) = 0 from rfl, add_zero] at h1 ⊢
  push_cast at h1 ⊢
  rw [h1]
  ring

/-- the site `5^i w` of the lattice at height `i`. -/
def emb {M : ℕ} : (i : ℕ) → Si (side M 0) → Si (side M i)
  | 0, w => w
  | i + 1, w => corner (n := side M i) (emb i w)

theorem qav_shift {n : ℕ} [NeZero n] (G : Pl (5 * n) → ℝ) (w : Si n) : (qav fun p => G (p.1 + corner w, p.2)) = fun p => qav G (p.1 + w, p.2) := by
  funext p
  simp only [qav, pt_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  abel

theorem qavN_shift {M : ℕ} [NeZero M] : ∀ (i : ℕ) (G : Pl (side M i) → ℝ) (w : Si (side M 0)) (p : Pl (side M 0)),
    qavN i (fun p => G (p.1 + emb i w, p.2)) p = qavN i G (p.1 + w, p.2)
  | 0, _, _, _ => rfl
  | i + 1, G, w, p =>
    (congrArg (fun H => qavN i H p) (qav_shift (n := side M i) G (emb i w))).trans (qavN_shift i (qav (n := side M i) G) w p)

theorem meas_qav {n : ℕ} : Measurable fun G : Pl (5 * n) → ℝ => qav G := by
  refine measurable_pi_iff.mpr fun p => ?_
  unfold qav
  refine Measurable.const_mul (Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => measurable_pi_apply (X := fun _ : Pl (5 * n) => ℝ) _) _

theorem meas_qavN {M : ℕ} : ∀ i : ℕ, Measurable fun G : Pl (side M i) → ℝ => qavN i G
  | 0 => measurable_id
  | i + 1 => (meas_qavN i).comp (meas_qav (n := side M i))

/-- the translation as a symmetry of the lattice. -/
def shS {n : ℕ} (w : Si n) : HiggsIF.LatSym (ZMod n) := ⟨1, fun _ => 1, w⟩

theorem pull_shS {n : ℕ} (w : Si n) (ω : HiggsIF.Cfg (ZMod n)) : (HiggsIF.pull (shS w) ω).1 = fun p => ω.1 (p.1 + w, p.2) := by
  funext p
  have h1 : (shS w).act p.1 = p.1 + w := by
    funext i
    simp only [HiggsIF.LatSym.act, shS, Units.val_one, Int.cast_one, one_mul, Pi.add_apply]
    rfl
  have h2 : ∀ μ, (shS w).corner μ = 0 := fun μ => by simp [HiggsIF.LatSym.corner, shS]
  have h3 : p.2.1.1 < p.2.1.2 := p.2.2
  simp only [HiggsIF.pull, h1, h2, add_zero]
  simp only [HiggsIF.evalAnti, shS, Equiv.Perm.one_apply, mul_one, Units.val_one, Int.cast_one, one_mul]
  exact dif_pos h3

theorem torusExp_ofReal {n : ℕ} [NeZero n] (c : HiggsIF.Coeffs) {f : HiggsIF.Cfg (ZMod n) → ℝ} (hf : Integrable f (TorusLibF.muT n c)) :
    HiggsIF.torusExp (ZMod n) c (fun ω => ((f ω : ℝ) : ℂ)) = ((HiggsIF.torusExp (ZMod n) c f : ℝ) : ℂ) := by
  rw [TorusLibF.torusExp_eq n c _ hf, TorusLibF.torusExp_eq n c _ hf.ofReal, integral_complex_ofReal, Complex.real_smul, smul_eq_mul]
  push_cast
  rfl

theorem side_even {M : ℕ} (h : Even M) : ∀ i, Even (side M i)
  | 0 => h
  | i + 1 => (side_even h i).mul_left 5

end NtM

theorem avgShift : AvgShift := by
  intro N M _ hM c z h hh ⟨C, hC⟩
  have hm : ∀ z' : Si (side M 0), Measurable fun ω : HiggsIF.Cfg (ZMod (side M N)) => h (qavN N ω.1 (z', HiggsIF.d01)) := fun z' =>
    hh.comp ((measurable_pi_apply _).comp ((NtM.meas_qavN N).comp measurable_fst))
  have hi : ∀ z' : Si (side M 0), Integrable (fun ω : HiggsIF.Cfg (ZMod (side M N)) => h (qavN N ω.1 (z', HiggsIF.d01))) (TorusLibF.muT (side M N) c) :=
    fun z' => Integrable.of_bound (hm z').aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  have h1 := interface_proved.torusSymmetry c (side M N) (NtM.side_even hM N) (NtM.shS (NtM.emb N z))
    (fun ω => ((h (qavN N ω.1 (0, HiggsIF.d01)) : ℝ) : ℂ)) (Complex.measurable_ofReal.comp (hm 0)) ⟨C, fun ω => by simpa using hC _⟩
  have h2 : ((fun ω : HiggsIF.Cfg (ZMod (side M N)) => ((h (qavN N ω.1 (0, HiggsIF.d01)) : ℝ) : ℂ)) ∘ HiggsIF.pull (NtM.shS (NtM.emb N z))) =
      fun ω => ((h (qavN N ω.1 (z, HiggsIF.d01)) : ℝ) : ℂ) := by
    funext ω
    simp only [Function.comp, NtM.pull_shS, NtM.qavN_shift, zero_add]
  rw [h2, NtM.torusExp_ofReal c (hi z), NtM.torusExp_ofReal c (hi 0)] at h1
  exact_mod_cast h1

end PaperLean

#print axioms PaperLean.mdlMean
#print axioms PaperLean.avgShift
