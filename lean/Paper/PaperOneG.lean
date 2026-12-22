import PaperOneF
import PaperRegAllF

/-!
# The density of one structure, assembly, part G: `OneStr` from the intermediate statements
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace OsP

/-! ## the laws of the steps, without the cutoffs -/

/-- the simple facts on good parameters that the assembly uses. -/
def Fcts [LamR] : Prop := RLem fun _ K _ => fun {M _} _ {g} P => 1 ≤ K ∧ (∀ h, h < g.N → ScP.Law P h) ∧ (∀ h, h < g.N → 0 ≤ P.pk (h + 1)) ∧ (∀ i, 0 < P.p.eh i) ∧ 0 < P.rho ∧ 0 < P.p.e₀ ∧ 0 < P.p.x₀

theorem fcts [LamR] : Fcts := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨Cc, _, HC⟩ := cenLaw δ Mc gM k hδ hMc h0 h1 F1 hol
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A hA e1 e2 _ e4 _ κ₁ ε _ _ => ⟨1, 100, le_rfl, by norm_num, fun K hK1 => ?_⟩⟩
  have hK0 : 0 < K := by linarith
  have hk2 : 0 < A.k.c₂ := A.k.c₂_pos
  refine ⟨A.k.c₂ / K, by positivity, fun cR hcR hcR' => ⟨min (min 1 A.k.c₂) (1 * cR), by positivity, fun M κ _ g P hG => ?_⟩⟩
  have hη0 : 0 < min (min 1 A.k.c₂) (1 * cR) := by positivity
  have hη1 : min (min 1 A.k.c₂) (1 * cR) ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hKc : K * cR ≤ A.k.c₂ := by rw [le_div_iff₀ hK0] at hcR'; linarith
  have hst := fun h (hh : h < g.N) => ScP.step_ok hG hη0 hη1 hK1 hcR hKc ((min_le_left _ _).trans (min_le_right _ _)) one_pos (min_le_right _ _) hh
  have heh : ∀ i, 0 < P.p.eh i := ScP.eh_pos hG
  have hx := hG.x_pos
  refine ⟨by linarith, fun h hh => ?_, fun h hh => zero_le_one.trans (hst h hh).2.1, heh, ?_, hG.e_pos, hx⟩
  · have hcen := (hst h hh).1
    rw [e1, e2, e4] at hcen
    obtain ⟨a1, _, a3, a4, a5, _⟩ := HC M g.N h (P.s h) hh P.p P.c₇ hcen
    exact ⟨fun lam y => (a1 lam y).1, fun lam y => (a1 lam y).2.1, fun lam y => (a1 lam y).2.2, a3, a4, a5⟩
  · refine div_pos ?_ (heh 0)
    unfold Par.xh
    positivity

/-! ## the map from pairs -/

section Zip

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (σ : Fam g) (N : ℕ)

theorem mp_unz : MeasurePreserving (fun t : (∀ i : Fin N, TT (HO σ) i) => ((fun i => (t i).1, fun i => (t i).2) : (∀ i : Fin N, HX (i : ℕ) (HO σ i)) × (∀ i : Fin N, LX (i : ℕ) (HO σ i)))) (Measure.pi fun i : Fin N => tau (HO σ) i)
    ((Measure.pi fun i : Fin N => mHX (i : ℕ) (HO σ i)).prod (Measure.pi fun i : Fin N => (volume : Measure (LX (i : ℕ) (HO σ i))))) :=
  mp_piProd (fun i : Fin N => HX (i : ℕ) (HO σ i)) (fun i : Fin N => LX (i : ℕ) (HO σ i)) (fun i => mHX (i : ℕ) (HO σ i)) (fun _ => volume)

theorem lint_zp (F : (∀ i : Fin N, TT (HO σ) i) → ℝ≥0∞) (hF : Measurable fun p => F (zp σ p)) :
    ∫⁻ t, F t ∂(Measure.pi fun i : Fin N => tau (HO σ) i) = ∫⁻ p, F (zp σ p) ∂((Measure.pi fun i : Fin N => mHX (i : ℕ) (HO σ i)).prod (Measure.pi fun i : Fin N => (volume : Measure (LX (i : ℕ) (HO σ i))))) :=
  (mp_unz σ N).lintegral_comp hF

theorem int_zp (F : (∀ i : Fin N, TT (HO σ) i) → ℂ) (hF : Measurable fun p => F (zp σ p)) :
    ∫ t, F t ∂(Measure.pi fun i : Fin N => tau (HO σ) i) = ∫ p, F (zp σ p) ∂((Measure.pi fun i : Fin N => mHX (i : ℕ) (HO σ i)).prod (Measure.pi fun i : Fin N => (volume : Measure (LX (i : ℕ) (HO σ i))))) := by
  rw [← (mp_unz σ N).map_eq, integral_map (mp_unz σ N).measurable.aemeasurable hF.aestronglyMeasurable]
  rfl

end Zip

/-! ## the density at one configuration of the unit lattice -/

section Core

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} {σ : Fam g} {y : Yy (side M 0)}

/-- the family of the held labels from the held variables. -/
theorem glu_Wq (w : ∀ c : ↥σ, HV n c.1) (q : ∀ h : Fin (n + 1), HX (h : ℕ) (HO σ h)) (hq : ∀ h : Fin (n + 1), exH (q h) = glu n σ w h) : glu n σ w = Wq σ q := by
  funext i
  by_cases hi : i < n + 1
  · have h1 : exT (fun i => HX i (HO σ i)) (h00 σ) (n + 1) q i = q ⟨i, hi⟩ := dif_pos hi
    show _ = exH (exT (fun i => HX i (HO σ i)) (h00 σ) (n + 1) q i)
    rw [h1]
    exact (hq ⟨i, hi⟩).symm
  · have h1 : exT (fun i => HX i (HO σ i)) (h00 σ) (n + 1) q i = h00 σ i := dif_neg hi
    show _ = exH (exT (fun i => HX i (HO σ i)) (h00 σ) (n + 1) q i)
    rw [h1]
    refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
    · show ∑ c : ↥σ, (if e : i < n + 1 ∧ x ∈ HO (g := g) {c.1} i then _ else 0) = if e : x ∈ HO σ i then (0 : ℂ) else 0
      rw [sum_eq_zero fun c _ => dif_neg fun e => hi e.1]
      split_ifs <;> rfl
    · show ∑ c : ↥σ, (if e : i < n + 1 ∧ b.1.1 ∈ HO (g := g) {c.1} i then _ else 0) = if e : b.1.1 ∈ HO σ i then (0 : ℝ) else 0
      rw [sum_eq_zero fun c _ => dif_neg fun e => hi e.1]
      split_ifs <;> rfl

theorem fldC_seI [LamR] (c : Str g.p) (w : HV n c) (l : {r : Pl (5 * side M n) // r ∈ Pfc n c} → ℤ) : ∀ i, P.fldC n c y (seI w l) i = P.fldC n c y w i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    show P.cn i {c} (P.fldC n c y (seI w l) i) (gluc n c w) 0 = P.cn i {c} (P.fldC n c y w i) (gluc n c w) 0
    rw [ih]

/-- the factor of a component without integers does not depend on the integers. -/
theorem kt_seI [LamR] (c : Str g.p) (w : HV n c) (l : {r : Pl (5 * side M n) // r ∈ Pfc n c} → ℤ) :
    ((∏ h ∈ range (n + 1), P.kC n c y (seI w l) h) * ∏ h ∈ range n, P.tC n c y (seI w l) K h) = (∏ h ∈ range (n + 1), P.kC n c y w h) * ∏ h ∈ range n, P.tC n c y w K h := by
  have h1 : ∀ h, P.kC n c y (seI w l) h = P.kC n c y w h := fun h => by unfold RPar.kC; simp only [fldC_seI]
  have h2 : ∀ h, P.tC n c y (seI w l) K h = P.tC n c y w K h := fun h => by unfold RPar.tC RPar.numC; simp only [fldC_seI]
  simp only [h1, h2]

theorem Dt_eq [LamR] (w : ∀ c : ↥σ, HV n c.1) : Dt P K n σ y w = ∏ c : ↥σ, ((∏ h ∈ range (n + 1), P.kC n c.1 y (w c) h) * ∏ h ∈ range n, P.tC n c.1 y (w c) K h) := by
  unfold Dt kP tP
  rw [prod_comm, prod_comm (s := range n), prod_mul_distrib]

/-- the product of the region factors, where the conditions on the unit lattice hold. -/
theorem prod_Rgc [LamR] (hu : ∀ c : ↥σ, P.uC c.1 y K = 1) (w : ∀ c : ↥σ, HV n c.1) (l : Lf n σ) :
    ∏ c : ↥σ, P.Rgc n c.1 y (seI (w c) (l c)) K X = Bz P K n X σ y w l * (Dt P K n σ y w : ℂ) := by
  rw [Dt_eq]
  unfold Bz
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  rw [Rgc_eq, hu c, mul_one, kt_seI]
  push_cast
  rfl

end Core

end OsP

end

end PaperLean
