import PaperThCG
import PaperToolProof
import PaperGoodOfBounds
import PaperPinF
import PaperIntB
import PaperShpProof
import PaperEnlProof
import PaperUnrProof
import PaperRegSum
import PaperKepE
import PaperHeldProof
import PaperGeoProof
import PaperVacZProof

/-!
# The pointwise bound of the factors of a family of components (T9, T10): `ptBd : PtBd`

Hypotheses: `EnLow`, `InterBd`, `FarTot`, `FormH`, `LocHyp`. Parts: A the extension of the labels by the minimiser of the form; B (7.1) at the extended labels, the ties; C the region factors against the tower of centres; D what is kept, the product of the factors; E the exponent, everything together for one family; F the numbers; G the costs; H the assembly.
-/

set_option autoImplicit false

/-!
# `PtBd`, part A: the extension of the labels by the minimiser of the form; sums over the labels

Statements:
 `dist_le`   : dT ≤ cubeDist1 ;
 `sum_lab`   : ∑_u f (own u) = 4 ∑_q f q ;
 `quadExt`   : with z := H⁻¹(·, W) (H⁻¹|_W)⁻¹ x : z = x on W and <z, H z> = <x, (H⁻¹|_W)⁻¹ x> ;
 `ext_lab`   : z decays: |z u| ≤ Cx p exp(-νx d(u, W)), the constants depend on the constants of the form only.
-/

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas
open RecB.GenPK80.GTiIface (dVar)

namespace PtP

theorem dist_le {R : ℕ} [NeZero R] (x y : Cube R) : dT x y ≤ RecB.GenPK80.GTiIface.cubeDist1 x y := by
  refine Finset.sup_le fun i _ => ?_
  exact Finset.single_le_sum (f := fun k : Fin 3 => min ((x k - y k).val) ((y k - x k).val)) (fun k _ => Nat.zero_le _) (mem_univ i)

/-- every cube carries four labels. -/
theorem sum_lab {R : ℕ} [NeZero R] (f : Cube R → ℝ) : ∑ u : A0Var R, f (own u) = 4 * ∑ q, f q := by
  rw [← sum_fiberwise (univ : Finset (A0Var R)) own fun u => f (own u), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have h1 : ∀ u ∈ univ.filter (fun u : A0Var R => own u = q), f (own u) = f q := fun u hu => by rw [(mem_filter.1 hu).2]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have h2 : (univ.filter fun u : A0Var R => own u = q) = lab {q} := by unfold lab; ext u; simp
  rw [h2, TcP.card_lab4, card_singleton]
  norm_num

theorem card4 {R : ℕ} [NeZero R] (T : Finset (Cube R)) (q : Cube R) {D : DecidablePred fun u : ↥(lab T) => own u.1 = q} : (univ.filter fun u : ↥(lab T) => own u.1 = q).card ≤ 4 := by
  have h2 : (lab {q}).card = 4 := by rw [TcP.card_lab4, card_singleton]
  rw [← h2]
  refine card_le_card_of_injOn (fun u : ↥(lab T) => u.1) (fun u hu => ?_) fun u _ v _ h => Subtype.ext h
  have := (mem_filter.1 hu).2
  simp [lab, this]

section Mat
variable {U : Type} [Fintype U] [DecidableEq U]

/-- the extension. -/
def zEx (H : Matrix U U ℝ) (W : Finset U) (x : U → ℝ) : U → ℝ := fun u => ∑ v : ↥W, H⁻¹ u v.1 * (((H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ))⁻¹ *ᵥ fun a : ↥W => x a.1) v

theorem zEx_mul (H : Matrix U U ℝ) (W : Finset U) (x : U → ℝ) : zEx H W x = H⁻¹ *ᵥ PRF1P.ext W (((H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ))⁻¹ *ᵥ fun a : ↥W => x a.1) := by
  funext u
  show _ = ∑ v, H⁻¹ u v * PRF1P.ext W _ v
  rw [← sum_subset (subset_univ W) fun v _ hv => by unfold PRF1P.ext; rw [dif_neg hv, mul_zero], ← sum_coe_sort W]
  exact sum_congr rfl fun v _ => by unfold PRF1P.ext; rw [dif_pos v.2]

theorem quadExt {H : Matrix U U ℝ} (hH : H.PosDef) (W : Finset U) (x : U → ℝ) : (∀ u ∈ W, zEx H W x u = x u) ∧
    zEx H W x ⬝ᵥ (H *ᵥ zEx H W x) = (fun u : ↥W => x u.1) ⬝ᵥ ((H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ)⁻¹ *ᵥ fun u : ↥W => x u.1) := by
  have hS := TcP.Qw_pos (W := W) hH
  have hdQ : IsUnit H.det := hH.det_pos.ne'.isUnit
  have hdS : IsUnit (H⁻¹.submatrix (Subtype.val : ↥W → U) Subtype.val).det := hS.det_pos.ne'.isUnit
  have h1 : (fun u : ↥W => zEx H W x u.1) = fun u : ↥W => x u.1 := by
    have : (fun u : ↥W => zEx H W x u.1) = (H⁻¹.submatrix (Subtype.val : ↥W → U) Subtype.val) *ᵥ ((H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ)⁻¹ *ᵥ fun a : ↥W => x a.1) := rfl
    rw [this, mulVec_mulVec, mul_nonsing_inv _ hdS, one_mulVec]
  refine ⟨fun u hu => congrFun h1 ⟨u, hu⟩, ?_⟩
  have h2 : H *ᵥ zEx H W x = PRF1P.ext W (((H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ))⁻¹ *ᵥ fun a : ↥W => x a.1) := by
    rw [zEx_mul, mulVec_mulVec, mul_nonsing_inv _ hdQ, one_mulVec]
  rw [h2, dotProduct_comm, TcP.ext_dot, h1, dotProduct_comm]

end Mat

/-- Combes-Thomas for the inverse, for any decidable equality. -/
theorem ctL {c C ν₀ : ℝ} {n₀ : ℕ} (hc : 0 < c) (hcC : c ≤ C) (hν : 0 < ν₀) : ∃ ν₁ K₁ : ℝ, 0 < ν₁ ∧ 0 < K₁ ∧ ∀ (Q L : Type) [Fintype Q] [Fintype L] [iL : DecidableEq L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d →
    (∀ q, ∀ {D : DecidablePred fun u => cb u = q}, (univ.filter fun u => cb u = q).card ≤ n₀) → ∀ B : Matrix L L ℝ, B.IsSymm → (∀ y : L → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) → (∀ y : L → ℝ, y ⬝ᵥ (B *ᵥ y) ≤ C * (y ⬝ᵥ y)) →
      (∀ u u', |B u u'| ≤ C * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))) → ∀ u u', |B⁻¹ u u'| ≤ K₁ * Real.exp (-ν₁ * (d (cb u) (cb u') : ℝ)) := by
  obtain ⟨ν₁, K₁, hν1, _, hK1, hCT⟩ := combesThomas c C ν₀ n₀ hc hcC hν
  obtain ⟨κ, _, _, hCT⟩ := hCT 1 le_rfl
  refine ⟨ν₁, K₁ / c, hν1, by positivity, fun Q L _ _ iL d cb hQ hn B h1 h2 h3 h4 u u' => ?_⟩
  obtain ⟨_, h5, _⟩ := hCT Q L d cb hQ (fun q => hn q) B h1 h2 h3 h4
  have h6 := h5 0 le_rfl u u'
  rw [zero_smul, add_zero, add_zero] at h6
  have e : iL = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst e
  exact h6

/-- floor, ceiling and symmetry of the marginal of the inverse. -/
theorem sub_fl {U : Type} [Fintype U] [DecidableEq U] {H : Matrix U U ℝ} (hH : H.PosDef) (hs : H.IsSymm) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hf : ∀ y : U → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y))
    (hu : ∀ y : U → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ C * (y ⬝ᵥ y)) (W : Finset U) : (H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ).IsSymm ∧
      (∀ y : ↥W → ℝ, 1 / C * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ) *ᵥ y)) ∧ ∀ y : ↥W → ℝ, y ⬝ᵥ ((H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥W ↥W ℝ) *ᵥ y) ≤ 1 / c * (y ⬝ᵥ y) := by
  refine ⟨?_, fun y => ?_, fun y => ?_⟩
  · have h1 : (H⁻¹).IsSymm := by rw [IsSymm, transpose_nonsing_inv, hs]
    ext i j
    exact congrFun (congrFun h1 i.1) j.1
  · rw [one_div, ← PRF1P.DataA.ext_quad_P1AS6, ← PRF1P.DataA.normExtP1AS3H]
    exact Sec8.quad_inv_ge hH hC hu _
  · rw [one_div, ← PRF1P.DataA.ext_quad_P1AS6, ← PRF1P.DataA.normExtP1AS3H]
    exact Sec8.quad_inv_le hH hc hf _

/-- sums over the labels over a set of cubes. -/
theorem sum_over {R : ℕ} [NeZero R] (W : Finset (Cube R)) (f : Cube R → ℝ) (hf : ∀ q, 0 ≤ f q) : ∑ v : ↥(lab W), f (own v.1) ≤ 4 * ∑ q, f q := by
  rw [← sum_lab, sum_coe_sort (lab W) fun v => f (own v)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _

/-- the entries of the marginal of the inverse and of its inverse. -/
theorem marg_dec {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ K ν : ℝ, 0 < K ∧ 0 < ν ∧ ∀ (R : ℕ) [NeZero R] (H : Matrix (A0Var R) (A0Var R) ℝ), H.IsSymm → (∀ y : A0Var R → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)) →
    (∀ y : A0Var R → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ C * (y ⬝ᵥ y)) → (∀ u v, |H⁻¹ u v| ≤ C * Real.exp (-(1 / C) * (dT (own u) (own v) : ℝ))) → ∀ W : Finset (Cube R),
      ∀ u u' : ↥(lab W), |(H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(lab W) ↥(lab W) ℝ)⁻¹ u u'| ≤ K * Real.exp (-ν * (dT (own u.1) (own u'.1) : ℝ)) := by
  have hν : 0 < 1 / C := by positivity
  have hc' : 1 / C ≤ max (1 / C) (max (1 / c) C) := le_max_left _ _
  obtain ⟨ν₁, K₁, hν1, hK1, hCT⟩ := ctL (n₀ := 4) hν hc' hν
  refine ⟨K₁, ν₁, hK1, hν1, fun R _ H hs hf hu hd W => ?_⟩
  obtain ⟨s1, s2, s3⟩ := sub_fl (posDef_of_floor hc hs hf) hs hc hC hf hu (lab W)
  refine hCT (Cube R) ↥(lab W) dT (fun u => own u.1) MiP.cubesT (fun q {D} => card4 W q) _ s1 s2 (fun y => (s3 y).trans ?_) fun u u' => (hd u.1 u'.1).trans ?_
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sum_nonneg fun i _ => mul_self_nonneg _)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le

/-- **the extension of the labels over `W`** with its decay. -/
theorem ext_lab {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ Cx νx : ℝ, 1 ≤ Cx ∧ 0 < νx ∧ ∀ (R : ℕ) [NeZero R] (H : Matrix (A0Var R) (A0Var R) ℝ), H.IsSymm → (∀ y : A0Var R → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)) →
    (∀ y : A0Var R → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ C * (y ⬝ᵥ y)) → (∀ u v, |H⁻¹ u v| ≤ C * Real.exp (-(1 / C) * (dVar u v : ℝ))) → ∀ W : Finset (Cube R), W.Nonempty → ∀ (x : A0Var R → ℝ) (p : ℝ), 0 ≤ p → (∀ u ∈ lab W, |x u| ≤ p) →
      ∀ u, ∃ q ∈ W, |zEx H (lab W) x u| ≤ Cx * p * Real.exp (-νx * (dT (own u) q : ℝ)) := by
  have hν : 0 < 1 / C := by positivity
  obtain ⟨K₁, ν₁, hK1, hν1, hCT⟩ := marg_dec hc hC
  obtain ⟨S1, hS1, hS1'⟩ := Sec8.lattice_sum hν1
  have hν2 : 0 < 1 / (2 * C) := by positivity
  obtain ⟨S2, hS2, hS2'⟩ := Sec8.lattice_sum hν2
  refine ⟨max 1 (C * (4 * S2) * (K₁ * (4 * S1))), 1 / (2 * C), le_max_left _ _, hν2, fun R _ H hs hf hu hd W hW x p hp hx u => ?_⟩
  have hdv : ∀ u v : A0Var R, |H⁻¹ u v| ≤ C * Real.exp (-(1 / C) * (dT (own u) (own v) : ℝ)) := fun u v => (hd u v).trans (by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    have : (dT (own u) (own v) : ℝ) ≤ dVar u v := by exact_mod_cast dist_le (own u) (own v)
    have := mul_le_mul_of_nonneg_left this hν.le
    linarith)
  have h2 := hCT R H hs hf hu hdv W
  unfold zEx
  generalize (H⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(lab W) ↥(lab W) ℝ)⁻¹ = Bi at h2 ⊢
  have h3 : ∀ v : ↥(lab W), |(Bi *ᵥ fun a : ↥(lab W) => x a.1) v| ≤ K₁ * (4 * S1) * p := fun v => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : ↥(lab W), |Bi v a * x a.1| ≤ ∑ a : ↥(lab W), K₁ * p * Real.exp (-ν₁ * (dT (own v.1) (own a.1) : ℝ)) := by
          refine sum_le_sum fun a _ => ?_
          rw [abs_mul]
          calc |Bi v a| * |x a.1| ≤ (K₁ * Real.exp (-ν₁ * (dT (own v.1) (own a.1) : ℝ))) * p := mul_le_mul (h2 v a) (hx a.1 a.2) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = K₁ * p * ∑ a : ↥(lab W), Real.exp (-ν₁ * (dT (own v.1) (own a.1) : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ K₁ * p * (4 * S1) := by
          refine mul_le_mul_of_nonneg_left ((sum_over W (fun q => Real.exp (-ν₁ * (dT (own v.1) q : ℝ))) fun _ => (Real.exp_pos _).le).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hS1' R (own v.1)) (by norm_num)
      _ = _ := by ring
  generalize (Bi *ᵥ fun a : ↥(lab W) => x a.1) = Y at h3 ⊢
  -- the nearest cube
  obtain ⟨q₀, hq₀, hmin⟩ := exists_min_image W (fun q => dT (own u) q) hW
  refine ⟨q₀, hq₀, (abs_sum_le_sum_abs _ _).trans ?_⟩
  set D := K₁ * (4 * S1) * p with hD
  have hD0 : 0 ≤ D := by positivity
  calc ∑ v : ↥(lab W), |H⁻¹ u v.1 * Y v| ≤ ∑ v : ↥(lab W), C * D * Real.exp (-(1 / (2 * C)) * (dT (own u) q₀ : ℝ)) * Real.exp (-(1 / (2 * C)) * (dT (own u) (own v.1) : ℝ)) := by
        refine sum_le_sum fun v _ => ?_
        rw [abs_mul]
        have hv : own v.1 ∈ W := by have := v.2; simpa [lab] using this
        have h4 : (dT (own u) q₀ : ℝ) ≤ dT (own u) (own v.1) := by exact_mod_cast hmin _ hv
        have h5 : Real.exp (-(1 / C) * (dT (own u) (own v.1) : ℝ)) ≤ Real.exp (-(1 / (2 * C)) * (dT (own u) q₀ : ℝ)) * Real.exp (-(1 / (2 * C)) * (dT (own u) (own v.1) : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h6 := mul_le_mul_of_nonneg_left h4 hν2.le
          have h7 : 1 / C = 1 / (2 * C) + 1 / (2 * C) := by field_simp; norm_num
          rw [h7]; linarith
        calc |H⁻¹ u v.1| * |Y v| ≤ (C * Real.exp (-(1 / C) * (dT (own u) (own v.1) : ℝ))) * D := mul_le_mul (hdv u v.1) (h3 v) (abs_nonneg _) (by positivity)
          _ ≤ (C * (Real.exp (-(1 / (2 * C)) * (dT (own u) q₀ : ℝ)) * Real.exp (-(1 / (2 * C)) * (dT (own u) (own v.1) : ℝ)))) * D := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC.le) hD0
          _ = _ := by ring
    _ = C * D * Real.exp (-(1 / (2 * C)) * (dT (own u) q₀ : ℝ)) * ∑ v : ↥(lab W), Real.exp (-(1 / (2 * C)) * (dT (own u) (own v.1) : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ C * D * Real.exp (-(1 / (2 * C)) * (dT (own u) q₀ : ℝ)) * (4 * S2) := by
        refine mul_le_mul_of_nonneg_left ((sum_over W (fun q => Real.exp (-(1 / (2 * C)) * (dT (own u) q : ℝ))) fun _ => (Real.exp_pos _).le).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hS2' R (own u)) (by norm_num)
    _ = (C * (4 * S2) * (K₁ * (4 * S1))) * p * Real.exp (-(1 / (2 * C)) * (dT (own u) q₀ : ℝ)) := by rw [hD]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hp) (Real.exp_pos _).le

end PtP

end

end PaperLean

/-!
# `PtBd`, part B: (7.1) at the extended labels

 `ties_le`  : the sum of the bounds of the ties of a family is at most `#𝒲(σ)` ;
 `gs_le`    : `-∑_c gS c x ≤ -L.tot σ y + |L.tot ∅ y'| + ∑ ties |gT|` for every `y` that agrees with `x` over `𝒲(σ)`, `y'` := `y` put to 0 over `𝒲(σ)`.
-/

open Finset Matrix MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

namespace PtP

section Ties
variable {R : ℕ} [NeZero R] {K : Comps R}

/-- the choice of the numbers of the ties. -/
theorem tie_num {κ' Cq : ℝ} (hκ' : 0 < κ') (hCq : 1 ≤ Cq) : ∃ τ : ℝ, 0 < τ ∧ ∀ (R : ℕ) [NeZero R] (K : Comps R) (σ : Finset K.C) (θ r : ℝ), K.Sep σ → 0 ≤ θ → θ ≤ τ → 1 / τ ≤ r →
    (∀ c c', K.sep c c' → ∀ z ∈ K.W c, ∀ y ∈ K.W c', r ≤ (dT z y : ℝ)) →
      ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, Cq ^ p.1.card * θ ^ p.2.card * Real.exp (-κ' * (treeLen (p.1 ∪ p.2) : ℝ)) ≤ (K.WW σ).card := by
  obtain ⟨C, hC0, hC⟩ := Sec8.lattice_sum (κ := κ' / 4) (by positivity)
  obtain ⟨δ, τ, hδ0, hδ1, hδC, hδε, hτ0, _, _, hτ2, hτ3, _⟩ := Sec8.exists_tau (κ₀ := 0) hκ' hCq one_pos hC0 one_pos
  refine ⟨τ, hτ0, fun R _ K σ θ r hσ hθ0 hθ hr hfar => ?_⟩
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hCq0 : 0 ≤ Cq := by linarith
  have h2 : θ * Real.exp 0 ≤ δ * (δ / (Cq * Real.exp 0)) := (mul_le_mul_of_nonneg_right hθ (Real.exp_pos _).le).trans hτ2
  have h3 : Cq * Real.exp 0 * Real.exp (-(κ' * r / 16)) ≤ δ := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hτ3
    have := mul_le_mul_of_nonneg_left hr hκ'.le
    linarith
  have h4 := fun z => Sec8.tie_sum (R := R) hθ0 le_rfl (by positivity) hκ' hδ0 hδ1 hCq hr0 h2 h3 (fun x => hC R x) hδC z
  set f : Finset (Cube R) × Finset (Cube R) → ℝ := fun p => Cq ^ p.1.card * θ ^ p.2.card * Real.exp (-κ' * (treeLen (p.1 ∪ p.2) : ℝ)) with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => by rw [hf]; positivity
  have h5 : ∀ p : Finset (Cube R) × Finset (Cube R), K.IsTie σ p.1 p.2 → f p ≤ 1 / 2 * (Sec8.aTie θ κ' Cq r p.1 p.2 * Real.exp (0 * (((p.1 ∪ p.2).card : ℝ) + (treeLen (p.1 ∪ p.2) : ℝ)))) := fun p hp => by
    rw [zero_mul, Real.exp_zero, mul_one]
    unfold Sec8.aTie
    rw [if_pos (Sec8.tie_far hσ hp hfar)]
    refine le_of_eq ?_
    rw [hf]; ring
  calc ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, f p
      ≤ ∑ p ∈ (K.WW σ).biUnion fun z => univ.filter fun p : Finset (Cube R) × Finset (Cube R) => K.IsTie σ p.1 p.2 ∧ z ∈ p.1 ∪ p.2, f p := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => hf0 _
        have hp := (mem_filter.1 hp).2
        obtain ⟨z, hz⟩ := hp.1
        exact mem_biUnion.2 ⟨z, hp.2.2.1 hz, mem_filter.2 ⟨mem_univ _, hp, mem_union_left _ hz⟩⟩
    _ ≤ ∑ z ∈ K.WW σ, ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2 ∧ z ∈ p.1 ∪ p.2, f p := sum_biUnion_le' _ _ _ hf0
    _ ≤ ∑ z ∈ K.WW σ, 1 := by
        refine sum_le_sum fun z _ => ?_
        calc ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2 ∧ z ∈ p.1 ∪ p.2, f p
            ≤ ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2 ∧ z ∈ p.1 ∪ p.2, 1 / 2 * (Sec8.aTie θ κ' Cq r p.1 p.2 * Real.exp (0 * (((p.1 ∪ p.2).card : ℝ) + (treeLen (p.1 ∪ p.2) : ℝ)))) :=
              sum_le_sum fun p hp => h5 p (mem_filter.1 hp).2.1
          _ ≤ ∑ p : Finset (Cube R) × Finset (Cube R) with (p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card) ∧ z ∈ p.1 ∪ p.2, 1 / 2 * (Sec8.aTie θ κ' Cq r p.1 p.2 * Real.exp (0 * (((p.1 ∪ p.2).card : ℝ) + (treeLen (p.1 ∪ p.2) : ℝ)))) := by
              refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => mul_nonneg (by norm_num) (mul_nonneg (Sec8.aTie_nonneg hθ0 hCq0 _ _) (Real.exp_pos _).le)
              have hp := (mem_filter.1 hp).2
              exact mem_filter.2 ⟨mem_univ _, ⟨hp.1.1, hp.1.2.1⟩, hp.2⟩
          _ ≤ 1 := by
              rw [← mul_sum]
              have := h4 z
              linarith
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

end Ties

section Link
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C}

/-- the labels put to 0 over `𝒲(σ)`. -/
def offW (σ : Finset (P.cmp n sR hB).C) (y : A0Var M → ℝ) : A0Var M → ℝ := fun u => if u ∈ lab ((P.cmp n sR hB).WW σ) then 0 else y u

/-- the residues off `𝒲(σ)` are the exponent of the empty family at the labels put to 0 over `𝒲(σ)`. -/
theorem res_eq (L : Local (P.cmp n sR hB)) (E : Expo (P.cmp n sR hB)) (hR : E.gR = Sec6.dRes L) (κ' : ℝ) (y : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) :
    ∑ A : Finset (Cube M) with A.Nonempty ∧ Disjoint A ((P.cmp n sR hB).WW σ), Sec6.dRes L A y = L.tot ∅ (offW σ y) w - L.tot ∅ (fun _ => 0) w := by
  have h1 := Sec6.formula L κ' (Sec6.Sep_empty (P.cmp n sR hB)) (offW σ y) w
  have h2 : ∑ p : Finset (Cube M) × Finset (Cube M) with (P.cmp n sR hB).IsTie ∅ p.1 p.2, Sec6.dTie L κ' p.1 p.2 ((P.cmp n sR hB).hit ∅ p.1) (offW σ y) w = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have h3 := (mem_filter.1 hp).2
    obtain ⟨z, hz⟩ := h3.1
    have h4 := h3.2.2.1 hz
    rw [Sec6.WW_empty] at h4
    exact absurd h4 (notMem_empty z)
  rw [h2, sum_empty, add_zero, add_zero] at h1
  rw [h1, add_sub_cancel_left]
  refine sum_subset_zero_on_sdiff (fun A hA => ?_) (fun A hA => ?_) fun A hA => ?_
  · have hA := (mem_filter.1 hA).2
    refine mem_filter.2 ⟨mem_univ _, hA.1, ?_⟩
    rw [Sec6.WW_empty]; exact disjoint_empty_right _
  · obtain ⟨h5, h6⟩ := mem_sdiff.1 hA
    have h7 : ¬ Disjoint A ((P.cmp n sR hB).WW σ) := fun h => h6 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h5).2.1, h⟩)
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h7
    refine Sec6.dRes_zero L A _ ⟨z, hz, fun u hu => ?_⟩
    have h8 : own u = z := mem_singleton.1 ((IsP.mem_lab _ u).1 hu)
    exact if_pos ((IsP.mem_lab _ u).2 (h8 ▸ hz'))
  · have hA := (mem_filter.1 hA).2
    have h9 := E.gR_reads A y (offW σ y) fun u hu => by
      have h5 : u ∉ lab ((P.cmp n sR hB).WW σ) := fun h => disjoint_left.1 hA.2 ((IsP.mem_lab _ u).1 hu) ((IsP.mem_lab _ u).1 h)
      exact (if_neg h5).symm
    rw [hR] at h9
    exact h9

/-- **(7.1) solved for the terms of the components.** -/
theorem gs_le [LamR] (hσ : (P.cmp n sR hB).Sep σ) {γ K Pw κ' Ck : ℝ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K Pw κ' Ck X L E)
    (x y : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u) :
    -∑ c ∈ σ, E.gS c x (w c) ≤ -L.tot σ y w + |L.tot ∅ (offW σ y) w| + ∑ p : Finset (Cube M) × Finset (Cube M) with (P.cmp n sR hB).IsTie σ p.1 p.2, |E.gT p.1 p.2 ((P.cmp n sR hB).hit σ p.1) y w| := by
  have h1 := Sec6.formula L κ' hσ y w
  rw [res_eq (σ := σ) L E hE.gR κ' y w, IsP.tot_empty w hE.tot] at h1
  have h2 : ∑ c ∈ σ, E.gS c x (w c) = ∑ c ∈ σ, Sec6.dSing L c y (w c) := sum_congr rfl fun c hc => by
    rw [← hE.gS]
    refine E.gS_reads c (w c) x y fun u hu => (hxy u ?_).symm
    exact (IsP.mem_lab _ u).2 (mem_biUnion.2 ⟨c, hc, (IsP.mem_lab _ u).1 (mem_sdiff.1 hu).1⟩)
  have h3 : ∑ p : Finset (Cube M) × Finset (Cube M) with (P.cmp n sR hB).IsTie σ p.1 p.2, Sec6.dTie L κ' p.1 p.2 ((P.cmp n sR hB).hit σ p.1) y w ≤
      ∑ p : Finset (Cube M) × Finset (Cube M) with (P.cmp n sR hB).IsTie σ p.1 p.2, |E.gT p.1 p.2 ((P.cmp n sR hB).hit σ p.1) y w| := by
    rw [hE.gT]
    exact sum_le_sum fun p _ => le_abs_self _
  have h4 := le_abs_self (L.tot ∅ (offW σ y) w)
  rw [h2]
  linarith

end Link

end PtP

end

end PaperLean

/-!
# `PtBd`, part C: the region factors of a family of structures against the tower of centres

For a family `σ` of structures with held variables `w` over the configuration `y₀`, `T := tow`, `F` the true curvature of the finest level:
 `tC_le`, `thC_le`  : the factors of the steps are at most 1 in absolute value ;
 `kC_prod`  : the kernels over the removed sites ;
 `e2_prod`  : the energies of the boxes ;
 `rg_le`    : the product of the region factors ;
 `low_dn`   : half of the energy of the finest level pays for the quartic terms at the held sites and for the curvature at the plaquettes with a free integer.
-/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas FsP

namespace PtP

section Fam
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ} {σ : Fam g} {w : ∀ c : ↥σ, HV n c.1} {y₀ : Yy (side M 0)}

section One
variable {c : Str g.p} {v : HV n c}

theorem num_C [LamR] (hK : 1 ≤ K) {h : ℕ} (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1)) (chi : El (side M h) → ℝ) (W' : Finset (El (side M h)) → ℝ) (V : Finset (El (side M h))) (q : (g.p h).Q) :
    0 ≤ (P.numC n c y₀ v K h chi W').s V q ∧ (P.numC n c y₀ v K h chi W').s V q ≤ (P.numC n c y₀ v K h chi W').w V q ∧ (P.numC n c y₀ v K h chi W').w V q ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := ScP.num_ws hK hp he chi (P.fldC n c y₀ v (h + 1)) (P.fldC n c y₀ v h) W' V q
  have h4 : (P.numC n c y₀ v K h chi W').s V q = (P.numS K h chi (P.fldC n c y₀ v (h + 1)) (P.fldC n c y₀ v h) W').s V q := rfl
  have h5 : (P.numC n c y₀ v K h chi W').w V q = if q ∈ ((g.p h).geo (RR (g := g) {c} (h + 1))).rem' (c.t h).1 (c.t h).2.1 (c.t h).2.2 then (P.numS K h chi (P.fldC n c y₀ v (h + 1)) (P.fldC n c y₀ v h) W').w V q else 1 := rfl
  rw [h4, h5]
  split_ifs
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h1, h2.trans h3, le_rfl⟩

theorem tC_le [LamR] (hK : 1 ≤ K) {h : ℕ} (hp : 0 ≤ P.pk (h + 1)) (he : 0 ≤ P.p.eh (h + 1)) (hst : ((g.p h).geo (RR (g := g) {c} (h + 1))).IsStr (c.t h)) : |P.tC n c y₀ v K h| ≤ 1 := by
  unfold RPar.tC
  split_ifs
  · rw [mul_one]
    refine ScP.Theta_le _ _ (fun e => ?_) (fun V q => num_C hK hp he _ _ V q) (fun _ => ⟨zero_le_one, le_rfl⟩) _ hst
    show 0 ≤ P.chiS h (P.fldC n c y₀ v (h + 1)) (P.fldC n c y₀ v h).1 e ∧ P.chiS h (P.fldC n c y₀ v (h + 1)) (P.fldC n c y₀ v h).1 e ≤ 1
    rcases ScP.chiS_01 (P := P) (P.fldC n c y₀ v (h + 1)) (P.fldC n c y₀ v h).1 e with h3 | h3 <;> rw [h3] <;> norm_num
  · rw [mul_zero, abs_zero]; exact zero_le_one

theorem thC_le [LamR] (hK : 1 ≤ K) (hp : 0 ≤ P.pk (n + 1)) (he : 0 ≤ P.p.eh (n + 1)) (hst : ((g.p n).geo (RR (g := g) {c} (n + 1))).IsStr (c.t n)) : |TsP.thC P n c y₀ v K| ≤ 1 := by
  unfold TsP.thC
  refine ScP.Theta_le _ _ (fun e => ?_) (fun V q => num_C hK hp he _ _ V q) (fun V => ?_) _ hst
  · show 0 ≤ TsP.chC P n c y₀ v e ∧ TsP.chC P n c y₀ v e ≤ 1
    have h1 : TsP.chC P n c y₀ v e = 0 ∨ TsP.chC P n c y₀ v e = 1 := by
      rcases e with x | y₁ | b | q
      · exact ScP.chiS_01 _ _ _
      · exact ScP.chiS_01 _ _ _
      · exact ScP.chiS_01 _ _ _
      · show (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
        split_ifs <;> simp
    rcases h1 with h3 | h3 <;> rw [h3] <;> norm_num
  · show 0 ≤ TsP.wC P n c y₀ v V ∧ TsP.wC P n c y₀ v V ≤ 1
    unfold TsP.wC
    split_ifs <;> norm_num

theorem uC_01 : 0 ≤ P.uC c y₀ K ∧ P.uC c y₀ K ≤ 1 := by unfold RPar.uC; split_ifs <;> norm_num
theorem k3_01 [LamR] : 0 ≤ TsP.k3 P n c y₀ v ∧ TsP.k3 P n c y₀ v ≤ 1 := by unfold TsP.k3; split_ifs <;> norm_num
theorem kC_nn [LamR] (h : ℕ) : 0 ≤ P.kC n c y₀ v h := prod_nonneg fun _ _ => by have := Real.pi_pos; positivity

/-- one region factor. -/
theorem Rgc_le [LamR] (hK : 1 ≤ K) (hN : g.N = n + 1) (hp : ∀ h, h < g.N → 0 ≤ P.pk (h + 1)) (he : ∀ h, h < g.N → 0 ≤ P.p.eh (h + 1)) (hst : ∀ h, h < g.N → ((g.p h).geo (RR (g := g) {c} (h + 1))).IsStr (c.t h))
    {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ} {cX : Fin 2 → ℝ} (hX : ∀ i F, ‖X i F‖ ≤ cX i) :
    ‖P.Rgc n c y₀ v K X‖ ≤ (∏ i ∈ c.mks, max 1 (cX i)) * (TsP.e2 P n c y₀ v * ∏ h ∈ range (n + 1), P.kC n c y₀ v h) := by
  rw [Rgc_eq, TsP.zC_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
  have h1 : ‖∏ i ∈ c.mks, X i (P.ftr n c y₀ v)‖ ≤ ∏ i ∈ c.mks, max 1 (cX i) := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hX i _).trans (le_max_right _ _)
  have he2 : 0 ≤ TsP.e2 P n c y₀ v := (Real.exp_pos _).le
  have hkC : 0 ≤ ∏ h ∈ range (n + 1), P.kC n c y₀ v h := prod_nonneg fun h _ => kC_nn h
  have h2 : |TsP.e2 P n c y₀ v * TsP.k3 P n c y₀ v * TsP.thC P n c y₀ v K| ≤ TsP.e2 P n c y₀ v := by
    rw [abs_mul, abs_mul, abs_of_nonneg he2, abs_of_nonneg k3_01.1, mul_assoc]
    refine mul_le_of_le_one_right he2 (mul_le_one₀ k3_01.2 (abs_nonneg _) (thC_le hK (hp n (by omega)) (he n (by omega)) (hst n (by omega))))
  have h3 : |(∏ h ∈ range (n + 1), P.kC n c y₀ v h) * (∏ h ∈ range n, P.tC n c y₀ v K h) * P.uC c y₀ K| ≤ ∏ h ∈ range (n + 1), P.kC n c y₀ v h := by
    rw [abs_mul, abs_mul, abs_of_nonneg hkC, abs_of_nonneg uC_01.1, mul_assoc]
    refine mul_le_of_le_one_right hkC (mul_le_one₀ ?_ uC_01.1 uC_01.2)
    rw [abs_prod]
    refine Finset.prod_le_one₀ (fun h _ => abs_nonneg _) fun h hh => ?_
    have hh := mem_range.1 hh
    exact tC_le hK (hp h (by omega)) (he h (by omega)) (hst h (by omega))
  exact mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) he2) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _))

end One

/-! ## the energies -/

/-- the shifts along the tower, as live labels. -/
abbrev vT [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) : ∀ i, Lb (side M i) → ℝ := EwP.sv P σ (glu n σ w) y₀
/-- the energy density of the finest level with the true curvature. -/
def dnT [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) (x : Si (side M (n + 1))) : ℝ :=
  EwP.dN P.p.e₀ P.p.x₀ (TsP.Yt P y₀ (vT P n σ w y₀) w) (TsP.Fm P y₀ (vT P n σ w y₀) w) x

theorem dnT_nn [LamR] (x : Si (side M (n + 1))) : 0 ≤ dnT P n σ w y₀ x := by
  unfold dnT EwP.dN
  positivity

/-- **the energies of the boxes.** -/
theorem e2_prod [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) : ∏ c : ↥σ, TsP.e2 P n c.1 y₀ (w c) =
    Real.exp (-(∑ x, dnT P n σ w y₀ x - ∑ q ∈ univ \ RR σ (n + 1), (P.topF (n + 1)).mS σ (P.tow σ (glu n σ w) y₀ (n + 1)) (glu n σ w) q +
      ∑ x ∈ RR σ (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.tow σ (glu n σ w) y₀ (n + 1)).1 x‖ ^ 2 - P.p.x₀ ^ 2))) := by
  have h0 := TsP.energy (P := P) (w := w) (y := y₀) (v := vT P n σ w y₀) hσ hh he
  have hY : P.tow σ (glu n σ w) y₀ (n + 1) = P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1) := EwP.tow_fld P σ (glu n σ w) y₀ (n + 1)
  rw [hY]
  have h1 : ∏ c : ↥σ, TsP.e2 P n c.1 y₀ (w c) = Real.exp (-∑ c : ↥σ, (∑ x ∈ RR {c.1} (n + 1), TsP.Sx (m := 5 * side M n) P.p.e₀ P.p.x₀ P.μ₀ (P.fldC n c.1 y₀ (w c) (n + 1)) (P.ftr n c.1 y₀ (w c)) x +
        1 / 2 * ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 y₀ (w c) q ^ 2 - P.fpr n c.1 y₀ (w c) q ^ 2))) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun c _ => ?_
    rw [TsP.e2_eq]
    congr 1; ring
  rw [h1]
  refine congrArg (fun t : ℝ => Real.exp (-t)) ?_
  have h2 : ∑ x, TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ (vT P n σ w y₀) w) (TsP.Fm P y₀ (vT P n σ w y₀) w) x = ∑ x, dnT P n σ w y₀ x +
      ∑ x : Si (side M (n + 1)), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 x‖ ^ 2 - P.p.x₀ ^ 2) := by
    refine Eq.trans ?_ sum_add_distrib
    exact sum_congr rfl fun x _ => rfl
  have h3 : ∑ x ∈ univ \ TsP.RT n σ, TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ (vT P n σ w y₀) w) (TsP.fp P y₀ (vT P n σ w y₀) w) x =
      ∑ q ∈ univ \ RR σ (n + 1), (P.topF (n + 1)).mS σ (P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)) (glu n σ w) q +
        ∑ x ∈ univ \ RR σ (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 x‖ ^ 2 - P.p.x₀ ^ 2) := by
    refine Eq.trans ?_ sum_add_distrib
    exact sum_congr (Finset.ext fun _ => mem_sdiff.trans mem_sdiff.symm) fun x _ => TsP.Sx_top x
  have h4 := sum_sdiff (subset_univ (RR σ (n + 1))) (f := fun x : Si (side M (n + 1)) => P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 x‖ ^ 2 - P.p.x₀ ^ 2))
  rw [h2, h3] at h0
  linarith

/-- the energy of the finest level outside the boxes. -/
theorem top_out [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) : ∑ q ∈ univ \ RR σ (n + 1), (P.topF (n + 1)).mS σ (P.tow σ (glu n σ w) y₀ (n + 1)) (glu n σ w) q +
    1 / 2 * ∑ c : ↥σ, ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 y₀ (w c) q ^ 2 - P.fpr n c.1 y₀ (w c) q ^ 2) ≤ ∑ x, dnT P n σ w y₀ x := by
  have hY : P.tow σ (glu n σ w) y₀ (n + 1) = P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1) := EwP.tow_fld P σ (glu n σ w) y₀ (n + 1)
  have h1 := EwP.top_en (P := P) (w := w) (y₀ := y₀) (v := vT P n σ w y₀) hσ hh he
  rw [hY, ← h1, EwP.FF_top]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => dnT_nn (P := P) (w := w) (y₀ := y₀) x

/-- **half of the energy of the finest level** pays for what is kept. -/
theorem low_dn [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) : ∑ q ∈ HO σ n, lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.tow σ (glu n σ w) y₀ (n + 1)).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 +
    ∑ c : ↥σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 y₀ (w c) q ^ 2 / 4 ≤ 1 / 2 * ∑ x, dnT P n σ w y₀ x := by
  have hY : P.tow σ (glu n σ w) y₀ (n + 1) = P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1) := EwP.tow_fld P σ (glu n σ w) y₀ (n + 1)
  rw [hY]
  set F : Pl (side M (n + 1)) → ℝ := TsP.Fm P y₀ (vT P n σ w y₀) w with hF
  have h1 : ∀ x : Si (side M (n + 1)), lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 x‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 + 1 / 4 * ∑ r ∈ univ.filter (fun r : Pl (side M (n + 1)) => r.1 = x), F r ^ 2 ≤
      1 / 2 * dnT P n σ w y₀ x := fun x => by
    have h2 : dnT P n σ w y₀ x = 1 / 2 * ∑ μ : Fin 3, ‖covD (cl (P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).2) (P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 (x, μ)‖ ^ 2 +
      lamR * P.p.e₀ ^ 2 * (‖(P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 x‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 + 1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (side M (n + 1)) => r.1 = x), F r ^ 2 := rfl
    have h3 : 0 ≤ ∑ μ : Fin 3, ‖covD (cl (P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).2) (P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 (x, μ)‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h4 := mul_le_mul_of_nonneg_right lamLo_le (by positivity : 0 ≤ P.p.e₀ ^ 2 * (‖(P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 x‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2)
    rw [h2]
    linarith
  have h2 := sum_le_sum fun (x : Si (side M (n + 1))) (_ : x ∈ univ) => h1 x
  have e1 : ∑ x : Si (side M (n + 1)), 1 / 4 * ∑ r ∈ univ.filter (fun r : Pl (side M (n + 1)) => r.1 = x), F r ^ 2 = 1 / 4 * ∑ r, F r ^ 2 := by
    rw [← mul_sum, sum_fiberwise (univ : Finset (Pl (side M (n + 1)))) (fun r => r.1) fun r => F r ^ 2]
  have e2 : ∑ x, 1 / 2 * dnT P n σ w y₀ x = 1 / 2 * ∑ x, dnT P n σ w y₀ x := (mul_sum _ _ _).symm
  rw [sum_add_distrib, e1, e2] at h2
  have h3 : ∑ q ∈ HO σ n, lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 ≤
      ∑ x : Si (side M (n + 1)), lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.fldV σ (glu n σ w) y₀ (vT P n σ w y₀) (n + 1)).1 x‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have h4 : ∑ c : ↥σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 y₀ (w c) q ^ 2 / 4 ≤ 1 / 4 * ∑ r : Pl (side M (n + 1)), F r ^ 2 := by
    have h5 := TsP.sum_fam (univ : Finset ↥σ) (A := (univ : Finset ↥σ).biUnion fun c => Pfc n c.1) (a := fun c => Pfc n c.1) (f := fun r => F r ^ 2 / 4) (fc := fun c q => P.ftr n c.1 y₀ (w c) q ^ 2 / 4) (fun e => mem_biUnion)
      (fun c _ c' _ hn q a1 a2 => hn (TsP.pfc_one hσ hh (TsP.pfc_held hh c.1 a1) a2)) (fun c _ q hq => by
        show F q ^ 2 / 4 = _
        rw [hF, TsP.Fm_held hσ hh he c (TsP.pfc_held hh c.1 hq)])
    rw [← h5, mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => by positivity).trans (le_of_eq (sum_congr rfl fun r _ => by ring))
  linarith

/-- the kernels over the removed sites, along the tower. -/
def KerI [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) : ℝ :=
  ∑ h ∈ range g.N, ∑ y₁ ∈ RR σ h, kerX (P.tow σ (glu n σ w) y₀ h) (P.tow σ (glu n σ w) y₀ (h + 1)) y₁

theorem kC_prod [LamR] (hσ : IsFam g σ) (hN : g.N = n + 1) : ∏ c : ↥σ, ∏ h ∈ range (n + 1), P.kC n c.1 y₀ (w c) h =
    (∏ h ∈ range g.N, ∏ y₁ ∈ RR σ h, Real.pi⁻¹ * Real.exp (-(1 / 2) * kerX (P.tow σ (glu n σ w) y₀ h) (P.tow σ (glu n σ w) y₀ (h + 1)) y₁)) * Real.exp (-(1 / 2) * KerI P n σ w y₀) := by
  unfold KerI
  rw [prod_comm, mul_sum, Real.exp_sum, hN, ← prod_mul_distrib]
  refine prod_congr rfl fun h hh => ?_
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib, ← FsP.kC_fam (v := vT P n σ w y₀) hσ (show h < g.N by have := mem_range.1 hh; omega), EwP.tow_fld P σ (glu n σ w) y₀ h, EwP.tow_fld P σ (glu n σ w) y₀ (h + 1)]
  refine prod_congr rfl fun y₁ _ => ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **all exponents together**: `G` a lower bound of the energy of the tower with the kernels and the true curvature. -/
theorem en_exp [LamR] (hσ : IsFam g σ) (hN : g.N = n + 1) (he : 0 < P.p.e₀) {G : ℝ} (hG : G ≤ P.Etw σ (glu n σ w) y₀ + KerI P n σ w y₀ + 1 / 2 * ∑ c : ↥σ, ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 y₀ (w c) q ^ 2 - P.fpr n c.1 y₀ (w c) q ^ 2)) :
    (∏ c : ↥σ, TsP.e2 P n c.1 y₀ (w c)) * Real.exp (-(1 / 2) * KerI P n σ w y₀) * Real.exp (-P.Etw σ (glu n σ w) y₀) ≤
      Real.exp (-(G / 2) - ∑ q ∈ HO σ n, lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.tow σ (glu n σ w) y₀ (n + 1)).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 - ∑ c : ↥σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 y₀ (w c) q ^ 2 / 4 -
        ∑ x ∈ RR σ (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.tow σ (glu n σ w) y₀ (n + 1)).1 x‖ ^ 2 - P.p.x₀ ^ 2)) := by
  have hh : n < g.N := by omega
  rw [e2_prod hσ hh he, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := top_out (P := P) (w := w) (y₀ := y₀) hσ hh he
  have h2 := low_dn (P := P) (w := w) (y₀ := y₀) hσ hh he
  have h3 : P.Etw σ (glu n σ w) y₀ = ∑ q ∈ univ \ RR σ (n + 1), (P.topF (n + 1)).mS σ (P.tow σ (glu n σ w) y₀ (n + 1)) (glu n σ w) q +
      ∑ h ∈ range g.N, ∑ y₁ ∈ univ \ RR σ h, kerX (P.tow σ (glu n σ w) y₀ h) (P.tow σ (glu n σ w) y₀ (h + 1)) y₁ := by
    have h5 : ∀ k, k = g.N → ∑ q ∈ univ \ RR σ g.N, (P.Fh g.N).mS σ (P.tow σ (glu n σ w) y₀ g.N) (glu n σ w) q = ∑ q ∈ univ \ RR σ k, (P.topF k).mS σ (P.tow σ (glu n σ w) y₀ k) (glu n σ w) q := by
      rintro k rfl
      have h6 : P.Fh g.N = P.topF g.N := by unfold RPar.Fh; rw [Nat.sub_self]; rfl
      rw [h6]
    unfold RPar.Etw
    rw [h5 (n + 1) hN.symm]
  have h4 : 0 ≤ ∑ h ∈ range g.N, ∑ y₁ ∈ univ \ RR σ h, kerX (P.tow σ (glu n σ w) y₀ h) (P.tow σ (glu n σ w) y₀ (h + 1)) y₁ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [h3] at hG ⊢
  linarith

end Fam

end PtP

end

end PaperLean

/-!
# `PtBd`, part D: what is kept does not depend on the labels off `𝒲(σ)`; the factors `Φ_c` of a family

 `kep_xy`  : `kepF` at `x` and at an extension `y` of `x` over `𝒲(σ)` ;
 `phi_le`  : the product of the factors `Φ_c` is at most the bounds of the observables times the energies, the kernels, the densities and the constants.
-/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas FsP

namespace PtP

section Fam
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n : ℕ} {σ : Fam g} (w : ∀ c : ↥σ, HV n c.1) {y y' : Yy (side M 0)}

theorem tow_RR [LamR] (hσ : IsFam g σ) (H : ∀ c : ↥σ, Agd (HoP.S0 P c.1) y y') {h : ℕ} (hh : h ≤ g.N) {q : Si (side M h)} (hq : q ∈ RR σ h) : (P.tow σ (glu n σ w) y h).1 q = (P.tow σ (glu n σ w) y' h).1 q := by
  rw [GeP.RR_union hσ hh] at hq
  obtain ⟨c, hc, h1⟩ := mem_biUnion.1 hq
  rw [EwP.tow_fld P σ (glu n σ w) y h, EwP.tow_fld P σ (glu n σ w) y' h]
  exact ((fld_RR hσ ⟨c, hc⟩ h hh).1 q h1).trans (((HoP.ag_RR (w ⟨c, hc⟩) (H ⟨c, hc⟩) h hh).1 q h1).trans ((fld_RR hσ ⟨c, hc⟩ h hh).1 q h1).symm)

theorem tow_HO [LamR] (hσ : IsFam g σ) (H : ∀ c : ↥σ, Agd (HoP.S0 P c.1) y y') {h : ℕ} (hh : h < g.N) {q : Si (side M (h + 1))} (hq : q ∈ HO σ h) : (P.tow σ (glu n σ w) y (h + 1)).1 q = (P.tow σ (glu n σ w) y' (h + 1)).1 q := by
  rw [GeP.HO_union hσ hh] at hq
  obtain ⟨c, hc, h1⟩ := mem_biUnion.1 hq
  rw [EwP.tow_fld P σ (glu n σ w) y (h + 1), EwP.tow_fld P σ (glu n σ w) y' (h + 1)]
  exact ((fld_HO hσ hh ⟨c, hc⟩).1 q h1).trans (((HoP.ag_HO (w ⟨c, hc⟩) (H ⟨c, hc⟩) hh).1 q h1).trans ((fld_HO hσ hh ⟨c, hc⟩).1 q h1).symm)

theorem ker_ag [LamR] (hσ : IsFam g σ) (H : ∀ c : ↥σ, Agd (HoP.S0 P c.1) y y') {h : ℕ} (hh : h < g.N) {q : Si (side M h)} (hq : q ∈ RR σ h) :
    kerX (P.tow σ (glu n σ w) y h) (P.tow σ (glu n σ w) y (h + 1)) q = kerX (P.tow σ (glu n σ w) y' h) (P.tow σ (glu n σ w) y' (h + 1)) q :=
  kerX_agd (tow_RR w hσ H hh.le hq) fun t => tow_HO w hσ H hh ((UnR.mem_HO_iff _ hh _).2 (by rw [show bl (n := side M h) (pt (n := side M h) q t) = q from AvP.bl_pt q t]; exact hq))

end Fam

section Cmp
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR}
  {σ : Finset (P.cmp n sR hB).C} {x y : A0Var M → ℝ} (w : ∀ c, (P.cmp n sR hB).Om c) {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

theorem lab_xy {u : A0Var M} (h : y u = x u) : labF P n σ y w u = labF P n σ x w u := by unfold labF; rw [h]

/-- the configurations of two label vectors that agree over `𝒲(σ)` agree near the regions. -/
theorem cfg_xy (hs : P.s 0 + 1 ≤ g.ρw) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u) {c : (P.cmp n sR hB).C} (hc : c ∈ σ) : Agd (HoP.S0 P c.1) (cfgF P n σ y w) (cfgF P n σ x w) := by
  have key : ∀ z : Si M, z ∈ HoP.S0 P c.1 → ∀ u : A0Var M, own u = z → labF P n σ y w u = labF P n σ x w u := fun z hz u hu => by
    obtain ⟨z', hz', h1⟩ := (ScP.mem_flt.1 hz).2
    refine lab_xy w (hxy u ((IsP.mem_lab _ u).2 (mem_biUnion.2 ⟨c, hc, ?_⟩)))
    rw [hu]
    exact (SbP.mem_enl _ _ _).2 ⟨z', (FsP.mem_ovR0 c.1 z').1 hz', h1.trans hs⟩
  constructor
  · intro z hz
    show (((P.rho + labF P n σ y w (Sum.inl z) : ℝ) : ℂ)) = ((P.rho + labF P n σ x w (Sum.inl z) : ℝ) : ℂ)
    rw [key z hz (Sum.inl z) rfl]
  · intro b hb _
    show Circle.exp (P.p.eh 0 * labF P n σ y w (Sum.inr b)) = Circle.exp (P.p.eh 0 * labF P n σ x w (Sum.inr b))
    rw [key b.1 hb (Sum.inr b) rfl]

theorem RNf_S : RNf (famS P n σ) = σ.biUnion fun c => c.1.RN g.N g.bx g.ρf := by
  ext q
  refine mem_biUnion.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ mem_biUnion.symm)
  · obtain ⟨c, hc, h1⟩ := h
    obtain ⟨c₀, hc₀, e⟩ := mem_image.1 hc
    exact ⟨c₀, hc₀, by rw [e]; exact h1⟩
  · obtain ⟨c, hc, h1⟩ := h
    exact ⟨c.1, mem_image_of_mem _ hc, h1⟩
theorem WWf_S : WWf (famS P n σ) = (P.cmp n sR hB).WW σ := by
  ext q
  refine mem_biUnion.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ mem_biUnion.symm)
  · obtain ⟨c, hc, h1⟩ := h
    obtain ⟨c₀, hc₀, e⟩ := mem_image.1 hc
    exact ⟨c₀, hc₀, by rw [← e] at h1; exact h1⟩
  · obtain ⟨c, hc, h1⟩ := h
    exact ⟨c.1, mem_image_of_mem _ hc, h1⟩

/-- the same for the family of structures. -/
theorem cfg_S (hs : P.s 0 + 1 ≤ g.ρw) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u) (c : ↥(famS P n σ)) : Agd (HoP.S0 P c.1) (cfgF P n σ y w) (cfgF P n σ x w) := by
  obtain ⟨c₀, hc₀, e⟩ := mem_image.1 c.2
  rw [← e]
  exact cfg_xy w hs hxy hc₀

/-- **what is kept reads the labels over `𝒲(σ)` only** (where the held data are admissible). -/
theorem kep_xy [LamR] (hσ : (P.cmp n sR hB).Sep σ) (hN : g.N = n + 1) (hs : P.s 0 + 1 ≤ g.ρw) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u)
    (hy : P.OKw K (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ y w) ∧ P.OKz K (famS P n σ) (cfgF P n σ y w)) (hx : P.OKw K (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ x w) ∧ P.OKz K (famS P n σ) (cfgF P n σ x w)) :
    kepF P n σ y w K = kepF P n σ x w K := by
  have hS : IsFam g (famS P n σ) := IsP.isF hσ
  have H := cfg_S w hs hxy
  have hg : glu n (famS P n σ) (EwP.wS σ w) = heldF P n σ w := EwP.glu_S w
  have h1 := fun {h : ℕ} (hh : h < g.N) {q : Si (side M h)} (hq : q ∈ RR (famS P n σ) h) => ker_ag (P := P) (EwP.wS σ w) hS H hh hq
  have h2 := fun {h : ℕ} (hh : h < g.N) {q : Si (side M (h + 1))} (hq : q ∈ HO (famS P n σ) h) => tow_HO (P := P) (EwP.wS σ w) hS H hh hq
  rw [hg] at h1 h2
  unfold kepF
  dsimp only
  rw [if_pos hy, if_pos hx]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) rfl) ?_
  · exact prod_congr rfl fun h hh => prod_congr rfl fun q hq => by rw [h1 (mem_range.1 hh) hq]
  · refine congrArg (fun t : ℝ => Real.exp (-t)) (sum_congr rfl fun q hq => ?_)
    rw [h2 (show n < g.N by omega) hq]
  · refine congrArg (fun t : ℝ => Real.exp (-t)) (sum_congr rfl fun c hc => sum_congr rfl fun q hq => ?_)
    rw [HoP.ag_ftr (w c).1 (show n < g.N by omega) (cfg_xy w hs hxy hc) (TsP.pfc_held (show n < g.N by omega) c.1 hq)]
  · refine prod_congr rfl fun q hq => ?_
    obtain ⟨c, hc, h3⟩ := mem_biUnion.1 hq
    obtain ⟨c₀, hc₀, e⟩ := mem_image.1 hc
    rw [← e] at h3
    exact congrArg (fun t : ℝ => 1 + t / P.rho) (lab_xy w (hxy (Sum.inl q) ((IsP.mem_lab _ _).2 (mem_biUnion.2 ⟨c₀, hc₀, SbP.RN_WW c₀.1 h3⟩))))

/-- the real factor of a component is at most the densities times the constants. -/
theorem phR_le [LamR] (he : ∀ i, 0 < P.p.eh i) (c : (P.cmp n sR hB).C) (z : A0Var M → ℝ) (hz : ∀ q ∈ c.1.RN g.N g.bx g.ρf, 0 ≤ 1 + z (Sum.inl q) / P.rho) :
    |IsP.phR P n sR hB c z| ≤ (∏ q ∈ c.1.RN g.N g.bx g.ρf, (1 + z (Sum.inl q) / P.rho)) * (∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹) * ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q) := by
  have a1 : ∀ u, 0 ≤ chU P.Pw z u ∧ chU P.Pw z u ≤ 1 := fun u => by rcases IsP.chU_01 P.Pw z u with h | h <;> rw [h] <;> norm_num
  have b1 : 0 ≤ (∏ u ∈ c.1.fl, (1 - chU P.Pw z u)) * ∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU P.Pw z u := mul_nonneg (prod_nonneg fun u _ => sub_nonneg.2 (a1 u).2) (prod_nonneg fun u _ => (a1 u).1)
  have b2 : (∏ u ∈ c.1.fl, (1 - chU P.Pw z u)) * ∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU P.Pw z u ≤ 1 :=
    mul_le_one₀ (Finset.prod_le_one₀ (fun u _ => sub_nonneg.2 (a1 u).2) fun u _ => by linarith [(a1 u).1]) (prod_nonneg fun u _ => (a1 u).1) (Finset.prod_le_one₀ (fun u _ => (a1 u).1) fun u _ => (a1 u).2)
  have b3 : 0 ≤ ∏ q ∈ c.1.RN g.N g.bx g.ρf, (1 + z (Sum.inl q) / P.rho) := prod_nonneg hz
  have b4 : 0 ≤ ∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹ := prod_nonneg fun h _ => prod_nonneg fun q _ => (inv_pos.2 (IsP.Ch_pos (P := P) he h q)).le
  have b5 : 0 ≤ ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q) := prod_nonneg fun q _ => (Real.exp_pos _).le
  unfold IsP.phR
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg b1 b3) b4) b5)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ b4) b5
  exact mul_le_of_le_one_left b3 b2

/-- **the product of the factors `Φ_c`** at an extension of the labels. -/
theorem phi_le [LamR] (hσ : (P.cmp n sR hB).Sep σ) (hN : g.N = n + 1) (hK : 1 ≤ K) (he : ∀ i, 0 < P.p.eh i) (hp : ∀ h, h < g.N → 0 ≤ P.pk (h + 1)) (hs : P.s 0 + 1 ≤ g.ρw) {cX : Fin 2 → ℝ} (hX : ObsX (g := g) n X) (hcX : ∀ i F, ‖X i F‖ ≤ cX i)
    (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X)
    {γ κ' Ck : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u) (hpos : ∀ q, 0 ≤ 1 + labF P n σ y w (Sum.inl q) / P.rho) :
    ∏ c ∈ σ, ‖E.Phi c x (w c)‖ ≤ (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i)) * ((∏ c : ↥(famS P n σ), TsP.e2 P n c.1 (cfgF P n σ y w) (EwP.wS σ w c)) * ∏ c : ↥(famS P n σ), ∏ h ∈ range (n + 1), P.kC n c.1 (cfgF P n σ y w) (EwP.wS σ w c) h) *
      ((∏ q ∈ RNf (famS P n σ), (1 + labF P n σ y w (Sum.inl q) / P.rho)) * (∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹) * Real.exp (∑ q ∈ RR (famS P n σ) 0, P.v0 q)) := by
  have hS : IsFam g (famS P n σ) := IsP.isF hσ
  have h1 : ∀ c ∈ σ, ‖E.Phi c x (w c)‖ ≤ ((∏ i ∈ c.1.mks, max 1 (cX i)) * (TsP.e2 P n c.1 (cfgF P n σ y w) (w c).1 * ∏ h ∈ range (n + 1), P.kC n c.1 (cfgF P n σ y w) (w c).1 h)) *
      ((∏ q ∈ c.1.RN g.N g.bx g.ρf, (1 + IsP.zcl c y (w c) (Sum.inl q) / P.rho)) * (∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹) * ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q)) := fun c hc => by
    have a1 : E.Phi c x (w c) = E.Phi c y (w c) := E.Phi_reads c (w c) x y fun u hu => (hxy u ((IsP.mem_lab _ u).2 (mem_biUnion.2 ⟨c, hc, (IsP.mem_lab _ u).1 (mem_sdiff.1 hu).1⟩))).symm
    rw [a1, hE.Phi, IsP.Phi_eq, IsP.Rgc_z hσ y w hread hs hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have a2 := Rgc_le (P := P) (y₀ := cfgF P n σ y w) (v := (w c).1) hK hN hp (fun h _ => (he (h + 1)).le) (fun h hh => by rw [GeP.RR_single]; exact c.2.1.1 h hh) hcX
    have a3 := phR_le (P := P) (n := n) (hB := hB) he c (IsP.zcl c y (w c)) fun q hq => by
      rw [IsP.zcl_eq hσ y w hc (u := (Sum.inl q : A0Var M)) (IsP.Rc_sub c hq)]
      exact hpos q
    refine mul_le_mul a2 a3 (abs_nonneg _) (mul_nonneg (prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)) (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun h _ => kC_nn h)))
  refine (Finset.prod_le_prod₀ (fun c _ => norm_nonneg _) h1).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, IsP.den_eq hσ y w P.rho, IsP.inv_Ch hσ, IsP.exp_v0 hσ (by omega)]
  have h5 : ∀ f : ∀ c : Str g.p, HV n c → ℝ, ∏ c : ↥(famS P n σ), f c.1 (EwP.wS σ w c) = ∏ c ∈ σ, f c.1 (w c).1 := fun f => by
    rw [← (IsP.eS σ).prod_comp, ← prod_coe_sort σ]
    exact prod_congr rfl fun c _ => by unfold EwP.wS; rw [IsP.eV_apply]; rfl
  rw [h5 fun c v => TsP.e2 P n c (cfgF P n σ y w) v, h5 fun c v => ∏ h ∈ range (n + 1), P.kC n c (cfgF P n σ y w) v h]
  rw [RNf_S]

end Cmp

end PtP

end

end PaperLean

/-!
# `PtBd`, part E: the exponent of the terms of the components; everything together for one family

 `gS_exp`  : `-∑_c gS c x ≤ -Etw + 1/2 <y, Hs y> + costs` at the extension `y` ;
 `core`    : the pointwise bound with the costs as numbers.
-/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas FsP

namespace PtP

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR}
  {σ : Finset (P.cmp n sR hB).C} {x y : A0Var M → ℝ} (w : ∀ c, (P.cmp n sR hB).Om c) {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

/-- the size of the finest fields at the held sites outside the boxes. -/
def zHO [LamR] (P : RPar g) (n : ℕ) {sR : ℕ} {hB : GeomB g sR} (σ : Finset (P.cmp n sR hB).C) (y : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) (q : Si (side M (n + 1))) : ℝ :=
  ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2

/-- **the exponent of the terms of the components.** -/
theorem gS_exp [LamR] (hσ : (P.cmp n sR hB).Sep σ) {γ Pw κ' Ck Ct : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K Pw κ' Ck X L E) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u)
    (hyH : ∀ u ∈ (P.cmp n sR hB).HH σ, y u = 0) (hup : ∀ c ∈ σ, ∀ i, i < g.N → ∀ q₁ ∈ HO (g := g) {c.1} i, up M (i + 1) q₁ ∈ RR (g := g) {c.1} 0)
    (hvac : ∀ q : Cube M, (P.Fh 0).mS ∅ P.vac0 (fun _ => 0) q = 0)
    (hint : -(Ct ^ 8 * ((P.cmp n sR hB).WW σ).card + 2 * K * ∑ h ∈ range g.N, ((HO (famS P n σ) h).card : ℝ) + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), zHO P n σ y w q) ≤
      ∑ q ∈ univ \ RR (famS P n σ) 0, ((P.Fh 0).WS (famS P n σ) (cfgF P n σ y w) (heldF P n σ w) q - (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q) +
        ∑ i ∈ range g.N, ∑ q ∈ HO (famS P n σ) i \ RR (famS P n σ) (i + 1), (P.Fh (i + 1)).WS (famS P n σ) (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (i + 1)) (heldF P n σ w) q)
    (hfar : |L.tot ∅ (offW σ y) w| ≤ Ct ^ 8 * ((P.cmp n sR hB).WW σ).card)
    (htie : ∑ p : Finset (Cube M) × Finset (Cube M) with (P.cmp n sR hB).IsTie σ p.1 p.2, |E.gT p.1 p.2 ((P.cmp n sR hB).hit σ p.1) y w| ≤ ((P.cmp n sR hB).WW σ).card)
    (hlog : ∑ q ∈ univ \ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), Real.log (1 + y (Sum.inl q) / P.rho) ≤ ((P.cmp n sR hB).WW σ).card) :
    -∑ c ∈ σ, E.gS c x (w c) ≤ -P.Etw (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) + 1 / 2 * (y ⬝ᵥ (P.HsF *ᵥ y)) + (2 * Ct ^ 8 + 2) * ((P.cmp n sR hB).WW σ).card + 2 * K * ∑ h ∈ range g.N, ((HO (famS P n σ) h).card : ℝ) +
      |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), zHO P n σ y w q := by
  have h1 := gs_le hσ hE x y w hxy
  have h2 := unroll M κ g P (famS P n σ) (IsP.isF hσ) (heldF P n σ w) (cfgF P n σ y w)
  rw [hE.tot σ y w, IsP.sum_Va y w hyH, IsP.sum_Vb hσ y w hup] at h1
  have h3 : ∑ q ∈ univ \ RR (famS P n σ) 0, P.v0 q = ∑ q ∈ univ \ RR (famS P n σ) 0, (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q := by
    refine sum_congr rfl fun q _ => ?_
    unfold RPar.v0
    rw [hvac q, zero_add]
  rw [h3] at h1
  rw [sum_sub_distrib] at hint
  linarith

/-- **everything together**: the pointwise bound with the costs as numbers. -/
theorem core [LamR] (hσ : (P.cmp n sR hB).Sep σ) (hN : g.N = n + 1) (hK : 1 ≤ K) (he0 : 0 < P.p.e₀) (he : ∀ i, 0 < P.p.eh i) (hp : ∀ h, h < g.N → 0 ≤ P.pk (h + 1)) (hs : P.s 0 + 1 ≤ g.ρw) (hμ : |P.μ₀| ≤ K) {cX : Fin 2 → ℝ} (hX : ObsX (g := g) n X) (hcX : ∀ i F, ‖X i F‖ ≤ cX i)
    (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X)
    {γ κ' Ck Co C1 C2 G : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u) (hpos : ∀ q, 0 ≤ 1 + labF P n σ y w (Sum.inl q) / P.rho)
    (hok : P.OKw K (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ y w) ∧ P.OKz K (famS P n σ) (cfgF P n σ y w))
    (hG : G ≤ P.Etw (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) + ∑ h ∈ range g.N, ∑ y₁ ∈ RR (famS P n σ) h, kerX (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) h) (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (h + 1)) y₁ +
      1 / 2 * ∑ c ∈ σ, ∑ q ∈ (Pfc n c.1).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR (famS P n σ) (n + 1)), (P.ftr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2 - P.fpr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2))
    (hgS : -∑ c ∈ σ, E.gS c x (w c) ≤ -P.Etw (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) + Co + |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), zHO P n σ y w q)
    (hCh : ∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹ ≤ Real.exp C1) (hv0 : ∑ q ∈ RR (famS P n σ) 0, P.v0 q ≤ C2) :
    ∏ c ∈ σ, (‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c))) ≤ (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i)) * Real.exp (Co - G / 2 + |P.μ₀| * P.p.x₀ ^ 2 * (RR (famS P n σ) (n + 1)).card + C1 + C2) * kepF P n σ y w K := by
  have hS : IsFam g (famS P n σ) := IsP.isF hσ
  have hg : glu n (famS P n σ) (EwP.wS σ w) = heldF P n σ w := EwP.glu_S w
  have hh : n < g.N := by omega
  have h1 := phi_le w hσ hN hK he hp hs hX hcX hread hE hxy hpos
  have h2 := kC_prod (P := P) (w := EwP.wS σ w) (y₀ := cfgF P n σ y w) hS hN
  -- the bound of the energies
  have e1 : ∑ c ∈ σ, ∑ q ∈ (Pfc n c.1).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR (famS P n σ) (n + 1)), (P.ftr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2 - P.fpr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2) =
      ∑ c : ↥(famS P n σ), ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 (cfgF P n σ y w) (EwP.wS σ w c) q ^ 2 - P.fpr n c.1 (cfgF P n σ y w) (EwP.wS σ w c) q ^ 2) := by
    rw [EwP.sum_S (P := P) (n := n) (σ := σ) w fun c v => ∑ q ∈ TsP.PB n c, (P.ftr n c (cfgF P n σ y w) v q ^ 2 - P.fpr n c (cfgF P n σ y w) v q ^ 2)]
    refine sum_congr rfl fun c hc => sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl
    refine ScP.mem_flt.trans (Iff.trans ?_ TsP.mem_PB.symm)
    exact and_congr_right fun hq => not_congr (TsP.base_iff hS hh ⟨c.1, mem_image_of_mem _ hc⟩ hq)
  have e2 : ∑ c : ↥(famS P n σ), ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ y w) (EwP.wS σ w c) q ^ 2 / 4 = ∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2 / 4 :=
    EwP.sum_S (P := P) (n := n) (σ := σ) w fun c v => ∑ q ∈ Pfc n c, P.ftr n c (cfgF P n σ y w) v q ^ 2 / 4
  rw [e1] at hG
  have h3 := en_exp (P := P) (n := n) (w := EwP.wS σ w) (y₀ := cfgF P n σ y w) (G := G) hS hN he0 (by unfold KerI; rw [hg]; exact hG)
  rw [hg, e2] at h3
  rw [h2, hg] at h1
  -- names
  set CX := ∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i) with hCX
  set A1 := ∏ h ∈ range g.N, ∏ y₁ ∈ RR (famS P n σ) h, Real.pi⁻¹ * Real.exp (-(1 / 2) * kerX (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) h) (P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (h + 1)) y₁) with hA1
  set RN := ∏ q ∈ RNf (famS P n σ), (1 + labF P n σ y w (Sum.inl q) / P.rho) with hRN
  set CC := ∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹ with hCC
  set E2 := ∏ c : ↥(famS P n σ), TsP.e2 P n c.1 (cfgF P n σ y w) (EwP.wS σ w c) with hE2
  set F4 := ∑ c ∈ σ, ∑ q ∈ Pfc n c.1, P.ftr n c.1 (cfgF P n σ y w) (w c).1 q ^ 2 / 4 with hF4
  set Q4 := ∑ q ∈ HO (famS P n σ) n, lamLo * P.p.e₀ ^ 2 / 16 * (‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 with hQ4
  set KI := KerI P n (famS P n σ) (EwP.wS σ w) (cfgF P n σ y w) with hKI
  set Ew := P.Etw (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) with hEw
  have k1 : 0 ≤ CX := prod_nonneg fun c _ => prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)
  have k2 : 0 ≤ A1 := prod_nonneg fun h _ => prod_nonneg fun q _ => mul_nonneg (inv_pos.2 Real.pi_pos).le (Real.exp_pos _).le
  have k3 : 0 ≤ RN := prod_nonneg fun q _ => hpos q
  have k4 : 0 ≤ CC := prod_nonneg fun h _ => prod_nonneg fun q _ => (inv_pos.2 (IsP.Ch_pos (P := P) he h q)).le
  have k5 : 0 ≤ E2 := prod_nonneg fun c _ => (Real.exp_pos _).le
  -- what is kept
  have h4 : kepF P n σ y w K = A1 * Real.exp (-(Q4 - ∑ q ∈ HO (famS P n σ) n, K * P.p.e₀ ^ 2 * zHO P n σ y w q)) * Real.exp (-F4) * RN := by
    unfold kepF
    dsimp only
    rw [if_pos hok, mul_one]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl) rfl
    rw [hQ4, ← sum_sub_distrib]
    rfl
  -- the counterterm
  have hsub : RR (famS P n σ) (n + 1) ⊆ HO (famS P n σ) n := UnR.RR_sub_HO _ n
  have h5 : |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), zHO P n σ y w q - ∑ q ∈ RR (famS P n σ) (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 - P.p.x₀ ^ 2) ≤
      ∑ q ∈ HO (famS P n σ) n, K * P.p.e₀ ^ 2 * zHO P n σ y w q + |P.μ₀| * P.p.x₀ ^ 2 * (RR (famS P n σ) (n + 1)).card := by
    have hz0 : ∀ q, 0 ≤ zHO P n σ y w q := fun q => sq_nonneg _
    have hee : 0 ≤ P.p.e₀ ^ 2 := sq_nonneg _
    have b1 : -∑ q ∈ RR (famS P n σ) (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 - P.p.x₀ ^ 2) ≤ ∑ q ∈ RR (famS P n σ) (n + 1), (K * P.p.e₀ ^ 2 * zHO P n σ y w q + |P.μ₀| * P.p.x₀ ^ 2) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun q _ => ?_
      have b2 : -P.μ₀ * (P.p.e₀ ^ 2 * zHO P n σ y w q) ≤ K * (P.p.e₀ ^ 2 * zHO P n σ y w q) := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hμ) (mul_nonneg hee (hz0 q))
      have b3 : P.μ₀ * P.p.x₀ ^ 2 ≤ |P.μ₀| * P.p.x₀ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      have b4 : zHO P n σ y w q = ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 := rfl
      rw [← b4]
      linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at b1
    have b5 : |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), zHO P n σ y w q ≤ ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), K * P.p.e₀ ^ 2 * zHO P n σ y w q := by
      rw [mul_sum]
      exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hee) (hz0 q)
    have b6 := sum_sdiff hsub (f := fun q => K * P.p.e₀ ^ 2 * zHO P n σ y w q)
    linarith
  set Mu := ∑ q ∈ RR (famS P n σ) (n + 1), P.μ₀ * (P.p.e₀ ^ 2 * ‖(P.tow (famS P n σ) (heldF P n σ w) (cfgF P n σ y w) (n + 1)).1 q‖ ^ 2 - P.p.x₀ ^ 2) with hMu
  set Zh := |P.μ₀| * P.p.e₀ ^ 2 * ∑ q ∈ HO (famS P n σ) n \ RR (famS P n σ) (n + 1), zHO P n σ y w q with hZh
  set Zk := ∑ q ∈ HO (famS P n σ) n, K * P.p.e₀ ^ 2 * zHO P n σ y w q with hZk
  set X0 := |P.μ₀| * P.p.x₀ ^ 2 * ((RR (famS P n σ) (n + 1)).card : ℝ) with hX0
  have h6 : ∏ c ∈ σ, (‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c))) = (∏ c ∈ σ, ‖E.Phi c x (w c)‖) * Real.exp (-∑ c ∈ σ, E.gS c x (w c)) := by
    rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]
  rw [h6, h4]
  calc (∏ c ∈ σ, ‖E.Phi c x (w c)‖) * Real.exp (-∑ c ∈ σ, E.gS c x (w c))
      ≤ (CX * (E2 * (A1 * Real.exp (-(1 / 2) * KI))) * (RN * CC * Real.exp (∑ q ∈ RR (famS P n σ) 0, P.v0 q))) * Real.exp (-Ew + Co + Zh) :=
        mul_le_mul h1 (Real.exp_le_exp.2 hgS) (Real.exp_pos _).le (mul_nonneg (mul_nonneg k1 (mul_nonneg k5 (mul_nonneg k2 (Real.exp_pos _).le))) (mul_nonneg (mul_nonneg k3 k4) (Real.exp_pos _).le))
    _ = CX * A1 * RN * (E2 * Real.exp (-(1 / 2) * KI) * Real.exp (-Ew)) * (CC * Real.exp (∑ q ∈ RR (famS P n σ) 0, P.v0 q)) * Real.exp (Co + Zh) := by
        rw [show -Ew + Co + Zh = -Ew + (Co + Zh) by ring, Real.exp_add (-Ew)]; ring
    _ ≤ CX * A1 * RN * Real.exp (-(G / 2) - Q4 - F4 - Mu) * (Real.exp C1 * Real.exp C2) * Real.exp (Co + Zh) := by
        have m1 : 0 ≤ CX * A1 * RN := mul_nonneg (mul_nonneg k1 k2) k3
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h3 m1) (mul_le_mul hCh (Real.exp_le_exp.2 hv0) (Real.exp_pos _).le (Real.exp_pos _).le) (mul_nonneg k4 (Real.exp_pos _).le) (mul_nonneg m1 (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = CX * A1 * RN * Real.exp (-(G / 2) - Q4 - F4 - Mu + (C1 + C2) + (Co + Zh)) := by rw [Real.exp_add _ (Co + Zh), Real.exp_add _ (C1 + C2), Real.exp_add C1 C2]; ring
    _ ≤ CX * A1 * RN * Real.exp ((Co - G / 2 + X0 + C1 + C2) + -(Q4 - Zk) + -F4) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg (mul_nonneg k1 k2) k3)
        linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

end PtP

end

end PaperLean

/-!
# `PtBd`, part F: the numbers

 `extT`   : the extension of the labels, with constants that do not depend on `Ct` (`FormH` at its smallest constant) ;
 `vsR`    : the vacuum values of the densities of the steps are at most `K` ;
 `adm_vac`, `v0R` : the vacuum of the unit lattice is admissible for the empty family; the interaction there is at most `K` ;
 `chB`    : the constants of the removed sites ;
 `logB`   : the logarithms of the densities of the labels off the regions.
-/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

namespace PtP

/-- **the extension of the labels.** -/
theorem extT [LamR] (h : FormH) : TPre fun _ _ _ Ct _ _ => fun {M _} _ {_} P => ∀ W : Finset (Cube M), W.Nonempty → ∀ (x : A0Var M → ℝ) (p : ℝ), 0 ≤ p → (∀ u ∈ lab W, |x u| ≤ p) → ∃ y : A0Var M → ℝ, (∀ u ∈ lab W, y u = x u) ∧
    y ⬝ᵥ (P.HsF *ᵥ y) = (fun u : ↥(lab W) => x u) ⬝ᵥ ((P.HsF⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(lab W) ↥(lab W) ℝ)⁻¹ *ᵥ fun u : ↥(lab W) => x u) ∧ decL (Ct * p) Ct W y := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₁, a1, H⟩ := h δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨γ₁, a1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₁, a2, H⟩ := H A hA e1 e2 e3 e4 hγ
  refine ⟨K₁, a2, fun K hK => ?_⟩
  obtain ⟨c₁, a3, H⟩ := H K hK
  refine ⟨c₁, a3, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, a4, H⟩ := H cR hc hc'
  refine ⟨η₁, a4, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₃, a5, H⟩ := H δ₀ hd hd'
  have hC3 : 0 < C₃ := by linarith
  have hcc : 0 < lamLo * δ₀ ^ 2 / 150 := by positivity
  obtain ⟨Cx, νx, b1, b2, HX⟩ := ext_lab hcc hC3
  refine ⟨max Cx (1 / νx), b1.trans (le_max_left _ _), fun Ct hCt a b ha hb => ?_⟩
  obtain ⟨l₁, H⟩ := H C₃ le_rfl a b ha hb
  refine ⟨l₁, fun M κ _ g P hP hx hl W hW x p hp hxp => ?_⟩
  obtain ⟨q1, q2, q3, q4⟩ := H M κ g P hP hx hl
  rw [hx] at q2
  have hpd : P.HsF.PosDef := posDef_of_floor hcc q1 q2
  obtain ⟨r1, r2⟩ := quadExt hpd (lab W) x
  refine ⟨zEx P.HsF (lab W) x, r1, r2, fun u => ?_⟩
  obtain ⟨q, hq, h5⟩ := HX M P.HsF q1 q2 q3 q4 W hW x p hp hxp u
  refine ⟨q, hq, h5.trans ?_⟩
  have hCt0 : 0 < Ct := by have := (le_max_left Cx (1 / νx)).trans hCt; linarith
  have h6 : 1 / Ct ≤ νx := by
    have h7 := (le_max_right Cx (1 / νx)).trans hCt
    rw [div_le_iff₀ b2] at h7
    rw [div_le_iff₀ hCt0]; linarith
  refine mul_le_mul (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hCt) hp) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (mul_nonneg hCt0.le hp)
  have h8 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (dT (own u) q) : (0 : ℝ) ≤ dT (own u) q)
  have h9 : -(dT (own u) q : ℝ) / Ct = -(1 / Ct * (dT (own u) q : ℝ)) := by ring
  rw [h9]; linarith

/-- the vacuum values of the densities of the steps. -/
theorem vsR [LamR] : RLem fun _ K _ => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ q : Si (side M h), |P.vS h q| ≤ K := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨g₁, a1, H⟩ := C1P.vs_ex δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, g₁, a1, fun A hA e1 e2 e3 e4 hγ κ₁ ε _ _ => ?_⟩
  obtain ⟨Cv, K₀, _, b2, H⟩ := H A hA e1 e2 e3 e4 hγ
  refine ⟨1, max K₀ Cv, le_rfl, b2.trans (le_max_left _ _), fun K hK => ⟨1, one_pos, fun cR _ _ => ?_⟩⟩
  obtain ⟨η₀, c1, H⟩ := H K ((le_max_left _ _).trans hK)
  exact ⟨η₀, c1, fun M κ _ g P hP h hh q => (H cR M κ g P hP h hh q).trans ((le_max_right _ _).trans hK)⟩

section Vac
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

theorem isFam0 (g : Geom M κ) : IsFam g (∅ : Fam g) := ⟨fun s hs => absurd hs (notMem_empty s), fun s hs => absurd hs (notMem_empty s)⟩

theorem HO_nil (h : ℕ) (hh : h < g.N) : HO (∅ : Fam g) h = ∅ := by
  rw [GeP.HO_union (isFam0 g) hh]; exact biUnion_empty
theorem RR_nil (h : ℕ) (hh : h ≤ g.N) : RR (∅ : Fam g) h = ∅ := by
  rw [GeP.RR_union (isFam0 g) hh]; exact biUnion_empty

theorem okw_nil [LamR] (K : ℝ) (w : Wd M) : ∀ (n h : ℕ), h + n ≤ g.N → ∀ y : Yy (side M h), P.OKw K ∅ w n h y
  | 0, _, _, _ => trivial
  | n + 1, h, hn, y => by
    have h1 : HO (∅ : Fam g) h = ∅ := HO_nil h (by omega)
    refine ⟨fun x hx => absurd hx (by rw [h1]; exact notMem_empty x), fun x hx => ?_, fun e he => ?_, okw_nil K w n (h + 1) (by omega) _⟩
    · have h2 := AdS.outS_sub _ _ hx
      rw [h1] at h2
      exact absurd h2 (notMem_empty x)
    · obtain ⟨x, hx⟩ := ste_ne e
      exact absurd (he hx) (by rw [h1]; exact notMem_empty x)

/-- the vacuum of the unit lattice is admissible for the empty family. -/
theorem adm_vac [LamR] {K cR : ℝ} (hcR : 0 < cR) (hx : P.p.xh 0 ≤ cR) (hx0 : 0 ≤ P.p.x₀) (he : 0 < P.p.eh 0) (hO : 0 ≤ P.Omg K 0) (w : Wd M) : P.Adm K cR 1 0 (SysPt _) ∅ ∅ w (fun _ _ => P.vac0) where
  A1 _ _ _ c := absurd c.2 (notMem_empty _)
  A2 _ _ _ _ _ := ⟨rfl, fun _ => rfl⟩
  A3 k q _ := by
    refine ⟨fun _ => 0, fun _ => P.p.vac, ?_, fun _ p _ => ?_, fun _ => ⟨FlP.vac_crit P.p (Nat.zero_le _), FlP.vac_real P.p, fun x _ => ?_, fun b _ _ => ?_⟩⟩
    · rw [one_mul]
      exact FlP.vac_fbd P.p hx0 hx _
    · have h1 : cur (P.p.vac).α p = 0 := by show cur (fun _ => (0 : ℂ)) p = 0; unfold cur; simp
      rw [h1, norm_zero, one_mul]
      positivity
    · rw [(FlP.vac_dat P.p (Nat.zero_le _) x).1]
      have h1 : P.p.eps 0 * P.rho = P.p.x₀ := by
        rw [WiP.eps_eq]; unfold RPar.rho Par.xh
        have h5 : (1 / 5 : ℝ) ^ (g.N - 0) * 5 ^ (g.N - 0) = 1 := by rw [← mul_pow]; norm_num
        calc P.p.eh 0 * (1 / 5 : ℝ) ^ (g.N - 0) * (P.p.x₀ * 5 ^ (g.N - 0) / P.p.eh 0) = P.p.x₀ * ((1 / 5 : ℝ) ^ (g.N - 0) * 5 ^ (g.N - 0)) * (P.p.eh 0 / P.p.eh 0) := by ring
          _ = _ := by rw [h5, div_self he.ne', mul_one, mul_one]
      show (P.p.x₀ : ℂ) = (P.p.eps 0 : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * (((P.rho + (0 : A0Var M → ℝ) (Sum.inl x) : ℝ)) : ℂ)
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Pi.zero_apply, add_zero, ← Complex.ofReal_mul, h1]
    · have h1 : Qb g.N 0 (P.p.vac).α = 0 := VaP.Qb_zero (Nat.zero_le _)
      rw [h1]
      show Complex.exp (Complex.I * (5 ^ (g.N - 0) * (0 : ℂ))) = Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * (Circle.exp (P.p.eh 0 * (0 : A0Var M → ℝ) (Sum.inr b)) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))
      simp
  A4 _ k := by
    rw [LaP.stK_empty]
    exact okw_nil K w _ _ (by omega) _

end Vac

/-- the interaction of the empty family at the vacuum. -/
theorem v0R [LamR] : RLem fun _ K _ => fun {M _} _ {g} P => 1 ≤ g.N → ∀ q : Cube M, (P.Fh 0).WS ∅ P.vac0 (fun _ => 0) q ≤ K := by
  refine TyR.rlem_use regThm fun A hA _ _ => ⟨100, by norm_num, fun K hK => ⟨1, one_pos, fun cR hcR _ => ⟨min 1 cR, lt_min one_pos hcR, fun M κ _ g P hP H hN q => ?_⟩⟩⟩
  have hη0 : 0 < min 1 cR := lt_min one_pos hcR
  have hr25 := IsP.rh_25 hP hη0 (min_le_left _ _) hK hN
  have hO : 0 ≤ P.Omg K 0 := by
    unfold RPar.Omg RPar.pk
    have := (ScP.eh_pos hP 0).le
    positivity
  have hAd := adm_vac (K := K) hcR (hP.x_le.trans (min_le_right _ _)) hP.x_pos.le (ScP.eh_pos hP 0) hO (P := P) (fun _ => 0)
  have hsys : AdmSys A.γ 0 (SysPt (Si (side M g.N))) (∅ : Fam g) 0 le_rfl := LaP.admSys0 hA.γ_pos (fun q q' S => by
    show (1 : ℝ) ≤ 1 * Real.exp _ * 1
    rw [one_mul, mul_one]
    have := hA.γ_pos
    exact Real.one_le_exp (by positivity)) ∅
  obtain ⟨x, hx⟩ := VaP.prj_surj 0 (Nat.zero_le g.N) q
  have hdp : dpS (∅ : Fam g) 0 = ∅ := by
    have h2 := KeP.deep_RR (∅ : Fam g) (hP.pav 0 hN) hN
    rw [RR_nil 0 (Nat.zero_le _)] at h2
    exact subset_empty.1 h2
  have h1 := ((H hN 0 (Nat.zero_le _)).C1 ∅ ∅ (fun _ => 0) (SysPt _) 0 le_rfl (fun _ _ => P.vac0) (by rw [union_empty]; exact isFam0 g) (disjoint_empty_right _) hsys hAd q
    (by rw [RR_nil 0 (Nat.zero_le _)]; exact notMem_empty q) (fun c hc => absurd hc (notMem_empty c)) (fun x _ hx => by rw [hdp] at hx; exact absurd hx (notMem_empty x)) x hx).1
  have h2 := h1.norm_le (pairO (fun _ => ()) fun c => absurd c.2 (notMem_empty _))
  rw [LaP.stK_empty] at h2
  rw [Complex.norm_real] at h2
  exact (le_abs_self _).trans h2

end PtP

end

end PaperLean

/-!
# `PtBd`, part G: the costs, the assembly
-/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

namespace PtP

/-- powers of `l` times a power of `exp(-l)` are small. -/
theorem th_small (C ε : ℝ) (hε : 0 < ε) : ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ l : ℝ, l₀ ≤ l → C * (Real.exp (-l) ^ (1 / 3 : ℝ) * l ^ 4) ≤ ε := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (|C| * 81)
  rw [mul_zero] at h1
  obtain ⟨x₀, hx⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨max 1 (3 * x₀), le_max_left _ _, fun l hl => ?_⟩
  have h2 := hx (l / 3) (by have := (le_max_right 1 (3 * x₀)).trans hl; linarith)
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have h3 : Real.exp (-l) ^ (1 / 3 : ℝ) = Real.exp (-(l / 3)) := by rw [← Real.exp_mul]; congr 1; ring
  rw [h3]
  have h4 : |C| * 81 * ((l / 3) ^ 4 * Real.exp (-(l / 3))) = |C| * (Real.exp (-(l / 3)) * l ^ 4) := by ring
  rw [h4] at h2
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans h2.le

section Gen
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

theorem card_RH (σ : Fam g) {h : ℕ} (hh : h < g.N) : (RR σ h).card ≤ (HO σ h).card := by
  rw [UnR.RR_lt σ hh]; exact card_image_le

/-- **the constants of the removed sites.** -/
theorem chB [LamR] {K : ℝ} (σ : Fam g) (hK : 0 ≤ K) (hL : ∀ h, h < g.N → 1 ≤ P.LL (h + 1)) (he : ∀ h, P.p.eh h = Real.exp (-P.LL h)) (hv : ∀ h, h < g.N → ∀ q : Si (side M h), |P.vS h q| ≤ K) :
    ∏ h ∈ range g.N, ∏ q ∈ RR σ h, (P.Ch h q)⁻¹ ≤ Real.exp ((248 + K) * ∑ h ∈ range g.N, P.LL (h + 1) * ((HO σ h).card : ℝ)) := by
  have he0 : ∀ h, 0 < P.p.eh h := fun h => by rw [he]; exact Real.exp_pos _
  have h1 : ∀ h, h < g.N → ∀ q : Si (side M h), (P.Ch h q)⁻¹ ≤ Real.exp ((248 + K) * P.LL (h + 1)) := fun h hh q => by
    have a1 : P.Ch h q = 2 * (Real.exp (-P.LL (h + 1)) ^ 248 * Real.exp (-P.vS h q)) := by
      unfold RPar.Ch
      rw [he (h + 1), div_pow, pow_succ (2 * Real.pi) 248]
      have : (2 * Real.pi) ^ 248 ≠ 0 := by positivity
      field_simp
    have a2 : Real.exp (-((248 + K) * P.LL (h + 1))) ≤ P.Ch h q := by
      rw [a1, ← Real.exp_nat_mul, ← Real.exp_add]
      have a3 : Real.exp (-((248 + K) * P.LL (h + 1))) ≤ Real.exp (((248 : ℕ) : ℝ) * -P.LL (h + 1) + -P.vS h q) := by
        refine Real.exp_le_exp.2 ?_
        have a4 := (le_abs_self _).trans (hv h hh q)
        have a5 := mul_le_mul_of_nonneg_left (hL h hh) hK
        push_cast
        linarith
      have := Real.exp_pos (((248 : ℕ) : ℝ) * -P.LL (h + 1) + -P.vS h q)
      linarith
    rw [Real.exp_neg] at a2
    exact inv_le_of_inv_le₀ (Real.exp_pos _) a2
  rw [mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun h _ => prod_nonneg fun q _ => (inv_pos.2 (IsP.Ch_pos (P := P) he0 h q)).le) fun h hh => ?_
  have hh := mem_range.1 hh
  have hLL := hL h hh
  calc ∏ q ∈ RR σ h, (P.Ch h q)⁻¹ ≤ ∏ _q ∈ RR σ h, Real.exp ((248 + K) * P.LL (h + 1)) := Finset.prod_le_prod₀ (fun q _ => (inv_pos.2 (IsP.Ch_pos (P := P) he0 h q)).le) fun q _ => h1 h hh q
    _ = Real.exp (((RR σ h).card : ℝ) * ((248 + K) * P.LL (h + 1))) := by rw [prod_const, ← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have b1 : ((RR σ h).card : ℝ) ≤ (HO σ h).card := by exact_mod_cast card_RH σ hh
        have b2 : 0 ≤ (248 + K) * P.LL (h + 1) := by positivity
        have := mul_le_mul_of_nonneg_right b1 b2
        linarith

/-- **the logarithms of the densities.** -/
theorem logB {B Ct Cl ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hBρ : B < ρ) (hCl : ∀ q : Cube M, ∑ q', Real.exp (-(1 / Ct) * (dT q q' : ℝ)) ≤ Cl) (hsm : B * Cl ≤ ρ) (hCt : 0 < Ct) (W R : Finset (Cube M)) (y : A0Var M → ℝ) (hy : decL B Ct W y) :
    ∑ q ∈ univ \ R, Real.log (1 + y (Sum.inl q) / ρ) ≤ W.card := by
  have h1 : ∀ q : Cube M, Real.log (1 + y (Sum.inl q) / ρ) ≤ ∑ q' ∈ W, B / ρ * Real.exp (-(1 / Ct) * (dT q' q : ℝ)) := fun q => by
    obtain ⟨q', hq', h2⟩ := hy (Sum.inl q)
    have h2 : |y (Sum.inl q)| ≤ B * Real.exp (-(dT q q' : ℝ) / Ct) := h2
    have h3 : |y (Sum.inl q)| < ρ := (h2.trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))))).trans_lt hBρ
    have h4 : 0 < 1 + y (Sum.inl q) / ρ := by
      have h5 := (abs_lt.1 h3).1
      have h6 : 1 + y (Sum.inl q) / ρ = (ρ + y (Sum.inl q)) / ρ := by field_simp
      rw [h6]; exact div_pos (by linarith) hρ
    have h5 := Real.log_le_sub_one_of_pos h4
    have h6 : y (Sum.inl q) / ρ ≤ B / ρ * Real.exp (-(1 / Ct) * (dT q' q : ℝ)) := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ((le_abs_self _).trans (h2.trans (le_of_eq ?_))) hρ.le
      rw [Sec8.dT_symm q' q]
      congr 2; ring
    refine le_trans (by linarith) (single_le_sum (f := fun q' => B / ρ * Real.exp (-(1 / Ct) * (dT q' q : ℝ))) (fun q' _ => by positivity) hq')
  have h0 : ∀ q : Cube M, 0 ≤ ∑ q' ∈ W, B / ρ * Real.exp (-(1 / Ct) * (dT q' q : ℝ)) := fun q => sum_nonneg fun q' _ => by positivity
  calc ∑ q ∈ univ \ R, Real.log (1 + y (Sum.inl q) / ρ) ≤ ∑ q ∈ univ \ R, ∑ q' ∈ W, B / ρ * Real.exp (-(1 / Ct) * (dT q' q : ℝ)) := sum_le_sum fun q _ => h1 q
    _ ≤ ∑ q, ∑ q' ∈ W, B / ρ * Real.exp (-(1 / Ct) * (dT q' q : ℝ)) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => h0 q
    _ = ∑ q' ∈ W, B / ρ * ∑ q, Real.exp (-(1 / Ct) * (dT q' q : ℝ)) := by rw [sum_comm]; exact sum_congr rfl fun q' _ => (mul_sum _ _ _).symm
    _ ≤ ∑ q' ∈ W, 1 := by
        refine sum_le_sum fun q' _ => (mul_le_mul_of_nonneg_left (hCl q') (by positivity)).trans ?_
        rw [div_mul_eq_mul_div, div_le_one hρ]; exact hsm
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

end Gen

/-- **the costs.** -/
theorem cost_num {Ct K δ Pw w l hh r rn H LH LR x₀ μ : ℝ} (hCt : 4 * K + 300 ≤ Ct) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hP : 1 ≤ Pw) (hw : 0 ≤ w) (hlh : 0 ≤ l * hh) (hr : 0 ≤ r) (hrn : 0 ≤ rn) (h1 : rn ≤ H) (h2 : H ≤ LH) (h3 : LH ≤ LR)
    (hμ : |μ| ≤ K) (hx : x₀ ^ 2 ≤ 1) :
    (2 * Ct ^ 8 + 2) * w + 2 * K * H + 1 / 2 * (δ ^ 2 * Pw ^ 2 * r) + |μ| * x₀ ^ 2 * rn + (248 + K) * LH + K * r ≤ Ct ^ 9 * (w + l * hh + Pw ^ 2 * r + LR) := by
  have hCt1 : 1 ≤ Ct := by linarith
  have hC0 : 0 ≤ Ct := by linarith
  have a1 : 2 * Ct ^ 8 + 2 ≤ Ct ^ 9 := by
    have b1 : (1 : ℝ) ≤ Ct ^ 8 := one_le_pow₀ hCt1
    calc 2 * Ct ^ 8 + 2 ≤ 4 * Ct ^ 8 := by linarith
      _ ≤ Ct * Ct ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Ct ^ 9 := by ring
  have a2 : Ct ≤ Ct ^ 9 := le_self_pow₀ hCt1 (by norm_num)
  have a9 : 0 ≤ Ct ^ 9 := by positivity
  have a3 : (2 * Ct ^ 8 + 2) * w ≤ Ct ^ 9 * w := mul_le_mul_of_nonneg_right a1 hw
  have hP2 : 1 ≤ Pw ^ 2 := one_le_pow₀ hP
  have a4 : 1 / 2 * (δ ^ 2 * Pw ^ 2 * r) + K * r ≤ Ct ^ 9 * (Pw ^ 2 * r) := by
    have b1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ
    have b2 : 0 ≤ Pw ^ 2 * r := by positivity
    have b3 : r ≤ Pw ^ 2 * r := le_mul_of_one_le_left hr hP2
    have b4 : δ ^ 2 * (Pw ^ 2 * r) ≤ 1 * (Pw ^ 2 * r) := mul_le_mul_of_nonneg_right b1 b2
    have b5 := mul_le_mul_of_nonneg_left b3 (show (0 : ℝ) ≤ K by linarith)
    have b6 : (1 + K) * (Pw ^ 2 * r) ≤ Ct ^ 9 * (Pw ^ 2 * r) := mul_le_mul_of_nonneg_right (by linarith) b2
    linarith
  have hH0 : 0 ≤ H := hrn.trans h1
  have hLH0 : 0 ≤ LH := hH0.trans h2
  have a5 : |μ| * x₀ ^ 2 * rn ≤ K * LH := by
    calc |μ| * x₀ ^ 2 * rn ≤ K * 1 * rn := mul_le_mul_of_nonneg_right (mul_le_mul hμ hx (sq_nonneg _) (by linarith)) hrn
      _ ≤ K * 1 * LH := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
      _ = _ := by ring
  have a6 : 2 * K * H ≤ 2 * K * LH := mul_le_mul_of_nonneg_left h2 (by linarith)
  have a7 : (248 + 4 * K) * LH ≤ Ct ^ 9 * LR := mul_le_mul (by linarith) h3 hLH0 a9
  have a8 : 0 ≤ Ct ^ 9 * (l * hh) := mul_nonneg a9 hlh
  linarith

end PtP

end

end PaperLean

/-!
# `PtBd`, part H: the assembly
-/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

namespace PtP

section Fam
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} {x y : A0Var M → ℝ} (w : ∀ c, (P.cmp n sR hB).Om c)

theorem gain_xy [LamR] (hxy : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), y u = x u) : gainF P n σ y = gainF P n σ x := by
  unfold gainF
  have h1 : ∑ u ∈ V1f P n σ, y u ^ 2 = ∑ u ∈ V1f P n σ, x u ^ 2 := sum_congr rfl fun u hu => by rw [hxy u (ScP.mem_flt.1 hu).2.1]
  rw [h1]

theorem kep_nn [LamR] (hpos : ∀ q, 0 ≤ 1 + labF P n σ y w (Sum.inl q) / P.rho) : 0 ≤ kepF P n σ y w K := by
  unfold kepF
  dsimp only
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) (Real.exp_pos _).le) (by split_ifs <;> norm_num)) (prod_nonneg fun q _ => hpos q)
  exact prod_nonneg fun h _ => prod_nonneg fun q _ => mul_nonneg (inv_pos.2 Real.pi_pos).le (Real.exp_pos _).le

/-- the costs of a family. -/
theorem cost_fam {Ct : ℝ} (hN : g.N = n + 1) (hCt : 4 * K + 300 ≤ Ct) (hK : 1 ≤ K) (hL : ∀ h, h ≤ g.N → 1 ≤ P.LL h) (hd0 : 0 ≤ P.p.xh 0) (hd1 : P.p.xh 0 ≤ 1) (hP : 1 ≤ P.Pw) (hμ : |P.μ₀| ≤ K) (hx : P.p.x₀ ^ 2 ≤ 1) :
    (2 * Ct ^ 8 + 2) * ((P.cmp n sR hB).WW σ).card + 2 * K * ∑ h ∈ range g.N, ((HO (famS P n σ) h).card : ℝ) + 1 / 2 * (P.p.xh 0 ^ 2 * P.Pw ^ 2 * (RR (famS P n σ) 0).card) + |P.μ₀| * P.p.x₀ ^ 2 * (RR (famS P n σ) (n + 1)).card +
      (248 + K) * ∑ h ∈ range g.N, P.LL (h + 1) * ((HO (famS P n σ) h).card : ℝ) + K * (RR (famS P n σ) 0).card ≤ Ct ^ 9 * costF P n σ := by
  have hh : n < g.N := by omega
  unfold costF
  refine cost_num (l := P.LL 0) (hh := ((P.cmp n sR hB).HH σ).card) hCt hK hd0 hd1 hP (Nat.cast_nonneg _) (mul_nonneg (zero_le_one.trans (hL 0 (Nat.zero_le _))) (Nat.cast_nonneg _)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_ ?_ hμ hx
  · have h1 : ((RR (famS P n σ) (n + 1)).card : ℝ) ≤ (HO (famS P n σ) n).card := by exact_mod_cast card_le_card (UnR.RR_sub_HO (famS P n σ) n)
    exact h1.trans (single_le_sum (f := fun h => ((HO (famS P n σ) h).card : ℝ)) (fun h _ => Nat.cast_nonneg _) (mem_range.2 hh))
  · exact sum_le_sum fun h hh' => le_mul_of_one_le_left (Nat.cast_nonneg _) (hL (h + 1) (mem_range.1 hh'))
  · refine sum_le_sum fun h hh' => ?_
    have h1 := hL (h + 1) (mem_range.1 hh')
    have h2 : (0 : ℝ) ≤ ((RR (famS P n σ) (h + 1)).card : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end Fam

end PtP

set_option maxHeartbeats 1000000 in
/-- **T9, T10.** The pointwise bound, with `VacZero` as a hypothesis. -/
theorem PtP.ptBd0 [LamR] (h2 : EnLow) (h3 : InterBd) (h4 : FarTot) (h5 : FormH) (h6 : LocHyp) (h7 : VacZero) : PtBd := by
  refine TPre.use (RLem.and (RLem.and PtP.vsR PtP.v0R) (RLem.and heldRd h7)) (TPre.and (TPre.and (PtP.extT h5) h2) (TPre.and h3 (TPre.and h4 h6))) fun A _ => ⟨max 100 A.CW, le_trans (by norm_num) (le_max_left _ _), fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1 / 4, by norm_num, fun δ₀ hd _ =>
    ⟨4 * K + 300, by have := (le_max_left (100 : ℝ) A.CW).trans hK; linarith, fun Ct hCt a b ha hb => ?_⟩⟩⟩⟩
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hK
  have hKC : A.CW ≤ K := (le_max_right _ _).trans hK
  have hK1 : 1 ≤ K := by linarith
  have hCt1 : 1 ≤ Ct := by linarith
  have hCt0 : 0 < Ct := by linarith
  -- the numbers that depend on `Ct`, `a`, `b`
  obtain ⟨Cl, hCl0, hCl⟩ := Sec8.lattice_sum (κ := 1 / Ct) (by positivity)
  obtain ⟨τ, hτ0, hτ⟩ := PtP.tie_num ha (le_max_left 1 b⁻¹)
  obtain ⟨la, _, hla⟩ := PtP.th_small (b⁻¹ * Ct ^ 2) τ hτ0
  obtain ⟨lb, _, hlb⟩ := PtP.th_small (Ct * Cl / δ₀) 1 one_pos
  refine ⟨max (max (-2 * Real.log δ₀) (4 * Real.log (2 * Ct))) (max (max la lb) (1 / τ)), fun M κ _ g P hG hx hl H H' => ?_⟩
  have hl1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hl
  have hl2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hl
  have hl3 := hla (P.LL 0) ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hl)
  have hl4 := hlb (P.LL 0) ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hl)
  have hl5 := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  obtain ⟨⟨hvS, hv0⟩, hheld, hvac⟩ := H
  obtain ⟨⟨hext, h2⟩, h3, h4, h6⟩ := H'
  intro n hN sR hB X cX hX hcX hb1 L E hE hT σ hσ hne x w hx0 hPhi hrg Lab
  have hN0 : 1 ≤ g.N := by omega
  have hη0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hη1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hQ := IsP.nums_ok hG hη0 le_rfl hK100 hd hx hl1 hN0
  obtain ⟨u1, u2, u3⟩ := EwP.unit_ok hG hη0 le_rfl hd hx hCt1 hl1 hl2
  have he := ScP.eh_pos hG
  have hee := ScP.eh_exp hG
  have hL : ∀ h, h ≤ g.N → 1 ≤ P.LL h := fun h hh => ScP.LL_one hG hη0 hη1 hh
  have hμ : |P.μ₀| ≤ K := hG.μ_le.trans hKC
  have hPw := hQ.Pw_one
  have hPL : 0 ≤ P.PL Ct := by unfold RPar.PL; positivity
  have hS : IsFam g (famS P n σ) := IsP.isF hσ
  have hread := fun c hc => ((hheld n hN X hX.meas).2 c hc).1 hX.reads
  have hup : ∀ c ∈ σ, ∀ i, i < g.N → ∀ q₁ ∈ HO (g := g) {c.1} i, up M (i + 1) q₁ ∈ RR (g := g) {c.1} 0 := fun c hc i hi q₁ hq₁ => by
    have h9 : IsFam g ({c.1} : Fam g) := SbP.isFam_sub hS (singleton_subset_iff.2 (mem_image_of_mem _ hc))
    exact (geoDist M κ g P.rh hG.pav hG.rh_mono (IsP.rh_25 hG hη0 hη1 hK100 hN0) _ h9 i hi).2.2.2.2.2.2.2.1 q₁ hq₁
  have hWne : ((P.cmp n sR hB).WW σ).Nonempty := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨z, hz⟩ := (P.cmp n sR hB).W_ne c
    exact ⟨z, mem_biUnion.2 ⟨c, hc, hz⟩⟩
  have hHW : ∀ u ∈ (P.cmp n sR hB).HH σ, u ∈ lab ((P.cmp n sR hB).WW σ) := fun u hu => by
    obtain ⟨c, hc, h9⟩ := (IsP.mem_HH u).1 hu
    exact (IsP.mem_lab _ u).2 (mem_biUnion.2 ⟨c, hc, IsP.Rc_sub c h9⟩)
  -- the extension of the labels
  have hxP : ∀ u ∈ lab ((P.cmp n sR hB).WW σ), |x u| ≤ P.Pw := fun u hu => by
    by_cases h9 : u ∈ (P.cmp n sR hB).HH σ
    · rw [hx0 u (Or.inr h9), abs_zero]; linarith
    · obtain ⟨c, hc, h10⟩ := mem_biUnion.1 ((IsP.mem_lab _ u).1 hu)
      rw [← hE.Pw_eq]
      exact E.Phi_win c x (w c) (hPhi c hc) u (mem_sdiff.2 ⟨(IsP.mem_lab _ u).2 h10, fun h11 => h9 (mem_biUnion.2 ⟨c, hc, h11⟩)⟩)
  obtain ⟨y, hy1, hy2, hy3⟩ := hext ((P.cmp n sR hB).WW σ) hWne x P.Pw (by linarith) hxP
  have hy4 : decL (P.PL Ct) Ct ((P.cmp n sR hB).WW σ) y := hy3
  have hyB : ∀ u, |y u| ≤ P.PL Ct := fun u => by
    obtain ⟨q, _, h9⟩ := hy4 u
    refine h9.trans (mul_le_of_le_one_right hPL (Real.exp_le_one_iff.2 ?_))
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) hCt0.le)
  have hyH : ∀ u ∈ (P.cmp n sR hB).HH σ, y u = 0 := fun u hu => by rw [hy1 u (hHW u hu), hx0 u (Or.inr hu)]
  have hyH' : (fun u => if u ∈ (P.cmp n sR hB).HH σ then 0 else y u) = y := funext fun u => by split_ifs with h9; exacts [(hyH u h9).symm, rfl]
  have hPhy : ∀ c ∈ σ, E.Phi c y (w c) ≠ 0 := fun c hc => by
    have h9 : E.Phi c x (w c) = E.Phi c y (w c) := E.Phi_reads c (w c) x y fun u hu => (hy1 u ((IsP.mem_lab _ u).2 (mem_biUnion.2 ⟨c, hc, (IsP.mem_lab _ u).1 (mem_sdiff.1 hu).1⟩))).symm
    rw [← h9]; exact hPhi c hc
  -- the held data
  have hadm := (h6 n hN sR hB X a L E hE).2.2 σ hσ
  have hay := hadm y w hPhy
  have hax := hadm x w hPhi
  have hoky := (⟨hay.2.1, hay.2.2.1⟩ : _ ∧ _)
  have hokx := (⟨hax.2.1, hax.2.2.1⟩ : _ ∧ _)
  have hpos : ∀ q, 0 ≤ 1 + labF P n σ y w (Sum.inl q) / P.rho := fun q => by
    have h9 := (EwP.lab_rng y w hσ hrg (fun u _ => hyB u) u2 u3).1 q
    have h10 : 1 + labF P n σ y w (Sum.inl q) / P.rho = (P.rho + labF P n σ y w (Sum.inl q)) / P.rho := by
      have := hQ.r_pos.ne'
      field_simp
    rw [h10]
    exact div_nonneg (by linarith) hQ.r_pos.le
  -- the energies
  have hen := h2 n hN sR hB X a L E hE σ hσ hne y w hPhy hrg (by rw [hyH']; exact hy4)
  -- the interactions
  have hint := h3 n hN (famS P n σ) hS (hne.image _) (heldF P n σ w) (labF P n σ y w) (fun u hu => by
    have h9 : u ∉ (P.cmp n sR hB).HH σ := fun h10 => hu (by
      obtain ⟨c, hc, h11⟩ := (IsP.mem_HH u).1 h10
      exact mem_biUnion.2 ⟨c.1, mem_image_of_mem _ hc, h11⟩)
    rw [IsP.labF_out y w h9, PtP.WWf_S]
    exact hy4 u) hay.2.1 hay.2.2.1
  rw [PtP.WWf_S] at hint
  -- the exponent of the empty family
  have hfar := h4 n hN sR hB X a L E hE ((P.cmp n sR hB).WW σ) (PtP.offW σ y) w hWne (fun u hu => if_pos hu) fun u => by
    obtain ⟨q, hq, h9⟩ := hy4 u
    refine ⟨q, hq, ?_⟩
    unfold PtP.offW
    split_ifs
    · rw [abs_zero]; exact (abs_nonneg _).trans h9
    · exact h9
  -- the ties
  have hbi : 1 ≤ b⁻¹ := (one_le_inv₀ hb).2 hb1
  have hbm : max 1 b⁻¹ = b⁻¹ := max_eq_right hbi
  have hth0 : 0 ≤ b⁻¹ * P.tht Ct := by
    unfold RPar.tht
    have := (he 0).le
    positivity
  have hth1 : b⁻¹ * P.tht Ct ≤ τ := by
    refine le_trans (le_of_eq ?_) hl3
    unfold RPar.tht RPar.PL RPar.Pw
    rw [hee 0]; ring
  have hrr : 1 / τ ≤ (g.r : ℝ) := by
    have h9 := hG.rh_low 1 le_rfl hN0
    have h10 : P.LL 0 ≤ P.LL 1 := ScP.LL_mono hG 0
    have h11 := hL 1 hN0
    rw [hG.rh_zero.2]
    have h12 : P.LL 1 ≤ K * P.LL 1 := le_mul_of_one_le_left (by linarith) hK1
    linarith
  have htie : ∑ p : Finset (Cube M) × Finset (Cube M) with (P.cmp n sR hB).IsTie σ p.1 p.2, |E.gT p.1 p.2 ((P.cmp n sR hB).hit σ p.1) y w| ≤ ((P.cmp n sR hB).WW σ).card := by
    refine le_trans (sum_le_sum fun p hp => ?_) (hτ M (P.cmp n sR hB) σ (b⁻¹ * P.tht Ct) g.r hσ hth0 hth1 hrr fun c c' hcc z hz z' hz' => ?_)
    · rw [hbm]
      exact hT σ p.1 p.2 hσ (mem_filter.1 hp).2 y w hay fun u _ => hyB u
    · have h9 : g.r < dT z z' := hcc z hz z' hz'
      exact_mod_cast h9.le
  -- the logarithms
  have hsm : P.PL Ct * Cl ≤ P.rho := by
    unfold RPar.rho
    rw [le_div_iff₀ (he 0), hx, hee 0]
    have h9 : Real.exp (-P.LL 0) ≤ Real.exp (-P.LL 0) ^ (1 / 3 : ℝ) := by
      rw [← Real.exp_mul]
      exact Real.exp_le_exp.2 (by have := hL 0 (Nat.zero_le _); linarith)
    have h10 : 0 ≤ P.LL 0 ^ 4 := by have := hL 0 (Nat.zero_le _); positivity
    have h11 : Ct * Cl / δ₀ * (Real.exp (-P.LL 0) * P.LL 0 ^ 4) ≤ 1 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 h10) (by positivity)).trans hl4
    unfold RPar.PL RPar.Pw
    calc Ct * P.LL 0 ^ 4 * Cl * Real.exp (-P.LL 0) = δ₀ * (Ct * Cl / δ₀ * (Real.exp (-P.LL 0) * P.LL 0 ^ 4)) := by field_simp
      _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left h11 hd.le
      _ = δ₀ := mul_one _
  have hlog := PtP.logB hPL hQ.r_pos u2 (fun q => hCl M q) hsm hCt0 ((P.cmp n sR hB).WW σ) (σ.biUnion fun c => c.1.RN g.N g.bx g.ρf) y hy4
  have hgS := PtP.gS_exp w hσ hE hy1 hyH hup (hvac _) hint hfar htie hlog
  -- the constants of the removed sites
  have hCh := PtP.chB (famS P n σ) (by linarith : (0 : ℝ) ≤ K) (fun h hh => hL (h + 1) hh) hee hvS
  have hv0' : ∑ q ∈ RR (famS P n σ) 0, P.v0 q ≤ K * (RR (famS P n σ) 0).card := by
    refine (sum_le_card_nsmul _ _ K fun q _ => (?_ : P.v0 q ≤ K)).trans (le_of_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _)))
    unfold RPar.v0
    rw [hvac _ q, zero_add]
    exact hv0 hN0 q
  have hcore := PtP.core w hσ hN hK1 hG.e_pos he (fun h _ => by unfold RPar.pk; exact even_two_mul 4 |>.pow_nonneg _) hQ.s_le hμ hX hcX hread hE hy1 hpos hoky hen
    (Co := 1 / 2 * (y ⬝ᵥ (P.HsF *ᵥ y)) + (2 * Ct ^ 8 + 2) * ((P.cmp n sR hB).WW σ).card + 2 * K * ∑ h ∈ range g.N, ((HO (famS P n σ) h).card : ℝ)) (hgS.trans (le_of_eq (by ring))) hCh hv0'
  refine hcore.trans ?_
  rw [PtP.kep_xy w hσ hN hQ.s_le hy1 hoky hokx]
  have hkn : 0 ≤ kepF P n σ x w K := by rw [← PtP.kep_xy w hσ hN hQ.s_le hy1 hoky hokx]; exact PtP.kep_nn w hpos
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (prod_nonneg fun c _ => prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _))) hkn
  have hx01 : P.p.xh 0 ≤ 1 := hG.x_le.trans hη1
  have hxx : P.p.x₀ ^ 2 ≤ 1 := by
    have h9 : P.p.x₀ ≤ P.p.xh 0 := le_mul_of_one_le_right hG.x_pos.le (one_le_pow₀ (by norm_num))
    exact pow_le_one₀ hG.x_pos.le (h9.trans hx01)
  have hcost := PtP.cost_fam (P := P) (n := n) (hB := hB) (σ := σ) hN hCt hK1 hL (hx ▸ hd.le) hx01 hPw hμ hxx
  rw [PtP.gain_xy hy1, hy2]
  linarith

/-- **T9, T10.** The pointwise bound of the factors of a family of components. -/
theorem ptBd [LamR] (h2 : EnLow) (h3 : InterBd) (h4 : FarTot) (h5 : FormH) (h6 : LocHyp) : PtBd := PtP.ptBd0 h2 h3 h4 h5 h6 vacZero

end

end PaperLean

#print axioms PaperLean.ptBd
