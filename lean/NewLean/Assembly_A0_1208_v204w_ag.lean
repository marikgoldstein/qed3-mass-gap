import ShipBase.B1
import NewLean.Final_Assembly_v1_p435b_ag
import RecB.GenPBJS1.G15dIa
import RecB.GenPK112.GTiLet4
import RecB.GenPRG16.T141.SpLettersV3b
import RecB.GenPRG16.T141w148.GenPK147_B3V_GenPRG11_KSRange
import RecB.GenPRG16.T141z.TreeClause

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option autoImplicit false

section PR83CCBlock

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped Classical

namespace PR31CC

open HiggsIF

def curvChar (P : Finset (HiggsIF.Plaq ℤ)) (c : HiggsIF.Plaq ℤ → ℝ) : HiggsIF.Cfg ℤ → ℂ :=
  fun ω => Complex.exp (Complex.I * ((∑ p ∈ P, c p * ω.1 p : ℝ) : ℂ))

def CurvComb (G : HiggsIF.Cfg ℤ → ℂ) : Prop :=
  ∃ (k : ℕ) (z : Fin k → ℂ) (P : Fin k → Finset (HiggsIF.Plaq ℤ)) (c : Fin k → HiggsIF.Plaq ℤ → ℝ),
    G = fun ω => ∑ i, z i * curvChar (P i) (c i) ω

end PR31CC

end

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal

namespace PR83CC

open NewLeanP5

open HiggsIF HiggsBridge NewLeanGen

open Classical

variable {δ₀ : ℝ} {hδ : 0 < δ₀} {j : ℕ}

def D3PosAtCl [LamR] (Cl : (Cfg ℤ → ℂ) → Prop) (Fam : A0Family δ₀ hδ j) (ℓ m : ℝ) : Prop :=
  ∀ N : ℕ, Fam.N₀ ℓ ≤ N → ∀ F : Cfg ℤ → ℂ, IsBBL F → Cl F → IsPosTime F →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 0 < q → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], j ∣ M → M₁ ≤ M → Fam.M₀ ℓ N ≤ M →
      ‖torusCov (cf δ₀ ℓ hδ N (Fam.δm ℓ N (M * 5 ^ N))) (M * 5 ^ N)
          (Theta0 F) (tauF ((q * j * 5 ^ N : ℕ) : ℤ) F)‖
        ≤ K * Real.exp (-m * ((q : ℝ) * (j : ℝ) - 1))

def D3AllAtCl [LamR] (Cl : (Cfg ℤ → ℂ) → Prop) (Fam : A0Family δ₀ hδ j) (ℓ m : ℝ) : Prop :=
  ∀ N : ℕ, Fam.N₀ ℓ ≤ N → ∀ F : Cfg ℤ → ℂ, IsBBL F → Cl F →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 0 < q → ∃ M₁ : ℕ, ∀ (M : ℕ) [NeZero M], j ∣ M → M₁ ≤ M → Fam.M₀ ℓ N ≤ M →
      ‖torusCov (cf δ₀ ℓ hδ N (Fam.δm ℓ N (M * 5 ^ N))) (M * 5 ^ N)
          (Theta0 F) (tauF ((q * j * 5 ^ N : ℕ) : ℤ) F)‖
        ≤ K * Real.exp (-m * ((q : ℝ) * (j : ℝ) - 1))

theorem d3All_of_d3PosCl [LamR] (Cl : (Cfg ℤ → ℂ) → Prop) (hτ : ∀ (s : ℤ) (F : Cfg ℤ → ℂ), Cl F → Cl (tauF s F))
    (Fam : A0Family δ₀ hδ j) (hj0 : 0 < j) (ℓ m : ℝ)
    (h : D3PosAtCl Cl Fam ℓ m) : D3AllAtCl Cl Fam ℓ m := by
  intro N hN F hF hCl
  obtain ⟨P, X, hloc⟩ := hF.isLocal
  obtain ⟨C, hC⟩ := hF.bounded
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set T : ℕ := ∑ p ∈ P, (p.1 2).natAbs + ∑ x ∈ X, (x 2).natAbs with hT
  set q₀ : ℕ := T + 1 with hq₀
  set s₀ : ℤ := ((q₀ * j * 5 ^ N : ℕ) : ℤ) with hs₀
  have hTs : (T : ℤ) ≤ s₀ := by
    have h1 : 1 ≤ j * 5 ^ N := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : T ≤ q₀ * j * 5 ^ N := by
      calc T ≤ q₀ := Nat.le_succ T
        _ = q₀ * 1 := (mul_one _).symm
        _ ≤ q₀ * (j * 5 ^ N) := Nat.mul_le_mul_left _ h1
        _ = q₀ * j * 5 ^ N := (mul_assoc _ _ _).symm
    rw [hs₀]; exact_mod_cast this
  have hPpos : ∀ p ∈ P, -(p.1 2) ≤ s₀ := fun p hp => by
    have h1 : (p.1 2).natAbs ≤ T :=
      le_trans (Finset.single_le_sum (f := fun p : Plaq ℤ => (p.1 2).natAbs) (fun _ _ => Nat.zero_le _) hp)
        (by rw [hT]; exact Nat.le_add_right _ _)
    have h3 : ((p.1 2).natAbs : ℤ) ≤ T := by exact_mod_cast h1
    have h2 : -(p.1 2) ≤ ((p.1 2).natAbs : ℤ) := by omega
    linarith
  have hXpos : ∀ x ∈ X, -(x 2) ≤ s₀ := fun x hx => by
    have h1 : (x 2).natAbs ≤ T :=
      le_trans (Finset.single_le_sum (f := fun x : Site ℤ => (x 2).natAbs) (fun _ _ => Nat.zero_le _) hx)
        (by rw [hT]; exact Nat.le_add_left _ _)
    have h3 : ((x 2).natAbs : ℤ) ≤ T := by exact_mod_cast h1
    have h2 : -(x 2) ≤ ((x 2).natAbs : ℤ) := by omega
    linarith
  obtain ⟨K', hK'1, hK'⟩ := h N hN (tauF s₀ F) (isBBL_tauF_P4 s₀ hF) (hτ s₀ F hCl)
    (isPosTime_tauF_P4 P X hloc s₀ hPpos hXpos)
  set E : ℝ := Real.exp (|m| * (2 * (q₀ : ℝ) * j)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  refine ⟨max K' (2 * C ^ 2 + 1) * E, one_le_mul_of_one_le_of_one_le
    (le_trans hK'1 (le_max_left _ _)) hE1, fun q hq => ?_⟩
  by_cases hq2 : 2 * q₀ < q
  · obtain ⟨M₁, hM₁⟩ := hK' (q - 2 * q₀) (by omega)
    refine ⟨M₁, fun M _ hjM hM₁M hM₀ => ?_⟩
    have hb := hM₁ M hjM hM₁M hM₀
    have hs : ((q * j * 5 ^ N : ℕ) : ℤ) = (((q - 2 * q₀) * j * 5 ^ N : ℕ) : ℤ) + 2 * s₀ := by
      rw [hs₀]; push_cast [Nat.cast_sub hq2.le]; ring
    rw [hs, ← torusCov_shift_P4 (M * 5 ^ N) _ F hF.measurable C hC s₀ _]
    have hqr : (((q - 2 * q₀ : ℕ) : ℝ)) = (q : ℝ) - 2 * q₀ := by
      rw [Nat.cast_sub hq2.le]; push_cast; ring
    have hX0 : 0 ≤ 2 * (q₀ : ℝ) * j := by positivity
    calc _ ≤ K' * Real.exp (-m * (((q - 2 * q₀ : ℕ) : ℝ) * j - 1)) := hb
      _ = K' * Real.exp (m * (2 * q₀ * j)) * Real.exp (-m * ((q : ℝ) * j - 1)) := by
          rw [mul_assoc, ← Real.exp_add, hqr]; congr 2; ring
      _ ≤ max K' (2 * C ^ 2 + 1) * E * Real.exp (-m * ((q : ℝ) * j - 1)) := by
          gcongr
          · exact le_max_left _ _
          · rw [hE]
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self m) hX0)
  · refine ⟨0, fun M _ _ _ _ => ?_⟩
    have hcov := torusCov_norm_le_P4 (M * 5 ^ N) (cf δ₀ ℓ hδ N (Fam.δm ℓ N (M * 5 ^ N)))
      (Theta0 F) (tauF ((q * j * 5 ^ N : ℕ) : ℤ) F) (measurable_Theta0_P4 hF.measurable)
      (measurable_tauF_P4 _ hF.measurable) C (fun ω => by rw [Theta0, norm_star]; exact hC _)
      (fun ω => hC _)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqle : (q : ℝ) ≤ 2 * q₀ := by exact_mod_cast (not_lt.1 hq2)
    have hY0 : 0 ≤ (q : ℝ) * j - 1 := by nlinarith
    have hY1 : (q : ℝ) * j - 1 ≤ 2 * q₀ * j := by nlinarith
    have hexp : 1 ≤ E * Real.exp (-m * ((q : ℝ) * j - 1)) := by
      rw [hE, ← Real.exp_add]
      apply Real.one_le_exp
      have h1 : -(|m| * ((q : ℝ) * j - 1)) ≤ -m * ((q : ℝ) * j - 1) := by
        nlinarith [neg_abs_le m, le_abs_self m]
      have h2 : |m| * ((q : ℝ) * j - 1) ≤ |m| * (2 * q₀ * j) :=
        mul_le_mul_of_nonneg_left hY1 (abs_nonneg m)
      linarith
    calc _ ≤ 2 * C ^ 2 := hcov
      _ ≤ max K' (2 * C ^ 2 + 1) * 1 := by rw [mul_one]; exact le_trans (by linarith) (le_max_right _ _)
      _ ≤ max K' (2 * C ^ 2 + 1) * (E * Real.exp (-m * ((q : ℝ) * j - 1))) :=
          mul_le_mul_of_nonneg_left hexp (le_trans (by positivity) (le_max_right _ _))
      _ = _ := by ring

theorem pull_fst_rep (g : HiggsIF.LatSym ℤ) (p : HiggsIF.Plaq ℤ) :
    ∃ (a : ℝ) (q : HiggsIF.Plaq ℤ), ∀ ω : HiggsIF.Cfg ℤ, (HiggsIF.pull g ω).1 p = a * ω.1 q := by
  by_cases h1 : g.perm p.2.1.1 < g.perm p.2.1.2
  · refine ⟨(((g.sgn p.2.1.1 * g.sgn p.2.1.2 : ℤˣ) : ℤ) : ℝ),
      (g.act p.1 + g.corner p.2.1.1 + g.corner p.2.1.2, ⟨(g.perm p.2.1.1, g.perm p.2.1.2), h1⟩), fun ω => ?_⟩
    simp only [HiggsIF.pull, HiggsIF.evalAnti, dif_pos h1]
  · by_cases h2 : g.perm p.2.1.2 < g.perm p.2.1.1
    · refine ⟨-(((g.sgn p.2.1.1 * g.sgn p.2.1.2 : ℤˣ) : ℤ) : ℝ),
        (g.act p.1 + g.corner p.2.1.1 + g.corner p.2.1.2, ⟨(g.perm p.2.1.2, g.perm p.2.1.1), h2⟩), fun ω => ?_⟩
      simp only [HiggsIF.pull, HiggsIF.evalAnti, dif_neg h1, dif_pos h2, mul_neg, neg_mul]
    · refine ⟨0, p, fun ω => ?_⟩
      simp only [HiggsIF.pull, HiggsIF.evalAnti, dif_neg h1, dif_neg h2, mul_zero, zero_mul]

theorem curvChar_comp_rep (T : HiggsIF.Cfg ℤ → HiggsIF.Cfg ℤ)
    (hrep : ∀ p : HiggsIF.Plaq ℤ, ∃ (a : ℝ) (q : HiggsIF.Plaq ℤ), ∀ ω : HiggsIF.Cfg ℤ, (T ω).1 p = a * ω.1 q)
    (P : Finset (HiggsIF.Plaq ℤ)) (c : HiggsIF.Plaq ℤ → ℝ) :
    ∃ (P' : Finset (HiggsIF.Plaq ℤ)) (c' : HiggsIF.Plaq ℤ → ℝ),
      ∀ ω, PR31CC.curvChar P c (T ω) = PR31CC.curvChar P' c' ω := by
  choose a q hq using hrep
  refine ⟨P.image q, fun p' => ∑ p ∈ P.filter (fun p => q p = p'), c p * a p, fun ω => ?_⟩
  have key : (∑ p ∈ P, c p * (T ω).1 p) =
      ∑ p' ∈ P.image q, (∑ p ∈ P.filter (fun p => q p = p'), c p * a p) * ω.1 p' := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem q hp) (fun p => c p * (T ω).1 p)]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hq p ω, (Finset.mem_filter.1 hp).2]
    ring
  simp only [PR31CC.curvChar]
  rw [key]

theorem curvComb_comp (T : HiggsIF.Cfg ℤ → HiggsIF.Cfg ℤ)
    (hrep : ∀ p : HiggsIF.Plaq ℤ, ∃ (a : ℝ) (q : HiggsIF.Plaq ℤ), ∀ ω : HiggsIF.Cfg ℤ, (T ω).1 p = a * ω.1 q)
    (F : HiggsIF.Cfg ℤ → ℂ) (hF : PR31CC.CurvComb F) : PR31CC.CurvComb (fun ω => F (T ω)) := by
  obtain ⟨k, z, P, c, rfl⟩ := hF
  choose P' c' hPc using fun i => curvChar_comp_rep T hrep (P i) (c i)
  refine ⟨k, z, P', c', funext fun ω => ?_⟩
  show ∑ i, z i * PR31CC.curvChar (P i) (c i) (T ω) = _
  exact Finset.sum_congr rfl fun i _ => by rw [hPc i ω]

theorem curvComb_tauF (s : ℤ) (F : HiggsIF.Cfg ℤ → ℂ) (hF : PR31CC.CurvComb F) :
    PR31CC.CurvComb (NewLeanGen.tauF s F) :=
  curvComb_comp (HiggsIF.pull (NewLeanGen.shiftT s)) (pull_fst_rep (NewLeanGen.shiftT s)) F hF

theorem d3All_of_d3PosCC [LamR] (Fam : A0Family δ₀ hδ j) (hj0 : 0 < j) (ℓ m : ℝ) (h : D3PosAtCl PR31CC.CurvComb Fam ℓ m) :
    D3AllAtCl PR31CC.CurvComb Fam ℓ m :=
  d3All_of_d3PosCl PR31CC.CurvComb curvComb_tauF Fam hj0 ℓ m h

end PR83CC

end

noncomputable section

open MeasureTheory ProbabilityTheory

open Classical

namespace PR83CC

open NewLeanP5 NewLeanGen HiggsIF HiggsBridge

variable {δ₀ : ℝ} {hδ : 0 < δ₀} {j : ℕ}

theorem plaq_support_finite (ε : ℝ) (hε : 0 < ε) (σ : HiggsIF.T) :
    ∃ S : Finset (HiggsIF.Plaq ℤ), ∀ p ∉ S, σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) = 0 := by
  have hb : ∀ μ ν : Fin 3, ∃ R : ℝ, ∀ ξ : HiggsIF.E3, σ.1.1 μ ν ξ ≠ 0 → ‖ξ‖ ≤ R := by
    intro μ ν
    obtain ⟨R, hR⟩ := (IsCompact.isBounded (σ.isTestPair.compact_f μ ν)).subset_closedBall 0
    refine ⟨R, fun ξ hξ => ?_⟩
    have h1 := hR (subset_tsupport _ hξ)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1
  choose R hR using hb
  have hRle : ∀ μ ν : Fin 3, R μ ν ≤ ∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'| := fun μ ν =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun ν' => |R μ ν'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ ν)).trans (Finset.single_le_sum (f := fun μ' => ∑ ν' : Fin 3, |R μ' ν'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)))
  refine ⟨Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(⌈(∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'|) / ε⌉ + 1))
      (⌈(∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'|) / ε⌉ + 1)) ×ˢ Finset.univ, fun p hp => ?_⟩
  by_contra hne
  apply hp
  have hRp := (hR _ _ _ hne).trans (hRle _ _)
  have hceil : (∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'|) / ε ≤
      ((⌈(∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'|) / ε⌉ : ℤ) : ℝ) := Int.le_ceil _
  have hcoord : ∀ i : Fin 3, |(p.1 i : ℝ)| ≤ (∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'|) / ε + 1 := by
    intro i
    have h1 : ‖HiggsIF.plaqCentre ε p i‖ ≤ ∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'| :=
      (norm_le_pi_norm (HiggsIF.plaqCentre ε p) i).trans hRp
    rw [Real.norm_eq_abs] at h1
    obtain ⟨δ, hδ0, hδ1, he⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ HiggsIF.plaqCentre ε p i = ε * ((p.1 i : ℝ) + δ) :=
      ⟨if i = p.2.1.1 ∨ i = p.2.1.2 then 1 / 2 else 0, by split_ifs <;> norm_num, by split_ifs <;> norm_num, rfl⟩
    rw [he, abs_mul, abs_of_pos hε] at h1
    have h2 : |(p.1 i : ℝ) + δ| ≤ (∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'|) / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have h3 := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.mem_product, Fintype.mem_piFinset]
  refine ⟨fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_univ _⟩
  · have h4 := (abs_le.1 (hcoord i)).1
    have h5 : (-((⌈(∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'|) / ε⌉ + 1 : ℤ) : ℝ)) ≤ ((p.1 i : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h5
  · have h4 := (abs_le.1 (hcoord i)).2
    have h5 : ((p.1 i : ℤ) : ℝ) ≤ ((⌈(∑ μ' : Fin 3, ∑ ν' : Fin 3, |R μ' ν'|) / ε⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h5

theorem expPhi_zero_eq (ε : ℝ) (σ : HiggsIF.T) (S : Finset (HiggsIF.Plaq ℤ))
    (hS : ∀ p ∉ S, σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) = 0) (ω : HiggsIF.Cfg ℤ) :
    HiggsIF.expPhi ε (fun _ => 0) σ ω =
      PR31CC.curvChar S (fun p => ε ^ (3 / 2 : ℝ) * σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p)) ω := by
  have ht : (∑' p : HiggsIF.Plaq ℤ, σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) * ω.1 p) =
      ∑ p ∈ S, σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) * ω.1 p :=
    tsum_eq_sum (fun p hp => by rw [hS p hp, zero_mul])
  have hP : HiggsIF.Phi ε (fun _ => 0) σ ω =
      ∑ p ∈ S, ε ^ (3 / 2 : ℝ) * σ.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre ε p) * ω.1 p := by
    unfold HiggsIF.Phi
    rw [ht]
    simp only [mul_zero, tsum_zero, add_zero]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [HiggsIF.expPhi, PR31CC.curvChar]
  rw [hP]

theorem curvComb_fineObs (δ₀ : ℝ) (hδ : 0 < δ₀) (N : ℕ) (a : HiggsIF.Alg) :
    PR31CC.CurvComb (HiggsBridge.fineObs δ₀ N a) := by
  choose S hS using fun σ : HiggsIF.T => plaq_support_finite (HiggsIF.eps δ₀ N) (HiggsIF.eps_pos hδ N) σ
  refine ⟨a.coeff.support.card, fun i => a.coeff (a.coeff.support.equivFin.symm i).1,
    fun i => S (a.coeff.support.equivFin.symm i).1,
    fun i p => HiggsIF.eps δ₀ N ^ (3 / 2 : ℝ) *
      (a.coeff.support.equivFin.symm i).1.1.1 p.2.1.1 p.2.1.2 (HiggsIF.plaqCentre (HiggsIF.eps δ₀ N) p),
    funext fun ω => ?_⟩
  have h1 : HiggsBridge.fineObs δ₀ N a ω =
      ∑ σ ∈ a.coeff.support, a.coeff σ * HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) σ ω := by
    simp only [HiggsBridge.fineObs, HiggsIF.iota, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, ← Finset.sum_coe_sort a.coeff.support, ← Equiv.sum_comp a.coeff.support.equivFin.symm]
  exact Finset.sum_congr rfl fun i _ => by rw [expPhi_zero_eq _ _ (S _) (hS _) ω]

end PR83CC

end

end PR83CCBlock

set_option autoImplicit false

set_option autoImplicit false

noncomputable section

open Classical

namespace NewLeanAsm1207

open NewLeanP5 NewLeanGen HiggsIF HiggsBridge MeasureTheory

variable (δ₀ : ℝ) (hδ : 0 < δ₀)

variable [hδ1F : Fact (δ₀ ≤ (10 : ℝ) ^ (-399 : ℤ))]

namespace XN4W2

open NewLeanAsm1207

instance neZeroMul (M n : ℕ) [NeZero M] : NeZero (M * 5 ^ n) :=
  ⟨Nat.mul_ne_zero (NeZero.ne M) (pow_ne_zero n (by norm_num))⟩

end XN4W2

end NewLeanAsm1207

theorem EG13T1.torusCov_eq_tmE [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (N n : ℕ) [NeZero n] (x : ℝ)
    (F G : HiggsIF.Cfg ℤ → ℂ) :
    NewLeanGen.torusCov (NewLeanP5.cf δ₀ ℓ hδ N x) n F G =
      NewLeanTop.tmE δ₀ ℓ N n x (F * G) - NewLeanTop.tmE δ₀ ℓ N n x F * NewLeanTop.tmE δ₀ ℓ N n x G := by
  have h : 0 < δ₀ ∧ n ≠ 0 := ⟨hδ, NeZero.ne n⟩
  unfold NewLeanGen.torusCov NewLeanTop.tmE
  simp only [dif_pos h]
  all_goals rfl

theorem EG13T1.fsE_pair_le [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j N : ℕ) (hj : 0 < j) (δm : ℕ → ℕ → ℝ)
    (A B C : HiggsIF.Cfg ℤ → ℂ)
    (hAm : Measurable A) (hAb : ∃ c, ∀ ω : HiggsIF.Cfg ℤ, ‖A ω‖ ≤ c)
    (hBm : Measurable B) (hBb : ∃ c, ∀ ω : HiggsIF.Cfg ℤ, ‖B ω‖ ≤ c)
    (hCm : Measurable C) (hCb : ∃ c, ∀ ω : HiggsIF.Cfg ℤ, ‖C ω‖ ≤ c) (b : ℝ)
    (hev : ∀ᶠ k in Filter.atTop,
      ‖NewLeanTop.seqE δ₀ ℓ j N δm A k -
          NewLeanTop.seqE δ₀ ℓ j N δm B k * NewLeanTop.seqE δ₀ ℓ j N δm C k‖ ≤ b) :
    ‖NewLeanTop.fsE δ₀ ℓ j N δm A -
        NewLeanTop.fsE δ₀ ℓ j N δm B * NewLeanTop.fsE δ₀ ℓ j N δm C‖ ≤ b := by
  have tA := NewLeanTop.fsE_tendsto δ₀ ℓ hδ j N hj δm A hAm hAb
  have tB := NewLeanTop.fsE_tendsto δ₀ ℓ hδ j N hj δm B hBm hBb
  have tC := NewLeanTop.fsE_tendsto δ₀ ℓ hδ j N hj δm C hCm hCb
  have hT := (tA.sub (tB.mul tC)).norm
  have hUE : NewLeanTop.UE ≤ Filter.atTop :=
    (Filter.hyperfilter_le_cofinite : (↑(Filter.hyperfilter ℕ) : Filter ℕ) ≤ Filter.cofinite).trans
      Nat.cofinite_eq_atTop.le
  exact le_of_tendsto hT (Filter.Eventually.filter_mono hUE hev)

theorem EG13T1.fineClustering_of_D3PosAtCC [LamR] (D : HiggsBridge.PaperData) (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) {j : ℕ}
    (Fam : NewLeanP5.A0Family δ₀ hδ j) (hj : 0 < j) (m : ℝ) (hm : 0 < m)
    (hD3 : PR83CC.D3PosAtCl PR31CC.CurvComb Fam ℓ m)
    (hDj : D.j δ₀ = j) (hDN : D.N₀ δ₀ ℓ = Fam.N₀ ℓ) (hDm : D.m δ₀ ℓ = m)
    (hDω : ∀ N : ℕ, D.ω δ₀ ℓ N = NewLeanTop.fsE δ₀ ℓ j N (Fam.δm ℓ)) :
    HiggsBridge.FineClustering D δ₀ ℓ := by
  have hAll : PR83CC.D3AllAtCl PR31CC.CurvComb Fam ℓ m := PR83CC.d3All_of_d3PosCC Fam hj ℓ m hD3
  have hδne : δ₀ ≠ 0 := hδ.ne'
  unfold HiggsBridge.FineClustering
  refine ⟨?_, ?_⟩
  · rw [hDm]
    exact hm
  · intro N hN a ha
    have hN' : Fam.N₀ ℓ ≤ N := by
      rw [← hDN]
      exact hN
    have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
    obtain ⟨K, hK1, hK⟩ := hAll N hN' (HiggsBridge.fineObs δ₀ N a) (HiggsBridge.isBBL_iota_A a hε)
      (PR83CC.curvComb_fineObs δ₀ hδ N a)
    refine ⟨K, hK1, ?_⟩
    intro q hq
    obtain ⟨M₁, hM₁⟩ := hK q hq
    have hs : HiggsBridge.sepTime D δ₀ q = (((q * j * 5 ^ N : ℕ) : ℤ) : ℝ) * HiggsIF.eps δ₀ N := by
      rw [HiggsBridge.sepTime, hDj, HiggsIF.eps]
      push_cast
      first
        | (have h5 : (5 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num); rw [mul_div_assoc', eq_div_iff h5]; ring)
        | (field_simp; ring)
        | field_simp
    have hT : HiggsBridge.fineObs δ₀ N (HiggsIF.tauA (HiggsBridge.sepTime D δ₀ q) a) =
        NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) (HiggsBridge.fineObs δ₀ N a) := by
      rw [hs]
      exact NewLeanGen.fineObs_tauA δ₀ N ((q * j * 5 ^ N : ℕ) : ℤ) a
    have hΘ : HiggsBridge.fineObs δ₀ N (HiggsIF.ThetaA a) =
        NewLeanGen.Theta0 (HiggsBridge.fineObs δ₀ N a) := NewLeanGen.fineObs_ThetaA δ₀ N a
    have hP : HiggsBridge.fineObs δ₀ N (HiggsIF.ThetaA a * HiggsIF.tauA (HiggsBridge.sepTime D δ₀ q) a) =
        NewLeanGen.Theta0 (HiggsBridge.fineObs δ₀ N a) *
          NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) (HiggsBridge.fineObs δ₀ N a) := by
      rw [NewLeanGen.fineObs_mul hδ N, hΘ, hT]
    have hbP : HiggsIF.IsBBL (HiggsBridge.fineObs δ₀ N
        (HiggsIF.ThetaA a * HiggsIF.tauA (HiggsBridge.sepTime D δ₀ q) a)) := HiggsBridge.isBBL_iota_A _ hε
    have hbΘ : HiggsIF.IsBBL (HiggsBridge.fineObs δ₀ N (HiggsIF.ThetaA a)) := HiggsBridge.isBBL_iota_A _ hε
    have hbT : HiggsIF.IsBBL (HiggsBridge.fineObs δ₀ N (HiggsIF.tauA (HiggsBridge.sepTime D δ₀ q) a)) :=
      HiggsBridge.isBBL_iota_A _ hε
    have hexp : -(D.m δ₀ ℓ / δ₀) * (HiggsBridge.sepTime D δ₀ q - δ₀) = -m * ((q : ℝ) * (j : ℝ) - 1) := by
      rw [hDm, HiggsBridge.sepTime, hDj]
      first
        | (rw [show -(m / δ₀) * ((q : ℝ) * (j : ℝ) * δ₀ - δ₀) =
              -(m * ((q : ℝ) * (j : ℝ) * δ₀ - δ₀)) / δ₀ by ring, div_eq_iff hδne]; ring)
        | (field_simp; ring)
        | field_simp
    rw [hDω N, hexp]
    refine EG13T1.fsE_pair_le δ₀ ℓ hδ j N hj (Fam.δm ℓ) _ _ _ hbP.measurable hbP.bounded hbΘ.measurable
      hbΘ.bounded hbT.measurable hbT.bounded _ ?_
    rw [Filter.eventually_atTop]
    refine ⟨max M₁ (Fam.M₀ ℓ N), ?_⟩
    intro k hk
    have hkM : k + 1 ≤ (k + 1) * j := by
      first
        | exact Nat.le_mul_of_pos_right (k + 1) hj
        | exact Nat.le_mul_of_pos_right hj
        | exact le_mul_of_one_le_right (Nat.zero_le (k + 1)) hj
        | nlinarith [hj]
    have hM1 : M₁ ≤ (k + 1) * j :=
      le_trans (le_max_left M₁ (Fam.M₀ ℓ N)) (le_trans hk (le_trans (Nat.le_succ k) hkM))
    have hM0 : Fam.M₀ ℓ N ≤ (k + 1) * j :=
      le_trans (le_max_right M₁ (Fam.M₀ ℓ N)) (le_trans hk (le_trans (Nat.le_succ k) hkM))
    have hpos : 0 < (k + 1) * j := lt_of_lt_of_le (Nat.succ_pos k) hkM
    haveI hMnz : NeZero ((k + 1) * j) := by
      first
        | exact NeZero.of_pos hpos
        | exact ⟨Nat.pos_iff_ne_zero.mp hpos⟩
    have hb := hM₁ ((k + 1) * j) (Nat.dvd_mul_left j (k + 1)) hM1 hM0
    rw [EG13T1.torusCov_eq_tmE] at hb
    rw [hP, hΘ, hT]
    exact hb

end
