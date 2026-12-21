import ShipBase.B2
import NewLean.Interface_Moments_v3_p435b_ag

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace GaussDomP8

open HiggsIF

theorem summable_pi_prod_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ → ℂ)
    (hf : ∀ i, Summable fun k => ‖f i k‖) : Summable fun m : ι → ℤ => ‖∏ i, f i (m i)‖ := by
  refine summable_of_sum_le (c := ∏ i, ∑' k, ‖f i k‖) (fun m => norm_nonneg _) fun s => ?_
  calc ∑ m ∈ s, ‖∏ i, f i (m i)‖
      ≤ ∑ m ∈ Fintype.piFinset (fun i => s.image (fun m => m i)), ∏ i, ‖f i (m i)‖ := by
        simp_rw [norm_prod]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem _ hm
        · intro m _ _
          exact Finset.prod_nonneg fun i _ => norm_nonneg _
    _ = ∏ i, ∑ k ∈ s.image (fun m => m i), ‖f i k‖ := by rw [Finset.prod_univ_sum]
    _ ≤ ∏ i, ∑' k, ‖f i k‖ := by
        apply Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => norm_nonneg _)
        exact fun i _ => (hf i).sum_le_tsum _ (fun k _ => norm_nonneg _)

theorem tsum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ → ℂ)
    (hf : ∀ i, Summable fun k => ‖f i k‖) :
    ∑' m : ι → ℤ, ∏ i, f i (m i) = ∏ i, ∑' k, f i k := by
  have hs : Summable fun m : ι → ℤ => ∏ i, f i (m i) := (summable_pi_prod_norm f hf).of_norm
  let S : ℕ → Finset (ι → ℤ) := fun N => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let S1 : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) N
  have hS1 : Tendsto S1 atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun N M h => ?_) fun k => ⟨k.natAbs, ?_⟩
    · exact Finset.Icc_subset_Icc (by simp only [neg_le_neg_iff, Nat.cast_le]; exact h)
        (by exact_mod_cast h)
    · simp only [S1, Finset.mem_Icc]
      constructor <;> omega
  have hS : Tendsto S atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun N M h => ?_) fun m => ?_
    · intro x hx
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
      intro i
      have := hx i
      constructor <;> omega
    · refine ⟨∑ i, (m i).natAbs, ?_⟩
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have h1 : (m i).natAbs ≤ ∑ j, (m j).natAbs :=
        Finset.single_le_sum (f := fun j => (m j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : ((m i).natAbs : ℤ) ≤ ((∑ j, (m j).natAbs : ℕ) : ℤ) := by exact_mod_cast h1
      constructor <;> omega
  have h1 : Tendsto (fun N => ∑ m ∈ S N, ∏ i, f i (m i)) atTop (𝓝 (∑' m : ι → ℤ, ∏ i, f i (m i))) :=
    hs.hasSum.comp hS
  have h2 : Tendsto (fun N => ∑ m ∈ S N, ∏ i, f i (m i)) atTop (𝓝 (∏ i, ∑' k, f i k)) := by
    have e : ∀ N, ∑ m ∈ S N, ∏ i, f i (m i) = ∏ i, ∑ k ∈ S1 N, f i k := fun N =>
      (Finset.prod_univ_sum (fun _ => S1 N) f).symm
    simp_rw [e]
    exact tendsto_finsetProd _ fun i _ => ((hf i).of_norm.hasSum.comp hS1)
  exact tendsto_nhds_unique h1 h2

theorem summable_gauss_shift (c a : ℝ) (hc : 0 < c) :
    Summable fun k : ℤ => Real.exp (-(a + c * k) ^ 2 / 2) :=
  (HiggsBridge.C2aux.summable_exp_shift_bound |a| c hc).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    fun k => HiggsBridge.C2aux.exp_shift_le |a| c a hc le_rfl k

theorem poisson_char (γ : ℝ) (hγ : 0 < γ) (x ψ : ℝ) :
    ∑' k : ℤ, Complex.exp (((-(x + 2 * Real.pi / γ * k) ^ 2 / 2 : ℝ) : ℂ)
        + 2 * Real.pi * Complex.I * ψ * k)
      = ((Real.sqrt (2 * Real.pi) * γ / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' l : ℤ, Complex.exp (((-γ ^ 2 * (l - ψ) ^ 2 / 2 : ℝ) : ℂ) + Complex.I * γ * (l - ψ) * x) := by
  have hpi := Real.pi_pos
  set v : ℝ := 2 * Real.pi / γ with hv
  have hvpos : 0 < v := by positivity
  set A : ℝ := v ^ 2 / (2 * Real.pi) with hA
  have hApos : 0 < A := by positivity
  have hre : 0 < ((A : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hApos
  have hP := Complex.tsum_exp_neg_quadratic hre (((-x * v / (2 * Real.pi)) : ℝ) + Complex.I * ψ)
  have eL : ∀ k : ℤ, Complex.exp (((-(x + v * k) ^ 2 / 2 : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ψ * k)
      = Complex.exp ((-x ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (-Real.pi * (A : ℂ) * k ^ 2
          + 2 * Real.pi * (((-x * v / (2 * Real.pi)) : ℝ) + Complex.I * ψ) * k) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    rw [hA]
    push_cast
    field_simp
    ring
  have eR : ∀ l : ℤ, Complex.exp ((-x ^ 2 / 2 : ℝ) : ℂ) *
      Complex.exp (-Real.pi / (A : ℂ) * (l + Complex.I * (((-x * v / (2 * Real.pi)) : ℝ) + Complex.I * ψ)) ^ 2)
      = Complex.exp (((-γ ^ 2 * (l - ψ) ^ 2 / 2 : ℝ) : ℂ) + Complex.I * γ * (l - ψ) * x) := by
    intro l
    rw [← Complex.exp_add]
    congr 1
    have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have h1 : -(Real.pi : ℂ) / (A : ℂ) = -(γ : ℂ) ^ 2 / 2 := by
      rw [hA, hv]; push_cast; field_simp; (try ring)
    set w : ℂ := (x : ℂ) / γ with hw
    have hx : (x : ℂ) = γ * w := by rw [hw]; field_simp
    have h2 : Complex.I * (((-x * v / (2 * Real.pi)) : ℝ) + Complex.I * ψ) = -(ψ : ℂ) - Complex.I * w := by
      rw [hv]; push_cast; rw [hx]; field_simp; (try ring_nf); (try rw [Complex.I_sq]); (try ring)
    rw [h1, h2]
    push_cast
    rw [hx]
    linear_combination (-(γ : ℂ) ^ 2 * w ^ 2 / 2) * Complex.I_sq
  have hcst : 1 / ((A : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) * γ / (2 * Real.pi) : ℝ) : ℂ) := by
    have h1 : ((A : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((A ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hApos.le]; push_cast; ring_nf
    rw [h1, ← Real.sqrt_eq_rpow, hA, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ 2 * Real.pi),
      Real.sqrt_sq hvpos.le, hv]
    have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    push_cast
    have hsc : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    field_simp
    try rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    try push_cast
    try ring
  simp_rw [eL]
  rw [tsum_mul_left, hP, ← hcst, mul_left_comm, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun l => eR l

theorem integral_char_one (k : ℤ) :
    ∫ t, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * k) ∂((volume : Measure ℝ).restrict (Set.Ioc 0 1))
      = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp
  · have hc : 2 * Real.pi * Complex.I * k ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      simp [hpi, this, Complex.I_ne_zero]
    have e : ∀ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * k)
        = Complex.exp ((2 * Real.pi * Complex.I * k) * t) := fun t => by ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * k) = 1 := by
      rw [show 2 * Real.pi * Complex.I * k = k * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h1]

variable (n : ℕ) [NeZero n]

def phiMeasure : Measure (Site (ZMod n) → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure (phiMeasure n) := by
  unfold phiMeasure
  have : ∀ _ : Site (ZMod n), IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun _ => ⟨by simp⟩
  infer_instance

theorem integral_char (k : Site (ZMod n) → ℤ) :
    ∫ φ, Complex.exp (2 * Real.pi * Complex.I * ∑ x, (φ x : ℂ) * k x) ∂(phiMeasure n)
      = if k = 0 then 1 else 0 := by
  have e : ∀ φ : Site (ZMod n) → ℝ, Complex.exp (2 * Real.pi * Complex.I * ∑ x, (φ x : ℂ) * k x)
      = ∏ x, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ) * k x) := fun φ => by
    rw [Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun x _ => by ring_nf
  simp_rw [e]
  unfold phiMeasure
  rw [integral_fintype_prod_eq_prod (f := fun x (t : ℝ) => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * k x))]
  simp_rw [integral_char_one]
  split_ifs with hk
  · subst hk; simp
  · obtain ⟨x, hx⟩ : ∃ x, k x ≠ 0 := by
      by_contra h; push_neg at h; exact hk (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

def dPlaqLin (x : Site (ZMod n)) : (Plaq (ZMod n) → ℤ) →ₗ[ℤ] ℤ where
  toFun m := dPlaq m x
  map_add' m m' := by simp only [dPlaq, Pi.add_apply]; ring
  map_smul' k m := by simp only [dPlaq, Pi.smul_apply, smul_eq_mul, eq_intCast, Int.cast_id]; ring

def dPlaqR (x : Site (ZMod n)) : (Plaq (ZMod n) → ℝ) →ₗ[ℝ] ℝ where
  toFun y := TorusSymP4.dPA y x
  map_add' y y' := by simp only [TorusSymP4.dPA, Pi.add_apply]; ring
  map_smul' k y := by simp only [TorusSymP4.dPA, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def dBondR (p : Plaq (ZMod n)) : (Bond (ZMod n) → ℝ) →ₗ[ℝ] ℝ where
  toFun B := dBond B p
  map_add' B B' := by simp only [dBond, Pi.add_apply]; ring
  map_smul' k B := by simp only [dBond, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def ev {ι : Type*} [DecidableEq ι] {R : Type*} [Zero R] [One R] (i : ι) : ι → R := fun j => if i = j then 1 else 0

def psi (φ : Site (ZMod n) → ℝ) (p : Plaq (ZMod n)) : ℝ :=
  ∑ x, φ x * ((dPlaq (ev p : Plaq (ZMod n) → ℤ) x : ℤ) : ℝ)

theorem dPlaq_cast_ev (p : Plaq (ZMod n)) (x : Site (ZMod n)) :
    ((dPlaq (ev p : Plaq (ZMod n) → ℤ) x : ℤ) : ℝ) = TorusSymP4.dPA (ev p : Plaq (ZMod n) → ℝ) x := by
  simp only [dPlaq, TorusSymP4.dPA, ev]
  push_cast
  try simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]

theorem sum_phi_dPlaq (φ : Site (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    ∑ x, φ x * ((dPlaq m x : ℤ) : ℝ) = ∑ p, psi n φ p * (m p : ℝ) := by
  have h : ∀ x, ((dPlaq m x : ℤ) : ℝ) = ∑ p, (m p : ℝ) * ((dPlaq (ev p : Plaq (ZMod n) → ℤ) x : ℤ) : ℝ) := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ (dPlaqLin n x) m
    simp only [dPlaqLin, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at this
    rw [this]
    push_cast
    rfl
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [psi, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem dPA_dBond (B : Bond (ZMod n) → ℝ) (x : Site (ZMod n)) : TorusSymP4.dPA (dBond B) x = 0 := by
  have h10 : x + unitVec (ZMod n) 1 + unitVec (ZMod n) 0 = x + unitVec (ZMod n) 0 + unitVec (ZMod n) 1 :=
    add_right_comm _ _ _
  have h20 : x + unitVec (ZMod n) 2 + unitVec (ZMod n) 0 = x + unitVec (ZMod n) 0 + unitVec (ZMod n) 2 :=
    add_right_comm _ _ _
  have h21 : x + unitVec (ZMod n) 2 + unitVec (ZMod n) 1 = x + unitVec (ZMod n) 1 + unitVec (ZMod n) 2 :=
    add_right_comm _ _ _
  dsimp only [TorusSymP4.dPA, dBond, d01, d02, d12]
  rw [h10, h20, h21]
  ring

theorem sum_psi_dBond (φ : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) :
    ∑ p, psi n φ p * dBond B p = 0 := by
  have h : ∀ x, ∑ p, ((dPlaq (ev p : Plaq (ZMod n) → ℤ) x : ℤ) : ℝ) * dBond B p = 0 := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ (dPlaqR n x) (dBond B)
    simp only [dPlaqR, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at this
    rw [dPA_dBond] at this
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dPlaq_cast_ev, mul_comm]
    rfl
  simp only [psi, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have e : ∑ p, φ x * ((dPlaq (ev p : Plaq (ZMod n) → ℤ) x : ℤ) : ℝ) * dBond B p
      = φ x * ∑ p, ((dPlaq (ev p : Plaq (ZMod n) → ℤ) x : ℤ) : ℝ) * dBond B p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [e, h x, mul_zero]

def jvec (l : Plaq (ZMod n) → ℤ) (b : Bond (ZMod n)) : ℤ :=
  ∑ p, l p * dBondInt (ev b : Bond (ZMod n) → ℤ) p

theorem sum_l_dBond (l : Plaq (ZMod n) → ℤ) (B : Bond (ZMod n) → ℝ) :
    ∑ p, (l p : ℝ) * dBond B p = ∑ b, (jvec n l b : ℝ) * B b := by
  have h : ∀ p, dBond B p = ∑ b, B b * ((dBondInt (ev b : Bond (ZMod n) → ℤ) p : ℤ) : ℝ) := by
    intro p
    have := LinearMap.pi_apply_eq_sum_univ (dBondR n p) B
    simp only [dBondR, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [dBond, dBondInt, ev]
    push_cast
    try simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [jvec]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

def PosDefBox (γ : ℝ) (h : ℝ → ℝ) : Prop :=
  Continuous h ∧ (∀ t, 0 ≤ h t) ∧ (∀ t, h t ≤ 1) ∧ ∀ j : ℤ, ∃ r : ℝ, 0 ≤ r ∧
    ∫ t, ((h t : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ * j * t : ℝ) : ℂ))
      ∂((volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / γ)) (Real.pi / γ))) = (r : ℂ)

def CoreIneq (n : ℕ) [NeZero n] (c : Coeffs) : Prop :=
  ∀ (h : Bond (ZMod n) → ℝ → ℝ), (∀ b, PosDefBox c.γ (h b)) → ∀ a : Plaq (ZMod n) → ℝ,
    ∑' m : TorusLibF.CM n, ∫⁻ B, ENNReal.ofReal ((∏ b, h b (B b)) *
        ∏ p, Real.exp (-(curv c.γ B m.1 p - a p) ^ 2 / 2)) ∂(bondMeasure (ZMod n) c)
      ≤ ∑' m : TorusLibF.CM n, ∫⁻ B, ENNReal.ofReal ((∏ b, h b (B b)) *
        ∏ p, Real.exp (-(curv c.γ B m.1 p - 0) ^ 2 / 2)) ∂(bondMeasure (ZMod n) c)

section Reduction

variable (n : ℕ) [NeZero n] (c : Coeffs)

def hopB (ρt : Site (ZMod n) → ℝ) (b : Bond (ZMod n)) (t : ℝ) : ℝ :=
  hop c (ρt b.1) (ρt (b.1 + unitVec (ZMod n) b.2)) t

def Xs (a : Plaq (ZMod n) → ℝ) (ρt : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : ℝ :=
  (∏ b, hopB n c ρt b (B b)) * ∏ p, Real.exp (-(curv c.γ B m p - a p) ^ 2 / 2)

theorem Xs_nonneg (a : Plaq (ZMod n) → ℝ) (ρt : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ)
    (m : Plaq (ZMod n) → ℤ) : 0 ≤ Xs n c a ρt B m :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem continuous_Xs (a : Plaq (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    Continuous fun q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ) => Xs n c a q.1 q.2 m := by
  unfold Xs hopB hop curv dBond
  fun_prop

theorem weight_mul_exp (a : Plaq (ZMod n) → ℝ) (ρt : Site (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ)
    (m : Plaq (ZMod n) → ℤ) :
    weight (ZMod n) c ρt B m * Real.exp (∑ p, a p * curv c.γ B m p)
      = Real.exp (1 / 2 * ∑ p, a p ^ 2) * ((∏ x, siteFactor c (ρt x)) * Xs n c a ρt B m) := by
  unfold weight Xs hopB
  have e : (∏ p, Real.exp (-(curv c.γ B m p) ^ 2 / 2)) * Real.exp (∑ p, a p * curv c.γ B m p)
      = Real.exp (1 / 2 * ∑ p, a p ^ 2) * ∏ p, Real.exp (-(curv c.γ B m p - a p) ^ 2 / 2) := by
    rw [Real.exp_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (∏ x, siteFactor c (ρt x)) * (∏ b, hop c (ρt b.1) (ρt (b.1 + unitVec (ZMod n) b.2)) (B b))
        * (∏ p, Real.exp (-(curv c.γ B m p) ^ 2 / 2)) * Real.exp (∑ p, a p * curv c.γ B m p)
      = (∏ x, siteFactor c (ρt x)) * (∏ b, hop c (ρt b.1) (ρt (b.1 + unitVec (ZMod n) b.2)) (B b))
        * ((∏ p, Real.exp (-(curv c.γ B m p) ^ 2 / 2)) * Real.exp (∑ p, a p * curv c.γ B m p)) := by ring
    _ = _ := by rw [e]; ring

def Mfun (a : Plaq (ZMod n) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ρt, ENNReal.ofReal (∏ x, siteFactor c (ρt x)) *
    ∑' m : TorusLibF.CM n, ∫⁻ B, ENNReal.ofReal (Xs n c a ρt B m.1) ∂(bondMeasure (ZMod n) c)
    ∂(siteMeasure (ZMod n) c)

theorem lintegral_exp_eq (a : Plaq (ZMod n) → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ p, a p * ω.1 p)) ∂(TorusLibF.muT n c)
      = ENNReal.ofReal (Real.exp (1 / 2 * ∑ p, a p ^ 2)) * Mfun n c a := by
  have hg : Measurable fun ω : Cfg (ZMod n) => ENNReal.ofReal (Real.exp (∑ p, a p * ω.1 p)) :=
    (Real.measurable_exp.comp (MomentsP8.measurable_lin n a)).ennreal_ofReal
  rw [TorusLibF.lintegral_muT n c _ hg]
  have hpt : ∀ (m : TorusLibF.CM n) (q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ)),
      TorusLibF.wd n c m.1 q * ENNReal.ofReal (Real.exp (∑ p, a p * (TorusLibF.Φ n c m.1 q).1 p))
        = ENNReal.ofReal (Real.exp (1 / 2 * ∑ p, a p ^ 2))
          * (ENNReal.ofReal (∏ x, siteFactor c (q.1 x)) * ENNReal.ofReal (Xs n c a q.1 q.2 m.1)) := by
    intro m q
    unfold TorusLibF.wd
    rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ENNReal.ofReal_mul' (Xs_nonneg n c a _ _ _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    exact weight_mul_exp n c a q.1 q.2 m.1
  simp_rw [hpt]
  have hmeasX : ∀ m : TorusLibF.CM n, Measurable fun q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ) =>
      ENNReal.ofReal (Xs n c a q.1 q.2 m.1) := fun m => (continuous_Xs n c a m.1).measurable.ennreal_ofReal
  have hmeasS : Measurable fun ρt : Site (ZMod n) → ℝ => ENNReal.ofReal (∏ x, siteFactor c (ρt x)) :=
    (HiggsBridge.C2aux.continuous_siteF c).measurable.ennreal_ofReal
  have hstep : ∀ m : TorusLibF.CM n,
      ∫⁻ q, ENNReal.ofReal (Real.exp (1 / 2 * ∑ p, a p ^ 2))
          * (ENNReal.ofReal (∏ x, siteFactor c (q.1 x)) * ENNReal.ofReal (Xs n c a q.1 q.2 m.1))
          ∂(TorusLibF.nu n c)
        = ENNReal.ofReal (Real.exp (1 / 2 * ∑ p, a p ^ 2)) *
          ∫⁻ ρt, ENNReal.ofReal (∏ x, siteFactor c (ρt x)) *
            ∫⁻ B, ENNReal.ofReal (Xs n c a ρt B m.1) ∂(bondMeasure (ZMod n) c) ∂(siteMeasure (ZMod n) c) := by
    intro m
    have hm1 : Measurable fun q : (Site (ZMod n) → ℝ) × (Bond (ZMod n) → ℝ) =>
        ENNReal.ofReal (∏ x, siteFactor c (q.1 x)) * ENNReal.ofReal (Xs n c a q.1 q.2 m.1) :=
      (hmeasS.comp measurable_fst).mul (hmeasX m)
    rw [lintegral_const_mul _ hm1]
    congr 1
    unfold TorusLibF.nu
    rw [lintegral_prod _ hm1.aemeasurable]
    refine lintegral_congr fun ρt => ?_
    have hB : Measurable fun B : Bond (ZMod n) → ℝ => ENNReal.ofReal (Xs n c a ρt B m.1) :=
      ((continuous_Xs n c a m.1).comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    dsimp only
    exact lintegral_const_mul _ hB
  simp_rw [hstep]
  rw [ENNReal.tsum_mul_left]
  congr 1
  unfold Mfun
  have hm2 : ∀ m : TorusLibF.CM n, AEMeasurable (fun ρt : Site (ZMod n) → ℝ =>
      ENNReal.ofReal (∏ x, siteFactor c (ρt x)) *
        ∫⁻ B, ENNReal.ofReal (Xs n c a ρt B m.1) ∂(bondMeasure (ZMod n) c)) (siteMeasure (ZMod n) c) :=
    fun m => (hmeasS.mul ((hmeasX m).lintegral_prod_right' (ν := bondMeasure (ZMod n) c))).aemeasurable
  rw [← lintegral_tsum hm2]
  refine lintegral_congr fun ρt => ?_
  exact ENNReal.tsum_mul_left

theorem gaussianDomination_of_core
    (hpd : ∀ (c : Coeffs) (r r' : ℝ), -c.ρ0 ≤ r → -c.ρ0 ≤ r' → PosDefBox c.γ (hop c r r'))
    (hcore : ∀ (n : ℕ) [NeZero n] (c : Coeffs), CoreIneq n c) : GaussianDomination := by
  intro c n _ _ a
  have hI := MomentsP8.integrable_exp_lin n c a
  rw [TorusLibF.torusExp_eq n c _ hI, smul_eq_mul]
  set Z := (TorusLibF.muT n c).real Set.univ with hZdef
  have hZ : 0 < Z := TorusLibF.muT_real_pos n c

  have hM : Mfun n c a ≤ Mfun n c 0 := by
    unfold Mfun
    refine lintegral_mono_ae ((TorusLibF.ae_site_ge n c).mono fun ρt hρ => ?_)
    refine mul_le_mul_right ?_ _
    have := hcore n c (fun b => hopB n c ρt b) (fun b => hpd c _ _ (hρ _) (hρ _)) a
    simpa [Xs] using this
  have hM0 : Mfun n c 0 = TorusLibF.muT n c Set.univ := by
    have h := lintegral_exp_eq n c 0
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.exp_zero, ENNReal.ofReal_one,
      one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, lintegral_const] at h
    exact h.symm
  have hL : ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ p, a p * ω.1 p)) ∂(TorusLibF.muT n c)
      ≤ ENNReal.ofReal (Real.exp (1 / 2 * ∑ p, a p ^ 2)) * TorusLibF.muT n c Set.univ := by
    rw [lintegral_exp_eq, ← hM0]
    gcongr
  have hint : ∫ ω, Real.exp (∑ p, a p * ω.1 p) ∂(TorusLibF.muT n c)
      ≤ Real.exp (1 / 2 * ∑ p, a p ^ 2) * Z := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)
      hI.aestronglyMeasurable]
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hL
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  calc Z⁻¹ * ∫ ω, Real.exp (∑ p, a p * ω.1 p) ∂(TorusLibF.muT n c)
      ≤ Z⁻¹ * (Real.exp (1 / 2 * ∑ p, a p ^ 2) * Z) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hZ.le)
    _ = Real.exp (1 / 2 * ∑ p, a p ^ 2) := by field_simp

end Reduction

section Core

variable (n : ℕ) [NeZero n] (c : Coeffs) (h : Bond (ZMod n) → ℝ → ℝ)

def Hf (B : Bond (ZMod n) → ℝ) : ℝ := ∏ b, h b (B b)

def Gm (a : Plaq (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : ℝ :=
  ∏ p, Real.exp (-(curv c.γ B m p - a p) ^ 2 / 2)

def Ia (a : Plaq (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : ℝ :=
  ∫ B, Hf n h B * Gm n c a B m ∂(bondMeasure (ZMod n) c)

variable {h}

theorem Hf_nonneg (hh : ∀ b, PosDefBox c.γ (h b)) (B : Bond (ZMod n) → ℝ) : 0 ≤ Hf n h B :=
  Finset.prod_nonneg fun b _ => (hh b).2.1 _

theorem Hf_le_one (hh : ∀ b, PosDefBox c.γ (h b)) (B : Bond (ZMod n) → ℝ) : Hf n h B ≤ 1 :=
  Finset.prod_le_one₀ (fun b _ => (hh b).2.1 _) fun b _ => (hh b).2.2.1 _

theorem continuous_Hf (hh : ∀ b, PosDefBox c.γ (h b)) : Continuous (Hf n h) :=
  continuous_finset_prod _ fun b _ => (hh b).1.comp (continuous_apply b)

theorem Gm_pos (a : Plaq (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : 0 < Gm n c a B m :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem Gm_le_one (a : Plaq (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    Gm n c a B m ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun p _ => Real.exp_le_one_iff.mpr (by
    have := sq_nonneg (curv c.γ B m p - a p); linarith)

theorem continuous_Gm (a : Plaq (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : Continuous fun B => Gm n c a B m := by
  unfold Gm curv dBond; fun_prop

theorem integrable_HG (hh : ∀ b, PosDefBox c.γ (h b)) (a : Plaq (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    Integrable (fun B => Hf n h B * Gm n c a B m) (bondMeasure (ZMod n) c) :=
  Integrable.of_bound ((continuous_Hf n c hh).mul (continuous_Gm n c a m)).aestronglyMeasurable 1
    (ae_of_all _ fun B => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Hf_nonneg n c hh B) (Gm_pos n c a B m).le)]
      exact mul_le_one₀ (Hf_le_one n c hh B) (Gm_pos n c a B m).le (Gm_le_one n c a B m))

theorem Ia_nonneg (hh : ∀ b, PosDefBox c.γ (h b)) (a : Plaq (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    0 ≤ Ia n c h a m :=
  integral_nonneg fun B => mul_nonneg (Hf_nonneg n c hh B) (Gm_pos n c a B m).le

theorem tsum_Gm_le (a : Plaq (ZMod n) → ℝ) (B : Bond (ZMod n) → ℝ)
    (hB : ∀ b, B b ∈ Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ)) :
    ∑' m : Plaq (ZMod n) → ℤ, ENNReal.ofReal (Gm n c a B m)
      ≤ ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| ^ 0 * Real.exp (-Real.pi * ((2 * Real.pi / c.γ) ^ 2 / (2 * Real.pi)
          * (k : ℝ) ^ 2 - 2 * ((4 * Real.pi / c.γ + ∑ p, |a p|) * (2 * Real.pi / c.γ) / (2 * Real.pi))
          * |(k : ℝ)|))) ^ Fintype.card (Plaq (ZMod n)) := by
  have hγ := c.γ_pos
  have hv : 0 < 2 * Real.pi / c.γ := by have := Real.pi_pos; positivity
  calc ∑' m : Plaq (ZMod n) → ℤ, ENNReal.ofReal (Gm n c a B m)
      = ∑' m : Plaq (ZMod n) → ℤ, ∏ p, ENNReal.ofReal
          (Real.exp (-((dBond B p - a p) + 2 * Real.pi / c.γ * (m p : ℝ)) ^ 2 / 2)) := by
        congr 1; funext m
        unfold Gm curv
        rw [ENNReal.ofReal_prod_of_nonneg (fun p _ => (Real.exp_pos _).le)]
        exact Finset.prod_congr rfl fun p _ => by ring_nf
    _ ≤ ∏ p, ∑' k : ℤ, ENNReal.ofReal
          (Real.exp (-((dBond B p - a p) + 2 * Real.pi / c.γ * (k : ℝ)) ^ 2 / 2)) :=
        HiggsBridge.C2aux.tsum_pi_prod_le (fun p k => ENNReal.ofReal
          (Real.exp (-((dBond B p - a p) + 2 * Real.pi / c.γ * (k : ℝ)) ^ 2 / 2)))
    _ ≤ ∏ p : Plaq (ZMod n), ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| ^ 0 * Real.exp (-Real.pi *
          ((2 * Real.pi / c.γ) ^ 2 / (2 * Real.pi) * (k : ℝ) ^ 2 - 2 * ((4 * Real.pi / c.γ + ∑ p, |a p|)
          * (2 * Real.pi / c.γ) / (2 * Real.pi)) * |(k : ℝ)|))) := by
        apply Finset.prod_le_prod' fun p _ => ?_
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (HiggsBridge.C2aux.summable_exp_shift_bound _ _ hv)]
        refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
          (HiggsBridge.C2aux.exp_shift_le _ _ _ hv ?_ k)
        have h1 := HiggsBridge.C2aux.abs_dBond_le c B hB p
        have h2 : |a p| ≤ ∑ q, |a q| :=
          Finset.single_le_sum (f := fun q => |a q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
        calc |dBond B p - a p| ≤ |dBond B p| + |a p| := abs_sub _ _
          _ ≤ _ := by linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

theorem summable_Ia (hh : ∀ b, PosDefBox c.γ (h b)) (a : Plaq (ZMod n) → ℝ) :
    Summable fun m : Plaq (ZMod n) → ℤ => Ia n c h a m := by
  have hfin : ∑' m : Plaq (ZMod n) → ℤ, ENNReal.ofReal (Ia n c h a m) ≠ ⊤ := by
    have e : ∀ m, ENNReal.ofReal (Ia n c h a m)
        = ∫⁻ B, ENNReal.ofReal (Hf n h B * Gm n c a B m) ∂(bondMeasure (ZMod n) c) := fun m =>
      ofReal_integral_eq_lintegral_ofReal (integrable_HG n c hh a m)
        (ae_of_all _ fun B => mul_nonneg (Hf_nonneg n c hh B) (Gm_pos n c a B m).le)
    simp_rw [e]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun m => lintegral_mono fun B =>
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Gm_pos n c a B m).le (Hf_le_one n c hh B)))
    rw [← lintegral_tsum fun m => (continuous_Gm n c a m).measurable.ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae ((HiggsBridge.C2aux.ae_box c).mono
      fun B hB => tsum_Gm_le n c a B hB))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  have := ENNReal.summable_toReal hfin
  refine this.congr fun m => ?_
  exact ENNReal.toReal_ofReal (Ia_nonneg n c hh a m)

end Core

section Core2

variable (n : ℕ) [NeZero n] (c : Coeffs) (h : Bond (ZMod n) → ℝ → ℝ)

def chr (φ : Site (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : ℂ :=
  Complex.exp (((2 * Real.pi * ∑ x, φ x * ((dPlaq m x : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)

theorem norm_chr (φ : Site (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) : ‖chr n φ m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_chr (m : Plaq (ZMod n) → ℤ) : Continuous fun φ => chr n φ m := by
  unfold chr; fun_prop

theorem integral_chr (m : Plaq (ZMod n) → ℤ) :
    ∫ φ, chr n φ m ∂(phiMeasure n) = Set.indicator {m | IsClosedForm m} (fun _ => (1 : ℂ)) m := by
  have e : ∀ φ : Site (ZMod n) → ℝ, chr n φ m
      = Complex.exp (2 * Real.pi * Complex.I * ∑ x, (φ x : ℂ) * ((fun x => dPlaq m x) x : ℤ)) := fun φ => by
    unfold chr; congr 1; push_cast; ring
  simp_rw [e]
  rw [integral_char n (fun x => dPlaq m x)]
  by_cases hm : IsClosedForm m
  · have : (fun x => dPlaq m x) = 0 := funext hm
    rw [if_pos this, Set.indicator_of_mem (show m ∈ {m | IsClosedForm m} from hm)]
  · have : (fun x => dPlaq m x) ≠ 0 := fun h0 => hm (fun x => congrFun h0 x)
    simp [this, hm]

def Fa (a : Plaq (ZMod n) → ℝ) (φ : Site (ZMod n) → ℝ) : ℂ :=
  ∑' m : Plaq (ZMod n) → ℤ, chr n φ m * (Ia n c h a m : ℂ)

variable {h}

theorem integrable_Fa (hh : ∀ b, PosDefBox c.γ (h b)) (a : Plaq (ZMod n) → ℝ) :
    Integrable (Fa n c h a) (phiMeasure n) := by
  have hb : ∀ m φ, ‖chr n φ m * (Ia n c h a m : ℂ)‖ ≤ Ia n c h a m := fun m φ => by
    rw [norm_mul, norm_chr, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Ia_nonneg n c hh a m)]
  have hc : Continuous (Fa n c h a) :=
    continuous_tsum (fun m => (continuous_chr n m).mul continuous_const) (summable_Ia n c hh a) hb
  refine Integrable.of_bound hc.aestronglyMeasurable (∑' m, Ia n c h a m) (ae_of_all _ fun φ => ?_)
  exact (norm_tsum_le_tsum_norm ((summable_Ia n c hh a).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => hb m φ))).trans (Summable.tsum_le_tsum (fun m => hb m φ)
      ((summable_Ia n c hh a).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hb m φ)) (summable_Ia n c hh a))

theorem tsum_closed_eq (hh : ∀ b, PosDefBox c.γ (h b)) (a : Plaq (ZMod n) → ℝ) :
    ((∑' m : TorusLibF.CM n, Ia n c h a m.1 : ℝ) : ℂ) = ∫ φ, Fa n c h a φ ∂(phiMeasure n) := by
  have hb : ∀ m φ, ‖chr n φ m * (Ia n c h a m : ℂ)‖ = Ia n c h a m := fun m φ => by
    rw [norm_mul, norm_chr, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Ia_nonneg n c hh a m)]
  have hint : ∀ m, Integrable (fun φ => chr n φ m * (Ia n c h a m : ℂ)) (phiMeasure n) := fun m =>
    Integrable.of_bound ((continuous_chr n m).mul continuous_const).aestronglyMeasurable (Ia n c h a m)
      (ae_of_all _ fun φ => (hb m φ).le)
  have hsum : Summable fun m => ∫ φ, ‖chr n φ m * (Ia n c h a m : ℂ)‖ ∂(phiMeasure n) := by
    simp_rw [hb]
    simpa using summable_Ia n c hh a
  unfold Fa
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  have e : ∀ m, ∫ φ, chr n φ m * (Ia n c h a m : ℂ) ∂(phiMeasure n)
      = Set.indicator {m | IsClosedForm m} (fun m => (Ia n c h a m : ℂ)) m := by
    intro m
    rw [integral_mul_const, integral_chr]
    by_cases hm : IsClosedForm m
    · simp [Set.indicator_of_mem, hm]
    · simp [Set.indicator_of_notMem, hm]
  simp_rw [e]
  rw [← tsum_subtype, Complex.ofReal_tsum]
  rfl

end Core2

section Core3

variable (n : ℕ) [NeZero n] (c : Coeffs) (h : Bond (ZMod n) → ℝ → ℝ)

def fP (a : Plaq (ZMod n) → ℝ) (φ : Site (ZMod n) → ℝ) (p : Plaq (ZMod n)) (B : Bond (ZMod n) → ℝ) (k : ℤ) : ℂ :=
  Complex.exp (((-((dBond B p - a p) + 2 * Real.pi / c.γ * k) ^ 2 / 2 : ℝ) : ℂ)
    + 2 * Real.pi * Complex.I * (psi n φ p) * k)

def qP (a : Plaq (ZMod n) → ℝ) (φ : Site (ZMod n) → ℝ) (p : Plaq (ZMod n)) (B : Bond (ZMod n) → ℝ) (l : ℤ) : ℂ :=
  Complex.exp (((-c.γ ^ 2 * (l - psi n φ p) ^ 2 / 2 : ℝ) : ℂ)
    + Complex.I * c.γ * (l - psi n φ p) * (dBond B p - a p))

def Ec (a : Plaq (ZMod n) → ℝ) (φ : Site (ZMod n) → ℝ) (l : Plaq (ZMod n) → ℤ) : ℂ :=
  Complex.exp (((-c.γ ^ 2 / 2 * ∑ p, ((l p : ℝ) - psi n φ p) ^ 2 : ℝ) : ℂ)
    + Complex.I * ((-c.γ * ∑ p, ((l p : ℝ) - psi n φ p) * a p : ℝ) : ℂ))

def Rhat (l : Plaq (ZMod n) → ℤ) : ℂ :=
  ∫ B, (Hf n h B : ℂ) * Complex.exp (Complex.I * ((c.γ * ∑ b, (jvec n l b : ℝ) * B b : ℝ) : ℂ))
    ∂(bondMeasure (ZMod n) c)

def Kc : ℝ := Real.sqrt (2 * Real.pi) * c.γ / (2 * Real.pi)

theorem norm_cexp_re_im (r s : ℝ) : ‖Complex.exp ((r : ℂ) + Complex.I * (s : ℂ))‖ = Real.exp r := by
  rw [Complex.norm_exp]; simp

theorem norm_fP (a φ p B k) : ‖fP n c a φ p B k‖ = Real.exp (-((dBond B p - a p) + 2 * Real.pi / c.γ * k) ^ 2 / 2) := by
  unfold fP
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (psi n φ p) * k = Complex.I * ((2 * Real.pi * psi n φ p * k : ℝ) : ℂ) by
    push_cast; ring]
  exact norm_cexp_re_im _ _

theorem norm_qP (a φ p B l) : ‖qP n c a φ p B l‖ = Real.exp (-c.γ ^ 2 * (l - psi n φ p) ^ 2 / 2) := by
  unfold qP
  rw [show Complex.I * c.γ * (l - psi n φ p) * (dBond B p - a p)
      = Complex.I * ((c.γ * (l - psi n φ p) * (dBond B p - a p) : ℝ) : ℂ) by push_cast; ring]
  exact norm_cexp_re_im _ _

theorem summable_qP_norm (a φ p B) : Summable fun l : ℤ => ‖qP n c a φ p B l‖ := by
  simp_rw [norm_qP]
  refine (summable_gauss_shift c.γ (-(c.γ * psi n φ p)) c.γ_pos).congr fun l => ?_
  congr 1; ring

theorem summable_fP_norm (a φ p B) : Summable fun k : ℤ => ‖fP n c a φ p B k‖ := by
  simp_rw [norm_fP]
  have : 0 < 2 * Real.pi / c.γ := by have := Real.pi_pos; have := c.γ_pos; positivity
  exact summable_gauss_shift _ _ this

variable {h}

theorem term_eq (a : Plaq (ZMod n) → ℝ) (φ : Site (ZMod n) → ℝ) (m : Plaq (ZMod n) → ℤ) :
    chr n φ m * (Ia n c h a m : ℂ)
      = ∫ B, (Hf n h B : ℂ) * ∏ p, fP n c a φ p B (m p) ∂(bondMeasure (ZMod n) c) := by
  unfold Ia
  rw [← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun B => ?_)
  simp only
  have hG : Gm n c a B m = Real.exp (∑ p, -((dBond B p - a p) + 2 * Real.pi / c.γ * (m p : ℝ)) ^ 2 / 2) := by
    unfold Gm curv; rw [Real.exp_sum]; exact Finset.prod_congr rfl fun p _ => by ring_nf
  have hc : chr n φ m = Complex.exp (((2 * Real.pi * ∑ p, psi n φ p * (m p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold chr; rw [sum_phi_dPlaq]
  rw [hc, hG]
  unfold fP
  rw [← Complex.exp_sum, Complex.ofReal_mul (Hf n h B), Complex.ofReal_exp]
  rw [show ∀ x y z : ℂ, Complex.exp x * ((y : ℂ) * Complex.exp z) = y * (Complex.exp z * Complex.exp x)
    from fun x y z => by ring, ← Complex.exp_add]
  congr 2
  push_cast
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

end Core3

section Core4

variable (n : ℕ) [NeZero n] (c : Coeffs) {h : Bond (ZMod n) → ℝ → ℝ}

theorem norm_HfP (hh : ∀ b, PosDefBox c.γ (h b)) (a φ B) (m : Plaq (ZMod n) → ℤ) :
    ‖(Hf n h B : ℂ) * ∏ p, fP n c a φ p B (m p)‖ = Hf n h B * Gm n c a B m := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Hf_nonneg n c hh B), norm_prod]
  simp_rw [norm_fP]
  unfold Gm curv
  congr 1
  exact Finset.prod_congr rfl fun p _ => by ring_nf

theorem norm_HqP_le (hh : ∀ b, PosDefBox c.γ (h b)) (a φ B) (l : Plaq (ZMod n) → ℤ) :
    ‖(Hf n h B : ℂ) * ∏ p, qP n c a φ p B (l p)‖ ≤ ∏ p, Real.exp (-c.γ ^ 2 * (l p - psi n φ p) ^ 2 / 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Hf_nonneg n c hh B), norm_prod]
  simp_rw [norm_qP]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (Hf_le_one n c hh B)

theorem summable_gaussP (φ : Site (ZMod n) → ℝ) :
    Summable fun l : Plaq (ZMod n) → ℤ => ∏ p, Real.exp (-c.γ ^ 2 * (l p - psi n φ p) ^ 2 / 2) := by
  have := summable_pi_prod_norm (fun p (l : ℤ) => ((Real.exp (-c.γ ^ 2 * (l - psi n φ p) ^ 2 / 2) : ℝ) : ℂ))
    (fun p => by
      simp_rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (summable_gauss_shift c.γ (-(c.γ * psi n φ p)) c.γ_pos).congr fun l => ?_
      congr 1; ring)
  refine this.congr fun l => ?_
  rw [norm_prod]
  exact Finset.prod_congr rfl fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem Fa_eq (hh : ∀ b, PosDefBox c.γ (h b)) (a : Plaq (ZMod n) → ℝ) (φ : Site (ZMod n) → ℝ) :
    Fa n c h a φ = ((Kc c ^ Fintype.card (Plaq (ZMod n)) : ℝ) : ℂ) * ∑' l, Ec n c a φ l * Rhat n c h l := by
  have hcHf := continuous_Hf n c hh
  have hint : ∀ m : Plaq (ZMod n) → ℤ, Integrable (fun B => (Hf n h B : ℂ) * ∏ p, fP n c a φ p B (m p))
      (bondMeasure (ZMod n) c) := fun m =>
    Integrable.of_bound ((Complex.continuous_ofReal.comp hcHf).mul (continuous_finset_prod _ fun p _ => by
      unfold fP dBond; fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun B => by
        rw [norm_HfP n c hh]
        exact mul_le_one₀ (Hf_le_one n c hh B) (Gm_pos n c a B m).le (Gm_le_one n c a B m))
  have hsum : Summable fun m : Plaq (ZMod n) → ℤ =>
      ∫ B, ‖(Hf n h B : ℂ) * ∏ p, fP n c a φ p B (m p)‖ ∂(bondMeasure (ZMod n) c) := by
    simp_rw [norm_HfP n c hh]
    exact summable_Ia n c hh a
  have step1 : Fa n c h a φ = ∫ B, ∑' m : Plaq (ZMod n) → ℤ, (Hf n h B : ℂ) * ∏ p, fP n c a φ p B (m p)
      ∂(bondMeasure (ZMod n) c) := by
    unfold Fa
    simp_rw [term_eq]
    exact integral_tsum_of_summable_integral_norm hint hsum
  have step2 : ∀ B, ∑' m : Plaq (ZMod n) → ℤ, (Hf n h B : ℂ) * ∏ p, fP n c a φ p B (m p)
      = ((Kc c ^ Fintype.card (Plaq (ZMod n)) : ℝ) : ℂ) *
        ∑' l : Plaq (ZMod n) → ℤ, (Hf n h B : ℂ) * ∏ p, qP n c a φ p B (l p) := by
    intro B
    rw [tsum_mul_left, tsum_pi_prod _ (fun p => summable_fP_norm n c a φ p B)]
    have hpois : ∀ p, ∑' k, fP n c a φ p B k = (Kc c : ℂ) * ∑' l, qP n c a φ p B l := fun p => by
      unfold fP qP Kc
      rw [poisson_char c.γ c.γ_pos (dBond B p - a p) (psi n φ p)]
      congr 1
      refine tsum_congr fun l => ?_
      push_cast; ring_nf
    simp_rw [hpois]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← tsum_pi_prod _ (fun p => summable_qP_norm n c a φ p B), tsum_mul_left]
    push_cast; ring
  have step3 : ∀ l : Plaq (ZMod n) → ℤ, ∫ B, (Hf n h B : ℂ) * ∏ p, qP n c a φ p B (l p) ∂(bondMeasure (ZMod n) c)
      = Ec n c a φ l * Rhat n c h l := by
    intro l
    unfold Rhat
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun B => ?_)
    simp only
    unfold qP Ec
    rw [← Complex.exp_sum, show ∀ x y z : ℂ, x * (y * z) = y * (x * z) from fun x y z => by ring,
      ← Complex.exp_add]
    congr 2
    have hS : ∑ p, ((l p : ℝ) - psi n φ p) * (dBond B p - a p)
        = (∑ b, (jvec n l b : ℝ) * B b) - ∑ p, ((l p : ℝ) - psi n φ p) * a p := by
      have e : ∀ p, ((l p : ℝ) - psi n φ p) * (dBond B p - a p)
          = (l p : ℝ) * dBond B p - psi n φ p * dBond B p - ((l p : ℝ) - psi n φ p) * a p := fun p => by ring
      simp_rw [e, Finset.sum_sub_distrib, sum_psi_dBond, ← sum_l_dBond]
      ring
    have hL : ∑ p, ((((-c.γ ^ 2 * ((l p : ℝ) - psi n φ p) ^ 2 / 2) : ℝ) : ℂ)
        + Complex.I * c.γ * ((l p : ℂ) - psi n φ p) * (dBond B p - a p))
        = ((-c.γ ^ 2 / 2 * ∑ p, ((l p : ℝ) - psi n φ p) ^ 2 : ℝ) : ℂ)
          + Complex.I * c.γ * ((∑ p, ((l p : ℝ) - psi n φ p) * (dBond B p - a p) : ℝ) : ℂ) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; push_cast; exact Finset.sum_congr rfl fun p _ => by ring
      · push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [hL, hS]
    push_cast
    ring

  rw [step1]
  simp_rw [step2]
  rw [integral_const_mul]
  congr 1
  have hint2 : ∀ l : Plaq (ZMod n) → ℤ, Integrable (fun B => (Hf n h B : ℂ) * ∏ p, qP n c a φ p B (l p))
      (bondMeasure (ZMod n) c) := fun l =>
    Integrable.of_bound ((Complex.continuous_ofReal.comp hcHf).mul (continuous_finset_prod _ fun p _ => by
      unfold qP dBond; fun_prop)).aestronglyMeasurable _ (ae_of_all _ fun B => norm_HqP_le n c hh a φ B l)
  have hsum2 : Summable fun l : Plaq (ZMod n) → ℤ =>
      ∫ B, ‖(Hf n h B : ℂ) * ∏ p, qP n c a φ p B (l p)‖ ∂(bondMeasure (ZMod n) c) := by
    refine ((summable_gaussP n c φ).mul_left ((bondMeasure (ZMod n) c).real Set.univ)).of_nonneg_of_le
      (fun l => integral_nonneg fun _ => norm_nonneg _) fun l => ?_
    have := norm_integral_le_of_norm_le_const (μ := bondMeasure (ZMod n) c)
      (f := fun B => ‖(Hf n h B : ℂ) * ∏ p, qP n c a φ p B (l p)‖)
      (ae_of_all _ fun B => by rw [norm_norm]; exact norm_HqP_le n c hh a φ B l)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
    linarith
  rw [← integral_tsum_of_summable_integral_norm hint2 hsum2]
  exact tsum_congr step3

end Core4

section Core5

variable (n : ℕ) [NeZero n] (c : Coeffs) {h : Bond (ZMod n) → ℝ → ℝ}

theorem Rhat_eq (hh : ∀ b, PosDefBox c.γ (h b)) (l : Plaq (ZMod n) → ℤ) :
    ∃ r : ℝ, 0 ≤ r ∧ Rhat n c h l = (r : ℂ) := by
  have hb : ∀ b, ∃ r : ℝ, 0 ≤ r ∧ ∫ t, ((h b t : ℝ) : ℂ) * Complex.exp (Complex.I * ((c.γ * (jvec n l b : ℤ) * t : ℝ) : ℂ))
      ∂((volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / c.γ)) (Real.pi / c.γ))) = (r : ℂ) :=
    fun b => (hh b).2.2.2 (jvec n l b)
  choose r hr hR using hb
  refine ⟨∏ b, r b, Finset.prod_nonneg fun b _ => hr b, ?_⟩
  have e : ∀ B : Bond (ZMod n) → ℝ, (Hf n h B : ℂ) * Complex.exp (Complex.I * ((c.γ * ∑ b, (jvec n l b : ℝ) * B b : ℝ) : ℂ))
      = ∏ b, (((h b (B b) : ℝ) : ℂ) * Complex.exp (Complex.I * ((c.γ * (jvec n l b : ℤ) * B b : ℝ) : ℂ))) := by
    intro B
    unfold Hf
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_prod]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  unfold Rhat
  simp_rw [e]
  unfold bondMeasure
  rw [integral_fintype_prod_eq_prod (f := fun b (t : ℝ) => ((h b t : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((c.γ * (jvec n l b : ℤ) * t : ℝ) : ℂ)))]
  simp_rw [hR]
  push_cast
  rfl

theorem norm_Rhat_le (hh : ∀ b, PosDefBox c.γ (h b)) (l : Plaq (ZMod n) → ℤ) :
    ‖Rhat n c h l‖ ≤ (bondMeasure (ZMod n) c).real Set.univ := by
  unfold Rhat
  have := norm_integral_le_of_norm_le_const (μ := bondMeasure (ZMod n) c) (C := 1)
    (f := fun B => (Hf n h B : ℂ) * Complex.exp (Complex.I * ((c.γ * ∑ b, (jvec n l b : ℝ) * B b : ℝ) : ℂ)))
    (ae_of_all _ fun B => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Hf_nonneg n c hh B), mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact Hf_le_one n c hh B)
  linarith

theorem norm_Ec (a φ l) : ‖Ec n c a φ l‖ = ∏ p, Real.exp (-c.γ ^ 2 * (l p - psi n φ p) ^ 2 / 2) := by
  unfold Ec
  rw [norm_cexp_re_im, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

theorem summable_EcR (hh : ∀ b, PosDefBox c.γ (h b)) (a φ) :
    Summable fun l => ‖Ec n c a φ l * Rhat n c h l‖ := by
  refine ((summable_gaussP n c φ).mul_right ((bondMeasure (ZMod n) c).real Set.univ)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun l => ?_
  rw [norm_mul, norm_Ec]
  exact mul_le_mul_of_nonneg_left (norm_Rhat_le n c hh l) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem re_Fa_le (hh : ∀ b, PosDefBox c.γ (h b)) (a : Plaq (ZMod n) → ℝ) (φ : Site (ZMod n) → ℝ) :
    (Fa n c h a φ).re ≤ (Fa n c h 0 φ).re := by
  rw [Fa_eq n c hh, Fa_eq n c hh, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hK : 0 ≤ Kc c := by unfold Kc; have := c.γ_pos; have := Real.pi_pos; positivity
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK _)
  have hsre : ∀ a', Summable fun l => (Ec n c a' φ l * Rhat n c h l).re := fun a' =>
    Summable.of_norm_bounded (summable_EcR n c hh a' φ) fun l => by
      rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  rw [Complex.re_tsum ((summable_EcR n c hh a φ).of_norm), Complex.re_tsum ((summable_EcR n c hh 0 φ).of_norm)]
  refine Summable.tsum_le_tsum (fun l => ?_) (hsre a) (hsre 0)
  obtain ⟨r, hr, hR⟩ := Rhat_eq n c hh l
  rw [hR, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  refine mul_le_mul_of_nonneg_right ?_ hr
  unfold Ec
  rw [Complex.exp_re, Complex.exp_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    Complex.add_im, Complex.mul_im, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, zero_mul, sub_zero,
    zero_add, one_mul, add_zero, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

theorem coreIneq_proved : CoreIneq n c := by
  intro h hh a
  have key : ∑' m : TorusLibF.CM n, Ia n c h a m.1 ≤ ∑' m : TorusLibF.CM n, Ia n c h 0 m.1 := by
    have e1 : ∑' m : TorusLibF.CM n, Ia n c h a m.1 = (∫ φ, Fa n c h a φ ∂(phiMeasure n)).re := by
      rw [← tsum_closed_eq n c hh a, Complex.ofReal_re]
    have e0 : ∑' m : TorusLibF.CM n, Ia n c h 0 m.1 = (∫ φ, Fa n c h 0 φ ∂(phiMeasure n)).re := by
      rw [← tsum_closed_eq n c hh 0, Complex.ofReal_re]
    have r1 : ∀ a' : Plaq (ZMod n) → ℝ, (∫ φ, Fa n c h a' φ ∂(phiMeasure n)).re
        = ∫ φ, (Fa n c h a' φ).re ∂(phiMeasure n) := fun a' =>
      (integral_re (𝕜 := ℂ) (integrable_Fa n c hh a')).symm
    rw [e1, e0, r1, r1]
    exact integral_mono (integrable_Fa n c hh a).re (integrable_Fa n c hh 0).re (re_Fa_le n c hh a)
  have conv : ∀ a' : Plaq (ZMod n) → ℝ, ∑' m : TorusLibF.CM n, ∫⁻ B, ENNReal.ofReal (Hf n h B * Gm n c a' B m.1)
      ∂(bondMeasure (ZMod n) c) = ENNReal.ofReal (∑' m : TorusLibF.CM n, Ia n c h a' m.1) := by
    intro a'
    have hsub : Summable (fun m : TorusLibF.CM n => Ia n c h a' m.1) :=
      (summable_Ia n c hh a').comp_injective Subtype.val_injective
    rw [ENNReal.ofReal_tsum_of_nonneg (f := fun m : TorusLibF.CM n => Ia n c h a' m.1)
      (fun m => Ia_nonneg n c hh a' m.1) hsub]
    refine tsum_congr fun m => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_HG n c hh a' m.1)
      (ae_of_all _ fun B => mul_nonneg (Hf_nonneg n c hh B) (Gm_pos n c a' B m.1).le)).symm
  have h1 := conv a
  have h0 := conv 0
  exact (h1.trans_le (ENNReal.ofReal_le_ofReal key)).trans_eq h0.symm

end Core5

theorem integral_box_char (γ : ℝ) (hγ : 0 < γ) (N : ℤ) :
    ∫ t, Complex.exp (Complex.I * γ * N * t) ∂((volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / γ)) (Real.pi / γ)))
      = if N = 0 then ((2 * Real.pi / γ : ℝ) : ℂ) else 0 := by
  have hpg : 0 < Real.pi / γ := div_pos Real.pi_pos hγ
  rw [← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hN
  · subst hN; simp; push_cast; ring
  · have hc : Complex.I * γ * N ≠ 0 := by
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
      simp [Complex.I_ne_zero, this, hγc]
    rw [integral_exp_mul_complex hc]
    have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    have e1 : Complex.I * γ * N * ((Real.pi / γ : ℝ) : ℂ) = N * Real.pi * Complex.I := by
      push_cast; field_simp
    have e2 : Complex.I * γ * N * ((-(Real.pi / γ) : ℝ) : ℂ) = N * Real.pi * Complex.I - N * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp; ring
    rw [e1, e2, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, sub_self, zero_div]

theorem hasSum_exp_real (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem integral_term (γ : ℝ) (hγ : 0 < γ) (z : ℝ) (hz : 0 ≤ z) (j : ℤ) (k : ℕ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∫ t, (((z * Real.cos (γ * t)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ * j * t : ℝ) : ℂ))
      ∂((volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / γ)) (Real.pi / γ)))
      = (s : ℂ) := by
  refine ⟨(z / 2) ^ k / (k.factorial : ℝ) * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
    (if (2 * (r : ℤ) - k + j) = 0 then 2 * Real.pi / γ else 0), ?_, ?_⟩
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) ?_)
    split_ifs
    · exact (div_pos (by linarith [Real.pi_pos]) hγ).le
    · exact le_rfl
  have hpt : ∀ t : ℝ, (((z * Real.cos (γ * t)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ * j * t : ℝ) : ℂ))
      = (((z / 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℂ) *
        Complex.exp (Complex.I * γ * ((2 * (r : ℤ) - k + j : ℤ) : ℂ) * t) := by
    intro t
    have hcos : Complex.cos ((γ : ℂ) * t) = (Complex.exp (Complex.I * (γ * t)) + Complex.exp (-(Complex.I * (γ * t)))) / 2 := by
      rw [Complex.cos]; ring_nf
    push_cast
    rw [hcos, mul_pow, div_pow, add_pow, Finset.sum_div, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hE : Complex.exp (Complex.I * (γ : ℂ) * (2 * (r : ℂ) - (k : ℂ) + (j : ℂ)) * t)
        = Complex.exp (Complex.I * (γ * t)) ^ r * Complex.exp (-(Complex.I * (γ * t))) ^ (k - r)
          * Complex.exp (Complex.I * (γ * j * t)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast [Nat.cast_sub hrk]
      ring
    rw [hE, div_pow]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_finset_sum]
  · rw [Complex.ofReal_mul]
    congr 1
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, integral_box_char γ hγ (2 * (r : ℤ) - k + j)]
    split_ifs <;> simp
  · intro r _
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun t => ?_)
    rw [show Complex.I * γ * ((2 * (r : ℤ) - k + j : ℤ) : ℂ) * t
      = (((γ * (2 * (r : ℤ) - k + j : ℤ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

theorem integral_expcos (γ : ℝ) (hγ : 0 < γ) (z : ℝ) (hz : 0 ≤ z) (j : ℤ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∫ t, ((Real.exp (z * Real.cos (γ * t)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ * j * t : ℝ) : ℂ))
      ∂((volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / γ)) (Real.pi / γ))) = (s : ℂ) := by
  set μ := (volume : Measure ℝ).restrict (Set.Ioc (-(Real.pi / γ)) (Real.pi / γ)) with hμ
  haveI : IsFiniteMeasure μ := by rw [hμ]; exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  choose s hs hS using integral_term γ hγ z hz j
  refine ⟨∑' k, s k, tsum_nonneg hs, ?_⟩
  set f : ℕ → ℝ → ℂ := fun k t => (((z * Real.cos (γ * t)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ * j * t : ℝ) : ℂ)) with hf
  have hbd : ∀ k t, ‖f k t‖ ≤ z ^ k / (k.factorial : ℝ) := fun k t => by
    simp only [hf]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg hz, Nat.abs_cast]
    gcongr
    calc z * |Real.cos (γ * t)| ≤ z * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hz
      _ = z := mul_one z
  have hint : ∀ k, Integrable (f k) μ := fun k =>
    Integrable.of_bound (Continuous.aestronglyMeasurable (by simp only [hf]; fun_prop)) _
      (ae_of_all _ (hbd k))
  have hsum : Summable fun k => ∫ t, ‖f k t‖ ∂μ := by
    refine ((hasSum_exp_real z).summable.mul_right (μ.real Set.univ)).of_nonneg_of_le
      (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun t => ‖f k t‖)
      (ae_of_all _ fun t => by rw [norm_norm]; exact hbd k t)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
    exact this
  have hpt : ∀ t : ℝ, ((Real.exp (z * Real.cos (γ * t)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ * j * t : ℝ) : ℂ))
      = ∑' k, f k t := fun t => by
    simp only [hf]
    rw [tsum_mul_right, ← Complex.ofReal_tsum, (hasSum_exp_real _).tsum_eq]
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, Complex.ofReal_tsum]
  exact tsum_congr fun k => hS k

theorem hop_eq (c : Coeffs) (r r' t : ℝ) :
    hop c r r' t = Real.exp (-(1 / 2 * c.κ * ((c.ρ0 + r') ^ 2 + (c.ρ0 + r) ^ 2)))
      * Real.exp (c.κ * (c.ρ0 + r') * (c.ρ0 + r) * Real.cos (c.γ * t)) := by
  unfold hop
  rw [HiggsBridge.RPD.norm_exp_mul_sub_sq', ← Real.exp_add]
  congr 1
  ring

theorem hop_posDef (c : Coeffs) (r r' : ℝ) (hr : -c.ρ0 ≤ r) (hr' : -c.ρ0 ≤ r') :
    PosDefBox c.γ (hop c r r') := by
  refine ⟨by unfold hop; fun_prop, fun t => (Real.exp_pos _).le,
    fun t => HiggsBridge.C2aux.hop_le_one c r r' t, fun j => ?_⟩
  have hz : 0 ≤ c.κ * (c.ρ0 + r') * (c.ρ0 + r) :=
    mul_nonneg (mul_nonneg c.κ_nonneg (by linarith)) (by linarith)
  obtain ⟨s, hs, hS⟩ := integral_expcos c.γ c.γ_pos _ hz j
  refine ⟨Real.exp (-(1 / 2 * c.κ * ((c.ρ0 + r') ^ 2 + (c.ρ0 + r) ^ 2))) * s,
    mul_nonneg (Real.exp_pos _).le hs, ?_⟩
  have e : ∀ t : ℝ, ((hop c r r' t : ℝ) : ℂ) * Complex.exp (Complex.I * ((c.γ * j * t : ℝ) : ℂ))
      = ((Real.exp (-(1 / 2 * c.κ * ((c.ρ0 + r') ^ 2 + (c.ρ0 + r) ^ 2))) : ℝ) : ℂ) *
        (((Real.exp (c.κ * (c.ρ0 + r') * (c.ρ0 + r) * Real.cos (c.γ * t)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c.γ * j * t : ℝ) : ℂ))) := fun t => by
    rw [hop_eq c r r' t, Complex.ofReal_mul, mul_assoc]
  simp_rw [e]
  rw [integral_const_mul, hS, Complex.ofReal_mul]

end GaussDomP8

namespace HiggsIF

theorem gaussianDomination_proved : GaussianDomination :=
  GaussDomP8.gaussianDomination_of_core (fun c r r' hr hr' => GaussDomP8.hop_posDef c r r' hr hr')
    (fun n _ c => GaussDomP8.coreIneq_proved n c)

end HiggsIF

end
