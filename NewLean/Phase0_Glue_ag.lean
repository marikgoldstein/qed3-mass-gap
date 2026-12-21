import ShipBase.B2
import NewLean.HiggsGap_Reduction_v1_ag

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology

namespace NewLeanGen

open HiggsIF HiggsBridge

def R0 : LatSym ℤ := ⟨1, ![1, 1, -1], 0⟩

def shiftT (s : ℤ) : LatSym ℤ := ⟨1, fun _ => 1, Pi.single 2 s⟩

def Theta0 (F : Cfg ℤ → ℂ) : Cfg ℤ → ℂ := fun ω => star (F (pull R0 ω))

def tauF (s : ℤ) (F : Cfg ℤ → ℂ) : Cfg ℤ → ℂ := fun ω => F (pull (shiftT s) ω)

def torusCov (c : Coeffs) (n : ℕ) [NeZero n] (F G : Cfg ℤ → ℂ) : ℂ :=
  torusExp (ZMod n) c (fun ω => F (per n ω) * G (per n ω))
    - torusExp (ZMod n) c (fun ω => F (per n ω)) * torusExp (ZMod n) c (fun ω => G (per n ω))

theorem R0_act (y : Site ℤ) : R0.act y = RPD.reflZ 0 y := by
  funext i
  have h1 : (Equiv.symm (1 : Equiv.Perm (Fin 3))) = 1 := rfl
  fin_cases i <;> simp [LatSym.act, R0, RPD.reflZ, h1]

theorem R0_perm (μ : Fin 3) : R0.perm μ = μ := rfl

theorem R0_sgn0 : R0.sgn 0 = 1 := rfl

theorem R0_sgn1 : R0.sgn 1 = 1 := rfl

theorem R0_sgn2 : R0.sgn 2 = -1 := rfl

theorem R0_corner0 : R0.corner 0 = 0 := rfl

theorem R0_corner1 : R0.corner 1 = 0 := rfl

theorem R0_corner2 : R0.corner 2 = -unitVec ℤ 2 := by
  simp [LatSym.corner, R0_sgn2, R0_perm]

theorem pull_R0_fst (ω : Cfg ℤ) (y : Site ℤ) (d : Dir2) :
    (pull R0 ω).1 (y, d)
      = if d = d01 then ω.1 (RPD.reflZ 0 y, d) else -ω.1 (RPD.reflZ 0 y - unitVec ℤ 2, d) := by
  rcases RPD.dir2_cases d with rfl | rfl | rfl
  · show (((R0.sgn 0 * R0.sgn 1 : ℤˣ) : ℤ) : ℝ) * evalAnti ω.1 (R0.act y + R0.corner 0 + R0.corner 1)
        (R0.perm 0) (R0.perm 1) = _
    rw [R0_sgn0, R0_sgn1, R0_corner0, R0_corner1, R0_perm, R0_perm, R0_act, if_pos rfl]
    simp [evalAnti, d01]
  · show (((R0.sgn 0 * R0.sgn 2 : ℤˣ) : ℤ) : ℝ) * evalAnti ω.1 (R0.act y + R0.corner 0 + R0.corner 2)
        (R0.perm 0) (R0.perm 2) = _
    rw [R0_sgn0, R0_sgn2, R0_corner0, R0_corner2, R0_perm, R0_perm, R0_act, if_neg (by decide)]
    simp [evalAnti, d02, sub_eq_add_neg]
  · show (((R0.sgn 1 * R0.sgn 2 : ℤˣ) : ℤ) : ℝ) * evalAnti ω.1 (R0.act y + R0.corner 1 + R0.corner 2)
        (R0.perm 1) (R0.perm 2) = _
    rw [R0_sgn1, R0_sgn2, R0_corner1, R0_corner2, R0_perm, R0_perm, R0_act, if_neg (by decide)]
    simp [evalAnti, d12, sub_eq_add_neg]

theorem Phi_theta_P1 (ε : ℝ) (σ : T) (ω : Cfg ℤ) :
    Phi ε (fun _ => 0) (theta σ) ω = Phi ε (fun _ => 0) σ (pull R0 ω) := by
  simp only [RPD.Phi_zero_density_D]
  congr 1
  rw [← (RPD.RZe 0).tsum_eq]
  refine tsum_congr fun p => ?_
  rcases p with ⟨y, d⟩
  have key := RPD.plaqCentre_RZp ε 0 (RPD.RZp 0 (y, d))
  rw [RPD.RZp_RZp] at key
  simp only [Int.cast_zero, mul_zero, Pi.single_zero, sub_zero] at key
  rw [pull_R0_fst]
  show sgn3 (RPD.RZp 0 (y, d)).2.1.1 * sgn3 (RPD.RZp 0 (y, d)).2.1.2
      * σ.1.1 (RPD.RZp 0 (y, d)).2.1.1 (RPD.RZp 0 (y, d)).2.1.2
          (refl3 (plaqCentre ε (RPD.RZp 0 (y, d)))) * ω.1 (RPD.RZp 0 (y, d))
    = σ.1.1 d.1.1 d.1.2 (plaqCentre ε (y, d)) * _
  rw [← key]
  rcases RPD.dir2_cases d with rfl | rfl | rfl
  · rw [RPD.RZp_01, if_pos rfl]; simp [sgn3, d01]
  · rw [RPD.RZp_ne 0 y d02 (by decide), if_neg (by decide)]; simp [sgn3, d02]
  · rw [RPD.RZp_ne 0 y d12 (by decide), if_neg (by decide)]; simp [sgn3, d12]

theorem expPhi_neg_theta_P1 (ε : ℝ) (σ : T) (ω : Cfg ℤ) :
    expPhi ε (fun _ => 0) (-theta σ) ω = star (expPhi ε (fun _ => 0) σ (pull R0 ω)) := by
  simp only [expPhi, RPD.Phi_neg_D, Phi_theta_P1]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem fineObs_ThetaA (δ₀ : ℝ) (N : ℕ) (a : Alg) :
    fineObs δ₀ N (ThetaA a) = Theta0 (fineObs δ₀ N a) := by
  funext ω
  unfold fineObs Theta0
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [ThetaA_zero_A, RPD.iota_zero_D]
  | add x y hx hy =>
    rw [ThetaA_add_A, RPD.iota_add_D, RPD.iota_add_D, Pi.add_apply, Pi.add_apply, hx, hy, star_add]
  | single σ r =>
    rw [ThetaA_single_A, RPD.iota_single_D, RPD.iota_single_D]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', expPhi_neg_theta_P1]

theorem fineObs_tauA (δ₀ : ℝ) (N : ℕ) (s : ℤ) (a : Alg) :
    fineObs δ₀ N (tauA ((s : ℝ) * HiggsIF.eps δ₀ N) a) = tauF s (fineObs δ₀ N a) := by
  unfold fineObs tauF
  rw [mul_comm, iota_tauA_B]
  rfl

theorem fineObs_mul {δ₀ : ℝ} (hδ : 0 < δ₀) (N : ℕ) (x y : Alg) :
    fineObs δ₀ N (x * y) = fineObs δ₀ N x * fineObs δ₀ N y :=
  funext fun ω => RPD.iota_mul_D (HiggsIF.eps_pos hδ N) x y ω

end NewLeanGen

end
