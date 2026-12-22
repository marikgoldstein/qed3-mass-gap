import PaperUnS
import Balaban.Green.TranslationInvariant

/-!
# `ScL2`, the L² decay of the solution of `(-Δ^η + μ + a_κ P_κ) φ = f`, PROVED

A translation of `Balaban.Green.oneScale_blockDecay` (S. Armstrong, balaban-lean, Apache-2.0) into our notation, and one sum over the unit cubes.
Dictionary: `d = 3`, `L = 5`, `k = N - h`, `N₀ = side M h`, `ν = μ`, `a = pin k`; `prj N h = blockMap (5^k) (side M h)` (`prj_eq`), `l2q = blockL2` (`l2q_eq`),
the operator of `ScL2` = `fineHamiltonian` (`op_eq`). The library has the fine side `N₀ * L^k`; `piece_le` is stated for a variable side `n` with `n = N₀ * 5^k` (`subst`).
The right side is cut into its restrictions to the cubes `q'`; the piece of `q'` is 0 unless `dT q q' ≥ D`; `dT ≤ torusDist` (`dT_le`), and half of the rate pays the
sum over `q'` (`ballSum_torus`).
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace PaperLean

noncomputable section

namespace Unc

namespace L2P

open Balaban (Torus blockMap blockFibre mem_blockFibre card_blockFibre fineHamiltonian)
open Balaban.Green (blockL2 blockDecayConst blockDecayRate torusDist ballConst cycRep)

/-! ## the dictionary -/

theorem side_add (M i k : ℕ) : side M (i + k) = side M i * 5 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    show 5 * side M (i + k) = _
    rw [ih]; ring

theorem side_sub {M N h : ℕ} (hh : h ≤ N) : side M N = side M h * 5 ^ (N - h) := by
  rw [← side_add, Nat.add_sub_cancel' hh]

theorem blockMap_one {d n : ℕ} [NeZero n] (x : Torus d n) : blockMap 1 n x = x := by
  funext i
  show ((((x i).val / 1 : ℕ)) : ZMod n) = x i
  rw [Nat.div_one, ZMod.natCast_zmod_val]

/-- the site of height `h` over a fine site is the block map of the library. -/
theorem prj_eq {M N : ℕ} [NeZero M] {i : ℕ} (hi : i ≤ N) (x : Si (side M N)) : prj N i x = blockMap (5 ^ (N - i)) (side M i) x := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [MiP.prj_self, pow_zero, blockMap_one]
  | succ k ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    have h2 : side M N = 5 ^ k * side M (i + 1) := by
      rw [side_sub (M := M) (show i + 1 ≤ N by omega), show N - (i + 1) = k by omega, mul_comm]
    rw [MiP.prj_lt (by omega), h1, pow_succ, ← Balaban.blockMap_comp (m₁ := side M (i + 1)) h2 rfl]
    rfl

theorem pow_cast (k : ℕ) : (1 / 125 : ℝ) ^ k = (((5 ^ k : ℕ) : ℝ) ^ 3)⁻¹ := by
  push_cast
  rw [← pow_mul, mul_comm k 3, pow_mul, one_div, inv_pow]; norm_num

theorem fib_eq {M N h : ℕ} [NeZero M] (hh : h ≤ N) (q : Si (side M h)) :
    (univ.filter fun x : Si (side M N) => prj N h x = q) = blockFibre (5 ^ (N - h)) (side M h) q := by
  ext x
  rw [mem_blockFibre, Finset.mem_filter, prj_eq hh]
  simp

theorem l2q_eq {M N h : ℕ} [NeZero M] (hh : h ≤ N) (φ : Si (side M N) → ℝ) (q : Si (side M h)) :
    l2q h φ q = blockL2 (5 ^ (N - h)) (side M h) q φ := by
  unfold l2q blockL2
  rw [fib_eq hh, pow_cast]

/-- the operator of `ScL2` is the unit-lattice operator of the library. -/
theorem op_eq {M N h : ℕ} [NeZero M] (hh : h ≤ N) (μ a : ℝ) (φ : Si (side M N) → ℝ) (x : Si (side M N)) :
    opS N h μ φ x + a * ((1 / 125 : ℝ) ^ (N - h) * ∑ x' ∈ univ.filter (fun x' : Si (side M N) => prj N h x' = prj N h x), φ x') =
      (fineHamiltonian 3 (side M N) (5 ^ (N - h)) (side M h) μ a).mulVec φ x := by
  have h5 : (((5 ^ (N - h) : ℕ) : ℝ)) ^ 2 = 25 ^ (N - h) := by
    push_cast
    rw [← pow_mul, mul_comm (N - h) 2, pow_mul]; norm_num
  have h25 : (25 : ℝ) ^ (N - h) ≠ 0 := by positivity
  unfold fineHamiltonian opS
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Balaban.latticeLaplacian_mulVec,
    Balaban.blockProjMatrix_mulVec, Balaban.blockProjection_apply, Balaban.blockAverage_apply, fib_eq hh, ← prj_eq hh, pow_cast, h5, smul_eq_mul, smul_eq_mul, mul_add,
    ← mul_assoc _ (μ / _) _, mul_div_cancel₀ _ h25]
  rfl

theorem dT_le {n : ℕ} [NeZero n] (x y : Si n) : ((NewLeanP5.dT x y : ℕ) : ℝ) ≤ torusDist 3 n x y := by
  have h1 : NewLeanP5.dT x y ≤ ∑ i : Fin 3, (cycRep (x i - y i)).natAbs := by
    refine Finset.sup_le fun i _ => ?_
    refine (MiP.cd_cast (cycRep (x i - y i)) (Balaban.Green.cast_cycRep _)).trans ?_
    exact Finset.single_le_sum (f := fun i => (cycRep (x i - y i)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold torusDist
  exact_mod_cast h1

/-! ## the pieces and their sum -/

section
variable {n m k : ℕ} [NeZero n] [NeZero m]

/-- the restriction of `f` to the block of `y'`. -/
def piece (k m : ℕ) (f : Torus 3 n → ℝ) (y' : Torus 3 m) (x : Torus 3 n) : ℝ := if blockMap (5 ^ k) m x = y' then f x else 0

omit [NeZero n] in
theorem sum_piece (f : Torus 3 n → ℝ) : f = ∑ y' : Torus 3 m, piece k m f y' := by
  funext x
  rw [Finset.sum_apply]
  simp [piece]

theorem blockL2_piece_le (hn : n = 5 ^ k * m) (f : Torus 3 n → ℝ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (y' : Torus 3 m) : blockL2 (5 ^ k) m y' (piece k m f y') ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold blockL2
  refine Real.sqrt_le_iff.2 ⟨hB0, ?_⟩
  have h1 : ∑ x ∈ blockFibre (5 ^ k) m y', piece k m f y' x ^ 2 ≤ (blockFibre (5 ^ k) m y' : Finset (Torus 3 n)).card • B ^ 2 := by
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    unfold piece
    rw [ite_eq_left (mem_blockFibre.1 hx)]
    exact sq_le_sq' (by linarith [neg_abs_le (f x), hB x]) ((le_abs_self _).trans (hB x))
  rw [card_blockFibre hn, nsmul_eq_mul, Nat.cast_pow] at h1
  have h2 : (0 : ℝ) < ((5 ^ k : ℕ) : ℝ) ^ 3 := by positivity
  calc _ ≤ (((5 ^ k : ℕ) : ℝ) ^ 3)⁻¹ * (((5 ^ k : ℕ) : ℝ) ^ 3 * B ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h2.le)
    _ = B ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]

/-- the theorem of the library, for a variable fine side. -/
theorem piece_le (hn : n = m * 5 ^ k) (hk : 1 ≤ k) {μ a : ℝ} (hμ : 0 ≤ μ) (h1 : 1 / 2 ≤ a) (h2 : a ≤ 2) (F : Torus 3 n → ℝ) {y' : Torus 3 m}
    (hF : ∀ x, F x ≠ 0 → blockMap (5 ^ k) m x = y') (y : Torus 3 m) :
    blockL2 (5 ^ k) m y ((fineHamiltonian 3 n (5 ^ k) m μ a)⁻¹.mulVec F) ≤
      blockDecayConst 3 5 * Real.exp (-(blockDecayRate 3 * torusDist 3 m y y')) * blockL2 (5 ^ k) m y' F := by
  subst hn
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  exact Balaban.Green.oneScale_blockDecay (d := 3) (L := 5) (by norm_num) hk hμ h1 h2 F hF y

theorem solve_eq (hn : n = m * 5 ^ k) {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) {φ f : Torus 3 n → ℝ}
    (heq : ∀ x, (fineHamiltonian 3 n (5 ^ k) m μ a).mulVec φ x = f x) : φ = (fineHamiltonian 3 n (5 ^ k) m μ a)⁻¹.mulVec f := by
  have hU := Balaban.fineHamiltonian_isUnit_det (d := 3) (hn.trans (mul_comm m (5 ^ k))) (by positivity) (by norm_num) hμ ha
  rw [← funext heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]

theorem sum_le (hn : n = m * 5 ^ k) (hk : 1 ≤ k) {μ a : ℝ} (hμ : 0 ≤ μ) (h1 : 1 / 2 ≤ a) (h2 : a ≤ 2) {φ f : Torus 3 n → ℝ}
    (heq : ∀ x, (fineHamiltonian 3 n (5 ^ k) m μ a).mulVec φ x = f x) (y : Torus 3 m) (D : ℕ) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hD : ∀ x, f x ≠ 0 → (D : ℝ) ≤ torusDist 3 m y (blockMap (5 ^ k) m x)) :
    blockL2 (5 ^ k) m y φ ≤ blockDecayConst 3 5 * ballConst 3 (blockDecayRate 3 / 2) * Real.exp (-(blockDecayRate 3 / 2) * (D : ℝ)) * B := by
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hC : 0 < blockDecayConst 3 5 := Balaban.Green.blockDecayConst_pos (by norm_num)
  have hr : 0 < blockDecayRate 3 := Balaban.Green.blockDecayRate_pos (by norm_num)
  have e1 : φ = fun x => ∑ y' : Torus 3 m, (fineHamiltonian 3 n (5 ^ k) m μ a)⁻¹.mulVec (piece k m f y') x := by
    funext x
    have h3 := solve_eq hn hμ (by linarith) heq
    rw [sum_piece (k := k) (m := m) f, Matrix.mulVec_sum] at h3
    rw [h3, Finset.sum_apply]
  have e2 : ∀ y' : Torus 3 m, blockL2 (5 ^ k) m y ((fineHamiltonian 3 n (5 ^ k) m μ a)⁻¹.mulVec (piece k m f y')) ≤
      blockDecayConst 3 5 * Real.exp (-(blockDecayRate 3 / 2) * (D : ℝ)) * B * Real.exp (-(blockDecayRate 3 / 2) * torusDist 3 m y y') := by
    intro y'
    have h3 := piece_le hn hk hμ h1 h2 (piece k m f y') (y' := y') (fun x hx => by
      by_contra h0
      exact hx (by simp [piece, h0])) y
    refine h3.trans ?_
    by_cases h4 : (D : ℝ) ≤ torusDist 3 m y y'
    · have h5 : Real.exp (-(blockDecayRate 3 * torusDist 3 m y y')) ≤
          Real.exp (-(blockDecayRate 3 / 2) * (D : ℝ)) * Real.exp (-(blockDecayRate 3 / 2) * torusDist 3 m y y') := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      calc _ ≤ blockDecayConst 3 5 * (Real.exp (-(blockDecayRate 3 / 2) * (D : ℝ)) * Real.exp (-(blockDecayRate 3 / 2) * torusDist 3 m y y')) * B := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h5 hC.le) (blockL2_piece_le (hn.trans (mul_comm _ _)) f hB y') (Balaban.Green.blockL2_nonneg _ _) (by positivity)
        _ = _ := by ring
    · have h5 : piece k m f y' = fun _ => 0 := by
        funext x
        unfold piece
        split_ifs with h6
        · by_contra h7
          exact h4 (h6 ▸ hD x h7)
        · rfl
      have h6 : blockL2 (5 ^ k) m y' (piece k m f y') = 0 := by
        rw [h5]; simp [blockL2]
      rw [h6, mul_zero]
      positivity
  rw [e1]
  refine (Balaban.Green.blockL2_sum_le y univ _).trans ?_
  refine (Finset.sum_le_sum fun y' _ => e2 y').trans ?_
  rw [← Finset.mul_sum]
  calc _ ≤ blockDecayConst 3 5 * Real.exp (-(blockDecayRate 3 / 2) * (D : ℝ)) * B * ballConst 3 (blockDecayRate 3 / 2) :=
        mul_le_mul_of_nonneg_left (Balaban.Green.ballSum_torus 3 m (by positivity) y) (by positivity)
    _ = _ := by ring

end

theorem ballConst_pos (d : ℕ) {r : ℝ} (hr : 0 < r) : 0 < ballConst d r := by
  obtain ⟨h1, h2⟩ := Balaban.Green.exp_one_sub_pos hr
  unfold ballConst
  exact pow_pos (div_pos (by linarith) (by linarith)) d

end L2P

/-- **L² decay**, PROVED. -/
theorem scL2 : ScL2 := by
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  have hC : 0 < Balaban.Green.blockDecayConst 3 5 := Balaban.Green.blockDecayConst_pos (by norm_num)
  have hr : 0 < Balaban.Green.blockDecayRate 3 := Balaban.Green.blockDecayRate_pos (by norm_num)
  refine ⟨Balaban.Green.blockDecayRate 3 / 2, Balaban.Green.blockDecayConst 3 5 * Balaban.Green.ballConst 3 (Balaban.Green.blockDecayRate 3 / 2), by positivity,
    mul_pos hC (L2P.ballConst_pos 3 (by positivity)), ?_⟩
  intro M N h _ hhN μ hμ φ f heq q D B hB hsupp
  obtain ⟨p1, p2⟩ := MiP.pin_bd (κ := N - h) (by omega)
  rw [L2P.l2q_eq hhN.le]
  refine L2P.sum_le (L2P.side_sub hhN.le) (by omega) hμ (by linarith) p2 (fun x => (L2P.op_eq hhN.le μ _ φ x).symm.trans (heq x)) q D hB fun x hx => ?_
  rw [← L2P.prj_eq hhN.le]
  exact le_trans (by exact_mod_cast hsupp x hx) (L2P.dT_le q (prj N h x))

end Unc

end

end PaperLean

#print axioms PaperLean.Unc.scL2
