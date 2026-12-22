import PaperUnG
import PaperEngProof
import PaperToolProof

/-!
# The unit lattice kernels `C` from the floor: proof of `CExOf`

`LitG.cExOf : Floor → CEx`. No hypotheses besides those of the statement.

The bond fields with average 0 that vanish on the block trees are the fields `extB y`, `y` = the labels of the free bonds (`flucCoord`). `EE` is the real matrix of `extB`: entries at most 6, zero beyond the distance 8.
`GG` = the curvature of the columns of `H`, `TT = GG EE`, and `SS = 5^(-k) TTᵀ TT` is the form on the free bonds. `SS` decays because `H` has decaying difference quotients (`dle`; there are `3 * 125^k` plaquettes over a unit cube, and
every curvature has a factor `5^(-k)`), its floor `c₀ / 50` is `Floor` for the field `H (extB y)` with `free_sq`, its ceiling is the Schur test. `combesThomas` gives the decay of `SS⁻¹`, and `C = EE SS⁻¹ EEᵀ` (`CC`).
The constants depend on `δ`, `Mc` and the constant of `Floor` only. Of `HOk` only `lan.avg` and `dle` are used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace CexP

open NewLeanP5 (dT)

/-! ## products of kernels that decay -/

/-- the product of two kernels that decay with the rate `κ` decays with the rate `κ/2`; `n₀` labels per cube. -/
theorem conv {Q X : Type} [Fintype Q] [Fintype X] {d : Q → Q → ℕ} (hQ : Cubes Q d) {cb : X → Q} {n₀ : ℕ} (hn : ∀ q, (univ.filter fun x => cb x = q).card ≤ n₀)
    {κ A B : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hB : 0 ≤ B) (a b : Q) (K K' : X → ℝ) (h : ∀ x, |K x| ≤ A * Real.exp (-κ * (d a (cb x) : ℝ))) (h' : ∀ x, |K' x| ≤ B * Real.exp (-κ * (d (cb x) b : ℝ))) :
    |∑ x, K x * K' x| ≤ A * B * (n₀ * ToP.Ssh (κ / 2)) * Real.exp (-(κ / 2) * (d a b : ℝ)) := by
  have h1 : ∀ x, |K x * K' x| ≤ A * B * Real.exp (-(κ / 2) * (d a b : ℝ)) * Real.exp (-(κ / 2) * (d a (cb x) : ℝ)) := fun x => by
    rw [abs_mul]
    refine (mul_le_mul (h x) (h' x) (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)).trans ?_
    have h2 : (d a b : ℝ) ≤ d a (cb x) + d (cb x) b := by exact_mod_cast hQ.tri a (cb x) b
    have h3 : (0 : ℝ) ≤ d (cb x) b := Nat.cast_nonneg _
    have h4 : Real.exp (-κ * (d a (cb x) : ℝ)) * Real.exp (-κ * (d (cb x) b : ℝ)) ≤ Real.exp (-(κ / 2) * (d a b : ℝ)) * Real.exp (-(κ / 2) * (d a (cb x) : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc A * Real.exp (-κ * (d a (cb x) : ℝ)) * (B * Real.exp (-κ * (d (cb x) b : ℝ))) = A * B * (Real.exp (-κ * (d a (cb x) : ℝ)) * Real.exp (-κ * (d (cb x) b : ℝ))) := by ring
      _ ≤ A * B * (Real.exp (-(κ / 2) * (d a b : ℝ)) * Real.exp (-(κ / 2) * (d a (cb x) : ℝ))) := mul_le_mul_of_nonneg_left h4 (mul_nonneg hA hB)
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans ?_)
  rw [← Finset.mul_sum]
  have h5 := ToP.labels hQ hn (half_pos hκ) a
  calc _ ≤ A * B * Real.exp (-(κ / 2) * (d a b : ℝ)) * (n₀ * ToP.Ssh (κ / 2)) := mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg hA hB) (Real.exp_pos _).le)
    _ = _ := by ring

/-- a weaker rate. -/
theorem weaker {κ κ' A x : ℝ} (d : ℕ) (hA : 0 ≤ A) (hκ : κ' ≤ κ) (h : x ≤ A * Real.exp (-κ * (d : ℝ))) : x ≤ A * Real.exp (-κ' * (d : ℝ)) := by
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith

/-! ## the matrix of the extension from the free bonds -/

section ext
variable {n : ℕ} [NeZero n]

/-- the matrix of `ext0` and of `extB`. -/
def dl (b : Bo (5 * n)) (f : frB n) : ℝ := if f.1 = b then 1 else 0
def EE (b : Bo (5 * n)) (f : frB n) : ℝ :=
  dl b f - 5 * if (off b.1 b.2 : ℕ) = 4 then 1 / 625 * ∑ t : Offs, ∑ s ∈ range 5, dl (pt (bl b.1) t + s • ev (5 * n) b.2, b.2) f else 0

theorem ext0_sum (y : frB n → ℂ) (b : Bo (5 * n)) : EnG.ext0 y b = ∑ f, (dl b f : ℂ) * y f := by
  by_cases hb : ∃ g : frB n, g.1 = b
  · obtain ⟨g, rfl⟩ := hb
    rw [EnG.ext0_free, Finset.sum_eq_single g]
    · simp [dl]
    · intro f _ hf
      have : f.1 ≠ g.1 := fun h => hf (Subtype.ext h)
      simp [dl, this]
    · intro h; exact absurd (mem_univ _) h
  · have h0 : EnG.ext0 y b = 0 := by
      unfold EnG.ext0
      exact dite_eq_right fun h => hb ⟨⟨b, h⟩, rfl⟩
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun f _ => ?_
    have : f.1 ≠ b := fun h => hb ⟨f, h⟩
    simp [dl, this]

theorem extB_sum (y : frB n → ℂ) (b : Bo (5 * n)) : extB y b = ∑ f, (EE b f : ℂ) * y f := by
  rw [EnG.extB_eq, ext0_sum]
  unfold EnG.faceF EE qbar
  by_cases h : (off b.1 b.2 : ℕ) = 4
  · simp only [h, ite_true, ext0_sum]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    have e1 : ∑ t : Offs, ∑ s ∈ range 5, ∑ f, (dl (pt (bl b.1) t + s • ev (5 * n) b.2, b.2) f : ℂ) * y f =
        ∑ f, (∑ t : Offs, ∑ s ∈ range 5, (dl (pt (bl b.1) t + s • ev (5 * n) b.2, b.2) f : ℂ)) * y f := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm' (s := univ) (t := fun _ => univ) (t' := univ) (s' := fun _ => univ) (by simp)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
    rw [e1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  · simp [h]

theorem extB_col (f : frB n) (b : Bo (5 * n)) : extB (fun g => if g = f then 1 else 0) b = (EE b f : ℂ) := by
  rw [extB_sum]; simp

theorem dl_abs (b : Bo (5 * n)) (f : frB n) : |dl b f| ≤ 1 := by unfold dl; split_ifs <;> simp

/-- the entries of the extension: bounded, and `0` beyond the distance 8. -/
theorem EE_abs (b : Bo (5 * n)) (f : frB n) : |EE b f| ≤ 6 := by
  have h1 : |∑ t : Offs, ∑ s ∈ range 5, dl (pt (bl b.1) t + s • ev (5 * n) b.2, b.2) f| ≤ 625 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => dl_abs _ f)).trans ?_)
    simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, card_range]; norm_num
  have h2 := dl_abs b f
  unfold EE
  split_ifs
  · rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_le] at h2 ⊢; constructor <;> linarith [h2.1, h2.2]

theorem EE_loc (b : Bo (5 * n)) (f : frB n) (h : EE b f ≠ 0) : dT b.1 f.1.1 ≤ 8 := by
  by_contra hd
  have h1 : dl b f = 0 := ite_eq_right fun e => hd (by rw [e, MiP.dT_self]; exact Nat.zero_le _)
  have h2 : ∀ (t : Offs), ∀ s ∈ range 5, dl (pt (bl b.1) t + s • ev (5 * n) b.2, b.2) f = 0 := fun t s hs => ite_eq_right fun e => hd (by
    rw [e]
    have h3 := MiP.dT_bl b.1 (pt (bl b.1) t)
    rw [AvP.bl_pt, MiP.dT_self] at h3
    have h4 := MiP.dT_ev (pt (bl b.1) t) s b.2
    have h5 := MiP.dT_tri b.1 (pt (bl b.1) t) (pt (bl b.1) t + s • ev (5 * n) b.2)
    have := Finset.mem_range.1 hs
    show dT b.1 (pt (bl b.1) t + s • ev (5 * n) b.2) ≤ 8
    omega)
  apply h
  unfold EE
  rw [h1, Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero (h2 t)]
  simp

theorem EE_le {κ : ℝ} (hκ : 0 ≤ κ) (b : Bo (5 * n)) (f : frB n) : |EE b f| ≤ 6 * Real.exp (8 * κ) * Real.exp (-κ * (dT b.1 f.1.1 : ℝ)) := by
  by_cases h : EE b f = 0
  · rw [h, abs_zero]; positivity
  · have h1 : (dT b.1 f.1.1 : ℝ) ≤ 8 := by exact_mod_cast EE_loc b f h
    refine (EE_abs b f).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have : 1 ≤ Real.exp (8 * κ + -κ * (dT b.1 f.1.1 : ℝ)) := Real.one_le_exp (by nlinarith)
    linarith

/-- three free bonds at most at every site; three bonds at every site. -/
theorem card_fr (x : Si (5 * n)) : (univ.filter fun f : frB n => f.1.1 = x).card ≤ 3 := by
  have h1 : (univ.filter fun f : frB n => f.1.1 = x).card ≤ (univ : Finset (Fin 3)).card := by
    refine Finset.card_le_card_of_injOn (fun f => f.1.2) (fun _ _ => mem_univ _) ?_
    intro f hf f' hf' h
    have hf := (Finset.mem_filter.1 hf).2
    have hf' := (Finset.mem_filter.1 hf').2
    exact Subtype.ext (Prod.ext (hf.trans hf'.symm) h)
  simpa using h1

theorem card_bo {m : ℕ} [NeZero m] (x : Si m) : (univ.filter fun b : Bo m => b.1 = x).card ≤ 3 := by
  have h1 : (univ.filter fun b : Bo m => b.1 = x).card ≤ (univ : Finset (Fin 3)).card := by
    refine Finset.card_le_card_of_injOn (fun b => b.2) (fun _ _ => mem_univ _) ?_
    intro f hf f' hf' h
    have hf := (Finset.mem_filter.1 hf).2
    have hf' := (Finset.mem_filter.1 hf').2
    exact Prod.ext (hf.trans hf'.symm) h
  simpa using h1

/-- the squares of the labels are bounded by the squares of the field. -/
theorem free_sq (y : frB n → ℂ) : ∑ f, ‖y f‖ ^ 2 ≤ 50 * ∑ b, ‖extB y b‖ ^ 2 := (flucCoord n).2.2.2.1 y

end ext

/-! ## the form on the free bonds -/

section form
variable {n m : ℕ} [NeZero n] [NeZero m] (H : Bo m → Bo (5 * n) → ℝ)

/-- the curvature of the columns of `H`, and of the columns of `H` on the free bonds. -/
def GG (p : Pl m) (e : Bo (5 * n)) : ℝ := H (p.1, p.2.1.1) e + H (p.1 + ev m p.2.1.1, p.2.1.2) e - H (p.1 + ev m p.2.1.2, p.2.1.1) e - H (p.1, p.2.1.2) e
def TT (p : Pl m) (f : frB n) : ℝ := ∑ e, GG H p e * EE e f
/-- the form. -/
def SS (η : ℝ) : Matrix (frB n) (frB n) ℝ := Matrix.of fun f f' => η * ∑ p, TT H p f * TT H p f'

theorem cur_HH (B : Bo (5 * n) → ℂ) (p : Pl m) : cur (fun b => ∑ e, (H b e : ℂ) * B e) p = ∑ e, (GG H p e : ℂ) * B e := by
  unfold cur GG
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast; ring

theorem cur_ext (y : frB n → ℂ) (p : Pl m) : cur (fun b => ∑ e, (H b e : ℂ) * extB y e) p = ∑ f, (TT H p f : ℂ) * y f := by
  rw [cur_HH]
  unfold TT
  simp only [extB_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem SS_symm (η : ℝ) : (SS H η).IsSymm := by
  ext f f'
  simp only [SS, Matrix.transpose_apply, Matrix.of_apply, mul_comm]

theorem SS_mul (η : ℝ) (z : frB n → ℝ) (f : frB n) : ∑ f', SS H η f f' * z f' = η * ∑ p, TT H p f * ∑ f', TT H p f' * z f' := by
  simp only [SS, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun f' _ => by ring

theorem SS_quad (η : ℝ) (y : frB n → ℝ) : y ⬝ᵥ (SS H η *ᵥ y) = η * ∑ p, (∑ f, TT H p f * y f) ^ 2 := by
  have h : ∀ f, (SS H η *ᵥ y) f = η * ∑ p, TT H p f * ∑ f', TT H p f' * y f' := fun f => SS_mul H η y f
  simp only [dotProduct, h]
  simp only [Finset.mul_sum (s := (univ : Finset (Pl m)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- the energy of the field of real labels is the form. -/
theorem quad_eq (η : ℝ) (y : frB n → ℝ) : η * ∑ p, ‖cur (fun b => ∑ e, (H b e : ℂ) * extB (fun f => (y f : ℂ)) e) p‖ ^ 2 = y ⬝ᵥ (SS H η *ᵥ y) := by
  rw [SS_quad]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cur_ext]
  have : ∑ f, (TT H p f : ℂ) * (y f : ℂ) = ((∑ f, TT H p f * y f : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- the form against a vector `z` with `S z = E(b', ·)` reproduces the field at `b'`. -/
theorem repro (η : ℝ) (y : frB n → ℂ) (z : frB n → ℝ) (b' : Bo (5 * n)) (hz : ∀ f, ∑ f', SS H η f f' * z f' = EE b' f) :
    (η : ℂ) * ∑ p, cur (fun b => ∑ e, (H b e : ℂ) * extB y e) p * cur (fun b => ∑ e, (H b e : ℂ) * extB (fun f => (z f : ℂ)) e) p = extB y b' := by
  have h1 : ∀ f, (EE b' f : ℂ) = (η : ℂ) * ∑ p, (TT H p f : ℂ) * ∑ f', (TT H p f' : ℂ) * (z f' : ℂ) := fun f => by
    rw [← hz f, SS_mul]; push_cast; rfl
  rw [extB_sum]
  simp only [cur_ext, h1]
  simp only [Finset.mul_sum (s := (univ : Finset (Pl m))), Finset.sum_mul (s := (univ : Finset (Pl m)))]
  rw [Finset.sum_comm (s := (univ : Finset (frB n)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

/-! ## the decay of the form -/

variable {H} {π : Si m → Si (5 * n)} {k : ℕ} {δ Mc : ℝ}

theorem GG_le (hd : ∀ (b : Bo m) (b' : Bo (5 * n)) ν, (5 : ℝ) ^ k * |H (b.1 + ev m ν, b.2) b' - H b b'| ≤ Mc * Real.exp (-δ * (dT (π b.1) b'.1 : ℝ))) (p : Pl m) (e : Bo (5 * n)) :
    |GG H p e| ≤ (1 / 5 : ℝ) ^ k * (2 * Mc) * Real.exp (-δ * (dT (π p.1) e.1 : ℝ)) := by
  have h0 : (1 / 5 : ℝ) ^ k * 5 ^ k = 1 := by rw [← mul_pow]; norm_num
  have h1 : ∀ (μ ν : Fin 3), |H (p.1 + ev m ν, μ) e - H (p.1, μ) e| ≤ (1 / 5 : ℝ) ^ k * (Mc * Real.exp (-δ * (dT (π p.1) e.1 : ℝ))) := fun μ ν => by
    have := mul_le_mul_of_nonneg_left (hd (p.1, μ) e ν) (by positivity : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ k)
    rwa [← mul_assoc, h0, one_mul] at this
  have h2 := h1 p.2.1.2 p.2.1.1
  have h3 := h1 p.2.1.1 p.2.1.2
  have e1 : GG H p e = (H (p.1 + ev m p.2.1.1, p.2.1.2) e - H (p.1, p.2.1.2) e) - (H (p.1 + ev m p.2.1.2, p.2.1.1) e - H (p.1, p.2.1.1) e) := by unfold GG; ring
  rw [e1]
  refine (abs_sub _ _).trans ?_
  linarith

/-- the constants. -/
def a₁ (δ Mc : ℝ) : ℝ := 2 * Mc * (6 * Real.exp (8 * δ)) * (3 * ToP.Ssh (δ / 2))
def c₁ (δ Mc : ℝ) : ℝ := a₁ δ Mc * a₁ δ Mc * (3 * ToP.Ssh (δ / 2 / 2))

theorem a₁_nonneg (hM : 0 ≤ Mc) : 0 ≤ a₁ δ Mc := mul_nonneg (by positivity) (mul_nonneg (by norm_num) (ToP.Ssh_nonneg _))
theorem c₁_nonneg (hM : 0 ≤ Mc) : 0 ≤ c₁ δ Mc := mul_nonneg (mul_nonneg (a₁_nonneg hM) (a₁_nonneg hM)) (mul_nonneg (by norm_num) (ToP.Ssh_nonneg _))

theorem TT_le (hδ : 0 < δ) (hM : 0 ≤ Mc) (hd : ∀ (b : Bo m) (b' : Bo (5 * n)) ν, (5 : ℝ) ^ k * |H (b.1 + ev m ν, b.2) b' - H b b'| ≤ Mc * Real.exp (-δ * (dT (π b.1) b'.1 : ℝ)))
    (p : Pl m) (f : frB n) : |TT H p f| ≤ (1 / 5 : ℝ) ^ k * a₁ δ Mc * Real.exp (-(δ / 2) * (dT (π p.1) f.1.1 : ℝ)) := by
  refine (conv (MiP.cubesT (n := 5 * n)) (cb := fun e : Bo (5 * n) => e.1) (n₀ := 3) (fun q => by convert card_bo q) hδ (A := (1 / 5 : ℝ) ^ k * (2 * Mc)) (B := 6 * Real.exp (8 * δ)) (by positivity) (by positivity)
    (π p.1) f.1.1 (fun e => GG H p e) (fun e => EE e f) (fun e => GG_le hd p e) fun e => EE_le hδ.le e f).trans (le_of_eq ?_)
  unfold a₁; push_cast; ring

/-- the plaquettes over a cube. -/
theorem card_pl (hc : ∀ z, (univ.filter fun x : Si m => π x = z).card ≤ 125 ^ k) (z : Si (5 * n)) : (univ.filter fun p : Pl m => π p.1 = z).card ≤ 3 * 125 ^ k := by
  have h1 : (univ.filter fun p : Pl m => π p.1 = z) = (univ.filter fun x : Si m => π x = z) ×ˢ (univ : Finset HiggsIF.Dir2) := by
    ext p; simp
  rw [h1, Finset.card_product, mul_comm]
  have h2 : (univ : Finset HiggsIF.Dir2).card = 3 := by
    convert (by decide : (univ : Finset HiggsIF.Dir2).card = 3)
  rw [h2]
  exact Nat.mul_le_mul_left _ (hc z)

theorem SS_le (hδ : 0 < δ) (hM : 0 ≤ Mc) (hc : ∀ z, (univ.filter fun x : Si m => π x = z).card ≤ 125 ^ k)
    (hd : ∀ (b : Bo m) (b' : Bo (5 * n)) ν, (5 : ℝ) ^ k * |H (b.1 + ev m ν, b.2) b' - H b b'| ≤ Mc * Real.exp (-δ * (dT (π b.1) b'.1 : ℝ))) (f f' : frB n) :
    |SS H ((1 / 5 : ℝ) ^ k) f f'| ≤ c₁ δ Mc * Real.exp (-(δ / 2 / 2) * (dT f.1.1 f'.1.1 : ℝ)) := by
  have h1 := conv (MiP.cubesT (n := 5 * n)) (cb := fun p : Pl m => π p.1) (n₀ := 3 * 125 ^ k) (fun q => by convert card_pl hc q) (half_pos hδ)
    (A := (1 / 5 : ℝ) ^ k * a₁ δ Mc) (B := (1 / 5 : ℝ) ^ k * a₁ δ Mc) (mul_nonneg (by positivity) (a₁_nonneg hM)) (mul_nonneg (by positivity) (a₁_nonneg hM))
    f.1.1 f'.1.1 (fun p => TT H p f) (fun p => TT H p f') (fun p => by rw [MiP.dT_comm]; exact TT_le hδ hM hd p f) fun p => TT_le hδ hM hd p f'
  have h0 : (1 / 5 : ℝ) ^ k * ((1 / 5 : ℝ) ^ k * (1 / 5 : ℝ) ^ k) * 125 ^ k = 1 := by rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
  show |(1 / 5 : ℝ) ^ k * ∑ p, TT H p f * TT H p f'| ≤ _
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 5 : ℝ) ^ k)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  unfold c₁
  push_cast
  calc _ = ((1 / 5 : ℝ) ^ k * ((1 / 5 : ℝ) ^ k * (1 / 5 : ℝ) ^ k) * 125 ^ k) * (a₁ δ Mc * a₁ δ Mc * (3 * ToP.Ssh (δ / 2 / 2)) * Real.exp (-(δ / 2 / 2) * (dT f.1.1 f'.1.1 : ℝ))) := by ring
    _ = _ := by rw [h0, one_mul]

/-- the ceiling from the decay. -/
theorem ceil (S : Matrix (frB n) (frB n) ℝ) {C₁ ν : ℝ} (hC : 0 ≤ C₁) (hν : 0 < ν) (h : ∀ f f', |S f f'| ≤ C₁ * Real.exp (-ν * (dT f.1.1 f'.1.1 : ℝ))) (y : frB n → ℝ) :
    y ⬝ᵥ (S *ᵥ y) ≤ C₁ * (3 * ToP.Ssh ν) * (y ⬝ᵥ y) := by
  have h1 : ∀ f : frB n, ∑ f' : frB n, C₁ * Real.exp (-ν * (dT f.1.1 f'.1.1 : ℝ)) ≤ C₁ * (3 * ToP.Ssh ν) := fun f => by
    rw [← mul_sum]
    have := ToP.labels (MiP.cubesT (n := 5 * n)) (cb := fun f : frB n => f.1.1) (n₀ := 3) (fun q => by convert card_fr q) hν f.1.1
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hC
  have h2 := ToP.schur (-S) (fun f f' => C₁ * Real.exp (-ν * (dT f.1.1 f'.1.1 : ℝ))) _ (fun f f' => by rw [Matrix.neg_apply, abs_neg]; exact h f f') h1 (fun f' => by
    refine le_trans (le_of_eq (sum_congr rfl fun f _ => ?_)) (h1 f')
    rw [MiP.dT_comm]) y
  rw [Matrix.neg_mulVec, dotProduct_neg] at h2
  linarith

end form

/-! ## the kernel -/

section kernel
variable {n : ℕ} [NeZero n]

/-- `S⁻¹ Eᵀ` and `E S⁻¹ Eᵀ`. -/
def VV (R : Matrix (frB n) (frB n) ℝ) (f : frB n) (b : Bo (5 * n)) : ℝ := ∑ f', R f f' * EE b f'
def CC (R : Matrix (frB n) (frB n) ℝ) (e b : Bo (5 * n)) : ℝ := ∑ f, EE e f * VV R f b

theorem CC_col (R : Matrix (frB n) (frB n) ℝ) (e b : Bo (5 * n)) : (CC R e b : ℂ) = extB (fun f => (VV R f b : ℂ)) e := by
  rw [extB_sum]; unfold CC; push_cast; rfl

theorem CC_symm {R : Matrix (frB n) (frB n) ℝ} (hR : R.IsSymm) (e b : Bo (5 * n)) : CC R e b = CC R b e := by
  unfold CC VV
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
  rw [hR.apply f f']; ring

theorem VV_solve {S : Matrix (frB n) (frB n) ℝ} (hS : IsUnit S.det) (b : Bo (5 * n)) (f : frB n) : ∑ f', S f f' * VV S⁻¹ f' b = EE b f := by
  have h : S *ᵥ (S⁻¹ *ᵥ fun f => EE b f) = fun f => EE b f := by rw [mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec]
  exact congrFun h f

/-- the constant of the kernel. -/
def c₂ (ν K : ℝ) : ℝ := 6 * Real.exp (8 * (ν / 2)) * (K * (6 * Real.exp (8 * ν)) * (3 * ToP.Ssh (ν / 2))) * (3 * ToP.Ssh (ν / 2 / 2))

theorem c₂_nonneg {ν K : ℝ} (hK : 0 ≤ K) : 0 ≤ c₂ ν K :=
  mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (ToP.Ssh_nonneg _)))) (mul_nonneg (by norm_num) (ToP.Ssh_nonneg _))

theorem CC_le {R : Matrix (frB n) (frB n) ℝ} {ν K : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (h : ∀ f f', |R f f'| ≤ K * Real.exp (-ν * (dT f.1.1 f'.1.1 : ℝ))) (e b : Bo (5 * n)) :
    |CC R e b| ≤ c₂ ν K * Real.exp (-(ν / 2 / 2) * (dT e.1 b.1 : ℝ)) := by
  have h1 : ∀ f : frB n, |VV R f b| ≤ K * (6 * Real.exp (8 * ν)) * (3 * ToP.Ssh (ν / 2)) * Real.exp (-(ν / 2) * (dT f.1.1 b.1 : ℝ)) := fun f => by
    have := conv (MiP.cubesT (n := 5 * n)) (cb := fun f : frB n => f.1.1) (n₀ := 3) (fun q => by convert card_fr q) hν hK (by positivity : (0 : ℝ) ≤ 6 * Real.exp (8 * ν))
      f.1.1 b.1 (fun f' => R f f') (fun f' => EE b f') (fun f' => h f f') fun f' => by rw [MiP.dT_comm]; exact EE_le hν.le b f'
    exact_mod_cast this
  have h2 := conv (MiP.cubesT (n := 5 * n)) (cb := fun f : frB n => f.1.1) (n₀ := 3) (fun q => by convert card_fr q) (half_pos hν) (by positivity : (0 : ℝ) ≤ 6 * Real.exp (8 * (ν / 2)))
    (mul_nonneg (mul_nonneg hK (by positivity)) (mul_nonneg (by norm_num) (ToP.Ssh_nonneg _)) : (0 : ℝ) ≤ K * (6 * Real.exp (8 * ν)) * (3 * ToP.Ssh (ν / 2)))
    e.1 b.1 (fun f => EE e f) (fun f => VV R f b) (fun f => EE_le (half_pos hν).le e f) h1
  exact_mod_cast h2

end kernel

/-! ## the kernel of one level, from the four facts about `H` that are used -/

/-- `n` = the side of the coarse lattice, `m` = that of the fine one, `π` = the projection of the fine sites to the unit lattice `5 n`, `5^k` fine steps per unit. -/
theorem core {δ Mc c₀ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ Mc) (hc₀ : 0 < c₀) : ∃ δ' Mc' : ℝ, 0 < δ' ∧ 1 ≤ Mc' ∧ ∀ (n m k : ℕ) [NeZero n] [NeZero m] (π : Si m → Si (5 * n)) (H : Bo m → Bo (5 * n) → ℝ),
    (∀ z, (univ.filter fun x : Si m => π x = z).card ≤ 125 ^ k) →
    (∀ (b : Bo m) (b' : Bo (5 * n)) ν, (5 : ℝ) ^ k * |H (b.1 + ev m ν, b.2) b' - H b b'| ≤ Mc * Real.exp (-δ * (dT (π b.1) b'.1 : ℝ))) →
    (∀ y : frB n → ℝ, c₀ * ∑ b, ‖extB (fun f => (y f : ℂ)) b‖ ^ 2 ≤ (1 / 5 : ℝ) ^ k * ∑ p, ‖cur (fun b => ∑ e, (H b e : ℂ) * extB (fun f => (y f : ℂ)) e) p‖ ^ 2) →
    ∃ C : Bo (5 * n) → Bo (5 * n) → ℝ, (∀ b b', C b b' = C b' b) ∧ (∀ b', qbar (n := n) (fun b => (C b b' : ℂ)) = 0) ∧ (∀ b', ∀ b ∈ treeB n, C b b' = 0) ∧
      (∀ B : Bo (5 * n) → ℂ, qbar B = 0 → (∀ b ∈ treeB n, B b = 0) → ∀ b',
        (((1 / 5 : ℝ) ^ k : ℝ) : ℂ) * ∑ p, cur (fun b => ∑ e, (H b e : ℂ) * B e) p * cur (fun b => ∑ e, (H b e : ℂ) * (C e b' : ℂ)) p = B b') ∧
      ∀ b b', |C b b'| ≤ Mc' * Real.exp (-δ' * (dT b.1 b'.1 : ℝ)) := by
  have hS0 : 0 ≤ ToP.Ssh (δ / 2 / 2) := ToP.Ssh_nonneg _
  have hc1 : 0 ≤ c₁ δ Mc := c₁_nonneg hM
  have hX : 0 ≤ c₁ δ Mc * (3 * ToP.Ssh (δ / 2 / 2)) := mul_nonneg hc1 (by positivity)
  obtain ⟨ν₁, K₁, hν₁, -, hK₁, hCT⟩ := combesThomas (c₀ / 50) (c₀ / 50 + c₁ δ Mc + c₁ δ Mc * (3 * ToP.Ssh (δ / 2 / 2))) (δ / 2 / 2) 3 (by positivity) (by linarith) (by positivity)
  obtain ⟨κ, -, -, hCT⟩ := hCT 1 le_rfl
  have hK : 0 ≤ K₁ / (c₀ / 50) := by positivity
  refine ⟨ν₁ / 2 / 2, 1 + c₂ ν₁ (K₁ / (c₀ / 50)), by positivity, by linarith [c₂_nonneg (ν := ν₁) hK], fun n m k _ _ π H hc hd hf => ?_⟩
  have h1 : ∀ y : frB n → ℝ, c₀ / 50 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (SS H ((1 / 5 : ℝ) ^ k) *ᵥ y) := fun y => by
    have e1 := free_sq fun f => (y f : ℂ)
    have e2 : ∑ f, ‖(y f : ℂ)‖ ^ 2 = y ⬝ᵥ y := Finset.sum_congr rfl fun f _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    rw [e2] at e1
    have e3 := hf y
    rw [quad_eq] at e3
    refine le_trans ?_ e3
    calc c₀ / 50 * (y ⬝ᵥ y) ≤ c₀ / 50 * (50 * ∑ b, ‖extB (fun f => (y f : ℂ)) b‖ ^ 2) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring
  have h2 := SS_le (H := H) hδ hM hc hd
  have hq : ∀ y : frB n → ℝ, 0 ≤ y ⬝ᵥ y := fun y => Finset.sum_nonneg fun f _ => mul_self_nonneg _
  have h3 : ∀ y : frB n → ℝ, y ⬝ᵥ (SS H ((1 / 5 : ℝ) ^ k) *ᵥ y) ≤ (c₀ / 50 + c₁ δ Mc + c₁ δ Mc * (3 * ToP.Ssh (δ / 2 / 2))) * (y ⬝ᵥ y) := fun y =>
    (ceil _ hc1 (by positivity) h2 y).trans (mul_le_mul_of_nonneg_right (by linarith) (hq y))
  obtain ⟨h4, h5, -⟩ := hCT (Si (5 * n)) (frB n) dT (fun f => f.1.1) MiP.cubesT (fun q => by convert card_fr q) (SS H ((1 / 5 : ℝ) ^ k)) (SS_symm H _) h1 h3 fun f f' =>
    (h2 f f').trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have h6 : ∀ f f', |(SS H ((1 / 5 : ℝ) ^ k))⁻¹ f f'| ≤ K₁ / (c₀ / 50) * Real.exp (-ν₁ * (dT f.1.1 f'.1.1 : ℝ)) := fun f f' => by
    have := h5 0 le_rfl f f'
    rwa [zero_smul, add_zero, add_zero] at this
  have h7 : ((SS H ((1 / 5 : ℝ) ^ k))⁻¹).IsSymm := by rw [IsSymm, transpose_nonsing_inv, SS_symm]
  refine ⟨CC (SS H ((1 / 5 : ℝ) ^ k))⁻¹, CC_symm h7, fun b' => ?_, fun b' b hb => ?_, fun B hB hB' b' => ?_, fun b b' => ?_⟩
  · simp only [CC_col]
    exact ((flucCoord n).1 _).1
  · have := ((flucCoord n).1 fun f => (VV (SS H ((1 / 5 : ℝ) ^ k))⁻¹ f b' : ℂ)).2.1 b hb
    rw [← CC_col] at this
    exact_mod_cast this
  · rw [(flucCoord n).2.1 B hB hB']
    simp only [CC_col]
    exact repro H _ _ _ b' (VV_solve h4 b')
  · refine (CC_le hν₁ hK h6 b b').trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-! ## the four facts from `HOk` and `Floor` -/

/-- the average of `H B` is `B`. -/
theorem Qb_HH {M N h : ℕ} [NeZero M] (hh : h ≤ N) {δ Mc : ℝ} {H : Bo (side M N) → Bo (side M h) → ℝ} (hH : LitG.HOk M N h δ Mc H) (B : Bf M h) :
    Qb N h (fun b => ∑ e, (H b e : ℂ) * B e) = B := by
  have e1 : (fun b => ∑ e, (H b e : ℂ) * B e) = ∑ e, B e • fun b => (H b e : ℂ) := by
    funext b; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun e _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have e2 : ∀ α : Bf M N, Qb N h α = MiP.QbL N hh α := fun _ => rfl
  rw [e2, e1, map_sum]
  have e3 : ∀ e, MiP.QbL N hh (B e • fun b => (H b e : ℂ)) = B e • Pi.single e 1 := fun e => by
    rw [map_smul, ← e2, (hH.lan e).avg]
  simp only [e3]
  funext b
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

theorem extB_im {n : ℕ} [NeZero n] (y : frB n → ℝ) (b : Bo (5 * n)) : (extB (fun f => (y f : ℂ)) b).im = 0 := by
  rw [extB_sum]
  have : ∑ f, (EE b f : ℂ) * (y f : ℂ) = ((∑ f, EE b f * y f : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_im]

theorem HB_im {n m : ℕ} [NeZero n] (H : Bo m → Bo (5 * n) → ℝ) (y : frB n → ℝ) (b : Bo m) : (∑ e, (H b e : ℂ) * extB (fun f => (y f : ℂ)) e).im = 0 := by
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Complex.mul_im, Complex.ofReal_im, extB_im, mul_zero, zero_mul, add_zero]

end CexP

open CexP in
/-- **the unit lattice kernels** from the floor. -/
theorem LitG.cExOf : LitG.CExOf := by
  rintro ⟨c₀, hc₀, hfl⟩ δ Mc hδ hMc
  obtain ⟨δ', Mc', hδ', hMc', hcore⟩ := core (δ := δ) (Mc := Mc) hδ (by linarith) hc₀
  refine ⟨δ', Mc', hδ', hMc', fun M N i _ hi H hH => ?_⟩
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := hcore (side M i) (side M N) (N - (i + 1)) (prj N (i + 1)) H (fun z => (MiP.card_fib (N := N) (i := i + 1) hi z).le) hH.dle (fun y => by
    refine hfl M N i hi (fun b => ∑ e, (H b e : ℂ) * extB (n := side M i) (fun f => (y f : ℂ)) e) (extB (n := side M i) fun f => (y f : ℂ)) (HB_im (n := side M i) H y) (Qb_HH hi hH _) ((flucCoord (side M i)).1 _).1 ((flucCoord (side M i)).1 _).2.1)
  refine ⟨C, h1, h2, h3, fun B hB hB' b' => ?_, h5⟩
  have h := h4 B hB hB' b'
  rw [Complex.ofReal_pow] at h
  exact h

end

end PaperLean

#print axioms PaperLean.LitG.cExOf
