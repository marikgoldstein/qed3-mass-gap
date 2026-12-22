import PaperEnerProof
import PaperUnrProof
import PaperHeldProof
import PaperIntSumProof
import PaperAdmProof
import PaperShfProof
import PaperStepC1Proof

/-!
# T10 (iii) to (v): the energy of the tower of centres pays for the origins of the regions and for the labels (`EnLow` of `PaperThCG`)

`enLow (h1 : StartF) (h2 : LocHyp) : EnLow`. Of `LocHyp` only the last clause is used (nonvanishing region factors give admissible data), of `StartF` only the first one (the configuration of the unit lattice is admissible, with references of the sizes `Usz`).

Parts: A, towers over sets of an intermediate lattice (`tw`, `EE_under`, `En_le`); B, the hypotheses in terms of the lattices of the model (`TwH`, `tw_OK`), the energy pays for failing conditions (`orig`) and for the labels (`flr`); C, the tower of centres is a tower `fldV` with the shifts as live labels
(`tow_fld`), the energies over the disjoint sets add up (`EE_split`, `total`), the sizes `Omg` and `K Usz` are summable (`Omg_sum`, `Usz_sum`); D, violated elements, leaders and late origins give elements with a failing condition on the tower (`vl_bad`, `late`); E, at most 28 origins for one such element (`cnt`), the energy of one
step (`en_step`, `or_step`); F, the sizes from `TowBd` (`twH_of`), the labels (`bad_card`, `lab_cnt`, `flr_lab`); G, the assembly (`core`, `fam_low`); H, the constants (`nums_all`, `pk_ok`, `unit_ok`) and `enLow`.
-/

/-!
# The energy pays for the origins and for the labels (`EnLow`), part A: towers over sets of an intermediate lattice
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace EwP

noncomputable section

/-! ## casts between lattices of the same size -/

def kS {m n : ℕ} (e : m = n) (x : Si m) : Si n := e ▸ x
def kB {m n : ℕ} (e : m = n) (b : Bo m) : Bo n := (kS e b.1, b.2)
def kP {m n : ℕ} (e : m = n) (q : Pl m) : Pl n := (kS e q.1, q.2)

theorem kS_ev {m n : ℕ} (e : m = n) (x : Si m) (μ : Fin 3) : kS e (x + ev m μ) = kS e x + ev n μ := by subst e; rfl
theorem kS_bl {m n : ℕ} (e : m = n) (e' : 5 * m = 5 * n) (x : Si (5 * m)) : bl (kS e' x) = kS e (bl x) := by subst e; rfl
theorem kS_pt {m n : ℕ} (e : m = n) (e' : 5 * m = 5 * n) (y : Si m) (t : Offs) : kS e' (pt y t) = pt (kS e y) t := by subst e; rfl
theorem k_avu {m n : ℕ} (e : m = n) (e' : 5 * m = 5 * n) (U : Bo (5 * n) → Circle) (u : Bo n → Circle) (h : avuC U = u) :
    (fun b => ((u (kB e b) : Circle) : ℂ)) = avu fun b => ((U (kB e' b) : Circle) : ℂ) := by
  subst e; subst h
  funext b
  exact AvP.avuC_coe U b
theorem k_avz {m n : ℕ} (e : m = n) (e' : 5 * m = 5 * n) (Y : Yy (5 * n)) (y : Si m) :
    avz (fun b => ((Y.2 (kB e' b) : Circle) : ℂ)) (fun x => Y.1 (kS e' x)) y = avz (cl Y.2) Y.1 (kS e y) := by subst e; rfl
theorem k_covD {m n : ℕ} (e : m = n) (Y : Yy n) (b : Bo m) :
    covD (fun b => ((Y.2 (kB e b) : Circle) : ℂ)) (fun x => Y.1 (kS e x)) b = covD (cl Y.2) Y.1 (kB e b) := by subst e; rfl
theorem k_plaq {m n : ℕ} (e : m = n) (Y : Yy n) (q : Pl m) :
    plaqU (fun b => ((Y.2 (kB e b) : Circle) : ℂ)) q = plaqU (cl Y.2) (kP e q) := by subst e; rfl

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem cs (a : ℕ) : ∀ i, side (side M a) i = side M (a + i)
  | 0 => rfl
  | i + 1 => congrArg (5 * ·) (cs a i)

/-- the tower over the lattice of height `a`. -/
def tw (a m : ℕ) (y : ∀ j, Yy (side M j)) (F : ∀ j, Pl (side M j) → ℝ) : Tow (side M a) m where
  z := fun i x => (y (a + i)).1 (kS (cs a i) x)
  u := fun i b => (((y (a + i)).2 (kB (cs a i) b) : Circle) : ℂ)
  F := fun p => F (a + m) (kP (cs a m) p)

/-- the density of the energy on the finest level. -/
def dN [LamR] (e₀ x₀ : ℝ) {n : ℕ} [NeZero n] (Y : Yy n) (F : Pl n → ℝ) (q : Si n) : ℝ :=
  1 / 2 * ∑ μ : Fin 3, ‖covD (cl Y.2) Y.1 (q, μ)‖ ^ 2 + lamR * e₀ ^ 2 * (‖Y.1 q‖ ^ 2 - (x₀ / e₀) ^ 2) ^ 2 + 1 / 2 * ∑ r ∈ univ.filter (fun r : Pl n => r.1 = q), F r ^ 2

/-- the energy at a site of the height `j`, `m` steps below the finest level. -/
def EE [LamR] (e₀ x₀ : ℝ) (y : ∀ j, Yy (side M j)) (F : ∀ j, Pl (side M j) → ℝ) : (m : ℕ) → (j : ℕ) → Si (side M j) → ℝ
  | 0, j => dN e₀ x₀ (y j) (F j)
  | m + 1, j => fun q => ∑ t : Offs, EE e₀ x₀ y F m (j + 1) (pt (n := side M j) q t) + kerX (n := side M j) (y j) (y (j + 1)) q

theorem sum_blk {n : ℕ} [NeZero n] (S : Finset (Si n)) (f : Si (5 * n) → ℝ) {D : DecidablePred fun x : Si (5 * n) => bl x ∈ S} :
    ∑ x ∈ @Finset.filter _ (fun x : Si (5 * n) => bl x ∈ S) D univ, f x = ∑ y ∈ S, ∑ t : Offs, f (pt y t) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => pt p.1 p.2) (fun x => (bl x, off x)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q, t⟩ hq
    refine ScP.mem_flt.2 ⟨mem_univ _, ?_⟩
    rw [AvP.bl_pt]; exact (mem_product.1 hq).1
  · intro x hx; exact mem_product.2 ⟨(ScP.mem_flt.1 hx).2, mem_univ _⟩
  · rintro ⟨q, t⟩ _; exact Prod.ext (AvP.bl_pt q t) (AvP.off_pt q t)
  · intro x _; exact AvP.pt_bl_off x
  · intro p _; rfl

variable (e₀ x₀ : ℝ) (y : ∀ j, Yy (side M j)) (F : ∀ j, Pl (side M j) → ℝ)

/-- the energy over a set of the lattice of height `a`, `i` steps down. -/
theorem EE_under [LamR] (a : ℕ) (X : Finset (Si (side M a))) : ∀ (i k : ℕ), ∑ q ∈ X, EE e₀ x₀ y F (k + i) a q =
    ∑ x ∈ under X i, EE e₀ x₀ y F k (a + i) (kS (cs a i) x) + ∑ j ∈ range i, ∑ x ∈ under X j, kerX (n := side M (a + j)) (y (a + j)) (y (a + j + 1)) (kS (cs a j) x) := by
  intro i
  induction i with
  | zero => intro k; rw [range_zero, sum_empty]; exact (add_zero _).symm
  | succ i ih =>
    intro k
    rw [show k + (i + 1) = (k + 1) + i by omega, ih (k + 1), sum_range_succ]
    have h1 : ∑ x ∈ under X (i + 1), EE e₀ x₀ y F k (a + (i + 1)) (kS (cs a (i + 1)) x) = ∑ x ∈ under X i, ∑ t : Offs, EE e₀ x₀ y F k (a + i + 1) (pt (n := side M (a + i)) (kS (cs a i) x) t) := by
      refine (sum_blk (n := side (side M a) i) (under X i) fun x => EE e₀ x₀ y F k (a + (i + 1)) (kS (cs a (i + 1)) x)).trans ?_
      refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
      exact congrArg (EE e₀ x₀ y F k (a + (i + 1))) (kS_pt (cs a i) (cs a (i + 1)) x t)
    have h2 : ∑ x ∈ under X i, EE e₀ x₀ y F (k + 1) (a + i) (kS (cs a i) x) = ∑ x ∈ under X i, ∑ t : Offs, EE e₀ x₀ y F k (a + i + 1) (pt (n := side M (a + i)) (kS (cs a i) x) t) +
        ∑ x ∈ under X i, kerX (n := side M (a + i)) (y (a + i)) (y (a + i + 1)) (kS (cs a i) x) := sum_add_distrib
    rw [h1, h2]
    ring

/-- bonds and plaquettes of a set by their first corner. -/
theorem sum_bonds {n : ℕ} [NeZero n] (S : Finset (Si n)) (f : Bo n → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ bondsIn S, f b ≤ ∑ x ∈ S, ∑ μ : Fin 3, f (x, μ) := by
  rw [← sum_product']
  exact sum_le_sum_of_subset_of_nonneg (fun b hb => mem_product.2 ⟨(ScP.mem_flt.1 hb).2.1, mem_univ _⟩) fun b _ _ => hf b

theorem sum_plaqs {n : ℕ} [NeZero n] (S : Finset (Si n)) (f : Pl n → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ plaqsIn S, f b ≤ ∑ x ∈ S, ∑ r ∈ univ.filter (fun r : Pl n => r.1 = x), f r := by
  rw [← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg (fun b hb => mem_biUnion.2 ⟨b.1, (ScP.mem_flt.1 hb).2.1, ScP.mem_flt.2 ⟨mem_univ _, rfl⟩⟩) fun b _ _ => hf b
  · intro x _ x' _ hn
    exact disjoint_left.2 fun r h1 h2 => hn ((ScP.mem_flt.1 h1).2.symm.trans (ScP.mem_flt.1 h2).2)

theorem k_dN [LamR] {m n : ℕ} [NeZero m] [NeZero n] (e : m = n) (Y : Yy n) (F : Pl n → ℝ) (x : Si m) : dN e₀ x₀ Y F (kS e x) =
    1 / 2 * ∑ μ : Fin 3, ‖covD (fun b => ((Y.2 (kB e b) : Circle) : ℂ)) (fun x => Y.1 (kS e x)) (x, μ)‖ ^ 2 + lamR * e₀ ^ 2 * (‖Y.1 (kS e x)‖ ^ 2 - (x₀ / e₀) ^ 2) ^ 2 +
      1 / 2 * ∑ r ∈ univ.filter (fun r : Pl m => r.1 = x), F (kP e r) ^ 2 := by
  subst e
  unfold dN
  congr! 2

/-- **`lamLo` times the energy of the tower over `X`** (`Tow.En`, whose potential has the coefficient `e²/8`) is at most the sum of the energies of the sites of `X` (whose potential has the coefficient `lamR e²`). -/
theorem En_le [LamR] (a m : ℕ) (X : Finset (Si (side M a))) {e ρ : ℝ} (h1 : e ^ 2 / 5 ^ m = e₀ ^ 2) (h2 : ρ ^ 2 / 5 ^ m = (x₀ / e₀) ^ 2) : lamLo * (tw a m y F).En e ρ X ≤ ∑ q ∈ X, EE e₀ x₀ y F m a q := by
  have h3 := EE_under e₀ x₀ y F a X m 0
  rw [Nat.zero_add] at h3
  rw [h3]
  have h4 : (tw a m y F).Ker X = ∑ j ∈ range m, ∑ x ∈ under X j, kerX (n := side M (a + j)) (y (a + j)) (y (a + j + 1)) (kS (cs a j) x) := by
    unfold Tow.Ker
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
    unfold Tow.g kerX
    exact congrArg (fun z : ℂ => ‖(y (a + j)).1 (kS (cs a j) x) - z‖ ^ 2) (k_avz (cs a j) (cs a (j + 1)) (y (a + j + 1)) x)
  have h5 : ∑ x ∈ under X m, EE e₀ x₀ y F 0 (a + m) (kS (cs a m) x) = 1 / 2 * ∑ x ∈ under X m, ∑ μ : Fin 3, ‖covD ((tw a m y F).u m) ((tw a m y F).z m) (x, μ)‖ ^ 2 + 8 * lamR * (tw a m y F).Pot e ρ X +
      1 / 2 * ∑ x ∈ under X m, ∑ r ∈ univ.filter (fun r : Pl (side (side M a) m) => r.1 = x), (tw a m y F).F r ^ 2 := by
    have e8 : ∀ s : ℝ, 8 * lamR * (e₀ ^ 2 / 8 * s) = lamR * e₀ ^ 2 * s := fun s => by ring
    unfold Tow.Pot
    rw [h1, h2, e8, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => k_dN e₀ x₀ (cs a m) (y (a + m)) (F (a + m)) x
  rw [h5, ← h4]
  have h6 := sum_bonds (under X m) (fun b => ‖covD ((tw a m y F).u m) ((tw a m y F).z m) b‖ ^ 2) fun _ => by positivity
  have h7 := sum_plaqs (under X m) (fun b => (tw a m y F).F b ^ 2) fun _ => by positivity
  have k1 : lamLo * (tw a m y F).Kin X ≤ (tw a m y F).Kin X := mul_le_of_le_one_left (EnP.Kin_nonneg _ X) lamLo_le_one
  have k2 : lamLo * (tw a m y F).Pot e ρ X ≤ 8 * lamR * (tw a m y F).Pot e ρ X := mul_le_mul_of_nonneg_right lamLo_le (EnP.Pot_nonneg _ e ρ X)
  have k3 : lamLo * (tw a m y F).Cur X ≤ (tw a m y F).Cur X := mul_le_of_le_one_left (EnP.Cur_nonneg _ X) lamLo_le_one
  have k4 : lamLo * (tw a m y F).Ker X ≤ (tw a m y F).Ker X := mul_le_of_le_one_left (EnP.Ker_nonneg _ X) lamLo_le_one
  have k5 : (tw a m y F).Kin X = 1 / 2 * ∑ b ∈ bondsIn (under X m), ‖covD ((tw a m y F).u m) ((tw a m y F).z m) b‖ ^ 2 := rfl
  have k6 : (tw a m y F).Cur X = 1 / 2 * ∑ p ∈ plaqsIn (under X m), (tw a m y F).F p ^ 2 := rfl
  have k7 : lamLo * (tw a m y F).En e ρ X = lamLo * (tw a m y F).Kin X + lamLo * (tw a m y F).Pot e ρ X + lamLo * (tw a m y F).Cur X + lamLo * (tw a m y F).Ker X := by unfold Tow.En; ring
  rw [k7]
  linarith

end

end EwP
end PaperLean

/-!
# Part B: the hypotheses of the towers in terms of the lattices of the model; origins and floor
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace EwP

noncomputable section

variable {M N : ℕ} [NeZero M]

/-- a tower of configurations of all heights with removed sets `R` and held sets `H`: averages; plaquettes and fields at the sites that are not held; the curvature `F` of the finest level is the principal one there. -/
structure TwH (p : Par M N) (y : ∀ j, Yy (side M j)) (F : ∀ j, Pl (side M j) → ℝ) (R : ∀ j, Finset (Si (side M j))) (H : ∀ j, Finset (Si (side M (j + 1)))) (Om ph : ℕ → ℝ) : Prop where
  e0 : 0 < p.e₀
  x0 : 0 < p.x₀
  av : ∀ j, j < N → avuC (n := side M j) (y (j + 1)).2 = (y j).2
  bk : ∀ j, j < N → ∀ x : Si (side M (j + 1)), bl (n := side M j) x ∉ R j → x ∉ H j
  hr : ∀ j, j < N → R (j + 1) ⊆ H j
  Om0 : ∀ j, 0 ≤ Om j
  ph0 : ∀ j, 0 ≤ ph j
  pl : ∀ j, j < N → ∀ q : Pl (side M (j + 1)), (q.1 : Si (side M (j + 1))) ∉ H j → |Complex.arg (plaqU (cl (y (j + 1)).2) q)| ≤ Om (j + 1)
  fl : ∀ j, j < N → ∀ x : Si (side M (j + 1)), x ∉ H j → p.eh (j + 1) * ‖(y (j + 1)).1 x‖ ≤ ph (j + 1)
  cv : ∀ j, j + 1 = N → ∀ q : Pl (side M (j + 1)), (q.1 : Si (side M (j + 1))) ∉ H j → F (j + 1) q = Complex.arg (plaqU (cl (y (j + 1)).2) q) / p.e₀
  Om_sum : ∀ a m, a + m = N → ∑ i ∈ Icc 1 m, Om (a + i) ≤ 1 / 100
  ph_sum : ∀ a m, a + m = N → ∑ i ∈ Icc 1 m, ph (a + i) ≤ 1 / 80

variable {p : Par M N} {y : ∀ j, Yy (side M j)} {F : ∀ j, Pl (side M j) → ℝ} {R : ∀ j, Finset (Si (side M j))} {H : ∀ j, Finset (Si (side M (j + 1)))} {Om ph : ℕ → ℝ}

theorem und_R (T : TwH p y F R H Om ph) {a m : ℕ} (hm : a + m = N) {X : Finset (Si (side M a))} (hX : ∀ x ∈ X, x ∉ R a) : ∀ i, i ≤ m →
    (∀ x ∈ under X i, kS (cs a i) x ∉ R (a + i)) ∧ ∀ j, i = j + 1 → ∀ x : Si (side (side M a) (j + 1)), x ∈ under X (j + 1) → (kS (cs a (j + 1)) x : Si (side M (a + j + 1))) ∉ H (a + j) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨fun x hx => hX x hx, fun j hj => absurd hj (by omega)⟩
  | succ i ih =>
    intro hi
    have h1 : ∀ x : Si (side (side M a) (i + 1)), x ∈ under X (i + 1) → (kS (cs a (i + 1)) x : Si (side M (a + i + 1))) ∉ H (a + i) := fun x hx => by
      refine T.bk (a + i) (by omega) _ ?_
      have h2 : bl (n := side M (a + i)) (kS (cs a (i + 1)) x) = kS (cs a i) (bl (n := side (side M a) i) x) := kS_bl (cs a i) (cs a (i + 1)) x
      intro h
      exact (ih (by omega)).1 _ (ScP.mem_flt.1 hx).2 ((congrArg (fun z => z ∈ R (a + i)) h2).mp h)
    refine ⟨fun x hx h => h1 x hx (T.hr (a + i) (by omega) h), fun j hj => ?_⟩
    obtain rfl : i = j := by omega
    exact h1

theorem eh_add (p : Par M N) {a i : ℕ} (h : a + i ≤ N) : p.eh a / Real.sqrt 5 ^ i = p.eh (a + i) := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  unfold Par.eh
  rw [show N - a = (N - (a + i)) + i by omega, pow_add]
  field_simp

theorem eh_top' (p : Par M N) : p.eh N = p.e₀ := by unfold Par.eh; rw [Nat.sub_self, pow_zero, mul_one]

theorem tw_OK (T : TwH p y F R H Om ph) {a m : ℕ} (hm : a + m = N) {X : Finset (Si (side M a))} (hX : ∀ x ∈ X, x ∉ R a) :
    (tw a m y F).OK (p.eh a) (p.xh a / p.eh a) (fun i => Om (a + i)) (fun i => ph (a + i)) X := by
  have he : 0 < p.eh a := by have := T.e0; unfold Par.eh; positivity
  have hx : 0 < p.xh a := by have := T.x0; unfold Par.xh; positivity
  refine ⟨he, div_pos hx he, fun b => Circle.norm_coe _, fun i hi => ?_, fun i => T.Om0 _, fun i => T.ph0 _, fun i h1 hi q hq => ?_, T.Om_sum a m hm, fun h1 q hq => ?_, fun i h1 hi x hx => ?_, T.ph_sum a m hm⟩
  · exact k_avu (cs a i) (cs a (i + 1)) (y (a + i + 1)).2 (y (a + i)).2 (T.av (a + i) (by omega))
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h2 := (und_R T hm hX (j + 1) hi).2 j rfl q.1 (ScP.mem_flt.1 hq).2.1
    have h3 := T.pl (a + j) (by omega) (kP (cs a (j + 1)) q) h2
    refine le_trans (le_of_eq ?_) h3
    exact congrArg (fun z : ℂ => |Complex.arg z|) (k_plaq (cs a (j + 1)) (y (a + j + 1)) q)
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h2 := (und_R T hm hX (j + 1) le_rfl).2 j rfl q.1 (ScP.mem_flt.1 hq).2.1
    have h3 := T.cv (a + j) (by omega) (kP (cs a (j + 1)) q) h2
    refine h3.trans ?_
    rw [eh_add p (by omega), hm, eh_top']
    exact congrArg (fun z : ℂ => Complex.arg z / p.e₀) (k_plaq (cs a (j + 1)) (y (a + j + 1)) q).symm
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h2 := (und_R T hm hX (j + 1) hi).2 j rfl x hx
    have h3 := T.fl (a + j) (by omega) _ h2
    rw [eh_add p (by omega)]
    exact h3

theorem nums_top (p : Par M N) (h0 : 0 < p.e₀) {a m : ℕ} (hm : a + m = N) : (p.eh a) ^ 2 / 5 ^ m = p.e₀ ^ 2 ∧ (p.xh a / p.eh a) ^ 2 / 5 ^ m = (p.x₀ / p.e₀) ^ 2 := by
  have h5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h6 : (Real.sqrt 5 ^ m) ^ 2 = 5 ^ m := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  unfold Par.eh Par.xh
  rw [show N - a = m by omega]
  constructor
  · rw [mul_pow, h6]; field_simp
  · rw [div_pow, mul_pow, mul_pow, h6]; field_simp

/-- **the energy pays for the origins** in a set of the lattice of height `a`. -/
theorem orig [LamR] (T : TwH p y F R H Om ph) {a m : ℕ} (hm : a + m = N) {X : Finset (Si (side M a))} (hX : ∀ x ∈ X, x ∉ R a) {t : ℝ} (h1 : 15 ≤ t) (h2 : t ≤ 1 / (10 ^ 4 * p.eh a)) (h3 : p.xh a ≤ 1)
    (Sx : Finset (Si (side M a))) (Sb : Finset (Bo (side M a))) (Sp : Finset (Pl (side M a))) (hx : Sx ⊆ X) (hb : Sb ⊆ bondsIn X) (hp : Sp ⊆ plaqsIn X) (cx : ∀ x ∈ Sx, ¬ p.cndX a t (y a) x) (cb : ∀ b ∈ Sb, ¬ cndB t (y a) b)
    (cp : ∀ q ∈ Sp, t < |if a = N then F a q else Complex.arg (plaqU (cl (y a).2) q) / p.eh a|) :
    lamLo * (15 / 1000) * t ^ 2 * ((Sx.card : ℝ) + Sb.card + Sp.card) ≤ ∑ q ∈ X, EE p.e₀ p.x₀ y F m a q := by
  have he : 0 < p.eh a := by have := T.e0; unfold Par.eh; positivity
  have hr : p.eh a * (p.xh a / p.eh a) = p.xh a := mul_div_cancel₀ _ he.ne'
  have hn := nums_top p T.e0 hm
  suffices hlow : 15 / 1000 * t ^ 2 * ((Sx.card : ℝ) + Sb.card + Sp.card) ≤ (tw a m y F).En (p.eh a) (p.xh a / p.eh a) X by
    calc lamLo * (15 / 1000) * t ^ 2 * ((Sx.card : ℝ) + Sb.card + Sp.card) = lamLo * (15 / 1000 * t ^ 2 * ((Sx.card : ℝ) + Sb.card + Sp.card)) := by ring
      _ ≤ lamLo * (tw a m y F).En (p.eh a) (p.xh a / p.eh a) X := mul_le_mul_of_nonneg_left hlow lamLo_pos.le
      _ ≤ _ := En_le p.e₀ p.x₀ y F a m X hn.1 hn.2
  refine energyOrigins (side M a) m (tw a m y F) (p.eh a) (p.xh a / p.eh a) _ _ X (tw_OK T hm hX) t h1 h2 (by rw [hr]; exact h3) Sx Sb Sp hx hb hp (fun x hx => ?_) (fun b hb => ?_) (fun q hq => ?_)
  · have h4 := cx x hx
    unfold Par.cndX at h4
    rw [hr]
    split_ifs at h4 ⊢ with h5
    · exact le_trans (by linarith) (not_le.1 h4).le
    · exact le_trans (by linarith) (not_le.1 h4).le
  · have h4 := not_le.1 (cb b hb)
    exact le_trans (by linarith) h4.le
  · have h4 := cp q hq
    refine le_trans (by linarith : 9 / 10 * t ≤ t) (h4.le.trans (le_of_eq ?_))
    cases m with
    | zero => rw [if_pos (by omega)]; rfl
    | succ m => rw [if_neg (by omega)]; rfl

/-- **the floor of the energy in the labels** over a set of the unit lattice. -/
theorem flr [LamR] (T : TwH p y F R H Om ph) {X : Finset (Si (side M 0))} (hX : ∀ x ∈ X, x ∉ R 0) (h3 : p.xh 0 ≤ 1 / 20) {Pw : ℝ} (h4 : 0 < Pw) (h5 : Pw ≤ p.xh 0 / (3 * p.eh 0)) :
    lamLo * p.xh 0 ^ 2 / 300 * (∑ x ∈ X, (‖(y 0).1 x‖ - p.xh 0 / p.eh 0) ^ 2 +
      ∑ b ∈ (bondsIn X).filter (fun b : Bo (side M 0) => (y 0).1 b.1 ≠ 0 ∧ (y 0).1 (b.1 + ev _ b.2) ≠ 0), min (bondLab (p.eh 0) (cl (y 0).2) (y 0).1 b ^ 2) (Pw ^ 2)) ≤ ∑ q ∈ X, EE p.e₀ p.x₀ y F N 0 q := by
  have he : 0 < p.eh 0 := by have := T.e0; unfold Par.eh; positivity
  have hr : p.eh 0 * (p.xh 0 / p.eh 0) = p.xh 0 := mul_div_cancel₀ _ he.ne'
  have hn := nums_top p T.e0 (Nat.zero_add N)
  have h6 := energyFloor (side M 0) N (tw 0 N y F) (p.eh 0) (p.xh 0 / p.eh 0) _ _ X (tw_OK T (Nat.zero_add N) hX) (by rw [hr]; exact h3) Pw h4 (by rw [hr]; exact h5)
  rw [hr] at h6
  have h7 := (mul_le_mul_of_nonneg_left h6 lamLo_pos.le).trans (En_le p.e₀ p.x₀ y F 0 N X hn.1 hn.2)
  rw [← mul_assoc, ← mul_div_assoc] at h7
  exact h7

end

end EwP
end PaperLean

/-!
# Part C: the tower of centres as a tower of a family; the energies over the disjoint sets add up; the sums of the sizes
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace EwP

noncomputable section

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (σ : Fam g) (W : Wd M) (y₀ : Yy (side M 0))

/-- the shifts along the tower as live labels. -/
def sv [LamR] (i : ℕ) : Lb (side M i) → ℝ := fun u => P.shf i σ (P.tow σ W y₀ i) W u + (0 : Lb (side M i) → ℝ) u

theorem tow_fld [LamR] : ∀ i, P.tow σ W y₀ i = P.fldV σ W y₀ (sv P σ W y₀) i
  | 0 => rfl
  | i + 1 => by
    show P.cn i σ (P.tow σ W y₀ i) W (sv P σ W y₀ i) = P.cn i σ (P.fldV σ W y₀ (sv P σ W y₀) i) W (sv P σ W y₀ i)
    rw [← tow_fld i]

theorem tow_av [LamR] (i : ℕ) : avuC (n := side M i) (P.tow σ W y₀ (i + 1)).2 = (P.tow σ W y₀ i).2 := AvP.avuC_fib (n := side M i) _ _

/-- the energies of the sites outside `R_0` and of the sites that are held but not removed are the energy of the finest level and the kernels. -/
theorem EE_split [LamR] (e₀ x₀ : ℝ) (y : ∀ j, Yy (side M j)) (F : ∀ j, Pl (side M j) → ℝ) : ∀ (n h : ℕ), h + n = g.N →
    ∑ q ∈ univ \ RR σ h, EE e₀ x₀ y F n h q + ∑ i ∈ Ico h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), EE e₀ x₀ y F (g.N - (i + 1)) (i + 1) q =
      ∑ q ∈ univ \ RR σ g.N, EE e₀ x₀ y F 0 g.N q + ∑ i ∈ Ico h g.N, ∑ y₁ ∈ univ \ RR σ i, kerX (n := side M i) (y i) (y (i + 1)) y₁ := by
  intro n
  induction n with
  | zero =>
    intro h hn
    have e : h = g.N := by omega
    subst e
    simp
  | succ n ih =>
    intro h hn
    have hh : h < g.N := by omega
    have h1 := ih (h + 1) (by omega)
    have h2 := UnR.sum_split σ hh fun x => EE e₀ x₀ y F n (h + 1) x
    have h3 : ∑ q ∈ univ \ RR σ h, EE e₀ x₀ y F (n + 1) h q = ∑ q ∈ univ \ RR σ h, ∑ t : Offs, EE e₀ x₀ y F n (h + 1) (pt (n := side M h) q t) + ∑ q ∈ univ \ RR σ h, kerX (n := side M h) (y h) (y (h + 1)) q := sum_add_distrib
    have h4 : g.N - (h + 1) = n := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hh, Finset.sum_eq_sum_Ico_succ_bot hh, h3, h4]
    linarith

end

section Top
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n : ℕ} {σ : Fam g} {w : ∀ c : ↥σ, HV n c.1} {y₀ : Yy (side M 0)} {v : ∀ i, Lb (side M i) → ℝ}

/-- the true curvature of the finest level as a family over all heights. -/
def FF' [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) (v : ∀ i, Lb (side M i) → ℝ) : ∀ j, Pl (side M j) → ℝ :=
  fun j => if h : j = n + 1 then h ▸ (TsP.Fm P y₀ v w : Pl (side M (n + 1)) → ℝ) else fun _ => 0

theorem FF_top [LamR] : FF' P n σ w y₀ v (n + 1) = TsP.Fm P y₀ v w := dif_pos rfl

/-- the energy of the finest level with the true curvature. -/
theorem top_en [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) :
    ∑ x ∈ univ \ RR σ (n + 1), dN P.p.e₀ P.p.x₀ (P.fldV σ (glu n σ w) y₀ v (n + 1)) (FF' P n σ w y₀ v (n + 1)) x =
      ∑ q ∈ univ \ RR σ (n + 1), (P.topF (n + 1)).mS σ (P.fldV σ (glu n σ w) y₀ v (n + 1)) (glu n σ w) q + 1 / 2 * ∑ c : ↥σ, ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 y₀ (w c) q ^ 2 - P.fpr n c.1 y₀ (w c) q ^ 2) := by
  have h0 := TsP.energy (P := P) (w := w) (y := y₀) (v := v) hσ hh he
  have h1 : ∑ x, TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ v w) (TsP.Fm P y₀ v w) x = ∑ x ∈ univ \ TsP.RT n σ, TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ v w) (TsP.Fm P y₀ v w) x + ∑ x ∈ TsP.RT n σ, TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ v w) (TsP.Fm P y₀ v w) x :=
    (sum_sdiff (subset_univ (TsP.RT n σ))).symm
  have h2 : ∑ x ∈ TsP.RT n σ, TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ v w) (TsP.Fm P y₀ v w) x = ∑ c : ↥σ, ∑ x ∈ RR {c.1} (n + 1), TsP.Sx (m := 5 * side M n) P.p.e₀ P.p.x₀ P.μ₀ (P.fldC n c.1 y₀ (w c) (n + 1)) (P.ftr n c.1 y₀ (w c)) x := by
    refine TsP.sum_fam (univ : Finset ↥σ) (fun x => ?_) (fun c _ c' _ hn x a1 a2 => ?_) fun c _ x hx => TsP.Sx_held hσ hh he c hx
    · show x ∈ RR σ (n + 1) ↔ _
      rw [GeP.RR_union hσ (Nat.succ_le_of_lt hh)]; exact FsP.sub_fam
    · exact FsP.HO_disj hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e)) (UnR.RR_sub_HO _ n a1) (UnR.RR_sub_HO _ n a2)
  rw [sum_add_distrib, ← mul_sum] at h0
  have h3 : ∀ x : Si (5 * side M n), TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ v w) (TsP.Fm P y₀ v w) x = dN P.p.e₀ P.p.x₀ (TsP.Yt P y₀ v w) (TsP.Fm P y₀ v w) x + P.μ₀ * (P.p.e₀ ^ 2 * ‖(TsP.Yt P y₀ v w).1 x‖ ^ 2 - P.p.x₀ ^ 2) := fun x => rfl
  have h4 : ∀ x : Si (5 * side M n), TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ v w) (TsP.fp P y₀ v w) x = (P.topF (n + 1)).mS σ (P.fldV σ (glu n σ w) y₀ v (n + 1)) (glu n σ w) x + P.μ₀ * (P.p.e₀ ^ 2 * ‖(TsP.Yt P y₀ v w).1 x‖ ^ 2 - P.p.x₀ ^ 2) := fun x => TsP.Sx_top x
  rw [sum_congr (s₁ := univ \ TsP.RT n σ) rfl fun x _ => h3 x, sum_add_distrib] at h1
  have h7 : ∑ x ∈ univ \ TsP.RT n σ, TsP.Sx P.p.e₀ P.p.x₀ P.μ₀ (TsP.Yt P y₀ v w) (TsP.fp P y₀ v w) x = ∑ x ∈ univ \ TsP.RT n σ, (P.topF (n + 1)).mS σ (P.fldV σ (glu n σ w) y₀ v (n + 1)) (glu n σ w) x +
      ∑ x ∈ univ \ TsP.RT n σ, P.μ₀ * (P.p.e₀ ^ 2 * ‖(TsP.Yt P y₀ v w).1 x‖ ^ 2 - P.p.x₀ ^ 2) := (sum_congr rfl fun x _ => h4 x).trans sum_add_distrib
  rw [h7] at h0
  have h5 : ∑ x ∈ univ \ TsP.RT n σ, dN P.p.e₀ P.p.x₀ (TsP.Yt P y₀ v w) (TsP.Fm P y₀ v w) x = ∑ q ∈ univ \ TsP.RT n σ, (P.topF (n + 1)).mS σ (P.fldV σ (glu n σ w) y₀ v (n + 1)) (glu n σ w) q + 1 / 2 * ∑ c : ↥σ, ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 y₀ (w c) q ^ 2 - P.fpr n c.1 y₀ (w c) q ^ 2) := by linarith
  rw [FF_top]
  have h6 : (univ \ RR σ (n + 1) : Finset (Si (side M (n + 1)))) = univ \ TsP.RT n σ := Finset.ext fun _ => mem_sdiff.trans mem_sdiff.symm
  rw [h6]
  exact h5

/-- **the energies over the disjoint sets**: over the live sites of the unit lattice, and in every step over the sites that are held but not removed. -/
theorem total [LamR] (hσ : IsFam g σ) (hN : g.N = n + 1) (he : 0 < P.p.e₀) : let y := P.tow σ (glu n σ w) y₀
    let F := FF' P n σ w y₀ (sv P σ (glu n σ w) y₀)
    ∑ q ∈ univ \ RR σ 0, EE P.p.e₀ P.p.x₀ y F g.N 0 q + ∑ h ∈ range g.N, ∑ q ∈ HO σ h \ RR σ (h + 1), EE P.p.e₀ P.p.x₀ y F (g.N - (h + 1)) (h + 1) q =
      P.Etw σ (glu n σ w) y₀ + 1 / 2 * ∑ c : ↥σ, ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 y₀ (w c) q ^ 2 - P.fpr n c.1 y₀ (w c) q ^ 2) := by
  intro y F
  have h1 := EE_split σ P.p.e₀ P.p.x₀ y F g.N 0 (Nat.zero_add _)
  have h2 : ∀ k, k = n + 1 → ∑ q ∈ univ \ RR σ k, EE P.p.e₀ P.p.x₀ y F 0 k q = ∑ q ∈ univ \ RR σ k, (P.topF k).mS σ (y k) (glu n σ w) q + 1 / 2 * ∑ c : ↥σ, ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 y₀ (w c) q ^ 2 - P.fpr n c.1 y₀ (w c) q ^ 2) := by
    rintro k rfl
    have h3 := top_en (P := P) (w := w) (y₀ := y₀) (v := sv P σ (glu n σ w) y₀) hσ (show n < g.N by omega) he
    have h4 : y (n + 1) = P.fldV σ (glu n σ w) y₀ (sv P σ (glu n σ w) y₀) (n + 1) := tow_fld P σ (glu n σ w) y₀ (n + 1)
    rw [← h4] at h3
    exact h3
  have h5 : P.Fh g.N = P.topF g.N := by unfold RPar.Fh; rw [Nat.sub_self]; rfl
  rw [Finset.range_eq_Ico, h1, h2 g.N hN]
  unfold RPar.Etw
  rw [h5, Finset.range_eq_Ico]
  ring

end Top

/-! ## the sizes along the tower are summable -/

section Sums
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η : ℝ}

theorem geo_sum (m : ℕ) : ∑ i ∈ Icc 1 m, (9 / 10 : ℝ) ^ i ≤ 9 := by
  have h : ∀ m : ℕ, ∑ i ∈ Icc 1 m, (9 / 10 : ℝ) ^ i = 9 - 9 * (9 / 10 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; ring
  rw [h]
  have : (0 : ℝ) < (9 / 10 : ℝ) ^ m := by positivity
  linarith

theorem E4_le (H : P.Good A K cR 1) (a : ℕ) : ∀ i, a + i ≤ g.N → Real.exp (-(P.LL (a + i) / 4)) ≤ (9 / 10) ^ i
  | 0, h => by
    rw [pow_zero, Nat.add_zero, Real.exp_le_one_iff]
    have := GeP.LL_ge H (show a ≤ g.N by omega)
    linarith
  | i + 1, h => by
    have h1 := E4_le H a i (by omega)
    have h2 := C1P.LL_next H (show a + i < g.N by omega)
    have h3 := C1P.log5.1
    have h4 : Real.exp (-(1 / 8 : ℝ)) ≤ 9 / 10 := by
      rw [Real.exp_neg]
      have := Real.add_one_le_exp (1 / 8 : ℝ)
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 10 / 9) (by linarith)).trans (by norm_num)
    have h5 : P.LL (a + (i + 1)) = P.LL (a + i) + Real.log 5 / 2 := h2
    calc Real.exp (-(P.LL (a + (i + 1)) / 4)) ≤ Real.exp (-(P.LL (a + i) / 4)) * Real.exp (-(1 / 8 : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ (9 / 10) ^ i * (9 / 10) := mul_le_mul h1 h4 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

theorem small9 (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) {i : ℕ} (hi : i ≤ g.N) : P.LL i ^ 9 * Real.exp (-(P.LL i / 4)) ≤ η :=
  le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (ScP.LL_one H h0 h1 hi) (by norm_num)) (Real.exp_pos _).le) (H.small i hi)

theorem Omg_le (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) (hK : 1 ≤ K) (hN : 1 ≤ g.N) {i : ℕ} (hi : i ≤ g.N) : P.Omg K i ≤ 4 * K ^ 7 * η * Real.exp (-(P.LL i / 4)) := by
  have hG1 : P.Good A K cR 1 := TyR.Good_mono h0 h1 H
  have hL := ScP.LL_one H h0 h1 hi
  have h2 := C1P.rh_hi hG1 (by linarith) hN hi
  have h3 := small9 H h0 h1 hi
  have h4 : P.p.eh i ≤ Real.exp (-(P.LL i / 4)) * Real.exp (-(P.LL i / 4)) := by
    rw [ScP.eh_exp H i, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h5 := (ScP.eh_pos H i).le
  have h6 := (Real.exp_pos (-(P.LL i / 4))).le
  unfold RPar.Omg RPar.pk
  calc K ^ 6 * (P.rh i : ℝ) * P.p.eh i * P.LL i ^ 8 ≤ K ^ 6 * (4 * K * P.LL i) * (Real.exp (-(P.LL i / 4)) * Real.exp (-(P.LL i / 4))) * P.LL i ^ 8 := by gcongr
    _ = 4 * K ^ 7 * (P.LL i ^ 9 * Real.exp (-(P.LL i / 4))) * Real.exp (-(P.LL i / 4)) := by ring
    _ ≤ _ := by gcongr

theorem Usz_le (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1) (hK : 1 ≤ K) (hN : 1 ≤ g.N) {i : ℕ} (hi : i ≤ g.N) : K * P.Usz K i ≤ K ^ 7 * P.p.xh i + 4 * K ^ 8 * η * Real.exp (-(P.LL i / 4)) := by
  have hG1 : P.Good A K cR 1 := TyR.Good_mono h0 h1 H
  have hL := ScP.LL_one H h0 h1 hi
  have h2 := C1P.rh_hi hG1 (by linarith) hN hi
  have h3 := small9 H h0 h1 hi
  have h4 : Real.sqrt (P.p.eh i) = Real.exp (-(P.LL i / 4)) * Real.exp (-(P.LL i / 4)) := by
    rw [← Real.exp_add, ScP.eh_exp H i, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; congr 1; ring
  have h6 := (Real.exp_pos (-(P.LL i / 4))).le
  unfold RPar.Usz RPar.pk
  rw [h4]
  have h7 : (P.rh i : ℝ) * (Real.exp (-(P.LL i / 4)) * Real.exp (-(P.LL i / 4))) * P.LL i ^ 8 ≤ 4 * K * η * Real.exp (-(P.LL i / 4)) := by
    calc _ ≤ (4 * K * P.LL i) * (Real.exp (-(P.LL i / 4)) * Real.exp (-(P.LL i / 4))) * P.LL i ^ 8 := by gcongr
      _ = 4 * K * (P.LL i ^ 9 * Real.exp (-(P.LL i / 4))) * Real.exp (-(P.LL i / 4)) := by ring
      _ ≤ _ := by gcongr
  have h8 : 0 < K ^ 7 := by positivity
  calc K * (K ^ 6 * (P.p.xh i + (P.rh i : ℝ) * (Real.exp (-(P.LL i / 4)) * Real.exp (-(P.LL i / 4))) * P.LL i ^ 8)) = K ^ 7 * P.p.xh i + K ^ 7 * ((P.rh i : ℝ) * (Real.exp (-(P.LL i / 4)) * Real.exp (-(P.LL i / 4))) * P.LL i ^ 8) := by ring
    _ ≤ K ^ 7 * P.p.xh i + K ^ 7 * (4 * K * η * Real.exp (-(P.LL i / 4))) := by gcongr
    _ = _ := by ring

theorem xh_le (H : P.Good A K cR η) {a i : ℕ} (h : a + i ≤ g.N) : P.p.xh (a + i) ≤ η * (9 / 10) ^ i := by
  have hx := H.x_pos
  have h1 := H.x_le
  have h2 : P.p.xh (a + i) * 5 ^ (a + i) = P.p.xh 0 := by
    unfold Par.xh; rw [mul_assoc, ← pow_add]; congr 2; omega
  have h3 : 0 ≤ P.p.xh (a + i) := by unfold Par.xh; positivity
  have h4 : (1 : ℝ) ≤ (9 / 10) ^ i * 5 ^ (a + i) := by
    have b1 : (1 : ℝ) ≤ (9 / 10 * 5 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have b2 : (1 : ℝ) ≤ 5 ^ a := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (9 / 10 * 5 : ℝ) ^ i * 5 ^ a := mul_le_mul b1 b2 (by norm_num) (by positivity)
      _ = _ := by rw [mul_pow, pow_add]; ring
  calc P.p.xh (a + i) = P.p.xh (a + i) * 1 := (mul_one _).symm
    _ ≤ P.p.xh (a + i) * ((9 / 10) ^ i * 5 ^ (a + i)) := mul_le_mul_of_nonneg_left h4 h3
    _ = P.p.xh 0 * (9 / 10) ^ i := by rw [← h2]; ring
    _ ≤ _ := by gcongr

theorem Omg_sum (H : P.Good A K cR η) (h0 : 0 < η) (hK : 1 ≤ K) (h1 : η ≤ 1 / (10 ^ 4 * K ^ 8)) (hN : 1 ≤ g.N) (a m : ℕ) (hm : a + m = g.N) : ∑ i ∈ Icc 1 m, P.Omg K (a + i) ≤ 1 / 100 := by
  have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK
  have hη : η * (10 ^ 4 * K ^ 8) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
  have h1' : η ≤ 1 := by nlinarith
  have hG1 : P.Good A K cR 1 := TyR.Good_mono h0 h1' H
  have hK7 : K ^ 7 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
  calc ∑ i ∈ Icc 1 m, P.Omg K (a + i) ≤ ∑ i ∈ Icc 1 m, 4 * K ^ 7 * η * (9 / 10) ^ i := sum_le_sum fun i hi => by
        have hi' := mem_Icc.1 hi
        exact (Omg_le H h0 h1' hK hN (show a + i ≤ g.N by omega)).trans (mul_le_mul_of_nonneg_left (E4_le hG1 a i (by omega)) (by positivity))
    _ = 4 * K ^ 7 * η * ∑ i ∈ Icc 1 m, (9 / 10 : ℝ) ^ i := (mul_sum _ _ _).symm
    _ ≤ 4 * K ^ 7 * η * 9 := mul_le_mul_of_nonneg_left (geo_sum m) (by positivity)
    _ ≤ 1 / 100 := by nlinarith

theorem Usz_sum (H : P.Good A K cR η) (h0 : 0 < η) (hK : 1 ≤ K) (h1 : η ≤ 1 / (10 ^ 4 * K ^ 8)) (hN : 1 ≤ g.N) (a m : ℕ) (hm : a + m = g.N) : ∑ i ∈ Icc 1 m, K * P.Usz K (a + i) ≤ 1 / 80 := by
  have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK
  have hη : η * (10 ^ 4 * K ^ 8) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
  have h1' : η ≤ 1 := by nlinarith
  have hG1 : P.Good A K cR 1 := TyR.Good_mono h0 h1' H
  have hK7 : K ^ 7 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
  calc ∑ i ∈ Icc 1 m, K * P.Usz K (a + i) ≤ ∑ i ∈ Icc 1 m, 5 * K ^ 8 * η * (9 / 10) ^ i := sum_le_sum fun i hi => by
        have hi' := mem_Icc.1 hi
        refine (Usz_le H h0 h1' hK hN (show a + i ≤ g.N by omega)).trans ?_
        have b1 := E4_le hG1 a i (by omega)
        have b2 := xh_le H (show a + i ≤ g.N by omega)
        have b3 : 0 ≤ η * (9 / 10 : ℝ) ^ i := by positivity
        calc K ^ 7 * P.p.xh (a + i) + 4 * K ^ 8 * η * Real.exp (-(P.LL (a + i) / 4)) ≤ K ^ 7 * (η * (9 / 10) ^ i) + 4 * K ^ 8 * η * (9 / 10) ^ i := by gcongr
          _ ≤ K ^ 8 * (η * (9 / 10) ^ i) + 4 * K ^ 8 * η * (9 / 10) ^ i := by gcongr
          _ = _ := by ring
    _ = 5 * K ^ 8 * η * ∑ i ∈ Icc 1 m, (9 / 10 : ℝ) ^ i := (mul_sum _ _ _).symm
    _ ≤ 5 * K ^ 8 * η * 9 := mul_le_mul_of_nonneg_left (geo_sum m) (by positivity)
    _ ≤ 1 / 80 := by nlinarith

end Sums

end

end EwP
end PaperLean

/-!
# Part D: the origins of one step: elements of the lattice with a failing condition
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace EwP

noncomputable section

open NewLeanP5 (dT)
open FsP (Agd)
open TsP (plE plL)

section
variable {E Q : Type} [Fintype E] [LinearOrder E] [Fintype Q]

theorem Theta_or (G : Geo E Q) (x : Geo.Num E Q) (t : Finset E × Finset E × Finset Q) (h0 : G.Theta x t ≠ 0) : (∀ e ∈ t.1, x.chi e ≠ 1) ∧ (∀ e ∈ t.2.1, x.chi e ≠ 1) ∧ ∀ q ∈ t.2.2, x.w t.1 q ≠ x.s t.1 q := by
  unfold Geo.Theta at h0
  have a1 := left_ne_zero_of_mul h0
  have a7 := right_ne_zero_of_mul a1
  have a3 := left_ne_zero_of_mul (left_ne_zero_of_mul a1)
  have a4 := left_ne_zero_of_mul (left_ne_zero_of_mul a3)
  have a5 := right_ne_zero_of_mul a4
  have a6 := left_ne_zero_of_mul (left_ne_zero_of_mul a4)
  exact ⟨fun e he h => prod_ne_zero_iff.1 a6 e he (by rw [h, sub_self]), fun e he h => prod_ne_zero_iff.1 a5 e he (by rw [h, sub_self, neg_zero]), fun q hq h => prod_ne_zero_iff.1 a7 q hq (by rw [h, sub_self])⟩

/-- a tested cube is far from the older removed set and from the violated elements. -/
theorem tst_far (G : Geo E Q) (V L : Finset E) (D : Finset Q) {q : Q} (hq : q ∈ G.tst V L D) : q ∉ G.dil 10 (G.AA V) := by
  obtain ⟨j, _, h1⟩ := ThP.rounds_tst_mem G _ _ _ hq
  exact ThP.outer_not_mem G (show 10 < 11 by norm_num) ((ThP.dil11_start G V L).trans (ThP.start_sub G _ D j)) (mem_sdiff.1 h1).1

end

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ} {σ : Fam g} {w : ∀ c : ↥σ, HV n c.1} {y₀ : Yy (side M 0)} {yc : ∀ c : ↥σ, Yy (side M 0)}

theorem agd_tr {m : ℕ} {S : Finset (Si m)} {Y Y' Y'' : Yy m} (h : Agd S Y Y') (h' : Agd S Y' Y'') : Agd S Y Y'' := ⟨fun x hx => (h.1 x hx).trans (h'.1 x hx), fun b h1 h2 => (h.2 b h1 h2).trans (h'.2 b h1 h2)⟩
theorem agd_sy {m : ℕ} {S : Finset (Si m)} {Y Y' : Yy m} (h : Agd S Y Y') : Agd S Y' Y := ⟨fun x hx => (h.1 x hx).symm, fun b h1 h2 => (h.2 b h1 h2).symm⟩

/-- the tower of centres of a family. -/
abbrev Tt [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) (h : ℕ) : Yy (side M h) := P.tow σ (glu n σ w) y₀ h
abbrev Fg [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) : ∀ j, Pl (side M j) → ℝ := FF' P n σ w y₀ (sv P σ (glu n σ w) y₀)

/-- what is used of the held data and of the factors of the components: each component has its own configuration `yc c` of the unit lattice that agrees with `y₀` near its region. -/
structure Cx [LamR] (P : RPar g) (K : ℝ) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) (yc : ∀ c : ↥σ, Yy (side M 0)) : Prop where
  hσ : IsFam g σ
  hN : g.N = n + 1
  nm : ∃ D, HoP.Nm P K D
  s8 : ∀ h, h < g.N → 5 * (P.s h + 2) + 8 ≤ P.rh (h + 1)
  cut : ∃ Cw, Cw ≤ K ∧ ∀ h, h < g.N → ScP.Cut P h Cw
  ag : ∀ c, Agd (HoP.S0 P c.1) (yc c) y₀
  fac : ∀ c : ↥σ, TsP.thC P n c.1 (yc c) (w c) K ≠ 0 ∧ ∀ h ∈ range n, P.tC n c.1 (yc c) (w c) K h ≠ 0

theorem ag_R [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h ≤ g.N) : Agd (RR {c.1} h) (Tt P n σ w y₀ h) (P.fldC n c.1 (yc c) (w c) h) := by
  have h1 := FsP.fld_RR (P := P) (n := n) (w := w) (y := y₀) (v := sv P σ (glu n σ w) y₀) H.hσ c h hh
  rw [← tow_fld] at h1
  exact agd_tr h1 (agd_sy (HoP.ag_RR (w c) (H.ag c) h hh))

theorem ag_H [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) : Agd (HO {c.1} h) (Tt P n σ w y₀ (h + 1)) (P.fldC n c.1 (yc c) (w c) (h + 1)) := by
  have h1 := FsP.fld_HO (P := P) (n := n) (w := w) (y := y₀) (v := sv P σ (glu n σ w) y₀) H.hσ hh c
  rw [← tow_fld] at h1
  exact agd_tr h1 (agd_sy (HoP.ag_HO (w c) (H.ag c) hh))

/-- an element with all sites in the held set of `c` and none in its removed set. -/
def Lo (c : Str g.p) (h : ℕ) (e : El (side M h)) : Prop := ste e ⊆ HO {c} h ∧ Disjoint (ste e) (RR {c} (h + 1))

/-- the condition of an element fails on the tower; for the plaquettes of the finest level with the true curvature. -/
def Bad [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) (h : ℕ) : El (side M h) → Prop
  | Sum.inl x => ¬ P.p.cndX (h + 1) (P.pk (h + 1)) (Tt P n σ w y₀ (h + 1)) x
  | Sum.inr (Sum.inl y₁) => ¬ cndY (n := side M h) (P.pk (h + 1)) (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h).1 y₁
  | Sum.inr (Sum.inr (Sum.inl b)) => ¬ cndB (n := 5 * side M h) (P.pk (h + 1)) (Tt P n σ w y₀ (h + 1)) b
  | Sum.inr (Sum.inr (Sum.inr q)) => P.pk (h + 1) < |if h + 1 = g.N then Fg P n σ w y₀ (h + 1) q else Complex.arg (plaqU (cl (m := side M (h + 1)) (Tt P n σ w y₀ (h + 1)).2) q) / P.p.eh (h + 1)|

theorem bad_of [LamR] (he : 0 < P.p.e₀) {h : ℕ} {e : El (side M h)} (h1 : ¬ P.p.cnd h (P.pk (h + 1)) (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h).1 e)
    (h2 : h + 1 = g.N → ∀ q : Pl (5 * side M h), e = Sum.inr (Sum.inr (Sum.inr q)) → Fg P n σ w y₀ (h + 1) q = Complex.arg (plaqU (cl (m := side M (h + 1)) (Tt P n σ w y₀ (h + 1)).2) q) / P.p.eh (h + 1)) : Bad P n σ w y₀ h e := by
  rcases e with x | y₁ | b | q
  · exact h1
  · exact h1
  · exact h1
  · have h3 : P.pk (h + 1) < |Complex.arg (plaqU (cl (m := side M (h + 1)) (Tt P n σ w y₀ (h + 1)).2) q) / P.p.eh (h + 1)| := by
      rw [abs_div, abs_of_pos (WiP.eh_pos P.p he (h + 1))]
      exact not_le.1 h1
    show P.pk (h + 1) < |if h + 1 = g.N then _ else _|
    split_ifs with h4
    · rw [h2 h4 q rfl]; exact h3
    · exact h3

/-- the cutoffs of a component are those of the tower. -/
theorem chi_ag [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) {e : El (side M h)} (he : ste e ⊆ HO {c.1} h) :
    P.chiS h (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h).1 e = P.chiS h (P.fldC n c.1 (yc c) (w c) (h + 1)) (P.fldC n c.1 (yc c) (w c) h).1 e := by
  have h1 := ag_R H c hh.le
  rw [UnR.RR_lt _ hh] at h1
  exact FsP.chiS_agd (P := P) (h := h) (σ := σ) (σ' := {c.1}) (w := glu n σ w) (w' := gluc n c.1 (w c)) (l := sv P σ (glu n σ w) y₀ h) (l' := 0) (ag_H H c hh) h1 he

/-- the numbers of a step for a component, the factor that is not 0, and what a cutoff that is not 1 says. -/
theorem thx [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) : ∃ (chi : El (side M h) → ℝ) (W' : Finset (El (side M h)) → ℝ),
    ((g.p h).geo (RR (g := g) {c.1} (h + 1))).Theta (P.numC n c.1 (yc c) (w c) K h chi W') (c.1.t h) ≠ 0 ∧ ∀ e, ste e ⊆ HO {c.1} h → chi e ≠ 1 → Bad P n σ w y₀ h e := by
  obtain ⟨D, nm⟩ := H.nm
  have key : ∀ e : El (side M h), ste e ⊆ HO {c.1} h → P.chiS h (P.fldC n c.1 (yc c) (w c) (h + 1)) (P.fldC n c.1 (yc c) (w c) h).1 e ≠ 1 → ¬ P.p.cnd h (P.pk (h + 1)) (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h).1 e := fun e he h1 h2 => by
    rw [← chi_ag H c hh he] at h1
    exact h1 (if_pos h2)
  rcases Nat.lt_or_ge h n with hn | hn
  · refine ⟨_, _, left_ne_zero_of_mul ((H.fac c).2 h (mem_range.2 hn)), fun e he h1 => bad_of nm.e0 (key e he h1) fun h2 => ?_⟩
    have := H.hN; omega
  · obtain rfl : h = n := by have := H.hN; omega
    refine ⟨_, _, (H.fac c).1, fun e he h1 => ?_⟩
    rcases e with x | y₁ | b | q
    · exact key _ he h1
    · exact key _ he h1
    · exact key _ he h1
    · have h2 : ¬ |P.ftr h c.1 (yc c) (w c) q| ≤ P.pk (h + 1) := fun h3 => h1 (if_pos h3)
      have hq : crn (plE q) ⊆ HO {c.1} h := he
      rw [HoP.ag_ftr (w c) hh (H.ag c) hq, ← TsP.Fm_held (v := sv P σ (glu h σ w) y₀) H.hσ hh nm.e0 c hq] at h2
      show P.pk (h + 1) < |if h + 1 = g.N then _ else _|
      rw [if_pos H.hN.symm]
      have h3 : Fg P h σ w y₀ (h + 1) q = TsP.Fm P y₀ (sv P σ (glu h σ w) y₀) w q := congrFun FF_top q
      rw [h3]
      exact not_le.1 h2

theorem strc [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) : ((g.p h).geo (RR (g := g) {c.1} (h + 1))).IsStr (c.1.t h) := (FsP.fam1 H.hσ hh).strc c (mem_univ _)

/-- the violated elements and the leaders. -/
theorem vl_lo [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) {e : El (side M h)} (he : e ∈ (c.1.t h).1 ∪ (c.1.t h).2.1) : Lo c.1 h e := by
  have hs := strc H c hh
  constructor
  · intro z hz
    refine (FsP.mem_HO1 c.1 h z).2 ?_
    have h1 : (g.p h).pav z ∈ ((g.p h).geo (RR (g := g) {c.1} (h + 1))).tch e := mem_image_of_mem _ hz
    rcases mem_union.1 he with h2 | h2
    · exact ThP.tchV_sub _ _ _ _ h2 h1
    · exact ThP.tchL_sub _ _ _ _ h2 h1
  · refine (ScP.mem_EE (g := g) _ _).1 ?_
    rcases mem_union.1 he with h2 | h2
    · exact hs.1 h2
    · exact ThP.far_sub _ _ (hs.2.1 h2)

theorem vl_bad [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) {e : El (side M h)} (he : e ∈ (c.1.t h).1 ∪ (c.1.t h).2.1) : Bad P n σ w y₀ h e := by
  obtain ⟨chi, W', h1, h2⟩ := thx H c hh
  have h3 := Theta_or _ _ _ h1
  refine h2 e (vl_lo H c hh he).1 ?_
  rcases mem_union.1 he with h4 | h4
  · exact h3.1 e h4
  · exact h3.2.1 e h4

/-- the windows of the tower at a held site are those of its component. -/
theorem win_ag [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) (t : ℝ) {x : Si (side M (h + 1))} (hx : x ∈ HO {c.1} h) :
    P.winL h t (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h) x = P.winL h t (P.fldC n c.1 (yc c) (w c) (h + 1)) (P.fldC n c.1 (yc c) (w c) h) x := by
  obtain ⟨D, nm⟩ := H.nm
  rw [HoP.ag_win (w c) nm.pav nm.srh (H.ag c) hh (nm.rd h hh) t hx]
  obtain ⟨S, h1, h2⟩ := FsP.fld_ball (w := w) (y := y₀) (v := sv P σ (glu n σ w) y₀) H.hσ hh nm.pav nm.srh c hx
  have e1 : Tt P n σ w y₀ (h + 1) = P.fldV σ (glu n σ w) y₀ (sv P σ (glu n σ w) y₀) (h + 1) := tow_fld _ _ _ _ _
  have e2 : Tt P n σ w y₀ h = P.fldV σ (glu n σ w) y₀ (sv P σ (glu n σ w) y₀) h := tow_fld _ _ _ _ _
  rw [e1, e2]
  exact FsP.winL_agd (nm.rd h hh) t (FsP.HO1_sub H.hσ hh c hx) hx (FsP.glu_fst H.hσ hh c hx) (fun b hb => FsP.glu_snd H.hσ hh c (by rw [hb]; exact hx)) h1 h2

/-- in the cube of a late origin there is a site at which the window with `K p` is 0. -/
theorem late_win [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) {q : (g.p h).Q} (hq : q ∈ (c.1.t h).2.2) : ∃ x : Si (side M (h + 1)), (g.p h).pav x = q ∧ x ∈ HO {c.1} h ∧ P.winL h (K * P.pk (h + 1)) (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h) x = 0 := by
  obtain ⟨D, nm⟩ := H.nm
  obtain ⟨chi, W', h1, -⟩ := thx H c hh
  have h3 := (Theta_or _ _ _ h1).2.2 q hq
  have hr : q ∈ ((g.p h).geo (RR (g := g) {c.1} (h + 1))).rem' (c.1.t h).1 (c.1.t h).2.1 (c.1.t h).2.2 := ThP.tst_sub_rem _ _ _ _ ((strc H c hh).2.2.2 hq)
  by_contra hn
  push Not at hn
  apply h3
  have h4 := ScP.num_ws (P := P) nm.K1 (zero_le_one.trans (nm.pk1 h hh)) (WiP.eh_pos P.p nm.e0 _).le chi (P.fldC n c.1 (yc c) (w c) (h + 1)) (P.fldC n c.1 (yc c) (w c) h) W' (c.1.t h).1 q
  have h5 : (P.numS K h chi (P.fldC n c.1 (yc c) (w c) (h + 1)) (P.fldC n c.1 (yc c) (w c) h) W').s (c.1.t h).1 q = 1 := prod_eq_one fun x hx => by
    have h6 := (ScP.mem_flt.1 hx).2
    have h7 : x ∈ HO {c.1} h := (FsP.mem_HO1 c.1 h x).2 (by rw [h6]; exact hr)
    have h8 := hn x h6 h7
    rw [win_ag H c hh _ h7] at h8
    unfold RPar.winL at h8 ⊢
    by_contra h9
    split_ifs at h8 h9 <;> simp_all
  have h6 : (P.numC n c.1 (yc c) (w c) K h chi W').w (c.1.t h).1 q = (P.numS K h chi (P.fldC n c.1 (yc c) (w c) (h + 1)) (P.fldC n c.1 (yc c) (w c) h) W').w (c.1.t h).1 q := if_pos hr
  rw [h6]
  exact le_antisymm (h4.2.2.trans h5.ge) h4.2.1

/-- **a late origin has an element with a failing condition** in its neighbourhood, held and not removed. -/
theorem late [LamR] (H : Cx P K n σ w y₀ yc) (c : ↥σ) {h : ℕ} (hh : h < g.N) {q : (g.p h).Q} (hq : q ∈ (c.1.t h).2.2) : ∃ (e : El (side M h)) (x : Si (side M (h + 1))), Bad P n σ w y₀ h e ∧ Lo c.1 h e ∧ (g.p h).pav x = q ∧ ∀ z ∈ ste e, dT (M := side M (h + 1)) z x ≤ P.rh (h + 1) := by
  obtain ⟨D, nm⟩ := H.nm
  obtain ⟨Cw, hCw, hcut⟩ := H.cut
  obtain ⟨x, h1, h2, h3⟩ := late_win H c hh hq
  have hp := nm.pav h hh
  have hp0 : 0 ≤ P.pk (h + 1) := zero_le_one.trans (nm.pk1 h hh)
  have h4 : ∃ e : El (side M h), (∃ x' ∈ ste e, ∃ r : Offs, dT x' (pt (bl (n := side M h) x) r) ≤ 5 * (P.s h + 2)) ∧ ¬ P.p.cnd h (P.pk (h + 1)) (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h).1 e := by
    by_contra hn
    push Not at hn
    have h5 := hcut h hh (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h).1 (bl (n := side M h) x) hn
    have h6 : (((Tt P n σ w y₀ h).1, avuC (n := side M h) (Tt P n σ w y₀ (h + 1)).2) : Yy (side M h)) = Tt P n σ w y₀ h := Prod.ext rfl (tow_av P σ (glu n σ w) y₀ h)
    simp only [h6] at h5
    have h7 : P.winL h (K * P.pk (h + 1)) (Tt P n σ w y₀ (h + 1)) (Tt P n σ w y₀ h) x = 1 := if_pos ⟨h5.1, ScP.labLe_mono P h (mul_le_mul_of_nonneg_right hCw hp0) (WiP.eh_pos P.p nm.e0 _).le (h5.2.1 x rfl)⟩
    rw [h7] at h3
    exact one_ne_zero h3
  obtain ⟨e, ⟨x', hx', r, hr⟩, h5⟩ := h4
  have h6 : ∀ z ∈ ste e, dT (M := side M (h + 1)) z x ≤ P.rh (h + 1) := fun z hz => by
    have b1 : dT z x' ≤ 4 := by
      rcases ste_near e z x' hz hx' with b | b
      · have := GeP.dT_up z x'
        rw [b, SbP.dT_self] at this
        omega
      · omega
    have b2 : dT (M := side M (h + 1)) (pt (bl (n := side M h) x) r) x ≤ 4 := by
      have h0 := GeP.dT_up (n := side M h) (pt (bl (n := side M h) x) r) x
      rw [AvP.bl_pt, SbP.dT_self] at h0
      exact h0
    have b3 := GeP.dT_tri z x' (pt (bl (n := side M h) x) r)
    have b4 := GeP.dT_tri (m := side M (h + 1)) z (pt (bl (n := side M h) x) r) x
    have b5 := H.s8 h hh
    have b6 : dT (M := side M (h + 1)) z (pt (bl (n := side M h) x) r) ≤ 4 + 5 * (P.s h + 2) := b3.trans (by omega)
    omega
  have hs := strc H c hh
  have h7 : Lo c.1 h e := by
    constructor
    · intro z hz
      refine (FsP.mem_HO1 c.1 h z).2 (ThP.dil2_sub_rem _ _ _ _ hs.2.2.2 (ThP.dil_le _ (show 1 ≤ 2 by norm_num) _ ?_))
      refine HoP.pt_dil hp _ rfl (c.1.t h).2.2 (j := 0) (z := x) ?_ (h6 z hz)
      show (g.p h).pav x ∈ (c.1.t h).2.2
      rw [h1]; exact hq
    · refine disjoint_left.2 fun z hz hz' => ?_
      have b1 : (g.p h).pav x ∈ ((g.p h).geo (RR (g := g) {c.1} (h + 1))).dil 1 (((g.p h).geo (RR (g := g) {c.1} (h + 1))).AA (c.1.t h).1) := by
        refine HoP.pt_dil hp _ rfl _ (j := 0) (z := z) ?_ ((GeP.dT_comm (m := side M (h + 1)) x z).le.trans (h6 z hz))
        exact mem_union_left _ (mem_image_of_mem _ hz')
      rw [h1] at b1
      exact tst_far _ _ _ _ (hs.2.2.2 hq) (ThP.dil_le _ (by norm_num) _ b1)
  refine ⟨e, x, ?_, h7, h1, h6⟩
  by_cases hV : e ∈ (c.1.t h).1
  · exact vl_bad H c hh (mem_union_left _ hV)
  · refine bad_of nm.e0 h5 fun h8 q' hq' => ?_
    obtain rfl : h = n := by have := H.hN; omega
    subst hq'
    have b1 : ∀ c' : ↥σ, q' ∉ Pfc h c'.1 := fun c' hc' => by
      have b2 : c = c' := TsP.pfc_one H.hσ hh (q := q') h7.1 hc'
      subst b2
      rcases (TsP.pfc_iff c.1 q').1 hc' with b3 | b3
      · exact b3 h7.2
      · exact hV b3
    have b4 : Fg P h σ w y₀ (h + 1) q' = TsP.Fm P y₀ (sv P σ (glu h σ w) y₀) w q' := congrFun FF_top q'
    rw [b4, TsP.Fm_eq nm.e0, TsP.lE_off b1, Int.cast_zero, mul_zero, add_zero, HoP.eh_top H.hN]
    have b5 : Tt P h σ w y₀ (h + 1) = P.fldV σ (glu h σ w) y₀ (sv P σ (glu h σ w) y₀) (h + 1) := tow_fld _ _ _ _ _
    rw [b5]
    rfl

end

end EwP
end PaperLean

/-!
# Part E: the energy of one step pays for its origins
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace EwP

noncomputable section

open NewLeanP5 (dT)
open FsP (Agd)
open TsP (plE plL)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ} {σ : Fam g} {w : ∀ c : ↥σ, HV n c.1} {y₀ : Yy (side M 0)} {yc : ∀ c : ↥σ, Yy (side M 0)}

/-- the elements that pay. -/
def Sh [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (w : ∀ c : ↥σ, HV n c.1) (y₀ : Yy (side M 0)) (h : ℕ) : Finset (El (side M h)) := univ.filter fun e => Bad P n σ w y₀ h e ∧ ∃ c : ↥σ, Lo c.1 h e

theorem lo_one (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) {c c' : ↥σ} {e : El (side M h)} (h1 : Lo c.1 h e) (h2 : Lo c'.1 h e) : c = c' := by
  by_contra hn
  obtain ⟨x, hx⟩ := ste_ne e
  exact FsP.HO_disj hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e)) (h1.1 hx) (h2.1 hx)

theorem lo_X (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) {c : ↥σ} {e : El (side M h)} (h1 : Lo c.1 h e) {z : Si (side M (h + 1))} (hz : z ∈ ste e) : z ∈ HO σ h \ RR σ (h + 1) := by
  refine mem_sdiff.2 ⟨FsP.HO1_sub hσ hh c (h1.1 hz), fun h2 => ?_⟩
  rw [GeP.RR_union hσ (Nat.succ_le_of_lt hh)] at h2
  obtain ⟨c', hc', h3⟩ := mem_biUnion.1 h2
  have h4 : c = ⟨c', hc'⟩ := by
    by_contra hn
    exact FsP.HO_disj hσ hh c.2 hc' (fun e => hn (Subtype.ext e)) (h1.1 hz) (UnR.RR_sub_HO _ h h3)
  subst h4
  exact disjoint_left.1 h1.2 hz h3

theorem cnt_vl [LamR] (H : Cx P K n σ w y₀ yc) {h : ℕ} (hh : h < g.N) : ∑ c : ↥σ, ((c.1.t h).1.card + (c.1.t h).2.1.card) ≤ (Sh P n σ w y₀ h).card := by
  have h1 : ∀ c : ↥σ, (c.1.t h).1.card + (c.1.t h).2.1.card = ((c.1.t h).1 ∪ (c.1.t h).2.1).card := fun c =>
    (card_union_of_disjoint ((ThP.far_disj _ _).mono_right (strc H c hh).2.1)).symm
  rw [sum_congr rfl fun c _ => h1 c, ← card_biUnion fun c _ c' _ hn => disjoint_left.2 fun e a1 a2 => hn (lo_one H.hσ hh (vl_lo H c hh a1) (vl_lo H c' hh a2))]
  refine card_le_card fun e he => ?_
  obtain ⟨c, _, h2⟩ := mem_biUnion.1 he
  exact ScP.mem_flt.2 ⟨mem_univ _, vl_bad H c hh h2, c, vl_lo H c hh h2⟩

theorem cnt_d [LamR] (H : Cx P K n σ w y₀ yc) {h : ℕ} (hh : h < g.N) : ∑ c : ↥σ, (c.1.t h).2.2.card ≤ 27 * (Sh P n σ w y₀ h).card := by
  obtain ⟨D, nm⟩ := H.nm
  have hp := nm.pav h hh
  have hr : ∀ c : ↥σ, ∀ x : Si (side M (h + 1)), (g.p h).pav x ∈ (c.1.t h).2.2 → x ∈ HO {c.1} h := fun c x hx => (FsP.mem_HO1 c.1 h x).2 (ThP.tst_sub_rem _ _ _ _ ((strc H c hh).2.2.2 hx))
  rw [← card_biUnion fun c _ c' _ hn => disjoint_left.2 fun q a1 a2 => by
    obtain ⟨x, rfl⟩ := (g.p h).surj q
    exact FsP.HO_disj H.hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e)) (hr c x a1) (hr c' x a2)]
  have key : ∀ q ∈ (univ : Finset ↥σ).biUnion fun c => (c.1.t h).2.2, ∃ e ∈ Sh P n σ w y₀ h, ∃ x : Si (side M (h + 1)), (g.p h).pav x = q ∧ ∀ z ∈ ste e, dT (M := side M (h + 1)) z x ≤ P.rh (h + 1) := fun q hq => by
    obtain ⟨c, _, h2⟩ := mem_biUnion.1 hq
    obtain ⟨e, x, a1, a2, a3, a4⟩ := late H c hh h2
    exact ⟨e, ScP.mem_flt.2 ⟨mem_univ _, a1, c, a2⟩, x, a3, a4⟩
  choose! f hf hf' using key
  refine card_le_mul_card_image_of_maps_to hf 27 fun e _ => ?_
  obtain ⟨z, hz⟩ := ste_ne e
  refine le_trans (card_le_card fun q hq => ?_) (hp.card ((g.p h).pav z))
  obtain ⟨h1, h2⟩ := mem_filter.1 hq
  obtain ⟨x, h3, h4⟩ := hf' q h1
  rw [h2] at h4
  refine ScP.mem_flt.2 ⟨mem_univ _, ?_⟩
  rcases hp.far z x (h4 z hz) with h5 | h5
  · left; rw [← h3]; exact h5.symm
  · right; rw [← h3]; exact h5

theorem cnt [LamR] (H : Cx P K n σ w y₀ yc) {h : ℕ} (hh : h < g.N) : ∑ c : ↥σ, ((c.1.t h).1.card + (c.1.t h).2.1.card + (c.1.t h).2.2.card) ≤ 28 * (Sh P n σ w y₀ h).card := by
  have h1 := cnt_vl H hh
  have h2 := cnt_d H hh
  rw [sum_add_distrib]
  omega

section parts
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
def p1 (S : Finset (A ⊕ B ⊕ C ⊕ D)) : Finset A := univ.filter fun x => Sum.inl x ∈ S
def p2 (S : Finset (A ⊕ B ⊕ C ⊕ D)) : Finset B := univ.filter fun x => Sum.inr (Sum.inl x) ∈ S
def p3 (S : Finset (A ⊕ B ⊕ C ⊕ D)) : Finset C := univ.filter fun x => Sum.inr (Sum.inr (Sum.inl x)) ∈ S
def p4 (S : Finset (A ⊕ B ⊕ C ⊕ D)) : Finset D := univ.filter fun x => Sum.inr (Sum.inr (Sum.inr x)) ∈ S
theorem card4 (S : Finset (A ⊕ B ⊕ C ⊕ D)) : S.card = (p1 S).card + ((p2 S).card + ((p3 S).card + (p4 S).card)) := by
  have h1 : S.card = ∑ e, if e ∈ S then 1 else 0 := by simp
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  unfold p1 p2 p3 p4
  simp only [card_filter]
end parts

/-- **the energy of one step.** -/
theorem en_step [LamR] (H : Cx P K n σ w y₀ yc) {Om ph : ℕ → ℝ} (T : TwH P.p (Tt P n σ w y₀) (Fg P n σ w y₀) (RR σ) (HO σ) Om ph) {h : ℕ} (hh : h < g.N) (h1 : 15 ≤ P.pk (h + 1)) (h2 : P.pk (h + 1) ≤ 1 / (10 ^ 4 * P.p.eh (h + 1))) (h3 : P.p.xh (h + 1) ≤ 1) :
    lamLo * (15 / 1000) * P.pk (h + 1) ^ 2 * (Sh P n σ w y₀ h).card ≤ ∑ q ∈ HO σ h \ RR σ (h + 1), EE P.p.e₀ P.p.x₀ (Tt P n σ w y₀) (Fg P n σ w y₀) (g.N - (h + 1)) (h + 1) q +
      ∑ y₁ ∈ RR σ h, kerX (n := side M h) (Tt P n σ w y₀ h) (Tt P n σ w y₀ (h + 1)) y₁ := by
  have hS : ∀ e ∈ Sh P n σ w y₀ h, Bad P n σ w y₀ h e ∧ ∀ z : Si (side M (h + 1)), z ∈ ste e → z ∈ HO σ h \ RR σ (h + 1) := fun e he => by
    obtain ⟨_, a1, c, a2⟩ := ScP.mem_flt.1 he
    exact ⟨a1, fun z hz => lo_X H.hσ hh a2 hz⟩
  have h4 := orig T (a := h + 1) (m := g.N - (h + 1)) (by omega) (X := HO σ h \ RR σ (h + 1)) (fun x hx => (mem_sdiff.1 hx).2) h1 h2 h3
    (p1 (Sh P n σ w y₀ h)) (p3 (Sh P n σ w y₀ h))
    (p4 (Sh P n σ w y₀ h))
    (fun x hx => (hS _ (ScP.mem_flt.1 hx).2).2 x (mem_singleton_self _))
    (fun b hb => by
      have a1 := (hS _ (ScP.mem_flt.1 hb).2).2
      exact ScP.mem_flt.2 ⟨mem_univ _, a1 _ (mem_insert_self _ _), a1 _ (mem_insert_of_mem (mem_singleton_self _))⟩)
    (fun q hq => by
      have a1 := (hS _ (ScP.mem_flt.1 hq).2).2
      exact ScP.mem_flt.2 ⟨mem_univ _, a1 _ (mem_insert_self _ _), a1 _ (mem_insert_of_mem (mem_insert_self _ _)), a1 _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))),
        a1 _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩)
    (fun x hx => (hS _ (ScP.mem_flt.1 hx).2).1) (fun b hb => (hS _ (ScP.mem_flt.1 hb).2).1) (fun q hq => (hS _ (ScP.mem_flt.1 hq).2).1)
  have h5 : P.pk (h + 1) ^ 2 * ((p2 (Sh P n σ w y₀ h)).card : ℝ) ≤ ∑ y₁ ∈ RR σ h, kerX (n := side M h) (Tt P n σ w y₀ h) (Tt P n σ w y₀ (h + 1)) y₁ := by
    have a1 : (p2 (Sh P n σ w y₀ h)) ⊆ RR σ h := fun y₁ hy => by
      have b1 := (hS _ (ScP.mem_flt.1 hy).2).2 (pt (n := side M h) y₁ fun _ => 0) (ScP.mem_flt.2 ⟨mem_univ _, AvP.bl_pt y₁ _⟩)
      have b2 := (UnR.mem_HO_iff σ hh _).1 (mem_sdiff.1 b1).1
      rwa [AvP.bl_pt] at b2
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg a1 fun y₁ _ _ => by unfold kerX; positivity)
    rw [mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun y₁ hy => ?_
    have b1 : ¬ ‖(Tt P n σ w y₀ h).1 y₁ - avz (n := side M h) (cl (Tt P n σ w y₀ (h + 1)).2) (Tt P n σ w y₀ (h + 1)).1 y₁‖ ≤ P.pk (h + 1) := (hS _ (ScP.mem_flt.1 hy).2).1
    unfold kerX
    exact pow_le_pow_left₀ (by linarith) (not_le.1 b1).le 2
  have h6 := card4 (Sh P n σ w y₀ h)
  have h7 : ((Sh P n σ w y₀ h).card : ℝ) = ((p1 (Sh P n σ w y₀ h)).card : ℝ) + (((p2 (Sh P n σ w y₀ h)).card : ℝ) +
      (((p3 (Sh P n σ w y₀ h)).card : ℝ) + ((p4 (Sh P n σ w y₀ h)).card : ℝ))) := by exact_mod_cast h6
  have h8 : 0 ≤ P.pk (h + 1) ^ 2 * ((p2 (Sh P n σ w y₀ h)).card : ℝ) := by positivity
  rw [h7]
  set A : ℝ := ((p1 (Sh P n σ w y₀ h)).card : ℝ)
  set B : ℝ := ((p2 (Sh P n σ w y₀ h)).card : ℝ)
  set C : ℝ := ((p3 (Sh P n σ w y₀ h)).card : ℝ)
  set E : ℝ := ((p4 (Sh P n σ w y₀ h)).card : ℝ)
  have h9 : lamLo * (15 / 1000) * P.pk (h + 1) ^ 2 * (A + C + E) ≤ ∑ q ∈ HO σ h \ RR σ (h + 1), EE P.p.e₀ P.p.x₀ (Tt P n σ w y₀) (Fg P n σ w y₀) (g.N - (h + 1)) (h + 1) q := h4
  have h10 : lamLo * (P.pk (h + 1) ^ 2 * B) ≤ P.pk (h + 1) ^ 2 * B := mul_le_of_le_one_left h8 lamLo_le_one
  linarith

/-- the origins of one step. -/
theorem or_step [LamR] (H : Cx P K n σ w y₀ yc) {Om ph : ℕ → ℝ} (T : TwH P.p (Tt P n σ w y₀) (Fg P n σ w y₀) (RR σ) (HO σ) Om ph) {h : ℕ} (hh : h < g.N) (h1 : 15 ≤ P.pk (h + 1)) (h2 : P.pk (h + 1) ≤ 1 / (10 ^ 4 * P.p.eh (h + 1))) (h3 : P.p.xh (h + 1) ≤ 1) :
    2 * (lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * ((∑ c : ↥σ, ((c.1.t h).1.card + (c.1.t h).2.1.card + (c.1.t h).2.2.card) : ℕ) : ℝ)) ≤ ∑ q ∈ HO σ h \ RR σ (h + 1), EE P.p.e₀ P.p.x₀ (Tt P n σ w y₀) (Fg P n σ w y₀) (g.N - (h + 1)) (h + 1) q +
      ∑ y₁ ∈ RR σ h, kerX (n := side M h) (Tt P n σ w y₀ h) (Tt P n σ w y₀ (h + 1)) y₁ := by
  refine le_trans ?_ (en_step H T hh h1 h2 h3)
  have h4 : ((∑ c : ↥σ, ((c.1.t h).1.card + (c.1.t h).2.1.card + (c.1.t h).2.2.card) : ℕ) : ℝ) ≤ 28 * ((Sh P n σ w y₀ h).card : ℝ) := by exact_mod_cast cnt H hh
  have h5 : 0 ≤ lamLo * P.pk (h + 1) ^ 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 h5
  linarith

end

end EwP
end PaperLean

/-!
# Part F: the sizes along the tower as hypotheses of the towers; the labels of the unit lattice
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace EwP

noncomputable section

open NewLeanP5 (dT)
open ShipGas NewLeanP5

section Sizes
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η : ℝ} {n : ℕ} {σ : Fam g} {w : ∀ c : ↥σ, HV n c.1} {y₀ : Yy (side M 0)} {yc : ∀ c : ↥σ, Yy (side M 0)}

/-- the balls around live sites miss the deep sites of the next height. -/
theorem ball_live (hG : P.Good A K cR η) (hr1 : ∀ i, 1 ≤ P.rh i) {j : ℕ} (hj : j < g.N) {x₀ : Si (side M (j + 1))} (hx : x₀ ∉ HO σ j) : ∀ x, dT x x₀ ≤ P.rh (j + 1) → x ∉ dpS σ (j + 1) := by
  intro x h1 h2
  have h3 : dpS σ (j + 1) = if j + 1 < g.N then deepS σ (j + 1) else layA σ j 1 := rfl
  rw [h3] at h2
  have h4 : dT x₀ x ≤ P.rh (j + 1) := by rw [GeP.dT_comm]; exact h1
  split_ifs at h2 with h5
  · have h6 := GeP.far_deep (hG.pav (j + 1) h5) h5 (hG.rh_mono (j + 1)) (hr1 _) (fun h => hx (UnR.RR_sub_HO σ j h)) h2
    omega
  · have h6 := GeP.far_lay (hG.pav j hj) hx (j := 1) (by norm_num) h2
    have h7 := hr1 (j + 1)
    omega

/-- away from the free integers the true curvature is the principal one. -/
theorem Fm_live (he : 0 < P.p.e₀) (q : Pl (5 * side M n)) (b1 : ∀ c' : ↥σ, q ∉ Pfc n c'.1) : Fg P n σ w y₀ (n + 1) q = Complex.arg (plaqU (cl (m := side M (n + 1)) (Tt P n σ w y₀ (n + 1)).2) q) / P.p.e₀ := by
  have b4 : Fg P n σ w y₀ (n + 1) q = TsP.Fm P y₀ (sv P σ (glu n σ w) y₀) w q := congrFun FF_top q
  rw [b4, TsP.Fm_eq he, TsP.lE_off b1, Int.cast_zero, mul_zero, add_zero]
  have b5 : Tt P n σ w y₀ (n + 1) = P.fldV σ (glu n σ w) y₀ (sv P σ (glu n σ w) y₀) (n + 1) := tow_fld _ _ _ _ _
  rw [b5]
  rfl

theorem twH_of (H : Cx P K n σ w y₀ yc) (hG : P.Good A K cR η) (h0 : 0 < η) (hK : 1 ≤ K) (h1 : η ≤ 1 / (10 ^ 4 * K ^ 8)) (hr1 : ∀ i, 1 ≤ P.rh i)
    (hT : ∀ i, i ≤ g.N → ∀ q, (∀ x, dT x q ≤ P.rh i → x ∉ dpS σ i) → P.p.eh i * ‖(Tt P n σ w y₀ i).1 q‖ ≤ K * P.Usz K i ∧ ∀ p : Pl (side M i), p.1 = q → |Complex.arg (plaqU (cl (Tt P n σ w y₀ i).2) p)| ≤ P.Omg K i) :
    TwH P.p (Tt P n σ w y₀) (Fg P n σ w y₀) (RR σ) (HO σ) (P.Omg K) (fun i => K * P.Usz K i) := by
  have hN1 : 1 ≤ g.N := by have := H.hN; omega
  have he := hG.e_pos
  have hx := hG.x_pos
  refine ⟨he, hx, fun j _ => tow_av P σ (glu n σ w) y₀ j, fun j hj x hx h => hx ((UnR.mem_HO_iff σ hj x).1 h), fun j _ => UnR.RR_sub_HO σ j, fun j => ?_, fun j => ?_, fun j hj q hq => (hT (j + 1) hj q.1 (ball_live hG hr1 hj hq)).2 q rfl,
    fun j hj x hx => (hT (j + 1) hj x (ball_live hG hr1 hj hx)).1, fun j hj q hq => ?_, Omg_sum hG h0 hK h1 hN1, Usz_sum hG h0 hK h1 hN1⟩
  · have := (ScP.eh_pos hG j).le
    unfold RPar.Omg RPar.pk
    have h2 : 0 ≤ P.LL j ^ 8 := by positivity
    positivity
  · have h2 : 0 ≤ P.p.xh j := by unfold Par.xh; positivity
    have h3 : 0 ≤ P.LL j ^ 8 := by positivity
    unfold RPar.Usz RPar.pk
    positivity
  · have hj' : j < g.N := by omega
    obtain rfl : j = n := by have := H.hN; omega
    have b1 : ∀ c' : ↥σ, q ∉ Pfc j c'.1 := fun c' hc' => hq (FsP.HO1_sub H.hσ hj' c' (TsP.pfc_held hj' c'.1 hc' (mem_insert_self _ _)))
    exact Fm_live he q b1

end Sizes

/-! ## the labels -/

section Labels
variable {M : ℕ} [NeZero M]

/-- a label that does not touch the set `R`. -/
def Gd (R : Finset (Si M)) (u : A0Var M) : Prop := own u ∉ R ∧ ∀ b : Bo M, u = Sum.inr b → (b.1 + ev M b.2 : Si M) ∉ R

/-- the labels that touch `R`: at most 7 for every site of `R`. -/
theorem bad_card (R : Finset (Si M)) : (univ.filter fun u : A0Var M => ¬ Gd R u).card ≤ 7 * R.card := by
  let f : Si M × (Unit ⊕ Fin 3 ⊕ Fin 3) → A0Var M := fun p => match p.2 with
    | Sum.inl _ => Sum.inl p.1
    | Sum.inr (Sum.inl μ) => Sum.inr (p.1, μ)
    | Sum.inr (Sum.inr μ) => Sum.inr (p.1 - ev M μ, μ)
  have h1 : (univ.filter fun u : A0Var M => ¬ Gd R u) ⊆ (R ×ˢ (univ : Finset (Unit ⊕ Fin 3 ⊕ Fin 3))).image f := fun u hu => by
    have h2 := (ScP.mem_flt.1 hu).2
    refine mem_image.2 ?_
    rcases u with q | ⟨q, μ⟩
    · have h3 : q ∈ R := by
        by_contra hn
        exact h2 ⟨hn, fun b hb => absurd hb Sum.inl_ne_inr⟩
      exact ⟨(q, Sum.inl ()), mem_product.2 ⟨h3, mem_univ _⟩, rfl⟩
    · by_cases h3 : q ∈ R
      · exact ⟨(q, Sum.inr (Sum.inl μ)), mem_product.2 ⟨h3, mem_univ _⟩, rfl⟩
      · have h4 : (q + ev M μ : Si M) ∈ R := by
          by_contra hn
          exact h2 ⟨h3, fun b hb => by rw [← Sum.inr.inj hb]; exact hn⟩
        exact ⟨(q + ev M μ, Sum.inr (Sum.inr μ)), mem_product.2 ⟨h4, mem_univ _⟩, congrArg (fun z : Si M => (Sum.inr (z, μ) : A0Var M)) (add_sub_cancel_right q (ev M μ))⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_product, mul_comm]
  exact le_of_eq (congrArg (· * R.card) (by simp))

theorem lab_cnt (R : Finset (Si M)) {Pw : ℝ} (hP : 0 ≤ Pw) (z : A0Var M → ℝ) (V fl : Finset (A0Var M)) (hV : ∀ u ∈ V, Gd R u ∧ |z u| ≤ Pw) (hf : ∀ u ∈ fl, Pw ≤ |z u|) (hd : Disjoint V fl) :
    ∑ u ∈ V, z u ^ 2 + Pw ^ 2 * fl.card ≤ ∑ q ∈ univ \ R, z (Sum.inl q) ^ 2 + ∑ b ∈ bondsIn (univ \ R), min (z (Sum.inr b) ^ 2) (Pw ^ 2) + 7 * Pw ^ 2 * R.card := by
  let φ : A0Var M → ℝ := Sum.elim (fun q => if q ∈ univ \ R then z (Sum.inl q) ^ 2 else 0) fun b => if b ∈ bondsIn (univ \ R) then min (z (Sum.inr b) ^ 2) (Pw ^ 2) else 0
  have h0 : ∀ u, 0 ≤ φ u := fun u => by
    rcases u with q | b
    · show (0 : ℝ) ≤ if q ∈ univ \ R then z (Sum.inl q) ^ 2 else 0
      split_ifs <;> positivity
    · show (0 : ℝ) ≤ if b ∈ bondsIn (univ \ R) then min (z (Sum.inr b) ^ 2) (Pw ^ 2) else 0
      split_ifs <;> positivity
  have h1 : ∑ u, φ u = ∑ q ∈ univ \ R, z (Sum.inl q) ^ 2 + ∑ b ∈ bondsIn (univ \ R), min (z (Sum.inr b) ^ 2) (Pw ^ 2) := by
    refine (Fintype.sum_sum_type φ).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact (sum_ite_mem univ (univ \ R) fun q => z (Sum.inl q) ^ 2).trans (by rw [univ_inter])
    · exact (sum_ite_mem univ (bondsIn (univ \ R)) fun b => min (z (Sum.inr b) ^ 2) (Pw ^ 2)).trans (by rw [univ_inter])
  have h2 : ∀ u, Gd R u → φ u = z u ^ 2 ∨ φ u = min (z u ^ 2) (Pw ^ 2) := fun u hu => by
    rcases u with q | b
    · left; exact if_pos (mem_sdiff.2 ⟨mem_univ _, hu.1⟩)
    · right; exact if_pos (ScP.mem_flt.2 ⟨mem_univ _, mem_sdiff.2 ⟨mem_univ _, hu.1⟩, mem_sdiff.2 ⟨mem_univ _, hu.2 b rfl⟩⟩)
  have h3 : ∀ u ∈ V, z u ^ 2 ≤ φ u := fun u hu => by
    obtain ⟨a1, a2⟩ := hV u hu
    have a3 : z u ^ 2 ≤ Pw ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
    rcases h2 u a1 with h | h
    · exact h.ge
    · rw [h]; exact le_min le_rfl a3
  have h4 : ∀ u ∈ fl.filter (Gd R), Pw ^ 2 ≤ φ u := fun u hu => by
    have a2 := hf u (ScP.mem_flt.1 hu).1
    have a3 : Pw ^ 2 ≤ z u ^ 2 := by rw [← sq_abs (z u)]; exact pow_le_pow_left₀ hP a2 2
    rcases h2 u (ScP.mem_flt.1 hu).2 with h | h
    · rw [h]; exact a3
    · rw [h]; exact le_min a3 le_rfl
  have h5 : ∑ u ∈ V, z u ^ 2 + Pw ^ 2 * (fl.filter (Gd R)).card ≤ ∑ u, φ u := by
    calc _ ≤ ∑ u ∈ V, φ u + ∑ u ∈ fl.filter (Gd R), φ u := add_le_add (sum_le_sum h3) (by rw [mul_comm, ← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ h4)
      _ = ∑ u ∈ V ∪ fl.filter (Gd R), φ u := (sum_union (hd.mono_right (filter_subset _ _))).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => h0 u
  have h6 : fl.card ≤ (fl.filter (Gd R)).card + 7 * R.card := by
    have a1 : fl.card = (fl.filter (Gd R)).card + (fl.filter fun u => ¬ Gd R u).card := (card_filter_add_card_filter_not (Gd R)).symm
    have a2 : (fl.filter fun u => ¬ Gd R u).card ≤ (univ.filter fun u : A0Var M => ¬ Gd R u).card := card_le_card (filter_subset_filter _ (subset_univ _))
    have a3 := bad_card R
    omega
  have h7 : (fl.card : ℝ) ≤ (fl.filter (Gd R)).card + 7 * R.card := by exact_mod_cast h6
  have h8 : 0 ≤ Pw ^ 2 := by positivity
  have h9 := mul_le_mul_of_nonneg_left h7 h8
  rw [h1] at h5
  linarith

/-- **the floor in the labels** of the unit lattice. -/
theorem flr_lab [LamR] {N : ℕ} {p : Par M N} {y : ∀ j, Yy (side M j)} {F : ∀ j, Pl (side M j) → ℝ} {R : ∀ j, Finset (Si (side M j))} {H : ∀ j, Finset (Si (side M (j + 1)))} {Om ph : ℕ → ℝ} (T : TwH p y F R H Om ph)
    (h3 : p.xh 0 ≤ 1 / 20) {Pw : ℝ} (h4 : 0 < Pw) (h5 : Pw ≤ p.xh 0 / (3 * p.eh 0)) (z : A0Var M → ℝ) (hy : y 0 = (conf (n := M) (p.eh 0) (p.xh 0 / p.eh 0) z : Yy M)) (hz : z ∈ rangeL (n := M) (p.eh 0) (p.xh 0 / p.eh 0)) (R₀ : Finset (Si M)) (hR : R₀ = R 0) :
    lamLo * p.xh 0 ^ 2 / 300 * (∑ q ∈ univ \ R₀, z (Sum.inl q) ^ 2 + ∑ b ∈ bondsIn (univ \ R₀), min (z (Sum.inr b) ^ 2) (Pw ^ 2)) ≤ ∑ q ∈ univ \ R 0, EE p.e₀ p.x₀ y F N 0 q := by
  subst hR
  have he : 0 < p.eh 0 := by have := T.e0; unfold Par.eh; positivity
  have hx : 0 < p.xh 0 := by have := T.x0; unfold Par.xh; positivity
  have hρ : 0 < p.xh 0 / p.eh 0 := div_pos hx he
  have h6 := flr T (X := univ \ R 0) (fun x hx => (mem_sdiff.1 hx).2) h3 h4 h5
  obtain ⟨a1, a2, -⟩ := labelValues M (p.eh 0) (p.xh 0 / p.eh 0) he hρ z hz
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)) h6
  have b1 : ∀ q : Si (side M 0), ‖(y 0).1 q‖ = p.xh 0 / p.eh 0 + z (Sum.inl q) := fun q => by rw [hy]; exact a1 q
  have b2 : ∀ q : Si (side M 0), (y 0).1 q ≠ 0 := fun q h => by
    have c1 := b1 q
    rw [h, norm_zero] at c1
    have c2 := hz.1 q
    linarith
  have b3 : ∀ b : Bo (side M 0), bondLab (p.eh 0) (cl (y 0).2) (y 0).1 b = z (Sum.inr b) := fun b => by
    unfold bondLab
    rw [hy]
    rw [div_eq_iff he.ne', mul_comm (z _)]
    exact a2 b
  refine congrArg₂ (· + ·) (sum_congr rfl fun q _ => ?_) ?_
  · rw [b1 q, add_sub_cancel_left]
  · refine sum_congr ?_ fun b _ => ?_
    · refine (Finset.ext fun b => ?_)
      exact ⟨fun h => ScP.mem_flt.2 ⟨h, b2 _, b2 _⟩, fun h => (ScP.mem_flt.1 h).1⟩
    · rw [b3 b]

end Labels

end

end EwP
end PaperLean

/-!
# Part G: the assembly for a family of structures; the components at unit scale
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace EwP

noncomputable section

open NewLeanP5 (dT)
open ShipGas NewLeanP5
open FsP (Agd)

section Core
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n : ℕ} {σ : Fam g} {w : ∀ c : ↥σ, HV n c.1} {y₀ : Yy (side M 0)} {yc : ∀ c : ↥σ, Yy (side M 0)}

/-- **the energy of the tower pays for all origins and for the labels.** -/
theorem core [LamR] (H : Cx P K n σ w y₀ yc) {Om ph : ℕ → ℝ} (T : TwH P.p (Tt P n σ w y₀) (Fg P n σ w y₀) (RR σ) (HO σ) Om ph)
    (h1 : ∀ h, h < g.N → 15 ≤ P.pk (h + 1) ∧ P.pk (h + 1) ≤ 1 / (10 ^ 4 * P.p.eh (h + 1)) ∧ P.p.xh (h + 1) ≤ 1) (h3 : P.p.xh 0 ≤ 1 / 20) {Pw : ℝ} (h4 : 0 < Pw) (h5 : Pw ≤ P.p.xh 0 / (3 * P.p.eh 0))
    (z : A0Var M → ℝ) (hy : y₀ = conf (P.p.eh 0) P.rho z) (hz : z ∈ rangeL (n := M) (P.p.eh 0) P.rho) (V fl : Finset (A0Var M)) (hV : ∀ u ∈ V, Gd (RR σ 0) u ∧ |z u| ≤ Pw) (hf : ∀ u ∈ fl, Pw ≤ |z u|) (hd : Disjoint V fl) :
    2 * (∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * ((∑ c : ↥σ, ((c.1.t h).1.card + (c.1.t h).2.1.card + (c.1.t h).2.2.card) : ℕ) : ℝ) + lamLo * P.p.xh 0 ^ 2 / 600 * (∑ u ∈ V, z u ^ 2 + Pw ^ 2 * fl.card)) - P.p.xh 0 ^ 2 * Pw ^ 2 * (RR σ 0).card ≤
      P.Etw σ (glu n σ w) y₀ + ∑ h ∈ range g.N, ∑ y₁ ∈ RR σ h, kerX (n := side M h) (Tt P n σ w y₀ h) (Tt P n σ w y₀ (h + 1)) y₁ + 1 / 2 * ∑ c : ↥σ, ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 y₀ (w c) q ^ 2 - P.fpr n c.1 y₀ (w c) q ^ 2) := by
  have a1 := sum_le_sum fun h (hh : h ∈ range g.N) => or_step H T (mem_range.1 hh) (h1 h (mem_range.1 hh)).1 (h1 h (mem_range.1 hh)).2.1 (h1 h (mem_range.1 hh)).2.2
  rw [← mul_sum, sum_add_distrib] at a1
  have a2 := flr_lab T h3 h4 h5 z hy hz (RR σ 0) rfl
  have a3 := lab_cnt (M := M) (RR σ 0) h4.le z V fl hV hf hd
  have a4 := total (w := w) (y₀ := y₀) (P := P) H.hσ H.hN T.e0
  simp only at a4
  have a5 : 0 ≤ lamLo * P.p.xh 0 ^ 2 / 300 := by positivity
  have a6 := mul_le_mul_of_nonneg_left a3 a5
  have a7 : 0 ≤ P.p.xh 0 ^ 2 * Pw ^ 2 * ((RR σ 0).card : ℝ) := by positivity
  set A : ℝ := ∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * ((∑ c : ↥σ, ((c.1.t h).1.card + (c.1.t h).2.1.card + (c.1.t h).2.2.card) : ℕ) : ℝ)
  set B : ℝ := ∑ u ∈ V, z u ^ 2 + Pw ^ 2 * fl.card
  set C : ℝ := ((RR σ 0).card : ℝ)
  have a8 : lamLo * P.p.xh 0 ^ 2 / 300 * B ≤ ∑ q ∈ univ \ RR σ 0, EE P.p.e₀ P.p.x₀ (Tt P n σ w y₀) (Fg P n σ w y₀) g.N 0 q + 7 / 300 * (P.p.xh 0 ^ 2 * Pw ^ 2 * C) := by
    refine a6.trans ?_
    rw [mul_add]
    refine add_le_add a2 ?_
    show lamLo * P.p.xh 0 ^ 2 / 300 * (7 * Pw ^ 2 * C) ≤ 7 / 300 * (P.p.xh 0 ^ 2 * Pw ^ 2 * C)
    have b1 : lamLo * (P.p.xh 0 ^ 2 * Pw ^ 2 * C) ≤ P.p.xh 0 ^ 2 * Pw ^ 2 * C := mul_le_of_le_one_left a7 lamLo_le_one
    linarith
  linarith

end Core

section Cmp
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR}
  {σ : Finset (P.cmp n sR hB).C} (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

theorem Rgc_fac [LamR] {c : Str g.p} {y : Yy (side M 0)} {w : HV n c} (H : P.Rgc n c y w K X ≠ 0) : TsP.thC P n c y w K ≠ 0 ∧ ∀ h ∈ range n, P.tC n c y w K h ≠ 0 := by
  rw [Rgc_eq, TsP.zC_eq] at H
  have h3 := left_ne_zero_of_mul H
  have h4 := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul H)
  have h5 := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h3)
  exact ⟨right_ne_zero_of_mul h5, prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h4))⟩

/-- the configuration of a component alone agrees with that of the family near its region. -/
theorem z_ag (hσ : (P.cmp n sR hB).Sep σ) (hs : P.s 0 + 1 ≤ g.ρw) {c : (P.cmp n sR hB).C} (hc : c ∈ σ) :
    Agd (HoP.S0 P c.1) (conf (P.p.eh 0) P.rho (IsP.zcl c x (w c)) : Yy (side M 0)) (cfgF P n σ x w) := by
  have key : ∀ z : Si M, z ∈ HoP.S0 P c.1 → (z : Si M) ∈ IsP.Wc c := fun z hz => by
    obtain ⟨z', hz', h1⟩ := (ScP.mem_flt.1 hz).2
    exact (SbP.mem_enl _ _ _).2 ⟨z', (FsP.mem_ovR0 c.1 z').1 hz', h1.trans hs⟩
  constructor
  · intro z hz
    show (((P.rho + IsP.zcl c x (w c) (Sum.inl z) : ℝ) : ℂ)) = ((P.rho + labF P n σ x w (Sum.inl z) : ℝ) : ℂ)
    rw [IsP.zcl_eq hσ x w hc (u := (Sum.inl z : A0Var M)) (key z hz)]
  · intro b hb _
    show Circle.exp (P.p.eh 0 * IsP.zcl c x (w c) (Sum.inr b)) = Circle.exp (P.p.eh 0 * labF P n σ x w (Sum.inr b))
    rw [IsP.zcl_eq hσ x w hc (u := (Sum.inr b : A0Var M)) (key b.1 hb)]

theorem fl_own {c : Str g.p} {u : A0Var M} (hu : u ∈ c.fl) : own u ∈ c.RN g.N g.bx g.ρf :=
  mem_union_right _ ((SbP.mem_enl _ _ _).2 ⟨own u, mem_image_of_mem _ hu, by rw [SbP.dT_self]; exact Nat.zero_le _⟩)

/-- what the cutoffs of the labels say. -/
theorem lab_ne [LamR] (hσ : (P.cmp n sR hB).Sep σ) (hP : ∀ c ∈ σ, IsP.phR P n sR hB c (IsP.zcl c x (w c)) ≠ 0) :
    (∀ u ∈ V1f P n σ, Gd (RR (famS P n σ) 0) u ∧ |labF P n σ x w u| ≤ P.Pw) ∧ (∀ u ∈ flF P n σ, P.Pw ≤ |labF P n σ x w u|) ∧ Disjoint (V1f P n σ) (flF P n σ) ∧ ∀ u ∈ V1f P n σ, labF P n σ x w u = x u := by
  have hff : ∀ u ∈ flF P n σ, ∃ c ∈ σ, u ∈ c.1.fl := fun u hu => mem_biUnion.1 hu
  have hfH : ∀ u ∈ flF P n σ, u ∈ (P.cmp n sR hB).HH σ := fun u hu => by
    obtain ⟨c, hc, h1⟩ := hff u hu
    exact (IsP.mem_HH u).2 ⟨c, hc, fl_own h1⟩
  have hV : ∀ u ∈ V1f P n σ, u ∈ lab ((P.cmp n sR hB).WW σ) ∧ u ∉ (P.cmp n sR hB).HH σ ∧ ∀ b, u = Sum.inr b → (b.1 + ev M b.2 : Si M) ∉ RR (famS P n σ) 0 := fun u hu => (ScP.mem_flt.1 hu).2
  refine ⟨fun u hu => ⟨⟨fun h => (hV u hu).2.1 ?_, (hV u hu).2.2⟩, ?_⟩, fun u hu => ?_, disjoint_left.2 fun u hu hu' => (hV u hu).2.1 (hfH u hu'), fun u hu => IsP.labF_out x w (hV u hu).2.1⟩
  · rw [IsP.RR_S hσ (Nat.zero_le _)] at h
    obtain ⟨c, hc, h1⟩ := mem_biUnion.1 h
    exact (IsP.mem_HH u).2 ⟨c, hc, IsP.RR0_sub c h1⟩
  · obtain ⟨h1, h2, _⟩ := hV u hu
    obtain ⟨c, hc, h3⟩ := (IsP.mem_WW _).1 ((IsP.mem_lab _ u).1 h1)
    have h4 : u ∉ c.1.fl := fun h => h2 ((IsP.mem_HH u).2 ⟨c, hc, fl_own h⟩)
    have h5 := prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (hP c hc))))) u (mem_sdiff.2 ⟨(IsP.mem_lab _ u).2 h3, h4⟩)
    rw [IsP.zcl_eq hσ x w hc h3 |> fun e => show chU P.Pw (IsP.zcl c x (w c)) u = if |labF P n σ x w u| ≤ P.Pw then 1 else 0 by unfold chU; rw [e]] at h5
    exact HoP.ite_ne h5
  · obtain ⟨c, hc, h1⟩ := hff u hu
    have h3 : own u ∈ IsP.Wc c := IsP.Rc_sub c (fl_own h1)
    have h5 := prod_ne_zero_iff.1 (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (hP c hc))))) u h1
    rw [IsP.zcl_eq hσ x w hc h3 |> fun e => show chU P.Pw (IsP.zcl c x (w c)) u = if |labF P n σ x w u| ≤ P.Pw then 1 else 0 by unfold chU; rw [e]] at h5
    by_contra hn
    exact h5 (by rw [if_pos (not_le.1 hn).le, sub_self])

/-- the held variables and the configurations of the components, as functions on the family of structures. -/
def wS (σ : Finset (P.cmp n sR hB).C) (w : ∀ c, (P.cmp n sR hB).Om c) : ∀ c : ↥(famS P n σ), HV n c.1 := IsP.eV σ fun c : ↥σ => (w c.1).1
def yS (σ : Finset (P.cmp n sR hB).C) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) : ∀ c : ↥(famS P n σ), Yy (side M 0) := fun c => conf (P.p.eh 0) P.rho (IsP.zcl ((IsP.eS σ).symm c).1 x (w ((IsP.eS σ).symm c).1))

theorem glu_S : glu n (famS P n σ) (wS σ w) = heldF P n σ w := IsP.glu_eV _ w fun _ => rfl

theorem cx_of [LamR] (hσ : (P.cmp n sR hB).Sep σ) (hN : g.N = n + 1) (hnm : ∃ D, HoP.Nm P K D) (h8 : ∀ h, h < g.N → 5 * (P.s h + 2) + 8 ≤ P.rh (h + 1)) (hcut : ∃ Cw, Cw ≤ K ∧ ∀ h, h < g.N → ScP.Cut P h Cw) (hs : P.s 0 + 1 ≤ g.ρw)
    (hR : ∀ c ∈ σ, P.Rgc n c.1 (conf (P.p.eh 0) P.rho (IsP.zcl c x (w c))) (w c).1 K X ≠ 0) : Cx P K n (famS P n σ) (wS σ w) (cfgF P n σ x w) (yS σ x w) := by
  refine ⟨IsP.isF hσ, hN, hnm, h8, hcut, fun c => ?_, fun c => ?_⟩
  · obtain ⟨c₀, rfl⟩ := (IsP.eS σ).surjective c
    unfold yS
    rw [Equiv.symm_apply_apply]
    exact z_ag x w hσ hs c₀.2
  · obtain ⟨c₀, rfl⟩ := (IsP.eS σ).surjective c
    unfold yS wS
    rw [Equiv.symm_apply_apply, IsP.eV_apply]
    exact Rgc_fac (hR c₀.1 c₀.2)

/-- sums over the components as sums over the family of structures. -/
theorem sum_S (f : ∀ c : Str g.p, HV n c → ℝ) : ∑ c : ↥(famS P n σ), f c.1 (wS σ w c) = ∑ c ∈ σ, f c.1 (w c).1 := by
  rw [← (IsP.eS σ).sum_comp, ← sum_coe_sort σ]
  exact sum_congr rfl fun c _ => by unfold wS; rw [IsP.eV_apply]; rfl

theorem nor_S (h : ℕ) : (∑ c : ↥(famS P n σ), ((c.1.t h).1.card + (c.1.t h).2.1.card + (c.1.t h).2.2.card) : ℕ) = nor P n σ h := by
  unfold nor
  rw [← (IsP.eS σ).sum_comp, ← sum_coe_sort σ]
  rfl

/-- the labels of a family are in the range. -/
theorem lab_rng (hσ : (P.cmp n sR hB).Sep σ) (hr : ∀ c ∈ σ, (w c).2 ∈ P.rgR c.1) {B : ℝ} (hx : ∀ u, u ∉ (P.cmp n sR hB).HH σ → |x u| ≤ B) (h1 : B < P.rho) (h2 : B < Real.pi / P.p.eh 0) : labF P n σ x w ∈ rangeL (n := M) (P.p.eh 0) P.rho := by
  have key : ∀ u, (∀ y, u = Sum.inl y → -P.rho < labF P n σ x w u) ∧ ∀ b, u = Sum.inr b → -(Real.pi / P.p.eh 0) < labF P n σ x w u ∧ labF P n σ x w u ≤ Real.pi / P.p.eh 0 := fun u => by
    by_cases h : u ∈ (P.cmp n sR hB).HH σ
    · obtain ⟨c, hc, h3⟩ := (IsP.mem_HH u).1 h
      rw [IsP.labF_in hσ x w hc ((IsP.mem_lab _ u).2 h3)]
      exact hr c hc ⟨u, (IsP.mem_lab _ u).2 h3⟩
    · rw [IsP.labF_out x w h]
      have h3 := abs_le.1 (hx u h)
      exact ⟨fun _ _ => by linarith, fun _ _ => ⟨by linarith, by linarith⟩⟩
  exact ⟨fun y => (key _).1 y rfl, fun b => (key _).2 b rfl⟩

/-- the statement for one family. -/
theorem fam_low [LamR] (hσ : (P.cmp n sR hB).Sep σ) (hN : g.N = n + 1) {Om ph : ℕ → ℝ} (H : Cx P K n (famS P n σ) (wS σ w) (cfgF P n σ x w) (yS σ x w))
    (T : TwH P.p (Tt P n (famS P n σ) (wS σ w) (cfgF P n σ x w)) (Fg P n (famS P n σ) (wS σ w) (cfgF P n σ x w)) (RR (famS P n σ)) (HO (famS P n σ)) Om ph)
    (h1 : ∀ h, h < g.N → 15 ≤ P.pk (h + 1) ∧ P.pk (h + 1) ≤ 1 / (10 ^ 4 * P.p.eh (h + 1)) ∧ P.p.xh (h + 1) ≤ 1) (h3 : P.p.xh 0 ≤ 1 / 20) (h4 : 0 < P.Pw) (h5 : P.Pw ≤ P.p.xh 0 / (3 * P.p.eh 0))
    (hz : labF P n σ x w ∈ rangeL (n := M) (P.p.eh 0) P.rho) (hP : ∀ c ∈ σ, IsP.phR P n sR hB c (IsP.zcl c x (w c)) ≠ 0) :
    let S := famS P n σ
    let y := P.tow S (heldF P n σ w) (cfgF P n σ x w)
    2 * gainF P n σ x - P.p.xh 0 ^ 2 * P.Pw ^ 2 * (RR S 0).card ≤ P.Etw S (heldF P n σ w) (cfgF P n σ x w) + ∑ h ∈ range g.N, ∑ y₁ ∈ RR S h, kerX (y h) (y (h + 1)) y₁ +
      1 / 2 * ∑ c ∈ σ, ∑ q ∈ (Pfc n c.1).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR S (n + 1)), (P.ftr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2 - P.fpr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2) := by
  intro S y
  obtain ⟨b1, b2, b3, b4⟩ := lab_ne x w hσ hP
  have b5 := core H T h1 h3 h4 h5 (labF P n σ x w) rfl hz (V1f P n σ) (flF P n σ) b1 b2 b3
  have b6 : ∑ u ∈ V1f P n σ, labF P n σ x w u ^ 2 = ∑ u ∈ V1f P n σ, x u ^ 2 := sum_congr rfl fun u hu => by rw [b4 u hu]
  have b7 : ∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * ((∑ c : ↥(famS P n σ), ((c.1.t h).1.card + (c.1.t h).2.1.card + (c.1.t h).2.2.card) : ℕ) : ℝ) = ∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h :=
    sum_congr rfl fun h _ => by rw [nor_S h]
  have b8 := sum_S (P := P) (n := n) (σ := σ) w fun c v => ∑ q ∈ TsP.PB n c, (P.ftr n c (cfgF P n σ x w) v q ^ 2 - P.fpr n c (cfgF P n σ x w) v q ^ 2)
  have b9 : ∑ c ∈ σ, ∑ q ∈ TsP.PB n c.1, (P.ftr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2 - P.fpr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2) =
      ∑ c ∈ σ, ∑ q ∈ (Pfc n c.1).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ RR S (n + 1)), (P.ftr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2 - P.fpr n c.1 (cfgF P n σ x w) (w c).1 q ^ 2) := by
    refine sum_congr rfl fun c hc => sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl
    have c1 : c.1 ∈ famS P n σ := mem_image_of_mem _ hc
    refine TsP.mem_PB.trans (Iff.trans ?_ ScP.mem_flt.symm)
    exact and_congr_right fun hq => not_congr (TsP.base_iff (IsP.isF hσ) (show n < g.N by omega) ⟨c.1, c1⟩ hq).symm
  rw [b6, b7, b8, b9] at b5
  have b10 : glu n (famS P n σ) (wS σ w) = heldF P n σ w := glu_S w
  unfold Tt at b5
  rw [b10] at b5
  exact b5

end Cmp

end

end EwP
end PaperLean

/-!
# Part H: the constants; `EnLow`
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

namespace EwP

/-- the numbers of all steps and the conclusion of `CutWin` at every height, from good parameters. -/
theorem nums_all [LamR] : RLem fun _ K _ => fun {_ _} _ {g} P => (∃ D, HoP.Nm P K D) ∧ ∃ Cw, Cw ≤ K ∧ ∀ h, h < g.N → ScP.Cut P h Cw := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨C, hC, HC⟩ := WiP.cen hδ hMc h0 h1 F1
  obtain ⟨Cc, _, HL⟩ := cenLaw δ Mc gM k hδ hMc h0 h1 F1 hol
  obtain ⟨Cw, cw, hCw, hcw, HW⟩ := cutWin δ Mc gM k hδ hMc h0 h1 F1
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A hA e1 e2 e3 e4 _ κ₁ ε _ _ => ⟨1, max 1000 (max C Cw), le_rfl, le_trans (by norm_num) (le_max_left _ _), fun K hK => ?_⟩⟩
  have hK1 : 1000 ≤ K := (le_max_left _ _).trans hK
  have hKC : C ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKw : Cw ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK0 : 0 < K := by linarith
  have hk2 : 0 < A.k.c₂ := A.k.c₂_pos
  have hgM := hA.gM_pos
  refine ⟨A.k.c₂ / K, by positivity, fun cR hcR hcR' => ⟨min (min (min 1 A.k.c₂) (min (A.gM / (80 * K) * cR) (1 / (40 * K ^ 2)))) (cw * cR), by positivity, fun M κ _ g P hG => ?_⟩⟩
  subst e1; subst e2; subst e3; subst e4
  have hη0 : 0 < min (min (min 1 A.k.c₂) (min (A.gM / (80 * K) * cR) (1 / (40 * K ^ 2)))) (cw * cR) := by positivity
  have d1 := min_le_left (min (min 1 A.k.c₂) (min (A.gM / (80 * K) * cR) (1 / (40 * K ^ 2)))) (cw * cR)
  have d2 := min_le_right (min (min 1 A.k.c₂) (min (A.gM / (80 * K) * cR) (1 / (40 * K ^ 2)))) (cw * cR)
  have hKc : K * cR ≤ A.k.c₂ := by rw [le_div_iff₀ hK0] at hcR'; linarith
  have f1 := d1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have f2 := d1.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hNm, _⟩ := HoP.nm_ok hA hC HC HL hK1 hKC hcR hKc hη0 f1 f2 (d1.trans ((min_le_right _ _).trans (min_le_left _ _))) (d1.trans ((min_le_right _ _).trans (min_le_right _ _))) hG
  refine ⟨⟨_, hNm⟩, Cw, hKw, fun h hh => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, _⟩ := ScP.step_ok hG hη0 f1 (show 100 ≤ K by linarith) hcR hKc f2 hcw d2 hh
  exact HW M g.N h (P.s h) hh P.p P.c₇ (P.pk (h + 1)) b1 b2 b3 b4 b5

section Num
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η δ₀ : ℝ}

/-- the numbers of the steps. -/
theorem pk_ok (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 4) {h : ℕ} (hh : h < g.N) : 15 ≤ P.pk (h + 1) ∧ P.pk (h + 1) ≤ 1 / (10 ^ 4 * P.p.eh (h + 1)) ∧ P.p.xh (h + 1) ≤ 1 := by
  have h1' : η ≤ 1 := h1.trans (by norm_num)
  have hL : (10 : ℝ) ^ 4 ≤ P.LL (h + 1) := by
    refine le_trans ?_ (H.L_large (h + 1) hh)
    rw [le_div_iff₀ h0]
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith
  have he := ScP.eh_pos H (h + 1)
  refine ⟨?_, ?_, ?_⟩
  · unfold RPar.pk
    calc (15 : ℝ) ≤ P.LL (h + 1) := by linarith
      _ = P.LL (h + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  · rw [le_div_iff₀ (by positivity)]
    have h2 : P.LL (h + 1) ^ 8 * P.p.eh (h + 1) ≤ η := ScP.e_small H h0 h1' (show h + 1 ≤ g.N by omega) (show 8 ≤ 100 by norm_num)
    unfold RPar.pk
    have h3 : η * 10 ^ 4 ≤ 1 := by rwa [le_div_iff₀ (by norm_num)] at h1
    calc _ = (P.LL (h + 1) ^ 8 * P.p.eh (h + 1)) * 10 ^ 4 := by ring
      _ ≤ η * 10 ^ 4 := by gcongr
      _ ≤ 1 := h3
  · have h2 := xh_le H (a := h + 1) (i := 0) (by omega)
    rw [pow_zero, mul_one, Nat.add_zero] at h2
    exact h2.trans h1'

/-- the numbers of the unit lattice. -/
theorem unit_ok (H : P.Good A K cR η) (h0 : 0 < η) (h1 : η ≤ 1 / 4) (hδ : 0 < δ₀) (hx : P.p.xh 0 = δ₀) {Ct : ℝ} (hCt : 1 ≤ Ct) (hl : -2 * Real.log δ₀ ≤ P.LL 0) (hl' : 4 * Real.log (2 * Ct) ≤ P.LL 0) :
    P.Pw ≤ P.p.xh 0 / (3 * P.p.eh 0) ∧ P.PL Ct < P.rho ∧ P.PL Ct < Real.pi / P.p.eh 0 := by
  have h1' : η ≤ 1 := by linarith
  have he := ScP.eh_pos H 0
  have hL0 := ScP.LL_one H h0 h1' (Nat.zero_le g.N)
  have hd : δ₀ ≤ η := hx ▸ H.x_le
  have hs : Real.sqrt (P.p.eh 0) ≤ δ₀ := by
    rw [ScP.eh_exp H 0, Real.sqrt_eq_rpow, ← Real.exp_mul]
    calc Real.exp (-P.LL 0 * (1 / 2)) ≤ Real.exp (Real.log δ₀) := Real.exp_le_exp.2 (by linarith)
      _ = δ₀ := Real.exp_log hδ
  have hss : Real.sqrt (P.p.eh 0) * Real.sqrt (P.p.eh 0) = P.p.eh 0 := Real.mul_self_sqrt he.le
  have hs0 := Real.sqrt_nonneg (P.p.eh 0)
  have hPw0 : 0 < P.Pw := by unfold RPar.Pw; positivity
  have h4 : Real.sqrt (P.p.eh 0) = Real.exp (-(P.LL 0 / 4)) * Real.exp (-(P.LL 0 / 4)) := by
    rw [← Real.exp_add, ScP.eh_exp H 0, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; congr 1; ring
  have h5 : Real.exp (-(P.LL 0 / 4)) ≤ 1 / (2 * Ct) := by
    calc Real.exp (-(P.LL 0 / 4)) ≤ Real.exp (-Real.log (2 * Ct)) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / (2 * Ct) := by rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  have h6 : P.Pw * Real.exp (-(P.LL 0 / 4)) ≤ 1 := by
    refine le_trans ?_ ((H.small 0 (Nat.zero_le _)).trans h1')
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL0 (by norm_num)) (Real.exp_pos _).le
  have h7 : P.PL Ct * P.p.eh 0 ≤ 1 / 2 * δ₀ := by
    unfold RPar.PL
    have b1 : 0 < Real.exp (-(P.LL 0 / 4)) := Real.exp_pos _
    have h4' : P.p.eh 0 = (Real.exp (-(P.LL 0 / 4)) * Real.exp (-(P.LL 0 / 4))) * Real.sqrt (P.p.eh 0) := by rw [← h4]; exact hss.symm
    calc Ct * P.Pw * P.p.eh 0 = Ct * P.Pw * ((Real.exp (-(P.LL 0 / 4)) * Real.exp (-(P.LL 0 / 4))) * Real.sqrt (P.p.eh 0)) := congrArg (Ct * P.Pw * ·) h4'
      _ = Ct * ((P.Pw * Real.exp (-(P.LL 0 / 4))) * Real.exp (-(P.LL 0 / 4))) * Real.sqrt (P.p.eh 0) := by ring
      _ ≤ Ct * (1 * (1 / (2 * Ct))) * δ₀ := by gcongr
      _ = 1 / 2 * δ₀ := by field_simp
  have hq := ScP.sq_small H h0 h1' (Nat.zero_le g.N) (show 4 ≤ 100 by norm_num)
  have hPw : P.Pw * P.p.eh 0 ≤ 1 / 4 * δ₀ := by
    unfold RPar.Pw
    calc P.LL 0 ^ 4 * P.p.eh 0 = (P.LL 0 ^ 4 * Real.sqrt (P.p.eh 0)) * Real.sqrt (P.p.eh 0) := by rw [mul_assoc, hss]
      _ ≤ (1 / 4) * δ₀ := mul_le_mul (hq.trans h1) hs hs0 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), hx]; linarith
  · unfold RPar.rho; rw [lt_div_iff₀ he, hx]; linarith
  · rw [lt_div_iff₀ he]; linarith [Real.pi_gt_three]

end Num

end EwP

/-- **T10 (iii) to (v).** Where no region factor vanishes, the energy of the tower of centres pays for the origins of all regions and for the labels. -/
theorem enLow [LamR] (h1 : StartF) (h2 : LocHyp) : EnLow := by
  refine TPre.use (RLem.and (towBd shiftBd) EwP.nums_all) (TPre.and h1 h2) fun A _ => ⟨100, by norm_num, fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1 / (10 ^ 4 * K ^ 8), by positivity, fun δ₀ hd _ => ⟨1, le_rfl, fun Ct hCt a b _ _ =>
    ⟨max (-2 * Real.log δ₀) (4 * Real.log (2 * Ct)), fun M κ _ g P hG hx hl H H' => ?_⟩⟩⟩⟩⟩
  obtain ⟨hT, hnm, hcut⟩ := H
  obtain ⟨h1, h2⟩ := H'
  intro n hN sR hB X κ' L E hE σ hσ hne x w hPhi hrg hdec
  have hN0 : 1 ≤ g.N := by omega
  have hK1 : 1 ≤ K := by linarith
  have hη0 : 0 < 1 / (10 ^ 4 * K ^ 8) := by positivity
  have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK1
  have hη4 : 1 / (10 ^ 4 * K ^ 8) ≤ 1 / 10 ^ 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hη1 : 1 / (10 ^ 4 * K ^ 8) ≤ 1 / 4 := hη4.trans (by norm_num)
  have hl1 := (le_max_left _ _).trans hl
  have hl2 := (le_max_right _ _).trans hl
  have hQ := IsP.nums_ok hG hη0 hη1 hK hd hx hl1 hN0
  obtain ⟨u1, u2, u3⟩ := EwP.unit_ok hG hη0 hη1 hd hx hCt hl1 hl2
  have hr25 := IsP.rh_25 hG hη0 (hη1.trans (by norm_num)) hK hN0
  have h8 : ∀ h, h < g.N → 5 * (P.s h + 2) + 8 ≤ P.rh (h + 1) := fun h hh => by
    have b1 := hG.rh_low (h + 1) (by omega) hh
    have b2 := ScP.LL_one hG hη0 (hη1.trans (by norm_num)) (show h + 1 ≤ g.N by omega)
    have b3 : (100 : ℝ) ≤ P.rh (h + 1) := le_trans (by nlinarith) b1
    have b4 : 100 ≤ P.rh (h + 1) := by exact_mod_cast b3
    have b5 := hG.s_eq h
    omega
  have hS : IsFam g (famS P n σ) := IsP.isF hσ
  -- the labels off the regions
  have hPL : 0 ≤ P.PL Ct := by unfold RPar.PL; have := hQ.Pw_one; positivity
  have hxB : ∀ u, u ∉ (P.cmp n sR hB).HH σ → |x u| ≤ P.PL Ct := fun u hu => by
    obtain ⟨q, _, h3⟩ := hdec u
    simp only [if_neg hu] at h3
    refine h3.trans (mul_le_of_le_one_right hPL (Real.exp_le_one_iff.2 ?_))
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by linarith))
  -- the factors of the components
  have hPhi' : ∀ c ∈ σ, P.Rgc n c.1 (conf (P.p.eh 0) P.rho (IsP.zcl c x (w c))) (w c).1 K X ≠ 0 ∧ IsP.phR P n sR hB c (IsP.zcl c x (w c)) ≠ 0 := fun c hc => by
    have h3 := hPhi c hc
    rw [hE.Phi, IsP.Phi_eq] at h3
    exact ⟨left_ne_zero_of_mul h3, Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h3)⟩
  have hCx := EwP.cx_of (K := K) (X := X) x w hσ hN hnm h8 hcut hQ.s_le fun c hc => (hPhi' c hc).1
  -- the held data are admissible, the tower is admissible
  obtain ⟨_, a2, a3, _⟩ := (h2 n hN sR hB X κ' L E hE).2.2 σ hσ x w hPhi
  have h9 : famS P n σ ∪ ∅ = famS P n σ := union_empty _
  have h10 := (h1 (famS P n σ) ∅ (by rw [h9]; exact hS) (disjoint_empty_right _) (heldF P n σ w) (labF P n σ x w) (fun u hu => by
    rw [h9] at hu
    have b1 : u ∉ (P.cmp n sR hB).HH σ := fun h => hu (by
      obtain ⟨c, hc, h3⟩ := (IsP.mem_HH u).1 h
      exact mem_biUnion.2 ⟨c.1, mem_image_of_mem _ hc, (IsP.mem_lab _ u).2 h3⟩)
    rw [IsP.labF_out x w b1]
    exact hxB u b1) (by rw [h9]; exact a2) (by rw [h9]; exact a3)).1
  rw [h9] at h10
  have h11 := hT (famS P n σ) (heldF P n σ w) (cfgF P n σ x w) hS h10.1 h10.2
  have hTw := EwP.twH_of hCx hG hη0 hK1 le_rfl (fun i => le_trans (by norm_num) (hr25 i)) (fun i hi q hq => by
    have h12 := (h11 i hi).2.2 q hq
    unfold EwP.Tt
    rw [EwP.glu_S w]
    exact h12)
  exact EwP.fam_low x w hσ hN hCx hTw (fun h hh => EwP.pk_ok hG hη0 hη4 hh) (hG.x_le.trans (hη4.trans (by norm_num))) (by linarith [hQ.Pw_one]) u1 (EwP.lab_rng x w hσ hrg hxB u2 u3) fun c hc => (hPhi' c hc).2

end

end PaperLean

#print axioms PaperLean.enLow
