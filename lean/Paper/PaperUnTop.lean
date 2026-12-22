import PaperFine
import PaperMinProof

/-!
# `LitGauge` from its two halves

* `HEx` : at every height `h < N` the minimisers `H` exist with their bounds.
* `CEx` : from bounds of `H` at the height `i + 1 ≤ N` the kernel `C` exists with its bound.
* **`litGauge_of : HEx → CEx → LitGauge`**, with the `M₁` of `HEx` (that of the scalar tool). The height `N` (`H = 1`) is trivial (`edge_top`).
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

/-- the clauses of `GKer` for `H` at one height. -/
structure HOk (M N h : ℕ) [NeZero M] (δ Mc : ℝ) (H : Bo (side M N) → Bo (side M h) → ℝ) : Prop where
  lan : ∀ b', IsLan N h (fun b => (H b b' : ℂ)) (Pi.single b' 1)
  le : ∀ b b', |H b b'| ≤ Mc * Real.exp (-δ * (NewLeanP5.dT (prj N h b.1) b'.1 : ℝ))
  dle : ∀ b b' ν, (5 : ℝ) ^ (N - h) * |H (b.1 + ev _ ν, b.2) b' - H b b'| ≤ Mc * Real.exp (-δ * (NewLeanP5.dT (prj N h b.1) b'.1 : ℝ))

/-- the clauses of `GKer` for `C` at the height `i + 1`, for a given `H` at this height. -/
structure COk (M N i : ℕ) [NeZero M] (δ Mc : ℝ) (H : Bo (side M N) → Bo (side M (i + 1)) → ℝ) (C : Bo (side M (i + 1)) → Bo (side M (i + 1)) → ℝ) : Prop where
  symm : ∀ b b', C b b' = C b' b
  avg : ∀ b', qbar (n := side M i) (fun b => (C b b' : ℂ)) = 0
  tree : ∀ b', ∀ b ∈ treeB (side M i), C b b' = 0
  inv : ∀ B : Bf M (i + 1), qbar (n := side M i) B = 0 → (∀ b ∈ treeB (side M i), B b = 0) → ∀ b',
    ((1 / 5 : ℝ) ^ (N - (i + 1)) : ℂ) * ∑ p, cur (fun b => ∑ e, (H b e : ℂ) * B e) p * cur (fun b => ∑ e, (H b e : ℂ) * (C e b' : ℂ)) p = B b'
  le : ∀ b b', |C b b'| ≤ Mc * Real.exp (-δ * (NewLeanP5.dT b.1 b'.1 : ℝ))

/-- **(H)** the minimisers and their bounds, uniformly in the level and the torus. -/
def HEx : Prop := ∃ (M₁ : ℕ) (δ Mc : ℝ), 0 < M₁ ∧ 0 < δ ∧ 1 ≤ Mc ∧ ∀ (M N h : ℕ) [NeZero M], 2 * M₁ ∣ M → h < N → ∃ H : Bo (side M N) → Bo (side M h) → ℝ, HOk M N h δ Mc H

/-- **(C)** the unit lattice kernels and their bounds, from the bounds of `H`. -/
def CEx : Prop := ∀ δ Mc : ℝ, 0 < δ → 1 ≤ Mc → ∃ δ' Mc' : ℝ, 0 < δ' ∧ 1 ≤ Mc' ∧ ∀ (M N i : ℕ) [NeZero M], i < N → ∀ H : Bo (side M N) → Bo (side M (i + 1)) → ℝ,
  HOk M N (i + 1) δ Mc H → ∃ C : Bo (side M (i + 1)) → Bo (side M (i + 1)) → ℝ, COk M N i δ' Mc' H C

/-! ## the finest height -/

theorem prj_top {M N : ℕ} [NeZero M] (x : Si (side M N)) : prj N N x = x := by
  unfold prj; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Si (side M i)) N x

theorem edge_top {M N : ℕ} [NeZero M] (A : Bf M N) : IsLan N N A A := by
  have hQ : ∀ B : Bf M N, Qb N N B = B := by
    intro B; unfold Qb; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Bf M i) N B
  refine ⟨hQ A, ?_, ?_⟩
  · intro β hβ; rw [hQ] at hβ; subst hβ; simp [cur]
  · intro lam hl
    have : lam = 0 := by
      funext y; have := hl y; simp only [prj_top] at this
      simpa [Finset.filter_eq'] using this
    subst this; simp [lapA]

theorem dT_step {n : ℕ} [NeZero n] (x : Si n) (ν : Fin 3) : NewLeanP5.dT x (x + ev n ν) ≤ 1 := MiP.dT_ev1 x ν

theorem hOk_top {M N : ℕ} [NeZero M] {δ Mc : ℝ} (hδ : 0 < δ) (hM : Real.exp δ ≤ Mc) : HOk M N N δ Mc fun b b' => if b = b' then 1 else 0 := by
  have hM0 : 0 ≤ Mc := (Real.exp_pos _).le.trans hM
  have key : ∀ x y : Si (side M N), NewLeanP5.dT x y ≤ 1 → (1 : ℝ) ≤ Mc * Real.exp (-δ * (NewLeanP5.dT x y : ℝ)) := fun x y h => by
    have h1 : (NewLeanP5.dT x y : ℝ) ≤ 1 := by exact_mod_cast h
    calc (1 : ℝ) = Real.exp δ * Real.exp (-δ) := by rw [← Real.exp_add]; simp
      _ ≤ Mc * Real.exp (-δ * (NewLeanP5.dT x y : ℝ)) := mul_le_mul hM (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le hM0
  have h0 : ∀ x : Si (side M N), NewLeanP5.dT x x ≤ 1 := fun x => by rw [MiP.dT_self]; exact Nat.zero_le _
  refine ⟨fun b' => ?_, fun b b' => ?_, fun b b' ν => ?_⟩
  · have e : (fun b : Bo (side M N) => (((if b = b' then (1 : ℝ) else 0) : ℝ) : ℂ)) = Pi.single b' 1 := by
      funext b; by_cases hb : b = b' <;> simp [hb, Pi.single_apply]
    rw [e]; exact edge_top _
  · rw [prj_top]
    by_cases hb : b = b'
    · rw [if_pos hb, abs_one, hb]; exact key _ _ (h0 _)
    · rw [if_neg hb, abs_zero]; positivity
  · rw [prj_top, Nat.sub_self, pow_zero, one_mul]
    by_cases e1 : ((b.1 + ev _ ν, b.2) : Bo (side M N)) = b'
    · have hk := key b.1 b'.1 (by rw [← e1]; exact dT_step _ _)
      refine le_trans ?_ hk; split_ifs <;> simp
    · by_cases e2 : b = b'
      · have hk := key b.1 b'.1 (by rw [← e2]; exact h0 _)
        refine le_trans ?_ hk; split_ifs <;> simp
      · rw [if_neg e1, if_neg e2, sub_zero, abs_zero]; positivity

/-! ## larger constants -/

theorem ex_mono {δ δ' Mc Mc' x : ℝ} (h1 : δ' ≤ δ) (h2 : Mc ≤ Mc') (h0 : 0 ≤ Mc) (hx : 0 ≤ x) : Mc * Real.exp (-δ * x) ≤ Mc' * Real.exp (-δ' * x) :=
  mul_le_mul h2 (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (h0.trans h2)

theorem HOk.mono {M N h : ℕ} [NeZero M] {δ δ' Mc Mc' : ℝ} {H : Bo (side M N) → Bo (side M h) → ℝ} (H0 : HOk M N h δ Mc H) (h1 : δ' ≤ δ) (h2 : Mc ≤ Mc') (h0 : 0 ≤ Mc) : HOk M N h δ' Mc' H :=
  ⟨H0.lan, fun b b' => (H0.le b b').trans (ex_mono h1 h2 h0 (Nat.cast_nonneg _)), fun b b' ν => (H0.dle b b' ν).trans (ex_mono h1 h2 h0 (Nat.cast_nonneg _))⟩

/-! ## the assembly -/

/-- **`LitGauge` from the two halves.** -/
theorem litGauge_of (h1 : HEx) (h2 : CEx) : LitGauge := by
  obtain ⟨M₁, δ₁, Mc₁, a0, a1, a2, H1⟩ := h1
  have hK : 1 ≤ max Mc₁ (Real.exp δ₁) := a2.trans (le_max_left _ _)
  obtain ⟨δ₂, Mc₂, b1, b2, H2⟩ := h2 δ₁ (max Mc₁ (Real.exp δ₁)) a1 hK
  refine ⟨M₁, min δ₁ δ₂, max (max Mc₁ (Real.exp δ₁)) Mc₂, a0, lt_min a1 b1, hK.trans (le_max_left _ _), fun M N _ hdiv => ?_⟩
  -- `H` at all heights
  have hH : ∀ h, ∃ H : Bo (side M N) → Bo (side M h) → ℝ, h ≤ N → HOk M N h δ₁ (max Mc₁ (Real.exp δ₁)) H := fun h => by
    rcases lt_trichotomy h N with h3 | rfl | h3
    · obtain ⟨H, hH⟩ := H1 M N h hdiv h3
      exact ⟨H, fun _ => hH.mono le_rfl (le_max_left _ _) (by linarith)⟩
    · exact ⟨_, fun _ => hOk_top a1 (le_max_right _ _)⟩
    · exact ⟨fun _ _ => 0, fun h4 => absurd h4 (not_le.2 h3)⟩
  choose H hH using hH
  -- `C` at the heights `1, …, N`
  have hC : ∀ h, ∃ C : Bo (side M h) → Bo (side M h) → ℝ, (∀ b b', C b b' = C b' b) ∧ ∀ i, i < N → ∀ e : h = i + 1, COk M N i δ₂ Mc₂ (H (i + 1)) (e ▸ C) := fun h => by
    rcases h with _ | i
    · exact ⟨fun _ _ => 0, fun _ _ => rfl, fun i _ e => absurd e (by omega)⟩
    · by_cases h3 : i < N
      · obtain ⟨C, hC⟩ := H2 M N i h3 (H (i + 1)) (hH _ h3)
        refine ⟨C, hC.symm, fun i' _ e => ?_⟩
        obtain rfl : i = i' := by omega
        exact hC
      · exact ⟨fun _ _ => 0, fun _ _ => rfl, fun i' h4 e => absurd h4 (by omega)⟩
  choose C hCs hC using hC
  have hCi : ∀ i, i < N → COk M N i δ₂ Mc₂ (H (i + 1)) (C (i + 1)) := fun i hi => hC (i + 1) i hi rfl
  refine ⟨⟨H, C, fun h hh => (hH h hh).lan, fun h hh b b' => ((hH h hh).le b b').trans (ex_mono (min_le_left _ _) (le_max_left _ _) (by linarith) (Nat.cast_nonneg _)),
    fun h hh b b' ν => ((hH h hh).dle b b' ν).trans (ex_mono (min_le_left _ _) (le_max_left _ _) (by linarith) (Nat.cast_nonneg _)), hCs, fun i hi => (hCi i hi).avg, fun i hi => (hCi i hi).tree,
    fun i hi => (hCi i hi).inv, fun i hi b b' => ((hCi i hi).le b b').trans (ex_mono (min_le_right _ _) (le_max_right _ _) (by linarith) (Nat.cast_nonneg _))⟩⟩

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.litGauge_of
