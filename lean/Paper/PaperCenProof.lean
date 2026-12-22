import PaperCenF
import PaperMinProof

/-!
# The centre of a step: proofs of `FoldLaw`, `FineFold`, `RadLaw`, `CenCov`, `CenLaw` (module `PaperCenF`)

A the folding map; B its lift to the finest lattice; C the radial gauge (a step along a run multiplies by one link: `runZ_succ`; links from plaquettes: `chain`, `rad_small`); D constant phases and uniqueness (`solv_c`, `cF_gauge`);
E the solution of the critical equations is a continuous function of small data (`solv_cont`: closed graph, compact values, uniqueness from `MinF1`), bounds of the averages; F locality, measurability, the laws of the centre.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! # Part A -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace CeP

noncomputable section

open NewLeanP5 (cd dT)

/-! ## the folding map -/

section
variable {n s : ℕ} [NeZero n]

/-- the folding map in terms of the value of the coordinate. -/
theorem foldZ_val (n s : ℕ) (a : ZMod n) : foldZ n s a = if a.val ≤ s then (a.val : ℤ) else if a.val + 3 * s + 1 ≤ n then (s : ℤ) else if a.val + s < n then (n : ℤ) - 2 * s - 1 - a.val else (a.val : ℤ) - n := by
  unfold foldZ; split_ifs <;> rfl

theorem val_succ (a : ZMod n) : (a.val + 1 < n ∧ (a + 1).val = a.val + 1) ∨ (a.val + 1 = n ∧ (a + 1).val = 0) := by
  have h1 := a.val_lt
  have h2 : (a + 1).val = (a.val + 1) % n := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rcases Nat.lt_or_ge (a.val + 1) n with h | h
  · exact Or.inl ⟨h, by rw [h2, Nat.mod_eq_of_lt h]⟩
  · have h3 : a.val + 1 = n := by omega
    exact Or.inr ⟨h3, by rw [h2, h3, Nat.mod_self]⟩

/-- a step changes the folded coordinate by at most 1. -/
theorem foldZ_succ (hn : 4 * s + 4 ≤ n) (a : ZMod n) : foldZ n s (a + 1) = foldZ n s a ∨ foldZ n s (a + 1) = foldZ n s a + 1 ∨ foldZ n s a = foldZ n s (a + 1) + 1 := by
  have h1 := a.val_lt
  rw [foldZ_val, foldZ_val]
  rcases val_succ a with ⟨h, h2⟩ | ⟨h, h2⟩ <;> rw [h2] <;> split_ifs <;> push_cast <;> omega

theorem foldZ_add (hn : 4 * s + 4 ≤ n) (a : ZMod n) (k : ℕ) : (foldZ n s (a + k) - foldZ n s a).natAbs ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := foldZ_succ hn (a + k)
    rw [show a + ((k + 1 : ℕ) : ZMod n) = a + k + 1 by push_cast; ring]
    omega

theorem foldZ_abs (hn : 4 * s + 4 ≤ n) (a : ZMod n) : (foldZ n s a).natAbs ≤ s := by
  have h1 := a.val_lt
  rw [foldZ_val]
  split_ifs <;> omega

theorem foldZ_lip (hn : 4 * s + 4 ≤ n) (a b : ZMod n) : (foldZ n s a - foldZ n s b).natAbs ≤ cd a b := by
  obtain ⟨k, hk, e⟩ := MiP.cd_ex a b
  rw [← e]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have : a = b + m := by rw [Int.cast_natCast] at hk; rw [hk]; ring
    rw [this, Int.natAbs_natCast]; exact foldZ_add hn b m
  · have : b = a + m := by rw [Int.cast_neg, Int.cast_natCast] at hk; linear_combination hk
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    have := foldZ_add hn a m
    omega

/-- on small integers the folding map is the identity. -/
theorem foldZ_int (hn : 4 * s + 4 ≤ n) (k : ℤ) (hk : k.natAbs ≤ s) : foldZ n s (k : ZMod n) = k := by
  rw [foldZ_val]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [Int.natAbs_natCast] at hk
    have : ((m : ℤ) : ZMod n).val = m := by rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [this, if_pos hk]
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hk
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have : ((-(m : ℤ) : ℤ) : ZMod n).val = n - m := by
      have e : ((-(m : ℤ) : ℤ) : ZMod n) = ((n - m : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    split_ifs <;> omega

theorem cd_int (a b : ZMod n) (h : cd a b ≤ s) : ∃ k : ℤ, k.natAbs ≤ s ∧ a = b + (k : ZMod n) := by
  obtain ⟨k, hk, e⟩ := MiP.cd_ex a b
  exact ⟨k, by omega, by rw [hk]; ring⟩

theorem foldZ_cast (hn : 4 * s + 4 ≤ n) (a b : ZMod n) (h : cd a b ≤ s) : ((foldZ n s (a - b) : ℤ) : ZMod n) = a - b := by
  obtain ⟨k, hk, rfl⟩ := cd_int a b h
  rw [add_sub_cancel_left, foldZ_int hn k hk]

theorem dT_le {x y : Si n} (h : ∀ i, cd (x i) (y i) ≤ s) : dT x y ≤ s := Finset.sup_le fun i _ => h i

theorem fold_ball (hn : 4 * s + 4 ≤ n) (y₀ x : Si n) : dT (fold s y₀ x) y₀ ≤ s :=
  dT_le fun i => (MiP.cd_cast (foldZ n s (x i - y₀ i)) (by simp [fold])).trans (foldZ_abs hn _)

theorem fold_id (hn : 4 * s + 4 ≤ n) (y₀ x : Si n) (h : dT x y₀ ≤ s) : fold s y₀ x = x := by
  funext i
  have h1 := foldZ_cast hn (x i) (y₀ i) ((MiP.cd_le x y₀ i).trans h)
  show y₀ i + _ = _
  rw [h1]; ring

theorem fold_lip (hn : 4 * s + 4 ≤ n) (y₀ x x' : Si n) : dT (fold s y₀ x) (fold s y₀ x') ≤ dT x x' := by
  refine Finset.sup_le fun i _ => ?_
  refine (MiP.cd_cast (foldZ n s (x i - y₀ i) - foldZ n s (x' i - y₀ i)) (by simp [fold])).trans ((foldZ_lip hn _ _).trans ?_)
  have : cd (x i - y₀ i) (x' i - y₀ i) = cd (x i) (x' i) := by simp [cd]
  rw [this]; exact MiP.cd_le x x' i

theorem ev_at (x : Si n) (μ : Fin 3) : (x + ev n μ) μ = x μ + 1 := by
  show x μ + (Pi.single μ 1 : Fin 3 → ZMod n) μ = _
  rw [Pi.single_eq_same]
theorem ev_ne (x : Si n) {μ i : Fin 3} (h : i ≠ μ) : (x + ev n μ) i = x i := by
  show x i + (Pi.single μ 1 : Fin 3 → ZMod n) i = _
  rw [Pi.single_eq_of_ne h, add_zero]

/-- the image of a bond that goes forwards. -/
theorem fold_fwd (y₀ x : Si n) (μ : Fin 3) (h : foldZ n s (x μ + 1 - y₀ μ) = foldZ n s (x μ - y₀ μ) + 1) : fold s y₀ x + ev n μ = fold s y₀ (x + ev n μ) := by
  funext i
  by_cases hi : i = μ
  · subst hi
    rw [ev_at]; simp only [fold]; rw [ev_at, h]; push_cast; ring
  · rw [ev_ne _ hi]; simp only [fold]; rw [ev_ne _ hi]

/-- the image of a bond that goes backwards. -/
theorem fold_bwd (y₀ x : Si n) (μ : Fin 3) (h : foldZ n s (x μ - y₀ μ) = foldZ n s (x μ + 1 - y₀ μ) + 1) : fold s y₀ (x + ev n μ) + ev n μ = fold s y₀ x := by
  funext i
  by_cases hi : i = μ
  · subst hi
    rw [ev_at]; simp only [fold]; rw [ev_at, h]; push_cast; ring
  · rw [ev_ne _ hi]; simp only [fold]; rw [ev_ne _ hi]

theorem foldA_in (hn : 4 * s + 4 ≤ n) (y₀ : Si n) (v : Bo n → Circle) (b : Bo n) (h1 : dT b.1 y₀ ≤ s) (h2 : dT (b.1 + ev n b.2) y₀ ≤ s) : foldA s y₀ v b = Complex.arg (v b) := by
  obtain ⟨x, μ⟩ := b
  obtain ⟨k, hk, e⟩ := cd_int (x μ) (y₀ μ) ((MiP.cd_le x y₀ μ).trans h1)
  obtain ⟨k', hk', e'⟩ := cd_int ((x + ev n μ) μ) (y₀ μ) ((MiP.cd_le (x + ev n μ) y₀ μ).trans h2)
  rw [ev_at] at e'
  have hf : foldZ n s (x μ - y₀ μ) = k := by rw [e, add_sub_cancel_left, foldZ_int hn k hk]
  have hf' : foldZ n s (x μ + 1 - y₀ μ) = k' := by rw [e', add_sub_cancel_left, foldZ_int hn k' hk']
  have h3 : ((k' - k - 1 : ℤ) : ZMod n) = 0 := by
    rw [e] at e'
    push_cast
    linear_combination -e'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  have h4 : k' = k + 1 := by
    obtain ⟨m, hm⟩ := h3
    have h5 : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · have : (n : ℤ) * m ≤ -n := by nlinarith
        omega
      · exact h
      · have : (n : ℤ) ≤ n * m := by nlinarith
        omega
    subst h5; omega
  simp only [foldA]
  rw [hf, hf', if_pos h4, fold_id hn y₀ x h1]

theorem foldA_ex (hn : 4 * s + 4 ≤ n) (hs : 1 ≤ s) (y₀ : Si n) (b : Bo n) : ∃ b' : Bo n, dT b'.1 y₀ ≤ s ∧ dT (b'.1 + ev n b'.2) y₀ ≤ s ∧
    ((∀ v : Bo n → Circle, foldA s y₀ v b = 0) ∨ (∀ v : Bo n → Circle, foldA s y₀ v b = Complex.arg (v b')) ∨ ∀ v : Bo n → Circle, foldA s y₀ v b = -Complex.arg (v b')) := by
  obtain ⟨x, μ⟩ := b
  by_cases h1 : foldZ n s (x μ + 1 - y₀ μ) = foldZ n s (x μ - y₀ μ) + 1
  · refine ⟨(fold s y₀ x, μ), fold_ball hn _ _, ?_, Or.inr (Or.inl fun v => ?_)⟩
    · show dT (fold s y₀ x + ev n μ) y₀ ≤ s
      rw [fold_fwd y₀ x μ h1]; exact fold_ball hn _ _
    · simp only [foldA]; rw [if_pos h1]
  by_cases h2 : foldZ n s (x μ - y₀ μ) = foldZ n s (x μ + 1 - y₀ μ) + 1
  · refine ⟨(fold s y₀ (x + ev n μ), μ), fold_ball hn _ _, ?_, Or.inr (Or.inr fun v => ?_)⟩
    · show dT (fold s y₀ (x + ev n μ) + ev n μ) y₀ ≤ s
      rw [fold_bwd y₀ x μ h2]; exact fold_ball hn _ _
    · simp only [foldA]; rw [if_neg h1, if_pos h2]
  · refine ⟨(y₀, 0), by rw [MiP.dT_self]; omega, ?_, Or.inl fun v => ?_⟩
    · show dT (y₀ + ev n 0) y₀ ≤ s
      rw [MiP.dT_comm]; exact (MiP.dT_ev1 _ _).trans hs
    · simp only [foldA]; rw [if_neg h1, if_neg h2]

end
end
end CeP

theorem foldLaw : FoldLaw := by
  intro n s _ hn hs y₀
  refine ⟨CeP.fold_ball hn y₀, CeP.fold_id hn y₀, CeP.fold_lip hn y₀, fun v => ⟨fun b h1 h2 => CeP.foldA_in hn y₀ v b h1 h2, fun b => ?_⟩, fun v v' h => ?_⟩
  · obtain ⟨b', h1, h2, h3⟩ := CeP.foldA_ex hn hs y₀ b
    refine ⟨b', ?_, h1, h2⟩
    rcases h3 with h3 | h3 | h3
    · exact Or.inl (h3 v)
    · exact Or.inr (by rw [h3 v])
    · exact Or.inr (by rw [h3 v, abs_neg])
  · funext b
    obtain ⟨b', h1, h2, h3⟩ := CeP.foldA_ex hn hs y₀ b
    have h4 := h b' h1 h2
    rcases h3 with h3 | h3 | h3 <;> rw [h3 v, h3 v'] <;> rw [h4]

end PaperLean

/-! # Part B -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace CeP

noncomputable section

open NewLeanP5 (cd dT)

/-! ## the fine lift -/

/-- the lift of the folding map: one coordinate, relative to the first fine coordinate of the block of the centre; `A` the fine coordinate, `S = s ℓ`. -/
def fF (S ℓ m A : ℕ) : ℤ := if A < S + ℓ then (A : ℤ) else if A + 3 * S + ℓ < m then (S : ℤ) + ℓ - 1 else if A + S < m then (m : ℤ) - 2 * S - 1 - A else (A : ℤ) - m

theorem fF_succ {S ℓ m : ℕ} [NeZero m] (hℓ : 0 < ℓ) (hm : 4 * S + 4 * ℓ ≤ m) (a : ZMod m) :
    fF S ℓ m (a + 1).val = fF S ℓ m a.val ∨ fF S ℓ m (a + 1).val = fF S ℓ m a.val + 1 ∨ fF S ℓ m a.val = fF S ℓ m (a + 1).val + 1 := by
  have h1 := a.val_lt
  unfold fF
  rcases val_succ a with ⟨h, h2⟩ | ⟨h, h2⟩ <;> rw [h2] <;> split_ifs <;> push_cast <;> omega

theorem fF_add {S ℓ m : ℕ} [NeZero m] (hℓ : 0 < ℓ) (hm : 4 * S + 4 * ℓ ≤ m) (a : ZMod m) (k : ℕ) : (fF S ℓ m (a + k).val - fF S ℓ m a.val).natAbs ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := fF_succ hℓ hm (a + k)
    rw [show a + ((k + 1 : ℕ) : ZMod m) = a + k + 1 by push_cast; ring]
    omega

theorem fF_lip {S ℓ m : ℕ} [NeZero m] (hℓ : 0 < ℓ) (hm : 4 * S + 4 * ℓ ≤ m) (a b : ZMod m) : (fF S ℓ m a.val - fF S ℓ m b.val).natAbs ≤ cd a b := by
  obtain ⟨k, hk, e⟩ := MiP.cd_ex a b
  rw [← e]
  obtain ⟨r, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have : a = b + r := by rw [Int.cast_natCast] at hk; rw [hk]; ring
    rw [this, Int.natAbs_natCast]; exact fF_add hℓ hm b r
  · have : b = a + r := by rw [Int.cast_neg, Int.cast_natCast] at hk; linear_combination hk
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    have := fF_add hℓ hm a r
    omega

/-- the block of an integer. -/
theorem val_div {n ℓ m : ℕ} [NeZero n] [NeZero m] (hℓ : 0 < ℓ) (hm : m = n * ℓ) (c r : ℤ) (h0 : 0 ≤ r) (h1 : r < ℓ) : ((((ℓ * c + r : ℤ) : ZMod m).val / ℓ : ℕ) : ZMod n) = (c : ZMod n) := by
  set z : ZMod m := ((ℓ * c + r : ℤ) : ZMod m) with hz
  have h2 : ((z.val : ℤ) : ZMod m) = ((ℓ * c + r : ℤ) : ZMod m) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
  obtain ⟨t, ht⟩ := h2
  have hm' : (m : ℤ) = n * ℓ := by exact_mod_cast hm
  have h3 : (z.val : ℤ) = ℓ * (c - n * t) + r := by rw [hm'] at ht; linear_combination -ht
  have h4 : ((z.val / ℓ : ℕ) : ℤ) = c - n * t := by
    rw [Int.natCast_ediv, h3, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1, add_zero]
  have h5 : ((z.val / ℓ : ℕ) : ZMod n) = (((z.val / ℓ : ℕ) : ℤ) : ZMod n) := by rw [Int.cast_natCast]
  rw [h5, h4]; push_cast; rw [ZMod.natCast_self]; ring

/-- the lift lies over the folding map: one coordinate. -/
theorem fF_div {n s ℓ : ℕ} [NeZero n] (hℓ : 0 < ℓ) (hn : 4 * s + 4 ≤ n) {A : ℕ} (hA : A < n * ℓ) :
    ∃ r : ℤ, 0 ≤ r ∧ r < ℓ ∧ fF (s * ℓ) ℓ (n * ℓ) A = ℓ * foldZ n s ((A / ℓ : ℕ) : ZMod n) + r := by
  have ha : A / ℓ < n := (Nat.div_lt_iff_lt_mul hℓ).2 hA
  have h1 := Nat.div_add_mod A ℓ
  have h2 := Nat.mod_lt A hℓ
  set a := A / ℓ
  set r := A % ℓ
  rw [foldZ_val, ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  unfold fF
  have hm : ∀ {u v : ℕ}, u ≤ v → ℓ * u ≤ ℓ * v := fun h => Nat.mul_le_mul_left ℓ h
  have e1 : s * ℓ = ℓ * s := mul_comm _ _
  have e2 : n * ℓ = ℓ * n := mul_comm _ _
  rw [e1, e2]
  by_cases c1 : a ≤ s
  · have := hm c1
    rw [if_pos c1, if_pos (by omega)]
    exact ⟨r, by omega, by omega, by rw [← h1]; push_cast; ring⟩
  have h3 := hm (show s + 1 ≤ a by omega)
  rw [mul_add, mul_one] at h3
  rw [if_neg c1, if_neg (by omega)]
  by_cases c2 : a + 3 * s + 1 ≤ n
  · have h4 := hm c2
    have e3 : ℓ * (a + 3 * s + 1) = ℓ * a + 3 * (ℓ * s) + ℓ := by ring
    rw [e3] at h4
    rw [if_pos c2]
    by_cases c3 : A + 3 * (ℓ * s) + ℓ < ℓ * n
    · rw [if_pos c3]
      exact ⟨ℓ - 1, by omega, by omega, by push_cast; ring⟩
    · -- the last block of the constant part runs backwards
      have h5 : a + 3 * s + 1 = n := by
        by_contra hne
        have h6 := hm (show a + 3 * s + 2 ≤ n by omega)
        have e4 : ℓ * (a + 3 * s + 2) = ℓ * a + 3 * (ℓ * s) + 2 * ℓ := by ring
        rw [e4] at h6; omega
      have h6 : ℓ * n = ℓ * a + 3 * (ℓ * s) + ℓ := by rw [← h5, e3]
      rw [if_neg c3, if_pos (by omega)]
      refine ⟨ℓ - 1 - r, by omega, by omega, ?_⟩
      rw [h6, ← h1]; push_cast; ring
  · have h4 := hm (show n ≤ a + 3 * s by omega)
    have e3 : ℓ * (a + 3 * s) = ℓ * a + 3 * (ℓ * s) := by ring
    rw [e3] at h4
    rw [if_neg c2, if_neg (by omega)]
    by_cases c3 : a + s < n
    · have h5 := hm (show a + s + 1 ≤ n by omega)
      have e4 : ℓ * (a + s + 1) = ℓ * a + ℓ * s + ℓ := by ring
      rw [e4] at h5
      rw [if_pos c3, if_pos (by omega)]
      refine ⟨ℓ - 1 - r, by omega, by omega, ?_⟩
      rw [← h1]; push_cast; ring
    · have h5 := hm (show n ≤ a + s by omega)
      rw [mul_add] at h5
      rw [if_neg c3, if_neg (by omega)]
      refine ⟨r, by omega, by omega, ?_⟩
      rw [← h1]; push_cast; ring

/-- over the ball the lift is the identity. -/
theorem fF_id {n s ℓ : ℕ} [NeZero n] (hℓ : 0 < ℓ) (hn : 4 * s + 4 ≤ n) (z : ZMod (n * ℓ)) (hz : cd (((z.val / ℓ : ℕ) : ZMod n)) 0 ≤ s) :
    ((fF (s * ℓ) ℓ (n * ℓ) z.val : ℤ) : ZMod (n * ℓ)) = z := by
  have : NeZero (n * ℓ) := ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n)) hℓ).ne'⟩
  have hA := z.val_lt
  have ha : z.val / ℓ < n := (Nat.div_lt_iff_lt_mul hℓ).2 hA
  have h1 := Nat.div_add_mod z.val ℓ
  have h2 := Nat.mod_lt z.val hℓ
  have hv : z = ((z.val : ℤ) : ZMod (n * ℓ)) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hm : ∀ {u v : ℕ}, u ≤ v → ℓ * u ≤ ℓ * v := fun h => Nat.mul_le_mul_left ℓ h
  have e1 : s * ℓ = ℓ * s := mul_comm _ _
  have e2 : n * ℓ = ℓ * n := mul_comm _ _
  have h3 : z.val / ℓ ≤ s ∨ n ≤ z.val / ℓ + s := by
    have h4 : ((z.val / ℓ : ℕ) : ZMod n).val = z.val / ℓ := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
    simp only [cd, sub_zero, zero_sub] at hz
    rcases min_le_iff.1 hz with h | h
    · left; rwa [h4] at h
    · by_cases h0 : ((z.val / ℓ : ℕ) : ZMod n) = 0
      · left; rw [h0, ZMod.val_zero] at h4; omega
      · right; have : NeZero ((z.val / ℓ : ℕ) : ZMod n) := ⟨h0⟩
        rw [ZMod.val_neg_of_ne_zero, h4] at h; omega
  unfold fF
  set a := z.val / ℓ
  rcases h3 with h3 | h3
  · have := hm h3
    rw [if_pos (by omega)]; exact hv.symm
  · have h5 := hm h3
    rw [mul_add] at h5
    have h6 := hm hn
    have e4 : ℓ * (4 * s + 4) = 4 * (ℓ * s) + 4 * ℓ := by ring
    rw [e4] at h6
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.cast_sub, Int.cast_natCast (n * ℓ), ZMod.natCast_self, sub_zero]; exact hv.symm

/-- the coordinates of the site of the height `i` over a fine site. -/
theorem prj_val {M N : ℕ} [NeZero M] {i : ℕ} (hi : i ≤ N) (x : Si (side M N)) (j : Fin 3) : prj N i x j = (((x j).val / 5 ^ (N - i) : ℕ) : ZMod (side M i)) := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [MiP.prj_self, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
  | succ k ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    rw [MiP.prj_lt (by omega)]
    show (((prj N (i + 1) x j).val / 5 : ℕ) : ZMod (side M i)) = _
    have h2 := (x j).val_lt
    have h3 : side M N = side M (i + 1) * 5 ^ k := by rw [sideEq, sideEq, mul_assoc, ← pow_add]; congr 2; omega
    have h4 : (x j).val / 5 ^ k < side M (i + 1) := (Nat.div_lt_iff_lt_mul (by positivity)).2 (h3 ▸ h2)
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt h4, Nat.div_div_eq_div_mul, pow_succ]

theorem fine_aux {n ℓ m s : ℕ} [NeZero n] [NeZero m] (hℓ : 0 < ℓ) (hm : m = n * ℓ) (hn : 4 * s + 4 ≤ n) (y : ZMod n) (z : ZMod m) :
    ((((((ℓ * y.val : ℕ) : ZMod m) + ((fF (s * ℓ) ℓ m (z - ((ℓ * y.val : ℕ) : ZMod m)).val : ℤ) : ZMod m)).val / ℓ : ℕ) : ZMod n) = y + ((foldZ n s (((z.val / ℓ : ℕ) : ZMod n) - y) : ℤ) : ZMod n)) ∧
    (cd ((z.val / ℓ : ℕ) : ZMod n) y ≤ s → ((ℓ * y.val : ℕ) : ZMod m) + ((fF (s * ℓ) ℓ m (z - ((ℓ * y.val : ℕ) : ZMod m)).val : ℤ) : ZMod m) = z) := by
  subst hm
  set Y : ZMod (n * ℓ) := ((ℓ * y.val : ℕ) : ZMod (n * ℓ)) with hY
  set A := (z - Y).val with hA
  have hAl : A < n * ℓ := (z - Y).val_lt
  have h1 := Nat.div_add_mod A ℓ
  have h2 := Nat.mod_lt A hℓ
  have h3 : ((z.val / ℓ : ℕ) : ZMod n) = y + ((A / ℓ : ℕ) : ZMod n) := by
    have h4 : z = ((ℓ * ((y.val + (A / ℓ : ℕ) : ℕ) : ℤ) + (A % ℓ : ℕ) : ℤ) : ZMod (n * ℓ)) := by
      have h5 : z = Y + ((A : ℕ) : ZMod (n * ℓ)) := by rw [hA, ZMod.natCast_zmod_val]; ring
      rw [h5, hY, ← Nat.cast_add, show ℓ * y.val + A = ℓ * (y.val + A / ℓ) + A % ℓ by rw [mul_add]; omega, ← Int.cast_natCast]
      congr 1
    have h6 := val_div (n := n) (m := n * ℓ) hℓ rfl ((y.val + (A / ℓ : ℕ) : ℕ) : ℤ) ((A % ℓ : ℕ) : ℤ) (by omega) (by omega)
    rw [← h4] at h6
    rw [h6, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · obtain ⟨r, r0, r1, hr⟩ := fF_div (s := s) hℓ hn hAl
    rw [hr, h3, add_sub_cancel_left, hY]
    have h6 := val_div (n := n) (m := n * ℓ) hℓ rfl (y.val + foldZ n s ((A / ℓ : ℕ) : ZMod n)) r r0 r1
    have h7 : (((ℓ * y.val : ℕ) : ZMod (n * ℓ)) + ((ℓ * foldZ n s ((A / ℓ : ℕ) : ZMod n) + r : ℤ) : ZMod (n * ℓ))) = ((ℓ * (y.val + foldZ n s ((A / ℓ : ℕ) : ZMod n)) + r : ℤ) : ZMod (n * ℓ)) := by
      push_cast; ring
    rw [h7, h6]; push_cast; rw [ZMod.natCast_zmod_val]
  · intro h
    rw [h3] at h
    have h8 : cd (((A / ℓ : ℕ) : ZMod n)) 0 ≤ s := by
      have : cd (y + ((A / ℓ : ℕ) : ZMod n)) y = cd (((A / ℓ : ℕ) : ZMod n)) 0 := by simp [cd]
      rwa [this] at h
    rw [hA, fF_id hℓ hn (z - Y) h8]; ring

end
end CeP

theorem fineFold : FineFold := by
  intro M N i s _ hi hn hs y₀
  have hℓ : 0 < 5 ^ (N - i) := by positivity
  have hm : side M N = side M i * 5 ^ (N - i) := by rw [sideEq, sideEq, mul_assoc, ← pow_add]; congr 2; omega
  have hm4 : 4 * (s * 5 ^ (N - i)) + 4 * 5 ^ (N - i) ≤ side M N := by
    rw [hm]; calc _ = (4 * s + 4) * 5 ^ (N - i) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hn
  refine ⟨fun x j => ((5 ^ (N - i) * (y₀ j).val : ℕ) : ZMod (side M N)) + ((CeP.fF (s * 5 ^ (N - i)) (5 ^ (N - i)) (side M N) (x j - ((5 ^ (N - i) * (y₀ j).val : ℕ) : ZMod (side M N))).val : ℤ) : ZMod (side M N)), fun x x' => ?_, fun x => ?_, fun x hx => ?_⟩
  · refine Finset.sup_le fun j _ => ?_
    refine (MiP.cd_cast (CeP.fF (s * 5 ^ (N - i)) (5 ^ (N - i)) (side M N) (x j - ((5 ^ (N - i) * (y₀ j).val : ℕ) : ZMod (side M N))).val -
      CeP.fF (s * 5 ^ (N - i)) (5 ^ (N - i)) (side M N) (x' j - ((5 ^ (N - i) * (y₀ j).val : ℕ) : ZMod (side M N))).val) (by push_cast; ring)).trans ((CeP.fF_lip hℓ hm4 _ _).trans ?_)
    have : ∀ a b c : ZMod (side M N), NewLeanP5.cd (a - c) (b - c) = NewLeanP5.cd a b := fun a b c => by simp [NewLeanP5.cd]
    rw [this]; exact MiP.cd_le x x' j
  · funext j
    rw [CeP.prj_val hi]
    have := (CeP.fine_aux hℓ hm hn (y₀ j) (x j)).1
    rw [this, ← CeP.prj_val hi]; rfl
  · funext j
    refine (CeP.fine_aux hℓ hm hn (y₀ j) (x j)).2 ?_
    rw [← CeP.prj_val hi]; exact (MiP.cd_le _ _ j).trans hx

end PaperLean

/-! # Part C -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace CeP

noncomputable section

open NewLeanP5 (cd dT)

/-! ## the radial gauge -/

section
variable {n : ℕ} [NeZero n]

theorem runZ_zero (v : Bo n → Circle) (x : Si n) (μ : Fin 3) : runZ v x μ 0 = 1 := by simp [runZ]

theorem runZ_succ (v : Bo n → Circle) (x : Si n) (μ : Fin 3) (t : ℤ) : runZ v x μ (t + 1) = runZ v x μ t * v (x + t • ev n μ, μ) := by
  rcases lt_or_ge t 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = -((m + 1 : ℕ) : ℤ) := ⟨(-t).toNat - 1, by omega⟩
    have e1 : runZ v x μ (-((m + 1 : ℕ) : ℤ)) = ∏ j ∈ range (m + 1), (v (x - (j + 1) • ev n μ, μ))⁻¹ := by
      unfold runZ; rw [if_neg (by omega), neg_neg, Int.toNat_natCast]
    have e2 : runZ v x μ (-((m + 1 : ℕ) : ℤ) + 1) = ∏ j ∈ range m, (v (x - (j + 1) • ev n μ, μ))⁻¹ := by
      rw [show (-((m + 1 : ℕ) : ℤ) + 1) = -(m : ℤ) by push_cast; ring]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [runZ]
      · unfold runZ; rw [if_neg (by omega), neg_neg, Int.toNat_natCast]
    rw [e1, e2, Finset.prod_range_succ, neg_smul, natCast_zsmul, ← sub_eq_add_neg, inv_mul_cancel_right]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    unfold runZ
    rw [if_pos (by omega), if_pos (by omega), show ((m : ℤ) + 1).toNat = m + 1 by omega, Int.toNat_natCast, Finset.prod_range_succ, natCast_zsmul]

/-- two functions on the integers with the same quotients are equal. -/
theorem int_ext {G : Type} [CommGroup G] (f g a : ℤ → G) (h0 : f 0 = g 0) (hf : ∀ t, f (t + 1) = f t * a t) (hg : ∀ t, g (t + 1) = g t * a t) (t : ℤ) : f t = g t := by
  induction t using Int.induction_on with
  | zero => exact h0
  | succ i ih => rw [hf, hg, ih]
  | pred i ih =>
    have h1 := hf (-(i : ℤ) - 1); have h2 := hg (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    exact mul_right_cancel (h1.symm.trans (ih.trans h2))

theorem runZ_gauge (lam : Si n → Circle) (v : Bo n → Circle) (x : Si n) (μ : Fin 3) (t : ℤ) : runZ (guC lam v) x μ t = lam x * runZ v x μ t * (lam (x + t • ev n μ))⁻¹ := by
  refine int_ext (fun t => runZ (guC lam v) x μ t) (fun t => lam x * runZ v x μ t * (lam (x + t • ev n μ))⁻¹) (fun t => guC lam v (x + t • ev n μ, μ)) ?_ (fun t => runZ_succ _ _ _ _) (fun t => ?_) t
  · simp [runZ_zero]
  · show lam x * runZ v x μ (t + 1) * (lam (x + (t + 1) • ev n μ))⁻¹ = lam x * runZ v x μ t * (lam (x + t • ev n μ))⁻¹ * (lam (x + t • ev n μ) * v (x + t • ev n μ, μ) * (lam (x + t • ev n μ + ev n μ))⁻¹)
    rw [runZ_succ, add_smul, one_smul, ← add_assoc]
    generalize lam (x + t • ev n μ) = p
    generalize lam (x + t • ev n μ + ev n μ) = q
    generalize v (x + t • ev n μ, μ) = r
    generalize runZ v x μ t = R
    generalize lam x = l
    calc l * (R * r) * q⁻¹ = l * R * (p⁻¹ * p) * r * q⁻¹ := by rw [inv_mul_cancel, mul_one, mul_assoc l R r]
      _ = _ := by simp only [mul_assoc]

/-- the point with the integer coordinates `a, b, c` relative to `y₀`. -/
def pZ (y₀ : Si n) (a b c : ℤ) : Si n := y₀ + c • ev n 2 + b • ev n 1 + a • ev n 0

theorem zev (k : ℤ) (μ i : Fin 3) : (k • ev n μ) i = if i = μ then (k : ZMod n) else 0 := by
  show (k • (Pi.single μ 1 : Fin 3 → ZMod n)) i = _
  rw [Pi.smul_apply, Pi.single_apply]; split_ifs <;> simp

theorem pZ_0 (y₀ : Si n) (a b c : ℤ) : pZ y₀ a b c 0 = y₀ 0 + (a : ZMod n) := by
  show y₀ 0 + (c • ev n 2) 0 + (b • ev n 1) 0 + (a • ev n 0) 0 = _
  rw [zev, zev, zev]; simp
theorem pZ_1 (y₀ : Si n) (a b c : ℤ) : pZ y₀ a b c 1 = y₀ 1 + (b : ZMod n) := by
  show y₀ 1 + (c • ev n 2) 1 + (b • ev n 1) 1 + (a • ev n 0) 1 = _
  rw [zev, zev, zev]; simp
theorem pZ_2 (y₀ : Si n) (a b c : ℤ) : pZ y₀ a b c 2 = y₀ 2 + (c : ZMod n) := by
  show y₀ 2 + (c • ev n 2) 2 + (b • ev n 1) 2 + (a • ev n 0) 2 = _
  rw [zev, zev, zev]; simp
theorem pZ_e0 (y₀ : Si n) (a b c : ℤ) : pZ y₀ a b c + ev n 0 = pZ y₀ (a + 1) b c := by simp only [pZ, add_smul, one_smul]; abel
theorem pZ_e1 (y₀ : Si n) (a b c : ℤ) : pZ y₀ a b c + ev n 1 = pZ y₀ a (b + 1) c := by simp only [pZ, add_smul, one_smul]; abel
theorem pZ_e2 (y₀ : Si n) (a b c : ℤ) : pZ y₀ a b c + ev n 2 = pZ y₀ a b (c + 1) := by simp only [pZ, add_smul, one_smul]; abel

theorem eq_pZ (y₀ x : Si n) {a b c : ℤ} (ha : x 0 = y₀ 0 + a) (hb : x 1 = y₀ 1 + b) (hc : x 2 = y₀ 2 + c) : x = pZ y₀ a b c := by
  funext i
  fin_cases i
  · exact ha.trans (pZ_0 y₀ a b c).symm
  · exact hb.trans (pZ_1 y₀ a b c).symm
  · exact hc.trans (pZ_2 y₀ a b c).symm

theorem ex_pZ {s : ℕ} (y₀ x : Si n) (h : dT x y₀ ≤ s) : ∃ a b c : ℤ, a.natAbs ≤ s ∧ b.natAbs ≤ s ∧ c.natAbs ≤ s ∧ x = pZ y₀ a b c := by
  obtain ⟨a, ha, ea⟩ := cd_int _ _ ((MiP.cd_le x y₀ 0).trans h)
  obtain ⟨b, hb, eb⟩ := cd_int _ _ ((MiP.cd_le x y₀ 1).trans h)
  obtain ⟨c, hc, ec⟩ := cd_int _ _ ((MiP.cd_le x y₀ 2).trans h)
  exact ⟨a, b, c, ha, hb, hc, eq_pZ y₀ x ea eb ec⟩

theorem dT_pZ {s : ℕ} (y₀ : Si n) {a b c : ℤ} (ha : a.natAbs ≤ s) (hb : b.natAbs ≤ s) (hc : c.natAbs ≤ s) : dT (pZ y₀ a b c) y₀ ≤ s := by
  refine dT_le fun i => ?_
  fin_cases i
  · show cd (pZ y₀ a b c 0) (y₀ 0) ≤ s
    exact (MiP.cd_cast a (by rw [pZ_0]; ring)).trans ha
  · show cd (pZ y₀ a b c 1) (y₀ 1) ≤ s
    exact (MiP.cd_cast b (by rw [pZ_1]; ring)).trans hb
  · show cd (pZ y₀ a b c 2) (y₀ 2) ≤ s
    exact (MiP.cd_cast c (by rw [pZ_2]; ring)).trans hc

theorem vma {k : ℤ} (hk : 2 * k.natAbs < n) : ((k : ZMod n)).valMinAbs = k := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, by constructor <;> omega⟩

theorem radG_eq (v : Bo n → Circle) (y₀ x : Si n) : radG v y₀ x = runZ v y₀ 2 (x 2 - y₀ 2).valMinAbs * runZ v (y₀ + (x 2 - y₀ 2).valMinAbs • ev n 2) 1 (x 1 - y₀ 1).valMinAbs *
    runZ v (y₀ + (x 2 - y₀ 2).valMinAbs • ev n 2 + (x 1 - y₀ 1).valMinAbs • ev n 1) 0 (x 0 - y₀ 0).valMinAbs := rfl

theorem radG_pZ {s : ℕ} (hn : 4 * s + 4 ≤ n) (v : Bo n → Circle) (y₀ : Si n) {a b c : ℤ} (ha : a.natAbs ≤ s) (hb : b.natAbs ≤ s) (hc : c.natAbs ≤ s) :
    radG v y₀ (pZ y₀ a b c) = runZ v y₀ 2 c * runZ v (y₀ + c • ev n 2) 1 b * runZ v (y₀ + c • ev n 2 + b • ev n 1) 0 a := by
  rw [radG_eq, pZ_0, pZ_1, pZ_2, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left, vma (by omega), vma (by omega), vma (by omega)]

theorem radG_self (v : Bo n → Circle) (y₀ : Si n) : radG v y₀ y₀ = 1 := by
  rw [radG_eq]; simp [runZ_zero]

theorem radG_gauge (lam : Si n → Circle) (v : Bo n → Circle) (y₀ x : Si n) : radG (guC lam v) y₀ x = lam y₀ * radG v y₀ x * (lam x)⁻¹ := by
  rw [radG_eq, radG_eq]
  have hx : y₀ + (x 2 - y₀ 2).valMinAbs • ev n 2 + (x 1 - y₀ 1).valMinAbs • ev n 1 + (x 0 - y₀ 0).valMinAbs • ev n 0 = x := by
    refine (eq_pZ y₀ x ?_ ?_ ?_).symm <;> rw [ZMod.coe_valMinAbs] <;> ring
  rw [runZ_gauge, runZ_gauge, runZ_gauge, hx]
  generalize lam (y₀ + (x 2 - y₀ 2).valMinAbs • ev n 2) = p
  generalize lam (y₀ + (x 2 - y₀ 2).valMinAbs • ev n 2 + (x 1 - y₀ 1).valMinAbs • ev n 1) = q
  generalize runZ v _ 0 _ = r₀
  generalize runZ v _ 1 _ = r₁
  generalize runZ v _ 2 _ = r₂
  calc lam y₀ * r₂ * p⁻¹ * (p * r₁ * q⁻¹) * (q * r₀ * (lam x)⁻¹) = lam y₀ * r₂ * (p⁻¹ * p) * r₁ * (q⁻¹ * q) * r₀ * (lam x)⁻¹ := by simp only [mul_assoc]
    _ = _ := by rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]; simp only [mul_assoc]

/-! ## links from plaquettes -/

theorem arg_mul_le {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : |x.arg| + |y.arg| ≤ 2) : |(x * y).arg| ≤ |x.arg| + |y.arg| := by
  have h1 := abs_add_le x.arg y.arg
  have h2 := abs_le.1 (h1.trans h)
  rw [Complex.arg_mul hx hy ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
  exact h1

theorem arg_step (x y : Circle) {A B : ℝ} (h1 : |Complex.arg ((x * y⁻¹ : Circle) : ℂ)| ≤ A) (h2 : |Complex.arg (y : ℂ)| ≤ B) (h : A + B ≤ 2) : |Complex.arg (x : ℂ)| ≤ A + B := by
  have e : (x : ℂ) = ((x * y⁻¹ : Circle) : ℂ) * (y : ℂ) := by rw [← Circle.coe_mul, inv_mul_cancel_right]
  rw [e]
  exact (arg_mul_le (Circle.coe_ne_zero _) (Circle.coe_ne_zero _) (by linarith)).trans (by linarith)

theorem arg_step' (x y : Circle) {A B : ℝ} (h1 : |Complex.arg ((x * y⁻¹ : Circle) : ℂ)| ≤ A) (h2 : |Complex.arg (x : ℂ)| ≤ B) (h : A + B ≤ 2) : |Complex.arg (y : ℂ)| ≤ A + B := by
  refine arg_step y x ?_ h2 h
  have e : ((y * x⁻¹ : Circle) : ℂ) = (((x * y⁻¹ : Circle) : ℂ))⁻¹ := by rw [← Circle.coe_inv, mul_inv_rev, inv_inv]
  rw [e, Complex.abs_arg_inv]; exact h1

/-- a chain of links whose neighbours differ by small angles. -/
theorem chain {s : ℕ} {Ω B : ℝ} (hΩ : 0 ≤ Ω) (hB : B + s * Ω ≤ 1) (hB0 : 0 ≤ B) (f : ℤ → Circle) (h0 : |Complex.arg (f 0 : ℂ)| ≤ B)
    (hf : ∀ a : ℤ, a.natAbs ≤ s → (a + 1).natAbs ≤ s → |Complex.arg ((f (a + 1) * (f a)⁻¹ : Circle) : ℂ)| ≤ Ω) (a : ℤ) (ha : a.natAbs ≤ s) : |Complex.arg (f a : ℂ)| ≤ B + a.natAbs * Ω := by
  have key : ∀ m : ℕ, m ≤ s → |Complex.arg (f (m : ℤ) : ℂ)| ≤ B + m * Ω ∧ |Complex.arg (f (-(m : ℤ)) : ℂ)| ≤ B + m * Ω := by
    intro m
    induction m with
    | zero => intro _; simpa using h0
    | succ m ih =>
      intro hm
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hms : ((m + 1 : ℕ) : ℝ) * Ω ≤ s * Ω := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hΩ
      push_cast at hms ⊢
      constructor
      · have := arg_step _ _ (hf m (by omega) (by omega)) i1 (by linarith)
        linarith
      · have h3 := hf (-((m : ℤ) + 1)) (by omega) (by omega)
        rw [show (-((m : ℤ) + 1) + 1) = -(m : ℤ) by ring] at h3
        have := arg_step' _ _ h3 i2 (by linarith)
        linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [Int.natAbs_natCast] at ha ⊢; exact (key m ha).1
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at ha ⊢; exact (key m ha).2

/-- the plaquette as an element of the circle. -/
def plC (v : Bo n → Circle) (p : Pl n) : Circle := v (p.1, p.2.1.1) * v (p.1 + ev n p.2.1.1, p.2.1.2) * (v (p.1 + ev n p.2.1.2, p.2.1.1))⁻¹ * (v (p.1, p.2.1.2))⁻¹
theorem plC_coe (v : Bo n → Circle) (p : Pl n) : plaqU (cl v) p = (plC v p : ℂ) := by simp [plaqU, plC, cl]
theorem plC_gauge (lam : Si n → Circle) (v : Bo n → Circle) (p : Pl n) : plC (guC lam v) p = plC v p := by
  obtain ⟨x, ⟨⟨μ, ν⟩, h⟩⟩ := p
  simp only [plC, guC]
  rw [show x + ev n ν + ev n μ = x + ev n μ + ev n ν by abel]
  generalize lam x = a
  generalize lam (x + ev n μ) = b
  generalize lam (x + ev n ν) = c
  generalize lam (x + ev n μ + ev n ν) = d
  generalize v (x, μ) = p
  generalize v (x + ev n μ, ν) = q
  generalize v (x + ev n ν, μ) = r
  generalize v (x, ν) = t
  refine Circle.ext ?_
  have ha := Circle.coe_ne_zero a
  have hb := Circle.coe_ne_zero b
  have hc := Circle.coe_ne_zero c
  have hd := Circle.coe_ne_zero d
  have hr := Circle.coe_ne_zero r
  have ht := Circle.coe_ne_zero t
  simp only [Circle.coe_mul, Circle.coe_inv]
  field_simp

/-- **small links in the radial gauge.** -/
theorem rad_small {s : ℕ} (hn : 4 * s + 4 ≤ n) {Ω : ℝ} (hΩ : 0 ≤ Ω) (h1 : 2 * (s : ℝ) * Ω ≤ 1) (w : Bo n → Circle) (y₀ : Si n) (hw : ∀ x, radG w y₀ x = 1)
    (hp : ∀ p : Pl n, (∀ i j : Fin 2, dT (p.1 + (i : ℕ) • ev n p.2.1.1 + (j : ℕ) • ev n p.2.1.2) y₀ ≤ s) → |Complex.arg (plC w p : ℂ)| ≤ Ω)
    (b : Bo n) (hbb : dT b.1 y₀ ≤ s) (hb' : dT (b.1 + ev n b.2) y₀ ≤ s) : |Complex.arg (w b : ℂ)| ≤ 2 * s * Ω := by
  have hsΩ : 0 ≤ (s : ℝ) * Ω := by positivity
  -- the links along the paths
  have w0 : ∀ a b c : ℤ, a.natAbs ≤ s → (a + 1).natAbs ≤ s → b.natAbs ≤ s → c.natAbs ≤ s → w (pZ y₀ a b c, 0) = 1 := by
    intro a b c ha ha' hb hc
    have e1 := (radG_pZ hn w y₀ ha hb hc).symm.trans (hw _)
    have e2 := (radG_pZ hn w y₀ ha' hb hc).symm.trans (hw _)
    rw [runZ_succ, ← mul_assoc, e1, one_mul] at e2
    exact e2
  have w1 : ∀ b c : ℤ, b.natAbs ≤ s → (b + 1).natAbs ≤ s → c.natAbs ≤ s → w (pZ y₀ 0 b c, 1) = 1 := by
    intro b c hb hb' hc
    have h0 : (0 : ℤ).natAbs ≤ s := by simp
    have e1 := (radG_pZ hn w y₀ h0 hb hc).symm.trans (hw _)
    have e2 := (radG_pZ hn w y₀ h0 hb' hc).symm.trans (hw _)
    rw [runZ_zero, mul_one] at e1 e2
    rw [runZ_succ, ← mul_assoc, e1, one_mul] at e2
    rw [show pZ y₀ 0 b c = y₀ + c • ev n 2 + b • ev n 1 by simp [pZ]]
    exact e2
  have w2 : ∀ c : ℤ, c.natAbs ≤ s → (c + 1).natAbs ≤ s → w (pZ y₀ 0 0 c, 2) = 1 := by
    intro c hc hc'
    have h0 : (0 : ℤ).natAbs ≤ s := by simp
    have e1 := (radG_pZ hn w y₀ h0 h0 hc).symm.trans (hw _)
    have e2 := (radG_pZ hn w y₀ h0 h0 hc').symm.trans (hw _)
    rw [runZ_zero, runZ_zero, mul_one, mul_one] at e1 e2
    rw [runZ_succ, e1, one_mul] at e2
    rw [show pZ y₀ 0 0 c = y₀ + c • ev n 2 by simp [pZ]]
    exact e2
  -- plaquettes with the corner `x` in the directions `μ < ν`
  have hpl : ∀ (x : Si n) (μ ν : Fin 3) (hμν : μ < ν), dT x y₀ ≤ s → dT (x + ev n μ) y₀ ≤ s → dT (x + ev n ν) y₀ ≤ s → dT (x + ev n μ + ev n ν) y₀ ≤ s →
      w (x, μ) = 1 → w (x + ev n ν, μ) = 1 → |Complex.arg ((w (x + ev n μ, ν) * (w (x, ν))⁻¹ : Circle) : ℂ)| ≤ Ω := by
    intro x μ ν hμν h00 h10 h01 h11 e1 e2
    have h3 := hp (x, ⟨(μ, ν), hμν⟩) (fun i j => by
      show dT (x + (i : ℕ) • ev n μ + (j : ℕ) • ev n ν) y₀ ≤ s
      fin_cases i <;> fin_cases j <;> simpa)
    simp only [plC] at h3
    rw [e1, e2, one_mul, inv_one, mul_one] at h3
    exact h3
  have c1 : ∀ a b c : ℤ, a.natAbs ≤ s → b.natAbs ≤ s → (b + 1).natAbs ≤ s → c.natAbs ≤ s → |Complex.arg (w (pZ y₀ a b c, 1) : ℂ)| ≤ 0 + a.natAbs * Ω := by
    intro a b c ha hb hb' hc
    refine chain hΩ (by nlinarith) le_rfl (fun a => w (pZ y₀ a b c, 1)) (by simp [w1 b c hb hb' hc]) (fun a ha ha' => ?_) a ha
    show |Complex.arg ((w (pZ y₀ (a + 1) b c, 1) * (w (pZ y₀ a b c, 1))⁻¹ : Circle) : ℂ)| ≤ Ω
    have := hpl (pZ y₀ a b c) 0 1 (by decide) (dT_pZ y₀ ha hb hc) (by rw [pZ_e0]; exact dT_pZ y₀ ha' hb hc) (by rw [pZ_e1]; exact dT_pZ y₀ ha hb' hc)
      (by rw [pZ_e0, pZ_e1]; exact dT_pZ y₀ ha' hb' hc) (w0 a b c ha ha' hb hc) (by rw [pZ_e1]; exact w0 a (b + 1) c ha ha' hb' hc)
    rwa [pZ_e0] at this
  have c2 : ∀ b c : ℤ, b.natAbs ≤ s → c.natAbs ≤ s → (c + 1).natAbs ≤ s → |Complex.arg (w (pZ y₀ 0 b c, 2) : ℂ)| ≤ 0 + b.natAbs * Ω := by
    intro b c hb hc hc'
    have h0 : (0 : ℤ).natAbs ≤ s := by simp
    refine chain hΩ (by nlinarith) le_rfl (fun b => w (pZ y₀ 0 b c, 2)) (by simp [w2 c hc hc']) (fun b hb hb' => ?_) b hb
    show |Complex.arg ((w (pZ y₀ 0 (b + 1) c, 2) * (w (pZ y₀ 0 b c, 2))⁻¹ : Circle) : ℂ)| ≤ Ω
    have := hpl (pZ y₀ 0 b c) 1 2 (by decide) (dT_pZ y₀ h0 hb hc) (by rw [pZ_e1]; exact dT_pZ y₀ h0 hb' hc) (by rw [pZ_e2]; exact dT_pZ y₀ h0 hb hc')
      (by rw [pZ_e1, pZ_e2]; exact dT_pZ y₀ h0 hb' hc') (w1 b c hb hb' hc) (by rw [pZ_e2]; exact w1 b (c + 1) hb hb' hc')
    rwa [pZ_e1] at this
  have c3 : ∀ a b c : ℤ, a.natAbs ≤ s → b.natAbs ≤ s → c.natAbs ≤ s → (c + 1).natAbs ≤ s → |Complex.arg (w (pZ y₀ a b c, 2) : ℂ)| ≤ s * Ω + a.natAbs * Ω := by
    intro a b c ha hb hc hc'
    have h5 : (b.natAbs : ℝ) * Ω ≤ s * Ω := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hΩ
    refine chain hΩ (by nlinarith) hsΩ (fun a => w (pZ y₀ a b c, 2)) ((c2 b c hb hc hc').trans (by linarith)) (fun a ha ha' => ?_) a ha
    show |Complex.arg ((w (pZ y₀ (a + 1) b c, 2) * (w (pZ y₀ a b c, 2))⁻¹ : Circle) : ℂ)| ≤ Ω
    have := hpl (pZ y₀ a b c) 0 2 (by decide) (dT_pZ y₀ ha hb hc) (by rw [pZ_e0]; exact dT_pZ y₀ ha' hb hc) (by rw [pZ_e2]; exact dT_pZ y₀ ha hb hc')
      (by rw [pZ_e0, pZ_e2]; exact dT_pZ y₀ ha' hb hc') (w0 a b c ha ha' hb hc) (by rw [pZ_e2]; exact w0 a b (c + 1) ha ha' hb hc')
    rwa [pZ_e0] at this
  obtain ⟨x, μ⟩ := b
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := ex_pZ y₀ x hbb
  have hsucc : ∀ (k : ℤ) (y : ZMod n), k.natAbs ≤ s → cd (y + ((k + 1 : ℤ) : ZMod n)) y ≤ s → (k + 1).natAbs ≤ s := by
    intro k y hk h
    obtain ⟨k', hk', e⟩ := cd_int _ _ h
    have h3 : ((k' - (k + 1) : ℤ) : ZMod n) = 0 := by rw [Int.cast_sub, ← add_left_cancel e, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    obtain ⟨m, hm⟩ := h3
    have h5 : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · have : (n : ℤ) * m ≤ -n := by nlinarith
        omega
      · exact h
      · have : (n : ℤ) ≤ n * m := by nlinarith
        omega
    subst h5
    have : k + 1 = k' := by omega
    rw [this]; exact hk'
  have hA : (a.natAbs : ℝ) * Ω ≤ s * Ω := mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hΩ
  fin_cases μ
  · have hb1 : dT (pZ y₀ a b c + ev n 0) y₀ ≤ s := hb'
    rw [pZ_e0] at hb1
    have h4 := (MiP.cd_le _ _ 0).trans hb1
    rw [pZ_0] at h4
    show |Complex.arg (w (pZ y₀ a b c, 0) : ℂ)| ≤ _
    rw [w0 a b c ha (hsucc a _ ha h4) hb hc]
    simp only [Circle.coe_one, Complex.arg_one, abs_zero]; linarith
  · have hb1 : dT (pZ y₀ a b c + ev n 1) y₀ ≤ s := hb'
    rw [pZ_e1] at hb1
    have h4 := (MiP.cd_le _ _ 1).trans hb1
    rw [pZ_1] at h4
    show |Complex.arg (w (pZ y₀ a b c, 1) : ℂ)| ≤ _
    refine (c1 a b c ha hb (hsucc b _ hb h4) hc).trans ?_
    linarith
  · have hb1 : dT (pZ y₀ a b c + ev n 2) y₀ ≤ s := hb'
    rw [pZ_e2] at hb1
    have h4 := (MiP.cd_le _ _ 2).trans hb1
    rw [pZ_2] at h4
    show |Complex.arg (w (pZ y₀ a b c, 2) : ℂ)| ≤ _
    refine (c3 a b c ha hb hc (hsucc c _ hc h4)).trans ?_
    linarith

end
end
end CeP

theorem radLaw : RadLaw := by
  intro n _ v y₀
  refine ⟨fun lam x => CeP.radG_gauge lam v y₀ x, CeP.radG_self v y₀, fun s Ω hn hΩ h1 hp b hb hb' => ?_⟩
  refine CeP.rad_small hn hΩ h1 (guC (radG v y₀) v) y₀ (fun x => ?_) (fun p h => ?_) b hb hb'
  · rw [CeP.radG_gauge, CeP.radG_self, one_mul, mul_inv_cancel]
  · rw [CeP.plC_gauge, ← CeP.plC_coe]; exact hp p h

end PaperLean

/-! # Part D -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean
namespace CeP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N : ℕ} [NeZero M] {h : ℕ} {δ Mc x₀ : ℝ}

/-! ## a constant phase -/

theorem nb_pt {Q : Type} (q : Q) {c : ℂ} {B : ℝ} (h : ‖c‖ ≤ B) : (SysPt Q).NB q (fun _ => c) B := (Sys.NB.const q c).mono h
theorem pt_norm {Q : Type} {q : Q} {c : ℂ} {B : ℝ} (h : (SysPt Q).NB q (fun _ => c) B) : ‖c‖ ≤ B := h.norm_le (fun _ => ())

/-- multiplication of a fine configuration by a constant phase. -/
def phF (c c' : ℂ) (F : FF M N) : FF M N := ⟨fun x => c * F.ψ x, fun x => c' * F.ψ' x, F.α⟩

theorem mea_c (c : ℂ) (α : Bf M N) (ψ : Sc M N) (y : Si (side M h)) : mea N h α (fun x => c * ψ x) y = c * mea N h α ψ y := by
  unfold mea
  rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

theorem lapA_c {n : ℕ} (c : ℂ) (α : Bo n → ℂ) (ψ : Si n → ℂ) (x : Si n) : lapA α (fun x => c * ψ x) x = c * lapA α ψ x := by
  unfold lapA
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring

theorem eqS_c [LamR] {c c' : ℂ} (hc : c * c' = 1) (α : Bf M N) (ψ ψ' : Sc M N) (ζ : Sc M h) (x : Si (side M N)) :
    eqS h x₀ α (fun x => c * ψ x) (fun x => c' * ψ' x) (fun x => c * ζ x) x = c * eqS h x₀ α ψ ψ' ζ x := by
  unfold eqS
  rw [mea_c, lapA_c]
  linear_combination (4 * (lamR : ℂ) * ψ' x * ψ x * c * ψ x) * hc

theorem dat_c [LamR] {c c' : ℂ} (hc : c * c' = 1) (α : Bf M N) (ψ ψ' : Sc M N) (y : Si (side M h)) :
    dat N h x₀ α (fun x => c * ψ x) (fun x => c' * ψ' x) y = c * dat N h x₀ α ψ ψ' y := by
  unfold dat
  rw [← mea_c]
  congr 1; funext x
  rw [lapA_c]
  linear_combination ((((25 : ℝ) ^ (N - h) / pin (N - h) : ℝ) : ℂ) * (4 * (lamR : ℂ) * ψ' x * ψ x * c * ψ x)) * hc

theorem curJ_c {c c' : ℂ} (hc : c * c' = 1) (F : FF M N) (ζ ζ' : Sc M h) (e : Bo (side M N)) :
    curJ h (phF c c' F) (fun x => c * ζ x) (fun x => c' * ζ' x) e = curJ h F ζ ζ' e := by
  unfold curJ
  simp only [phF, mea_c]
  congr 1
  · linear_combination (1 / (2 * Complex.I) * (F.ψ' e.1 * Complex.exp (Complex.I * F.α e) * F.ψ (e.1 + ev _ e.2) - F.ψ e.1 * Complex.exp (-Complex.I * F.α e) * F.ψ' (e.1 + ev _ e.2))) * hc
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    linear_combination ((ζ' (prj N h x) - mea N h (-F.α) F.ψ' (prj N h x)) * Complex.exp (Complex.I * th N h F.α x) * F.ψ x - (ζ (prj N h x) - mea N h F.α F.ψ (prj N h x)) * Complex.exp (-Complex.I * th N h F.α x) * F.ψ' x) * hc

theorem crit_c [LamR] {c c' : ℂ} (hc : c * c' = 1) {K : GKer M N δ Mc} {F : FF M N} {ζ ζ' : Sc M h} {a : Bf M h} (H : Crit K h x₀ F ζ ζ' a) :
    Crit K h x₀ (phF c c' F) (fun x => c * ζ x) (fun x => c' * ζ' x) a where
  avg := H.avg
  top e x := by
    obtain ⟨h1, h2⟩ := H.top e x
    exact ⟨congrArg (c * ·) h1, congrArg (c' * ·) h2⟩
  sca e x := by
    obtain ⟨h1, h2⟩ := H.sca e x
    constructor
    · show eqS h x₀ F.α (fun x => c * F.ψ x) (fun x => c' * F.ψ' x) (fun x => c * ζ x) x = 0
      rw [eqS_c hc, h1, mul_zero]
    · show eqS h x₀ (-F.α) (fun x => c' * F.ψ' x) (fun x => c * F.ψ x) (fun x => c' * ζ' x) x = 0
      rw [eqS_c (by rw [mul_comm]; exact hc), h2, mul_zero]
  lnd b := by
    have : curJ h (phF c c' F) (fun x => c * ζ x) (fun x => c' * ζ' x) = curJ h F ζ ζ' := funext fun e => curJ_c hc F ζ ζ' e
    rw [this]; exact H.lnd b

theorem fbd_c {c c' : ℂ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) {F : FF M N} {B : ℝ} (H : FBd N h (SysPt _) (fun _ => F) B) : FBd N h (SysPt _) (fun _ => phF c c' F) B where
  ψ_le x := nb_pt _ (by show ‖c * F.ψ x‖ ≤ _; rw [norm_mul, hc, one_mul]; exact pt_norm (H.ψ_le x))
  ψ'_le x := nb_pt _ (by show ‖c' * F.ψ' x‖ ≤ _; rw [norm_mul, hc', one_mul]; exact pt_norm (H.ψ'_le x))
  dψ_le b := nb_pt _ (by
    have e : dif F.α (fun x => c * F.ψ x) b = c * dif F.α F.ψ b := by unfold dif; ring
    show ‖dif F.α (fun x => c * F.ψ x) b‖ ≤ _
    rw [e, norm_mul, hc, one_mul]; exact pt_norm (H.dψ_le b))
  dψ'_le b := nb_pt _ (by
    have e : dif (-F.α) (fun x => c' * F.ψ' x) b = c' * dif (-F.α) F.ψ' b := by unfold dif; ring
    show ‖dif (-F.α) (fun x => c' * F.ψ' x) b‖ ≤ _
    rw [e, norm_mul, hc', one_mul]; exact pt_norm (H.dψ'_le b))
  α_le b := H.α_le b
  dα_le b ν := H.dα_le b ν

/-- the solution in the ball is unique, so it is `solv`. -/
theorem solv_spec [LamR] (K : GKer M N δ Mc) {c₀ : ℝ} {ζ ζ' : Sc M h} {a : Bf M h} (hh : ∃ F : FF M N, Crit K h x₀ F ζ ζ' a ∧ FBd N h (SysPt _) (fun _ => F) c₀) :
    Crit K h x₀ (solv K h x₀ c₀ ζ ζ' a) ζ ζ' a ∧ FBd N h (SysPt _) (fun _ => solv K h x₀ c₀ ζ ζ' a) c₀ := by
  unfold solv; rw [dif_pos hh]; exact Classical.choose_spec hh

theorem solv_c [LamR] {g : ℝ} {k : MinC} (hF1 : MinF1 δ Mc g k) (hM : 2 * k.M₁ ∣ M) (hh : h ≤ N) (K : GKer M N δ Mc) (hx : 0 ≤ x₀) (hx' : x₀ * 5 ^ (N - h) ≤ k.c₂) {c c' : ℂ} (hc : c * c' = 1)
    (h1 : ‖c‖ = 1) (h1' : ‖c'‖ = 1) (ζ ζ' : Sc M h) (a : Bf M h) : solv K h x₀ k.c₀ (fun x => c * ζ x) (fun x => c' * ζ' x) a = phF c c' (solv K h x₀ k.c₀ ζ ζ' a) := by
  by_cases hex : ∃ F : FF M N, Crit K h x₀ F ζ ζ' a ∧ FBd N h (SysPt _) (fun _ => F) k.c₀
  · obtain ⟨e1, e2⟩ := solv_spec K hex
    have e3 := crit_c hc e1
    have e4 := fbd_c h1 h1' e2
    obtain ⟨e5, e6⟩ := solv_spec K ⟨_, e3, e4⟩
    exact (hF1 M N h hM hh K x₀ hx hx').2 _ _ _ _ _ e5 e3 e6 e4
  · have hex' : ¬ ∃ F : FF M N, Crit K h x₀ F (fun x => c * ζ x) (fun x => c' * ζ' x) a ∧ FBd N h (SysPt _) (fun _ => F) k.c₀ := by
      rintro ⟨F, e1, e2⟩
      refine hex ⟨phF c' c F, ?_, fbd_c h1' h1 e2⟩
      have e3 := crit_c (c := c') (c' := c) (by rw [mul_comm]; exact hc) e1
      have e4 : (fun x => c' * (c * ζ x)) = ζ := funext fun x => by rw [← mul_assoc, mul_comm c' c, hc, one_mul]
      have e5 : (fun x => c * (c' * ζ' x)) = ζ' := funext fun x => by rw [← mul_assoc, hc, one_mul]
      rwa [e4, e5] at e3
    unfold solv
    rw [dif_neg hex, dif_neg hex']
    simp only [phF, Pi.zero_apply, mul_zero]; rfl

/-! ## the folded data under gauge functions -/

section
variable {n : ℕ} [NeZero n]

/-- the links in the radial gauge do not change under a gauge function. -/
theorem rad_inv (lam : Si n → Circle) (v : Bo n → Circle) (y₀ : Si n) : guC (radG (guC lam v) y₀) (guC lam v) = guC (radG v y₀) v := by
  funext b
  simp only [guC, radG_gauge]
  generalize radG v y₀ b.1 = p
  generalize radG v y₀ (b.1 + ev n b.2) = q
  generalize lam y₀ = l
  generalize lam b.1 = r
  generalize lam (b.1 + ev n b.2) = t
  generalize v b = w
  refine Circle.ext ?_
  have hq := Circle.coe_ne_zero q
  have hl := Circle.coe_ne_zero l
  have hr := Circle.coe_ne_zero r
  have ht := Circle.coe_ne_zero t
  simp only [Circle.coe_mul, Circle.coe_inv]
  field_simp

end

theorem fz_gauge (p : Par M N) (s : ℕ) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (y₀ : Si (side M h)) : p.fz h s (gY lam y) y₀ = fun x => (lam y₀ : ℂ) * p.fz h s y y₀ x := by
  funext x
  show (p.eps h : ℂ) * ((radG (guC lam y.2) y₀ (fold s y₀ x) : Circle) : ℂ) * ((lam (fold s y₀ x) : ℂ) * y.1 (fold s y₀ x)) = (lam y₀ : ℂ) * ((p.eps h : ℂ) * ((radG y.2 y₀ (fold s y₀ x) : Circle) : ℂ) * y.1 (fold s y₀ x))
  rw [radG_gauge, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv]
  have := Circle.coe_ne_zero (lam (fold s y₀ x))
  field_simp

theorem fa_gauge (p : Par M N) (s : ℕ) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (y₀ : Si (side M h)) : p.fa h s (gY lam y) y₀ = p.fa h s y y₀ := by
  funext b
  show (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (guC (radG (guC lam y.2) y₀) (guC lam y.2)) b : ℝ) : ℂ) = _
  rw [rad_inv]; rfl

theorem cir_mul (z : Circle) : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe]; simp

theorem cF_gauge [LamR] {g : ℝ} {k : MinC} (p : Par M N) (hF1 : MinF1 p.δ p.Mc g k) (hc₀ : p.c₀ = k.c₀) (hM : 2 * k.M₁ ∣ M) (hh : h ≤ N) (hx : 0 ≤ p.x₀) (hx' : p.x₀ * 5 ^ (N - h) ≤ k.c₂) (s : ℕ)
    (lam : Si (side M h) → Circle) (y : Yy (side M h)) (y₀ : Si (side M h)) : p.cF h s (gY lam y) y₀ = phF (lam y₀ : ℂ) ((starRingEnd ℂ) (lam y₀ : ℂ)) (p.cF h s y y₀) := by
  unfold Par.cF
  rw [fz_gauge, fa_gauge, hc₀]
  have e : (fun x => (starRingEnd ℂ) ((lam y₀ : ℂ) * p.fz h s y y₀ x)) = fun x => (starRingEnd ℂ) (lam y₀ : ℂ) * (starRingEnd ℂ) (p.fz h s y y₀ x) := funext fun x => map_mul _ _ _
  rw [e]
  exact solv_c hF1 hM hh p.K hx hx' (cir_mul _) (Circle.norm_coe _) (by rw [RCLike.norm_conj, Circle.norm_coe]) _ _ _

end
end CeP

theorem cenCov [LamR] : CenCov := by
  intro δ Mc g k _ _ _ _ hF1 M N h s _ hh p hδ hMc hc₀ hx hx' hM _ _ lam y y₀
  subst hδ; subst hMc
  exact CeP.cF_gauge p hF1 hc₀ hM hh hx hx' s lam y y₀

end PaperLean

/-! # Part E -/

open Finset MeasureTheory
open scoped BigOperators Classical Topology

namespace PaperLean
namespace CeP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N : ℕ} [NeZero M] {h : ℕ} {δ Mc x₀ : ℝ}

/-! ## continuity of the objects in the configuration -/

section
variable {X : Type} [TopologicalSpace X]

theorem ct_at {ι : Type} {f : X → ι → ℂ} (hf : Continuous f) (i : ι) : Continuous fun t => f t i := (continuous_apply i).comp hf

theorem ct_Qb {i : ℕ} (hi : i ≤ N) {α : X → Bf M N} (hα : Continuous α) : Continuous fun t => Qb N i (α t) := by
  refine continuous_pi fun b => ?_
  obtain ⟨y, μ⟩ := b
  simp only [MiP.Qb_eq hi]
  exact continuous_const.mul (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun j _ => ct_at hα _)

theorem ct_treeS {n : ℕ} {c : X → Bo (5 * n) → ℂ} (hc : Continuous c) (y : Si n) (t : Offs) : Continuous fun u => treeS (c u) y t := by
  unfold treeS
  exact ((continuous_finset_sum _ fun j _ => ct_at hc _).add (continuous_finset_sum _ fun j _ => ct_at hc _)).add (continuous_finset_sum _ fun j _ => ct_at hc _)

theorem ct_tw {n : ℕ} {c : X → Bo (5 * n) → ℂ} (hc : Continuous c) (x : Si (5 * n)) : Continuous fun u => tw (c u) x := by
  unfold tw
  exact (ct_treeS hc _ _).sub (continuous_const.mul (continuous_finset_sum _ fun t _ => ct_treeS hc _ _))

theorem ct_th {α : X → Bf M N} (hα : Continuous α) (x : Si (side M N)) : Continuous fun t => th N h (α t) x := by
  unfold th
  refine continuous_finset_sum _ fun i hi => continuous_const.mul (ct_tw (n := side M i) (ct_Qb ?_ hα) _)
  have := Finset.mem_Ico.1 hi; omega

theorem ct_phs (hh : h < N) {α : X → Bf M N} (hα : Continuous α) (x : Si (side M (h + 1))) : Continuous fun t => phs N h (α t) x := by
  unfold phs
  exact continuous_const.mul (ct_tw (n := side M h) (ct_Qb (by omega) hα) _)

theorem ct_mea {α : X → Bf M N} {ψ : X → Sc M N} (hα : Continuous α) (hψ : Continuous ψ) (y : Si (side M h)) : Continuous fun t => mea N h (α t) (ψ t) y := by
  unfold mea
  exact continuous_const.mul (continuous_finset_sum _ fun x _ => (Complex.continuous_exp.comp (continuous_const.mul (ct_th hα x))).mul (ct_at hψ x))

theorem ct_lapA {n : ℕ} {α : X → Bo n → ℂ} {ψ : X → Si n → ℂ} (hα : Continuous α) (hψ : Continuous ψ) (x : Si n) : Continuous fun t => lapA (α t) (ψ t) x := by
  unfold lapA
  refine continuous_finset_sum _ fun μ _ => ?_
  exact ((continuous_const.mul (ct_at hψ _)).sub ((Complex.continuous_exp.comp (continuous_const.mul (ct_at hα _))).mul (ct_at hψ _))).sub
    ((Complex.continuous_exp.comp (continuous_const.mul (ct_at hα _))).mul (ct_at hψ _))

theorem ct_dif {n : ℕ} {α : X → Bo n → ℂ} {ψ : X → Si n → ℂ} (hα : Continuous α) (hψ : Continuous ψ) (b : Bo n) : Continuous fun t => dif (α t) (ψ t) b := by
  unfold dif
  exact ((Complex.continuous_exp.comp (continuous_const.mul (ct_at hα _))).mul (ct_at hψ _)).sub (ct_at hψ _)

theorem ct_eqS [LamR] {α : X → Bf M N} {ψ ψ' : X → Sc M N} {ζ : X → Sc M h} (hα : Continuous α) (hψ : Continuous ψ) (hψ' : Continuous ψ') (hζ : Continuous ζ) (x : Si (side M N)) :
    Continuous fun t => eqS h x₀ (α t) (ψ t) (ψ' t) (ζ t) x := by
  unfold eqS
  refine ((ct_lapA hα hψ x).add (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul (ct_th hα x))).mul ((ct_mea hα hψ _).sub (ct_at hζ _))))).add ?_
  exact (continuous_const.mul (((ct_at hψ' x).mul (ct_at hψ x)).sub continuous_const)).mul (ct_at hψ x)

theorem ct_dat [LamR] {α : X → Bf M N} {ψ ψ' : X → Sc M N} (hα : Continuous α) (hψ : Continuous ψ) (hψ' : Continuous ψ') (y : Si (side M h)) :
    Continuous fun t => dat N h x₀ (α t) (ψ t) (ψ' t) y := by
  unfold dat
  refine ct_mea hα (continuous_pi fun x => ?_) y
  exact (ct_at hψ x).add (continuous_const.mul ((ct_lapA hα hψ x).add ((continuous_const.mul (((ct_at hψ' x).mul (ct_at hψ x)).sub continuous_const)).mul (ct_at hψ x))))

theorem ct_curJ {α : X → Bf M N} {ψ ψ' : X → Sc M N} {ζ ζ' : X → Sc M h} (hα : Continuous α) (hψ : Continuous ψ) (hψ' : Continuous ψ') (hζ : Continuous ζ) (hζ' : Continuous ζ') (e : Bo (side M N)) :
    Continuous fun t => curJ h ⟨ψ t, ψ' t, α t⟩ (ζ t) (ζ' t) e := by
  unfold curJ
  have hαn : Continuous fun t => -(α t) := hα.neg
  refine (continuous_const.mul ?_).add (continuous_const.mul (continuous_finset_sum _ fun x _ => continuous_const.mul ?_))
  · exact (((ct_at hψ' _).mul (Complex.continuous_exp.comp (continuous_const.mul (ct_at hα _)))).mul (ct_at hψ _)).sub
      (((ct_at hψ _).mul (Complex.continuous_exp.comp (continuous_const.mul (ct_at hα _)))).mul (ct_at hψ' _))
  · exact ((((ct_at hζ' _).sub (ct_mea hαn hψ' _)).mul (Complex.continuous_exp.comp (continuous_const.mul (ct_th hα x)))).mul (ct_at hψ x)).sub
      ((((ct_at hζ _).sub (ct_mea hα hψ _)).mul (Complex.continuous_exp.comp (continuous_const.mul (ct_th hα x)))).mul (ct_at hψ' x))

theorem ct_HH (K : GKer M N δ Mc) (i : ℕ) {B : X → Bf M i} (hB : Continuous B) (b : Bo (side M N)) : Continuous fun t => K.HH i (B t) b := by
  unfold GKer.HH
  exact continuous_finset_sum _ fun e _ => continuous_const.mul (ct_at hB e)

theorem ct_DD (K : GKer M N δ Mc) {J : X → Bf M N} (hJ : Continuous J) (b : Bo (side M N)) : Continuous fun t => K.DD h (J t) b := by
  unfold GKer.DD
  refine continuous_finset_sum _ fun i _ => continuous_const.mul (ct_HH K i (continuous_pi fun e => ?_) b)
  exact continuous_finset_sum _ fun e' _ => continuous_const.mul (continuous_finset_sum _ fun b' _ => continuous_const.mul (ct_at hJ b'))

end

/-! ## the solution as a function of the data -/

/-- the components of a fine configuration, the real data. -/
abbrev Vt (M N : ℕ) := Sc M N × Sc M N × Bf M N
abbrev Et (M h : ℕ) := Sc M h × Bf M h
def toF (v : Vt M N) : FF M N := ⟨v.1, v.2.1, v.2.2⟩
def ofF (F : FF M N) : Vt M N := (F.ψ, F.ψ', F.α)
def cj (ζ : Sc M h) : Sc M h := fun x => (starRingEnd ℂ) (ζ x)

/-- the set of small data. -/
def Xs (M h : ℕ) [NeZero M] (T : ℝ) : Set (Et M h) := {d | (∀ x, ‖d.1 x‖ ≤ T) ∧ ∀ b, ‖d.2 b‖ ≤ T}

theorem Xs_closed (T : ℝ) : IsClosed (Xs M h T) := by
  have e : Xs M h T = (⋂ x, {d | ‖d.1 x‖ ≤ T}) ∩ ⋂ b, {d | ‖d.2 b‖ ≤ T} := by ext d; simp [Xs]
  rw [e]
  refine (isClosed_iInter fun x => isClosed_le ?_ continuous_const).inter (isClosed_iInter fun b => isClosed_le ?_ continuous_const)
  · exact (ct_at continuous_fst x).norm
  · exact (ct_at continuous_snd b).norm

/-- small data have a solution in the ball; it is `solv`, and it is bounded by the data. -/
theorem solv_small [LamR] {g : ℝ} {k : MinC} (hg : 0 < g) (hF1 : MinF1 δ Mc g k) (hM : 2 * k.M₁ ∣ M) (hh : h ≤ N) (K : GKer M N δ Mc) (hx : 0 ≤ x₀) (hx' : x₀ * 5 ^ (N - h) ≤ k.c₂)
    {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) (d : Et M h) (hd : d ∈ Xs M h (τ * (1 / 5 : ℝ) ^ (N - h))) :
    Crit K h x₀ (solv K h x₀ k.c₀ d.1 (cj d.1) d.2) d.1 (cj d.1) d.2 ∧ FBd N h (SysPt _) (fun _ => solv K h x₀ k.c₀ d.1 (cj d.1) d.2) (k.Cm * τ) ∧ k.Cm * τ ≤ k.c₀ := by
  have hle : k.Cm * τ ≤ k.c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hτ (zero_le_one.trans k.Cm_le)
    linarith [k.small.1, k.c₀_pos]
  obtain ⟨F, h1, h2, -⟩ := (hF1 M N h hM hh K x₀ hx hx').1 (SysPt _) (MiP.sysPt_H hg.le) (fun _ => d.1) (fun _ => cj d.1) (fun _ => d.2) τ h0 hτ
    ⟨fun x => nb_pt _ (hd.1 _), fun x => nb_pt _ (by unfold cj; rw [RCLike.norm_conj]; exact hd.1 _), fun x μ => nb_pt _ (hd.2 _)⟩
  let ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have h3 : FBd N h (SysPt _) (fun _ => F ω₀) (k.Cm * τ) :=
    ⟨fun x => nb_pt _ ((h2.ψ_le x).norm_le ω₀), fun x => nb_pt _ ((h2.ψ'_le x).norm_le ω₀), fun x => nb_pt _ ((h2.dψ_le x).norm_le ω₀), fun x => nb_pt _ ((h2.dψ'_le x).norm_le ω₀),
      fun x => nb_pt _ ((h2.α_le x).norm_le ω₀), fun x ν => nb_pt _ ((h2.dα_le x ν).norm_le ω₀)⟩
  have h4 := MiP.FBd.mono' h3 hle
  obtain ⟨h5, h6⟩ := solv_spec (x₀ := x₀) K (c₀ := k.c₀) ⟨F ω₀, h1 ω₀, h4⟩
  have h7 := (hF1 M N h hM hh K x₀ hx hx').2 _ _ _ _ _ h5 (h1 ω₀) h6 h4
  exact ⟨h5, by rw [h7]; exact h3, hle⟩

/-- **the solution depends continuously on small data**: the graph is closed, the values lie in a compact set, the solution is unique. -/
theorem solv_cont [LamR] {g : ℝ} {k : MinC} (hg : 0 < g) (hF1 : MinF1 δ Mc g k) (hM : 2 * k.M₁ ∣ M) (hh : h ≤ N) (K : GKer M N δ Mc) (hx : 0 ≤ x₀) (hx' : x₀ * 5 ^ (N - h) ≤ k.c₂)
    {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ k.c₂) : ContinuousOn (fun d : Et M h => ofF (solv K h x₀ k.c₀ d.1 (cj d.1) d.2)) (Xs M h (τ * (1 / 5 : ℝ) ^ (N - h))) := by
  set G : Et M h → Vt M N := fun d => ofF (solv K h x₀ k.c₀ d.1 (cj d.1) d.2) with hG
  set S := Xs M h (τ * (1 / 5 : ℝ) ^ (N - h)) with hS
  have hsol : ∀ d ∈ S, Crit K h x₀ (toF (G d)) d.1 (cj d.1) d.2 ∧ FBd N h (SysPt _) (fun _ => toF (G d)) k.c₀ := fun d hd => by
    obtain ⟨h1, h2, h3⟩ := solv_small hg hF1 hM hh K hx hx' h0 hτ d hd
    exact ⟨h1, MiP.FBd.mono' h2 h3⟩
  intro d₀ hd₀
  have hr : 0 ≤ k.c₀ * (1 / 5 : ℝ) ^ (N - h) := mul_nonneg k.c₀_pos.le (by positivity)
  refine IsCompact.tendsto_nhds_of_unique_mapClusterPt (isCompact_closedBall (0 : Vt M N) (k.c₀ * (1 / 5 : ℝ) ^ (N - h))) ?_ fun v _ hv => ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have h1 := (hsol d hd).2
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, sup_le_iff, sup_le_iff, pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr]
    exact ⟨fun x => pt_norm (h1.ψ_le x), fun x => pt_norm (h1.ψ'_le x), fun b => pt_norm (h1.α_le b)⟩
  · have key : ∀ C : Set (Et M h × Vt M N), IsClosed C → (∀ d ∈ S, (d, G d) ∈ C) → (d₀, v) ∈ C := by
      intro C hC hd
      refine hC.closure_subset (mem_closure_iff_nhds.2 fun W hW => ?_)
      obtain ⟨U, hU, U', hU', hUW⟩ := mem_nhds_prod_iff.1 hW
      have h1 := (mapClusterPt_iff_frequently.1 hv) U' hU'
      have h2a : ∀ᶠ d in 𝓝[S] d₀, d ∈ U := mem_nhdsWithin_of_mem_nhds hU
      have h2 : ∀ᶠ d in 𝓝[S] d₀, d ∈ U ∧ d ∈ S := h2a.and self_mem_nhdsWithin
      obtain ⟨d, h3, h4, h5⟩ := (h1.and_eventually h2).exists
      exact ⟨(d, G d), hUW ⟨h4, h3⟩, hd d h5⟩
    have c1 : Continuous fun q : Et M h × Vt M N => q.2.1 := continuous_fst.comp continuous_snd
    have c2 : Continuous fun q : Et M h × Vt M N => q.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
    have c3 : Continuous fun q : Et M h × Vt M N => q.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
    have c3n : Continuous fun q : Et M h × Vt M N => -q.2.2.2 := c3.neg
    have d1 : Continuous fun q : Et M h × Vt M N => q.1.1 := continuous_fst.comp continuous_fst
    have d1' : Continuous fun q : Et M h × Vt M N => cj q.1.1 := continuous_pi fun x => Complex.continuous_conj.comp (ct_at d1 x)
    have d2 : Continuous fun q : Et M h × Vt M N => q.1.2 := continuous_snd.comp continuous_fst
    have hCr : Crit K h x₀ (toF v) d₀.1 (cj d₀.1) d₀.2 := by
      constructor
      · exact key {q | Qb N h q.2.2.2 = q.1.2} (isClosed_eq (ct_Qb hh c3) d2) fun d hd => (hsol d hd).1.avg
      · intro e x
        exact ⟨key {q | q.1.1 (prj N h x) = q.2.1 x} (isClosed_eq (ct_at d1 _) (ct_at c1 _)) fun d hd => ((hsol d hd).1.top e x).1,
          key {q | cj q.1.1 (prj N h x) = q.2.2.1 x} (isClosed_eq (ct_at d1' _) (ct_at c2 _)) fun d hd => ((hsol d hd).1.top e x).2⟩
      · intro e x
        exact ⟨key {q | eqS h x₀ q.2.2.2 q.2.1 q.2.2.1 q.1.1 x = 0} (isClosed_eq (ct_eqS c3 c1 c2 d1 x) continuous_const) fun d hd => ((hsol d hd).1.sca e x).1,
          key {q | eqS h x₀ (-q.2.2.2) q.2.2.1 q.2.1 (cj q.1.1) x = 0} (isClosed_eq (ct_eqS c3n c2 c1 d1' x) continuous_const) fun d hd => ((hsol d hd).1.sca e x).2⟩
      · intro b
        exact key {q | q.2.2.2 b = K.HH h q.1.2 b - K.DD h (curJ h ⟨q.2.1, q.2.2.1, q.2.2.2⟩ q.1.1 (cj q.1.1)) b}
          (isClosed_eq (ct_at c3 b) ((ct_HH K h d2 b).sub (ct_DD K (continuous_pi fun e => ct_curJ c3 c1 c2 d1 d1' e) b))) fun d hd => (hsol d hd).1.lnd b
    have hFb : FBd N h (SysPt _) (fun _ => toF v) k.c₀ := by
      constructor
      · exact fun x => nb_pt _ (key {q | ‖q.2.1 x‖ ≤ k.c₀ * (1 / 5 : ℝ) ^ (N - h)} (isClosed_le (ct_at c1 x).norm continuous_const) fun d hd => pt_norm ((hsol d hd).2.ψ_le x))
      · exact fun x => nb_pt _ (key {q | ‖q.2.2.1 x‖ ≤ k.c₀ * (1 / 5 : ℝ) ^ (N - h)} (isClosed_le (ct_at c2 x).norm continuous_const) fun d hd => pt_norm ((hsol d hd).2.ψ'_le x))
      · exact fun b => nb_pt _ (key {q | ‖dif q.2.2.2 q.2.1 b‖ ≤ k.c₀ * (1 / 25 : ℝ) ^ (N - h)} (isClosed_le (ct_dif c3 c1 b).norm continuous_const) fun d hd => pt_norm ((hsol d hd).2.dψ_le b))
      · exact fun b => nb_pt _ (key {q | ‖dif (-q.2.2.2) q.2.2.1 b‖ ≤ k.c₀ * (1 / 25 : ℝ) ^ (N - h)} (isClosed_le (ct_dif c3n c2 b).norm continuous_const) fun d hd => pt_norm ((hsol d hd).2.dψ'_le b))
      · exact fun b => nb_pt _ (key {q | ‖q.2.2.2 b‖ ≤ k.c₀ * (1 / 5 : ℝ) ^ (N - h)} (isClosed_le (ct_at c3 b).norm continuous_const) fun d hd => pt_norm ((hsol d hd).2.α_le b))
      · exact fun b ν => nb_pt _ (key {q | ‖q.2.2.2 (b.1 + ev _ ν, b.2) - q.2.2.2 b‖ ≤ k.c₀ * (1 / 25 : ℝ) ^ (N - h)} (isClosed_le ((ct_at c3 _).sub (ct_at c3 _)).norm continuous_const) fun d hd => pt_norm ((hsol d hd).2.dα_le b ν))
    have h9 := (hF1 M N h hM hh K x₀ hx hx').2 _ _ _ _ _ hCr (hsol d₀ hd₀).1 hFb (hsol d₀ hd₀).2
    exact congrArg ofF h9

/-! ## bounds of the averages -/

theorem Qb_bd {A : ℝ} {α : Bf M N} (hα : ∀ b, ‖α b‖ ≤ A) {i : ℕ} (hi : i ≤ N) (b : Bo (side M i)) : ‖Qb N i α b‖ ≤ A := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [MiP.Qb_self]; exact hα b
  | succ k ih =>
    obtain ⟨y, μ⟩ := b
    rw [MiP.Qb_lt' (by omega), norm_mul]
    have h1 : ‖∑ t : Offs, ∑ s ∈ range 5, Qb N (i + 1) α (MiP.pts i y t + s • ev _ μ, μ)‖ ≤ ∑ t : Offs, ∑ s ∈ range 5, A :=
      norm_sum_le_of_le _ fun t _ => norm_sum_le_of_le _ fun s _ => ih (by omega) _ (by omega)
    have h2 : ∑ t : Offs, ∑ s ∈ range 5, A = 625 * A := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_range]
      have : Fintype.card Offs = 125 := by simp
      rw [this]; simp only [nsmul_eq_mul]; push_cast; ring
    rw [h2] at h1
    have h3 : ‖(1 / 625 : ℂ)‖ = 1 / 625 := by norm_num
    rw [h3]; linarith

theorem treeS_bd {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {c : Bo (5 * n) → ℂ} (hc : ∀ b, ‖c b‖ ≤ A) (y : Si n) (t : Offs) : ‖treeS c y t‖ ≤ 12 * A := by
  have h1 : ∀ (j : Fin 3) (f : ℕ → ℂ), (∀ i, ‖f i‖ ≤ A) → ‖∑ i ∈ range (t j : ℕ), f i‖ ≤ 4 * A := by
    intro j f hf
    refine (norm_sum_le_of_le _ fun i _ => hf i).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hA
    have := (t j).isLt
    exact_mod_cast (show (t j : ℕ) ≤ 4 by omega)
  unfold treeS
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have h2 := h1 2 (fun j => c (corner y + j • ev (5 * n) 2, 2)) fun _ => hc _
  have h3 := h1 1 (fun j => c (corner y + (t 2 : ℕ) • ev (5 * n) 2 + j • ev (5 * n) 1, 1)) fun _ => hc _
  have h4 := h1 0 (fun j => c (corner y + (t 2 : ℕ) • ev (5 * n) 2 + (t 1 : ℕ) • ev (5 * n) 1 + j • ev (5 * n) 0, 0)) fun _ => hc _
  linarith

theorem tw_bd {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {c : Bo (5 * n) → ℂ} (hc : ∀ b, ‖c b‖ ≤ A) (x : Si (5 * n)) : ‖tw c x‖ ≤ 24 * A := by
  unfold tw
  refine (norm_sub_le _ _).trans ?_
  have h1 := treeS_bd hA hc (bl x) (off x)
  have h2 : ‖∑ t : Offs, treeS c (bl x) t‖ ≤ ∑ t : Offs, 12 * A := norm_sum_le_of_le _ fun t _ => treeS_bd hA hc (bl x) t
  have h3 : ∑ t : Offs, 12 * A = 125 * (12 * A) := by
    rw [Finset.sum_const, Finset.card_univ]
    have : Fintype.card Offs = 125 := by simp
    rw [this]; simp only [nsmul_eq_mul]; push_cast; ring
  rw [h3] at h2
  have h4 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
  rw [norm_mul, h4]; linarith

theorem axA_bd (hh : h < N) {B : ℝ} (hB : 0 ≤ B) {α : Bf M N} (hα : ∀ b, ‖α b‖ ≤ B * (1 / 5 : ℝ) ^ (N - h)) (b : Bo (side M (h + 1))) : |axA N h α b| ≤ 10 * B := by
  have hA : 0 ≤ B * (1 / 5 : ℝ) ^ (N - h) := by positivity
  have hq := fun b => Qb_bd hα (i := h + 1) (by omega) b
  have e : (5 : ℝ) ^ (N - (h + 1)) * (B * (1 / 5 : ℝ) ^ (N - h)) = B / 5 := by
    have : N - h = (N - (h + 1)) + 1 := by omega
    rw [this, pow_succ]
    have h5 : (5 : ℝ) ^ (N - (h + 1)) * (1 / 5 : ℝ) ^ (N - (h + 1)) = 1 := by rw [← mul_pow]; norm_num
    linear_combination B / 5 * h5
  have hn : ‖(5 : ℂ) ^ (N - (h + 1))‖ = (5 : ℝ) ^ (N - (h + 1)) := by rw [norm_pow]; norm_num
  have hp : ∀ x, ‖phs N h α x‖ ≤ 24 / 5 * B := by
    intro x
    unfold phs
    rw [norm_mul, hn]
    have h1 := mul_le_mul_of_nonneg_left (tw_bd (n := side M h) hA hq x) (show (0 : ℝ) ≤ 5 ^ (N - (h + 1)) by positivity)
    linarith
  have h1 : ‖(5 : ℂ) ^ (N - (h + 1)) * Qb N (h + 1) α b‖ ≤ B / 5 := by
    rw [norm_mul, hn, ← e]; exact mul_le_mul_of_nonneg_left (hq b) (by positivity)
  unfold axA
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  have h2 := norm_add_le ((5 : ℂ) ^ (N - (h + 1)) * Qb N (h + 1) α b) (phs N h α b.1)
  linarith [hp b.1, hp (b.1 + ev _ b.2)]

end
end CeP
end PaperLean

/-! # Part F -/

open Finset MeasureTheory
open scoped BigOperators Classical Topology

namespace PaperLean
namespace CeP

noncomputable section

open NewLeanP5 (cd dT)

/-! ## locality of the radial gauge -/

section
variable {n : ℕ} [NeZero n]

theorem runZ_loc {s : ℕ} (v v' : Bo n → Circle) (x : Si n) (μ : Fin 3) (t : ℤ) (ht : t.natAbs ≤ s) (H : ∀ u : ℤ, u.natAbs ≤ s → (u + 1).natAbs ≤ s → v (x + u • ev n μ, μ) = v' (x + u • ev n μ, μ)) :
    runZ v x μ t = runZ v' x μ t := by
  unfold runZ
  split_ifs with h
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have := H (j : ℤ) (by omega) (by omega)
    rwa [natCast_zsmul] at this
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have := H (-((j + 1 : ℕ) : ℤ)) (by omega) (by omega)
    rw [neg_smul, natCast_zsmul, ← sub_eq_add_neg] at this
    rw [this]

theorem radG_loc {s : ℕ} (hn : 4 * s + 4 ≤ n) (v v' : Bo n → Circle) (y₀ : Si n) (H : ∀ b : Bo n, dT b.1 y₀ ≤ s → dT (b.1 + ev n b.2) y₀ ≤ s → v b = v' b) (x : Si n) (hx : dT x y₀ ≤ s) :
    radG v y₀ x = radG v' y₀ x := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := ex_pZ y₀ x hx
  have h0 : (0 : ℤ).natAbs ≤ s := by simp
  rw [radG_pZ hn v y₀ ha hb hc, radG_pZ hn v' y₀ ha hb hc]
  have e2 : ∀ u : ℤ, y₀ + u • ev n 2 = pZ y₀ 0 0 u := fun u => by simp [pZ]
  have e1 : ∀ u : ℤ, y₀ + c • ev n 2 + u • ev n 1 = pZ y₀ 0 u c := fun u => by simp [pZ]
  have e0 : ∀ u : ℤ, y₀ + c • ev n 2 + b • ev n 1 + u • ev n 0 = pZ y₀ u b c := fun u => rfl
  rw [runZ_loc (s := s) v v' y₀ 2 c hc (fun u hu hu' => by
      rw [e2]; exact H _ (dT_pZ y₀ h0 h0 hu) (by show dT (pZ y₀ 0 0 u + ev n 2) y₀ ≤ s; rw [pZ_e2]; exact dT_pZ y₀ h0 h0 hu')),
    runZ_loc (s := s) v v' (y₀ + c • ev n 2) 1 b hb (fun u hu hu' => by
      rw [e1]; exact H _ (dT_pZ y₀ h0 hu hc) (by show dT (pZ y₀ 0 u c + ev n 1) y₀ ≤ s; rw [pZ_e1]; exact dT_pZ y₀ h0 hu' hc)),
    runZ_loc (s := s) v v' (y₀ + c • ev n 2 + b • ev n 1) 0 a ha (fun u hu hu' => by
      rw [e0]; exact H _ (dT_pZ y₀ hu hb hc) (by show dT (pZ y₀ u b c + ev n 0) y₀ ≤ s; rw [pZ_e0]; exact dT_pZ y₀ hu' hb hc))]

/-! ## measurability -/

theorem ct_runZ (x : Si n) (μ : Fin 3) (t : ℤ) : Continuous fun v : Bo n → Circle => runZ v x μ t := by
  unfold runZ
  split_ifs
  · exact continuous_finset_prod _ fun j _ => continuous_apply _
  · exact continuous_finset_prod _ fun j _ => (continuous_apply _).inv

theorem ct_radG (y₀ x : Si n) : Continuous fun v : Bo n → Circle => radG v y₀ x := by
  simp only [radG_eq]
  exact ((ct_runZ _ _ _).mul (ct_runZ _ _ _)).mul (ct_runZ _ _ _)

theorem ct_guR (y₀ : Si n) (b : Bo n) : Continuous fun v : Bo n → Circle => guC (radG v y₀) v b := by
  unfold guC
  exact ((ct_radG y₀ _).mul (continuous_apply b)).mul (ct_radG y₀ _).inv

theorem ms_arg (y₀ : Si n) (b : Bo n) : Measurable fun v : Bo n → Circle => Complex.arg (guC (radG v y₀) v b : ℂ) :=
  Complex.measurable_arg.comp (AvP.continuous_coeC.comp (ct_guR y₀ b)).measurable

theorem ms_foldA (s : ℕ) (y₀ : Si n) (b : Bo n) : Measurable fun v : Bo n → Circle => foldA s y₀ (guC (radG v y₀) v) b := by
  simp only [foldA]
  split_ifs
  · exact ms_arg y₀ _
  · exact (ms_arg y₀ _).neg
  · exact measurable_const

end

variable {M N : ℕ} [NeZero M] {h : ℕ}

/-- the folded data as a function of the configuration. -/
def Dt (p : Par M N) (h s : ℕ) (y₀ : Si (side M h)) (y : Yy (side M h)) : Et M h := (p.fz h s y y₀, p.fa h s y y₀)

theorem ms_Dt (p : Par M N) (s : ℕ) (y₀ : Si (side M h)) : Measurable (Dt p h s y₀) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun b => ?_)
  · show Measurable fun y : Yy (side M h) => (p.eps h : ℂ) * ((radG y.2 y₀ (fold s y₀ x) : Circle) : ℂ) * y.1 (fold s y₀ x)
    exact ((measurable_const.mul ((AvP.continuous_coeC.comp (ct_radG y₀ _)).measurable.comp measurable_snd))).mul ((measurable_pi_apply _).comp measurable_fst)
  · show Measurable fun y : Yy (side M h) => (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (guC (radG y.2 y₀) y.2) b : ℝ) : ℂ)
    exact Complex.measurable_ofReal.comp (measurable_const.mul ((ms_foldA s y₀ b).comp measurable_snd))

theorem Rgl_iff (p : Par M N) (s : ℕ) (c₇ : ℝ) (y : Yy (side M h)) (y₀ : Si (side M h)) : p.Rgl h s c₇ y y₀ ↔ Dt p h s y₀ y ∈ Xs M h (c₇ * (1 / 5 : ℝ) ^ (N - h)) := Iff.rfl

/-- a function of the solution, `0` where the data are not regular, is measurable. -/
theorem ms_piece [LamR] {g : ℝ} {k : MinC} (p : Par M N) (hg : 0 < g) (hF1 : MinF1 p.δ p.Mc g k) (hc₀ : p.c₀ = k.c₀) (hM : 2 * k.M₁ ∣ M) (hh : h ≤ N) (hx : 0 ≤ p.x₀) (hx' : p.x₀ * 5 ^ (N - h) ≤ k.c₂)
    {c₇ : ℝ} (h0 : 0 ≤ c₇) (hc : c₇ ≤ k.c₂) (s : ℕ) (y₀ : Si (side M h)) {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Zero E] (φ : Vt M N → E) (hφ : Continuous φ) :
    Measurable fun y : Yy (side M h) => if p.Rgl h s c₇ y y₀ then φ (ofF (p.cF h s y y₀)) else 0 := by
  have h1 := solv_cont (x₀ := p.x₀) hg hF1 hM hh p.K hx hx' h0 hc
  have h2 : Measurable ((Xs M h (c₇ * (1 / 5 : ℝ) ^ (N - h))).piecewise (fun d => φ (ofF (solv p.K h p.x₀ k.c₀ d.1 (cj d.1) d.2))) fun _ => 0) :=
    ContinuousOn.measurable_piecewise (hφ.comp_continuousOn h1) continuousOn_const (Xs_closed _).measurableSet
  have h3 := h2.comp (ms_Dt p s y₀)
  have e : (fun y : Yy (side M h) => if p.Rgl h s c₇ y y₀ then φ (ofF (p.cF h s y y₀)) else 0) =
      ((Xs M h (c₇ * (1 / 5 : ℝ) ^ (N - h))).piecewise (fun d => φ (ofF (solv p.K h p.x₀ k.c₀ d.1 (cj d.1) d.2))) fun _ => 0) ∘ Dt p h s y₀ := by
    funext y
    by_cases hy : p.Rgl h s c₇ y y₀
    · rw [if_pos hy, Function.comp_apply, Set.piecewise_eq_of_mem _ _ _ ((Rgl_iff p s c₇ y y₀).1 hy)]
      unfold Par.cF; rw [hc₀]; rfl
    · rw [if_neg hy, Function.comp_apply, Set.piecewise_eq_of_notMem _ _ _ fun h => hy ((Rgl_iff p s c₇ y y₀).2 h)]
  rw [e]; exact h3

/-! ## the laws of the centre -/

theorem Rgl_gauge (p : Par M N) (s : ℕ) (c₇ : ℝ) (lam : Si (side M h) → Circle) (y : Yy (side M h)) (y₀ : Si (side M h)) : p.Rgl h s c₇ (gY lam y) y₀ ↔ p.Rgl h s c₇ y y₀ := by
  unfold Par.Rgl
  rw [fz_gauge, fa_gauge]
  simp only [norm_mul, Circle.norm_coe, one_mul]

theorem D_loc (p : Par M N) {s : ℕ} (hs : 1 ≤ s) (hn : 4 * s + 4 ≤ side M h) {y y' : Yy (side M h)} {y₀ : Si (side M h)} (H1 : ∀ x, dT x y₀ ≤ s → y.1 x = y'.1 x)
    (H2 : ∀ b : Bo (side M h), dT b.1 y₀ ≤ s → dT (b.1 + ev _ b.2) y₀ ≤ s → y.2 b = y'.2 b) : p.fz h s y y₀ = p.fz h s y' y₀ ∧ p.fa h s y y₀ = p.fa h s y' y₀ := by
  have h1 := fun x hx => radG_loc hn y.2 y'.2 y₀ H2 x hx
  constructor
  · funext x
    show (p.eps h : ℂ) * ((radG y.2 y₀ (fold s y₀ x) : Circle) : ℂ) * y.1 (fold s y₀ x) = (p.eps h : ℂ) * ((radG y'.2 y₀ (fold s y₀ x) : Circle) : ℂ) * y'.1 (fold s y₀ x)
    rw [h1 _ (fold_ball hn y₀ x), H1 _ (fold_ball hn y₀ x)]
  · funext b
    have h2 := (foldLaw (side M h) s hn hs y₀).2.2.2.2 (guC (radG y.2 y₀) y.2) (guC (radG y'.2 y₀) y'.2) fun b hb hb' => by
      unfold guC; rw [h1 _ hb, h1 _ hb', H2 b hb hb']
    show (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (guC (radG y.2 y₀) y.2) b : ℝ) : ℂ) = (((1 / 5 : ℝ) ^ (N - h) * foldA s y₀ (guC (radG y'.2 y₀) y'.2) b : ℝ) : ℂ)
    rw [h2]

/-- the labels of the centre as functions of the critical configuration. -/
def zf [LamR] (p : Par M N) (h : ℕ) (x : Si (side M (h + 1))) (F : FF M N) : ℂ := ((p.ep h)⁻¹ : ℝ) * Complex.exp (Complex.I * phs N h F.α x) * F.dat (h + 1) p.x₀ x
def tf (h : ℕ) (b : frB (side M h)) (F : FF M N) : ℝ := axA N h F.α b.1 - (if (off b.1.1 b.1.2 : ℕ) = 4 then axA N h F.α (refB b.1) else 0)
theorem zc_eq [LamR] (p : Par M N) (s : ℕ) (c₇ : ℝ) (y : Yy (side M h)) (x : Si (side M (h + 1))) :
    p.zc h s c₇ y x = if p.Rgl h s c₇ y (bl (n := side M h) x) then zf p h x (p.cF h s y (bl (n := side M h) x)) else 0 := rfl
theorem tc_eq [LamR] (p : Par M N) (s : ℕ) (c₇ : ℝ) (y : Yy (side M h)) (b : frB (side M h)) :
    p.tc h s c₇ y b = if p.Rgl h s c₇ y (bl b.1.1) then tf h b (p.cF h s y (bl b.1.1)) else 0 := rfl

theorem zf_ph [LamR] (p : Par M N) (x : Si (side M (h + 1))) {c c' : ℂ} (hc : c * c' = 1) (F : FF M N) : zf p h x (phF c c' F) = c * zf p h x F := by
  have e : (phF c c' F).dat (h + 1) p.x₀ x = c * F.dat (h + 1) p.x₀ x := dat_c hc F.α F.ψ F.ψ' x
  unfold zf
  rw [e]
  show ((p.ep h)⁻¹ : ℝ) * Complex.exp (Complex.I * phs N h F.α x) * (c * F.dat (h + 1) p.x₀ x) = _
  ring

theorem ct_axA (hh : h < N) (b : Bo (side M (h + 1))) : Continuous fun v : Vt M N => axA N h v.2.2 b := by
  have c3 : Continuous fun v : Vt M N => v.2.2 := continuous_snd.comp continuous_snd
  unfold axA
  exact Complex.continuous_re.comp (((continuous_const.mul (ct_at (ct_Qb (by omega) c3) b)).add (ct_phs hh c3 _)).sub (ct_phs hh c3 _))

theorem ct_tf (hh : h < N) (b : frB (side M h)) : Continuous fun v : Vt M N => tf h b (toF v) := by
  unfold tf
  refine (ct_axA hh b.1).sub ?_
  split_ifs
  · exact ct_axA hh (refB b.1)
  · exact continuous_const

theorem ct_zf [LamR] (p : Par M N) (hh : h < N) (x : Si (side M (h + 1))) : Continuous fun v : Vt M N => zf p h x (toF v) := by
  have c1 : Continuous fun v : Vt M N => v.1 := continuous_fst
  have c2 : Continuous fun v : Vt M N => v.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun v : Vt M N => v.2.2 := continuous_snd.comp continuous_snd
  unfold zf
  exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (ct_phs hh c3 x)))).mul (ct_dat c3 c1 c2 x)

end
end CeP

theorem cenLaw [LamR] : CenLaw := by
  intro δ Mc g k hδ0 _ hg _ hF1 _
  refine ⟨20 * k.Cm, by linarith [k.Cm_le], ?_⟩
  intro M N h s _ hh p c₇ hp
  obtain ⟨hδ, hMc, hc₀, _, hx, hx', hM, hs, hn, hc, hc'⟩ := hp
  subst hδ; subst hMc
  have hn' : 4 * s + 4 ≤ side M h := hn
  refine ⟨fun lam y => ⟨fun y₀ => CeP.Rgl_gauge p s c₇ lam y y₀, fun x => ?_, fun b => ?_⟩, fun y y' y₀ H1 H2 => ?_, fun x => ?_, fun b => ?_, fun y₀ => ?_, fun y b => ?_⟩
  · rw [CeP.zc_eq, CeP.zc_eq, CeP.cF_gauge p hF1 hc₀ hM hh.le hx hx', CeP.zf_ph p x (CeP.cir_mul _)]
    simp only [CeP.Rgl_gauge]
    split_ifs
    · rfl
    · rw [mul_zero]
  · rw [CeP.tc_eq, CeP.tc_eq, CeP.cF_gauge p hF1 hc₀ hM hh.le hx hx']
    simp only [CeP.Rgl_gauge]
    rfl
  · obtain ⟨e1, e2⟩ := CeP.D_loc p hs hn' H1 H2
    have e3 : p.Rgl h s c₇ y y₀ ↔ p.Rgl h s c₇ y' y₀ := by unfold Par.Rgl; rw [e1, e2]
    have e4 : p.cF h s y y₀ = p.cF h s y' y₀ := by unfold Par.cF; rw [e1, e2]
    refine ⟨e3, fun (x : Si (side M (h + 1))) hx => ?_, fun b hb => ?_⟩
    · rw [CeP.zc_eq, CeP.zc_eq, hx, e4]; simp only [e3]
    · rw [CeP.tc_eq, CeP.tc_eq, hb, e4]; simp only [e3]
  · exact CeP.ms_piece p hg hF1 hc₀ hM hh.le hx hx' hc.le hc' s (bl (n := side M h) x) (fun v => CeP.zf p h x (CeP.toF v)) (CeP.ct_zf p hh x)
  · exact CeP.ms_piece p hg hF1 hc₀ hM hh.le hx hx' hc.le hc' s (bl b.1.1) (fun v => CeP.tf h b (CeP.toF v)) (CeP.ct_tf hh b)
  · exact CeP.ms_Dt p s y₀ (CeP.Xs_closed _).measurableSet
  · have hB : 0 ≤ k.Cm * c₇ := mul_nonneg (zero_le_one.trans k.Cm_le) hc.le
    rw [CeP.tc_eq]
    split_ifs with hy
    · have h1 := (CeP.solv_small hg hF1 hM hh.le p.K hx hx' hc.le hc' _ ((CeP.Rgl_iff p s c₇ y _).1 hy)).2.1
      have h2 : ∀ b', ‖(p.cF h s y (bl b.1.1)).α b'‖ ≤ k.Cm * c₇ * (1 / 5 : ℝ) ^ (N - h) := fun b' => by
        have h3 := CeP.pt_norm (h1.α_le b')
        unfold Par.cF; rw [hc₀]; exact h3
      have h4 := CeP.axA_bd hh hB h2
      unfold CeP.tf
      refine (abs_sub _ _).trans ?_
      have h5 := h4 b.1
      split_ifs
      · have h6 := h4 (refB b.1); linarith
      · rw [abs_zero]; linarith
    · rw [abs_zero]; linarith

end PaperLean

#print axioms PaperLean.foldLaw
#print axioms PaperLean.fineFold
#print axioms PaperLean.radLaw
#print axioms PaperLean.cenCov
#print axioms PaperLean.cenLaw
